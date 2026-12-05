module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Blais, Cameron Seth, "New Graph and
   Hypergraph Container Lemmas with Applications in Property Testing", arXiv:2403.18777,
   https://arxiv.org/abs/2403.18777. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18777.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent Set Star Container Procedure (Algorithm 2) and Closure

This module formalizes Sections 4.1–4.2 of Eric Blais and Cameron Seth, *New Graph and Hypergraph
Container Lemmas with Applications in Property Testing* (`arXiv:2403.18777`):

* Independent set stars (`main.tex:850-854`), degree/edge counting identities, and `rhoFar_basic`.
* Algorithm 2 (`alg:FingerprintContainerQueries`, `main.tex:874-905`), including the `w ≠ u_t`
  guard on the `v_t`-degree filter (with a compiling `Fin 4` witness
  `literal_alg2_drops_core_vertex` showing why the literal wording at `main.tex:898` can drop
  `u_1 ∈ I` from `C_1`).
* Basic containment/monotonicity/terminal invariants and Closure Proposition
  `prop:container-closure-queries` (`main.tex:924-936`).

## Main definitions

* `Papers.arxiv_2403_18777.IsIndepSetStar`: an independent set star `(I, J)` in a graph `G`.
* `Papers.arxiv_2403_18777.gDegIn`: degree of a vertex into a subset `S`.
* `Papers.arxiv_2403_18777.starFingerprint`, `starInnerContainer`, `starOuterContainer`:
  the `t`-th fingerprint `F_t`, inner container `C_t`, and outer container `D_t` of Algorithm 2.

## Main results

* `Papers.arxiv_2403_18777.literal_alg2_drops_core_vertex`: concrete `Fin 4` witness
  (`K_{1,2} ⊔ K_1`) showing that literal `main.tex:898` removes `u_1 ∈ I` from `C_1`.
* `Papers.arxiv_2403_18777.starContainer_closure` (`prop:container-closure-queries`):
  `C_t(F_t(I)) = C_t(I)` and `D_t(F_t(I)) = D_t(I)`.
* `Papers.arxiv_2403_18777.starStep_witness`: one-step degree/removal interface of Algorithm 2.

## References

* Eric Blais and Cameron Seth, *New Graph and Hypergraph Container Lemmas with Applications in
  Property Testing*, `arXiv:2403.18777`, 2024, Sections 4.1–4.2.
-/

public section

namespace Papers.arxiv_2403_18777

open Finset SimpleGraph Cslib.DenseGraphTesting SemiHomogeneousPartitionProp

/-! ### 1. Deterministic Tie-Breaking `argmaxBy` -/

section ArgmaxHelper

private noncomputable def argmaxBy {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℕ) : α :=
  WellFounded.min (WellOrderingRel.isWellOrder (α := α)).wf
    {x : α | x ∈ S ∧ ∀ y ∈ S, f y ≤ f x}
    (by
      obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image S f hS
      exact ⟨x, hx, hmax⟩)

private lemma argmaxBy_spec {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℕ) :
    argmaxBy S hS f ∈ S ∧ ∀ y ∈ S, f y ≤ f (argmaxBy S hS f) :=
  WellFounded.min_mem (WellOrderingRel.isWellOrder (α := α)).wf
    {x : α | x ∈ S ∧ ∀ y ∈ S, f y ≤ f x} _

private lemma argmaxBy_mem {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℕ) :
    argmaxBy S hS f ∈ S :=
  (argmaxBy_spec S hS f).1

private lemma le_argmaxBy {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℕ)
    {x : α} (hx : x ∈ S) : f x ≤ f (argmaxBy S hS f) :=
  (argmaxBy_spec S hS f).2 x hx

private lemma argmaxBy_eq_of_subset {α : Type*} {S S' : Finset α} (hsub : S' ⊆ S)
    (hS : S.Nonempty) (hS' : S'.Nonempty) (f : α → ℕ) (hmem : argmaxBy S hS f ∈ S') :
    argmaxBy S' hS' f = argmaxBy S hS f := by
  have hv_mem : argmaxBy S hS f ∈ {x : α | x ∈ S' ∧ ∀ y ∈ S', f y ≤ f x} :=
    ⟨hmem, fun y hy => le_argmaxBy S hS f (hsub hy)⟩
  have hv'_mem : argmaxBy S' hS' f ∈ {x : α | x ∈ S ∧ ∀ y ∈ S, f y ≤ f x} :=
    ⟨hsub (argmaxBy_mem S' hS' f), fun y hy =>
      (le_argmaxBy S hS f hy).trans (le_argmaxBy S' hS' f hmem)⟩
  have h1 : ¬ WellOrderingRel (argmaxBy S hS f) (argmaxBy S' hS' f) :=
    WellFounded.not_lt_min (WellOrderingRel.isWellOrder (α := α)).wf _ hv_mem
  have h2 : ¬ WellOrderingRel (argmaxBy S' hS' f) (argmaxBy S hS f) :=
    WellFounded.not_lt_min (WellOrderingRel.isWellOrder (α := α)).wf _ hv'_mem
  rcases trichotomous_of WellOrderingRel (argmaxBy S' hS' f) (argmaxBy S hS f) with h | h | h
  · exact absurd h h2
  · exact h
  · exact absurd h h1

end ArgmaxHelper

/-! ### 2. Independent Set Stars and Graph Edge/Degree Counting Identities -/

section GraphCounting

/-- **Definition (`main.tex:850-854`)**: an independent set star `(I, J)` in a graph `G` consists
of an independent set `I` (the *core*) and a disjoint vertex set `J` having no edges to `I`. -/
def IsIndepSetStar {V : Type*} (G : SimpleGraph V) (I J : Finset V) : Prop :=
  G.IsIndepSet (I : Set V) ∧ Disjoint I J ∧ ∀ u ∈ I, ∀ v ∈ J, ¬ G.Adj u v

theorem isIndepSetStar_iff {V : Type*} {G : SimpleGraph V} {I J : Finset V} :
    IsIndepSetStar G I J ↔
      G.IsIndepSet (I : Set V) ∧ Disjoint I J ∧ ∀ u ∈ I, ∀ v ∈ J, ¬ G.Adj u v :=
  Iff.rfl

/-- Degree of a vertex `v` into a subset `S` in `G`: `|{w ∈ S : G.Adj v w}|`. -/
noncomputable def gDegIn {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ := by
  classical
  exact #(S.filter fun w => G.Adj v w)

theorem gDegIn_eq_card {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) :
    gDegIn G S v = #(S.filter fun w => G.Adj v w) := by
  unfold gDegIn
  congr 1; ext w; simp

theorem gDegIn_mono {V : Type*} (G : SimpleGraph V) {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) (v : V) :
    gDegIn G S₁ v ≤ gDegIn G S₂ v := by
  classical
  rw [gDegIn_eq_card, gDegIn_eq_card]
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem gDegIn_eq_zero_iff {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) :
    gDegIn G S v = 0 ↔ ∀ w ∈ S, ¬ G.Adj v w := by
  classical
  rw [gDegIn_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem gDegIn_union_disjoint {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {A B : Finset V} (hdisj : Disjoint A B) (v : V) :
    gDegIn G (A ∪ B) v = gDegIn G A v + gDegIn G B v := by
  classical
  rw [gDegIn_eq_card, gDegIn_eq_card, gDegIn_eq_card, Finset.filter_union]
  exact Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hdisj)

theorem crossEdgeCount_eq_sum_gDegIn {V : Type*} (G : SimpleGraph V) (A B : Finset V) :
    crossEdgeCount G A B = ∑ u ∈ A, gDegIn G B u := by
  classical
  rw [crossEdgeCount_eq_card]
  have hcard : #((A ×ˢ B).filter fun p => G.Adj p.1 p.2) =
      ∑ u ∈ A, #(B.filter fun v => G.Adj u v) := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_filter]
  rw [hcard]
  exact Finset.sum_congr rfl fun u _ => (gDegIn_eq_card G B u).symm

theorem crossEdgeCount_comm {V : Type*} (G : SimpleGraph V) (A B : Finset V) :
    crossEdgeCount G A B = crossEdgeCount G B A := by
  classical
  rw [crossEdgeCount_eq_card, crossEdgeCount_eq_card]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpAB, hadj⟩
    rcases Finset.mem_product.mp hpAB with ⟨hu, hv⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv, hu⟩, hadj.symm⟩
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqBA, hadj⟩
    rcases Finset.mem_product.mp hqBA with ⟨hv, hu⟩
    exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hadj.symm⟩, rfl⟩

theorem inducedEdgeCount_mono {V : Type*} [Fintype V] (G : SimpleGraph V)
    {A B : Finset V} (hAB : A ⊆ B) :
    inducedEdgeCount G A ≤ inducedEdgeCount G B := by
  classical
  rw [inducedEdgeCount_eq_card, inducedEdgeCount_eq_card]
  exact Finset.card_le_card fun e he => by
    rcases Finset.mem_filter.mp he with ⟨heG, hsub⟩
    exact Finset.mem_filter.mpr ⟨heG, fun v hv => hAB (hsub v hv)⟩

theorem inducedEdgeCount_eq_zero_of_isIndepSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    inducedEdgeCount G I = 0 := by
  classical
  rw [inducedEdgeCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e heG hsub
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
    exact hI (hsub u (by simp)) (hsub v (by simp)) hadj.ne hadj

theorem two_mul_inducedEdgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    2 * inducedEdgeCount G S = ∑ v ∈ S, gDegIn G S v := by
  classical
  rw [← crossEdgeCount_eq_sum_gDegIn, crossEdgeCount_eq_card, inducedEdgeCount_eq_card]
  have hmaps : Set.MapsTo (fun p : V × V => s(p.1, p.2))
      (((S ×ˢ S).filter fun p => G.Adj p.1 p.2) : Set (V × V))
      ((G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S) : Set (Sym2 V)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hadj⟩
    rcases Finset.mem_product.mp hpS with ⟨hu, hv⟩
    rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    refine ⟨hadj, fun v hvp => ?_⟩
    rcases Sym2.mem_iff.mp hvp with rfl | rfl
    · exact hu
    · exact hv
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ e ∈ G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S),
      #(((S ×ˢ S).filter fun p => G.Adj p.1 p.2).filter fun p => s(p.1, p.2) = e) = 2 := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heG, hsub⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
      have hne : u ≠ v := hadj.ne
      have hu : u ∈ S := hsub u (by simp)
      have hv : v ∈ S := hsub v (by simp)
      have hset : (((S ×ˢ S).filter fun p => G.Adj p.1 p.2).filter
          fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
        constructor
        · rintro ⟨⟨_, _⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hu, hv⟩, hadj⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨⟨hv, hu⟩, hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair]
      intro h
      exact hne (congrArg Prod.fst h)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

theorem inducedEdgeCount_le_choose_two {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    inducedEdgeCount G S ≤ (#S).choose 2 := by
  classical
  have h2 := two_mul_inducedEdgeCount G S
  have hdeg : ∀ v ∈ S, gDegIn G S v ≤ #S - 1 := by
    intro v hv
    rw [gDegIn_eq_card]
    have hsub : S.filter (fun w => G.Adj v w) ⊆ S.erase v := fun w hw => by
      rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
      exact Finset.mem_erase.mpr ⟨hadj.ne', hwS⟩
    calc #(S.filter fun w => G.Adj v w) ≤ #(S.erase v) := Finset.card_le_card hsub
      _ = #S - 1 := Finset.card_erase_of_mem hv
  have hsum : ∑ v ∈ S, gDegIn G S v ≤ #S * (#S - 1) := by
    calc ∑ v ∈ S, gDegIn G S v ≤ ∑ _v ∈ S, (#S - 1) := Finset.sum_le_sum hdeg
      _ = #S * (#S - 1) := by rw [Finset.sum_const, smul_eq_mul]
  rw [Nat.choose_two_right]
  omega

theorem inducedEdgeCount_union_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {A B : Finset V} (hdisj : Disjoint A B) :
    inducedEdgeCount G (A ∪ B) =
      inducedEdgeCount G A + crossEdgeCount G A B + inducedEdgeCount G B := by
  have h1 := two_mul_inducedEdgeCount G (A ∪ B)
  have hA := two_mul_inducedEdgeCount G A
  have hB := two_mul_inducedEdgeCount G B
  have hcAB := crossEdgeCount_eq_sum_gDegIn G A B
  have hcBA := crossEdgeCount_eq_sum_gDegIn G B A
  have hcomm := crossEdgeCount_comm G A B
  rw [Finset.sum_union hdisj] at h1
  have hsA : ∑ v ∈ A, gDegIn G (A ∪ B) v =
      (∑ v ∈ A, gDegIn G A v) + ∑ v ∈ A, gDegIn G B v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => gDegIn_union_disjoint G hdisj v
  have hsB : ∑ v ∈ B, gDegIn G (A ∪ B) v =
      (∑ v ∈ B, gDegIn G A v) + ∑ v ∈ B, gDegIn G B v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => gDegIn_union_disjoint G hdisj v
  omega

/-- Averaging `crossEdgeCount G D R` over all `m`-subsets `R` of a disjoint set `U` (`1 ≤ m`). -/
theorem sum_powersetCard_crossEdgeCount {V : Type*} (G : SimpleGraph V)
    (D U : Finset V) {m : ℕ} (hm1 : 1 ≤ m) :
    ∑ R ∈ U.powersetCard m, crossEdgeCount G D R =
      (#U - 1).choose (m - 1) * crossEdgeCount G D U := by
  classical
  have hterm : ∀ R ∈ U.powersetCard m,
      crossEdgeCount G D R = ∑ x ∈ U, if x ∈ R then gDegIn G D x else 0 := by
    intro R hR
    have hRU : R ⊆ U := (Finset.mem_powersetCard.mp hR).1
    rw [crossEdgeCount_comm, crossEdgeCount_eq_sum_gDegIn, ← Finset.sum_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun hx => ⟨hRU hx, hx⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, crossEdgeCount_comm,
    crossEdgeCount_eq_sum_gDegIn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hxU => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  -- Bijection between `{R ∈ U.powersetCard m : x ∈ R}` and `(U.erase x).powersetCard (m - 1)`
  have hcard_eq : #((U.powersetCard m).filter fun R => x ∈ R) =
      #((U.erase x).powersetCard (m - 1)) := by
    refine Finset.card_bij (fun R _ => R.erase x) ?_ ?_ ?_
    · intro R hR
      rcases Finset.mem_filter.mp hR with ⟨hRpow, hxR⟩
      rcases Finset.mem_powersetCard.mp hRpow with ⟨hRU, hRc⟩
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase x hRU, by rw [Finset.card_erase_of_mem hxR, hRc]⟩
    · intro R₁ hR₁ R₂ hR₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hR₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hR₂).2, heq]
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTU, hTc⟩
      have hxnot : x ∉ T := fun h => (Finset.mem_erase.mp (hTU h)).1 rfl
      refine ⟨insert x T, ?_, Finset.erase_insert hxnot⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.insert_subset hxU (hTU.trans (Finset.erase_subset x U)), ?_⟩,
        Finset.mem_insert_self x T⟩
      rw [Finset.card_insert_of_notMem hxnot, hTc]
      omega
  rw [hcard_eq, Finset.card_powersetCard, Finset.card_erase_of_mem hxU]

/-- Averaging `inducedEdgeCount G R` over all `m`-subsets `R` of `U` (`2 ≤ m`). -/
theorem sum_powersetCard_inducedEdgeCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) (U : Finset V) {m : ℕ} (hm2 : 2 ≤ m) :
    ∑ R ∈ U.powersetCard m, inducedEdgeCount G R =
      (#U - 2).choose (m - 2) * inducedEdgeCount G U := by
  classical
  have hterm : ∀ R ∈ U.powersetCard m,
      inducedEdgeCount G R =
        ∑ e ∈ G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ U),
          if ∀ v ∈ e, v ∈ R then 1 else 0 := by
    intro R hR
    have hRU : R ⊆ U := (Finset.mem_powersetCard.mp hR).1
    rw [inducedEdgeCount_eq_card, ← Finset.card_filter]
    congr 1
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨heG, hR'⟩ => ⟨⟨heG, fun v hv => hRU (hR' v hv)⟩, hR'⟩,
      fun ⟨⟨heG, _⟩, hR'⟩ => ⟨heG, hR'⟩⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, inducedEdgeCount_eq_card,
    mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.card_filter]
  rcases Finset.mem_filter.mp he with ⟨heG, heU⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
    have huv : u ≠ v := hadj.ne
    have huU : u ∈ U := heU u (by simp)
    have hvU : v ∈ U := heU v (by simp)
    let P : Finset V := {u, v}
    have hPsub : P ⊆ U := Finset.insert_subset huU (Finset.singleton_subset_iff.mpr hvU)
    have hPcard : #P = 2 := Finset.card_pair huv
    have hiff : ∀ R : Finset V, (∀ w ∈ s(u, v), w ∈ R) ↔ P ⊆ R := fun R => by
      simp only [P, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨fun h => ⟨h u (by simp), h v (by simp)⟩, fun ⟨hu, hv⟩ w hw => by
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
    have hcard_eq : #((U.powersetCard m).filter fun R => ∀ w ∈ s(u, v), w ∈ R) =
        #((U \ P).powersetCard (m - 2)) := by
      refine Finset.card_bij (fun R _ => R \ P) ?_ ?_ ?_
      · intro R hR
        rcases Finset.mem_filter.mp hR with ⟨hRpow, hsub⟩
        rcases Finset.mem_powersetCard.mp hRpow with ⟨hRU, hRc⟩
        have hPR : P ⊆ R := (hiff R).mp hsub
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.sdiff_subset_sdiff hRU le_rfl,
          by rw [Finset.card_sdiff_of_subset hPR, hRc, hPcard]⟩
      · intro R₁ hR₁ R₂ hR₂ heq
        have h1 : P ⊆ R₁ := (hiff R₁).mp (Finset.mem_filter.mp hR₁).2
        have h2 : P ⊆ R₂ := (hiff R₂).mp (Finset.mem_filter.mp hR₂).2
        rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
      · intro T hT
        rcases Finset.mem_powersetCard.mp hT with ⟨hTU, hTc⟩
        have hdisj : Disjoint T P := Finset.disjoint_of_subset_left hTU Finset.sdiff_disjoint
        refine ⟨T ∪ P, ?_, by rw [Finset.union_sdiff_cancel_right hdisj]⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.union_subset (hTU.trans Finset.sdiff_subset) hPsub, ?_⟩,
          (hiff _).mpr Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hTc, hPcard]
        omega
    rw [hcard_eq, Finset.card_powersetCard, Finset.card_sdiff_of_subset hPsub, hPcard]

/-- Basic numerical consequences of `IsFar G (HasRhoIndepSet ρ) ε` on `n = Fintype.card V`
vertices with rounded integer threshold `M := ⌈ρ * n⌉` and `ρ' := M / n`:
`2 ≤ M ≤ n`, `ρ ≤ ρ' ≤ 1`, `ε < (ρ')^2 / 2`, `4 < 2 * ρ' / ε`, `1.375 < Real.log (2 * ρ' / ε)`,
and every `S` of size `≥ M` satisfies `ε * n^2 ≤ inducedEdgeCount G S`. -/
theorem rhoFar_basic {V : Type*} [Fintype V] {G : SimpleGraph V} {ρ ε : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε) (hfar : IsFar G (HasRhoIndepSet ρ) ε) :
    let n := Fintype.card V
    let M := Nat.ceil (ρ * (n : ℝ))
    let ρ' := (M : ℝ) / (n : ℝ)
    2 ≤ M ∧ M ≤ n ∧ ρ ≤ ρ' ∧ ρ' ≤ 1 ∧ ε < ρ' ^ 2 / 2 ∧
    (4 : ℝ) < 2 * ρ' / ε ∧ (1.375 : ℝ) < Real.log (2 * ρ' / ε) ∧
    (∀ S : Finset V, M ≤ #S → ε * ((n : ℝ) ^ 2) ≤ (inducedEdgeCount G S : ℝ)) := by
  classical
  intro n M ρ'
  have hM_le_n : M ≤ n := Nat.ceil_le.mpr (by nlinarith)
  have hM_ge2 : 2 ≤ M := by
    by_contra hlt
    push Not at hlt
    have hhas : HasRhoIndepSet ρ G := by
      rw [hasRhoIndepSet_iff]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show M ≤ 1 by omega) with h0 | h1
      · refine ⟨∅, by simp [SimpleGraph.IsIndepSet], ?_⟩
        have hle0 : ρ * (n : ℝ) ≤ 0 := by
          have : (M : ℝ) = 0 := by exact_mod_cast h0
          linarith [Nat.le_ceil (ρ * (n : ℝ))]
        simpa using hle0
      · have hn_pos : 0 < n := by omega
        have _ : Nonempty V := Fintype.card_pos_iff.mp hn_pos
        let v₀ : V := Classical.arbitrary V
        refine ⟨{v₀}, by simp [SimpleGraph.IsIndepSet], ?_⟩
        have hle1 : ρ * (n : ℝ) ≤ 1 := by
          have : (M : ℝ) = 1 := by exact_mod_cast h1
          linarith [Nat.le_ceil (ρ * (n : ℝ))]
        simpa using hle1
    have hlt0 := (isFar_iff.mp hfar) G hhas
    rw [editDist_self, Nat.cast_zero] at hlt0
    have hnn : 0 ≤ ε * ((n : ℝ) ^ 2) := by positivity
    push_cast at hlt0
    linarith
  have hn_ge2 : 2 ≤ n := hM_ge2.trans hM_le_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hρ_le : ρ ≤ ρ' := by
    dsimp only [ρ']
    rw [le_div_iff₀ hn_pos]
    exact Nat.le_ceil (ρ * (n : ℝ))
  have hρ'_le1 : ρ' ≤ 1 := by
    dsimp only [ρ']
    rw [div_le_one hn_pos]
    exact_mod_cast hM_le_n
  have hS_edges : ∀ S : Finset V, M ≤ #S → ε * ((n : ℝ) ^ 2) ≤ (inducedEdgeCount G S : ℝ) := by
    intro S hS
    have hSρ : ρ * (n : ℝ) ≤ (#S : ℝ) :=
      (Nat.le_ceil (ρ * (n : ℝ))).trans (by exact_mod_cast hS)
    exact card_inducedEdgeCount_ge_of_isFar_hasRhoIndepSet (isFar_imp_le_editDist hfar) hSρ
  -- Pick any `M`-subset `S₀` to get `ε n^2 < M.choose 2 < M^2 / 2`
  have hε_lt : ε < ρ' ^ 2 / 2 := by
    obtain ⟨S₀, hS₀sub, hS₀c⟩ := Finset.exists_subset_card_eq
      (show M ≤ #(Finset.univ : Finset V) by simpa using hM_le_n)
    have hlt_edit : ε * ((n : ℝ) ^ 2) < (inducedEdgeCount G S₀ : ℝ) := by
      let E_S : Finset (Sym2 V) := G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S₀
      let H : SimpleGraph V := G.deleteEdges (E_S : Set (Sym2 V))
      have hH : HasRhoIndepSet ρ H := by
        rw [hasRhoIndepSet_iff]
        refine ⟨S₀, ?_, (Nat.le_ceil (ρ * (n : ℝ))).trans (by exact_mod_cast hS₀c.ge)⟩
        intro u hu v hv huv hadj
        have hmem : s(u, v) ∈ H.edgeSet := hadj
        rw [SimpleGraph.edgeSet_deleteEdges] at hmem
        apply hmem.2
        rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        exact ⟨hmem.1, fun x hx => by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption⟩
      have hlt := (isFar_iff.mp hfar) H hH
      have hdist : editDist G H = #E_S := editDist_deleteEdges G (Finset.filter_subset _ _)
      rw [hdist] at hlt
      push_cast at hlt
      have heq : #E_S = inducedEdgeCount G S₀ := (inducedEdgeCount_eq_card G S₀).symm
      rwa [heq] at hlt
    have hch : inducedEdgeCount G S₀ ≤ M.choose 2 := by
      rw [← hS₀c]; exact inducedEdgeCount_le_choose_two G S₀
    have hch_lt : (M.choose 2 : ℝ) < (M : ℝ) ^ 2 / 2 := by
      have hnat : 2 * M.choose 2 = M * (M - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self M).two_dvd
      have hlt_nat : 2 * M.choose 2 < M * M := by
        rw [hnat]
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hr : 2 * (M.choose 2 : ℝ) < (M : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast hlt_nat
      linarith
    have hεn2 : ε * ((n : ℝ) ^ 2) < (M : ℝ) ^ 2 / 2 :=
      lt_of_lt_of_le hlt_edit (by exact_mod_cast hch) |>.trans hch_lt
    dsimp only [ρ']
    rw [div_pow, div_div, lt_div_iff₀ (by positivity)]
    linarith
  have h4_lt : (4 : ℝ) < 2 * ρ' / ε := by
    rw [lt_div_iff₀ hε0]
    have hρ'_pos : 0 < ρ' := lt_of_lt_of_le hρ0 hρ_le
    nlinarith
  have hlog_gt : (1.375 : ℝ) < Real.log (2 * ρ' / ε) := by
    have h1375 : Real.exp (1.375 : ℝ) < 4 := by
      -- `(exp 1.375)^8 = exp 11 = (exp 1)^11 < 2.72^11 < 65536 = 4^8`
      have he : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have h11 : (Real.exp 1) ^ 11 < (2.72 : ℝ) ^ 11 :=
        pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      have hpow8 : (Real.exp (1.375 : ℝ)) ^ 8 < (4 : ℝ) ^ 8 := by
        rw [← Real.exp_nat_mul]
        have h11' : (8 : ℕ) * (1.375 : ℝ) = (11 : ℕ) * (1 : ℝ) := by norm_num
        rw [h11', Real.exp_nat_mul]
        have hnum : (2.72 : ℝ) ^ 11 < (4 : ℝ) ^ 8 := by norm_num
        linarith
      by_contra hge
      push Not at hge
      have hpow_ge : (4 : ℝ) ^ 8 ≤ (Real.exp (1.375 : ℝ)) ^ 8 :=
        pow_le_pow_left₀ (by norm_num) hge 8
      linarith
    have hlog4_gt : (1.375 : ℝ) < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr h1375
    have hlt_log := Real.log_lt_log (by norm_num) h4_lt
    linarith
  exact ⟨hM_ge2, hM_le_n, hρ_le, hρ'_le1, hε_lt, h4_lt, hlog_gt, hS_edges⟩

end GraphCounting

/-! ### 3. Algorithm 2 (`alg:FingerprintContainerQueries`), Witness & Closure -/

section StarContainerAlg

/-- One step of Algorithm 2 (`alg:FingerprintContainerQueries`, `main.tex:882-899`), including the
`w = u_t ∨ deg_{D_{t-1}}(w) ≤ deg_{D_{t-1}}(v_t)` guard so `u_t ∈ I` is preserved in `C_t`, the
odd-`|I|` last step (`v_t = u_t` when `|(I \ F)| = 1`), and the `t > ⌈|I|/2⌉` extension
`F_t = C_t = I, D_t = D_{t-1}` (`main.tex:904`). -/
private noncomputable def starStep {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Finset V) (st : Finset V × Finset V × Finset V) :
    Finset V × Finset V × Finset V :=
  let F := st.1
  let C := st.2.1
  let D := st.2.2
  let rem := I \ F
  if hrem : rem.Nonempty then
    let degC : V → ℕ := fun v => #(C.filter fun w => G.Adj v w)
    let degD : V → ℕ := fun v => #(D.filter fun w => G.Adj v w)
    let u := argmaxBy rem hrem degC
    let rem' := rem.erase u
    let v := if hrem' : rem'.Nonempty then argmaxBy rem' hrem' degD else u
    let F' := insert v (insert u F)
    let D' := D.filter fun w => ¬ G.Adj u w ∧ ¬ G.Adj v w
    let C' := C.filter fun w =>
      ¬ G.Adj u w ∧ ¬ G.Adj v w ∧ degC w ≤ degC u ∧ (w = u ∨ degD w ≤ degD v)
    (F', C', D')
  else
    (I, I, D)

private noncomputable def starTriple {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (I : Finset V) : ℕ → Finset V × Finset V × Finset V
  | 0 => (∅, Finset.univ, Finset.univ)
  | t + 1 => starStep G I (starTriple G I t)

/-- The `t`-th fingerprint `F_t(I)` produced by Algorithm 2 (`main.tex:874-905`). -/
noncomputable def starFingerprint {V : Type*} [Fintype V] (G : SimpleGraph V) (I : Finset V)
    (t : ℕ) : Finset V := by
  classical
  exact (starTriple G I t).1

/-- The `t`-th inner container `C_t(I)` produced by Algorithm 2 (`main.tex:874-905`). -/
noncomputable def starInnerContainer {V : Type*} [Fintype V] (G : SimpleGraph V) (I : Finset V)
    (t : ℕ) : Finset V := by
  classical
  exact (starTriple G I t).2.1

/-- The `t`-th outer container `D_t(I)` produced by Algorithm 2 (`main.tex:874-905`). -/
noncomputable def starOuterContainer {V : Type*} [Fintype V] (G : SimpleGraph V) (I : Finset V)
    (t : ℕ) : Finset V := by
  classical
  exact (starTriple G I t).2.2

/-- **Source-note witness (`main.tex:898`)**: on the 4-vertex graph `G = K_{1,2} ⊔ K_1` (edges
`0–1`, `0–2`; isolated vertex `3`) and independent set `I = {1, 3}`, vertex `u_1 = 1` maximizes
degree in `C_0 = V` (`deg = 1` vs `0`) while `v_1 = 3` maximizes degree in `D_0 = V` among
`I \ {u_1}` (`deg = 0`), so `deg_{D_0}(u_1) = 1 > 0 = deg_{D_0}(v_1)`. Consequently, the literal
removal set `{w ∈ C_0 : deg_{C_0}(w) > deg_{C_0}(u_1) ∨ deg_{D_0}(w) > deg_{D_0}(v_1)}` at
`main.tex:898` removes `u_1 ∈ I` from `C_1`, violating `I ⊆ C_1` (`main.tex:916`). -/
theorem literal_alg2_drops_core_vertex :
    ∃ (G : SimpleGraph (Fin 4)) (I : Finset (Fin 4)) (u₁ v₁ : Fin 4),
      G.IsIndepSet (I : Set (Fin 4)) ∧
      u₁ ∈ I ∧ v₁ ∈ I.erase u₁ ∧
      (∀ x ∈ I, gDegIn G Finset.univ x ≤ gDegIn G Finset.univ u₁) ∧
      (∀ x ∈ I.erase u₁, gDegIn G Finset.univ x ≤ gDegIn G Finset.univ v₁) ∧
      gDegIn G Finset.univ v₁ < gDegIn G Finset.univ u₁ := by
  classical
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun a b => (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ ((a = 1 ∨ a = 2) ∧ b = 0)
      symm := ⟨fun a b h => by rcases h with ⟨rfl, h | h⟩ | ⟨h | h, rfl⟩ <;> simp [h]⟩
      loopless := ⟨fun a h => by rcases h with ⟨rfl, h | h⟩ | ⟨h | h, rfl⟩ <;> omega⟩ }
  refine ⟨G, {1, 3}, 1, 3, ?_, by simp, by simp, ?_, ?_, ?_⟩
  · intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [G] at hadj
  · intro x hx
    rw [gDegIn_eq_card, gDegIn_eq_card]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact le_rfl
    · have h3 : (Finset.univ.filter fun w : Fin 4 => G.Adj 3 w) = ∅ := by
        ext w; simp [G]
      rw [h3, Finset.card_empty]; exact Nat.zero_le _
  · intro x hx
    have hx3 : x = 3 := by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with ⟨hne, rfl | rfl⟩
      · exact absurd rfl hne
      · rfl
    subst hx3; exact le_rfl
  · rw [gDegIn_eq_card, gDegIn_eq_card]
    have h3 : (Finset.univ.filter fun w : Fin 4 => G.Adj 3 w) = ∅ := by
      ext w; simp [G]
    have h1 : (0 : Fin 4) ∈ Finset.univ.filter fun w : Fin 4 => G.Adj 1 w := by
      simp [G]
    rw [h3, Finset.card_empty]
    exact Finset.card_pos.mpr ⟨0, h1⟩

private lemma starTriple_invariants {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    ∀ t : ℕ,
      let st := starTriple G I t
      st.1 ⊆ I ∧ I ⊆ st.2.1 ∧ st.2.1 ⊆ st.2.2 ∧
      (∀ x ∈ st.1, ∀ w ∈ st.2.2, ¬ G.Adj x w) ∧
      (∀ v : V, (∀ u ∈ I, ¬ G.Adj u v) → v ∈ st.2.2) ∧
      #st.1 = min #I (2 * t) := by
  intro t
  induction t with
  | zero =>
      refine ⟨Finset.empty_subset _, Finset.subset_univ _, le_rfl,
        fun _ hx => (Finset.notMem_empty _ hx).elim, fun _ _ => Finset.mem_univ _,
        by simp [starTriple]⟩
  | succ t ih =>
      rcases ih with ⟨hFI, hIC, hCD, hFno, hJ, hFcard⟩
      rw [starTriple]
      dsimp only [starStep]
      set st := starTriple G I t
      set F := st.1
      set C := st.2.1
      set D := st.2.2
      by_cases hrem : (I \ F).Nonempty
      · simp only [hrem, ↓reduceDIte]
        set degC : V → ℕ := fun v => #(C.filter fun w => G.Adj v w)
        set degD : V → ℕ := fun v => #(D.filter fun w => G.Adj v w)
        set u := argmaxBy (I \ F) hrem degC
        have hu_mem : u ∈ I \ F := argmaxBy_mem _ _ _
        have huI : u ∈ I := (Finset.mem_sdiff.mp hu_mem).1
        have hunF : u ∉ F := (Finset.mem_sdiff.mp hu_mem).2
        set rem' := (I \ F).erase u
        set v := if hrem' : rem'.Nonempty then argmaxBy rem' hrem' degD else u
        have hvI : v ∈ I := by
          dsimp only [v]
          split_ifs with hrem'
          · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (argmaxBy_mem _ hrem' _)).2).1
          · exact huI
        have hFnoC : ∀ x ∈ F, degC x = 0 := fun x hx => by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun w hw => hFno x hx w (hCD hw)
        have hFnoD : ∀ x ∈ F, degD x = 0 := fun x hx => by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun w hw => hFno x hx w hw
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact Finset.insert_subset hvI (Finset.insert_subset huI hFI)
        · intro w hwI
          rw [Finset.mem_filter]
          refine ⟨hIC hwI, ?_, ?_, ?_, ?_⟩
          · intro hadj; exact hI huI hwI hadj.ne hadj
          · intro hadj; exact hI hvI hwI hadj.ne hadj
          · by_cases hwF : w ∈ F
            · change degC w ≤ degC u
              rw [hFnoC w hwF]; exact Nat.zero_le _
            · exact le_argmaxBy (I \ F) hrem degC (Finset.mem_sdiff.mpr ⟨hwI, hwF⟩)
          · by_cases hwu : w = u
            · exact Or.inl hwu
            · right
              by_cases hwF : w ∈ F
              · change degD w ≤ degD v
                rw [hFnoD w hwF]; exact Nat.zero_le _
              · have hwrem' : w ∈ rem' :=
                  Finset.mem_erase.mpr ⟨hwu, Finset.mem_sdiff.mpr ⟨hwI, hwF⟩⟩
                have hrem'_ne : rem'.Nonempty := ⟨w, hwrem'⟩
                dsimp only [v]
                simp only [hrem'_ne, ↓reduceDIte]
                exact le_argmaxBy rem' hrem'_ne degD hwrem'
        · intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwC, hnu, hnv, _, _⟩
          exact Finset.mem_filter.mpr ⟨hCD hwC, hnu, hnv⟩
        · intro x hx w hw
          rcases Finset.mem_filter.mp hw with ⟨hwD, hnu, hnv⟩
          simp only [Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hxF
          · exact hnv
          · exact hnu
          · exact hFno x hxF w hwD
        · intro w hw
          exact Finset.mem_filter.mpr ⟨hJ w hw, hw u huI, hw v hvI⟩
        · by_cases hrem' : rem'.Nonempty
          · have hv_mem : v ∈ rem' := by
              dsimp only [v]; simp only [hrem', ↓reduceDIte]; exact argmaxBy_mem _ _ _
            have hvu : v ≠ u := (Finset.mem_erase.mp hv_mem).1
            have hvnF : v ∉ F := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv_mem).2).2
            have hvnot : v ∉ insert u F := by simp [hvu, hvnF]
            rw [Finset.card_insert_of_notMem hvnot, Finset.card_insert_of_notMem hunF]
            have hge2 : 2 ≤ #(I \ F) := by
              have h1 : 1 ≤ #rem' := Finset.card_pos.mpr hrem'
              have her : #rem' = #(I \ F) - 1 := Finset.card_erase_of_mem hu_mem
              omega
            have hsdiff := Finset.card_sdiff_of_subset hFI
            omega
          · have hveq : v = u := by dsimp only [v]; simp only [hrem', ↓reduceDIte]
            rw [hveq, Finset.insert_idem, Finset.card_insert_of_notMem hunF]
            have hrem'0 : #rem' = 0 :=
              Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hrem')
            have her : #rem' = #(I \ F) - 1 := Finset.card_erase_of_mem hu_mem
            have hpos : 1 ≤ #(I \ F) := Finset.card_pos.mpr hrem
            have hsdiff := Finset.card_sdiff_of_subset hFI
            omega
      · simp only [hrem, ↓reduceDIte]
        have hFeq : F = I := by
          have hsdiff : I \ F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrem
          exact Finset.Subset.antisymm hFI (Finset.sdiff_eq_empty_iff_subset.mp hsdiff)
        refine ⟨le_rfl, le_rfl, hIC.trans hCD, fun x hx w hw => hFno x (hFeq ▸ hx) w hw, hJ, ?_⟩
        rw [hFeq] at hFcard
        omega

private lemma starTriple_step_mono {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (t : ℕ) :
    (starTriple G I t).1 ⊆ (starTriple G I (t + 1)).1 ∧
    (starTriple G I (t + 1)).2.1 ⊆ (starTriple G I t).2.1 ∧
    (starTriple G I (t + 1)).2.2 ⊆ (starTriple G I t).2.2 := by
  have ⟨hFI, hIC, _, _, _, _⟩ := starTriple_invariants G hI t
  rw [starTriple]
  dsimp only [starStep]
  by_cases hrem : (I \ (starTriple G I t).1).Nonempty
  · simp only [hrem, ↓reduceDIte]
    exact ⟨fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx),
      Finset.filter_subset _ _, Finset.filter_subset _ _⟩
  · simp only [hrem, ↓reduceDIte]
    exact ⟨hFI, hIC, le_rfl⟩

theorem starFingerprint_subset_core {V : Type*} [Fintype V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (t : ℕ) :
    starFingerprint G I t ⊆ I := by
  classical exact (starTriple_invariants G hI t).1

theorem core_subset_starInnerContainer {V : Type*} [Fintype V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (t : ℕ) :
    I ⊆ starInnerContainer G I t := by
  classical exact (starTriple_invariants G hI t).2.1

theorem starInnerContainer_subset_outer {V : Type*} [Fintype V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (t : ℕ) :
    starInnerContainer G I t ⊆ starOuterContainer G I t := by
  classical exact (starTriple_invariants G hI t).2.2.1

theorem starFingerprint_no_adj_outer {V : Type*} [Fintype V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (t : ℕ) :
    ∀ x ∈ starFingerprint G I t, ∀ w ∈ starOuterContainer G I t, ¬ G.Adj x w := by
  classical exact (starTriple_invariants G hI t).2.2.2.1

private lemma starOuterContainer_contains_nonnbr {V : Type*} [Fintype V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (t : ℕ) :
    ∀ v : V, (∀ u ∈ I, ¬ G.Adj u v) → v ∈ starOuterContainer G I t := by
  classical exact (starTriple_invariants G hI t).2.2.2.2.1

theorem indepSetStar_subset_starOuterContainer {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {I J : Finset V} (hIJ : IsIndepSetStar G I J) (t : ℕ) :
    I ∪ J ⊆ starOuterContainer G I t := by
  have h1 := (core_subset_starInnerContainer G hIJ.1 t).trans
    (starInnerContainer_subset_outer G hIJ.1 t)
  have h2 : J ⊆ starOuterContainer G I t := fun v hv =>
    starOuterContainer_contains_nonnbr G hIJ.1 t v fun u hu => hIJ.2.2 u hu v hv
  exact Finset.union_subset h1 h2

theorem card_starFingerprint {V : Type*} [Fintype V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (t : ℕ) :
    #(starFingerprint G I t) = min #I (2 * t) := by
  classical exact (starTriple_invariants G hI t).2.2.2.2.2

theorem starFingerprint_mono {V : Type*} [Fintype V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    starFingerprint G I t₁ ⊆ starFingerprint G I t₂ := by
  classical
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (starTriple_step_mono G hI _).1

theorem starInnerContainer_antitone {V : Type*} [Fintype V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    starInnerContainer G I t₂ ⊆ starInnerContainer G I t₁ := by
  classical
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (starTriple_step_mono G hI _).2.1.trans ih

theorem starOuterContainer_antitone {V : Type*} [Fintype V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    starOuterContainer G I t₂ ⊆ starOuterContainer G I t₁ := by
  classical
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (starTriple_step_mono G hI _).2.2.trans ih

theorem starContainers_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (I : Finset V) :
    starFingerprint G I 0 = ∅ ∧
    starInnerContainer G I 0 = Finset.univ ∧
    starOuterContainer G I 0 = Finset.univ :=
  ⟨rfl, rfl, rfl⟩

/-- Past `(#I + 1) / 2`, the extension (`main.tex:904`) sets `F_t = C_t = I`, and every vertex of
`C_t` has degree `0` into `D_t`. -/
theorem starContainers_terminal {V : Type*} [Fintype V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) {t : ℕ} (ht : (#I + 1) / 2 < t) :
    starFingerprint G I t = I ∧
    starInnerContainer G I t = I ∧
    ∀ v ∈ starInnerContainer G I t, gDegIn G (starOuterContainer G I t) v = 0 := by
  classical
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hFprev : starFingerprint G I t' = I := by
    have hsub := starFingerprint_subset_core G hI t'
    have hcard := card_starFingerprint G hI t'
    have hge : #I ≤ 2 * t' := by omega
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, min_eq_left hge])
  have hrem : ¬ (I \ (starTriple G I t').1).Nonempty := by
    change ¬ (I \ starFingerprint G I t').Nonempty
    rw [hFprev, Finset.sdiff_self]
    simp
  have hstep : starTriple G I (t' + 1) = (I, I, (starTriple G I t').2.2) := by
    change starStep G I (starTriple G I t') = _
    dsimp only [starStep]
    simp only [hrem, ↓reduceDIte]
  have hF : starFingerprint G I (t' + 1) = I := congrArg Prod.fst hstep
  have hC : starInnerContainer G I (t' + 1) = I := congrArg (fun p => p.2.1) hstep
  refine ⟨hF, hC, fun v hv => ?_⟩
  rw [gDegIn_eq_zero_iff]
  intro w hw
  rw [hC, ← hF] at hv
  exact starFingerprint_no_adj_outer G hI (t' + 1) v hv w hw

/-- **Proposition `prop:container-closure-queries` (`main.tex:924-936`)**: for every graph `G`,
independent set `I`, and step `t`, running Algorithm 2 on `F_t(I)` produces the exact same `t`-th
inner and outer containers `C_t` and `D_t`. -/
theorem starContainer_closure {V : Type*} [Fintype V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) (t : ℕ) :
    starInnerContainer G (starFingerprint G I t) t = starInnerContainer G I t ∧
    starOuterContainer G (starFingerprint G I t) t = starOuterContainer G I t := by
  classical
  set Ft := starFingerprint G I t
  by_cases hle : #I ≤ 2 * t
  · have hFeq : Ft = I := Finset.eq_of_subset_of_card_le (starFingerprint_subset_core G hI t)
      (by rw [card_starFingerprint G hI t, min_eq_left hle])
    rw [hFeq]
    exact ⟨rfl, rfl⟩
  · push Not at hle
    have hFt_card : #Ft = 2 * t := by
      rw [card_starFingerprint G hI t, min_eq_right hle.le]
    have hFt_sub : Ft ⊆ I := starFingerprint_subset_core G hI t
    have hprefix : ∀ s : ℕ, s ≤ t → starTriple G Ft s = starTriple G I s := by
      intro s
      induction s with
      | zero => intro _; rfl
      | succ s ih =>
          intro hst
          have hprev := ih (by omega)
          change starStep G Ft (starTriple G Ft s) = starStep G I (starTriple G I s)
          rw [hprev]
          dsimp only [starStep]
          set st := starTriple G I s
          set F := st.1
          set C := st.2.1
          set D := st.2.2
          have hFs_sub : F ⊆ Ft := starFingerprint_mono G hI (show s ≤ t by omega)
          have hFs_card : #F = 2 * s := by
            change #(starFingerprint G I s) = 2 * s
            rw [card_starFingerprint G hI s, min_eq_right (by omega)]
          have hremFt_card : #(Ft \ F) = 2 * t - 2 * s := by
            rw [Finset.card_sdiff_of_subset hFs_sub, hFt_card, hFs_card]
          have hremFt : (Ft \ F).Nonempty := Finset.card_pos.mp (by omega)
          have hremI : (I \ F).Nonempty := hremFt.mono (Finset.sdiff_subset_sdiff hFt_sub le_rfl)
          simp only [hremFt, hremI, ↓reduceDIte]
          set degC : V → ℕ := fun v => #(C.filter fun w => G.Adj v w)
          set degD : V → ℕ := fun v => #(D.filter fun w => G.Adj v w)
          set uI := argmaxBy (I \ F) hremI degC
          have hremI'_ne : ((I \ F).erase uI).Nonempty := by
            have h1 : #((I \ F).erase uI) = #(I \ F) - 1 :=
              Finset.card_erase_of_mem (argmaxBy_mem (I \ F) hremI degC)
            have h2 : #(I \ F) = #I - #F :=
              Finset.card_sdiff_of_subset (starFingerprint_subset_core G hI s)
            exact Finset.card_pos.mp (by omega)
          set vI := argmaxBy ((I \ F).erase uI) hremI'_ne degD
          have hFsucc_eq : starFingerprint G I (s + 1) = insert vI (insert uI F) := by
            change (starStep G I st).1 = _
            dsimp only [starStep]
            rw [show st.1 = F from rfl, show st.2.1 = C from rfl, show st.2.2 = D from rfl]
            simp only [hremI, ↓reduceDIte]
            change insert (if hrem' : ((I \ F).erase uI).Nonempty then
              argmaxBy ((I \ F).erase uI) hrem' degD else uI) (insert uI F) = _
            simp only [hremI'_ne, ↓reduceDIte]
            rfl
          have hFsucc_sub : starFingerprint G I (s + 1) ⊆ Ft := starFingerprint_mono G hI hst
          have huI_Ft : uI ∈ Ft \ F := by
            have hu_in : uI ∈ Ft := hFsucc_sub (hFsucc_eq ▸ Finset.mem_insert_of_mem
              (Finset.mem_insert_self _ _))
            exact Finset.mem_sdiff.mpr ⟨hu_in, (Finset.mem_sdiff.mp (argmaxBy_mem _ hremI _)).2⟩
          have hueq : argmaxBy (Ft \ F) hremFt degC = uI :=
            argmaxBy_eq_of_subset (Finset.sdiff_subset_sdiff hFt_sub le_rfl)
              hremI hremFt degC huI_Ft
          have hremFt'_ne : ((Ft \ F).erase uI).Nonempty := by
            have h1 := Finset.card_erase_of_mem huI_Ft
            exact Finset.card_pos.mp (by omega)
          have hvI_Ft : vI ∈ (Ft \ F).erase uI := by
            have hv_in : vI ∈ Ft := hFsucc_sub (hFsucc_eq ▸ Finset.mem_insert_self _ _)
            have hv_mem := argmaxBy_mem _ hremI'_ne degD
            exact Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hv_mem).1,
                Finset.mem_sdiff.mpr ⟨hv_in,
                  (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv_mem).2).2⟩⟩
          have hveq : argmaxBy ((Ft \ F).erase uI) hremFt'_ne degD = vI :=
            argmaxBy_eq_of_subset
              (Finset.erase_subset_erase uI (Finset.sdiff_subset_sdiff hFt_sub le_rfl))
              hremI'_ne hremFt'_ne degD hvI_Ft
          dsimp only [degC] at hueq
          dsimp only [degD, vI] at hveq
          simp only [hueq, hremFt'_ne, hremI'_ne, ↓reduceDIte, hveq]
    have hfinal := hprefix t le_rfl
    exact ⟨congrArg (fun p => p.2.1) hfinal, congrArg (fun p => p.2.2) hfinal⟩

/-- Key one-step removal interface of Algorithm 2 at any genuine step `2 * t < #I`:
there exist `u, v ∈ F_{t+1}` such that:
1. every `w ∈ C_{t+1}` satisfies `gDegIn G C_t w ≤ gDegIn G C_t u`,
2. every `w ∈ C_{t+1}` with `w ≠ u` satisfies `gDegIn G D_t w ≤ gDegIn G D_t v`,
3. `D_{t+1}` removes every neighbor of `u` or `v` from `D_t`, and
4. `C_{t+1}` removes every neighbor of `u` or `v` and every `w` with
   `gDegIn G C_t w > gDegIn G C_t u` from `C_t`. -/
theorem starStep_witness {V : Type*} [Fintype V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) {t : ℕ} (ht : 2 * t < #I) :
    ∃ u v : V,
      u ∈ starFingerprint G I (t + 1) ∧ v ∈ starFingerprint G I (t + 1) ∧
      (∀ w ∈ starInnerContainer G I (t + 1),
        gDegIn G (starInnerContainer G I t) w ≤ gDegIn G (starInnerContainer G I t) u) ∧
      (∀ w ∈ starInnerContainer G I (t + 1), w ≠ u →
        gDegIn G (starOuterContainer G I t) w ≤ gDegIn G (starOuterContainer G I t) v) ∧
      (∀ w ∈ starOuterContainer G I (t + 1), ¬ G.Adj u w ∧ ¬ G.Adj v w) ∧
      (∀ w ∈ starInnerContainer G I t,
        (G.Adj u w ∨ G.Adj v w ∨
          gDegIn G (starInnerContainer G I t) u < gDegIn G (starInnerContainer G I t) w) →
        w ∉ starInnerContainer G I (t + 1)) := by
  classical
  have hFcard := card_starFingerprint G hI t
  have hFI := starFingerprint_subset_core G hI t
  have hrem : (I \ (starTriple G I t).1).Nonempty := by
    change (I \ starFingerprint G I t).Nonempty
    have hs := Finset.card_sdiff_of_subset hFI
    exact Finset.card_pos.mp (by omega)
  set st := starTriple G I t
  set C := st.2.1
  set D := st.2.2
  set degC : V → ℕ := fun v => #(C.filter fun w => G.Adj v w)
  set degD : V → ℕ := fun v => #(D.filter fun w => G.Adj v w)
  set u := argmaxBy (I \ st.1) hrem degC
  set rem' := (I \ st.1).erase u
  set v := if hrem' : rem'.Nonempty then argmaxBy rem' hrem' degD else u
  have hstep : starTriple G I (t + 1) =
      (insert v (insert u st.1),
        C.filter (fun w =>
          ¬ G.Adj u w ∧ ¬ G.Adj v w ∧ degC w ≤ degC u ∧ (w = u ∨ degD w ≤ degD v)),
        D.filter (fun w => ¬ G.Adj u w ∧ ¬ G.Adj v w)) := by
    change starStep G I st = _
    dsimp only [starStep]
    simp only [hrem, ↓reduceDIte]
    rfl
  have hF' : starFingerprint G I (t + 1) = insert v (insert u st.1) := congrArg Prod.fst hstep
  have hC' : starInnerContainer G I (t + 1) =
      C.filter (fun w =>
        ¬ G.Adj u w ∧ ¬ G.Adj v w ∧ degC w ≤ degC u ∧ (w = u ∨ degD w ≤ degD v)) :=
    congrArg (fun p => p.2.1) hstep
  have hD' : starOuterContainer G I (t + 1) =
      D.filter (fun w => ¬ G.Adj u w ∧ ¬ G.Adj v w) :=
    congrArg (fun p => p.2.2) hstep
  refine ⟨u, v, by rw [hF']; simp, by rw [hF']; simp, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [hC', Finset.mem_filter] at hw
    change gDegIn G C w ≤ gDegIn G C u
    rw [gDegIn_eq_card, gDegIn_eq_card]
    exact hw.2.2.2.1
  · intro w hw hne
    rw [hC', Finset.mem_filter] at hw
    change gDegIn G D w ≤ gDegIn G D v
    rw [gDegIn_eq_card, gDegIn_eq_card]
    exact hw.2.2.2.2.resolve_left hne
  · intro w hw
    rw [hD', Finset.mem_filter] at hw
    exact hw.2
  · intro w _ hbad hw'
    rw [hC', Finset.mem_filter] at hw'
    rcases hbad with hadj | hadj | hgt
    · exact hw'.2.1 hadj
    · exact hw'.2.2.1 hadj
    · change gDegIn G C u < gDegIn G C w at hgt
      rw [gDegIn_eq_card, gDegIn_eq_card] at hgt
      have hle : #(C.filter fun x => G.Adj w x) ≤ #(C.filter fun x => G.Adj u x) := hw'.2.2.2.1
      omega

end StarContainerAlg

end Papers.arxiv_2403_18777
