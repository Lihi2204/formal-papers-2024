module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajitesh Srivastava, Shang-Hua Teng,
   "Overcoming Non-Submodularity: Towards Constant Approximation for Network Immunization",
   arXiv:2410.19205, https://arxiv.org/abs/2410.19205. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19205.Defs
public import CslibFrontier.GameTheory.Network.InfluenceModels
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sound Model Reductions and Quantitative Identities (Section 4 & Appendix A.3)

This module formalizes the mathematically sound model reductions, structural equivalences, and
closed-form identities from Section 4 and Appendix A.3 of arXiv:2410.19205 (omitting the
downstream approximation-ratio claims that rely on the refuted Lemma `lem:critcal_subset` and
Theorem `thm:gen-immunization`):

1. **All-or-Nothing Vaccine Acceptance** (§4.1, `main.tex:714-715`):
   * `allOrNothingGroup`, `allOrNothing_singleton_obj_eq`.
2. **Leaky Immunity & Time-Layered Graph** (§4.1, `main.tex:724-728`, Fig. 4):
   * Reuses `Cslib.GameTheory.Network.timeLayeredDigraph` and `seedLayer0`.
   * `leakyGroup` and `leakyGroup_immune_prob_eq` (marginal immunity probability `(1 - ε)^τ` at
     layer `τ`).
   * `leakySinkDigraph` and `leakySink_saved_iff_forall_layer` (auxiliary sink `u'` is saved iff
     `u^{(τ)}` is saved across all layers `τ`).
3. **Link Immunization via Edge Subdivision** (§4.1, `main.tex:740-744`):
   * `subdivideDigraph`, `subdivideIC`, `linkSubdivision_totalDegree_eq_two`,
     `linkSubdivision_reach_iff`, `linkEffectiveDegree_eq_div`, and `approxFactor_one_bounds`
     (`0.44 < 1 - exp(-φ(1)) < 0.45`).
4. **SIR Effective-Degree Geometric Series** (§4.1 `main.tex:735`, App. A.3.1 `main.tex:864-890`):
   * `sir_effectiveDegree_tsum` and `sir_literal_typo_ne` (documenting the sign typo `1 - λ` in
     `main.tex:887, 890` vs. `1 + λ` in `main.tex:735`).
5. **Multiset Extension** (§4.2, `main.tex:746-758`):
   * `multiset_allOrNothing_obj_eq` (`1 - (1 - q)^l` acceptance probability across `l` independent
     copies).
6. **Household Covering Monotonicity & Limit Bounds** (Appendix A.3.2, `main.tex:929-935`):
   * `household_opt_ge_node_opt` (`π(ℋ*_k) ≥ π(S*)`) and `household_limit_bounds` (`1 - e^{-1/a}`
     for `a = 2, 3, 4`).
-/

open Cslib.GameTheory.Network

namespace Papers.arxiv_2410_19205

public section

/-! ## Section 4.1: All-or-Nothing Vaccine Acceptance -/

section AllOrNothing

/-- All-or-nothing immunization group `({u}, q)` (`main.tex:715`): node `u` is immunized with
probability `q` and unimmunized with probability `1 - q`. -/
noncomputable def allOrNothingGroup {V : Type*} [DecidableEq V] [Fintype V]
    (u : V) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : ImmunizationGroup V where
  nodes := {u}
  prob A := if A = {u} then q else if A = ∅ then 1 - q else 0
  prob_nonneg A := by split_ifs <;> linarith
  prob_eq_zero_of_not_subset A hnot := by
    have h1 : A ≠ {u} := fun hEq ↦ hnot (hEq ▸ Finset.Subset.rfl)
    have h2 : A ≠ ∅ := fun hEq ↦ hnot (hEq ▸ Finset.empty_subset _)
    simp [h1, h2]
  sum_prob := by
    have hne : ({u} : Finset V) ≠ ∅ := Finset.singleton_ne_empty u
    let f : Finset V → ℝ := fun A ↦ if A = {u} then q else if A = ∅ then 1 - q else 0
    have hrem : ∑ A ∈ Finset.univ.erase ({u} : Finset V), f A = 1 - q := by
      rw [Finset.sum_eq_single ∅]
      · simp [f, hne.symm]
      · intro A hA hA0
        have hAu : A ≠ {u} := (Finset.mem_erase.mp hA).1
        simp [f, hAu, hA0]
      · intro hnot
        exact False.elim (hnot (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩))
    have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ ({u} : Finset V))
    have hval : f {u} = q := by simp [f]
    change ∑ A : Finset V, f A = 1
    linarith

/-- Evaluating `groupImmunizationObj` on a single all-or-nothing group `{j}` with
`g j = allOrNothingGroup u q` yields `q · π({u})` (`main.tex:715`). -/
theorem allOrNothing_singleton_obj_eq {V ι : Type*} [DecidableEq V] [Fintype V]
    [DecidableEq ι] [Fintype ι] {G : Digraph V} (IC : IndependentCascadeModel G) (a : V → ℝ)
    (I : Finset V) (g : ι → ImmunizationGroup V) (j : ι) (u : V) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hgj : g j = allOrNothingGroup u q hq0 hq1) :
    groupImmunizationObj IC a I g {j} = q * immunizationObj IC a I {u} := by
  classical
  rw [groupImmunizationObj_eq_sum]
  -- Marginalize over `A j` by factoring the sum over `A : ι → Finset V` into `A j` and `A|_{≠ j}`.
  have hbi : ∀ A : ι → Finset V, ({j} : Finset ι).biUnion A = A j := by
    intro A; simp
  simp_rw [hbi]
  have hfactor : ∀ S : Finset V,
      ∑ A ∈ Finset.univ.filter (fun A : ι → Finset V ↦ A j = S), groupAcceptWeight g A =
        (g j).prob S := by
    intro S
    let e : {A : ι → Finset V // A j = S} ≃ ({i : ι // i ≠ j} → Finset V) :=
      { toFun := fun A i ↦ A.1 i.1
        invFun := fun B ↦ ⟨fun i ↦ if h : i = j then S else B ⟨i, h⟩, by simp⟩
        left_inv := fun A ↦ Subtype.ext (funext fun i ↦ by
          by_cases h : i = j
          · subst h; simp [A.2]
          · simp [h])
        right_inv := fun B ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi] }
    have hsub_eq : ∑ A ∈ Finset.univ.filter (fun A : ι → Finset V ↦ A j = S),
        groupAcceptWeight g A =
        ∑ A : {A : ι → Finset V // A j = S}, groupAcceptWeight g A.1 :=
      Finset.sum_subtype (Finset.univ.filter fun A : ι → Finset V ↦ A j = S)
        (fun A ↦ by simp) (fun A ↦ groupAcceptWeight g A)
    rw [hsub_eq]
    rw [Fintype.sum_equiv e _ (fun B ↦ groupAcceptWeight g (e.symm B).1) (fun A ↦ by simp)]
    have hprod_eq : ∀ B : {i : ι // i ≠ j} → Finset V,
        groupAcceptWeight g (e.symm B).1 =
          (g j).prob S * ∏ i : {i : ι // i ≠ j}, (g i.1).prob (B i) := by
      intro B
      rw [groupAcceptWeight_eq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hjv : (e.symm B).1 j = S := (e.symm B).2
      rw [hjv]
      congr 1
      rw [Finset.prod_subtype (p := fun i : ι ↦ i ≠ j) (Finset.univ.erase j) (fun i ↦ by simp)]
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
      dsimp only [e, Equiv.coe_fn_symm_mk]
      simp [hi]
    simp_rw [hprod_eq, ← Finset.mul_sum, ← Fintype.prod_sum]
    have h1 : ∏ i : {i : ι // i ≠ j}, ∑ A : Finset V, (g i.1).prob A = 1 :=
      Finset.prod_eq_one fun i _ ↦ (g i.1).sum_prob
    rw [h1, mul_one]
  have hpart : ∑ A : ι → Finset V, groupAcceptWeight g A * immunizationObj IC a I (A j) =
      ∑ S : Finset V,
        (∑ A ∈ Finset.univ.filter (fun A : ι → Finset V ↦ A j = S), groupAcceptWeight g A) *
          immunizationObj IC a I S := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun A : ι → Finset V ↦ A j)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [(Finset.mem_filter.mp hA).2]
  rw [hpart]
  simp_rw [hfactor, hgj]
  rw [Finset.sum_eq_single ({u} : Finset V)]
  · simp [allOrNothingGroup]
  · intro S _ hne
    by_cases hS0 : S = ∅
    · subst hS0; simp [immunizationObj_empty]
    · simp [allOrNothingGroup, hne, hS0]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

end AllOrNothing

/-! ## Section 4.1: Leaky Immunity and Time-Layered Graph Reduction -/

section LeakyImmunity

/-- Immunized layer prefix `{u^{(0)}, ..., u^{(k)}}` for node `u` in `V × Fin (T + 1)`. -/
def leakyPrefix {V : Type*} [DecidableEq V] [Fintype V] (u : V) (T : ℕ) (k : Fin (T + 1)) :
    Finset (V × Fin (T + 1)) :=
  Finset.univ.filter fun x ↦ x.1 = u ∧ x.2 ≤ k

/-- Injectivity of `leakyPrefix u T`: distinct stopping layers yield distinct prefix sets. -/
theorem leakyPrefix_injective {V : Type*} [DecidableEq V] [Fintype V] (u : V) (T : ℕ) :
    Function.Injective (leakyPrefix u T) := by
  intro k₁ k₂ hEq
  have h1 : (u, k₁) ∈ leakyPrefix u T k₂ := by
    rw [← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, le_rfl⟩
  have h2 : (u, k₂) ∈ leakyPrefix u T k₁ := by
    rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, le_rfl⟩
  exact le_antisymm (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2

/-- Stopping-time probability for waning rate `ε ∈ [0, 1]` over horizon `T`:
probability `(1 - ε)^k · ε` of waning right after layer `k < T`, and `(1 - ε)^T` of remaining
immune through layer `T`. -/
@[expose] def leakyStopProb (T : ℕ) (eps : ℝ) (k : Fin (T + 1)) : ℝ :=
  if (k : ℕ) < T then (1 - eps) ^ (k : ℕ) * eps else (1 - eps) ^ T

/-- Tail sum of `leakyStopProb`: the probability of staying immune at least through layer `τ`
equals `(1 - ε)^τ` (`main.tex:725`). -/
theorem sum_leakyStopProb_ge (T : ℕ) (eps : ℝ) (τ : Fin (T + 1)) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ τ ≤ k), leakyStopProb T eps k =
      (1 - eps) ^ (τ : ℕ) := by
  -- Reindex by `m : ℕ` with `τ.1 ≤ m ≤ T`.
  have hbij : ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ τ ≤ k), leakyStopProb T eps k =
      ∑ m ∈ Finset.Icc (τ : ℕ) T,
        if m < T then (1 - eps) ^ m * eps else (1 - eps) ^ T := by
    refine Finset.sum_bij (fun k _ ↦ (k : ℕ)) ?_ ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hk).2, Nat.lt_succ_iff.mp k.2⟩
    · intro k₁ _ k₂ _ hEq; exact Fin.ext hEq
    · intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
      exact ⟨⟨m, Nat.lt_succ_of_le h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    · intro k _; rfl
  rw [hbij]
  -- Prove `∀ a ≤ T, ∑ m ∈ Icc a T, ... = (1 - eps)^a` by downward induction on `d = T - a`.
  have haux : ∀ d a : ℕ, a + d = T →
      ∑ m ∈ Finset.Icc a T, (if m < T then (1 - eps) ^ m * eps else (1 - eps) ^ T) =
        (1 - eps) ^ a := by
    intro d
    induction d with
    | zero =>
      intro a ha; subst ha
      simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton, lt_self_iff_false, ↓reduceIte]
    | succ d' ih =>
      intro a ha
      have hlt : a < T := by omega
      have hsplit : Finset.Icc a T = insert a (Finset.Icc (a + 1) T) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : a ∉ Finset.Icc (a + 1) T := by simp
      rw [hsplit, Finset.sum_insert hnot, ih (a + 1) (by omega)]
      simp only [hlt, ↓reduceIte, pow_succ]
      ring
  exact haux (T - τ.1) τ.1 (Nat.add_sub_of_le (Nat.lt_succ_iff.mp τ.2))

/-- Leaky-immunity immunization group `({u^{(0)}, ..., u^{(T)}}, P_u)` (`main.tex:725-726`). -/
noncomputable def leakyGroup {V : Type*} [DecidableEq V] [Fintype V] (u : V) (T : ℕ) (eps : ℝ)
    (h0 : 0 ≤ eps) (h1 : eps ≤ 1) : ImmunizationGroup (V × Fin (T + 1)) where
  nodes := Finset.univ.filter fun x ↦ x.1 = u
  prob A := by
    classical
    exact if h : ∃ k : Fin (T + 1), A = leakyPrefix u T k then leakyStopProb T eps h.choose else 0
  prob_nonneg A := by
    classical
    split_ifs with h
    · unfold leakyStopProb
      split_ifs
      · exact mul_nonneg (pow_nonneg (by linarith) _) h0
      · exact pow_nonneg (by linarith) _
    · exact le_rfl
  prob_eq_zero_of_not_subset A hnot := by
    classical
    split_ifs with h
    · exfalso; rcases h with ⟨k, rfl⟩
      refine hnot fun x hx ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
    · rfl
  sum_prob := by
    classical
    have hsum_img : ∑ A : Finset (V × Fin (T + 1)),
        (if h : ∃ k : Fin (T + 1), A = leakyPrefix u T k then
          leakyStopProb T eps h.choose else 0) =
        ∑ k : Fin (T + 1), leakyStopProb T eps k := by
      have hsub : Finset.univ.image (leakyPrefix u T) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun _ _ _ _ hEq ↦ leakyPrefix_injective u T hEq)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hex : ∃ k' : Fin (T + 1), leakyPrefix u T k = leakyPrefix u T k' := ⟨k, rfl⟩
        simp only [hex, ↓reduceDIte]
        have hkEq : hex.choose = k := (leakyPrefix_injective u T hex.choose_spec).symm
        rw [hkEq]
      · intro A _ hnot
        have hnex : ¬ ∃ k : Fin (T + 1), A = leakyPrefix u T k := by
          rintro ⟨k, rfl⟩; exact hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
        simp [hnex]
    rw [hsum_img]
    have h0_le : Finset.univ =
        Finset.univ.filter (fun k : Fin (T + 1) ↦ (0 : Fin (T + 1)) ≤ k) := by
      ext k; simp
    rw [h0_le, sum_leakyStopProb_ge T eps 0]
    simp

/-- Marginal probability that node `u` remains immune at layer `τ` under `leakyGroup u T eps`
equals `(1 - ε)^τ` (`main.tex:725`). -/
theorem leakyGroup_immune_prob_eq {V : Type*} [DecidableEq V] [Fintype V] (u : V) (T : ℕ)
    (eps : ℝ) (h0 : 0 ≤ eps) (h1 : eps ≤ 1) (τ : Fin (T + 1)) :
    ∑ A : Finset (V × Fin (T + 1)),
        (if (u, τ) ∈ A then (leakyGroup u T eps h0 h1).prob A else 0) =
      (1 - eps) ^ (τ : ℕ) := by
  classical
  have hsub : (Finset.univ.filter fun k : Fin (T + 1) ↦ τ ≤ k).image (leakyPrefix u T) ⊆
      Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ hEq ↦ leakyPrefix_injective u T hEq)]
    have hcongr : ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ τ ≤ k),
        (if (u, τ) ∈ leakyPrefix u T k then (leakyGroup u T eps h0 h1).prob (leakyPrefix u T k)
          else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (T + 1) ↦ τ ≤ k), leakyStopProb T eps k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hmem : (u, τ) ∈ leakyPrefix u T k :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_filter.mp hk).2⟩
      have hex : ∃ k' : Fin (T + 1), leakyPrefix u T k = leakyPrefix u T k' := ⟨k, rfl⟩
      have hkEq : hex.choose = k := (leakyPrefix_injective u T hex.choose_spec).symm
      simp only [hmem, ↓reduceIte, leakyGroup, hex, ↓reduceDIte, hkEq]
    rw [hcongr, sum_leakyStopProb_ge]
  · intro A _ hnot
    by_cases hmem : (u, τ) ∈ A
    · simp only [hmem, ↓reduceIte, leakyGroup]
      split_ifs with hex
      · exfalso
        have hk := hex.choose_spec
        rw [hk] at hmem
        have hle : τ ≤ hex.choose := (Finset.mem_filter.mp hmem).2.2
        exact hnot (Finset.mem_image.mpr
          ⟨hex.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, hk.symm⟩)
      · rfl
    · simp [hmem]

/-- Auxiliary-sink layered digraph (`main.tex:728`): extends
`Cslib.GameTheory.Network.timeLayeredDigraph G T` with one auxiliary sink `Sum.inr u` per node
`u ∈ V` and edges `Sum.inl (u, τ) → Sum.inr u` for all layers `τ`. -/
@[expose] def leakySinkDigraph {V : Type*} (G : Digraph V) (T : ℕ) :
    Digraph ((V × Fin (T + 1)) ⊕ V) where
  Adj x y :=
    (∃ a b : V × Fin (T + 1),
      x = Sum.inl a ∧ y = Sum.inl b ∧ (timeLayeredDigraph G T).toDigraph.Adj a b) ∨
    (∃ (u : V) (τ : Fin (T + 1)), x = Sum.inl (u, τ) ∧ y = Sum.inr u)

/-- Layer-0 initial seed set embedded into `(V × Fin (T + 1)) ⊕ V` via `Cslib`'s `seedLayer0`. -/
@[expose] def leakySinkSeeds {V : Type*} [DecidableEq V] (T : ℕ) (I : Finset V) :
    Finset ((V × Fin (T + 1)) ⊕ V) :=
  (seedLayer0 T I).image Sum.inl

/-- Interval-saving equivalence (`main.tex:728`): in any live subgraph `H ≤ leakySinkDigraph G T`
where all deterministic sink edges `(Sum.inl (u, τ), Sum.inr u)` are live, and for any immunized
set `S` of layered nodes (`∀ v, Sum.inr v ∉ S`), auxiliary sink `Sum.inr u` is saved by `S` iff
some layer copy `(u, τ)` is reachable without immunization AND every layer copy `(u, τ)` is
blocked after immunizing `S`. -/
theorem leakySink_saved_iff_forall_layer {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} {T : ℕ} {H : Digraph ((V × Fin (T + 1)) ⊕ V)}
    (hle : H ≤ leakySinkDigraph G T)
    (hsink : ∀ (u : V) (τ : Fin (T + 1)), H.Adj (Sum.inl (u, τ)) (Sum.inr u))
    (I : Finset V) {S : Finset ((V × Fin (T + 1)) ⊕ V)} (hS : ∀ v : V, Sum.inr v ∉ S) (u : V) :
    Sum.inr u ∈ savedNodes H (leakySinkSeeds T I) S ↔
      (∃ τ : Fin (T + 1), Sum.inl (u, τ) ∈ liveReachable H (leakySinkSeeds T I)) ∧
      (∀ τ : Fin (T + 1), Sum.inl (u, τ) ∉ survivingNodes H (leakySinkSeeds T I) S) := by
  have hsurv_sink : ∀ {U : Finset ((V × Fin (T + 1)) ⊕ V)}, (∀ v : V, Sum.inr v ∉ U) →
      (Sum.inr u ∈ survivingNodes H (leakySinkSeeds T I) U ↔
        ∃ τ : Fin (T + 1), Sum.inl (u, τ) ∈ survivingNodes H (leakySinkSeeds T I) U) := by
    intro U hU
    constructor
    · intro hsurv
      rcases mem_survivingNodes.mp hsurv with ⟨s, hs, hp⟩
      rcases Relation.ReflTransGen.cases_tail hp with heq | ⟨b, hpb, hstep⟩
      · rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hs).1 with ⟨_, _, hbad⟩
        rw [← heq] at hbad; cases hbad
      · rcases hle hstep.1 with ⟨_, _, _, h2, _⟩ | ⟨u', τ, rfl, h2⟩
        · cases h2
        · injection h2 with hu'; subst hu'
          exact ⟨τ, mem_survivingNodes.mpr ⟨s, hs, hpb⟩⟩
    · rintro ⟨τ, hsurv⟩
      rcases mem_survivingNodes.mp hsurv with ⟨s, hs, hp⟩
      have hnotU : Sum.inl (u, τ) ∉ U := by
        cases hp with
        | refl => exact (Finset.mem_sdiff.mp hs).2
        | tail _ hstep => exact hstep.2.2
      exact mem_survivingNodes.mpr ⟨s, hs, hp.tail ⟨hsink u τ, hnotU, hU u⟩⟩
  rw [mem_savedNodes, ← survivingNodes_empty, hsurv_sink (fun _ ↦ Finset.notMem_empty _),
    hsurv_sink hS]
  simp only [survivingNodes_empty, not_exists]

end LeakyImmunity

/-! ## Section 4.1: Link Immunization via Edge Subdivision -/

section LinkImmunization

/-- Edge-subdivided digraph (`main.tex:741-743`): each edge `(u, v)` of `G` is split by an
inserted node `Sum.inr (u, v)` with directed edges `Sum.inl u → Sum.inr (u, v) → Sum.inl v`. -/
@[expose] def subdivideDigraph {V : Type*} (G : Digraph V) : Digraph (V ⊕ (V × V)) where
  Adj x y :=
    (∃ u v : V, G.Adj u v ∧ x = Sum.inl u ∧ y = Sum.inr (u, v)) ∨
    (∃ u v : V, G.Adj u v ∧ x = Sum.inr (u, v) ∧ y = Sum.inl v)

/-- Independent Cascade model on `subdivideDigraph G` (`main.tex:743`):
`p_{u, w_{u,v}} = p_{u, v}` and `p_{w_{u,v}, v} = 1`. -/
noncomputable def subdivideIC {V : Type*} [DecidableEq V] {G : Digraph V}
    (IC : IndependentCascadeModel G) : IndependentCascadeModel (subdivideDigraph G) where
  edgeProb x y := by
    classical
    exact match x, y with
      | Sum.inl u, Sum.inr e => if G.Adj u e.2 ∧ e.1 = u then IC.edgeProb u e.2 else 0
      | Sum.inr e, Sum.inl v => if G.Adj e.1 v ∧ e.2 = v then 1 else 0
      | _, _ => 0
  edgeProb_nonneg x y := by
    classical
    cases x <;> cases y <;> dsimp only
    · exact le_rfl
    · split_ifs
      · exact IC.edgeProb_nonneg _ _
      · exact le_rfl
    · split_ifs <;> linarith
    · exact le_rfl
  edgeProb_le_one x y := by
    classical
    cases x <;> cases y <;> dsimp only
    · linarith
    · split_ifs
      · exact IC.edgeProb_le_one _ _
      · linarith
    · split_ifs <;> linarith
    · linarith
  edgeProb_eq_zero_of_not_adj x y hnot := by
    classical
    cases x with
    | inl u =>
      cases y with
      | inl _ => rfl
      | inr e =>
        rcases e with ⟨a, b⟩
        dsimp only
        split_ifs with h
        · exfalso; exact hnot (Or.inl ⟨u, b, h.1, rfl, by rw [h.2]⟩)
        · rfl
    | inr e =>
      rcases e with ⟨a, b⟩
      cases y with
      | inl v =>
        dsimp only
        split_ifs with h
        · exfalso; exact hnot (Or.inr ⟨a, v, h.1, by rw [h.2], rfl⟩)
        · rfl
      | inr _ => rfl

/-- Every inserted edge-node `Sum.inr (u, v)` for an edge `G.Adj u v` has exact total degree `2`
in `subdivideDigraph G` (`main.tex:743`). -/
theorem linkSubdivision_totalDegree_eq_two {V : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} {u v : V} (hadj : G.Adj u v) :
    totalDegree (subdivideDigraph G) (Sum.inr (u, v)) = 2 := by
  classical
  rw [totalDegree_eq_card]
  have heq : incidentEdges (subdivideDigraph G) (Sum.inr (u, v)) =
      {(Sum.inl u, Sum.inr (u, v)), (Sum.inr (u, v), Sum.inl v)} := by
    ext e
    simp only [mem_incidentEdges, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hA, h1 | h2⟩
      · rcases hA with ⟨_, _, _, h1', _⟩ | ⟨a, b, _, h1', h2'⟩
        · have := h1'.symm.trans h1; cases this
        · have hab : (a, b) = (u, v) := by have := h1'.symm.trans h1; injection this
          rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
          exact Or.inr (Prod.ext h1' h2')
      · rcases hA with ⟨a, b, _, h1', h2'⟩ | ⟨_, _, _, _, h2'⟩
        · have hab : (a, b) = (u, v) := by have := h2'.symm.trans h2; injection this
          rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
          exact Or.inl (Prod.ext h1' h2')
        · have := h2'.symm.trans h2; cases this
    · rintro (rfl | rfl)
      · exact ⟨Or.inl ⟨u, v, hadj, rfl, rfl⟩, Or.inr rfl⟩
      · exact ⟨Or.inr ⟨u, v, hadj, rfl, rfl⟩, Or.inl rfl⟩
  rw [heq, Finset.card_pair]
  intro hEq
  cases (Prod.mk.inj hEq).1

/-- Exact reachability equivalence under edge subdivision (`main.tex:741-743`):
for any live subgraph `H ≤ G`, let `H_sub` be the subdivided live graph (with all second-half
edges `Sum.inr (a, b) → Sum.inl b` live). Removing inserted nodes `E_rem.image Sum.inr` in
`H_sub` disconnects `Sum.inl t` from `I.image Sum.inl` iff removing edges `E_rem` from `H`
disconnects `t` from `I`. -/
theorem linkSubdivision_reach_iff {V : Type*} [DecidableEq V] [Fintype V]
    {G H : Digraph V} (I : Finset V) (E_rem : Finset (V × V)) (t : V) :
    let H_sub : Digraph (V ⊕ (V × V)) :=
      ⟨fun x y ↦
        (∃ a b : V, H.Adj a b ∧ x = Sum.inl a ∧ y = Sum.inr (a, b)) ∨
        (∃ a b : V, G.Adj a b ∧ x = Sum.inr (a, b) ∧ y = Sum.inl b)⟩
    let H_del : Digraph V := ⟨fun a b ↦ H.Adj a b ∧ G.Adj a b ∧ (a, b) ∉ E_rem⟩
    Sum.inl t ∈ survivingNodes H_sub (I.image Sum.inl) (E_rem.image Sum.inr) ↔
      t ∈ liveReachable H_del I := by
  intro H_sub H_del
  rw [← survivingNodes_empty]
  constructor
  · intro hsurv
    rcases mem_survivingNodes.mp hsurv with ⟨s, hs, hp⟩
    rcases Finset.mem_image.mp (Finset.mem_sdiff.mp hs).1 with ⟨s₀, hs₀, rfl⟩
    have hproj : ∀ {y : V ⊕ (V × V)},
        Relation.ReflTransGen (removeNodes H_sub (E_rem.image Sum.inr)).Adj (Sum.inl s₀) y →
        (∀ v : V, y = Sum.inl v → Relation.ReflTransGen (removeNodes H_del ∅).Adj s₀ v) ∧
        (∀ a b : V, y = Sum.inr (a, b) →
          Relation.ReflTransGen (removeNodes H_del ∅).Adj s₀ a ∧ H.Adj a b ∧ (a, b) ∉ E_rem) := by
      intro y hpy
      induction hpy with
      | refl =>
        exact ⟨fun v hv ↦ by injection hv with h; subst h; exact .refl,
          fun _ _ hbad ↦ by cases hbad⟩
      | @tail x z _ hxz ih =>
        constructor
        · intro v hv; subst hv
          rcases hxz.1 with ⟨_, _, _, _, hbad⟩ | ⟨a, b, hG, rfl, hv'⟩
          · cases hbad
          · injection hv' with hb; subst hb
            rcases ih.2 a v rfl with ⟨hpa, hH, hnotE⟩
            exact hpa.tail ⟨⟨hH, hG, hnotE⟩, Finset.notMem_empty _, Finset.notMem_empty _⟩
        · intro a b hab; subst hab
          rcases hxz.1 with ⟨a', b', hH, rfl, hab'⟩ | ⟨_, _, _, _, hbad⟩
          · injection hab' with hpair
            rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
            have hnotE : (a, b) ∉ E_rem := fun hmem ↦
              hxz.2.2 (Finset.mem_image.mpr ⟨(a, b), hmem, rfl⟩)
            exact ⟨ih.1 a rfl, hH, hnotE⟩
          · cases hbad
    exact mem_survivingNodes.mpr
      ⟨s₀, Finset.mem_sdiff.mpr ⟨hs₀, Finset.notMem_empty _⟩, (hproj hp).1 t rfl⟩
  · intro hsurv
    rcases mem_survivingNodes.mp hsurv with ⟨s₀, hs₀, hp⟩
    have hs_mem : Sum.inl s₀ ∈ I.image Sum.inl \ E_rem.image Sum.inr := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨s₀, (Finset.mem_sdiff.mp hs₀).1, rfl⟩, ?_⟩
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨_, _, hbad⟩; cases hbad
    refine mem_survivingNodes.mpr ⟨Sum.inl s₀, hs_mem, ?_⟩
    clear hsurv hs₀ hs_mem
    induction hp with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      rcases hab.1 with ⟨hH, hG, hnotE⟩
      have ha_not : Sum.inl a ∉ E_rem.image Sum.inr := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨_, _, hbad⟩; cases hbad
      have hb_not : Sum.inl b ∉ E_rem.image Sum.inr := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨_, _, hbad⟩; cases hbad
      have he_not : (Sum.inr (a, b) : V ⊕ (V × V)) ∉ E_rem.image Sum.inr := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨e, he, hEq⟩
        injection hEq with hEq'; exact hnotE (hEq' ▸ he)
      exact (ih.tail ⟨Or.inl ⟨a, b, hH, rfl, rfl⟩, ha_not, he_not⟩).tail
        ⟨Or.inr ⟨a, b, hG, rfl, rfl⟩, he_not, hb_not⟩

/-- Link effective degree identity (`main.tex:743`): `(1 - p)⁻¹ - 1 = p / (1 - p)`. -/
theorem linkEffectiveDegree_eq_div {p : ℝ} (hp : p < 1) :
    (1 - p)⁻¹ - 1 = p / (1 - p) := by
  have hne : 1 - p ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- Numerical evaluation of `approxFactor 1 = 1 - exp(-φ(1))` (`main.tex:743`: at `p ≤ 0.5`,
`λ = p / (1 - p) ≤ 1`, where `1 - exp(-φ(1)) ≈ 0.4412 ∈ (0.44, 0.45)`). -/
theorem approxFactor_one_bounds :
    (44 / 100 : ℝ) < approxFactor 1 ∧ approxFactor 1 < (45 / 100 : ℝ) := by
  rw [approxFactor_eq_one_sub_exp, phi_eq_div]
  have he1_gt : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he1_lt : Real.exp 1 < (2.71829 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hphi_gt : (5819 / 10000 : ℝ) < 1 / (Real.exp 1 - 1) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hphi_lt : 1 / (Real.exp 1 - 1) < (5820 / 10000 : ℝ) := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  -- Upper bound on `exp(-5819/10000)` via `∑_{k < 5} x^k / k! ≤ exp x` for `x > 0`:
  have hexp_upper : Real.exp (-(1 / (Real.exp 1 - 1))) < 56 / 100 := by
    have h1 : Real.exp (-(1 / (Real.exp 1 - 1))) < Real.exp (-(5819 / 10000 : ℝ)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hpos : (0 : ℝ) < 5819 / 10000 := by norm_num
    have hsum := Real.sum_le_exp_of_nonneg hpos.le 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hsum
    norm_num [Nat.factorial] at hsum
    have hge : (100 / 56 : ℝ) < Real.exp (5819 / 10000 : ℝ) :=
      lt_of_lt_of_le (by norm_num) hsum
    have hinv : (Real.exp (5819 / 10000 : ℝ))⁻¹ < (100 / 56 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) hge
    rw [← Real.exp_neg] at hinv
    linarith [show (100 / 56 : ℝ)⁻¹ = 56 / 100 by norm_num]
  -- Lower bound on `exp(-5820/10000)` via `Real.exp_bound` at order `n = 5`:
  have hexp_lower : (55 / 100 : ℝ) < Real.exp (-(1 / (Real.exp 1 - 1))) := by
    have h1 : Real.exp (-(5820 / 10000 : ℝ)) < Real.exp (-(1 / (Real.exp 1 - 1))) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hbd := Real.exp_bound (x := -(5820 / 10000 : ℝ)) (by norm_num) (n := 5) (by omega)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hbd
    have hlow : (55 / 100 : ℝ) < Real.exp (-(5820 / 10000 : ℝ)) := by
      have habs := (abs_le.mp hbd).1
      norm_num [Nat.factorial] at habs ⊢
      linarith
    linarith
  exact ⟨by linarith, by linarith⟩

end LinkImmunization

/-! ## Section 4.1 & Appendix A.3.1: SIR Effective-Degree Geometric Series -/

section SIREffectiveDegree

/-- Exact SIR effective-degree geometric series (`main.tex:735`, App. A.3.1 `main.tex:874-887`):
for recovery rate `γ ∈ (0, 1)` and base IC effective degree `λ ≥ 0` satisfying
`(1 + λ)(1 - γ) < 1`,
`∑_{τ=1}^∞ ((1 + λ)^τ - 1) · γ (1 - γ)^{τ - 1} = γ (1 + λ) / (1 - (1 + λ)(1 - γ)) - 1`. -/
theorem sir_effectiveDegree_tsum {gamma lam : ℝ} (hg0 : 0 < gamma) (hg1 : gamma < 1)
    (hlam : 0 ≤ lam) (hconv : (1 + lam) * (1 - gamma) < 1) :
    ∑' τ : ℕ, ((1 + lam) ^ (τ + 1) - 1) * (gamma * (1 - gamma) ^ τ) =
      gamma * (1 + lam) / (1 - (1 + lam) * (1 - gamma)) - 1 := by
  set r := (1 + lam) * (1 - gamma)
  have hr0 : 0 ≤ r := mul_nonneg (by linarith) (by linarith)
  have h1mg0 : 0 ≤ 1 - gamma := by linarith
  have h1mg1 : 1 - gamma < 1 := by linarith
  have hsum1 : HasSum (fun τ : ℕ ↦ (gamma * (1 + lam)) * r ^ τ)
      ((gamma * (1 + lam)) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hconv).mul_left (gamma * (1 + lam))
  have hsum2 : HasSum (fun τ : ℕ ↦ gamma * (1 - gamma) ^ τ) (gamma * (1 - (1 - gamma))⁻¹) :=
    (hasSum_geometric_of_lt_one h1mg0 h1mg1).mul_left gamma
  have hsub := hsum1.sub hsum2
  have hfn : (fun τ : ℕ ↦ ((1 + lam) ^ (τ + 1) - 1) * (gamma * (1 - gamma) ^ τ)) =
      fun τ : ℕ ↦ (gamma * (1 + lam)) * r ^ τ - gamma * (1 - gamma) ^ τ := by
    funext τ
    dsimp only [r]
    rw [mul_pow, pow_succ']
    ring
  rw [hfn, hsub.tsum_eq]
  have hgne : gamma ≠ 0 := hg0.ne'
  have hrne : 1 - r ≠ 0 := by linarith
  field_simp [hgne, hrne]
  ring

/-- Sharpness witness for the sign typo in Appendix A.3.1 (`main.tex:887, 890`):
at `λ = 1` and `γ = 3/4`, `(1 + λ)(1 - γ) = 1/2 < 1`, the true geometric series (`main.tex:735`)
evaluates to `2 > 0`, whereas the literal `main.tex:887, 890` formula with `1 - λ` in the numerator
evaluates to `-1 < 0`. -/
theorem sir_literal_typo_ne :
    let gamma : ℝ := 3 / 4
    let lam : ℝ := 1
    (gamma * (1 + lam) / (1 - (1 + lam) * (1 - gamma)) - 1 = 2) ∧
    (gamma * (1 - lam) / (1 - (1 + lam) * (1 - gamma)) - 1 = -1) := by
  norm_num

end SIREffectiveDegree

/-! ## Section 4.2: Multiset Extension (`k`-Copy Group Selection) -/

section MultisetExtension

/-- Selecting `l = |T|` independent copies of an all-or-nothing group `({u}, q)` (out of `k`
copies) yields immunization probability `1 - (1 - q)^l` and objective
`(1 - (1 - q)^l) · π({u})` (`main.tex:751-757`). -/
theorem multiset_allOrNothing_obj_eq {V : Type*} [DecidableEq V] [Fintype V] {G : Digraph V}
    (IC : IndependentCascadeModel G) (a : V → ℝ) (I : Finset V) (u : V) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) (T : Finset (Fin k)) :
    groupImmunizationObj IC a I (fun _ : Fin k ↦ allOrNothingGroup u q hq0 hq1) T =
      (1 - (1 - q) ^ T.card) * immunizationObj IC a I {u} := by
  classical
  let g : Fin k → ImmunizationGroup V := fun _ ↦ allOrNothingGroup u q hq0 hq1
  have hzero_outside : ∀ A : Fin k → Finset V, (∃ j, A j ≠ {u} ∧ A j ≠ ∅) →
      groupAcceptWeight g A = 0 := by
    intro A ⟨j, h1, h2⟩
    rw [groupAcceptWeight_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g, allOrNothingGroup, h1, h2])
  have hbi_cases : ∀ A : Fin k → Finset V, (∀ j, A j = {u} ∨ A j = ∅) →
      (T.biUnion A = ∅ ∧ ∀ j ∈ T, A j = ∅) ∨ (T.biUnion A = {u} ∧ ∃ j ∈ T, A j = {u}) := by
    intro A hA
    by_cases hex : ∃ j ∈ T, A j = {u}
    · right
      refine ⟨?_, hex⟩
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_singleton]
      constructor
      · rintro ⟨j, _, hv⟩
        rcases hA j with h1 | h2
        · rw [h1] at hv; exact Finset.mem_singleton.mp hv
        · rw [h2] at hv; exact False.elim (Finset.notMem_empty v hv)
      · rintro rfl
        rcases hex with ⟨j, hjT, hjEq⟩
        exact ⟨j, hjT, by rw [hjEq]; exact Finset.mem_singleton_self v⟩
    · left
      push Not at hex
      have hall0 : ∀ j ∈ T, A j = ∅ := fun j hj ↦ (hA j).resolve_left (hex j hj)
      refine ⟨?_, hall0⟩
      ext v; simp only [Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_exists, not_and]
      intro j hj; rw [hall0 j hj]; exact Finset.notMem_empty v
  -- Total acceptance weight of realizations where ALL `j ∈ T` refuse (`A j = ∅`):
  have hrefuse : ∑ A ∈ Finset.univ.filter (fun A : Fin k → Finset V ↦ ∀ j ∈ T, A j = ∅),
      groupAcceptWeight g A = (1 - q) ^ T.card := by
    -- Split `Fin k` into `T` and `Tᶜ` using an equivalence.
    let e : {A : Fin k → Finset V // ∀ j ∈ T, A j = ∅} ≃ ({j : Fin k // j ∉ T} → Finset V) :=
      { toFun := fun A j ↦ A.1 j.1
        invFun := fun B ↦ ⟨fun j ↦ if h : j ∈ T then ∅ else B ⟨j, h⟩, fun j hj ↦ by simp [hj]⟩
        left_inv := fun A ↦ Subtype.ext (funext fun j ↦ by
          by_cases h : j ∈ T
          · simp [h, A.2 j h]
          · simp [h])
        right_inv := fun B ↦ funext fun ⟨j, hj⟩ ↦ by simp [hj] }
    have hsub_eq : ∑ A ∈ Finset.univ.filter (fun A : Fin k → Finset V ↦ ∀ j ∈ T, A j = ∅),
        groupAcceptWeight g A =
        ∑ A : {A : Fin k → Finset V // ∀ j ∈ T, A j = ∅}, groupAcceptWeight g A.1 :=
      Finset.sum_subtype (Finset.univ.filter fun A : Fin k → Finset V ↦ ∀ j ∈ T, A j = ∅)
        (fun A ↦ by simp) (fun A ↦ groupAcceptWeight g A)
    rw [hsub_eq]
    rw [Fintype.sum_equiv e _ (fun B ↦ groupAcceptWeight g (e.symm B).1) (fun A ↦ by simp)]
    have hprod_eq : ∀ B : {j : Fin k // j ∉ T} → Finset V,
        groupAcceptWeight g (e.symm B).1 =
          (1 - q) ^ T.card * ∏ j : {j : Fin k // j ∉ T}, (g j.1).prob (B j) := by
      intro B
      rw [groupAcceptWeight_eq_prod]
      have huniv : (Finset.univ : Finset (Fin k)) = T ∪ Tᶜ := (Finset.union_compl T).symm
      rw [huniv, Finset.prod_union disjoint_compl_right]
      have hTprod : ∏ j ∈ T, (g j).prob ((e.symm B).1 j) = (1 - q) ^ T.card := by
        have hterm : ∀ j ∈ T, (g j).prob ((e.symm B).1 j) = 1 - q := by
          intro j hj
          have h0 : (e.symm B).1 j = ∅ := (e.symm B).2 j hj
          have hne : (∅ : Finset V) ≠ {u} := (Finset.singleton_ne_empty u).symm
          simp [g, allOrNothingGroup, h0, hne]
        rw [Finset.prod_congr rfl hterm, Finset.prod_const]
      have hCprod : ∏ j ∈ Tᶜ, (g j).prob ((e.symm B).1 j) =
          ∏ j : {j : Fin k // j ∉ T}, (g j.1).prob (B j) := by
        rw [Finset.prod_subtype (p := fun j : Fin k ↦ j ∉ T) Tᶜ (fun j ↦ Finset.mem_compl)]
        refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ ?_
        dsimp only [e, Equiv.coe_fn_symm_mk]
        simp [hj]
      rw [hTprod, hCprod]
    simp_rw [hprod_eq, ← Finset.mul_sum, ← Fintype.prod_sum]
    have h1 : ∏ j : {j : Fin k // j ∉ T}, ∑ A : Finset V, (g j.1).prob A = 1 :=
      Finset.prod_eq_one fun j _ ↦ (g j.1).sum_prob
    rw [h1, mul_one]
  change groupImmunizationObj IC a I g T = _
  rw [groupImmunizationObj_eq_sum]
  have hrew : ∀ A : Fin k → Finset V,
      groupAcceptWeight g A * immunizationObj IC a I (T.biUnion A) =
        (if ∀ j ∈ T, A j = ∅ then 0 else groupAcceptWeight g A) * immunizationObj IC a I {u} := by
    intro A
    by_cases hvalid : ∀ j, A j = {u} ∨ A j = ∅
    · rcases hbi_cases A hvalid with ⟨hbi0, hall0⟩ | ⟨hbi1, j, hjT, hjEq⟩
      · have hite0 : (if ∀ j ∈ T, A j = ∅ then 0 else groupAcceptWeight g A) = 0 :=
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hall0))
        rw [hbi0, immunizationObj_empty, mul_zero, hite0, zero_mul]
      · have hnotall : ¬ ∀ i ∈ T, A i = ∅ := by
          intro hall; have := hall j hjT; rw [hjEq] at this
          exact Finset.singleton_ne_empty u this
        simp [hbi1, hnotall]
    · push Not at hvalid
      simp only [Finset.nonempty_iff_ne_empty] at hvalid
      simp only [hzero_outside A hvalid, zero_mul, ite_self]
  simp_rw [hrew, ← Finset.sum_mul]
  congr 1
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun A : Fin k → Finset V ↦ ∀ j ∈ T, A j = ∅) (fun A ↦ groupAcceptWeight g A)
  rw [sum_groupAcceptWeight g, hrefuse] at hsplit
  have hite : ∑ A : Fin k → Finset V, (if ∀ j ∈ T, A j = ∅ then 0 else groupAcceptWeight g A) =
      ∑ A ∈ Finset.univ.filter (fun A : Fin k → Finset V ↦ ¬ ∀ j ∈ T, A j = ∅),
        groupAcceptWeight g A := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  rw [hite]
  linarith

end MultisetExtension

/-! ## Appendix A.3.2: Household Covering Monotonicity & Limit Bounds -/

section HouseholdCovering

/-- Monotonicity of household immunization (`main.tex:929`: `π(ℋ*_k) ≥ π(S*)`):
if a family of households `hh : ι → Finset V` covers every node `v : V`, then for any node set
`S` of size at most `k`, there exists a collection `ℋ` of at most `k` households whose union
achieves at least `π(S)`. -/
theorem household_opt_ge_node_opt {V ι : Type*} [DecidableEq V] [Fintype V]
    {G : Digraph V} (IC : IndependentCascadeModel G) {a : V → ℝ}
    (ha : ∀ v, 0 ≤ a v) (I : Finset V) (hh : ι → Finset V)
    (hcov : ∀ v : V, ∃ j : ι, v ∈ hh j) {k : ℕ} {S : Finset V} (hS : S.card ≤ k) :
    ∃ H_set : Finset ι, H_set.card ≤ k ∧
      immunizationObj IC a I S ≤ immunizationObj IC a I (H_set.biUnion hh) := by
  classical
  let pick : V → ι := fun v ↦ (hcov v).choose
  refine ⟨S.image pick, le_trans Finset.card_image_le hS, ?_⟩
  refine monotone_immunizationObj IC ha I ?_
  intro v hv
  exact Finset.mem_biUnion.mpr ⟨pick v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, (hcov v).choose_spec⟩

/-- Numerical bounds for the household limit values `1 - e^{-1/a}` (`main.tex:935`: `0.39, 0.28,
0.22` for `a = 2, 3, 4`). -/
theorem household_limit_bounds :
    ((39 / 100 : ℝ) < 1 - Real.exp (-(1 / 2 : ℝ)) ∧ 1 - Real.exp (-(1 / 2 : ℝ)) < 40 / 100) ∧
    ((28 / 100 : ℝ) < 1 - Real.exp (-(1 / 3 : ℝ)) ∧ 1 - Real.exp (-(1 / 3 : ℝ)) < 29 / 100) ∧
    ((22 / 100 : ℝ) < 1 - Real.exp (-(1 / 4 : ℝ)) ∧ 1 - Real.exp (-(1 / 4 : ℝ)) < 23 / 100) := by
  have hbound : ∀ (x lo hi : ℝ), |x| ≤ 1 →
      lo < 1 - ((1 + x + x ^ 2 / 2 + x ^ 3 / 6) + |x| ^ 4 * ((4 + 1) / (24 * 4))) →
      1 - ((1 + x + x ^ 2 / 2 + x ^ 3 / 6) - |x| ^ 4 * ((4 + 1) / (24 * 4))) < hi →
      lo < 1 - Real.exp x ∧ 1 - Real.exp x < hi := by
    intro x lo hi hx hlo hhi
    have hbd := Real.exp_bound hx (n := 4) (by omega)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hbd
    have h1 := (abs_le.mp hbd).1
    have h2 := (abs_le.mp hbd).2
    norm_num at h1 h2 hlo hhi ⊢
    exact ⟨by linarith, by linarith⟩
  refine ⟨hbound (-(1 / 2)) (39 / 100) (40 / 100) (by norm_num) (by norm_num) (by norm_num),
    hbound (-(1 / 3)) (28 / 100) (29 / 100) (by norm_num) (by norm_num) (by norm_num),
    hbound (-(1 / 4)) (22 / 100) (23 / 100) (by norm_num) (by norm_num) (by norm_num)⟩

end HouseholdCovering

end

end Papers.arxiv_2410_19205
