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
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.WellFoundedSet
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergraph Container Procedure and Basic Properties

This module formalizes Section 3.1 (Algorithm 1, `Fingerprint & Container Generator`) and
Section 3.2 (Propositions `prop:container-closure`, `prop:edges-bound`, and
`prop:container-degree`) of Eric Blais and Cameron Seth, *New Graph and Hypergraph Container
Lemmas with Applications in Property Testing* (`arXiv:2403.18777`).

## Main definitions

* `Papers.arxiv_2403_18777.maxSubDeg`: maximum degree `deg_{H[C]}^{≤ n}(v)` of vertex `v` over
  all induced `(≤ n)`-subhypergraphs of `H[C]`.
* `Papers.arxiv_2403_18777.hContainerFingerprint`,
  `Papers.arxiv_2403_18777.hContainerSet`: the `t`-th fingerprint `F_t(I)` and container
  `C_t(I)` produced by Algorithm 1 (`alg:FingerprintContainer`).

## Main results

* `Papers.arxiv_2403_18777.hContainer_closure` (`prop:container-closure`):
  `C_t(F_t(I)) = C_t(I)` (and `F_t(F_t(I)) = F_t(I)`).
* `Papers.arxiv_2403_18777.hypergraph_edges_bound` (`prop:edges-bound`): in any `ℓ`-uniform
  hypergraph (`ℓ ≥ 2`), at least `|E| / C(|V| - 1, ℓ - 1)` vertices have degree strictly larger
  than `(ℓ - 1) |E| / |V|`.
* `Papers.arxiv_2403_18777.hContainer_maxSubDeg_le` (`prop:container-degree`): for a `q`-uniform
  hypergraph on `|V| ≤ k n` vertices (`2 ≤ q`, `2 q ≤ n`) and independent set `I`, every
  `(≤ n)`-subgraph of `H[C_t(I)]` has maximum degree at most `(2 k q / t) * C(n - 1, q - 1)`.

## References

* Eric Blais and Cameron Seth, *New Graph and Hypergraph Container Lemmas with Applications in
  Property Testing*, `arXiv:2403.18777`, 2024, Sections 3.1–3.2.
-/

public section

namespace Papers.arxiv_2403_18777

open Finset TauCeti

/-! ### 1. Deterministic Tie-Breaking `argmax` Helper -/

section ArgmaxHelper

/-- Deterministic maximizer of `f : α → ℕ` on a nonempty finite set `S`, breaking ties via a
global well-order on `α`. -/
private noncomputable def argmaxBy {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f : α → ℕ) : α :=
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

/-! ### 2. Proposition `prop:edges-bound` (High-Degree Vertices in `ℓ`-Uniform Hypergraphs) -/

section EdgesBound

/-- **Proposition `prop:edges-bound` (`main.tex:609-613`)** in general `(U, E)` form: in any
`ℓ`-uniform hypergraph (`ℓ ≥ 2`) on vertex set `U` with edge set `E`, there are at least
`|E| / C(|U| - 1, ℓ - 1)` vertices in `U` whose degree is strictly greater than
`(ℓ - 1) * |E| / |U|`. -/
theorem hypergraph_edges_bound_finset {V : Type*} [DecidableEq V] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (U : Finset V) (E : Finset (Finset V)) (hE : ∀ e ∈ E, e ⊆ U ∧ e.card = ℓ) :
    let deg : V → ℕ := fun v => #(E.filter fun e => v ∈ e)
    let high := U.filter fun v => ((ℓ - 1 : ℕ) * #E : ℝ) / (#U : ℝ) < (deg v : ℝ)
    (#E : ℝ) / ((#U - 1).choose (ℓ - 1) : ℝ) ≤ (#high : ℝ) := by
  classical
  intro deg high
  by_cases hE0 : #E = 0
  · simp [hE0]
  · have hEpos : 0 < #E := Nat.pos_of_ne_zero hE0
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hEpos
    have hℓleU : ℓ ≤ #U := by
      rw [← (hE e₀ he₀).2]
      exact Finset.card_le_card (hE e₀ he₀).1
    have hUpos : (0 : ℝ) < (#U : ℝ) := by exact_mod_cast (show 0 < #U by omega)
    have hchpos : (0 : ℝ) < ((#U - 1).choose (ℓ - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show ℓ - 1 ≤ #U - 1 by omega)
    have hdeg_le : ∀ v ∈ U, deg v ≤ (#U - 1).choose (ℓ - 1) := by
      intro v hv
      let S := E.filter fun e => v ∈ e
      have hinj : Set.InjOn (fun e : Finset V => e.erase v) (S : Set (Finset V)) := by
        intro e₁ he₁ e₂ he₂ heq
        dsimp only at heq
        have h1 : v ∈ e₁ := (Finset.mem_filter.mp he₁).2
        have h2 : v ∈ e₂ := (Finset.mem_filter.mp he₂).2
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      have himg : S.image (fun e => e.erase v) ⊆ (U.erase v).powersetCard (ℓ - 1) := by
        intro f hf
        rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩
        rcases Finset.mem_filter.mp he with ⟨heE, hve⟩
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.erase_subset_erase v (hE e heE).1, ?_⟩
        rw [Finset.card_erase_of_mem hve, (hE e heE).2]
      calc deg v = #S := by dsimp [deg, S]
        _ = #(S.image fun e => e.erase v) := (Finset.card_image_of_injOn hinj).symm
        _ ≤ #((U.erase v).powersetCard (ℓ - 1)) := Finset.card_le_card himg
        _ = (U.erase v).card.choose (ℓ - 1) := Finset.card_powersetCard _ _
        _ = (#U - 1).choose (ℓ - 1) := by rw [Finset.card_erase_of_mem hv]
    have hhandshake : (∑ v ∈ U, (deg v : ℝ)) = (ℓ : ℝ) * (#E : ℝ) := by
      have hnat : ∑ v ∈ U, deg v = ℓ * #E := by
        have h1 : ∀ v ∈ U, deg v = ∑ e ∈ E, if v ∈ e then 1 else 0 := fun v _ => by
          rw [← Finset.card_filter]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        have h2 : ∀ e ∈ E, (∑ v ∈ U, if v ∈ e then 1 else 0) = ℓ := fun e he => by
          rw [← Finset.card_filter]
          have hf : U.filter (· ∈ e) = e := by
            ext x; simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨(hE e he).1 h, h⟩⟩
          rw [hf, (hE e he).2]
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      exact_mod_cast hnat
    by_contra hlt
    push Not at hlt
    have hsplit : ∑ v ∈ U, (deg v : ℝ) =
        (∑ v ∈ high, (deg v : ℝ)) + ∑ v ∈ U \ high, (deg v : ℝ) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      congr 1
      exact (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    have hsum_high : ∑ v ∈ high, (deg v : ℝ) ≤
        (#high : ℝ) * ((#U - 1).choose (ℓ - 1) : ℝ) := by
      calc ∑ v ∈ high, (deg v : ℝ)
          ≤ ∑ _v ∈ high, ((#U - 1).choose (ℓ - 1) : ℝ) :=
            Finset.sum_le_sum fun v hv => by
              exact_mod_cast hdeg_le v (Finset.mem_filter.mp hv).1
        _ = (#high : ℝ) * ((#U - 1).choose (ℓ - 1) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hsum_low : ∑ v ∈ U \ high, (deg v : ℝ) ≤
        (#U : ℝ) * (((ℓ - 1 : ℕ) * #E : ℝ) / (#U : ℝ)) := by
      have hle_each : ∑ v ∈ U \ high, (deg v : ℝ) ≤
          ∑ _v ∈ U \ high, (((ℓ - 1 : ℕ) * #E : ℝ) / (#U : ℝ)) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1
        have hvn : v ∉ high := (Finset.mem_sdiff.mp hv).2
        simp only [high, Finset.mem_filter, hvU, true_and, not_lt] at hvn
        exact hvn
      calc ∑ v ∈ U \ high, (deg v : ℝ)
          ≤ (#(U \ high) : ℝ) * (((ℓ - 1 : ℕ) * #E : ℝ) / (#U : ℝ)) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using hle_each
        _ ≤ (#U : ℝ) * (((ℓ - 1 : ℕ) * #E : ℝ) / (#U : ℝ)) := by
            gcongr
            exact Finset.sdiff_subset
    have hstrict : (#high : ℝ) * ((#U - 1).choose (ℓ - 1) : ℝ) < (#E : ℝ) :=
      (lt_div_iff₀ hchpos).mp hlt
    have hlow_eq : (#U : ℝ) * (((ℓ - 1 : ℕ) * #E : ℝ) / (#U : ℝ)) =
        ((ℓ - 1 : ℕ) : ℝ) * (#E : ℝ) := by
      field_simp [hUpos.ne']
    have hcast : ((ℓ - 1 : ℕ) : ℝ) + 1 = (ℓ : ℝ) := by
      have : (ℓ - 1) + 1 = ℓ := by omega
      exact_mod_cast this
    nlinarith [hhandshake, hsplit, hsum_high, hsum_low, hstrict, hlow_eq, hcast]

/-- **Proposition `prop:edges-bound` (`main.tex:609-613`)** on `TauCeti.UniformHypergraph`:
for any `ℓ`-uniform hypergraph `H` (`ℓ ≥ 2`) on a finite vertex set `V`, at least
`|E(H)| / C(|V| - 1, ℓ - 1)` vertices have degree strictly larger than
`(ℓ - 1) |E(H)| / |V|`. -/
theorem hypergraph_edges_bound {V : Type*} [Fintype V] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (H : UniformHypergraph ℓ V) :
    (#H.edges : ℝ) / ((Fintype.card V - 1).choose (ℓ - 1) : ℝ) ≤
      (#(Finset.univ.filter fun v : V =>
        ((ℓ - 1 : ℕ) * #H.edges : ℝ) / (Fintype.card V : ℝ) <
          (hDegIn H Finset.univ v : ℝ)) : ℝ) := by
  classical
  have h := hypergraph_edges_bound_finset hℓ (Finset.univ : Finset V) H.edges
    (fun e he => ⟨Finset.subset_univ e, H.edge_card e he⟩)
  dsimp only at h
  have hdeg_eq : ∀ v : V,
      #(H.edges.filter fun e => v ∈ e) = hDegIn H Finset.univ v := fun v => by
    rw [hDegIn_eq_card]
    congr 1
    ext e
    simp
  have hcard : #(Finset.univ : Finset V) = Fintype.card V := Finset.card_univ
  rw [hcard] at h
  convert h using 2
  congr 1
  ext v
  simp [hdeg_eq v]

end EdgesBound

/-! ### 3. Algorithm 1: Hypergraph Fingerprint & Container Generator -/

section HypergraphContainerDefs

variable {q : ℕ} {V : Type*}

/-- All subsets of `C` of cardinality at most `n`. Always nonempty since `∅ ∈ subSetsAtMost C n`. -/
private def subSetsAtMost (C : Finset V) (n : ℕ) : Finset (Finset V) :=
  C.powerset.filter fun D => D.card ≤ n

private lemma empty_mem_subSetsAtMost (C : Finset V) (n : ℕ) : ∅ ∈ subSetsAtMost C n := by
  simp [subSetsAtMost]

private lemma subSetsAtMost_nonempty (C : Finset V) (n : ℕ) : (subSetsAtMost C n).Nonempty :=
  ⟨∅, empty_mem_subSetsAtMost C n⟩

/-- Maximum degree `deg_{H[C]}^{≤ n}(v)` of vertex `v` over all induced `(≤ n)`-subhypergraphs
of `H[C]` (Section 3.1 of `arXiv:2403.18777`). -/
noncomputable def maxSubDeg (H : UniformHypergraph q V) (n : ℕ) (C : Finset V) (v : V) : ℕ :=
  ((subSetsAtMost C n).image fun D : Finset V => hDegIn H D v).max'
    ((subSetsAtMost_nonempty C n).image fun D : Finset V => hDegIn H D v)

/-- Deterministically chosen `(≤ n)`-subset `D ⊆ C` achieving `maxSubDeg H n C v`. -/
private noncomputable def bestSubSet (H : UniformHypergraph q V) (n : ℕ) (C : Finset V)
    (v : V) : Finset V :=
  argmaxBy (subSetsAtMost C n) (subSetsAtMost_nonempty C n) fun D => hDegIn H D v

theorem hDegIn_le_maxSubDeg (H : UniformHypergraph q V) (n : ℕ) {C D : Finset V}
    (hDC : D ⊆ C) (hDn : D.card ≤ n) (v : V) :
    hDegIn H D v ≤ maxSubDeg H n C v := by
  unfold maxSubDeg
  refine Finset.le_max' _ _ (Finset.mem_image_of_mem (fun D' : Finset V => hDegIn H D' v) ?_)
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hDC, hDn⟩

theorem maxSubDeg_mono (H : UniformHypergraph q V) (n : ℕ) {C₁ C₂ : Finset V}
    (hC : C₁ ⊆ C₂) (v : V) : maxSubDeg H n C₁ v ≤ maxSubDeg H n C₂ v := by
  unfold maxSubDeg
  refine Finset.max'_le _ _ _ fun d hd => ?_
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hd
  rcases Finset.mem_filter.mp hD with ⟨hDC₁, hDn⟩
  exact hDegIn_le_maxSubDeg H n ((Finset.mem_powerset.mp hDC₁).trans hC) hDn v

private lemma bestSubSet_subset (H : UniformHypergraph q V) (n : ℕ) (C : Finset V) (v : V) :
    bestSubSet H n C v ⊆ C := by
  have hm := argmaxBy_mem (subSetsAtMost C n) (subSetsAtMost_nonempty C n) fun D => hDegIn H D v
  exact Finset.mem_powerset.mp (Finset.mem_filter.mp hm).1

private lemma bestSubSet_card_le (H : UniformHypergraph q V) (n : ℕ) (C : Finset V) (v : V) :
    (bestSubSet H n C v).card ≤ n := by
  have hm := argmaxBy_mem (subSetsAtMost C n) (subSetsAtMost_nonempty C n) fun D => hDegIn H D v
  exact (Finset.mem_filter.mp hm).2

private lemma hDegIn_bestSubSet (H : UniformHypergraph q V) (n : ℕ) (C : Finset V) (v : V) :
    hDegIn H (bestSubSet H n C v) v = maxSubDeg H n C v := by
  refine le_antisymm
    (hDegIn_le_maxSubDeg H n (bestSubSet_subset H n C v) (bestSubSet_card_le H n C v) v) ?_
  unfold maxSubDeg
  refine Finset.max'_le _ _ _ fun d hd => ?_
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hd
  exact le_argmaxBy (subSetsAtMost C n) (subSetsAtMost_nonempty C n) (fun D => hDegIn H D v) hD

/-- Inner loop of Algorithm 1 (`alg:FingerprintContainer`, lines 553–571), descending from level `ℓ`
down to `1`. Returns `(F_added, R_removed)` where `F_added ⊆ I ∩ U` are the selected fingerprint
vertices and `R_removed ⊆ U` are the vertices to exclude from the container. If `I ∩ U = ∅` at
some level `ℓ ≥ 2`, all of `U` is marked for removal and the inner loop stops cleanly. -/
private noncomputable def hInnerLoop [DecidableEq V] (I : Finset V) :
    ℕ → Finset V → Finset (Finset V) → Finset V × Finset V
  | 0, _, _ => (∅, ∅)
  | 1, U, E => (∅, U.filter fun v => ({v} : Finset V) ∈ E)
  | ℓ + 2, U, E =>
      if h : (I ∩ U).Nonempty then
        let deg : V → ℕ := fun w => #(E.filter fun e => w ∈ e)
        let v := argmaxBy (I ∩ U) h deg
        let X := U.filter fun w => deg v < deg w
        let U' := U.erase v
        let E' := (E.filter fun e => v ∈ e).image fun e => e.erase v
        let res := hInnerLoop I (ℓ + 1) U' E'
        (insert v res.1, X ∪ res.2)
      else
        (∅, U)

/-- Single outer iteration of Algorithm 1 (`alg:FingerprintContainer`). When `I ∩ C` is nonempty,
selects `v_{t,q} ∈ I ∩ C` maximizing `maxSubDeg H n C`, runs `hInnerLoop` on the link hypergraph
at `bestSubSet H n C v_{t,q}`, appends the chosen vertices to `F`, and removes `X_q`, `R_inner`,
and the new fingerprint vertices from `C`. Once `I ∩ C = ∅` (so `I ⊆ F`), stabilizes at `(I, ∅)`
to preserve antitonicity `C_{t+1} ⊆ C_t`. -/
private noncomputable def hContainerStep [DecidableEq V] (H : UniformHypergraph q V) (n : ℕ)
    (I : Finset V) (p : Finset V × Finset V) : Finset V × Finset V :=
  if h : (I ∩ p.2).Nonempty then
    let v := argmaxBy (I ∩ p.2) h (maxSubDeg H n p.2)
    let Xq := p.2.filter fun w => maxSubDeg H n p.2 v < maxSubDeg H n p.2 w
    let D := bestSubSet H n p.2 v
    let U₀ := D.erase v
    let E₀ := (H.edges.filter fun e => e ⊆ D ∧ v ∈ e).image fun e => e.erase v
    let res := hInnerLoop I (q - 1) U₀ E₀
    let Fstep := insert v res.1
    (p.1 ∪ Fstep, p.2 \ (Xq ∪ res.2 ∪ Fstep))
  else
    (I, ∅)

private noncomputable def hContainerPair [Fintype V] [DecidableEq V] (H : UniformHypergraph q V)
    (n : ℕ) (I : Finset V) : ℕ → Finset V × Finset V
  | 0 => (∅, Finset.univ)
  | t + 1 => hContainerStep H n I (hContainerPair H n I t)

/-- The `t`-th fingerprint `F_t(I)` produced by Algorithm 1 (`alg:FingerprintContainer`). -/
noncomputable def hContainerFingerprint [Fintype V] (H : UniformHypergraph q V) (n : ℕ)
    (I : Finset V) (t : ℕ) : Finset V := by
  classical
  exact (hContainerPair H n I t).1

/-- The `t`-th container `C_t(I)` produced by Algorithm 1 (`alg:FingerprintContainer`). -/
noncomputable def hContainerSet [Fintype V] (H : UniformHypergraph q V) (n : ℕ)
    (I : Finset V) (t : ℕ) : Finset V := by
  classical
  exact (hContainerPair H n I t).2

@[simp]
theorem hContainerFingerprint_zero [Fintype V] (H : UniformHypergraph q V) (n : ℕ)
    (I : Finset V) : hContainerFingerprint H n I 0 = ∅ := by
  unfold hContainerFingerprint hContainerPair; rfl

@[simp]
theorem hContainerSet_zero [Fintype V] (H : UniformHypergraph q V) (n : ℕ)
    (I : Finset V) : hContainerSet H n I 0 = Finset.univ := by
  unfold hContainerSet hContainerPair; rfl

end HypergraphContainerDefs

/-! ### 4. Structural Invariants & Proposition `prop:container-closure` -/

section InnerAndOuterInvariants

variable {q : ℕ} {V : Type*}

private lemma hInnerLoop_fst_subset [DecidableEq V] (I : Finset V) :
    ∀ (ℓ : ℕ) (U : Finset V) (E : Finset (Finset V)),
      (hInnerLoop I ℓ U E).1 ⊆ I ∧ (hInnerLoop I ℓ U E).1 ⊆ U
  | 0, _, _ => ⟨Finset.empty_subset _, Finset.empty_subset _⟩
  | 1, _, _ => ⟨Finset.empty_subset _, Finset.empty_subset _⟩
  | ℓ + 2, U, E => by
      dsimp only [hInnerLoop]
      split_ifs with h
      · set v := argmaxBy (I ∩ U) h fun w => #(E.filter fun e => w ∈ e)
        have hv : v ∈ I ∩ U := argmaxBy_mem _ _ _
        have hsub := hInnerLoop_fst_subset I (ℓ + 1) (U.erase v)
          ((E.filter fun e => v ∈ e).image fun e => e.erase v)
        exact ⟨Finset.insert_subset (Finset.mem_inter.mp hv).1 hsub.1,
          Finset.insert_subset (Finset.mem_inter.mp hv).2 (hsub.2.trans (Finset.erase_subset v U))⟩
      · exact ⟨Finset.empty_subset _, Finset.empty_subset _⟩

private lemma hInnerLoop_snd_subset [DecidableEq V] (I : Finset V) :
    ∀ (ℓ : ℕ) (U : Finset V) (E : Finset (Finset V)),
      (hInnerLoop I ℓ U E).2 ⊆ U
  | 0, _, _ => Finset.empty_subset _
  | 1, _, _ => Finset.filter_subset _ _
  | ℓ + 2, U, E => by
      dsimp only [hInnerLoop]
      split_ifs with h
      · set v := argmaxBy (I ∩ U) h fun w => #(E.filter fun e => w ∈ e)
        have hsub := hInnerLoop_snd_subset I (ℓ + 1) (U.erase v)
          ((E.filter fun e => v ∈ e).image fun e => e.erase v)
        exact Finset.union_subset (Finset.filter_subset _ _)
          (hsub.trans (Finset.erase_subset v U))
      · exact Finset.Subset.rfl

private lemma hInnerLoop_fst_card_le [DecidableEq V] (I : Finset V) :
    ∀ (ℓ : ℕ) (U : Finset V) (E : Finset (Finset V)),
      #(hInnerLoop I ℓ U E).1 ≤ ℓ - 1
  | 0, _, _ => by simp [hInnerLoop]
  | 1, _, _ => by simp [hInnerLoop]
  | ℓ + 2, U, E => by
      dsimp only [hInnerLoop]
      split_ifs with h
      · have ih := hInnerLoop_fst_card_le I (ℓ + 1)
          (U.erase (argmaxBy (I ∩ U) h fun w => #(E.filter fun e => w ∈ e)))
          ((E.filter fun e => argmaxBy (I ∩ U) h (fun w => #(E.filter fun e => w ∈ e)) ∈ e).image
            fun e => e.erase (argmaxBy (I ∩ U) h fun w => #(E.filter fun e => w ∈ e)))
        calc #(insert _ _) ≤ #(_) + 1 := Finset.card_insert_le _ _
          _ ≤ (ℓ + 1 - 1) + 1 := Nat.add_le_add_right ih 1
          _ = (ℓ + 2) - 1 := by omega
      · simp

private lemma hInnerLoop_snd_disjoint_of_indep [DecidableEq V] (I : Finset V) :
    ∀ (ℓ : ℕ) (U : Finset V) (E : Finset (Finset V)),
      (∀ e ∈ E, ¬ e ⊆ I) → Disjoint (hInnerLoop I ℓ U E).2 I
  | 0, _, _, _ => Finset.disjoint_empty_left I
  | 1, U, E, hE => by
      rw [Finset.disjoint_left]
      intro v hv hvI
      have hmem : ({v} : Finset V) ∈ E := (Finset.mem_filter.mp hv).2
      exact hE {v} hmem (Finset.singleton_subset_iff.mpr hvI)
  | ℓ + 2, U, E, hE => by
      dsimp only [hInnerLoop]
      split_ifs with h
      · set deg : V → ℕ := fun w => #(E.filter fun e => w ∈ e)
        set v := argmaxBy (I ∩ U) h deg
        have hvI : v ∈ I := (Finset.mem_inter.mp (argmaxBy_mem _ _ _)).1
        have hdisjX : Disjoint (U.filter fun w => deg v < deg w) I := by
          rw [Finset.disjoint_left]
          intro w hw hwI
          rcases Finset.mem_filter.mp hw with ⟨hwU, hlt⟩
          have hle : deg w ≤ deg v :=
            le_argmaxBy (I ∩ U) h deg (Finset.mem_inter.mpr ⟨hwI, hwU⟩)
          omega
        have hE' : ∀ e' ∈ (E.filter fun e => v ∈ e).image fun e => e.erase v, ¬ e' ⊆ I := by
          intro e' he' hsub
          rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
          rcases Finset.mem_filter.mp he with ⟨heE, hve⟩
          apply hE e heE
          intro x hx
          by_cases hxv : x = v
          · exact hxv ▸ hvI
          · exact hsub (Finset.mem_erase.mpr ⟨hxv, hx⟩)
        exact Finset.disjoint_union_left.mpr
          ⟨hdisjX, hInnerLoop_snd_disjoint_of_indep I (ℓ + 1) _ _ hE'⟩
      · rw [Finset.disjoint_left]
        intro x hxU hxI
        exact h ⟨x, Finset.mem_inter.mpr ⟨hxI, hxU⟩⟩

private lemma hInnerLoop_succ_succ_pos [DecidableEq V] (I : Finset V) (ℓ : ℕ) (U : Finset V)
    (E : Finset (Finset V)) (h : (I ∩ U).Nonempty) :
    let deg : V → ℕ := fun w => #(E.filter fun e => w ∈ e)
    let v := argmaxBy (I ∩ U) h deg
    let X := U.filter fun w => deg v < deg w
    let res := hInnerLoop I (ℓ + 1) (U.erase v) ((E.filter fun e => v ∈ e).image fun e => e.erase v)
    hInnerLoop I (ℓ + 2) U E = (insert v res.1, X ∪ res.2) := by
  dsimp only [hInnerLoop]
  rw [dite_eq_left_of_eq_true (eq_true h)]

private lemma hInnerLoop_succ_succ_neg [DecidableEq V] (I : Finset V) (ℓ : ℕ) (U : Finset V)
    (E : Finset (Finset V)) (h : ¬ (I ∩ U).Nonempty) :
    hInnerLoop I (ℓ + 2) U E = (∅, U) := by
  dsimp only [hInnerLoop]
  rw [dite_eq_right_of_eq_false (eq_false h)]

private lemma hContainerStep_pos [DecidableEq V] (H : UniformHypergraph q V) (n : ℕ)
    (I : Finset V) (p : Finset V × Finset V) (h : (I ∩ p.2).Nonempty) :
    let v := argmaxBy (I ∩ p.2) h (maxSubDeg H n p.2)
    let Xq := p.2.filter fun w => maxSubDeg H n p.2 v < maxSubDeg H n p.2 w
    let D := bestSubSet H n p.2 v
    let res := hInnerLoop I (q - 1) (D.erase v)
      ((H.edges.filter fun e => e ⊆ D ∧ v ∈ e).image fun e => e.erase v)
    hContainerStep H n I p = (p.1 ∪ insert v res.1, p.2 \ (Xq ∪ res.2 ∪ insert v res.1)) := by
  dsimp only [hContainerStep]
  rw [dite_eq_left_of_eq_true (eq_true h)]

private lemma hContainerStep_neg [DecidableEq V] (H : UniformHypergraph q V) (n : ℕ)
    (I : Finset V) (p : Finset V × Finset V) (h : ¬ (I ∩ p.2).Nonempty) :
    hContainerStep H n I p = (I, ∅) := by
  dsimp only [hContainerStep]
  rw [dite_eq_right_of_eq_false (eq_false h)]

private lemma hInnerLoop_eq_of_subset [DecidableEq V] {I I' : Finset V} (hsub : I' ⊆ I) :
    ∀ (ℓ : ℕ) (U : Finset V) (E : Finset (Finset V)),
      (hInnerLoop I ℓ U E).1 ⊆ I' →
      hInnerLoop I' ℓ U E = hInnerLoop I ℓ U E
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | ℓ + 2, U, E, hFsub => by
      by_cases hI : (I ∩ U).Nonempty
      · set deg : V → ℕ := fun w => #(E.filter fun e => w ∈ e)
        set v := argmaxBy (I ∩ U) hI deg
        have hIeq := hInnerLoop_succ_succ_pos I ℓ U E hI
        dsimp only at hIeq
        rw [hIeq] at hFsub ⊢
        have hvI' : v ∈ I' := hFsub (Finset.mem_insert_self _ _)
        have hvU : v ∈ U := (Finset.mem_inter.mp (argmaxBy_mem _ _ _)).2
        have hI' : (I' ∩ U).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hvI', hvU⟩⟩
        have hI'eq := hInnerLoop_succ_succ_pos I' ℓ U E hI'
        dsimp only at hI'eq
        rw [hI'eq]
        have hv_eq : argmaxBy (I' ∩ U) hI' deg = v :=
          argmaxBy_eq_of_subset (Finset.inter_subset_inter_right hsub) hI hI' deg
            (Finset.mem_inter.mpr ⟨hvI', hvU⟩)
        have hFsub' : (hInnerLoop I (ℓ + 1) (U.erase v)
            ((E.filter fun e => v ∈ e).image fun e => e.erase v)).1 ⊆ I' :=
          (Finset.subset_insert _ _).trans hFsub
        have ih := hInnerLoop_eq_of_subset hsub (ℓ + 1) (U.erase v)
          ((E.filter fun e => v ∈ e).image fun e => e.erase v) hFsub'
        have hcongr : ∀ (v₁ v₂ : V), v₁ = v₂ →
            (∀ (a b : Finset V × Finset V), a = b →
              (insert v₁ a.1, (U.filter fun w => deg v₁ < deg w) ∪ a.2) =
              (insert v₂ b.1, (U.filter fun w => deg v₂ < deg w) ∪ b.2)) := by
          rintro _ v₂ rfl _ b rfl; rfl
        refine hcongr _ v hv_eq _ _ ?_
        rw [hv_eq]
        exact ih
      · have hI' : ¬ (I' ∩ U).Nonempty := fun h =>
          hI (h.mono (Finset.inter_subset_inter_right hsub))
        rw [hInnerLoop_succ_succ_neg I' ℓ U E hI', hInnerLoop_succ_succ_neg I ℓ U E hI]

private lemma hContainerStep_invariants [DecidableEq V] (H : UniformHypergraph q V) (n : ℕ)
    {I : Finset V} (hI : IsHyperIndepSet H I) (p : Finset V × Finset V)
    (hpFI : p.1 ⊆ I) (hpIFC : ∀ x ∈ I, x ∉ p.1 → x ∈ p.2) (hpdisj : Disjoint p.1 p.2) :
    (hContainerStep H n I p).1 ⊆ I ∧
    (∀ x ∈ I, x ∉ (hContainerStep H n I p).1 → x ∈ (hContainerStep H n I p).2) ∧
    Disjoint (hContainerStep H n I p).1 (hContainerStep H n I p).2 ∧
    p.1 ⊆ (hContainerStep H n I p).1 ∧
    (hContainerStep H n I p).2 ⊆ p.2 ∧
    (2 ≤ q → #(hContainerStep H n I p).1 ≤ #p.1 + (q - 1)) ∧
    ((∃ x, x ∈ I ∧ x ∈ p.2) → #p.1 + 1 ≤ #(hContainerStep H n I p).1) := by
  dsimp only [hContainerStep]
  split_ifs with h
  · set v := argmaxBy (I ∩ p.2) h (maxSubDeg H n p.2)
    set Xq := p.2.filter fun w => maxSubDeg H n p.2 v < maxSubDeg H n p.2 w
    set D := bestSubSet H n p.2 v
    set U₀ := D.erase v
    set E₀ := (H.edges.filter fun e => e ⊆ D ∧ v ∈ e).image fun e => e.erase v
    set res := hInnerLoop I (q - 1) U₀ E₀
    set Fstep := insert v res.1
    have hvIC : v ∈ I ∩ p.2 := argmaxBy_mem _ _ _
    have hvI : v ∈ I := (Finset.mem_inter.mp hvIC).1
    have hvC : v ∈ p.2 := (Finset.mem_inter.mp hvIC).2
    have hvNotP1 : v ∉ p.1 := Finset.disjoint_right.mp hpdisj hvC
    have hFstepI : Fstep ⊆ I :=
      Finset.insert_subset hvI (hInnerLoop_fst_subset I _ _ _).1
    have hE₀_indep : ∀ e' ∈ E₀, ¬ e' ⊆ I := by
      intro e' he' hsub
      rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
      rcases Finset.mem_filter.mp he with ⟨heH, _, hve⟩
      apply (isHyperIndepSet_iff.mp hI) e heH
      intro x hx
      by_cases hxv : x = v
      · exact hxv ▸ hvI
      · exact hsub (Finset.mem_erase.mpr ⟨hxv, hx⟩)
    have hdisjXq : Disjoint Xq I := by
      rw [Finset.disjoint_left]
      intro w hw hwI
      rcases Finset.mem_filter.mp hw with ⟨hwC, hlt⟩
      have hle : maxSubDeg H n p.2 w ≤ maxSubDeg H n p.2 v :=
        le_argmaxBy (I ∩ p.2) h (maxSubDeg H n p.2) (Finset.mem_inter.mpr ⟨hwI, hwC⟩)
      omega
    have hdisjR : Disjoint res.2 I := hInnerLoop_snd_disjoint_of_indep I _ _ _ hE₀_indep
    refine ⟨Finset.union_subset hpFI hFstepI, ?_, ?_, Finset.subset_union_left,
      Finset.sdiff_subset, fun hq => ?_, fun _ => ?_⟩
    · intro x hxI hxnot
      rw [Finset.mem_union, not_or] at hxnot
      rw [Finset.mem_sdiff]
      refine ⟨hpIFC x hxI hxnot.1, ?_⟩
      simp only [Finset.mem_union, not_or]
      exact ⟨⟨Finset.disjoint_right.mp hdisjXq hxI,
        Finset.disjoint_right.mp hdisjR hxI⟩, hxnot.2⟩
    · rw [Finset.disjoint_left]
      intro x hxF hxC
      rcases Finset.mem_sdiff.mp hxC with ⟨hxCp, hxnot⟩
      rcases Finset.mem_union.mp hxF with hxp1 | hxstep
      · exact Finset.disjoint_left.mp hpdisj hxp1 hxCp
      · exact hxnot (Finset.mem_union_right _ hxstep)
    · have hres_card : #res.1 ≤ (q - 1) - 1 := hInnerLoop_fst_card_le I (q - 1) U₀ E₀
      have hFstep_card : #Fstep ≤ q - 1 := by
        calc #Fstep ≤ #res.1 + 1 := Finset.card_insert_le _ _
          _ ≤ ((q - 1) - 1) + 1 := Nat.add_le_add_right hres_card 1
          _ = q - 1 := by omega
      calc #(p.1 ∪ Fstep) ≤ #p.1 + #Fstep := Finset.card_union_le _ _
        _ ≤ #p.1 + (q - 1) := Nat.add_le_add_left hFstep_card _
    · have hsub_ins : insert v p.1 ⊆ p.1 ∪ Fstep :=
        Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
          Finset.subset_union_left
      calc #p.1 + 1 = #(insert v p.1) := (Finset.card_insert_of_notMem hvNotP1).symm
        _ ≤ #(p.1 ∪ Fstep) := Finset.card_le_card hsub_ins
  · have hp1eq : p.1 = I := by
      refine Finset.Subset.antisymm hpFI fun x hxI => ?_
      by_contra hxnot
      exact h ⟨x, Finset.mem_inter.mpr ⟨hxI, hpIFC x hxI hxnot⟩⟩
    refine ⟨Finset.Subset.rfl, fun x hxI hxnot => absurd hxI hxnot,
      Finset.disjoint_empty_right I, hpFI, Finset.empty_subset _,
      fun _ => by change #I ≤ #p.1 + (q - 1); rw [hp1eq]; omega,
      fun ⟨x, hxI, hxC⟩ => absurd ⟨x, Finset.mem_inter.mpr ⟨hxI, hxC⟩⟩ h⟩

private lemma hContainerPair_invariants [Fintype V] [DecidableEq V] (H : UniformHypergraph q V)
    (n : ℕ) {I : Finset V} (hI : IsHyperIndepSet H I) :
    ∀ t : ℕ,
      (hContainerPair H n I t).1 ⊆ I ∧
      (∀ x ∈ I, x ∉ (hContainerPair H n I t).1 → x ∈ (hContainerPair H n I t).2) ∧
      Disjoint (hContainerPair H n I t).1 (hContainerPair H n I t).2 ∧
      (2 ≤ q → #(hContainerPair H n I t).1 ≤ t * (q - 1)) := by
  intro t
  induction t with
  | zero =>
      refine ⟨Finset.empty_subset I, fun x _ _ => Finset.mem_univ x,
        Finset.disjoint_empty_left _, fun _ => by simp [hContainerPair]⟩
  | succ t ih =>
      rcases ih with ⟨hFI, hIF_C, hdisj, hcard⟩
      have hs := hContainerStep_invariants H n hI (hContainerPair H n I t) hFI hIF_C hdisj
      refine ⟨hs.1, hs.2.1, hs.2.2.1, fun hq => ?_⟩
      calc #(hContainerPair H n I (t + 1)).1
          ≤ #(hContainerPair H n I t).1 + (q - 1) := hs.2.2.2.2.2.1 hq
        _ ≤ t * (q - 1) + (q - 1) := Nat.add_le_add_right (hcard hq) _
        _ = (t + 1) * (q - 1) := by ring

/-- Basic inclusion and disjointness invariants of Algorithm 1 (`alg:FingerprintContainer`). -/
theorem hContainer_invariants [Fintype V] (H : UniformHypergraph q V) (n : ℕ)
    {I : Finset V} (hI : IsHyperIndepSet H I) (t : ℕ) :
    hContainerFingerprint H n I t ⊆ I ∧
    (∀ x ∈ I, x ∉ hContainerFingerprint H n I t → x ∈ hContainerSet H n I t) ∧
    Disjoint (hContainerFingerprint H n I t) (hContainerSet H n I t) := by
  let _ : DecidableEq V := Classical.decEq V
  have h := hContainerPair_invariants H n hI t
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Monotonicity of the fingerprint sequence `F_0 ⊆ F_1 ⊆ …`. -/
theorem hContainerFingerprint_mono [Fintype V] (H : UniformHypergraph q V) (n : ℕ)
    {I : Finset V} (hI : IsHyperIndepSet H I) :
    Monotone (hContainerFingerprint H n I) := by
  let _ : DecidableEq V := Classical.decEq V
  refine monotone_nat_of_le_succ fun t => ?_
  have h := hContainerPair_invariants H n hI t
  exact (hContainerStep_invariants H n hI _ h.1 h.2.1 h.2.2.1).2.2.2.1

/-- Antitonicity of the container sequence `V = C_0 ⊇ C_1 ⊇ …`. -/
theorem hContainerSet_antitone [Fintype V] (H : UniformHypergraph q V) (n : ℕ)
    {I : Finset V} (hI : IsHyperIndepSet H I) :
    Antitone (hContainerSet H n I) := by
  let _ : DecidableEq V := Classical.decEq V
  refine antitone_nat_of_succ_le fun t => ?_
  have h := hContainerPair_invariants H n hI t
  exact (hContainerStep_invariants H n hI _ h.1 h.2.1 h.2.2.1).2.2.2.2.1

/-- Upper bound `|F_t(I)| ≤ t (q - 1)` for `q ≥ 2`. -/
theorem card_hContainerFingerprint_le [Fintype V] (H : UniformHypergraph q V) (n : ℕ)
    (hq : 2 ≤ q) {I : Finset V} (hI : IsHyperIndepSet H I) (t : ℕ) :
    #(hContainerFingerprint H n I t) ≤ t * (q - 1) := by
  let _ : DecidableEq V := Classical.decEq V
  exact (hContainerPair_invariants H n hI t).2.2.2 hq

/-- Lower bound `t ≤ |F_t(I)|` whenever `t * (q - 1) ≤ |I|` (so the loop never exhausts `I`
early). -/
theorem le_card_hContainerFingerprint [Fintype V] (H : UniformHypergraph q V) (n : ℕ)
    (hq : 2 ≤ q) {I : Finset V} (hI : IsHyperIndepSet H I) :
    ∀ t : ℕ, t * (q - 1) ≤ #I → t ≤ #(hContainerFingerprint H n I t) := by
  let _ : DecidableEq V := Classical.decEq V
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
      intro ht
      have ht' : t * (q - 1) < #I := by
        have : 1 ≤ q - 1 := by omega
        nlinarith
      have hinv := hContainerPair_invariants H n hI t
      have hcard_lt : #(hContainerPair H n I t).1 < #I := lt_of_le_of_lt (hinv.2.2.2 hq) ht'
      have hne : ∃ x, x ∈ I ∧ x ∈ (hContainerPair H n I t).2 := by
        have hsd : (I \ (hContainerPair H n I t).1).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset hinv.1]
          omega
        rcases hsd with ⟨x, hx⟩
        rcases Finset.mem_sdiff.mp hx with ⟨hxI, hxnot⟩
        exact ⟨x, hxI, hinv.2.1 x hxI hxnot⟩
      have hstep := hContainerStep_invariants H n hI _ hinv.1 hinv.2.1 hinv.2.2.1
      have h1 := hstep.2.2.2.2.2.2 hne
      have h2 := ih (by nlinarith)
      exact Nat.le_trans (Nat.add_le_add_right h2 1) h1

/-- **Proposition `prop:container-closure` (`main.tex:589-595`)** (strong form):
for every `s ≤ t`, running Algorithm 1 on input `F_t(I)` produces the exact same `(F_s, C_s)`
pair as running it on `I`. -/
private lemma hContainerPair_fingerprint_eq_of_le [Fintype V] [DecidableEq V]
    (H : UniformHypergraph q V) (n : ℕ) {I : Finset V} (hI : IsHyperIndepSet H I) {t : ℕ} :
    ∀ s : ℕ, s ≤ t →
      hContainerPair H n (hContainerPair H n I t).1 s = hContainerPair H n I s := by
  set Ft := (hContainerPair H n I t).1
  have hFtI : Ft ⊆ I := (hContainerPair_invariants H n hI t).1
  have hmono : Monotone (fun r => (hContainerPair H n I r).1) :=
    monotone_nat_of_le_succ fun r => by
      have h := hContainerPair_invariants H n hI r
      exact (hContainerStep_invariants H n hI _ h.1 h.2.1 h.2.2.1).2.2.2.1
  intro s hs
  induction s with
  | zero => rfl
  | succ s ih =>
      have ihs := ih (Nat.le_of_succ_le hs)
      simp only [hContainerPair, ihs]
      set p := hContainerPair H n I s
      have hFsucc_le : (hContainerStep H n I p).1 ⊆ Ft := hmono hs
      by_cases hI' : (I ∩ p.2).Nonempty
      · set v := argmaxBy (I ∩ p.2) hI' (maxSubDeg H n p.2)
        have hIeq := hContainerStep_pos H n I p hI'
        dsimp only at hIeq
        rw [hIeq] at hFsucc_le ⊢
        have hvC : v ∈ p.2 := (Finset.mem_inter.mp (argmaxBy_mem _ _ _)).2
        have hvFt : v ∈ Ft := hFsucc_le (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        have hFt : (Ft ∩ p.2).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hvFt, hvC⟩⟩
        have hFteq := hContainerStep_pos H n Ft p hFt
        dsimp only at hFteq
        rw [hFteq]
        have hv_eq : argmaxBy (Ft ∩ p.2) hFt (maxSubDeg H n p.2) = v :=
          argmaxBy_eq_of_subset (Finset.inter_subset_inter_right hFtI) hI' hFt
            (maxSubDeg H n p.2) (Finset.mem_inter.mpr ⟨hvFt, hvC⟩)
        set D := bestSubSet H n p.2 v
        set U₀ := D.erase v
        set E₀ := (H.edges.filter fun e => e ⊆ D ∧ v ∈ e).image fun e => e.erase v
        have hres_sub : (hInnerLoop I (q - 1) U₀ E₀).1 ⊆ Ft :=
          ((Finset.subset_insert v _).trans Finset.subset_union_right).trans hFsucc_le
        have hloop_eq := hInnerLoop_eq_of_subset hFtI (q - 1) U₀ E₀ hres_sub
        have hcongr : ∀ (v₁ v₂ : V), v₁ = v₂ →
            ∀ (a b : Finset V × Finset V), a = b →
              (p.1 ∪ insert v₁ a.1,
                p.2 \ ((p.2.filter fun w => maxSubDeg H n p.2 v₁ < maxSubDeg H n p.2 w) ∪
                  a.2 ∪ insert v₁ a.1)) =
              (p.1 ∪ insert v₂ b.1,
                p.2 \ ((p.2.filter fun w => maxSubDeg H n p.2 v₂ < maxSubDeg H n p.2 w) ∪
                  b.2 ∪ insert v₂ b.1)) := by
          rintro _ v₂ rfl _ b rfl; rfl
        refine hcongr _ v hv_eq _ _ ?_
        rw [hv_eq]
        exact hloop_eq
      · have hFt : ¬ (Ft ∩ p.2).Nonempty := fun h =>
          hI' (h.mono (Finset.inter_subset_inter_right hFtI))
        rw [hContainerStep_neg H n I p hI'] at hFsucc_le ⊢
        rw [hContainerStep_neg H n Ft p hFt]
        have hEq : Ft = I := Finset.Subset.antisymm hFtI hFsucc_le
        rw [hEq]

/-- **Proposition `prop:container-closure` (`main.tex:589-595`)**:
for any hypergraph `H`, independent set `I`, and `t`, `C_t(F_t(I)) = C_t(I)`. -/
theorem hContainer_closure [Fintype V] (H : UniformHypergraph q V) (n : ℕ)
    {I : Finset V} (hI : IsHyperIndepSet H I) (t : ℕ) :
    hContainerSet H n (hContainerFingerprint H n I t) t = hContainerSet H n I t := by
  let _ : DecidableEq V := Classical.decEq V
  exact congrArg Prod.snd (hContainerPair_fingerprint_eq_of_le H n hI t le_rfl)

/-- Idempotence of the `t`-th fingerprint: `F_t(F_t(I)) = F_t(I)`. -/
theorem hContainerFingerprint_idem [Fintype V] (H : UniformHypergraph q V) (n : ℕ)
    {I : Finset V} (hI : IsHyperIndepSet H I) (t : ℕ) :
    hContainerFingerprint H n (hContainerFingerprint H n I t) t =
      hContainerFingerprint H n I t := by
  let _ : DecidableEq V := Classical.decEq V
  exact congrArg Prod.fst (hContainerPair_fingerprint_eq_of_le H n hI t le_rfl)

end InnerAndOuterInvariants

/-! ### 5. Proposition `prop:container-degree` (Maximum `(≤ n)`-Degree Bound) -/

section ContainerDegreeBound

variable {q : ℕ} {V : Type*}

/-- Absorption identity for binomial coefficients in `ℝ`:
`m * C(m - 1, ℓ - 1) = ℓ * C(m, ℓ)` for `1 ≤ ℓ ≤ m`. -/
private lemma mul_choose_pred_eq (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) :
    (m : ℝ) * ((m - 1).choose (ℓ - 1) : ℝ) = (ℓ : ℝ) * (m.choose ℓ : ℝ) := by
  cases m with
  | zero => omega
  | succ m =>
      cases ℓ with
      | zero => omega
      | succ ℓ =>
          have hnat : (m + 1) * m.choose ℓ = (ℓ + 1) * (m + 1).choose (ℓ + 1) := by
            simpa [mul_comm] using Nat.add_one_mul_choose_eq m ℓ
          exact_mod_cast hnat

/-- Inductive edge-count bound for `hInnerLoop` (`main.tex:640-652`):
if `#(hInnerLoop I ℓ U E).2 ≤ k * n / t`, `#U ≤ n - (q - ℓ)`, `1 ≤ ℓ ≤ q - 1`, and `2 q ≤ n`,
then `#E ≤ (2 * k * ℓ / t) * C(n - (q - ℓ), ℓ)`. -/
private lemma hInnerLoop_card_edges_le [DecidableEq V] (I : Finset V) (q n k t : ℕ)
    (hq : 2 ≤ q) (h2qn : 2 * q ≤ n) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ q - 1 →
    ∀ (U : Finset V) (E : Finset (Finset V)),
      (∀ e ∈ E, e ⊆ U ∧ e.card = ℓ) →
      #U ≤ n - (q - ℓ) →
      (#(hInnerLoop I ℓ U E).2 : ℝ) ≤ ((k * n : ℕ) : ℝ) / (t : ℝ) →
      (#E : ℝ) ≤ (2 * (k : ℝ) * (ℓ : ℝ) / (t : ℝ)) * (((n - (q - ℓ)).choose ℓ : ℕ) : ℝ) := by
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  intro ℓ
  induction ℓ with
  | zero => intro h; omega
  | succ ℓ ih =>
      cases ℓ with
      | zero =>
          -- Base case `ℓ = 1`
          intro _ _ U E hE _ hrem
          have hsub : E ⊆ ((hInnerLoop I 1 U E).2).image fun v => ({v} : Finset V) := by
            intro e he
            rcases Finset.card_eq_one.mp (hE e he).2 with ⟨v, rfl⟩
            refine Finset.mem_image.mpr ⟨v, ?_, rfl⟩
            dsimp only [hInnerLoop]
            exact Finset.mem_filter.mpr ⟨(hE {v} he).1 (Finset.mem_singleton_self v), he⟩
          have hcardE : #E ≤ #(hInnerLoop I 1 U E).2 :=
            (Finset.card_le_card hsub).trans Finset.card_image_le
          have hcardE_real : (#E : ℝ) ≤ ((k * n : ℕ) : ℝ) / (t : ℝ) :=
            (by exact_mod_cast hcardE : (#E : ℝ) ≤ (#(hInnerLoop I 1 U E).2 : ℝ)).trans hrem
          have hchoose : (n - (q - 1)).choose 1 = n - (q - 1) := Nat.choose_one_right _
          rw [hchoose]
          have h2nq : (n : ℝ) ≤ 2 * ((n - (q - 1) : ℕ) : ℝ) := by
            have : n ≤ 2 * (n - (q - 1)) := by omega
            exact_mod_cast this
          calc (#E : ℝ) ≤ ((k * n : ℕ) : ℝ) / (t : ℝ) := hcardE_real
            _ = (k : ℝ) * (n : ℝ) / (t : ℝ) := by push_cast; ring
            _ ≤ (k : ℝ) * (2 * ((n - (q - 1) : ℕ) : ℝ)) / (t : ℝ) := by gcongr
            _ = (2 * (k : ℝ) * ((1 : ℕ) : ℝ) / (t : ℝ)) * ((n - (q - 1) : ℕ) : ℝ) := by
                push_cast; ring
      | succ ℓ' =>
          set m := ℓ' + 2
          intro _ hm_le U E hE hU hrem
          by_contra hgt
          push Not at hgt
          have hEpos : 0 < #E := by
            have hrhs : (0 : ℝ) ≤ (2 * (k : ℝ) * (m : ℝ) / (t : ℝ)) *
                (((n - (q - m)).choose m : ℕ) : ℝ) := by positivity
            have : (0 : ℝ) < (#E : ℝ) := lt_of_le_of_lt hrhs hgt
            exact_mod_cast this
          obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hEpos
          have hmleU : m ≤ #U := by
            rw [← (hE e₀ he₀).2]
            exact Finset.card_le_card (hE e₀ he₀).1
          set N := n - (q - m)
          have hN_ge_m : m ≤ N := by omega
          have h2N_gt : (n : ℝ) < 2 * (N : ℝ) := by
            have : n < 2 * N := by omega
            exact_mod_cast this
          have hUpos : (0 : ℝ) < (#U : ℝ) := by exact_mod_cast (show 0 < #U by omega)
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
          have hchU_pos : (0 : ℝ) < ((#U - 1).choose (m - 1) : ℝ) := by
            exact_mod_cast Nat.choose_pos (show m - 1 ≤ #U - 1 by omega)
          have hchN_pos : (0 : ℝ) < ((N - 1).choose (m - 1) : ℝ) := by
            exact_mod_cast Nat.choose_pos (show m - 1 ≤ N - 1 by omega)
          have hch_mono : ((#U - 1).choose (m - 1) : ℝ) ≤ ((N - 1).choose (m - 1) : ℝ) := by
            exact_mod_cast Nat.choose_le_choose (m - 1) (show #U - 1 ≤ N - 1 by omega)
          have habs := mul_choose_pred_eq N m (by omega) hN_ge_m
          set deg : V → ℕ := fun w => #(E.filter fun e => w ∈ e)
          set high := U.filter fun w => ((m - 1 : ℕ) * #E : ℝ) / (#U : ℝ) < (deg w : ℝ)
          have hhigh_lb : (#E : ℝ) / ((#U - 1).choose (m - 1) : ℝ) ≤ (#high : ℝ) := by
            have h0 := hypergraph_edges_bound_finset (show 2 ≤ m by omega) U E hE
            dsimp only at h0
            refine h0.trans_eq ?_
            congr 2
          have hhigh_gt : ((k * n : ℕ) : ℝ) / (t : ℝ) < (#high : ℝ) := by
            have h1 : (2 * (k : ℝ) * (N : ℝ)) / (t : ℝ) <
                (#E : ℝ) / ((#U - 1).choose (m - 1) : ℝ) := by
              rw [lt_div_iff₀ hchU_pos]
              have hstep : (2 * (k : ℝ) * (N : ℝ) / (t : ℝ)) * ((#U - 1).choose (m - 1) : ℝ) ≤
                  (2 * (k : ℝ) * (N : ℝ) / (t : ℝ)) * ((N - 1).choose (m - 1) : ℝ) := by gcongr
              have heq : (2 * (k : ℝ) * (N : ℝ) / (t : ℝ)) * ((N - 1).choose (m - 1) : ℝ) =
                  (2 * (k : ℝ) * (m : ℝ) / (t : ℝ)) * ((N.choose m : ℕ) : ℝ) := by
                calc (2 * (k : ℝ) * (N : ℝ) / (t : ℝ)) * ((N - 1).choose (m - 1) : ℝ)
                    = (2 * (k : ℝ) / (t : ℝ)) * ((N : ℝ) * ((N - 1).choose (m - 1) : ℝ)) := by ring
                  _ = (2 * (k : ℝ) / (t : ℝ)) * ((m : ℝ) * (N.choose m : ℝ)) := by rw [habs]
                  _ = (2 * (k : ℝ) * (m : ℝ) / (t : ℝ)) * ((N.choose m : ℕ) : ℝ) := by ring
              linarith
            have h2 : ((k * n : ℕ) : ℝ) / (t : ℝ) < (2 * (k : ℝ) * (N : ℝ)) / (t : ℝ) := by
              have : (k : ℝ) * (n : ℝ) < 2 * (k : ℝ) * (N : ℝ) := by nlinarith
              push_cast
              exact div_lt_div_of_pos_right this htpos
            exact h2.trans (h1.trans_le hhigh_lb)
          have hthresh_gt : (2 * (k : ℝ) * ((m - 1 : ℕ) : ℝ) / (t : ℝ)) *
              (((N - 1).choose (m - 1) : ℕ) : ℝ) <
              ((m - 1 : ℕ) * #E : ℝ) / (#U : ℝ) := by
            have hUN : (#U : ℝ) ≤ (N : ℝ) := by exact_mod_cast hU
            have h1 : (2 * (k : ℝ) * ((m - 1 : ℕ) : ℝ) / (t : ℝ)) *
                (((N - 1).choose (m - 1) : ℕ) : ℝ) =
                ((m - 1 : ℕ) : ℝ) * ((2 * (k : ℝ) * (m : ℝ) / (t : ℝ)) *
                  ((N.choose m : ℕ) : ℝ)) / (N : ℝ) := by
              have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
              field_simp [hNne, htpos.ne']
              nlinarith [habs]
            have h2 : ((m - 1 : ℕ) : ℝ) * ((2 * (k : ℝ) * (m : ℝ) / (t : ℝ)) *
                  ((N.choose m : ℕ) : ℝ)) / (N : ℝ) <
                ((m - 1 : ℕ) : ℝ) * (#E : ℝ) / (N : ℝ) := by
              have hm1pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
                exact_mod_cast (show 0 < m - 1 by omega)
              have := mul_lt_mul_of_pos_left hgt hm1pos
              exact div_lt_div_of_pos_right this hNpos
            have h3 : ((m - 1 : ℕ) : ℝ) * (#E : ℝ) / (N : ℝ) ≤
                ((m - 1 : ℕ) * #E : ℝ) / (#U : ℝ) := by
              have hm1E : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * (#E : ℝ) := by positivity
              simpa [mul_assoc] using div_le_div_of_nonneg_left hm1E hUpos hUN
            linarith
          have hloop_def : (hInnerLoop I m U E).2 =
              if h : (I ∩ U).Nonempty then
                let v := argmaxBy (I ∩ U) h deg
                (U.filter fun w => deg v < deg w) ∪
                  (hInnerLoop I (ℓ' + 1) (U.erase v)
                    ((E.filter fun e => v ∈ e).image fun e => e.erase v)).2
              else U := by
            simp only [m, hInnerLoop]
            split_ifs <;> rfl
          rw [hloop_def] at hrem
          split_ifs at hrem with hne
          · set v := argmaxBy (I ∩ U) hne deg
            set U' := U.erase v
            set E' := (E.filter fun e => v ∈ e).image fun e => e.erase v
            have hvU : v ∈ U := (Finset.mem_inter.mp (argmaxBy_mem _ _ _)).2
            have hNsub : n - (q - (ℓ' + 1)) = N - 1 := by omega
            have hm1 : m - 1 = ℓ' + 1 := by omega
            by_cases hdv : (2 * (k : ℝ) * ((ℓ' + 1 : ℕ) : ℝ) / (t : ℝ)) *
                (((n - (q - (ℓ' + 1))).choose (ℓ' + 1) : ℕ) : ℝ) < (deg v : ℝ)
            · have hcardE' : #E' = deg v := by
                refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
                have h1 : v ∈ e₁ := (Finset.mem_filter.mp he₁).2
                have h2 : v ∈ e₂ := (Finset.mem_filter.mp he₂).2
                rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
              have hE'_unif : ∀ e' ∈ E', e' ⊆ U' ∧ e'.card = ℓ' + 1 := by
                intro e' he'
                rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
                rcases Finset.mem_filter.mp he with ⟨heE, hve⟩
                refine ⟨Finset.erase_subset_erase v (hE e heE).1, ?_⟩
                rw [Finset.card_erase_of_mem hve, (hE e heE).2]; omega
              have hU'_le : #U' ≤ n - (q - (ℓ' + 1)) := by
                rw [Finset.card_erase_of_mem hvU]; omega
              have hrem' : (#(hInnerLoop I (ℓ' + 1) U' E').2 : ℝ) ≤
                  ((k * n : ℕ) : ℝ) / (t : ℝ) := by
                have hsub : (hInnerLoop I (ℓ' + 1) U' E').2 ⊆
                    (U.filter fun w => deg v < deg w) ∪ (hInnerLoop I (ℓ' + 1) U' E').2 :=
                  Finset.subset_union_right
                have hle : (#(hInnerLoop I (ℓ' + 1) U' E').2 : ℝ) ≤
                    (#((U.filter fun w => deg v < deg w) ∪
                      (hInnerLoop I (ℓ' + 1) U' E').2) : ℝ) := by
                  exact_mod_cast Finset.card_le_card hsub
                exact hle.trans hrem
              have hih := ih (by omega) (by omega) U' E' hE'_unif hU'_le hrem'
              rw [hcardE'] at hih
              linarith
            · push Not at hdv
              have hsub_high : high ⊆
                  (U.filter fun w => deg v < deg w) ∪ (hInnerLoop I (ℓ' + 1) U' E').2 := by
                intro w hw
                refine Finset.mem_union_left _ ?_
                rcases Finset.mem_filter.mp hw with ⟨hwU, hdw⟩
                refine Finset.mem_filter.mpr ⟨hwU, ?_⟩
                rw [hNsub, ← hm1] at hdv
                have hlt_real : (deg v : ℝ) < (deg w : ℝ) :=
                  lt_of_le_of_lt (le_trans hdv hthresh_gt.le) hdw
                exact_mod_cast hlt_real
              have hle_rem : (#high : ℝ) ≤ ((k * n : ℕ) : ℝ) / (t : ℝ) :=
                (show (#high : ℝ) ≤ _ by exact_mod_cast Finset.card_le_card hsub_high).trans hrem
              linarith
          · have hsub_high : high ⊆ U := Finset.filter_subset _ _
            have hle_rem : (#high : ℝ) ≤ ((k * n : ℕ) : ℝ) / (t : ℝ) :=
              (show (#high : ℝ) ≤ (#U : ℝ) by
                exact_mod_cast Finset.card_le_card hsub_high).trans hrem
            linarith

/-- **Proposition `prop:container-degree` (`main.tex:625-629`)** (tight `q - 1` form):
for any `q`-uniform hypergraph `H` (`2 ≤ q`, `2 q ≤ n`) with `|V| ≤ k * n` (`1 ≤ k`),
any independent set `I`, and any `t ≥ 1`, every `(≤ n)`-subgraph `D ⊆ C_t(I)` has maximum
degree at most `(2 * k * (q - 1) / t) * C(n - 1, q - 1)`. -/
theorem hContainer_maxSubDeg_le_pred [Fintype V] (H : UniformHypergraph q V) {n k t : ℕ}
    (hq : 2 ≤ q) (h2qn : 2 * q ≤ n) (hk : 1 ≤ k) (hV : Fintype.card V ≤ k * n) (ht : 1 ≤ t)
    {I : Finset V} (hI : IsHyperIndepSet H I)
    {D : Finset V} (hDC : D ⊆ hContainerSet H n I t) (hDn : D.card ≤ n) (w : V) :
    (hDegIn H D w : ℝ) ≤
      (2 * (k : ℝ) * ((q - 1 : ℕ) : ℝ) / (t : ℝ)) * (((n - 1).choose (q - 1) : ℕ) : ℝ) := by
  let _ : DecidableEq V := Classical.decEq V
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  by_cases hall : ∀ j < t, (I ∩ hContainerSet H n I j).Nonempty
  · -- Average container drop over `j ∈ Finset.range t`
    have hsum_drop : ∑ j ∈ Finset.range t,
        #(hContainerSet H n I j \ hContainerSet H n I (j + 1)) =
        #(hContainerSet H n I 0) - #(hContainerSet H n I t) := by
      have hanti := hContainerSet_antitone H n hI
      have hgen : ∀ m : ℕ, ∑ j ∈ Finset.range m,
          #(hContainerSet H n I j \ hContainerSet H n I (j + 1)) + #(hContainerSet H n I m) =
          #(hContainerSet H n I 0) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
            rw [Finset.sum_range_succ]
            have hsub : hContainerSet H n I (m + 1) ⊆ hContainerSet H n I m :=
              hanti (Nat.le_succ m)
            have hsd : #(hContainerSet H n I m \ hContainerSet H n I (m + 1)) +
                #(hContainerSet H n I (m + 1)) = #(hContainerSet H n I m) := by
              rw [Finset.card_sdiff_of_subset hsub]
              exact Nat.sub_add_cancel (Finset.card_le_card hsub)
            omega
      have := hgen t
      omega
    have hsum_le : (∑ j ∈ Finset.range t,
        (#(hContainerSet H n I j \ hContainerSet H n I (j + 1)) : ℝ)) ≤ ((k * n : ℕ) : ℝ) := by
      have hnat : ∑ j ∈ Finset.range t,
          #(hContainerSet H n I j \ hContainerSet H n I (j + 1)) ≤ k * n := by
        rw [hsum_drop, hContainerSet_zero, Finset.card_univ]
        exact (Nat.sub_le _ _).trans hV
      exact_mod_cast hnat
    have hex : ∃ j ∈ Finset.range t,
        (#(hContainerSet H n I j \ hContainerSet H n I (j + 1)) : ℝ) ≤
          ((k * n : ℕ) : ℝ) / (t : ℝ) := by
      by_contra hnone
      push Not at hnone
      have hlt : ∑ _j ∈ Finset.range t, (((k * n : ℕ) : ℝ) / (t : ℝ)) <
          ∑ j ∈ Finset.range t,
            (#(hContainerSet H n I j \ hContainerSet H n I (j + 1)) : ℝ) :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hnone
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
      have heq : (t : ℝ) * (((k * n : ℕ) : ℝ) / (t : ℝ)) = ((k * n : ℕ) : ℝ) := by
        field_simp [htpos.ne']
      linarith
    obtain ⟨j, hj_mem, hj_drop⟩ := hex
    have hjt : j < t := Finset.mem_range.mp hj_mem
    have hj_ne : (I ∩ hContainerSet H n I j).Nonempty := hall j hjt
    set Cj := hContainerSet H n I j
    set v := argmaxBy (I ∩ Cj) hj_ne (maxSubDeg H n Cj)
    set Xq := Cj.filter fun x => maxSubDeg H n Cj v < maxSubDeg H n Cj x
    set Dbest := bestSubSet H n Cj v
    set U₀ := Dbest.erase v
    set E₀ := (H.edges.filter fun e => e ⊆ Dbest ∧ v ∈ e).image fun e => e.erase v
    set res := hInnerLoop I (q - 1) U₀ E₀
    have hCsucc : hContainerSet H n I (j + 1) = Cj \ (Xq ∪ res.2 ∪ insert v res.1) := by
      have hpos := hContainerStep_pos H n I (hContainerPair H n I j) hj_ne
      exact congrArg Prod.snd hpos
    have hmv_le : (maxSubDeg H n Cj v : ℝ) ≤
        (2 * (k : ℝ) * ((q - 1 : ℕ) : ℝ) / (t : ℝ)) * (((n - 1).choose (q - 1) : ℕ) : ℝ) := by
      by_cases hmv0 : maxSubDeg H n Cj v = 0
      · rw [hmv0, Nat.cast_zero]; positivity
      · have hdegpos : 0 < hDegIn H Dbest v := by
          rw [hDegIn_bestSubSet]; exact Nat.pos_of_ne_zero hmv0
        have hvD : v ∈ Dbest := by
          by_contra hvnot
          rw [hDegIn_eq_zero_of_notMem hvnot] at hdegpos
          omega
        have hcardE₀ : #E₀ = maxSubDeg H n Cj v := by
          rw [← hDegIn_bestSubSet H n Cj v, hDegIn_eq_card]
          refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
          have h1 : v ∈ e₁ := (Finset.mem_filter.mp he₁).2.2
          have h2 : v ∈ e₂ := (Finset.mem_filter.mp he₂).2.2
          rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
        have hE₀_unif : ∀ e' ∈ E₀, e' ⊆ U₀ ∧ e'.card = q - 1 := by
          intro e' he'
          rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
          rcases Finset.mem_filter.mp he with ⟨heH, heD, hve⟩
          refine ⟨Finset.erase_subset_erase v heD, ?_⟩
          rw [Finset.card_erase_of_mem hve, H.edge_card e heH]
        have hU₀_le : #U₀ ≤ n - (q - (q - 1)) := by
          rw [Finset.card_erase_of_mem hvD]
          have hDle : #Dbest ≤ n := bestSubSet_card_le H n Cj v
          omega
        have hres_sub_drop : res.2 ⊆ Cj \ hContainerSet H n I (j + 1) := by
          intro x hx
          have hxU₀ : x ∈ U₀ := hInnerLoop_snd_subset I (q - 1) U₀ E₀ hx
          have hxCj : x ∈ Cj := bestSubSet_subset H n Cj v (Finset.mem_of_mem_erase hxU₀)
          rw [Finset.mem_sdiff, hCsucc]
          refine ⟨hxCj, fun hmem => ?_⟩
          exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
        have hrem_le : (#res.2 : ℝ) ≤ ((k * n : ℕ) : ℝ) / (t : ℝ) :=
          (show (#res.2 : ℝ) ≤ (#(Cj \ hContainerSet H n I (j + 1)) : ℝ) by
            exact_mod_cast Finset.card_le_card hres_sub_drop).trans hj_drop
        have hbound := hInnerLoop_card_edges_le I q n k t hq h2qn hk ht (q - 1)
          (by omega) le_rfl U₀ E₀ hE₀_unif hU₀_le hrem_le
        have hn1 : n - (q - (q - 1)) = n - 1 := by omega
        rw [hcardE₀, hn1] at hbound
        exact hbound
    by_cases hwD : w ∈ D
    · have hanti := hContainerSet_antitone H n hI
      have hwCt : w ∈ hContainerSet H n I t := hDC hwD
      have hwCsucc : w ∈ hContainerSet H n I (j + 1) := hanti (Nat.succ_le_of_lt hjt) hwCt
      rw [hCsucc, Finset.mem_sdiff] at hwCsucc
      have hw_not_Xq : w ∉ Xq := fun hx => hwCsucc.2
        (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
      simp only [Xq, Finset.mem_filter, hwCsucc.1, true_and, not_lt] at hw_not_Xq
      have hDCj : D ⊆ Cj := hDC.trans (hanti hjt.le)
      have hdeg_le : hDegIn H D w ≤ maxSubDeg H n Cj v :=
        (hDegIn_le_maxSubDeg H n hDCj hDn w).trans hw_not_Xq
      exact (show (hDegIn H D w : ℝ) ≤ (maxSubDeg H n Cj v : ℝ) by
        exact_mod_cast hdeg_le).trans hmv_le
    · rw [hDegIn_eq_zero_of_notMem hwD, Nat.cast_zero]
      positivity
  · push Not at hall
    obtain ⟨j, hjt, hj_empty⟩ := hall
    have hCsucc_empty : hContainerSet H n I (j + 1) = ∅ := by
      have hnot : ¬ (I ∩ (hContainerPair H n I j).2).Nonempty := by
        simpa [hContainerSet, Finset.not_nonempty_iff_eq_empty] using hj_empty
      exact congrArg Prod.snd (hContainerStep_neg H n I (hContainerPair H n I j) hnot)
    have hCt_empty : hContainerSet H n I t = ∅ := by
      have hsub := hContainerSet_antitone H n hI (Nat.succ_le_of_lt hjt)
      rw [hCsucc_empty, Finset.subset_empty] at hsub
      exact hsub
    have hD_empty : D = ∅ := Finset.subset_empty.mp (hCt_empty ▸ hDC)
    rw [hD_empty, hDegIn_eq_zero_of_notMem (Finset.notMem_empty w), Nat.cast_zero]
    positivity

/-- **Proposition `prop:container-degree` (`main.tex:625-629`)**:
for any `q`-uniform hypergraph `H` (`2 ≤ q`, `2 q ≤ n`) with `|V| ≤ k * n` (`1 ≤ k`),
any independent set `I`, and any `t ≥ 1`, every `(≤ n)`-subgraph `D ⊆ C_t(I)` has maximum
degree at most `(2 * k * q / t) * C(n - 1, q - 1)`. -/
theorem hContainer_maxSubDeg_le [Fintype V] (H : UniformHypergraph q V) {n k t : ℕ}
    (hq : 2 ≤ q) (h2qn : 2 * q ≤ n) (hk : 1 ≤ k) (hV : Fintype.card V ≤ k * n) (ht : 1 ≤ t)
    {I : Finset V} (hI : IsHyperIndepSet H I)
    {D : Finset V} (hDC : D ⊆ hContainerSet H n I t) (hDn : D.card ≤ n) (w : V) :
    (hDegIn H D w : ℝ) ≤
      (2 * (k : ℝ) * (q : ℝ) / (t : ℝ)) * (((n - 1).choose (q - 1) : ℕ) : ℝ) := by
  have h := hContainer_maxSubDeg_le_pred H hq h2qn hk hV ht hI hDC hDn w
  have hqm1 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
  refine h.trans ?_
  gcongr

end ContainerDegreeBound

end Papers.arxiv_2403_18777

