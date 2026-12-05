module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Keerthan, B Srivathsan, R Venkatesh,
   Sagar Verma, "Deterministic Suffix-reading Automata", arXiv:2410.22761,
   https://arxiv.org/abs/2410.22761. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import Papers.arxiv_2410_22761.ComplexityGadget
public import Papers.arxiv_2410_22761.ComplexityNP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListToBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity of DSA Minimization: NP-Hardness and NP-Completeness

This file completes Theorem 4 (`thm:np-complete`, `main.tex:1791-1985`) by giving a polynomial-time
Karp reduction `vcToDSAMin` from `Cslib.Complexity.VertexCover` to `DSAMinimization` via the
repaired threshold `k = (k' + 2) * (2 * Δ) + (2 * Δ - 1)` on the normalized graph `normGraphOf G`
(which appends an apex vertex adjacent to all `n` distinct vertices of `G` together with two
pendant leaves, shifting the minimum vertex cover by `+1` and ensuring every pair of vertices is
separated by an incident edge).

## Main results

* `vcToDSAMin_mem_iff`: `vcToDSAMin x ∈ DSAMinimization ↔ x ∈ Cslib.Complexity.VertexCover`.
* `computableInPolyTime_vcToDSAMin`: `vcToDSAMin` is computable in polynomial time.
* `polyTimeReducible_VertexCover_DSAMinimization`: Karp reduction from `VertexCover`.
* `DSAMinimization_npHard`: `DSAMinimization` is `NP`-hard.
* `DSAMinimization_npComplete`: **Theorem 4 (`thm:np-complete`)** — `DSAMinimization` is
  `NP`-complete.
-/

public section

namespace Papers.arxiv_2410_22761

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Alphabet Relabeling of DSAs and DFA Isomorphism Transport -/

/-- Relabel the alphabet of a DSA along an equivalence `e : α ≃ β`. -/
def DSA.mapAlpha {α β σ : Type*} [DecidableEq β] [DecidableEq σ]
    (e : α ≃ β) (A : DSA α σ) : DSA β σ where
  start := A.start
  accept := A.accept
  transitions := A.transitions.image fun t => (t.1, t.2.1.map e, t.2.2)
  nonempty_label := by
    intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp ht
    exact mt List.map_eq_nil_iff.mp (A.nonempty_label t₀ ht₀)
  deterministic := by
    intro q l q₁ q₂ h₁ h₂
    obtain ⟨⟨a₁, l₁, b₁⟩, hm₁, he₁⟩ := Finset.mem_image.mp h₁
    obtain ⟨⟨a₂, l₂, b₂⟩, hm₂, he₂⟩ := Finset.mem_image.mp h₂
    simp only [Prod.mk.injEq] at he₁ he₂
    rcases he₁ with ⟨rfl, hl₁, rfl⟩
    rcases he₂ with ⟨hq, hl₂, rfl⟩
    subst hq
    have hl : l₁ = l₂ := List.map_injective_iff.mpr e.injective (hl₁.trans hl₂.symm)
    subst hl
    exact A.deterministic a₂ l₁ b₁ b₂ hm₁ hm₂

private theorem DSA.mem_transitions_mapAlpha {α β σ : Type*} [DecidableEq β] [DecidableEq σ]
    (e : α ≃ β) (A : DSA α σ) (q q' : σ) (l : List α) :
    (q, l.map e, q') ∈ (A.mapAlpha e).transitions ↔ (q, l, q') ∈ A.transitions := by
  change (q, l.map e, q') ∈ A.transitions.image (fun t => (t.1, t.2.1.map e, t.2.2)) ↔ _
  simp only [Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, m, b⟩, hm, rfl, hl, rfl⟩
    have := List.map_injective_iff.mpr e.injective hl
    rwa [← this]
  · intro h
    exact ⟨(q, l, q'), h, rfl, rfl, rfl⟩

private theorem DSA.size_mapAlpha {α β σ : Type*} [Fintype σ] [DecidableEq β] [DecidableEq σ]
    (e : α ≃ β) (A : DSA α σ) : (A.mapAlpha e).size = A.size := by
  let f : σ × List α × σ → σ × List β × σ := fun t => (t.1, t.2.1.map e, t.2.2)
  have hf : Function.Injective f := by
    intro ⟨a₁, l₁, b₁⟩ ⟨a₂, l₂, b₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (List.map_injective_iff.mpr e.injective h.2.1) h.2.2)
  rw [DSA.size_eq, DSA.size_eq]
  have htr : (A.mapAlpha e).transitions = A.transitions.image f := rfl
  rw [htr, Finset.card_image_of_injective _ hf, Finset.sum_image (fun _ _ _ _ h => hf h)]
  simp [f]

private theorem isPrefix_map_equiv {α β : Type*} (e : α ≃ β) {u w : List α} :
    u.map e <+: w.map e ↔ u <+: w := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r.map e.symm, List.map_injective_iff.mpr e.injective ?_⟩
    rw [List.map_append, List.map_map]
    simpa [Function.comp_def] using hr
  · rintro ⟨r, rfl⟩
    exact ⟨r.map e, by simp⟩

private theorem isSuffix_map_equiv {α β : Type*} (e : α ≃ β) {l w : List α} :
    l.map e <:+ w.map e ↔ l <:+ w := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p.map e.symm, List.map_injective_iff.mpr e.injective ?_⟩
    rw [List.map_append, List.map_map]
    simpa [Function.comp_def] using hp
  · rintro ⟨p, rfl⟩
    exact ⟨p.map e, by simp⟩

private theorem DSA.isMove_mapAlpha {α β σ : Type*} [DecidableEq β] [DecidableEq σ]
    (e : α ≃ β) (A : DSA α σ) {q q' : σ} {l w : List α} :
    (A.mapAlpha e).IsMove q (l.map e) (w.map e) q' ↔ A.IsMove q l w q' := by
  rw [DSA.isMove_iff, DSA.isMove_iff, DSA.mem_transitions_mapAlpha, isSuffix_map_equiv]
  have hmap_symm : ∀ v : List β, (v.map e.symm).map e = v := fun v => by
    rw [List.map_map]; simp [Function.comp_def]
  constructor
  · rintro ⟨ht, hsuf, hlong, hnopre⟩
    refine ⟨ht, hsuf, fun l' q'' ht' hsuf' => ?_, fun u hu hne l' q'' ht' hsuf' => ?_⟩
    · have h := hlong (l'.map e) q'' ((DSA.mem_transitions_mapAlpha e A q q'' l').mpr ht')
        ((isSuffix_map_equiv e).mpr hsuf')
      simpa using h
    · exact hnopre (u.map e) ((isPrefix_map_equiv e).mpr hu)
        (fun h => hne (List.map_injective_iff.mpr e.injective h))
        (l'.map e) q'' ((DSA.mem_transitions_mapAlpha e A q q'' l').mpr ht')
        ((isSuffix_map_equiv e).mpr hsuf')
  · rintro ⟨ht, hsuf, hlong, hnopre⟩
    refine ⟨ht, hsuf, fun l' q'' ht' hsuf' => ?_, fun u hu hne l' q'' ht' hsuf' => ?_⟩
    · rw [← hmap_symm l'] at ht' hsuf' ⊢
      have h := hlong (l'.map e.symm) q''
        ((DSA.mem_transitions_mapAlpha e A q q'' _).mp ht') ((isSuffix_map_equiv e).mp hsuf')
      simpa using h
    · rw [← hmap_symm u] at hu hne hsuf'
      rw [← hmap_symm l'] at ht' hsuf'
      exact hnopre (u.map e.symm) ((isPrefix_map_equiv e).mp hu)
        (fun h => hne (congrArg (List.map e) h))
        (l'.map e.symm) q'' ((DSA.mem_transitions_mapAlpha e A q q'' _).mp ht')
        ((isSuffix_map_equiv e).mp hsuf')

private theorem DSA.noMovePrefix_mapAlpha {α β σ : Type*} [DecidableEq β] [DecidableEq σ]
    (e : α ≃ β) (A : DSA α σ) {q : σ} {w : List α} :
    (A.mapAlpha e).NoMovePrefix q (w.map e) ↔ A.NoMovePrefix q w := by
  rw [DSA.noMovePrefix_iff, DSA.noMovePrefix_iff]
  have hmap_symm : ∀ v : List β, (v.map e.symm).map e = v := fun v => by
    rw [List.map_map]; simp [Function.comp_def]
  constructor
  · intro h u hu l q' ht hsuf
    exact h (u.map e) ((isPrefix_map_equiv e).mpr hu) (l.map e) q'
      ((DSA.mem_transitions_mapAlpha e A q q' l).mpr ht) ((isSuffix_map_equiv e).mpr hsuf)
  · intro h u hu l q' ht hsuf
    rw [← hmap_symm u] at hu hsuf
    rw [← hmap_symm l] at ht hsuf
    exact h (u.map e.symm) ((isPrefix_map_equiv e).mp hu) (l.map e.symm) q'
      ((DSA.mem_transitions_mapAlpha e A q q' _).mp ht) ((isSuffix_map_equiv e).mp hsuf)

private theorem DSA.runFrom_mapAlpha {α β σ : Type*} [DecidableEq β] [DecidableEq σ]
    (e : α ≃ β) (A : DSA α σ) {q q' : σ} {w rem : List α} :
    (A.mapAlpha e).RunFrom q (w.map e) q' (rem.map e) ↔ A.RunFrom q w q' rem := by
  have hmap_symm : ∀ v : List β, (v.map e.symm).map e = v := fun v => by
    rw [List.map_map]; simp [Function.comp_def]
  constructor
  · intro hr
    generalize hw : w.map e = w' at hr
    generalize hrem : rem.map e = rem' at hr
    induction hr generalizing w rem with
    | stop q w' hno =>
      have hweq : w = rem := List.map_injective_iff.mpr e.injective (hw.trans hrem.symm)
      subst hweq
      rw [← hw] at hno
      exact DSA.RunFrom.stop q w ((DSA.noMovePrefix_mapAlpha e A).mp hno)
    | @step q q₁ q₂ l' w₁' w₂' rem' hm hrest ih =>
      have h1 : w = w₁'.map e.symm ++ w₂'.map e.symm := by
        apply List.map_injective_iff.mpr e.injective
        rw [List.map_append, hmap_symm, hmap_symm, hw]
      rw [h1]
      rw [← hmap_symm l', ← hmap_symm w₁'] at hm
      exact DSA.RunFrom.step ((DSA.isMove_mapAlpha e A).mp hm)
        (ih (hmap_symm w₂') hrem)
  · intro hr
    induction hr with
    | stop q w hno =>
      exact DSA.RunFrom.stop q (w.map e) ((DSA.noMovePrefix_mapAlpha e A).mpr hno)
    | step hm hrest ih =>
      rw [List.map_append]
      exact DSA.RunFrom.step ((DSA.isMove_mapAlpha e A).mpr hm) ih

private theorem DSA.mem_accepts_mapAlpha {α β σ : Type*} [DecidableEq β] [DecidableEq σ]
    (e : α ≃ β) (A : DSA α σ) (w : List α) :
    w.map e ∈ (A.mapAlpha e).accepts ↔ w ∈ A.accepts := by
  rw [DSA.mem_accepts, DSA.mem_accepts]
  have hstart : (A.mapAlpha e).start = A.start := rfl
  have hacc : (A.mapAlpha e).accept = A.accept := rfl
  rw [hstart, hacc]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  simpa using DSA.runFrom_mapAlpha e A (q := A.start) (q' := q) (w := w) (rem := [])

private theorem exists_dsa_equiv_of_dfa_iso {α₁ α₂ σ₁ σ₂ : Type}
    {M₁ : DFA α₁ σ₁} {M₂ : DFA α₂ σ₂} (eα : α₁ ≃ α₂) (eσ : σ₁ ≃ σ₂)
    (hstart : eσ M₁.start = M₂.start)
    (hacc : ∀ q, q ∈ M₁.accept ↔ eσ q ∈ M₂.accept)
    (hstep : ∀ q a, eσ (M₁.step q a) = M₂.step (eσ q) (eα a))
    (k : ℕ) :
    (∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (A : DSA α₁ σ),
        A.accepts = M₁.accepts ∧ A.size ≤ k) ↔
    (∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (A : DSA α₂ σ),
        A.accepts = M₂.accepts ∧ A.size ≤ k) := by
  classical
  have heval : ∀ q w, eσ (M₁.evalFrom q w) = M₂.evalFrom (eσ q) (w.map eα) := by
    intro q w
    induction w generalizing q with
    | nil => rfl
    | cons a w ih => simp [DFA.evalFrom_cons, hstep, ih]
  have hlang : ∀ w : List α₁, w.map eα ∈ M₂.accepts ↔ w ∈ M₁.accepts := fun w => by
    simp only [DFA.mem_accepts, DFA.eval]
    rw [← hstart, ← heval, hacc]
  have hmap_symm : ∀ v : List α₂, (v.map eα.symm).map eα = v := fun v => by
    rw [List.map_map]; simp [Function.comp_def]
  constructor
  · rintro ⟨σ, hfin, hdec, A, hAacc, hAsz⟩
    refine ⟨σ, hfin, hdec, A.mapAlpha eα, ?_, by rw [DSA.size_mapAlpha]; exact hAsz⟩
    ext v
    rw [← hmap_symm v, DSA.mem_accepts_mapAlpha, hlang, hAacc]
  · rintro ⟨σ, hfin, hdec, A, hAacc, hAsz⟩
    refine ⟨σ, hfin, hdec, A.mapAlpha eα.symm, ?_, by rw [DSA.size_mapAlpha]; exact hAsz⟩
    ext w
    have h1 : w = (w.map eα).map eα.symm := by rw [List.map_map]; simp [Function.comp_def]
    conv_lhs => rw [h1]
    rw [DSA.mem_accepts_mapAlpha, hAacc, hlang]

/-! ### Graph Normalization: Apex + Two Pendant Leaves -/

/-- Edges of `G` between distinct declared vertices, indexed by positions `0 ≤ i < j < n` in
`G.distinctVertices`. -/
def origEdgesNat (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun j =>
      decide (i < j) && G.adjBool (V.getD i 0) (V.getD j 0)).map fun j => (i, j)

/-- Edges `(i, n)` connecting every declared vertex `0 ≤ i < n` to the apex vertex `n`. -/
def apexEdgesNat (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  (List.range G.distinctVertices.length).map fun i => (i, G.distinctVertices.length)

/-- Normalized edge list on `n + 3` vertices: original edges on `0..n-1`, apex edges `(i, n)`,
and two pendant leaf edges `(n, n + 1)` and `(n, n + 2)`. -/
def normEdgesNat (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let n := G.distinctVertices.length
  origEdgesNat G ++ apexEdgesNat G ++ [(n, n + 1), (n, n + 2)]

private theorem mem_origEdgesNat (G : Cslib.Complexity.Graph) (e : ℕ × ℕ) :
    e ∈ origEdgesNat G ↔
      e.1 < e.2 ∧ e.2 < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD e.1 0) (G.distinctVertices.getD e.2 0) := by
  simp only [origEdgesNat, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Cslib.Complexity.Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨i, _, j, ⟨hj, hij, hadj⟩, rfl⟩
    exact ⟨hij, hj, hadj⟩
  · rintro ⟨h1, h2, hadj⟩
    exact ⟨e.1, lt_trans h1 h2, e.2, ⟨h2, h1, hadj⟩, rfl⟩

private theorem mem_apexEdgesNat (G : Cslib.Complexity.Graph) (e : ℕ × ℕ) :
    e ∈ apexEdgesNat G ↔ e.1 < G.distinctVertices.length ∧ e.2 = G.distinctVertices.length := by
  simp only [apexEdgesNat, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨e.1, h1, Prod.ext rfl h2.symm⟩

private theorem normEdgesNat_lt_bound (G : Cslib.Complexity.Graph) (e : ℕ × ℕ)
    (he : e ∈ normEdgesNat G) : e.1 < e.2 ∧ e.2 < G.distinctVertices.length + 3 := by
  simp only [normEdgesNat, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (h | h) | rfl | rfl
  · have := (mem_origEdgesNat G e).mp h; omega
  · have := (mem_apexEdgesNat G e).mp h; omega
  · omega
  · omega

private theorem origEdgesNat_nodup (G : Cslib.Complexity.Graph) : (origEdgesNat G).Nodup := by
  unfold origEdgesNat
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · refine List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) ?_
    exact List.Nodup.filter _ List.nodup_range
  · refine List.Pairwise.imp_of_mem (fun {i j} _ _ hij => ?_) List.nodup_range
    intro e he1 he2
    simp only [List.mem_map] at he1 he2
    obtain ⟨_, _, rfl⟩ := he1
    obtain ⟨_, _, heq⟩ := he2
    exact hij (Prod.mk.inj heq).1.symm

private theorem apexEdgesNat_nodup (G : Cslib.Complexity.Graph) : (apexEdgesNat G).Nodup := by
  unfold apexEdgesNat
  exact List.Nodup.map (fun _ _ h => (Prod.mk.inj h).1) List.nodup_range

private theorem normEdgesNat_nodup (G : Cslib.Complexity.Graph) : (normEdgesNat G).Nodup := by
  unfold normEdgesNat
  rw [List.nodup_append]
  refine ⟨?_, by simp, ?_⟩
  · rw [List.nodup_append]
    refine ⟨origEdgesNat_nodup G, apexEdgesNat_nodup G, fun e he1 _ he2 heq => ?_⟩
    subst heq
    have h1 := (mem_origEdgesNat G e).mp he1
    have h2 := (mem_apexEdgesNat G e).mp he2
    omega
  · intro e he1 _ he2 heq
    subst heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
    simp only [List.mem_append] at he1
    rcases he1 with h | h
    · have h1 := (mem_origEdgesNat G e).mp h
      rcases he2 with rfl | rfl <;> omega
    · have h1 := (mem_apexEdgesNat G e).mp h
      rcases he2 with rfl | rfl <;> omega

/-- Edge list of `normGraphOf G` typed over `Fin (G.distinctVertices.length + 3)`. -/
private def normEdgesFin (G : Cslib.Complexity.Graph) :
    List (Fin (G.distinctVertices.length + 3) × Fin (G.distinctVertices.length + 3)) :=
  (normEdgesNat G).attach.map fun ⟨e, he⟩ =>
    (⟨e.1, by have := normEdgesNat_lt_bound G e he; omega⟩,
     ⟨e.2, (normEdgesNat_lt_bound G e he).2⟩)

/-- Normalized graph `G'` on `n + 3` vertices (`0..n-1` original vertices, apex `n`, pendant
leaves `n + 1` and `n + 2`). -/
def normGraphOf (G : Cslib.Complexity.Graph) : NormGraph where
  n := G.distinctVertices.length + 3
  hn := by omega
  edges := normEdgesFin G
  edges_lt := by
    intro e he
    obtain ⟨⟨e₀, he₀⟩, _, rfl⟩ := List.mem_map.mp he
    exact (normEdgesNat_lt_bound G e₀ he₀).1
  edges_nodup := by
    refine List.Nodup.map ?_ (List.nodup_attach.mpr (normEdgesNat_nodup G))
    intro ⟨a, _⟩ ⟨b, _⟩ heq
    apply Subtype.ext
    exact Prod.ext (congrArg Fin.val (Prod.mk.inj heq).1)
      (congrArg Fin.val (Prod.mk.inj heq).2)
  separable := by
    intro x y hxy
    let n := G.distinctVertices.length
    have hex : ∀ u v : ℕ, (u, v) ∈ normEdgesNat G →
        ∃ e : Fin (normEdgesFin G).length,
          (normEdgesFin G)[e].1.1 = u ∧ (normEdgesFin G)[e].2.1 = v := by
      intro u v huv
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp huv
      have hi' : i < (normEdgesFin G).length := by simpa [normEdgesFin] using hi
      refine ⟨⟨i, hi'⟩, ?_, ?_⟩ <;> simp [normEdgesFin, hget]
    have hxy_val : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
    have hleaf1 : (n, n + 1) ∈ normEdgesNat G := by simp [normEdgesNat, n]
    have hleaf2 : (n, n + 2) ∈ normEdgesNat G := by simp [normEdgesNat, n]
    by_cases hxn : x.1 = n
    · by_cases hy1 : y.1 = n + 1
      · obtain ⟨e, he1, he2⟩ := hex n (n + 2) hleaf2
        exact ⟨e, Or.inl ⟨Or.inl (Fin.ext (by omega)),
          fun h => by have := congrArg Fin.val h; omega,
          fun h => by have := congrArg Fin.val h; omega⟩⟩
      · obtain ⟨e, he1, he2⟩ := hex n (n + 1) hleaf1
        exact ⟨e, Or.inl ⟨Or.inl (Fin.ext (by omega)),
          fun h => by have := congrArg Fin.val h; omega,
          fun h => by have := congrArg Fin.val h; omega⟩⟩
    · by_cases hyn : y.1 = n
      · by_cases hx1 : x.1 = n + 1
        · obtain ⟨e, he1, he2⟩ := hex n (n + 2) hleaf2
          exact ⟨e, Or.inr ⟨Or.inl (Fin.ext (by omega)),
            fun h => by have := congrArg Fin.val h; omega,
            fun h => by have := congrArg Fin.val h; omega⟩⟩
        · obtain ⟨e, he1, he2⟩ := hex n (n + 1) hleaf1
          exact ⟨e, Or.inr ⟨Or.inl (Fin.ext (by omega)),
            fun h => by have := congrArg Fin.val h; omega,
            fun h => by have := congrArg Fin.val h; omega⟩⟩
      · by_cases hxlt : x.1 < n
        · have hap : (x.1, n) ∈ normEdgesNat G := by
            simp only [normEdgesNat, List.mem_append]
            exact Or.inl (Or.inr ((mem_apexEdgesNat G (x.1, n)).mpr ⟨hxlt, rfl⟩))
          obtain ⟨e, he1, he2⟩ := hex x.1 n hap
          exact ⟨e, Or.inl ⟨Or.inl (Fin.ext he1), fun h => by have := congrArg Fin.val h; omega,
            fun h => by have := congrArg Fin.val h; omega⟩⟩
        · by_cases hylt : y.1 < n
          · have hap : (y.1, n) ∈ normEdgesNat G := by
              simp only [normEdgesNat, List.mem_append]
              exact Or.inl (Or.inr ((mem_apexEdgesNat G (y.1, n)).mpr ⟨hylt, rfl⟩))
            obtain ⟨e, he1, he2⟩ := hex y.1 n hap
            exact ⟨e, Or.inr ⟨Or.inl (Fin.ext he1), fun h => by have := congrArg Fin.val h; omega,
              fun h => by have := congrArg Fin.val h; omega⟩⟩
          · -- `x.1, y.1 ∈ {n + 1, n + 2}` and `x.1 ≠ y.1`.
            obtain ⟨e, he1, he2⟩ := hex n (n + 1) hleaf1
            have hx_lt : x.1 < n + 3 := x.2
            have hy_lt : y.1 < n + 3 := y.2
            by_cases hx1 : x.1 = n + 1
            · exact ⟨e, Or.inl ⟨Or.inr (Fin.ext (by omega)),
                fun h => by have := congrArg Fin.val h; omega,
                fun h => by have := congrArg Fin.val h; omega⟩⟩
            · exact ⟨e, Or.inr ⟨Or.inr (Fin.ext (by omega)),
                fun h => by have := congrArg Fin.val h; omega,
                fun h => by have := congrArg Fin.val h; omega⟩⟩

private theorem normGraphOf_n (G : Cslib.Complexity.Graph) :
    (normGraphOf G).n = G.distinctVertices.length + 3 := rfl

private theorem normGraphOf_edges_length (G : Cslib.Complexity.Graph) :
    (normGraphOf G).edges.length = (normEdgesNat G).length := by
  simp [normGraphOf, normEdgesFin]

private theorem normGraphOf_thresholdDelta_eq (G : Cslib.Complexity.Graph) :
    (normGraphOf G).thresholdDelta =
      10 * (G.distinctVertices.length + 3 + (normEdgesNat G).length + 2) ^ 3 + 1 := by
  rw [NormGraph.thresholdDelta_eq, normGraphOf_edges_length]
  rfl

private theorem normGraphOf_edges_getElem_val (G : Cslib.Complexity.Graph)
    (e : Fin (normGraphOf G).edges.length) :
    (((normGraphOf G).edges[e].1 : ℕ), ((normGraphOf G).edges[e].2 : ℕ)) =
      (normEdgesNat G)[e.1]'(by rw [← normGraphOf_edges_length G]; exact e.2) := by
  change ((((normEdgesFin G)[e.1]'e.2).1 : ℕ), (((normEdgesFin G)[e.1]'e.2).2 : ℕ)) = _
  simp [normEdgesFin]

private theorem normGraphOf_vc_iff (G : Cslib.Complexity.Graph) (k' : ℕ)
    (hk' : k' ≤ G.distinctVertices.length) :
    (⟨G, k'⟩ : Cslib.Complexity.VertexCoverInstance) ∈ Cslib.Complexity.VertexCover ↔
      ∃ C : Finset (Fin (normGraphOf G).n), (normGraphOf G).IsVC C ∧ C.card ≤ k' + 1 := by
  rw [Cslib.Complexity.mem_VertexCover_iff_exists_card_le]
  have hcardV : G.vertices.toFinset.card = G.distinctVertices.length :=
    G.length_distinctVertices.symm
  simp only [hcardV, hk', true_and]
  set n := G.distinctVertices.length
  let apex : Fin (normGraphOf G).n := ⟨n, by rw [normGraphOf_n]; omega⟩
  let leaf1 : Fin (normGraphOf G).n := ⟨n + 1, by rw [normGraphOf_n]; omega⟩
  let leaf2 : Fin (normGraphOf G).n := ⟨n + 2, by rw [normGraphOf_n]; omega⟩
  constructor
  · rintro ⟨S, hSV, hS, hScard⟩
    let toV : { v // v ∈ S } → Fin (normGraphOf G).n := fun ⟨v, hv⟩ =>
      ⟨(G.vertexEquiv.symm ⟨v, hSV v hv⟩).1, by
        have hlt := (G.vertexEquiv.symm ⟨v, hSV v hv⟩).2
        rw [normGraphOf_n]; omega⟩
    let C : Finset (Fin (normGraphOf G).n) := insert apex (S.attach.image toV)
    refine ⟨C, ?_, ?_⟩
    · rw [NormGraph.isVC_iff]
      intro e
      have he_mem : (((normGraphOf G).edges[e].1 : ℕ), ((normGraphOf G).edges[e].2 : ℕ)) ∈
          normEdgesNat G := by
        rw [normGraphOf_edges_getElem_val]
        exact List.getElem_mem _
      simp only [normEdgesNat, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at he_mem
      rcases he_mem with (horig | hapex) | h1 | h2
      · obtain ⟨hij, hj, hadj⟩ := (mem_origEdgesNat G _).mp horig
        set i : Fin n := ⟨(normGraphOf G).edges[e].1.1, lt_trans hij hj⟩
        set j : Fin n := ⟨(normGraphOf G).edges[e].2.1, hj⟩
        have hu : (G.vertexEquiv i : ℕ) = G.distinctVertices.getD i.1 0 := G.vertexEquiv_apply i
        have hv : (G.vertexEquiv j : ℕ) = G.distinctVertices.getD j.1 0 := G.vertexEquiv_apply j
        rw [← hu, ← hv] at hadj
        rcases hS (G.vertexEquiv i) (G.vertexEquiv i).2 (G.vertexEquiv j) (G.vertexEquiv j).2
            hadj with h1' | h2'
        · left
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨⟨G.vertexEquiv i, h1'⟩, Finset.mem_attach _ _, ?_⟩)
          apply Fin.ext
          have hsub : (⟨(G.vertexEquiv i : ℕ), hSV _ h1'⟩ : { v // v ∈ G.vertices }) =
              G.vertexEquiv i := rfl
          change (G.vertexEquiv.symm ⟨(G.vertexEquiv i : ℕ), hSV _ h1'⟩).1 = _
          rw [hsub, Equiv.symm_apply_apply]
        · right
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨⟨G.vertexEquiv j, h2'⟩, Finset.mem_attach _ _, ?_⟩)
          apply Fin.ext
          have hsub : (⟨(G.vertexEquiv j : ℕ), hSV _ h2'⟩ : { v // v ∈ G.vertices }) =
              G.vertexEquiv j := rfl
          change (G.vertexEquiv.symm ⟨(G.vertexEquiv j : ℕ), hSV _ h2'⟩).1 = _
          rw [hsub, Equiv.symm_apply_apply]
      · have h2 := ((mem_apexEdgesNat G _).mp hapex).2
        exact Or.inr (by
          have : (normGraphOf G).edges[e].2 = apex := Fin.ext h2
          rw [this]; exact Finset.mem_insert_self _ _)
      · have h1' : (normGraphOf G).edges[e].1 = apex := Fin.ext (Prod.mk.inj h1).1
        exact Or.inl (h1' ▸ Finset.mem_insert_self _ _)
      · have h1' : (normGraphOf G).edges[e].1 = apex := Fin.ext (Prod.mk.inj h2).1
        exact Or.inl (h1' ▸ Finset.mem_insert_self _ _)
    · calc C.card ≤ (S.attach.image toV).card + 1 := Finset.card_insert_le _ _
        _ ≤ S.attach.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = S.card + 1 := by rw [Finset.card_attach]
        _ ≤ k' + 1 := Nat.add_le_add_right hScard 1
  · rintro ⟨C, hC, hCcard⟩
    rw [NormGraph.isVC_iff] at hC
    have hmem_e : ∀ u v : ℕ, (u, v) ∈ normEdgesNat G →
        (∃ a : Fin (normGraphOf G).n, a.1 = u ∧ a ∈ C) ∨
        (∃ b : Fin (normGraphOf G).n, b.1 = v ∧ b ∈ C) := by
      intro u v huv
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp huv
      let e : Fin (normGraphOf G).edges.length :=
        ⟨idx, by rw [normGraphOf_edges_length]; exact hidx⟩
      have hev := normGraphOf_edges_getElem_val G e
      rw [hget] at hev
      rcases hC e with h1 | h2
      · exact Or.inl ⟨(normGraphOf G).edges[e].1, (Prod.mk.inj hev).1, h1⟩
      · exact Or.inr ⟨(normGraphOf G).edges[e].2, (Prod.mk.inj hev).2, h2⟩
    let C₀ : Finset (Fin (normGraphOf G).n) := C.filter fun v => v.1 < n
    have hC₀_card : C₀.card ≤ k' := by
      by_cases hap : apex ∈ C
      · have hsub : C₀ ⊆ C.erase apex := by
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvC, hvlt⟩
          refine Finset.mem_erase.mpr ⟨fun h => ?_, hvC⟩
          have := congrArg Fin.val h; dsimp [apex] at this; omega
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hap] at h1
        omega
      · have hl1 : leaf1 ∈ C := by
          rcases hmem_e n (n + 1) (by simp [normEdgesNat, n]) with ⟨a, ha, haC⟩ | ⟨b, hb, hbC⟩
          · have ha_eq : a = apex := Fin.ext ha
            exact absurd (ha_eq ▸ haC) hap
          · have hb_eq : b = leaf1 := Fin.ext hb
            exact hb_eq ▸ hbC
        have hl2 : leaf2 ∈ C := by
          rcases hmem_e n (n + 2) (by simp [normEdgesNat, n]) with ⟨a, ha, haC⟩ | ⟨b, hb, hbC⟩
          · have ha_eq : a = apex := Fin.ext ha
            exact absurd (ha_eq ▸ haC) hap
          · have hb_eq : b = leaf2 := Fin.ext hb
            exact hb_eq ▸ hbC
        have hsub : C₀ ⊆ (C.erase leaf1).erase leaf2 := by
          intro v hv
          rcases Finset.mem_filter.mp hv with ⟨hvC, hvlt⟩
          refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_erase.mpr ⟨fun h => ?_, hvC⟩⟩
          · have := congrArg Fin.val h; dsimp [leaf2] at this; omega
          · have := congrArg Fin.val h; dsimp [leaf1] at this; omega
        have h1 := Finset.card_le_card hsub
        have hl2_in : leaf2 ∈ C.erase leaf1 := by
          refine Finset.mem_erase.mpr ⟨fun h => ?_, hl2⟩
          have := congrArg Fin.val h; dsimp [leaf1, leaf2] at this; omega
        rw [Finset.card_erase_of_mem hl2_in, Finset.card_erase_of_mem hl1] at h1
        omega
    let S : Finset ℕ := C₀.attach.image fun ⟨v, hv⟩ =>
      (G.vertexEquiv ⟨v.1, (Finset.mem_filter.mp hv).2⟩ : ℕ)
    refine ⟨S, ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨⟨v, hv⟩, _, rfl⟩ := Finset.mem_image.mp hw
      exact (G.vertexEquiv ⟨v.1, (Finset.mem_filter.mp hv).2⟩).2
    · intro u hu v hv hadj
      let iu := G.vertexEquiv.symm ⟨u, hu⟩
      let iv := G.vertexEquiv.symm ⟨v, hv⟩
      have hne : iu.1 ≠ iv.1 := fun h =>
        hadj.ne (congrArg Subtype.val (by
          have : iu = iv := Fin.ext h
          exact G.vertexEquiv.symm.injective this))
      have hcover_pair : ∀ (p q : Fin n), p.1 < q.1 →
          G.toSimpleGraph.Adj (G.vertexEquiv p) (G.vertexEquiv q) →
          (G.vertexEquiv p : ℕ) ∈ S ∨ (G.vertexEquiv q : ℕ) ∈ S := by
        intro p q hpq hpq_adj
        have hmem_orig : (p.1, q.1) ∈ normEdgesNat G := by
          simp only [normEdgesNat, List.mem_append]
          refine Or.inl (Or.inl ((mem_origEdgesNat G (p.1, q.1)).mpr ⟨hpq, q.2, ?_⟩))
          rwa [← G.vertexEquiv_apply p, ← G.vertexEquiv_apply q]
        rcases hmem_e p.1 q.1 hmem_orig with ⟨a, ha, haC⟩ | ⟨b, hb, hbC⟩
        · left
          have haC₀ : a ∈ C₀ := Finset.mem_filter.mpr ⟨haC, ha.symm ▸ p.2⟩
          refine Finset.mem_image.mpr ⟨⟨a, haC₀⟩, Finset.mem_attach _ _, ?_⟩
          have hfin : (⟨a.1, (Finset.mem_filter.mp haC₀).2⟩ : Fin n) = p := Fin.ext ha
          exact congrArg (fun idx : Fin n => (G.vertexEquiv idx : ℕ)) hfin
        · right
          have hbC₀ : b ∈ C₀ := Finset.mem_filter.mpr ⟨hbC, hb.symm ▸ q.2⟩
          refine Finset.mem_image.mpr ⟨⟨b, hbC₀⟩, Finset.mem_attach _ _, ?_⟩
          have hfin : (⟨b.1, (Finset.mem_filter.mp hbC₀).2⟩ : Fin n) = q := Fin.ext hb
          exact congrArg (fun idx : Fin n => (G.vertexEquiv idx : ℕ)) hfin
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hres := hcover_pair iu iv hlt (by simpa [iu, iv] using hadj)
        simpa [iu, iv] using hres
      · have hres := hcover_pair iv iu hgt (by simpa [iu, iv] using hadj.symm)
        simpa [iu, iv] using hres.symm
    · calc S.card ≤ C₀.attach.card := Finset.card_image_le
        _ = C₀.card := Finset.card_attach
        _ ≤ k' := hC₀_card

/-! ### Explicit `EncDFA` Encoding of `mgDFA (normGraphOf G) Δ` -/

/-- Executable transition step of `mgDFA (normGraphOf G) Δ` on integer indices. -/
def mgStepNat (n' : ℕ) (E : List (ℕ × ℕ)) (s a : ℕ) : ℕ :=
  let m' := E.length
  let sink := n' + 2
  if decide (s = n') then
    if decide (a < n') then a else sink
  else if decide (s < n') then
    if decide (a = n' + m') then n' + 1
    else if decide (n' ≤ a) && decide (a < n' + m') then
      let e := E.getD (a - n') (0, 0)
      if decide (s = e.1) then e.2
      else if decide (s = e.2) then e.1
      else sink
    else sink
  else sink

/-- Explicit `EncDFA` transition table encoding `mgDFA (normGraphOf G) Δ`. -/
def encMGDFA (G : Cslib.Complexity.Graph) : EncDFA :=
  let n' := G.distinctVertices.length + 3
  let E := normEdgesNat G
  let m' := E.length
  let Δ := 10 * (n' + m' + 2) ^ 3 + 1
  { numStates := n' + 3
    alphabetSize := n' + m' + 1 + Δ
    start := n'
    accept := (List.range (n' + 3)).map fun s => decide (s = n' + 1)
    transitions := (List.range (n' + 3)).map fun s =>
      (List.range (n' + m' + 1 + Δ)).map fun a => mgStepNat n' E s a }

private theorem encMGDFA_isValid (G : Cslib.Complexity.Graph) : (encMGDFA G).IsValid := by
  refine ⟨by dsimp [encMGDFA]; omega, by simp [encMGDFA], by simp [encMGDFA], ?_⟩
  intro row hrow
  simp only [encMGDFA, List.mem_map, List.mem_range] at hrow
  obtain ⟨s, hs, rfl⟩ := hrow
  refine ⟨by simp [encMGDFA], ?_⟩
  intro q hq
  simp only [List.mem_map, List.mem_range] at hq
  obtain ⟨a, ha, rfl⟩ := hq
  dsimp only [encMGDFA, mgStepNat]
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · simp only [decide_eq_true_eq] at h2; omega
  · omega
  · omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
    have hidx : a - (G.distinctVertices.length + 3) < (normEdgesNat G).length := by omega
    have hget : (normEdgesNat G).getD (a - (G.distinctVertices.length + 3)) (0, 0) =
        (normEdgesNat G)[a - (G.distinctVertices.length + 3)]'hidx := by
      simp [List.getD_eq_getElem?_getD, hidx]
    have hbd := normEdgesNat_lt_bound G _ (hget ▸ List.getElem_mem hidx)
    omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
    have hidx : a - (G.distinctVertices.length + 3) < (normEdgesNat G).length := by omega
    have hget : (normEdgesNat G).getD (a - (G.distinctVertices.length + 3)) (0, 0) =
        (normEdgesNat G)[a - (G.distinctVertices.length + 3)]'hidx := by
      simp [List.getD_eq_getElem?_getD, hidx]
    have hbd := normEdgesNat_lt_bound G _ (hget ▸ List.getElem_mem hidx)
    omega
  · omega
  · omega
  · omega

/-- State bijection `MGState (normGraphOf G) ≃ Fin (encMGDFA G).numStates`. -/
private def mgStateEquiv (G : Cslib.Complexity.Graph) :
    MGState (normGraphOf G) ≃ Fin (encMGDFA G).numStates where
  toFun
    | .vertex v => ⟨v.1, by have := v.2; dsimp [encMGDFA, normGraphOf] at *; omega⟩
    | .init => ⟨(normGraphOf G).n, by dsimp [encMGDFA, normGraphOf]; omega⟩
    | .acc => ⟨(normGraphOf G).n + 1, by dsimp [encMGDFA, normGraphOf]; omega⟩
    | .sink => ⟨(normGraphOf G).n + 2, by dsimp [encMGDFA, normGraphOf]; omega⟩
  invFun s :=
    if h1 : s.1 < (normGraphOf G).n then .vertex ⟨s.1, h1⟩
    else if s.1 = (normGraphOf G).n then .init
    else if s.1 = (normGraphOf G).n + 1 then .acc
    else .sink
  left_inv q := by
    cases q with
    | vertex v => simp [v.2]
    | init => simp
    | acc => simp
    | sink => simp
  right_inv s := by
    have hs : s.1 < (normGraphOf G).n + 3 := s.2
    by_cases h1 : s.1 < (normGraphOf G).n
    · apply Fin.ext; simp [h1]
    · by_cases h2 : s.1 = (normGraphOf G).n
      · apply Fin.ext; simp [h2]
      · by_cases h3 : s.1 = (normGraphOf G).n + 1
        · apply Fin.ext; simp [h3]
        · apply Fin.ext; simp only [h1, ↓reduceDIte, h2, ↓reduceIte, h3]; omega

/-- Alphabet bijection `MGAlpha (normGraphOf G) Δ ≃ Fin (encMGDFA G).alphabetSize`. -/
private def mgAlphaEquiv (G : Cslib.Complexity.Graph) :
    MGAlpha (normGraphOf G) (normGraphOf G).thresholdDelta ≃ Fin (encMGDFA G).alphabetSize where
  toFun
    | .vLetter v => ⟨v.1, by
        have := v.2
        have hlen := normGraphOf_edges_length G
        have hΔ := normGraphOf_thresholdDelta_eq G
        dsimp [encMGDFA, normGraphOf] at *; omega⟩
    | .eLetter e => ⟨(normGraphOf G).n + e.1, by
        have := e.2
        have hlen := normGraphOf_edges_length G
        have hΔ := normGraphOf_thresholdDelta_eq G
        dsimp [encMGDFA, normGraphOf] at *; omega⟩
    | .dollar => ⟨(normGraphOf G).n + (normGraphOf G).edges.length, by
        have hlen := normGraphOf_edges_length G
        have hΔ := normGraphOf_thresholdDelta_eq G
        dsimp [encMGDFA, normGraphOf] at *; omega⟩
    | .dLetter d => ⟨(normGraphOf G).n + (normGraphOf G).edges.length + 1 + d.1, by
        have := d.2
        have hlen := normGraphOf_edges_length G
        have hΔ := normGraphOf_thresholdDelta_eq G
        dsimp [encMGDFA, normGraphOf] at *; omega⟩
  invFun a :=
    let n' := (normGraphOf G).n
    let m' := (normGraphOf G).edges.length
    if h1 : a.1 < n' then .vLetter ⟨a.1, h1⟩
    else if h2 : a.1 < n' + m' then .eLetter ⟨a.1 - n', by omega⟩
    else if a.1 = n' + m' then .dollar
    else .dLetter ⟨a.1 - (n' + m' + 1), by
      have hlen := normGraphOf_edges_length G
      have hΔ := normGraphOf_thresholdDelta_eq G
      have ha' := a.2
      dsimp only [encMGDFA] at ha'
      dsimp only [n', m']
      have hn' : (normGraphOf G).n = G.distinctVertices.length + 3 := rfl
      omega⟩
  left_inv a := by
    cases a with
    | vLetter v => simp [v.2]
    | eLetter e =>
      have h1 : ¬ (normGraphOf G).n + e.1 < (normGraphOf G).n := by omega
      have h2 : (normGraphOf G).n + e.1 < (normGraphOf G).n + (normGraphOf G).edges.length := by
        have := e.2; omega
      simp [h1, h2]
    | dollar =>
      have h1 : ¬ (normGraphOf G).n + (normGraphOf G).edges.length < (normGraphOf G).n := by omega
      simp [h1]
    | dLetter d =>
      have h1 : ¬ (normGraphOf G).n + (normGraphOf G).edges.length + 1 + d.1 <
          (normGraphOf G).n := by omega
      have h2 : ¬ (normGraphOf G).n + (normGraphOf G).edges.length + 1 + d.1 <
          (normGraphOf G).n + (normGraphOf G).edges.length := by omega
      have h3 : ¬ (normGraphOf G).n + (normGraphOf G).edges.length + 1 + d.1 =
          (normGraphOf G).n + (normGraphOf G).edges.length := by omega
      simp [h1, h2, h3]
  right_inv a := by
    apply Fin.ext
    dsimp only
    split_ifs <;> dsimp only <;> omega

private theorem encMGDFA_exists_dsa_iff (G : Cslib.Complexity.Graph) (k : ℕ) :
    (∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ)
        (A : DSA (Fin (encMGDFA G).alphabetSize) σ),
        A.accepts = ((encMGDFA G).toDFA (encMGDFA_isValid G)).accepts ∧ A.size ≤ k) ↔
    (∃ (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ)
        (A : DSA (MGAlpha (normGraphOf G) (normGraphOf G).thresholdDelta) σ),
        A.accepts = (mgDFA (normGraphOf G) (normGraphOf G).thresholdDelta).accepts ∧
        A.size ≤ k) := by
  symm
  refine exists_dsa_equiv_of_dfa_iso (mgAlphaEquiv G) (mgStateEquiv G) ?_ ?_ ?_ k
  · apply Fin.ext
    rw [EncDFA.toDFA_start]
    rfl
  · intro q
    rw [EncDFA.mem_toDFA_accept]
    have hget : ∀ i, i < (normGraphOf G).n + 3 →
        (encMGDFA G).accept.getD i false = decide (i = (normGraphOf G).n + 1) := fun i hi => by
      have hi' : i < (encMGDFA G).accept.length := by simpa [encMGDFA, normGraphOf] using hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      simp only [encMGDFA, normGraphOf, List.getElem_map, List.getElem_range]
      rfl
    cases q with
    | vertex v =>
      have hv : v.1 < (normGraphOf G).n + 3 := by have := v.2; omega
      have hne : v.1 ≠ (normGraphOf G).n + 1 := by have := v.2; omega
      change _ ↔ (encMGDFA G).accept.getD v.1 false = true
      rw [hget v.1 hv, mem_mgDFA_accept]
      simp [hne]
    | init =>
      change _ ↔ (encMGDFA G).accept.getD (normGraphOf G).n false = true
      rw [hget (normGraphOf G).n (by omega), mem_mgDFA_accept]
      simp
    | acc =>
      change _ ↔ (encMGDFA G).accept.getD ((normGraphOf G).n + 1) false = true
      rw [hget ((normGraphOf G).n + 1) (by omega), mem_mgDFA_accept]
      simp
    | sink =>
      change _ ↔ (encMGDFA G).accept.getD ((normGraphOf G).n + 2) false = true
      rw [hget ((normGraphOf G).n + 2) (by omega), mem_mgDFA_accept]
      simp
  · intro q a
    apply Fin.ext
    rw [EncDFA.toDFA_step_val]
    set n' := (normGraphOf G).n
    set E := normEdgesNat G
    set m' := E.length
    have hΔ_eq : (normGraphOf G).thresholdDelta = 10 * (n' + m' + 2) ^ 3 + 1 :=
      normGraphOf_thresholdDelta_eq G
    have hget_step : ∀ s a' : ℕ, s < n' + 3 → a' < n' + m' + 1 + (normGraphOf G).thresholdDelta →
        ((encMGDFA G).transitions.getD s []).getD a' 0 = mgStepNat n' E s a' := by
      intro s a' hs ha'
      have hs' : s < (encMGDFA G).transitions.length := by
        simpa [encMGDFA, normGraphOf, n'] using hs
      have hrow : (encMGDFA G).transitions.getD s [] =
          (List.range (n' + m' + 1 + (normGraphOf G).thresholdDelta)).map
            fun j => mgStepNat n' E s j := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs', Option.getD_some, hΔ_eq]
        simp only [encMGDFA, normGraphOf, List.getElem_map, List.getElem_range, n', E, m']
      rw [hrow]
      have ha'' : a' < ((List.range (n' + m' + 1 + (normGraphOf G).thresholdDelta)).map
          fun j => mgStepNat n' E s j).length := by
        simpa using ha'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha'', Option.getD_some]
      simp
    have hqs : (mgStateEquiv G q).1 < n' + 3 := (mgStateEquiv G q).2
    have hα_sz : (encMGDFA G).alphabetSize = n' + m' + 1 + (normGraphOf G).thresholdDelta := by
      dsimp only [encMGDFA]
      rw [hΔ_eq]
      rfl
    have haa : (mgAlphaEquiv G a).1 < n' + m' + 1 + (normGraphOf G).thresholdDelta :=
      hα_sz ▸ (mgAlphaEquiv G a).2
    rw [hget_step _ _ hqs haa]
    cases q with
    | init =>
      cases a with
      | vLetter v =>
        rw [mgDFA_step_init_vLetter]
        simp [mgStateEquiv, mgAlphaEquiv, mgStepNat, n', v.2]
      | eLetter e =>
        have hnot : ¬ n' + e.1 < n' := by omega
        rw [mgDFA_step_init_eLetter]
        simp [mgStateEquiv, mgAlphaEquiv, mgStepNat, n', hnot]
      | dollar =>
        have hnot : ¬ n' + (normGraphOf G).edges.length < n' := by omega
        rw [mgDFA_step_init_dollar]
        simp [mgStateEquiv, mgAlphaEquiv, mgStepNat, n', hnot]
      | dLetter d =>
        have hnot : ¬ n' + (normGraphOf G).edges.length + 1 + d.1 < n' := by omega
        rw [mgDFA_step_init_dLetter]
        simp [mgStateEquiv, mgAlphaEquiv, mgStepNat, n', hnot]
    | acc =>
      have h2 : ¬ n' + 1 < n' := by omega
      rw [mgDFA_step_acc]
      simp [mgStateEquiv, mgStepNat, n', h2]
    | sink =>
      have h2 : ¬ n' + 2 < n' := by omega
      rw [mgDFA_step_sink]
      simp [mgStateEquiv, mgStepNat, n', h2]
    | vertex v =>
      have hv_lt : v.1 < n' := v.2
      have hv_ne : v.1 ≠ n' := by omega
      cases a with
      | vLetter u =>
        have h1 : u.1 ≠ n' + m' := by have := u.2; omega
        have h2 : ¬ n' ≤ u.1 := by have := u.2; omega
        rw [mgDFA_step_vertex_vLetter]
        simp [mgStateEquiv, mgAlphaEquiv, mgStepNat, n', m', hv_lt, hv_ne, h1, h2]
      | dollar =>
        have hlen : (normGraphOf G).edges.length = m' := normGraphOf_edges_length G
        rw [mgDFA_step_vertex_dollar]
        simp [mgStateEquiv, mgAlphaEquiv, mgStepNat, n', m', hlen, hv_lt, hv_ne]
      | dLetter d =>
        have hlen : (normGraphOf G).edges.length = m' := normGraphOf_edges_length G
        have h1 : n' + m' + 1 + d.1 ≠ n' + m' := by omega
        have h2 : ¬ n' + m' + 1 + d.1 < n' + m' := by omega
        rw [mgDFA_step_vertex_dLetter]
        simp [mgStateEquiv, mgAlphaEquiv, mgStepNat, n', m', hlen, hv_lt, hv_ne, h1, h2]
      | eLetter e =>
        have he_lt : e.1 < m' := by dsimp only [m']; rw [← normGraphOf_edges_length G]; exact e.2
        have h1 : n' + e.1 ≠ n' + m' := by omega
        have h2 : n' ≤ n' + e.1 := by omega
        have h3 : n' + e.1 < n' + m' := by omega
        let ed := (normGraphOf G).edges[e]
        have hgetE : E.getD (n' + e.1 - n') (0, 0) = (ed.1.1, ed.2.1) := by
          rw [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem he_lt, Option.getD_some]
          exact (normGraphOf_edges_getElem_val G e).symm
        have hrhs : mgStepNat n' E v.1 (n' + e.1) =
            if v.1 = ed.1.1 then ed.2.1
            else if v.1 = ed.2.1 then ed.1.1
            else n' + 2 := by
          unfold mgStepNat
          change (if decide (v.1 = n') = true then _ else
            if decide (v.1 < n') = true then
              if decide (n' + e.1 = n' + m') = true then n' + 1
              else if (decide (n' ≤ n' + e.1) && decide (n' + e.1 < n' + m')) = true then
                let ed0 := E.getD (n' + e.1 - n') (0, 0)
                if decide (v.1 = ed0.1) = true then ed0.2
                else if decide (v.1 = ed0.2) = true then ed0.1
                else n' + 2
              else n' + 2
            else n' + 2) = _
          rw [hgetE]
          simp only [hv_ne, hv_lt, h1, h2, h3, decide_false, decide_true, Bool.and_self,
            Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        change (mgStateEquiv G ((mgDFA (normGraphOf G) (normGraphOf G).thresholdDelta).step
            (.vertex v) (.eLetter e))).1 = mgStepNat n' E v.1 (n' + e.1)
        rw [hrhs, mgDFA_step_vertex_eLetter]
        dsimp only [mgStateEquiv, Equiv.coe_fn_mk]
        change (match (if v = ed.1 then MGState.vertex ed.2
            else if v = ed.2 then MGState.vertex ed.1 else MGState.sink) with
          | MGState.vertex w => (⟨w.1, by omega⟩ : Fin (n' + 3))
          | MGState.init => ⟨n', by omega⟩
          | MGState.acc => ⟨n' + 1, by omega⟩
          | MGState.sink => ⟨n' + 2, by omega⟩).1 = _
        split_ifs <;>
          first | rfl | exact absurd (Fin.ext ‹_›) ‹_› | exact absurd (congrArg Fin.val ‹_›) ‹_›

/-! ### The Karp Reduction `vcToDSAMin` and Correctness -/

/-- Polynomial-time reduction from `Cslib.Complexity.VertexCover` to `DSAMinimization`
(Section 7, `thm:np-complete`, with the sharp repaired threshold). -/
def vcToDSAMin (x : Cslib.Complexity.VertexCoverInstance) : DSAMinInstance :=
  let G := x.graph
  let n := G.distinctVertices.length
  let kU := Cslib.BitString.boundedBinaryValue n (encNat x.k).reverse
  if decide (kU = x.k) then
    let n' := n + 3
    let m' := (normEdgesNat G).length
    let Δ := 10 * (n' + m' + 2) ^ 3 + 1
    ⟨encMGDFA G, (kU + 2) * (2 * Δ) + (2 * Δ - 1)⟩
  else
    ⟨⟨1, 1, 0, [false], [[0]]⟩, 0⟩

/-- **Correctness of the Karp reduction (`thm:np-complete`, `main.tex:1945-1985`)**:
`vcToDSAMin x ∈ DSAMinimization ↔ x ∈ Cslib.Complexity.VertexCover`. -/
theorem vcToDSAMin_mem_iff (x : Cslib.Complexity.VertexCoverInstance) :
    vcToDSAMin x ∈ DSAMinimization ↔ x ∈ Cslib.Complexity.VertexCover := by
  obtain ⟨G, k'⟩ := x
  have hkU : Cslib.BitString.boundedBinaryValue G.distinctVertices.length (encNat k').reverse =
      min G.distinctVertices.length k' := by
    rw [Cslib.BitString.boundedBinaryValue_eq, encNat_apply,
      Cslib.BitString.binaryValue_reverse_bits]
  by_cases hle : k' ≤ G.distinctVertices.length
  · have hmin : min G.distinctVertices.length k' = k' := Nat.min_eq_right hle
    have hval : vcToDSAMin ⟨G, k'⟩ =
        ⟨encMGDFA G, (k' + 2) * (2 * (normGraphOf G).thresholdDelta) +
          (2 * (normGraphOf G).thresholdDelta - 1)⟩ := by
      simp only [vcToDSAMin, hkU, hmin, decide_true, ↓reduceIte]
      congr 1
      rw [normGraphOf_thresholdDelta_eq]
    rw [hval, mem_DSAMinimization_iff]
    set Δ := (normGraphOf G).thresholdDelta
    have hΔ_eq : Δ = 10 * ((normGraphOf G).n + (normGraphOf G).edges.length + 2) ^ 3 + 1 :=
      (normGraphOf G).thresholdDelta_eq
    have hΔ_pos : 0 < Δ := by omega
    have hthr_pos : 0 < (k' + 2) * (2 * Δ) + (2 * Δ - 1) := by
      have : 1 ≤ 2 * Δ := by omega
      nlinarith
    constructor
    · rintro ⟨hM, _, σ, hfin, hdec, A, hacc, hsz⟩
      have hM_eq : hM = encMGDFA_isValid G := Subsingleton.elim _ _
      subst hM_eq
      obtain ⟨σ', hfin', hdec', A', hacc', hsz'⟩ :=
        (encMGDFA_exists_dsa_iff G _).mp ⟨σ, hfin, hdec, A, hacc, hsz⟩
      have hvc := mgDFA_exists_vc_of_dsa (normGraphOf G) Δ (k' + 1) hΔ_pos A' hacc'
        (by simpa [Nat.add_assoc] using hsz')
      exact (normGraphOf_vc_iff G k' hle).mpr hvc
    · intro hvc
      obtain ⟨C, hC, hCcard⟩ := (normGraphOf_vc_iff G k' hle).mp hvc
      obtain ⟨σ, hfin, hdec, A, hacc, hsz⟩ := mgDFA_exists_dsa_of_vc (normGraphOf G) Δ C hC
      have hsz_bound : A.size ≤ (k' + 2) * (2 * Δ) + (2 * Δ - 1) := by
        have h1 : (C.card + 1) * (2 * Δ) ≤ (k' + 2) * (2 * Δ) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : 10 * ((normGraphOf G).n + (normGraphOf G).edges.length + 2) ^ 3 ≤ 2 * Δ - 1 := by
          omega
        omega
      obtain ⟨σ', hfin', hdec', A', hacc', hsz'⟩ :=
        (encMGDFA_exists_dsa_iff G _).mpr ⟨σ, hfin, hdec, A, hacc, hsz_bound⟩
      exact ⟨encMGDFA_isValid G, hthr_pos, σ', hfin', hdec', A', hacc', hsz'⟩
  · have hneq : min G.distinctVertices.length k' ≠ k' := by omega
    have hval : vcToDSAMin ⟨G, k'⟩ = ⟨⟨1, 1, 0, [false], [[0]]⟩, 0⟩ := by
      simp only [vcToDSAMin, hkU, hneq, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hval, mem_DSAMinimization_iff]
    constructor
    · rintro ⟨_, hk0, _⟩
      dsimp only at hk0
      omega
    · intro hvc
      have h1 := (Cslib.Complexity.mem_VertexCover_iff_exists_card_le.mp hvc).1
      rw [← G.length_distinctVertices] at h1
      exact absurd h1 hle

/-! ### Polynomial-Time Certificate for `vcToDSAMin` and NP-Completeness -/

private abbrev encUEdge := encPair encUnary encUnary

private theorem computableInPolyTime_origEdgesNat :
    ComputableInPolyTime origEdgesNat Cslib.Complexity.encGraph (encList encUEdge) := by
  unfold origEdgesNat
  have hV : ComputableInPolyTime Cslib.Complexity.Graph.distinctVertices
      Cslib.Complexity.encGraph (encList encNat) :=
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      Cslib.Complexity.encGraph encUnary :=
    (length_list encNat).comp hV
  refine flatMapWithInput (unary_range' hn) ?_
  let encGI := encPair Cslib.Complexity.encGraph encUnary
  have hG1 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1)
      encGI Cslib.Complexity.encGraph := fst Cslib.Complexity.encGraph encUnary
  have hi1 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2)
      encGI encUnary := snd Cslib.Complexity.encGraph encUnary
  have hfilt : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        (List.range p.1.distinctVertices.length).filter fun j =>
          decide (p.2 < j) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD j 0))
      encGI (encList encUnary) := by
    refine filterWithInput (unary_range' (hn.comp hG1)) ?_
    let encGIJ := encPair encGI encUnary
    have hp1 : ComputableInPolyTime (fun x : (Cslib.Complexity.Graph × ℕ) × ℕ => x.1)
        encGIJ encGI := fst encGI encUnary
    have hj : ComputableInPolyTime (fun x : (Cslib.Complexity.Graph × ℕ) × ℕ => x.2)
        encGIJ encUnary := snd encGI encUnary
    have hG2 : ComputableInPolyTime (fun x : (Cslib.Complexity.Graph × ℕ) × ℕ => x.1.1)
        encGIJ Cslib.Complexity.encGraph := hG1.comp hp1
    have hi2 : ComputableInPolyTime (fun x : (Cslib.Complexity.Graph × ℕ) × ℕ => x.1.2)
        encGIJ encUnary := hi1.comp hp1
    have hV2 : ComputableInPolyTime
        (fun x : (Cslib.Complexity.Graph × ℕ) × ℕ => x.1.1.distinctVertices)
        encGIJ (encList encNat) := hV.comp hG2
    have hvi : ComputableInPolyTime
        (fun x : (Cslib.Complexity.Graph × ℕ) × ℕ => x.1.1.distinctVertices.getD x.1.2 0)
        encGIJ encNat := listGetDWithInput hV2 hi2 0
    have hvj : ComputableInPolyTime
        (fun x : (Cslib.Complexity.Graph × ℕ) × ℕ => x.1.1.distinctVertices.getD x.2 0)
        encGIJ encNat := listGetDWithInput hV2 hj 0
    exact bool_and' (unary_lt' hi2 hj)
      (Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hG2 hvi hvj)
  refine mapWithInput hfilt ?_
  exact (hi1.comp (fst encGI encUnary)).prod (snd encGI encUnary)

private theorem computableInPolyTime_apexEdgesNat :
    ComputableInPolyTime apexEdgesNat Cslib.Complexity.encGraph (encList encUEdge) := by
  unfold apexEdgesNat
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      Cslib.Complexity.encGraph encUnary :=
    (length_list encNat).comp Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  refine mapWithInput (unary_range' hn) ?_
  exact (snd Cslib.Complexity.encGraph encUnary).prod
    (hn.comp (fst Cslib.Complexity.encGraph encUnary))

private theorem computableInPolyTime_normEdgesNat :
    ComputableInPolyTime normEdgesNat Cslib.Complexity.encGraph (encList encUEdge) := by
  unfold normEdgesNat
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      Cslib.Complexity.encGraph encUnary :=
    (length_list encNat).comp Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have h12 : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => origEdgesNat G ++ apexEdgesNat G)
      Cslib.Complexity.encGraph (encList encUEdge) :=
    (listAppend encUEdge).comp
      (computableInPolyTime_origEdgesNat.prod computableInPolyTime_apexEdgesNat)
  have he1 : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (G.distinctVertices.length, G.distinctVertices.length + 1))
      Cslib.Complexity.encGraph encUEdge :=
    hn.prod (unary_add' hn (const (encOut := encUnary) 1))
  have he2 : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (G.distinctVertices.length, G.distinctVertices.length + 2))
      Cslib.Complexity.encGraph encUEdge :=
    hn.prod (unary_add' hn (const (encOut := encUnary) 2))
  have hleaves : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        [(G.distinctVertices.length, G.distinctVertices.length + 1),
         (G.distinctVertices.length, G.distinctVertices.length + 2)])
      Cslib.Complexity.encGraph (encList encUEdge) :=
    cons' he1 (cons' he2 (const (encOut := encList encUEdge) []))
  exact (listAppend encUEdge).comp (h12.prod hleaves)

private theorem computableInPolyTime_mgStepNat {γ : Type} {encIn : γ ↪ List Bool}
    {fn' : γ → ℕ} {fE : γ → List (ℕ × ℕ)} {fs fa : γ → ℕ}
    (hn' : ComputableInPolyTime fn' encIn encUnary)
    (hE : ComputableInPolyTime fE encIn (encList encUEdge))
    (hs : ComputableInPolyTime fs encIn encUnary)
    (ha : ComputableInPolyTime fa encIn encUnary) :
    ComputableInPolyTime (fun x => mgStepNat (fn' x) (fE x) (fs x) (fa x)) encIn encNat := by
  unfold mgStepNat
  have hm' : ComputableInPolyTime (fun x => (fE x).length) encIn encUnary :=
    (length_list encUEdge).comp hE
  have hsink : ComputableInPolyTime (fun x => fn' x + 2) encIn encUnary :=
    unary_add' hn' (const (encOut := encUnary) 2)
  have hacc : ComputableInPolyTime (fun x => fn' x + 1) encIn encUnary :=
    unary_add' hn' (const (encOut := encUnary) 1)
  have hnm : ComputableInPolyTime (fun x => fn' x + (fE x).length) encIn encUnary :=
    unary_add' hn' hm'
  have he : ComputableInPolyTime (fun x => (fE x).getD (fa x - fn' x) (0, 0)) encIn encUEdge :=
    listGetDWithInput hE (unary_sub' ha hn') (0, 0)
  have hbranchE : ComputableInPolyTime
      (fun x =>
        let e := (fE x).getD (fa x - fn' x) (0, 0)
        if decide (fs x = e.1) then e.2
        else if decide (fs x = e.2) then e.1
        else fn' x + 2)
      encIn encUnary :=
    ComputableInPolyTime.ite (decide_eq' hs (fst' he)) (snd' he)
      (ComputableInPolyTime.ite (decide_eq' hs (snd' he)) (fst' he) hsink)
  have hbranchV : ComputableInPolyTime
      (fun x =>
        if decide (fa x = fn' x + (fE x).length) then fn' x + 1
        else if decide (fn' x ≤ fa x) && decide (fa x < fn' x + (fE x).length) then
          let e := (fE x).getD (fa x - fn' x) (0, 0)
          if decide (fs x = e.1) then e.2
          else if decide (fs x = e.2) then e.1
          else fn' x + 2
        else fn' x + 2)
      encIn encUnary :=
    ComputableInPolyTime.ite (decide_eq' ha hnm) hacc
      (ComputableInPolyTime.ite (bool_and' (unary_le' hn' ha) (unary_lt' ha hnm)) hbranchE hsink)
  have hU : ComputableInPolyTime
      (fun x =>
        if decide (fs x = fn' x) then
          if decide (fa x < fn' x) then fa x else fn' x + 2
        else if decide (fs x < fn' x) then
          if decide (fa x = fn' x + (fE x).length) then fn' x + 1
          else if decide (fn' x ≤ fa x) && decide (fa x < fn' x + (fE x).length) then
            let e := (fE x).getD (fa x - fn' x) (0, 0)
            if decide (fs x = e.1) then e.2
            else if decide (fs x = e.2) then e.1
            else fn' x + 2
          else fn' x + 2
        else fn' x + 2)
      encIn encUnary :=
    ComputableInPolyTime.ite (decide_eq' hs hn')
      (ComputableInPolyTime.ite (unary_lt' ha hn') ha hsink)
      (ComputableInPolyTime.ite (unary_lt' hs hn') hbranchV hsink)
  exact unary_to_binary.comp' hU

private theorem computableInPolyTime_encMGDFA :
    ComputableInPolyTime encMGDFA Cslib.Complexity.encGraph encEncDFA := by
  unfold encMGDFA
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      Cslib.Complexity.encGraph encUnary :=
    (length_list encNat).comp Cslib.Complexity.Graph.computableInPolyTime_distinctVertices
  have hn' : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length + 3)
      Cslib.Complexity.encGraph encUnary :=
    unary_add' hn (const (encOut := encUnary) 3)
  have hE : ComputableInPolyTime normEdgesNat Cslib.Complexity.encGraph (encList encUEdge) :=
    computableInPolyTime_normEdgesNat
  have hm' : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => (normEdgesNat G).length)
      Cslib.Complexity.encGraph encUnary := (length_list encUEdge).comp hE
  have hbase : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        G.distinctVertices.length + 3 + (normEdgesNat G).length + 2)
      Cslib.Complexity.encGraph encUnary :=
    unary_add' (unary_add' hn' hm') (const (encOut := encUnary) 2)
  have hΔ : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        10 * (G.distinctVertices.length + 3 + (normEdgesNat G).length + 2) ^ 3 + 1)
      Cslib.Complexity.encGraph encUnary :=
    unary_add' (unary_mul' (const (encOut := encUnary) 10) ((unary_pow 3).comp hbase))
      (const (encOut := encUnary) 1)
  have hnumS : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => G.distinctVertices.length + 3 + 3)
      Cslib.Complexity.encGraph encUnary :=
    unary_add' hn' (const (encOut := encUnary) 3)
  have halpha : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        G.distinctVertices.length + 3 + (normEdgesNat G).length + 1 +
          (10 * (G.distinctVertices.length + 3 + (normEdgesNat G).length + 2) ^ 3 + 1))
      Cslib.Complexity.encGraph encUnary :=
    unary_add' (unary_add' (unary_add' hn' hm') (const (encOut := encUnary) 1)) hΔ
  have haccList : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range (G.distinctVertices.length + 3 + 3)).map fun s =>
          decide (s = G.distinctVertices.length + 3 + 1))
      Cslib.Complexity.encGraph (encList encBool) := by
    refine mapWithInput (unary_range' hnumS) ?_
    exact decide_eq' (snd Cslib.Complexity.encGraph encUnary)
      (unary_add' (hn'.comp (fst Cslib.Complexity.encGraph encUnary))
        (const (encOut := encUnary) 1))
  have hacc : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range (G.distinctVertices.length + 3 + 3)).map fun s =>
          decide (s = G.distinctVertices.length + 3 + 1))
      Cslib.Complexity.encGraph encBits :=
    listToBits.comp' haccList
  have htrans : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        (List.range (G.distinctVertices.length + 3 + 3)).map fun s =>
          (List.range (G.distinctVertices.length + 3 + (normEdgesNat G).length + 1 +
            (10 * (G.distinctVertices.length + 3 + (normEdgesNat G).length + 2) ^ 3 + 1))).map
              fun a => mgStepNat (G.distinctVertices.length + 3) (normEdgesNat G) s a)
      Cslib.Complexity.encGraph (encList (encList encNat)) := by
    refine mapWithInput (unary_range' hnumS) ?_
    let encGS := encPair Cslib.Complexity.encGraph encUnary
    have hG1 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1)
        encGS Cslib.Complexity.encGraph := fst Cslib.Complexity.encGraph encUnary
    have hs1 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.2)
        encGS encUnary := snd Cslib.Complexity.encGraph encUnary
    refine mapWithInput (unary_range' (halpha.comp' hG1)) ?_
    have hp1 := fst encGS encUnary
    exact computableInPolyTime_mgStepNat
      (hn'.comp' (hG1.comp' hp1))
      (hE.comp' (hG1.comp' hp1))
      (hs1.comp' hp1)
      (snd encGS encUnary)
  exact encEncDFA_mk_polyTime
    (unary_to_binary.comp hnumS)
    (unary_to_binary.comp halpha)
    (unary_to_binary.comp hn')
    hacc
    htrans

/-- Native multi-tape polynomial-time certificate for `vcToDSAMin`. -/
theorem computableInPolyTime_vcToDSAMin :
    ComputableInPolyTime vcToDSAMin Cslib.Complexity.encVertexCoverInstance encDSAMinInstance := by
  unfold vcToDSAMin
  have hG : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance => x.graph)
      Cslib.Complexity.encVertexCoverInstance Cslib.Complexity.encGraph :=
    Cslib.Complexity.encVertexCoverInstance_graph_polyTime .id'
  have hk : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance => x.k)
      Cslib.Complexity.encVertexCoverInstance encNat :=
    Cslib.Complexity.encVertexCoverInstance_k_polyTime .id'
  have hn : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance => x.graph.distinctVertices.length)
      Cslib.Complexity.encVertexCoverInstance encUnary :=
    ((length_list encNat).comp Cslib.Complexity.Graph.computableInPolyTime_distinctVertices).comp hG
  have hkU : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance =>
        Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length (encNat x.k).reverse)
      Cslib.Complexity.encVertexCoverInstance encUnary :=
    bitsBoundedBinaryValueWithInput hn (bitsReverse.comp (encoding_comp hk))
  have hcond : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance =>
        decide (Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
          (encNat x.k).reverse = x.k))
      Cslib.Complexity.encVertexCoverInstance encBool :=
    decide_eq' (unary_to_binary.comp hkU) hk
  have hn' : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance => x.graph.distinctVertices.length + 3)
      Cslib.Complexity.encVertexCoverInstance encUnary :=
    unary_add' hn (const (encOut := encUnary) 3)
  have hm' : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance => (normEdgesNat x.graph).length)
      Cslib.Complexity.encVertexCoverInstance encUnary :=
    ((length_list encUEdge).comp computableInPolyTime_normEdgesNat).comp hG
  have hbase : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance =>
        x.graph.distinctVertices.length + 3 + (normEdgesNat x.graph).length + 2)
      Cslib.Complexity.encVertexCoverInstance encUnary :=
    unary_add' (unary_add' hn' hm') (const (encOut := encUnary) 2)
  have hΔ : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance =>
        10 * (x.graph.distinctVertices.length + 3 + (normEdgesNat x.graph).length + 2) ^ 3 + 1)
      Cslib.Complexity.encVertexCoverInstance encUnary :=
    unary_add' (unary_mul' (const (encOut := encUnary) 10) ((unary_pow 3).comp hbase))
      (const (encOut := encUnary) 1)
  have h2Δ : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance =>
        2 * (10 * (x.graph.distinctVertices.length + 3 +
          (normEdgesNat x.graph).length + 2) ^ 3 + 1))
      Cslib.Complexity.encVertexCoverInstance encUnary :=
    unary_mul' (const (encOut := encUnary) 2) hΔ
  have hthrU : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance =>
        (Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
            (encNat x.k).reverse + 2) *
          (2 * (10 * (x.graph.distinctVertices.length + 3 +
            (normEdgesNat x.graph).length + 2) ^ 3 + 1)) +
        (2 * (10 * (x.graph.distinctVertices.length + 3 +
          (normEdgesNat x.graph).length + 2) ^ 3 + 1) - 1))
      Cslib.Complexity.encVertexCoverInstance encUnary :=
    unary_add'
      (unary_mul' (unary_add' hkU (const (encOut := encUnary) 2)) h2Δ)
      (unary_sub' h2Δ (const (encOut := encUnary) 1))
  have hyes : ComputableInPolyTime
      (fun x : Cslib.Complexity.VertexCoverInstance =>
        (⟨encMGDFA x.graph,
          (Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length
              (encNat x.k).reverse + 2) *
            (2 * (10 * (x.graph.distinctVertices.length + 3 +
              (normEdgesNat x.graph).length + 2) ^ 3 + 1)) +
          (2 * (10 * (x.graph.distinctVertices.length + 3 +
            (normEdgesNat x.graph).length + 2) ^ 3 + 1) - 1)⟩ :
          DSAMinInstance))
      Cslib.Complexity.encVertexCoverInstance encDSAMinInstance :=
    encDSAMinInstance_mk_polyTime (computableInPolyTime_encMGDFA.comp hG)
      (unary_to_binary.comp hthrU)
  exact ComputableInPolyTime.ite hcond hyes
    (const (encOut := encDSAMinInstance) ⟨⟨1, 1, 0, [false], [[0]]⟩, 0⟩)

/-- `Cslib.Complexity.VertexCover` Karp-reduces to `DSAMinimization` in polynomial time. -/
theorem polyTimeReducible_VertexCover_DSAMinimization :
    Cslib.Complexity.PolyTimeReducible Cslib.Complexity.encVertexCoverInstance encDSAMinInstance
      Cslib.Complexity.VertexCover DSAMinimization :=
  ⟨vcToDSAMin, computableInPolyTime_vcToDSAMin, fun x => (vcToDSAMin_mem_iff x).symm⟩

/-- `DSAMinimization` is `NP`-hard (`thm:np-complete`). -/
theorem DSAMinimization_npHard :
    Cslib.Complexity.NPHard encDSAMinInstance DSAMinimization :=
  Cslib.Complexity.VertexCover_npHard.trans polyTimeReducible_VertexCover_DSAMinimization

/-- **Theorem 4 (`thm:np-complete`, `main.tex:1791-1796`)**:
The DSA minimization problem (`DSAMinimization`) is `NP`-complete. -/
theorem DSAMinimization_npComplete :
    Cslib.Complexity.NPComplete encDSAMinInstance DSAMinimization :=
  ⟨DSAMinimization_mem_NP, DSAMinimization_npHard⟩

/-- Non-vacuity (YES instance): a concrete valid 2-state, 2-letter DFA (`L = Σ* · 0`) belongs
to `DSAMinimization` with budget `k = 10`. -/
theorem exists_mem_DSAMinimization :
    ∃ x : DSAMinInstance, x.dfa.IsValid ∧ 1 < x.dfa.numStates ∧ x ∈ DSAMinimization := by
  let M : EncDFA := ⟨2, 2, 0, [false, true], [[1, 0], [1, 0]]⟩
  have hM : M.IsValid :=
    ⟨by decide, by decide, by decide, fun r hr => by
      simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨by decide, fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide⟩⟩
  refine ⟨⟨M, 10⟩, hM, by decide,
    (mem_DSAMinimization_iff).mpr ⟨hM, by decide, Fin 2, inferInstance, inferInstance,
      DSA.ofDFA (M.toDFA hM), DSA.ofDFA_accepts (M.toDFA hM), ?_⟩⟩
  rw [DSA.ofDFA_size, completeDFASize_eq]
  simp [M]

/-- Non-vacuity (NO instance): the same valid 2-state, 2-letter DFA (`L = Σ* · 0`) does not
belong to `DSAMinimization` with budget `k = 3`. -/
theorem exists_not_mem_DSAMinimization :
    ∃ x : DSAMinInstance, x.dfa.IsValid ∧ 1 < x.dfa.numStates ∧ x ∉ DSAMinimization := by
  let M : EncDFA := ⟨2, 2, 0, [false, true], [[1, 0], [1, 0]]⟩
  have hM : M.IsValid :=
    ⟨by decide, by decide, by decide, fun r hr => by
      simp only [M, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨by decide, fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide⟩⟩
  refine ⟨⟨M, 3⟩, hM, by decide, fun hmem => ?_⟩
  rcases (mem_DSAMinimization_iff).mp hmem with ⟨_, _, σ, _, _, A, hacc, hsize⟩
  have h0_in : ([(⟨0, by decide⟩ : Fin 2)] : List (Fin 2)) ∈ A.accepts := by
    rw [hacc]
    change (M.toDFA hM).eval [⟨0, by decide⟩] ∈ (M.toDFA hM).accept
    rw [EncDFA.mem_toDFA_accept]
    have hstep : ((M.toDFA hM).step (M.toDFA hM).start ⟨0, by decide⟩).1 = 1 := by
      rw [EncDFA.toDFA_step_val, EncDFA.toDFA_start]
      rfl
    change M.accept.getD ((M.toDFA hM).step (M.toDFA hM).start ⟨0, by decide⟩).1 false = true
    rw [hstep]
    rfl
  have hnil_not : ([] : List (Fin 2)) ∉ A.accepts := by
    rw [hacc]
    change (M.toDFA hM).eval [] ∉ (M.toDFA hM).accept
    rw [EncDFA.mem_toDFA_accept]
    change M.accept.getD (M.toDFA hM).start.1 false ≠ true
    rw [EncDFA.toDFA_start]
    dsimp only [M]
    decide
  have hstart_not : A.start ∉ A.accept := by
    rwa [DSA.accepts_eq_acceptsFrom, DSA.nil_mem_acceptsFrom_iff] at hnil_not
  rw [DSA.mem_accepts] at h0_in
  obtain ⟨q₁, hq₁_acc, hrun⟩ := h0_in
  have hq_ne : q₁ ≠ A.start := fun h => hstart_not (h ▸ hq₁_acc)
  have hcard : 2 ≤ Fintype.card σ := by
    have h2 : ({A.start, q₁} : Finset σ).card ≤ Fintype.card σ := Finset.card_le_univ _
    rw [Finset.card_pair hq_ne.symm] at h2
    exact h2
  have htr_ne : A.transitions.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hno : A.NoMovePrefix A.start [⟨0, by decide⟩] := by
      rw [DSA.noMovePrefix_iff]
      intro q' l w₁ _ ht _
      rw [h] at ht
      exact Finset.notMem_empty _ ht
    exact List.cons_ne_nil _ _ ((DSA.RunFrom.stop A.start _ hno).unique hrun).2
  obtain ⟨t, ht⟩ := htr_ne
  have hcard_tr : 1 ≤ A.transitions.card := Finset.card_pos.mpr ⟨t, ht⟩
  have hsum : 1 ≤ ∑ x ∈ A.transitions, x.2.1.length :=
    Nat.le_trans (List.length_pos_of_ne_nil (A.nonempty_label t ht))
      (Finset.single_le_sum (f := fun x => x.2.1.length) (fun _ _ => Nat.zero_le _) ht)
  rw [DSA.size_eq] at hsize
  exact absurd (Nat.le_trans (Nat.add_le_add (Nat.add_le_add hcard hcard_tr) hsum) hsize)
    (by decide)

end Papers.arxiv_2410_22761
