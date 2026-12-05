module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lee M Gunderson, Gecia Bravo-Hermsdorff,
   Peter Orbanz, "The Graph Pencil Method: Mapping Subgraph Densities to Stochastic Block
   Models", arXiv:2402.00188 (v1), https://arxiv.org/abs/2402.00188v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00188.Defs

import Mathlib.Data.Fintype.Sets

/-!
# Singly-Rooted Gluing Algebra of SBM Subgraph Densities

Formalizes the singly-rooted homomorphism density algebra of `SBM(π, B)` from Section 4.1 and
Appendix A of `arXiv:2402.00188v1` (following Lovász, Chapter 6):

- `singlyRootedDensity`: vector of length `K` fixing one root vertex to block `k`.
- `glueSinglyRooted` & `singlyRootedDensity_glue`: gluing at the root corresponds to entrywise
  multiplication (Hadamard product).
- `unroot_singlyRootedDensity`: unrooting corresponds to the weighted dot product with `π`.
- `singlyRootedDensity_starPattern` & `sbmHomDensity_starPattern`: star densities equal the
  degree moments `∑ k, π k * (blockDegree π B k) ^ r` (`Table 1`, Equations (5)–(6)).

## Source correspondence

- `060themethodSubgraphToSBM.tex:362-480`: singly-rooted density, gluing, unrooting, Table 1.
- `110appendix_glyphs.tex:72-226`: detailed derivations of singly-rooted gluing and unrooting.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2402_00188

open SimpleGraph

/-! ### Singly-rooted homomorphism densities and gluing -/

section SinglyRooted

/-- Singly-rooted homomorphism density `μ_k(g, v)` of a graph `g` with root vertex `v` fixed
to block `k`. -/
def singlyRootedDensity {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) {V : Type*} [Fintype V] [DecidableEq V]
    (g : SimpleGraph V) [DecidableRel g.Adj] (v : V) (k : Fin K) : ℝ :=
  ∑ φ ∈ Finset.univ.filter (fun φ : V → Fin K ↦ φ v = k),
    (∏ i ∈ Finset.univ.erase v, π (φ i)) * ∏ e ∈ g.edgeFinset, sym2EdgeWeight B hB φ e

/-- Definitional unfolding of `singlyRootedDensity`. -/
theorem singlyRootedDensity_def {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) {V : Type*} [Fintype V] [DecidableEq V]
    (g : SimpleGraph V) [DecidableRel g.Adj] (v : V) (k : Fin K) :
    singlyRootedDensity π B hB g v k =
      ∑ φ ∈ Finset.univ.filter (fun φ : V → Fin K ↦ φ v = k),
        (∏ i ∈ Finset.univ.erase v, π (φ i)) *
          ∏ e ∈ g.edgeFinset, sym2EdgeWeight B hB φ e := (rfl)

/-- Unrooting a singly-rooted subgraph density by taking the `π`-weighted dot product recovers
the unrooted `sbmHomDensity`. -/
theorem unroot_singlyRootedDensity {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) {V : Type*} [Fintype V] [DecidableEq V]
    (g : SimpleGraph V) [DecidableRel g.Adj] (v : V) :
    ∑ k : Fin K, π k * singlyRootedDensity π B hB g v k = sbmHomDensity π B hB g := by
  rw [sbmHomDensity_def]
  simp_rw [singlyRootedDensity_def, Finset.mul_sum, Finset.sum_filter]
  have hterm : ∀ k : Fin K, ∀ φ : V → Fin K,
      (if φ v = k then π k * ((∏ i ∈ Finset.univ.erase v, π (φ i)) *
        ∏ e ∈ g.edgeFinset, sym2EdgeWeight B hB φ e) else 0) =
      if φ v = k then (∏ i : V, π (φ i)) *
        ∏ e ∈ g.edgeFinset, sym2EdgeWeight B hB φ e else 0 := by
    intro k φ
    split_ifs with h
    · rw [← h, ← mul_assoc,
        Finset.mul_prod_erase Finset.univ (fun i ↦ π (φ i)) (Finset.mem_univ v)]
    · rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  simp

/-- Permuting block labels permutes the entries of `singlyRootedDensity`. -/
theorem singlyRootedDensity_reindex {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (σ : Equiv.Perm (Fin K)) {V : Type*} [Fintype V] [DecidableEq V]
    (g : SimpleGraph V) [DecidableRel g.Adj] (v : V) (k : Fin K) :
    singlyRootedDensity (π ∘ σ) (B.submatrix σ σ) (hB.submatrix σ) g v k =
      singlyRootedDensity π B hB g v (σ k) := by
  rw [singlyRootedDensity_def, singlyRootedDensity_def, Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) σ) _ _ fun φ ↦ ?_
  have hcond : (φ v = k) ↔ ((Equiv.arrowCongr (Equiv.refl V) σ φ) v = σ k) := by
    simp [Equiv.arrowCongr_apply, σ.apply_eq_iff_eq]
  simp only [hcond]
  split_ifs with h
  · congr 1
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u w => simp [Equiv.arrowCongr_apply]
  · rfl

/-- Isomorphic singly-rooted graphs have equal `singlyRootedDensity`. -/
theorem singlyRootedDensity_eq_of_iso {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {g₁ : SimpleGraph V₁} {g₂ : SimpleGraph V₂} [DecidableRel g₁.Adj] [DecidableRel g₂.Adj]
    (e : g₁ ≃g g₂) {v₁ : V₁} {v₂ : V₂} (hv : e v₁ = v₂) (k : Fin K) :
    singlyRootedDensity π B hB g₁ v₁ k = singlyRootedDensity π B hB g₂ v₂ k := by
  classical
  rw [singlyRootedDensity_def, singlyRootedDensity_def, Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (Equiv.arrowCongr e.toEquiv (Equiv.refl (Fin K))) _ _ fun φ ↦ ?_
  have heq : (φ v₁ = k) ↔ (Equiv.arrowCongr e.toEquiv (Equiv.refl (Fin K)) φ v₂ = k) := by
    rw [← hv]
    change φ v₁ = k ↔ φ (e.symm (e v₁)) = k
    rw [e.symm_apply_apply]
  simp only [heq]
  split_ifs with h
  · have hprodV : (∏ i ∈ Finset.univ.erase v₁, π (φ i)) =
        ∏ j ∈ Finset.univ.erase v₂,
          π (Equiv.arrowCongr e.toEquiv (Equiv.refl (Fin K)) φ j) := by
      refine Finset.prod_bij (fun i _ ↦ e i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
        intro h2
        apply hi
        apply e.injective
        rw [h2, hv]
      · intro a _ b _ hab
        exact e.injective hab
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro h1
        apply hj
        rw [← hv, ← h1, e.apply_symm_apply]
      · intro i _
        change π (φ i) = π (φ (e.symm (e i)))
        rw [e.symm_apply_apply]
    have hprodE : (∏ c ∈ g₁.edgeFinset, sym2EdgeWeight B hB φ c) =
        ∏ d ∈ g₂.edgeFinset,
          sym2EdgeWeight B hB (Equiv.arrowCongr e.toEquiv (Equiv.refl (Fin K)) φ) d := by
      rw [Finset.prod_subtype g₁.edgeFinset (fun _ ↦ SimpleGraph.mem_edgeFinset),
        Finset.prod_subtype g₂.edgeFinset (fun _ ↦ SimpleGraph.mem_edgeFinset)]
      refine Fintype.prod_equiv e.mapEdgeSet _ _ fun c ↦ ?_
      change sym2EdgeWeight B hB φ (c : Sym2 V₁) =
        sym2EdgeWeight B hB (φ ∘ e.symm) (Sym2.map e (c : Sym2 V₁))
      rw [sym2EdgeWeight_map]
      congr 1
      funext x
      simp
    rw [hprodV, hprodE]
  · rfl

/-- When `∑ k, π k = 1`, any edgeless singly-rooted graph has `singlyRootedDensity` equal to
`1`. -/
@[simp]
theorem singlyRootedDensity_bot {K : ℕ} (π : Fin K → ℝ) (hπ₁ : ∑ k, π k = 1)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.IsSymm) {V : Type*} [Fintype V] [DecidableEq V]
    (v : V) (k : Fin K) :
    singlyRootedDensity π B hB (⊥ : SimpleGraph V) v k = 1 := by
  classical
  rw [singlyRootedDensity_def]
  have hempty : ∀ (inst : Fintype (⊥ : SimpleGraph V).edgeSet),
      @SimpleGraph.edgeFinset V ⊥ inst = ∅ := fun inst ↦ by
    rw [Subsingleton.elim inst fintypeEdgeSetBot, edgeFinset_bot]
  simp_rw [hempty, Finset.prod_empty, mul_one]
  let eSub : {φ : V → Fin K // φ v = k} ≃ ({i : V // i ≠ v} → Fin K) :=
    { toFun := fun φ i ↦ φ.1 i.1
      invFun := fun ψ ↦ ⟨fun x ↦ if hx : x = v then k else ψ ⟨x, hx⟩, by simp⟩
      left_inv := fun φ ↦ Subtype.ext (funext fun x ↦ by
        by_cases hx : x = v
        · simp [hx, φ.2]
        · simp [hx])
      right_inv := fun ψ ↦ funext fun i ↦ by simp [i.2] }
  have hsub := Finset.sum_subtype (Finset.univ.filter (fun φ : V → Fin K ↦ φ v = k))
    (p := fun φ : V → Fin K ↦ φ v = k) (F := Subtype.fintype _) (fun _ ↦ by simp)
    (fun φ ↦ ∏ i ∈ Finset.univ.erase v, π (φ i))
  rw [hsub]
  have hterm : (∑ φ : {φ : V → Fin K // φ v = k}, ∏ i ∈ Finset.univ.erase v, π (φ.1 i)) =
      ∑ φ : {φ : V → Fin K // φ v = k}, ∏ i : {i : V // i ≠ v}, π (φ.1 i.1) := by
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    exact Finset.prod_subtype (Finset.univ.erase v) (p := fun i : V ↦ i ≠ v)
      (fun _ ↦ by simp) (fun x ↦ π (φ.1 x))
  rw [hterm]
  refine (Fintype.sum_equiv eSub
    (fun φ : {φ : V → Fin K // φ v = k} ↦ ∏ i : {i : V // i ≠ v}, π (φ.1 i.1))
    (fun ψ : {i : V // i ≠ v} → Fin K ↦ ∏ i, π (ψ i)) (fun _ ↦ rfl)).trans ?_
  rw [← Fintype.prod_sum (fun (_ : {i : V // i ≠ v}) (x : Fin K) ↦ π x)]
  simp only [hπ₁, Finset.prod_const_one]

private def singProjL {V₁ V₂ : Type*} (v₁ : V₁) {v₂ : V₂} :
    Option ({i : V₁ // i ≠ v₁} ⊕ {j : V₂ // j ≠ v₂}) → Option V₁
  | none => some v₁
  | some (Sum.inl a) => some a.1
  | some (Sum.inr _) => none

private def singProjR {V₁ V₂ : Type*} {v₁ : V₁} (v₂ : V₂) :
    Option ({i : V₁ // i ≠ v₁} ⊕ {j : V₂ // j ≠ v₂}) → Option V₂
  | none => some v₂
  | some (Sum.inl _) => none
  | some (Sum.inr c) => some c.1

private def glueSinglyAdj {V₁ V₂ : Type*} (g₁ : SimpleGraph V₁) (v₁ : V₁)
    (g₂ : SimpleGraph V₂) (v₂ : V₂)
    (x y : Option ({i : V₁ // i ≠ v₁} ⊕ {j : V₂ // j ≠ v₂})) : Prop :=
  (match singProjL v₁ (v₂ := v₂) x, singProjL v₁ (v₂ := v₂) y with
    | some a, some b => g₁.Adj a b
    | _, _ => False) ∨
  (match singProjR (v₁ := v₁) v₂ x, singProjR (v₁ := v₁) v₂ y with
    | some c, some d => g₂.Adj c d
    | _, _ => False)

private lemma glueSinglyAdj_symm {V₁ V₂ : Type*} (g₁ : SimpleGraph V₁) (v₁ : V₁)
    (g₂ : SimpleGraph V₂) (v₂ : V₂) :
    Std.Symm (glueSinglyAdj g₁ v₁ g₂ v₂) where
  symm x y h := by
    rcases h with h₁ | h₂
    · left
      cases hx : singProjL v₁ (v₂ := v₂) x <;> cases hy : singProjL v₁ (v₂ := v₂) y <;>
        simp_all [g₁.adj_comm]
    · right
      cases hx : singProjR (v₁ := v₁) v₂ x <;> cases hy : singProjR (v₁ := v₁) v₂ y <;>
        simp_all [g₂.adj_comm]

private lemma glueSinglyAdj_loopless {V₁ V₂ : Type*} (g₁ : SimpleGraph V₁) (v₁ : V₁)
    (g₂ : SimpleGraph V₂) (v₂ : V₂) :
    Std.Irrefl (glueSinglyAdj g₁ v₁ g₂ v₂) where
  irrefl x h := by
    rcases h with h₁ | h₂
    · cases hx : singProjL v₁ (v₂ := v₂) x <;> simp_all
    · cases hx : singProjR (v₁ := v₁) v₂ x <;> simp_all

/-- Gluing two singly-rooted graphs `(g₁, v₁)` and `(g₂, v₂)` at their root vertices, realized on
`Option ({i : V₁ // i ≠ v₁} ⊕ {j : V₂ // j ≠ v₂})` with glued root `none`. -/
def glueSinglyRooted {V₁ V₂ : Type*} (g₁ : SimpleGraph V₁) (v₁ : V₁)
    (g₂ : SimpleGraph V₂) (v₂ : V₂) :
    SimpleGraph (Option ({i : V₁ // i ≠ v₁} ⊕ {j : V₂ // j ≠ v₂})) where
  Adj := glueSinglyAdj g₁ v₁ g₂ v₂
  symm := glueSinglyAdj_symm g₁ v₁ g₂ v₂
  loopless := glueSinglyAdj_loopless g₁ v₁ g₂ v₂

private lemma glueSinglyRooted_adj_eq {V₁ V₂ : Type*} (g₁ : SimpleGraph V₁) (v₁ : V₁)
    (g₂ : SimpleGraph V₂) (v₂ : V₂)
    (x y : Option ({i : V₁ // i ≠ v₁} ⊕ {j : V₂ // j ≠ v₂})) :
    (glueSinglyRooted g₁ v₁ g₂ v₂).Adj x y = glueSinglyAdj g₁ v₁ g₂ v₂ x y := rfl

/-- Decidable adjacency instance for `glueSinglyRooted`. -/
instance instDecidableRelGlueSinglyRootedAdj {V₁ V₂ : Type*} (g₁ : SimpleGraph V₁) (v₁ : V₁)
    (g₂ : SimpleGraph V₂) (v₂ : V₂) [DecidableRel g₁.Adj] [DecidableRel g₂.Adj] :
    DecidableRel (glueSinglyRooted g₁ v₁ g₂ v₂).Adj := fun x y ↦
  let p : Prop :=
    (match x, y with
      | none, some (Sum.inl a) => g₁.Adj v₁ a.1
      | some (Sum.inl a), none => g₁.Adj a.1 v₁
      | some (Sum.inl a), some (Sum.inl b) => g₁.Adj a.1 b.1
      | _, _ => False) ∨
    (match x, y with
      | none, some (Sum.inr c) => g₂.Adj v₂ c.1
      | some (Sum.inr c), none => g₂.Adj c.1 v₂
      | some (Sum.inr c), some (Sum.inr d) => g₂.Adj c.1 d.1
      | _, _ => False)
  have hiff : p ↔ (glueSinglyRooted g₁ v₁ g₂ v₂).Adj x y := by
    rcases x with (_ | a | c) <;> rcases y with (_ | b | d) <;>
      simp [p, glueSinglyRooted_adj_eq, glueSinglyAdj, singProjL, singProjR]
  have hd : Decidable p := by
    dsimp only [p]
    rcases x with (_ | a | c) <;> rcases y with (_ | b | d) <;> infer_instance
  match hd with
  | .isTrue hp => .isTrue (hiff.mp hp)
  | .isFalse hp => .isFalse (fun h ↦ hp (hiff.mpr h))

private def glueInL {V₁ V₂ : Type*} [DecidableEq V₁] (v₁ : V₁) (v₂ : V₂) (x : V₁) :
    Option ({i : V₁ // i ≠ v₁} ⊕ {j : V₂ // j ≠ v₂}) :=
  if hx : x = v₁ then none else some (Sum.inl ⟨x, hx⟩)

private def glueInR {V₁ V₂ : Type*} [DecidableEq V₂] (v₁ : V₁) (v₂ : V₂) (y : V₂) :
    Option ({i : V₁ // i ≠ v₁} ⊕ {j : V₂ // j ≠ v₂}) :=
  if hy : y = v₂ then none else some (Sum.inr ⟨y, hy⟩)

private lemma glueInL_injective {V₁ V₂ : Type*} [DecidableEq V₁] (v₁ : V₁) (v₂ : V₂) :
    Function.Injective (glueInL v₁ v₂) := by
  intro x y h
  by_cases hx : x = v₁ <;> by_cases hy : y = v₁
  · exact hx.trans hy.symm
  · simp [glueInL, hx, hy] at h
  · simp [glueInL, hx, hy] at h
  · simp only [glueInL, hx, hy, ↓reduceDIte, Option.some.injEq, Sum.inl.injEq,
      Subtype.mk.injEq] at h
    exact h

private lemma glueInR_injective {V₁ V₂ : Type*} [DecidableEq V₂] (v₁ : V₁) (v₂ : V₂) :
    Function.Injective (glueInR v₁ v₂) := by
  intro x y h
  by_cases hx : x = v₂ <;> by_cases hy : y = v₂
  · exact hx.trans hy.symm
  · simp [glueInR, hx, hy] at h
  · simp [glueInR, hx, hy] at h
  · simp only [glueInR, hx, hy, ↓reduceDIte, Option.some.injEq, Sum.inr.injEq,
      Subtype.mk.injEq] at h
    exact h

private lemma singProjL_eq_some_iff {V₁ V₂ : Type*} [DecidableEq V₁] (v₁ : V₁) (v₂ : V₂)
    (x : Option ({i : V₁ // i ≠ v₁} ⊕ {j : V₂ // j ≠ v₂})) (a : V₁) :
    singProjL (V₂ := V₂) (v₂ := v₂) v₁ x = some a ↔ glueInL v₁ v₂ a = x := by
  rcases x with (_ | ⟨b, hb⟩ | ⟨c, hc⟩)
  · by_cases ha : a = v₁
    · simp [singProjL, glueInL, ha]
    · simp only [singProjL, glueInL, ha, ↓reduceDIte, Option.some.injEq, reduceCtorEq,
        iff_false]
      exact Ne.symm ha
  · by_cases ha : a = v₁
    · simp only [singProjL, glueInL, ha, ↓reduceDIte, Option.some.injEq, reduceCtorEq,
        iff_false]
      exact hb
    · simp [singProjL, glueInL, ha, Subtype.ext_iff, eq_comm]
  · by_cases ha : a = v₁ <;> simp [singProjL, glueInL, ha]

private lemma singProjR_eq_some_iff {V₁ V₂ : Type*} [DecidableEq V₂] (v₁ : V₁) (v₂ : V₂)
    (x : Option ({i : V₁ // i ≠ v₁} ⊕ {j : V₂ // j ≠ v₂})) (c : V₂) :
    singProjR (V₁ := V₁) (v₁ := v₁) v₂ x = some c ↔ glueInR v₁ v₂ c = x := by
  rcases x with (_ | ⟨b, hb⟩ | ⟨d, hd⟩)
  · by_cases hc : c = v₂
    · simp [singProjR, glueInR, hc]
    · simp only [singProjR, glueInR, hc, ↓reduceDIte, Option.some.injEq, reduceCtorEq,
        iff_false]
      exact Ne.symm hc
  · by_cases hc : c = v₂ <;> simp [singProjR, glueInR, hc]
  · by_cases hc : c = v₂
    · simp only [singProjR, glueInR, hc, ↓reduceDIte, Option.some.injEq, reduceCtorEq,
        iff_false]
      exact hd
    · simp [singProjR, glueInR, hc, Subtype.ext_iff, eq_comm]

/-- Gluing two singly-rooted graphs at their roots corresponds to pointwise (Hadamard)
multiplication of their `singlyRootedDensity` vectors. -/
theorem singlyRootedDensity_glue {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (g₁ : SimpleGraph V₁) (v₁ : V₁) (g₂ : SimpleGraph V₂) (v₂ : V₂)
    [DecidableRel g₁.Adj] [DecidableRel g₂.Adj] (k : Fin K) :
    singlyRootedDensity π B hB (glueSinglyRooted g₁ v₁ g₂ v₂) none k =
      singlyRootedDensity π B hB g₁ v₁ k * singlyRootedDensity π B hB g₂ v₂ k := by
  classical
  rw [singlyRootedDensity_def, singlyRootedDensity_def, singlyRootedDensity_def]
  rw [Finset.sum_subtype _ (p := fun φ : Option _ → Fin K ↦ φ none = k)
      (F := Subtype.fintype _) (fun _ ↦ by simp),
    Finset.sum_subtype _ (p := fun φ : V₁ → Fin K ↦ φ v₁ = k)
      (F := Subtype.fintype _) (fun _ ↦ by simp),
    Finset.sum_subtype _ (p := fun φ : V₂ → Fin K ↦ φ v₂ = k)
      (F := Subtype.fintype _) (fun _ ↦ by simp)]
  let Vglue := Option ({i : V₁ // i ≠ v₁} ⊕ {j : V₂ // j ≠ v₂})
  let eAssign : {φ : Vglue → Fin K // φ none = k} ≃
      {φ₁ : V₁ → Fin K // φ₁ v₁ = k} × {φ₂ : V₂ → Fin K // φ₂ v₂ = k} :=
    { toFun := fun φ ↦
        (⟨fun x ↦ φ.1 (glueInL v₁ v₂ x), by simp [glueInL, φ.2]⟩,
         ⟨fun y ↦ φ.1 (glueInR v₁ v₂ y), by simp [glueInR, φ.2]⟩)
      invFun := fun p ↦ ⟨fun z ↦ match z with
          | none => k
          | some (Sum.inl a) => p.1.1 a.1
          | some (Sum.inr c) => p.2.1 c.1, rfl⟩
      left_inv := fun φ ↦ Subtype.ext (funext fun z ↦ by
        rcases z with (_ | a | c)
        · exact φ.2.symm
        · simp [glueInL, a.2]
        · simp [glueInR, c.2])
      right_inv := fun p ↦ Prod.ext
        (Subtype.ext (funext fun x ↦ by
          by_cases hx : x = v₁ <;> simp [glueInL, hx, p.1.2]))
        (Subtype.ext (funext fun y ↦ by
          by_cases hy : y = v₂ <;> simp [glueInR, hy, p.2.2])) }
  rw [Fintype.sum_equiv eAssign _ (fun p ↦
    ((∏ i ∈ Finset.univ.erase v₁, π (p.1.1 i)) * ∏ c ∈ g₁.edgeFinset, sym2EdgeWeight B hB p.1.1 c) *
      ((∏ j ∈ Finset.univ.erase v₂, π (p.2.1 j)) *
        ∏ d ∈ g₂.edgeFinset, sym2EdgeWeight B hB p.2.1 d))]
  · rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.mul_sum]
  · intro φ
    have hV : (∏ i ∈ Finset.univ.erase (none : Vglue), π (φ.1 i)) =
        (∏ i ∈ Finset.univ.erase v₁, π ((eAssign φ).1.1 i)) *
          ∏ j ∈ Finset.univ.erase v₂, π ((eAssign φ).2.1 j) := by
      have herase : Finset.univ.erase (none : Vglue) =
          Finset.univ.map ⟨some, Option.some_injective _⟩ := by
        ext x; rcases x with (_ | a) <;> simp
      rw [herase, Finset.prod_map]
      change (∏ x : {i : V₁ // i ≠ v₁} ⊕ {j : V₂ // j ≠ v₂}, π (φ.1 (some x))) = _
      rw [Fintype.prod_sum_type]
      congr 1
      · rw [Finset.prod_subtype (Finset.univ.erase v₁) (p := fun i : V₁ ↦ i ≠ v₁)
          (fun _ ↦ by simp) (fun x ↦ π ((eAssign φ).1.1 x))]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        simp [eAssign, glueInL, a.2]
      · rw [Finset.prod_subtype (Finset.univ.erase v₂) (p := fun j : V₂ ↦ j ≠ v₂)
          (fun _ ↦ by simp) (fun y ↦ π ((eAssign φ).2.1 y))]
        refine Finset.prod_congr rfl fun c _ ↦ ?_
        simp [eAssign, glueInR, c.2]
    let fL : Sym2 V₁ ↪ Sym2 Vglue :=
      ⟨Sym2.map (glueInL v₁ v₂), fun e₁ e₂ h ↦ by
        induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        change s(glueInL v₁ v₂ a₁, glueInL v₁ v₂ b₁) = s(glueInL v₁ v₂ a₂, glueInL v₁ v₂ b₂) at h
        rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · rw [glueInL_injective v₁ v₂ h₁, glueInL_injective v₁ v₂ h₂]
        · rw [glueInL_injective v₁ v₂ h₁, glueInL_injective v₁ v₂ h₂, Sym2.eq_swap]⟩
    let fR : Sym2 V₂ ↪ Sym2 Vglue :=
      ⟨Sym2.map (glueInR v₁ v₂), fun e₁ e₂ h ↦ by
        induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        change s(glueInR v₁ v₂ a₁, glueInR v₁ v₂ b₁) = s(glueInR v₁ v₂ a₂, glueInR v₁ v₂ b₂) at h
        rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · rw [glueInR_injective v₁ v₂ h₁, glueInR_injective v₁ v₂ h₂]
        · rw [glueInR_injective v₁ v₂ h₁, glueInR_injective v₁ v₂ h₂, Sym2.eq_swap]⟩
    have hEs : (glueSinglyRooted g₁ v₁ g₂ v₂).edgeFinset =
        g₁.edgeFinset.map fL ∪ g₂.edgeFinset.map fR := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
          Finset.mem_map, fL, fR]
        rw [glueSinglyRooted_adj_eq, glueSinglyAdj]
        constructor
        · rintro (h₁ | h₂)
          · cases hx : singProjL v₁ x with
            | none => simp [hx] at h₁
            | some a =>
              cases hy : singProjL v₁ y with
              | none => simp [hx, hy] at h₁
              | some b =>
                simp only [hx, hy] at h₁
                rw [singProjL_eq_some_iff] at hx hy
                left
                refine ⟨s(a, b), h₁, ?_⟩
                change s(glueInL v₁ v₂ a, glueInL v₁ v₂ b) = s(x, y)
                rw [hx, hy]
          · cases hx : singProjR v₂ x with
            | none => simp [hx] at h₂
            | some c =>
              cases hy : singProjR v₂ y with
              | none => simp [hx, hy] at h₂
              | some d =>
                simp only [hx, hy] at h₂
                rw [singProjR_eq_some_iff] at hx hy
                right
                refine ⟨s(c, d), h₂, ?_⟩
                change s(glueInR v₁ v₂ c, glueInR v₁ v₂ d) = s(x, y)
                rw [hx, hy]
        · rintro (⟨c, hc, hce⟩ | ⟨d, hd, hde⟩)
          · induction c using Sym2.ind with
            | _ a b =>
              rw [SimpleGraph.mem_edgeSet] at hc
              change s(glueInL v₁ v₂ a, glueInL v₁ v₂ b) = s(x, y) at hce
              left
              rcases Sym2.eq_iff.mp hce with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · rw [← singProjL_eq_some_iff v₁ v₂ x a] at ha
                rw [← singProjL_eq_some_iff v₁ v₂ y b] at hb
                simp [ha, hb, hc]
              · rw [← singProjL_eq_some_iff v₁ v₂ y a] at ha
                rw [← singProjL_eq_some_iff v₁ v₂ x b] at hb
                simp [ha, hb, (g₁.adj_comm _ _).mp hc]
          · induction d using Sym2.ind with
            | _ c d =>
              rw [SimpleGraph.mem_edgeSet] at hd
              change s(glueInR v₁ v₂ c, glueInR v₁ v₂ d) = s(x, y) at hde
              right
              rcases Sym2.eq_iff.mp hde with ⟨hc, hd'⟩ | ⟨hc, hd'⟩
              · rw [← singProjR_eq_some_iff v₁ v₂ x c] at hc
                rw [← singProjR_eq_some_iff v₁ v₂ y d] at hd'
                simp [hc, hd', hd]
              · rw [← singProjR_eq_some_iff v₁ v₂ y c] at hc
                rw [← singProjR_eq_some_iff v₁ v₂ x d] at hd'
                simp [hc, hd', (g₂.adj_comm _ _).mp hd]
    have hDisj : Disjoint (g₁.edgeFinset.map fL) (g₂.edgeFinset.map fR) := by
      have hLR : ∀ x y, glueInL v₁ v₂ x = glueInR v₁ v₂ y → x = v₁ ∧ y = v₂ := by
        intro x y h
        by_cases hx : x = v₁ <;> by_cases hy : y = v₂ <;> simp [glueInL, glueInR, hx, hy] at h ⊢
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases Finset.mem_map.mp h1 with ⟨c, hc, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨d, hd, hcd⟩
      induction c using Sym2.ind with
      | _ u₁ w₁ =>
        induction d using Sym2.ind with
        | _ u₂ w₂ =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hc
          change s(glueInR v₁ v₂ u₂, glueInR v₁ v₂ w₂) =
            s(glueInL v₁ v₂ u₁, glueInL v₁ v₂ w₁) at hcd
          rcases Sym2.eq_iff.mp hcd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · obtain ⟨rfl, _⟩ := hLR _ _ h₁.symm
            obtain ⟨hw, _⟩ := hLR _ _ h₂.symm
            exact g₁.ne_of_adj hc hw.symm
          · obtain ⟨rfl, _⟩ := hLR _ _ h₁.symm
            obtain ⟨hu, _⟩ := hLR _ _ h₂.symm
            exact g₁.ne_of_adj hc hu
    have hE : (∏ e ∈ (glueSinglyRooted g₁ v₁ g₂ v₂).edgeFinset, sym2EdgeWeight B hB φ.1 e) =
        (∏ c ∈ g₁.edgeFinset, sym2EdgeWeight B hB (eAssign φ).1.1 c) *
          ∏ d ∈ g₂.edgeFinset, sym2EdgeWeight B hB (eAssign φ).2.1 d := by
      rw [hEs, Finset.prod_union hDisj, Finset.prod_map, Finset.prod_map]
      change (∏ c ∈ g₁.edgeFinset, sym2EdgeWeight B hB φ.1 (Sym2.map (glueInL v₁ v₂) c)) *
          (∏ d ∈ g₂.edgeFinset, sym2EdgeWeight B hB φ.1 (Sym2.map (glueInR v₁ v₂) d)) = _
      simp only [sym2EdgeWeight_map]
      rfl
    rw [hV, hE]
    ring

/-- The singly-rooted homomorphism density of the `r`-edge star `starPattern r` rooted at its
center `0` in block `k` equals `(blockDegree π B k) ^ r`. -/
@[simp]
theorem singlyRootedDensity_starPattern {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (r : ℕ) (k : Fin K) :
    singlyRootedDensity π B hB (starPattern r) 0 k = (blockDegree π B k) ^ r := by
  classical
  rw [singlyRootedDensity_def]
  have herase : (Finset.univ : Finset (Fin (r + 1))).erase 0 =
      Finset.univ.map ⟨Fin.succ, Fin.succ_injective r⟩ := by
    ext x
    cases x using Fin.cases with
    | zero => simp
    | succ j => simp
  let embE : Fin r ↪ Sym2 (Fin (r + 1)) :=
    ⟨fun i ↦ s(0, Fin.succ i), fun i j h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h₂⟩ | ⟨h₁, _⟩
      · exact Fin.succ_injective r h₂
      · exact absurd h₁.symm (Fin.succ_ne_zero j)⟩
  have hEdges : (starPattern r).edgeFinset = Finset.univ.map embE := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, starPattern_adj,
        Finset.mem_map, Finset.mem_univ, true_and, embE]
      constructor
      · rintro ⟨hne, hu | hv⟩
        · subst hu
          cases v using Fin.cases with
          | zero => exact absurd rfl hne
          | succ j => exact ⟨j, rfl⟩
        · subst hv
          cases u using Fin.cases with
          | zero => exact absurd rfl hne
          | succ i => exact ⟨i, Sym2.eq_swap⟩
      · rintro ⟨i, hi⟩
        rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨(Fin.succ_ne_zero i).symm, Or.inl rfl⟩
        · exact ⟨Fin.succ_ne_zero i, Or.inr rfl⟩
  let eStar : {φ : Fin (r + 1) → Fin K // φ 0 = k} ≃ (Fin r → Fin K) :=
    { toFun := fun φ i ↦ φ.1 (Fin.succ i)
      invFun := fun ψ ↦ ⟨Fin.cases k ψ, rfl⟩
      left_inv := fun φ ↦ Subtype.ext (funext fun x ↦ by
        cases x using Fin.cases with
        | zero => exact φ.2.symm
        | succ i => rfl)
      right_inv := fun _ ↦ funext fun _ ↦ rfl }
  rw [Finset.sum_subtype _ (p := fun φ : Fin (r + 1) → Fin K ↦ φ 0 = k) (fun _ ↦ by simp)]
  rw [Fintype.sum_equiv eStar _ (fun ψ : Fin r → Fin K ↦
    ∏ i : Fin r, (π (ψ i) * B (ψ i) k))]
  · rw [← Fintype.prod_sum (fun (_ : Fin r) (j : Fin K) ↦ π j * B j k)]
    simp [blockDegree_apply]
  · intro φ
    rw [herase, hEdges, Finset.prod_map, Finset.prod_map]
    change (∏ i : Fin r, π (φ.1 (Fin.succ i))) *
        (∏ i : Fin r, sym2EdgeWeight B hB φ.1 s(0, Fin.succ i)) =
      ∏ i : Fin r, π (φ.1 (Fin.succ i)) * B (φ.1 (Fin.succ i)) k
    simp_rw [sym2EdgeWeight_mk, φ.2]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hB.apply (φ.1 (Fin.succ i)) k]

/-- For `r = 1`, the singly-rooted edge density equals `blockDegree π B` (Table 1). -/
theorem singlyRootedDensity_starPattern_one {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (k : Fin K) :
    singlyRootedDensity π B hB (starPattern 1) 0 k = blockDegree π B k := by
  simp

/-- The unrooted homomorphism density of the `r`-edge star `starPattern r` equals the `r`-th
moment `∑ k, π_k d_k^r` of the normalized block degrees (Equations (5)-(6)). -/
@[simp]
theorem sbmHomDensity_starPattern {K : ℕ} (π : Fin K → ℝ) (B : Matrix (Fin K) (Fin K) ℝ)
    (hB : B.IsSymm) (r : ℕ) :
    sbmHomDensity π B hB (starPattern r) = ∑ k : Fin K, π k * (blockDegree π B k) ^ r := by
  rw [← unroot_singlyRootedDensity π B hB (starPattern r) 0]
  simp_rw [singlyRootedDensity_starPattern]

end SinglyRooted

end Papers.arxiv_2402_00188
