module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. D. Mednykh, I. A. Mednykh, G. K.
   Sokolova, "One can hear a discrete rectangular torus", arXiv:2411.18120 (v1),
   https://arxiv.org/abs/2411.18120v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CartesianProduct.PrimeFactorization
public import Papers.arxiv_2411_18120.CycleGraph

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# Discrete Rectangular Tori and Canonical Prime Factorizations

Formalization of Sections 2.2 and 2.4 of A. D. Mednykh, I. A. Mednykh, and G. K. Sokolova,
"One can hear a discrete rectangular torus" (`arXiv:2411.18120v1`):

1. **Sabidussi--Vizing theorem (`sabidussi_vizing_theorem`)**:
   - Existence and uniqueness (up to permutation and pairwise isomorphism) of prime factorizations
     for finite connected loopless multigraphs.
2. **Discrete rectangular tori (`discreteTorus`, `IsDiscreteTorus`)**:
   - Definition of `discreteTorus m` as the indexed Cartesian product `C_{m₁} □ ... □ C_{m_p}`
     and the isomorphism-invariant predicate `IsDiscreteTorus`.
   - Existence (`exists_sorted_discreteTorus_iso`), dimension uniqueness
     (`unique_sorted_discreteTorus_dim`), parameter uniqueness
     (`unique_sorted_discreteTorus_params`), and combined canonical representation
     (`existsUnique_sorted_discreteTorus_params`) for sorted factors `1 < m₁ ≤ m₂ ≤ ... ≤ m_p`.

## Main declarations

* `Papers.arxiv_2411_18120.sabidussi_vizing_theorem`,
  `Papers.arxiv_2411_18120.sabidussi_vizing_indexed`.
* `Papers.arxiv_2411_18120.discreteTorus`,
  `Papers.arxiv_2411_18120.IsDiscreteTorus`,
  `Papers.arxiv_2411_18120.discreteTorus_connected`,
  `Papers.arxiv_2411_18120.discreteTorus_loopless`,
  `Papers.arxiv_2411_18120.discreteTorusSuccIso`,
  `Papers.arxiv_2411_18120.discreteTorusPermIso`,
  `Papers.arxiv_2411_18120.exists_sorted_discreteTorus_iso`,
  `Papers.arxiv_2411_18120.unique_sorted_discreteTorus_dim`,
  `Papers.arxiv_2411_18120.unique_sorted_discreteTorus_params`,
  `Papers.arxiv_2411_18120.existsUnique_sorted_discreteTorus_of_dim`,
  `Papers.arxiv_2411_18120.existsUnique_sorted_discreteTorus_params`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped Graph

namespace Papers.arxiv_2411_18120

/-! ### 1. Sabidussi--Vizing Unique Prime Factorization -/

private lemma card_boxProdList_ge_two_pow.{w} :
    ∀ (L : List (Σ (V E : Type w), Graph V E)),
      (∀ P ∈ L, P.2.2.IsPrime) →
      2 ^ L.length ≤ Nat.card V((Graph.boxProdList L).2.2)
  | [], _ => by
    rw [Graph.boxProdList_nil, Graph.vertexSet_noEdge, Nat.card_coe_set_eq, Set.ncard_singleton]
    simp
  | A :: rest, hprime => by
    have hA : 2 ≤ Nat.card V(A.2.2) := (hprime A List.mem_cons_self).1
    have hrest : 2 ^ rest.length ≤ Nat.card V((Graph.boxProdList rest).2.2) :=
      card_boxProdList_ge_two_pow rest fun P hP ↦ hprime P (List.mem_cons_of_mem A hP)
    change 2 ^ (rest.length + 1) ≤ Nat.card V(A.2.2 □ (Graph.boxProdList rest).2.2)
    rw [Nat.pow_succ', Nat.card_congr (Graph.boxProdVertexEquiv A.2.2 _), Nat.card_prod]
    exact Nat.mul_le_mul hA hrest

private lemma boxProdList_prime_factors_props.{w} :
    ∀ (L : List (Σ (V E : Type w), Graph V E)),
      Finite V((Graph.boxProdList L).2.2) →
      Finite E((Graph.boxProdList L).2.2) →
      (Graph.boxProdList L).2.2.Connected →
      (Graph.boxProdList L).2.2.Loopless →
      (∀ P ∈ L, P.2.2.IsPrime) →
      ∀ P ∈ L, Finite V(P.2.2) ∧ Finite E(P.2.2) ∧
        P.2.2.Connected ∧ P.2.2.Loopless ∧ P.2.2.IsPrime
  | [], _, _, _, _, _, P, hP => False.elim (List.not_mem_nil hP)
  | A :: rest, hfinV, hfinE, hconn, hloop, hprime, P, hP => by
    let R := (Graph.boxProdList rest).2.2
    have hconn' : (A.2.2 □ R).Connected := hconn
    have hloop' : (A.2.2 □ R).Loopless := hloop
    have hfinV' : Finite V(A.2.2 □ R) := hfinV
    have hfinE' : Finite E(A.2.2 □ R) := hfinE
    obtain ⟨hA_conn, hR_conn⟩ := (Graph.connected_boxProd_iff A.2.2 R).mp hconn'
    have hA_loop : A.2.2.Loopless :=
      ⟨fun e x hx ↦ let ⟨b, hb⟩ := hR_conn.nonempty
        hloop'.not_isLoopAt (.inl (e, b)) (x, b) ⟨rfl, rfl, hb, hx⟩⟩
    have hR_loop : R.Loopless :=
      ⟨fun e y hy ↦ let ⟨a, ha⟩ := hA_conn.nonempty
        hloop'.not_isLoopAt (.inr (a, e)) (a, y) ⟨rfl, rfl, ha, hy⟩⟩
    have hne : Nonempty V(A.2.2 □ R) :=
      ⟨⟨hconn'.nonempty.some, hconn'.nonempty.choose_spec⟩⟩
    have hpos : 0 < Nat.card V(A.2.2 □ R) := @Nat.card_pos _ hne hfinV'
    obtain ⟨hAV, hAE, hRV, hRE⟩ :=
      @Graph.finite_factors_of_iso_boxProd _ _ _ _ _ _ (A.2.2 □ R) A.2.2 R
        hfinV' hfinE' hpos (Graph.Iso.refl _)
    rcases List.mem_cons.mp hP with rfl | hPrest
    · exact ⟨hAV, hAE, hA_conn, hA_loop, hprime P List.mem_cons_self⟩
    · exact boxProdList_prime_factors_props rest hRV hRE hR_conn hR_loop
        (fun Q hQ ↦ hprime Q (List.mem_cons_of_mem A hQ)) P hPrest

/-- **Sabidussi--Vizing Theorem** (Section 2.2, Theorem 1): Every finite connected loopless
multigraph `G` decomposes as an iterated Cartesian product of prime multigraphs with at most
`log₂ |V(G)|` prime factors (`2 ^ L.length ≤ Nat.card V(G)`), and any two representations of `G`
as iterated Cartesian products of prime multigraphs (in arbitrary universes `u₁` and `u₂`) coincide
up to permutation of factors and pairwise multigraph isomorphism. -/
theorem sabidussi_vizing_theorem.{u, v, u₁, u₂} {α : Type u} {β : Type v} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (hconn : G.Connected) [hloop : G.Loopless] :
    (∃ L : List (Σ (V E : Type), Graph V E),
      (∀ P ∈ L, P.2.2.IsPrime) ∧
      2 ^ L.length ≤ Nat.card V(G) ∧
      Nonempty (G ≃g (Graph.boxProdList L).2.2)) ∧
    (∀ (L₁ : List (Σ (V E : Type u₁), Graph V E))
       (L₂ : List (Σ (V E : Type u₂), Graph V E)),
      (∀ P ∈ L₁, P.2.2.IsPrime) →
      (∀ P ∈ L₂, P.2.2.IsPrime) →
      Nonempty (G ≃g (Graph.boxProdList L₁).2.2) →
      Nonempty (G ≃g (Graph.boxProdList L₂).2.2) →
      ∃ L₁' : List (Σ (V E : Type u₁), Graph V E),
        L₁.Perm L₁' ∧
        List.Forall₂
          (fun (P : Σ (V E : Type u₁), Graph V E) (Q : Σ (V E : Type u₂), Graph V E) ↦
            Nonempty (P.2.2 ≃g Q.2.2))
          L₁' L₂) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨L, hL, ⟨Φ⟩⟩ := Graph.exists_prime_factorization G hconn hloop
    refine ⟨L, fun P hP ↦ (hL P hP).2.2.2.2, ?_, ⟨Φ⟩⟩
    rw [Φ.card_vertexSet_eq]
    exact card_boxProdList_ge_two_pow L fun P hP ↦ (hL P hP).2.2.2.2
  · rintro L₁ L₂ hP₁ hP₂ ⟨Φ₁⟩ ⟨Φ₂⟩
    have transferProps₁ : ∀ (L : List (Σ (V E : Type u₁), Graph V E)),
        (∀ P ∈ L, P.2.2.IsPrime) → (G ≃g (Graph.boxProdList L).2.2) →
        ∀ P ∈ L, Finite V(P.2.2) ∧ Finite E(P.2.2) ∧
          P.2.2.Connected ∧ P.2.2.Loopless ∧ P.2.2.IsPrime := by
      intro L hPL Φ
      have hFV : Finite V((Graph.boxProdList L).2.2) := Φ.vertexEquiv.finite_iff.mp inferInstance
      have hFE : Finite E((Graph.boxProdList L).2.2) := Φ.edgeEquiv.finite_iff.mp inferInstance
      have hC : (Graph.boxProdList L).2.2.Connected := by
        rw [Graph.connected_iff_toSimpleGraph_connected,
          ← (Graph.isoToSimpleGraphIso Φ).connected_iff,
          ← Graph.connected_iff_toSimpleGraph_connected]
        exact hconn
      have hLp : (Graph.boxProdList L).2.2.Loopless := (Graph.isoLooplessIff Φ).mp hloop
      exact boxProdList_prime_factors_props L hFV hFE hC hLp hPL
    have transferProps₂ : ∀ (L : List (Σ (V E : Type u₂), Graph V E)),
        (∀ P ∈ L, P.2.2.IsPrime) → (G ≃g (Graph.boxProdList L).2.2) →
        ∀ P ∈ L, Finite V(P.2.2) ∧ Finite E(P.2.2) ∧
          P.2.2.Connected ∧ P.2.2.Loopless ∧ P.2.2.IsPrime := by
      intro L hPL Φ
      have hFV : Finite V((Graph.boxProdList L).2.2) := Φ.vertexEquiv.finite_iff.mp inferInstance
      have hFE : Finite E((Graph.boxProdList L).2.2) := Φ.edgeEquiv.finite_iff.mp inferInstance
      have hC : (Graph.boxProdList L).2.2.Connected := by
        rw [Graph.connected_iff_toSimpleGraph_connected,
          ← (Graph.isoToSimpleGraphIso Φ).connected_iff,
          ← Graph.connected_iff_toSimpleGraph_connected]
        exact hconn
      have hLp : (Graph.boxProdList L).2.2.Loopless := (Graph.isoLooplessIff Φ).mp hloop
      exact boxProdList_prime_factors_props L hFV hFE hC hLp hPL
    exact Graph.sabidussi_vizing.{u₁, u₂} L₁ L₂
      (transferProps₁ L₁ hP₁ Φ₁) (transferProps₂ L₂ hP₂ Φ₂) ⟨Φ₁.symm.trans Φ₂⟩

/-- **Sabidussi--Vizing Theorem for Indexed Box Products** (Section 2.2): If two finite indexed
families of finite prime multigraphs (in arbitrary universes) have isomorphic connected loopless
Cartesian box products, then their index sets are in bijection via pairwise multigraph
isomorphisms. -/
theorem sabidussi_vizing_indexed.{u₁, v₁, u₂, v₂}
    {r s : ℕ} {α₁ : Fin r → Type u₁} {β₁ : Fin r → Type v₁}
    {α₂ : Fin s → Type u₂} {β₂ : Fin s → Type v₂}
    (P₁ : ∀ i, Graph (α₁ i) (β₁ i)) (P₂ : ∀ j, Graph (α₂ j) (β₂ j))
    [∀ i, Finite V(P₁ i)] [∀ i, Finite E(P₁ i)]
    [∀ j, Finite V(P₂ j)] [∀ j, Finite E(P₂ j)]
    (hconn : (Graph.piBoxProd P₁).Connected) [hloop : (Graph.piBoxProd P₁).Loopless]
    (hP₁ : ∀ i, (P₁ i).IsPrime) (hP₂ : ∀ j, (P₂ j).IsPrime)
    (hiso : Nonempty (Graph.piBoxProd P₁ ≃g Graph.piBoxProd P₂)) :
    ∃ σ : Fin r ≃ Fin s, ∀ i : Fin r, Nonempty (P₁ i ≃g P₂ (σ i)) := by
  obtain ⟨Φ⟩ := hiso
  have hc₁ : ∀ i, (P₁ i).Connected := (Graph.connected_piBoxProd_iff P₁).mp hconn
  have hconn₂ : (Graph.piBoxProd P₂).Connected := by
    rw [Graph.connected_iff_toSimpleGraph_connected,
      ← (Graph.isoToSimpleGraphIso Φ).connected_iff,
      ← Graph.connected_iff_toSimpleGraph_connected]
    exact hconn
  have hc₂ : ∀ j, (P₂ j).Connected := (Graph.connected_piBoxProd_iff P₂).mp hconn₂
  have hloop₂ : (Graph.piBoxProd P₂).Loopless := (Graph.isoLooplessIff Φ).mp hloop
  have hl₁ : ∀ i, (P₁ i).Loopless := fun i ↦ by
    classical
    refine ⟨fun e x hx ↦ ?_⟩
    let rest : ∀ k : {k : Fin r // k ≠ i}, α₁ k.1 := fun k ↦ (hc₁ k.1).nonempty.some
    let vec : ∀ k : Fin r, α₁ k := fun k ↦ if hk : k = i then hk ▸ x else rest ⟨k, hk⟩
    refine hloop.not_isLoopAt ⟨i, e, rest⟩ vec ⟨?_, fun k hk ↦ ?_⟩
    · simpa [vec] using hx
    · exact ⟨by simp [vec, hk], by simp [vec, hk], (hc₁ k).nonempty.some_mem⟩
  have hl₂ : ∀ j, (P₂ j).Loopless := fun j ↦ by
    classical
    refine ⟨fun e y hy ↦ ?_⟩
    let rest : ∀ k : {k : Fin s // k ≠ j}, α₂ k.1 := fun k ↦ (hc₂ k.1).nonempty.some
    let vec : ∀ k : Fin s, α₂ k := fun k ↦ if hk : k = j then hk ▸ y else rest ⟨k, hk⟩
    refine hloop₂.not_isLoopAt ⟨j, e, rest⟩ vec ⟨?_, fun k hk ↦ ?_⟩
    · simpa [vec] using hy
    · exact ⟨by simp [vec, hk], by simp [vec, hk], (hc₂ k).nonempty.some_mem⟩
  exact Graph.sabidussi_vizing_piBoxProd P₁ P₂
    (fun i ↦ ⟨hc₁ i, hl₁ i, hP₁ i⟩) (fun j ↦ ⟨hc₂ j, hl₂ j, hP₂ j⟩) ⟨Φ⟩

/-! ### 2. Discrete Rectangular Tori and Canonical Representation -/

/-- The `p`-dimensional discrete rectangular torus `T_{m₁,...,m_p} = C_{m₁} □ ... □ C_{m_p}`
defined as the indexed Cartesian box product of cyclic multigraphs `cycleMultigraph (m i)`. -/
def discreteTorus {p : ℕ} (m : Fin p → ℕ) :
    Graph (∀ i : Fin p, Fin (m i))
      (Σ i : Fin p, Fin (m i) × (∀ j : {j : Fin p // j ≠ i}, Fin (m j))) :=
  Graph.piBoxProd (fun i : Fin p ↦ cycleMultigraph (m i))

/-- Definitional unfolding of `discreteTorus`. -/
theorem discreteTorus_def {p : ℕ} (m : Fin p → ℕ) :
    discreteTorus m = Graph.piBoxProd (fun i : Fin p ↦ cycleMultigraph (m i)) := rfl

/-- Predicate characterizing multigraphs isomorphic to a discrete rectangular torus
`C_{m₁} □ ... □ C_{m_p}` of positive dimension `p ≥ 1` with nontrivial cyclic factors `m_i ≥ 2`. -/
def IsDiscreteTorus {α β : Type*} (G : Graph α β) : Prop :=
  ∃ (p : ℕ) (m : Fin p → ℕ), 1 ≤ p ∧ (∀ i, 2 ≤ m i) ∧ Nonempty (G ≃g discreteTorus m)

/-- Definitional unfolding of `IsDiscreteTorus`. -/
theorem isDiscreteTorus_def {α β : Type*} (G : Graph α β) :
    IsDiscreteTorus G ↔
      ∃ (p : ℕ) (m : Fin p → ℕ),
        1 ≤ p ∧ (∀ i, 2 ≤ m i) ∧ Nonempty (G ≃g discreteTorus m) := Iff.rfl

/-- Isomorphism invariance of `IsDiscreteTorus`. -/
theorem isDiscreteTorus_of_iso {α₁ β₁ α₂ β₂ : Type*} {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    (hG₁ : IsDiscreteTorus G₁) (Φ : G₁ ≃g G₂) : IsDiscreteTorus G₂ := by
  rcases hG₁ with ⟨p, m, hp, hm, ⟨Ψ⟩⟩
  exact ⟨p, m, hp, hm, ⟨Φ.symm.trans Ψ⟩⟩

/-- Every discrete rectangular torus `discreteTorus m` with `1 ≤ p` and `∀ i, 2 ≤ m i` satisfies
`IsDiscreteTorus`. -/
theorem isDiscreteTorus_discreteTorus {p : ℕ} (m : Fin p → ℕ) (hp : 1 ≤ p) (hm : ∀ i, 2 ≤ m i) :
    IsDiscreteTorus (discreteTorus m) :=
  ⟨p, m, hp, hm, ⟨Graph.Iso.refl _⟩⟩

/-- Canonical `Fintype` instance on `V(discreteTorus m)`. -/
noncomputable instance instFintypeVertexSetDiscreteTorus {p : ℕ} (m : Fin p → ℕ) :
    Fintype V(discreteTorus m) :=
  Fintype.ofEquiv (∀ i : Fin p, Fin (m i))
    { toFun := fun x ↦ ⟨x, fun _ ↦ by simp⟩
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Canonical `Fintype` instance on `E(discreteTorus m)`. -/
noncomputable instance instFintypeEdgeSetDiscreteTorus {p : ℕ} (m : Fin p → ℕ) :
    Fintype E(discreteTorus m) :=
  Fintype.ofEquiv
    (Σ i : Fin p, Fin (m i) × (∀ j : {j : Fin p // j ≠ i}, Fin (m j)))
    { toFun := fun e ↦ ⟨e, by simp, fun _ ↦ by simp⟩
      invFun := fun e ↦ e.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Vertex equivalence `V(discreteTorus m) ≃ ∀ i : Fin p, Fin (m i)`. -/
def discreteTorusVertexEquiv {p : ℕ} (m : Fin p → ℕ) :
    V(discreteTorus m) ≃ ∀ i : Fin p, Fin (m i) where
  toFun x := x.1
  invFun x := ⟨x, fun _ ↦ by simp⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun _ ↦ rfl

@[simp] theorem discreteTorusVertexEquiv_apply {p : ℕ} (m : Fin p → ℕ)
    (x : V(discreteTorus m)) : discreteTorusVertexEquiv m x = x.1 := rfl

@[simp] theorem discreteTorusVertexEquiv_symm_apply {p : ℕ} (m : Fin p → ℕ)
    (x : ∀ i : Fin p, Fin (m i)) :
    (discreteTorusVertexEquiv m).symm x = ⟨x, fun _ ↦ by simp⟩ := rfl

/-- The number of vertices of `discreteTorus m` is `∏ i : Fin p, m i`. -/
theorem card_vertexSet_discreteTorus {p : ℕ} (m : Fin p → ℕ) :
    Nat.card V(discreteTorus m) = ∏ i : Fin p, m i := by
  rw [Nat.card_congr (discreteTorusVertexEquiv m), Nat.card_pi]
  simp

/-- The finite cardinality of `V(discreteTorus m)` is `∏ i : Fin p, m i`. -/
theorem fintype_card_vertexSet_discreteTorus {p : ℕ} (m : Fin p → ℕ) :
    Fintype.card V(discreteTorus m) = ∏ i : Fin p, m i := by
  rw [← Nat.card_eq_fintype_card, card_vertexSet_discreteTorus]

/-- Every discrete rectangular torus `discreteTorus m` with `∀ i, 2 ≤ m i` is connected. -/
theorem discreteTorus_connected {p : ℕ} {m : Fin p → ℕ} (hm : ∀ i, 2 ≤ m i) :
    (discreteTorus m).Connected := by
  rw [discreteTorus_def, Graph.connected_piBoxProd_iff]
  exact fun i ↦ connected_cycleMultigraph (hm i)

/-- Every discrete rectangular torus `discreteTorus m` with `∀ i, 2 ≤ m i` is loopless. -/
theorem discreteTorus_loopless {p : ℕ} {m : Fin p → ℕ} (hm : ∀ i, 2 ≤ m i) :
    (discreteTorus m).Loopless := by
  have _ : ∀ i, (cycleMultigraph (m i)).Loopless := fun i ↦ loopless_cycleMultigraph (hm i)
  rw [discreteTorus_def]
  infer_instance

/-- Splitting off the last factor `C_{m_p}` of a `(p + 1)`-dimensional discrete torus:
`discreteTorus m ≃g discreteTorus (Fin.init m) □ cycleMultigraph (m (Fin.last p))`. -/
def discreteTorusSuccIso {p : ℕ} (m : Fin (p + 1) → ℕ) :
    discreteTorus m ≃g discreteTorus (Fin.init m) □ cycleMultigraph (m (Fin.last p)) :=
  Graph.piBoxProdFinSuccIso (fun i : Fin (p + 1) ↦ cycleMultigraph (m i))

/-- Permuting the factor indices `σ : Equiv.Perm (Fin p)` yields an isomorphic discrete torus:
`discreteTorus m ≃g discreteTorus (m ∘ σ)`. -/
def discreteTorusPermIso {p : ℕ} (m : Fin p → ℕ) (σ : Equiv.Perm (Fin p)) :
    discreteTorus m ≃g discreteTorus (m ∘ σ) :=
  (Graph.piBoxProdEquivCongr σ (fun i : Fin p ↦ cycleMultigraph (m i))).symm

/-- **Unlabelled Lemma (Existence of Sorted Representation, Section 2.4)**: Every discrete
rectangular torus `G` admits a representation `G ≃g discreteTorus m` of positive dimension `p ≥ 1`
with `1 < m₀ ≤ m₁ ≤ ... ≤ m_{p-1}`. -/
theorem exists_sorted_discreteTorus_iso {α β : Type*} {G : Graph α β}
    (hG : IsDiscreteTorus G) :
    ∃ (p : ℕ) (m : Fin p → ℕ),
      1 ≤ p ∧ (∀ i, 2 ≤ m i) ∧ Monotone m ∧ Nonempty (G ≃g discreteTorus m) := by
  rcases hG with ⟨p, m₀, hp, hm₀, ⟨Φ⟩⟩
  let σ := Tuple.sort m₀
  refine ⟨p, m₀ ∘ σ, hp, fun i ↦ hm₀ (σ i), Tuple.monotone_sort m₀,
    ⟨Φ.trans (discreteTorusPermIso m₀ σ)⟩⟩

private def torusRawFactors (m : List ℕ) : List (Σ (V E : Type), Graph V E) :=
  m.map fun k ↦ ⟨Fin k, Fin k, cycleMultigraph k⟩

private def expandFourFactor (k : ℕ) : List (Σ (V E : Type), Graph V E) :=
  if k = 4 then
    [⟨Fin 2, Sym2 (Fin 2), Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))⟩,
     ⟨Fin 2, Sym2 (Fin 2), Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))⟩]
  else
    [⟨Fin k, Fin k, cycleMultigraph k⟩]

private def expandFourList (m : List ℕ) : List (Σ (V E : Type), Graph V E) :=
  m.flatMap expandFourFactor

private lemma discreteTorus_iso_boxProdList :
    ∀ (p : ℕ) (m : Fin p → ℕ),
      Nonempty (discreteTorus m ≃g (Graph.boxProdList (torusRawFactors (List.ofFn m))).2.2)
  | 0, m => by
    rw [List.ofFn_zero]
    exact ⟨(Graph.piBoxProdFinZeroIso (fun i : Fin 0 ↦ cycleMultigraph (m i))).trans
      Graph.boxProdListNilIso.symm⟩
  | p + 1, m => by
    rw [List.ofFn_succ', List.concat_eq_append]
    obtain ⟨Φinit⟩ := discreteTorus_iso_boxProdList p (Fin.init m)
    have happ : torusRawFactors ((List.ofFn fun i : Fin p ↦ m i.castSucc) ++ [m (Fin.last p)]) =
        torusRawFactors (List.ofFn (Fin.init m)) ++ [⟨Fin (m (Fin.last p)), Fin (m (Fin.last p)),
          cycleMultigraph (m (Fin.last p))⟩] := by
      simp [torusRawFactors, Fin.init_def]
    rw [happ]
    have hsplit : (Graph.boxProdList (torusRawFactors (List.ofFn (Fin.init m)) ++
        [⟨Fin (m (Fin.last p)), Fin (m (Fin.last p)),
          cycleMultigraph (m (Fin.last p))⟩])).2.2 ≃g
        (Graph.boxProdList (torusRawFactors (List.ofFn (Fin.init m)))).2.2 □
          cycleMultigraph (m (Fin.last p)) := by
      refine (Graph.boxProdListAppend _ _).trans ?_
      exact Graph.Iso.boxProd (Graph.Iso.refl _) (Graph.boxProdListSingleton _)
    exact ⟨(discreteTorusSuccIso m).trans
      ((Graph.Iso.boxProd Φinit (Graph.Iso.refl _)).trans hsplit.symm)⟩

private lemma boxProdList_torusRawFactors_iso_expandFourList :
    ∀ (m : List ℕ),
      Nonempty ((Graph.boxProdList (torusRawFactors m)).2.2 ≃g
        (Graph.boxProdList (expandFourList m)).2.2)
  | [] => ⟨Graph.Iso.refl _⟩
  | k :: ks => by
    obtain ⟨Φks⟩ := boxProdList_torusRawFactors_iso_expandFourList ks
    change Nonempty (cycleMultigraph k □ (Graph.boxProdList (torusRawFactors ks)).2.2 ≃g
      (Graph.boxProdList (expandFourFactor k ++ expandFourList ks)).2.2)
    have happ := Graph.boxProdListAppend (expandFourFactor k) (expandFourList ks)
    by_cases hk4 : k = 4
    · subst hk4
      have hk2 : (Graph.boxProdList (expandFourFactor 4)).2.2 ≃g
          Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) □
            Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) := by
        simp only [expandFourFactor]
        exact Graph.Iso.boxProd (Graph.Iso.refl _) (Graph.boxProdListSingleton _)
      exact ⟨(Graph.Iso.boxProd (cycleMultigraphFourIso.trans hk2.symm) Φks).trans happ.symm⟩
    · have hck : (Graph.boxProdList (expandFourFactor k)).2.2 ≃g cycleMultigraph k := by
        rw [expandFourFactor, ite_eq_right_iff.mpr (fun h ↦ False.elim (hk4 h))]
        exact Graph.boxProdListSingleton ⟨Fin k, Fin k, cycleMultigraph k⟩
      exact ⟨(Graph.Iso.boxProd hck.symm Φks).trans happ.symm⟩

private lemma connected_k2 :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).Connected := by
  rw [Graph.connected_iff_toSimpleGraph_connected]
  have : Nonempty V(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))) :=
    ⟨⟨0, Set.mem_univ _⟩⟩
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  rcases x with ⟨x, _⟩; rcases y with ⟨y, _⟩
  have h01 : (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).IsLink s(0, 1) 0 1 := by simp
  have h10 : (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).IsLink s(1, 0) 1 0 := by simp
  have hxy : (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).Reachable x y := by
    fin_cases x <;> fin_cases y
    · exact Graph.Reachable.refl (G := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)))
        (Set.mem_univ 0)
    · exact h01.reachable
    · exact h10.reachable
    · exact Graph.Reachable.refl (G := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)))
        (Set.mem_univ 1)
  exact hxy.toSimpleGraph_reachable

private lemma expandFourList_prime_props (m : List ℕ) (hm : ∀ k ∈ m, 2 ≤ k) :
    ∀ P ∈ expandFourList m, Finite V(P.2.2) ∧ Finite E(P.2.2) ∧
      P.2.2.Connected ∧ P.2.2.Loopless ∧ P.2.2.IsPrime := by
  intro P hP
  simp only [expandFourList, List.mem_flatMap] at hP
  obtain ⟨k, hk, hPk⟩ := hP
  have hk2 : 2 ≤ k := hm k hk
  by_cases hk4 : k = 4
  · simp only [expandFourFactor, hk4, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hPk
    rcases hPk with rfl | rfl <;>
      exact ⟨inferInstance, inferInstance, connected_k2,
        inferInstance, Graph.isPrime_ofSimpleGraph_top_fin_two⟩
  · simp only [expandFourFactor, hk4, ↓reduceIte, List.mem_singleton] at hPk
    subst hPk
    exact ⟨inferInstance, inferInstance, connected_cycleMultigraph hk2,
      loopless_cycleMultigraph hk2, isPrime_cycleMultigraph hk2 hk4⟩

private lemma not_iso_k2_cycleMultigraph (k : ℕ) (hk : 2 ≤ k) :
    ¬ Nonempty (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) ≃g cycleMultigraph k) := by
  rintro ⟨Φ⟩
  by_cases hk2 : k = 2
  · subst hk2
    have hE := Φ.card_edgeSet_eq
    have hEK2 : Nat.card E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))) = 1 := by
      have hset : E(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))) = {s((0 : Fin 2), 1)} := by
        ext ⟨a, b⟩
        simp only [Graph.edgeSet_ofSimpleGraph, SimpleGraph.edgeSet_top,
          Set.mem_singleton_iff]
        fin_cases a <;> fin_cases b <;> simp [Sym2.eq_swap]
      rw [Nat.card_coe_set_eq, hset, Set.ncard_singleton]
    rw [hEK2, card_edgeSet_cycleMultigraph] at hE
    omega
  · have hV := Φ.card_vertexSet_eq
    have hVK2 : Nat.card V(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))) = 2 := by
      rw [Graph.vertexSet_ofSimpleGraph, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
    rw [hVK2, card_vertexSet_cycleMultigraph] at hV
    omega

private lemma iso_cycleMultigraph_iff (k₁ k₂ : ℕ) :
    Nonempty (cycleMultigraph k₁ ≃g cycleMultigraph k₂) ↔ k₁ = k₂ := by
  refine ⟨fun ⟨Φ⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨Graph.Iso.refl _⟩⟩
  have hV := Φ.card_vertexSet_eq
  simpa using hV

private lemma countP_iso_of_perm_forall₂ {L₁ L₂ : List (Σ (V E : Type), Graph V E)}
    (hperm : ∃ L₁', L₁.Perm L₁' ∧
      List.Forall₂
        (fun P Q : Σ (V E : Type), Graph V E ↦ Nonempty (P.2.2 ≃g Q.2.2)) L₁' L₂)
    (p : (Σ (V E : Type), Graph V E) → Bool)
    (hcompat : ∀ {A B : Σ (V E : Type), Graph V E}, Nonempty (A.2.2 ≃g B.2.2) → p A = p B) :
    L₁.countP p = L₂.countP p := by
  obtain ⟨L₁', hp, hf⟩ := hperm
  have hc2 : ∀ {A B : List (Σ (V E : Type), Graph V E)},
      List.Forall₂
        (fun P Q : Σ (V E : Type), Graph V E ↦ Nonempty (P.2.2 ≃g Q.2.2)) A B →
      A.countP p = B.countP p := by
    intro A B hab
    induction hab with
    | nil => rfl
    | @cons x y xs ys hxy _ ih =>
      simp only [List.countP_cons, ih, hcompat hxy]
  exact (hp.countP_eq p).trans (hc2 hf)

private noncomputable def factorIsoBool {V₀ E₀ : Type} (G₀ : Graph V₀ E₀)
    (P : Σ (V E : Type), Graph V E) : Bool :=
  @decide (Nonempty (P.2.2 ≃g G₀)) (Classical.propDecidable _)

private lemma factorIsoBool_eq_true {V₀ E₀ : Type} (G₀ : Graph V₀ E₀)
    (P : Σ (V E : Type), Graph V E) :
    factorIsoBool G₀ P = true ↔ Nonempty (P.2.2 ≃g G₀) := by
  dsimp [factorIsoBool]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

private lemma countP_expandFour_k2 :
    ∀ (m : List ℕ), (∀ k ∈ m, 2 ≤ k) →
      (expandFourList m).countP
        (factorIsoBool (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)))) = 2 * m.count 4
  | [], _ => rfl
  | k :: ks, hm => by
    have hk2 : 2 ≤ k := hm k List.mem_cons_self
    have ih := countP_expandFour_k2 ks fun x hx ↦ hm x (List.mem_cons_of_mem k hx)
    simp only [expandFourList, List.flatMap_cons, List.countP_append]
    by_cases hk4 : k = 4
    · subst hk4
      have htrue : factorIsoBool (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)))
          ⟨Fin 2, Sym2 (Fin 2), Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))⟩ = true :=
        (factorIsoBool_eq_true _ _).mpr ⟨Graph.Iso.refl _⟩
      simp only [expandFourFactor, ↓reduceIte, List.countP_cons, List.countP_nil,
        htrue, zero_add]
      rw [← expandFourList, ih, List.count_cons_self]
      omega
    · have hfalse : factorIsoBool (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)))
          ⟨Fin k, Fin k, cycleMultigraph k⟩ = false :=
        Bool.eq_false_iff.mpr fun h ↦
          not_iso_k2_cycleMultigraph k hk2 ⟨((factorIsoBool_eq_true _ _).mp h).some.symm⟩
      simp only [expandFourFactor, hk4, ↓reduceIte, List.countP_cons, List.countP_nil,
        hfalse, Bool.false_eq_true, zero_add]
      rw [← expandFourList, ih, List.count_cons]
      simp [hk4]

private lemma countP_expandFour_cycle {q : ℕ} (hq2 : 2 ≤ q) (hq4 : q ≠ 4) :
    ∀ (m : List ℕ), (∀ k ∈ m, 2 ≤ k) →
      (expandFourList m).countP (factorIsoBool (cycleMultigraph q)) = m.count q
  | [], _ => rfl
  | k :: ks, hm => by
    have hk2 : 2 ≤ k := hm k List.mem_cons_self
    have ih := countP_expandFour_cycle hq2 hq4 ks fun x hx ↦ hm x (List.mem_cons_of_mem k hx)
    simp only [expandFourList, List.flatMap_cons, List.countP_append]
    by_cases hk4 : k = 4
    · subst hk4
      have hfalse : factorIsoBool (cycleMultigraph q)
          ⟨Fin 2, Sym2 (Fin 2), Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))⟩ = false :=
        Bool.eq_false_iff.mpr fun h ↦
          not_iso_k2_cycleMultigraph q hq2 ((factorIsoBool_eq_true (cycleMultigraph q) _).mp h)
      simp only [expandFourFactor, ↓reduceIte, List.countP_cons, List.countP_nil,
        hfalse, Bool.false_eq_true, zero_add]
      rw [← expandFourList, ih, List.count_cons]
      simp [hq4.symm]
    · by_cases hkq : k = q
      · subst hkq
        have htrue : factorIsoBool (cycleMultigraph k) ⟨Fin k, Fin k, cycleMultigraph k⟩ = true :=
          (factorIsoBool_eq_true (cycleMultigraph k) _).mpr ⟨Graph.Iso.refl _⟩
        simp only [expandFourFactor, hk4, ↓reduceIte, List.countP_cons, List.countP_nil,
          htrue, zero_add]
        rw [← expandFourList, ih, List.count_cons_self]
        omega
      · have hfalse : factorIsoBool (cycleMultigraph q) ⟨Fin k, Fin k, cycleMultigraph k⟩ = false :=
          Bool.eq_false_iff.mpr fun h ↦
            hkq ((iso_cycleMultigraph_iff k q).mp
              ((factorIsoBool_eq_true (cycleMultigraph q) _).mp h))
        simp only [expandFourFactor, hk4, ↓reduceIte, List.countP_cons, List.countP_nil,
          hfalse, Bool.false_eq_true, zero_add]
        rw [← expandFourList, ih, List.count_cons]
        simp [hkq]

private lemma perm_of_discreteTorus_iso {p₁ p₂ : ℕ} {m₁ : Fin p₁ → ℕ} {m₂ : Fin p₂ → ℕ}
    (hm₁ : ∀ i, 2 ≤ m₁ i) (hm₂ : ∀ j, 2 ≤ m₂ j)
    (hiso : Nonempty (discreteTorus m₁ ≃g discreteTorus m₂)) :
    (List.ofFn m₁).Perm (List.ofFn m₂) := by
  obtain ⟨Φ⟩ := hiso
  obtain ⟨Φ₁⟩ := discreteTorus_iso_boxProdList p₁ m₁
  obtain ⟨Φ₂⟩ := discreteTorus_iso_boxProdList p₂ m₂
  obtain ⟨Ψ₁⟩ := boxProdList_torusRawFactors_iso_expandFourList (List.ofFn m₁)
  obtain ⟨Ψ₂⟩ := boxProdList_torusRawFactors_iso_expandFourList (List.ofFn m₂)
  have hL₁ : ∀ k ∈ List.ofFn m₁, 2 ≤ k := by
    intro k hk; rw [List.mem_ofFn] at hk; obtain ⟨i, rfl⟩ := hk; exact hm₁ i
  have hL₂ : ∀ k ∈ List.ofFn m₂, 2 ≤ k := by
    intro k hk; rw [List.mem_ofFn] at hk; obtain ⟨j, rfl⟩ := hk; exact hm₂ j
  have hiso_exp : Nonempty ((Graph.boxProdList (expandFourList (List.ofFn m₁))).2.2 ≃g
      (Graph.boxProdList (expandFourList (List.ofFn m₂))).2.2) :=
    ⟨Ψ₁.symm.trans (Φ₁.symm.trans (Φ.trans (Φ₂.trans Ψ₂)))⟩
  have hsv := Graph.sabidussi_vizing (expandFourList (List.ofFn m₁))
    (expandFourList (List.ofFn m₂))
    (expandFourList_prime_props (List.ofFn m₁) hL₁)
    (expandFourList_prime_props (List.ofFn m₂) hL₂)
    hiso_exp
  rw [List.perm_iff_count]
  intro q
  by_cases hq2 : 2 ≤ q
  · by_cases hq4 : q = 4
    · subst hq4
      let K₂ := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
      have hcnt := countP_iso_of_perm_forall₂ hsv (factorIsoBool K₂)
        (fun ⟨Ω⟩ ↦ Bool.eq_iff_iff.mpr (by
          simp only [factorIsoBool_eq_true]
          exact ⟨fun ⟨h⟩ ↦ ⟨Ω.symm.trans h⟩, fun ⟨h⟩ ↦ ⟨Ω.trans h⟩⟩))
      rw [countP_expandFour_k2 (List.ofFn m₁) hL₁,
        countP_expandFour_k2 (List.ofFn m₂) hL₂] at hcnt
      omega
    · have hcnt := countP_iso_of_perm_forall₂ hsv (factorIsoBool (cycleMultigraph q))
        (fun ⟨Ω⟩ ↦ Bool.eq_iff_iff.mpr (by
          simp only [factorIsoBool_eq_true]
          exact ⟨fun ⟨h⟩ ↦ ⟨Ω.symm.trans h⟩, fun ⟨h⟩ ↦ ⟨Ω.trans h⟩⟩))
      rw [countP_expandFour_cycle hq2 hq4 (List.ofFn m₁) hL₁,
        countP_expandFour_cycle hq2 hq4 (List.ofFn m₂) hL₂] at hcnt
      exact hcnt
  · have hn1 : q ∉ List.ofFn m₁ := fun h ↦ hq2 (hL₁ q h)
    have hn2 : q ∉ List.ofFn m₂ := fun h ↦ hq2 (hL₂ q h)
    rw [List.count_eq_zero.mpr hn1, List.count_eq_zero.mpr hn2]

/-- **Unlabelled Lemma (Uniqueness of Dimension, Section 2.4)**: If two discrete rectangular tori
`discreteTorus m₁` (`1 < m₁₀, ..., m₁_{p₁-1}`) and `discreteTorus m₂` (`1 < m₂₀, ..., m₂_{p₂-1}`)
are isomorphic, then `p₁ = p₂`. -/
theorem unique_sorted_discreteTorus_dim {p₁ p₂ : ℕ} {m₁ : Fin p₁ → ℕ} {m₂ : Fin p₂ → ℕ}
    (hm₁ : ∀ i, 2 ≤ m₁ i) (hm₂ : ∀ j, 2 ≤ m₂ j)
    (hiso : Nonempty (discreteTorus m₁ ≃g discreteTorus m₂)) :
    p₁ = p₂ := by
  have hperm := perm_of_discreteTorus_iso hm₁ hm₂ hiso
  simpa using hperm.length_eq

/-- **Unlabelled Lemma (Uniqueness of Canonical Factors, Section 2.4)**: If two sorted discrete
rectangular tori `discreteTorus m₁` and `discreteTorus m₂` of dimension `p` with
`1 < m₁₀ ≤ ... ≤ m₁_{p-1}` and `1 < m₂₀ ≤ ... ≤ m₂_{p-1}` are isomorphic, then `m₁ = m₂`. -/
theorem unique_sorted_discreteTorus_params {p : ℕ} {m₁ m₂ : Fin p → ℕ}
    (hm₁ : ∀ i, 2 ≤ m₁ i) (hsort₁ : Monotone m₁)
    (hm₂ : ∀ i, 2 ≤ m₂ i) (hsort₂ : Monotone m₂)
    (hiso : Nonempty (discreteTorus m₁ ≃g discreteTorus m₂)) :
    m₁ = m₂ := by
  have hperm := perm_of_discreteTorus_iso hm₁ hm₂ hiso
  have hs1 : (List.ofFn m₁).Pairwise (· ≤ ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
      simp only [List.getElem_ofFn]; exact hsort₁ (Fin.mk_le_mk.mpr hij.le)
  have hs2 : (List.ofFn m₂).Pairwise (· ≤ ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
      simp only [List.getElem_ofFn]; exact hsort₂ (Fin.mk_le_mk.mpr hij.le)
  have heq : List.ofFn m₁ = List.ofFn m₂ :=
    hperm.eq_of_pairwise (fun a b _ _ hab hba ↦ le_antisymm hab hba) hs1 hs2
  exact List.ofFn_injective heq

/-- **Unlabelled Lemma (Canonical Representation of Given Dimension, Section 2.4)**: Any discrete
rectangular torus `discreteTorus m₀` (`∀ i, 2 ≤ m₀ i`) of dimension `p` admits a unique sorted
tuple `1 < m₀' ≤ m₁' ≤ ... ≤ m_{p-1}'` of dimension `p` such that
`discreteTorus m₀ ≃g discreteTorus m`. -/
theorem existsUnique_sorted_discreteTorus_of_dim {p : ℕ} {m₀ : Fin p → ℕ}
    (hm₀ : ∀ i, 2 ≤ m₀ i) :
    ∃! m : Fin p → ℕ,
      (∀ i, 2 ≤ m i) ∧ Monotone m ∧ Nonempty (discreteTorus m₀ ≃g discreteTorus m) := by
  let σ := Tuple.sort m₀
  refine ⟨m₀ ∘ σ, ⟨fun i ↦ hm₀ (σ i), Tuple.monotone_sort m₀,
    ⟨discreteTorusPermIso m₀ σ⟩⟩, ?_⟩
  rintro m' ⟨hm', hsort', ⟨Φ'⟩⟩
  exact (unique_sorted_discreteTorus_params
    (fun i ↦ hm₀ (σ i)) (Tuple.monotone_sort m₀) hm' hsort'
    ⟨(discreteTorusPermIso m₀ σ).symm.trans Φ'⟩).symm

/-- **Unlabelled Lemma (Canonical Representation, Section 2.4)**: Any discrete rectangular torus
`G` admits a unique pair `⟨p, m⟩ : Σ p : ℕ, Fin p → ℕ` (uniquely determining both the dimension `p`
and the sorted factor tuple `1 < m₀ ≤ m₁ ≤ ... ≤ m_{p-1}`) such that `G ≃g discreteTorus m`. -/
theorem existsUnique_sorted_discreteTorus_params {α β : Type*} {G : Graph α β}
    (hG : IsDiscreteTorus G) :
    ∃! pm : Σ p : ℕ, Fin p → ℕ,
      (∀ i, 2 ≤ pm.2 i) ∧ Monotone pm.2 ∧ Nonempty (G ≃g discreteTorus pm.2) := by
  obtain ⟨p, m, _, hm, hsort, ⟨Φ⟩⟩ := exists_sorted_discreteTorus_iso hG
  refine ⟨⟨p, m⟩, ⟨hm, hsort, ⟨Φ⟩⟩, ?_⟩
  rintro ⟨p', m'⟩ ⟨hm', hsort', ⟨Φ'⟩⟩
  obtain rfl : p = p' := unique_sorted_discreteTorus_dim hm hm' ⟨Φ.symm.trans Φ'⟩
  have hm_eq : m' = m :=
    unique_sorted_discreteTorus_params hm' hsort' hm hsort ⟨Φ'.symm.trans Φ⟩
  exact Sigma.ext rfl (heq_of_eq hm_eq)

end Papers.arxiv_2411_18120
