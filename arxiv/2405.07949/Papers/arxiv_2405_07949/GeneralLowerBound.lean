module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungjin Im, Ravi Kumar, Shi Li, Aditya
   Petety, Manish Purohit, "Online Load and Graph Balancing for Random Order Inputs",
   arXiv:2405.07949, https://arxiv.org/abs/2405.07949, DOI:
   https://doi.org/10.1145/3626183.3659983. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07949.GenTreeAnalysis
import Papers.arxiv_2405_07949.BellmanProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Online Graph Balancing Lower Bound — Theorem 3 (Section 4.2)

This module completes Section 4.2 (`sec:lb-general`, `main.tex:548-550`) of `arXiv:2405.07949`,
proving **Theorem 3**: for all sufficiently large `n`, there exists an `n`-node tree `T` on
`Fin n` such that under uniformly random edge arrival order and vertex relabeling, **every**
deterministic or randomized online algorithm outputs an orientation with maximum load at least
`(1 / 24) * √(log n)` with probability at least `1 - 1 / n` (and expected maximum load at least
`(1 / 48) * √(log n)`).

## Proof architecture

1. **Multi-Copy Padded Tree `superGenTreeGraph D K pad`**: attaches a super-root to `K = 40 * D ^ 2`
   copies of `GenTree D D` (each forming a copy of `hungGenTreeGraph D` with the super-root) plus
   `pad` padding leaves. Double counting over the product group action `(ψ₀ * actV σ, actE τ * π₀)`
   reduces the global low-load fraction to the fixed-fiber Bellman product bound
   (`bellman_product_bound` in `BellmanProduct.lean`), yielding `(6 / 7) ^ K`.
2. **Parameter bounds**: `superBaseSize D ≤ 16 ^ (D ^ 2)` for `D ≥ 8`, `256 * 6 ^ 40 ≤ 7 ^ 40`
   yielding `(6 / 7) ^ (40 * D ^ 2) ≤ 1 / n`, and `(1 / 24) * √(log n) ≤ D / 8`.
3. **Theorem 3** (`exists_tree_general_lower_bound`, `exists_tree_general_lower_bound_rand`,
   `exists_tree_general_lower_bound_expectation`): deterministic w.h.p. bound, randomized w.h.p.
   bound via Yao's minimax principle on `RandGraphAlg`, and expected maximum-load bound.

## Main definitions

* `Papers.arxiv_2405_07949.superGenTreeGraph`: the multi-copy padded tree `T*_{D, K, pad}`.
* `Papers.arxiv_2405_07949.superBaseSize`: base vertex count `1 + 40 * D ^ 2 * |V(T_D)|`.

## Main results

* `Papers.arxiv_2405_07949.isTree_superGenTreeGraph`: `superGenTreeGraph D K pad` is a tree.
* `Papers.arxiv_2405_07949.exists_tree_general_lower_bound`: Theorem 3 (`main.tex:548-550`) for
  arbitrary deterministic online algorithms with probability `≥ 1 - 1 / n`.
* `Papers.arxiv_2405_07949.exists_tree_general_lower_bound_rand`: Theorem 3 for arbitrary
  randomized online algorithms (`RandGraphAlg`) via Yao's minimax principle.
* `Papers.arxiv_2405_07949.exists_tree_general_lower_bound_expectation`: expected maximum load
  lower bound `(1 / 48) * √(log n)`.
-/

namespace Papers.arxiv_2405_07949

open scoped ENNReal

public section

/-! ### Part 1: Multi-Copy Padded Tree `superGenTreeGraph D K pad` and Double Counting -/

/-- Multi-copy padded tree `T*_{D, K, pad}` on `Unit ⊕ (Fin K × GenTree D D) ⊕ Fin pad`:
the super-root `Sum.inl ()` connects to `(i, .root)` for all `i : Fin K` and to all `pad` leaves,
while each copy `i` carries an independent copy of `genTreeGraph D D`. -/
@[expose] def superGenTreeGraph (D K pad : ℕ) :
    SimpleGraph (Unit ⊕ (Fin K × GenTree D D) ⊕ Fin pad) where
  Adj u v :=
    match u, v with
    | Sum.inl (), Sum.inr (Sum.inl (_, x)) => x = .root
    | Sum.inr (Sum.inl (_, x)), Sum.inl () => x = .root
    | Sum.inl (), Sum.inr (Sum.inr _) => True
    | Sum.inr (Sum.inr _), Sum.inl () => True
    | Sum.inr (Sum.inl (i, x)), Sum.inr (Sum.inl (j, y)) => i = j ∧ (genTreeGraph D D).Adj x y
    | _, _ => False
  symm := ⟨fun u v h => by
    rcases u with ⟨⟩ | (⟨i, x⟩ | a) <;> rcases v with ⟨⟩ | (⟨j, y⟩ | b)
    · exact h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, (genTreeGraph D D).symm.symm _ _ h.2⟩
    · exact h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun u h => by
    rcases u with ⟨⟩ | (⟨i, x⟩ | a)
    · exact h
    · exact (genTreeGraph D D).loopless.irrefl x h.2
    · exact h⟩

/-- Embedding copy `i` (`hungGenTreeGraph D`) into `superGenTreeGraph D K pad`. -/
private def superCopyVertex {D K pad : ℕ} (i : Fin K) :
    Option (GenTree D D) → Unit ⊕ (Fin K × GenTree D D) ⊕ Fin pad
  | none => Sum.inl ()
  | some x => Sum.inr (Sum.inl (i, x))

private theorem superCopyVertex_injective {D K pad : ℕ} (i : Fin K) :
    Function.Injective (superCopyVertex (D := D) (K := K) (pad := pad) i) := by
  rintro (none | x) (none | y) hEq
  · rfl
  · cases hEq
  · cases hEq
  · cases hEq; rfl

private def superCopyEdge {D K pad : ℕ} (i : Fin K) (e : (hungGenTreeGraph D).edgeSet) :
    (superGenTreeGraph D K pad).edgeSet :=
  ⟨Sym2.map (superCopyVertex i) e.1, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      cases u <;> cases v
      · exact False.elim he
      · exact he
      · exact he
      · exact ⟨rfl, he⟩⟩

private def superPadEdge {D K pad : ℕ} (j : Fin pad) : (superGenTreeGraph D K pad).edgeSet :=
  ⟨s(Sum.inl (), Sum.inr (Sum.inr j)), trivial⟩

/-- Exact edge decomposition of `superGenTreeGraph D K pad` into `K` copies of
`(hungGenTreeGraph D).edgeSet` plus `pad` padding edges. -/
private noncomputable def superEdgeEquiv (D K pad : ℕ) :
    (Fin K × (hungGenTreeGraph D).edgeSet) ⊕ Fin pad ≃ (superGenTreeGraph D K pad).edgeSet :=
  Equiv.ofBijective
    (fun x => match x with | Sum.inl (i, e) => superCopyEdge i e | Sum.inr j => superPadEdge j)
    ⟨(by
      rintro (⟨i₁, ⟨e₁, he₁⟩⟩ | j₁) (⟨i₂, ⟨e₂, he₂⟩⟩ | j₂) hEq
      · have hsym := congrArg Subtype.val hEq
        induction e₁ using Sym2.ind with
        | _ u₁ v₁ =>
          induction e₂ using Sym2.ind with
          | _ u₂ v₂ =>
            change s(superCopyVertex i₁ u₁, superCopyVertex i₁ v₁) =
              s(superCopyVertex i₂ u₂, superCopyVertex i₂ v₂) at hsym
            rw [Sym2.eq_iff] at hsym
            have hcases : ∀ {a₁ b₁ a₂ b₂ : Option (GenTree D D)},
                (hungGenTreeGraph D).Adj a₁ b₁ →
                superCopyVertex (pad := pad) i₁ a₁ = superCopyVertex i₂ a₂ →
                superCopyVertex (pad := pad) i₁ b₁ = superCopyVertex i₂ b₂ →
                i₁ = i₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
              intro a₁ b₁ a₂ b₂ hadj ha hb
              cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
                (try exact False.elim hadj) <;>
                cases ha <;>
                cases hb <;>
                exact ⟨rfl, rfl, rfl⟩
            rcases hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · obtain ⟨rfl, rfl, rfl⟩ := hcases he₁ ha hb
              rfl
            · obtain ⟨rfl, rfl, rfl⟩ := hcases he₁ ha hb
              exact congrArg Sum.inl (Prod.ext rfl (Subtype.ext Sym2.eq_swap))
      · exfalso
        have hsym := congrArg Subtype.val hEq
        dsimp only [superCopyEdge, superPadEdge] at hsym
        have hmem : (Sum.inr (Sum.inr j₂) : Unit ⊕ (Fin K × GenTree D D) ⊕ Fin pad) ∈
            Sym2.map (superCopyVertex i₁) e₁ := by
          rw [hsym]; exact Sym2.mem_mk_right _ _
        rw [Sym2.mem_map] at hmem
        rcases hmem with ⟨u, _, hu⟩
        cases u <;> cases hu
      · exfalso
        have hsym := congrArg Subtype.val hEq
        dsimp only [superCopyEdge, superPadEdge] at hsym
        have hmem : (Sum.inr (Sum.inr j₁) : Unit ⊕ (Fin K × GenTree D D) ⊕ Fin pad) ∈
            Sym2.map (superCopyVertex i₂) e₂ := by
          rw [← hsym]; exact Sym2.mem_mk_right _ _
        rw [Sym2.mem_map] at hmem
        rcases hmem with ⟨u, _, hu⟩
        cases u <;> cases hu
      · have hsym := congrArg Subtype.val hEq
        change s(Sum.inl (), Sum.inr (Sum.inr j₁)) = s(Sum.inl (), Sum.inr (Sum.inr j₂)) at hsym
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
        · cases h; rfl
        · cases h),
     (by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases u with ⟨⟩ | (⟨i, x⟩ | a) <;> rcases v with ⟨⟩ | (⟨j, y⟩ | b)
        · exact False.elim he
        · exact ⟨Sum.inl (j, ⟨s(none, some y), he⟩), Subtype.ext rfl⟩
        · exact ⟨Sum.inr b, Subtype.ext rfl⟩
        · exact ⟨Sum.inl (i, ⟨s(some x, none), he⟩), Subtype.ext rfl⟩
        · rcases he with ⟨rfl, hadj⟩
          exact ⟨Sum.inl (i, ⟨s(some x, some y), hadj⟩), Subtype.ext rfl⟩
        · exact False.elim he
        · exact ⟨Sum.inr a, Subtype.ext Sym2.eq_swap⟩
        · exact False.elim he
        · exact False.elim he)⟩

/-- `superGenTreeGraph D K pad` is a tree (`SimpleGraph.IsTree`). -/
theorem isTree_superGenTreeGraph (D K pad : ℕ) : (superGenTreeGraph D K pad).IsTree := by
  classical
  have hH := isTree_hungGenTreeGraph D
  rw [SimpleGraph.isTree_iff_connected_and_card] at hH ⊢
  have hreach : ∀ v : Unit ⊕ (Fin K × GenTree D D) ⊕ Fin pad,
      (superGenTreeGraph D K pad).Reachable v (Sum.inl ()) := by
    rintro (⟨⟩ | ⟨i, x⟩ | j)
    · exact SimpleGraph.Reachable.refl _
    · obtain ⟨w⟩ := hH.1.preconnected (some x) none
      let hom : hungGenTreeGraph D →g superGenTreeGraph D K pad :=
        ⟨superCopyVertex i, fun {a b} hab => by
          cases a <;> cases b
          · exact False.elim hab
          · exact hab
          · exact hab
          · exact ⟨rfl, hab⟩⟩
      exact ⟨w.map hom⟩
    · exact SimpleGraph.Adj.reachable (show (superGenTreeGraph D K pad).Adj
        (Sum.inr (Sum.inr j)) (Sum.inl ()) from trivial)
  constructor
  · exact
      { preconnected := fun u v => (hreach u).trans (hreach v).symm
        nonempty := ⟨Sum.inl ()⟩ }
  · have hE : Nat.card (superGenTreeGraph D K pad).edgeSet =
        K * Nat.card (hungGenTreeGraph D).edgeSet + pad := by
      rw [← Nat.card_congr (superEdgeEquiv D K pad)]
      simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hHE : Nat.card (hungGenTreeGraph D).edgeSet = Fintype.card (GenTree D D) := by
      have h2 := hH.2
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option] at h2
      rw [Nat.card_eq_fintype_card]
      omega
    have hV : Nat.card (Unit ⊕ (Fin K × GenTree D D) ⊕ Fin pad) =
        1 + K * Fintype.card (GenTree D D) + pad := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
        Fintype.card_fin]
      ring
    rw [hE, hHE, hV]
    omega

/-- Pull back a deterministic online algorithm on `V` along a function `f : W → V` to a
deterministic online algorithm on `W`. -/
private noncomputable def pullbackDetAlg {W V : Type*} {m : ℕ}
    (f : W → V) (A : DetGraphAlg V m) : DetGraphAlg W m where
  choose t pref :=
    let v := A.choose t (fun s => Sym2.map f (pref s))
    have hmem : v ∈ Sym2.map f (pref ⟨t.1, Nat.lt_succ_self t.1⟩) :=
      A.choose_mem t (fun s => Sym2.map f (pref s))
    (Sym2.mem_map.mp hmem).choose
  choose_mem t pref := by
    let v := A.choose t (fun s => Sym2.map f (pref s))
    have hmem : v ∈ Sym2.map f (pref ⟨t.1, Nat.lt_succ_self t.1⟩) :=
      A.choose_mem t (fun s => Sym2.map f (pref s))
    exact (Sym2.mem_map.mp hmem).choose_spec.1

private theorem pullbackDetAlg_choose_eq {W V : Type*} {m : ℕ}
    (f : W → V) (A : DetGraphAlg V m)
    (t : Fin m) (pref : Fin (t.1 + 1) → Sym2 W) :
    f ((pullbackDetAlg f A).choose t pref) = A.choose t (fun s => Sym2.map f (pref s)) := by
  dsimp only [pullbackDetAlg]
  have hmem : A.choose t (fun s => Sym2.map f (pref s)) ∈
      Sym2.map f (pref ⟨t.1, Nat.lt_succ_self t.1⟩) :=
    A.choose_mem t (fun s => Sym2.map f (pref s))
  exact (Sym2.mem_map.mp hmem).choose_spec.2

/-- Counting occurrences of `p.2 = v` in `List.ofFn f` equals the cardinality of the matching
filter on `Fin m`. -/
private theorem countP_ofFn_snd_eq {α β : Type*} [DecidableEq β] {m : ℕ}
    (f : Fin m → α × β) (v : β) :
    (List.ofFn f).countP (fun p => decide (p.2 = v)) =
      (Finset.univ.filter fun r : Fin m => (f r).2 = v).card := by
  rw [List.countP_eq_length_filter, List.ofFn_eq_map, List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
  congr 1; ext r; simp

/-- Core multi-copy concentration theorem on `superGenTreeGraph D K pad`:
for ANY `D ≥ 1`, `K`, `pad`, vertex relabeling `vEquiv`, edge indexing `eEquiv`, and ANY
deterministic online algorithm `A : DetGraphAlg (Fin n) (n - 1)`, the fraction of pairs
`(ψ, π) : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))` with `8 * maxLoad < D` is at most
`(6 / 7) ^ K`. -/
private theorem superGenTree_det_low_load_card_le {D K pad n : ℕ} (hD : 1 ≤ D)
    (vEquiv : Unit ⊕ (Fin K × GenTree D D) ⊕ Fin pad ≃ Fin n)
    (T : SimpleGraph (Fin n)) (hT_eq : T = (superGenTreeGraph D K pad).map vEquiv.toEmbedding)
    [Fintype T.edgeSet] (eEquiv : Fin (n - 1) ≃ T.edgeSet)
    (A : DetGraphAlg (Fin n) (n - 1)) :
    7 ^ K * (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)) =>
          8 * (A.runOrientation eEquiv p.1 p.2).maxLoad < D).card ≤
      6 ^ K * Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))) := by
  classical
  subst hT_eq
  let hIso : superGenTreeGraph D K pad ≃g (superGenTreeGraph D K pad).map vEquiv.toEmbedding :=
    SimpleGraph.Iso.map vEquiv (superGenTreeGraph D K pad)
  have hH_edges : Fintype.card (hungGenTreeGraph D).edgeSet = Fintype.card (GenTree D D) := by
    have hH := (SimpleGraph.isTree_iff_connected_and_card.mp (isTree_hungGenTreeGraph D)).2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option] at hH
    omega
  set m₀ : ℕ := Fintype.card (GenTree D D) with hm₀_def
  let eHung : Fin m₀ ≃ (hungGenTreeGraph D).edgeSet :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hH_edges])
  let eDecomp : (Fin K × Fin m₀) ⊕ Fin pad ≃
      ((superGenTreeGraph D K pad).map vEquiv.toEmbedding).edgeSet :=
    ((Equiv.prodCongr (Equiv.refl (Fin K)) eHung).sumCongr (Equiv.refl (Fin pad))).trans
      ((superEdgeEquiv D K pad).trans hIso.mapEdgeSet)
  let Ω₀ := Equiv.Perm (GenTree D D) × Equiv.Perm (Fin m₀)
  let Γ := Fin K → Ω₀
  let actV (σ : Fin K → Equiv.Perm (GenTree D D)) : Equiv.Perm (Fin n) :=
    vEquiv.permCongr
      { toFun := fun u => match u with
          | Sum.inl () => Sum.inl ()
          | Sum.inr (Sum.inl (i, x)) => Sum.inr (Sum.inl (i, σ i x))
          | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j)
        invFun := fun u => match u with
          | Sum.inl () => Sum.inl ()
          | Sum.inr (Sum.inl (i, x)) => Sum.inr (Sum.inl (i, (σ i).symm x))
          | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j)
        left_inv := fun u => by rcases u with ⟨⟩ | ⟨i, x⟩ | j <;> simp
        right_inv := fun u => by rcases u with ⟨⟩ | ⟨i, x⟩ | j <;> simp }
  let actE (τ : Fin K → Equiv.Perm (Fin m₀)) : Equiv.Perm (Fin (n - 1)) :=
    (eDecomp.trans eEquiv.symm).permCongr
      { toFun := fun x => match x with
          | Sum.inl (i, r) => Sum.inl (i, τ i r)
          | Sum.inr j => Sum.inr j
        invFun := fun x => match x with
          | Sum.inl (i, r) => Sum.inl (i, (τ i).symm r)
          | Sum.inr j => Sum.inr j
        left_inv := fun x => by rcases x with ⟨i, r⟩ | j <;> simp
        right_inv := fun x => by rcases x with ⟨i, r⟩ | j <;> simp }
  let Φ (g : Γ) (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))) :
      Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)) :=
    (p.1 * actV (fun i => (g i).1), actE (fun i => (g i).2) * p.2)
  have hΦ_bij : ∀ g : Γ, Function.Bijective (Φ g) := fun g => by
    refine ⟨fun p₁ p₂ hEq => ?_, fun ⟨ψ, π⟩ => ?_⟩
    · have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      exact Prod.ext (mul_right_cancel h1) (mul_left_cancel h2)
    · refine ⟨(ψ * (actV (fun i => (g i).1))⁻¹, (actE (fun i => (g i).2))⁻¹ * π), ?_⟩
      simp [Φ, mul_assoc]
  let Low (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))) : Prop :=
    8 * (A.runOrientation eEquiv p.1 p.2).maxLoad < D
  have hdouble : Fintype.card Γ * (Finset.univ.filter Low).card =
      ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)),
        (Finset.univ.filter fun g : Γ => Low (Φ g p)).card := by
    have hswap : ∑ g : Γ, (Finset.univ.filter fun p => Low (Φ g p)).card =
        ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)),
          (Finset.univ.filter fun g : Γ => Low (Φ g p)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [← hswap]
    have heach : ∀ g : Γ, (Finset.univ.filter fun p => Low (Φ g p)).card =
        (Finset.univ.filter Low).card := fun g => by
      refine Finset.card_bij (fun p _ => Φ g p) ?_ ?_ ?_
      · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ hEq; exact (hΦ_bij g).1 hEq
      · intro q hq
        obtain ⟨p, rfl⟩ := (hΦ_bij g).2 q
        exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hq).2⟩, rfl⟩
    simp_rw [heach, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hfiber : ∀ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)),
      7 ^ K * (Finset.univ.filter fun g : Γ => Low (Φ g p)).card ≤
        6 ^ K * Fintype.card Γ := by
    rintro ⟨ψ₀, π₀⟩
    let owner : Fin (n - 1) → Option (Fin K) := fun t =>
      match eDecomp.symm (eEquiv (π₀ t)) with
      | Sum.inl (i, _) => some i
      | Sum.inr _ => none
    have hm₀_pos : 0 < m₀ := Fintype.card_pos
    let getR (t : Fin (n - 1)) : Fin m₀ :=
      match eDecomp.symm (eEquiv (π₀ t)) with
      | Sum.inl (_, r) => r
      | Sum.inr _ => ⟨0, hm₀_pos⟩
    have howner_card : ∀ i : Fin K,
        (Finset.univ.filter fun t : Fin (n - 1) => owner t = some i).card = m₀ := fun i => by
      have hbij : (Finset.univ.filter fun t : Fin (n - 1) => owner t = some i).card =
          (Finset.univ : Finset (Fin m₀)).card := by
        refine Finset.card_bij (fun t _ => getR t) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro t₁ ht₁ t₂ ht₂ hEq
          have ho1 := (Finset.mem_filter.mp ht₁).2
          have ho2 := (Finset.mem_filter.mp ht₂).2
          cases h1 : eDecomp.symm (eEquiv (π₀ t₁)) with
          | inr _ => simp [owner, h1] at ho1
          | inl p1 =>
            cases h2 : eDecomp.symm (eEquiv (π₀ t₂)) with
            | inr _ => simp [owner, h2] at ho2
            | inl p2 =>
              simp only [owner, h1, Option.some.injEq] at ho1
              simp only [owner, h2, Option.some.injEq] at ho2
              simp only [getR, h1, h2] at hEq
              have hp : p1 = p2 := Prod.ext (ho1.trans ho2.symm) hEq
              exact π₀.injective (eEquiv.injective (eDecomp.symm.injective
                (h1.trans ((congrArg Sum.inl hp).trans h2.symm))))
        · intro r _
          let t := π₀.symm (eEquiv.symm (eDecomp (Sum.inl (i, r))))
          refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩, ?_⟩
          · simp [owner, t]
          · simp [getR, t]
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    let slot (i : Fin K) : Fin m₀ ≃o {t : Fin (n - 1) // owner t = some i} :=
      ((Finset.univ.filter fun t : Fin (n - 1) => owner t = some i).orderIsoOfFin
        (howner_card i)).trans
        { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
    let basePerm (i : Fin K) : Equiv.Perm (Fin m₀) :=
      Equiv.ofBijective (fun r : Fin m₀ => getR (slot i r).1)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ hEq => by
          have ho1 := (slot i r₁).2
          have ho2 := (slot i r₂).2
          cases h1 : eDecomp.symm (eEquiv (π₀ (slot i r₁).1)) with
          | inr _ => simp [owner, h1] at ho1
          | inl p1 =>
            cases h2 : eDecomp.symm (eEquiv (π₀ (slot i r₂).1)) with
            | inr _ => simp [owner, h2] at ho2
            | inl p2 =>
              simp only [owner, h1, Option.some.injEq] at ho1
              simp only [owner, h2, Option.some.injEq] at ho2
              simp only [getR, h1, h2] at hEq
              have hp : p1 = p2 := Prod.ext (ho1.trans ho2.symm) hEq
              have ht_eq : (slot i r₁).1 = (slot i r₂).1 :=
                π₀.injective (eEquiv.injective (eDecomp.symm.injective
                  (h1.trans ((congrArg Sum.inl hp).trans h2.symm))))
              exact (slot i).injective (Subtype.ext ht_eq), rfl⟩)
    have hdecomp_slot : ∀ (i : Fin K) (r : Fin m₀),
        eDecomp.symm (eEquiv (π₀ (slot i r).1)) = Sum.inl (i, basePerm i r) := fun i r => by
      dsimp only [basePerm, Equiv.ofBijective_apply, getR]
      have ho := (slot i r).2
      cases h : eDecomp.symm (eEquiv (π₀ (slot i r).1)) with
      | inr _ => simp [owner, h] at ho
      | inl p =>
        simp only [owner, h, Option.some.injEq] at ho
        rcases p with ⟨i', r'⟩
        dsimp only at ho
        subst ho
        rfl
    let padEdge : ∀ (t : Fin (n - 1)), owner t = none → Sym2 (Fin n) := fun t _ =>
      Sym2.map ψ₀ (eEquiv (π₀ t)).1
    let liftV (i : Fin K) : Option (GenTree D D) → Fin n := fun u =>
      ψ₀ (vEquiv (superCopyVertex i u))
    have hliftV_inj : ∀ i : Fin K, Function.Injective (liftV i) := fun i =>
      ψ₀.injective.comp (vEquiv.injective.comp (superCopyVertex_injective i))
    let copyEdge (i : Fin K) (ω : Ω₀) (r : Fin m₀) : Sym2 (Fin n) :=
      Sym2.map (liftV i) (Sym2.map (liftOptionPerm ω.1) (eHung ((ω.2 * basePerm i) r)).1)
    let globalEdge : Γ → Fin (n - 1) → Sym2 (Fin n) := fun g t =>
      match ho : owner t with
      | none => padEdge t ho
      | some i => copyEdge i (g i) ((slot i).symm ⟨t, ho⟩)
    have hglobal_eq : ∀ (g : Γ) (t : Fin (n - 1)),
        globalEdge g t =
          Sym2.map (Φ g (ψ₀, π₀)).1 (eEquiv ((Φ g (ψ₀, π₀)).2 t)).1 := by
      intro g t
      dsimp only [globalEdge, Φ]
      split
      · rename_i ho
        cases hd : eDecomp.symm (eEquiv (π₀ t)) with
        | inl p => simp [owner, hd] at ho
        | inr j =>
          have hπ_fix : actE (fun i => (g i).2) (π₀ t) = π₀ t := by
            apply eEquiv.injective
            apply eDecomp.symm.injective
            have h1 : eDecomp.symm (eEquiv (actE (fun i => (g i).2) (π₀ t))) =
                (match eDecomp.symm (eEquiv (π₀ t)) with
                 | Sum.inl (i, r) => Sum.inl (i, (g i).2 r)
                 | Sum.inr j' => Sum.inr j') := by
              simp [actE, Equiv.permCongr_apply]
            rw [h1, hd]
          change Sym2.map ψ₀ (eEquiv (π₀ t)).1 =
            Sym2.map (ψ₀ ∘ actV (fun i => (g i).1)) (eEquiv (actE (fun i => (g i).2) (π₀ t))).1
          rw [hπ_fix]
          have he_val :
              (eEquiv (π₀ t)).1 = s(vEquiv (Sum.inl ()), vEquiv (Sum.inr (Sum.inr j))) := by
            have := eDecomp.apply_symm_apply (eEquiv (π₀ t))
            rw [hd] at this
            rw [← this]
            rfl
          rw [he_val]
          have hv1 : actV (fun i => (g i).1) (vEquiv (Sum.inl ())) = vEquiv (Sum.inl ()) := by
            simp [actV, Equiv.permCongr_apply]
          have hv2 : actV (fun i => (g i).1) (vEquiv (Sum.inr (Sum.inr j))) =
              vEquiv (Sum.inr (Sum.inr j)) := by
            simp [actV, Equiv.permCongr_apply]
          change s(ψ₀ (vEquiv (Sum.inl ())), ψ₀ (vEquiv (Sum.inr (Sum.inr j)))) =
            s(ψ₀ (actV (fun i => (g i).1) (vEquiv (Sum.inl ()))),
              ψ₀ (actV (fun i => (g i).1) (vEquiv (Sum.inr (Sum.inr j)))))
          rw [hv1, hv2]
      · rename_i i ho
        let r : Fin m₀ := (slot i).symm ⟨t, ho⟩
        have ht_eq : (slot i r).1 = t := congrArg Subtype.val ((slot i).apply_symm_apply ⟨t, ho⟩)
        have hd : eDecomp.symm (eEquiv (π₀ t)) = Sum.inl (i, basePerm i r) := by
          rw [← ht_eq]; exact hdecomp_slot i r
        have hactE : eDecomp.symm (eEquiv (actE (fun k => (g k).2) (π₀ t))) =
            Sum.inl (i, ((g i).2 * basePerm i) r) := by
          have h1 : eDecomp.symm (eEquiv (actE (fun k => (g k).2) (π₀ t))) =
              (match eDecomp.symm (eEquiv (π₀ t)) with
               | Sum.inl (k, s) => Sum.inl (k, (g k).2 s)
               | Sum.inr j' => Sum.inr j') := by
            simp [actE, Equiv.permCongr_apply]
          rw [h1, hd]
          rfl
        have he_val : (eEquiv (actE (fun k => (g k).2) (π₀ t))).1 =
            Sym2.map (fun u => vEquiv (superCopyVertex i u))
              (eHung (((g i).2 * basePerm i) r)).1 := by
          have := eDecomp.apply_symm_apply (eEquiv (actE (fun k => (g k).2) (π₀ t)))
          rw [hactE] at this
          rw [← this]
          dsimp only [eDecomp, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.prodCongr_apply,
            Equiv.refl_apply, Sum.map_inl, Prod.map_apply, superEdgeEquiv, Equiv.ofBijective_apply,
            superCopyEdge, hIso]
          change Sym2.map vEquiv
            (Sym2.map (superCopyVertex i) (eHung (((g i).2 * basePerm i) r)).1) = _
          rw [Sym2.map_map]; rfl
        dsimp only [copyEdge]
        change Sym2.map (liftV i) (Sym2.map (liftOptionPerm (g i).1)
            (eHung (((g i).2 * basePerm i) r)).1) =
          Sym2.map (ψ₀ ∘ actV (fun k => (g k).1)) (eEquiv (actE (fun k => (g k).2) (π₀ t))).1
        rw [he_val, Sym2.map_map, Sym2.map_map]
        congr 1
        funext u
        cases u with
        | none =>
          simp [liftV, superCopyVertex, actV, Equiv.permCongr_apply]
        | some x =>
          simp [liftV, superCopyVertex, actV, Equiv.permCongr_apply]
    have hsingle : ∀ (i : Fin K) (B_alg : DetGraphAlg (Fin n) m₀),
        7 * (Finset.univ.filter fun ω : Ω₀ =>
          ∀ v : Fin n, 8 * (List.ofFn fun r : Fin m₀ =>
            (copyEdge i ω r, B_alg.choose r
              (fun s => copyEdge i ω
                ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.succ_le_of_lt r.2)⟩))).countP
                (fun p => decide (p.2 = v)) < D).card ≤ 6 * Fintype.card Ω₀ := by
      intro i B_alg
      let A_hung : DetGraphAlg (Option (GenTree D D)) m₀ :=
        pullbackDetAlg (liftV i) B_alg
      have hreidx : (Finset.univ.filter fun ω : Ω₀ =>
            ∀ v : Fin n, 8 * (List.ofFn fun r : Fin m₀ =>
              (copyEdge i ω r, B_alg.choose r
                (fun s => copyEdge i ω
                  ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.succ_le_of_lt r.2)⟩))).countP
                  (fun p => decide (p.2 = v)) < D).card ≤
          (Finset.univ.filter fun p : Ω₀ =>
            8 * (A_hung.runOrientation eHung (liftOptionPerm p.1) p.2).maxLoad < D).card := by
        refine Finset.card_le_card_of_injOn (fun ω => (ω.1, ω.2 * basePerm i)) ?_ ?_
        · intro ⟨σ, τ⟩ hω
          have hgood := (Finset.mem_filter.mp hω).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          let O := A_hung.runOrientation eHung (liftOptionPerm σ) (τ * basePerm i)
          have hmax : ∀ u : Option (GenTree D D), 8 * O.inDegree u < D := by
            intro u
            have hdeg_eq : O.inDegree u =
                (List.ofFn fun r : Fin m₀ =>
                  (copyEdge i (σ, τ) r, B_alg.choose r
                    (fun s => copyEdge i (σ, τ)
                      ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.succ_le_of_lt r.2)⟩))).countP
                    (fun p => decide (p.2 = liftV i (liftOptionPerm σ u))) := by
              rw [GraphOrientation.inDegree_eq_card_filter, countP_ofFn_snd_eq]
              refine Finset.card_bij (fun e _ => (τ * basePerm i).symm (eHung.symm e)) ?_ ?_ ?_
              · intro e he
                have htarg := (Finset.mem_filter.mp he).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                let r := (τ * basePerm i).symm (eHung.symm e)
                have hchoose := pullbackDetAlg_choose_eq (liftV i) B_alg r
                  (DetGraphAlg.revealedEdges eHung (liftOptionPerm σ) (τ * basePerm i) r)
                have hstep_val : liftOptionPerm σ (O.target e) =
                    A_hung.choose r
                      (DetGraphAlg.revealedEdges eHung (liftOptionPerm σ) (τ * basePerm i) r) := by
                  change liftOptionPerm σ
                    ((liftOptionPerm σ).symm
                      (A_hung.choose r
                        (DetGraphAlg.revealedEdges eHung (liftOptionPerm σ)
                          (τ * basePerm i) r))) = _
                  exact Equiv.apply_symm_apply _ _
                rw [← hstep_val, htarg] at hchoose
                exact hchoose.symm
              · intro e₁ _ e₂ _ hEq
                exact eHung.symm.injective ((τ * basePerm i).symm.injective hEq)
              · intro r hr
                have hbr := (Finset.mem_filter.mp hr).2
                let e := eHung ((τ * basePerm i) r)
                refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩,
                  by simp only [e, Equiv.symm_apply_apply]⟩
                apply (liftOptionPerm σ).injective
                apply hliftV_inj i
                have hchoose := pullbackDetAlg_choose_eq (liftV i) B_alg r
                  (DetGraphAlg.revealedEdges eHung (liftOptionPerm σ) (τ * basePerm i) r)
                have hstep_val : liftOptionPerm σ (O.target e) =
                    A_hung.choose r
                      (DetGraphAlg.revealedEdges eHung (liftOptionPerm σ) (τ * basePerm i) r) := by
                  have hr_eq : (τ * basePerm i).symm (eHung.symm e) = r := by
                    simp only [e, Equiv.symm_apply_apply]
                  change liftOptionPerm σ
                    ((liftOptionPerm σ).symm
                      (A_hung.choose ((τ * basePerm i).symm (eHung.symm e))
                        (DetGraphAlg.revealedEdges eHung (liftOptionPerm σ) (τ * basePerm i)
                          ((τ * basePerm i).symm (eHung.symm e))))) = _
                  rw [hr_eq, Equiv.apply_symm_apply]
                rw [hstep_val, hchoose]
                exact hbr
            rw [hdeg_eq]
            exact hgood (liftV i (liftOptionPerm σ u))
          have hle : O.maxLoad ≤ (D - 1) / 8 :=
            O.maxLoad_le_iff.mpr fun u => by have := hmax u; omega
          change 8 * O.maxLoad < D
          omega
        · intro ⟨σ₁, τ₁⟩ _ ⟨σ₂, τ₂⟩ _ hEq
          dsimp only at hEq
          obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
          exact Prod.ext h1 (mul_right_cancel h2)
      exact (Nat.mul_le_mul_left 7 hreidx).trans (card_hung_maxLoad_lt_div_eight_le hD eHung A_hung)
    have hbell := bellman_product_bound (B := D) owner slot padEdge copyEdge A
      (fun i B_alg => by convert hsingle i B_alg)
    have hsub_bell : (Finset.univ.filter fun g : Γ => Low (Φ g (ψ₀, π₀))) ⊆
        Finset.univ.filter fun g : Γ =>
          ∀ (i : Fin K) (v : Fin n),
            8 * (projHist owner i (jointTail globalEdge A 0 g)).countP
              (fun p => decide (p.2 = v)) < D := by
      intro g hg
      have hlow := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ g, fun i v => ?_⟩
      have hsub_L : (projHist owner i (jointTail globalEdge A 0 g)).countP
            (fun p => decide (p.2 = v)) ≤
          (jointTail globalEdge A 0 g).countP (fun p => decide (p.2 = v)) :=
        countP_projHist_le owner i (jointTail globalEdge A 0 g)
          (by rw [jointTail_length]; omega) _
      have hdeg_v : (jointTail globalEdge A 0 g).countP (fun p => decide (p.2 = v)) =
          (A.runOrientation eEquiv (Φ g (ψ₀, π₀)).1 (Φ g (ψ₀, π₀)).2).inDegree
            ((Φ g (ψ₀, π₀)).1.symm v) := by
        let ψ := (Φ g (ψ₀, π₀)).1
        let π := (Φ g (ψ₀, π₀)).2
        have htail_eq : jointTail globalEdge A 0 g =
            List.ofFn fun t : Fin (n - 1) =>
              (globalEdge g t, A.choose t (DetGraphAlg.revealedEdges eEquiv ψ π t)) := by
          apply List.ext_getElem
          · rw [jointTail_length, List.length_ofFn]; omega
          · intro k hk1 hk2
            rw [jointTail_zero_getElem, List.getElem_ofFn]
            have hk : k < n - 1 := by rw [jointTail_length] at hk1; omega
            dsimp only
            congr 2
            funext r
            exact hglobal_eq g ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.succ_le_of_lt hk)⟩
        rw [htail_eq, countP_ofFn_snd_eq, GraphOrientation.inDegree_eq_card_filter]
        refine Finset.card_bij (fun t _ => eEquiv (π t)) ?_ ?_ ?_
        · intro t ht
          have hct := (Finset.mem_filter.mp ht).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hr : π.symm (eEquiv.symm (eEquiv (π t))) = t := by
            simp only [Equiv.symm_apply_apply]
          change ψ.symm (A.choose (π.symm (eEquiv.symm (eEquiv (π t))))
            (DetGraphAlg.revealedEdges eEquiv ψ π (π.symm (eEquiv.symm (eEquiv (π t)))))) =
              ψ.symm v
          rw [hr]
          exact congrArg ψ.symm hct
        · intro t₁ _ t₂ _ hEq
          exact π.injective (eEquiv.injective hEq)
        · intro e he
          have hte := (Finset.mem_filter.mp he).2
          let t := π.symm (eEquiv.symm e)
          refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩, by simp [t]⟩
          have h1 := congrArg (Φ g (ψ₀, π₀)).1 hte
          rw [DetGraphAlg.runOrientation_target, DetGraphAlg.stepTarget_eq] at h1
          simpa only [ψ, π, t, Equiv.apply_symm_apply] using h1
      have hle_max := (A.runOrientation eEquiv (Φ g (ψ₀, π₀)).1
        (Φ g (ψ₀, π₀)).2).inDegree_le_maxLoad ((Φ g (ψ₀, π₀)).1.symm v)
      omega
    exact (Nat.mul_le_mul_left (7 ^ K) (Finset.card_le_card hsub_bell)).trans
      (by convert hbell; rfl)
  have hmul_tot : Fintype.card Γ * (7 ^ K * (Finset.univ.filter Low).card) ≤
      Fintype.card Γ * (6 ^ K * Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)))) := by
    calc Fintype.card Γ * (7 ^ K * (Finset.univ.filter Low).card)
        = 7 ^ K * (Fintype.card Γ * (Finset.univ.filter Low).card) := by ring
      _ = ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)),
            7 ^ K * (Finset.univ.filter fun g : Γ => Low (Φ g p)).card := by
          rw [hdouble, Finset.mul_sum]
      _ ≤ ∑ _p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)), 6 ^ K * Fintype.card Γ :=
          Finset.sum_le_sum fun p _ => hfiber p
      _ = Fintype.card Γ *
            (6 ^ K * Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)))) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  have hΓ_pos : 0 < Fintype.card Γ := Fintype.card_pos
  exact Nat.le_of_mul_le_mul_left hmul_tot hΓ_pos

/-! ### Part 2: Parameter Size Bounds (`superBaseSize D`) -/

/-- Base vertex count of `superGenTreeGraph D (40 * D ^ 2) 0`, i.e., `1 + 40 * D ^ 2 * |V(T_D)|`. -/
@[expose] def superBaseSize (D : ℕ) : ℕ :=
  1 + (40 * D ^ 2) * Fintype.card (GenTree D D)

/-- For `D ≥ 8`, `1 + 40 * D ^ 2 ≤ 4 ^ D`. -/
private theorem one_add_40_sq_le_four_pow {D : ℕ} (hD : 8 ≤ D) :
    1 + 40 * D ^ 2 ≤ 4 ^ D := by
  induction D, hD using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : 1 + 40 * (k + 1) ^ 2 ≤ 4 * (1 + 40 * k ^ 2) := by nlinarith
    calc 1 + 40 * (k + 1) ^ 2
        ≤ 4 * (1 + 40 * k ^ 2) := hstep
      _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 ih
      _ = 4 ^ (k + 1) := by rw [pow_succ']

/-- For `D ≥ 8`, `superBaseSize D ≤ 16 ^ (D ^ 2)`. -/
theorem superBaseSize_le {D : ℕ} (hD : 8 ≤ D) :
    superBaseSize D ≤ 16 ^ (D ^ 2) := by
  have hcard : Fintype.card (GenTree D D) ≤ 4 ^ (D ^ 2) := by
    have h := GenTree.card_genTree_le D (d := D) le_rfl
    rwa [← sq] at h
  have hcard_pos : 1 ≤ Fintype.card (GenTree D D) := Fintype.card_pos
  have h4pow : 1 + 40 * D ^ 2 ≤ 4 ^ (D ^ 2) :=
    (one_add_40_sq_le_four_pow hD).trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow two_ne_zero D))
  calc superBaseSize D
      = 1 + (40 * D ^ 2) * Fintype.card (GenTree D D) := rfl
    _ ≤ Fintype.card (GenTree D D) + (40 * D ^ 2) * Fintype.card (GenTree D D) :=
        Nat.add_le_add_right hcard_pos _
    _ = (1 + 40 * D ^ 2) * Fintype.card (GenTree D D) := by ring
    _ ≤ 4 ^ (D ^ 2) * 4 ^ (D ^ 2) := Nat.mul_le_mul h4pow hcard
    _ = 16 ^ (D ^ 2) := by rw [← mul_pow]; norm_num

/-- Every `n ≥ superBaseSize 8` sits in `[superBaseSize D, superBaseSize (D + 1))` for some
`D ≥ 8`. -/
private theorem exists_super_level_for_size {n : ℕ} (hn : superBaseSize 8 ≤ n) :
    ∃ D : ℕ, 8 ≤ D ∧ superBaseSize D ≤ n ∧ n < superBaseSize (D + 1) := by
  classical
  have hex : ∃ k : ℕ, n < superBaseSize (8 + k + 1) := by
    refine ⟨n, ?_⟩
    have hcard_pos : 1 ≤ Fintype.card (GenTree (8 + n + 1) (8 + n + 1)) := Fintype.card_pos
    have h1 : 1 + 40 * (8 + n + 1) ^ 2 ≤ superBaseSize (8 + n + 1) := by
      unfold superBaseSize
      have := Nat.mul_le_mul_left (40 * (8 + n + 1) ^ 2) hcard_pos
      omega
    nlinarith
  let k := Nat.find hex
  have hk_lt : n < superBaseSize (8 + k + 1) := Nat.find_spec hex
  cases hk_eq : k with
  | zero =>
    rw [hk_eq] at hk_lt
    exact ⟨8, le_rfl, hn, hk_lt⟩
  | succ k' =>
    have hprev : ¬ n < superBaseSize (8 + k' + 1) :=
      Nat.find_min hex (show k' < k by omega)
    rw [hk_eq] at hk_lt
    refine ⟨8 + k' + 1, by omega, by omega, hk_lt⟩

/-- Pure-`ℕ` failure-probability bound: for `D ≥ 8` and `n < superBaseSize (D + 1)`,
`n * 6 ^ (40 * D ^ 2) ≤ 7 ^ (40 * D ^ 2)`. -/
private theorem n_mul_six_pow_le_seven_pow {D n : ℕ} (hD : 8 ≤ D)
    (hhi : n < superBaseSize (D + 1)) :
    n * 6 ^ (40 * D ^ 2) ≤ 7 ^ (40 * D ^ 2) := by
  have hbase : n ≤ 256 ^ (D ^ 2) := by
    have h1 : n ≤ 16 ^ ((D + 1) ^ 2) := hhi.le.trans (superBaseSize_le (by omega))
    have h2 : (D + 1) ^ 2 ≤ 2 * D ^ 2 := by nlinarith
    have h3 : 16 ^ ((D + 1) ^ 2) ≤ 16 ^ (2 * D ^ 2) := Nat.pow_le_pow_right (by norm_num) h2
    have h4 : 16 ^ (2 * D ^ 2) = 256 ^ (D ^ 2) := by rw [pow_mul]; norm_num
    omega
  have h256 : 256 * 6 ^ 40 ≤ 7 ^ 40 := by norm_num
  calc n * 6 ^ (40 * D ^ 2)
      ≤ 256 ^ (D ^ 2) * 6 ^ (40 * D ^ 2) := Nat.mul_le_mul_right _ hbase
    _ = 256 ^ (D ^ 2) * (6 ^ 40) ^ (D ^ 2) := by rw [pow_mul]
    _ = (256 * 6 ^ 40) ^ (D ^ 2) := by rw [← mul_pow]
    _ ≤ (7 ^ 40) ^ (D ^ 2) := Nat.pow_le_pow_left h256 _
    _ = 7 ^ (40 * D ^ 2) := by rw [← pow_mul]

/-- Load threshold bound: for `D ≥ 8` and `1 ≤ n < superBaseSize (D + 1)`,
`(1 / 24) * √(log n) ≤ D / 8`. -/
private theorem sqrt_log_le_div_eight {D n : ℕ} (hD : 8 ≤ D) (hn : 1 ≤ n)
    (hhi : n < superBaseSize (D + 1)) :
    (1 / 24 : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ (D : ℝ) / 8 := by
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (8 * D ^ 2) := by
    have h1 : n ≤ 16 ^ ((D + 1) ^ 2) := hhi.le.trans (superBaseSize_le (by omega))
    have h2 : (D + 1) ^ 2 ≤ 2 * D ^ 2 := by nlinarith
    have h3 : n ≤ 16 ^ (2 * D ^ 2) := h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
    have h4 : 16 ^ (2 * D ^ 2) = 2 ^ (8 * D ^ 2) := by
      have : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [this, ← pow_mul]; congr 1; ring
    rw [h4] at h3
    exact_mod_cast h3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2_lt : Real.log 2 < 1 := by
    have h2_lt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2_lt
      _ = 1 := Real.log_exp 1
  have hlog_le : Real.log (n : ℝ) ≤ (3 * (D : ℝ)) ^ 2 := by
    have h1 := Real.log_le_log hn_pos hn_le
    rw [Real.log_pow] at h1
    have h2 : ((8 * D ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ ((8 * D ^ 2 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2_lt.le (by positivity)
    have h3 : ((8 * D ^ 2 : ℕ) : ℝ) * 1 = 8 * (D : ℝ) ^ 2 := by push_cast; ring
    nlinarith [sq_nonneg (D : ℝ)]
  have hsqrt : Real.sqrt (Real.log (n : ℝ)) ≤ 3 * (D : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hlog_le⟩
  linarith

/-! ### Part 3: Theorem 3 (Deterministic, Randomized via Yao's Minimax, and Expectation) -/

/-- **Theorem 3 (Deterministic Online Algorithms, `main.tex:548-550`)**:
for every `n ≥ superBaseSize 8`, there exists an `n`-node tree `T` on `Fin n` (with edge indexing
`eEquiv : Fin (n - 1) ≃ T.edgeSet`) such that under uniformly random vertex relabeling `ψ` and edge
arrival order `π`, **every** deterministic online graph-balancing algorithm `A` outputs an
orientation with maximum load at least `(1 / 24) * √(log n)` with probability at least `1 - 1 / n`.
-/
theorem exists_tree_general_lower_bound :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (T : SimpleGraph (Fin n)) (_ : Fintype T.edgeSet) (eEquiv : Fin (n - 1) ≃ T.edgeSet),
        T.IsTree ∧
        ∀ (A : DetGraphAlg (Fin n) (n - 1)),
          1 - 1 / (n : ℝ) ≤
            (Nat.card {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)) //
              (1 / 24 : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤
                ((A.runOrientation eEquiv p.1 p.2).maxLoad : ℝ)} : ℝ) /
            (Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))) : ℝ) := by
  classical
  refine ⟨superBaseSize 8, fun n hn => ?_⟩
  obtain ⟨D, hD8, hlo, hhi⟩ := exists_super_level_for_size hn
  let K : ℕ := 40 * D ^ 2
  let pad : ℕ := n - superBaseSize D
  have hVcard : Fintype.card (Unit ⊕ (Fin K × GenTree D D) ⊕ Fin pad) = n := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    dsimp only [K, pad]
    unfold superBaseSize at hlo ⊢
    omega
  let vEquiv : Unit ⊕ (Fin K × GenTree D D) ⊕ Fin pad ≃ Fin n :=
    Fintype.equivOfCardEq (by rw [hVcard, Fintype.card_fin])
  let T : SimpleGraph (Fin n) := (superGenTreeGraph D K pad).map vEquiv.toEmbedding
  have hIso : superGenTreeGraph D K pad ≃g T := SimpleGraph.Iso.map vEquiv _
  have hT_tree : T.IsTree := by
    have h0 := isTree_superGenTreeGraph D K pad
    rw [SimpleGraph.isTree_iff_connected_and_card] at h0 ⊢
    refine ⟨?_, ?_⟩
    · exact
        { preconnected := fun u v => by
            obtain ⟨w⟩ := h0.1.preconnected (hIso.symm u) (hIso.symm v)
            have hw := w.map hIso.toHom
            simpa using SimpleGraph.Walk.reachable hw
          nonempty := ⟨hIso (Sum.inl ())⟩ }
    · rw [← Nat.card_congr hIso.mapEdgeSet, ← Nat.card_congr hIso.toEquiv]
      exact h0.2
  have hn_pos : 1 ≤ n := by
    have hpos : 1 ≤ superBaseSize D := by unfold superBaseSize; omega
    omega
  have hT_edges : Fintype.card T.edgeSet = n - 1 := by
    have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hT_tree).2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    omega
  let eEquiv : Fin (n - 1) ≃ T.edgeSet :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hT_edges])
  refine ⟨T, inferInstance, eEquiv, hT_tree, fun A => ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let N := Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)))
  let Low := Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)) =>
    8 * (A.runOrientation eEquiv p.1 p.2).maxLoad < D
  let High := Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)) =>
    (1 / 24 : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤
      ((A.runOrientation eEquiv p.1 p.2).maxLoad : ℝ)
  have hlow_card : 7 ^ K * Low.card ≤ 6 ^ K * N :=
    superGenTree_det_low_load_card_le (by omega) vEquiv T rfl eEquiv A
  have hn_low : n * Low.card ≤ N := by
    have h7_pos : 0 < 7 ^ K := by positivity
    have hmul : 7 ^ K * (n * Low.card) ≤ 7 ^ K * N := by
      calc 7 ^ K * (n * Low.card)
          = n * (7 ^ K * Low.card) := by ring
        _ ≤ n * (6 ^ K * N) := Nat.mul_le_mul_left n hlow_card
        _ = (n * 6 ^ K) * N := by ring
        _ ≤ 7 ^ K * N := Nat.mul_le_mul_right N (n_mul_six_pow_le_seven_pow hD8 hhi)
    exact Nat.le_of_mul_le_mul_left hmul h7_pos
  have hthresh : (1 / 24 : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ (D : ℝ) / 8 :=
    sqrt_log_le_div_eight hD8 hn_pos hhi
  have hcompl_sub : (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)) =>
      ¬ (8 * (A.runOrientation eEquiv p.1 p.2).maxLoad < D)) ⊆ High := by
    intro p hp
    have hge : D ≤ 8 * (A.runOrientation eEquiv p.1 p.2).maxLoad :=
      Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
    have hgeR : (D : ℝ) ≤ 8 * ((A.runOrientation eEquiv p.1 p.2).maxLoad : ℝ) := by
      exact_mod_cast hge
    linarith
  have hcard_sum : Low.card +
      (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)) =>
        ¬ (8 * (A.runOrientation eEquiv p.1 p.2).maxLoad < D)).card = N := by
    have hdisj : Disjoint Low
        (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)) =>
          ¬ (8 * (A.runOrientation eEquiv p.1 p.2).maxLoad < D)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    change _ = (Finset.univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)))).card
    congr 1; ext p; simp [Low]; omega
  have hhigh_ge : N - Low.card ≤ High.card := by
    have h1 := Finset.card_le_card hcompl_sub
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))))
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [le_div_iff₀ hN_pos]
  have hlowR : (Low.card : ℝ) ≤ (N : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_posR]
    have h : (Low.card : ℝ) * (n : ℝ) ≤ (N : ℝ) := by
      have : Low.card * n ≤ N := by rw [mul_comm]; exact hn_low
      exact_mod_cast this
    exact h
  have hhighR : (N : ℝ) - (Low.card : ℝ) ≤ (High.card : ℝ) := by
    have hle : Low.card ≤ N := by omega
    have hcast : ((N - Low.card : ℕ) : ℝ) = (N : ℝ) - (Low.card : ℝ) := Nat.cast_sub hle
    have h1 : ((N - Low.card : ℕ) : ℝ) ≤ (High.card : ℝ) := by exact_mod_cast hhigh_ge
    linarith
  have hmul_eq : (1 - 1 / (n : ℝ)) * (N : ℝ) = (N : ℝ) - (N : ℝ) / (n : ℝ) := by ring
  linarith

/-- **Theorem 3 (Randomized Online Algorithms via Yao's Minimax, `main.tex:548-550`)**:
for every `n ≥ superBaseSize 8`, there exists an `n`-node tree `T` on `Fin n` such that for EVERY
randomized online algorithm `R : RandGraphAlg (Fin n) (n - 1)`, under uniformly random vertex
relabeling and edge arrival order (independent of `R`'s internal coins), `R` outputs an orientation
with maximum load at least `(1 / 24) * √(log n)` with probability at least `1 - 1 / n`. -/
theorem exists_tree_general_lower_bound_rand :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (T : SimpleGraph (Fin n)) (_ : Fintype T.edgeSet) (eEquiv : Fin (n - 1) ≃ T.edgeSet),
        T.IsTree ∧
        ∀ (R : RandGraphAlg (Fin n) (n - 1)),
          ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤
            ∑' A : DetGraphAlg (Fin n) (n - 1),
              R A *
                ((Nat.card {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)) //
                  (1 / 24 : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤
                    ((A.runOrientation eEquiv p.1 p.2).maxLoad : ℝ)} : ℝ≥0∞) /
                (Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))) : ℝ≥0∞)) := by
  obtain ⟨N₀, hdet⟩ := exists_tree_general_lower_bound
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨T, hFin, eEquiv, hTree, hA⟩ := hdet n hn
  refine ⟨T, hFin, eEquiv, hTree, fun R => ?_⟩
  have hpoint : ∀ A : DetGraphAlg (Fin n) (n - 1),
      ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤
        (Nat.card {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)) //
          (1 / 24 : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤
            ((A.runOrientation eEquiv p.1 p.2).maxLoad : ℝ)} : ℝ≥0∞) /
        (Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))) : ℝ≥0∞) := by
    intro A
    have h1 := hA A
    have hN_pos : (0 : ℝ) <
        (Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))) : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))))
    calc ENNReal.ofReal (1 - 1 / (n : ℝ))
        ≤ ENNReal.ofReal
            ((Nat.card {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)) //
              (1 / 24 : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤
                ((A.runOrientation eEquiv p.1 p.2).maxLoad : ℝ)} : ℝ) /
            (Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))) : ℝ)) :=
          ENNReal.ofReal_le_ofReal h1
      _ = _ := by
          rw [ENNReal.ofReal_div_of_pos hN_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  calc ENNReal.ofReal (1 - 1 / (n : ℝ))
      = (∑' A : DetGraphAlg (Fin n) (n - 1), R A) * ENNReal.ofReal (1 - 1 / (n : ℝ)) := by
        rw [R.tsum_coe, one_mul]
    _ = ∑' A : DetGraphAlg (Fin n) (n - 1), R A * ENNReal.ofReal (1 - 1 / (n : ℝ)) :=
        ENNReal.tsum_mul_right.symm
    _ ≤ _ := tsum_le_tsum fun A => mul_le_mul_of_nonneg_left (hpoint A) zero_le

/-- **Theorem 3 (Expected Maximum Load Lower Bound, `main.tex:548-550`)**:
for every `n ≥ superBaseSize 8`, there exists an `n`-node tree `T` on `Fin n` such that for EVERY
deterministic online algorithm `A`, the expected maximum load over uniformly random vertex
relabeling and edge arrival order is at least `(1 / 48) * √(log n)`. -/
theorem exists_tree_general_lower_bound_expectation :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (T : SimpleGraph (Fin n)) (_ : Fintype T.edgeSet) (eEquiv : Fin (n - 1) ≃ T.edgeSet),
        T.IsTree ∧
        ∀ (A : DetGraphAlg (Fin n) (n - 1)),
          (1 / 48 : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤
            (∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)),
              ((A.runOrientation eEquiv p.1 p.2).maxLoad : ℝ)) /
            (Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))) : ℝ) := by
  classical
  obtain ⟨N₀, hdet⟩ := exists_tree_general_lower_bound
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  obtain ⟨T, hFin, eEquiv, hTree, hA⟩ := hdet n (le_trans (le_max_left _ _) hn)
  refine ⟨T, hFin, eEquiv, hTree, fun A => ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hn)
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hn2
    linarith
  let N := Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)))
  let High := Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)) =>
    (1 / 24 : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤
      ((A.runOrientation eEquiv p.1 p.2).maxLoad : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))))
  have hA' := hA A
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hA'
  have hprob : (1 / 2 : ℝ) ≤ (High.card : ℝ) / (N : ℝ) := hhalf.trans hA'
  have hsum_ge : (High.card : ℝ) * ((1 / 24 : ℝ) * Real.sqrt (Real.log (n : ℝ))) ≤
      ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)),
        ((A.runOrientation eEquiv p.1 p.2).maxLoad : ℝ) := by
    calc (High.card : ℝ) * ((1 / 24 : ℝ) * Real.sqrt (Real.log (n : ℝ)))
        = ∑ _p ∈ High, ((1 / 24 : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ High, ((A.runOrientation eEquiv p.1 p.2).maxLoad : ℝ) :=
          Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
      _ ≤ ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)),
            ((A.runOrientation eEquiv p.1 p.2).maxLoad : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun p => Nat.cast_nonneg _
  rw [le_div_iff₀ hN_pos]
  have hsqrt_nn : 0 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_nonneg _
  have hcard_ge : (1 / 2 : ℝ) * (N : ℝ) ≤ (High.card : ℝ) := (le_div_iff₀ hN_pos).mp hprob
  calc ((1 / 48 : ℝ) * Real.sqrt (Real.log (n : ℝ))) * (N : ℝ)
      = ((1 / 2 : ℝ) * (N : ℝ)) * ((1 / 24 : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by ring
    _ ≤ (High.card : ℝ) * ((1 / 24 : ℝ) * Real.sqrt (Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_ge (by positivity)
    _ ≤ _ := hsum_ge

end

end Papers.arxiv_2405_07949
