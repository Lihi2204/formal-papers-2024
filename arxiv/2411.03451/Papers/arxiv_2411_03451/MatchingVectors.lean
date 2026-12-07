module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   "Redundancy Is All You Need (for CSP Sparsification)", arXiv:2411.03451 (v2),
   https://arxiv.org/abs/2411.03451. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2411_03451.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching Vector Ensembles, Lower Bounds, and Bipartite/Polynomial Lemmas for `3LIN*_G`

Formalization of §7.1–§7.4 (up to Lemmas 7.10–7.11) of `arXiv:2411.03451v2` (*Redundancy Is All
You Need (for CSP Sparsification)* by Joshua Brakensiek and Venkatesan Guruswami), proved under
standard Lean axioms.

## Main results

- `threeLin`, `threeLinStar`, `nrdCSP_threeLin_le`: linear non-redundancy upper bound
  `\mathrm{NRD}(\mathrm{3LIN}_G, n) \le n \lceil \log_2 |G| \rceil` for any finite abelian
  group `G`.
- `condNrdCSP_threeLinStar_le_sq`, `nrdCSP_threeLinStar_isBigO_sq` (§7.1, Proposition 7.4):
  `\mathrm{NRD}(\mathrm{3LIN}^*_G \mid \mathrm{3LIN}_G, n) \le n^2` and
  `\mathrm{NRD}(\mathrm{3LIN}^*_G, n) = O_G(n^2)`.
- `GEnsemble`, `maxGEnsembleSize`, `maxGEnsembleSize_eq_condNrdCSP` (§7.2, Definition 7.5 &
  Proposition 7.6): exact equivalence between `G`-ensembles on `n` vectors and
  `\mathrm{3LIN}_G`-conditional non-redundant instances of `\mathrm{3LIN}^*_G`.
- `exists_three_nonzero_add_eq_zero`, `pow_three_le_condNrdCSP_threeLinStar`,
  `nrdCSP_threeLinStar_lb`, `nrdCSP_threeLinStar_isBigO_lb` (§7.3, Lemma 7.7 & Theorem 7.8):
  `\Omega(n^{1.5})` lower bound for every finite abelian group `G` with `|G| \ge 3`.
- `card_gEnsemble_filter_subspace_le`, `card_gEnsemble_le_choose` (§7.4, Lemma 7.10):
  polynomial-method upper bound `\binom{\dim(U) + 2p - 2}{2p - 2}` for `\mathbb{F}_p`-ensembles.
- `exists_counterexample_ind_ub_card_one`, `card_zero_sum_triples_incident_le`,
  `card_zero_sum_triples_incident_le_six` (§7.4, Lemma 7.11): bipartite matching induction bound
  `3 |V| \log_2(2|V|)` for all `|V| \ge 1` and `6 |V| \log_2 |V|` for `|V| \ge 2`.

## Formalization Notes

- Lemma 7.11 (`arXiv:2411.03451v2`, line 1832): the bound `6 |V| \log_2 |V|`
  vanishes at `|V| = 1`, where `V = I = \{(1)\} \subseteq (\mathbb{Z}/3\mathbb{Z})^1` admits
  `(1, 1, 1)` (`exists_counterexample_ind_ub_card_one`). The proof establishes
  `3 |V| \log_2(2 |V|)` for all `|V| \ge 1` (`card_zero_sum_triples_incident_le`), implying
  `6 |V| \log_2 |V|` whenever `|V| \ge 2` (`card_zero_sum_triples_incident_le_six`).
-/

public section

namespace Papers.arxiv_2411_03451

open Finset
open scoped BigOperators

/-! ### Section 1: `3LIN_G`, `3LIN*_G`, and Linear/Quadratic Upper Bounds (§7.1) -/

section ThreeLinBasics

/-- The linear `3`-arity predicate `\mathrm{3LIN}_G = \{(x, y, z) \in G^3 : x + y + z = 0\}`
over an additive commutative group `G`. -/
@[expose] def threeLin (G : Type*) [AddCommGroup G] : Set (Fin 3 → G) := {x | x 0 + x 1 + x 2 = 0}

theorem threeLin_def (G : Type*) [AddCommGroup G] :
    threeLin G = {x : Fin 3 → G | x 0 + x 1 + x 2 = 0} := rfl

@[simp, grind =]
theorem mem_threeLin {G : Type*} [AddCommGroup G] {x : Fin 3 → G} :
    x ∈ threeLin G ↔ x 0 + x 1 + x 2 = 0 := Iff.rfl

/-- The punctured linear predicate `\mathrm{3LIN}^*_G = \mathrm{3LIN}_G \setminus \{(0, 0, 0)\}`
over an additive commutative group `G`. -/
@[expose] def threeLinStar (G : Type*) [AddCommGroup G] : Set (Fin 3 → G) := threeLin G \ {0}

theorem threeLinStar_def (G : Type*) [AddCommGroup G] :
    threeLinStar G = threeLin G \ {0} := rfl

@[simp, grind =]
theorem mem_threeLinStar {G : Type*} [AddCommGroup G] {x : Fin 3 → G} :
    x ∈ threeLinStar G ↔ x 0 + x 1 + x 2 = 0 ∧ x ≠ 0 := by
  simp [threeLinStar_def, Set.mem_singleton_iff]

theorem threeLinStar_subset_threeLin (G : Type*) [AddCommGroup G] :
    threeLinStar G ⊆ threeLin G := Set.sdiff_subset

/-- Solution set of an instance `Ψ` of `\mathrm{3LIN}_G` as an additive subgroup of `X → G`. -/
@[expose] def threeLinSolutionSubgroup {G X : Type*} [AddCommGroup G] (Ψ : Finset (Fin 3 → X)) :
    AddSubgroup (X → G) where
  carrier := satCSP (threeLin G) Ψ
  zero_mem' _ _ := by simp
  add_mem' {σ τ} hσ hτ y hy := by
    have h1 := hσ y hy; have h2 := hτ y hy
    simp only [mem_threeLin, Function.comp_apply, Pi.add_apply] at h1 h2 ⊢
    calc σ (y 0) + τ (y 0) + (σ (y 1) + τ (y 1)) + (σ (y 2) + τ (y 2))
        = (σ (y 0) + σ (y 1) + σ (y 2)) + (τ (y 0) + τ (y 1) + τ (y 2)) := by abel
      _ = 0 := by rw [h1, h2, zero_add]
  neg_mem' {σ} hσ y hy := by
    have h1 := hσ y hy
    simp only [mem_threeLin, Function.comp_apply, Pi.neg_apply] at h1 ⊢
    calc -(σ (y 0)) + -(σ (y 1)) + -(σ (y 2))
        = -(σ (y 0) + σ (y 1) + σ (y 2)) := by abel
      _ = 0 := by rw [h1, neg_zero]

@[simp]
theorem mem_threeLinSolutionSubgroup {G X : Type*} [AddCommGroup G]
    (Ψ : Finset (Fin 3 → X)) {σ : X → G} :
    σ ∈ threeLinSolutionSubgroup (G := G) Ψ ↔ σ ∈ satCSP (threeLin G) Ψ := Iff.rfl

theorem nrdCSP_le_clog_of_linear_embed {r : ℕ} {D H : Type*} [AddCommGroup H]
    [Fintype H] (Q : Set (Fin r → D)) (f : D → H) (c : Fin r → ℤ)
    (hQ : ∀ x : Fin r → D, x ∈ Q ↔ ∑ i : Fin r, c i • f (x i) = 0) (n : ℕ) :
    nrdCSP Q n ≤ n * Nat.clog 2 (Fintype.card H) := by
  classical
  let sol (Φ : Finset (Fin r → Fin n)) : AddSubgroup (Fin n → H) :=
    { carrier := {τ | ∀ y ∈ Φ, ∑ i : Fin r, c i • τ (y i) = 0}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun h₁ h₂ y hy ↦ by simp [smul_add, sum_add_distrib, h₁ y hy, h₂ y hy]
      neg_mem' := fun h y hy ↦ by simp [smul_neg, sum_neg_distrib, h y hy] }
  refine nrdCSP_le_iff.mpr fun Ψ hnr ↦ ?_
  have hstep : ∀ k : ℕ, ∀ Φ ⊆ Ψ, #Ψ = #Φ + k → 2 ^ k * Nat.card (sol Ψ) ≤ Nat.card (sol Φ) := by
    intro k; induction k with
    | zero => intro Φ hsub hcard; obtain rfl := eq_of_subset_of_card_le hsub (by omega); simp
    | succ k ih =>
      intro Φ hsub hcard
      obtain ⟨z, hzΨ, hzΦ⟩ := exists_mem_notMem_of_card_lt_card (show #Φ < #Ψ by omega)
      have hk := ih (insert z Φ) (insert_subset hzΨ hsub) (by rw [card_insert_of_notMem hzΦ]; omega)
      obtain ⟨σ, hnz, hall⟩ := hnr z hzΨ
      have hτΦ : f ∘ σ ∈ sol Φ :=
        fun y hy ↦ (hQ (σ ∘ y)).mp (hall y (hsub hy) fun he ↦ hzΦ (he ▸ hy))
      have hτz : f ∘ σ ∉ sol (insert z Φ) :=
        fun hm ↦ hnz ((hQ (σ ∘ z)).mpr (hm z (mem_insert_self z Φ)))
      have hle : sol (insert z Φ) ≤ sol Φ := fun _ h y hy ↦ h y (subset_insert z Φ hy)
      let K := (sol (insert z Φ)).addSubgroupOf (sol Φ)
      have hidx : 2 ≤ K.index := AddSubgroup.one_lt_index_of_ne_top fun htop ↦
        hτz (show (⟨f ∘ σ, hτΦ⟩ : sol Φ) ∈ K from htop ▸ AddSubgroup.mem_top _)
      have hK : Nat.card K = Nat.card (sol (insert z Φ)) := Nat.card_congr
        ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun y ↦ ⟨⟨y.1, hle y.2⟩, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      calc 2 ^ (k + 1) * Nat.card (sol Ψ) = 2 * (2 ^ k * Nat.card (sol Ψ)) := by ring
        _ ≤ 2 * Nat.card K := by rw [hK]; exact Nat.mul_le_mul_left 2 hk
        _ ≤ Nat.card K * K.index := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hidx
        _ = Nat.card (sol Φ) := AddSubgroup.card_mul_index K
  have hpow : 2 ^ #Ψ ≤ Nat.card (Fin n → H) := (Nat.le_mul_of_pos_right _ Nat.card_pos).trans
    ((hstep #Ψ ∅ (empty_subset Ψ) (by simp)).trans
      (Nat.card_le_card_of_injective _ Subtype.val_injective))
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at hpow
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hpow.trans
    ((Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) n).trans_eq
      (by rw [← pow_mul, mul_comm])))

/-- Linear non-redundancy upper bound `\mathrm{NRD}(\mathrm{3LIN}_G, n) \le`
`n \lceil \log_2 |G| \rceil` for any finite abelian group `G`. -/
theorem nrdCSP_threeLin_le (G : Type*) [AddCommGroup G] [Fintype G] (n : ℕ) :
    nrdCSP (threeLin G) n ≤ n * Nat.clog 2 (Fintype.card G) :=
  nrdCSP_le_clog_of_linear_embed (threeLin G) id (fun _ ↦ 1)
    (fun x ↦ by simp [mem_threeLin, Fin.sum_univ_three, add_assoc]) n

/-- Proposition 7.4: conditional non-redundancy of
`\mathrm{3LIN}^*_G` given `\mathrm{3LIN}_G` on `n` variables is at most `n^2`. -/
theorem condNrdCSP_threeLinStar_le_sq (G : Type*) [AddCommGroup G] (n : ℕ) :
    condNrdCSP (threeLinStar G) (threeLin G) n ≤ n ^ 2 := by
  refine condNrdCSP_le_iff.mpr fun Ψ hnr ↦ ?_
  have hinj : (Ψ : Set (Fin 3 → Fin n)).InjOn fun y : Fin 3 → Fin n ↦ (y 0, y 1) :=
    fun y hy y' hy' hproj ↦ by
      by_contra hne; obtain ⟨σ, ⟨hyL, hyN⟩, hall⟩ := hnr y hy
      have hy'S := hall y' hy' (Ne.symm hne)
      have hy0 : σ ∘ y = 0 := by
        rw [mem_threeLinStar] at hyN; by_contra h0; exact hyN ⟨hyL, h0⟩
      have hs0 : σ (y' 0) = 0 := by
        rw [show y' 0 = y 0 from (congr_arg Prod.fst hproj).symm]; exact congr_fun hy0 0
      have hs1 : σ (y' 1) = 0 := by
        rw [show y' 1 = y 1 from (congr_arg Prod.snd hproj).symm]; exact congr_fun hy0 1
      have hs2 : σ (y' 2) = 0 := by
        have hL := (mem_threeLinStar.mp hy'S).1
        change σ (y' 0) + σ (y' 1) + σ (y' 2) = 0 at hL; rwa [hs0, hs1, zero_add, zero_add] at hL
      exact (mem_threeLinStar.mp hy'S).2 (funext fun i ↦ by fin_cases i <;> assumption)
  simpa [sq] using card_le_card_of_injOn (fun y : Fin 3 → Fin n ↦ (y 0, y 1))
    (fun _ _ ↦ mem_univ _) hinj

/-- Proposition 7.4: `\mathrm{NRD}(\mathrm{3LIN}^*_G, n)` is
`O_G(n^2)` for every finite abelian group `G`. -/
theorem nrdCSP_threeLinStar_isBigO_sq (G : Type*) [AddCommGroup G] [Finite G] :
    (fun n : ℕ ↦ (nrdCSP (threeLinStar G) n : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ 2 := by
  have := Fintype.ofFinite G
  refine Asymptotics.IsBigO.of_bound ((Nat.clog 2 (Fintype.card G) : ℝ) + 1)
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have htri : (nrdCSP (threeLinStar G) n : ℝ) ≤
      (n : ℝ) ^ 2 + (n : ℝ) * (Nat.clog 2 (Fintype.card G) : ℝ) := by
    exact_mod_cast (condNrdCSP_le_nrdCSP_and_add (threeLinStar_subset_threeLin G) n).2.trans
      (Nat.add_le_add (condNrdCSP_threeLinStar_le_sq G n) (nrdCSP_threeLin_le G n))
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hmul : (n : ℝ) * (Nat.clog 2 (Fintype.card G) : ℝ) ≤
      (n : ℝ) ^ 2 * (Nat.clog 2 (Fintype.card G) : ℝ) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]; linarith

end ThreeLinBasics

/-! ### Section 2: `G`-Ensembles and the `\Omega(n^{1.5})` Lower Bound (§7.2–§7.3) -/

section GEnsembles

/-- Definition 7.5: a `G`-ensemble in dimension `d` consists of
a finite set of vectors `V \subseteq G^d`, a finite set of zero-sum triples `E \subseteq V^3`,
and homomorphisms `\phi_e : G^d \to+ G` for each `e \in E` vanishing on `e' \in E` iff
`e = e'`. -/
structure GEnsemble (G : Type*) [AddCommGroup G] (d : ℕ) where
  /-- Ambient vector set `V \subseteq G^d`. -/
  V : Finset (Fin d → G)
  /-- Triple edge set `E \subseteq V^3`. -/
  E : Finset (Fin 3 → (Fin d → G))
  /-- Every edge has all three endpoints in `V`. -/
  edges_in_V : ∀ e ∈ E, ∀ i : Fin 3, e i ∈ V
  /-- Every edge sums to zero coordinatewise. -/
  sum_eq_zero : ∀ e ∈ E, e 0 + e 1 + e 2 = 0
  /-- Distinguishing group homomorphisms `\phi_e : G^d \to+ G`. -/
  φ : (Fin 3 → (Fin d → G)) → ((Fin d → G) →+ G)
  /-- `\phi_e` annihilates every component of `e'` iff `e = e'`. -/
  zero_iff : ∀ e ∈ E, ∀ e' ∈ E, (∀ i : Fin 3, φ e (e' i) = 0) ↔ e = e'

/-- Maximum size `|E|` of a `G`-ensemble with `|V| = n` across all ambient dimensions `d`. -/
@[expose] noncomputable def maxGEnsembleSize (G : Type*) [AddCommGroup G] (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (d : ℕ) (E : GEnsemble G d), #E.V = n ∧ #E.E = k}

theorem maxGEnsembleSize_def (G : Type*) [AddCommGroup G] (n : ℕ) :
    maxGEnsembleSize G n =
      sSup {k : ℕ | ∃ (d : ℕ) (E : GEnsemble G d), #E.V = n ∧ #E.E = k} := rfl

private lemma bddAbove_gEnsembleSize_set (G : Type*) [AddCommGroup G] (n : ℕ) :
    BddAbove {k : ℕ | ∃ (d : ℕ) (E : GEnsemble G d), #E.V = n ∧ #E.E = k} := by
  classical
  refine ⟨n ^ 3, fun _ ⟨d, E, hV, hE⟩ ↦ hE ▸ hV ▸ ?_⟩
  have hsub : E.E ⊆ Finset.univ.image (fun f : Fin 3 → E.V ↦ fun i ↦ (f i).1) := fun e he ↦
    Finset.mem_image.mpr ⟨fun i ↦ ⟨e i, E.edges_in_V e he i⟩, Finset.mem_univ _, rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

theorem GEnsemble.card_le_maxGEnsembleSize {G : Type*} [AddCommGroup G] {d n : ℕ}
    (E : GEnsemble G d) (hV : #E.V = n) : #E.E ≤ maxGEnsembleSize G n :=
  le_csSup (bddAbove_gEnsembleSize_set G n) ⟨d, E, hV, rfl⟩

/-- Every `G`-ensemble has `#E.E ≤ condNrdCSP (threeLinStar G) (threeLin G) #E.V`. -/
theorem GEnsemble.card_le_condNrdCSP {G : Type*} [AddCommGroup G] {d : ℕ} (E : GEnsemble G d) :
    #E.E ≤ condNrdCSP (threeLinStar G) (threeLin G) #E.V := by
  classical
  let proj : E.E → (Fin 3 → E.V) := fun e i ↦ ⟨e.1 i, E.edges_in_V e.1 e.2 i⟩
  have hinj : Function.Injective proj := fun _ _ h ↦
    Subtype.ext (funext fun i ↦ congr_arg Subtype.val (congr_fun h i))
  have hnr : IsCondNonRedundantCSP (threeLinStar G) (threeLin G) (Finset.univ.image proj) := by
    intro y hy; obtain ⟨⟨e, he⟩, -, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨fun v ↦ E.φ e v.1, ⟨?_, fun hmem ↦ ?_⟩, fun y' hy' hne ↦ ?_⟩
    · simp [proj, mem_threeLin, Function.comp_def, ← map_add, E.sum_eq_zero e he]
    · exact (mem_threeLinStar.mp hmem).2 (funext fun i ↦ (E.zero_iff e he e he).mpr rfl i)
    · obtain ⟨⟨e', he'⟩, -, rfl⟩ := Finset.mem_image.mp hy'
      rw [mem_threeLinStar]
      refine ⟨?_, fun hz ↦ hne (congr_arg proj (Subtype.ext
        ((E.zero_iff e he e' he').mp fun i ↦ congr_fun hz i).symm))⟩
      simp [proj, ← map_add, E.sum_eq_zero e' he']
  simpa [card_image_of_injective _ hinj, Fintype.card_coe] using hnr.card_le_condNrdCSP

theorem exists_threeLin_ensemble_of_condNrd {G : Type*} [AddCommGroup G] [Finite G]
    {P Q : Set (Fin 3 → G)} (hP : P ⊆ threeLinStar G)
    (hQP : Q \ P ⊆ threeLin G \ threeLinStar G) {n : ℕ} (Ψ : Finset (Fin 3 → Fin n))
    (hnr : IsCondNonRedundantCSP P Q Ψ) :
    ∃ (d : ℕ) (E : GEnsemble G d), #E.V ≤ n ∧ #E.E = #Ψ ∧
      ∀ e ∈ E.E, ∀ e' ∈ E.E, e ≠ e' → (fun i ↦ E.φ e' (e i)) ∈ P := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let H := threeLinSolutionSubgroup (G := G) Ψ
  let d := Nat.card H
  have eH : Fin d ≃ H := (Fintype.equivFinOfCardEq (by simp [d, Nat.card_eq_fintype_card])).symm
  let v : Fin n → (Fin d → G) := fun x i ↦ (eH i).1 x
  choose σ hσ_self hσ_other using fun y (hy : y ∈ Ψ) ↦ hnr y hy
  have hσ_mem : ∀ y (hy : y ∈ Ψ), σ y hy ∈ H := fun y hy y' hy' ↦ by
    by_cases heq : y' = y
    · exact heq ▸ (hQP (hσ_self y hy)).1
    · exact threeLinStar_subset_threeLin G (hP (hσ_other y hy y' hy' heq))
  have hσ_zero : ∀ y (hy : y ∈ Ψ), σ y hy ∘ y = 0 := fun y hy ↦ by
    have h0 := hQP (hσ_self y hy); rw [threeLinStar_def, Set.mem_sdiff] at h0
    by_contra hnz; exact h0.2 ⟨h0.1, Set.mem_singleton_iff.not.mpr hnz⟩
  let mkEdge : (Fin 3 → Fin n) → (Fin 3 → (Fin d → G)) := fun y i ↦ v (y i)
  have hmkEdge_inj : (Ψ : Set (Fin 3 → Fin n)).InjOn mkEdge := fun y hy y' hy' heq ↦ by
    by_contra hne
    refine (mem_threeLinStar.mp (hP (hσ_other y hy y' hy' (Ne.symm hne)))).2 (funext fun i ↦ ?_)
    let idx := eH.symm ⟨σ y hy, hσ_mem y hy⟩
    have hi := congr_fun (congr_fun heq i) idx
    have hidx : (eH idx).1 = σ y hy := congr_arg Subtype.val (eH.apply_symm_apply _)
    change (eH idx).1 (y i) = (eH idx).1 (y' i) at hi
    rw [hidx] at hi; exact hi.symm.trans (congr_fun (hσ_zero y hy) i)
  let E_set : Finset (Fin 3 → (Fin d → G)) := Ψ.image mkEdge
  let φ_fn : (Fin 3 → (Fin d → G)) → ((Fin d → G) →+ G) := fun e ↦
    if he : e ∈ E_set then
      let hsp := mem_image.mp he
      AddMonoidHom.mk' (fun g ↦ g (eH.symm ⟨σ hsp.choose hsp.choose_spec.1, hσ_mem _ _⟩))
        fun _ _ ↦ rfl
    else 0
  have hφ_eval : ∀ {e} (he : e ∈ E_set) x, φ_fn e (v x) =
      σ (mem_image.mp he).choose (mem_image.mp he).choose_spec.1 x := fun he x ↦ by
    dsimp only [φ_fn]; rw [dite_eq_left_of_eq_true (eq_true he)]
    exact congr_fun (congr_arg Subtype.val (eH.apply_symm_apply _)) x
  let ens : GEnsemble G d :=
    { V := univ.image v, E := E_set
      edges_in_V := fun e he i ↦ let ⟨y, _, hy⟩ := mem_image.mp he; hy ▸
        mem_image_of_mem v (mem_univ (y i))
      sum_eq_zero := fun e he ↦ by
        obtain ⟨y, hy, rfl⟩ := mem_image.mp he; ext k
        simpa [mkEdge, v, mem_threeLin] using (eH k).2 y hy
      φ := φ_fn
      zero_iff := fun e he e' he' ↦ by
        have hsp := (mem_image.mp he).choose_spec
        obtain ⟨y', hy', rfl⟩ := mem_image.mp he'
        refine ⟨fun hz ↦ ?_, fun hEq i ↦ ?_⟩
        · have hy'_eq : y' = (mem_image.mp he).choose := by
            by_contra hne
            exact (mem_threeLinStar.mp (hP (hσ_other _ hsp.1 y' hy' hne))).2
              (funext fun i ↦ by simpa [mkEdge, hφ_eval he] using hz i)
          rw [hy'_eq, hsp.2]
        · rw [hmkEdge_inj hy' hsp.1 (hEq.symm.trans hsp.2.symm)]
          dsimp only [mkEdge]; rw [hφ_eval he]; exact congr_fun (hσ_zero _ hsp.1) i }
  refine ⟨d, ens, card_image_le.trans (by simp), card_image_of_injOn hmkEdge_inj,
    fun e he e' he' hne ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := mem_image.mp he; have hsp' := (mem_image.mp he').choose_spec
  rw [show (fun i ↦ ens.φ e' (mkEdge y i)) = σ _ hsp'.1 ∘ y from
    funext fun i ↦ hφ_eval he' (y i)]
  exact hσ_other _ hsp'.1 y hy fun h ↦ hne (h ▸ hsp'.2)

/-- Proposition 7.6: the maximum size of a `G`-ensemble on `n`
vectors equals `\mathrm{NRD}(\mathrm{3LIN}^*_G \mid \mathrm{3LIN}_G, n)` whenever `G` has order
at least `2` (so `G^d` contains at least `n` vectors for sufficiently large `d`). -/
theorem maxGEnsembleSize_eq_condNrdCSP (G : Type*) [AddCommGroup G] [Finite G]
    (hG : 2 ≤ Nat.card G) (n : ℕ) :
    maxGEnsembleSize G n = condNrdCSP (threeLinStar G) (threeLin G) n := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hG_nt : Nontrivial G := by
    rw [Nat.card_eq_fintype_card] at hG; exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨g₀, hg₀⟩ := exists_ne (0 : G)
  have hne : {k : ℕ | ∃ (d : ℕ) (E : GEnsemble G d), #E.V = n ∧ #E.E = k}.Nonempty := by
    let v : Fin n → (Fin n → G) := fun j k ↦ if k = j then g₀ else 0
    have hv : Function.Injective v := fun j₁ j₂ h ↦ by
      by_contra hne_j
      have hj : g₀ = 0 := by simpa [v, hne_j] using congr_fun h j₁
      exact hg₀ hj
    refine ⟨0, n, ⟨univ.image v, ∅, ?_, ?_, fun _ ↦ 0, ?_⟩, ?_, card_empty⟩
    · intro _ he; exact absurd he (notMem_empty _)
    · intro _ he; exact absurd he (notMem_empty _)
    · intro _ he; exact absurd he (notMem_empty _)
    · rw [card_image_of_injective _ hv, card_univ, Fintype.card_fin]
  have hle : maxGEnsembleSize G n ≤ condNrdCSP (threeLinStar G) (threeLin G) n := by
    rw [maxGEnsembleSize_def, csSup_le_iff (bddAbove_gEnsembleSize_set G n) hne]
    rintro _ ⟨d, E, rfl, rfl⟩; exact E.card_le_condNrdCSP
  refine le_antisymm hle ?_
  obtain ⟨Ψ, hnr, hcard⟩ :=
    le_condNrdCSP_iff.mp (le_refl (condNrdCSP (threeLinStar G) (threeLin G) n))
  obtain ⟨d₀, E₀, hV_le, hE_eq, _⟩ :=
    exists_threeLin_ensemble_of_condNrd (P := threeLinStar G) (Q := threeLin G)
      Set.Subset.rfl Set.Subset.rfl Ψ hnr
  let pad := n - #E₀.V; let d := d₀ + pad
  let embed : (Fin d₀ → G) →+ (Fin d → G) :=
    AddMonoidHom.mk' (fun u k ↦ if hk : k.1 < d₀ then u ⟨k.1, hk⟩ else 0) fun u v ↦ by
      ext k; by_cases hk : k.1 < d₀ <;> simp [hk]
  have hembed_inj : Function.Injective embed := fun u v huv ↦ funext fun i ↦ by
    simpa [embed, i.2] using congr_fun huv ⟨i.1, Nat.lt_add_right pad i.2⟩
  let proj : (Fin d → G) →+ (Fin d₀ → G) :=
    AddMonoidHom.mk' (fun g i ↦ g ⟨i.1, Nat.lt_add_right pad i.2⟩) fun _ _ ↦ rfl
  have hproj_embed : ∀ u, proj (embed u) = u := fun u ↦ funext fun i ↦ by simp [proj, embed, i.2]
  let padVec : Fin pad → (Fin d → G) := fun j k ↦ if k.1 = d₀ + j.1 then g₀ else 0
  have hpadVec_inj : Function.Injective padVec := fun j₁ j₂ h ↦ Fin.ext (by
    by_contra hne; have hk := congr_fun h ⟨d₀ + j₁.1, Nat.add_lt_add_left j₁.2 d₀⟩
    simp only [padVec, ↓reduceIte, show d₀ + j₁.1 ≠ d₀ + j₂.1 by omega] at hk; exact hg₀ hk)
  have hdisj : Disjoint (E₀.V.image embed) (univ.image padVec) := disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨u, -, rfl⟩ := mem_image.mp h1; obtain ⟨j, -, hj⟩ := mem_image.mp h2
    have hk := congr_fun hj ⟨d₀ + j.1, Nat.add_lt_add_left j.2 d₀⟩
    simp only [embed, AddMonoidHom.mk'_apply, padVec, show ¬(d₀ + j.1 < d₀) by omega,
      ↓reduceDIte, ↓reduceIte] at hk; exact hg₀ hk
  have hV_card : #(E₀.V.image embed ∪ univ.image padVec) = n := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ hembed_inj,
      card_image_of_injective _ hpadVec_inj, card_univ, Fintype.card_fin]; omega
  let mkE : (Fin 3 → (Fin d₀ → G)) → (Fin 3 → (Fin d → G)) := fun e i ↦ embed (e i)
  have hmkE_inj : Function.Injective mkE := fun _ _ h ↦ funext fun i ↦
    hembed_inj (congr_fun h i)
  let E_pad := E₀.E.image mkE
  let φ_pad : (Fin 3 → (Fin d → G)) → ((Fin d → G) →+ G) := fun e ↦
    if he : e ∈ E_pad then (E₀.φ (Classical.choose (mem_image.mp he))).comp proj else 0
  let ens : GEnsemble G d :=
    { V := E₀.V.image embed ∪ univ.image padVec, E := E_pad
      edges_in_V := fun e he i ↦ let ⟨e₀, he₀, hEq⟩ := mem_image.mp he
        hEq ▸ mem_union_left _ (mem_image_of_mem embed (E₀.edges_in_V e₀ he₀ i))
      sum_eq_zero := fun e he ↦ by
        obtain ⟨e₀, he₀, rfl⟩ := mem_image.mp he; simp [mkE, ← map_add, E₀.sum_eq_zero e₀ he₀]
      φ := φ_pad
      zero_iff := fun e he e' he' ↦ by
        have hsp := (mem_image.mp he).choose_spec; obtain ⟨e₀', he₀', rfl⟩ := mem_image.mp he'
        have hφ_ev : ∀ u, φ_pad e (embed u) = E₀.φ (Classical.choose (mem_image.mp he)) u :=
          fun u ↦ by
            dsimp only [φ_pad]; rw [dite_eq_left_of_eq_true (eq_true he)]; simp [hproj_embed]
        refine ⟨fun hz ↦ ?_, fun hEq i ↦ ?_⟩
        · have hEq₀ := (E₀.zero_iff _ hsp.1 e₀' he₀').mp fun i ↦ by simpa [mkE, hφ_ev] using hz i
          rw [← hsp.2, hEq₀]
        · have hz₀ := (E₀.zero_iff _ hsp.1 _ hsp.1).mpr rfl i
          rw [← hsp.2] at hEq; obtain rfl := hmkE_inj hEq
          simpa [mkE, hφ_ev] using hz₀ }
  exact hcard.trans (hE_eq ▸ (card_image_of_injective E₀.E hmkE_inj) ▸
    ens.card_le_maxGEnsembleSize hV_card)

/-- Lemma 7.7: every finite abelian group `G` of order at least `3`
contains three nonzero elements summing to `0`. -/
theorem exists_three_nonzero_add_eq_zero (G : Type*) [AddCommGroup G] [Finite G]
    (hG : 3 ≤ Nat.card G) :
    ∃ g₁ g₂ g₃ : G, g₁ ≠ 0 ∧ g₂ ≠ 0 ∧ g₃ ≠ 0 ∧ g₁ + g₂ + g₃ = 0 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  by_cases hord : ∃ g : G, g ≠ 0 ∧ 3 ≤ addOrderOf g
  · obtain ⟨g, hg0, _⟩ := hord
    have h2g0 : 2 • g ≠ 0 := fun h2 ↦ by
      have := Nat.le_of_dvd (by decide) (addOrderOf_dvd_of_nsmul_eq_zero h2)
      have := addOrderOf_pos g; omega
    exact ⟨g, g, -(2 • g), hg0, hg0, neg_ne_zero.mpr h2g0, by rw [two_nsmul]; abel⟩
  · push Not at hord
    have h2 : ∀ g : G, 2 • g = 0 := fun g ↦ by
      by_cases hg0 : g = 0; · simp [hg0]
      · have := Nat.lt_succ_iff.mp (hord g hg0); have := addOrderOf_pos g
        have hne1 : addOrderOf g ≠ 1 := fun h1 ↦ hg0 (AddMonoid.addOrderOf_eq_one_iff.mp h1)
        rw [← show addOrderOf g = 2 by omega, addOrderOf_nsmul_eq_zero]
    have hcard_s : 1 < #(Finset.univ.erase (0 : G)) := by
      rw [card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card]; omega
    obtain ⟨g₁, hg₁, g₂, hg₂, hne⟩ := one_lt_card.mp hcard_s
    have hg₃0 : g₁ + g₂ ≠ 0 := fun hsum ↦ hne (by
      have hsub := h2 g₂; rw [two_nsmul] at hsub
      rw [show g₁ = g₁ + (g₂ + g₂) by rw [hsub, add_zero], ← add_assoc, hsum, zero_add])
    exact ⟨g₁, g₂, g₁ + g₂, (mem_erase.mp hg₁).1, (mem_erase.mp hg₂).1, hg₃0,
      (two_nsmul (g₁ + g₂)).symm ▸ h2 (g₁ + g₂)⟩

private lemma condNrdCSP_mono_vars {r : ℕ} {D : Type*} [Nonempty D] (P Q : Set (Fin r → D))
    {m n : ℕ} (hmn : m ≤ n) : condNrdCSP P Q m ≤ condNrdCSP P Q n := by
  refine condNrdCSP_le_iff.mpr fun Ψ hnr ↦ ?_
  let emb : Fin m ↪ Fin n := Fin.castLEEmb hmn
  have hinj' : Function.Injective (fun y : Fin r → Fin m ↦ fun i ↦ emb (y i)) :=
    fun _ _ h ↦ funext fun i ↦ emb.injective (congr_fun h i)
  have hnr' : IsCondNonRedundantCSP P Q (Ψ.image fun y i ↦ emb (y i)) := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz; obtain ⟨σ, hself, hother⟩ := hnr y hy
    classical
    let σ' : Fin n → D := fun x ↦ if hx : x.1 < m then σ ⟨x.1, hx⟩ else Classical.arbitrary D
    have hcomp : ∀ y' : Fin r → Fin m, σ' ∘ (fun i ↦ emb (y' i)) = σ ∘ y' :=
      fun y' ↦ funext fun i ↦ by simp [σ', emb]
    refine ⟨σ', hcomp y ▸ hself, fun z' hz' hne ↦ ?_⟩
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hz'
    exact hcomp y' ▸ hother y' hy' fun hEq ↦ hne (hEq ▸ rfl)
  exact (card_image_of_injective Ψ hinj') ▸ le_condNrdCSP_iff.mpr ⟨_, hnr', le_rfl⟩

/-- Explicit `G`-ensemble lower bound (Theorem 7.8):
`\lfloor \sqrt{n / 3} \rfloor^3 \le \mathrm{NRD}(\mathrm{3LIN}^*_G \mid \mathrm{3LIN}_G, n)`
for every finite abelian group `G` of order at least `3`. -/
theorem pow_three_le_condNrdCSP_threeLinStar (G : Type*) [AddCommGroup G] [Finite G]
    (hG : 3 ≤ Nat.card G) (n : ℕ) :
    (Nat.sqrt (n / 3)) ^ 3 ≤ condNrdCSP (threeLinStar G) (threeLin G) n := by
  classical
  let t := Nat.sqrt (n / 3)
  by_cases ht0 : t = 0
  · simp [t, ht0]
  have h3t2 : 3 * t ^ 2 ≤ n := by
    have : t ^ 2 ≤ n / 3 := by simpa [sq] using Nat.sqrt_le' (n / 3)
    omega
  obtain ⟨g₁, g₂, g₃, hg₁, hg₂, hg₃, hsum⟩ := exists_three_nonzero_add_eq_zero G hG
  let d := 3 * t + 2
  let i1 : Fin t → Fin d := fun a ↦ ⟨a.1, by omega⟩
  let i2 : Fin t → Fin d := fun a ↦ ⟨t + a.1, by omega⟩
  let i3 : Fin t → Fin d := fun a ↦ ⟨2 * t + a.1, by omega⟩
  let j1 : Fin d := ⟨3 * t, by omega⟩; let j2 : Fin d := ⟨3 * t + 1, by omega⟩
  let s1 := Pi.single (M := fun _ : Fin d ↦ G)
  let u : Fin t × Fin t → (Fin d → G) := fun p ↦ s1 (i1 p.1) g₁ + s1 (i2 p.2) g₂ + s1 j1 g₃
  let v : Fin t × Fin t → (Fin d → G) := fun p ↦ -s1 (i2 p.1) g₂ - s1 (i3 p.2) g₃ - s1 j2 g₁
  let w : Fin t × Fin t → (Fin d → G) :=
    fun p ↦ -s1 (i1 p.1) g₁ + s1 (i3 p.2) g₃ - s1 j1 g₃ + s1 j2 g₁
  let mkE : Fin t × Fin t × Fin t → (Fin 3 → (Fin d → G)) := fun p ↦
    ![u (p.1, p.2.1), v (p.2.1, p.2.2), w (p.1, p.2.2)]
  let evalSum (p : Fin t × Fin t × Fin t) : (Fin d → G) →+ G := AddMonoidHom.mk'
    (fun z ↦ z (i1 p.1) + z (i2 p.2.1) + z (i3 p.2.2) + z j1 + z j2)
    (fun _ _ ↦ by simp only [Pi.add_apply]; abel)
  have hpi : ∀ (p : Fin t × Fin t × Fin t) (k : Fin d) (c : G),
      evalSum p (s1 k c) = (if k = i1 p.1 then c else 0) + (if k = i2 p.2.1 then c else 0) +
        (if k = i3 p.2.2 then c else 0) + (if k = j1 then c else 0) +
        (if k = j2 then c else 0) := fun p k c ↦ by
    simp only [evalSum, AddMonoidHom.mk'_apply, s1, Pi.single_apply, @eq_comm _ _ k]
  have hdisj : ∀ a b c a' b' c' : Fin t,
      i1 a' ≠ i2 b ∧ i1 a' ≠ i3 c ∧ i1 a' ≠ j1 ∧ i1 a' ≠ j2 ∧
      i2 b' ≠ i1 a ∧ i2 b' ≠ i3 c ∧ i2 b' ≠ j1 ∧ i2 b' ≠ j2 ∧
      i3 c' ≠ i1 a ∧ i3 c' ≠ i2 b ∧ i3 c' ≠ j1 ∧ i3 c' ≠ j2 ∧
      j1 ≠ i1 a ∧ j1 ≠ i2 b ∧ j1 ≠ i3 c ∧ j1 ≠ j2 ∧
      j2 ≠ i1 a ∧ j2 ≠ i2 b ∧ j2 ≠ i3 c ∧ j2 ≠ j1 := fun a b c a' b' c' ↦ by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro h <;> have hv := congr_arg Fin.val h <;>
      simp only [i1, i2, i3, j1, j2] at hv <;> omega
  have hi_inj : Function.Injective i1 ∧ Function.Injective i2 ∧ Function.Injective i3 :=
    ⟨fun _ _ h ↦ Fin.ext (by simpa [i1] using congr_arg Fin.val h),
     fun _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; simp only [i2] at this; omega),
     fun _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; simp only [i3] at this; omega)⟩
  have hu_zero : ∀ p a' b', evalSum p (u (a', b')) = 0 ↔ a' = p.1 ∧ b' = p.2.1 :=
    fun ⟨a, b, c⟩ a' b' ↦ by
      have huv : evalSum (a, b, c) (u (a', b')) =
          (if a' = a then g₁ else 0) + (if b' = b then g₂ else 0) + g₃ := by
        simp only [u, map_add, hpi, hdisj a b c a' b' c, hi_inj.1.eq_iff, hi_inj.2.1.eq_iff,
          ↓reduceIte, add_zero, zero_add]
      rw [huv]; by_cases ha : a' = a <;> by_cases hb : b' = b <;> simp only [ha, hb, ↓reduceIte]
      · simp [hsum]
      · simp only [add_zero, true_and, iff_false]; exact fun h0 ↦ hg₂ (by
          rw [show g₂ = (g₁ + g₂ + g₃) - (g₁ + g₃) by abel, hsum, h0, sub_self])
      · simp only [zero_add, false_and, iff_false]; exact fun h0 ↦ hg₁ (by
          rw [show g₁ = (g₁ + g₂ + g₃) - (g₂ + g₃) by abel, hsum, h0, sub_self])
      · simp [hg₃]
  have hv_zero : ∀ p b' c', evalSum p (v (b', c')) = 0 ↔ b' = p.2.1 ∧ c' = p.2.2 :=
    fun ⟨a, b, c⟩ b' c' ↦ by
      have hvv : evalSum (a, b, c) (v (b', c')) =
          -(if b' = b then g₂ else 0) - (if c' = c then g₃ else 0) - g₁ := by
        simp only [v, map_sub, map_neg, hpi, hdisj a b c a b' c', hi_inj.2.1.eq_iff,
          hi_inj.2.2.eq_iff, ↓reduceIte, add_zero, zero_add]
      rw [hvv]; by_cases hb : b' = b <;> by_cases hc : c' = c <;> simp only [hb, hc, ↓reduceIte]
      · simp only [true_and, iff_true]
        rw [show -g₂ - g₃ - g₁ = -(g₁ + g₂ + g₃) by abel, hsum, neg_zero]
      · simp only [sub_zero, true_and, iff_false]; exact fun h0 ↦ hg₃ (by
          rw [show g₃ = (g₁ + g₂ + g₃) + (-g₂ - g₁) by abel, hsum, h0, add_zero])
      · simp only [neg_zero, false_and, iff_false]; exact fun h0 ↦ hg₂ (by
          rw [show g₂ = (g₁ + g₂ + g₃) + (0 - g₃ - g₁) by abel, hsum, h0, add_zero])
      · simp only [neg_zero, sub_zero, false_and, iff_false]
        exact fun h0 ↦ hg₁ (neg_eq_zero.mp (zero_sub g₁ ▸ h0))
  have hmkE_inj : Function.Injective mkE := fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h ↦ by
    have h0 : evalSum (a₁, b₁, c₁) (u (a₂, b₂)) = 0 := by
      change evalSum (a₁, b₁, c₁) (mkE (a₂, b₂, c₂) 0) = 0; rw [← congr_fun h 0]
      exact (hu_zero (a₁, b₁, c₁) a₁ b₁).mpr ⟨rfl, rfl⟩
    have h1 : evalSum (a₁, b₁, c₁) (v (b₂, c₂)) = 0 := by
      change evalSum (a₁, b₁, c₁) (mkE (a₂, b₂, c₂) 1) = 0; rw [← congr_fun h 1]
      exact (hv_zero (a₁, b₁, c₁) b₁ c₁).mpr ⟨rfl, rfl⟩
    obtain ⟨ha, hb⟩ := (hu_zero (a₁, b₁, c₁) a₂ b₂).mp h0
    rw [hb] at h1; obtain ⟨_, hc⟩ := (hv_zero (a₁, b₁, c₁) b₁ c₂).mp h1
    exact Prod.ext ha.symm (Prod.ext hb.symm hc.symm)
  let V_base := (univ.image u) ∪ (univ.image v) ∪ (univ.image w)
  have hV_base_card : #V_base ≤ n := (card_union_le _ _).trans
    ((Nat.add_le_add_right (card_union_le _ _) _).trans (by
      have h1 : #(univ.image u) ≤ t ^ 2 := card_image_le.trans (by simp [sq])
      have h2 : #(univ.image v) ≤ t ^ 2 := card_image_le.trans (by simp [sq])
      have h3 : #(univ.image w) ≤ t ^ 2 := card_image_le.trans (by simp [sq])
      omega))
  let E : Finset (Fin 3 → (Fin d → G)) := univ.image mkE
  let φ_fn : (Fin 3 → (Fin d → G)) → ((Fin d → G) →+ G) := fun e ↦
    if he : e ∈ E then evalSum (Classical.choose (mem_image.mp he)) else 0
  let ens : GEnsemble G d :=
    { V := V_base, E := E
      edges_in_V := fun e he k ↦ by
        obtain ⟨⟨a, b, c⟩, -, rfl⟩ := mem_image.mp he; fin_cases k
        · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem u (mem_univ (a, b))))
        · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem v (mem_univ (b, c))))
        · exact mem_union_right _ (mem_image_of_mem w (mem_univ (a, c)))
      sum_eq_zero := fun e he ↦ by
        obtain ⟨⟨a, b, c⟩, -, rfl⟩ := mem_image.mp he; ext k
        change u (a, b) k + v (b, c) k + w (a, c) k = 0
        simp only [u, v, w, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; abel
      φ := φ_fn
      zero_iff := fun e he e' he' ↦ by
        have hspec := Classical.choose_spec (mem_image.mp he)
        rcases hCp : Classical.choose (mem_image.mp he) with ⟨a, b, c⟩
        have he_eq : mkE (a, b, c) = e := hCp ▸ hspec.2
        obtain ⟨⟨a', b', c'⟩, -, rfl⟩ := mem_image.mp he'
        have hφ_eval : ∀ z, φ_fn e z = evalSum (a, b, c) z := fun z ↦ by
          dsimp only [φ_fn]; rw [dite_eq_left_of_eq_true (eq_true he), hCp]
        refine ⟨fun hz ↦ ?_, fun hEq k ↦ ?_⟩
        · obtain ⟨ha', hb'⟩ : a' = a ∧ b' = b :=
            (hu_zero (a, b, c) a' b').mp (by simpa [hφ_eval, mkE] using hz 0)
          have hz1 : evalSum (a, b, c) (v (b', c')) = 0 := by
            simpa [hφ_eval, mkE] using hz 1
          rw [hb'] at hz1
          obtain ⟨_, hc'⟩ := (hv_zero (a, b, c) b c').mp hz1
          rw [ha', hb', hc', he_eq]
        · obtain ⟨rfl, rfl, rfl⟩ : a' = a ∧ b' = b ∧ c' = c := by
            simpa [Prod.ext_iff] using hmkE_inj (hEq.symm.trans he_eq.symm)
          fin_cases k
          · simp [hφ_eval, mkE, (hu_zero (a', b', c') a' b').mpr ⟨rfl, rfl⟩]
          · simp [hφ_eval, mkE, (hv_zero (a', b', c') b' c').mpr ⟨rfl, rfl⟩]
          · change φ_fn e (w (a', c')) = 0
            have hsum_w : evalSum (a', b', c') (w (a', c')) =
                -(evalSum (a', b', c') (u (a', b')) + evalSum (a', b', c') (v (b', c'))) := by
              simp only [evalSum, AddMonoidHom.mk'_apply, u, v, w, Pi.add_apply, Pi.sub_apply,
                Pi.neg_apply]; abel
            rw [hφ_eval, hsum_w, (hu_zero (a', b', c') a' b').mpr ⟨rfl, rfl⟩,
              (hv_zero (a', b', c') b' c').mpr ⟨rfl, rfl⟩, add_zero, neg_zero] }
  have hE_card : #ens.E = t ^ 3 := by
    rw [card_image_of_injective _ hmkE_inj, card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin]; ring
  exact hE_card ▸ ens.card_le_condNrdCSP.trans
    (condNrdCSP_mono_vars (threeLinStar G) (threeLin G) hV_base_card)

/-- Theorem 7.8: `\mathrm{NRD}(\mathrm{3LIN}^*_G, n)` is at least
`\lfloor \sqrt{n / 3} \rfloor^3` for every finite abelian group `G` of order at least `3`. -/
theorem nrdCSP_threeLinStar_lb (G : Type*) [AddCommGroup G] [Finite G]
    (hG : 3 ≤ Nat.card G) (n : ℕ) :
    (Nat.sqrt (n / 3)) ^ 3 ≤ nrdCSP (threeLinStar G) n :=
  (pow_three_le_condNrdCSP_threeLinStar G hG n).trans
    (condNrdCSP_le_nrdCSP_and_add (threeLinStar_subset_threeLin G) n).1

/-- Asymptotic form of Theorem 7.8:
`n^{1.5} = O(\mathrm{NRD}(\mathrm{3LIN}^*_G \mid \mathrm{3LIN}_G, n))` for every finite abelian
group `G` of order at least `3`. -/
theorem condNrdCSP_threeLinStar_isBigO_lb (G : Type*) [AddCommGroup G] [Finite G]
    (hG : 3 ≤ Nat.card G) :
    (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ)) =O[Filter.atTop]
      fun n ↦ (condNrdCSP (threeLinStar G) (threeLin G) n : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 42 (Filter.eventually_atTop.mpr ⟨12, fun n hn ↦ ?_⟩)
  have h1 : 1 ≤ Nat.sqrt (n / 3) := Nat.sqrt_pos.mpr (by omega)
  have hsq_lt : n / 3 < (Nat.sqrt (n / 3) + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (n / 3)
  have hreal_sq : (n : ℝ) ≤ 12 * (Nat.sqrt (n / 3) : ℝ) ^ 2 := by
    have : n / 3 < (2 * Nat.sqrt (n / 3)) ^ 2 := hsq_lt.trans_le (Nat.pow_le_pow_left (by omega) 2)
    have : n ≤ 3 * (n / 3) + 2 := by omega
    exact_mod_cast (by nlinarith : n ≤ 12 * (Nat.sqrt (n / 3)) ^ 2)
  have ht_nonneg : (0 : ℝ) ≤ Nat.sqrt (n / 3) := Nat.cast_nonneg _
  have h12 := Real.rpow_le_rpow (Nat.cast_nonneg n) hreal_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hpow3 : ((Nat.sqrt (n / 3) : ℝ) ^ 2) ^ (3 / 2 : ℝ) = (Nat.sqrt (n / 3) : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht_nonneg,
      show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h12_42 : (12 : ℝ) ^ (3 / 2 : ℝ) ≤ 42 := by
    rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_mul (by norm_num), show (3 / 2 : ℝ) * 2 = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]; norm_num
  rw [Real.mul_rpow (by norm_num) (sq_nonneg _), hpow3] at h12
  have hlb : ((Nat.sqrt (n / 3) : ℝ) ^ 3) ≤ (condNrdCSP (threeLinStar G) (threeLin G) n : ℝ) := by
    exact_mod_cast pow_three_le_condNrdCSP_threeLinStar G hG n
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), Real.norm_natCast]
  linarith [mul_le_mul_of_nonneg_right h12_42 (pow_nonneg ht_nonneg 3)]

/-- Asymptotic form of Theorem 7.8:
`n^{1.5} = O(\mathrm{NRD}(\mathrm{3LIN}^*_G, n))` for every finite abelian group `G` of order
at least `3`. -/
theorem nrdCSP_threeLinStar_isBigO_lb (G : Type*) [AddCommGroup G] [Finite G]
    (hG : 3 ≤ Nat.card G) :
    (fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ)) =O[Filter.atTop]
      fun n ↦ (nrdCSP (threeLinStar G) n : ℝ) := by
  refine (condNrdCSP_threeLinStar_isBigO_lb G hG).trans (Asymptotics.IsBigO.of_bound' ?_)
  refine Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast (condNrdCSP_le_nrdCSP_and_add (threeLinStar_subset_threeLin G) n).1

end GEnsembles

/-! ### Section 3: Polynomial Method and Bipartite Matching Induction (§7.4, Lemmas 7.10–7.11) -/

section SubspaceAndMatchingBounds

private lemma finrank_restrictTotalDegree_eq_choose (F : Type*) [Field F] (k D : ℕ) :
    Module.finrank F (MvPolynomial.restrictTotalDegree (Fin k) F D) = Nat.choose (k + D) D := by
  let b := MvPolynomial.basisRestrictSupport F {s : Fin k →₀ ℕ | (s.sum fun _ e ↦ e) ≤ D}
  change Module.finrank F
    (MvPolynomial.restrictSupport F {s : Fin k →₀ ℕ | (s.sum fun _ e ↦ e) ≤ D}) = _
  rw [Module.finrank_eq_nat_card_basis b]
  have hsum : ∀ s : Fin k →₀ ℕ, (∑ i : Fin k, s i) = s.sum fun _ e ↦ e := fun s ↦
    (sum_subset (subset_univ _) fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi).symm
  let eqv : {s : Fin k →₀ ℕ | (s.sum fun _ e ↦ e) ≤ D} ≃ Sym (Option (Fin k)) D :=
    { toFun := fun ⟨s, hs⟩ ↦ (Sym.equivNatSumOfFintype (Option (Fin k)) D).symm
        ⟨fun o ↦ match o with | none => D - s.sum (fun _ e ↦ e) | some i => s i, by
          rw [Fintype.sum_option]; change (D - s.sum fun _ e ↦ e) + ∑ i, s i = D
          rw [hsum]; have hle : s.sum (fun _ e ↦ e) ≤ D := hs; omega⟩
      invFun := fun sym ↦
        let f := (Sym.equivNatSumOfFintype (Option (Fin k)) D) sym
        let g := Finsupp.onFinset univ (fun i ↦ f.1 (some i)) (fun _ _ ↦ mem_univ _)
        ⟨g, by have hg : g.sum (fun _ e ↦ e) = ∑ i, f.1 (some i) := by
                 rw [← hsum g]; simp [g, Finsupp.onFinset_apply]
               have htot := f.2; rw [Fintype.sum_option] at htot; change g.sum _ ≤ D; omega⟩
      left_inv := fun ⟨s, _⟩ ↦ by ext i; simp [Finsupp.onFinset_apply]
      right_inv := fun sym ↦ by
        apply (Sym.equivNatSumOfFintype (Option (Fin k)) D).injective; apply Subtype.ext; ext o
        rcases o with _ | i
        · simp only [Equiv.apply_symm_apply]
          let f := (Sym.equivNatSumOfFintype (Option (Fin k)) D) sym
          have htot := f.2; rw [Fintype.sum_option] at htot
          have hg : (Finsupp.onFinset univ (fun j ↦ f.1 (some j)) (fun _ _ ↦ mem_univ _)).sum
              (fun _ e ↦ e) = ∑ j, f.1 (some j) := by rw [← hsum]; simp [Finsupp.onFinset_apply]
          change D - (Finsupp.onFinset univ _ _).sum (fun _ e ↦ e) = f.1 none; rw [hg]; omega
        · simp [Finsupp.onFinset_apply] }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose,
    Fintype.card_option, Fintype.card_fin, show k + 1 + D - 1 = k + D by omega]

private lemma card_le_choose_of_poly_delta {α F : Type*} [Field F] [DecidableEq α]
    (S : Finset α) (k D : ℕ) (P : α → MvPolynomial (Fin k) F) (z : α → (Fin k → F))
    (hdeg : ∀ a ∈ S, (P a).totalDegree ≤ D)
    (hdelta : ∀ a ∈ S, ∀ b ∈ S, MvPolynomial.eval (z b) (P a) = if a = b then 1 else 0) :
    #S ≤ Nat.choose (k + D) D := by
  let V := MvPolynomial.restrictTotalDegree (Fin k) F D
  have hlin : LinearIndependent F
      (fun a : S ↦ (⟨P a.1, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
        (hdeg a.1 a.2)⟩ : V)) := by
    rw [Fintype.linearIndependent_iff]; intro c hsum b
    have heval := congr_arg (fun q : V ↦ MvPolynomial.eval (z b.1) q.1) hsum
    simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.eval_sum, ZeroMemClass.coe_zero,
      Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      map_zero] at heval
    have hsingle : ∑ a : S, c a * MvPolynomial.eval (z b.1) (P a.1) = c b := by
      rw [sum_eq_single b (fun a _ hab ↦ by
        simp [hdelta a.1 a.2 b.1 b.2, Subtype.coe_ne_coe.mpr hab])
        (fun hm ↦ absurd (mem_univ b) hm)]
      simp [hdelta b.1 b.2 b.1 b.2]
    rwa [← hsingle]
  rw [← finrank_restrictTotalDegree_eq_choose F k D]
  simpa [Fintype.card_coe] using hlin.fintype_card_le_finrank

theorem card_subspace_le_choose_of_poly {p d : ℕ} [Fact (Nat.Prime p)]
    (U : Submodule (ZMod p) (Fin d → ZMod p)) (S : Finset (Fin 3 → (Fin d → ZMod p)))
    (φ : (Fin 3 → (Fin d → ZMod p)) → ((Fin d → ZMod p) →+ ZMod p))
    (D : ℕ) (hU : ∀ e ∈ S, ∀ i : Fin 3, e i ∈ U)
    (Q : (Fin 3 → (Fin d → ZMod p)) → (Fin 3 → ZMod p) → ZMod p)
    (poly : (Fin 3 → (Fin d → ZMod p)) →
      (Fin 3 → MvPolynomial (Fin (Module.finrank (ZMod p) U)) (ZMod p)) →
      MvPolynomial (Fin (Module.finrank (ZMod p) U)) (ZMod p))
    (hQ_eval : ∀ e ∈ S, ∀ f : Fin 3 → MvPolynomial (Fin (Module.finrank (ZMod p) U)) (ZMod p),
      ∀ z : Fin (Module.finrank (ZMod p) U) → ZMod p,
        MvPolynomial.eval z (poly e f) = Q e (fun i ↦ MvPolynomial.eval z (f i)))
    (hpoly_deg : ∀ e ∈ S, ∀ f : Fin 3 → MvPolynomial (Fin (Module.finrank (ZMod p) U)) (ZMod p),
      (∀ i, (f i).totalDegree ≤ 1) → (poly e f).totalDegree ≤ D)
    (hdelta : ∀ e ∈ S, ∀ e' ∈ S, Q e (fun i ↦ φ e' (e i)) = if e = e' then 1 else 0) :
    #S ≤ Nat.choose (Module.finrank (ZMod p) U + D) D := by
  classical
  let k := Module.finrank (ZMod p) U
  let bDual : Module.Basis (Fin k) (ZMod p) (Module.Dual (ZMod p) U) :=
    Module.finBasisOfFinrankEq (ZMod p) (Module.Dual (ZMod p) U) Subspace.dual_finrank_eq
  let u_coord (u : Fin d → ZMod p) (i : Fin k) : ZMod p :=
    if hu : u ∈ U then (bDual i) ⟨u, hu⟩ else 0
  let φ_coord (e : Fin 3 → (Fin d → ZMod p)) : Fin k → ZMod p :=
    bDual.repr (((φ e).toZModLinearMap p).comp U.subtype)
  have hpair : ∀ e {u} (hu : u ∈ U), ∑ i : Fin k, u_coord u i * φ_coord e i = φ e u := by
    intro e u hu
    let ψ : Module.Dual (ZMod p) U := ((φ e).toZModLinearMap p).comp U.subtype
    have happ := congr_arg (fun f : Module.Dual (ZMod p) U ↦ f ⟨u, hu⟩) (bDual.sum_repr ψ)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at happ
    exact (sum_congr rfl fun i _ ↦ by simp [u_coord, hu, φ_coord, mul_comm, ψ]).trans happ
  let linPoly (c : Fin k → ZMod p) : MvPolynomial (Fin k) (ZMod p) :=
    ∑ r : Fin k, MvPolynomial.C (c r) * MvPolynomial.X r
  refine card_le_choose_of_poly_delta S k D (fun e ↦ poly e (fun i ↦ linPoly (u_coord (e i))))
    φ_coord (fun e he ↦ hpoly_deg e he _ fun i ↦ MvPolynomial.totalDegree_finsetSum_le fun r _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]))
    fun e he e' he' ↦ ?_
  rw [hQ_eval e he _ (φ_coord e')]
  rw [show (fun i ↦ MvPolynomial.eval (φ_coord e') (linPoly (u_coord (e i)))) =
    fun i ↦ φ e' (e i) from funext fun i ↦ by simp [linPoly, hpair e' (hU e he i)]]
  exact hdelta e he e' he'

theorem card_gEnsemble_filter_subspace_le_aux {p d : ℕ} [Fact (Nat.Prime p)]
    (E : GEnsemble (ZMod p) d) (U : Submodule (ZMod p) (Fin d → ZMod p))
    (S : Finset (Fin 3 → (Fin d → ZMod p)))
    (hmemS : ∀ e, e ∈ S → e ∈ E.E ∧ ∀ i : Fin 3, e i ∈ U) :
    #S ≤ Nat.choose (Module.finrank (ZMod p) U + (2 * p - 2)) (2 * p - 2) := by
  have hp_ge2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hp1_pos : p - 1 ≠ 0 := by omega
  refine card_subspace_le_choose_of_poly U S E.φ (2 * p - 2) (fun e he ↦ (hmemS e he).2)
    (fun _ a ↦ (1 - a 0 ^ (p - 1)) * (1 - a 1 ^ (p - 1)))
    (fun _ f ↦ (1 - (f 0) ^ (p - 1)) * (1 - (f 1) ^ (p - 1)))
    (fun _ _ f z ↦ by simp) (fun _ _ f hf ↦ ?_) fun e he e' he' ↦ ?_
  · have hd : ∀ q : MvPolynomial (Fin (Module.finrank (ZMod p) U)) (ZMod p), q.totalDegree ≤ 1 →
        (1 - q ^ (p - 1)).totalDegree ≤ p - 1 := fun q hq ↦
      (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hq).trans (by simp))))
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.le_trans (Nat.add_le_add (hd _ (hf 0)) (hd _ (hf 1))) (by omega))
  · have heE := (hmemS e he).1; have he'E := (hmemS e' he').1
    by_cases hEq : e = e'
    · subst hEq
      simp [(E.zero_iff e heE e heE).mpr rfl 0, (E.zero_iff e heE e heE).mpr rfl 1, hp1_pos]
    · have h01 : E.φ e' (e 0) ≠ 0 ∨ E.φ e' (e 1) ≠ 0 := by
        by_contra hboth; push Not at hboth
        refine hEq ((E.zero_iff e' he'E e heE).mp fun i ↦ ?_).symm
        fin_cases i
        · exact hboth.1
        · exact hboth.2
        · have hsum : E.φ e' (e 0) + E.φ e' (e 1) + E.φ e' (e 2) = 0 := by
            rw [← map_add, ← map_add, E.sum_eq_zero e heE, map_zero]
          rw [hboth.1, hboth.2, zero_add, zero_add] at hsum; exact hsum
      rcases h01 with h0 | h1 <;> simp [ZMod.pow_card_sub_one_eq_one, *]

/-- Lemma 7.10: for a prime `p`, any `\mathbb{Z}/p\mathbb{Z}`-
ensemble `E` in `(\mathbb{Z}/p\mathbb{Z})^d`, and any subspace `U \le (\mathbb{Z}/p\mathbb{Z})^d`,
the number of triples in `E \cap U^3` is at most `\binom{\dim(U) + 2p - 2}{2p - 2}`. -/
theorem card_gEnsemble_filter_subspace_le {p d : ℕ} [Fact (Nat.Prime p)]
    (E : GEnsemble (ZMod p) d) (U : Submodule (ZMod p) (Fin d → ZMod p))
    [hdec : DecidablePred fun e : Fin 3 → (Fin d → ZMod p) ↦ ∀ i : Fin 3, e i ∈ U] :
    #(E.E.filter fun e ↦ ∀ i : Fin 3, e i ∈ U) ≤
      Nat.choose (Module.finrank (ZMod p) U + (2 * p - 2)) (2 * p - 2) := by
  convert card_gEnsemble_filter_subspace_le_aux E U
    (E.E.filter fun e ↦ ∀ i : Fin 3, e i ∈ U) fun _ hx ↦ mem_filter.mp hx

/-- Lemma 7.10 (`lem:dimU-upper-bound`, span specialization):
`|E| \le \binom{\dim(\mathrm{span}(V)) + 2p - 2}{2p - 2}` for any `\mathbb{Z}/p\mathbb{Z}`-
ensemble `E`. -/
theorem card_gEnsemble_le_choose {p d : ℕ} [Fact (Nat.Prime p)] (E : GEnsemble (ZMod p) d) :
    #E.E ≤ Nat.choose
      (Module.finrank (ZMod p) (Submodule.span (ZMod p) (E.V : Set (Fin d → ZMod p))) +
        (2 * p - 2)) (2 * p - 2) :=
  card_gEnsemble_filter_subspace_le_aux E
    (Submodule.span (ZMod p) (E.V : Set (Fin d → ZMod p))) E.E
    fun _ he ↦ ⟨he, fun i ↦ Submodule.subset_span (E.edges_in_V _ he i)⟩

/-- Counterexample showing `6 |V| \log_2 |V|` fails at `|V| = 1` in Lemma 7.11
(`lem:ind-ub`, `arXiv:2411.03451v2` line 1832): over `\mathbb{Z}/3\mathbb{Z}`,
`V = I = \{(1)\}` has one zero-sum triple `(1, 1, 1)` incident to `I`, while
`6 |V| \log_2 |V| = 0`. -/
theorem exists_counterexample_ind_ub_card_one :
    ∃ (d : ℕ) (V I : Finset (Fin d → ZMod 3)),
      I ⊆ V ∧ #V = 1 ∧ LinearIndependent (ZMod 3) (fun v : I ↦ (v.1 : Fin d → ZMod 3)) ∧
      (6 : ℝ) * (#V : ℝ) * Real.logb 2 (#V : ℝ) <
        (#((V ×ˢ V ×ˢ V).filter fun t ↦
          t.1 + t.2.1 + t.2.2 = 0 ∧ (t.1 ∈ I ∨ t.2.1 ∈ I ∨ t.2.2 ∈ I)) : ℝ) := by
  let v₀ : Fin 1 → ZMod 3 := fun _ ↦ 1
  refine ⟨1, {v₀}, {v₀}, Subset.rfl, card_singleton v₀, ?_, ?_⟩
  · rw [linearIndependent_unique_iff]; intro h; have := congr_fun h 0; simp [v₀] at this
  · have hsum : v₀ + v₀ + v₀ = 0 := by ext i; change (1 : ZMod 3) + 1 + 1 = 0; decide
    have hsub : (({v₀} ×ˢ ({v₀} ×ˢ {v₀}) :
        Finset ((Fin 1 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3))).filter fun t ↦
        t.1 + t.2.1 + t.2.2 = 0 ∧ (t.1 ∈ ({v₀} : Finset _) ∨ t.2.1 ∈ ({v₀} : Finset _) ∨
          t.2.2 ∈ ({v₀} : Finset _))) = {(v₀, v₀, v₀)} := by
      ext t; simp only [mem_filter, mem_product, mem_singleton]
      exact ⟨fun ⟨⟨h1, h2, h3⟩, _⟩ ↦ Prod.ext h1 (Prod.ext h2 h3),
        fun ht ↦ ht ▸ ⟨⟨rfl, rfl, rfl⟩, hsum, Or.inl rfl⟩⟩
    rw [hsub, card_singleton, card_singleton, Nat.cast_one, Real.logb_one, mul_zero]; norm_num

private lemma bipartite_component_step_ineq (k : ℕ) (a : Fin k → ℕ)
    (hk : 1 ≤ k) (ha_pos : ∀ j, 1 ≤ a j) (e_new : ℕ) (he1 : 2 * e_new ≤ ∑ j, a j)
    (he2 : ∀ j₀, e_new ≤ ∑ j, if j = j₀ then 0 else a j) :
    (e_new : ℝ) + ∑ j, (1 / 2 : ℝ) * (a j : ℝ) * Real.logb 2 (a j : ℝ) ≤
      (1 / 2 : ℝ) * (∑ j, (a j : ℝ)) * Real.logb 2 (∑ j, (a j : ℝ)) := by
  let S : ℝ := ∑ j, (a j : ℝ)
  have hS_eq : S = ((∑ j, a j : ℕ) : ℝ) := by simp [S]
  have hS_pos : 0 < S := lt_of_lt_of_le (by positivity)
    ((Nat.one_le_cast.mpr (ha_pos ⟨0, hk⟩)).trans
      (single_le_sum (fun j _ ↦ Nat.cast_nonneg (a j)) (mem_univ (⟨0, hk⟩ : Fin k))))
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨j₀, _, hj₀_max⟩ := exists_max_image univ a ⟨⟨0, hk⟩, mem_univ _⟩
  by_cases hhalf : 2 * a j₀ ≤ ∑ j, a j
  · have hterm : ∀ j ∈ univ, (1 / 2 : ℝ) * (a j : ℝ) * Real.logb 2 (a j : ℝ) ≤
        (1 / 2 : ℝ) * (a j : ℝ) * (Real.logb 2 S - 1) := fun j _ ↦ by
      have haj_pos : (0 : ℝ) < a j := Nat.cast_pos.mpr (ha_pos j)
      have h2aj : 2 * (a j : ℝ) ≤ S := hS_eq ▸ by
        exact_mod_cast (Nat.mul_le_mul_left 2 (hj₀_max j (mem_univ j))).trans hhalf
      have hmul := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) h2aj
      rw [Real.logb_mul (by norm_num) haj_pos.ne', Real.logb_self_eq_one (by norm_num)] at hmul
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hsum1 : ∑ j, (1 / 2 : ℝ) * (a j : ℝ) * Real.logb 2 (a j : ℝ) ≤
        (1 / 2 : ℝ) * S * Real.logb 2 S - (1 / 2 : ℝ) * S :=
      (sum_le_sum hterm).trans_eq (by rw [← sum_mul, ← mul_sum]; simp only [S]; ring)
    have he1R : (e_new : ℝ) ≤ (1 / 2 : ℝ) * S := by
      have : (2 : ℝ) * (e_new : ℝ) ≤ S := hS_eq ▸ by exact_mod_cast he1
      linarith
    linarith
  · have hgt : ∑ j, a j < 2 * a j₀ := Nat.lt_of_not_ge hhalf
    let r : ℕ := (∑ j, a j) - a j₀
    have ha0_le : a j₀ ≤ ∑ j, a j := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ _)
    have hr_le : 2 * r ≤ ∑ j, a j := by omega
    have hr_er : ∑ j ∈ univ.erase j₀, a j = r := by
      have := add_sum_erase univ a (mem_univ j₀); omega
    have he2' : (e_new : ℝ) ≤ (r : ℝ) := by
      have hsplit : (∑ j, if j = j₀ then 0 else a j) = r := by
        rw [← add_sum_erase univ _ (mem_univ j₀),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
        exact (sum_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun h ↦
          absurd h (mem_erase.mp hj).1).trans hr_er
      exact_mod_cast (he2 j₀).trans_eq hsplit
    let x : ℝ := (r : ℝ) / S
    have hx1 : x ≤ 1 / 2 := by
      rw [div_le_iff₀ hS_pos]; have : (2 : ℝ) * (r : ℝ) ≤ S := hS_eq ▸ by exact_mod_cast hr_le
      linarith
    have h1x : 1 - x = (a j₀ : ℝ) / S := by
      have : (a j₀ : ℝ) + (r : ℝ) = S := hS_eq ▸ by exact_mod_cast (by omega : a j₀ + r = ∑ j, a j)
      simp only [x]; field_simp [hS_pos.ne']; linarith
    have hj0_pos : (0 : ℝ) < a j₀ := Nat.cast_pos.mpr (ha_pos j₀)
    have hsum_ge : (a j₀ : ℝ) * (Real.logb 2 S - Real.logb 2 (a j₀ : ℝ)) +
        (r : ℝ) * (Real.logb 2 S - Real.logb 2 (r : ℝ)) ≤
        ∑ j, (a j : ℝ) * (Real.logb 2 S - Real.logb 2 (a j : ℝ)) := by
      rw [← add_sum_erase univ (fun j ↦ (a j : ℝ) * (Real.logb 2 S - Real.logb 2 (a j : ℝ)))
        (mem_univ j₀), add_le_add_iff_left, show (r : ℝ) * (Real.logb 2 S - Real.logb 2 (r : ℝ)) =
        ∑ j ∈ univ.erase j₀, (a j : ℝ) * (Real.logb 2 S - Real.logb 2 (r : ℝ)) by
          rw [← sum_mul]; congr 1; exact_mod_cast hr_er.symm]
      refine sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hj_le : (a j : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast (single_le_sum (fun _ _ ↦ Nat.zero_le _) hj).trans_eq hr_er
      linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (Nat.cast_pos.mpr (ha_pos j)) hj_le]
    have hent : (2 : ℝ) * (r : ℝ) ≤ (a j₀ : ℝ) * (Real.logb 2 S - Real.logb 2 (a j₀ : ℝ)) +
        (r : ℝ) * (Real.logb 2 S - Real.logb 2 (r : ℝ)) := by
      by_cases hr0 : r = 0
      · have hleS : (a j₀ : ℝ) ≤ S := hS_eq ▸ by exact_mod_cast ha0_le
        simpa [hr0] using mul_nonneg hj0_pos.le
          (sub_nonneg.mpr (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hj0_pos hleS))
      · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
        have hbin_eq : Real.binEntropy x * S / Real.log 2 =
            (a j₀ : ℝ) * (Real.logb 2 S - Real.logb 2 (a j₀ : ℝ)) +
              (r : ℝ) * (Real.logb 2 S - Real.logb 2 (r : ℝ)) := by
          rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
          simp only [Real.negMulLog_def, h1x, x, Real.logb,
            Real.log_div hr_pos.ne' hS_pos.ne', Real.log_div hj0_pos.ne' hS_pos.ne']
          field_simp [hS_pos.ne', hlog_pos.ne']; ring
        have hconv := Real.strictConcave_binEntropy.concaveOn.2 (Set.left_mem_Icc.mpr zero_le_one)
          (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
          (show (0 : ℝ) ≤ 1 - 2 * x by linarith) (show (0 : ℝ) ≤ 2 * x by positivity) (by linarith)
        rw [show (1 - 2 * x) • (0 : ℝ) + (2 * x) • (1 / 2 : ℝ) = x by simp only [smul_eq_mul]; ring,
          Real.binEntropy_zero, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
          show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv] at hconv
        rw [show (2 : ℝ) * (r : ℝ) = (2 * Real.log 2 * x) * S / Real.log 2 by
          simp only [x]; field_simp [hS_pos.ne', hlog_pos.ne'], ← hbin_eq]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hS_pos.le) hlog_pos.le
    have hcalc : (1 / 2 : ℝ) * S * Real.logb 2 S -
        ∑ j, (1 / 2 : ℝ) * (a j : ℝ) * Real.logb 2 (a j : ℝ) =
        (1 / 2 : ℝ) * ∑ j, (a j : ℝ) * (Real.logb 2 S - Real.logb 2 (a j : ℝ)) := by
      simp only [S, sum_mul, mul_sum, mul_sub, sum_sub_distrib]
      congr 1 <;> refine sum_congr rfl fun j _ ↦ by ring
    linarith

private def prefG {K : Type*} [Field K] {d : ℕ} (V I : Finset (Fin d → K))
    (e : Fin #I ≃ I) (m : ℕ) : SimpleGraph (Bool × V) where
  Adj a b := a.1 ≠ b.1 ∧ ∃ i : Fin #I, i.1 < m ∧ a.2.1 + b.2.1 = -(e i).1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨i, hi, hs⟩ := h.2; ⟨i, hi, (add_comm _ _).trans hs⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private noncomputable def prefCompVerts {K : Type*} [Field K] {d : ℕ} {V I : Finset (Fin d → K)}
    {e : Fin #I ≃ I} {m : ℕ} (C : (prefG V I e m).ConnectedComponent) : Finset (Bool × V) := by
  classical exact univ.filter fun v ↦ v ∈ C.supp

private noncomputable def prefCompEdges {K : Type*} [Field K] {d : ℕ} {V I : Finset (Fin d → K)}
    {e : Fin #I ≃ I} {m : ℕ} (C : (prefG V I e m).ConnectedComponent) :
    Finset (Sym2 (Bool × V)) := by
  classical exact univ.filter fun ed ↦ ed ∈ (prefG V I e m).edgeSet ∧ ∀ v ∈ ed, v ∈ C.supp

private lemma prefG_walk_span {K : Type*} [Field K] {d : ℕ} (V I : Finset (Fin d → K))
    (e : Fin #I ≃ I) (m : ℕ) {a b : Bool × V} (w : (prefG V I e m).Walk a b) :
    (a.1 = b.1 → a.2.1 - b.2.1 ∈
      Submodule.span K (Set.range fun j : {i : Fin #I // i.1 < m} ↦ (e j.1).1)) ∧
    (a.1 ≠ b.1 → a.2.1 + b.2.1 ∈
      Submodule.span K (Set.range fun j : {i : Fin #I // i.1 < m} ↦ (e j.1).1)) := by
  induction w with
  | nil => exact ⟨fun _ ↦ by rw [sub_self]; exact Submodule.zero_mem _, fun h ↦ absurd rfl h⟩
  | @cons u v z hadj _ ih =>
    obtain ⟨huv, i, hi, hsum⟩ := hadj
    have huv_mem : u.2.1 + v.2.1 ∈
        Submodule.span K (Set.range fun j : {i : Fin #I // i.1 < m} ↦ (e j.1).1) :=
      hsum ▸ Submodule.neg_mem _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    have hflip : ∀ b₁ b₂ b₃ : Bool, b₁ ≠ b₂ → (b₁ = b₃ ↔ b₂ ≠ b₃) := by decide
    refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
    · rw [show u.2.1 - z.2.1 = (u.2.1 + v.2.1) - (v.2.1 + z.2.1) by abel]
      exact Submodule.sub_mem _ huv_mem (ih.2 ((hflip u.1 v.1 z.1 huv).mp hb))
    · rw [show u.2.1 + z.2.1 = (u.2.1 + v.2.1) - (v.2.1 - z.2.1) by abel]
      exact Submodule.sub_mem _ huv_mem (ih.1 (not_not.mp ((hflip u.1 v.1 z.1 huv).not.mp hb)))

private lemma prefCompEdges_disj {K : Type*} [Field K] {d : ℕ} {V I : Finset (Fin d → K)}
    {e : Fin #I ≃ I} {m : ℕ} (S : Finset (prefG V I e m).ConnectedComponent) :
    (S : Set (prefG V I e m).ConnectedComponent).PairwiseDisjoint prefCompEdges := by
  intro c₁ _ c₂ _ hne; rw [Function.onFun, disjoint_left]; intro ed he1 he2
  induction ed using Sym2.ind with
  | _ a _ =>
    simp only [prefCompEdges, mem_filter] at he1 he2
    have ha1 := he1.2.2 a (by simp); have ha2 := he2.2.2 a (by simp)
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha1 ha2; exact hne (ha1.symm.trans ha2)

private lemma prefG_comp_bound {K : Type*} [Field K] {d : ℕ} (V I : Finset (Fin d → K))
    (e : Fin #I ≃ I) (hI : LinearIndependent K (fun v : I ↦ (v.1 : Fin d → K)))
    (m : ℕ) (hm : m ≤ #I) (C : (prefG V I e m).ConnectedComponent) :
    (#(prefCompEdges C) : ℝ) ≤
      (1 / 2 : ℝ) * (#(prefCompVerts C) : ℝ) * Real.logb 2 (#(prefCompVerts C) : ℝ) := by
  classical
  have hmv : ∀ {m'} {C' : (prefG V I e m').ConnectedComponent} {v},
      v ∈ prefCompVerts C' ↔ (prefG V I e m').connectedComponentMk v = C' := by
    intro m' C' v; simp [prefCompVerts, SimpleGraph.ConnectedComponent.mem_supp_iff]
  have hme : ∀ {m'} {C' : (prefG V I e m').ConnectedComponent} {ed},
      ed ∈ prefCompEdges C' ↔ ed ∈ (prefG V I e m').edgeSet ∧ ∀ v ∈ ed, v ∈ C'.supp := by
    intro m' C' ed; simp [prefCompEdges]
  induction m with
  | zero =>
    have hE0 : prefCompEdges C = ∅ := by
      ext ed; rw [hme, iff_false_right (notMem_empty _), not_and]
      induction ed using Sym2.ind with
      | _ _ _ => intro h _; obtain ⟨_, _, hi, _⟩ := (SimpleGraph.mem_edgeSet _).mp h; omega
    obtain ⟨v, hv⟩ := C.exists_rep
    have hC1 : prefCompVerts C = {v} := by
      ext w; rw [hmv, mem_singleton]; refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hv⟩
      obtain ⟨wlk⟩ := SimpleGraph.ConnectedComponent.eq.mp (hv.trans hw.symm)
      cases wlk with | nil => rfl | cons hadj _ => obtain ⟨_, _, hi, _⟩ := hadj; omega
    rw [hE0, hC1]; simp
  | succ m ih =>
    have hm_lt : m < #I := hm; let idx : Fin #I := ⟨m, hm_lt⟩
    let S_C := prefCompVerts C; let comps := S_C.image (prefG V I e m).connectedComponentMk
    have hcomps_ne : comps.Nonempty :=
      let ⟨v, hv⟩ := C.exists_rep; ⟨_, mem_image_of_mem _ (hmv.mpr hv)⟩
    have hle_m : prefG V I e m ≤ prefG V I e (m + 1) := fun _ _ ⟨hab, i, hi, hs⟩ ↦
      ⟨hab, i, Nat.lt_succ_of_lt hi, hs⟩
    have hcomp_sub : ∀ c ∈ comps, prefCompVerts c ⊆ S_C := fun c hc v hv ↦ by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hc; rw [hmv] at hw hv ⊢
      exact (SimpleGraph.ConnectedComponent.eq.mpr
        ((SimpleGraph.ConnectedComponent.eq.mp hv).mono' hle_m)).trans hw
    have hS_C_sum : ∑ c ∈ comps, #(prefCompVerts c) = #S_C := by
      rw [← card_biUnion fun c₁ _ c₂ _ hne ↦ disjoint_left.mpr fun v hv1 hv2 ↦ by
        rw [hmv] at hv1 hv2; exact hne (hv1.symm.trans hv2)]
      congr 1; ext v; simp only [mem_biUnion, hmv, comps, mem_image]
      exact ⟨fun ⟨c, ⟨w, hw, hcw⟩, hvc⟩ ↦ hmv.mpr ((SimpleGraph.ConnectedComponent.eq.mpr
        ((SimpleGraph.ConnectedComponent.eq.mp (hvc.trans hcw.symm)).mono' hle_m)).trans
        (hmv.mp hw)), fun hv ↦ ⟨_, ⟨v, hv, rfl⟩, rfl⟩⟩
    let E_all := prefCompEdges C; let E_old := comps.biUnion prefCompEdges
    let E_new := E_all \ E_old
    have hE_old_sub : E_old ⊆ E_all := fun ed hed ↦ by
      obtain ⟨c, hc, hced⟩ := mem_biUnion.mp hed; obtain ⟨hmed, hsupp⟩ := hme.mp hced
      refine hme.mpr ⟨?_, fun v hv ↦ hmv.mp (hcomp_sub c hc (hmv.mpr (hsupp v hv)))⟩
      induction ed using Sym2.ind with
      | _ _ _ => exact (SimpleGraph.mem_edgeSet _).mpr (hle_m ((SimpleGraph.mem_edgeSet _).mp hmed))
    have hmatch : ∀ ed ∈ E_new, ∃ a b, ed = s(a, b) ∧ a.1 ≠ b.1 ∧ a.2.1 + b.2.1 = -(e idx).1 ∧
        (prefG V I e m).connectedComponentMk a ≠ (prefG V I e m).connectedComponentMk b := by
      intro ed hed; obtain ⟨hed1, hsupp⟩ := hme.mp (mem_sdiff.mp hed).1
      have hnotOld := (mem_sdiff.mp hed).2
      induction ed using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at hed1; obtain ⟨hab_bool, i, hi_lt, hsum_ab⟩ := hed1
        have hi_eq : i = idx := by
          by_contra hne_i
          have hm_adj : (prefG V I e m).Adj a b :=
            ⟨hab_bool, i, by have : i.1 ≠ m := fun h ↦ hne_i (Fin.ext h); omega, hsum_ab⟩
          refine hnotOld (mem_biUnion.mpr ⟨_, mem_image_of_mem _ (hmv.mpr (hsupp a (by simp))),
            hme.mpr ⟨hm_adj, fun v hv ↦ ?_⟩⟩)
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · rfl
          · exact (SimpleGraph.ConnectedComponent.eq.mpr ⟨.cons hm_adj .nil⟩).symm
        subst hi_eq; refine ⟨a, b, rfl, hab_bool, hsum_ab, fun hsame ↦ ?_⟩
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp hsame
        have hmem := (prefG_walk_span V I e m w).2 hab_bool
        rw [hsum_ab, Submodule.neg_mem_iff] at hmem
        have hsub_rng : Set.range (fun j : {i : Fin #I // i.1 < m} ↦ (e j.1).1) ⊆
            (fun i : Fin #I ↦ (e i).1) '' {i : Fin #I | i.1 < m} :=
          fun x ⟨⟨j, hj⟩, hx⟩ ↦ ⟨j, hj, hx⟩
        exact (hI.comp e e.injective).notMem_span_image
          (show idx ∉ {i : Fin #I | i.1 < m} by simp [idx]) (Submodule.span_mono hsub_rng hmem)
    have hdisj_match : ∀ ed₁ ∈ E_new, ∀ ed₂ ∈ E_new, ed₁ ≠ ed₂ →
        ∀ v, v ∈ ed₁ → v ∉ ed₂ := fun ed₁ hed₁ ed₂ hed₂ hne v hv1 hv2 ↦ by
      have hstep : ∀ ed ∈ E_new, ∀ u ∈ ed,
          ∃ w : Bool × V, ed = s(u, w) ∧ u.1 ≠ w.1 ∧ u.2.1 + w.2.1 = -(e idx).1 := by
        intro ed hed u hu; obtain ⟨a, b, rfl, hab, hs, _⟩ := hmatch ed hed
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exact ⟨b, rfl, hab, hs⟩
        · exact ⟨a, Sym2.eq_swap, hab.symm, (add_comm u.2.1 a.2.1).trans hs⟩
      obtain ⟨w₁, hw1, hbool1, hs1⟩ := hstep ed₁ hed₁ v hv1
      obtain ⟨w₂, hw2, hbool2, hs2⟩ := hstep ed₂ hed₂ v hv2
      have hbool : w₁.1 = w₂.1 := by
        cases hv : v.1 <;> cases h1 : w₁.1 <;> cases h2 : w₂.1 <;>
          first | rfl | exact absurd (hv.trans h1.symm) hbool1 |
            exact absurd (hv.trans h2.symm) hbool2
      have hwt : w₁ = w₂ := Prod.ext hbool (Subtype.ext (add_left_cancel (hs1.trans hs2.symm)))
      exact hne (by rw [hw1, hw2, hwt])
    let eComps : Fin (#comps) ≃ comps := (Fintype.equivFinOfCardEq (Fintype.card_coe comps)).symm
    have hsum_a : ∑ j : Fin (#comps), #(prefCompVerts (eComps j).1) = #S_C := by
      rw [← hS_C_sum, ← sum_coe_sort comps (fun c ↦ #(prefCompVerts c)), ← eComps.sum_comp]
    have he1 : 2 * #E_new ≤ ∑ j : Fin (#comps), #(prefCompVerts (eComps j).1) := by
      rw [hsum_a]
      have hbi : (E_new.biUnion fun ed ↦ ed.toFinset) ⊆ S_C := fun v hv ↦ by
        obtain ⟨ed, hed, hved⟩ := mem_biUnion.mp hv; rw [Sym2.mem_toFinset] at hved
        exact hmv.mpr ((hme.mp (mem_sdiff.mp hed).1).2 v hved)
      have hcard_bi : #(E_new.biUnion fun ed ↦ ed.toFinset) = 2 * #E_new := by
        rw [card_biUnion fun ed₁ hed₁ ed₂ hed₂ hne ↦ disjoint_left.mpr fun v hv1 hv2 ↦ by
          rw [Sym2.mem_toFinset] at hv1 hv2; exact hdisj_match ed₁ hed₁ ed₂ hed₂ hne v hv1 hv2]
        have h2 : ∀ ed ∈ E_new, #ed.toFinset = 2 := fun ed hed ↦ by
          obtain ⟨a, b, rfl, hab, _, _⟩ := hmatch ed hed
          exact Sym2.card_toFinset_of_not_isDiag s(a, b) fun hd ↦
            hab (congr_arg Prod.fst (Sym2.mk_isDiag_iff.mp hd))
        rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
      exact hcard_bi ▸ card_le_card hbi
    have he2 : ∀ j₀ : Fin (#comps), #E_new ≤
        ∑ j : Fin (#comps), if j = j₀ then 0 else #(prefCompVerts (eComps j).1) := fun j₀ ↦ by
      let c₀ := (eComps j₀).1
      have hpick : ∀ ed : E_new, ∃ v ∈ S_C \ prefCompVerts c₀, v ∈ ed.1 := fun ed ↦ by
        obtain ⟨a, b, hab, _, _, hdiff⟩ := hmatch ed.1 ed.2
        have hmem_ed := (hme.mp (mem_sdiff.mp ed.2).1).2
        by_cases ha : (prefG V I e m).connectedComponentMk a = c₀
        · exact ⟨b, mem_sdiff.mpr ⟨hmv.mpr (hmem_ed b (hab ▸ by simp)),
            fun hc ↦ hdiff (ha.trans (hmv.mp hc).symm)⟩, hab ▸ by simp⟩
        · exact ⟨a, mem_sdiff.mpr ⟨hmv.mpr (hmem_ed a (hab ▸ by simp)),
            fun hc ↦ ha (hmv.mp hc)⟩, hab ▸ by simp⟩
      choose v hv_mem hv_ed using hpick
      have hle_diff : #E_new ≤ #(S_C \ prefCompVerts c₀) := by
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective
          (fun ed : E_new ↦ (⟨v ed, hv_mem ed⟩ : (S_C \ prefCompVerts c₀ : Finset _)))
          fun ed₁ ed₂ hEq ↦ by
            by_contra hne
            have hvEq : v ed₁ = v ed₂ := congr_arg Subtype.val hEq
            exact hdisj_match ed₁.1 ed₁.2 ed₂.1 ed₂.2 (Subtype.coe_ne_coe.mpr hne)
              (v ed₁) (hv_ed ed₁) (hvEq ▸ hv_ed ed₂)
      have hc0_add := card_sdiff_add_card_eq_card (hcomp_sub c₀ (eComps j₀).2)
      have hsum_split : ∑ j : Fin (#comps),
          (if j = j₀ then 0 else #(prefCompVerts (eComps j).1)) +
          #(prefCompVerts (eComps j₀).1) = #S_C := by
        rw [← hsum_a, ← add_sum_erase univ (fun j ↦ #(prefCompVerts (eComps j).1)) (mem_univ j₀),
          ← add_sum_erase univ (fun j ↦ if j = j₀ then 0 else #(prefCompVerts (eComps j).1))
            (mem_univ j₀), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add,
          sum_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (mem_erase.mp hj).1,
          add_comm]
      have h1_eq : #(prefCompVerts c₀) = #(prefCompVerts (eComps j₀).1) := rfl; omega
    have hineq := bipartite_component_step_ineq (#comps) (fun j ↦ #(prefCompVerts (eComps j).1))
      (card_pos.mpr hcomps_ne)
      (fun j ↦ let ⟨v, hv⟩ := (eComps j).1.exists_rep; card_pos.mpr ⟨v, hmv.mpr hv⟩)
      (#E_new) he1 he2
    have hih_sum : ∑ j : Fin (#comps), (#(prefCompEdges (eComps j).1) : ℝ) ≤
        ∑ j : Fin (#comps), (1 / 2 : ℝ) * (#(prefCompVerts (eComps j).1) : ℝ) *
          Real.logb 2 (#(prefCompVerts (eComps j).1) : ℝ) :=
      sum_le_sum fun j _ ↦ ih (Nat.le_of_lt hm_lt) (eComps j).1
    have hE_old_eq' : (#E_old : ℝ) = ∑ j : Fin (#comps), (#(prefCompEdges (eComps j).1) : ℝ) := by
      exact_mod_cast (card_biUnion (prefCompEdges_disj comps)).trans
        (by rw [← sum_coe_sort comps _, ← eComps.sum_comp])
    have hcard_E : (#E_all : ℝ) = (#E_old : ℝ) + (#E_new : ℝ) := by
      exact_mod_cast (card_sdiff_add_card_eq_card hE_old_sub).symm.trans (add_comm _ _)
    have hsumS : ∑ j : Fin (#comps), (#(prefCompVerts (eComps j).1) : ℝ) = (#S_C : ℝ) := by
      exact_mod_cast hsum_a
    rw [hsumS] at hineq
    change (#E_all : ℝ) ≤ (1 / 2 : ℝ) * (#S_C : ℝ) * Real.logb 2 (#S_C : ℝ); linarith

private noncomputable def prefGtEdges {K : Type*} [Field K] {d : ℕ} (V I : Finset (Fin d → K))
    (e : Fin #I ≃ I) : Finset (Sym2 (Bool × V)) := by
  classical exact univ.filter fun ed ↦ ed ∈ (prefG V I e #I).edgeSet

private lemma mem_prefGtEdges {K : Type*} [Field K] {d : ℕ} (V I : Finset (Fin d → K))
    (e : Fin #I ≃ I) {ed : Sym2 (Bool × V)} :
    ed ∈ prefGtEdges V I e ↔ ed ∈ (prefG V I e #I).edgeSet := by
  classical simp only [prefGtEdges, mem_filter, mem_univ, true_and]

private lemma prefG_full_edge_bound {K : Type*} [Field K] {d : ℕ} (V I : Finset (Fin d → K))
    (hIV : I ⊆ V) (e : Fin #I ≃ I)
    (hI : LinearIndependent K (fun v : I ↦ (v.1 : Fin d → K))) :
    (#(prefGtEdges V I e) : ℝ) ≤ (#V : ℝ) * Real.logb 2 (2 * (#V : ℝ)) := by
  classical
  by_cases hV0 : #V = 0
  · have hI0 : #I = 0 :=
      card_eq_zero.mpr (subset_empty.mp (hIV.trans (card_eq_zero.mp hV0).subset))
    have hE_empty : prefGtEdges V I e = ∅ := by
      ext ed; rw [mem_prefGtEdges, iff_false_right (notMem_empty _)]
      induction ed using Sym2.ind with
      | _ _ _ => intro h; obtain ⟨_, i, _, _⟩ := (SimpleGraph.mem_edgeSet _).mp h
                 have := i.2; omega
    rw [hE_empty, hV0]; simp
  · let allComps : Finset (prefG V I e #I).ConnectedComponent := univ
    have hmem_edge : ∀ (C : (prefG V I e #I).ConnectedComponent) {ed},
        ed ∈ prefCompEdges C ↔ ed ∈ (prefG V I e #I).edgeSet ∧ ∀ v ∈ ed, v ∈ C.supp :=
      fun C ed ↦ by simp [prefCompEdges]
    have hEdge_split : #(prefGtEdges V I e) = ∑ C ∈ allComps, #(prefCompEdges C) := by
      rw [← card_biUnion (prefCompEdges_disj allComps)]; congr 1; ext ed
      rw [mem_prefGtEdges, mem_biUnion]
      refine ⟨fun hed ↦ ?_, fun ⟨C, _, h⟩ ↦ ((hmem_edge C).mp h).1⟩
      induction ed using Sym2.ind with
      | _ a _ =>
        rw [SimpleGraph.mem_edgeSet] at hed
        refine ⟨(prefG V I e #I).connectedComponentMk a, mem_univ _,
          (hmem_edge _).mpr ⟨hed, fun v hv ↦ ?_⟩⟩
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · rfl
        · exact (SimpleGraph.ConnectedComponent.eq.mpr ⟨.cons hed .nil⟩).symm
    have hVert_split : ∑ C ∈ allComps, #(prefCompVerts C) = 2 * #V := by
      rw [← card_biUnion]
      · have huniv : allComps.biUnion prefCompVerts = univ := by
          ext v; simp [allComps, prefCompVerts, SimpleGraph.ConnectedComponent.mem_supp_iff]
        rw [huniv, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
      · exact fun c₁ _ c₂ _ hne ↦ disjoint_left.mpr fun v hv1 hv2 ↦ by
          simp only [prefCompVerts, mem_filter, SimpleGraph.ConnectedComponent.mem_supp_iff]
            at hv1 hv2
          exact hne (hv1.2.symm.trans hv2.2)
    have hsum_le : (#(prefGtEdges V I e) : ℝ) ≤ ∑ C ∈ allComps,
        (1 / 2 : ℝ) * (#(prefCompVerts C) : ℝ) * Real.logb 2 (#(prefCompVerts C) : ℝ) := by
      rw [show (#(prefGtEdges V I e) : ℝ) = ∑ C ∈ allComps, (#(prefCompEdges C) : ℝ) by
        exact_mod_cast hEdge_split]
      exact sum_le_sum fun C _ ↦ prefG_comp_bound V I e hI #I le_rfl C
    have hlog_le : ∑ C ∈ allComps,
        (1 / 2 : ℝ) * (#(prefCompVerts C) : ℝ) * Real.logb 2 (#(prefCompVerts C) : ℝ) ≤
        ∑ C ∈ allComps, (1 / 2 : ℝ) * (#(prefCompVerts C) : ℝ) * Real.logb 2 (2 * (#V : ℝ)) := by
      refine sum_le_sum fun C _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
      obtain ⟨v, hv⟩ := C.exists_rep
      have hv_mem : v ∈ prefCompVerts C := by
        simp only [prefCompVerts, mem_filter, mem_univ, true_and,
          SimpleGraph.ConnectedComponent.mem_supp_iff]
        exact hv
      have hC_pos : (0 : ℝ) < #(prefCompVerts C) := Nat.cast_pos.mpr (card_pos.mpr ⟨v, hv_mem⟩)
      have hC_le : (#(prefCompVerts C) : ℝ) ≤ 2 * (#V : ℝ) := by
        exact_mod_cast (card_le_card (subset_univ (prefCompVerts C))).trans_eq (by
          simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_coe])
      exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hC_pos hC_le
    have hsum_rhs : ∑ C ∈ allComps,
        (1 / 2 : ℝ) * (#(prefCompVerts C) : ℝ) * Real.logb 2 (2 * (#V : ℝ)) =
        (#V : ℝ) * Real.logb 2 (2 * (#V : ℝ)) := by
      rw [← sum_mul, ← mul_sum, show ∑ C ∈ allComps, (#(prefCompVerts C) : ℝ) = 2 * (#V : ℝ) by
        exact_mod_cast hVert_split]; ring
    exact hsum_le.trans (hlog_le.trans_eq hsum_rhs)

/-- Lemma 7.11 (corrected universal form): for any field `K`,
`V \subseteq K^d`, and linearly independent subset `I \subseteq V`, the number of zero-sum triples
in `V^3` with at least one coordinate in `I` is at most `3 |V| \log_2(2 |V|)`. -/
theorem card_zero_sum_triples_incident_le {K : Type*} [Field K] [DecidableEq K] {d : ℕ}
    (V I : Finset (Fin d → K)) (hIV : I ⊆ V)
    (hI : LinearIndependent K (fun v : I ↦ (v.1 : Fin d → K))) :
    (#((V ×ˢ V ×ˢ V).filter fun t ↦
        t.1 + t.2.1 + t.2.2 = 0 ∧ (t.1 ∈ I ∨ t.2.1 ∈ I ∨ t.2.2 ∈ I)) : ℝ) ≤
      3 * (#V : ℝ) * Real.logb 2 (2 * (#V : ℝ)) := by
  let T := (V ×ˢ V ×ˢ V).filter fun tr ↦
    tr.1 + tr.2.1 + tr.2.2 = 0 ∧ (tr.1 ∈ I ∨ tr.2.1 ∈ I ∨ tr.2.2 ∈ I)
  let e : Fin #I ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let Gt_edges := prefGtEdges V I e
  have hGt_bound : (#Gt_edges : ℝ) ≤ (#V : ℝ) * Real.logb 2 (2 * (#V : ℝ)) :=
    prefG_full_edge_bound V I hIV e hI
  have hT_le : #T ≤ 3 * #Gt_edges := by
    have hmk : ∀ {a b c : Fin d → K} (ha : a ∈ V) (hb : b ∈ V), c ∈ I → a + b + c = 0 →
        s((false, (⟨a, ha⟩ : V)), (true, (⟨b, hb⟩ : V))) ∈ Gt_edges := by
      intro a b c ha hb hc hs
      rw [mem_prefGtEdges, SimpleGraph.mem_edgeSet]
      refine ⟨Bool.false_ne_true, e.symm ⟨c, hc⟩, (e.symm ⟨c, hc⟩).2, ?_⟩
      simp only [Equiv.apply_symm_apply]; rw [show a + b = (a + b + c) - c by abel, hs, zero_sub]
    let slot : T → Fin 3 := fun tr ↦ if tr.1.1 ∈ I then 0 else if tr.1.2.1 ∈ I then 1 else 2
    let edgeOf : T → Gt_edges := fun tr ↦
      let hm := mem_filter.mp tr.2
      let hxV := (mem_product.mp hm.1).1; let hyV := (mem_product.mp (mem_product.mp hm.1).2).1
      let hzV := (mem_product.mp (mem_product.mp hm.1).2).2
      if hxI : tr.1.1 ∈ I then ⟨_, hmk hyV hzV hxI (by rw [← hm.2.1]; abel)⟩
      else if hyI : tr.1.2.1 ∈ I then ⟨_, hmk hxV hzV hyI (by rw [← hm.2.1]; abel)⟩
      else ⟨_, hmk hxV hyV (hm.2.2.elim (absurd · hxI) (·.elim (absurd · hyI) id)) hm.2.1⟩
    have hsym : ∀ {a₁ b₁ a₂ b₂ : V},
        s((false, a₁), (true, b₁)) = s((false, a₂), (true, b₂)) → a₁.1 = a₂.1 ∧ b₁.1 = b₂.1 := by
      intro a₁ b₁ a₂ b₂ hs; rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact ⟨congr_arg (fun p : Bool × V ↦ p.2.1) h1, congr_arg (fun p : Bool × V ↦ p.2.1) h2⟩
      · exact absurd (congr_arg Prod.fst h1) Bool.false_ne_true
    have hf_inj : Function.Injective fun tr : T ↦ (slot tr, edgeOf tr) := by
      rintro ⟨⟨x₁, y₁, z₁⟩, htr₁⟩ ⟨⟨x₂, y₂, z₂⟩, htr₂⟩ hEq
      have hs1 := (mem_filter.mp htr₁).2.1; have hs2 := (mem_filter.mp htr₂).2.1
      have hsl := congr_arg Prod.fst hEq
      have hsnd := congr_arg Subtype.val (congr_arg Prod.snd hEq)
      have hsolve : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : Fin d → K},
          a₁ + b₁ + c₁ = 0 → a₂ + b₂ + c₂ = 0 → b₁ = b₂ → c₁ = c₂ → a₁ = a₂ :=
        fun {a₁ b₁ c₁ a₂ b₂ c₂} h1 h2 hb hc ↦ by
          have ha₁ : a₁ = -(b₁ + c₁) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact h1)
          have ha₂ : a₂ = -(b₂ + c₂) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact h2)
          rw [ha₁, ha₂, hb, hc]
      have hrot : ∀ {a b c : Fin d → K}, a + b + c = 0 → c + a + b = 0 := fun {a b c} h ↦ by
        calc c + a + b = a + b + c := by abel
          _ = 0 := h
      by_cases hx1 : x₁ ∈ I
      · have hx2 : x₂ ∈ I := by
          by_contra hx2; by_cases hy2 : y₂ ∈ I <;> simp [slot, hx1, hx2, hy2] at hsl
        simp only [edgeOf, hx1, hx2, ↓reduceDIte] at hsnd; obtain ⟨hy, hz⟩ := hsym hsnd
        exact Subtype.ext (Prod.ext (hsolve hs1 hs2 hy hz) (Prod.ext hy hz))
      · by_cases hy1 : y₁ ∈ I
        · have hx2 : x₂ ∉ I := fun h ↦ by simp [slot, hx1, hy1, h] at hsl
          have hy2 : y₂ ∈ I := by by_contra h; simp [slot, hx1, hy1, hx2, h] at hsl
          simp only [edgeOf, hx1, hy1, hx2, hy2, ↓reduceDIte] at hsnd; obtain ⟨hx, hz⟩ := hsym hsnd
          exact Subtype.ext (Prod.ext hx (Prod.ext
            (hsolve (add_comm x₁ y₁ ▸ hs1) (add_comm x₂ y₂ ▸ hs2) hx hz) hz))
        · have hx2 : x₂ ∉ I := fun h ↦ by simp [slot, hx1, hy1, h] at hsl
          have hy2 : y₂ ∉ I := fun h ↦ by simp [slot, hx1, hy1, hx2, h] at hsl
          simp only [edgeOf, hx1, hy1, hx2, hy2, ↓reduceDIte] at hsnd; obtain ⟨hx, hy⟩ := hsym hsnd
          exact Subtype.ext (Prod.ext hx (Prod.ext hy (hsolve (hrot hs1) (hrot hs2) hx hy)))
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_le_of_injective _ hf_inj
  have hT_real : (#T : ℝ) ≤ 3 * (#Gt_edges : ℝ) := by exact_mod_cast hT_le
  exact hT_real.trans (by linarith)

/-- Lemma 7.11 (`|V| \ge 2` regime): whenever `2 \le |V|`, the number of
zero-sum triples in `V^3` incident to a linearly independent subset `I \subseteq V` is at most
`6 |V| \log_2 |V|`. -/
theorem card_zero_sum_triples_incident_le_six {K : Type*} [Field K] [DecidableEq K] {d : ℕ}
    (V I : Finset (Fin d → K)) (hIV : I ⊆ V) (hV2 : 2 ≤ #V)
    (hI : LinearIndependent K (fun v : I ↦ (v.1 : Fin d → K))) :
    (#((V ×ˢ V ×ˢ V).filter fun t ↦
        t.1 + t.2.1 + t.2.2 = 0 ∧ (t.1 ∈ I ∨ t.2.1 ∈ I ∨ t.2.2 ∈ I)) : ℝ) ≤
      6 * (#V : ℝ) * Real.logb 2 (#V : ℝ) := by
  have h1 := card_zero_sum_triples_incident_le V I hIV hI
  have hV_pos : (0 : ℝ) < #V := Nat.cast_pos.mpr (by omega)
  have hV2R : (2 : ℝ) ≤ (#V : ℝ) := by exact_mod_cast hV2
  have hlog : Real.logb 2 (2 * (#V : ℝ)) ≤ 2 * Real.logb 2 (#V : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (by nlinarith : 2 * (#V : ℝ) ≤ (#V : ℝ) ^ 2)
    rwa [Real.logb_pow, Nat.cast_ofNat] at h
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 3 * (#V : ℝ))
  linarith

end SubspaceAndMatchingBounds

end Papers.arxiv_2411_03451
