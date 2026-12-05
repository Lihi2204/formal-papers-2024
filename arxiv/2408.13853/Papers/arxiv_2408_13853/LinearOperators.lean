module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: LeRoy B. Beasley, "Graph Cordiality --
   Extremes and Preservers", arXiv:2408.13853, https://arxiv.org/abs/2408.13853. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_13853/README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Papers.arxiv_2408_13853.ExtremalBounds
public import Papers.arxiv_2408_13853.LinearDefs
public import Papers.arxiv_2408_13853.SmallGraphs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Linear Operators Preserving Graph Cordiality and $(2,3)$-Orientability

Formalizes the remaining linear-operator results in Section 4 (`main.tex:289-321`) of *Graph
Cordiality -- Extremes and Preservers* (`arXiv:2408.13853`) under standard Lean axioms:

- **Example 4.1 (`main.tex:289-293`)**: the Petersen-graph constant linear operator
  `petersenConstOp` on `Fin 5 × Bool` (mapping `⊥ ↦ ⊥` and every nonempty graph to
  `SimpleGraph.petersenGraph`), which preserves `threeRegularSet` without strongly
  preserving it.
- **Lemma 4.3 (`main.tex:298`) and Erratum 4**: small-order counterexamples showing that the
  zero operator `⊥` strongly preserves `addCordialSet (Fin 3)`, `prodCordialSet (Fin 3)`, and
  `twoThreeOrientableSet (Fin 5)` without being nonsingular, together with the repaired
  nonsingularity theorems for `4 ≤ Fintype.card V` (`addCordialSet`, `prodCordialSet`) and
  `6 ≤ Fintype.card V` (`twoThreeOrientableSet`).
- **Lemmas 4.4 and 4.5 (`main.tex:300-305`)**: idempotent strong preservers map edge graphs to
  edge graphs and are bijective.
- **General bijectivity (`main.tex:320`)**: via an idempotent iterate `T^d`, every strong
  preserver of `addCordialSet` (`n ≥ 4`), `prodCordialSet` (`n ≥ 4`), or `twoThreeOrientableSet`
  (`n ≥ 6`) is bijective.

## Main declarations

- `petersenConstOp`, `petersenConstOp_preserves_threeRegularSet`,
  `not_petersenConstOp_stronglyPreserves_threeRegularSet`
- `isAddCordial_fin3`, `isProdCordial_fin3`, `isTwoThreeOrientable_fin4`,
  `isTwoThreeOrientable_fin5`, `bot_stronglyPreserves_addCordialSet_fin3`,
  `bot_stronglyPreserves_prodCordialSet_fin3`, `not_isNonsingular_bot_fin3`,
  `bot_stronglyPreserves_twoThreeOrientableSet_fin5`, `not_isNonsingular_bot_fin5`
- `isNonsingular_of_stronglyPreserves_addCordialSet`,
  `isNonsingular_of_stronglyPreserves_prodCordialSet`,
  `isNonsingular_of_stronglyPreserves_twoThreeOrientableSet`
- `isEdgeGraph_apply_of_idempotent_addCordial`,
  `isEdgeGraph_apply_of_idempotent_prodCordial`,
  `isEdgeGraph_apply_of_idempotent_twoThreeOrientable`
- `bijective_of_idempotent_addCordial`, `bijective_of_idempotent_prodCordial`,
  `bijective_of_idempotent_twoThreeOrientable`
- `LinearOp.bijective_of_stronglyPreserves_addCordialSet`,
  `LinearOp.bijective_of_stronglyPreserves_prodCordialSet`,
  `LinearOp.bijective_of_stronglyPreserves_twoThreeOrientableSet`

## Formalization Notes

- **Erratum 4 (`main.tex:298`, Lemma 4.3)**: Lemma 4.3 omits lower bounds on $n = |V|$. On
  $n \le 3$ every simple graph is both $(\mathbb{Z}_2, +)$-cordial and
  $(\mathbb{Z}_2, \times)$-cordial, and on $n \le 5$ every simple graph is $(2,3)$-orientable
  (`isTwoThreeOrientable_fin5`), so the zero operator `⊥` strongly preserves the corresponding
  property while failing nonsingularity. Adding `4 ≤ Fintype.card V` for parts (a) and (b) and
  `6 ≤ Fintype.card V` for part (c) ensures that $2K_2$, $C_4$, and $3K_2$ embed into $V$ and
  restores nonsingularity.
-/

public section

namespace Papers.arxiv_2408_13853

open Finset Function

variable {V : Type*}

/-! ### 1. Constant Petersen Operator on $10$ Vertices -/

/-- Linear operator on `Fin 5 × Bool` mapping `⊥` to `⊥` and every nonempty graph to the
$3$-regular Petersen graph `SimpleGraph.petersenGraph`. -/
noncomputable def petersenConstOp : LinearOp (Fin 5 × Bool) := by
  classical
  exact
    { toFun := fun G ↦ if G = ⊥ then ⊥ else SimpleGraph.petersenGraph
      map_sup' := fun G H ↦ by
        by_cases hG : G = ⊥ <;> by_cases hH : H = ⊥
        · simp [hG, hH]
        · simp [hG, hH]
        · simp [hG, hH]
        · have hGH : ¬ G ⊔ H = ⊥ := by simp [sup_eq_bot_iff, hG]
          simp [hG, hH, hGH]
      map_bot' := by simp }

/-- Pointwise evaluation of `petersenConstOp`. -/
theorem petersenConstOp_apply (G : SimpleGraph (Fin 5 × Bool)) [Decidable (G = ⊥)] :
    petersenConstOp G = if G = ⊥ then ⊥ else SimpleGraph.petersenGraph := by
  by_cases hG : G = ⊥ <;> simp [petersenConstOp, hG]

/-- `petersenConstOp` maps `⊥` to `⊥`. -/
theorem petersenConstOp_bot : petersenConstOp ⊥ = ⊥ :=
  map_bot petersenConstOp

/-- `petersenConstOp` maps every nonempty graph to `SimpleGraph.petersenGraph`. -/
@[simp] theorem petersenConstOp_of_ne_bot {G : SimpleGraph (Fin 5 × Bool)} (hG : G ≠ ⊥) :
    petersenConstOp G = SimpleGraph.petersenGraph := by
  classical
  rw [petersenConstOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hG]

/-- `petersenConstOp` preserves the set of $3$-regular simple graphs on `Fin 5 × Bool`. -/
theorem petersenConstOp_preserves_threeRegularSet :
    Preserves petersenConstOp (threeRegularSet (Fin 5 × Bool)) := by
  classical
  rw [preserves_iff]
  intro G hG
  have hne : G ≠ ⊥ := by
    rintro rfl
    rw [mem_threeRegularSet_iff] at hG
    have hdeg := hG (0, false)
    have hemp : (⊥ : SimpleGraph (Fin 5 × Bool)).neighborFinset (0, false) = ∅ := by
      ext w
      simp
    rw [SimpleGraph.degree, hemp, Finset.card_empty] at hdeg
    omega
  rw [petersenConstOp_of_ne_bot hne, mem_threeRegularSet_iff]
  exact SimpleGraph.isRegularOfDegree_petersenGraph

/-- `petersenConstOp` does not strongly preserve the set of $3$-regular simple graphs on
`Fin 5 × Bool`, as it maps the $9$-regular complete graph `⊤` to `SimpleGraph.petersenGraph`. -/
theorem not_petersenConstOp_stronglyPreserves_threeRegularSet :
    ¬ StronglyPreserves petersenConstOp (threeRegularSet (Fin 5 × Bool)) := by
  classical
  intro hS
  have htop_ne : (⊤ : SimpleGraph (Fin 5 × Bool)) ≠ ⊥ := by
    intro h
    have hadj : (⊤ : SimpleGraph (Fin 5 × Bool)).Adj (0, false) (0, true) := by decide
    rw [h] at hadj
    exact hadj
  have hp : petersenConstOp ⊤ ∈ threeRegularSet (Fin 5 × Bool) := by
    rw [petersenConstOp_of_ne_bot htop_ne, mem_threeRegularSet_iff]
    exact SimpleGraph.isRegularOfDegree_petersenGraph
  have htop_reg : (⊤ : SimpleGraph (Fin 5 × Bool)) ∈ threeRegularSet (Fin 5 × Bool) :=
    (stronglyPreserves_iff.mp hS ⊤).mp hp
  rw [mem_threeRegularSet_iff] at htop_reg
  have hdeg := htop_reg (0, false)
  have hsub : (⊤ : SimpleGraph (Fin 5 × Bool)).neighborFinset (0, false) =
      Finset.univ.erase (0, false) := by
    ext w
    simp
  rw [SimpleGraph.degree, hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hdeg
  omega

/-! ### 2. Small-Order Universality and Zero-Operator Counterexamples -/

/-- Every simple graph on `Fin 3` is `(ZMod 2, +)`-cordial. -/
theorem isAddCordial_fin3 (G : SimpleGraph (Fin 3)) : IsAddCordial G := by
  classical
  have hle : #G.edgeFinset ≤ 3 := by
    have h := SimpleGraph.card_edgeFinset_le_card_choose_two (G := G)
    rwa [Fintype.card_fin] at h
  rcases (by omega : #G.edgeFinset = 0 ∨ #G.edgeFinset = 1 ∨ #G.edgeFinset = 2 ∨
      #G.edgeFinset = 3) with h0 | h1 | h2 | h3
  · rw [SimpleGraph.edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp h0)]
    exact isAddCordial_bot
  · exact isAddCordial_of_card_edgeFinset_eq_one G h1
  · rw [isAddCordial_iff_not_disjoint_of_card_edgeFinset_eq_two G h2]
    obtain ⟨e₁, e₂, hne, hed⟩ := Finset.card_eq_two.mp h2
    induction e₁ using Sym2.inductionOn with
    | _ a b =>
      induction e₂ using Sym2.inductionOn with
      | _ c d =>
        have hab : G.Adj a b := G.mem_edgeFinset.mp (hed ▸ Finset.mem_insert_self _ _)
        have hcd : G.Adj c d :=
          G.mem_edgeFinset.mp (hed ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hshare : a = c ∨ a = d ∨ b = c ∨ b = d := by
          by_contra hdisj
          push Not at hdisj
          rcases hdisj with ⟨hac, had, hbc, hbd⟩
          have hcard4 : #({a, b, c, d} : Finset (Fin 3)) = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac, had]),
              Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd.ne]
          have hcard3 : #({a, b, c, d} : Finset (Fin 3)) ≤ 3 :=
            (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
          omega
        rcases hshare with rfl | rfl | rfl | rfl
        · exact ⟨a, b, d, hab, hcd, fun h ↦ hne (by subst h; rfl)⟩
        · exact ⟨a, b, c, hab, hcd.symm, fun h ↦ hne (by subst h; exact Sym2.eq_swap)⟩
        · exact ⟨b, a, d, hab.symm, hcd, fun h ↦ hne (by subst h; exact Sym2.eq_swap)⟩
        · exact ⟨b, a, c, hab.symm, hcd.symm, fun h ↦ hne (by subst h; rfl)⟩
  · exact isAddCordial_of_card_edgeFinset_eq_three G h3

/-- Every simple graph on `Fin 3` is `(ZMod 2, ×)`-cordial. -/
theorem isProdCordial_fin3 (G : SimpleGraph (Fin 3)) : IsProdCordial G := by
  classical
  have hle : #G.edgeFinset ≤ 3 := by
    have h := SimpleGraph.card_edgeFinset_le_card_choose_two (G := G)
    rwa [Fintype.card_fin] at h
  exact isProdCordial_of_card_edgeFinset_le_three G hle

/-- On `Fin 3`, the zero linear operator `⊥` strongly preserves `addCordialSet (Fin 3)`. -/
theorem bot_stronglyPreserves_addCordialSet_fin3 :
    StronglyPreserves (⊥ : LinearOp (Fin 3)) (addCordialSet (Fin 3)) := by
  rw [stronglyPreserves_iff]
  intro G
  simp [isAddCordial_fin3]

/-- On `Fin 3`, the zero linear operator `⊥` strongly preserves `prodCordialSet (Fin 3)`. -/
theorem bot_stronglyPreserves_prodCordialSet_fin3 :
    StronglyPreserves (⊥ : LinearOp (Fin 3)) (prodCordialSet (Fin 3)) := by
  rw [stronglyPreserves_iff]
  intro G
  simp [isProdCordial_fin3]

/-- The zero linear operator `⊥` on `Fin 3` is not nonsingular. -/
theorem not_isNonsingular_bot_fin3 : ¬ IsNonsingular (⊥ : LinearOp (Fin 3)) := by
  rw [isNonsingular_iff]
  intro h
  have hbot : (⊤ : SimpleGraph (Fin 3)) = ⊥ := h ⊤ (SupBotHom.bot_apply ⊤)
  have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  rw [hbot] at hadj
  exact hadj

section Fin5Orientability

private lemma card_edgeFinset_filter_eq_upper_sum {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (P : Fin n → Fin n → Bool) (hP : ∀ u v, P u v = P v u) :
    #(G.edgeFinset.filter fun e ↦ Sym2.lift ⟨P, hP⟩ e = true) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j then (decide (G.Adj i j) && P i j).toNat else 0 := by
  have hbij :
      #(G.edgeFinset.filter fun e ↦ Sym2.lift ⟨P, hP⟩ e = true) =
        #(Finset.univ.filter fun p : Fin n × Fin n ↦
          p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ P p.1 p.2 = true) := by
    symm
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨_, hadj, hpP⟩
      exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hadj, hpP⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h₁ := (Finset.mem_filter.mp hp₁).2.1
      have h₂ := (Finset.mem_filter.mp hp₂).2.1
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact absurd (lt_trans (h1 ▸ h₁) (h2 ▸ h₂)) (lt_irrefl _)
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, hpP⟩
      induction e using Sym2.inductionOn with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeFinset.mp heG
        rcases lt_trichotomy u v with hlt | rfl | hgt
        · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, huv, hpP⟩, rfl⟩
        · exact absurd rfl huv.ne
        · have hpPv : P v u = true := by rwa [hP v u]
          exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, huv.symm, hpPv⟩,
            Sym2.eq_swap⟩
  rw [hbij, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j <;> by_cases hadj : G.Adj i j <;>
    cases P i j <;> simp [hij, hadj]

private lemma card_edgeFinset_eq_upper_sum {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    #G.edgeFinset =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then (decide (G.Adj i j)).toNat else 0 := by
  have h := card_edgeFinset_filter_eq_upper_sum G (fun _ _ ↦ true) (fun _ _ ↦ rfl)
  have htriv : (G.edgeFinset.filter fun e ↦
      Sym2.lift ⟨fun _ _ ↦ true, fun _ _ ↦ rfl⟩ e = true) = G.edgeFinset :=
    Finset.filter_eq_self.mpr fun e _ ↦ by induction e using Sym2.inductionOn; rfl
  simpa [htriv] using h

private lemma card_mono_edgeFinset_eq_upper_sum {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (f : Fin n → ZMod 2) :
    #(G.edgeFinset.filter fun e ↦
        Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f)) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j then (decide (G.Adj i j) && (f i == f j)).toNat else 0 := by
  have h := card_edgeFinset_filter_eq_upper_sum G (fun i j ↦ f i == f j)
    (fun i j ↦ sym2_zmod2_beq_comm (f i) (f j))
  have heq : (G.edgeFinset.filter fun e ↦
      Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f) = true) =
    (G.edgeFinset.filter fun e ↦
      Sym2.lift ⟨fun i j ↦ f i == f j, fun i j ↦ sym2_zmod2_beq_comm (f i) (f j)⟩ e = true) := by
    refine Finset.filter_congr fun e _ ↦ ?_
    induction e using Sym2.inductionOn
    rfl
  rwa [heq]

private lemma zmod2_ite_beq (a b : Bool) :
    ((if a then (1 : ZMod 2) else 0) == (if b then 1 else 0)) = (a == b) := by
  cases a <;> cases b <;> decide

private def goodCountPair (m s : ℕ) : Bool :=
  let d := m - s
  decide ((d + 1) / 2 ≤ s + 1 ∧ s ≤ d / 2 + 1)

private def goodFin5Bool (b01 b02 b03 b04 b12 b13 b14 b23 b24 b34 : Bool)
    (c : Bool × Bool × Bool × Bool × Bool) : Bool :=
  let (c0, c1, c2, c3, c4) := c
  let m := b01.toNat + b02.toNat + b03.toNat + b04.toNat + b12.toNat +
    b13.toNat + b14.toNat + b23.toNat + b24.toNat + b34.toNat
  let s := (b01 && (c0 == c1)).toNat + (b02 && (c0 == c2)).toNat +
    (b03 && (c0 == c3)).toNat + (b04 && (c0 == c4)).toNat +
    (b12 && (c1 == c2)).toNat + (b13 && (c1 == c3)).toNat +
    (b14 && (c1 == c4)).toNat + (b23 && (c2 == c3)).toNat +
    (b24 && (c2 == c4)).toNat + (b34 && (c3 == c4)).toNat
  goodCountPair m s

private def fin5BalancedBools : List (Bool × Bool × Bool × Bool × Bool) :=
  [(true, true, false, false, false), (true, false, true, false, false),
   (true, false, false, true, false), (true, false, false, false, true),
   (false, true, true, false, false), (false, true, false, true, false),
   (false, true, false, false, true), (false, false, true, true, false),
   (false, false, true, false, true), (false, false, false, true, true)]

private def boolTupleToFin5ZMod2 (c : Bool × Bool × Bool × Bool × Bool) : Fin 5 → ZMod 2 :=
  let (c0, c1, c2, c3, c4) := c
  ![if c0 then 1 else 0, if c1 then 1 else 0, if c2 then 1 else 0,
    if c3 then 1 else 0, if c4 then 1 else 0]

private lemma isFriendly_of_mem_fin5BalancedBools {c : Bool × Bool × Bool × Bool × Bool}
    (hc : c ∈ fin5BalancedBools) : IsFriendly (boolTupleToFin5ZMod2 c) := by
  rw [isFriendly_zmod2_iff, labelCount_eq_card_filter, labelCount_eq_card_filter]
  simp only [fin5BalancedBools, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private abbrev fin5SubcaseProp (b02 b12 : Bool) : Prop :=
  ∀ b03 b04 b13 b14 b23 b24 b34 : Bool,
    (b02 || b12 || b23 || b24) = true →
    (b03 || b13 || b23 || b34) = true →
    (b04 || b14 || b24 || b34) = true →
    (fin5BalancedBools.any
      (goodFin5Bool true b02 b03 b04 b12 b13 b14 b23 b24 b34)) = true

private lemma fin5_check_ff : fin5SubcaseProp false false := by decide
private lemma fin5_check_ft : fin5SubcaseProp false true := by decide
private lemma fin5_check_tf : fin5SubcaseProp true false := by decide
private lemma fin5_check_tt : fin5SubcaseProp true true := by decide

private def goodFin4Bool (b01 b02 b03 b12 b13 b23 : Bool)
    (c : Bool × Bool × Bool × Bool) : Bool :=
  let (c0, c1, c2, c3) := c
  let m := b01.toNat + b02.toNat + b03.toNat + b12.toNat + b13.toNat + b23.toNat
  let s := (b01 && (c0 == c1)).toNat + (b02 && (c0 == c2)).toNat +
    (b03 && (c0 == c3)).toNat + (b12 && (c1 == c2)).toNat +
    (b13 && (c1 == c3)).toNat + (b23 && (c2 == c3)).toNat
  goodCountPair m s

private def fin4BalancedBools : List (Bool × Bool × Bool × Bool) :=
  [(false, false, true, true), (false, true, false, true), (false, true, true, false)]

private def boolTupleToFin4ZMod2 (c : Bool × Bool × Bool × Bool) : Fin 4 → ZMod 2 :=
  let (c0, c1, c2, c3) := c
  ![if c0 then 1 else 0, if c1 then 1 else 0, if c2 then 1 else 0, if c3 then 1 else 0]

private lemma isFriendly_of_mem_fin4BalancedBools {c : Bool × Bool × Bool × Bool}
    (hc : c ∈ fin4BalancedBools) : IsFriendly (boolTupleToFin4ZMod2 c) := by
  rw [isFriendly_zmod2_iff, labelCount_eq_card_filter, labelCount_eq_card_filter]
  simp only [fin4BalancedBools, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> decide

private lemma fin4_support_univ_check :
    ∀ b01 b02 b03 b12 b13 b23 : Bool,
      (b01 || b02 || b03) = true →
      (b01 || b12 || b13) = true →
      (b02 || b12 || b23) = true →
      (b03 || b13 || b23) = true →
      (fin4BalancedBools.any (goodFin4Bool b01 b02 b03 b12 b13 b23)) = true := by
  decide

private lemma comap_succAboveEmb_map_eq {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {w : Fin (n + 1)} (hw : w ∉ G.support) :
    (G.comap w.succAboveEmb).map w.succAboveEmb = G := by
  ext x y
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨u, v, huv, rfl, rfl⟩
    exact huv
  · intro hxy
    have hxw : x ≠ w := fun h ↦ hw (h ▸ hxy.mem_support_left)
    have hyw : y ≠ w := fun h ↦ hw (h ▸ hxy.mem_support_right)
    obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hxw
    obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hyw
    exact ⟨u, v, hxy, rfl, rfl⟩

/-- Every simple graph on `Fin 4` is `(2,3)`-orientable. -/
theorem isTwoThreeOrientable_fin4 (G : SimpleGraph (Fin 4)) : IsTwoThreeOrientable G := by
  classical
  by_cases hsup : ∃ w : Fin 4, w ∉ G.support
  · rcases hsup with ⟨w, hw⟩
    rw [← comap_succAboveEmb_map_eq hw, map_isTwoThreeOrientable_iff]
    let H := G.comap w.succAboveEmb
    have hle : #H.edgeFinset ≤ 3 := by
      have h := SimpleGraph.card_edgeFinset_le_card_choose_two (G := H)
      rwa [Fintype.card_fin] at h
    rcases (by omega : #H.edgeFinset ≤ 2 ∨ #H.edgeFinset = 3) with h2 | h3
    · exact isTwoThreeOrientable_of_card_edgeFinset_le_two H h2
    · rw [isTwoThreeOrientable_of_card_edgeFinset_eq_three_iff H h3]
      rintro ⟨φ⟩
      have hcard6 : Fintype.card H.support = 6 := by
        simpa using Fintype.card_congr φ.toEquiv
      have hcard3 : Fintype.card H.support ≤ 3 :=
        (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin 3)
      omega
  · push Not at hsup
    have hsup_univ : G.support = Set.univ := Set.eq_univ_of_forall hsup
    have hex : ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i ∧
        decide (G.Adj i j) = true ∧ decide (G.Adj j i) = true := fun i ↦ by
      rcases (SimpleGraph.mem_support G).mp (hsup i) with ⟨j, hj⟩
      exact ⟨j, hj.ne.symm, decide_eq_true hj, decide_eq_true hj.symm⟩
    have h0 : (decide (G.Adj 0 1) || decide (G.Adj 0 2) || decide (G.Adj 0 3)) = true := by
      rcases hex 0 with ⟨j, _, _, _⟩
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp_all
    have h1 : (decide (G.Adj 0 1) || decide (G.Adj 1 2) || decide (G.Adj 1 3)) = true := by
      rcases hex 1 with ⟨j, _, _, _⟩
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp_all
    have h2 : (decide (G.Adj 0 2) || decide (G.Adj 1 2) || decide (G.Adj 2 3)) = true := by
      rcases hex 2 with ⟨j, _, _, _⟩
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp_all
    have h3 : (decide (G.Adj 0 3) || decide (G.Adj 1 3) || decide (G.Adj 2 3)) = true := by
      rcases hex 3 with ⟨j, _, _, _⟩
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> simp_all
    have hany := fin4_support_univ_check _ _ _ _ _ _ h0 h1 h2 h3
    obtain ⟨⟨c0, c1, c2, c3⟩, hc_mem, hc_good⟩ := List.any_eq_true.mp hany
    rw [isTwoThreeOrientable_iff_counts]
    let f := boolTupleToFin4ZMod2 (c0, c1, c2, c3)
    let eS : G.support ≃ Fin 4 :=
      ⟨fun v ↦ v.1, fun i ↦ ⟨i, hsup_univ.symm ▸ Set.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    refine ⟨f, (isFriendly_comp_equiv_iff eS f).mpr
      (isFriendly_of_mem_fin4BalancedBools hc_mem), ?_⟩
    dsimp only
    have hm : #G.edgeFinset =
        (decide (G.Adj 0 1)).toNat + (decide (G.Adj 0 2)).toNat + (decide (G.Adj 0 3)).toNat +
          (decide (G.Adj 1 2)).toNat + (decide (G.Adj 1 3)).toNat +
          (decide (G.Adj 2 3)).toNat := by
      rw [card_edgeFinset_eq_upper_sum]
      simp only [Fin.sum_univ_four, Fin.isValue, Fin.lt_def, Fin.val_zero, Fin.val_one,
        Fin.val_two, show (3 : Fin 4).val = 3 from rfl, Nat.reduceLT, ↓reduceIte]
      omega
    have hs : #(G.edgeFinset.filter fun e ↦
          Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f)) =
        (decide (G.Adj 0 1) && (c0 == c1)).toNat + (decide (G.Adj 0 2) && (c0 == c2)).toNat +
          (decide (G.Adj 0 3) && (c0 == c3)).toNat + (decide (G.Adj 1 2) && (c1 == c2)).toNat +
          (decide (G.Adj 1 3) && (c1 == c3)).toNat +
          (decide (G.Adj 2 3) && (c2 == c3)).toNat := by
      rw [card_mono_edgeFinset_eq_upper_sum]
      simp only [Fin.sum_univ_four, Fin.isValue, Fin.lt_def, Fin.val_zero, Fin.val_one,
        Fin.val_two, show (3 : Fin 4).val = 3 from rfl, Nat.reduceLT, ↓reduceIte, f,
        boolTupleToFin4ZMod2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zmod2_ite_beq]
      omega
    rw [hm, hs]
    exact of_decide_eq_true hc_good

private lemma isTwoThreeOrientable_fin5_of_adj01 (G : SimpleGraph (Fin 5))
    (hsup : ∀ i : Fin 5, i ∈ G.support) (h01 : G.Adj 0 1) :
    IsTwoThreeOrientable G := by
  classical
  have hsup_univ : G.support = Set.univ := Set.eq_univ_of_forall hsup
  have hb01 : decide (G.Adj 0 1) = true := decide_eq_true h01
  have hex : ∀ i : Fin 5, ∃ j : Fin 5, j ≠ i ∧
      decide (G.Adj i j) = true ∧ decide (G.Adj j i) = true := fun i ↦ by
    rcases (SimpleGraph.mem_support G).mp (hsup i) with ⟨j, hj⟩
    exact ⟨j, hj.ne.symm, decide_eq_true hj, decide_eq_true hj.symm⟩
  have h2 :
      (decide (G.Adj 0 2) || decide (G.Adj 1 2) || decide (G.Adj 2 3) ||
        decide (G.Adj 2 4)) = true := by
    rcases hex 2 with ⟨j, _, _, _⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
      rfl | rfl | rfl | rfl | rfl <;> simp_all
  have h3 :
      (decide (G.Adj 0 3) || decide (G.Adj 1 3) || decide (G.Adj 2 3) ||
        decide (G.Adj 3 4)) = true := by
    rcases hex 3 with ⟨j, _, _, _⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
      rfl | rfl | rfl | rfl | rfl <;> simp_all
  have h4 :
      (decide (G.Adj 0 4) || decide (G.Adj 1 4) || decide (G.Adj 2 4) ||
        decide (G.Adj 3 4)) = true := by
    rcases hex 4 with ⟨j, _, _, _⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
      rfl | rfl | rfl | rfl | rfl <;> simp_all
  have hprop : fin5SubcaseProp (decide (G.Adj 0 2)) (decide (G.Adj 1 2)) := by
    cases decide (G.Adj 0 2) <;> cases decide (G.Adj 1 2)
    · exact fin5_check_ff
    · exact fin5_check_ft
    · exact fin5_check_tf
    · exact fin5_check_tt
  have hany := hprop _ _ _ _ _ _ _ h2 h3 h4
  obtain ⟨⟨c0, c1, c2, c3, c4⟩, hc_mem, hc_good⟩ := List.any_eq_true.mp hany
  rw [isTwoThreeOrientable_iff_counts]
  let f := boolTupleToFin5ZMod2 (c0, c1, c2, c3, c4)
  let eS : G.support ≃ Fin 5 :=
    ⟨fun v ↦ v.1, fun i ↦ ⟨i, hsup_univ.symm ▸ Set.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨f, (isFriendly_comp_equiv_iff eS f).mpr
    (isFriendly_of_mem_fin5BalancedBools hc_mem), ?_⟩
  dsimp only
  have hm : #G.edgeFinset =
      (true : Bool).toNat + (decide (G.Adj 0 2)).toNat + (decide (G.Adj 0 3)).toNat +
        (decide (G.Adj 0 4)).toNat + (decide (G.Adj 1 2)).toNat + (decide (G.Adj 1 3)).toNat +
        (decide (G.Adj 1 4)).toNat + (decide (G.Adj 2 3)).toNat + (decide (G.Adj 2 4)).toNat +
        (decide (G.Adj 3 4)).toNat := by
    rw [card_edgeFinset_eq_upper_sum]
    simp only [Fin.sum_univ_five, Fin.isValue, Fin.lt_def, Fin.val_zero, Fin.val_one,
      Fin.val_two, show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
      hb01, Nat.reduceLT, ↓reduceIte]
    omega
  have hs : #(G.edgeFinset.filter fun e ↦
        Sym2.lift ⟨(· == ·), sym2_zmod2_beq_comm⟩ (e.map f)) =
      (true && (c0 == c1)).toNat + (decide (G.Adj 0 2) && (c0 == c2)).toNat +
        (decide (G.Adj 0 3) && (c0 == c3)).toNat + (decide (G.Adj 0 4) && (c0 == c4)).toNat +
        (decide (G.Adj 1 2) && (c1 == c2)).toNat + (decide (G.Adj 1 3) && (c1 == c3)).toNat +
        (decide (G.Adj 1 4) && (c1 == c4)).toNat + (decide (G.Adj 2 3) && (c2 == c3)).toNat +
        (decide (G.Adj 2 4) && (c2 == c4)).toNat +
        (decide (G.Adj 3 4) && (c3 == c4)).toNat := by
    rw [card_mono_edgeFinset_eq_upper_sum]
    simp only [Fin.sum_univ_five, Fin.isValue, Fin.lt_def, Fin.val_zero, Fin.val_one,
      Fin.val_two, show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
      hb01, Nat.reduceLT, ↓reduceIte, f, boolTupleToFin5ZMod2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zmod2_ite_beq]
    omega
  rw [hm, hs]
  exact of_decide_eq_true hc_good

/-- Every simple graph on `Fin 5` is `(2,3)`-orientable. -/
theorem isTwoThreeOrientable_fin5 (G : SimpleGraph (Fin 5)) : IsTwoThreeOrientable G := by
  classical
  by_cases hsup : ∃ w : Fin 5, w ∉ G.support
  · rcases hsup with ⟨w, hw⟩
    rw [← comap_succAboveEmb_map_eq hw, map_isTwoThreeOrientable_iff]
    exact isTwoThreeOrientable_fin4 _
  · push Not at hsup
    rcases (SimpleGraph.mem_support G).mp (hsup 0) with ⟨v, h0v⟩
    let σ : Equiv.Perm (Fin 5) := Equiv.swap 1 v
    have hperm : IsVertexPermutation (vertexPermLinearOp σ) := by
      rw [isVertexPermutation_def]
      exact ⟨σ, vertexPermLinearOp_apply σ⟩
    rw [← mem_twoThreeOrientableSet,
      ← stronglyPreserves_iff.mp hperm.stronglyPreserves_twoThreeOrientableSet G,
      mem_twoThreeOrientableSet, vertexPermLinearOp_apply]
    refine isTwoThreeOrientable_fin5_of_adj01 (σ.simpleGraph G) (fun i ↦ ?_) ?_
    · rw [SimpleGraph.mem_support]
      rcases (SimpleGraph.mem_support G).mp (hsup (σ.symm i)) with ⟨u, hu⟩
      refine ⟨σ u, ?_⟩
      rw [Equiv.simpleGraph_apply, SimpleGraph.comap_adj]
      simpa using hu
    · rw [Equiv.simpleGraph_apply, SimpleGraph.comap_adj]
      have h0 : σ.symm 0 = 0 := by
        dsimp only [σ]
        rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 1) h0v.ne]
      have h1 : σ.symm 1 = v := by simp [σ]
      rwa [h0, h1]

end Fin5Orientability

/-- On `Fin 5`, the zero linear operator `⊥` strongly preserves
`twoThreeOrientableSet (Fin 5)`. -/
theorem bot_stronglyPreserves_twoThreeOrientableSet_fin5 :
    StronglyPreserves (⊥ : LinearOp (Fin 5)) (twoThreeOrientableSet (Fin 5)) := by
  rw [stronglyPreserves_iff]
  intro G
  simp [isTwoThreeOrientable_fin5]

/-- The zero linear operator `⊥` on `Fin 5` is not nonsingular. -/
theorem not_isNonsingular_bot_fin5 : ¬ IsNonsingular (⊥ : LinearOp (Fin 5)) := by
  rw [isNonsingular_iff]
  intro h
  have hbot : (⊤ : SimpleGraph (Fin 5)) = ⊥ := h ⊤ (SupBotHom.bot_apply ⊤)
  have hadj : (⊤ : SimpleGraph (Fin 5)).Adj 0 1 := by decide
  rw [hbot] at hadj
  exact hadj

/-! ### 3. Nonsingularity of Strong Preservers -/

private lemma exists_edge_map_eq_bot_of_ne_bot {T : LinearOp V} {X : SimpleGraph V}
    (hX : X ≠ ⊥) (hTX : T X = ⊥) :
    ∃ u v : V, u ≠ v ∧ T (SimpleGraph.fromEdgeSet {s(u, v)}) = ⊥ := by
  obtain ⟨e, heX⟩ := SimpleGraph.edgeSet_nonempty.mpr hX
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : u ≠ v := X.ne_of_adj heX
    have hle : SimpleGraph.fromEdgeSet {s(u, v)} ≤ X :=
      (fromEdgeSet_singleton_le_iff huv).mpr heX
    refine ⟨u, v, huv, le_bot_iff.mp ?_⟩
    rw [← hTX]
    exact OrderHomClass.mono T hle

private lemma exists_embedding_pair [Fintype V] {W : Type*} [Fintype W]
    (hn : Fintype.card W ≤ Fintype.card V) {i₀ i₁ : W} (hi : i₀ ≠ i₁) {u v : V} (huv : u ≠ v) :
    ∃ emb : W ↪ V, emb i₀ = u ∧ emb i₁ = v := by
  classical
  let emb₀ : W ↪ V :=
    (Fintype.equivFin W).toEmbedding.trans
      ((Fin.castLEEmb hn).trans (Fintype.equivFin V).symm.toEmbedding)
  have h01 : emb₀ i₀ ≠ emb₀ i₁ := fun h ↦ hi (emb₀.injective h)
  let σ₁ : Equiv.Perm V := Equiv.swap (emb₀ i₀) u
  have hb' : σ₁ (emb₀ i₁) ≠ u := by
    have : σ₁ (emb₀ i₁) ≠ σ₁ (emb₀ i₀) := fun h ↦ h01 (σ₁.injective h).symm
    rwa [Equiv.swap_apply_left] at this
  let σ₂ : Equiv.Perm V := Equiv.swap (σ₁ (emb₀ i₁)) v
  refine ⟨emb₀.trans (σ₁.trans σ₂).toEmbedding, ?_, ?_⟩
  · change σ₂ (σ₁ (emb₀ i₀)) = u
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb'.symm huv]
  · change σ₂ (σ₁ (emb₀ i₁)) = v
    exact Equiv.swap_apply_left _ _

private lemma isNonsingular_of_forbidden_pattern [Fintype V] {W : Type*} [Fintype W]
    (hn : Fintype.card W ≤ Fintype.card V) {X : Set (SimpleGraph V)} {T : LinearOp V}
    (hT : StronglyPreserves T X) (K : SimpleGraph W) {i₀ i₁ : W} (hK01 : K.Adj i₀ i₁)
    (hmap_not : ∀ emb : W ↪ V, K.map emb ∉ X)
    (hmap_sdiff : ∀ emb : W ↪ V, (K \ SimpleGraph.fromEdgeSet {s(i₀, i₁)}).map emb ∈ X) :
    IsNonsingular T := by
  rw [isNonsingular_iff]
  intro G hTG
  by_contra hG
  obtain ⟨u, v, huv, hTE⟩ := exists_edge_map_eq_bot_of_ne_bot hG hTG
  obtain ⟨emb, hemb0, hemb1⟩ := exists_embedding_pair hn hK01.ne huv
  let K' : SimpleGraph W := K \ SimpleGraph.fromEdgeSet {s(i₀, i₁)}
  let E : SimpleGraph V := SimpleGraph.fromEdgeSet {s(u, v)}
  have hdecomp : K.map emb = K'.map emb ⊔ E := by
    apply le_antisymm
    · intro x y hxy
      rw [SimpleGraph.map_adj] at hxy
      rcases hxy with ⟨a, b, hab, rfl, rfl⟩
      by_cases heq : s(a, b) = s(i₀, i₁)
      · right
        have hxy_ne : emb a ≠ emb b := fun h ↦ hab.ne (emb.injective h)
        have hs : s(emb a, emb b) = s(u, v) := by
          rw [← hemb0, ← hemb1]
          exact congrArg (Sym2.map emb) heq
        exact ⟨Set.mem_singleton_iff.mpr hs, hxy_ne⟩
      · left
        rw [SimpleGraph.map_adj]
        refine ⟨a, b, ⟨hab, ?_⟩, rfl, rfl⟩
        intro hE₀
        exact heq (Set.mem_singleton_iff.mp hE₀.1)
    · refine sup_le (fun _ _ h ↦ ?_) ?_
      · rw [SimpleGraph.map_adj] at h ⊢
        rcases h with ⟨a, b, hab, rfl, rfl⟩
        exact ⟨a, b, hab.1, rfl, rfl⟩
      · rw [fromEdgeSet_singleton_le_iff huv, SimpleGraph.mem_edgeSet, SimpleGraph.map_adj]
        exact ⟨i₀, i₁, hK01, hemb0, hemb1⟩
  have hTH : T (K.map emb) = T (K'.map emb) := by
    rw [hdecomp, map_sup, hTE, sup_bot_eq]
  have hiff := stronglyPreserves_iff.mp hT
  have hmem : K.map emb ∈ X :=
    (hiff (K.map emb)).mp (hTH ▸ (hiff (K'.map emb)).mpr (hmap_sdiff emb))
  exact hmap_not emb hmem

private lemma isAddCordial_twoK2_sdiff :
    IsAddCordial
      (SimpleGraph.twoK2Graph \ SimpleGraph.fromEdgeSet {s(Sum.inl (0 : Fin 2), Sum.inl 1)}) := by
  let K' : SimpleGraph (Fin 2 ⊕ Fin 2) :=
    SimpleGraph.twoK2Graph \ SimpleGraph.fromEdgeSet {s(Sum.inl (0 : Fin 2), Sum.inl 1)}
  let inst : DecidableRel K'.Adj := inferInstanceAs (DecidableRel
    (SimpleGraph.twoK2Graph \ SimpleGraph.fromEdgeSet {s(Sum.inl (0 : Fin 2), Sum.inl 1)}).Adj)
  exact @isAddCordial_of_card_edgeFinset_eq_one (Fin 2 ⊕ Fin 2) _ K' inst (by decide)

private lemma isProdCordial_cycleGraph_four_sdiff :
    IsProdCordial (SimpleGraph.cycleGraph 4 \ SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1)}) := by
  let K' : SimpleGraph (Fin 4) :=
    SimpleGraph.cycleGraph 4 \ SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1)}
  let inst : DecidableRel K'.Adj :=
    inferInstanceAs (DecidableRel
      (SimpleGraph.cycleGraph 4 \ SimpleGraph.fromEdgeSet {s((0 : Fin 4), 1)}).Adj)
  exact @isProdCordial_of_card_edgeFinset_le_three (Fin 4) _ K' inst (by decide)

private lemma isTwoThreeOrientable_threeK2_sdiff :
    IsTwoThreeOrientable
      (threeK2Graph \ SimpleGraph.fromEdgeSet {s((0 : Fin 6), 1)}) := by
  let K' : SimpleGraph (Fin 6) := threeK2Graph \ SimpleGraph.fromEdgeSet {s((0 : Fin 6), 1)}
  let inst : DecidableRel K'.Adj :=
    inferInstanceAs
      (DecidableRel (threeK2Graph \ SimpleGraph.fromEdgeSet {s((0 : Fin 6), 1)}).Adj)
  exact @isTwoThreeOrientable_of_card_edgeFinset_le_two (Fin 6) _ K' inst (by decide)

/-- For `4 ≤ Fintype.card V`, every linear operator strongly preserving `addCordialSet V` is
nonsingular. -/
theorem isNonsingular_of_stronglyPreserves_addCordialSet [Fintype V] (hn : 4 ≤ Fintype.card V)
    {T : LinearOp V} (hT : StronglyPreserves T (addCordialSet V)) : IsNonsingular T := by
  refine isNonsingular_of_forbidden_pattern (W := Fin 2 ⊕ Fin 2) (by simpa using hn) hT
    SimpleGraph.twoK2Graph (i₀ := .inl 0) (i₁ := .inl 1) (by decide)
    (fun emb ↦ ?_) (fun emb ↦ ?_)
  · rw [mem_addCordialSet, map_isAddCordial_iff]
    exact not_isAddCordial_twoK2
  · rw [mem_addCordialSet, map_isAddCordial_iff]
    exact isAddCordial_twoK2_sdiff

/-- For `4 ≤ Fintype.card V`, every linear operator strongly preserving `prodCordialSet V` is
nonsingular. -/
theorem isNonsingular_of_stronglyPreserves_prodCordialSet [Fintype V] (hn : 4 ≤ Fintype.card V)
    {T : LinearOp V} (hT : StronglyPreserves T (prodCordialSet V)) : IsNonsingular T := by
  refine isNonsingular_of_forbidden_pattern (W := Fin 4) (by simpa using hn) hT
    (SimpleGraph.cycleGraph 4) (i₀ := 0) (i₁ := 1) (by decide) (fun emb ↦ ?_) (fun emb ↦ ?_)
  · rw [mem_prodCordialSet, map_isProdCordial_iff]
    exact not_isProdCordial_cycleGraph_four
  · rw [mem_prodCordialSet, map_isProdCordial_iff]
    exact isProdCordial_cycleGraph_four_sdiff

/-- For `6 ≤ Fintype.card V`, every linear operator strongly preserving
`twoThreeOrientableSet V` is nonsingular. -/
theorem isNonsingular_of_stronglyPreserves_twoThreeOrientableSet [Fintype V]
    (hn : 6 ≤ Fintype.card V) {T : LinearOp V}
    (hT : StronglyPreserves T (twoThreeOrientableSet V)) : IsNonsingular T := by
  refine isNonsingular_of_forbidden_pattern (W := Fin 6) (by simpa using hn) hT threeK2Graph
    (i₀ := 0) (i₁ := 1) (by decide) (fun emb ↦ ?_) (fun emb ↦ ?_)
  · rw [mem_twoThreeOrientableSet, map_isTwoThreeOrientable_iff]
    exact not_isTwoThreeOrientable_threeK2Graph
  · rw [mem_twoThreeOrientableSet, map_isTwoThreeOrientable_iff]
    exact isTwoThreeOrientable_threeK2_sdiff

/-! ### 4. Idempotent Strong Preservers Map Edge Graphs to Edge Graphs and Are Bijective -/

private lemma isEdgeGraph_apply_of_idempotent_extremal [Finite V]
    {X : Set (SimpleGraph V)} {maxE : ℕ} {L : LinearOp V}
    (hidem : L.comp L = L) (hL : StronglyPreserves L X) (hns : IsNonsingular L)
    (hub : ∀ G ∈ X, G.edgeSet.ncard ≤ maxE)
    (haw : ∀ e f : Sym2 V, e ∈ (⊤ : SimpleGraph V).edgeSet → f ∈ (⊤ : SimpleGraph V).edgeSet →
      e ≠ f → ∃ G ∈ X, G.edgeSet.ncard = maxE ∧ e ∈ G.edgeSet ∧ f ∉ G.edgeSet)
    {E : SimpleGraph V} (hE : IsEdgeGraph E) : IsEdgeGraph (L E) := by
  obtain ⟨e, heTop, rfl⟩ := isEdgeGraph_def _ ▸ hE
  by_contra hnot
  have hE_ne : SimpleGraph.fromEdgeSet {e} ≠ ⊥ := (isEdgeGraph_iff_atom.mp hE).1
  have hLE_ne : L (SimpleGraph.fromEdgeSet {e}) ≠ ⊥ :=
    fun hbot ↦ hE_ne (isNonsingular_iff.mp hns _ hbot)
  obtain ⟨f₀, hf₀⟩ := SimpleGraph.edgeSet_nonempty.mpr hLE_ne
  have hex_ne : ∃ f ∈ (L (SimpleGraph.fromEdgeSet {e})).edgeSet, e ≠ f := by
    by_contra hall
    push Not at hall
    have heq_set : (L (SimpleGraph.fromEdgeSet {e})).edgeSet = {e} := by
      ext x
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hx ↦ (hall x hx).symm, fun hx ↦ ?_⟩
      rw [hx.trans (hall f₀ hf₀)]
      exact hf₀
    exact hnot (isEdgeGraph_iff_ncard_edgeSet_eq_one.mpr (by rw [heq_set, Set.ncard_singleton]))
  rcases hex_ne with ⟨f, hfLE, hne⟩
  have hfTop : f ∈ (⊤ : SimpleGraph V).edgeSet := SimpleGraph.edgeSet_mono le_top hfLE
  obtain ⟨G, hGX, hGcard, heG, hfG⟩ := haw e f heTop hfTop hne
  have hEG : SimpleGraph.fromEdgeSet {e} ≤ G := (fromEdgeSet_singleton_le_iff heTop).mpr heG
  have hL_eq : L (G ⊔ L (SimpleGraph.fromEdgeSet {e})) = L G := by
    have hLL : L (L (SimpleGraph.fromEdgeSet {e})) = L (SimpleGraph.fromEdgeSet {e}) :=
      DFunLike.congr_fun hidem _
    rw [map_sup, hLL, ← map_sup, sup_eq_left.mpr hEG]
  have hsup_mem : G ⊔ L (SimpleGraph.fromEdgeSet {e}) ∈ X :=
    (stronglyPreserves_iff.mp hL _).mp (hL_eq ▸ (stronglyPreserves_iff.mp hL G).mpr hGX)
  have hle_max : (G ⊔ L (SimpleGraph.fromEdgeSet {e})).edgeSet.ncard ≤ maxE :=
    hub _ hsup_mem
  have hssub : G.edgeSet ⊂ (G ⊔ L (SimpleGraph.fromEdgeSet {e})).edgeSet := by
    rw [SimpleGraph.edgeSet_sup]
    exact ⟨Set.subset_union_left, fun hsub ↦ hfG (hsub (Set.mem_union_right _ hfLE))⟩
  have hlt : maxE < (G ⊔ L (SimpleGraph.fromEdgeSet {e})).edgeSet.ncard := by
    rw [← hGcard]
    exact Set.ncard_lt_ncard hssub (Set.toFinite _)
  omega

/-- For `4 ≤ Fintype.card V`, an idempotent strong preserver of `addCordialSet V` maps edge
graphs to edge graphs. -/
theorem isEdgeGraph_apply_of_idempotent_addCordial [Fintype V] (hn : 4 ≤ Fintype.card V)
    {L : LinearOp V} (hidem : L.comp L = L) (hL : StronglyPreserves L (addCordialSet V))
    {E : SimpleGraph V} (hE : IsEdgeGraph E) : IsEdgeGraph (L E) :=
  isEdgeGraph_apply_of_idempotent_extremal hidem hL
    (isNonsingular_of_stronglyPreserves_addCordialSet hn hL)
    (fun G hG ↦ ncard_edgeSet_le_of_isAddCordial G (mem_addCordialSet.mp hG))
    (fun e f he hf hne ↦ by
      obtain ⟨G, hG, hrest⟩ := exists_isAddCordial_maxEdges_edge_avoiding hn e f he hf hne
      exact ⟨G, mem_addCordialSet.mpr hG, hrest⟩) hE

/-- For `4 ≤ Fintype.card V`, an idempotent strong preserver of `prodCordialSet V` maps edge
graphs to edge graphs. -/
theorem isEdgeGraph_apply_of_idempotent_prodCordial [Fintype V] (hn : 4 ≤ Fintype.card V)
    {L : LinearOp V} (hidem : L.comp L = L) (hL : StronglyPreserves L (prodCordialSet V))
    {E : SimpleGraph V} (hE : IsEdgeGraph E) : IsEdgeGraph (L E) :=
  isEdgeGraph_apply_of_idempotent_extremal hidem hL
    (isNonsingular_of_stronglyPreserves_prodCordialSet hn hL)
    (fun G hG ↦ ncard_edgeSet_le_of_isProdCordial G (mem_prodCordialSet.mp hG))
    (fun e f he hf hne ↦ by
      obtain ⟨G, hG, hrest⟩ := exists_isProdCordial_maxEdges_edge_avoiding hn e f he hf hne
      exact ⟨G, mem_prodCordialSet.mpr hG, hrest⟩) hE

/-- For `6 ≤ Fintype.card V`, an idempotent strong preserver of `twoThreeOrientableSet V` maps
edge graphs to edge graphs. -/
theorem isEdgeGraph_apply_of_idempotent_twoThreeOrientable [Fintype V] (hn : 6 ≤ Fintype.card V)
    {L : LinearOp V} (hidem : L.comp L = L) (hL : StronglyPreserves L (twoThreeOrientableSet V))
    {E : SimpleGraph V} (hE : IsEdgeGraph E) : IsEdgeGraph (L E) :=
  isEdgeGraph_apply_of_idempotent_extremal hidem hL
    (isNonsingular_of_stronglyPreserves_twoThreeOrientableSet hn hL)
    (fun G hG ↦ ncard_edgeSet_le_of_isTwoThreeOrientable G (mem_twoThreeOrientableSet.mp hG))
    (fun e f he hf hne ↦ by
      obtain ⟨G, hG, hrest⟩ :=
        exists_isTwoThreeOrientable_maxEdges_edge_avoiding hn e f he hf hne
      exact ⟨G, mem_twoThreeOrientableSet.mpr hG, hrest⟩) hE

private lemma bijective_of_mapsTo_injOn_isEdgeGraph [Finite V] {T : LinearOp V}
    (hmap : ∀ E : SimpleGraph V, IsEdgeGraph E → IsEdgeGraph (T E))
    (hinj : Set.InjOn T {E : SimpleGraph V | IsEdgeGraph E}) : Bijective T := by
  classical
  let _ := Fintype.ofFinite V
  have _ : Finite (SimpleGraph V) :=
    Finite.of_injective SimpleGraph.Adj fun _ _ ↦ SimpleGraph.ext
  let φ : {E : SimpleGraph V // IsEdgeGraph E} → {E : SimpleGraph V // IsEdgeGraph E} :=
    fun x ↦ ⟨T x.1, hmap x.1 x.2⟩
  have hφ_inj : Injective φ := fun x y hxy ↦
    Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy))
  have hφ_surj : Surjective φ := Finite.injective_iff_surjective.mp hφ_inj
  rw [← linearOp_surjective_iff_bijective]
  intro H
  let g : Sym2 V → SimpleGraph V := fun e ↦
    if h : IsEdgeGraph (SimpleGraph.fromEdgeSet {e}) then
      (hφ_surj ⟨SimpleGraph.fromEdgeSet {e}, h⟩).choose.1
    else ⊥
  refine ⟨H.edgeFinset.sup g, ?_⟩
  rw [map_finset_sup]
  have hcongr : H.edgeFinset.sup (T ∘ g) =
      H.edgeFinset.sup (fun e ↦ SimpleGraph.fromEdgeSet {e}) := by
    refine Finset.sup_congr rfl fun e he ↦ ?_
    have heTop : e ∈ (⊤ : SimpleGraph V).edgeSet :=
      SimpleGraph.edgeSet_mono le_top (H.mem_edgeFinset.mp he)
    have hEdge : IsEdgeGraph (SimpleGraph.fromEdgeSet {e}) := by
      rw [isEdgeGraph_def]
      exact ⟨e, heTop, rfl⟩
    dsimp only [Function.comp_apply, g]
    split_ifs
    exact congrArg Subtype.val (hφ_surj ⟨SimpleGraph.fromEdgeSet {e}, hEdge⟩).choose_spec
  rw [hcongr]
  exact (LinearOp.sup_edgeFinset (SupBotHom.id (SimpleGraph V)) H).symm

private lemma bijective_of_extremal_and_mapsTo_isEdgeGraph [Finite V]
    {X : Set (SimpleGraph V)} {maxE : ℕ} {L : LinearOp V}
    (hL : StronglyPreserves L X)
    (hmap : ∀ E : SimpleGraph V, IsEdgeGraph E → IsEdgeGraph (L E))
    (hub : ∀ G ∈ X, G.edgeSet.ncard ≤ maxE)
    (haw : ∀ e f : Sym2 V, e ∈ (⊤ : SimpleGraph V).edgeSet → f ∈ (⊤ : SimpleGraph V).edgeSet →
      e ≠ f → ∃ G ∈ X, G.edgeSet.ncard = maxE ∧ e ∈ G.edgeSet ∧ f ∉ G.edgeSet) :
    Bijective L := by
  refine bijective_of_mapsTo_injOn_isEdgeGraph hmap fun E hE F hF hLEF ↦ ?_
  by_contra hEF
  rw [Set.mem_ofPred_eq, isEdgeGraph_def] at hE hF
  rcases hE with ⟨e, heTop, rfl⟩
  rcases hF with ⟨f, hfTop, rfl⟩
  have hne : e ≠ f := fun h ↦ hEF (by subst h; rfl)
  obtain ⟨G, hGX, hGcard, heG, hfG⟩ := haw e f heTop hfTop hne
  have hEG : SimpleGraph.fromEdgeSet {e} ≤ G := (fromEdgeSet_singleton_le_iff heTop).mpr heG
  have hLG_eq : L (G ⊔ SimpleGraph.fromEdgeSet {f}) = L G := by
    rw [map_sup, ← hLEF, ← map_sup, sup_eq_left.mpr hEG]
  have hGF_mem : G ⊔ SimpleGraph.fromEdgeSet {f} ∈ X :=
    (stronglyPreserves_iff.mp hL _).mp (hLG_eq ▸ (stronglyPreserves_iff.mp hL G).mpr hGX)
  have hle_max : (G ⊔ SimpleGraph.fromEdgeSet {f}).edgeSet.ncard ≤ maxE := hub _ hGF_mem
  have hf_mem : f ∈ (SimpleGraph.fromEdgeSet {f}).edgeSet := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact ⟨Set.mem_singleton f, (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet hfTop⟩
  have hssub : G.edgeSet ⊂ (G ⊔ SimpleGraph.fromEdgeSet {f}).edgeSet := by
    rw [SimpleGraph.edgeSet_sup]
    exact ⟨Set.subset_union_left, fun hsub ↦ hfG (hsub (Set.mem_union_right _ hf_mem))⟩
  have hlt : maxE < (G ⊔ SimpleGraph.fromEdgeSet {f}).edgeSet.ncard := by
    rw [← hGcard]
    exact Set.ncard_lt_ncard hssub (Set.toFinite _)
  omega

/-- For `4 ≤ Fintype.card V`, every idempotent strong preserver of `addCordialSet V` is
bijective. -/
theorem bijective_of_idempotent_addCordial [Fintype V] (hn : 4 ≤ Fintype.card V)
    {L : LinearOp V} (hidem : L.comp L = L) (hL : StronglyPreserves L (addCordialSet V)) :
    Bijective L :=
  bijective_of_extremal_and_mapsTo_isEdgeGraph hL
    (fun _ hE ↦ isEdgeGraph_apply_of_idempotent_addCordial hn hidem hL hE)
    (fun G hG ↦ ncard_edgeSet_le_of_isAddCordial G (mem_addCordialSet.mp hG))
    (fun e f he hf hne ↦ by
      obtain ⟨G, hG, hrest⟩ := exists_isAddCordial_maxEdges_edge_avoiding hn e f he hf hne
      exact ⟨G, mem_addCordialSet.mpr hG, hrest⟩)

/-- For `4 ≤ Fintype.card V`, every idempotent strong preserver of `prodCordialSet V` is
bijective. -/
theorem bijective_of_idempotent_prodCordial [Fintype V] (hn : 4 ≤ Fintype.card V)
    {L : LinearOp V} (hidem : L.comp L = L) (hL : StronglyPreserves L (prodCordialSet V)) :
    Bijective L :=
  bijective_of_extremal_and_mapsTo_isEdgeGraph hL
    (fun _ hE ↦ isEdgeGraph_apply_of_idempotent_prodCordial hn hidem hL hE)
    (fun G hG ↦ ncard_edgeSet_le_of_isProdCordial G (mem_prodCordialSet.mp hG))
    (fun e f he hf hne ↦ by
      obtain ⟨G, hG, hrest⟩ := exists_isProdCordial_maxEdges_edge_avoiding hn e f he hf hne
      exact ⟨G, mem_prodCordialSet.mpr hG, hrest⟩)

/-- For `6 ≤ Fintype.card V`, every idempotent strong preserver of `twoThreeOrientableSet V` is
bijective. -/
theorem bijective_of_idempotent_twoThreeOrientable [Fintype V] (hn : 6 ≤ Fintype.card V)
    {L : LinearOp V} (hidem : L.comp L = L)
    (hL : StronglyPreserves L (twoThreeOrientableSet V)) : Bijective L :=
  bijective_of_extremal_and_mapsTo_isEdgeGraph hL
    (fun _ hE ↦ isEdgeGraph_apply_of_idempotent_twoThreeOrientable hn hidem hL hE)
    (fun G hG ↦ ncard_edgeSet_le_of_isTwoThreeOrientable G (mem_twoThreeOrientableSet.mp hG))
    (fun e f he hf hne ↦ by
      obtain ⟨G, hG, hrest⟩ :=
        exists_isTwoThreeOrientable_maxEdges_edge_avoiding hn e f he hf hne
      exact ⟨G, mem_twoThreeOrientableSet.mpr hG, hrest⟩)

/-! ### 5. Bijectivity of General Strong Preservers -/

private lemma bijective_of_idempotent_bijective_class [Finite V] {X : Set (SimpleGraph V)}
    {T : LinearOp V} (hT : StronglyPreserves T X)
    (hclass : ∀ L : LinearOp V, L.comp L = L → StronglyPreserves L X → Bijective L) :
    Bijective T := by
  have _ : Finite (SimpleGraph V) :=
    Finite.of_injective SimpleGraph.Adj fun _ _ ↦ SimpleGraph.ext
  obtain ⟨d, hd, hidem_fn⟩ := exists_idempotent_iterate (T : SimpleGraph V → SimpleGraph V)
  let L : LinearOp V := linearOpIter T d
  have hidem : L.comp L = L := by
    apply SupBotHom.ext
    intro G
    simp only [SupBotHom.comp_apply, L, linearOpIter_apply]
    exact congrFun hidem_fn G
  have hbijL : Bijective L := hclass L hidem (hT.iter d)
  have hcoeL : (L : SimpleGraph V → SimpleGraph V) = T^[d] := funext (linearOpIter_apply T d)
  have hbij_d : Bijective (T^[d]) := hcoeL ▸ hbijL
  have hid : (T^[d]) = id := bijective_idempotent_eq_id hbij_d hidem_fn
  rw [← linearOp_injective_iff_bijective]
  intro A B hTAB
  have hit := congrArg (T^[d - 1]) hTAB
  have hd_succ : (d - 1).succ = d := by omega
  rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, hd_succ, hid] at hit
  exact hit

/-- For `4 ≤ Fintype.card V`, every linear operator strongly preserving `addCordialSet V` is
bijective. -/
theorem LinearOp.bijective_of_stronglyPreserves_addCordialSet [Fintype V]
    (hn : 4 ≤ Fintype.card V) {T : LinearOp V}
    (hT : StronglyPreserves T (addCordialSet V)) : Bijective T :=
  bijective_of_idempotent_bijective_class hT
    fun _ hidem hL ↦ bijective_of_idempotent_addCordial hn hidem hL

/-- For `4 ≤ Fintype.card V`, every linear operator strongly preserving `prodCordialSet V` is
bijective. -/
theorem LinearOp.bijective_of_stronglyPreserves_prodCordialSet [Fintype V]
    (hn : 4 ≤ Fintype.card V) {T : LinearOp V}
    (hT : StronglyPreserves T (prodCordialSet V)) : Bijective T :=
  bijective_of_idempotent_bijective_class hT
    fun _ hidem hL ↦ bijective_of_idempotent_prodCordial hn hidem hL

/-- For `6 ≤ Fintype.card V`, every linear operator strongly preserving
`twoThreeOrientableSet V` is bijective. -/
theorem LinearOp.bijective_of_stronglyPreserves_twoThreeOrientableSet [Fintype V]
    (hn : 6 ≤ Fintype.card V) {T : LinearOp V}
    (hT : StronglyPreserves T (twoThreeOrientableSet V)) : Bijective T :=
  bijective_of_idempotent_bijective_class hT
    fun _ hidem hL ↦ bijective_of_idempotent_twoThreeOrientable hn hidem hL

end Papers.arxiv_2408_13853
