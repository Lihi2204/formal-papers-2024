module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Falvey, Heewon Hah, William
   Sheppard, Brian Sittinger, Rico Vicente, "Enumerating Diagonalizable Matrices over
   $\mathbb{Z}_{p^k}$", arXiv:2412.11358v1, https://arxiv.org/abs/2412.11358. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11358.DiagonalCentralizer
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.Sym.Sym2

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases

/-!
# Valuation Graphs, Permissible Spanning Trees, and Linked-Cell Enumeration

Formalization of Section 5 (Subsections 5.1–5.2, lines 335–654, through Theorem 5.1
`\label{thm:linked}`) of Falvey, Hah, Sheppard, Sittinger, and Vicente,
*Enumerating Diagonalizable Matrices over $\mathbb{Z}_{p^k}$* (`arXiv:2412.11358v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Valuation graphs (`Subsection 5.1`)**: `ValuationGraph`, `ValuationGraph.symWeight`,
  `diagonalValuationGraph`, `distinctWeights`, `card_distinctWeights_le`, `pVal_zmod_eq_of_val`.
* **Threshold graphs, trees & reconstruction (`Subsections 5.1–5.2`)**:
  `ValuationGraph.thresholdGraph`, `ValuationGraph.thresholdGraph_clique_of_reachable`,
  `ValuationGraph.thresholdGraphWrong`, `thresholdGraphWrong_erratum_witness`, `pathMinWeightOn`,
  `pathMinWeight`, `IsPermissibleSpanningTree`, `isPermissibleSpanningTree_iff_pathMinWeight`,
  `exists_isPermissibleSpanningTree`, `unique_of_isPermissibleSpanningTree`,
  `reconstructValuationGraph`, `reconstructValuationGraph_isPermissible`,
  `reconstructValuationGraph_eq_of_isPermissible`.
* **Linked cells & linked-cell enumeration (`Subsection 5.2`)**: `AreLinked`,
  `areLinked_iff_reachable`, `linkedCells`, `WeightedAut`, `WeightedIso`, `ValuationRealizations`,
  `isoClassCount`, `diagSym_comp_perm`, `isoClassCount_eq_typeClassCount`,
  `natCard_subgroup_mul_eq_realizations`, `natCard_weightedAut_mul_isoClassCount`, `phiFactor`,
  `prod_linkedCells_eq_prod_of_map`, `walk_comp_eq_of_adj`, `card_isoClassCount_eq_linked_prod`,
  `card_isoClassCount_rat_eq_linked_prod`.

## Source correspondence

* Subsection 5.1 (`arXiv:2412.11358v1`, lines 383–437):
  * Valuation graph definition: `ValuationGraph`, `diagonalValuationGraph`.
  * `\label{thm:triangleinequality}`: `ValuationGraph.ultrametric`,
    `ValuationGraph.ultrametric_eq_min_of_ne`.
  * `\label{thm:number_of_weights}`: `distinctWeights`, `card_distinctWeights_le`.
* Subsection 5.2 (`arXiv:2412.11358v1`, lines 454–651):
  * Permissible spanning trees and reconstruction (Proposition 5.2):
    `ValuationGraph.thresholdGraph`, `IsPermissibleSpanningTree`,
    `exists_isPermissibleSpanningTree`, `unique_of_isPermissibleSpanningTree`,
    `reconstructValuationGraph`, `reconstructValuationGraph_eq_of_isPermissible`,
    `ValuationGraph.thresholdGraphWrong`, `thresholdGraphWrong_erratum_witness`.
  * Linked edges and linked cells: `AreLinked`, `areLinked_iff_reachable`, `linkedCells`.
  * `\label{thm:linked}`: `phiFactor`, `card_isoClassCount_eq_linked_prod`,
    `card_isoClassCount_rat_eq_linked_prod`.

## Formalization Notes

* Section 5.2 (`arXiv:2412.11358v1`, line 467): $G_{a_i}$ is written as keeping edges of weight
  $\le a_i$ rather than $\ge a_i$, reversing $G_{a_1} \supseteq G_{a_2}$ for $a_1 < a_2$ and
  breaking component completeness on $\mathrm{diag}(0, 1, 3)$ over $\mathbb{Z}_9$
  (`thresholdGraphWrong_erratum_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2412_11358

/-! ### 1. Valuation Graphs and the Ultrametric Bound on Distinct Weights -/

section ValuationGraphCore

/-- A valuation graph on `V`: symmetric `ℕ`-valued weights (`0` on the diagonal) satisfying the
non-Archimedean ultrametric inequality on distinct vertices. -/
@[ext] structure ValuationGraph (V : Type*) where
  /-- Edge weight between two vertices (`0` on the diagonal). -/
  weight : V → V → ℕ
  /-- Diagonal pairs have weight `0`. -/
  weight_diag : ∀ v, weight v v = 0
  /-- Edge weights are symmetric. -/
  weight_symm : ∀ u v, weight u v = weight v u
  /-- Non-Archimedean triangle inequality on distinct vertices. -/
  ultrametric : ∀ ⦃a b c : V⦄, a ≠ b → a ≠ c → b ≠ c →
    min (weight a b) (weight a c) ≤ weight b c

namespace ValuationGraph
/-- Diagonal weight in a valuation graph is `0`. -/
@[simp, grind =] theorem weight_self {V : Type*} (G : ValuationGraph V) (v : V) :
    G.weight v v = 0 := G.weight_diag v
/-- Symmetry wrapper for `ValuationGraph.weight`. -/
theorem weight_comm {V : Type*} (G : ValuationGraph V) (u v : V) :
    G.weight u v = G.weight v u := G.weight_symm u v
/-- Strong ultrametric equality when `G.weight a b ≠ G.weight a c`. -/
theorem ultrametric_eq_min_of_ne {V : Type*} (G : ValuationGraph V) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hne : G.weight a b ≠ G.weight a c) :
    G.weight b c = min (G.weight a b) (G.weight a c) := by
  have h1 := G.ultrametric hab hac hbc; have h2 := G.ultrametric hab.symm hbc hac
  have h3 := G.ultrametric hac.symm hbc.symm hab
  rw [G.weight_symm b a] at h2; rw [G.weight_symm c a, G.weight_symm c b] at h3; omega
/-- Edge weight evaluated on an unordered vertex pair `Sym2 V`. -/
def symWeight {V : Type*} (G : ValuationGraph V) : Sym2 V → ℕ := Sym2.lift ⟨G.weight, G.weight_symm⟩
/-- Definitional unfolding of `ValuationGraph.symWeight`. -/
theorem symWeight_def {V : Type*} (G : ValuationGraph V) :
    G.symWeight = Sym2.lift ⟨G.weight, G.weight_symm⟩ := rfl
/-- Evaluation of `ValuationGraph.symWeight` on `s(u, v)`. -/
@[simp, grind =] theorem symWeight_mk {V : Type*} (G : ValuationGraph V) (u v : V) :
    G.symWeight s(u, v) = G.weight u v := rfl
end ValuationGraph

/-- Valuation graph of an injective tuple `d : Fin g → ZMod (p ^ k)` of diagonal entries. -/
def diagonalValuationGraph {g p k : ℕ} [Fact p.Prime] (d : Fin g → ZMod (p ^ k))
    (_hd : Function.Injective d) : ValuationGraph (Fin g) where
  weight i j := if i = j then 0 else pVal p k (d i - d j)
  weight_diag _ := ite_eq_left rfl
  weight_symm i j := by
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij),
        show d j - d i = -(d i - d j) by ring, pVal_neg]
  ultrametric a b c hab hac hbc := by
    rw [ite_eq_right hab, ite_eq_right hac, ite_eq_right hbc]
    exact pVal_sub_ge_min (d a) (d b) (d c)
/-- Definitional unfolding of `diagonalValuationGraph`. -/
theorem diagonalValuationGraph_def {g p k : ℕ} [Fact p.Prime] (d : Fin g → ZMod (p ^ k))
    (hd : Function.Injective d) : (diagonalValuationGraph d hd).weight =
      fun i j ↦ if i = j then 0 else pVal p k (d i - d j) := rfl
/-- Entrywise evaluation of `(diagonalValuationGraph d hd).weight`. -/
@[simp, grind =] theorem diagonalValuationGraph_weight {g p k : ℕ} [Fact p.Prime]
    {d : Fin g → ZMod (p ^ k)} (hd : Function.Injective d) (i j : Fin g) :
    (diagonalValuationGraph d hd).weight i j = if i = j then 0 else pVal p k (d i - d j) := rfl
/-- Off-diagonal evaluation of `(diagonalValuationGraph d hd).weight`. -/
theorem diagonalValuationGraph_weight_of_ne {g p k : ℕ} [Fact p.Prime]
    {d : Fin g → ZMod (p ^ k)} (hd : Function.Injective d) {i j : Fin g} (hij : i ≠ j) :
    (diagonalValuationGraph d hd).weight i j = pVal p k (d i - d j) := ite_eq_right hij
/-- Every off-diagonal weight in `diagonalValuationGraph d hd` is strictly less than `k`. -/
theorem diagonalValuationGraph_weight_lt {g p k : ℕ} [Fact p.Prime]
    {d : Fin g → ZMod (p ^ k)} (hd : Function.Injective d) {i j : Fin g} (hij : i ≠ j) :
    (diagonalValuationGraph d hd).weight i j < k := by
  rw [diagonalValuationGraph_weight_of_ne hd hij]
  exact pVal_lt_of_ne_zero (sub_ne_zero.mpr (hd.ne hij))

/-- Finite set of distinct edge weights appearing on pairs of distinct vertices of `G`. -/
def distinctWeights {V : Type*} (G : ValuationGraph V) [Fintype V] : Finset ℕ :=
  (Finset.univ : Finset V).offDiag.image fun uv ↦ G.weight uv.1 uv.2
/-- Definitional unfolding of `distinctWeights`. -/
theorem distinctWeights_def {V : Type*} (G : ValuationGraph V) [Fintype V] :
    distinctWeights G = (Finset.univ : Finset V).offDiag.image fun uv ↦ G.weight uv.1 uv.2 := rfl
/-- Membership characterization for `distinctWeights G`. -/
@[simp, grind =] theorem mem_distinctWeights_iff {V : Type*} (G : ValuationGraph V) [Fintype V]
    {w : ℕ} : w ∈ distinctWeights G ↔ ∃ u v : V, u ≠ v ∧ G.weight u v = w := by
  rw [distinctWeights_def, Finset.mem_image]
  exact ⟨fun ⟨⟨u, v⟩, huv, h⟩ ↦ ⟨u, v, (Finset.mem_offDiag.mp huv).2.2, h⟩,
    fun ⟨u, v, huv, h⟩ ↦ ⟨(u, v), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
      huv⟩, h⟩⟩

private theorem card_distinctWeights_le_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : ValuationGraph V),
      Fintype.card V = n → (distinctWeights G).card ≤ n - 1 := by
  intro n; induction n with
  | zero =>
    intro V _ G hcard; have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    simp [distinctWeights_def]
  | succ m ih =>
    intro V _ G hcard
    classical
    cases m with
    | zero =>
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
      simp [distinctWeights_def, show (Finset.univ : Finset V).offDiag = ∅ from by
        ext ⟨u, v⟩; simp [Subsingleton.elim u v]]
    | succ m' =>
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      let G' : ValuationGraph {v : V // v ≠ v₀} :=
        ⟨fun u v ↦ G.weight u.1 v.1, fun v ↦ G.weight_diag v.1, fun u v ↦ G.weight_symm u.1 v.1,
          fun _ _ _ hab hac hbc ↦ G.ultrametric (fun h ↦ hab (Subtype.ext h))
            (fun h ↦ hac (Subtype.ext h)) (fun h ↦ hbc (Subtype.ext h))⟩
      have hmem_G' : ∀ a b : V, a ≠ b → a ≠ v₀ → b ≠ v₀ → G.weight a b ∈ distinctWeights G' :=
        fun a b hab ha hb ↦ (mem_distinctWeights_iff G').mpr
          ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h ↦ hab (congrArg Subtype.val h), rfl⟩
      have hextra : (distinctWeights G \ distinctWeights G').card ≤ 1 := by
        rw [Finset.card_le_one]; intro w₁ hw₁ w₂ hw₂
        rw [Finset.mem_sdiff, mem_distinctWeights_iff] at hw₁ hw₂
        rcases hw₁ with ⟨⟨u₁, v₁, huv₁, rfl⟩, h1⟩; rcases hw₂ with ⟨⟨u₂, v₂, huv₂, rfl⟩, h2⟩
        have hv1 : u₁ = v₀ ∨ v₁ = v₀ := by by_contra! h; exact h1 (hmem_G' u₁ v₁ huv₁ h.1 h.2)
        have hv2 : u₂ = v₀ ∨ v₂ = v₀ := by by_contra! h; exact h2 (hmem_G' u₂ v₂ huv₂ h.1 h.2)
        obtain ⟨x₁, hx₁, hx₁_eq⟩ : ∃ x₁, x₁ ≠ v₀ ∧ G.weight u₁ v₁ = G.weight v₀ x₁ := hv1.elim
          (fun h ↦ ⟨v₁, h ▸ huv₁.symm, h ▸ rfl⟩) (fun h ↦ ⟨u₁, h ▸ huv₁, h ▸ G.weight_symm _ _⟩)
        obtain ⟨x₂, hx₂, hx₂_eq⟩ : ∃ x₂, x₂ ≠ v₀ ∧ G.weight u₂ v₂ = G.weight v₀ x₂ := hv2.elim
          (fun h ↦ ⟨v₂, h ▸ huv₂.symm, h ▸ rfl⟩) (fun h ↦ ⟨u₂, h ▸ huv₂, h ▸ G.weight_symm _ _⟩)
        rw [hx₁_eq, hx₂_eq]; by_contra hne; have hx12 : x₁ ≠ x₂ := fun h ↦ hne (by rw [h])
        have hm : min (G.weight v₀ x₁) (G.weight v₀ x₂) ∈ distinctWeights G' := by
          rw [← G.ultrametric_eq_min_of_ne hx₁.symm hx₂.symm hx12 hne]
          exact hmem_G' x₁ x₂ hx12 hx₁ hx₂
        rcases min_cases (G.weight v₀ x₁) (G.weight v₀ x₂) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          [exact h1 (by rwa [hx₁_eq, ← h]); exact h2 (by rwa [hx₂_eq, ← h])]
      exact (Finset.card_le_card (fun w hw ↦ if hw' : w ∈ distinctWeights G' then
        Finset.mem_union_left _ hw' else Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨hw, hw'⟩))).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (ih G' (by
          simp only [Fintype.card_subtype_compl, Fintype.card_unique]; omega)) hextra))

/-- A valuation graph on `g` vertices has at most `g - 1` distinct edge weights. -/
theorem card_distinctWeights_le {V : Type*} [Fintype V] (G : ValuationGraph V) :
    (distinctWeights G).card ≤ Fintype.card V - 1 := card_distinctWeights_le_aux _ G rfl

end ValuationGraphCore

/-! ### 2. Threshold Graphs, Permissible Spanning Trees, and Reconstruction -/

section ThresholdAndSpanningTree

namespace ValuationGraph
/-- Threshold subgraph `G_{≥ a}` keeping edges of weight at least `a`. -/
def thresholdGraph {V : Type*} (G : ValuationGraph V) (a : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ a ≤ G.weight u v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, G.weight_symm _ _ ▸ h.2⟩⟩; loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Definitional unfolding of `ValuationGraph.thresholdGraph`. -/
theorem thresholdGraph_def {V : Type*} (G : ValuationGraph V) (a : ℕ) :
    (G.thresholdGraph a).Adj = fun u v ↦ u ≠ v ∧ a ≤ G.weight u v := rfl
/-- Adjacency characterization for `ValuationGraph.thresholdGraph`. -/
@[simp, grind =] theorem thresholdGraph_adj {V : Type*} (G : ValuationGraph V) (a : ℕ) {u v : V} :
    (G.thresholdGraph a).Adj u v ↔ u ≠ v ∧ a ≤ G.weight u v := Iff.rfl
/-- `G.thresholdGraph` is antitone. -/
theorem thresholdGraph_antitone {V : Type*} (G : ValuationGraph V) :
    Antitone G.thresholdGraph := fun _ _ hab _ _ huv ↦ ⟨huv.1, le_trans hab huv.2⟩
private theorem weight_ge_of_thresholdGraph_walk {V : Type*} (G : ValuationGraph V) (a : ℕ) :
    ∀ {u v : V}, (G.thresholdGraph a).Walk u v → u ≠ v → a ≤ G.weight u v
  | _, _, .nil, huv => absurd rfl huv
  | u, v, .cons (v := x) hadj tail, huv => by
    rw [thresholdGraph_adj] at hadj; by_cases hxv : x = v
    · subst hxv; exact hadj.2
    · have hum := G.ultrametric hadj.1.symm hxv huv; rw [G.weight_symm x u] at hum
      exact le_trans (le_min hadj.2 (weight_ge_of_thresholdGraph_walk G a tail hxv)) hum
/-- Each connected component of `G.thresholdGraph a` is a complete subgraph. -/
theorem thresholdGraph_clique_of_reachable {V : Type*} (G : ValuationGraph V) (a : ℕ)
    {u v : V} (huv : u ≠ v) (hr : (G.thresholdGraph a).Reachable u v) :
    (G.thresholdGraph a).Adj u v := ⟨huv, weight_ge_of_thresholdGraph_walk G a hr.some huv⟩
/-- Literal "weight at most `a`" threshold graph from the source text. -/
def thresholdGraphWrong {V : Type*} (G : ValuationGraph V) (a : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.weight u v ≤ a
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, G.weight_symm _ _ ▸ h.2⟩⟩; loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Definitional unfolding of `ValuationGraph.thresholdGraphWrong`. -/
theorem thresholdGraphWrong_def {V : Type*} (G : ValuationGraph V) (a : ℕ) :
    (G.thresholdGraphWrong a).Adj = fun u v ↦ u ≠ v ∧ G.weight u v ≤ a := rfl
/-- Adjacency characterization for `ValuationGraph.thresholdGraphWrong`. -/
@[simp, grind =] theorem thresholdGraphWrong_adj {V : Type*} (G : ValuationGraph V) (a : ℕ)
    {u v : V} : (G.thresholdGraphWrong a).Adj u v ↔ u ≠ v ∧ G.weight u v ≤ a := Iff.rfl
end ValuationGraph

private theorem pVal_nat_mul_pow {p k l q : ℕ} [Fact p.Prime] (hl : l < k)
    (hndvd : ¬ p ∣ q) (hq : q < p ^ (k - l)) :
    pVal p k ((q * p ^ l : ℕ) : ZMod (p ^ k)) = l := by
  have hp : p.Prime := Fact.out
  have hcop : Nat.Coprime q (p ^ (k - l)) := (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right _
  have : NeZero (p ^ (k - l)) := ⟨(pow_pos hp.pos _).ne'⟩
  refine (pVal_eq_iff_unit_mul_pow hl.le _).mpr ⟨ZMod.unitOfCoprime q hcop, ?_⟩
  rw [show (ZMod.unitOfCoprime q hcop).1.val = q from ZMod.val_natCast_of_lt hq]; push_cast; rfl

/-- Counterexample witnessing the threshold-graph direction erratum on `diag(0, 1, 3)` over
`ZMod 9`. -/
theorem thresholdGraphWrong_erratum_witness :
    let d : Fin 3 → ZMod 9 := ![0, 1, 3]
    have hd : Function.Injective d := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
    let G := diagonalValuationGraph (p := 3) (k := 2) d hd
    G.thresholdGraphWrong 0 < G.thresholdGraphWrong 1 ∧
      ¬ G.thresholdGraphWrong 1 ≤ G.thresholdGraphWrong 0 ∧
      (∀ u v : Fin 3, (G.thresholdGraphWrong 0).Reachable u v) ∧
      ¬ (G.thresholdGraphWrong 0).Adj 0 2 := by
  intro d hd G; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h01 : G.weight 0 1 = 0 := by
    rw [diagonalValuationGraph_weight_of_ne hd (by decide),
      show d 0 - d 1 = ((8 * 3 ^ 0 : ℕ) : ZMod 9) by decide]
    exact pVal_nat_mul_pow (by decide) (by decide) (by decide)
  have h12 : G.weight 1 2 = 0 := by
    rw [diagonalValuationGraph_weight_of_ne hd (by decide),
      show d 1 - d 2 = ((7 * 3 ^ 0 : ℕ) : ZMod 9) by decide]
    exact pVal_nat_mul_pow (by decide) (by decide) (by decide)
  have h02 : G.weight 0 2 = 1 := by
    rw [diagonalValuationGraph_weight_of_ne hd (by decide),
      show d 0 - d 2 = ((2 * 3 ^ 1 : ℕ) : ZMod 9) by decide]
    exact pVal_nat_mul_pow (by decide) (by decide) (by decide)
  have hadj01 : (G.thresholdGraphWrong 0).Adj 0 1 := ⟨by decide, by omega⟩
  have hadj12 : (G.thresholdGraphWrong 0).Adj 1 2 := ⟨by decide, by omega⟩
  have hnadj02 : ¬ (G.thresholdGraphWrong 0).Adj 0 2 := fun h ↦ by have := h.2; omega
  have hnle10 : ¬ G.thresholdGraphWrong 1 ≤ G.thresholdGraphWrong 0 :=
    fun h ↦ hnadj02 (h ⟨by decide, by omega⟩)
  have h0 : ∀ v : Fin 3, (G.thresholdGraphWrong 0).Reachable 0 v := fun v ↦ by
    fin_cases v; exacts [.refl 0, hadj01.reachable, hadj01.reachable.trans hadj12.reachable]
  exact ⟨lt_of_le_not_ge (fun _ _ h ↦ ⟨h.1, h.2.trans (by omega)⟩) hnle10, hnle10,
    fun u v ↦ (h0 u).symm.trans (h0 v), hnadj02⟩

/-- Minimum edge weight along the unique `T`-path between `u` and `v` for `w : Sym2 V → ℕ`. -/
noncomputable def pathMinWeightOn {V : Type*} (w : Sym2 V → ℕ) {T : SimpleGraph V}
    (hT : T.IsTree) (u v : V) : ℕ := sInf (w '' (hT.existsUnique_path u v).choose.edgeSet)
/-- Definitional unfolding of `pathMinWeightOn`. -/
theorem pathMinWeightOn_def {V : Type*} (w : Sym2 V → ℕ) {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) :
    pathMinWeightOn w hT u v = sInf (w '' (hT.existsUnique_path u v).choose.edgeSet) := rfl
/-- Minimum edge weight of `G.symWeight` along the unique `T`-path between `u` and `v`. -/
noncomputable def pathMinWeight {V : Type*} (G : ValuationGraph V) {T : SimpleGraph V}
    (hT : T.IsTree) (u v : V) : ℕ := pathMinWeightOn G.symWeight hT u v
/-- Definitional unfolding of `pathMinWeight`. -/
theorem pathMinWeight_def {V : Type*} (G : ValuationGraph V) {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) : pathMinWeight G hT u v = pathMinWeightOn G.symWeight hT u v := rfl
private theorem pathMinWeightOn_self {V : Type*} (w : Sym2 V → ℕ) {T : SimpleGraph V}
    (hT : T.IsTree) (u : V) : pathMinWeightOn w hT u u = 0 := by
  have hnil := SimpleGraph.Walk.isPath_iff_nil.mp (hT.existsUnique_path u u).choose_spec.1
  rw [pathMinWeightOn_def, hnil.eq_nil, SimpleGraph.Walk.edgeSet_nil, Set.image_empty,
    Nat.sInf_empty]
/-- `pathMinWeight G hT u u = 0`. -/
@[simp, grind =] theorem pathMinWeight_self {V : Type*} (G : ValuationGraph V) {T : SimpleGraph V}
    (hT : T.IsTree) (u : V) : pathMinWeight G hT u u = 0 := pathMinWeightOn_self G.symWeight hT u
private theorem pathMinWeightOn_symm {V : Type*} (w : Sym2 V → ℕ) {T : SimpleGraph V}
    (hT : T.IsTree) (u v : V) : pathMinWeightOn w hT u v = pathMinWeightOn w hT v u := by
  rw [pathMinWeightOn_def, pathMinWeightOn_def, (hT.existsUnique_path v u).unique
    (hT.existsUnique_path v u).choose_spec.1 (hT.existsUnique_path u v).choose_spec.1.reverse,
    SimpleGraph.Walk.edgeSet_reverse]
/-- Symmetry of `pathMinWeight`. -/
theorem pathMinWeight_symm {V : Type*} (G : ValuationGraph V) {T : SimpleGraph V}
    (hT : T.IsTree) (u v : V) : pathMinWeight G hT u v = pathMinWeight G hT v u :=
  pathMinWeightOn_symm G.symWeight hT u v
private theorem walk_edgeSet_nonempty_of_ne {V : Type*} {T : SimpleGraph V} {u v : V}
    (huv : u ≠ v) (p : T.Walk u v) : p.edgeSet.Nonempty := by
  cases p with | nil => exact absurd rfl huv | cons _ _ => exact ⟨_, List.mem_cons_self⟩
private theorem le_pathMinWeightOn_iff {V : Type*} (w : Sym2 V → ℕ) {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (huv : u ≠ v) (a : ℕ) :
    a ≤ pathMinWeightOn w hT u v ↔ ∀ e ∈ (hT.existsUnique_path u v).choose.edges, a ≤ w e := by
  rw [pathMinWeightOn_def]
  exact ⟨fun ha e he ↦ ha.trans (Nat.sInf_le ⟨e, he, rfl⟩), fun h ↦ le_csInf
    ((walk_edgeSet_nonempty_of_ne huv (hT.existsUnique_path u v).choose).image w)
    fun _ ⟨e, he, hwe⟩ ↦ hwe ▸ h e he⟩
/-- Lower-bound characterization of `pathMinWeight` for distinct vertices `u ≠ v`. -/
theorem le_pathMinWeight_iff {V : Type*} (G : ValuationGraph V) {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (huv : u ≠ v) (a : ℕ) :
    a ≤ pathMinWeight G hT u v ↔
      ∀ e ∈ (hT.existsUnique_path u v).choose.edges, a ≤ G.symWeight e :=
  le_pathMinWeightOn_iff G.symWeight hT huv a
/-- Unconditional positive lower-bound characterization of `pathMinWeight`. -/
theorem le_pathMinWeight_iff_pos {V : Type*} (G : ValuationGraph V) {T : SimpleGraph V}
    (hT : T.IsTree) (u v : V) {a : ℕ} (ha : 1 ≤ a) :
    a ≤ pathMinWeight G hT u v ↔
      u ≠ v ∧ ∀ e ∈ (hT.existsUnique_path u v).choose.edges, a ≤ G.symWeight e := by
  by_cases huv : u = v; · subst huv; simp [pathMinWeight_self]; omega
  · simp [huv, le_pathMinWeight_iff G hT huv]
private theorem exists_mem_edges_eq_pathMinWeightOn {V : Type*} (w : Sym2 V → ℕ)
    {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (huv : u ≠ v) :
    ∃ e ∈ (hT.existsUnique_path u v).choose.edges, w e = pathMinWeightOn w hT u v :=
  Nat.sInf_mem ((walk_edgeSet_nonempty_of_ne huv (hT.existsUnique_path u v).choose).image w)
/-- For distinct `u ≠ v`, some edge on the unique `T`-path attains `pathMinWeight`. -/
theorem exists_mem_edges_symWeight_eq_pathMinWeight {V : Type*} (G : ValuationGraph V)
    {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (huv : u ≠ v) :
    ∃ e ∈ (hT.existsUnique_path u v).choose.edges, G.symWeight e = pathMinWeight G hT u v :=
  exists_mem_edges_eq_pathMinWeightOn G.symWeight hT huv
private theorem pathMinWeightOn_of_adj {V : Type*} (w : Sym2 V → ℕ) {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} (huv : T.Adj u v) : pathMinWeightOn w hT u v = w s(u, v) := by
  have hed : huv.toWalk.edgeSet = {s(u, v)} := by
    ext e; induction e using Sym2.ind with | _ a b => simp [SimpleGraph.Adj.toWalk, eq_comm]
  rw [pathMinWeightOn_def,
    (hT.existsUnique_path u v).unique (hT.existsUnique_path u v).choose_spec.1 huv.isPath_toWalk,
    hed, Set.image_singleton, csInf_singleton]

/-- A spanning tree `T` is permissible for `G` if `T ⊓ G.thresholdGraph a` preserves
reachability of `G.thresholdGraph a` for every threshold `a`. -/
def IsPermissibleSpanningTree {V : Type*} (G : ValuationGraph V) (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∀ a : ℕ, ∀ u v : V,
    (G.thresholdGraph a).Reachable u v ↔ (T ⊓ G.thresholdGraph a).Reachable u v
/-- Definitional unfolding of `IsPermissibleSpanningTree`. -/
theorem isPermissibleSpanningTree_def {V : Type*} (G : ValuationGraph V) (T : SimpleGraph V) :
    IsPermissibleSpanningTree G T ↔ T.IsTree ∧ ∀ a : ℕ, ∀ u v : V,
      (G.thresholdGraph a).Reachable u v ↔ (T ⊓ G.thresholdGraph a).Reachable u v := Iff.rfl

/-- `T` is permissible for `G` iff every off-diagonal weight equals `pathMinWeight G hT`. -/
theorem isPermissibleSpanningTree_iff_pathMinWeight {V : Type*} (G : ValuationGraph V)
    {T : SimpleGraph V} (hT : T.IsTree) :
    IsPermissibleSpanningTree G T ↔ ∀ u v : V, u ≠ v → G.weight u v = pathMinWeight G hT u v := by
  classical
  constructor
  · intro hperm u v huv
    let q := ((hperm.2 (G.weight u v) u v).mp (SimpleGraph.Adj.reachable ⟨huv, le_rfl⟩)).some.toPath
    refine le_antisymm ?_ (G.thresholdGraph_clique_of_reachable _ huv ((hperm.2 _ u v).mpr
      ⟨(hT.existsUnique_path u v).choose.transfer _ fun e he ↦ by
        have heT := (hT.existsUnique_path u v).choose.edges_subset_edgeSet he
        have hbe := (le_pathMinWeight_iff G hT huv _).mp le_rfl e he
        induction e using Sym2.ind with | _ x y => exact ⟨heT, heT.ne, hbe⟩⟩)).2
    rw [le_pathMinWeight_iff G hT huv, ← (hT.existsUnique_path u v).unique (q.2.mapLe inf_le_left)
      (hT.existsUnique_path u v).choose_spec.1]; intro e he
    rw [SimpleGraph.Walk.edges_map, SimpleGraph.Hom.coe_ofLE, Sym2.map_id, List.map_id] at he
    have hadj := q.1.edges_subset_edgeSet he
    induction e using Sym2.ind with | _ x y => exact hadj.2.2
  · intro hwt; refine ⟨hT, fun a u v ↦ ⟨fun hr ↦ ?_, fun hr ↦ hr.mono inf_le_right⟩⟩
    by_cases huv : u = v; · subst huv; exact .refl u
    · have ha : a ≤ pathMinWeight G hT u v :=
        (hwt u v huv) ▸ (G.thresholdGraph_clique_of_reachable a huv hr).2
      exact ⟨(hT.existsUnique_path u v).choose.transfer _ fun e he ↦ by
        have heT := (hT.existsUnique_path u v).choose.edges_subset_edgeSet he
        have hae := (le_pathMinWeight_iff G hT huv a).mp ha e he
        induction e using Sym2.ind with | _ x y => exact ⟨heT, heT.ne, hae⟩⟩

private theorem not_reachable_deleteEdges_of_mem_path {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u v : V} {e : Sym2 V}
    (he : e ∈ (hT.existsUnique_path u v).choose.edges) : ¬ (T.deleteEdges {e}).Reachable u v := by
  classical
  rintro ⟨w⟩; let q := w.toPath
  rw [← (hT.existsUnique_path u v).unique (q.2.mapLe (SimpleGraph.deleteEdges_le {e}))
    (hT.existsUnique_path u v).choose_spec.1, SimpleGraph.Walk.edges_map,
    SimpleGraph.Hom.coe_ofLE, Sym2.map_id, List.map_id] at he
  have hed := q.1.edges_subset_edgeSet he; rw [SimpleGraph.edgeSet_deleteEdges] at hed
  exact hed.2 rfl

/-- Every valuation graph on a nonempty finite vertex type admits a permissible spanning tree. -/
theorem exists_isPermissibleSpanningTree {V : Type*} [Finite V] [Nonempty V]
    (G : ValuationGraph V) : ∃ T : SimpleGraph V, IsPermissibleSpanningTree G T := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let edgeFin : SimpleGraph V → Finset (Sym2 V) := fun H ↦ (Set.toFinite H.edgeSet).toFinset
  let score : SimpleGraph V → ℕ := fun H ↦ ∑ e ∈ edgeFin H, (G.symWeight e + 1)
  obtain ⟨T, hTA, hTmax⟩ := (Finset.univ.filter SimpleGraph.IsAcyclic).exists_max_image score
    ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have hTacyc : T.IsAcyclic := (Finset.mem_filter.mp hTA).2
  have hT : T.IsTree := ⟨⟨fun u v ↦ by
    by_contra hnreach; let T' := T ⊔ SimpleGraph.edge u v
    have hne : u ≠ v := fun h ↦ hnreach (h ▸ .refl u)
    have hsc : score T' = (G.symWeight s(u, v) + 1) + score T := by
      dsimp only [score]; rw [show edgeFin T' = insert s(u, v) (edgeFin T) from by
        ext e; induction e using Sym2.ind with | _ a b =>
        simp only [edgeFin, Set.Finite.mem_toFinset, SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj,
          SimpleGraph.edge_adj, Finset.mem_insert, T']; grind,
        Finset.sum_insert (fun h ↦ hnreach (SimpleGraph.Adj.reachable
          (by simpa [edgeFin] using h)))]
    exact absurd (hTmax T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hTacyc.sup_edge_of_not_reachable hnreach⟩)) (not_le_of_gt (by omega))⟩, hTacyc⟩
  refine ⟨T, hT, fun a u v ↦ ⟨fun hr ↦ ?_, fun hr ↦ hr.mono inf_le_right⟩⟩
  by_contra hnreach; obtain ⟨w⟩ := hr
  obtain ⟨x, y, hxy_adj, hxy_nreach⟩ : ∃ x y : V, (G.thresholdGraph a).Adj x y ∧
      ¬ (T ⊓ G.thresholdGraph a).Reachable x y := by
    induction w with
    | nil => exact absurd (.refl _) hnreach
    | @cons x y z hadj _ ih =>
      by_cases hxy : (T ⊓ G.thresholdGraph a).Reachable x y
      · exact ih (fun hyz ↦ hnreach (hxy.trans hyz))
      · exact ⟨x, y, hadj, hxy⟩
  let p := (hT.existsUnique_path x y).choose
  obtain ⟨e, he_mem, he_lt⟩ : ∃ e ∈ p.edges, G.symWeight e < a := by
    by_contra! hall; exact hxy_nreach ⟨p.transfer _ fun e he ↦ by
      have heT := p.edges_subset_edgeSet he; have hae := hall e he
      induction e using Sym2.ind with | _ u' v' => exact ⟨heT, heT.ne, hae⟩⟩
  have hnreach_del := not_reachable_deleteEdges_of_mem_path hT he_mem
  let T' := T.deleteEdges {e} ⊔ SimpleGraph.edge x y; have hxy_ne := hxy_adj.1
  have hsum1 : score T' = (G.symWeight s(x, y) + 1) +
      ∑ e' ∈ (edgeFin T).erase e, (G.symWeight e' + 1) := by
    dsimp only [score]; rw [show edgeFin T' = insert s(x, y) ((edgeFin T).erase e) from by
      ext e'; induction e' using Sym2.ind with | _ a b =>
      simp only [edgeFin, T', Set.Finite.mem_toFinset, SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj,
        SimpleGraph.edge_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
        Finset.mem_insert, Finset.mem_erase]; grind,
      Finset.sum_insert (by
        simp only [edgeFin, Finset.mem_erase, Set.Finite.mem_toFinset, SimpleGraph.mem_edgeSet,
          not_and]
        exact fun hne hTxy ↦ hnreach_del (SimpleGraph.Adj.reachable (by
          rw [SimpleGraph.deleteEdges_adj]; exact ⟨hTxy, by simp [hne]⟩)))]
  have hsum2 : (G.symWeight e + 1) + ∑ e' ∈ (edgeFin T).erase e, (G.symWeight e' + 1) = score T :=
    Finset.add_sum_erase (edgeFin T) (fun e' ↦ G.symWeight e' + 1)
      ((Set.Finite.mem_toFinset _).mpr (p.edges_subset_edgeSet he_mem))
  have hwt_xy : a ≤ G.symWeight s(x, y) := hxy_adj.2
  exact absurd (hTmax T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (hTacyc.anti (SimpleGraph.deleteEdges_le {e})).sup_edge_of_not_reachable hnreach_del⟩))
    (not_le_of_gt (by omega))

/-- Uniqueness of reconstruction from a permissible spanning tree. -/
theorem unique_of_isPermissibleSpanningTree {V : Type*} (G G' : ValuationGraph V)
    {T : SimpleGraph V} (hG : IsPermissibleSpanningTree G T)
    (hG' : IsPermissibleSpanningTree G' T)
    (hw : ∀ e ∈ T.edgeSet, G.symWeight e = G'.symWeight e) : G = G' := by
  ext u v; by_cases huv : u = v; · subst huv; simp
  · rw [(isPermissibleSpanningTree_iff_pathMinWeight G hG.1).mp hG u v huv,
      (isPermissibleSpanningTree_iff_pathMinWeight G' hG'.1).mp hG' u v huv]
    obtain ⟨e, he, heq⟩ := exists_mem_edges_symWeight_eq_pathMinWeight G hG.1 huv
    obtain ⟨e', he', heq'⟩ := exists_mem_edges_symWeight_eq_pathMinWeight G' hG'.1 huv
    exact le_antisymm
      (by rw [← heq', ← hw e' ((hG'.1.existsUnique_path u v).choose.edges_subset_edgeSet he')]
          exact (le_pathMinWeight_iff G hG.1 huv _).mp le_rfl e' he')
      (by rw [← heq, hw e ((hG.1.existsUnique_path u v).choose.edges_subset_edgeSet he)]
          exact (le_pathMinWeight_iff G' hG'.1 huv _).mp le_rfl e he)

/-- Reconstruct a valuation graph from any tree `T` and symmetric edge-weight function `w`. -/
noncomputable def reconstructValuationGraph {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (w : Sym2 V → ℕ) : ValuationGraph V where
  weight := pathMinWeightOn w hT; weight_diag := by exact pathMinWeightOn_self w hT
  weight_symm := by exact pathMinWeightOn_symm w hT
  ultrametric a b c hab hac hbc := by
    classical
    rw [le_pathMinWeightOn_iff w hT hbc]; intro e he
    let p_ab := (hT.existsUnique_path a b).choose; let p_ac := (hT.existsUnique_path a c).choose
    rw [← (hT.existsUnique_path b c).unique (p_ab.reverse.append p_ac).toPath.2
      (hT.existsUnique_path b c).choose_spec.1] at he
    have he_app := SimpleGraph.Walk.edges_toPath_subset_edges (p_ab.reverse.append p_ac) he
    rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse, List.mem_append,
      List.mem_reverse] at he_app
    exact he_app.elim
      (fun h ↦ le_trans (min_le_left _ _) ((le_pathMinWeightOn_iff w hT hab _).mp le_rfl e h))
      (fun h ↦ le_trans (min_le_right _ _) ((le_pathMinWeightOn_iff w hT hac _).mp le_rfl e h))
/-- Definitional unfolding of `reconstructValuationGraph`. -/
theorem reconstructValuationGraph_def {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (w : Sym2 V → ℕ) : (reconstructValuationGraph hT w).weight = pathMinWeightOn w hT := rfl
/-- Evaluation of `(reconstructValuationGraph hT w).weight`. -/
@[simp, grind =] theorem reconstructValuationGraph_weight {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (w : Sym2 V → ℕ) (u v : V) :
    (reconstructValuationGraph hT w).weight u v = pathMinWeightOn w hT u v := rfl
/-- On every edge of `T`, `reconstructValuationGraph hT w` recovers `w e`. -/
theorem reconstructValuationGraph_symWeight_of_adj {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (w : Sym2 V → ℕ) {e : Sym2 V} (he : e ∈ T.edgeSet) :
    (reconstructValuationGraph hT w).symWeight e = w e := by
  induction e using Sym2.ind with | _ u v => exact pathMinWeightOn_of_adj w hT he

/-- `T` is always a permissible spanning tree for `reconstructValuationGraph hT w`. -/
theorem reconstructValuationGraph_isPermissible {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (w : Sym2 V → ℕ) : IsPermissibleSpanningTree (reconstructValuationGraph hT w) T := by
  rw [isPermissibleSpanningTree_iff_pathMinWeight _ hT]; intro u v huv
  rw [reconstructValuationGraph_weight, pathMinWeight_def]
  obtain ⟨e, he, heq⟩ := exists_mem_edges_eq_pathMinWeightOn w hT huv
  obtain ⟨e', he', heq'⟩ := exists_mem_edges_eq_pathMinWeightOn
    (reconstructValuationGraph hT w).symWeight hT huv
  exact le_antisymm
    (by rw [← heq', reconstructValuationGraph_symWeight_of_adj hT w
          ((hT.existsUnique_path u v).choose.edges_subset_edgeSet he')]
        exact (le_pathMinWeightOn_iff w hT huv _).mp le_rfl e' he')
    (by rw [← heq, ← reconstructValuationGraph_symWeight_of_adj hT w
          ((hT.existsUnique_path u v).choose.edges_subset_edgeSet he)]
        exact (le_pathMinWeightOn_iff _ hT huv _).mp le_rfl e he)

/-- Reconstructing from a permissible spanning tree `T` of `G` recovers `G`. -/
theorem reconstructValuationGraph_eq_of_isPermissible {V : Type*} (G : ValuationGraph V)
    {T : SimpleGraph V} (hT : T.IsTree) (hperm : IsPermissibleSpanningTree G T)
    (w : Sym2 V → ℕ) (hw : ∀ e ∈ T.edgeSet, w e = G.symWeight e) :
    reconstructValuationGraph hT w = G :=
  unique_of_isPermissibleSpanningTree _ G (reconstructValuationGraph_isPermissible hT w) hperm
    fun e he ↦ by rw [reconstructValuationGraph_symWeight_of_adj hT w he, hw e he]

end ThresholdAndSpanningTree

/-! ### 3. Linked Cells, Weighted Automorphisms, and Theorem 5.1 -/

section LinkedCellsAndTheoremFive

/-- Two weight-`a` edges `e₁, e₂` of `T` are linked if some subtree `S` of `T` contains both
and has all edges of weight at least `a`. -/
def AreLinked {V : Type*} (G : ValuationGraph V) (T : SimpleGraph V) (a : ℕ)
    (e₁ e₂ : Sym2 V) : Prop :=
  e₁ ∈ T.edgeSet ∧ e₂ ∈ T.edgeSet ∧ G.symWeight e₁ = a ∧ G.symWeight e₂ = a ∧
    ∃ S : T.Subgraph, S.coe.IsTree ∧ e₁ ∈ S.edgeSet ∧ e₂ ∈ S.edgeSet ∧
      ∀ e ∈ S.edgeSet, a ≤ G.symWeight e
/-- Definitional unfolding of `AreLinked`. -/
theorem areLinked_def {V : Type*} (G : ValuationGraph V) (T : SimpleGraph V) (a : ℕ)
    (e₁ e₂ : Sym2 V) : AreLinked G T a e₁ e₂ ↔ e₁ ∈ T.edgeSet ∧ e₂ ∈ T.edgeSet ∧
      G.symWeight e₁ = a ∧ G.symWeight e₂ = a ∧ ∃ S : T.Subgraph, S.coe.IsTree ∧
        e₁ ∈ S.edgeSet ∧ e₂ ∈ S.edgeSet ∧ ∀ e ∈ S.edgeSet, a ≤ G.symWeight e := Iff.rfl

/-- Inside a tree `T`, a connected subgraph `S` is automatically a subtree. -/
theorem areLinked_iff_subtree {V : Type*} (G : ValuationGraph V) {T : SimpleGraph V}
    (hT : T.IsTree) (a : ℕ) (e₁ e₂ : Sym2 V) :
    AreLinked G T a e₁ e₂ ↔ e₁ ∈ T.edgeSet ∧ e₂ ∈ T.edgeSet ∧ G.symWeight e₁ = a ∧
      G.symWeight e₂ = a ∧ ∃ S : T.Subgraph, S.Connected ∧ e₁ ∈ S.edgeSet ∧ e₂ ∈ S.edgeSet ∧
        ∀ e ∈ S.edgeSet, a ≤ G.symWeight e := by
  simp only [areLinked_def]
  exact ⟨fun ⟨h1, h2, w1, w2, S, hSt, he1, he2, hwt⟩ ↦
    ⟨h1, h2, w1, w2, S, SimpleGraph.Subgraph.connected_iff'.mpr hSt.connected, he1, he2, hwt⟩,
    fun ⟨h1, h2, w1, w2, S, hSc, he1, he2, hwt⟩ ↦ ⟨h1, h2, w1, w2, S,
      ⟨SimpleGraph.Subgraph.connected_iff'.mp hSc, hT.isAcyclic.subgraph S⟩, he1, he2, hwt⟩⟩

/-- Two weight-`a` edges `s(u₁, v₁)` and `s(u₂, v₂)` of `T` are linked iff `u₁` and `u₂` lie in
the same connected component of `T ⊓ G.thresholdGraph a`. -/
theorem areLinked_iff_reachable {V : Type*} (G : ValuationGraph V) {T : SimpleGraph V}
    (hT : T.IsTree) (a : ℕ) {u₁ v₁ u₂ v₂ : V} :
    AreLinked G T a s(u₁, v₁) s(u₂, v₂) ↔ T.Adj u₁ v₁ ∧ T.Adj u₂ v₂ ∧ G.weight u₁ v₁ = a ∧
      G.weight u₂ v₂ = a ∧ (T ⊓ G.thresholdGraph a).Reachable u₁ u₂ := by
  rw [areLinked_iff_subtree G hT]; constructor
  · rintro ⟨h1, h2, hw1, hw2, S, hSc, he1, he2, hwt⟩
    let f : S.coe →g T ⊓ G.thresholdGraph a :=
      { toFun := Subtype.val
        map_rel' := fun {x y} hxy ↦ ⟨S.adj_sub hxy, (S.adj_sub hxy).ne, hwt s(x.1, y.1) hxy⟩ }
    exact ⟨h1, h2, hw1, hw2, (hSc ⟨u₁, S.mem_verts_of_mem_edge he1 (by simp)⟩
      ⟨u₂, S.mem_verts_of_mem_edge he2 (by simp)⟩).map f⟩
  · rintro ⟨h1, h2, hw1, hw2, hr⟩; refine ⟨h1, h2, hw1, hw2, ?_⟩
    let p : T.Walk u₁ u₂ := hr.some.mapLe inf_le_left
    let S := (T.subgraphOfAdj h1 ⊔ p.toSubgraph) ⊔ T.subgraphOfAdj h2
    have hS₁c := SimpleGraph.Subgraph.connected_sup
      (SimpleGraph.Subgraph.subgraphOfAdj_connected h1).preconnected
      p.toSubgraph_connected.preconnected ⟨u₁, by simp, p.start_mem_verts_toSubgraph⟩
    refine ⟨S, SimpleGraph.Subgraph.connected_sup hS₁c.preconnected
      (SimpleGraph.Subgraph.subgraphOfAdj_connected h2).preconnected
      ⟨u₂, Or.inr p.end_mem_verts_toSubgraph, by simp⟩,
      SimpleGraph.Subgraph.edgeSet_mono le_sup_left
        (SimpleGraph.Subgraph.edgeSet_mono le_sup_left (by simp)),
      SimpleGraph.Subgraph.edgeSet_mono le_sup_right (by simp), fun e he ↦ ?_⟩
    rw [SimpleGraph.Subgraph.edgeSet_sup, SimpleGraph.Subgraph.edgeSet_sup] at he
    rcases he with (he | he) | he
    · induction e using Sym2.ind with | _ x y =>
      rw [SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.subgraphOfAdj_adj] at he
      rw [← congrArg G.symWeight he]; exact hw1.ge
    · rw [SimpleGraph.Walk.mem_edges_toSubgraph] at he; have he' := he; dsimp only [p] at he'
      rw [SimpleGraph.Walk.edges_map, SimpleGraph.Hom.coe_ofLE, Sym2.map_id, List.map_id] at he'
      have hadj := hr.some.edges_subset_edgeSet he'
      induction e using Sym2.ind with | _ x y => exact hadj.2.2
    · induction e using Sym2.ind with | _ x y =>
      rw [SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.subgraphOfAdj_adj] at he
      rw [← congrArg G.symWeight he]; exact hw2.ge

/-- Partition of weight-`a` edges of `T` into nonempty linked cells. -/
noncomputable def linkedCells {V : Type*} [Fintype V] [DecidableEq V]
    (G : ValuationGraph V) (T : SimpleGraph V) (a : ℕ) : Finset (Finset (Sym2 V)) := by
  classical
  let H := T ⊓ G.thresholdGraph a
  exact (Finset.univ.image fun c : H.ConnectedComponent ↦
    (Finset.univ.filter fun e : Sym2 V ↦ e ∈ T.edgeSet ∧ G.symWeight e = a).filter
      fun e ↦ ∀ v ∈ e, H.connectedComponentMk v = c).filter Finset.Nonempty
/-- Definitional unfolding of `linkedCells`. -/
theorem linkedCells_def {V : Type*} [Fintype V] [DecidableEq V] (G : ValuationGraph V)
    (T : SimpleGraph V) (a : ℕ) : linkedCells G T a = by
      classical
      let H := T ⊓ G.thresholdGraph a
      exact (Finset.univ.image fun c : H.ConnectedComponent ↦
        (Finset.univ.filter fun e : Sym2 V ↦ e ∈ T.edgeSet ∧ G.symWeight e = a).filter
          fun e ↦ ∀ v ∈ e, H.connectedComponentMk v = c).filter Finset.Nonempty := rfl

/-- Membership characterization for `linkedCells G T a`. -/
theorem mem_linkedCells_iff {V : Type*} [Fintype V] [DecidableEq V] (G : ValuationGraph V)
    (T : SimpleGraph V) (a : ℕ) (L : Finset (Sym2 V)) :
    L ∈ linkedCells G T a ↔ L.Nonempty ∧ ∃ c : (T ⊓ G.thresholdGraph a).ConnectedComponent,
      ∀ e : Sym2 V, e ∈ L ↔ e ∈ T.edgeSet ∧ G.symWeight e = a ∧
        ∀ v ∈ e, (T ⊓ G.thresholdGraph a).connectedComponentMk v = c := by
  classical
  rw [linkedCells_def, Finset.mem_filter, Finset.mem_image, and_comm]; constructor
  · rintro ⟨hL, c, _, rfl⟩; exact ⟨hL, c, fun e ↦ by simp [and_assoc]⟩
  · rintro ⟨hL, c, hc⟩
    have hLeq : (Finset.univ.filter fun e : Sym2 V ↦ e ∈ T.edgeSet ∧ G.symWeight e = a).filter
        (fun e ↦ ∀ v ∈ e, (T ⊓ G.thresholdGraph a).connectedComponentMk v = c) = L :=
      Finset.ext fun e ↦ by simpa [and_assoc] using (hc e).symm
    exact ⟨hLeq.symm ▸ hL, c, Finset.mem_univ c, hLeq⟩

/-- Subgroup of `Equiv.Perm V` preserving all edge weights of `G`. -/
def WeightedAut {V : Type*} (G : ValuationGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {σ : Equiv.Perm V | ∀ u v : V, G.weight (σ u) (σ v) = G.weight u v}
  mul_mem' {σ τ} hσ hτ u v := by simp only [Equiv.Perm.mul_apply]; rw [hσ, hτ]
  one_mem' _ _ := rfl
  inv_mem' {σ} hσ u v := by simpa using (hσ (σ⁻¹ u) (σ⁻¹ v)).symm
/-- Definitional unfolding of `WeightedAut`. -/
theorem weightedAut_def {V : Type*} (G : ValuationGraph V) : (WeightedAut G : Set (Equiv.Perm V)) =
    {σ : Equiv.Perm V | ∀ u v : V, G.weight (σ u) (σ v) = G.weight u v} := rfl
/-- Membership characterization for `WeightedAut G`. -/
@[simp, grind =] theorem mem_weightedAut_iff {V : Type*} (G : ValuationGraph V)
    (σ : Equiv.Perm V) : σ ∈ WeightedAut G ↔ ∀ u v : V, G.weight (σ u) (σ v) = G.weight u v :=
  Iff.rfl
/-- Weight-preserving vertex bijections `G₁ ≃ G₂`. -/
def WeightedIso {V₁ V₂ : Type*} (G₁ : ValuationGraph V₁) (G₂ : ValuationGraph V₂) : Type _ :=
  {e : V₁ ≃ V₂ // ∀ u v : V₁, G₂.weight (e u) (e v) = G₁.weight u v}
/-- Definitional unfolding of `WeightedIso`. -/
theorem weightedIso_def {V₁ V₂ : Type*} (G₁ : ValuationGraph V₁) (G₂ : ValuationGraph V₂) :
    WeightedIso G₁ G₂ = {e : V₁ ≃ V₂ // ∀ u v : V₁, G₂.weight (e u) (e v) = G₁.weight u v} := rfl
/-- Injective embeddings `V → ZMod (p ^ k)` realizing edge weights of `G`. -/
def ValuationRealizations {V : Type*} (G : ValuationGraph V) (p k : ℕ) : Type _ :=
  {f : V → ZMod (p ^ k) //
    Function.Injective f ∧ ∀ u v : V, u ≠ v → pVal p k (f u - f v) = G.weight u v}
/-- Definitional unfolding of `ValuationRealizations`. -/
theorem valuationRealizations_def {V : Type*} (G : ValuationGraph V) (p k : ℕ) :
    ValuationRealizations G p k = {f : V → ZMod (p ^ k) //
      Function.Injective f ∧ ∀ u v : V, u ≠ v → pVal p k (f u - f v) = G.weight u v} := rfl

/-- Count of similarity classes `s : Sym (ZMod (p ^ k)) (Fintype.card V)` whose diagonal
valuation graph is weight-isomorphic to `G`. -/
noncomputable def isoClassCount {V : Type*} [Fintype V]
    (G : ValuationGraph V) (p k : ℕ) [Fact p.Prime] : ℕ := by
  classical
  exact (Finset.univ.filter fun s : Sym (ZMod (p ^ k)) (Fintype.card V) ↦
    ∃ (lam : Fin (Fintype.card V) → ZMod (p ^ k)) (hlam : Function.Injective lam),
      diagSym lam = s ∧ Nonempty (WeightedIso (diagonalValuationGraph lam hlam) G)).card
/-- Definitional unfolding of `isoClassCount`. -/
theorem isoClassCount_def {V : Type*} [Fintype V] (G : ValuationGraph V)
    (p k : ℕ) [Fact p.Prime] : isoClassCount G p k = by
      classical
      exact (Finset.univ.filter fun s : Sym (ZMod (p ^ k)) (Fintype.card V) ↦
        ∃ (lam : Fin (Fintype.card V) → ZMod (p ^ k)) (hlam : Function.Injective lam),
          diagSym lam = s ∧ Nonempty (WeightedIso (diagonalValuationGraph lam hlam) G)).card := rfl

/-- Permuting the entries of a finite tuple preserves its unordered multiset `diagSym`. -/
theorem diagSym_comp_perm {n : ℕ} {α : Type*} (d : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    diagSym (d ∘ σ) = diagSym d := by
  apply Sym.ext; rw [diagSym_coe, diagSym_coe]
  exact Multiset.map_eq_map_of_bij_of_nodup (d ∘ σ) d Finset.univ.nodup Finset.univ.nodup
    (fun i _ ↦ σ i) (fun _ _ ↦ Finset.mem_val.mpr (Finset.mem_univ _))
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun j _ ↦ ⟨σ⁻¹ j, Finset.mem_val.mpr (Finset.mem_univ _), by simp⟩) (fun _ _ ↦ rfl)

private theorem diagSym_count_of_injective {n : ℕ} {α : Type*} [DecidableEq α]
    {lam : Fin n → α} (hlam : Function.Injective lam) (x : α) :
    (diagSym lam : Multiset α).count x = if x ∈ Set.range lam then 1 else 0 := by
  rw [diagSym_coe, Multiset.count_map]
  by_cases hx : x ∈ Set.range lam
  · obtain ⟨i, rfl⟩ := hx; rw [ite_eq_left (Set.mem_range_self i)]
    rw [← Finset.filter_val, show Finset.univ.filter (fun a ↦ lam i = lam a) = {i} from by
      ext a; simp [hlam.eq_iff, eq_comm]]; simp
  · rw [ite_eq_right hx, show Finset.univ.val.filter (fun a ↦ x = lam a) = 0 from
      Multiset.filter_eq_nil.mpr fun a _ h ↦ hx ⟨a, h.symm⟩, Multiset.card_zero]

private noncomputable def diagSymEquivOfInjective {n : ℕ} {α : Type*} [DecidableEq α]
    {lam : Fin n → α} (hlam : Function.Injective lam) :
    Fin n ≃ (diagSym lam : Multiset α).toFinset := by
  classical
  have hmem : ∀ i : Fin n, lam i ∈ (diagSym lam : Multiset α).toFinset := fun i ↦ by
    rw [Multiset.mem_toFinset, diagSym_coe]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  have hback : ∀ v ∈ (diagSym lam : Multiset α).toFinset, ∃ i : Fin n, lam i = v := fun v hv ↦ by
    have hv' : v ∈ (diagSym lam : Multiset α) := Multiset.mem_toFinset.mp hv
    rw [diagSym_coe, Multiset.mem_map] at hv'; exact let ⟨i, _, hi⟩ := hv'; ⟨i, hi⟩
  exact ⟨fun i ↦ ⟨lam i, hmem i⟩, fun x ↦ (hback x.1 x.2).choose,
    fun i ↦ hlam (hback (lam i) (hmem i)).choose_spec,
    fun x ↦ Subtype.ext (hback x.1 x.2).choose_spec⟩

private theorem exists_diag_rep_of_hasSameType {n p k : ℕ} [Fact p.Prime]
    {lam : Fin n → ZMod (p ^ k)} (hlam : Function.Injective lam) {s : Sym (ZMod (p ^ k)) n}
    (hs : HasSameType n p k s (diagSym lam)) :
    ∃ (lam' : Fin n → ZMod (p ^ k)) (hlam' : Function.Injective lam'), diagSym lam' = s ∧
      Nonempty (WeightedIso (diagonalValuationGraph lam' hlam')
        (diagonalValuationGraph lam hlam)) := by
  classical
  rw [hasSameType_iff] at hs; obtain ⟨e, hcnt, hval⟩ := hs
  let e₂ := diagSymEquivOfInjective hlam
  let lam' : Fin n → ZMod (p ^ k) := fun i ↦ (e.symm (e₂ i)).1
  have hlam' : Function.Injective lam' :=
    fun i j h ↦ e₂.injective (e.symm.injective (Subtype.ext h))
  have hnodup : (s : Multiset (ZMod (p ^ k))).Nodup := by
    rw [Multiset.nodup_iff_count_le_one]; intro x
    by_cases hx : x ∈ (s : Multiset (ZMod (p ^ k))).toFinset
    · have h2 : (diagSym lam : Multiset (ZMod (p ^ k))).count (e ⟨x, hx⟩).1 = 1 := by
        rw [diagSym_count_of_injective hlam, ite_eq_left]
        exact ⟨e₂.symm (e ⟨x, hx⟩), congrArg Subtype.val (e₂.apply_symm_apply _)⟩
      change (s : Multiset (ZMod (p ^ k))).count
        (⟨x, hx⟩ : (s : Multiset (ZMod (p ^ k))).toFinset).1 ≤ 1
      rw [← hcnt ⟨x, hx⟩]; exact h2.le
    · rw [Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hx)]; omega
  have hs_eq : diagSym lam' = s := by
    apply Sym.ext; rw [diagSym_coe]
    rw [← (Finset.univ.nodup.map_on fun _ _ _ _ h ↦ hlam' h).dedup, ← hnodup.dedup,
      ← Multiset.toFinset_val, ← Multiset.toFinset_val]
    congr 1; ext z; simp only [Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val,
      Finset.mem_univ, true_and, lam']
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Multiset.mem_toFinset.mp (e.symm (e₂ i)).2,
      fun hz ↦ ⟨e₂.symm (e ⟨z, Multiset.mem_toFinset.mpr hz⟩),
        by rw [e₂.apply_symm_apply, e.symm_apply_apply]⟩⟩
  refine ⟨lam', hlam', hs_eq, ⟨⟨Equiv.refl (Fin n), fun i j ↦ ?_⟩⟩⟩
  change (diagonalValuationGraph lam hlam).weight i j =
    (diagonalValuationGraph lam' hlam').weight i j
  by_cases hij : i = j; · subst hij; simp
  · rw [diagonalValuationGraph_weight_of_ne hlam hij,
      diagonalValuationGraph_weight_of_ne hlam' hij]
    have hi : (e (e.symm (e₂ i))).1 = lam i := congrArg Subtype.val (e.apply_symm_apply _)
    have hj : (e (e.symm (e₂ j))).1 = lam j := congrArg Subtype.val (e.apply_symm_apply _)
    change pVal p k (lam i - lam j) = pVal p k ((e.symm (e₂ i)).1 - (e.symm (e₂ j)).1)
    rw [← hi, ← hj]; exact hval _ _ (fun h ↦ hij (e₂.injective (e.symm.injective h)))

private theorem isoClassCount_eq_typeClassCount_aux {m n p k : ℕ} [Fact p.Prime] (h : m = n)
    {lam : Fin n → ZMod (p ^ k)} (hlam : Function.Injective lam)
    (dp : DecidablePred fun s : Sym (ZMod (p ^ k)) m ↦
      ∃ (lam' : Fin m → ZMod (p ^ k)) (hlam' : Function.Injective lam'),
        diagSym lam' = s ∧ Nonempty (WeightedIso (diagonalValuationGraph lam' hlam')
          (diagonalValuationGraph lam hlam))) :
    (@Finset.filter (Sym (ZMod (p ^ k)) m) _ dp Finset.univ).card =
      typeClassCount n p k (typeOfSym (diagSym lam)) := by
  classical
  subst h; rw [typeClassCount_def]; refine congrArg Finset.card (Finset.ext fun s ↦ ?_)
  rw [@Finset.mem_filter _ _ dp, Finset.mem_filter, and_congr_right_iff]; intro _
  rw [typeOfSym_eq_iff]; constructor
  · rintro ⟨lam', hlam', rfl, ⟨φ⟩⟩; rw [hasSameType_iff]
    let e₁ := diagSymEquivOfInjective hlam'; let e₂ := diagSymEquivOfInjective hlam
    refine ⟨(e₁.symm.trans φ.1).trans e₂, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · rw [diagSym_count_of_injective hlam', ite_eq_left, diagSym_count_of_injective hlam,
        ite_eq_left]
      · exact ⟨φ.1 (e₁.symm x), rfl⟩
      · exact ⟨e₁.symm x, congrArg Subtype.val (e₁.apply_symm_apply x)⟩
    · have hne_i : e₁.symm x ≠ e₁.symm y := fun h ↦ hxy (e₁.symm.injective h)
      have hwt := φ.2 (e₁.symm x) (e₁.symm y)
      rw [diagonalValuationGraph_weight_of_ne hlam (fun h ↦ hne_i (φ.1.injective h)),
        diagonalValuationGraph_weight_of_ne hlam' hne_i] at hwt
      change pVal p k (lam (φ.1 (e₁.symm x)) - lam (φ.1 (e₁.symm y))) = pVal p k (x.1 - y.1)
      rw [hwt]; exact congrArg (pVal p k) (congrArg₂ (· - ·)
        (congrArg Subtype.val (e₁.apply_symm_apply x))
        (congrArg Subtype.val (e₁.apply_symm_apply y)))
  · exact exists_diag_rep_of_hasSameType hlam

/-- For `G = diagonalValuationGraph lam hlam`, `isoClassCount G p k` equals
`typeClassCount n p k (typeOfSym (diagSym lam))`. -/
theorem isoClassCount_eq_typeClassCount {n p k : ℕ} [Fact p.Prime]
    {lam : Fin n → ZMod (p ^ k)} (hlam : Function.Injective lam) :
    isoClassCount (diagonalValuationGraph lam hlam) p k =
      typeClassCount n p k (typeOfSym (diagSym lam)) := by
  rw [isoClassCount_def]; exact isoClassCount_eq_typeClassCount_aux (Fintype.card_fin n) hlam _

/-- A subgroup `H ≤ WeightedAut G` acting freely on `ValuationRealizations G p k` with quotient
`S` satisfies `Nat.card H * Nat.card S = Nat.card (ValuationRealizations G p k)`. -/
theorem natCard_subgroup_mul_eq_realizations {V : Type*} {p k : ℕ}
    (G : ValuationGraph V) (H : Subgroup (Equiv.Perm V)) (hH : H ≤ WeightedAut G) {S : Type*}
    (Φ : ValuationRealizations G p k → S) (hΦ : Function.Surjective Φ)
    (hfib : ∀ f₁ f₂, Φ f₁ = Φ f₂ ↔ ∃ σ : H, f₂.1 = f₁.1 ∘ σ.1) :
    Nat.card H * Nat.card S = Nat.card (ValuationRealizations G p k) := by
  classical
  let rep : S → ValuationRealizations G p k := fun s ↦ (hΦ s).choose
  have hrep : ∀ s, Φ (rep s) = s := fun s ↦ (hΦ s).choose_spec
  let mk : ValuationRealizations G p k → H → ValuationRealizations G p k := fun f σ ↦
    ⟨f.1 ∘ σ.1, f.2.1.comp σ.1.injective, fun u v huv ↦ by
      rw [Function.comp_apply, Function.comp_apply, f.2.2 _ _ (σ.1.injective.ne huv), hH σ.2 u v]⟩
  let e : S × H ≃ ValuationRealizations G p k :=
    { toFun := fun ⟨s, σ⟩ ↦ mk (rep s) σ
      invFun := fun f ↦ ⟨Φ f, ((hfib (rep (Φ f)) f).mp (hrep (Φ f))).choose⟩
      left_inv := fun ⟨s, σ⟩ ↦ by
        have hΦg : Φ (mk (rep s) σ) = s :=
          ((hfib (rep s) (mk (rep s) σ)).mpr ⟨σ, rfl⟩).symm.trans (hrep s)
        refine Prod.ext hΦg (Subtype.ext ?_)
        let τ := ((hfib (rep (Φ (mk (rep s) σ))) (mk (rep s) σ)).mp (hrep _)).choose
        have hτ := ((hfib (rep (Φ (mk (rep s) σ))) (mk (rep s) σ)).mp (hrep _)).choose_spec
        have hr : (rep (Φ (mk (rep s) σ))).1 = (rep s).1 :=
          congrArg Subtype.val (congrArg rep hΦg)
        ext v; exact (rep s).2.1 ((congrFun hr (τ.1 v)).symm.trans (congrFun hτ v).symm)
      right_inv := fun f ↦ Subtype.ext
        ((hfib (rep (Φ f)) f).mp (hrep (Φ f))).choose_spec.symm }
  rw [mul_comm, ← Nat.card_prod, Nat.card_congr e]

/-- `WeightedAut G` acts freely on `ValuationRealizations G p k` with quotient count
`isoClassCount G p k`. -/
theorem natCard_weightedAut_mul_isoClassCount {V : Type*} [Fintype V]
    (G : ValuationGraph V) (p k : ℕ) [Fact p.Prime] :
    Nat.card (WeightedAut G) * isoClassCount G p k = Nat.card (ValuationRealizations G p k) := by
  classical
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let S := {s : Sym (ZMod (p ^ k)) (Fintype.card V) //
    ∃ (lam : Fin (Fintype.card V) → ZMod (p ^ k)) (hlam : Function.Injective lam),
      diagSym lam = s ∧ Nonempty (WeightedIso (diagonalValuationGraph lam hlam) G)}
  have hS_card : Nat.card S = isoClassCount G p k := by
    rw [isoClassCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let Φ : ValuationRealizations G p k → S := fun f ↦
    ⟨diagSym (f.1 ∘ eV), f.1 ∘ eV, f.2.1.comp eV.injective, rfl, ⟨⟨eV, fun i j ↦ by
      by_cases hij : i = j; · subst hij; simp
      · rw [diagonalValuationGraph_weight_of_ne (f.2.1.comp eV.injective) hij]
        exact (f.2.2 (eV i) (eV j) (eV.injective.ne hij)).symm⟩⟩⟩
  refine hS_card ▸ natCard_subgroup_mul_eq_realizations G (WeightedAut G) le_rfl Φ ?_ ?_
  · rintro ⟨s, lam, hlam, rfl, ⟨φ⟩⟩
    refine ⟨⟨lam ∘ φ.1.symm, hlam.comp φ.1.symm.injective, fun u v huv ↦ by
      have h := φ.2 (φ.1.symm u) (φ.1.symm v)
      rw [diagonalValuationGraph_weight_of_ne hlam (φ.1.symm.injective.ne huv)] at h
      simpa using h.symm⟩, Subtype.ext (diagSym_comp_perm lam (eV.trans φ.1.symm))⟩
  · intro f₁ f₂; constructor
    · intro hΦ
      have hms : (Finset.univ.val.map (f₁.1 ∘ eV) : Multiset (ZMod (p ^ k))) =
          Finset.univ.val.map (f₂.1 ∘ eV) := by
        simpa [Φ, diagSym_coe] using congrArg (fun x : S ↦ (x.1 : Multiset (ZMod (p ^ k)))) hΦ
      have hex : ∀ v : V, ∃ u : V, f₁.1 u = f₂.1 v := fun v ↦ by
        have hm : f₂.1 v ∈ Finset.univ.val.map (f₁.1 ∘ eV) := by
          rw [hms]; simpa using Multiset.mem_map_of_mem (f₂.1 ∘ eV)
            (Finset.mem_val.mpr (Finset.mem_univ (eV.symm v)))
        obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hm; exact ⟨eV i, hi⟩
      let τfun : V → V := fun v ↦ (hex v).choose
      have hτ_eq : ∀ v : V, f₁.1 (τfun v) = f₂.1 v := fun v ↦ (hex v).choose_spec
      let τ : Equiv.Perm V := Equiv.ofBijective τfun
        (Finite.injective_iff_bijective.mp fun v₁ v₂ h ↦ f₂.2.1 (by rw [← hτ_eq v₁, ← hτ_eq v₂, h]))
      refine ⟨⟨τ, (mem_weightedAut_iff G τ).mpr fun u v ↦ ?_⟩, funext fun v ↦ (hτ_eq v).symm⟩
      by_cases huv : u = v; · subst huv; simp
      · rw [← f₁.2.2 (τ u) (τ v) (τ.injective.ne huv), ← f₂.2.2 u v huv,
          show τ u = τfun u from rfl, show τ v = τfun v from rfl, hτ_eq, hτ_eq]
    · rintro ⟨σ, hσ⟩; apply Subtype.ext; change diagSym (f₁.1 ∘ eV) = diagSym (f₂.1 ∘ eV)
      rw [hσ, show (f₁.1 ∘ σ.1) ∘ eV = (f₁.1 ∘ eV) ∘ ⇑(eV.trans (σ.1.trans eV.symm)) from
        funext fun i ↦ by simp, diagSym_comp_perm]

/-- Polynomial factor `p ^ j - i * p ^ (j - 1)` counting admissible unit-digit differences at step
`i` within a linked cell. -/
def phiFactor (i p j : ℕ) : ℕ := p ^ j - i * p ^ (j - 1)
/-- Definitional unfolding of `phiFactor`. -/
theorem phiFactor_def (i p j : ℕ) : phiFactor i p j = p ^ j - i * p ^ (j - 1) := rfl

/-- Casting `∏ i ∈ Finset.Icc 1 m, phiFactor i p j` from `ℕ` to `ℚ`. -/
theorem cast_prod_phiFactor_eq (p j m : ℕ) [Fact p.Prime] (hj : 1 ≤ j) :
    ((∏ i ∈ Finset.Icc 1 m, phiFactor i p j : ℕ) : ℚ) =
      ∏ i ∈ Finset.Icc 1 m, ((p : ℚ) ^ j - (i : ℚ) * (p : ℚ) ^ (j - 1)) := by
  have hp : p.Prime := Fact.out
  by_cases hm : m < p
  · push_cast; refine Finset.prod_congr rfl fun i hi ↦ ?_
    have him := (Finset.mem_Icc.mp hi).2
    rw [phiFactor_def, Nat.cast_sub ((Nat.mul_le_mul_right _ (by omega : i ≤ p)).trans_eq
      (by rw [← pow_succ', Nat.sub_add_cancel hj]))]; push_cast; rfl
  · have hpm : p ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hp.one_le, not_lt.mp hm⟩
    have h0N : phiFactor p p j = 0 := by
      rw [phiFactor_def, ← pow_succ', Nat.sub_add_cancel hj, Nat.sub_self]
    have h0Q : (p : ℚ) ^ j - (p : ℚ) * (p : ℚ) ^ (j - 1) = 0 := by
      rw [← pow_succ', Nat.sub_add_cancel hj, sub_self]
    rw [Finset.prod_eq_zero hpm h0N, Nat.cast_zero, (Finset.prod_eq_zero
      (f := fun i : ℕ ↦ (p : ℚ) ^ j - (i : ℚ) * (p : ℚ) ^ (j - 1)) hpm h0Q).symm]

private theorem pVal_castHom_of_lt {p a : ℕ} [Fact p.Prime] {x : ZMod (p ^ (a + 1))}
    (hx : pVal p (a + 1) x < a) :
    pVal p a (ZMod.castHom (pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a)) x) =
      pVal p (a + 1) x := by
  set l := pVal p (a + 1) x; have hp : p.Prime := Fact.out
  obtain ⟨r, hr⟩ :=
    (pVal_eq_iff_unit_mul_pow (p := p) (k := a + 1) (l := l) (hx.le.trans (Nat.le_succ a)) x).mp rfl
  let q := r.1.val % p ^ (a - l)
  have hndvd_q : ¬ p ∣ q := fun hdvd ↦ by
    have hnd := (ZMod.isUnit_iff_coprime r.1.val (p ^ (a + 1 - l))).mp (by simp [r.isUnit])
    have hr_dvd : p ∣ r.1.val := by
      rw [← Nat.div_add_mod r.1.val (p ^ (a - l))]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _) hdvd
    exact hp.not_dvd_one (hnd ▸ Nat.dvd_gcd hr_dvd (dvd_pow_self p (by omega)))
  have hcast : ZMod.castHom (pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a)) x =
      ((q * p ^ l : ℕ) : ZMod (p ^ a)) := by
    rw [hr, map_mul, map_pow, map_natCast, map_natCast, show (r.1.val : ZMod (p ^ a)) =
      (q : ZMod (p ^ a)) + ((r.1.val / p ^ (a - l) : ℕ) : ZMod (p ^ a)) *
        (p : ZMod (p ^ a)) ^ (a - l) from by
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (p ^ a))
        (Nat.mod_add_div' r.1.val (p ^ (a - l))).symm, add_mul, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hx.le, show (p : ZMod (p ^ a)) ^ a = 0 from by
        norm_cast; exact ZMod.natCast_self (p ^ a), mul_zero, add_zero]; push_cast; rfl
  rw [hcast]; exact pVal_nat_mul_pow hx hndvd_q (Nat.mod_lt _ (pow_pos hp.pos _))

private theorem pVal_castHom_eq_zero_of_le {p a : ℕ} [Fact p.Prime] {x : ZMod (p ^ (a + 1))}
    (hx : a ≤ pVal p (a + 1) x) :
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a)) x = 0 := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  exact (pow_dvd_pow p hx).trans (pVal_pow_dvd_val x)

private theorem pVal_succ_of_pVal_castHom_lt {p a : ℕ} [Fact p.Prime] {x : ZMod (p ^ (a + 1))}
    (hx : pVal p a (ZMod.castHom (pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a)) x) < a) :
    pVal p (a + 1) x =
      pVal p a (ZMod.castHom (pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a)) x) := by
  by_contra hne; apply hne; symm; refine pVal_castHom_of_lt ?_; by_contra! hge
  rw [pVal_castHom_eq_zero_of_le hge, pVal_zero] at hx; exact Nat.lt_irrefl a hx

private noncomputable def zmodPowSuccEquiv (p a : ℕ) [Fact p.Prime] :
    ZMod (p ^ (a + 1)) ≃ ZMod (p ^ a) × ZMod p :=
  have hp : p.Prime := Fact.out; have : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have : NeZero (p ^ (a + 1)) := ⟨(pow_pos hp.pos (a + 1)).ne'⟩
  { toFun := fun y ↦ (ZMod.castHom (pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a)) y,
      ((y.val / p ^ a : ℕ) : ZMod p))
    invFun := fun xc ↦ ((xc.1.val + xc.2.val * p ^ a : ℕ) : ZMod (p ^ (a + 1)))
    left_inv := fun y ↦ by
      dsimp only
      rw [show (ZMod.castHom (pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a)) y).val = y.val % p ^ a
        from by rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast],
        ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact y.val_lt)),
        Nat.mod_add_div', ZMod.natCast_zmod_val]
    right_inv := fun ⟨x, c⟩ ↦ by
      have hlt : x.val + c.val * p ^ a < p ^ (a + 1) := by
        have hm := Nat.mul_le_mul_right (p ^ a) (Nat.le_sub_one_of_lt c.val_lt)
        rw [Nat.sub_mul, one_mul, Nat.mul_comm p, ← pow_succ] at hm
        have : p ^ a ≤ p ^ (a + 1) := pow_le_pow_right₀ hp.one_le (Nat.le_succ a)
        have := x.val_lt; omega
      have hval := ZMod.val_natCast_of_lt hlt; ext <;> dsimp only
      · rw [ZMod.castHom_apply, ZMod.cast_eq_val, hval]; push_cast
        rw [show (p : ZMod (p ^ a)) ^ a = 0 from by norm_cast; exact ZMod.natCast_self (p ^ a),
          mul_zero, add_zero, ZMod.natCast_zmod_val]
      · rw [hval, Nat.add_mul_div_right _ _ (pow_pos hp.pos a), Nat.div_eq_of_lt x.val_lt,
          zero_add, ZMod.natCast_zmod_val] }

private theorem pVal_sub_lift_same_proj {p a : ℕ} [Fact p.Prime]
    (x : ZMod (p ^ a)) {c₁ c₂ : ZMod p} (hc : c₁ ≠ c₂) :
    pVal p (a + 1) ((zmodPowSuccEquiv p a).symm (x, c₁) -
      (zmodPowSuccEquiv p a).symm (x, c₂)) = a := by
  have hp : p.Prime := Fact.out; have : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have : NeZero (p ^ (a + 1)) := ⟨(pow_pos hp.pos (a + 1)).ne'⟩
  have haux : ∀ {d₁ d₂ : ZMod p}, d₂.val < d₁.val → pVal p (a + 1)
      ((zmodPowSuccEquiv p a).symm (x, d₁) - (zmodPowSuccEquiv p a).symm (x, d₂)) = a := by
    intro d₁ d₂ hlt
    have hd_lt : d₁.val - d₂.val < p ^ (a + 1 - a) := by
      rw [Nat.add_sub_cancel_left, pow_one]; exact (Nat.sub_le _ _).trans_lt d₁.val_lt
    rw [show (zmodPowSuccEquiv p a).symm (x, d₁) - (zmodPowSuccEquiv p a).symm (x, d₂) =
        (((d₁.val - d₂.val) * p ^ a : ℕ) : ZMod (p ^ (a + 1))) from by
      simp only [zmodPowSuccEquiv, Equiv.coe_fn_symm_mk]
      rw [Nat.cast_mul, Nat.cast_sub hlt.le]; push_cast; ring]
    exact pVal_nat_mul_pow (Nat.lt_succ_self a) (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hlt)
      (by simpa [Nat.add_sub_cancel_left] using hd_lt)) hd_lt
  rcases lt_trichotomy c₁.val c₂.val with hlt | heq | hgt
  · rw [← pVal_neg, neg_sub]; exact haux hlt
  · exact absurd (ZMod.val_injective p heq) hc
  · exact haux hgt

private abbrev PartialRealization {V : Type*} (G : ValuationGraph V) (p a : ℕ) : Type _ :=
  {f : V → ZMod (p ^ a) // ∀ u v : V, u ≠ v →
    (a ≤ G.weight u v → f u = f v) ∧ (G.weight u v < a → pVal p a (f u - f v) = G.weight u v)}

private noncomputable def ccProj {V : Type*} (G : ValuationGraph V) (T : SimpleGraph V) (a : ℕ) :
    (T ⊓ G.thresholdGraph (a + 1)).ConnectedComponent →
      (T ⊓ G.thresholdGraph a).ConnectedComponent :=
  SimpleGraph.ConnectedComponent.map
    (SimpleGraph.Hom.ofLE (inf_le_inf_left T (G.thresholdGraph_antitone (Nat.le_succ a))))

private noncomputable def cellOfComponent {V : Type*} [Fintype V] [DecidableEq V]
    (G : ValuationGraph V) (T : SimpleGraph V) (a : ℕ)
    (c : (T ⊓ G.thresholdGraph a).ConnectedComponent) : Finset (Sym2 V) := by
  classical
  exact (Finset.univ.filter fun e : Sym2 V ↦ e ∈ T.edgeSet ∧ G.symWeight e = a).filter
    fun e ↦ ∀ v ∈ e, (T ⊓ G.thresholdGraph a).connectedComponentMk v = c

private theorem cellOfComponent_inj {V : Type*} [Fintype V] [DecidableEq V]
    (G : ValuationGraph V) (T : SimpleGraph V) (a : ℕ)
    {c₁ c₂ : (T ⊓ G.thresholdGraph a).ConnectedComponent}
    (hne : (cellOfComponent G T a c₁).Nonempty)
    (heq : cellOfComponent G T a c₁ = cellOfComponent G T a c₂) : c₁ = c₂ := by
  classical
  obtain ⟨e, he⟩ := hne; induction e using Sym2.ind with | _ u v =>
  have he' := heq ▸ he; rw [cellOfComponent, Finset.mem_filter] at he he'
  exact (he.2 u (Sym2.mem_mk_left u v)).symm.trans (he'.2 u (Sym2.mem_mk_left u v))

private theorem linkedCells_eq_image_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : ValuationGraph V) (T : SimpleGraph V) (a : ℕ) :
    linkedCells G T a = (Finset.univ.filter fun c ↦
      (cellOfComponent G T a c).Nonempty).image (cellOfComponent G T a) := by
  classical
  ext L; rw [mem_linkedCells_iff, Finset.mem_image]
  exact ⟨fun ⟨hLne, c, hc⟩ ↦
    have hLeq : cellOfComponent G T a c = L := by
      ext e; simp [cellOfComponent, and_assoc, (hc e).symm]
    ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLeq ▸ hLne⟩, hLeq⟩,
    fun ⟨c, hc, h⟩ ↦ h ▸ ⟨(Finset.mem_filter.mp hc).2, c,
      fun e ↦ by simp [cellOfComponent, and_assoc]⟩⟩

private theorem prod_linkedCells_eq_prod_components {V : Type*} [Fintype V] [DecidableEq V]
    (G : ValuationGraph V) (T : SimpleGraph V) (a : ℕ) (f : Finset (Sym2 V) → ℕ) (hf : f ∅ = 1) :
    ∏ L ∈ linkedCells G T a, f L =
      ∏ c : (T ⊓ G.thresholdGraph a).ConnectedComponent, f (cellOfComponent G T a c) := by
  classical
  rw [linkedCells_eq_image_filter, Finset.prod_image (fun c₁ hc₁ _ _ heq ↦
    cellOfComponent_inj G T a (Finset.mem_filter.mp hc₁).2 heq), Finset.prod_filter]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  by_cases hc : (cellOfComponent G T a c).Nonempty
  · simp [hc]
  · rw [ite_eq_right hc, Finset.not_nonempty_iff_eq_empty.mp hc, hf]

private theorem tree_induce_card_edge {V : Type*} [Finite V]
    (G : ValuationGraph V) {T : SimpleGraph V} (hT : T.IsTree) (b : ℕ)
    (c : (T ⊓ G.thresholdGraph b).ConnectedComponent) :
    Nat.card {e : Sym2 V // e ∈ T.edgeSet ∧
        ∀ v ∈ e, (T ⊓ G.thresholdGraph b).connectedComponentMk v = c} + 1 =
      Nat.card {v : V // (T ⊓ G.thresholdGraph b).connectedComponentMk v = c} := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let H := T ⊓ G.thresholdGraph b; let Tc := T.induce c.supp
  have hTc_tree : Tc.IsTree := ⟨c.connected_toSimpleGraph.mono
    fun ⟨_, _⟩ ⟨_, _⟩ (huv : H.Adj _ _) ↦ huv.1, hT.isAcyclic.induce c.supp⟩
  have hedge : Tc.edgeFinset.card =
      Nat.card {e : Sym2 V // e ∈ T.edgeSet ∧ ∀ v ∈ e, H.connectedComponentMk v = c} := by
    rw [Nat.card_eq_fintype_card]
    refine Finset.card_bij (fun e he ↦ ⟨Sym2.map Subtype.val e, by
      induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      exact ⟨he, fun w hw ↦ (Sym2.mem_iff.mp hw).elim (· ▸ u.2) (· ▸ v.2)⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Sym2.map.injective Subtype.val_injective (congrArg Subtype.val heq)) ?_
    rintro ⟨e, he⟩ _; induction e using Sym2.ind with | _ u v =>
    exact ⟨s(⟨u, he.2 u (Sym2.mem_mk_left u v)⟩, ⟨v, he.2 v (Sym2.mem_mk_right u v)⟩),
      SimpleGraph.mem_edgeFinset.mpr he.1, rfl⟩
  rw [← hedge, show Nat.card {v : V // H.connectedComponentMk v = c} = Fintype.card c.supp from
    Nat.card_eq_fintype_card]
  exact hTc_tree.card_edgeFinset

private theorem card_children_eq_card_cell_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : ValuationGraph V) {T : SimpleGraph V} (hperm : IsPermissibleSpanningTree G T)
    (a : ℕ) (c : (T ⊓ G.thresholdGraph a).ConnectedComponent) :
    Nat.card {c' : (T ⊓ G.thresholdGraph (a + 1)).ConnectedComponent // ccProj G T a c' = c} =
      (cellOfComponent G T a c).card + 1 := by
  classical
  let H₁ := T ⊓ G.thresholdGraph (a + 1)
  let ch := Finset.univ.filter fun c' : H₁.ConnectedComponent ↦ ccProj G T a c' = c
  let E_sub : ∀ b, (T ⊓ G.thresholdGraph b).ConnectedComponent → Finset (Sym2 V) :=
    fun b cb ↦ Finset.univ.filter fun e : Sym2 V ↦
      e ∈ T.edgeSet ∧ ∀ v ∈ e, (T ⊓ G.thresholdGraph b).connectedComponentMk v = cb
  let V_sub : ∀ b, (T ⊓ G.thresholdGraph b).ConnectedComponent → Finset V :=
    fun b cb ↦ Finset.univ.filter fun v : V ↦ (T ⊓ G.thresholdGraph b).connectedComponentMk v = cb
  have hV_sum : (V_sub a c).card = ∑ c' ∈ ch, (V_sub (a + 1) c').card := by
    rw [show V_sub a c = ch.biUnion (V_sub (a + 1)) from by
      ext v; simp only [V_sub, ch, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hv ↦ ⟨H₁.connectedComponentMk v, hv, rfl⟩,
        fun ⟨_, hc', heq⟩ ↦ by rw [← heq] at hc'; exact hc'⟩,
      Finset.card_biUnion fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        simp only [V_sub, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)]
  have hE_part : E_sub a c = cellOfComponent G T a c ∪ ch.biUnion (E_sub (a + 1)) := by
    ext e; induction e using Sym2.ind with | _ u v =>
    simp only [E_sub, cellOfComponent, ch, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_univ, true_and]; constructor
    · rintro ⟨heT, hcomp⟩
      have hge_a : a ≤ G.symWeight s(u, v) := (G.thresholdGraph_clique_of_reachable a heT.ne
        ((SimpleGraph.ConnectedComponent.exact ((hcomp u (Sym2.mem_mk_left u v)).trans
          (hcomp v (Sym2.mem_mk_right u v)).symm)).mono inf_le_right)).2
      rcases eq_or_lt_of_le hge_a with hwt_eq | hwt_lt
      · exact Or.inl ⟨⟨heT, hwt_eq.symm⟩, hcomp⟩
      · have hmk : H₁.connectedComponentMk u = H₁.connectedComponentMk v :=
          SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ⟨heT, heT.ne, hwt_lt⟩)
        refine Or.inr ⟨H₁.connectedComponentMk u, hcomp u (Sym2.mem_mk_left u v), heT,
          fun w hw ↦ (Sym2.mem_iff.mp hw).elim (· ▸ rfl) (· ▸ hmk.symm)⟩
    · exact fun h ↦ h.elim (fun ⟨⟨heT, _⟩, hc⟩ ↦ ⟨heT, hc⟩)
        (fun ⟨_, hc', heT, hc⟩ ↦ ⟨heT, fun w hw ↦ by rw [← hc', ← hc w hw]; rfl⟩)
  have hE_sum : (E_sub a c).card =
      (cellOfComponent G T a c).card + ∑ c' ∈ ch, (E_sub (a + 1) c').card := by
    rw [hE_part, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun e h1 h2 ↦ by
      induction e using Sym2.ind with | _ u v =>
      simp only [cellOfComponent, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      simp only [Finset.mem_biUnion, E_sub, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      obtain ⟨_, _, heT, hcomp⟩ := h2
      have hge : a + 1 ≤ G.symWeight s(u, v) := (G.thresholdGraph_clique_of_reachable (a + 1) heT.ne
        ((SimpleGraph.ConnectedComponent.exact ((hcomp u (Sym2.mem_mk_left u v)).trans
          (hcomp v (Sym2.mem_mk_right u v)).symm)).mono inf_le_right)).2; omega),
      Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun e h1 h2 ↦ by
        induction e using Sym2.ind with | _ u v =>
        simp only [E_sub, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne ((h1.2 u (Sym2.mem_mk_left u v)).symm.trans (h2.2 u (Sym2.mem_mk_left u v)))]
  have hsub_eq : ∀ b cb, (E_sub b cb).card + 1 = (V_sub b cb).card := fun b cb ↦ by
    have ht := tree_induce_card_edge G hperm.1 b cb
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
      Fintype.card_subtype] at ht
  have hc_eq := hsub_eq a c
  have hsum_c' := Finset.sum_congr rfl fun c' (_ : c' ∈ ch) ↦ hsub_eq (a + 1) c'
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← hV_sum] at hsum_c'
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change ch.card = (cellOfComponent G T a c).card + 1; omega

private theorem natCard_partialRealization_zero {V : Type*} (G : ValuationGraph V) (p : ℕ) :
    Nat.card (PartialRealization G p 0) = 1 := by
  have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
  have : Unique (PartialRealization G p 0) :=
    ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ ⟨fun _ ↦ Subsingleton.elim _ _, fun h ↦ by omega⟩⟩,
      fun _ ↦ Subtype.ext (funext fun _ ↦ Subsingleton.elim _ _)⟩
  exact Nat.card_unique

private def partialRealizationEquiv {V : Type*} (G : ValuationGraph V) (p k : ℕ)
    (hwt : ∀ u v : V, u ≠ v → G.weight u v < k) :
    PartialRealization G p k ≃ ValuationRealizations G p k where
  toFun f := ⟨f.1, fun u v hfu ↦ by
    by_contra huv; have hp := (f.2 u v huv).2 (hwt u v huv)
    rw [hfu, sub_self, pVal_zero] at hp; have := hwt u v huv; omega,
    fun u v huv ↦ (f.2 u v huv).2 (hwt u v huv)⟩
  invFun f := ⟨f.1, fun u v huv ↦
    ⟨fun hk ↦ absurd (hwt u v huv) (not_lt_of_ge hk), fun _ ↦ f.2.2 u v huv⟩⟩
  left_inv _ := Subtype.ext rfl; right_inv _ := Subtype.ext rfl

private noncomputable def partialRealizationProj {V : Type*} (G : ValuationGraph V) (p a : ℕ)
    [Fact p.Prime] : PartialRealization G p (a + 1) → PartialRealization G p a := fun g ↦
  ⟨fun v ↦ ZMod.castHom (pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a)) (g.1 v),
    fun u v huv ↦ ⟨fun ha ↦ by
      rcases eq_or_lt_of_le ha with rfl | hgt
      · refine sub_eq_zero.mp ?_; rw [← map_sub]
        exact pVal_castHom_eq_zero_of_le ((g.2 u v huv).2 (Nat.lt_succ_self _)).ge
      · exact congrArg (ZMod.castHom (pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a)))
          ((g.2 u v huv).1 hgt),
      fun hlt ↦ by
      have hlt' := Nat.lt_succ_of_lt hlt
      rw [← map_sub, pVal_castHom_of_lt (by rw [(g.2 u v huv).2 hlt']; exact hlt)]
      exact (g.2 u v huv).2 hlt'⟩⟩

private theorem partialRealizationDigit_const {V : Type*} (G : ValuationGraph V)
    {T : SimpleGraph V} (p a : ℕ) [Fact p.Prime] (g : PartialRealization G p (a + 1)) (u v : V)
    (w : (T ⊓ G.thresholdGraph (a + 1)).Walk u v) :
    (zmodPowSuccEquiv p a (g.1 u)).2 = (zmodPowSuccEquiv p a (g.1 v)).2 := by
  induction w with
  | nil => rfl
  | cons hadj _ ih =>
    exact (congrArg (fun z ↦ (zmodPowSuccEquiv p a z).2) ((g.2 _ _ hadj.2.1).1 hadj.2.2)).trans ih

private noncomputable def partialRealizationDigits {V : Type*} (G : ValuationGraph V)
    {T : SimpleGraph V} (hperm : IsPermissibleSpanningTree G T) (p a : ℕ) [Fact p.Prime]
    (g : PartialRealization G p (a + 1)) (c : (T ⊓ G.thresholdGraph a).ConnectedComponent) :
    {c' : (T ⊓ G.thresholdGraph (a + 1)).ConnectedComponent // ccProj G T a c' = c} ↪ ZMod p :=
  { toFun := fun c' ↦ SimpleGraph.ConnectedComponent.lift
      (fun v ↦ (zmodPowSuccEquiv p a (g.1 v)).2)
      (fun u v w _ ↦ partialRealizationDigit_const G p a g u v w) c'.1
    inj' := fun c'₁ c'₂ heq ↦ by
      by_contra hne; have hne_c : c'₁.1 ≠ c'₂.1 := fun h ↦ hne (Subtype.ext h)
      obtain ⟨u, hu⟩ := c'₁.1.nonempty_supp; obtain ⟨v, hv⟩ := c'₂.1.nonempty_supp
      have huv : u ≠ v := fun h ↦ hne_c (by rw [← hu, ← hv, h])
      have hge_a : a ≤ G.weight u v := (G.thresholdGraph_clique_of_reachable a huv
        ((SimpleGraph.ConnectedComponent.exact ((congrArg (ccProj G T a) hu).trans
          (c'₁.2.trans (c'₂.2.symm.trans (congrArg (ccProj G T a) hv.symm))))).mono
          inf_le_right)).2
      have hlt_a1 : G.weight u v < a + 1 := by
        by_contra! hge; exact hne_c (hu.symm.trans ((SimpleGraph.ConnectedComponent.sound
          ((hperm.2 (a + 1) u v).mp (SimpleGraph.Adj.reachable ⟨huv, hge⟩))).trans hv))
      have hpval : pVal p (a + 1) (g.1 u - g.1 v) = a :=
        ((g.2 u v huv).2 hlt_a1).trans (Nat.le_antisymm (Nat.lt_succ_iff.mp hlt_a1) hge_a)
      have hg_ne : g.1 u ≠ g.1 v := fun h ↦ by rw [h, sub_self, pVal_zero] at hpval; omega
      have hd_eq : (zmodPowSuccEquiv p a (g.1 u)).2 = (zmodPowSuccEquiv p a (g.1 v)).2 := by
        have := heq; dsimp only at this; rw [← hu, ← hv] at this
        simpa [SimpleGraph.ConnectedComponent.lift_mk] using this
      exact hg_ne ((zmodPowSuccEquiv p a).injective
        (Prod.ext (((partialRealizationProj G p a g).2 u v huv).1 hge_a) hd_eq)) }

private noncomputable def partialRealizationLift {V : Type*} (G : ValuationGraph V)
    {T : SimpleGraph V} (hperm : IsPermissibleSpanningTree G T) (p a : ℕ) [Fact p.Prime]
    (f : PartialRealization G p a) (ψ : ∀ c : (T ⊓ G.thresholdGraph a).ConnectedComponent,
      {c' : (T ⊓ G.thresholdGraph (a + 1)).ConnectedComponent // ccProj G T a c' = c} ↪ ZMod p) :
    PartialRealization G p (a + 1) := by
  let H₀ := T ⊓ G.thresholdGraph a; let H₁ := T ⊓ G.thresholdGraph (a + 1)
  let proj := ZMod.castHom (pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a))
  let gfun : V → ZMod (p ^ (a + 1)) := fun v ↦ (zmodPowSuccEquiv p a).symm
    (f.1 v, ψ (H₀.connectedComponentMk v) ⟨H₁.connectedComponentMk v, rfl⟩)
  have hg_proj : ∀ v, proj (gfun v) = f.1 v := fun v ↦
    congrArg Prod.fst ((zmodPowSuccEquiv p a).apply_symm_apply (f.1 v, _))
  have hψ_pair : ∀ {c₁ c₂ : H₀.ConnectedComponent}, c₁ = c₂ →
      ∀ (a₁ : {c' // ccProj G T a c' = c₁}) (a₂ : {c' // ccProj G T a c' = c₂}),
        a₁.1 = a₂.1 → ψ c₁ a₁ = ψ c₂ a₂ := by rintro c₁ _ rfl ⟨x, _⟩ ⟨y, _⟩ (rfl : x = y); rfl
  refine ⟨gfun, fun u v huv ↦ ⟨fun hge ↦ ?_, fun hlt ↦ ?_⟩⟩
  · have hr1 := (hperm.2 (a + 1) u v).mp (SimpleGraph.Adj.reachable ⟨huv, hge⟩)
    exact congrArg (zmodPowSuccEquiv p a).symm (Prod.ext
      ((f.2 u v huv).1 (Nat.le_trans (Nat.le_succ a) hge))
      (hψ_pair (SimpleGraph.ConnectedComponent.sound (hr1.mono (inf_le_inf_left _
        (G.thresholdGraph_antitone (Nat.le_succ a))))) _ _
        (SimpleGraph.ConnectedComponent.sound hr1)))
  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt_a | heq_a
    · have hpf := (f.2 u v huv).2 hlt_a
      have hsub : proj (gfun u - gfun v) = f.1 u - f.1 v := by
        rw [map_sub, hg_proj u, hg_proj v]
      rw [pVal_succ_of_pVal_castHom_lt (by rw [hsub, hpf]; exact hlt_a), hsub, hpf]
    · have hmk1_ne : H₁.connectedComponentMk u ≠ H₁.connectedComponentMk v := fun h ↦ by
        have hge := (G.thresholdGraph_clique_of_reachable (a + 1) huv
          ((SimpleGraph.ConnectedComponent.exact h).mono inf_le_right)).2; omega
      have hψ_ne : ∀ {c₁ c₂ : H₀.ConnectedComponent} (hc : c₁ = c₂)
          (a₁ : {c' // ccProj G T a c' = c₁}) (a₂ : {c' // ccProj G T a c' = c₂}),
          a₁.1 ≠ a₂.1 → ψ c₁ a₁ ≠ ψ c₂ a₂ := by
        rintro c₁ _ rfl a₁ a₂ hne heq; exact hne (congrArg Subtype.val ((ψ c₁).injective heq))
      have hv_eq : gfun v = (zmodPowSuccEquiv p a).symm (f.1 u,
          ψ (H₀.connectedComponentMk v) ⟨H₁.connectedComponentMk v, rfl⟩) := by
        dsimp only [gfun]; rw [(f.2 u v huv).1 heq_a.ge]
      dsimp only [gfun] at hv_eq ⊢; rw [hv_eq, heq_a]
      exact pVal_sub_lift_same_proj (f.1 u) (hψ_ne (SimpleGraph.ConnectedComponent.sound
        ((hperm.2 a u v).mp (SimpleGraph.Adj.reachable ⟨huv, heq_a.ge⟩))) _ _ hmk1_ne)

private theorem natCard_partialRealization_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : ValuationGraph V) {T : SimpleGraph V} (hperm : IsPermissibleSpanningTree G T)
    (p a : ℕ) [Fact p.Prime] :
    Nat.card (PartialRealization G p (a + 1)) = Nat.card (PartialRealization G p a) *
      p ^ Fintype.card (T ⊓ G.thresholdGraph a).ConnectedComponent *
      ∏ L ∈ linkedCells G T a, ∏ i ∈ Finset.Icc 1 L.card, (p - i) := by
  classical
  let H₀ := T ⊓ G.thresholdGraph a
  let eprod : PartialRealization G p (a + 1) ≃ PartialRealization G p a ×
      (∀ c : H₀.ConnectedComponent,
        {c' : (T ⊓ G.thresholdGraph (a + 1)).ConnectedComponent // ccProj G T a c' = c} ↪
          ZMod p) :=
    { toFun := fun g ↦ ⟨partialRealizationProj G p a g, partialRealizationDigits G hperm p a g⟩
      invFun := fun ⟨f, ψ⟩ ↦ partialRealizationLift G hperm p a f ψ
      left_inv := fun g ↦ Subtype.ext (funext fun v ↦ by
        dsimp only [partialRealizationLift, partialRealizationProj, partialRealizationDigits]
        exact (zmodPowSuccEquiv p a).symm_apply_apply (g.1 v))
      right_inv := fun ⟨f, ψ⟩ ↦ Prod.ext
        (Subtype.ext (funext fun v ↦
          congrArg Prod.fst ((zmodPowSuccEquiv p a).apply_symm_apply (f.1 v, _))))
        (funext fun c ↦ Function.Embedding.ext fun ⟨c', hc'⟩ ↦ by
          obtain ⟨v, hv⟩ := c'.nonempty_supp
          have hc_eq : H₀.connectedComponentMk v = c := (congrArg (ccProj G T a) hv).trans hc'
          subst hv; change (zmodPowSuccEquiv p a ((zmodPowSuccEquiv p a).symm _)).2 = _
          rw [(zmodPowSuccEquiv p a).apply_symm_apply]; subst hc_eq; rfl) }
  have hfiber : Nat.card (∀ c : H₀.ConnectedComponent,
      ({c' : (T ⊓ G.thresholdGraph (a + 1)).ConnectedComponent // ccProj G T a c' = c} ↪ ZMod p)) =
      p ^ Fintype.card H₀.ConnectedComponent *
        ∏ L ∈ linkedCells G T a, ∏ i ∈ Finset.Icc 1 L.card, (p - i) := by
    rw [Nat.card_pi]; simp_rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, ZMod.card p]
    have hcell : ∀ c : H₀.ConnectedComponent,
        p.descFactorial (Fintype.card {c' // ccProj G T a c' = c}) =
          p * ∏ i ∈ Finset.Icc 1 (cellOfComponent G T a c).card, (p - i) := fun c ↦ by
      rw [← Nat.card_eq_fintype_card, card_children_eq_card_cell_add_one G hperm a c]
      generalize (cellOfComponent G T a c).card = m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.descFactorial_succ, ih, show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m)
          by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.prod_insert (by simp)]; ring
    simp_rw [hcell, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    exact congrArg _ (prod_linkedCells_eq_prod_components G T a
      (fun L ↦ ∏ i ∈ Finset.Icc 1 L.card, (p - i)) (by simp)).symm
  rw [Nat.card_congr eprod, Nat.card_prod, hfiber, mul_assoc]

/-- Exact `ℕ` linked-cell product identity for `Nat.card (WeightedAut G) * isoClassCount G p k`
along any permissible spanning tree `T` of `G`. -/
theorem card_isoClassCount_eq_linked_prod {V : Type*} [Fintype V] [DecidableEq V]
    (G : ValuationGraph V) (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (hwt : ∀ u v : V, u ≠ v → G.weight u v < k)
    {T : SimpleGraph V} (hT : IsPermissibleSpanningTree G T) :
    Nat.card (WeightedAut G) * isoClassCount G p k =
      p ^ k * ∏ a ∈ distinctWeights G, ∏ L ∈ linkedCells G T a,
        ∏ i ∈ Finset.Icc 1 L.card, (p ^ (k - a) - i * p ^ (k - a - 1)) := by
  classical
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hprod : ∀ a, Nat.card (PartialRealization G p a) = ∏ b ∈ Finset.range a,
      (p ^ Fintype.card (T ⊓ G.thresholdGraph b).ConnectedComponent *
        ∏ L ∈ linkedCells G T b, ∏ i ∈ Finset.Icc 1 L.card, (p - i)) := fun a ↦ by
    induction a with
    | zero => rw [Finset.prod_range_zero, natCard_partialRealization_zero]
    | succ a ih =>
      rw [natCard_partialRealization_succ G hT p a, ih, Finset.prod_range_succ, mul_assoc]
  let e : ℕ → ℕ := fun b ↦ ∑ L ∈ linkedCells G T b, L.card
  have hcard_cc : ∀ b, Fintype.card (T ⊓ G.thresholdGraph b).ConnectedComponent =
      1 + ∑ j ∈ Finset.range b, e j := fun b ↦ by
    induction b with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, ← Nat.card_eq_fintype_card]
      exact SimpleGraph.card_connectedComponent_eq_one_iff.mpr
        (hT.1.connected.mono fun u v huv ↦ ⟨huv, huv.ne, Nat.zero_le _⟩)
    | succ b ih =>
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := ccProj G T b) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      have hsum_cells : ∑ L ∈ linkedCells G T b, L.card =
          ∑ c : (T ⊓ G.thresholdGraph b).ConnectedComponent, (cellOfComponent G T b c).card := by
        rw [linkedCells_eq_image_filter, Finset.sum_image (fun c₁ hc₁ _ _ heq ↦
          cellOfComponent_inj G T b (Finset.mem_filter.mp hc₁).2 heq), Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hc : (cellOfComponent G T b c).Nonempty
        · simp [hc]
        · rw [ite_eq_right hc, Finset.not_nonempty_iff_eq_empty.mp hc, Finset.card_empty]
      have hstep : ∀ c ∈ Finset.univ, (Finset.univ.filter fun c' ↦ ccProj G T b c' = c).card =
          (cellOfComponent G T b c).card + 1 := fun c _ ↦ by
        have ht := card_children_eq_card_cell_add_one G hT b c
        rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at ht
      change (Finset.univ : Finset (T ⊓ G.thresholdGraph (b + 1)).ConnectedComponent).card = _
      rw [hfib, Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, smul_eq_mul, mul_one, ← hsum_cells, ih, Finset.sum_range_succ]
      change e b + (1 + ∑ j ∈ Finset.range b, e j) = 1 + (∑ j ∈ Finset.range b, e j + e b); omega
  have hexp_sum : ∀ m, ∑ b ∈ Finset.range m,
      Fintype.card (T ⊓ G.thresholdGraph b).ConnectedComponent =
        m + ∑ j ∈ Finset.range m, (m - 1 - j) * e j := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hcard_cc m]
      have hsplit : ∑ j ∈ Finset.range m, (m + 1 - 1 - j) * e j =
          ∑ j ∈ Finset.range m, (m - 1 - j) * e j + ∑ j ∈ Finset.range m, e j := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have := Finset.mem_range.mp hj
        rw [show m + 1 - 1 - j = (m - 1 - j) + 1 by omega, add_mul, one_mul]
      rw [Finset.sum_range_succ, hsplit, show m + 1 - 1 - m = 0 by omega, zero_mul, add_zero]; omega
  have hreal := hprod (k' + 1)
  rw [Nat.card_congr (partialRealizationEquiv G p (k' + 1) hwt)] at hreal
  rw [natCard_weightedAut_mul_isoClassCount, hreal, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hexp_sum (k' + 1), pow_add,
    show p ^ (∑ j ∈ Finset.range (k' + 1), (k' + 1 - 1 - j) * e j) =
      ∏ j ∈ Finset.range (k' + 1), ∏ L ∈ linkedCells G T j, ∏ _i ∈ Finset.Icc 1 L.card,
        p ^ (k' + 1 - 1 - j) from by
      rw [← Finset.prod_pow_eq_pow_sum]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [e]; rw [mul_comm (k' + 1 - 1 - j), Finset.sum_mul, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun L _ ↦ ?_
      rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel L.card 1,
        ← pow_mul, mul_comm, pow_mul],
    mul_assoc]
  congr 1; rw [← Finset.prod_mul_distrib, show ∏ x ∈ Finset.range (k' + 1),
      ((∏ L ∈ linkedCells G T x, ∏ _i ∈ Finset.Icc 1 L.card, p ^ (k' + 1 - 1 - x)) *
        ∏ L ∈ linkedCells G T x, ∏ i ∈ Finset.Icc 1 L.card, (p - i)) =
      ∏ x ∈ Finset.range (k' + 1), ∏ L ∈ linkedCells G T x, ∏ i ∈ Finset.Icc 1 L.card,
        (p ^ (k' + 1 - x) - i * p ^ (k' + 1 - x - 1)) from by
    refine Finset.prod_congr rfl fun x hx ↦ ?_; have hxk := Finset.mem_range.mp hx
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun L _ ↦ ?_
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.mul_sub_left_distrib, mul_comm (p ^ (k' + 1 - 1 - x)) i,
      show k' + 1 - 1 - x = k' + 1 - x - 1 by omega, ← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ k' + 1 - x)]]
  exact (Finset.prod_subset (fun a ha ↦ let ⟨u, v, huv, h⟩ := (mem_distinctWeights_iff G).mp ha
    Finset.mem_range.mpr (h ▸ hwt u v huv)) fun a _ ha_not ↦ by
    have hempty : linkedCells G T a = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun L hL ↦ by
      obtain ⟨⟨e₀, he₀⟩, _, hmem⟩ := (mem_linkedCells_iff G T a L).mp hL
      have ha₀ := (hmem e₀).mp he₀
      induction e₀ using Sym2.ind with | _ u v =>
      exact ha_not ((mem_distinctWeights_iff G).mpr ⟨u, v, ha₀.1.ne, ha₀.2.1⟩)
    simp [hempty]).symm

/-- Rational linked-cell product formula for `(isoClassCount G p k : ℚ)` along any permissible
spanning tree `T` of `G`. -/
theorem card_isoClassCount_rat_eq_linked_prod {V : Type*} [Fintype V] [DecidableEq V]
    (G : ValuationGraph V) (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (hwt : ∀ u v : V, u ≠ v → G.weight u v < k)
    {T : SimpleGraph V} (hT : IsPermissibleSpanningTree G T) :
    (isoClassCount G p k : ℚ) = ((p : ℚ) ^ k / (Nat.card (WeightedAut G) : ℚ)) *
      ∏ a ∈ distinctWeights G, ∏ L ∈ linkedCells G T a,
        ∏ i ∈ Finset.Icc 1 L.card, ((p : ℚ) ^ (k - a) - (i : ℚ) * (p : ℚ) ^ (k - a - 1)) := by
  have haut_ne : (Nat.card (WeightedAut G) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hnat := congrArg (Nat.cast : ℕ → ℚ) (card_isoClassCount_eq_linked_prod G p k hk hwt hT)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, show ((∏ a ∈ distinctWeights G,
      ∏ L ∈ linkedCells G T a, ∏ i ∈ Finset.Icc 1 L.card,
        (p ^ (k - a) - i * p ^ (k - a - 1)) : ℕ) : ℚ) =
      ∏ a ∈ distinctWeights G, ∏ L ∈ linkedCells G T a, ∏ i ∈ Finset.Icc 1 L.card,
        ((p : ℚ) ^ (k - a) - (i : ℚ) * (p : ℚ) ^ (k - a - 1)) from by
    rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun a ha ↦ ?_
    rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun L _ ↦ ?_
    obtain ⟨u, v, huv, rfl⟩ := (mem_distinctWeights_iff G).mp ha
    have := hwt u v huv
    simpa [phiFactor_def] using cast_prod_phiFactor_eq p (k - G.weight u v) L.card (by omega)]
    at hnat
  rw [div_mul_eq_mul_div, eq_div_iff haut_ne, mul_comm]; exact hnat

/-- Evaluates a product over `linkedCells G T a` using an explicit surjection indexing the
connected components of `T ⊓ G.thresholdGraph a`. -/
theorem prod_linkedCells_eq_prod_of_map {n m : ℕ} {G : ValuationGraph (Fin n)}
    {T : SimpleGraph (Fin n)} [DecidableRel T.Adj] (a : ℕ)
    (f : Finset (Sym2 (Fin n)) → ℕ) (hf : f ∅ = 1) (comp : Fin n → Fin m)
    (hsurj : Function.Surjective comp)
    (hreach : ∀ u v, (T ⊓ G.thresholdGraph a).Reachable u v ↔ comp u = comp v) :
    ∏ L ∈ linkedCells G T a, f L =
      ∏ k : Fin m, f ((Finset.univ.filter fun e : Sym2 (Fin n) ↦
        e ∈ T.edgeFinset ∧ G.symWeight e = a).filter fun e ↦ ∀ v ∈ e, comp v = k) := by
  classical
  rw [prod_linkedCells_eq_prod_components G T a f hf]
  let eC : (T ⊓ G.thresholdGraph a).ConnectedComponent ≃ Fin m :=
    { toFun := SimpleGraph.ConnectedComponent.lift comp fun u v w _ ↦ (hreach u v).mp ⟨w⟩
      invFun := fun k ↦ (T ⊓ G.thresholdGraph a).connectedComponentMk (hsurj k).choose
      left_inv := fun c ↦ by
        obtain ⟨u, rfl⟩ := c.exists_rep
        exact SimpleGraph.ConnectedComponent.sound ((hreach _ _).mpr (hsurj (comp u)).choose_spec)
      right_inv := fun k ↦ (hsurj k).choose_spec }
  refine Fintype.prod_equiv eC _ _ fun c ↦ congrArg f (Finset.ext fun e ↦ ?_)
  induction e using Sym2.ind with | _ u v =>
  simp only [cellOfComponent, Finset.mem_filter, Finset.mem_univ, SimpleGraph.mem_edgeFinset,
    true_and]
  exact and_congr_right fun _ ↦ forall₂_congr fun w _ ↦ eC.injective.eq_iff.symm

/-- A map invariant along every edge of `H` is constant on reachable pairs in `H`. -/
theorem walk_comp_eq_of_adj {n : ℕ} {α : Type*} {H : SimpleGraph (Fin n)}
    (f : Fin n → α) (hf : ∀ x y, H.Adj x y → f x = f y) {u v : Fin n}
    (h : H.Reachable u v) : f u = f v := by
  obtain ⟨w⟩ := h; induction w with | nil => rfl | cons h' _ ih => exact (hf _ _ h').trans ih

/-- Evaluates `pVal p k x` from a decomposition `x.val = q * p ^ l` with `¬ p ∣ q` and `l < k`. -/
theorem pVal_zmod_eq_of_val {p k l q : ℕ} [Fact p.Prime] {x : ZMod (p ^ k)}
    (hl : l < k) (hq : x.val = q * p ^ l) (hnd : ¬ p ∣ q) : pVal p k x = l := by
  have hp : p.Prime := Fact.out
  have hlt : q < p ^ (k - l) := Nat.lt_of_mul_lt_mul_right
    (by rw [← pow_add, Nat.sub_add_cancel hl.le, ← hq]; exact x.val_lt)
  rw [← ZMod.natCast_zmod_val x, hq]; exact pVal_nat_mul_pow hl hnd hlt

end LinkedCellsAndTheoremFive

end Papers.arxiv_2412_11358
