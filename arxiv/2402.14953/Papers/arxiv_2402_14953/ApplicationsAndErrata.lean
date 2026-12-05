module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Bailey, David Brown, Michael Snyder,
   Nicole Turner, "Dot Product Representations of Graphs Using Tropical Arithmetic",
   arXiv:2402.14953v1, https://arxiv.org/abs/2402.14953. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14953.ClassicalVsTropical
public import Papers.arxiv_2402_14953.DualityAndBounds
public import Papers.arxiv_2402_14953.Caterpillars
public import Papers.arxiv_2402_14953.Representations

import Mathlib.Tactic.Linarith

/-!
# Tropical Graph Applications and Formalization Note Witnesses (Section 8)

Formalizes Section 8 (`Applications`, `L390-459`) and compiling counterexamples and repairs for
`README.md` (`## Formalization Notes`) of `arXiv:2402.14953v1` (`Tropical_ArXiv.tex`) under standard
Lean axioms on canonical `SimpleGraph`, `MinTropical (WithTop ℝ)`, and `MaxTropical (WithBot ℝ)`
carriers.

## Main declarations

- **Sec 8.1 (`L394-425`)**: `studentRating`, `studentVec`, `studentGraph`, `studentVec_isMinDPR`,
  `studentGraph_B_unique_neighbor`, `studentGraph_B_degree_one`,
  `studentGraph_remaining_neighbors`, `studentGraph_pairing_valid`.
- **Sec 8.2 (`L428-458`)**: `fundHolding`, `fundVec`, `fundGraph`, `fundVec_isMaxDPR`,
  `fundGraph_maxClique`, `fundGraph_maxIndep`.
- **Formalization notes (`README.md`)**: `maxPlusLiteralDiagVec`,
  `erratum_literal_maxPlus_fails_on_bot_two`, `erratum_literal_maxPlus_fails_general`,
  `erratum_maxPlus_repaired_on_bot_two` (via `maxPlusDiagConstruction` and
  `maxPlusDiagConstruction_isRep`), `erratum_minPlus_upperTriangular_edge_ne_four_thirds`,
  `erratum_dimOne_complete_two`, `erratum_join_max_tropical_bot_two`,
  `erratum_multiComponent_caterpillar_counterexample`,
  `erratum_conjecture_min_le_max_counterexample`.

## Source correspondence (`Tropical_ArXiv.tex`)

- `L394-425` (Sec 8.1, Student pairing): `studentRating`, `studentVec`, `studentGraph`,
  `studentVec_isMinDPR`, `studentGraph_B_unique_neighbor`, `studentGraph_B_degree_one`,
  `studentGraph_remaining_neighbors`, `studentGraph_pairing_valid`.
- `L428-458` (Sec 8.2, Mutual funds): `fundHolding`, `fundVec`, `fundGraph`, `fundVec_isMaxDPR`,
  `fundGraph_maxClique`, `fundGraph_maxIndep`.

## Formalization notes

- Discrepancy witnesses corresponding to `L183`, `L206-212`, `L223`/`L258`, `L295`, `L378`, and
  `L388`/`L464` are proved in `section ErrataWitnesses`; see `Papers/arxiv_2402_14953/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2402_14953

open SimpleGraph

/-! ### Section 8.1: Min-Plus Tropical Dot Product Application (Student Pairing) -/

section StudentPairing

/-- Skill-rating matrix on `0..3` for students `A..F` (`0..5`) across 4 areas (`Sec 8.1`). -/
def studentRating : Fin 6 → Fin 4 → ℕ :=
  ![![2, 2, 1, 0], ![1, 2, 2, 1], ![1, 1, 3, 3],
    ![3, 3, 0, 0], ![2, 1, 3, 2], ![1, 2, 2, 3]]

/-- Definitional expansion of `studentRating`. -/
lemma studentRating_def :
    studentRating = ![![2, 2, 1, 0], ![1, 2, 2, 1], ![1, 1, 3, 3],
      ![3, 3, 0, 0], ![2, 1, 3, 2], ![1, 2, 2, 3]] := by rfl

/-- Min-plus tropical skill vectors in `MinTropical (WithTop ℝ)` for students `A..F` (`0..5`). -/
noncomputable def studentVec : Fin 6 → Fin 4 → MinTropical (WithTop ℝ) :=
  fun s i ↦ MinTropical.trop (((studentRating s i : ℕ) : ℝ) : WithTop ℝ)

/-- Definitional expansion of `studentVec`. -/
lemma studentVec_def :
    studentVec = fun s i ↦ MinTropical.trop (((studentRating s i : ℕ) : ℝ) : WithTop ℝ) := by rfl

/-- Coordinate evaluation of `studentVec`. -/
@[simp] theorem studentVec_apply (s : Fin 6) (i : Fin 4) :
    studentVec s i = MinTropical.trop (((studentRating s i : ℕ) : ℝ) : WithTop ℝ) := by rfl

/-- Student compatibility graph on `Fin 6`: `u ≠ v` are adjacent iff `3 ≤ min_i (u_i + v_i)`. -/
def studentGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ 3 ≤ Finset.univ.inf' Finset.univ_nonempty
    (fun i : Fin 4 ↦ studentRating u i + studentRating v i)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [add_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional adjacency formula for `studentGraph`. -/
lemma studentGraph_def (u v : Fin 6) :
    studentGraph.Adj u v = (u ≠ v ∧ 3 ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin 4 ↦ studentRating u i + studentRating v i)) := by rfl

/-- Adjacency in `studentGraph` iff `u ≠ v` and `3 ≤ min_i (u_i + v_i)`. -/
@[simp] theorem studentGraph_adj (u v : Fin 6) :
    studentGraph.Adj u v ↔ u ≠ v ∧ 3 ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin 4 ↦ studentRating u i + studentRating v i) := by rfl

instance instDecidableRelStudentGraphAdj : DecidableRel studentGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (studentGraph_adj u v)

/-- Coordinate-sum equivalence for `studentGraph`: `u ≠ v` and every skill sum is at least `3`.
-/
theorem studentGraph_adj_iff_forall (u v : Fin 6) :
    studentGraph.Adj u v ↔ u ≠ v ∧ ∀ i : Fin 4, 3 ≤ studentRating u i + studentRating v i := by
  rw [studentGraph_adj, Finset.le_inf'_iff]; simp only [Finset.mem_univ, forall_true_left]

/-- **Sec 8.1 DPR**: `studentVec` represents `studentGraph` in min-plus at threshold `t = 3`. -/
theorem studentVec_isMinDPR : studentGraph.IsMinTropicalDotProductRep studentVec 3 := by
  refine isMinTropicalDotProductRep_of_real (by norm_num) fun u v huv ↦ ?_
  rw [studentGraph_adj_iff_forall, and_iff_right huv]
  refine forall_congr' fun i ↦ ?_; norm_cast

/-- In `studentGraph`, student `B` (`1`) is adjacent exclusively to student `E` (`4`). -/
theorem studentGraph_B_unique_neighbor : ∀ v : Fin 6, studentGraph.Adj 1 v ↔ v = 4 := by
  intro v; fin_cases v <;> decide

/-- In `studentGraph`, student `B` (`1`) has degree `1` (`Section 8.1`). -/
theorem studentGraph_B_degree_one : studentGraph.degree 1 = 1 := by
  have hnb : studentGraph.neighborFinset 1 = {4} := by
    ext v; simp only [mem_neighborFinset, studentGraph_B_unique_neighbor, Finset.mem_singleton]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]

/-- After pairing `{B, E}`, `F` (`5`) is only adjacent to `A` (`0`) or `E` (`4`), and `D` (`3`)
only to `C` (`2`). -/
theorem studentGraph_remaining_neighbors :
    (∀ v : Fin 6, studentGraph.Adj 5 v ↔ v = 0 ∨ v = 4) ∧
      (∀ v : Fin 6, studentGraph.Adj 3 v ↔ v = 2) := by
  constructor <;> intro v <;> fin_cases v <;> decide

/-- **Sec 8.1 valid pairing**: `{B, E}`, `{A, F}`, `{C, D}` (`{1, 4}`, `{0, 5}`, `{2, 3}`). -/
theorem studentGraph_pairing_valid :
    studentGraph.Adj 1 4 ∧ studentGraph.Adj 0 5 ∧ studentGraph.Adj 2 3 := by decide

end StudentPairing

/-! ### Section 8.2: Max-Plus Tropical Dot Product Application (Mutual Funds) -/

section MutualFunds

/-- Binary portfolio matrix for mutual funds `A, B, C, D, E, F, H` (`0..6`) across 5 securities
(`Section 8.2`). -/
def fundHolding : Fin 7 → Fin 5 → ℕ :=
  ![![1, 0, 0, 1, 0], ![1, 1, 0, 0, 0], ![0, 0, 1, 1, 0], ![0, 0, 1, 1, 1],
    ![0, 1, 1, 0, 1], ![1, 0, 0, 0, 1], ![0, 1, 0, 1, 0]]

/-- Definitional expansion of `fundHolding`. -/
lemma fundHolding_def :
    fundHolding = ![![1, 0, 0, 1, 0], ![1, 1, 0, 0, 0], ![0, 0, 1, 1, 0], ![0, 0, 1, 1, 1],
      ![0, 1, 1, 0, 1], ![1, 0, 0, 0, 1], ![0, 1, 0, 1, 0]] := by rfl

/-- Max-plus tropical portfolio vectors in `MaxTropical (WithBot ℝ)` for the 7 mutual funds. -/
noncomputable def fundVec : Fin 7 → Fin 5 → MaxTropical (WithBot ℝ) :=
  fun f i ↦ MaxTropical.trop (((fundHolding f i : ℕ) : ℝ) : WithBot ℝ)

/-- Definitional expansion of `fundVec`. -/
lemma fundVec_def :
    fundVec = fun f i ↦ MaxTropical.trop (((fundHolding f i : ℕ) : ℝ) : WithBot ℝ) := by rfl

/-- Coordinate evaluation of `fundVec`. -/
@[simp] theorem fundVec_apply (f : Fin 7) (i : Fin 5) :
    fundVec f i = MaxTropical.trop (((fundHolding f i : ℕ) : ℝ) : WithBot ℝ) := by rfl

/-- Mutual fund overlap graph on `Fin 7`: `u ≠ v` are adjacent iff `2 ≤ max_i (u_i + v_i)`. -/
def fundGraph : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ 2 ≤ Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin 5 ↦ fundHolding u i + fundHolding v i)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa only [add_comm] using h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional adjacency formula for `fundGraph`. -/
lemma fundGraph_def (u v : Fin 7) :
    fundGraph.Adj u v = (u ≠ v ∧ 2 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin 5 ↦ fundHolding u i + fundHolding v i)) := by rfl

/-- Adjacency in `fundGraph` iff `u ≠ v` and `2 ≤ max_i (u_i + v_i)`. -/
@[simp] theorem fundGraph_adj (u v : Fin 7) :
    fundGraph.Adj u v ↔ u ≠ v ∧ 2 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin 5 ↦ fundHolding u i + fundHolding v i) := by rfl

instance instDecidableRelFundGraphAdj : DecidableRel fundGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (fundGraph_adj u v)

/-- Coordinate-sum equivalence for `fundGraph`: `u ≠ v` and some security sum is at least `2`. -/
theorem fundGraph_adj_iff_exists (u v : Fin 7) :
    fundGraph.Adj u v ↔ u ≠ v ∧ ∃ i : Fin 5, 2 ≤ fundHolding u i + fundHolding v i := by
  rw [fundGraph_adj, Finset.le_sup'_iff]; simp only [Finset.mem_univ, true_and]

/-- **Sec 8.2 DPR**: `fundVec` represents `fundGraph` in max-plus at threshold `t = 2`. -/
theorem fundVec_isMaxDPR : fundGraph.IsMaxTropicalDotProductRep fundVec 2 := by
  refine isMaxTropicalDotProductRep_of_real (by norm_num) fun u v huv ↦ ?_
  rw [fundGraph_adj_iff_exists, and_iff_right huv]
  refine exists_congr fun i ↦ ?_; norm_cast

private lemma card_inter_pair_le_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s : Finset V} (hs : G.IsClique (s : Set V)) {a b : V} (hab : a ≠ b) (hn : ¬ G.Adj a b) :
    (s ∩ {a, b}).card ≤ 1 := by
  by_contra! hgt
  have hsub : {a, b} ⊆ s ∩ {a, b} := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    (by rw [Finset.card_pair hab]; omega) |>.symm.subset
  exact hn (hs (Finset.mem_inter.mp (hsub (Finset.mem_insert_self a {b}))).1
    (Finset.mem_inter.mp (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))).1 hab)

private lemma card_inter_clique_le_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s t : Finset V} (hs : G.IsIndepSet (s : Set V)) (ht : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → G.Adj a b) :
    (s ∩ t).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_; by_contra hab
  exact hs (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 hab
    (ht a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hab)

/-- **Sec 8.2 maximum clique**: `{A, C, D, H}` (`{0, 2, 3, 6}`) is a clique in `fundGraph` and
`fundGraph.cliqueNum = 4`. -/
theorem fundGraph_maxClique :
    fundGraph.IsClique ({0, 2, 3, 6} : Set (Fin 7)) ∧ fundGraph.cliqueNum = 4 := by
  have hclFin : fundGraph.IsClique (({0, 2, 3, 6} : Finset (Fin 7)) : Set (Fin 7)) :=
    fun u hu v hv huv ↦ (by decide : ∀ a ∈ ({0, 2, 3, 6} : Finset (Fin 7)),
      ∀ b ∈ ({0, 2, 3, 6} : Finset (Fin 7)), a ≠ b → fundGraph.Adj a b) u hu v hv huv
  refine ⟨by simpa using hclFin, le_antisymm (csSup_le' fun n ⟨s, hs⟩ ↦ ?_) (le_of_eq_of_le
    (by decide : ({0, 2, 3, 6} : Finset (Fin 7)).card = 4).symm hclFin.card_le_cliqueNum)⟩
  rw [← hs.card_eq]
  have hp : ∀ x : Fin 7, x ∈ ({0, 4} : Finset (Fin 7)) ∨ x ∈ ({1, 2} : Finset (Fin 7)) ∨
      x ∈ ({5, 6} : Finset (Fin 7)) ∨ x ∈ ({3} : Finset (Fin 7)) := by decide
  have hcov : s ⊆ (s ∩ {0, 4}) ∪ (s ∩ {1, 2}) ∪ (s ∩ {5, 6}) ∪ (s ∩ {3}) := fun x hx ↦ by
    rcases hp x with h | h | h | h <;> simp [hx, h]
  have h04 := card_inter_pair_le_one hs.isClique (by decide : (0 : Fin 7) ≠ 4) (by decide)
  have h12 := card_inter_pair_le_one hs.isClique (by decide : (1 : Fin 7) ≠ 2) (by decide)
  have h56 := card_inter_pair_le_one hs.isClique (by decide : (5 : Fin 7) ≠ 6) (by decide)
  have h3 : (s ∩ {3}).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
  have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le ((s ∩ {0, 4}) ∪ (s ∩ {1, 2})) (s ∩ {5, 6})
  have h4 := Finset.card_union_le (s ∩ {0, 4}) (s ∩ {1, 2})
  omega

/-- **Sec 8.2 maximum independent set**: `{A, E}` (`{0, 4}`) is an independent set in `fundGraph`
and `fundGraph.indepNum = 2`. -/
theorem fundGraph_maxIndep :
    fundGraph.IsIndepSet ({0, 4} : Set (Fin 7)) ∧ fundGraph.indepNum = 2 := by
  have hindFin : fundGraph.IsIndepSet (({0, 4} : Finset (Fin 7)) : Set (Fin 7)) :=
    fun u hu v hv huv ↦ (by decide : ∀ a ∈ ({0, 4} : Finset (Fin 7)),
      ∀ b ∈ ({0, 4} : Finset (Fin 7)), a ≠ b → ¬ fundGraph.Adj a b) u hu v hv huv
  refine ⟨by simpa using hindFin, le_antisymm (csSup_le' fun n ⟨s, hs⟩ ↦ ?_) (le_of_eq_of_le
    (by decide : ({0, 4} : Finset (Fin 7)).card = 2).symm hindFin.card_le_indepNum)⟩
  rw [← hs.card_eq]
  by_cases h6 : (6 : Fin 7) ∈ s
  · have h6adj : ∀ x : Fin 7, x ∉ ({5, 6} : Finset (Fin 7)) → 6 ≠ x ∧ fundGraph.Adj 6 x := by
      decide
    have hsub : s ⊆ {5, 6} := fun x hx ↦ by
      by_contra hx'; exact hs.isIndepSet h6 hx (h6adj x hx').1 (h6adj x hx').2
    exact (Finset.card_le_card hsub).trans (by decide)
  · have hcov : ∀ x : Fin 7, x ≠ 6 → x ∈ ({0, 1, 5} : Finset (Fin 7)) ∨
        x ∈ ({2, 3, 4} : Finset (Fin 7)) := by decide
    have hsub : s ⊆ (s ∩ {0, 1, 5}) ∪ (s ∩ {2, 3, 4}) := fun x hx ↦ by
      rcases hcov x (fun h ↦ h6 (h ▸ hx)) with h | h <;> simp [hx, h]
    have hA := card_inter_clique_le_one hs.isIndepSet (t := {0, 1, 5}) (by decide)
    have hB := card_inter_clique_le_one hs.isIndepSet (t := {2, 3, 4}) (by decide)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

end MutualFunds

/-! ### Compiling Counterexamples and Repairs for `README.md` (`## Formalization Notes`) -/

section ErrataWitnesses

/-- Literal max-plus formula from Section 5 (`L207-211`) setting diagonal `j = e v` to `t`,
adjacent entries to `t / 3`, and non-adjacent off-diagonal entries to `0`. -/
noncomputable def maxPlusLiteralDiagVec {V : Type*} (G : SimpleGraph V) (e : V ≃ Fin (Nat.card V))
    (t : ℝ) : V → Fin (Nat.card V) → MaxTropical (WithBot ℝ) :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  fun v j ↦ MaxTropical.trop
    ((if j = e v then t else if G.Adj v (e.symm j) then t / 3 else 0 : ℝ) : WithBot ℝ)

/-- Definitional expansion of `maxPlusLiteralDiagVec`. -/
lemma maxPlusLiteralDiagVec_def {V : Type*} (G : SimpleGraph V) (e : V ≃ Fin (Nat.card V))
    (t : ℝ) :
    maxPlusLiteralDiagVec G e t = let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      fun v j ↦ MaxTropical.trop
        ((if j = e v then t else if G.Adj v (e.symm j) then t / 3 else 0 : ℝ) : WithBot ℝ) := by
  rfl

/-- Diagonal entry `j = e v` of `maxPlusLiteralDiagVec` is `trop t`. -/
@[simp] theorem maxPlusLiteralDiagVec_apply_self {V : Type*} (G : SimpleGraph V)
    (e : V ≃ Fin (Nat.card V)) (t : ℝ) (v : V) :
    maxPlusLiteralDiagVec G e t v (e v) = MaxTropical.trop (t : WithBot ℝ) := by
  simp [maxPlusLiteralDiagVec]

/-- Off-diagonal non-adjacent entry of `maxPlusLiteralDiagVec` is `trop 0`. -/
@[simp] theorem maxPlusLiteralDiagVec_apply_ne_of_not_adj {V : Type*} (G : SimpleGraph V)
    (e : V ≃ Fin (Nat.card V)) (t : ℝ) {v : V} {j : Fin (Nat.card V)} (hne : j ≠ e v)
    (hnadj : ¬ G.Adj v (e.symm j)) :
    maxPlusLiteralDiagVec G e t v j = MaxTropical.trop ((0 : ℝ) : WithBot ℝ) := by
  simp [maxPlusLiteralDiagVec, hne, hnadj]

/-- **Erratum (`L206-212`)**: The literal diagonal-`t` max-plus formula at `t = 1` fails
`IsMaxTropicalDotProductRep` on `(⊥ : SimpleGraph (Fin 2))` since `0 ≠ 1` has dot product
`1 ≥ 1` while `¬ (⊥ : SimpleGraph (Fin 2)).Adj 0 1`. -/
theorem erratum_literal_maxPlus_fails_on_bot_two :
    let f : Fin 2 → Fin 2 → MaxTropical (WithBot ℝ) := fun v j ↦ MaxTropical.trop
      ((if j = v then 1 else if (⊥ : SimpleGraph (Fin 2)).Adj v j then 1 / 3 else 0 : ℝ) :
        WithBot ℝ)
    MaxTropical.trop ((1 : ℝ) : WithBot ℝ) ≤ f 0 ⬝ᵥ f 1 ∧
      ¬ (⊥ : SimpleGraph (Fin 2)).Adj 0 1 ∧
      ¬ (⊥ : SimpleGraph (Fin 2)).IsMaxTropicalDotProductRep f 1 := by
  intro f
  have hge : MaxTropical.trop ((1 : ℝ) : WithBot ℝ) ≤ f 0 ⬝ᵥ f 1 := by
    rw [trop_le_dotProduct_maxTropical_iff]; exact ⟨0, by simp [f]⟩
  have hnadj : ¬ (⊥ : SimpleGraph (Fin 2)).Adj 0 1 := by simp
  refine ⟨hge, hnadj, fun hrep ↦ hnadj ((hrep.2 (by decide : (0 : Fin 2) ≠ 1)).mpr hge)⟩

/-- General failure of `maxPlusLiteralDiagVec` (`L206-212`): for any `G ≠ ⊤`, `e`, and `t : ℝ`,
`maxPlusLiteralDiagVec G e t` fails `IsMaxTropicalDotProductRep`. -/
theorem erratum_literal_maxPlus_fails_general {V : Type*} {G : SimpleGraph V} (hne : G ≠ ⊤)
    (e : V ≃ Fin (Nat.card V)) (t : ℝ) :
    ¬ G.IsMaxTropicalDotProductRep (maxPlusLiteralDiagVec G e t) t := by
  intro hrep; apply hne; ext u v; simp only [top_adj]
  refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩; by_contra hnadj
  have hnadj' : ¬ G.Adj v (e.symm (e u)) := by
    simpa only [Equiv.symm_apply_apply] using fun h ↦ hnadj h.symm
  have hdot : MaxTropical.trop (t : WithBot ℝ) ≤
      maxPlusLiteralDiagVec G e t u ⬝ᵥ maxPlusLiteralDiagVec G e t v := by
    rw [trop_le_dotProduct_maxTropical_iff]; refine ⟨e u, ?_⟩
    rw [maxPlusLiteralDiagVec_apply_self,
      maxPlusLiteralDiagVec_apply_ne_of_not_adj G e t (e.injective.ne huv) hnadj']; simp
  exact hnadj ((hrep.2 huv).mpr hdot)

/-- Repair verification (`L206-212`): `maxPlusDiagConstruction` with diagonal `2 * t / 3`
(`Representations.lean`) gives a valid max-plus DPR on `(⊥ : SimpleGraph (Fin 2))` at `t = 1`. -/
theorem erratum_maxPlus_repaired_on_bot_two :
    (⊥ : SimpleGraph (Fin 2)).IsMaxTropicalDotProductRep
      (maxPlusDiagConstruction (⊥ : SimpleGraph (Fin 2)) (finCongr (Nat.card_fin 2).symm) 1) 1 :=
  maxPlusDiagConstruction_isRep (⊥ : SimpleGraph (Fin 2)) (finCongr (Nat.card_fin 2).symm)
    zero_lt_one

/-- **Erratum (`L183`)**: On `K₂ ⊕g K₁` (`Fin 3` with edge `0-1` and isolated vertex `2`),
`minPlusUpperTriangularVec` gives edge dot product `trop 1 ≠ trop (4 / 3)`. -/
theorem erratum_minPlus_upperTriangular_edge_ne_four_thirds :
    let G : SimpleGraph (Fin 3) :=
      SimpleGraph.fromRel fun i j : Fin 3 ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
    let e : Fin 3 ≃ Fin (Nat.card (Fin 3)) := finCongr (Nat.card_fin 3).symm
    minPlusUpperTriangularVec G e 1 0 ⬝ᵥ minPlusUpperTriangularVec G e 1 1 =
        MinTropical.trop ((1 : ℝ) : WithTop ℝ) ∧
      minPlusUpperTriangularVec G e 1 0 ⬝ᵥ minPlusUpperTriangularVec G e 1 1 ≠
        MinTropical.trop ((4 / 3 : ℝ) : WithTop ℝ) := by
  intro G e
  have heq : minPlusUpperTriangularVec G e 1 0 ⬝ᵥ minPlusUpperTriangularVec G e 1 1 =
      MinTropical.trop ((1 : ℝ) : WithTop ℝ) := by
    refine le_antisymm ?_ (minPlusUpperTriangularVec_adj_bounds G e zero_lt_one (by simp [G])).1
    rw [dotProduct, ← IdempotentSemiring.tsum_def]
    have hle := IdempotentSemiring.tsum_le_of_mem (f := fun r ↦
      minPlusUpperTriangularVec G e 1 0 r * minPlusUpperTriangularVec G e 1 1 r)
      (Finset.mem_univ (e 2))
    rw [minPlusUpperTriangularVec_apply_gt_of_not_adj G e 1 (by rw [Fin.lt_def]; simp [e])
        (by simp [G, e]),
      minPlusUpperTriangularVec_apply_gt_of_not_adj G e 1 (by rw [Fin.lt_def]; simp [e])
        (by simp [G, e]), ← MinTropical.trop_add] at hle
    refine hle.trans_eq (congrArg MinTropical.trop ?_)
    rw [← WithTop.coe_add, WithTop.coe_eq_coe]; norm_num
  refine ⟨heq, fun h ↦ ?_⟩
  rw [heq] at h; have h' := congrArg MinTropical.untrop h
  simp only [MinTropical.untrop_trop, WithTop.coe_eq_coe] at h'; norm_num at h'

/-- **Erratum (`L223`, `L258`)**: `(⊤ : SimpleGraph (Fin 2))` and `(⊥ : SimpleGraph (Fin 2))` are
threshold graphs with `minTropicalDotProductDim = 0 ≠ 1` and
`maxTropicalDotProductDim = 0 ≠ 1`. -/
theorem erratum_dimOne_complete_two :
    (⊤ : SimpleGraph (Fin 2)).IsThresholdGraph ∧
      (⊤ : SimpleGraph (Fin 2)).minTropicalDotProductDim = 0 ∧
      (⊤ : SimpleGraph (Fin 2)).minTropicalDotProductDim ≠ 1 ∧
      (⊥ : SimpleGraph (Fin 2)).IsThresholdGraph ∧
      (⊥ : SimpleGraph (Fin 2)).maxTropicalDotProductDim = 0 ∧
      (⊥ : SimpleGraph (Fin 2)).maxTropicalDotProductDim ≠ 1 := by
  refine ⟨isThresholdGraph_top, minTropicalDotProductDim_top, ?_, isThresholdGraph_bot,
    maxTropicalDotProductDim_bot, ?_⟩ <;> simp [minTropicalDotProductDim_top,
    maxTropicalDotProductDim_bot]

/-- **Erratum (`L295`)**: `((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 1)))` has
`maxTropicalDotProductDim = 1 ≠ 0 = (⊥ : SimpleGraph (Fin 2)).maxTropicalDotProductDim`. -/
theorem erratum_join_max_tropical_bot_two :
    ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 1))).maxTropicalDotProductDim = 1 ∧
      (⊥ : SimpleGraph (Fin 2)).maxTropicalDotProductDim = 0 ∧
      ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 1))).maxTropicalDotProductDim ≠
        (⊥ : SimpleGraph (Fin 2)).maxTropicalDotProductDim := by
  have hne : (⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 1)) ≠ ⊥ := fun hbot ↦
    (bot_adj _ _).mp (hbot ▸ join_adj_inl_inr (G := (⊥ : SimpleGraph (Fin 2)))
      (H := (⊤ : SimpleGraph (Fin 1))) 0 0)
  have h1 :
      ((⊥ : SimpleGraph (Fin 2)).join (⊤ : SimpleGraph (Fin 1))).maxTropicalDotProductDim = 1 :=
    max_tropical_dim_eq_one_iff.mpr ⟨isThresholdGraph_bot.join_top (Fin 1), hne⟩
  rw [h1, maxTropicalDotProductDim_bot]; exact ⟨rfl, rfl, by omega⟩

private lemma walk_top_sum_fin_one_inl {n : ℕ} {a b : Fin n ⊕ Fin 1}
    (p : ((⊤ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin 1))).Walk a b) :
    ∀ u : Fin n, a = .inl u → ∃ v : Fin n, b = .inl v := by
  induction p with
  | nil => intro u hu; exact ⟨u, hu⟩
  | @cons _ y _ hay _ ih =>
    intro u hu; subst hu
    rcases y with v | w
    · exact ih v rfl
    · exact absurd hay (not_adj_sum_inl_inr u w)

private lemma connectedComponent_card_top_sum_fin_one {n : ℕ} (hn : 1 ≤ n) :
    let G := (⊤ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin 1))
    let _ := Fintype.ofFinite G.ConnectedComponent
    Fintype.card G.ConnectedComponent = 2 := by
  intro G _
  let e : Fin 2 ≃ G.ConnectedComponent :=
    { toFun | 0 => G.connectedComponentMk (.inl ⟨0, hn⟩) | 1 => G.connectedComponentMk (.inr 0)
      invFun := ConnectedComponent.lift
        (fun | .inl _ => (0 : Fin 2) | .inr _ => (1 : Fin 2)) fun x y p _ ↦ by
        rcases x with x | x <;> rcases y with y | y
        · rfl
        · obtain ⟨_, hz⟩ := walk_top_sum_fin_one_inl p x rfl; exact absurd hz (by simp)
        · obtain ⟨_, hz⟩ := walk_top_sum_fin_one_inl p.reverse y rfl; exact absurd hz (by simp)
        · rfl
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun c ↦ by
        induction c using ConnectedComponent.ind with
        | _ x =>
          rcases x with x | x
          · by_cases h0 : x = ⟨0, hn⟩
            · subst h0; rfl
            · exact ConnectedComponent.eq.mpr
                (Adj.reachable (sum_adj_inl.mpr (by simp [Ne.symm h0])))
          · rw [Subsingleton.elim x 0]; rfl }
  exact (Fintype.card_congr e.symm).trans (Fintype.card_fin 2)

private lemma isCaterpillarForest_top_sum_top_of_le_two {n : ℕ} (hn : n ≤ 2) :
    ((⊤ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin 1))).IsCaterpillarForest := by
  let G := (⊤ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin 1))
  have huniq : ∀ v u₁ u₂ : Fin n ⊕ Fin 1, G.Adj v u₁ → G.Adj v u₂ → u₁ = u₂ := by
    intro v u₁ u₂ h1 h2
    rcases v with v | v
    · rcases u₁ with u₁ | u₁
      · rcases u₂ with u₂ | u₂
        · have hne1 := (sum_adj_inl.mp h1).ne; have hne2 := (sum_adj_inl.mp h2).ne
          exact congrArg Sum.inl (Fin.ext (by omega : u₁.val = u₂.val))
        · exact absurd h2 (not_adj_sum_inl_inr v u₂)
      · exact absurd h1 (not_adj_sum_inl_inr v u₁)
    · rcases u₁ with u₁ | u₁
      · exact absurd h1.symm (not_adj_sum_inl_inr u₁ v)
      · exact absurd (sum_adj_inr.mp h1).ne (by simp [Subsingleton.elim v u₁])
  rw [isCaterpillarForest_iff]
  refine ⟨?_, fun v u₁ u₂ _ h1 h2 _ _ _ _ ↦ Or.inl (huniq v u₁ u₂ h1 h2)⟩
  rintro (u | w) c hc
  · have hmem : ∀ x ∈ c.support.tail, ∃ v : Fin n, x = Sum.inl v := fun x hx ↦ by
      obtain ⟨p, _, _⟩ := Walk.mem_support_iff_exists_append.mp (List.mem_of_mem_tail hx)
      exact walk_top_sum_fin_one_inl p u rfl
    let g : Fin n ⊕ Fin 1 → Fin n | .inl v => v | .inr _ => ⟨0, Fin.pos u⟩
    have hinj : ∀ a ∈ c.support.tail, ∀ b ∈ c.support.tail, g a = g b → a = b := by
      intro a ha b hb hgab
      obtain ⟨va, rfl⟩ := hmem a ha; obtain ⟨vb, rfl⟩ := hmem b hb; exact congrArg Sum.inl hgab
    have hle := (List.Nodup.map_on hinj hc.support_nodup).length_le_card
    have hlen : 3 ≤ c.length := hc.three_le_length
    have htail : c.support.tail.length = c.length := by simp [Walk.length_support]
    simp only [List.length_map, Fintype.card_fin] at hle; omega
  · cases c with
    | nil => exact absurd rfl hc.ne_nil
    | @cons _ y _ hwy _ =>
      rcases y with u | w'
      · exact absurd hwy.symm (not_adj_sum_inl_inr u w)
      · exact absurd (sum_adj_inr.mp hwy).ne (by simp [Subsingleton.elim w w'])

/-- **Erratum (`L378`)**: Both `G₁ = (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 1))`
(`K₂ ⊕g K₁`) and `G₂ = (⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 1))` (`K₁ ⊕g K₁`) have
`2` (`> 1`) connected components and satisfy `IsCaterpillarForest`, yet
`minTropicalDotProductDim = 1 ≠ 2`. -/
theorem erratum_multiComponent_caterpillar_counterexample :
    (let G₁ := (⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 1))
     let _ := Fintype.ofFinite G₁.ConnectedComponent
     Fintype.card G₁.ConnectedComponent = 2 ∧ G₁.IsCaterpillarForest ∧
       G₁.minTropicalDotProductDim = 1 ∧ G₁.minTropicalDotProductDim ≠ 2) ∧
    (let G₂ := (⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 1))
     let _ := Fintype.ofFinite G₂.ConnectedComponent
     Fintype.card G₂.ConnectedComponent = 2 ∧ G₂.IsCaterpillarForest ∧
       G₂.minTropicalDotProductDim = 1 ∧ G₂.minTropicalDotProductDim ≠ 2) := by
  have hdim : ∀ {n : ℕ}, 1 ≤ n → n ≤ 2 →
      ((⊤ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin 1))).minTropicalDotProductDim = 1 := by
    intro n hn1 hn2; rw [min_tropical_dim_eq_one_iff]
    refine ⟨isThresholdGraph_of_card_le_three (by simp; omega) _, fun htop ↦ ?_⟩
    have hadj : ((⊤ : SimpleGraph (Fin n)) ⊕g (⊤ : SimpleGraph (Fin 1))).Adj
        (.inl ⟨0, hn1⟩) (.inr 0) := by rw [htop]; simp
    exact not_adj_sum_inl_inr (⟨0, hn1⟩ : Fin n) 0 hadj
  exact
    ⟨⟨connectedComponent_card_top_sum_fin_one (n := 2) (by omega),
      isCaterpillarForest_top_sum_top_of_le_two (n := 2) le_rfl,
      hdim (n := 2) (by omega) le_rfl, by rw [hdim (n := 2) (by omega) le_rfl]; decide⟩,
     ⟨connectedComponent_card_top_sum_fin_one (n := 1) le_rfl,
      isCaterpillarForest_top_sum_top_of_le_two (n := 1) (by omega),
      hdim (n := 1) le_rfl (by omega), by rw [hdim (n := 1) le_rfl (by omega)]; decide⟩⟩

/-- **Erratum (`L388`, Open Question 1 `L464`)**: `(pathGraph 6)ᶜ` has
`maxTropicalDotProductDim = 2 < 3 = minTropicalDotProductDim`, refuting `∀ G, ρ_T(G) ≤ ρ_{T̂}(G)`.
-/
theorem erratum_conjecture_min_le_max_counterexample :
    (pathGraph 6)ᶜ.maxTropicalDotProductDim = 2 ∧
      (pathGraph 6)ᶜ.minTropicalDotProductDim = 3 ∧
      (pathGraph 6)ᶜ.maxTropicalDotProductDim < (pathGraph 6)ᶜ.minTropicalDotProductDim ∧
      ¬ ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        G.minTropicalDotProductDim ≤ G.maxTropicalDotProductDim := by
  refine ⟨maxTropicalDotProductDim_compl_pathGraph_six,
    minTropicalDotProductDim_compl_pathGraph_six,
    maxTropicalDotProductDim_compl_pathGraph_six_lt_minTropicalDotProductDim, ?_⟩
  intro hconj; have hle := hconj (Fin 6) (pathGraph 6)ᶜ
  have hlt := maxTropicalDotProductDim_compl_pathGraph_six_lt_minTropicalDotProductDim; omega

end ErrataWitnesses

end Papers.arxiv_2402_14953
