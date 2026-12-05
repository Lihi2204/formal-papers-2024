module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Navara, Jan Ševic,
   "Maximum Likelihood Estimators of Quantum Probabilities", arXiv:2401.11253 (v1),
   https://arxiv.org/abs/2401.11253. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2401_11253.ChainElimination
public import Papers.arxiv_2401_11253.NonConstructible

import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Counterexamples for Source Discrepancies in `arXiv:2401.11253v1`

Formalizes concrete, verified counterexamples for the imprecise or incorrect claims in
Mirko Navara and Jan Ševic, *"Maximum Likelihood Estimators of Quantum Probabilities"*
(`arXiv:2401.11253v1`):

1. **Sec. 4 (lines 330–335) & Sec. 10 (line 985)**:
   - `statelessGridHypergraph` (`Fin 4 × Fin 3`): finite linear Greechie orthomodular poset
     diagram (`IsLinearGreechieOMP`) admitting no probability assignment (`¬ ∃ p, IsProb`), hence
     no MLE (`¬ ∃ p, IsMLE`).
   - `forcedZeroGridHypergraph` (`(Fin 3 × Fin 3) ⊕ Unit`): finite linear Greechie OMP admitting a
     probability state (`∃ p, IsProb`), yet forcing `p (.inr ()) = 0` on every probability state,
     so for `n ≡ 1 > 0` every probability assignment has `likelihood = 0`.
2. **Sec. 4 (line 338 & footnote 4)**: on `piHypergraph` (`Fin 7`) with counts
   `n = ![1, 1, 1, 0, 1, 1, 1]` (`n 3 = 0`), every state with `p 3 = 0` has `L(p) ≤ 1 / 1024`,
   whereas `p' = ![3/8, 3/8, 1/4, 1/2, 1/4, 3/8, 3/8]` achieves `L(p') = 81 / 65536 > 1 / 1024`.
3. **Sec. 10 (lines 830–831, 834, 837)**:
   - `not_exists_chain_of_all_ne_disjoint`: literal `B_i ∩ B_j = ∅` for all `i ≠ j` contradicts
     `B_i ∩ B_{i+1} = {y_i}` whenever `1 ≤ m`.
   - `chain5Blocks` on `Fin 12` (`m = 4`): explicit 5-block linear Greechie OML chain with
     positive counts `chain5Counts` (`a = ![2,1,2,1,2]`, `b = ![1,2,1,2]`) whose elimination
     polynomial is `-2 * P5Int` of degree `Nat.fib 5 = 5 > 4`; `P5Int` is primitive and irreducible
     over `ZMod 3`, `ℤ`, and `ℚ`, so no nonzero rational polynomial of degree `≤ 4` vanishes at
     the true MLE parameter `c₀ 0`, and `chainElimPoly` has three distinct roots in `(0, 1)`.
-/

public section

namespace Papers.arxiv_2401_11253

open scoped Finset Hypergraph Polynomial

section StatelessAndForcedZeroGreechieOMPs

/-- Row block `i` of `statelessGridHypergraph` (`{x : Fin 4 × Fin 3 | x.1 = i}`). -/
def gridRow (i : Fin 4) : Set (Fin 4 × Fin 3) := {x | x.1 = i}

/-- Column block `j` of `statelessGridHypergraph` (`{x : Fin 4 × Fin 3 | x.2 = j}`). -/
def gridCol (j : Fin 3) : Set (Fin 4 × Fin 3) := {x | x.2 = j}

/-- A finite `4 × 3` grid hypergraph (`Fin 4 × Fin 3`) with `4` row blocks of size `3` and
`3` column blocks of size `4`: a linear Greechie orthomodular poset diagram admitting no quantum
probability assignments (counterexample to Sec. 4, lines 330–335 and Sec. 10, line 985). -/
def statelessGridHypergraph : Hypergraph (Fin 4 × Fin 3) where
  vertexSet := Set.univ
  edgeSet := Set.range gridRow ∪ Set.range gridCol
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

@[simp, grind =] theorem statelessGridHypergraph_vertexSet :
    V(statelessGridHypergraph) = Set.univ := by rfl

@[simp, grind =] theorem statelessGridHypergraph_edgeSet :
    E(statelessGridHypergraph) = Set.range gridRow ∪ Set.range gridCol := by rfl

private lemma gridRow_disjoint {i₁ i₂ : Fin 4} (h : i₁ ≠ i₂) :
    Disjoint (gridRow i₁) (gridRow i₂) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ h (h1.symm.trans h2)

private lemma gridCol_disjoint {j₁ j₂ : Fin 3} (h : j₁ ≠ j₂) :
    Disjoint (gridCol j₁) (gridCol j₂) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ h (h1.symm.trans h2)

private lemma gridRow_eq_col_false (i : Fin 4) (j : Fin 3) : gridRow i ≠ gridCol j := fun h ↦ by
  let i' : Fin 4 := if i = 0 then 1 else 0
  have hi' : i' ≠ i := by
    by_cases hi : i = 0
    · subst hi; decide
    · simp [i', hi, Ne.symm]
  have hm : (i', j) ∈ gridRow i := h ▸ rfl
  exact hi' hm

private lemma cycle_len_three_bipartite_absurd {α : Type*} {H : Hypergraph α} {u : α}
    (w : H.Walk u u) (hcyc : w.IsCycle) (hlen : w.length = 3)
    (P : Set α → Prop)
    (hP : ∀ e₁ ∈ E(H), ∀ e₂ ∈ E(H), e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → (P e₁ ↔ ¬ P e₂)) : False := by
  rcases w with _ | ⟨e₁, he₁, hu₁, hv₁, _,
      _ | ⟨e₂, he₂, hv₂, hz₂, _, _ | ⟨e₃, he₃, hz₃, hu₃, _, _ | _⟩⟩⟩ <;> simp at hlen
  have hed := hcyc.2.2
  simp only [Hypergraph.Walk.edges_cons, Hypergraph.Walk.edges_nil, List.nodup_cons,
    List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, and_true] at hed
  obtain ⟨⟨h12, h13⟩, h23, -⟩ := hed
  have p12 := hP e₁ he₁ e₂ he₂ h12 ⟨_, hv₁, hv₂⟩
  have p23 := hP e₂ he₂ e₃ he₃ h23 ⟨_, hz₂, hz₃⟩
  have p13 := hP e₁ he₁ e₃ he₃ h13 ⟨_, hu₁, hu₃⟩
  tauto

/-- `statelessGridHypergraph` satisfies `IsLinearGreechieOMP` (`4 ≤ egirth`). -/
theorem isLinearGreechieOMP_statelessGridHypergraph :
    IsLinearGreechieOMP statelessGridHypergraph := by
  have hOut : IsOutcomeHypergraph statelessGridHypergraph := by
    rw [isOutcomeHypergraph_iff, statelessGridHypergraph_vertexSet,
      statelessGridHypergraph_edgeSet]
    refine ⟨Set.toFinite _, ⟨(0, 0), Set.mem_univ _⟩, ?_, ?_⟩
    · rintro B (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨(i, 0), rfl⟩
      · exact ⟨(0, j), rfl⟩
    · ext ⟨i, j⟩; simp only [Set.mem_sUnion, Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      exact ⟨gridRow i, Or.inl ⟨i, rfl⟩, rfl⟩
  have hlin : statelessGridHypergraph.IsLinear := by
    rw [Hypergraph.isLinear_def, statelessGridHypergraph_edgeSet]
    rintro B₁ (⟨i₁, rfl⟩ | ⟨j₁, rfl⟩) B₂ (⟨i₂, rfl⟩ | ⟨j₂, rfl⟩) hne u hu v hv
    · exact (Set.disjoint_left.mp (gridRow_disjoint (fun e ↦ hne (congrArg gridRow e)))
        hu.1 hu.2).elim
    · exact Prod.ext (hu.1.trans hv.1.symm) (hu.2.trans hv.2.symm)
    · exact Prod.ext (hu.2.trans hv.2.symm) (hu.1.trans hv.1.symm)
    · exact (Set.disjoint_left.mp (gridCol_disjoint (fun e ↦ hne (congrArg gridCol e)))
        hu.1 hu.2).elim
  have hg1 : HasBlockDiffTwo statelessGridHypergraph := by
    rw [hasBlockDiffTwo_iff, statelessGridHypergraph_edgeSet]
    have hp : ∀ {a b : Fin 4 × Fin 3} {S T : Set (Fin 4 × Fin 3)},
        a ≠ b → a ∈ S → a ∉ T → b ∈ S → b ∉ T → 2 ≤ (S \ T).ncard :=
      fun hab haS haT hbS hbT ↦ (Set.ncard_pair hab).symm.trans_le
        (Set.ncard_le_ncard (by rintro z (rfl | rfl) <;> exact ⟨‹_›, ‹_›⟩) (Set.toFinite _))
    rintro B₁ (⟨i₁, rfl⟩ | ⟨j₁, rfl⟩) B₂ (⟨i₂, rfl⟩ | ⟨j₂, rfl⟩) hne
    · have h01 : (i₁, (0 : Fin 3)) ≠ (i₁, 1) := by simp
      exact hp h01 rfl (fun h ↦ hne (congrArg gridRow (show i₁ = i₂ from h))) rfl
        (fun h ↦ hne (congrArg gridRow (show i₁ = i₂ from h)))
    · let k₁ : Fin 3 := if j₂ = 0 then 1 else 0
      let k₂ : Fin 3 := if j₂ = 2 then 1 else 2
      have h1 : k₁ ≠ j₂ := by fin_cases j₂ <;> decide
      have h2 : k₂ ≠ j₂ := by fin_cases j₂ <;> decide
      have h12 : (i₁, k₁) ≠ (i₁, k₂) := fun e ↦ by
        have hs := congrArg Prod.snd e
        revert hs; fin_cases j₂ <;> simp [k₁, k₂]
      exact hp h12 rfl h1 rfl h2
    · let k₁ : Fin 4 := if i₂ = 0 then 1 else 0
      let k₂ : Fin 4 := if i₂ = 2 then 1 else 2
      have h1 : k₁ ≠ i₂ := by fin_cases i₂ <;> decide
      have h2 : k₂ ≠ i₂ := by fin_cases i₂ <;> decide
      have h12 : (k₁, j₁) ≠ (k₂, j₁) := fun e ↦ by
        have hs := congrArg Prod.fst e
        revert hs; fin_cases i₂ <;> simp [k₁, k₂]
      exact hp h12 rfl h1 rfl h2
    · have h01 : ((0 : Fin 4), j₁) ≠ (1, j₁) := by simp
      exact hp h01 rfl (fun h ↦ hne (congrArg gridCol (show j₁ = j₂ from h))) rfl
        (fun h ↦ hne (congrArg gridCol (show j₁ = j₂ from h)))
  have hgirth : (4 : ℕ∞) ≤ statelessGridHypergraph.egirth := by
    change ((4 : ℕ) : ℕ∞) ≤ statelessGridHypergraph.egirth
    rw [Hypergraph.le_egirth]; intro u w hw
    have h3 : 3 ≤ w.length := Hypergraph.le_egirth.mp
      (Hypergraph.three_le_egirth_iff_isLinear.mpr hlin) u w hw
    by_contra hlt; have hlen : w.length = 3 := by omega
    refine cycle_len_three_bipartite_absurd w hw hlen (fun e ↦ ∃ i, e = gridRow i) ?_
    rintro e₁ he₁ e₂ he₂ hne ⟨x, hx1, hx2⟩
    rw [statelessGridHypergraph_edgeSet] at he₁ he₂
    rcases he₁ with ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩ <;> rcases he₂ with ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩
    · exact (Set.disjoint_left.mp (gridRow_disjoint (fun e ↦ hne (congrArg gridRow e)))
        hx1 hx2).elim
    · exact iff_of_true ⟨i₁, rfl⟩ fun ⟨i, hi⟩ ↦ gridRow_eq_col_false i j₂ hi.symm
    · exact iff_of_false (fun ⟨i, hi⟩ ↦ gridRow_eq_col_false i j₁ hi.symm)
        (not_not.mpr ⟨i₂, rfl⟩)
    · exact (Set.disjoint_left.mp (gridCol_disjoint (fun e ↦ hne (congrArg gridCol e)))
        hx1 hx2).elim
  exact isLinearGreechieOMP_iff.mpr ⟨hOut, hlin, hg1, hgirth⟩

/-- `statelessGridHypergraph` admits no quantum probability assignment (`4 ≠ 3` sum mismatch). -/
theorem not_exists_isProb_statelessGridHypergraph :
    ¬ ∃ p : Fin 4 × Fin 3 → ℝ, IsProb statelessGridHypergraph p := by
  rintro ⟨p, hp⟩
  have hsumR : ∀ i : Fin 4, ∑ j : Fin 3, p (i, j) = 1 := fun i ↦ by
    have hfin : (gridRow i).Finite := Set.toFinite _
    have h := hp.sum_toFinset_eq_one
      (statelessGridHypergraph_edgeSet ▸ Or.inl (Set.mem_range_self i)) hfin
    rw [← h]; refine (Finset.sum_bij (fun j _ ↦ (i, j))
      (fun j _ ↦ hfin.mem_toFinset.mpr rfl) (fun _ _ _ _ e ↦ congrArg Prod.snd e)
      (fun ⟨i', j⟩ hj ↦ ⟨j, Finset.mem_univ _, by cases (hfin.mem_toFinset.mp hj); rfl⟩)
      fun _ _ ↦ rfl)
  have hsumC : ∀ j : Fin 3, ∑ i : Fin 4, p (i, j) = 1 := fun j ↦ by
    have hfin : (gridCol j).Finite := Set.toFinite _
    have h := hp.sum_toFinset_eq_one
      (statelessGridHypergraph_edgeSet ▸ Or.inr (Set.mem_range_self j)) hfin
    rw [← h]; refine (Finset.sum_bij (fun i _ ↦ (i, j))
      (fun i _ ↦ hfin.mem_toFinset.mpr rfl) (fun _ _ _ _ e ↦ congrArg Prod.fst e)
      (fun ⟨i, j'⟩ hj ↦ ⟨i, Finset.mem_univ _, by cases (hfin.mem_toFinset.mp hj); rfl⟩)
      fun _ _ ↦ rfl)
  have h4 : ∑ i : Fin 4, ∑ j : Fin 3, p (i, j) = 4 := by
    simp_rw [hsumR]; norm_num
  have h3 : ∑ j : Fin 3, ∑ i : Fin 4, p (i, j) = 3 := by
    simp_rw [hsumC]; norm_num
  rw [Finset.sum_comm] at h4; linarith

/-- Consequently, `statelessGridHypergraph` has no MLE for any frequency function `n`
(counterexample to Sec. 4, lines 330–335 and Sec. 10, line 985). -/
theorem not_exists_isMLE_statelessGridHypergraph (n : Fin 4 × Fin 3 → ℕ) :
    ¬ ∃ p : Fin 4 × Fin 3 → ℝ, IsMLE statelessGridHypergraph n p :=
  fun ⟨p, hp⟩ ↦ not_exists_isProb_statelessGridHypergraph ⟨p, hp.isProb⟩

/-- Row block `i` of `forcedZeroGridHypergraph` (`{Sum.inl (i, j) | j : Fin 3}`). -/
def fgRow (i : Fin 3) : Set ((Fin 3 × Fin 3) ⊕ Unit) :=
  {x | ∃ j : Fin 3, x = Sum.inl (i, j)}

/-- Column block `j` of `forcedZeroGridHypergraph`, with the forced-zero outcome `Sum.inr ()`
adjoined to column `0`. -/
def fgCol (j : Fin 3) : Set ((Fin 3 × Fin 3) ⊕ Unit) :=
  if j = 0 then insert (Sum.inr ()) {x | ∃ i : Fin 3, x = Sum.inl (i, 0)}
  else {x | ∃ i : Fin 3, x = Sum.inl (i, j)}

/-- A `10`-vertex linear Greechie OMP diagram on `(Fin 3 × Fin 3) ⊕ Unit` admitting probability
states (`p (.inl _) = 1/3`, `p (.inr ()) = 0`), yet forcing `p (.inr ()) = 0` on every valid
probability assignment, so the maximum likelihood is `0` even when all `n x > 0`. -/
def forcedZeroGridHypergraph : Hypergraph ((Fin 3 × Fin 3) ⊕ Unit) where
  vertexSet := Set.univ
  edgeSet := Set.range fgRow ∪ Set.range fgCol
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

@[simp, grind =] theorem forcedZeroGridHypergraph_vertexSet :
    V(forcedZeroGridHypergraph) = Set.univ := by rfl

@[simp, grind =] theorem forcedZeroGridHypergraph_edgeSet :
    E(forcedZeroGridHypergraph) = Set.range fgRow ∪ Set.range fgCol := by rfl

private lemma fgRow_disjoint {i₁ i₂ : Fin 3} (h : i₁ ≠ i₂) : Disjoint (fgRow i₁) (fgRow i₂) :=
  Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
    cases h1.symm.trans h2; exact h rfl

private lemma fgCol_disjoint {j₁ j₂ : Fin 3} (h : j₁ ≠ j₂) : Disjoint (fgCol j₁) (fgCol j₂) :=
  Set.disjoint_left.mpr fun x h1 h2 ↦ by
    dsimp only [fgCol] at h1 h2
    split_ifs at h1 h2 with hj1 hj2
    · exact h (hj1.trans hj2.symm)
    · rcases h1 with rfl | ⟨_, he1⟩ <;> rcases h2 with ⟨_, he2⟩
      · cases he2
      · exact hj2 (Prod.ext_iff.mp (Sum.inl.inj (he1.symm.trans he2))).2.symm
    · rcases h1 with ⟨_, he1⟩; rcases h2 with rfl | ⟨_, he2⟩
      · cases he1
      · exact hj1 (Prod.ext_iff.mp (Sum.inl.inj (he1.symm.trans he2))).2
    · rcases h1 with ⟨_, he1⟩; rcases h2 with ⟨_, he2⟩
      exact h (Prod.ext_iff.mp (Sum.inl.inj (he1.symm.trans he2))).2

private lemma fgRow_ne_fgCol (i j : Fin 3) : fgRow i ≠ fgCol j := fun h ↦ by
  let i' : Fin 3 := if i = 0 then 1 else 0
  have hi' : i' ≠ i := by fin_cases i <;> decide
  have hm : Sum.inl (i', j) ∈ fgCol j := by
    dsimp [fgCol]; split_ifs with hj0
    · subst hj0; exact Or.inr ⟨i', rfl⟩
    · exact ⟨i', rfl⟩
  rw [← h] at hm; obtain ⟨_, he⟩ := hm
  exact hi' (Prod.ext_iff.mp (Sum.inl.inj he)).1

/-- `forcedZeroGridHypergraph` satisfies `IsLinearGreechieOMP`. -/
theorem isLinearGreechieOMP_forcedZeroGridHypergraph :
    IsLinearGreechieOMP forcedZeroGridHypergraph := by
  have hOut : IsOutcomeHypergraph forcedZeroGridHypergraph := by
    rw [isOutcomeHypergraph_iff, forcedZeroGridHypergraph_vertexSet,
      forcedZeroGridHypergraph_edgeSet]
    refine ⟨Set.toFinite _, ⟨Sum.inr (), Set.mem_univ _⟩, ?_, ?_⟩
    · rintro B (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl (i, 0), 0, rfl⟩
      · exact ⟨Sum.inl (0, j), by
          dsimp [fgCol]; split_ifs with h0
          · exact Or.inr ⟨0, h0 ▸ rfl⟩
          · exact ⟨0, rfl⟩⟩
    · ext x; simp only [Set.mem_sUnion, Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
      rcases x with ⟨i, j⟩ | ⟨⟩
      · exact ⟨fgRow i, Or.inl ⟨i, rfl⟩, j, rfl⟩
      · exact ⟨fgCol 0, Or.inr ⟨0, rfl⟩, by simp [fgCol]⟩
  have hlin : forcedZeroGridHypergraph.IsLinear := by
    rw [Hypergraph.isLinear_def, forcedZeroGridHypergraph_edgeSet]
    have hmem : ∀ {i j : Fin 3} {x}, x ∈ fgRow i → x ∈ fgCol j → x = Sum.inl (i, j) := by
      intro i j x hr hc; obtain ⟨j', rfl⟩ := hr; dsimp [fgCol] at hc
      split_ifs at hc with h0
      · subst h0; rcases hc with h | ⟨i', he⟩; · cases h
        · cases he; rfl
      · obtain ⟨i', he⟩ := hc; cases he; rfl
    rintro B₁ (⟨i₁, rfl⟩ | ⟨j₁, rfl⟩) B₂ (⟨i₂, rfl⟩ | ⟨j₂, rfl⟩) hne u hu v hv
    · exact (Set.disjoint_left.mp (fgRow_disjoint (fun e ↦ hne (congrArg fgRow e)))
        hu.1 hu.2).elim
    · exact (hmem hu.1 hu.2).trans (hmem hv.1 hv.2).symm
    · exact (hmem hu.2 hu.1).trans (hmem hv.2 hv.1).symm
    · exact (Set.disjoint_left.mp (fgCol_disjoint (fun e ↦ hne (congrArg fgCol e)))
        hu.1 hu.2).elim
  have hg1 : HasBlockDiffTwo forcedZeroGridHypergraph := by
    rw [hasBlockDiffTwo_iff, forcedZeroGridHypergraph_edgeSet]
    have hp : ∀ {a b : (Fin 3 × Fin 3) ⊕ Unit} {S T : Set _},
        a ≠ b → a ∈ S → a ∉ T → b ∈ S → b ∉ T → 2 ≤ (S \ T).ncard :=
      fun hab haS haT hbS hbT ↦ (Set.ncard_pair hab).symm.trans_le
        (Set.ncard_le_ncard (by rintro z (rfl | rfl) <;> exact ⟨‹_›, ‹_›⟩) (Set.toFinite _))
    have hc_mem : ∀ (i j : Fin 3), Sum.inl (i, j) ∈ fgCol j := fun i j ↦ by
      dsimp [fgCol]; split_ifs with h0; · exact Or.inr ⟨i, h0 ▸ rfl⟩
      · exact ⟨i, rfl⟩
    have hc_nmem_r : ∀ {i₁ i₂ j : Fin 3}, i₁ ≠ i₂ → Sum.inl (i₁, j) ∉ fgRow i₂ :=
      fun h ⟨_, he⟩ ↦ by cases he; exact h rfl
    have hr_nmem_c : ∀ {i j₁ j₂ : Fin 3}, j₁ ≠ j₂ → Sum.inl (i, j₁) ∉ fgCol j₂ := by
      intro i j₁ j₂ h hc; dsimp [fgCol] at hc
      split_ifs at hc with h0
      · rcases hc with h1 | ⟨_, he⟩; · cases h1
        · cases he; exact h h0.symm
      · obtain ⟨_, he⟩ := hc; cases he; exact h rfl
    rintro B₁ (⟨i₁, rfl⟩ | ⟨j₁, rfl⟩) B₂ (⟨i₂, rfl⟩ | ⟨j₂, rfl⟩) hne
    · have hi : i₁ ≠ i₂ := fun e ↦ hne (congrArg fgRow e)
      exact hp (by simp) ⟨0, rfl⟩ (hc_nmem_r hi) ⟨1, rfl⟩ (hc_nmem_r hi)
    · let k₁ : Fin 3 := if j₂ = 0 then 1 else 0
      let k₂ : Fin 3 := if j₂ = 2 then 1 else 2
      have h1 : k₁ ≠ j₂ := by fin_cases j₂ <;> decide
      have h2 : k₂ ≠ j₂ := by fin_cases j₂ <;> decide
      have h12 : (Sum.inl (i₁, k₁) : (Fin 3 × Fin 3) ⊕ Unit) ≠ Sum.inl (i₁, k₂) := fun e ↦ by
        have hs := congrArg Prod.snd (Sum.inl.inj e)
        revert hs; fin_cases j₂ <;> simp [k₁, k₂]
      exact hp h12 ⟨k₁, rfl⟩ (hr_nmem_c h1) ⟨k₂, rfl⟩ (hr_nmem_c h2)
    · let k₁ : Fin 3 := if i₂ = 0 then 1 else 0
      let k₂ : Fin 3 := if i₂ = 2 then 1 else 2
      have h1 : k₁ ≠ i₂ := by fin_cases i₂ <;> decide
      have h2 : k₂ ≠ i₂ := by fin_cases i₂ <;> decide
      have h12 : (Sum.inl (k₁, j₁) : (Fin 3 × Fin 3) ⊕ Unit) ≠ Sum.inl (k₂, j₁) := fun e ↦ by
        have hs := congrArg Prod.fst (Sum.inl.inj e)
        revert hs; fin_cases i₂ <;> simp [k₁, k₂]
      exact hp h12 (hc_mem k₁ j₁) (hc_nmem_r h1) (hc_mem k₂ j₁) (hc_nmem_r h2)
    · have hj : j₁ ≠ j₂ := fun e ↦ hne (congrArg fgCol e)
      exact hp (by simp) (hc_mem 0 j₁) (hr_nmem_c hj) (hc_mem 1 j₁) (hr_nmem_c hj)
  have hgirth : (4 : ℕ∞) ≤ forcedZeroGridHypergraph.egirth := by
    change ((4 : ℕ) : ℕ∞) ≤ forcedZeroGridHypergraph.egirth
    rw [Hypergraph.le_egirth]; intro u w hw
    have h3 : 3 ≤ w.length := Hypergraph.le_egirth.mp
      (Hypergraph.three_le_egirth_iff_isLinear.mpr hlin) u w hw
    by_contra hlt; have hlen : w.length = 3 := by omega
    refine cycle_len_three_bipartite_absurd w hw hlen (fun e ↦ ∃ i, e = fgRow i) ?_
    rintro e₁ he₁ e₂ he₂ hne ⟨x, hx1, hx2⟩
    rw [forcedZeroGridHypergraph_edgeSet] at he₁ he₂
    rcases he₁ with ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩ <;> rcases he₂ with ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩
    · exact (Set.disjoint_left.mp (fgRow_disjoint (fun e ↦ hne (congrArg fgRow e)))
        hx1 hx2).elim
    · exact iff_of_true ⟨i₁, rfl⟩ fun ⟨i, hi⟩ ↦ fgRow_ne_fgCol i j₂ hi.symm
    · exact iff_of_false (fun ⟨i, hi⟩ ↦ fgRow_ne_fgCol i j₁ hi.symm) (not_not.mpr ⟨i₂, rfl⟩)
    · exact (Set.disjoint_left.mp (fgCol_disjoint (fun e ↦ hne (congrArg fgCol e)))
        hx1 hx2).elim
  exact isLinearGreechieOMP_iff.mpr ⟨hOut, hlin, hg1, hgirth⟩

private lemma fgRow_sum {p : (Fin 3 × Fin 3) ⊕ Unit → ℝ}
    (hp : IsProb forcedZeroGridHypergraph p) (i : Fin 3) :
    ∑ j : Fin 3, p (Sum.inl (i, j)) = 1 := by
  have hfin : (fgRow i).Finite := Set.toFinite _
  have h := hp.sum_toFinset_eq_one
    (forcedZeroGridHypergraph_edgeSet ▸ Or.inl (Set.mem_range_self i)) hfin
  rw [← h]
  exact Finset.sum_bij (fun j _ ↦ Sum.inl (i, j))
    (fun j _ ↦ hfin.mem_toFinset.mpr ⟨j, rfl⟩)
    (fun _ _ _ _ e ↦ congrArg Prod.snd (Sum.inl.inj e))
    (fun x hx ↦ by obtain ⟨j, rfl⟩ := hfin.mem_toFinset.mp hx; exact ⟨j, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ rfl

private lemma fgCol_sum {p : (Fin 3 × Fin 3) ⊕ Unit → ℝ}
    (hp : IsProb forcedZeroGridHypergraph p) (j : Fin 3) :
    (if j = 0 then p (Sum.inr ()) else 0) + ∑ i : Fin 3, p (Sum.inl (i, j)) = 1 := by
  have hfin : (fgCol j).Finite := Set.toFinite _
  have h := hp.sum_toFinset_eq_one
    (forcedZeroGridHypergraph_edgeSet ▸ Or.inr (Set.mem_range_self j)) hfin
  by_cases hj : j = 0
  · subst hj
    have heq : hfin.toFinset = insert (Sum.inr ())
        (Finset.univ.image fun i : Fin 3 ↦ Sum.inl (i, (0 : Fin 3))) := by
      ext x; simp [fgCol, eq_comm]
    rw [heq, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ e ↦ congrArg Prod.fst (Sum.inl.inj e))] at h
    simpa using h
  · have heq : hfin.toFinset = Finset.univ.image fun i : Fin 3 ↦ Sum.inl (i, j) := by
      ext x; simp [fgCol, hj, eq_comm]
    rw [heq, Finset.sum_image (fun _ _ _ _ e ↦ congrArg Prod.fst (Sum.inl.inj e))] at h
    simpa [hj] using h

/-- `forcedZeroGridHypergraph` admits a probability assignment, yet every valid probability
assignment forces `p (Sum.inr ()) = 0`. -/
theorem exists_isProb_and_eq_zero_forcedZeroGridHypergraph :
    (∃ p : (Fin 3 × Fin 3) ⊕ Unit → ℝ, IsProb forcedZeroGridHypergraph p) ∧
      ∀ p : (Fin 3 × Fin 3) ⊕ Unit → ℝ, IsProb forcedZeroGridHypergraph p → p (Sum.inr ()) = 0 := by
  refine ⟨⟨fun x ↦ match x with | Sum.inl _ => (1 : ℝ) / 3 | Sum.inr () => 0, ?_⟩,
    fun p hp ↦ ?_⟩
  · rw [isProb_iff_sum_toFinset (Set.toFinite _)]
    refine ⟨fun x _ ↦ by rcases x with _ | _ <;> norm_num, ?_⟩
    rintro B (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · have hfin : (fgRow i).Finite := Set.toFinite _
      rw [show hfin.toFinset = Finset.univ.image (fun j : Fin 3 ↦ Sum.inl (i, j)) by
          ext x; simp [fgRow, eq_comm],
        Finset.sum_image (fun _ _ _ _ e ↦ congrArg Prod.snd (Sum.inl.inj e))]
      norm_num
    · have hfin : (fgCol j).Finite := Set.toFinite _
      by_cases hj : j = 0
      · subst hj
        rw [show hfin.toFinset = insert (Sum.inr ())
              (Finset.univ.image (fun i : Fin 3 ↦ Sum.inl (i, (0 : Fin 3)))) by
            ext x; simp [fgCol, eq_comm],
          Finset.sum_insert (by simp),
          Finset.sum_image (fun _ _ _ _ e ↦ congrArg Prod.fst (Sum.inl.inj e))]
        norm_num
      · rw [show hfin.toFinset = Finset.univ.image (fun i : Fin 3 ↦ Sum.inl (i, j)) by
            ext x; simp [fgCol, hj, eq_comm],
          Finset.sum_image (fun _ _ _ _ e ↦ congrArg Prod.fst (Sum.inl.inj e))]
        norm_num
  · have hR : ∑ i : Fin 3, ∑ j : Fin 3, p (Sum.inl (i, j)) = 3 := by
      simp_rw [fgRow_sum hp]; norm_num
    have hC : ∑ j : Fin 3, ((if j = 0 then p (Sum.inr ()) else 0) +
        ∑ i : Fin 3, p (Sum.inl (i, j))) = 3 := by
      simp_rw [fgCol_sum hp]; norm_num
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hC
    simp only [Finset.mem_univ, ↓reduceIte] at hC
    rw [Finset.sum_comm] at hC; linarith

/-- Even on a finite linear Greechie OMP admitting probability states and with strictly positive
frequencies (`n x = 1`), every probability assignment (hence every MLE) has `likelihood = 0`
(counterexample to Sec. 4, line 330 without a state strictly positive on observed outcomes). -/
theorem likelihood_eq_zero_forcedZeroGridHypergraph (n : (Fin 3 × Fin 3) ⊕ Unit → ℕ)
    (hn : 0 < n (Sum.inr ())) (p : (Fin 3 × Fin 3) ⊕ Unit → ℝ)
    (hp : IsProb forcedZeroGridHypergraph p) :
    likelihood forcedZeroGridHypergraph n p = 0 := by
  have hVfin : V(forcedZeroGridHypergraph).Finite := Set.toFinite _
  rw [likelihood_eq_prod_toFinset hVfin]
  exact Finset.prod_eq_zero (hVfin.mem_toFinset.mpr (Set.mem_univ _))
    (by rw [exists_isProb_and_eq_zero_forcedZeroGridHypergraph.2 p hp, zero_pow hn.ne'])

end StatelessAndForcedZeroGreechieOMPs

section ZeroFrequencyBoundaryCounterexample

/-- Zero-frequency counterexample on `piHypergraph` (`Fin 7`, Sec. 4, line 338 & footnote 4):
for `n = ![1, 1, 1, 0, 1, 1, 1]` (so `n 3 = 0`), every probability assignment with `p 3 = 0` has
`likelihood ≤ 1 / 1024`, whereas `![3/8, 3/8, 1/4, 1/2, 1/4, 3/8, 3/8]` achieves `81 / 65536`. -/
theorem piHypergraph_zero_count_boundary_counterexample :
    let n : Fin 7 → ℕ := ![1, 1, 1, 0, 1, 1, 1]
    let pBetter : Fin 7 → ℝ := ![3 / 8, 3 / 8, 1 / 4, 1 / 2, 1 / 4, 3 / 8, 3 / 8]
    IsLinearGreechieOML piHypergraph ∧ n 3 = 0 ∧ IsProb piHypergraph pBetter ∧
      likelihood piHypergraph n pBetter = 81 / 65536 ∧
      (∀ p : Fin 7 → ℝ, IsProb piHypergraph p → p 3 = 0 →
        likelihood piHypergraph n p ≤ 1 / 1024 ∧
          likelihood piHypergraph n p < likelihood piHypergraph n pBetter) ∧
      ¬ ∃ p : Fin 7 → ℝ, IsProb piHypergraph p ∧ p 3 = 0 ∧ IsMLE piHypergraph n p := by
  have hVfin : V(piHypergraph).Finite := Set.toFinite _
  have hL : ∀ q : Fin 7 → ℝ,
      likelihood piHypergraph (![1, 1, 1, 0, 1, 1, 1]) q =
        q 0 * q 1 * q 2 * q 4 * q 5 * q 6 := fun q ↦ by
    rw [likelihood_eq_prod_toFinset hVfin,
      show hVfin.toFinset = Finset.univ by ext x; simp, Fin.prod_univ_seven]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  let pBetter : Fin 7 → ℝ := ![3 / 8, 3 / 8, 1 / 4, 1 / 2, 1 / 4, 3 / 8, 3 / 8]
  have hpB_prob : IsProb piHypergraph pBetter := by
    rw [isProb_iff_sum_toFinset hVfin]
    refine ⟨fun x _ ↦ by fin_cases x <;> norm_num [pBetter], ?_⟩
    rintro B hB; rw [piHypergraph_edgeSet] at hB
    rcases hB with rfl | rfl | rfl <;>
      [have hF := Set.toFinite ({0, 1, 2} : Set (Fin 7));
       have hF := Set.toFinite ({2, 3, 4} : Set (Fin 7));
       have hF := Set.toFinite ({4, 5, 6} : Set (Fin 7))]
    · rw [show hF.toFinset = {0, 1, 2} by ext x; fin_cases x <;> simp,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; norm_num [pBetter]
    · rw [show hF.toFinset = {2, 3, 4} by ext x; fin_cases x <;> simp,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; norm_num [pBetter]
    · rw [show hF.toFinset = {4, 5, 6} by ext x; fin_cases x <;> simp,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; norm_num [pBetter]
  have hpB_L : likelihood piHypergraph (![1, 1, 1, 0, 1, 1, 1]) pBetter = 81 / 65536 := by
    rw [hL]; norm_num [pBetter]
  have hbd : ∀ p : Fin 7 → ℝ, IsProb piHypergraph p → p 3 = 0 →
      likelihood piHypergraph (![1, 1, 1, 0, 1, 1, 1]) p ≤ 1 / 1024 := fun p hp hp3 ↦ by
    have hnn : ∀ i : Fin 7, 0 ≤ p i := fun i ↦ hp.nonneg (by simp)
    have hsum : ∀ {S : Set (Fin 7)} (hS : S ∈ E(piHypergraph)) (a b c : Fin 7)
        (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hEq : S = {a, b, c}),
        p a + p b + p c = 1 := fun {S} hS a b c hab hac hbc hEq ↦ by
      have hF := Set.toFinite S
      have h1 := hp.sum_toFinset_eq_one hS hF
      rw [show hF.toFinset = {a, b, c} by ext x; simp [hEq], Finset.sum_insert (by simp [hab, hac]),
        Finset.sum_pair hbc] at h1
      linarith
    have hA : p 0 + p 1 + p 2 = 1 :=
      hsum (by simp) 0 1 2 (by decide) (by decide) (by decide) rfl
    have hB : p 2 + p 3 + p 4 = 1 :=
      hsum (by simp) 2 3 4 (by decide) (by decide) (by decide) rfl
    have hC : p 4 + p 5 + p 6 = 1 :=
      hsum (by simp) 4 5 6 (by decide) (by decide) (by decide) rfl
    have h24 : p 2 + p 4 = 1 := by linarith
    have h01 : p 0 + p 1 = p 4 := by linarith
    have h56 : p 5 + p 6 = p 2 := by linarith
    have hp01 : p 0 * p 1 ≤ p 4 ^ 2 / 4 := by rw [← h01]; nlinarith [sq_nonneg (p 0 - p 1)]
    have hp56 : p 5 * p 6 ≤ p 2 ^ 2 / 4 := by rw [← h56]; nlinarith [sq_nonneg (p 5 - p 6)]
    have hp24 : p 2 * p 4 ≤ 1 / 4 := by nlinarith [sq_nonneg (p 2 - p 4)]
    have h_prod_nn : 0 ≤ p 2 * p 4 := mul_nonneg (hnn 2) (hnn 4)
    have h_p24_cube : (p 2 * p 4) ^ 3 ≤ (1 / 4 : ℝ) ^ 3 :=
      pow_le_pow_left₀ h_prod_nn hp24 3
    have h12 : p 0 * p 1 * (p 5 * p 6) ≤ (p 4 ^ 2 / 4) * (p 2 ^ 2 / 4) :=
      mul_le_mul hp01 hp56 (mul_nonneg (hnn 5) (hnn 6)) (by positivity)
    rw [hL]
    calc p 0 * p 1 * p 2 * p 4 * p 5 * p 6
        = (p 0 * p 1 * (p 5 * p 6)) * (p 2 * p 4) := by ring
      _ ≤ ((p 4 ^ 2 / 4) * (p 2 ^ 2 / 4)) * (p 2 * p 4) :=
          mul_le_mul_of_nonneg_right h12 h_prod_nn
      _ = (p 2 * p 4) ^ 3 / 16 := by ring
      _ ≤ (1 / 4 : ℝ) ^ 3 / 16 := div_le_div_of_nonneg_right h_p24_cube (by norm_num)
      _ = 1 / 1024 := by norm_num
  refine ⟨isLinearGreechieOML_piHypergraph, rfl, hpB_prob, hpB_L, fun p hp hp3 ↦ ?_, ?_⟩
  · have h1 := hbd p hp hp3
    exact ⟨h1, by linarith⟩
  · rintro ⟨p, hp, hp3, hmle⟩
    have h1 := hbd p hp hp3
    have h2 := hmle.le hpB_prob
    linarith

end ZeroFrequencyBoundaryCounterexample

section ChainErrataAndIrreducibleDegreeFive

/-- Counterexample to the literal disjointness condition `B_i ∩ B_j = ∅` for all `i ≠ j` in
Sec. 10 (lines 830–831): whenever `1 ≤ m`, `A 0 ∩ A 1 = {y 0}` forbids `Disjoint (A 0) (A 1)`. -/
theorem not_exists_chain_of_all_ne_disjoint {α : Type*} {m : ℕ} (hm : 1 ≤ m)
    (A : Fin (m + 1) → Set α) (y : Fin m → α) (hi : ∀ i : Fin m, A i.castSucc ∩ A i.succ = {y i}) :
    ¬ ∀ i j : Fin (m + 1), i ≠ j → Disjoint (A i) (A j) := by
  intro hall
  let i₀ : Fin m := ⟨0, hm⟩
  have hne : i₀.castSucc ≠ i₀.succ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  have hmem : y i₀ ∈ A i₀.castSucc ∩ A i₀.succ := (hi i₀).symm ▸ Set.mem_singleton (y i₀)
  exact Set.disjoint_left.mp (hall i₀.castSucc i₀.succ hne) hmem.1 hmem.2

/-- Five-block acyclic chain on `Fin 12` (`m = 4`, 4 splitting parameters) for the Sec. 10
Fibonacci degree and multi-root elimination counterexample. -/
def chain5Blocks : Fin 5 → Set (Fin 12) :=
  ![{0, 1, 2}, {2, 3, 4}, {4, 5, 6, 7}, {7, 8, 9}, {9, 10, 11}]

/-- Shared junction vertices `y5 = ![2, 4, 7, 9]` of `chain5Blocks`. -/
def chain5Y : Fin 4 → Fin 12 := ![2, 4, 7, 9]

/-- Positive sample frequencies on `Fin 12` yielding `a = ![2, 1, 2, 1, 2]` and
`b = ![1, 2, 1, 2]`. -/
def chain5Counts : Fin 12 → ℕ := ![1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 1]

/-- Verification of `IsChainBlocks chain5Blocks chain5Y`. -/
theorem isChainBlocks_chain5Blocks : IsChainBlocks chain5Blocks chain5Y := by
  rw [isChainBlocks_iff]
  refine ⟨fun _ ↦ Set.toFinite _, fun i ↦ ?_, fun i j h ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> ext x <;> fin_cases x <;> simp [chain5Blocks, chain5Y]
  · fin_cases i <;> fin_cases j <;> simp_all [chain5Y]
  · fin_cases i <;> fin_cases j <;> simp_all [chain5Blocks, Set.disjoint_left]
  · fin_cases i
    · exact ⟨0, mem_chainInterior_iff.mpr ⟨by simp [chain5Blocks],
        fun j _ ↦ by fin_cases j <;> simp_all [chain5Blocks]⟩⟩
    · exact ⟨3, mem_chainInterior_iff.mpr ⟨by simp [chain5Blocks],
        fun j _ ↦ by fin_cases j <;> simp_all [chain5Blocks]⟩⟩
    · exact ⟨5, mem_chainInterior_iff.mpr ⟨by simp [chain5Blocks],
        fun j _ ↦ by fin_cases j <;> simp_all [chain5Blocks]⟩⟩
    · exact ⟨8, mem_chainInterior_iff.mpr ⟨by simp [chain5Blocks],
        fun j _ ↦ by fin_cases j <;> simp_all [chain5Blocks]⟩⟩
    · exact ⟨10, mem_chainInterior_iff.mpr ⟨by simp [chain5Blocks],
        fun j _ ↦ by fin_cases j <;> simp_all [chain5Blocks]⟩⟩

/-- `chainHypergraph chain5Blocks` satisfies `IsLinearGreechieOML`. -/
theorem isLinearGreechieOML_chain5Hypergraph :
    IsLinearGreechieOML (chainHypergraph chain5Blocks) := by
  refine isLinearGreechieOML_chainHypergraph isChainBlocks_chain5Blocks ?_ ?_
  · exact (Set.ncard_pair (show (0 : Fin 12) ≠ 1 by decide)).symm.trans_le (Set.ncard_le_ncard (by
      rintro x (rfl | rfl) <;> rw [mem_chainInterior_iff] <;> exact ⟨by simp [chain5Blocks],
        fun j _ ↦ by fin_cases j <;> simp_all [chain5Blocks]⟩) (Set.toFinite _))
  · exact (Set.ncard_pair (show (10 : Fin 12) ≠ 11 by decide)).symm.trans_le (Set.ncard_le_ncard (by
      rintro x (rfl | rfl) <;> rw [mem_chainInterior_iff] <;> exact ⟨by simp [chain5Blocks],
        fun j _ ↦ by fin_cases j <;> simp_all [chain5Blocks]⟩) (Set.toFinite _))

private lemma chain5Counts_pos : ∀ x ∈ V(chainHypergraph chain5Blocks), 0 < chain5Counts x :=
  fun x _ ↦ by fin_cases x <;> decide

private lemma chain5_a_eq :
    (fun i : Fin 5 ↦ (subsetCount (chainInterior chain5Blocks i) chain5Counts : ℝ)) =
      ![2, 1, 2, 1, 2] := by
  funext i
  have hfin_int : ∀ (k : Fin 5) (S : Finset (Fin 12)),
      (∀ x ∈ S, x ∈ chain5Blocks k ∧ ∀ j : Fin 5, j ≠ k → x ∉ chain5Blocks j) →
      (∀ x : Fin 12, x ∈ chain5Blocks k → (∀ j : Fin 5, j ≠ k → x ∉ chain5Blocks j) →
        x ∈ S) →
      (Set.toFinite (chainInterior chain5Blocks k)).toFinset = S := by
    intro k S h1 h2; ext x; rw [Set.Finite.mem_toFinset, mem_chainInterior_iff]
    exact ⟨fun ⟨ha, hb⟩ ↦ h2 x ha hb, fun hx ↦ h1 x hx⟩
  fin_cases i <;> rw [subsetCount_cast_eq_sum_toFinset (Set.toFinite _)]
  · rw [hfin_int 0 {0, 1}
      (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> refine ⟨by simp [chain5Blocks], fun j hj ↦ ?_⟩ <;>
          fin_cases j <;> simp [chain5Blocks] at hj ⊢)
      (fun x hx1 hx2 ↦ by
        simp only [chain5Blocks, Matrix.cons_val_zero, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx1
        rcases hx1 with rfl | rfl | rfl
        · simp
        · simp
        · exact absurd (by simp [chain5Blocks] : (2 : Fin 12) ∈ chain5Blocks 1)
            (hx2 1 (by decide)))]
    norm_num [chain5Counts]
  · rw [hfin_int 1 {3}
      (fun x hx ↦ by
        simp only [Finset.mem_singleton] at hx; subst hx
        refine ⟨by simp [chain5Blocks], fun j hj ↦ ?_⟩
        fin_cases j <;> simp [chain5Blocks] at hj ⊢)
      (fun x hx1 hx2 ↦ by
        simp only [chain5Blocks, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx1
        rcases hx1 with rfl | rfl | rfl
        · exact absurd (by simp [chain5Blocks] : (2 : Fin 12) ∈ chain5Blocks 0) (hx2 0 (by decide))
        · simp
        · exact absurd (by simp [chain5Blocks] : (4 : Fin 12) ∈ chain5Blocks 2)
            (hx2 2 (by decide)))]
    norm_num [chain5Counts]
  · rw [hfin_int 2 {5, 6}
      (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> refine ⟨by simp [chain5Blocks], fun j hj ↦ ?_⟩ <;>
          fin_cases j <;> simp [chain5Blocks] at hj ⊢)
      (fun x hx1 hx2 ↦ by
        simp only [chain5Blocks, Matrix.cons_val_two] at hx1
        rcases hx1 with rfl | rfl | rfl | rfl
        · exact absurd (by simp [chain5Blocks] : (4 : Fin 12) ∈ chain5Blocks 1) (hx2 1 (by decide))
        · simp
        · simp
        · exact absurd (by simp [chain5Blocks] : (7 : Fin 12) ∈ chain5Blocks 3)
            (hx2 3 (by decide)))]
    norm_num [chain5Counts]
  · rw [hfin_int 3 {8}
      (fun x hx ↦ by
        simp only [Finset.mem_singleton] at hx; subst hx
        refine ⟨by simp [chain5Blocks], fun j hj ↦ ?_⟩
        fin_cases j <;> simp [chain5Blocks] at hj ⊢)
      (fun x hx1 hx2 ↦ by
        simp only [chain5Blocks, Matrix.cons_val_three] at hx1
        rcases hx1 with rfl | rfl | rfl
        · exact absurd (by simp [chain5Blocks] : (7 : Fin 12) ∈ chain5Blocks 2) (hx2 2 (by decide))
        · simp
        · exact absurd (by simp [chain5Blocks] : (9 : Fin 12) ∈ chain5Blocks 4)
            (hx2 4 (by decide)))]
    norm_num [chain5Counts]
  · rw [hfin_int 4 {10, 11}
      (fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> refine ⟨by simp [chain5Blocks], fun j hj ↦ ?_⟩ <;>
          fin_cases j <;> simp [chain5Blocks] at hj ⊢)
      (fun x hx1 hx2 ↦ by
        simp only [chain5Blocks, Matrix.cons_val_four] at hx1
        rcases hx1 with rfl | rfl | rfl
        · exact absurd (by simp [chain5Blocks] : (9 : Fin 12) ∈ chain5Blocks 3) (hx2 3 (by decide))
        · simp
        · simp)]
    norm_num [chain5Counts]

private lemma chain5_b_eq :
    (fun j : Fin 4 ↦ (chain5Counts (chain5Y j) : ℝ)) = ![1, 2, 1, 2] := by
  funext j; fin_cases j <;> norm_num [chain5Y, chain5Counts]

/-- Primitive degree-5 integer factor of the elimination polynomial for `chain5Blocks`:
`250 * X ^ 5 + 1245 * X ^ 4 + 74 * X ^ 3 - 2876 * X ^ 2 + 2012 * X - 385`. -/
noncomputable def chain5ElimIntPoly : ℤ[X] :=
  Polynomial.C 250 * Polynomial.X ^ 5 + Polynomial.C 1245 * Polynomial.X ^ 4 +
    Polynomial.C 74 * Polynomial.X ^ 3 - Polynomial.C 2876 * Polynomial.X ^ 2 +
    Polynomial.C 2012 * Polynomial.X - Polynomial.C 385

private lemma chain5ElimPoly_eq :
    chainElimPoly (![2, 1, 2, 1, 2] : Fin 5 → ℝ) (![1, 2, 1, 2] : Fin 4 → ℝ) =
      Polynomial.C (-2) * chain5ElimIntPoly.map (Int.castRingHom ℝ) := by
  let a5 : ℕ → ℝ := fun k ↦ if hk : k < 5 then (![2, 1, 2, 1, 2] : Fin 5 → ℝ) ⟨k, hk⟩ else 1
  let b5 : ℕ → ℝ := fun k ↦ if hk : k < 4 then (![1, 2, 1, 2] : Fin 4 → ℝ) ⟨k, hk⟩ else 1
  have ha0 : a5 0 = 2 := by simp [a5]
  have ha1 : a5 1 = 1 := by simp [a5]
  have ha2 : a5 2 = 2 := by simp [a5]
  have ha3 : a5 3 = 1 := by simp [a5]
  have ha4 : a5 4 = 2 := by simp [a5]
  have hb0 : b5 0 = 1 := by simp [b5]
  have hb1 : b5 1 = 2 := by simp [b5]
  have hb2 : b5 2 = 1 := by simp [b5]
  have hb3 : b5 3 = 2 := by simp [b5]
  have hb4 : b5 4 = 1 := by simp [b5]
  have hc0 : chainPolyRec a5 b5 0 = (Polynomial.X, 1 - Polynomial.X, 1, 0, 1) :=
    chainPolyRec_zero a5 b5
  have hc1 : chainPolyRec a5 b5 1 =
      (3 - 5 * Polynomial.X, 3 * Polynomial.X - 1, 2 - 2 * Polynomial.X, Polynomial.X, 1) := by
    rw [chainPolyRec_succ, hc0]; simp only [↓reduceIte, ha0, ha1, hb1, map_ofNat, map_one]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> ring
  have hc2 : chainPolyRec a5 b5 2 =
      (5 * Polynomial.X ^ 2 + 11 * Polynomial.X - 6,
        -(5 * Polynomial.X ^ 2) - 8 * Polynomial.X + 5, 3 * Polynomial.X - 1,
        3 - 5 * Polynomial.X, 2 - 2 * Polynomial.X) := by
    rw [chainPolyRec_succ, hc1]
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.add_one_sub_one, ha1, ha2, hb0, hb2, map_one,
      map_ofNat]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> ring
  have hc3 : chainPolyRec a5 b5 3 =
      (100 * Polynomial.X ^ 3 + 122 * Polynomial.X ^ 2 - 272 * Polynomial.X + 90,
        -(80 * Polynomial.X ^ 3) - 110 * Polynomial.X ^ 2 + 220 * Polynomial.X - 70,
        20 * Polynomial.X ^ 3 + 12 * Polynomial.X ^ 2 - 52 * Polynomial.X + 20,
        5 * Polynomial.X ^ 2 + 11 * Polynomial.X - 6, 3 * Polynomial.X - 1) := by
    rw [chainPolyRec_succ, hc2]
    simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, show (2 : ℕ) - 1 = 1 by rfl, ha2, ha3,
      hb1, hb3, map_one, map_ofNat]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> ring
  have hc4 : chainPolyRec a5 b5 4 =
      (-(500 * Polynomial.X ^ 5) - 2730 * Polynomial.X ^ 4 - 398 * Polynomial.X ^ 3 +
          6522 * Polynomial.X ^ 2 - 4454 * Polynomial.X + 840,
        500 * Polynomial.X ^ 5 + 2490 * Polynomial.X ^ 4 + 148 * Polynomial.X ^ 3 -
          5752 * Polynomial.X ^ 2 + 4024 * Polynomial.X - 770,
        -(240 * Polynomial.X ^ 4) - 250 * Polynomial.X ^ 3 + 770 * Polynomial.X ^ 2 -
          430 * Polynomial.X + 70,
        100 * Polynomial.X ^ 3 + 122 * Polynomial.X ^ 2 - 272 * Polynomial.X + 90,
        20 * Polynomial.X ^ 3 + 12 * Polynomial.X ^ 2 - 52 * Polynomial.X + 20) := by
    rw [chainPolyRec_succ, hc3]
    simp only [show (3 : ℕ) ≠ 0 by decide, ↓reduceIte, show (3 : ℕ) - 1 = 2 by rfl, ha3, ha4,
      hb2, hb4, map_one, map_ofNat]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;> ring
  rw [chainElimPoly_def]
  change -(chainPolyRec a5 b5 4).2.1 = Polynomial.C (-2) * chain5ElimIntPoly.map (Int.castRingHom ℝ)
  rw [hc4]
  simp only [chain5ElimIntPoly, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, map_neg, map_ofNat]
  ring

private lemma chain5ElimIntPoly_isPrimitive : chain5ElimIntPoly.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  have hc0 : r ∣ chain5ElimIntPoly.coeff 0 := (Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 0
  have hc3 : r ∣ chain5ElimIntPoly.coeff 3 := (Polynomial.C_dvd_iff_dvd_coeff r _).mp hr 3
  have h0 : chain5ElimIntPoly.coeff 0 = -385 := by simp [chain5ElimIntPoly, Polynomial.coeff_X]
  have h3 : chain5ElimIntPoly.coeff 3 = 74 := by simp [chain5ElimIntPoly, Polynomial.coeff_X]
  rw [h0] at hc0; rw [h3] at hc3
  have hdvd : r ∣ 1 := by
    convert dvd_sub (dvd_mul_of_dvd_right hc0 (-5)) (dvd_mul_of_dvd_right hc3 26) using 1
    norm_num
  exact isUnit_of_dvd_one hdvd

private lemma chain5ElimIntPoly_mod3_eq :
    chain5ElimIntPoly.map (Int.castRingHom (ZMod 3)) =
      Polynomial.X ^ 5 + Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 +
        Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    rw [← map_ofNat Polynomial.C 3, show (3 : ZMod 3) = 0 by decide, Polynomial.C_0]
  rw [chain5ElimIntPoly]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_ofNat, map_ofNat]
  calc _
      = (Polynomial.X ^ 5 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X + 2 :
          (ZMod 3)[X]) +
          (3 : (ZMod 3)[X]) * (83 * Polynomial.X ^ 5 + 415 * Polynomial.X ^ 4 +
            24 * Polynomial.X ^ 3 - 959 * Polynomial.X ^ 2 + 670 * Polynomial.X - 129) := by ring
    _ = Polynomial.X ^ 5 + 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X + 2 := by
        rw [h3, zero_mul, add_zero]
    _ = Polynomial.X ^ 5 + Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 +
          Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by
        simp only [map_ofNat]

private lemma zmod3_poly5_no_root :
    ∀ z : ZMod 3, z ^ 5 + 2 * z ^ 3 + z ^ 2 + 2 * z + 2 ≠ 0 := by decide

private lemma zmod3_quad_cubic_no_sol :
    ∀ x y : ZMod 3,
      ¬ (let u₀ := -x; let v₀ := 2 - y - x * u₀; let w₀ := 1 - y * u₀ - x * v₀
         y * v₀ + x * w₀ = 2 ∧ y * w₀ = 2) := by decide

private lemma zmod3_zero_ne_250 : (0 : ZMod 3) ≠ 250 := by decide

private lemma chain5ElimIntPoly_mod3_irreducible :
    Irreducible (chain5ElimIntPoly.map (Int.castRingHom (ZMod 3))) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [chain5ElimIntPoly_mod3_eq]
  set f : (ZMod 3)[X] :=
    Polynomial.X ^ 5 + Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 +
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  have hf_mon : f.Monic := by
    have hsub : (Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 +
        Polynomial.C 2 * Polynomial.X + Polynomial.C 2 : (ZMod 3)[X]).natDegree <
        (Polynomial.X ^ 5 : (ZMod 3)[X]).natDegree := by
      compute_degree!
    rw [show f = Polynomial.X ^ 5 + (Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 +
        Polynomial.C 2 * Polynomial.X + Polynomial.C 2) by dsimp [f]; ring]
    exact (Polynomial.monic_X_pow 5).add_of_left (Polynomial.degree_lt_degree hsub)
  have hf_deg : f.natDegree = 5 := by
    have hsub : (Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 +
        Polynomial.C 2 * Polynomial.X + Polynomial.C 2 : (ZMod 3)[X]).natDegree <
        (Polynomial.X ^ 5 : (ZMod 3)[X]).natDegree := by
      compute_degree!
    rw [show f = Polynomial.X ^ 5 + (Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 +
        Polynomial.C 2 * Polynomial.X + Polynomial.C 2) by dsimp [f]; ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hsub, Polynomial.natDegree_X_pow]
  have hf_no_root : ∀ x : ZMod 3, ¬ f.IsRoot x := fun x hx ↦ by
    rw [Polynomial.IsRoot.def] at hx
    simp only [f, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] at hx
    exact zmod3_poly5_no_root x (by simpa using hx)
  rw [irreducible_iff]
  refine ⟨fun hu ↦ by
      have : f.natDegree = 0 :=
        Polynomial.natDegree_eq_zero.mpr ⟨_, (Polynomial.isUnit_iff.mp hu).choose_spec.2⟩
      omega,
    fun g h heq ↦ ?_⟩
  by_contra hnot; push Not at hnot; obtain ⟨hgu, hhu⟩ := hnot
  have hg0 : g ≠ 0 := fun e ↦ by rw [e, zero_mul] at heq; exact hf_mon.ne_zero heq
  have hh0 : h ≠ 0 := fun e ↦ by rw [e, mul_zero] at heq; exact hf_mon.ne_zero heq
  have hgd : 1 ≤ g.natDegree := by
    by_contra hlt
    have h0 : g.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hg0 hgu
    exact hgu ((Polynomial.isUnit_C).mpr (Ne.isUnit (by simpa using hg0)))
  have hhd : 1 ≤ h.natDegree := by
    by_contra hlt
    have h0 : h.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hh0 hhu
    exact hhu ((Polynomial.isUnit_C).mpr (Ne.isUnit (by simpa using hh0)))
  have hdegsum : g.natDegree + h.natDegree = 5 := by
    rw [← Polynomial.natDegree_mul hg0 hh0, ← heq, hf_deg]
  have hquad_absurd : ∀ g₁ h₁ : (ZMod 3)[X], g₁.Monic → h₁.Monic →
      g₁.natDegree = 2 → h₁.natDegree = 3 → g₁ * h₁ = f → False :=
    fun g₁ h₁ hg1m hh1m hg1d hh1d hmul ↦ by
      have hg_ex := Polynomial.as_sum_range_C_mul_X_pow g₁
      have hh_ex := Polynomial.as_sum_range_C_mul_X_pow h₁
      rw [hg1d, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hg_ex
      rw [hh1d, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hh_ex
      set b := g₁.coeff 1; set c := g₁.coeff 0
      set u := h₁.coeff 2; set v := h₁.coeff 1; set w := h₁.coeff 0
      have hg2 : g₁.coeff 2 = 1 := by
        have hl : g₁.coeff g₁.natDegree = 1 := hg1m.leadingCoeff; rwa [hg1d] at hl
      have hh3 : h₁.coeff 3 = 1 := by
        have hl : h₁.coeff h₁.natDegree = 1 := hh1m.leadingCoeff; rwa [hh1d] at hl
      rw [hg2] at hg_ex; rw [hh3] at hh_ex
      have hmul' :
          Polynomial.X ^ 5 + Polynomial.C (b + u) * Polynomial.X ^ 4 +
            Polynomial.C (c + b * u + v) * Polynomial.X ^ 3 +
            Polynomial.C (c * u + b * v + w) * Polynomial.X ^ 2 +
            Polynomial.C (c * v + b * w) * Polynomial.X + Polynomial.C (c * w) = f := by
        calc _ = g₁ * h₁ := by
              rw [hg_ex, hh_ex]
              simp only [Polynomial.C_add, Polynomial.C_mul, Polynomial.C_1]
              ring
          _ = f := hmul
      have hcoeff : ∀ k : ℕ, (Polynomial.X ^ 5 + Polynomial.C (b + u) * Polynomial.X ^ 4 +
            Polynomial.C (c + b * u + v) * Polynomial.X ^ 3 +
            Polynomial.C (c * u + b * v + w) * Polynomial.X ^ 2 +
            Polynomial.C (c * v + b * w) * Polynomial.X + Polynomial.C (c * w)).coeff k =
          f.coeff k := fun k ↦ congrArg (fun p : (ZMod 3)[X] ↦ p.coeff k) hmul'
      have hc4 : b + u = 0 := by
        have h := hcoeff 4
        simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h
        simpa using h
      have hc3 : c + b * u + v = 2 := by
        have h := hcoeff 3
        simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h
        simpa using h
      have hc2 : c * u + b * v + w = 1 := by
        have h := hcoeff 2
        simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h
        simpa using h
      have hc1 : c * v + b * w = 2 := by
        have h := hcoeff 1
        simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h
        simpa using h
      have hc0 : c * w = 2 := by
        have h := hcoeff 0
        simp only [f, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at h
        simpa using h
      have hu_eq : u = -b := eq_neg_of_add_eq_zero_right hc4
      have hv_eq : v = 2 - c - b * u := by linear_combination hc3
      have hw_eq : w = 1 - c * u - b * v := by linear_combination hc2
      exact zmod3_quad_cubic_no_sol b c ⟨by rw [← hu_eq, ← hv_eq, ← hw_eq]; exact hc1,
        by rw [← hu_eq, ← hv_eq, ← hw_eq]; exact hc0⟩
  have hcase : ∀ p q : (ZMod 3)[X], p * q = f → 1 ≤ p.natDegree → p.natDegree ≤ 2 →
      p.natDegree + q.natDegree = 5 → False := fun p q hpq hp1 hp2 hpqd ↦ by
    have hplc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun e ↦ by
      rw [e, zero_mul] at hpq; exact hf_mon.ne_zero hpq.symm)
    let p₁ := Polynomial.C (p.leadingCoeff⁻¹) * p
    let q₁ := Polynomial.C p.leadingCoeff * q
    have hp₁m : p₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hplc]
    have hp₁d : p₁.natDegree = p.natDegree := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hplc)]
    have hmul₁ : p₁ * q₁ = f := by
      calc p₁ * q₁ = Polynomial.C (p.leadingCoeff⁻¹ * p.leadingCoeff) * (p * q) := by
            simp only [p₁, q₁, Polynomial.C_mul]; ring
        _ = f := by rw [inv_mul_cancel₀ hplc, Polynomial.C_1, one_mul, hpq]
    have hq₁m : q₁.Monic := by
      have hm := congrArg Polynomial.leadingCoeff hmul₁
      rw [hf_mon.leadingCoeff, Polynomial.leadingCoeff_monic_mul hp₁m] at hm
      exact hm
    have hq₁d : q₁.natDegree = q.natDegree := by
      rw [Polynomial.natDegree_C_mul hplc]
    interval_cases hpn : p.natDegree
    · have hp1_d1 : p₁.natDegree = 1 := by omega
      have hp1_eq := Polynomial.eq_X_add_C_of_natDegree_le_one hp1_d1.le
      rw [show p₁.coeff 1 = p₁.leadingCoeff from hp1_d1 ▸ rfl, hp₁m.leadingCoeff,
        Polynomial.C_1, one_mul] at hp1_eq
      refine hf_no_root (-p₁.coeff 0) ?_
      rw [Polynomial.IsRoot.def, ← hmul₁, Polynomial.eval_mul, hp1_eq]
      simp
    · exact hquad_absurd p₁ q₁ hp₁m hq₁m (by omega) (by omega) hmul₁
  by_cases hle : g.natDegree ≤ 2
  · exact hcase g h heq.symm hgd hle hdegsum
  · exact hcase h g ((mul_comm h g).trans heq.symm) hhd (by omega) (by omega)

private lemma chain5ElimIntPoly_irreducible : Irreducible chain5ElimIntPoly := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let φ : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)
  have hlc : chain5ElimIntPoly.leadingCoeff = 250 := by
    have hsub : (Polynomial.C 1245 * Polynomial.X ^ 4 + Polynomial.C 74 * Polynomial.X ^ 3 -
        Polynomial.C 2876 * Polynomial.X ^ 2 + Polynomial.C 2012 * Polynomial.X -
        Polynomial.C 385 : ℤ[X]).natDegree <
        (Polynomial.C 250 * Polynomial.X ^ 5 : ℤ[X]).natDegree := by compute_degree!
    rw [show chain5ElimIntPoly = Polynomial.C 250 * Polynomial.X ^ 5 +
          (Polynomial.C 1245 * Polynomial.X ^ 4 + Polynomial.C 74 * Polynomial.X ^ 3 -
            Polynomial.C 2876 * Polynomial.X ^ 2 + Polynomial.C 2012 * Polynomial.X -
            Polynomial.C 385) by simp [chain5ElimIntPoly]; ring,
      Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree hsub),
      Polynomial.leadingCoeff_C_mul_X_pow]
  rw [irreducible_iff]
  refine ⟨fun hu ↦ by
      obtain ⟨r, _, hrc⟩ := Polynomial.isUnit_iff.mp hu
      have hc5 := congrArg (fun p : ℤ[X] ↦ p.coeff 5) hrc
      rw [Polynomial.coeff_C] at hc5
      simp [chain5ElimIntPoly, Polynomial.coeff_X] at hc5,
    fun g h heq ↦ ?_⟩
  by_cases hg0 : g.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg0]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg0] at heq
    exact Polynomial.isUnit_C.mpr
      (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp chain5ElimIntPoly_isPrimitive _ ⟨h, heq⟩)
  · by_cases hh0 : h.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hh0]
      rw [Polynomial.eq_C_of_natDegree_eq_zero hh0] at heq
      exact Polynomial.isUnit_C.mpr
        (Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp chain5ElimIntPoly_isPrimitive _
          ⟨g, heq.trans (mul_comm _ _)⟩)
    · exfalso
      have hlprod : φ g.leadingCoeff * φ h.leadingCoeff = (250 : ZMod 3) := by
        rw [← φ.map_mul, ← Polynomial.leadingCoeff_mul, ← heq, hlc]; rfl
      have hglc : φ g.leadingCoeff ≠ 0 := fun e ↦ by
        rw [e, zero_mul] at hlprod; exact zmod3_zero_ne_250 hlprod
      have hhlc : φ h.leadingCoeff ≠ 0 := fun e ↦ by
        rw [e, mul_zero] at hlprod; exact zmod3_zero_ne_250 hlprod
      have hg_deg : 1 ≤ (g.map φ).natDegree := (Nat.pos_of_ne_zero hg0).trans_le
        (Polynomial.le_natDegree_of_ne_zero (by simpa [Polynomial.coeff_map] using hglc))
      have hh_deg : 1 ≤ (h.map φ).natDegree := (Nat.pos_of_ne_zero hh0).trans_le
        (Polynomial.le_natDegree_of_ne_zero (by simpa [Polynomial.coeff_map] using hhlc))
      have hmap : chain5ElimIntPoly.map φ = g.map φ * h.map φ := by rw [heq, Polynomial.map_mul]
      rcases chain5ElimIntPoly_mod3_irreducible.isUnit_or_isUnit hmap with hug | huh
      · have : (g.map φ).natDegree = 0 :=
          Polynomial.natDegree_eq_zero.mpr ⟨_, (Polynomial.isUnit_iff.mp hug).choose_spec.2⟩
        omega
      · have : (h.map φ).natDegree = 0 :=
          Polynomial.natDegree_eq_zero.mpr ⟨_, (Polynomial.isUnit_iff.mp huh).choose_spec.2⟩
        omega

/-- **Degree-5 irreducibility & elimination-degree counterexample** (Sec. 10, lines 831–832, 837):
on `chain5Blocks` (`m = 4`) with positive frequencies `chain5Counts`, the elimination polynomial has
exact degree `Nat.fib 5 = 5 > 4`, is irreducible over `ℚ` (up to factor `-2`), and NO nonzero
rational polynomial of degree `≤ 4` vanishes at the unique true MLE splitting parameter `c₀ 0`. -/
theorem chain5_elimPoly_degree_five_irreducible :
    let a : Fin 5 → ℝ := fun i ↦ (subsetCount (chainInterior chain5Blocks i) chain5Counts : ℝ)
    let b : Fin 4 → ℝ := fun j ↦ (chain5Counts (chain5Y j) : ℝ)
    (chainElimPoly a b).natDegree = 5 ∧
      Irreducible (chain5ElimIntPoly.map (Int.castRingHom ℚ)) ∧
      ∃! c : Fin 4 → ℝ, (∀ j : Fin 4, c j ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ j : Fin 4, (1 - c j) * chainRatio a b c j.succ = c j * chainRatio a b c j.castSucc) ∧
        ∀ q : ℚ[X], q ≠ 0 → q.natDegree ≤ 4 →
          Polynomial.eval (c 0) (q.map (algebraMap ℚ ℝ)) ≠ 0 := by
  have ha_pos : ∀ i : Fin 5, 0 < (subsetCount (chainInterior chain5Blocks i) chain5Counts : ℝ) :=
    fun i ↦ by rw [congrFun chain5_a_eq i]; fin_cases i <;> norm_num
  have hb_pos : ∀ j : Fin 4, 0 < (chain5Counts (chain5Y j) : ℝ) :=
    fun j ↦ by rw [congrFun chain5_b_eq j]; fin_cases j <;> norm_num
  have hdeg : (chainElimPoly (fun i ↦ (subsetCount (chainInterior chain5Blocks i)
      chain5Counts : ℝ)) (fun j ↦ (chain5Counts (chain5Y j) : ℝ))).natDegree = 5 := by
    rw [(chainElimPoly_natDegree_eq_fib ha_pos hb_pos).2]; rfl
  have hirrQ : Irreducible (chain5ElimIntPoly.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      chain5ElimIntPoly_isPrimitive).mp chain5ElimIntPoly_irreducible
  have hdegQ : (chain5ElimIntPoly.map (Int.castRingHom ℚ)).natDegree = 5 := by
    have h5 : chain5ElimIntPoly.natDegree = 5 := by
      have hsub : (Polynomial.C 1245 * Polynomial.X ^ 4 + Polynomial.C 74 * Polynomial.X ^ 3 -
          Polynomial.C 2876 * Polynomial.X ^ 2 + Polynomial.C 2012 * Polynomial.X -
          Polynomial.C 385 : ℤ[X]).natDegree <
          (Polynomial.C 250 * Polynomial.X ^ 5 : ℤ[X]).natDegree := by compute_degree!
      rw [show chain5ElimIntPoly = Polynomial.C 250 * Polynomial.X ^ 5 +
            (Polynomial.C 1245 * Polynomial.X ^ 4 + Polynomial.C 74 * Polynomial.X ^ 3 -
              Polynomial.C 2876 * Polynomial.X ^ 2 + Polynomial.C 2012 * Polynomial.X -
              Polynomial.C 385) by simp [chain5ElimIntPoly]; ring,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt hsub]
      compute_degree!
    have hlcQ : (Int.castRingHom ℚ) chain5ElimIntPoly.leadingCoeff ≠ 0 := by
      have hc5 : chain5ElimIntPoly.coeff 5 = 250 := by
        simp [chain5ElimIntPoly, Polynomial.coeff_X]
      rw [Polynomial.leadingCoeff, h5, hc5]; norm_num
    exact le_antisymm (Polynomial.natDegree_map_le.trans h5.le)
      (h5 ▸ Polynomial.le_natDegree_of_ne_zero (by simpa [Polynomial.coeff_map] using hlcQ))
  obtain ⟨c₀, ⟨hc₀_Icc, hc₀_bal⟩, hc₀_uniq⟩ :=
    existsUnique_chainSplitSolution isChainBlocks_chain5Blocks chain5Counts_pos
  have hsol := isChainSplitSolution_of_mem_Icc ha_pos (fun j ↦ (hb_pos j).le) hc₀_Icc hc₀_bal
  have hroot := chainElimPoly_isRoot_of_isChainSplitSolution (by omega) hsol
  rw [chain5_a_eq, chain5_b_eq, chain5ElimPoly_eq, Polynomial.IsRoot.def, Polynomial.eval_mul,
    Polynomial.eval_C, mul_eq_zero] at hroot
  have hroot5 : (chain5ElimIntPoly.map (Int.castRingHom ℝ)).IsRoot (c₀ 0) :=
    hroot.resolve_left (by norm_num)
  have hrootQ : ((chain5ElimIntPoly.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℝ)).IsRoot
      (c₀ 0) := by
    rwa [Polynomial.map_map, show (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ
      from RingHom.ext fun z ↦ by simp]
  refine ⟨hdeg, hirrQ, c₀, ⟨hc₀_Icc, hc₀_bal, fun q hq0 hqd hqeval ↦ ?_⟩,
    fun c₁ ⟨hc₁_Icc, hc₁_bal, _⟩ ↦ hc₀_uniq c₁ ⟨hc₁_Icc, hc₁_bal⟩⟩
  have hndvd : ¬ chain5ElimIntPoly.map (Int.castRingHom ℚ) ∣ q := fun hd ↦ by
    have := Polynomial.natDegree_le_of_dvd hd hq0
    omega
  have hcop : IsCoprime (chain5ElimIntPoly.map (Int.castRingHom ℚ)) q :=
    hirrQ.coprime_iff_not_dvd.mpr hndvd
  obtain ⟨u, v, huv⟩ := hcop
  have huvR := congrArg (Polynomial.eval (c₀ 0) ∘ Polynomial.map (algebraMap ℚ ℝ)) huv
  dsimp only [Function.comp_def] at huvR
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.IsRoot.def.mp hrootQ, hqeval, mul_zero, mul_zero, add_zero] at huvR
  norm_num at huvR

/-- **Multiple univariate roots in `(0, 1)`** (counterexample to Sec. 10, line 834):
for `chain5Blocks` (`a = ![2,1,2,1,2]`, `b = ![1,2,1,2]`), although the joint parameter system
has a unique solution in `[0, 1]^4`, the eliminated univariate polynomial `chainElimPoly a b`
has at least **three** distinct roots in `(0, 1)`. -/
theorem chain5_elimPoly_three_roots_in_Ioo :
    let a : Fin 5 → ℝ := fun i ↦ (subsetCount (chainInterior chain5Blocks i) chain5Counts : ℝ)
    let b : Fin 4 → ℝ := fun j ↦ (chain5Counts (chain5Y j) : ℝ)
    ∃ r₁ r₂ r₃ : ℝ, r₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ r₂ ∈ Set.Ioo (0 : ℝ) 1 ∧
      r₃ ∈ Set.Ioo (0 : ℝ) 1 ∧ r₁ < r₂ ∧ r₂ < r₃ ∧
      (chainElimPoly a b).IsRoot r₁ ∧ (chainElimPoly a b).IsRoot r₂ ∧
      (chainElimPoly a b).IsRoot r₃ := by
  let P : ℝ[X] := chain5ElimIntPoly.map (Int.castRingHom ℝ)
  have hP : P = Polynomial.C 250 * Polynomial.X ^ 5 + Polynomial.C 1245 * Polynomial.X ^ 4 +
      Polynomial.C 74 * Polynomial.X ^ 3 - Polynomial.C 2876 * Polynomial.X ^ 2 +
      Polynomial.C 2012 * Polynomial.X - Polynomial.C 385 := by
    simp only [P, chain5ElimIntPoly, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, map_ofNat]
  have hv0 : P.eval 0 = -385 := by rw [hP]; norm_num
  have hv1 : P.eval (21 / 50) = 25501 / 125000 := by rw [hP]; norm_num
  have hv2 : P.eval (1 / 2) = -25 / 8 := by rw [hP]; norm_num
  have hv3 : P.eval 1 = 320 := by rw [hP]; norm_num
  have hcont : Continuous (fun x : ℝ ↦ P.eval x) := P.continuous
  obtain ⟨r₁, hr₁_Icc, hr₁_eq⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 21 / 50 by norm_num)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc (P.eval 0) (P.eval (21 / 50)) by
      rw [hv0, hv1]; exact ⟨by norm_num, by norm_num⟩)
  obtain ⟨r₂, hr₂_Icc, hr₂_eq⟩ := intermediate_value_Icc' (show (21 / 50 : ℝ) ≤ 1 / 2 by norm_num)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc (P.eval (1 / 2)) (P.eval (21 / 50)) by
      rw [hv1, hv2]; exact ⟨by norm_num, by norm_num⟩)
  obtain ⟨r₃, hr₃_Icc, hr₃_eq⟩ := intermediate_value_Icc (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc (P.eval (1 / 2)) (P.eval 1) by
      rw [hv2, hv3]; exact ⟨by norm_num, by norm_num⟩)
  have hr₁_ne0 : r₁ ≠ 0 := fun e ↦ by subst e; linarith
  have hr₁_ne21 : r₁ ≠ 21 / 50 := fun e ↦ by subst e; linarith
  have hr₂_ne21 : r₂ ≠ 21 / 50 := fun e ↦ by subst e; linarith
  have hr₂_ne2 : r₂ ≠ 1 / 2 := fun e ↦ by subst e; linarith
  have hr₃_ne2 : r₃ ≠ 1 / 2 := fun e ↦ by subst e; linarith
  have hr₃_ne1 : r₃ ≠ 1 := fun e ↦ by subst e; linarith
  have hr₁_Ioo : r₁ ∈ Set.Ioo (0 : ℝ) (21 / 50) :=
    ⟨lt_of_le_of_ne hr₁_Icc.1 hr₁_ne0.symm, lt_of_le_of_ne hr₁_Icc.2 hr₁_ne21⟩
  have hr₂_Ioo : r₂ ∈ Set.Ioo (21 / 50 : ℝ) (1 / 2) :=
    ⟨lt_of_le_of_ne hr₂_Icc.1 hr₂_ne21.symm, lt_of_le_of_ne hr₂_Icc.2 hr₂_ne2⟩
  have hr₃_Ioo : r₃ ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hr₃_Icc.1 hr₃_ne2.symm, lt_of_le_of_ne hr₃_Icc.2 hr₃_ne1⟩
  have hroot : ∀ r : ℝ, P.eval r = 0 →
      (chainElimPoly (fun i ↦ (subsetCount (chainInterior chain5Blocks i) chain5Counts : ℝ))
        (fun j ↦ (chain5Counts (chain5Y j) : ℝ))).IsRoot r := fun r hr ↦ by
    rw [chain5_a_eq, chain5_b_eq, chain5ElimPoly_eq, Polynomial.IsRoot.def, Polynomial.eval_mul]
    change Polynomial.eval r (Polynomial.C (-2)) * Polynomial.eval r P = 0
    rw [hr, mul_zero]
  exact ⟨r₁, r₂, r₃, ⟨hr₁_Ioo.1, by linarith [hr₁_Ioo.2]⟩,
    ⟨by linarith [hr₂_Ioo.1], by linarith [hr₂_Ioo.2]⟩, ⟨by linarith [hr₃_Ioo.1], hr₃_Ioo.2⟩,
    by linarith [hr₁_Ioo.2, hr₂_Ioo.1], by linarith [hr₂_Ioo.2, hr₃_Ioo.1],
    hroot r₁ hr₁_eq, hroot r₂ hr₂_eq, hroot r₃ hr₃_eq⟩

end ChainErrataAndIrreducibleDegreeFive

end Papers.arxiv_2401_11253
