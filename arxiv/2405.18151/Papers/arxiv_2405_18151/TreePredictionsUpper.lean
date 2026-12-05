module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Frei, Matthias Gehnen, Dennis Komm,
   Rastislav Královič, Richard Královič, Peter Rossmanith, Moritz Stocker, "Tree Coloring:
   Random Order and Predictions", arXiv:2405.18151, https://arxiv.org/abs/2405.18151. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18151.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Papers.arxiv_2405_18151.AnalyticBounds
import Papers.arxiv_2405_18151.Locality
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bounds for `AdviceFirstFit` on Trees

Formalization of Section 3.1.1 (`An Upper Bound for Trees with Prediction`, `main.tex:330-421`)
of *Tree Coloring: Random Order and Predictions* (`arXiv:2405.18151`).

## Main results

- `adviceFirstFit_counts_ge_pow`: inductive bounds `F(ℓ) ≥ 2 ^ (ℓ - 3)` and `I(ℓ) ≥ 2 ^ (ℓ - 3)`
  for `ℓ ≥ 3`.
- `theorem_adviceFirstFit_trees` (Theorem at `main.tex:349-356`): on any finite tree `T` with
  `n` vertices and predictions having at most `k` errors:
  1. if `k = 0`, `AdviceFirstFit` colors `T` optimally (`numColors = T.chromaticNumber`);
  2. if `k ≥ 1`, `AdviceFirstFit` uses at most `log₂ k + 3` colors;
  3. independent of `k`, `AdviceFirstFit` uses at most `log₂ n + 3 - log₂ 3` colors.
-/

public section

namespace Papers.arxiv_2405_18151

open Finset Real

/-- Number of vertices that arrive isolated (so their advice bit is heeded) and whose advice
bit disagrees with the reference 2-coloring `pStar`. -/
noncomputable def heededFaultyCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (p pStar : V → Fin 2) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v => earlierNeighbors G σ (σ.symm v) = ∅ ∧ p v ≠ pStar v)).card

/-- Number of vertices that arrive non-isolated (so their advice bit is ignored). -/
noncomputable def ignoredCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v => earlierNeighbors G σ (σ.symm v) ≠ ∅)).card

/-- `heededFaultyCount` via any `DecidablePred`. -/
private theorem heededFaultyCount_eq_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (p pStar : V → Fin 2)
    [DecidablePred (fun v => earlierNeighbors G σ (σ.symm v) = ∅ ∧ p v ≠ pStar v)] :
    heededFaultyCount G σ p pStar =
      (Finset.univ.filter (fun v => earlierNeighbors G σ (σ.symm v) = ∅ ∧ p v ≠ pStar v)).card := by
  unfold heededFaultyCount
  congr 1
  ext v
  simp

/-- `ignoredCount` via any `DecidablePred`. -/
private theorem ignoredCount_eq_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V)
    [DecidablePred (fun v => earlierNeighbors G σ (σ.symm v) ≠ ∅)] :
    ignoredCount G σ =
      (Finset.univ.filter (fun v => earlierNeighbors G σ (σ.symm v) ≠ ∅)).card := by
  unfold ignoredCount
  congr 1
  ext v
  simp

/-- `heededFaultyCount` is bounded above by the total `errorCount`. -/
theorem heededFaultyCount_le_errorCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (p pStar : V → Fin 2) :
    heededFaultyCount G σ p pStar ≤ errorCount p pStar := by
  classical
  rw [heededFaultyCount_eq_filter, errorCount_eq]
  refine Finset.card_le_card fun v hv => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact hv.2

/-- Swapping the two colors of a proper 2-coloring `pStar` produces another proper 2-coloring. -/
def flipTwoColoring {V : Type*} {G : SimpleGraph V} (pStar : G.Coloring (Fin 2)) :
    G.Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun v => pStar v + 1) (fun hadj heq =>
    pStar.valid hadj (add_right_cancel heq))

/-- Partition of all vertices into heeded vertices faulty under `pStar`, heeded vertices faulty
under `flipTwoColoring pStar`, and ignored vertices. -/
theorem heededFaulty_add_flip_add_ignored {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) (pStar : G.Coloring (Fin 2)) :
    heededFaultyCount G σ p pStar + heededFaultyCount G σ p (flipTwoColoring pStar) +
      ignoredCount G σ = Fintype.card V := by
  classical
  rw [heededFaultyCount_eq_filter, heededFaultyCount_eq_filter, ignoredCount_eq_filter]
  let A := Finset.univ.filter (fun v => earlierNeighbors G σ (σ.symm v) = ∅ ∧ p v ≠ pStar v)
  let B := Finset.univ.filter
    (fun v => earlierNeighbors G σ (σ.symm v) = ∅ ∧ p v ≠ flipTwoColoring pStar v)
  let C := Finset.univ.filter (fun v => earlierNeighbors G σ (σ.symm v) ≠ ∅)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hvA hvB
    have h1 : p v ≠ pStar v := hvA.2
    have h2 : p v ≠ pStar v + 1 := hvB.2
    have hv : p v = pStar v ∨ p v = pStar v + 1 := by
      generalize p v = x, pStar v = y
      fin_cases x <;> fin_cases y <;> decide
    rcases hv with h | h
    · exact h1 h
    · exact h2 h
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro v hvAB hvC
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hvAB hvC
    rcases hvAB with h | h <;> exact hvC h.1
  have hunion : (A ∪ B) ∪ C = Finset.univ := by
    ext v
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases hiso : earlierNeighbors G σ (σ.symm v) = ∅
    · left
      by_cases hne : p v ≠ pStar v
      · exact Or.inl ⟨hiso, hne⟩
      · right
        refine ⟨hiso, ?_⟩
        push Not at hne
        change p v ≠ pStar v + 1
        rw [hne]
        generalize pStar v = y
        fin_cases y <;> decide
    · exact Or.inr hiso
  change A.card + B.card + C.card = Fintype.card V
  rw [← Finset.card_union_of_disjoint hAB, ← Finset.card_union_of_disjoint hABC, hunion,
    Finset.card_univ]

/-- If no heeded (isolated-upon-arrival) vertex has a faulty prediction with respect to `pStar`,
then `AdviceFirstFit` assigns `adviceColor (pStar v)` to every vertex `v`. -/
theorem adviceFirstFitColor_eq_adviceColor_of_heededFaultyCount_zero
    {V : Type*} [Fintype V] {G : SimpleGraph V} (σ : Fin (Fintype.card V) ≃ V)
    (p : V → Fin 2) (pStar : G.Coloring (Fin 2))
    (hzero : heededFaultyCount G σ p pStar = 0) (v : V) :
    adviceFirstFitColor G σ p v = adviceColor (pStar v) := by
  classical
  have hno_fault : ∀ u : V, earlierNeighbors G σ (σ.symm u) = ∅ → p u = pStar u := by
    intro u hu
    by_contra hne
    have hmem : u ∈ Finset.univ.filter
        (fun x => earlierNeighbors G σ (σ.symm x) = ∅ ∧ p x ≠ pStar x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu, hne⟩
    have hpos : 0 < heededFaultyCount G σ p pStar := by
      rw [heededFaultyCount_eq_filter]
      exact Finset.card_pos.mpr ⟨u, hmem⟩
    omega
  suffices h : ∀ (k : ℕ) (u : V), (σ.symm u).val = k →
      adviceFirstFitColor G σ p u = adviceColor (pStar u) from h (σ.symm v).val v rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u huk
    have hu_eq := adviceFirstFitColor_eq G σ p (σ.symm u)
    rw [σ.apply_symm_apply] at hu_eq
    rw [hu_eq]
    split_ifs with hiso
    · rw [hno_fault u hiso]
    · obtain ⟨w0, hw0⟩ := Finset.nonempty_iff_ne_empty.mpr hiso
      have himg : (earlierNeighbors G σ (σ.symm u)).image (adviceFirstFitColor G σ p) =
          {adviceColor (pStar w0)} := by
        ext c
        simp only [Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hw' := mem_earlierNeighbors.mp hw
          rw [σ.apply_symm_apply] at hw'
          have hcol : adviceFirstFitColor G σ p w = adviceColor (pStar w) :=
            ih (σ.symm w).val (by rw [← huk]; exact hw'.1) w rfl
          rw [hcol]
          have hw0' := mem_earlierNeighbors.mp hw0
          rw [σ.apply_symm_apply] at hw0'
          have hpw : pStar w ≠ pStar u := pStar.valid hw'.2
          have hpw0 : pStar w0 ≠ pStar u := pStar.valid hw0'.2
          have heq : pStar w = pStar w0 := by
            generalize pStar w = a, pStar w0 = b, pStar u = x at hpw hpw0 ⊢
            fin_cases a <;> fin_cases b <;> fin_cases x <;> simp_all
          rw [heq]
        · rintro rfl
          have hw0' := mem_earlierNeighbors.mp hw0
          rw [σ.apply_symm_apply] at hw0'
          exact ⟨w0, hw0, ih (σ.symm w0).val (by rw [← huk]; exact hw0'.1) w0 rfl⟩
      rw [himg]
      have hw0' := mem_earlierNeighbors.mp hw0
      rw [σ.apply_symm_apply] at hw0'
      exact mexPos_singleton_adviceColor (pStar.valid hw0'.2)

private theorem one_add_sum_two_pow (m : ℕ) :
    1 + ∑ j ∈ Finset.range m, 2 ^ j = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private theorem prefixComponent_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (σ : Fin (Fintype.card V) ≃ V) (m : Fin (Fintype.card V))
    {w : V} (hw : σ.symm w ≤ m) :
    (T.induce ((prefixComponent T σ m w : Finset V) : Set V)).IsTree := by
  let C := prefixComponent T σ m w
  have hC : IsPrefixClosedComponent T σ m C :=
    isPrefixClosedComponent_prefixComponent T σ m w
  have hwC : w ∈ C := self_mem_prefixComponent hw
  have hneC : Nonempty { v : V // v ∈ C } := ⟨⟨w, hwC⟩⟩
  refine ⟨SimpleGraph.Connected.mk ?_, hT.isAcyclic.induce _⟩
  have hreach_w : ∀ a : { v : V // v ∈ C },
      (T.induce (C : Set V)).Reachable a ⟨w, hwC⟩ := by
    intro a
    rcases mem_prefixComponent.mp a.property with ⟨ha_le, _, hreach⟩
    obtain ⟨p⟩ := hreach
    have hall : ∀ z ∈ p.support, z.val ∈ C :=
      walk_mem_of_isPrefixClosedComponent hC le_rfl p hwC
    suffices hlift : ∀ {x y : { v : V // σ.symm v ≤ m }}
        (q : (revealedGraph T σ m).Walk x y) (hq : ∀ z ∈ q.support, z.val ∈ C),
        (T.induce (C : Set V)).Reachable
          ⟨x.val, hq x (SimpleGraph.Walk.start_mem_support q)⟩
          ⟨y.val, hq y (SimpleGraph.Walk.end_mem_support q)⟩ by
      exact hlift p hall
    intro x y q
    induction q with
    | nil => intro _; exact SimpleGraph.Reachable.refl _
    | @cons x₁ y₁ z₁ hadj rest ih =>
      intro hq
      have hrest : ∀ t ∈ rest.support, t.val ∈ C := fun t ht => hq t (List.mem_cons_of_mem _ ht)
      have hadj' : (T.induce (C : Set V)).Adj
          ⟨x₁.val, hq x₁ (SimpleGraph.Walk.start_mem_support _)⟩
          ⟨y₁.val, hrest y₁ (SimpleGraph.Walk.start_mem_support rest)⟩ :=
        revealedGraph_adj.mp hadj
      exact hadj'.reachable.trans (ih hrest)
  intro a b
  exact (hreach_w a).trans (hreach_w b).symm

/-- In a tree, distinct earlier neighbors of `σ i` lie in disjoint components of
`revealedGraph T σ m` (where `m.val = i.val - 1`). -/
private theorem disjoint_prefixComponent_of_earlierNeighbors {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {σ : Fin (Fintype.card V) ≃ V}
    {i m : Fin (Fintype.card V)} (hm : ∀ u, σ.symm u ≤ m ↔ σ.symm u < i)
    {a b : V} (ha : a ∈ earlierNeighbors T σ i) (hb : b ∈ earlierNeighbors T σ i)
    (hab : a ≠ b) :
    Disjoint (prefixComponent T σ m a) (prefixComponent T σ m b) := by
  classical
  rw [Finset.disjoint_left]
  intro u hua hub
  rcases mem_prefixComponent.mp hua with ⟨_, _, hra⟩
  rcases mem_prefixComponent.mp hub with ⟨_, _, hrb⟩
  obtain ⟨w_ab⟩ := hra.symm.trans hrb
  let emb : revealedGraph T σ m →g T :=
    { toFun := Subtype.val
      map_rel' := fun hadj => revealedGraph_adj.mp hadj }
  let q : T.Walk a b := (w_ab.map emb).toPath.val
  have hq_path : q.IsPath := (w_ab.map emb).toPath.property
  have hq_not_v : σ i ∉ q.support := by
    intro hmem
    have hmem' : σ i ∈ (w_ab.map emb).support :=
      SimpleGraph.Walk.support_toPath_subset_support _ hmem
    rw [SimpleGraph.Walk.support_map] at hmem'
    rcases List.mem_map.mp hmem' with ⟨z, _, hz⟩
    have hzv : z.val = σ i := hz
    have hlt : σ.symm z.val < i := (hm z.val).mp z.property
    rw [hzv, σ.symm_apply_apply] at hlt
    exact lt_irrefl _ hlt
  have ha' := mem_earlierNeighbors.mp ha
  have hb' := mem_earlierNeighbors.mp hb
  let p2 : T.Walk a b := SimpleGraph.Walk.cons ha'.2 (SimpleGraph.Walk.cons hb'.2.symm .nil)
  have hp2_path : p2.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [p2, hab, ha'.2.ne, hb'.2.ne.symm]
  have heq : q = p2 :=
    Subtype.mk.inj ((hT.isAcyclic.subsingleton_path a b).elim ⟨q, hq_path⟩ ⟨p2, hp2_path⟩)
  rw [heq] at hq_not_v
  exact hq_not_v (by simp [p2])

/-- Key inductive lower bound from the proof of the `AdviceFirstFit` theorem (`main.tex:369-405`):
if `AdviceFirstFit` assigns color `ℓ ≥ 3` to some vertex of a finite tree `T`, then
`heededFaultyCount T σ p pStar ≥ 2 ^ (ℓ - 3)` and `ignoredCount T σ ≥ 2 ^ (ℓ - 3)`. -/
theorem adviceFirstFit_counts_ge_pow :
    ∀ (ℓ : ℕ), 3 ≤ ℓ →
      ∀ {V : Type*} [Fintype V] {T : SimpleGraph V} (_hT : T.IsTree)
        (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) (pStar : T.Coloring (Fin 2)),
        (∃ v : V, adviceFirstFitColor T σ p v = ℓ) →
        2 ^ (ℓ - 3) ≤ heededFaultyCount T σ p pStar ∧ 2 ^ (ℓ - 3) ≤ ignoredCount T σ := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    intro hℓ V _ T hT σ p pStar ⟨v, hv⟩
    classical
    by_cases hℓ3 : ℓ = 3
    · subst hℓ3
      simp only [Nat.sub_self, pow_zero]
      constructor
      · by_contra h0
        have hzero : heededFaultyCount T σ p pStar = 0 := by omega
        have hcol := adviceFirstFitColor_eq_adviceColor_of_heededFaultyCount_zero σ p pStar hzero v
        have hle := adviceColor_le_two (pStar v)
        omega
      · have hne : earlierNeighbors T σ (σ.symm v) ≠ ∅ := by
          intro hempty
          have hv_eq := adviceFirstFitColor_eq T σ p (σ.symm v)
          rw [σ.apply_symm_apply] at hv_eq
          rw [hv_eq] at hv
          simp only [hempty, ↓reduceIte] at hv
          have := adviceColor_le_two (p v)
          omega
        rw [ignoredCount_eq_filter]
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩⟩
    · have hℓ4 : 4 ≤ ℓ := by omega
      have hne : earlierNeighbors T σ (σ.symm v) ≠ ∅ := by
        intro hempty
        have hv_eq := adviceFirstFitColor_eq T σ p (σ.symm v)
        rw [σ.apply_symm_apply] at hv_eq
        rw [hv_eq] at hv
        simp only [hempty, ↓reduceIte] at hv
        have := adviceColor_le_two (p v)
        omega
      have hv_mex : adviceFirstFitColor T σ p v =
          mexPos ((earlierNeighbors T σ (σ.symm v)).image (adviceFirstFitColor T σ p)) := by
        have h := adviceFirstFitColor_eq T σ p (σ.symm v)
        rw [σ.apply_symm_apply] at h
        simpa [hne] using h
      have hex_nbr : ∀ j : ℕ, 1 ≤ j → j < ℓ →
          ∃ w ∈ earlierNeighbors T σ (σ.symm v), adviceFirstFitColor T σ p w = j := by
        intro j hj1 hjlt
        have hmem : j ∈ (earlierNeighbors T σ (σ.symm v)).image (adviceFirstFitColor T σ p) :=
          mem_of_lt_mexPos hj1 (by rw [← hv_mex, hv]; exact hjlt)
        exact Finset.mem_image.mp hmem
      choose w hw_nbr hw_col using hex_nbr
      have hi_pos : 0 < (σ.symm v).val := by
        have h1 := mem_earlierNeighbors.mp (hw_nbr 1 (by omega) (by omega))
        exact lt_of_le_of_lt (Nat.zero_le _) h1.1
      let m : Fin (Fintype.card V) := ⟨(σ.symm v).val - 1, by omega⟩
      have hm_iff : ∀ u : V, σ.symm u ≤ m ↔ σ.symm u < σ.symm v := by
        intro u
        simp only [Fin.le_def, Fin.lt_def, m]
        omega
      let C (j : ℕ) (hj1 : 1 ≤ j) (hjlt : j < ℓ) : Finset V :=
        prefixComponent T σ m (w j hj1 hjlt)
      have hC_closed : ∀ j hj1 hjlt, IsPrefixClosedComponent T σ m (C j hj1 hjlt) :=
        fun j hj1 hjlt => isPrefixClosedComponent_prefixComponent T σ m (w j hj1 hjlt)
      have hC_self : ∀ j hj1 hjlt, w j hj1 hjlt ∈ C j hj1 hjlt := fun j hj1 hjlt =>
        self_mem_prefixComponent ((hm_iff _).mpr (mem_earlierNeighbors.mp (hw_nbr j hj1 hjlt)).1)
      have hC_not_v : ∀ j hj1 hjlt, v ∉ C j hj1 hjlt := fun j hj1 hjlt hvC => by
        have hlt := (hm_iff v).mp ((hC_closed j hj1 hjlt).le_bound v hvC)
        exact lt_irrefl _ hlt
      have hC_disj : ∀ a ha1 halt b hb1 hblt, a ≠ b →
          Disjoint (C a ha1 halt) (C b hb1 hblt) := by
        intro a ha1 halt b hb1 hblt hab
        have hne_w : w a ha1 halt ≠ w b hb1 hblt := by
          intro heq
          have := congrArg (adviceFirstFitColor T σ p) heq
          rw [hw_col a ha1 halt, hw_col b hb1 hblt] at this
          exact hab this
        exact disjoint_prefixComponent_of_earlierNeighbors hT hm_iff
          (hw_nbr a ha1 halt) (hw_nbr b hb1 hblt) hne_w
      have hheeded_sub : ∀ j hj1 hjlt,
          heededFaultyCount (T.induce ((C j hj1 hjlt : Finset V) : Set V))
            (inducedOrdering σ (C j hj1 hjlt)) (fun x => p x.val) (fun x => pStar x.val) =
          ((C j hj1 hjlt).filter
            (fun u => earlierNeighbors T σ (σ.symm u) = ∅ ∧ p u ≠ pStar u)).card := by
        intro j hj1 hjlt
        rw [heededFaultyCount_eq_filter]
        refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨x.property, (earlierNeighbors_induce_eq_empty_iff
            (hC_closed j hj1 hjlt) x).mp hx.1, hx.2⟩
        · intro x₁ _ x₂ _ heq; exact Subtype.ext heq
        · intro u hu
          simp only [Finset.mem_filter] at hu
          refine ⟨⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (earlierNeighbors_induce_eq_empty_iff (hC_closed j hj1 hjlt) ⟨u, hu.1⟩).mpr hu.2.1,
            hu.2.2⟩, rfl⟩
      have hignored_sub : ∀ j hj1 hjlt,
          ignoredCount (T.induce ((C j hj1 hjlt : Finset V) : Set V))
            (inducedOrdering σ (C j hj1 hjlt)) =
          ((C j hj1 hjlt).filter (fun u => earlierNeighbors T σ (σ.symm u) ≠ ∅)).card := by
        intro j hj1 hjlt
        rw [ignoredCount_eq_filter]
        refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact ⟨x.property, mt (earlierNeighbors_induce_eq_empty_iff
            (hC_closed j hj1 hjlt) x).mpr hx⟩
        · intro x₁ _ x₂ _ heq; exact Subtype.ext heq
        · intro u hu
          simp only [Finset.mem_filter] at hu
          refine ⟨⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            mt (earlierNeighbors_induce_eq_empty_iff (hC_closed j hj1 hjlt) ⟨u, hu.1⟩).mp hu.2⟩,
            rfl⟩
      have hcomp_ih : ∀ j (hj3 : 3 ≤ j) (hjlt : j < ℓ),
          2 ^ (j - 3) ≤ ((C j (by omega) hjlt).filter
            (fun u => earlierNeighbors T σ (σ.symm u) = ∅ ∧ p u ≠ pStar u)).card ∧
          2 ^ (j - 3) ≤ ((C j (by omega) hjlt).filter
            (fun u => earlierNeighbors T σ (σ.symm u) ≠ ∅)).card := by
        intro j hj3 hjlt
        have htree := prefixComponent_isTree hT σ m
          ((hm_iff _).mpr (mem_earlierNeighbors.mp (hw_nbr j (by omega) hjlt)).1)
        let pStarC : (T.induce ((C j (by omega) hjlt : Finset V) : Set V)).Coloring (Fin 2) :=
          SimpleGraph.Coloring.mk (fun x => pStar x.val) (fun hadj => pStar.valid hadj)
        have hcolC : adviceFirstFitColor (T.induce ((C j (by omega) hjlt : Finset V) : Set V))
            (inducedOrdering σ (C j (by omega) hjlt)) (fun x => p x.val)
            ⟨w j (by omega) hjlt, hC_self j (by omega) hjlt⟩ = j := by
          rw [adviceFirstFitColor_induce_eq (hC_closed j (by omega) hjlt)]
          exact hw_col j (by omega) hjlt
        have hres := ih j hjlt hj3 htree (inducedOrdering σ (C j (by omega) hjlt))
          (fun x => p x.val) pStarC ⟨⟨w j (by omega) hjlt, hC_self j (by omega) hjlt⟩, hcolC⟩
        rw [← hheeded_sub j (by omega) hjlt, ← hignored_sub j (by omega) hjlt]
        exact hres
      have h12 : 1 ≤
          ((C 1 (by omega) (by omega)).filter
            (fun u => earlierNeighbors T σ (σ.symm u) = ∅ ∧ p u ≠ pStar u)).card +
          ((C 2 (by omega) (by omega)).filter
            (fun u => earlierNeighbors T σ (σ.symm u) = ∅ ∧ p u ≠ pStar u)).card := by
        by_contra h0
        have hz1 : heededFaultyCount (T.induce ((C 1 (by omega) (by omega) : Finset V) : Set V))
            (inducedOrdering σ (C 1 (by omega) (by omega))) (fun x => p x.val)
            (fun x => pStar x.val) = 0 := by
          rw [hheeded_sub]; omega
        have hz2 : heededFaultyCount (T.induce ((C 2 (by omega) (by omega) : Finset V) : Set V))
            (inducedOrdering σ (C 2 (by omega) (by omega))) (fun x => p x.val)
            (fun x => pStar x.val) = 0 := by
          rw [hheeded_sub]; omega
        let pStar1 : (T.induce ((C 1 (by omega) (by omega) : Finset V) : Set V)).Coloring (Fin 2) :=
          SimpleGraph.Coloring.mk (fun x => pStar x.val) (fun hadj => pStar.valid hadj)
        let pStar2 : (T.induce ((C 2 (by omega) (by omega) : Finset V) : Set V)).Coloring (Fin 2) :=
          SimpleGraph.Coloring.mk (fun x => pStar x.val) (fun hadj => pStar.valid hadj)
        have hc1 := adviceFirstFitColor_eq_adviceColor_of_heededFaultyCount_zero
          (inducedOrdering σ (C 1 (by omega) (by omega))) (fun x => p x.val) pStar1 hz1
          ⟨w 1 (by omega) (by omega), hC_self 1 (by omega) (by omega)⟩
        have hc2 := adviceFirstFitColor_eq_adviceColor_of_heededFaultyCount_zero
          (inducedOrdering σ (C 2 (by omega) (by omega))) (fun x => p x.val) pStar2 hz2
          ⟨w 2 (by omega) (by omega), hC_self 2 (by omega) (by omega)⟩
        have hloc1 := adviceFirstFitColor_induce_eq (p := p) (hC_closed 1 (by omega) (by omega))
          ⟨w 1 (by omega) (by omega), hC_self 1 (by omega) (by omega)⟩
        have hloc2 := adviceFirstFitColor_induce_eq (p := p) (hC_closed 2 (by omega) (by omega))
          ⟨w 2 (by omega) (by omega), hC_self 2 (by omega) (by omega)⟩
        have hc1' : 1 = adviceColor (pStar (w 1 (by omega) (by omega))) :=
          (hw_col 1 (by omega) (by omega)).symm.trans (hloc1.symm.trans hc1)
        have hc2' : 2 = adviceColor (pStar (w 2 (by omega) (by omega))) :=
          (hw_col 2 (by omega) (by omega)).symm.trans (hloc2.symm.trans hc2)
        have hadj1 : T.Adj (w 1 (by omega) (by omega)) v := by
          simpa [σ.apply_symm_apply] using
            (mem_earlierNeighbors.mp (hw_nbr 1 (by omega) (by omega))).2
        have hadj2 : T.Adj (w 2 (by omega) (by omega)) v := by
          simpa [σ.apply_symm_apply] using
            (mem_earlierNeighbors.mp (hw_nbr 2 (by omega) (by omega))).2
        have hp1 := pStar.valid hadj1
        have hp2 := pStar.valid hadj2
        have hpeq : pStar (w 1 (by omega) (by omega)) = pStar (w 2 (by omega) (by omega)) := by
          have hfin2 : ∀ a b x : Fin 2, a ≠ x → b ≠ x → a = b := by decide
          exact hfin2 _ _ _ hp1 hp2
        rw [hpeq] at hc1'
        omega
      let fC (j : ℕ) : Finset V :=
        if hj : 1 ≤ j ∧ j < ℓ then C j hj.1 hj.2 else ∅
      have hfC_disj : Set.PairwiseDisjoint (Finset.Ico 1 ℓ : Set ℕ) fC := by
        intro a ha b hb hab
        simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
        simp only [Function.onFun, fC, ha, hb, and_self, ↓reduceDIte]
        exact hC_disj a ha.1 ha.2 b hb.1 hb.2 hab
      constructor
      · let P : V → Prop := fun u => earlierNeighbors T σ (σ.symm u) = ∅ ∧ p u ≠ pStar u
        have hsub : (Finset.Ico 1 ℓ).biUnion (fun j => (fC j).filter P) ⊆
            Finset.univ.filter P := by
          intro u hu
          rcases Finset.mem_biUnion.mp hu with ⟨_, _, hu'⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu').2⟩
        have hpd : Set.PairwiseDisjoint (Finset.Ico 1 ℓ : Set ℕ) (fun j => (fC j).filter P) :=
          fun a ha b hb hab =>
            Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
              (hfC_disj ha hb hab)
        have hsum_le : ∑ j ∈ Finset.Ico 1 ℓ, ((fC j).filter P).card ≤
            heededFaultyCount T σ p pStar := by
          rw [heededFaultyCount_eq_filter]
          rw [← Finset.card_biUnion hpd]
          exact Finset.card_le_card hsub
        have hsplit : Finset.Ico 1 ℓ = insert 1 (insert 2 (Finset.Ico 3 ℓ)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hsum_le
        have hf1 : fC 1 = C 1 (by omega) (by omega) := by
          simp [fC, show 1 < ℓ by omega]
        have hf2 : fC 2 = C 2 (by omega) (by omega) := by
          simp [fC, show 2 < ℓ by omega]
        rw [hf1, hf2] at hsum_le
        have hsum3 : ∑ k ∈ Finset.range (ℓ - 3), 2 ^ k ≤
            ∑ j ∈ Finset.Ico 3 ℓ, ((fC j).filter P).card := by
          have hbij : ∑ k ∈ Finset.range (ℓ - 3), 2 ^ k =
              ∑ j ∈ Finset.Ico 3 ℓ, 2 ^ (j - 3) := by
            refine Finset.sum_bij (fun k _ => k + 3) ?_ ?_ ?_ ?_
            · intro k hk
              rw [Finset.mem_range] at hk
              exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            · intro a _ b _ hab; omega
            · intro j hj
              rw [Finset.mem_Ico] at hj
              exact ⟨j - 3, Finset.mem_range.mpr (by omega), by omega⟩
            · intro k _; simp
          rw [hbij]
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          have hfj : fC j = C j (by omega) hj.2 := by
            simp [fC, show 1 ≤ j by omega, hj.2]
          rw [hfj]
          exact (hcomp_ih j hj.1 hj.2).1
        have hgeom := one_add_sum_two_pow (ℓ - 3)
        change 1 ≤ ((C 1 (by omega) (by omega)).filter P).card +
          ((C 2 (by omega) (by omega)).filter P).card at h12
        omega
      · let Q : V → Prop := fun u => earlierNeighbors T σ (σ.symm u) ≠ ∅
        have hsub : insert v ((Finset.Ico 3 ℓ).biUnion (fun j => (fC j).filter Q)) ⊆
            Finset.univ.filter Q := by
          intro u hu
          rcases Finset.mem_insert.mp hu with huv | hu'
          · subst huv
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩
          · rcases Finset.mem_biUnion.mp hu' with ⟨_, _, hu''⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu'').2⟩
        have hv_not_mem : v ∉ (Finset.Ico 3 ℓ).biUnion (fun j => (fC j).filter Q) := by
          intro hmem
          rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, hvj⟩
          rw [Finset.mem_Ico] at hj
          have hfj : fC j = C j (by omega) hj.2 := by simp [fC, show 1 ≤ j by omega, hj.2]
          rw [hfj] at hvj
          exact hC_not_v j (by omega) hj.2 (Finset.mem_filter.mp hvj).1
        have hpd : Set.PairwiseDisjoint (Finset.Ico 3 ℓ : Set ℕ) (fun j => (fC j).filter Q) := by
          intro a ha b hb hab
          have ha' : a ∈ (Finset.Ico 1 ℓ : Set ℕ) := by
            simp only [Finset.coe_Ico, Set.mem_Ico] at ha ⊢; omega
          have hb' : b ∈ (Finset.Ico 1 ℓ : Set ℕ) := by
            simp only [Finset.coe_Ico, Set.mem_Ico] at hb ⊢; omega
          exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            (hfC_disj ha' hb' hab)
        have hsum_le : 1 + ∑ j ∈ Finset.Ico 3 ℓ, ((fC j).filter Q).card ≤ ignoredCount T σ := by
          rw [ignoredCount_eq_filter]
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hv_not_mem, Finset.card_biUnion hpd] at hcard
          simpa [Q, add_comm] using hcard
        have hsum3 : ∑ k ∈ Finset.range (ℓ - 3), 2 ^ k ≤
            ∑ j ∈ Finset.Ico 3 ℓ, ((fC j).filter Q).card := by
          have hbij : ∑ k ∈ Finset.range (ℓ - 3), 2 ^ k =
              ∑ j ∈ Finset.Ico 3 ℓ, 2 ^ (j - 3) := by
            refine Finset.sum_bij (fun k _ => k + 3) ?_ ?_ ?_ ?_
            · intro k hk
              rw [Finset.mem_range] at hk
              exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            · intro a _ b _ hab; omega
            · intro j hj
              rw [Finset.mem_Ico] at hj
              exact ⟨j - 3, Finset.mem_range.mpr (by omega), by omega⟩
            · intro k _; simp
          rw [hbij]
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          have hfj : fC j = C j (by omega) hj.2 := by simp [fC, show 1 ≤ j by omega, hj.2]
          rw [hfj]
          exact (hcomp_ih j hj.1 hj.2).2
        have hgeom := one_add_sum_two_pow (ℓ - 3)
        omega

/-- Theorem (`main.tex:349-356`, Part 1): for error-free advice (`k = 0`), `AdviceFirstFit`
colors any finite tree optimally (`numColors = T.chromaticNumber`). -/
theorem theorem_adviceFirstFit_trees_consistent {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2)
    (pStar : T.Coloring (Fin 2)) (hk : errorCount p pStar = 0) :
    (numColors (adviceFirstFitColor T σ p) : ℕ∞) = T.chromaticNumber := by
  have hzero : heededFaultyCount T σ p pStar = 0 := by
    have := heededFaultyCount_le_errorCount T σ p pStar
    omega
  have hcol : adviceFirstFitColor T σ p = fun v => adviceColor (pStar v) :=
    funext (adviceFirstFitColor_eq_adviceColor_of_heededFaultyCount_zero σ p pStar hzero)
  rw [hcol, numColors_comp_of_injective (fun v => pStar v) adviceColor_injective]
  exact tree_coloring_two_optimal hT pStar

/-- Theorem (`main.tex:349-356`, Part 2): for `k ≥ 1` errors, `AdviceFirstFit` uses at most
`log₂ k + 3` colors on any tree. -/
theorem theorem_adviceFirstFit_trees_error_bound {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2)
    (pStar : T.Coloring (Fin 2)) {k : ℕ} (hk1 : 1 ≤ k) (hk : errorCount p pStar ≤ k) :
    (numColors (adviceFirstFitColor T σ p) : ℝ) ≤ Real.logb 2 (k : ℝ) + 3 := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨v, hv⟩ := exists_eq_maxColor (adviceFirstFitColor T σ p)
  let L := maxColor (adviceFirstFitColor T σ p)
  have hnum_le : numColors (adviceFirstFitColor T σ p) ≤ L :=
    numColors_le_maxColor (one_le_adviceFirstFitColor T σ p)
  have hlog_nonneg : 0 ≤ Real.logb 2 (k : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hk1)
  by_cases hL : L ≤ 2
  · have : (numColors (adviceFirstFitColor T σ p) : ℝ) ≤ 2 := by exact_mod_cast hnum_le.trans hL
    linarith
  · have hL3 : 3 ≤ L := by omega
    have hpow := (adviceFirstFit_counts_ge_pow L hL3 hT σ p pStar ⟨v, hv⟩).1
    have hpow_k : (2 : ℝ) ^ (L - 3 : ℕ) ≤ (k : ℝ) := by
      exact_mod_cast hpow.trans ((heededFaultyCount_le_errorCount T σ p pStar).trans hk)
    have hlog : ((L - 3 : ℕ) : ℝ) ≤ Real.logb 2 (k : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      simpa [Real.rpow_natCast] using hpow_k
    have hL_cast : ((L - 3 : ℕ) : ℝ) = (L : ℝ) - 3 := by
      rw [Nat.cast_sub hL3]; norm_num
    have hnum_cast : (numColors (adviceFirstFitColor T σ p) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast hnum_le
    linarith

/-- Theorem (`main.tex:349-356`, Part 3): independent of the number of errors, `AdviceFirstFit`
uses at most `log₂ n + 3 - log₂ 3` colors on any tree with `n` vertices. -/
theorem theorem_adviceFirstFit_trees_vertex_bound {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) :
    (numColors (adviceFirstFitColor T σ p) : ℝ) ≤
      Real.logb 2 (Fintype.card V : ℝ) + 3 - Real.logb 2 3 := by
  have : Nonempty V := hT.connected.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨v, hv⟩ := exists_eq_maxColor (adviceFirstFitColor T σ p)
  let L := maxColor (adviceFirstFitColor T σ p)
  have hnum_le : numColors (adviceFirstFitColor T σ p) ≤ L :=
    numColors_le_maxColor (one_le_adviceFirstFitColor T σ p)
  have hlog3_lt2 : Real.logb 2 3 < 2 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    norm_num
  by_cases hn1' : Fintype.card V = 1
  · have hnum1 : numColors (adviceFirstFitColor T σ p) ≤ 1 := by
      have := numColors_le_card (adviceFirstFitColor T σ p)
      omega
    have hnum_cast : (numColors (adviceFirstFitColor T σ p) : ℝ) ≤ 1 := by exact_mod_cast hnum1
    have hlogn : Real.logb 2 (Fintype.card V : ℝ) = 0 := by simp [hn1']
    linarith
  · have hn2 : 2 ≤ Fintype.card V := by omega
    by_cases hL : L ≤ 2
    · have hnum_cast : (numColors (adviceFirstFitColor T σ p) : ℝ) ≤ 2 := by
        exact_mod_cast hnum_le.trans hL
      have hlogn : (1 : ℝ) ≤ Real.logb 2 (Fintype.card V : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
        simpa using (show (2 : ℝ) ≤ (Fintype.card V : ℝ) by exact_mod_cast hn2)
      linarith
    · have hL3 : 3 ≤ L := by omega
      let pStar : T.Coloring (Fin 2) := hT.coloringTwo
      have h1 := adviceFirstFit_counts_ge_pow L hL3 hT σ p pStar ⟨v, hv⟩
      have h2 := adviceFirstFit_counts_ge_pow L hL3 hT σ p (flipTwoColoring pStar) ⟨v, hv⟩
      have hpart := heededFaulty_add_flip_add_ignored T σ p pStar
      have h3pow : 3 * 2 ^ (L - 3) ≤ Fintype.card V := by omega
      have h3pow_r : (3 : ℝ) * (2 : ℝ) ^ (L - 3 : ℕ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast h3pow
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h3pow_r
      rw [Real.logb_mul (by norm_num) (by positivity),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
      have hL_cast : ((L - 3 : ℕ) : ℝ) = (L : ℝ) - 3 := by
        rw [Nat.cast_sub hL3]; norm_num
      have hnum_cast : (numColors (adviceFirstFitColor T σ p) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast hnum_le
      linarith

/-- Numerical corollary (`main.tex:420`): `AdviceFirstFit` uses at most `log₂ n + 1.4151` colors
on any tree with `n` vertices. -/
theorem theorem_adviceFirstFit_trees_vertex_bound_num {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) :
    (numColors (adviceFirstFitColor T σ p) : ℝ) ≤
      Real.logb 2 (Fintype.card V : ℝ) + 14151 / 10000 := by
  have h1 := theorem_adviceFirstFit_trees_vertex_bound hT σ p
  have h2 := three_sub_logb_two_three_le
  linarith

/-- Combined statement of the `AdviceFirstFit` upper-bound theorem (`main.tex:349-356`). -/
theorem theorem_adviceFirstFit_trees {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2)
    (pStar : T.Coloring (Fin 2)) :
    (errorCount p pStar = 0 →
      (numColors (adviceFirstFitColor T σ p) : ℕ∞) = T.chromaticNumber) ∧
    (∀ k : ℕ, 1 ≤ k → errorCount p pStar ≤ k →
      (numColors (adviceFirstFitColor T σ p) : ℝ) ≤ Real.logb 2 (k : ℝ) + 3) ∧
    ((numColors (adviceFirstFitColor T σ p) : ℝ) ≤
      Real.logb 2 (Fintype.card V : ℝ) + 3 - Real.logb 2 3) :=
  ⟨theorem_adviceFirstFit_trees_consistent hT σ p pStar,
   fun _ hk1 hk => theorem_adviceFirstFit_trees_error_bound hT σ p pStar hk1 hk,
   theorem_adviceFirstFit_trees_vertex_bound hT σ p⟩

end Papers.arxiv_2405_18151

end
