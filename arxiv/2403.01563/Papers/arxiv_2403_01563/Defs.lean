module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Vojtěch Rödl, Marcelo Sales,
   "The $k$-representation number of the random graph", arXiv:2403.01563 (v1),
   https://arxiv.org/abs/2403.01563. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueCovering.Defs
public import PaperLib.Combinatorics.SimpleGraph.RandomGraph
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

import Mathlib.Data.Set.Card

/-!
# Shared Definitions and $k$-Cover Equivalence for `arXiv:2403.01563v1`

This module develops the core graph-theoretic carriers and Section 2 equivalence for *The
$k$-representation number of the random graph* (`arXiv:2403.01563v1`) under standard Lean axioms:

- Global constants `constC` ($c = \frac{1}{100 \log 2}$), `constA` ($A = 10^{-4} c$), interval
  relation `InPM` ($x = a \pm b$), fair probability `halfProb`, and identification of
  `SimpleGraph.binomialRandom (Fin n) halfProb` with `ProbabilityTheory.erdosRenyiMeasure`.
- Induced edge and degree counts (`inducedEdges`, `inducedDeg`).
- Set representations (`IsSetRepresentation`, `representationNumber`), $k$-representations
  (`IsKRepresentation`, `SetKRepresents`, `kRepresentationNumber`), multiset $k$-covers
  (`coverSubmultiset`, `pairCoverCount`, `IsKCover`, `kCoverNumber`), their exact duality
  (`kRepresentationNumber_eq_kCoverNumber`), and the $k = 1$ bridge to edge clique covers.
- Induced edge density Property $\mathscr{P}_1$ (`SatisfiesP1`).

## Main declarations

- `Papers.«arxiv-2403.01563».constC`, `Papers.«arxiv-2403.01563».constA`,
  `Papers.«arxiv-2403.01563».InPM`, `Papers.«arxiv-2403.01563».halfProb`,
  `Papers.«arxiv-2403.01563».binomialRandom_halfProb_real_apply`.
- `Papers.«arxiv-2403.01563».inducedEdges`, `Papers.«arxiv-2403.01563».inducedDeg`.
- `Papers.«arxiv-2403.01563».IsKRepresentation`,
  `Papers.«arxiv-2403.01563».kRepresentationNumber`,
  `Papers.«arxiv-2403.01563».IsKCover`, `Papers.«arxiv-2403.01563».kCoverNumber`,
  `Papers.«arxiv-2403.01563».kRepresentationNumber_eq_kCoverNumber`,
  `Papers.«arxiv-2403.01563».kCoverNumber_one_eq_nCliqueCoverNum`,
  `Papers.«arxiv-2403.01563».kCoverNumber_le_kCoverNumber_one_add`.
- `Papers.«arxiv-2403.01563».SatisfiesP1`.

## Source correspondence

- `Section1.tex` (lines 1–20): set representations,
  $k$-representations, $\theta(G)$, and $\theta_k(G)$.
- `Section2.tex`: `\label{def: k-cover}`,
  `\label{thm: equivalence}`, notation $\mathcal{C}(W)$, $e(W)$, $x = a \pm b$, $c$, $A$.
- `Section3.tex`: `\label{def: pseudoLB}`.
-/

public section

namespace Papers.arxiv_2403_01563

open Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped unitInterval

/-! ### 1. Constants, Interval Notation, and Random Graph Bridge -/

/-- The paper's absolute constant $c = \frac{1}{100 \log 2}$. -/
noncomputable def constC : ℝ := 1 / (100 * Real.log 2)

lemma constC_def : constC = 1 / (100 * Real.log 2) := by rfl

/-- The paper's absolute constant $A = 10^{-4} c$. -/
noncomputable def constA : ℝ := (10 : ℝ) ^ (-4 : ℤ) * constC

lemma constA_def : constA = (10 : ℝ) ^ (-4 : ℤ) * constC := by rfl

/-- `constC` is strictly positive. -/
theorem constC_pos : 0 < constC := by
  rw [constC_def]
  positivity

/-- `constC * Real.log 2 = 1 / 100`. -/
@[simp]
theorem constC_mul_log_two : constC * Real.log 2 = 1 / 100 := by
  rw [constC_def]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp

/-- `constA` equals `constC / 10000`. -/
theorem constA_eq_div : constA = constC / 10000 := by
  rw [constA_def]
  norm_num
  ring

/-- `constA` is strictly positive. -/
theorem constA_pos : 0 < constA := by
  rw [constA_eq_div]
  exact div_pos constC_pos (by norm_num)

/-- Two-sided interval relation `InPM x a b` meaning $a - b \le x \le a + b$ ($x = a \pm b$). -/
def InPM (x a b : ℝ) : Prop := a - b ≤ x ∧ x ≤ a + b

lemma inPM_def (x a b : ℝ) : InPM x a b = (a - b ≤ x ∧ x ≤ a + b) := by rfl

@[simp, grind =]
theorem inPM_iff {x a b : ℝ} : InPM x a b ↔ a - b ≤ x ∧ x ≤ a + b := by exact Iff.rfl

/-- `InPM x a b` is equivalent to `|x - a| ≤ b`. -/
theorem inPM_iff_abs_sub_le {x a b : ℝ} : InPM x a b ↔ |x - a| ≤ b := by
  rw [inPM_iff, abs_sub_le_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Monotonicity of `InPM` in the error radius. -/
theorem InPM.mono {x a b b' : ℝ} (h : InPM x a b) (hb : b ≤ b') : InPM x a b' := by
  rw [inPM_iff] at h ⊢
  exact ⟨by linarith, by linarith⟩

/-- Scaling `InPM` on the right by a non-negative factor `c ≥ 0`. -/
theorem InPM.mul_nonneg_right {x a b c : ℝ} (h : InPM x a b) (hc : 0 ≤ c) :
    InPM (x * c) (a * c) (b * c) := by
  rw [inPM_iff] at h ⊢
  exact ⟨by nlinarith, by nlinarith⟩

/-- Scaling `InPM` on the left by a non-negative factor `c ≥ 0`. -/
theorem InPM.mul_nonneg_left {x a b c : ℝ} (h : InPM x a b) (hc : 0 ≤ c) :
    InPM (c * x) (c * a) (c * b) := by
  rw [inPM_iff] at h ⊢
  exact ⟨by nlinarith, by nlinarith⟩

/-- The fair edge probability `1 / 2` in `unitInterval`. -/
noncomputable def halfProb : unitInterval := ⟨1 / 2, by norm_num⟩

@[simp]
theorem coe_halfProb : (halfProb : ℝ) = 1 / 2 := by rfl

@[simp]
theorem symm_halfProb : unitInterval.symm halfProb = halfProb := by
  ext
  change 1 - (halfProb : ℝ) = (halfProb : ℝ)
  rw [coe_halfProb]
  norm_num

/-- On `Fin n`, `SimpleGraph.binomialRandom (Fin n) halfProb` assigns uniform probability
`(Nat.card A : ℝ) / 2 ^ (n.choose 2)` to every event `A`. -/
theorem binomialRandom_halfProb_real_apply (n : ℕ) (A : Set (SimpleGraph (Fin n))) :
    (SimpleGraph.binomialRandom (Fin n) halfProb).real A =
      (Nat.card A : ℝ) / (2 : ℝ) ^ n.choose 2 := by
  classical
  have h1 : (ENNReal.ofNNReal (unitInterval.toNNReal halfProb)) = (2 : ENNReal)⁻¹ := by
    have hnn : unitInterval.toNNReal halfProb = (2 : NNReal)⁻¹ := by
      ext
      change (halfProb : ℝ) = ((2 : NNReal)⁻¹ : ℝ)
      rw [coe_halfProb]
      norm_num
    rw [hnn, ENNReal.coe_inv (by norm_num)]
    rfl
  have hsing : ∀ G : SimpleGraph (Fin n),
      SimpleGraph.binomialRandom (Fin n) halfProb {G} =
        ((2 : ENNReal) ^ n.choose 2)⁻¹ := by
    intro G
    rw [SimpleGraph.binomialRandom_singleton, symm_halfProb]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [h1, ← pow_add]
    have hle : G.edgeSet.ncard ≤ n.choose 2 := by
      have hcard_compl : (Sym2.diagSetᶜ : Set (Sym2 (Fin n))).ncard = n.choose 2 := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
          Sym2.card_diagSet_compl (α := Fin n), Fintype.card_fin]
      exact (Set.ncard_le_ncard G.edgeSet_subset_compl_diagSet (Set.toFinite _)).trans_eq
        hcard_compl
    rw [Nat.add_sub_of_le hle, ENNReal.inv_pow]
  let S : Finset (SimpleGraph (Fin n)) := A.toFinite.toFinset
  have hAS : A = ⋃ x ∈ S, ({x} : Set (SimpleGraph (Fin n))) := by
    ext x
    simp [S]
  have hmeas : SimpleGraph.binomialRandom (Fin n) halfProb A =
      S.card • ((2 : ENNReal) ^ n.choose 2)⁻¹ := by
    have hdisj : (S : Set (SimpleGraph (Fin n))).PairwiseDisjoint
        (fun x ↦ ({x} : Set (SimpleGraph (Fin n)))) :=
      fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
    have hm : ∀ s : Set (SimpleGraph (Fin n)), MeasurableSet s := fun s ↦ by
      change @MeasurableSet (SimpleGraph (Fin n)) (inferInstance) s
      rw [SimpleGraph.measurableSpace_simpleGraph_eq_top]
      trivial
    have hpart : SimpleGraph.binomialRandom (Fin n) halfProb A =
        ∑ x ∈ S, SimpleGraph.binomialRandom (Fin n) halfProb {x} := by
      rw [hAS]
      exact measure_biUnion_finset hdisj (fun x _ ↦ hm {x})
    rw [hpart]
    simp [hsing]
  rw [Measure.real, hmeas, ENNReal.toReal_nsmul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, nsmul_eq_mul, div_eq_mul_inv]
  have hcard : Nat.card A = S.card := by
    have hcoe : A = (S : Set (SimpleGraph (Fin n))) := (Set.Finite.coe_toFinset _).symm
    rw [hcoe, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hcard]

/-- Equivalence between `SimpleGraph.binomialRandom (Fin n) halfProb` and
`ProbabilityTheory.erdosRenyiMeasure (Fin n) halfProb` on real event probabilities. -/
theorem binomialRandom_halfProb_real_eq_erdosRenyiMeasure (n : ℕ)
    (A : Set (SimpleGraph (Fin n))) :
    (SimpleGraph.binomialRandom (Fin n) halfProb).real A =
      (ProbabilityTheory.erdosRenyiMeasure (Fin n) halfProb).real A := by
  rw [binomialRandom_halfProb_real_apply]
  have hhalf : halfProb = ⟨1 / 2, by norm_num⟩ := rfl
  rw [hhalf, ProbabilityTheory.erdosRenyiMeasure_half_real_set]

/-! ### 2. Induced Edges and Induced Degrees -/

/-- Number of edges $e(X)$ of `G` induced by a finite vertex subset `X : Finset V`. -/
noncomputable def inducedEdges {V : Type*} (G : SimpleGraph V) (X : Finset V) : ℕ :=
  Nat.card (G.induce (X : Set V)).edgeSet

lemma inducedEdges_def {V : Type*} (G : SimpleGraph V) (X : Finset V) :
    inducedEdges G X = Nat.card (G.induce (X : Set V)).edgeSet := by rfl

/-- Degree $|N_G(v) \cap X|$ of a vertex `v` into a finite vertex subset `X : Finset V`. -/
noncomputable def inducedDeg {V : Type*} (G : SimpleGraph V) (X : Finset V) (v : V) : ℕ :=
  Nat.card {u : V // u ∈ X ∧ G.Adj v u}

lemma inducedDeg_def {V : Type*} (G : SimpleGraph V) (X : Finset V) (v : V) :
    inducedDeg G X v = Nat.card {u : V // u ∈ X ∧ G.Adj v u} := by rfl

/-- `inducedDeg G X v` equals the cardinality of `X.filter (G.Adj v)`. -/
theorem inducedDeg_eq_card_filter {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (v : V) :
    inducedDeg G X v = (X.filter (G.Adj v)).card := by
  rw [inducedDeg_def, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun u ↦ ⟨u.1, Finset.mem_filter.mpr u.2⟩
      invFun := fun u ↦ ⟨u.1, Finset.mem_filter.mp u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- `inducedEdges G X` equals the cardinality of unordered edges inside `X`. -/
theorem inducedEdges_eq_card_filter_powersetCard {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) :
    inducedEdges G X =
      ((X.powersetCard 2).filter fun e ↦ ∀ u ∈ e, ∀ v ∈ e, u ≠ v → G.Adj u v).card := by
  rw [inducedEdges_def]
  let S := (X.powersetCard 2).filter fun e ↦ ∀ u ∈ e, ∀ v ∈ e, u ≠ v → G.Adj u v
  have hS : S.card = Nat.card S := (Nat.card_eq_finsetCard S).symm
  rw [hS]
  refine Nat.card_congr
    { toFun := fun e ↦ by
        rcases e with ⟨e, he⟩
        refine ⟨(e.map Subtype.val).toFinset, ?_⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hab : (a : V) ≠ b := fun h ↦ G.ne_of_adj he h
          have hmap : Sym2.map Subtype.val s(a, b) = s((a : V), (b : V)) := rfl
          rw [hmap, Sym2.toFinset_mk_eq, Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨?_, Finset.card_pair hab⟩, ?_⟩
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Subtype.prop _
          · intro u hu v hv huv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact (huv rfl).elim
            · exact he
            · exact he.symm
            · exact (huv rfl).elim
      invFun := fun s ↦ by
        rcases s with ⟨s, hs⟩
        have hmem : ∀ x, x ∈ s → x ∈ X := fun x hx ↦
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).1 hx
        have hadj : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y :=
          (Finset.mem_filter.mp hs).2
        have hex : ∃ p : V × V, p.1 ≠ p.2 ∧ s = {p.1, p.2} := by
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
          exact ⟨(u, v), huv, rfl⟩
        let p := Classical.choose hex
        have hp : p.1 ≠ p.2 ∧ s = {p.1, p.2} := Classical.choose_spec hex
        have hp1 : p.1 ∈ X := hmem p.1 (by rw [hp.2]; simp)
        have hp2 : p.2 ∈ X := hmem p.2 (by rw [hp.2]; simp)
        refine ⟨s(⟨p.1, hp1⟩, ⟨p.2, hp2⟩), ?_⟩
        exact hadj p.1 (by rw [hp.2]; simp) p.2 (by rw [hp.2]; simp) hp.1
      left_inv := fun ⟨e, he⟩ ↦ by
        induction e using Sym2.ind with
        | _ a b =>
          apply Subtype.ext
          dsimp only
          generalize_proofs hp1
          have hmap : Sym2.map Subtype.val s(a, b) = s((a : V), (b : V)) := rfl
          have hpair : s((a : V), (b : V)).toFinset = {(a : V), (b : V)} :=
            Sym2.toFinset_mk_eq
          have hp := Classical.choose_spec hp1
          set p := Classical.choose hp1
          have hmem : ∀ z : V, z ∈ ({p.1, p.2} : Finset V) ↔ z = a ∨ z = b := by
            intro z
            rw [← hp.2, hmap, hpair]
            simp
          have hu := (hmem p.1).mp (by simp)
          have hv := (hmem p.2).mp (by simp)
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · exfalso; exact hp.1 (hu.trans hv.symm)
          · apply Sym2.eq_iff.mpr; left; exact ⟨Subtype.ext hu, Subtype.ext hv⟩
          · apply Sym2.eq_iff.mpr; right; exact ⟨Subtype.ext hu, Subtype.ext hv⟩
          · exfalso; exact hp.1 (hu.trans hv.symm)
      right_inv := fun ⟨s, hs⟩ ↦ by
        apply Subtype.ext
        dsimp only
        generalize_proofs hp1
        have hp := Classical.choose_spec hp1
        ext z
        simp only [Sym2.mem_toFinset, Sym2.mem_map, Subtype.exists]
        conv_rhs => rw [hp.2]
        constructor
        · rintro ⟨w, hw, hw2, rfl⟩
          simp only [Sym2.mem_iff, Subtype.mk.injEq] at hw2
          rcases hw2 with h | h <;> simp [h]
        · intro hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact ⟨_, ‹_›, Sym2.mem_mk_left _ _, rfl⟩
          · exact ⟨_, ‹_›, Sym2.mem_mk_right _ _, rfl⟩ }

@[simp]
theorem inducedEdges_empty {V : Type*} (G : SimpleGraph V) : inducedEdges G ∅ = 0 := by
  classical
  rw [inducedEdges_eq_card_filter_powersetCard]
  simp

theorem inducedEdges_le_choose_two {V : Type*} (G : SimpleGraph V) (X : Finset V) :
    inducedEdges G X ≤ X.card.choose 2 := by
  classical
  rw [inducedEdges_eq_card_filter_powersetCard]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem inducedEdges_eq_zero_of_card_le_one {V : Type*} (G : SimpleGraph V) {X : Finset V}
    (hX : X.card ≤ 1) : inducedEdges G X = 0 := by
  have h0 : X.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
  exact Nat.eq_zero_of_le_zero ((inducedEdges_le_choose_two G X).trans h0.le)

theorem inducedEdges_pair {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : u ≠ v) :
    inducedEdges G {u, v} = if G.Adj u v then 1 else 0 := by
  rw [inducedEdges_eq_card_filter_powersetCard]
  have hp : ({u, v} : Finset V).powersetCard 2 = {{u, v}} := by
    ext s
    rw [Finset.mem_powersetCard, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hc⟩
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hc, Finset.card_pair huv])
    · rintro rfl
      exact ⟨Finset.Subset.refl _, Finset.card_pair huv⟩
  rw [hp]
  split_ifs with h
  · rw [Finset.filter_singleton, ite_eq_left_iff.mpr]
    · simp
    · intro hn
      refine (hn fun a ha b hb hab ↦ ?_).elim
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact h
      · exact h.symm
      · exact (hab rfl).elim
  · rw [Finset.filter_singleton, ite_eq_right_iff.mpr]
    · simp
    · intro hall
      exact (h (hall u (by simp) v (by simp) huv)).elim

theorem inducedEdges_univ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    inducedEdges G Finset.univ = G.edgeFinset.card := by
  rw [inducedEdges_def]
  have heq : Nat.card (G.induce ((Finset.univ : Finset V) : Set V)).edgeSet =
      Nat.card G.edgeSet := by
    refine Nat.card_congr
      { toFun := fun ⟨e, he⟩ ↦ ⟨e.map Subtype.val, by
          induction e using Sym2.ind with
          | _ a b => exact he⟩
        invFun := fun ⟨e, he⟩ ↦ ⟨e.map (fun v ↦ ⟨v, Finset.mem_univ v⟩), by
          induction e using Sym2.ind with
          | _ a b => exact he⟩
        left_inv := fun ⟨e, _⟩ ↦ by
          apply Subtype.ext; simp [Sym2.map_map]
        right_inv := fun ⟨e, _⟩ ↦ by
          apply Subtype.ext; simp [Sym2.map_map] }
  rw [heq, ← SimpleGraph.coe_edgeFinset G, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-! ### 3. Set Representations, $k$-Representations, and $k$-Covers -/

/-- A set representation ($k = 1$) of `G` by subsets `(F v)_{v ∈ V}` of `S`. -/
def IsSetRepresentation {V S : Type*} (G : SimpleGraph V) (F : V → Set S) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ((F u ∩ F v).Nonempty ↔ G.Adj u v)

lemma isSetRepresentation_def {V S : Type*} (G : SimpleGraph V) (F : V → Set S) :
    IsSetRepresentation G F = ∀ ⦃u v : V⦄, u ≠ v → ((F u ∩ F v).Nonempty ↔ G.Adj u v) := by rfl

@[simp, grind =]
theorem isSetRepresentation_iff {V S : Type*} {G : SimpleGraph V} {F : V → Set S} :
    IsSetRepresentation G F ↔ ∀ ⦃u v : V⦄, u ≠ v → ((F u ∩ F v).Nonempty ↔ G.Adj u v) := by
  exact Iff.rfl

/-- The representation number $\theta(G)$ of a simple graph `G`. -/
noncomputable def representationNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | ∃ F : V → Set (Fin m), IsSetRepresentation G F}

lemma representationNumber_def {V : Type*} (G : SimpleGraph V) :
    representationNumber G = sInf {m : ℕ | ∃ F : V → Set (Fin m), IsSetRepresentation G F} := by
  rfl

/-- A $k$-representation of `G` by subsets `(F v)_{v ∈ V}` of `S`. -/
def IsKRepresentation {V S : Type*} (G : SimpleGraph V) (k : ℕ) (F : V → Set S) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → (k ≤ (F u ∩ F v).ncard ↔ G.Adj u v)

lemma isKRepresentation_def {V S : Type*} (G : SimpleGraph V) (k : ℕ) (F : V → Set S) :
    IsKRepresentation G k F = ∀ ⦃u v : V⦄, u ≠ v → (k ≤ (F u ∩ F v).ncard ↔ G.Adj u v) := by rfl

@[simp, grind =]
theorem isKRepresentation_iff {V S : Type*} {G : SimpleGraph V} {k : ℕ} {F : V → Set S} :
    IsKRepresentation G k F ↔ ∀ ⦃u v : V⦄, u ≠ v → (k ≤ (F u ∩ F v).ncard ↔ G.Adj u v) := by
  exact Iff.rfl

/-- A ground type `S` $k$-represents `G` if `G` admits a $k$-representation into `S`. -/
def SetKRepresents {V : Type*} (G : SimpleGraph V) (k : ℕ) (S : Type*) : Prop :=
  ∃ F : V → Set S, IsKRepresentation G k F

lemma setKRepresents_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (S : Type*) :
    SetKRepresents G k S = ∃ F : V → Set S, IsKRepresentation G k F := by rfl

@[simp, grind =]
theorem setKRepresents_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {S : Type*} :
    SetKRepresents G k S ↔ ∃ F : V → Set S, IsKRepresentation G k F := by exact Iff.rfl

/-- Invariance of `SetKRepresents` under bijections of the finite ground set. -/
theorem setKRepresents_iff_fin {V : Type*} (G : SimpleGraph V) (k : ℕ) (S : Type*) [Finite S] :
    SetKRepresents G k S ↔ SetKRepresents G k (Fin (Nat.card S)) := by
  let e : S ≃ Fin (Nat.card S) := Finite.equivFin S
  rw [setKRepresents_iff, setKRepresents_iff]
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨fun v ↦ e '' F v, isKRepresentation_iff.mpr fun u v huv ↦ ?_⟩
    have himg : (e '' F u) ∩ (e '' F v) = e '' (F u ∩ F v) :=
      (Set.image_inter e.injective).symm
    rw [himg, Set.ncard_image_of_injective _ e.injective]
    exact isKRepresentation_iff.mp hF huv
  · rintro ⟨F, hF⟩
    refine ⟨fun v ↦ e.symm '' F v, isKRepresentation_iff.mpr fun u v huv ↦ ?_⟩
    have himg : (e.symm '' F u) ∩ (e.symm '' F v) = e.symm '' (F u ∩ F v) :=
      (Set.image_inter e.symm.injective).symm
    rw [himg, Set.ncard_image_of_injective _ e.symm.injective]
    exact isKRepresentation_iff.mp hF huv

/-- The $k$-representation number $\theta_k(G)$ of a simple graph `G`. -/
noncomputable def kRepresentationNumber {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ F : V → Set (Fin m), IsKRepresentation G k F}

lemma kRepresentationNumber_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    kRepresentationNumber G k =
      sInf {m : ℕ | ∃ F : V → Set (Fin m), IsKRepresentation G k F} := by rfl

/-- At $k = 1$, `IsKRepresentation` on a finite ground set coincides with `IsSetRepresentation`. -/
theorem isKRepresentation_one_iff_isSetRepresentation {V S : Type*} [Finite S]
    {G : SimpleGraph V} {F : V → Set S} :
    IsKRepresentation G 1 F ↔ IsSetRepresentation G F := by
  simp only [isKRepresentation_iff, isSetRepresentation_iff]
  refine forall₂_congr fun u v ↦ imp_congr_right fun _ ↦ ?_
  rw [Nat.one_le_iff_ne_zero, ne_eq, Set.ncard_eq_zero (s := F u ∩ F v),
    Set.nonempty_iff_ne_empty]

/-- $\theta_1(G) = \theta(G)$. -/
@[simp]
theorem kRepresentationNumber_one {V : Type*} (G : SimpleGraph V) :
    kRepresentationNumber G 1 = representationNumber G := by
  simp only [kRepresentationNumber_def, representationNumber_def,
    isKRepresentation_one_iff_isSetRepresentation]

/-- Submultiset $\mathcal{C}(W)$ of members of `𝒞` containing `W`. -/
noncomputable def coverSubmultiset {V : Type*} (𝒞 : Multiset (Finset V))
    (W : Finset V) : Multiset (Finset V) := by
  classical exact 𝒞.filter fun C ↦ W ⊆ C

/-- Number of members of `𝒞` (counted with multiplicity) containing `W`. -/
theorem card_coverSubmultiset {V : Type*} [DecidableEq V] (𝒞 : Multiset (Finset V))
    (W : Finset V) :
    (coverSubmultiset 𝒞 W).card = (𝒞.filter fun C ↦ W ⊆ C).card := by
  dsimp [coverSubmultiset]
  convert rfl

/-- Number of members of `𝒞` (counted with multiplicity) containing both `u` and `v`. -/
noncomputable def pairCoverCount {V : Type*} (𝒞 : Multiset (Finset V)) (u v : V) : ℕ := by
  classical exact (𝒞.filter fun C ↦ u ∈ C ∧ v ∈ C).card

theorem pairCoverCount_eq_card_filter {V : Type*} [DecidableEq V] (𝒞 : Multiset (Finset V))
    (u v : V) :
    pairCoverCount 𝒞 u v = (𝒞.filter fun C ↦ u ∈ C ∧ v ∈ C).card := by
  dsimp [pairCoverCount]
  convert rfl

theorem pairCoverCount_eq_card_coverSubmultiset {V : Type*} [DecidableEq V]
    (𝒞 : Multiset (Finset V)) (u v : V) :
    pairCoverCount 𝒞 u v = (coverSubmultiset 𝒞 {u, v}).card := by
  rw [pairCoverCount_eq_card_filter, card_coverSubmultiset]
  rw [Multiset.filter_congr (p := fun C ↦ u ∈ C ∧ v ∈ C) (q := fun C ↦ {u, v} ⊆ C)
    fun C _ ↦ by simp [Finset.insert_subset_iff]]

@[simp]
theorem pairCoverCount_add {V : Type*} (𝒞 𝒟 : Multiset (Finset V)) (u v : V) :
    pairCoverCount (𝒞 + 𝒟) u v = pairCoverCount 𝒞 u v + pairCoverCount 𝒟 u v := by
  classical
  simp [pairCoverCount_eq_card_filter, Multiset.filter_add]

@[simp]
theorem pairCoverCount_nsmul {V : Type*} (k : ℕ) (𝒞 : Multiset (Finset V)) (u v : V) :
    pairCoverCount (k • 𝒞) u v = k * pairCoverCount 𝒞 u v := by
  classical
  simp [pairCoverCount_eq_card_filter, Multiset.filter_nsmul]

@[simp]
theorem pairCoverCount_singleton {V : Type*} [DecidableEq V] (C : Finset V) (u v : V) :
    pairCoverCount {C} u v = if u ∈ C ∧ v ∈ C then 1 else 0 := by
  rw [pairCoverCount_eq_card_filter, Multiset.filter_singleton]
  split_ifs <;> simp

/-- Definition 2.1 (`\label{def: k-cover}`): `𝒞` is a $k$-cover of `G` if every edge is covered at
least $k$ times and every non-edge is covered strictly fewer than $k$ times. -/
def IsKCover {V : Type*} (G : SimpleGraph V) (k : ℕ) (𝒞 : Multiset (Finset V)) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v →
    (G.Adj u v → k ≤ pairCoverCount 𝒞 u v) ∧ (¬ G.Adj u v → pairCoverCount 𝒞 u v < k)

lemma isKCover_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (𝒞 : Multiset (Finset V)) :
    IsKCover G k 𝒞 = ∀ ⦃u v : V⦄, u ≠ v →
      (G.Adj u v → k ≤ pairCoverCount 𝒞 u v) ∧ (¬ G.Adj u v → pairCoverCount 𝒞 u v < k) := by rfl

@[simp, grind =]
theorem isKCover_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {𝒞 : Multiset (Finset V)} :
    IsKCover G k 𝒞 ↔ ∀ ⦃u v : V⦄, u ≠ v →
      (G.Adj u v → k ≤ pairCoverCount 𝒞 u v) ∧ (¬ G.Adj u v → pairCoverCount 𝒞 u v < k) := by
  exact Iff.rfl

/-- Characterization of `IsKCover` as `k ≤ pairCoverCount 𝒞 u v ↔ G.Adj u v` for `u ≠ v`. -/
theorem isKCover_iff_le_iff_adj {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {𝒞 : Multiset (Finset V)} :
    IsKCover G k 𝒞 ↔ ∀ ⦃u v : V⦄, u ≠ v → (k ≤ pairCoverCount 𝒞 u v ↔ G.Adj u v) := by
  rw [isKCover_iff]
  refine forall₂_congr fun u v ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun hle ↦ by_contra fun hn ↦ not_lt_of_ge hle (h2 hn), h1⟩
  · intro hiff
    exact ⟨hiff.mpr, fun hn ↦ Nat.lt_of_not_ge (hn ∘ hiff.mp)⟩

/-- The $k$-covering number $\Phi_k(G)$ (`\label{def: k-cover}`). -/
noncomputable def kCoverNumber {V : Type*} (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ 𝒞 : Multiset (Finset V), 𝒞.card = m ∧ IsKCover G k 𝒞}

lemma kCoverNumber_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    kCoverNumber G k = sInf {m : ℕ | ∃ 𝒞 : Multiset (Finset V), 𝒞.card = m ∧ IsKCover G k 𝒞} := by
  rfl

/-- Every finite graph admits a $k$-cover whenever $1 \le k$ (e.g., $k$ copies of each edge). -/
theorem exists_isKCover_of_one_le {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) : ∃ 𝒞 : Multiset (Finset V), IsKCover G k 𝒞 := by
  classical
  cases nonempty_fintype V
  let E : Finset (Finset V) :=
    (Finset.univ.powersetCard 2).filter fun e ↦ ∀ u ∈ e, ∀ v ∈ e, u ≠ v → G.Adj u v
  refine ⟨k • E.val, ?_⟩
  rw [isKCover_iff]
  intro u v huv
  have hcnt : pairCoverCount (k • E.val) u v = if G.Adj u v then k else 0 := by
    rw [pairCoverCount_nsmul, pairCoverCount_eq_card_filter]
    have hsub : (E.filter fun C ↦ u ∈ C ∧ v ∈ C) = if G.Adj u v then {{u, v}} else ∅ := by
      ext C
      simp only [E, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      split_ifs with hadj
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hc, _⟩, hu, hv⟩
          exact (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩)
            (by rw [hc, Finset.card_pair huv])).symm
        · rintro rfl
          refine ⟨⟨Finset.card_pair huv, fun a ha b hb hab ↦ ?_⟩, by simp, by simp⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · exact hadj
          · exact hadj.symm
          · exact (hab rfl).elim
      · simp only [Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, hall⟩, hu, hv⟩
        exact hadj (hall u hu v hv huv)
    change k * (E.filter fun C ↦ u ∈ C ∧ v ∈ C).card = if G.Adj u v then k else 0
    rw [hsub]
    split_ifs <;> simp
  rw [hcnt]
  exact ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]; omega⟩

/-- Nonemptiness of the $k$-cover cardinality set for $1 \le k$. -/
theorem nonempty_setOf_isKCover {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) : {m : ℕ | ∃ 𝒞 : Multiset (Finset V), 𝒞.card = m ∧ IsKCover G k 𝒞}.Nonempty := by
  obtain ⟨𝒞, h𝒞⟩ := exists_isKCover_of_one_le G hk
  exact ⟨𝒞.card, 𝒞, rfl, h𝒞⟩

/-- Upper bound `kCoverNumber G k ≤ 𝒞.card` for any $k$-cover `𝒞`. -/
theorem IsKCover.kCoverNumber_le {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {𝒞 : Multiset (Finset V)} (h𝒞 : IsKCover G k 𝒞) : kCoverNumber G k ≤ 𝒞.card := by
  rw [kCoverNumber_def]
  exact Nat.sInf_le ⟨𝒞, rfl, h𝒞⟩

/-- Attainment of `kCoverNumber G k` when $1 \le k$. -/
theorem exists_card_eq_kCoverNumber {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) : ∃ 𝒞 : Multiset (Finset V), 𝒞.card = kCoverNumber G k ∧ IsKCover G k 𝒞 := by
  rw [kCoverNumber_def]
  exact Nat.sInf_mem (nonempty_setOf_isKCover G hk)

/-- Exact correspondence at fixed cardinality `m` between $k$-representations on `Fin m` and
$k$-covers of cardinality `m` (`Section2.tex:16-33`). -/
theorem exists_isKRepresentation_iff_exists_isKCover {V : Type*} [Finite V]
    (G : SimpleGraph V) (k m : ℕ) :
    (∃ F : V → Set (Fin m), IsKRepresentation G k F) ↔
      (∃ 𝒞 : Multiset (Finset V), 𝒞.card = m ∧ IsKCover G k 𝒞) := by
  classical
  have hmap_cnt : ∀ (C : Fin m → Finset V) (u v : V),
      pairCoverCount ((Finset.univ : Finset (Fin m)).val.map C) u v =
        ({i : Fin m | u ∈ C i} ∩ {i : Fin m | v ∈ C i}).ncard := by
    intro C u v
    rw [pairCoverCount_eq_card_filter, Multiset.filter_map]
    simp only [Multiset.card_map]
    change (Finset.univ.filter fun i : Fin m ↦ u ∈ C i ∧ v ∈ C i).card = _
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  constructor
  · rintro ⟨F, hF⟩
    let C : Fin m → Finset V := fun i ↦ Set.Finite.toFinset (Set.toFinite {v : V | i ∈ F v})
    refine ⟨(Finset.univ : Finset (Fin m)).val.map C, by simp,
      isKCover_iff_le_iff_adj.mpr fun u v huv ↦ ?_⟩
    rw [hmap_cnt C u v]
    have hset : ∀ w : V, {i : Fin m | w ∈ C i} = F w := fun w ↦ by
      ext i; simp [C]
    rw [hset u, hset v]
    exact isKRepresentation_iff.mp hF huv
  · rintro ⟨𝒞, hcard, h𝒞⟩
    induction 𝒞 using Quotient.inductionOn with
    | _ L =>
      have hlen : L.length = m := hcard
      let C : Fin m → Finset V := fun i ↦ L[i.1]'(by rw [hlen]; exact i.2)
      have h𝒞eq : Quotient.mk'' L = (Finset.univ : Finset (Fin m)).val.map C := by
        have hL : L = List.ofFn C :=
          List.ext_getElem (by simp [hlen]) (fun i hi _ ↦ by simp [C])
        change Multiset.ofList L = (Finset.univ : Finset (Fin m)).val.map C
        rw [hL, Fin.univ_val_map]
      refine ⟨fun v ↦ {i : Fin m | v ∈ C i}, isKRepresentation_iff.mpr fun u v huv ↦ ?_⟩
      rw [← hmap_cnt C u v, ← h𝒞eq]
      exact (isKCover_iff_le_iff_adj.mp h𝒞) huv

/-- Fact 2.2 (`\label{thm: equivalence}`): For any finite graph `G`, $\theta_k(G) = \Phi_k(G)$. -/
theorem kRepresentationNumber_eq_kCoverNumber {V : Type*} [Finite V] (G : SimpleGraph V)
    (k : ℕ) : kRepresentationNumber G k = kCoverNumber G k := by
  simp only [kRepresentationNumber_def, kCoverNumber_def,
    exists_isKRepresentation_iff_exists_isKCover]

/-- An $n$-clique cover of `G` is a finite set of cliques covering every $n$-clique of `G`. -/
def IsNCliqueCover {V : Type*} (G : SimpleGraph V) (n : ℕ) (𝒟 : Finset (Finset V)) : Prop :=
  (∀ C ∈ 𝒟, ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) ∧
    ∀ K : Finset V, G.IsNClique n K → ∃ C ∈ 𝒟, K ⊆ C

private lemma isNCliqueCover_iff {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {𝒟 : Finset (Finset V)} :
    IsNCliqueCover G n 𝒟 ↔
      (∀ C ∈ 𝒟, ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v) ∧
        ∀ K : Finset V, G.IsNClique n K → ∃ C ∈ 𝒟, K ⊆ C :=
  Iff.rfl

/-- The $n$-clique covering number of `G`. -/
noncomputable def nCliqueCoverNum {V : Type*} (G : SimpleGraph V) (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ 𝒟 : Finset (Finset V), IsNCliqueCover G n 𝒟 ∧ 𝒟.card = m}

private lemma IsNCliqueCover.nCliqueCoverNum_le {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {𝒟 : Finset (Finset V)} (h𝒟 : IsNCliqueCover G n 𝒟) : nCliqueCoverNum G n ≤ 𝒟.card :=
  Nat.sInf_le ⟨𝒟, h𝒟, rfl⟩

private lemma exists_isNCliqueCover_card_eq {V : Type*} [Finite V] (G : SimpleGraph V) (n : ℕ) :
    ∃ 𝒟 : Finset (Finset V), IsNCliqueCover G n 𝒟 ∧ 𝒟.card = nCliqueCoverNum G n := by
  classical
  cases nonempty_fintype V
  let 𝒟₀ : Finset (Finset V) := Finset.univ.filter fun K : Finset V ↦ G.IsNClique n K
  have h𝒟₀ : IsNCliqueCover G n 𝒟₀ := by
    refine ⟨fun C hC u hu v hv huv ↦ ?_,
      fun K hK ↦ ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩, Finset.Subset.refl K⟩⟩
    exact ((Finset.mem_filter.mp hC).2).1 hu hv huv
  exact Nat.sInf_mem
    (s := {m : ℕ | ∃ 𝒟 : Finset (Finset V), IsNCliqueCover G n 𝒟 ∧ 𝒟.card = m})
    ⟨𝒟₀.card, 𝒟₀, h𝒟₀, rfl⟩

/-- At $k = 1$, $\Phi_1(G)$ equals the edge clique covering number `nCliqueCoverNum G 2`
(`Section2.tex:10`: $\Phi_1(G) = cc(G)$). -/
theorem kCoverNumber_one_eq_nCliqueCoverNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    kCoverNumber G 1 = nCliqueCoverNum G 2 := by
  classical
  apply le_antisymm
  · obtain ⟨𝒟, h𝒟, hcard⟩ := exists_isNCliqueCover_card_eq G 2
    have hcov : IsKCover G 1 𝒟.val := by
      rw [isKCover_iff]
      intro u v huv
      rw [isNCliqueCover_iff] at h𝒟
      constructor
      · intro hadj
        have h2 : G.IsNClique 2 {u, v} := by
          rw [SimpleGraph.isNClique_iff, Finset.card_pair huv]
          refine ⟨fun a ha b hb hab ↦ ?_, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hab rfl).elim
          · exact hadj
          · exact hadj.symm
          · exact (hab rfl).elim
        obtain ⟨C, hC, hsub⟩ := h𝒟.2 {u, v} h2
        rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
        rw [pairCoverCount_eq_card_filter, Nat.one_le_iff_ne_zero]
        intro hzero
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil] at hzero
        exact hzero C hC hsub
      · intro hnadj
        rw [Nat.lt_one_iff, pairCoverCount_eq_card_filter, Multiset.card_eq_zero,
          Multiset.filter_eq_nil]
        intro C hC ⟨hu, hv⟩
        exact hnadj (h𝒟.1 C hC u hu v hv huv)
    exact (hcov.kCoverNumber_le).trans (by simp [hcard])
  · obtain ⟨𝒞, hcard, h𝒞⟩ := exists_card_eq_kCoverNumber G le_rfl
    let 𝒟 : Finset (Finset V) := 𝒞.toFinset
    have hN : IsNCliqueCover G 2 𝒟 := by
      rw [isNCliqueCover_iff]
      refine ⟨fun C hC a ha b hb hab ↦ ?_, fun K hK ↦ ?_⟩
      · rw [Multiset.mem_toFinset] at hC
        by_contra hnadj
        have hlt := ((isKCover_iff.mp h𝒞) hab).2 hnadj
        rw [Nat.lt_one_iff, pairCoverCount_eq_card_filter, Multiset.card_eq_zero,
          Multiset.filter_eq_nil] at hlt
        exact hlt C hC ⟨ha, hb⟩
      · rw [SimpleGraph.isNClique_iff] at hK
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hK.2
        have hadj : G.Adj u v := hK.1 (by simp) (by simp) huv
        have hge := ((isKCover_iff.mp h𝒞) huv).1 hadj
        rw [pairCoverCount_eq_card_filter] at hge
        have hpos : 0 < (Multiset.filter (fun C ↦ u ∈ C ∧ v ∈ C) 𝒞).card := by omega
        obtain ⟨C, hC⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
        rw [Multiset.mem_filter] at hC
        exact ⟨C, Multiset.mem_toFinset.mpr hC.1,
          Finset.insert_subset_iff.mpr ⟨hC.2.1, Finset.singleton_subset_iff.mpr hC.2.2⟩⟩
    calc nCliqueCoverNum G 2 ≤ 𝒟.card := hN.nCliqueCoverNum_le
      _ ≤ 𝒞.card := Multiset.toFinset_card_le 𝒞
      _ = kCoverNumber G 1 := hcard

/-- Adding $k - 1$ copies of `Finset.univ` to a $1$-cover yields a $k$-cover (`Section2.tex:34`),
so $\Phi_k(G) \le \Phi_1(G) + (k - 1)$ for $1 \le k$. -/
theorem kCoverNumber_le_kCoverNumber_one_add {V : Type*} [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : 1 ≤ k) : kCoverNumber G k ≤ kCoverNumber G 1 + (k - 1) := by
  classical
  cases nonempty_fintype V
  obtain ⟨𝒞, hcard, h𝒞⟩ := exists_card_eq_kCoverNumber G le_rfl
  let 𝒞' : Multiset (Finset V) := 𝒞 + (k - 1) • ({Finset.univ} : Multiset (Finset V))
  have hcov : IsKCover G k 𝒞' := by
    rw [isKCover_iff]
    intro u v huv
    have hcnt : pairCoverCount 𝒞' u v = pairCoverCount 𝒞 u v + (k - 1) := by
      simp [𝒞']
    rw [hcnt]
    have h1 := (isKCover_iff.mp h𝒞) huv
    exact ⟨fun hadj ↦ by have := h1.1 hadj; omega, fun hnadj ↦ by have := h1.2 hnadj; omega⟩
  calc kCoverNumber G k ≤ 𝒞'.card := hcov.kCoverNumber_le
    _ = kCoverNumber G 1 + (k - 1) := by simp [𝒞', hcard]

/-! ### 4. Property $\mathscr{P}_1$ -/

/-- Definition 3.1 (`\label{def: pseudoLB}`): Property $\mathscr{P}_1$ on an $n$-vertex graph. -/
def SatisfiesP1 {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ X : Finset V,
    InPM (inducedEdges G X : ℝ)
      ((1 / 2 : ℝ) * (X.card.choose 2 : ℝ))
      (2 * Real.sqrt (Real.log (Fintype.card V) / (X.card : ℝ)) * (X.card.choose 2 : ℝ))

lemma satisfiesP1_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    SatisfiesP1 G = ∀ X : Finset V,
      InPM (inducedEdges G X : ℝ)
        ((1 / 2 : ℝ) * (X.card.choose 2 : ℝ))
        (2 * Real.sqrt (Real.log (Fintype.card V) / (X.card : ℝ)) * (X.card.choose 2 : ℝ)) := by
  rfl

@[simp, grind =]
theorem satisfiesP1_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    SatisfiesP1 G ↔ ∀ X : Finset V,
      InPM (inducedEdges G X : ℝ)
        ((1 / 2 : ℝ) * (X.card.choose 2 : ℝ))
        (2 * Real.sqrt (Real.log (Fintype.card V) / (X.card : ℝ)) * (X.card.choose 2 : ℝ)) := by
  exact Iff.rfl

end Papers.arxiv_2403_01563
