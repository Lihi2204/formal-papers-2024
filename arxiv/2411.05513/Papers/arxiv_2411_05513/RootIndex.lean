module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Brezovnik, Matthias Dehmer, Niko
   Tratnik, Petra Žigert Pleteršek, "On the Wiener-like root-indices of graphs",
   arXiv:2411.05513v1, https://arxiv.org/abs/2411.05513v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Topology.Basic
public import Papers.arxiv_2411_05513.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Roots of Modified Degree-Distance-Based Polynomials

Formalizes the modified graph polynomials $Q^*(x) = 1 - Q(x)$, the existence and uniqueness of
their positive root in $(0, 1]$, the four Wiener-like root-indices $\delta(H^*(G, x))$,
$\delta(H_e^*(G, x))$, $\delta(Sc^*(G, x))$, and $\delta(Gut^*(G, x))$, the characterization of
graphs attaining root-index $1$, general geometric-series lower bounds in terms of maximum
coefficients, and the convergence criterion to $0$ for polynomial-growth sequences.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2411_05513

open SimpleGraph Polynomial

/-! ### Modified polynomials and validity predicate -/

/-- The modified polynomial $Q^*(x) = 1 - Q(x)$ associated with a real polynomial $Q$. -/
noncomputable def modifiedPoly (Q : Polynomial ℝ) : Polynomial ℝ :=
  1 - Q

/-- Definitional unfolding of `modifiedPoly`. -/
theorem modifiedPoly_def (Q : Polynomial ℝ) : modifiedPoly Q = 1 - Q := by
  rfl

/-- Evaluation of the modified polynomial `modifiedPoly Q` at `x`. -/
@[simp] theorem modifiedPoly_eval (Q : Polynomial ℝ) (x : ℝ) :
    (modifiedPoly Q).eval x = 1 - Q.eval x := by
  rw [modifiedPoly_def, Polynomial.eval_sub, Polynomial.eval_one]

/-- Structural hypotheses ensuring that `1 - Q` has a unique positive root in `(0, 1]`:
zero constant term, nonnegative coefficients, and value at `1` at least `1`. -/
def HasPositiveRootPoly (Q : Polynomial ℝ) : Prop :=
  Q.coeff 0 = 0 ∧ (∀ k, 0 ≤ Q.coeff k) ∧ 1 ≤ Q.eval 1

/-- Characterization of `HasPositiveRootPoly`. -/
theorem hasPositiveRootPoly_iff (Q : Polynomial ℝ) :
    HasPositiveRootPoly Q ↔ Q.coeff 0 = 0 ∧ (∀ k, 0 ≤ Q.coeff k) ∧ 1 ≤ Q.eval 1 := by
  rfl

/-! ### Existence and uniqueness of the positive root in `(0, 1]` -/

private lemma support_nonempty_of_hasPositiveRootPoly {Q : Polynomial ℝ}
    (hQ : HasPositiveRootPoly Q) : Q.support.Nonempty := by
  rcases hQ with ⟨_, _, h1⟩
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hQ0 : Q = 0 := Polynomial.support_eq_empty.mp h
  rw [hQ0, Polynomial.eval_zero] at h1
  linarith

private lemma eval_strictMonoOn_nonneg {Q : Polynomial ℝ} (hQ : HasPositiveRootPoly Q)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : Q.eval x < Q.eval y := by
  have hsupp := support_nonempty_of_hasPositiveRootPoly hQ
  rcases hQ with ⟨h0, hnonneg, _⟩
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  refine Finset.sum_lt_sum_of_nonempty hsupp fun i hi ↦ ?_
  have hne : Q.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
  have hpos : 0 < Q.coeff i := lt_of_le_of_ne (hnonneg i) hne.symm
  have hi0 : i ≠ 0 := by
    intro heq
    subst heq
    exact hne h0
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx hi0) hpos

/-- Any polynomial `Q` satisfying `HasPositiveRootPoly Q` yields a unique positive real root of
`modifiedPoly Q`. -/
theorem existsUnique_pos_root_modifiedPoly {Q : Polynomial ℝ} (hQ : HasPositiveRootPoly Q) :
    ∃! δ : ℝ, 0 < δ ∧ (modifiedPoly Q).eval δ = 0 := by
  have h0 : Q.eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact hQ.1
  have h1 : 1 ≤ Q.eval 1 := hQ.2.2
  have hcont : ContinuousOn (fun x : ℝ ↦ Q.eval x) (Set.Icc 0 1) := Q.continuous.continuousOn
  have hmem : (1 : ℝ) ∈ Set.Icc (Q.eval 0) (Q.eval 1) := by
    rw [h0]
    exact ⟨by norm_num, h1⟩
  obtain ⟨δ, hδIcc, hδval⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  dsimp only at hδval
  have hδpos : 0 < δ := by
    refine lt_of_le_of_ne hδIcc.1 ?_
    intro heq
    rw [← heq, h0] at hδval
    norm_num at hδval
  refine ⟨δ, ⟨hδpos, ?_⟩, ?_⟩
  · rw [modifiedPoly_eval, hδval, sub_self]
  · rintro y ⟨hypos, hyroot⟩
    rw [modifiedPoly_eval, sub_eq_zero] at hyroot
    rcases lt_trichotomy y δ with hlt | heq | hgt
    · have := eval_strictMonoOn_nonneg hQ hypos.le hlt
      linarith
    · exact heq
    · have := eval_strictMonoOn_nonneg hQ hδpos.le hgt
      linarith

/-- Any positive root `δ` of `modifiedPoly Q` lies in `(0, 1]`, and `δ = 1` holds if and only
if `Q.eval 1 = 1`. -/
theorem pos_root_mem_Ioc_and_eq_one_iff {Q : Polynomial ℝ} (hQ : HasPositiveRootPoly Q)
    {δ : ℝ} (hpos : 0 < δ) (hroot : (modifiedPoly Q).eval δ = 0) :
    δ ∈ Set.Ioc (0 : ℝ) 1 ∧ (δ = 1 ↔ Q.eval 1 = 1) := by
  rw [modifiedPoly_eval, sub_eq_zero] at hroot
  have hle : δ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have := eval_strictMonoOn_nonneg hQ zero_le_one hgt
    linarith [hQ.2.2]
  refine ⟨⟨hpos, hle⟩, ?_⟩
  constructor
  · intro heq
    rw [heq] at hroot
    exact hroot.symm
  · intro h1
    by_contra hne
    have hlt : δ < 1 := lt_of_le_of_ne hle hne
    have := eval_strictMonoOn_nonneg hQ hpos.le hlt
    linarith

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℝ k) f s

private lemma eval_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- For a polynomial $Q(x) = \sum_{i=1}^n q_i x^i$ with nonnegative coefficients summing to at
least $1$, the modified polynomial $1 - Q(x)$ has a unique positive root $\delta$, which lies in
$(0, 1]$ and satisfies $\delta = 1 \iff \sum_{i=1}^n q_i = 1$. -/
theorem lemma_main_le {n : ℕ} {q : ℕ → ℝ} (hq : ∀ i ∈ Finset.Icc 1 n, 0 ≤ q i)
    (hsum : 1 ≤ ∑ i ∈ Finset.Icc 1 n, q i) :
    let Q : Polynomial ℝ := ∑ i ∈ Finset.Icc 1 n, q i • Polynomial.X ^ i
    (∃! δ : ℝ, 0 < δ ∧ (modifiedPoly Q).eval δ = 0) ∧
      ∀ δ : ℝ, 0 < δ → (modifiedPoly Q).eval δ = 0 →
        δ ∈ Set.Ioc (0 : ℝ) 1 ∧ (δ = 1 ↔ ∑ i ∈ Finset.Icc 1 n, q i = 1) := by
  intro Q
  have hQeval1 : Q.eval 1 = ∑ i ∈ Finset.Icc 1 n, q i := by
    change (∑ i ∈ Finset.Icc 1 n, q i • (Polynomial.X : Polynomial ℝ) ^ i).eval 1 = _
    rw [eval_finset_sum_real]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Polynomial.eval_smul]
  have hQcoeff : ∀ k, Q.coeff k = if k ∈ Finset.Icc 1 n then q k else 0 := by
    intro k
    change (∑ i ∈ Finset.Icc 1 n, q i • (Polynomial.X : Polynomial ℝ) ^ i).coeff k = _
    rw [coeff_finset_sum]
    split_ifs with hk
    · rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [Polynomial.coeff_X_pow, Ne.symm hik]
      · intro h
        exact absurd hk h
    · refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : i ≠ k := fun h ↦ hk (h ▸ hi)
      simp [Polynomial.coeff_X_pow, Ne.symm hik]
  have hQ : HasPositiveRootPoly Q := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hQcoeff 0]
      simp
    · intro k
      rw [hQcoeff k]
      split_ifs with hk
      · exact hq k hk
      · exact le_rfl
    · rw [hQeval1]
      exact hsum
  refine ⟨existsUnique_pos_root_modifiedPoly hQ, ?_⟩
  intro δ hpos hroot
  have h := pos_root_mem_Ioc_and_eq_one_iff hQ hpos hroot
  rwa [hQeval1] at h

/-! ### Root-index definition and API -/

/-- The unique positive root $\delta(Q^*)$ of $Q^*(x) = 1 - Q(x)$ when `HasPositiveRootPoly Q`,
and `0` otherwise. -/
noncomputable def rootIndex (Q : Polynomial ℝ) : ℝ :=
  let _ := Classical.propDecidable (HasPositiveRootPoly Q)
  if h : HasPositiveRootPoly Q then (existsUnique_pos_root_modifiedPoly h).exists.choose else 0

/-- The root-index of a valid polynomial is strictly positive. -/
theorem rootIndex_pos {Q : Polynomial ℝ} (hQ : HasPositiveRootPoly Q) : 0 < rootIndex Q := by
  rw [rootIndex]
  split_ifs
  exact (existsUnique_pos_root_modifiedPoly hQ).exists.choose_spec.1

/-- The root-index of a valid polynomial is a root of `modifiedPoly Q`. -/
theorem modifiedPoly_eval_rootIndex {Q : Polynomial ℝ} (hQ : HasPositiveRootPoly Q) :
    (modifiedPoly Q).eval (rootIndex Q) = 0 := by
  rw [rootIndex]
  split_ifs
  exact (existsUnique_pos_root_modifiedPoly hQ).exists.choose_spec.2

/-- Evaluating `Q` at `rootIndex Q` equals `1`. -/
theorem eval_rootIndex_eq_one {Q : Polynomial ℝ} (hQ : HasPositiveRootPoly Q) :
    Q.eval (rootIndex Q) = 1 := by
  have h := modifiedPoly_eval_rootIndex hQ
  rw [modifiedPoly_eval, sub_eq_zero] at h
  exact h.symm

/-- The root-index of a valid polynomial lies in `(0, 1]`. -/
theorem rootIndex_mem_Ioc {Q : Polynomial ℝ} (hQ : HasPositiveRootPoly Q) :
    rootIndex Q ∈ Set.Ioc (0 : ℝ) 1 :=
  (pos_root_mem_Ioc_and_eq_one_iff hQ (rootIndex_pos hQ) (modifiedPoly_eval_rootIndex hQ)).1

/-- The root-index of a valid polynomial is at most `1`. -/
theorem rootIndex_le_one {Q : Polynomial ℝ} (hQ : HasPositiveRootPoly Q) : rootIndex Q ≤ 1 :=
  (rootIndex_mem_Ioc hQ).2

/-- Uniqueness characterization: any positive root of `modifiedPoly Q` equals `rootIndex Q`. -/
theorem rootIndex_eq_of_pos_root {Q : Polynomial ℝ} (hQ : HasPositiveRootPoly Q)
    {δ : ℝ} (hpos : 0 < δ) (hroot : (modifiedPoly Q).eval δ = 0) : rootIndex Q = δ :=
  (existsUnique_pos_root_modifiedPoly hQ).unique
    ⟨rootIndex_pos hQ, modifiedPoly_eval_rootIndex hQ⟩ ⟨hpos, hroot⟩

/-- `rootIndex Q = 1` if and only if `Q.eval 1 = 1`. -/
theorem rootIndex_eq_one_iff {Q : Polynomial ℝ} (hQ : HasPositiveRootPoly Q) :
    rootIndex Q = 1 ↔ Q.eval 1 = 1 :=
  (pos_root_mem_Ioc_and_eq_one_iff hQ (rootIndex_pos hQ) (modifiedPoly_eval_rootIndex hQ)).2

/-- `rootIndex Q < 1` if and only if `1 < Q.eval 1`. -/
theorem rootIndex_lt_one_iff {Q : Polynomial ℝ} (hQ : HasPositiveRootPoly Q) :
    rootIndex Q < 1 ↔ 1 < Q.eval 1 := by
  have hle := rootIndex_le_one hQ
  have h1 := hQ.2.2
  have heq := rootIndex_eq_one_iff hQ
  constructor
  · intro hlt
    exact lt_of_le_of_ne h1 fun h ↦ hlt.ne (heq.mpr h.symm)
  · intro hlt
    exact lt_of_le_of_ne hle fun h ↦ hlt.ne' (heq.mp h)

/-! ### The four Wiener-like root-indices of a graph -/

/-- The Wiener root-index $\delta(H^*(G, x))$ of a finite graph `G`. -/
noncomputable def wienerRootIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  rootIndex (hosoyaPoly G)

/-- Definitional unfolding of `wienerRootIndex`. -/
theorem wienerRootIndex_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    wienerRootIndex G = rootIndex (hosoyaPoly G) := by
  rfl

/-- The edge-Wiener root-index $\delta(H_e^*(G, x))$ of a finite graph `G`. -/
noncomputable def edgeWienerRootIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  rootIndex (edgeHosoyaPoly G)

/-- Definitional unfolding of `edgeWienerRootIndex`. -/
theorem edgeWienerRootIndex_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    edgeWienerRootIndex G = rootIndex (edgeHosoyaPoly G) := by
  rfl

/-- The Schultz root-index $\delta(Sc^*(G, x))$ of a finite graph `G`. -/
noncomputable def schultzRootIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  rootIndex (schultzPoly G)

/-- Definitional unfolding of `schultzRootIndex`. -/
theorem schultzRootIndex_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    schultzRootIndex G = rootIndex (schultzPoly G) := by
  rfl

/-- The Gutman root-index $\delta(Gut^*(G, x))$ of a finite graph `G`. -/
noncomputable def gutmanRootIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  rootIndex (gutmanPoly G)

/-- Definitional unfolding of `gutmanRootIndex`. -/
theorem gutmanRootIndex_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    gutmanRootIndex G = rootIndex (gutmanPoly G) := by
  rfl

/-- The Wiener root-index is invariant under graph isomorphism. -/
theorem Iso.wienerRootIndex_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    wienerRootIndex G = wienerRootIndex H := by
  rw [wienerRootIndex_def, wienerRootIndex_def, Iso.hosoyaPoly_eq e]

/-- The edge-Wiener root-index is invariant under graph isomorphism. -/
theorem Iso.edgeWienerRootIndex_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    edgeWienerRootIndex G = edgeWienerRootIndex H := by
  rw [edgeWienerRootIndex_def, edgeWienerRootIndex_def, Iso.edgeHosoyaPoly_eq e]

/-- The Schultz root-index is invariant under graph isomorphism. -/
theorem Iso.schultzRootIndex_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    schultzRootIndex G = schultzRootIndex H := by
  rw [schultzRootIndex_def, schultzRootIndex_def, Iso.schultzPoly_eq e]

/-- The Gutman root-index is invariant under graph isomorphism. -/
theorem Iso.gutmanRootIndex_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    gutmanRootIndex G = gutmanRootIndex H := by
  rw [gutmanRootIndex_def, gutmanRootIndex_def, Iso.gutmanPoly_eq e]

/-! ### Validity of the four graph polynomials -/

private lemma two_le_card_of_edgeSet_nonempty {V : Type*} [Fintype V] {G : SimpleGraph V}
    (he : G.edgeSet.Nonempty) : 2 ≤ Fintype.card V := by
  obtain ⟨e, hemem⟩ := he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := G.ne_of_adj hemem
    have : Nontrivial V := ⟨⟨u, v, huv⟩⟩
    exact Fintype.one_lt_card_iff_nontrivial.mpr this

private lemma one_le_degree_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (he : G.edgeSet.Nonempty) (v : V) :
    1 ≤ G.degree v := by
  have hcard : 2 ≤ Fintype.card V := two_le_card_of_edgeSet_nonempty he
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hG v w
  cases p with
  | nil => exact absurd rfl hvw.symm
  | @cons _ u _ hadj _ =>
    have hmem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj
    exact Finset.card_pos.mpr ⟨u, hmem⟩

private lemma exists_adj_mem_distPairSet_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (he : G.edgeSet.Nonempty) : ∃ u v : V, G.Adj u v ∧ s(u, v) ∈ distPairSet G 1 := by
  obtain ⟨e, hemem⟩ := he
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp hemem
    exact ⟨u, v, hadj, mk_mem_distPairSet.mpr ⟨hadj.ne, G.dist_eq_one_iff_adj.mpr hadj⟩⟩

private lemma one_le_distPairCount_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (he : G.edgeSet.Nonempty) : 1 ≤ distPairCount G 1 := by
  obtain ⟨u, v, _, hmem⟩ := exists_adj_mem_distPairSet_one he
  rw [distPairCount_def]
  exact Finset.card_pos.mpr ⟨s(u, v), hmem⟩

private lemma two_le_schultzCoeff_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (he : G.edgeSet.Nonempty) : 2 ≤ schultzCoeff G 1 := by
  let _ := Classical.decRel G.Adj
  obtain ⟨u, v, hadj, hmem⟩ := exists_adj_mem_distPairSet_one he
  have hdu : 1 ≤ G.degree u :=
    Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
  have hdv : 1 ≤ G.degree v :=
    Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj.symm⟩
  rw [schultzCoeff_def]
  have hle := Finset.single_le_sum
    (f := fun p ↦ Sym2.lift ⟨fun a b ↦ G.degree a + G.degree b, fun _ _ ↦ add_comm _ _⟩ p)
    (fun _ _ ↦ Nat.zero_le _) hmem
  simp only [Sym2.lift_mk] at hle
  exact le_trans (by omega : 2 ≤ G.degree u + G.degree v) hle

private lemma one_le_gutmanCoeff_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (he : G.edgeSet.Nonempty) : 1 ≤ gutmanCoeff G 1 := by
  let _ := Classical.decRel G.Adj
  obtain ⟨u, v, hadj, hmem⟩ := exists_adj_mem_distPairSet_one he
  have hdu : 1 ≤ G.degree u :=
    Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
  have hdv : 1 ≤ G.degree v :=
    Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj.symm⟩
  rw [gutmanCoeff_def]
  have hle := Finset.single_le_sum
    (f := fun p ↦ Sym2.lift ⟨fun a b ↦ G.degree a * G.degree b, fun _ _ ↦ mul_comm _ _⟩ p)
    (fun _ _ ↦ Nat.zero_le _) hmem
  simp only [Sym2.lift_mk] at hle
  exact le_trans (Nat.mul_pos hdu hdv) hle

private lemma coeff_le_eval_one_of_nonneg {Q : Polynomial ℝ} (hnonneg : ∀ k, 0 ≤ Q.coeff k)
    (k : ℕ) : Q.coeff k ≤ Q.eval 1 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  by_cases hk : k ∈ Q.support
  · have hle := Finset.single_le_sum (f := fun i ↦ Q.coeff i * (1 : ℝ) ^ i)
      (fun i _ ↦ by simpa using hnonneg i) hk
    simpa using hle
  · rw [Polynomial.notMem_support_iff.mp hk]
    exact Finset.sum_nonneg fun i _ ↦ by simpa using hnonneg i

/-- A connected finite graph with at least three vertices has at least two edges. -/
theorem two_le_card_edgeSet_of_three_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (hV : 3 ≤ Fintype.card V) :
    2 ≤ Fintype.card G.edgeSet := by
  classical
  obtain ⟨e, hemem⟩ := Connected.edgeSet_nonempty_of_two_le_card hG (by omega)
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp hemem
    have hcard_ab : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
    have hss : ({a, b} : Finset V) ⊂ Finset.univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
      intro heq
      have : Fintype.card V ≤ 2 := by
        rw [← Finset.card_univ, ← heq]
        exact hcard_ab
      omega
    obtain ⟨c, _, hcnot⟩ := Finset.exists_of_ssubset hss
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcnot
    obtain ⟨p⟩ := hG c a
    cases p with
    | nil => exact absurd rfl hcnot.1
    | @cons _ d _ hcd _ =>
      have hne : (⟨s(a, b), hab⟩ : G.edgeSet) ≠ ⟨s(c, d), hcd⟩ := by
        intro heq
        have hsym : s(a, b) = s(c, d) := congrArg Subtype.val heq
        have hc : c ∈ s(a, b) := hsym ▸ Sym2.mem_mk_left c d
        rw [Sym2.mem_iff] at hc
        rcases hc with rfl | rfl
        · exact hcnot.1 rfl
        · exact hcnot.2 rfl
      have : Nontrivial G.edgeSet := ⟨⟨⟨s(a, b), hab⟩, ⟨s(c, d), hcd⟩, hne⟩⟩
      exact Fintype.one_lt_card_iff_nontrivial.mpr this

/-- The Hosoya polynomial of a connected finite graph with at least one edge satisfies
`HasPositiveRootPoly`. -/
theorem hasPositiveRootPoly_hosoyaPoly {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (he : G.edgeSet.Nonempty) : HasPositiveRootPoly (hosoyaPoly G) := by
  have hnonneg : ∀ k, 0 ≤ (hosoyaPoly G).coeff k := fun k ↦ by
    rw [hosoyaPoly_coeff]; exact Nat.cast_nonneg _
  refine ⟨hosoyaPoly_coeff_zero hG, hnonneg, ?_⟩
  have h1 : (1 : ℝ) ≤ (hosoyaPoly G).coeff 1 := by
    rw [hosoyaPoly_coeff]
    exact_mod_cast one_le_distPairCount_one he
  exact h1.trans (coeff_le_eval_one_of_nonneg hnonneg 1)

/-- The Schultz polynomial of a connected finite graph with at least one edge satisfies
`HasPositiveRootPoly`. -/
theorem hasPositiveRootPoly_schultzPoly {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (he : G.edgeSet.Nonempty) : HasPositiveRootPoly (schultzPoly G) := by
  have hnonneg : ∀ k, 0 ≤ (schultzPoly G).coeff k := fun k ↦ by
    rw [schultzPoly_coeff]; exact Nat.cast_nonneg _
  refine ⟨schultzPoly_coeff_zero hG, hnonneg, ?_⟩
  have h2 : (2 : ℝ) ≤ (schultzPoly G).coeff 1 := by
    rw [schultzPoly_coeff]
    exact_mod_cast two_le_schultzCoeff_one he
  have hle := coeff_le_eval_one_of_nonneg hnonneg 1
  linarith

/-- The Gutman polynomial of a connected finite graph with at least one edge satisfies
`HasPositiveRootPoly`. -/
theorem hasPositiveRootPoly_gutmanPoly {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (he : G.edgeSet.Nonempty) : HasPositiveRootPoly (gutmanPoly G) := by
  have hnonneg : ∀ k, 0 ≤ (gutmanPoly G).coeff k := fun k ↦ by
    rw [gutmanPoly_coeff]; exact Nat.cast_nonneg _
  refine ⟨gutmanPoly_coeff_zero hG, hnonneg, ?_⟩
  have h1 : (1 : ℝ) ≤ (gutmanPoly G).coeff 1 := by
    rw [gutmanPoly_coeff]
    exact_mod_cast one_le_gutmanCoeff_one he
  exact h1.trans (coeff_le_eval_one_of_nonneg hnonneg 1)

/-- The edge-Hosoya polynomial of a connected finite graph with at least two edges satisfies
`HasPositiveRootPoly`. -/
theorem hasPositiveRootPoly_edgeHosoyaPoly {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (he : 2 ≤ Fintype.card G.edgeSet) :
    HasPositiveRootPoly (edgeHosoyaPoly G) := by
  have hne : G.edgeSet.Nonempty := by
    have : Nonempty G.edgeSet := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨e⟩ := this
    exact ⟨e.1, e.2⟩
  rw [edgeHosoyaPoly_eq_hosoyaPoly_lineGraph]
  have hLconn : G.lineGraph.Connected := connected_lineGraph hG hne
  exact hasPositiveRootPoly_hosoyaPoly hLconn
    (Connected.edgeSet_nonempty_of_two_le_card hLconn he)

/-! ### Graphs with root-index equal to `1` -/

private lemma iso_pathGraph_two_of_card_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (he : G.edgeSet.Nonempty) (hcard : Fintype.card V = 2) :
    Nonempty (G ≃g SimpleGraph.pathGraph 2) := by
  classical
  obtain ⟨e, hemem⟩ := he
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp hemem
    have hne : a ≠ b := hab.ne
    have huniv : (Finset.univ : Finset V) = {a, b} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
      rw [Finset.card_univ, hcard, Finset.card_pair hne]
    have hadj_iff : ∀ u v : V, G.Adj u v ↔ u ≠ v := by
      intro u v
      constructor
      · exact G.ne_of_adj
      · intro huv
        have hu : u ∈ ({a, b} : Finset V) := huniv ▸ Finset.mem_univ u
        have hv : v ∈ ({a, b} : Finset V) := huniv ▸ Finset.mem_univ v
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · exact hab
        · exact hab.symm
        · exact absurd rfl huv
    let eqv : V ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
    refine ⟨⟨eqv, ?_⟩⟩
    intro u v
    rw [pathGraph_two_eq_top, SimpleGraph.top_adj, hadj_iff, eqv.injective.ne_iff]

private lemma card_eq_two_of_iso_pathGraph_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (e : G ≃g SimpleGraph.pathGraph 2) : Fintype.card V = 2 := by
  simpa using Fintype.card_congr e.toEquiv

private lemma mul_pred_div_two_eq_one_iff {n : ℕ} (hn : 2 ≤ n) :
    n * (n - 1) / 2 = 1 ↔ n = 2 := by
  constructor
  · intro h
    by_contra hne
    have h3 : 3 ≤ n := by omega
    have hsub : 2 ≤ n - 1 := by omega
    have hmul : 6 ≤ n * (n - 1) := Nat.mul_le_mul h3 hsub
    omega
  · intro h
    rw [h]

/-- For a connected finite graph `G` with at least one edge, `wienerRootIndex G = 1` if and only
if `G` is isomorphic to the two-vertex path graph `P_2`. -/
theorem wienerRootIndex_eq_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (he : G.edgeSet.Nonempty) :
    wienerRootIndex G = 1 ↔ Nonempty (G ≃g SimpleGraph.pathGraph 2) := by
  rw [wienerRootIndex_def, rootIndex_eq_one_iff (hasPositiveRootPoly_hosoyaPoly hG he),
    hosoyaPoly_eval_one]
  have h2 : 2 ≤ Fintype.card V := two_le_card_of_edgeSet_nonempty he
  have hnat : ((Fintype.card V * (Fintype.card V - 1) / 2 : ℕ) : ℝ) = 1 ↔
      Fintype.card V = 2 := by
    rw [← Nat.cast_one (R := ℝ), Nat.cast_inj]
    exact mul_pred_div_two_eq_one_iff h2
  rw [hnat]
  exact ⟨iso_pathGraph_two_of_card_eq_two he, fun ⟨e⟩ ↦ card_eq_two_of_iso_pathGraph_two e⟩

/-- For a connected finite graph `G` with at least one edge, `gutmanRootIndex G = 1` if and only
if `G` is isomorphic to the two-vertex path graph `P_2`. -/
theorem gutmanRootIndex_eq_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (he : G.edgeSet.Nonempty) :
    gutmanRootIndex G = 1 ↔ Nonempty (G ≃g SimpleGraph.pathGraph 2) := by
  let _ := Classical.decRel G.Adj
  rw [gutmanRootIndex_def, rootIndex_eq_one_iff (hasPositiveRootPoly_gutmanPoly hG he)]
  have h2 : 2 ≤ Fintype.card V := two_le_card_of_edgeSet_nonempty he
  have heval1 : (gutmanPoly G).eval 1 =
      ∑ p ∈ unorderedDistinctPairs V,
        ((Sym2.lift ⟨fun a b ↦ G.degree a * G.degree b, fun _ _ ↦ mul_comm _ _⟩ p : ℕ) : ℝ) := by
    rw [gutmanPoly_def, eval_finset_sum_real]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [Polynomial.eval_smul]
  constructor
  · intro hgut1
    have hcard_le : ((unorderedDistinctPairs V).card : ℝ) ≤ (gutmanPoly G).eval 1 := by
      rw [heval1, Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      induction p using Sym2.ind with
      | _ a b =>
        simp only [Sym2.lift_mk, Nat.cast_one]
        have ha : 1 ≤ G.degree a := one_le_degree_of_connected hG he a
        have hb : 1 ≤ G.degree b := one_le_degree_of_connected hG he b
        have hprod : 1 ≤ G.degree a * G.degree b := Nat.mul_pos ha hb
        exact_mod_cast hprod
    rw [card_unorderedDistinctPairs, hgut1] at hcard_le
    have hle_nat : Fintype.card V * (Fintype.card V - 1) / 2 ≤ 1 := by exact_mod_cast hcard_le
    have hcard2 : Fintype.card V = 2 := by
      by_contra hne
      have h3 : 3 ≤ Fintype.card V := by omega
      have hsub : 2 ≤ Fintype.card V - 1 := by omega
      have hmul : 6 ≤ Fintype.card V * (Fintype.card V - 1) := Nat.mul_le_mul h3 hsub
      omega
    exact iso_pathGraph_two_of_card_eq_two he hcard2
  · rintro ⟨iso⟩
    have hcard2 : Fintype.card V = 2 := card_eq_two_of_iso_pathGraph_two iso
    have hdeg1 : ∀ v : V, G.degree v = 1 := by
      intro v
      have hge := one_le_degree_of_connected hG he v
      have hle : G.degree v < Fintype.card V := G.degree_lt_card_verts v
      omega
    rw [heval1]
    have hsum :
        ∑ p ∈ unorderedDistinctPairs V,
          ((Sym2.lift ⟨fun a b ↦ G.degree a * G.degree b, fun _ _ ↦ mul_comm _ _⟩ p : ℕ) : ℝ) =
        ((unorderedDistinctPairs V).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      induction p using Sym2.ind with
      | _ a b => simp [hdeg1 a, hdeg1 b]
    rw [hsum, card_unorderedDistinctPairs, hcard2]
    norm_num

/-- For every connected finite graph `G` with at least one edge, `schultzRootIndex G < 1`. -/
theorem schultzRootIndex_lt_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (he : G.edgeSet.Nonempty) : schultzRootIndex G < 1 := by
  have hvalid := hasPositiveRootPoly_schultzPoly hG he
  rw [schultzRootIndex_def, rootIndex_lt_one_iff hvalid]
  have h2 : (2 : ℝ) ≤ (schultzPoly G).coeff 1 := by
    rw [schultzPoly_coeff]
    exact_mod_cast two_le_schultzCoeff_one he
  have hle := coeff_le_eval_one_of_nonneg hvalid.2.1 1
  linarith

private lemma iso_pathGraph_three_of_card_edgeSet_eq_two {V : Type*}
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected)
    (hcard : Fintype.card G.edgeSet = 2) :
    Nonempty (G ≃g SimpleGraph.pathGraph 3) := by
  classical
  have hnt : Nontrivial G.edgeSet := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨e₁, e₂, he12⟩ := exists_pair_ne G.edgeSet
  have hall_edges : ∀ e : G.edgeSet, e = e₁ ∨ e = e₂ := by
    have huniv : (Finset.univ : Finset G.edgeSet) = {e₁, e₂} := by
      refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
      rw [Finset.card_univ, hcard, Finset.card_pair he12]
    intro e
    have hmem : e ∈ ({e₁, e₂} : Finset G.edgeSet) := huniv ▸ Finset.mem_univ e
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hLadj : G.lineGraph.Adj e₁ e₂ := by
    obtain ⟨w⟩ := preconnected_lineGraph hG e₁ e₂
    cases w with
    | nil => exact absurd rfl he12
    | @cons _ e' _ hadj _ =>
      rcases hall_edges e' with rfl | rfl
      · exact absurd rfl hadj.ne
      · exact hadj
  obtain ⟨_, v₁, hv₁1, hv₁2⟩ := lineGraph_adj_iff_exists.mp hLadj
  obtain ⟨v₀, he1eq⟩ := Sym2.mem_iff_exists.mp hv₁1
  obtain ⟨v₂, he2eq⟩ := Sym2.mem_iff_exists.mp hv₁2
  have hadj01 : G.Adj v₀ v₁ := by
    have : s(v₁, v₀) ∈ G.edgeSet := he1eq ▸ e₁.2
    exact (G.mem_edgeSet.mp this).symm
  have hadj12 : G.Adj v₁ v₂ := by
    have : s(v₁, v₂) ∈ G.edgeSet := he2eq ▸ e₂.2
    exact G.mem_edgeSet.mp this
  have hv01 : v₀ ≠ v₁ := hadj01.ne
  have hv12 : v₁ ≠ v₂ := hadj12.ne
  have hv02 : v₀ ≠ v₂ := by
    intro h
    subst h
    apply he12
    exact Subtype.ext (he1eq.trans he2eq.symm)
  have hadj_iff : ∀ u w : V, G.Adj u w ↔ s(u, w) = s(v₀, v₁) ∨ s(u, w) = s(v₁, v₂) := by
    intro u w
    constructor
    · intro huw
      rcases hall_edges ⟨s(u, w), huw⟩ with h | h
      · left
        have hval : s(u, w) = (e₁ : Sym2 V) := congrArg Subtype.val h
        exact hval.trans (he1eq.trans Sym2.eq_swap)
      · right
        have hval : s(u, w) = (e₂ : Sym2 V) := congrArg Subtype.val h
        exact hval.trans he2eq
    · rintro (h | h)
      · exact G.mem_edgeSet.mp (h.symm ▸ G.mem_edgeSet.mpr hadj01)
      · exact G.mem_edgeSet.mp (h.symm ▸ G.mem_edgeSet.mpr hadj12)
  have hall_verts : ∀ u : V, u = v₀ ∨ u = v₁ ∨ u = v₂ := by
    intro u
    by_cases huv1 : u = v₁
    · exact Or.inr (Or.inl huv1)
    · obtain ⟨p⟩ := hG u v₁
      cases p with
      | nil => exact absurd rfl huv1
      | @cons _ w _ huw _ =>
        rcases (hadj_iff u w).mp huw with h | h
        · have hu : u ∈ s(v₀, v₁) := h ▸ Sym2.mem_mk_left u w
          rw [Sym2.mem_iff] at hu
          rcases hu with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · have hu : u ∈ s(v₁, v₂) := h ▸ Sym2.mem_mk_left u w
          rw [Sym2.mem_iff] at hu
          rcases hu with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
  let f : Fin 3 → V := ![v₀, v₁, v₂]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢
    all_goals first | exact absurd hij hv01 | exact absurd hij hv02 |
      exact absurd hij hv12 | exact absurd hij.symm hv01 | exact absurd hij.symm hv02 |
      exact absurd hij.symm hv12
  have hf_surj : Function.Surjective f := by
    intro u
    rcases hall_verts u with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  let eqv : Fin 3 ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hiso : SimpleGraph.pathGraph 3 ≃g G :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro i j
        change G.Adj (f i) (f j) ↔ (SimpleGraph.pathGraph 3).Adj i j
        rw [hadj_iff, SimpleGraph.pathGraph_adj]
        fin_cases i <;> fin_cases j <;>
          simp [f, hv01, hv12, hv02, hv01.symm, hv12.symm, hv02.symm] }
  exact ⟨hiso.symm⟩

private lemma card_edgeSet_pathGraph_three :
    Fintype.card (SimpleGraph.pathGraph 3).edgeSet = 2 := by
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
  let e₁ : (SimpleGraph.pathGraph 3).edgeSet := ⟨s(0, 1), h01⟩
  let e₂ : (SimpleGraph.pathGraph 3).edgeSet := ⟨s(1, 2), h12⟩
  have hne : e₁ ≠ e₂ := by
    intro h
    have hval : s((0 : Fin 3), 1) = s(1, 2) := congrArg Subtype.val h
    have hmem : (0 : Fin 3) ∈ s((1 : Fin 3), 2) := hval ▸ Sym2.mem_mk_left 0 1
    rw [Sym2.mem_iff] at hmem
    rcases hmem with h0 | h0 <;> exact absurd h0 (by decide)
  have huniv : (Finset.univ : Finset (SimpleGraph.pathGraph 3).edgeSet) = {e₁, e₂} := by
    ext ⟨p, hp⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    induction p using Sym2.ind with
    | _ i j =>
      have hadj : (SimpleGraph.pathGraph 3).Adj i j := hp
      rw [SimpleGraph.pathGraph_adj] at hadj
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hadj (by decide)
        | exact Or.inl (Subtype.ext rfl)
        | exact Or.inl (Subtype.ext Sym2.eq_swap)
        | exact Or.inr (Subtype.ext rfl)
        | exact Or.inr (Subtype.ext Sym2.eq_swap)
  rw [← Finset.card_univ, huniv, Finset.card_pair hne]

/-- For a connected finite graph `G` with at least two edges, `edgeWienerRootIndex G = 1` if and
only if `G` is isomorphic to the three-vertex path graph `P_3`. -/
theorem edgeWienerRootIndex_eq_one_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (he : 2 ≤ Fintype.card G.edgeSet) :
    edgeWienerRootIndex G = 1 ↔ Nonempty (G ≃g SimpleGraph.pathGraph 3) := by
  rw [edgeWienerRootIndex_def, rootIndex_eq_one_iff (hasPositiveRootPoly_edgeHosoyaPoly hG he),
    edgeHosoyaPoly_eval_one]
  have hnat : ((Fintype.card G.edgeSet * (Fintype.card G.edgeSet - 1) / 2 : ℕ) : ℝ) = 1 ↔
      Fintype.card G.edgeSet = 2 := by
    rw [← Nat.cast_one (R := ℝ), Nat.cast_inj]
    exact mul_pred_div_two_eq_one_iff he
  rw [hnat]
  constructor
  · exact iso_pathGraph_three_of_card_edgeSet_eq_two hG
  · rintro ⟨iso⟩
    have heqv : G.edgeSet ≃ (SimpleGraph.pathGraph 3).edgeSet := iso.mapEdgeSet
    rw [Fintype.card_congr heqv, card_edgeSet_pathGraph_three]

/-! ### Geometric-series lower bounds for root-indices -/

/-- General geometric-series lower bound: if every positive-degree coefficient of `Q` is at most
`M > 0`, then `1 / (M + 1) < rootIndex Q`. -/
theorem inv_add_one_lt_rootIndex {Q : Polynomial ℝ} (hQ : HasPositiveRootPoly Q)
    {M : ℝ} (hMpos : 0 < M) (hM : ∀ k, 1 ≤ k → Q.coeff k ≤ M) :
    1 / (M + 1) < rootIndex Q := by
  set δ := rootIndex Q
  have hδpos : 0 < δ := rootIndex_pos hQ
  have hδle : δ ≤ 1 := rootIndex_le_one hQ
  by_cases hδ1 : δ = 1
  · rw [hδ1, div_lt_one (by linarith)]
    linarith
  · have hδlt : δ < 1 := lt_of_le_of_ne hδle hδ1
    have h1sub : 0 < 1 - δ := sub_pos.mpr hδlt
    have heval : Q.eval δ = ∑ k ∈ Finset.Icc 1 Q.natDegree, Q.coeff k * δ ^ k := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _)]
      have h0 : Q.coeff 0 * δ ^ 0 = 0 := by rw [hQ.1, zero_mul]
      rw [h0, zero_add]
      rfl
    have hbound1 : Q.eval δ ≤ M * ∑ k ∈ Finset.Icc 1 Q.natDegree, δ ^ k := by
      rw [heval, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      exact mul_le_mul_of_nonneg_right (hM k hk1) (pow_nonneg hδpos.le k)
    have hgeom_shift :
        ∑ k ∈ Finset.Icc 1 Q.natDegree, δ ^ k = δ * ∑ j ∈ Finset.range Q.natDegree, δ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun k ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        exact Finset.mem_range.mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
        dsimp only at heq
        omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j 1⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        rw [← pow_succ', Nat.sub_add_cancel hk.1]
    have hgeom_lt : ∑ k ∈ Finset.Icc 1 Q.natDegree, δ ^ k < δ / (1 - δ) := by
      rw [hgeom_shift, lt_div_iff₀ h1sub]
      have hsum_mul : (∑ j ∈ Finset.range Q.natDegree, δ ^ j) * (1 - δ) = 1 - δ ^ Q.natDegree := by
        have h := geom_sum_mul_neg δ Q.natDegree
        linarith
      have hpow_pos : 0 < δ ^ Q.natDegree := pow_pos hδpos Q.natDegree
      calc
        δ * (∑ j ∈ Finset.range Q.natDegree, δ ^ j) * (1 - δ)
            = δ * ((∑ j ∈ Finset.range Q.natDegree, δ ^ j) * (1 - δ)) := by ring
        _ = δ * (1 - δ ^ Q.natDegree) := by rw [hsum_mul]
        _ < δ * 1 := by nlinarith
        _ = δ := by ring
    have hstrict : Q.eval δ < M * (δ / (1 - δ)) :=
      lt_of_le_of_lt hbound1 (mul_lt_mul_of_pos_left hgeom_lt hMpos)
    have heq1 : Q.eval δ = 1 := eval_rootIndex_eq_one hQ
    rw [heq1, ← mul_div_assoc, lt_div_iff₀ h1sub] at hstrict
    rw [div_lt_iff₀ (by linarith)]
    linarith

/-- Lower bounds for the four Wiener-like root-indices of a connected finite graph with at least
three vertices in terms of the maximum coefficients $MH(G), MS(G), MG(G), MH_e(G)$. -/
theorem theorem_th_do {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hV : 3 ≤ Fintype.card V) :
    1 / ((maxHosoyaCoeff G : ℝ) + 1) < wienerRootIndex G ∧
    1 / ((maxSchultzCoeff G : ℝ) + 1) < schultzRootIndex G ∧
    1 / ((maxGutmanCoeff G : ℝ) + 1) < gutmanRootIndex G ∧
    1 / ((maxEdgeHosoyaCoeff G : ℝ) + 1) < edgeWienerRootIndex G := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  have he : G.edgeSet.Nonempty := Connected.edgeSet_nonempty_of_two_le_card hG (by omega)
  have he2 : 2 ≤ Fintype.card G.edgeSet := two_le_card_edgeSet_of_three_le_card hG hV
  have hMH_pos : (0 : ℝ) < (maxHosoyaCoeff G : ℝ) := by
    have h1 : 1 ≤ maxHosoyaCoeff G :=
      (one_le_distPairCount_one he).trans (distPairCount_le_maxHosoyaCoeff G le_rfl)
    exact_mod_cast (by omega : 0 < maxHosoyaCoeff G)
  have hMS_pos : (0 : ℝ) < (maxSchultzCoeff G : ℝ) := by
    have h2 : 2 ≤ maxSchultzCoeff G :=
      (two_le_schultzCoeff_one he).trans (schultzCoeff_le_maxSchultzCoeff G le_rfl)
    exact_mod_cast (by omega : 0 < maxSchultzCoeff G)
  have hMG_pos : (0 : ℝ) < (maxGutmanCoeff G : ℝ) := by
    have h1 : 1 ≤ maxGutmanCoeff G :=
      (one_le_gutmanCoeff_one he).trans (gutmanCoeff_le_maxGutmanCoeff G le_rfl)
    exact_mod_cast (by omega : 0 < maxGutmanCoeff G)
  have hMHe_pos : (0 : ℝ) < (maxEdgeHosoyaCoeff G : ℝ) := by
    have hLconn : G.lineGraph.Connected := connected_lineGraph hG he
    have hLne : G.lineGraph.edgeSet.Nonempty :=
      Connected.edgeSet_nonempty_of_two_le_card hLconn he2
    have h1 : 1 ≤ edgeDistPairCount G 1 := by
      rw [edgeDistPairCount_eq_lineGraph]
      exact one_le_distPairCount_one hLne
    have hle : 1 ≤ maxEdgeHosoyaCoeff G :=
      h1.trans (edgeDistPairCount_le_maxEdgeHosoyaCoeff G le_rfl)
    exact_mod_cast (by omega : 0 < maxEdgeHosoyaCoeff G)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [wienerRootIndex_def]
    refine inv_add_one_lt_rootIndex (hasPositiveRootPoly_hosoyaPoly hG he) hMH_pos fun k hk ↦ ?_
    rw [hosoyaPoly_coeff]
    exact_mod_cast distPairCount_le_maxHosoyaCoeff G hk
  · rw [schultzRootIndex_def]
    refine inv_add_one_lt_rootIndex (hasPositiveRootPoly_schultzPoly hG he) hMS_pos fun k hk ↦ ?_
    rw [schultzPoly_coeff]
    exact_mod_cast schultzCoeff_le_maxSchultzCoeff G hk
  · rw [gutmanRootIndex_def]
    refine inv_add_one_lt_rootIndex (hasPositiveRootPoly_gutmanPoly hG he) hMG_pos fun k hk ↦ ?_
    rw [gutmanPoly_coeff]
    exact_mod_cast gutmanCoeff_le_maxGutmanCoeff G hk
  · rw [edgeWienerRootIndex_def]
    refine inv_add_one_lt_rootIndex (hasPositiveRootPoly_edgeHosoyaPoly hG he2)
      hMHe_pos fun k hk ↦ ?_
    rw [edgeHosoyaPoly_coeff]
    exact_mod_cast edgeDistPairCount_le_maxEdgeHosoyaCoeff G hk

/-! ### Convergence criterion for sequences of root-indices -/

/-- If a sequence of valid polynomials `(Q n)` eventually has its `k`-th coefficient (`k ≥ 1`)
given by a polynomial `p` of degree at least `1` evaluated at `n`, then `rootIndex (Q n) → 0`. -/
theorem tendsto_rootIndex_zero_of_eventually_coeff_eq_poly {N₀ : ℕ} {Q : ℕ → Polynomial ℝ}
    (hQ : ∀ n, N₀ ≤ n → HasPositiveRootPoly (Q n)) {k : ℕ} (hk : 1 ≤ k)
    {p : Polynomial ℝ} (hp : 1 ≤ p.natDegree)
    (hcoeff : ∀ n, N₀ ≤ n → (Q n).coeff k = p.eval (n : ℝ)) :
    Filter.Tendsto (fun n ↦ rootIndex (Q n)) Filter.atTop (nhds 0) := by
  have hk0 : k ≠ 0 := by omega
  have hk_inv_nonneg : (0 : ℝ) ≤ ((k : ℝ)⁻¹) := by positivity
  have hk_inv_ne : ((k : ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hk0)
  have hdeg : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have habs_tendsto : Filter.Tendsto (fun n : ℕ ↦ |p.eval (n : ℝ)|) Filter.atTop Filter.atTop :=
    (p.abs_tendsto_atTop hdeg).comp tendsto_natCast_atTop_atTop
  have hp_nonneg : ∀ n, N₀ ≤ n → 0 ≤ p.eval (n : ℝ) := by
    intro n hn
    rw [← hcoeff n hn]
    exact (hQ n hn).2.1 k
  have hp_tendsto : Filter.Tendsto (fun n : ℕ ↦ p.eval (n : ℝ)) Filter.atTop Filter.atTop := by
    refine habs_tendsto.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    exact abs_of_nonneg (hp_nonneg n hn)
  have hinv_tendsto : Filter.Tendsto (fun n : ℕ ↦ (p.eval (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hp_tendsto
  have hrpow_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (p.eval (n : ℝ))⁻¹ ^ ((k : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
    have hcont : Filter.Tendsto (fun x : ℝ ↦ x ^ ((k : ℝ)⁻¹)) (nhds 0) (nhds (0 ^ ((k : ℝ)⁻¹))) :=
      (Real.continuous_rpow_const hk_inv_nonneg).tendsto 0
    rw [Real.zero_rpow hk_inv_ne] at hcont
    exact hcont.comp hinv_tendsto
  have hp_pos_ev : ∀ᶠ n : ℕ in Filter.atTop, 0 < p.eval (n : ℝ) :=
    (Filter.tendsto_atTop.mp hp_tendsto) 1 |>.mono fun _ hn ↦ lt_of_lt_of_le zero_lt_one hn
  refine squeeze_zero' ?_ ?_ hrpow_tendsto
  · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    exact (rootIndex_pos (hQ n hn)).le
  · filter_upwards [Filter.eventually_ge_atTop N₀, hp_pos_ev] with n hn hp_pos
    have hQn := hQ n hn
    have hcpos : 0 < rootIndex (Q n) := rootIndex_pos hQn
    have hterm_le : (Q n).coeff k * (rootIndex (Q n)) ^ k ≤ 1 := by
      have heval := eval_rootIndex_eq_one hQn
      rw [← heval, Polynomial.eval_eq_sum, Polynomial.sum_def]
      by_cases hmem : k ∈ (Q n).support
      · exact Finset.single_le_sum
          (f := fun i ↦ (Q n).coeff i * (rootIndex (Q n)) ^ i)
          (fun i _ ↦ mul_nonneg (hQn.2.1 i) (pow_nonneg hcpos.le i)) hmem
      · rw [Polynomial.notMem_support_iff.mp hmem, zero_mul]
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hQn.2.1 i) (pow_nonneg hcpos.le i)
    rw [hcoeff n hn] at hterm_le
    have hpow_le : (rootIndex (Q n)) ^ k ≤ (p.eval (n : ℝ))⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀' hp_pos]
      exact hterm_le
    have hrpow := Real.rpow_le_rpow (pow_nonneg hcpos.le k) hpow_le hk_inv_nonneg
    rwa [Real.pow_rpow_inv_natCast hcpos.le hk0] at hrpow

/-- Convergence criterion for root-indices of a sequence of polynomials `(Q n)` (`n ≥ 1`) whose
`k`-th coefficient (`k ≥ 1`) grows as a polynomial `p(n)` of degree at least `1`. -/
theorem lemma_pomozna {Q : ℕ → Polynomial ℝ}
    (hQ : ∀ n, 1 ≤ n → HasPositiveRootPoly (Q n)) {k : ℕ} (hk : 1 ≤ k)
    {p : Polynomial ℝ} (hp : 1 ≤ p.natDegree)
    (hcoeff : ∀ n, 1 ≤ n → (Q n).coeff k = p.eval (n : ℝ)) :
    Filter.Tendsto (fun n ↦ rootIndex (Q n)) Filter.atTop (nhds 0) :=
  tendsto_rootIndex_zero_of_eventually_coeff_eq_poly hQ hk hp hcoeff

end Papers.arxiv_2411_05513

end
