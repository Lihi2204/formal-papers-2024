module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Tamás Schwarcz, "Monotonic Decompositions of Submodular Set
   Functions", arXiv:2406.04728, https://arxiv.org/abs/2406.04728, DOI:
   https://doi.org/10.1137/24m1675357. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04728.AlternatingTheory
public import Papers.arxiv_2406_04728.CutFunctions

import Mathlib.Combinatorics.Matroid.Circuit

/-!
# Examples, Converses, and Matroid Rank Characterizations for Alternating Set Functions

Formalizes Section 4.3 (`\label{sec:hypergraph}`) of *Monotonic Decompositions of Submodular Set
Functions* (`arXiv:2406.04728`) inside `namespace Papers.«arxiv-2406.04728»` under standard Lean
axioms: constant functions (`\label{ex:constant}`) and shift invariance, charges and modular
functions (`\label{ex:modular}`), graph incident and cut functions (`\label{ex:cutfn}`), converse
characterizations for `k = 1`, `k ≥ 2`
(`isInfAlternatingOn_univ_and_alternatingSum_two_eq_zero_iff`,
`isWeaklyInfAlternatingOn_univ_and_alternatingSum_two_eq_zero_iff`), `k ≥ 3` with `Fin 2`
witnesses, the four-vertex hypergraph cut remark (`singleEdgeFourHypergraph`), and the loopless
matroid rank equivalence (`loopless_matroid_rk_tfae`) with `unif_two_three_loopless_witness`.

## Source correspondence

Corresponds to Section 4.3 (`\label{sec:hypergraph}`) of
`decomposition.tex` (`arXiv:2406.04728`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2406_04728

open MeasureTheory Set Finset
open scoped Function Hypergraph

/-! ### 1. Constant Functions -/

section ConstantFunctions

variable {J : Type*}

/-- Every constant set function has `alternatingSum (fun _ ↦ c) A₀ A = 0` for all `k ≥ 1`,
proved by induction from `k = 1` via the diminishing-returns recurrence. -/
theorem alternatingSum_const_eq_zero {k : ℕ} (hk : 1 ≤ k) (c : ℝ) (A₀ : Set J)
    (A : Fin k → Set J) : alternatingSum (fun _ ↦ c) A₀ A = 0 := by
  revert A₀ A
  induction k, hk using Nat.le_induction with
  | base => intro A₀ A; rw [alternatingSum_one]; ring
  | succ m _ ih =>
    intro A₀ A; rw [alternatingSum_diminishing, ih A₀ _, ih (A₀ ∪ A (Fin.last m)) _, sub_self]

/-- Every constant set function satisfies `alternatingSum ≤ 0` for all `k ≥ 1`. -/
theorem alternatingSum_const_nonpos {k : ℕ} (hk : 1 ≤ k) (c : ℝ) (A₀ : Set J)
    (A : Fin k → Set J) : alternatingSum (fun _ ↦ c) A₀ A ≤ 0 :=
  (alternatingSum_const_eq_zero hk c A₀ A).le

/-- A constant function `fun _ ↦ c` is $\infty$-alternating on `ℬ` if and only if `c = 0`. -/
theorem isInfAlternatingOn_const_iff (ℬ : Set (Set J)) (c : ℝ) :
    IsInfAlternatingOn ℬ (fun _ ↦ c) ↔ c = 0 := by
  refine ⟨fun h ↦ h.empty_eq_zero, ?_⟩; rintro rfl
  exact (isInfAlternatingOn_iff_alternatingSum ℬ _).mpr
    ⟨rfl, fun _ hk _ _ A _ ↦ alternatingSum_const_nonpos hk 0 _ A⟩

/-- Shifting a set function `φ` by a constant `c` preserves `alternatingSum` for all `1 ≤ k`. -/
theorem alternatingSum_add_const {k : ℕ} (hk : 1 ≤ k) (φ : Set J → ℝ) (c : ℝ)
    (A₀ : Set J) (A : Fin k → Set J) :
    alternatingSum (fun X ↦ φ X + c) A₀ A = alternatingSum φ A₀ A := by
  change alternatingSum (φ + fun _ ↦ c) A₀ A = alternatingSum φ A₀ A
  rw [alternatingSum_add, alternatingSum_const_eq_zero hk c A₀ A, add_zero]

/-- Shifting `φ` by `-φ ∅` shows that satisfying the alternating-sum inequalities for all `k ≥ 1`
is equivalent to `fun X ↦ φ X - φ ∅` being $\infty$-alternating on `ℬ`. -/
theorem isInfAlternatingOn_sub_empty_iff (ℬ : Set (Set J)) (φ : Set J → ℝ) :
    IsInfAlternatingOn ℬ (fun X ↦ φ X - φ ∅) ↔
      ∀ k : ℕ, 1 ≤ k → ∀ ⦃A₀ : Set J⦄, A₀ ∈ ℬ → ∀ A : Fin k → Set J, (∀ i, A i ∈ ℬ) →
        alternatingSum φ A₀ A ≤ 0 := by
  rw [isInfAlternatingOn_iff_alternatingSum]
  have hshift : ∀ {k : ℕ}, 1 ≤ k → ∀ (A₀ : Set J) (A : Fin k → Set J),
      alternatingSum (fun X ↦ φ X + (-φ ∅)) A₀ A = alternatingSum φ A₀ A :=
    fun hk A₀ A ↦ alternatingSum_add_const hk φ (-φ ∅) A₀ A
  exact ⟨fun ⟨_, h⟩ k hk A₀ hA₀ A hA ↦ (hshift hk A₀ A).symm ▸ h k hk hA₀ A hA,
    fun h ↦ ⟨sub_self _, fun k hk A₀ hA₀ A hA ↦ (hshift hk A₀ A).symm ▸ h k hk hA₀ A hA⟩⟩

end ConstantFunctions

/-! ### 2. Modular Set Functions and Charges -/

section ModularFunctions

variable {J : Type*}

/-- On a set algebra `(J, ℬ)`, `μ` is a signed charge on `ℬ` iff `μ` is modular on `ℬ` and
`μ ∅ = 0`. -/
theorem isChargeOn_iff_isModularOn_empty {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    (μ : Set J → ℝ) : IsChargeOn ℬ μ ↔ IsModularOn ℬ μ ∧ μ ∅ = 0 :=
  isChargeOn_iff_isModularOn hℬ μ

/-- On a set algebra `(J, ℬ)`, `μ` is a nonnegative charge on `ℬ` iff `μ` is modular and
increasing on `ℬ` with `μ ∅ = 0`. -/
theorem isNonnegChargeOn_iff_isModularOn_monotoneOn {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    (μ : Set J → ℝ) :
    IsNonnegChargeOn ℬ μ ↔ IsModularOn ℬ μ ∧ MonotoneOn μ ℬ ∧ μ ∅ = 0 :=
  ⟨fun h ↦ ⟨h.isChargeOn.isModularOn hℬ, h.monotoneOn hℬ, h.isChargeOn.empty_eq_zero⟩,
    fun ⟨hmod, hmono, h0⟩ ↦ ⟨(isChargeOn_iff_isModularOn hℬ μ).mpr ⟨hmod, h0⟩,
      fun _ hX ↦ hmono.nonneg_of_empty_eq_zero hℬ.empty_mem h0 hX⟩⟩

/-- Direct calculation of `alternatingSum μ A₀ A = 0` for a modular set function `μ` on a set
algebra `ℬ` when `k ≥ 2` and `A₀, A` are pairwise disjoint. -/
theorem alternatingSum_eq_zero_of_isModularOn {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {μ : Set J → ℝ} (hmod : IsModularOn ℬ μ) :
    ∀ {k : ℕ}, 2 ≤ k → ∀ ⦃A₀ : Set J⦄, A₀ ∈ ℬ → ∀ A : Fin k → Set J, (∀ i, A i ∈ ℬ) →
      Pairwise (Disjoint on Fin.cons A₀ A) → alternatingSum μ A₀ A = 0 := by
  intro k hk A₀ hA₀ A hA hdj
  revert A₀ A
  induction k, hk using Nat.le_induction with
  | base =>
    intro A₀ hA₀ A hA hdj
    rw [pairwise_disjoint_cons_iff] at hdj
    have hm := hmod (hℬ.union_mem hA₀ (hA 0)) (hℬ.union_mem hA₀ (hA 1))
    rw [show (A₀ ∪ A 0) ∪ (A₀ ∪ A 1) = A₀ ∪ A 0 ∪ A 1 by ext x; simp; tauto,
      show (A₀ ∪ A 0) ∩ (A₀ ∪ A 1) = A₀ by
        rw [← Set.union_inter_distrib_left, (hdj.2 (by decide)).inter_eq, Set.union_empty]] at hm
    rw [alternatingSum_two]; linarith
  | succ m _ ih =>
    intro A₀ hA₀ A hA hdj
    rw [pairwise_disjoint_cons_iff] at hdj
    have hdjA : Pairwise (Disjoint on (A ∘ Fin.castSucc)) :=
      fun i j hij ↦ hdj.2 ((Fin.castSucc_injective m).ne hij)
    rw [alternatingSum_diminishing,
      ih hA₀ (A ∘ Fin.castSucc) (fun i ↦ hA (Fin.castSucc i))
        (pairwise_disjoint_cons_iff.mpr ⟨fun i ↦ hdj.1 (Fin.castSucc i), hdjA⟩),
      ih (hℬ.union_mem hA₀ (hA (Fin.last m))) (A ∘ Fin.castSucc) (fun i ↦ hA (Fin.castSucc i))
        (pairwise_disjoint_cons_iff.mpr ⟨fun i ↦ Disjoint.union_left (hdj.1 (Fin.castSucc i))
          (hdj.2 (Fin.castSucc_ne_last i).symm), hdjA⟩), sub_self]

/-- Every nonnegative charge on a set algebra `(J, ℬ)` is $\infty$-alternating on `ℬ` and
satisfies `alternatingSum μ A₀ A = 0` for all `k ≥ 2` and pairwise disjoint `A₀, A` in `ℬ`. -/
theorem isInfAlternatingOn_and_alternatingSum_eq_zero_of_isNonnegChargeOn {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {μ : Set J → ℝ} (hμ : IsNonnegChargeOn ℬ μ) :
    IsInfAlternatingOn ℬ μ ∧
      ∀ k : ℕ, 2 ≤ k → ∀ ⦃A₀ : Set J⦄, A₀ ∈ ℬ → ∀ A : Fin k → Set J, (∀ i, A i ∈ ℬ) →
        Pairwise (Disjoint on Fin.cons A₀ A) → alternatingSum μ A₀ A = 0 :=
  ⟨hμ.isInfAlternatingOn hℬ, fun _ hk _ hA₀ A hA hdj ↦
    alternatingSum_eq_zero_of_isModularOn hℬ (hμ.isChargeOn.isModularOn hℬ) hk hA₀ A hA hdj⟩

/-- Every signed charge on a set algebra `(J, ℬ)` is weakly $\infty$-alternating on `ℬ` and
satisfies `alternatingSum μ A₀ A = 0` for all `k ≥ 2` and pairwise disjoint `A₀, A` in `ℬ`. -/
theorem isWeaklyInfAlternatingOn_and_alternatingSum_eq_zero_of_isChargeOn {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {μ : Set J → ℝ} (hμ : IsChargeOn ℬ μ) :
    IsWeaklyInfAlternatingOn ℬ μ ∧
      ∀ k : ℕ, 2 ≤ k → ∀ ⦃A₀ : Set J⦄, A₀ ∈ ℬ → ∀ A : Fin k → Set J, (∀ i, A i ∈ ℬ) →
        Pairwise (Disjoint on Fin.cons A₀ A) → alternatingSum μ A₀ A = 0 :=
  ⟨hμ.isWeaklyInfAlternatingOn hℬ, fun _ hk _ hA₀ A hA hdj ↦
    alternatingSum_eq_zero_of_isModularOn hℬ (hμ.isModularOn hℬ) hk hA₀ A hA hdj⟩

end ModularFunctions

/-! ### 3. Weighted Graph Incident and Cut Functions -/

section GraphCutExamples

/-- Hit-indicator expansion of `graphIncident G w`:
`graphIncident G w X = ∑ e ∈ G.edgeFinset, w e * hitIndicator (e : Set V) X`. -/
theorem graphIncident_eq_sum_hitIndicator {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    graphIncident G w = fun X ↦ ∑ e ∈ G.edgeFinset, w e * hitIndicator (e : Set V) X := by
  classical
  ext X; rw [graphIncident_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [hitIndicator_def, show (X ∩ (e : Set V)).Nonempty ↔ ∃ u ∈ e, u ∈ X from
    ⟨fun ⟨u, huX, hue⟩ ↦ ⟨u, hue, huX⟩, fun ⟨u, hue, huX⟩ ↦ ⟨u, huX, hue⟩⟩]; split_ifs <;> ring

/-- Finset-endpoint version of `graphIncident_eq_sum_hitIndicator` using `e.toFinset`. -/
theorem graphIncident_eq_sum_toFinset_hitIndicator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    graphIncident G w =
      fun X ↦ ∑ e ∈ G.edgeFinset, w e * hitIndicator (e.toFinset : Set V) X := by
  rw [graphIncident_eq_sum_hitIndicator]
  ext X; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [show (e.toFinset : Set V) = (e : Set V) by ext u; simp [Sym2.mem_toFinset]]

/-- For a finite simple graph `G` with nonnegative edge weights `w`, `graphIncident G w` is
$\infty$-alternating on `Set.univ`, and `alternatingSum (graphIncident G w) A₀ A = 0` for all
`k ≥ 3` and pairwise disjoint `A₀, A`. -/
theorem isInfAlternatingOn_graphIncident {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    IsInfAlternatingOn Set.univ (graphIncident G w) ∧
      ∀ k : ℕ, 3 ≤ k → ∀ (A₀ : Set V) (A : Fin k → Set V),
        Pairwise (Disjoint on Fin.cons A₀ A) → alternatingSum (graphIncident G w) A₀ A = 0 := by
  classical
  rw [graphIncident_eq_sum_hitIndicator]
  refine ⟨isInfAlternatingOn_sum G.edgeFinset w hw _
      fun e _ ↦ isInfAlternatingOn_hitIndicator Set.univ (e : Set V),
    fun k hk A₀ A hdj ↦ ?_⟩
  rw [alternatingSum_sum]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [show alternatingSum (fun X ↦ w e * hitIndicator (e : Set V) X) A₀ A =
      w e * alternatingSum (hitIndicator (e : Set V)) A₀ A from
    alternatingSum_smul (w e) (hitIndicator (e : Set V)) A₀ A,
    alternatingSum_hitIndicator (by omega : 1 ≤ k)]
  have hnot : ¬ (Disjoint A₀ (e : Set V) ∧ ∀ i : Fin k, (A i ∩ (e : Set V)).Nonempty) := by
    rintro ⟨-, hall⟩; choose x hx using hall
    have he_card : e.toFinset.card = 2 := by
      induction e using Sym2.ind with | _ u v =>
      rw [Sym2.toFinset_mk_eq,
        Finset.card_pair (G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)).ne]
    let f : Fin k → e.toFinset := fun i ↦ ⟨x i, Sym2.mem_toFinset.mpr (hx i).2⟩
    have hfinj : Function.Injective f := fun i₁ i₂ heq ↦ by
      by_contra hne; have hxeq : x i₁ = x i₂ := congrArg Subtype.val heq
      exact ((pairwise_disjoint_cons_iff.mp hdj).2 hne).le_bot ⟨(hx i₁).1, hxeq ▸ (hx i₂).1⟩
    have hcard := Fintype.card_le_of_injective f hfinj
    simp only [Fintype.card_fin, Fintype.card_coe, he_card] at hcard; omega
  rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, mul_zero]

/-- Expressing `graphCut G w` as
`2 • graphIncident G w - (graphIncident G w + graphInduced G w)`. -/
theorem graphCut_eq_two_smul_incident_sub {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    graphCut G w = (2 : ℝ) • graphIncident G w - (graphIncident G w + graphInduced G w) := by
  ext X; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    graphCut_eq_incident_sub_induced]; ring

/-- For a finite simple graph `G` with nonnegative edge weights `w`, `graphCut G w` is weakly
$\infty$-alternating on `Set.univ`, and `alternatingSum (graphCut G w) A₀ A = 0` for all `k ≥ 3`
and pairwise disjoint `A₀, A`. -/
theorem isWeaklyInfAlternatingOn_graphCut {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    IsWeaklyInfAlternatingOn Set.univ (graphCut G w) ∧
      ∀ k : ℕ, 3 ≤ k → ∀ (A₀ : Set V) (A : Fin k → Set V),
        Pairwise (Disjoint on Fin.cons A₀ A) → alternatingSum (graphCut G w) A₀ A = 0 := by
  have hinc := isInfAlternatingOn_graphIncident G hw
  have hneg := isWeaklyInfAlternatingOn_and_alternatingSum_eq_zero_of_isChargeOn
    isSetAlgebra_univ (isNonnegChargeOn_graphIncident_add_graphInduced G hw).isChargeOn.neg
  rw [show graphCut G w = (2 : ℝ) • graphIncident G w + -(graphIncident G w + graphInduced G w) by
    rw [graphCut_eq_two_smul_incident_sub, sub_eq_add_neg]]
  exact ⟨((hinc.1.smul (by norm_num)).isWeaklyInfAlternatingOn).add hneg.1,
    fun k hk A₀ A hdj ↦ by rw [alternatingSum_add, alternatingSum_smul, hinc.2 k hk A₀ A hdj,
      hneg.2 k (by omega) (mem_univ A₀) A (fun _ ↦ mem_univ _) hdj, mul_zero, add_zero]⟩

end GraphCutExamples

/-! ### 4. Converse Characterizations and Simple-Graph Witnesses -/

section ConverseCharacterizations

/-- Characterization of `k = 1` vanishing on any set algebra `(J, ℬ)` for `IsInfAlternatingOn`. -/
theorem isInfAlternatingOn_and_alternatingSum_one_eq_zero_iff {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) (φ : Set J → ℝ) :
    (IsInfAlternatingOn ℬ φ ∧
      ∀ ⦃A₀ : Set J⦄, A₀ ∈ ℬ → ∀ ⦃A₁ : Set J⦄, A₁ ∈ ℬ → Disjoint A₀ A₁ →
        alternatingSum φ A₀ ![A₁] = 0) ↔
      ∀ X ∈ ℬ, φ X = 0 := by
  constructor
  · rintro ⟨hinf, hzero⟩ X hX
    linarith [hzero hℬ.empty_mem hX disjoint_bot_left, hinf.empty_eq_zero,
      show alternatingSum φ ∅ ![X] = φ ∅ - φ X by simp [alternatingSum_one]]
  · intro hz
    have hzero : ∀ ⦃k : ℕ⦄, 1 ≤ k → ∀ ⦃A₀ : Set J⦄, A₀ ∈ ℬ → ∀ A : Fin k → Set J,
        (∀ i, A i ∈ ℬ) → alternatingSum φ A₀ A = 0 := fun _ _ _ hA₀ A hA ↦ by
      rw [alternatingSum_def]; exact Finset.sum_eq_zero fun K _ ↦ by
        rw [hz _ (hℬ.union_mem hA₀ (hℬ.biUnion_mem K fun i _ ↦ hA i)), mul_zero]
    exact ⟨(isInfAlternatingOn_iff_alternatingSum ℬ φ).mpr ⟨hz ∅ hℬ.empty_mem,
        fun _ hk _ hA₀ A hA ↦ (hzero hk hA₀ A hA).le⟩,
      fun A₀ hA₀ A₁ hA₁ _ ↦ hzero le_rfl hA₀ ![A₁] fun i ↦ by fin_cases i; exact hA₁⟩

/-- Characterization of `k = 1` vanishing on any set algebra `(J, ℬ)` for
`IsWeaklyInfAlternatingOn`. -/
theorem isWeaklyInfAlternatingOn_and_alternatingSum_one_eq_zero_iff {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) (φ : Set J → ℝ) :
    (IsWeaklyInfAlternatingOn ℬ φ ∧
      ∀ ⦃A₀ : Set J⦄, A₀ ∈ ℬ → ∀ ⦃A₁ : Set J⦄, A₁ ∈ ℬ → Disjoint A₀ A₁ →
        alternatingSum φ A₀ ![A₁] = 0) ↔
      ∀ X ∈ ℬ, φ X = 0 := by
  refine ⟨fun ⟨hw, hzero⟩ X hX ↦ ?_, fun hz ↦ ?_⟩
  · linarith [hzero hℬ.empty_mem hX disjoint_bot_left, hw.empty_eq_zero,
      show alternatingSum φ ∅ ![X] = φ ∅ - φ X by simp [alternatingSum_one]]
  · have hiff := (isInfAlternatingOn_and_alternatingSum_one_eq_zero_iff hℬ φ).mpr hz
    exact ⟨hiff.1.isWeaklyInfAlternatingOn, hiff.2⟩

private lemma isModularOn_of_alternatingSum_two_eq_zero {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {φ : Set J → ℝ}
    (hzero : ∀ k : ℕ, 2 ≤ k → ∀ ⦃A₀ : Set J⦄, A₀ ∈ ℬ → ∀ A : Fin k → Set J, (∀ i, A i ∈ ℬ) →
      Pairwise (Disjoint on Fin.cons A₀ A) → alternatingSum φ A₀ A = 0) :
    IsModularOn ℬ φ := by
  intro X hX Y hY
  let A : Fin 2 → Set J := ![X \ Y, Y \ X]
  have hA : ∀ i, A i ∈ ℬ := fun i ↦ by
    fin_cases i <;> [exact hℬ.sdiff_mem hX hY; exact hℬ.sdiff_mem hY hX]
  have hdj : Pairwise (Disjoint on Fin.cons (X ∩ Y) A) := pairwise_disjoint_cons_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> [exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2;
        exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.1],
      fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> try exact False.elim (hij rfl)
        · exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2 h₂.1
        · exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.1⟩
  have hval := hzero 2 le_rfl (hℬ.inter_mem hX hY) A hA hdj
  rw [alternatingSum_two, show (X ∩ Y) ∪ A 0 ∪ A 1 = X ∪ Y by ext x; simp [A],
    show (X ∩ Y) ∪ A 0 = X by ext x; simp [A],
    show (X ∩ Y) ∪ A 1 = Y by ext x; simp [A]; tauto] at hval; linarith

/-- Characterization of `k ≥ 2` vanishing for `IsInfAlternatingOn` on any set algebra `(J, ℬ)`:
equivalent to `IsNonnegChargeOn ℬ φ`. -/
theorem isInfAlternatingOn_and_alternatingSum_two_eq_zero_iff {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) (φ : Set J → ℝ) :
    (IsInfAlternatingOn ℬ φ ∧
      ∀ k : ℕ, 2 ≤ k → ∀ ⦃A₀ : Set J⦄, A₀ ∈ ℬ → ∀ A : Fin k → Set J, (∀ i, A i ∈ ℬ) →
        Pairwise (Disjoint on Fin.cons A₀ A) → alternatingSum φ A₀ A = 0) ↔
      IsNonnegChargeOn ℬ φ :=
  ⟨fun ⟨hinf, hzero⟩ ↦ (isNonnegChargeOn_iff_isModularOn_monotoneOn hℬ φ).mpr
      ⟨isModularOn_of_alternatingSum_two_eq_zero hℬ hzero,
        hinf.monotoneOn hℬ, hinf.empty_eq_zero⟩,
    isInfAlternatingOn_and_alternatingSum_eq_zero_of_isNonnegChargeOn hℬ⟩

/-- Characterization of `k ≥ 2` vanishing for `IsInfAlternatingOn` on `Set.univ`. -/
theorem isInfAlternatingOn_univ_and_alternatingSum_two_eq_zero_iff {J : Type*}
    (φ : Set J → ℝ) :
    (IsInfAlternatingOn Set.univ φ ∧
      ∀ k : ℕ, 2 ≤ k → ∀ (A₀ : Set J) (A : Fin k → Set J),
        Pairwise (Disjoint on Fin.cons A₀ A) → alternatingSum φ A₀ A = 0) ↔
      IsNonnegChargeOn Set.univ φ := by
  simpa using isInfAlternatingOn_and_alternatingSum_two_eq_zero_iff isSetAlgebra_univ φ

/-- Characterization of `k ≥ 2` vanishing for `IsWeaklyInfAlternatingOn` on any set algebra
`(J, ℬ)`: equivalent to `IsChargeOn ℬ φ`. -/
theorem isWeaklyInfAlternatingOn_and_alternatingSum_two_eq_zero_iff {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) (φ : Set J → ℝ) :
    (IsWeaklyInfAlternatingOn ℬ φ ∧
      ∀ k : ℕ, 2 ≤ k → ∀ ⦃A₀ : Set J⦄, A₀ ∈ ℬ → ∀ A : Fin k → Set J, (∀ i, A i ∈ ℬ) →
        Pairwise (Disjoint on Fin.cons A₀ A) → alternatingSum φ A₀ A = 0) ↔
      IsChargeOn ℬ φ :=
  ⟨fun ⟨hw, hzero⟩ ↦ (isChargeOn_iff_isModularOn_empty hℬ φ).mpr
      ⟨isModularOn_of_alternatingSum_two_eq_zero hℬ hzero, hw.empty_eq_zero⟩,
    isWeaklyInfAlternatingOn_and_alternatingSum_eq_zero_of_isChargeOn hℬ⟩

/-- Characterization of `k ≥ 2` vanishing for `IsWeaklyInfAlternatingOn` on `Set.univ`. -/
theorem isWeaklyInfAlternatingOn_univ_and_alternatingSum_two_eq_zero_iff {J : Type*}
    (φ : Set J → ℝ) :
    (IsWeaklyInfAlternatingOn Set.univ φ ∧
      ∀ k : ℕ, 2 ≤ k → ∀ (A₀ : Set J) (A : Fin k → Set J),
        Pairwise (Disjoint on Fin.cons A₀ A) → alternatingSum φ A₀ A = 0) ↔
      IsChargeOn Set.univ φ := by
  simpa using isWeaklyInfAlternatingOn_and_alternatingSum_two_eq_zero_iff isSetAlgebra_univ φ

/-- Characterization of `k ≥ 3` vanishing for `IsInfAlternatingOn` on `[Fintype J]`:
`φ` is $\infty$-alternating with vanishing alternating sums for pairwise disjoint `k ≥ 3` if and
only if `φ = graphIncident G w + μ` for a simple graph `G`, nonnegative edge weights `w`, and a
nonnegative charge `μ`. -/
theorem isInfAlternatingOn_univ_and_alternatingSum_three_eq_zero_iff {J : Type*} [Fintype J]
    (φ : Set J → ℝ) :
    (IsInfAlternatingOn Set.univ φ ∧
      ∀ k : ℕ, 3 ≤ k → ∀ (A₀ : Set J) (A : Fin k → Set J),
        Pairwise (Disjoint on Fin.cons A₀ A) → alternatingSum φ A₀ A = 0) ↔
      ∃ (G : SimpleGraph J) (_ : DecidableRel G.Adj) (w : Sym2 J → ℝ) (μ : Set J → ℝ),
        (∀ e ∈ G.edgeFinset, 0 ≤ w e) ∧ IsNonnegChargeOn Set.univ μ ∧
          φ = graphIncident G w + μ := by
  classical
  constructor
  · rintro ⟨hinf, hzero⟩
    have hcoeff0 := (IsInfAlternatingOn.forall_alternatingSum_eq_zero_iff_choquetCoeff_eq_zero
      hinf (k₀ := 3) (by decide)).mp hzero
    let G : SimpleGraph J := ⊤
    let w : Sym2 J → ℝ := fun e ↦ choquetCoeff φ e.toFinset
    let μ : Set J → ℝ := fun X ↦ ∑ x : J, choquetCoeff φ {x} * hitIndicator ({x} : Set J) X
    have hμ_nn : IsNonnegChargeOn Set.univ μ := by
      have hmem (S : Set J) (x : J) : (S ∩ ({x} : Set J)).Nonempty ↔ x ∈ S :=
        ⟨fun ⟨_, hyS, hy⟩ ↦ hy ▸ hyS, fun hx ↦ ⟨x, hx, rfl⟩⟩
      refine ⟨(isChargeOn_iff Set.univ μ).mpr ⟨by simp [μ], fun A _ B _ hdj ↦ ?_⟩,
        fun X _ ↦ Finset.sum_nonneg fun x _ ↦
          mul_nonneg (hinf.choquetCoeff_nonneg {x}) (hitIndicator_nonneg _ _)⟩
      simp only [μ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_add]; congr 1
      simp only [hitIndicator_def, hmem, Set.mem_union]
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
      · exact (Set.disjoint_left.mp hdj hxA hxB).elim
      all_goals simp [hxA, hxB]
    refine ⟨G, inferInstance, w, μ, fun e _ ↦ hinf.choquetCoeff_nonneg e.toFinset, hμ_nn, ?_⟩
    ext X
    rw [Pi.add_apply, graphIncident_eq_sum_toFinset_hitIndicator]; dsimp only
    have hG_sum : (∑ e ∈ G.edgeFinset, w e * hitIndicator (e.toFinset : Set J) X) =
        ∑ A ∈ Finset.univ.filter (fun A : Finset J ↦ A.card = 2),
          choquetCoeff φ A * hitIndicator (A : Set J) X := by
      refine Finset.sum_bij (fun e _ ↦ e.toFinset) (fun e he ↦ ?_) (fun e₁ he₁ e₂ _ heq ↦ ?_)
        (fun A hA ↦ ?_) (fun _ _ ↦ rfl)
      · induction e using Sym2.ind with | _ u v =>
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Sym2.toFinset_mk_eq,
          Finset.card_pair (G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)).ne]⟩
      · induction e₁ using Sym2.ind with | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with | _ u₂ v₂ =>
        simp only [Sym2.toFinset_mk_eq, Finset.ext_iff, Finset.mem_insert,
          Finset.mem_singleton] at heq
        have hne := (G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he₁)).ne
        rcases (heq u₁).mp (Or.inl rfl) with rfl | rfl <;>
          rcases (heq v₁).mp (Or.inr rfl) with rfl | rfl <;>
          first | exact (hne rfl).elim | rfl | exact Sym2.eq_swap
      · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hA).2
        exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr (by simp [G, huv]),
          by simp [Sym2.toFinset_mk_eq]⟩
    have hμ_sum : μ X = ∑ A ∈ Finset.univ.filter (fun A : Finset J ↦ A.card = 1),
        choquetCoeff φ A * hitIndicator (A : Set J) X :=
      Finset.sum_bij (fun x _ ↦ ({x} : Finset J))
        (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton x⟩)
        (fun _ _ _ _ h ↦ Finset.singleton_injective h)
        (fun A hA ↦ let ⟨x, hx⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hA).2
          ⟨x, Finset.mem_univ x, hx.symm⟩) (fun _ _ ↦ by simp only [Finset.coe_singleton])
    rw [hG_sum, hμ_sum, ← Finset.sum_union, ← sum_choquetCoeff_hitIndicator hinf.empty_eq_zero X]
    · symm; refine Finset.sum_subset (fun A hA ↦ Finset.mem_erase.mpr ⟨?_, Finset.mem_univ A⟩)
          (fun A hA hnot ↦ ?_)
      · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hA
        rcases hA with h | h <;> intro hemp <;> simp [hemp] at h
      · have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hA).1
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
        have hpos : 1 ≤ A.card := hAne.card_pos
        rw [hcoeff0 A hAne (by omega), zero_mul]
    · rw [Finset.disjoint_left]; intro A h2 h1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2 h1; omega
  · rintro ⟨G, _, w, μ, hw, hμ, rfl⟩
    have hinc := isInfAlternatingOn_graphIncident G hw
    have hchg := isInfAlternatingOn_and_alternatingSum_eq_zero_of_isNonnegChargeOn
      isSetAlgebra_univ hμ
    exact ⟨hinc.1.add hchg.1, fun k hk A₀ A hdj ↦ by rw [alternatingSum_add,
      hinc.2 k hk A₀ A hdj, hchg.2 k (by omega) (mem_univ A₀) A (fun _ ↦ mem_univ _) hdj,
      add_zero]⟩

/-- Characterization of `k ≥ 3` vanishing for `IsWeaklyInfAlternatingOn` on `[Fintype J]`:
`ψ` is weakly $\infty$-alternating with vanishing alternating sums for pairwise disjoint `k ≥ 3`
if and only if `ψ = graphCut G w + μ` for a simple graph `G`, nonnegative edge weights `w`, and a
signed charge `μ`. -/
theorem isWeaklyInfAlternatingOn_univ_and_alternatingSum_three_eq_zero_iff {J : Type*} [Fintype J]
    (ψ : Set J → ℝ) :
    (IsWeaklyInfAlternatingOn Set.univ ψ ∧
      ∀ k : ℕ, 3 ≤ k → ∀ (A₀ : Set J) (A : Fin k → Set J),
        Pairwise (Disjoint on Fin.cons A₀ A) → alternatingSum ψ A₀ A = 0) ↔
      ∃ (G : SimpleGraph J) (_ : DecidableRel G.Adj) (w : Sym2 J → ℝ) (μ : Set J → ℝ),
        (∀ e ∈ G.edgeFinset, 0 ≤ w e) ∧ IsChargeOn Set.univ μ ∧ ψ = graphCut G w + μ := by
  classical
  constructor
  · rintro ⟨hw, hzero⟩
    let c : ℝ := 2 * supNormOn Set.univ ψ + 1
    have hc_pos : 0 < c := by linarith [supNormOn_nonneg Set.univ ψ]
    let cardR : Set J → ℝ := fun X ↦ (X.ncard : ℝ)
    have hcard_chg : IsNonnegChargeOn Set.univ cardR := by
      refine ⟨(isChargeOn_iff Set.univ cardR).mpr ⟨by simp [cardR], fun A _ B _ hdj ↦ ?_⟩,
        fun _ _ ↦ Nat.cast_nonneg _⟩
      dsimp only [cardR]; exact_mod_cast Set.ncard_union_eq hdj A.toFinite B.toFinite
    let μ₀ : Set J → ℝ := c • cardR
    have hμ₀_chg : IsNonnegChargeOn Set.univ μ₀ := hcard_chg.smul hc_pos.le
    have hμ₀_inf := isInfAlternatingOn_and_alternatingSum_eq_zero_of_isNonnegChargeOn
      isSetAlgebra_univ hμ₀_chg
    have hbdd : IsBoundedOn Set.univ ψ := isBoundedOn_univ_of_finite ψ
    have hsum_mono : MonotoneOn (ψ + μ₀) Set.univ := fun X _ Y _ hXY ↦ by
      by_cases heq : X = Y
      · subst heq; exact le_rfl
      · have hlt : (X.ncard : ℝ) + 1 ≤ (Y.ncard : ℝ) := by
          exact_mod_cast Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hXY, heq⟩) Y.toFinite
        simp only [Pi.add_apply, μ₀, Pi.smul_apply, smul_eq_mul]
        linarith [le_mul_of_one_le_right hc_pos.le (by dsimp only [cardR]; linarith :
            (1 : ℝ) ≤ cardR Y - cardR X),
          (abs_le.mp (abs_le_supNormOn hbdd (Set.mem_univ X))).2,
          (abs_le.mp (abs_le_supNormOn hbdd (Set.mem_univ Y))).1]
    obtain ⟨G, dec, w, ν, hw_nn, hν_nn, hsum_eq⟩ :=
      (isInfAlternatingOn_univ_and_alternatingSum_three_eq_zero_iff (ψ + μ₀)).mp
        ⟨(isInfAlternatingOn_iff_monotoneOn_and_isWeaklyInfAlternatingOn isSetAlgebra_univ _).mpr
            ⟨hsum_mono, hw.add hμ₀_inf.1.isWeaklyInfAlternatingOn⟩,
          fun k hk A₀ A hdj ↦ by rw [alternatingSum_add, hzero k hk A₀ A hdj,
            hμ₀_inf.2 k (by omega) (Set.mem_univ A₀) A (fun _ ↦ Set.mem_univ _) hdj, add_zero]⟩
    let _ := dec
    let w' : Sym2 J → ℝ := (1 / 2 : ℝ) • w
    let μ : Set J → ℝ := (1 / 2 : ℝ) • (graphIncident G w + graphInduced G w) + ν - μ₀
    refine ⟨G, dec, w', μ, fun e he ↦ mul_nonneg (by norm_num) (hw_nn e he),
      (((isNonnegChargeOn_graphIncident_add_graphInduced G hw_nn).isChargeOn.smul
        (1 / 2 : ℝ)).add hν_nn.isChargeOn).sub hμ₀_chg.isChargeOn, ?_⟩
    ext X
    have hX := congrFun hsum_eq X
    have hcut_half : graphCut G w' X = (1 / 2 : ℝ) * graphCut G w X := by
      simp only [graphCut_apply, w', Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, μ] at hX ⊢
    rw [hcut_half, graphCut_eq_incident_sub_induced]; linarith
  · rintro ⟨G, _, w, μ, hw, hμ, rfl⟩
    have hcut := isWeaklyInfAlternatingOn_graphCut G hw
    have hchg := isWeaklyInfAlternatingOn_and_alternatingSum_eq_zero_of_isChargeOn
      isSetAlgebra_univ hμ
    exact ⟨hcut.1.add hchg.1, fun k hk A₀ A hdj ↦ by rw [alternatingSum_add,
      hcut.2 k hk A₀ A hdj, hchg.2 k (by omega) (mem_univ A₀) A (fun _ ↦ mem_univ _) hdj,
      add_zero]⟩

/-- Explicit `Fin 2` witness showing that `hitIndicator ({0} : Set (Fin 2))` is
$\infty$-alternating with vanishing alternating sums for `k ≥ 3`, yet cannot be represented as
`graphIncident G w` without an additive nonnegative charge `μ`. -/
theorem finTwo_hitIndicator_zero_witness :
    let φ : Set (Fin 2) → ℝ := hitIndicator ({0} : Set (Fin 2))
    IsInfAlternatingOn Set.univ φ ∧
      (∀ k : ℕ, 3 ≤ k → ∀ (A₀ : Set (Fin 2)) (A : Fin k → Set (Fin 2)),
        Pairwise (Disjoint on Fin.cons A₀ A) → alternatingSum φ A₀ A = 0) ∧
      ∀ (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj] (w : Sym2 (Fin 2) → ℝ),
        φ ≠ graphIncident G w := by
  classical
  dsimp only
  refine ⟨isInfAlternatingOn_hitIndicator Set.univ _, fun k hk A₀ A hdj ↦ ?_, fun G _ w hEq ↦ ?_⟩
  · rw [alternatingSum_hitIndicator (by omega : 1 ≤ k)]
    have hnot : ¬ (Disjoint A₀ ({0} : Set (Fin 2)) ∧
        ∀ i : Fin k, (A i ∩ ({0} : Set (Fin 2))).Nonempty) := by
      rintro ⟨-, hall⟩
      obtain ⟨x₀, hx₀A, hx₀⟩ := hall ⟨0, by omega⟩; obtain ⟨x₁, hx₁A, hx₁⟩ := hall ⟨1, by omega⟩
      rw [Set.mem_singleton_iff] at hx₀ hx₁; subst hx₀ hx₁
      exact ((pairwise_disjoint_cons_iff.mp hdj).2
        (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩)).le_bot ⟨hx₀A, hx₁A⟩
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
  · have hinc_eq : graphIncident G w {0} = graphIncident G w {1} := by
      rw [graphIncident_apply, graphIncident_apply]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      induction e using Sym2.ind with | _ u v =>
      have huv := (G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he)).ne
      fin_cases u <;> fin_cases v <;> [exact (huv rfl).elim; simp; simp; exact (huv rfl).elim]
    linarith [congrFun hEq {0}, congrFun hEq {1},
      hitIndicator_of_nonempty (A := ({0} : Set (Fin 2))) (X := {0}) ⟨0, rfl, rfl⟩,
      hitIndicator_of_disjoint (A := ({0} : Set (Fin 2))) (X := {1}) (by simp)]

/-- Explicit `Fin 2` witness showing that `fun X : Set (Fin 2) ↦ (X.ncard : ℝ)` is weakly
$\infty$-alternating with vanishing alternating sums for `k ≥ 2`, yet cannot be represented as
`graphCut G w` without an additive charge `μ`. -/
theorem finTwo_ncard_witness :
    let ψ : Set (Fin 2) → ℝ := fun X ↦ (X.ncard : ℝ)
    IsWeaklyInfAlternatingOn Set.univ ψ ∧
      (∀ k : ℕ, 2 ≤ k → ∀ (A₀ : Set (Fin 2)) (A : Fin k → Set (Fin 2)),
        Pairwise (Disjoint on Fin.cons A₀ A) → alternatingSum ψ A₀ A = 0) ∧
      ∀ (G : SimpleGraph (Fin 2)) [DecidableRel G.Adj] (w : Sym2 (Fin 2) → ℝ),
        ψ ≠ graphCut G w := by
  dsimp only
  let ψ : Set (Fin 2) → ℝ := fun X ↦ (X.ncard : ℝ)
  have hex := isWeaklyInfAlternatingOn_and_alternatingSum_eq_zero_of_isChargeOn isSetAlgebra_univ
    ((isChargeOn_iff Set.univ ψ).mpr ⟨by simp [ψ], fun A _ B _ hdj ↦ by
      dsimp only [ψ]; exact_mod_cast Set.ncard_union_eq hdj A.toFinite B.toFinite⟩)
  refine ⟨hex.1, fun k hk A₀ A hdj ↦ hex.2 k hk (Set.mem_univ A₀) A (fun _ ↦ Set.mem_univ _) hdj,
    fun G _ w hEq ↦ ?_⟩
  have hu := congrFun hEq Set.univ
  rw [show (Set.univ : Set (Fin 2)).ncard = 2 by simp, Nat.cast_ofNat, graphCut_univ] at hu
  norm_num at hu

end ConverseCharacterizations

/-! ### 5. Hypergraph Cut Remark -/

section HypergraphCutRemark

/-- Four-vertex hypergraph with a single hyperedge `Set.univ` (modeling `e = {a, b, c, d}`). -/
def singleEdgeFourHypergraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {Set.univ}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional characterization of `singleEdgeFourHypergraph`. -/
theorem singleEdgeFourHypergraph_def :
    singleEdgeFourHypergraph = ⟨Set.univ, {Set.univ}, fun _ _ ↦ Set.subset_univ _⟩ := by rfl

@[simp, grind =]
theorem singleEdgeFourHypergraph_vertexSet : V(singleEdgeFourHypergraph) = Set.univ := by rfl

@[simp, grind =]
theorem singleEdgeFourHypergraph_edgeSet : E(singleEdgeFourHypergraph) = {Set.univ} := by rfl

/-- `singleEdgeFourHypergraph` has finite edge set and nonempty hyperedges. -/
theorem singleEdgeFourHypergraph_finite_and_nonempty :
    E(singleEdgeFourHypergraph).Finite ∧ singleEdgeFourHypergraph.HasNonemptyEdges :=
  ⟨Set.finite_singleton _, fun F hF ↦ by
    rw [singleEdgeFourHypergraph_edgeSet, Set.mem_singleton_iff] at hF
    exact hF ▸ ⟨0, Set.mem_univ _⟩⟩

/-- On `singleEdgeFourHypergraph`, the unit-weight hypergraph cut function satisfies
`alternatingSum (hypergraphCut singleEdgeFourHypergraph (fun _ ↦ 1)) {0} ![{1}, {2}, {3}] = 1`. -/
theorem hypergraphCut_singleEdgeFourHypergraph_alternatingSum :
    alternatingSum (hypergraphCut singleEdgeFourHypergraph (fun _ ↦ 1)) {0} ![{1}, {2}, {3}] =
      1 := by
  classical
  let H := singleEdgeFourHypergraph
  let A : Fin 3 → Set (Fin 4) := ![{1}, {2}, {3}]
  have hA_eq : ∀ j : Fin 3, A j = {j.succ} := fun j ↦ by fin_cases j <;> rfl
  have hcut_val : ∀ K : Finset (Fin 3),
      hypergraphCut H (fun _ ↦ 1) ({(0 : Fin 4)} ∪ ⋃ i ∈ K, A i) =
        if K = Finset.univ then 0 else 1 := fun K ↦ by
    let X : Set (Fin 4) := {(0 : Fin 4)} ∪ ⋃ i ∈ K, A i
    have hc : Xᶜ.Nonempty ↔ K ≠ Finset.univ := by
      rw [Set.nonempty_iff_ne_empty, ne_eq, Set.compl_empty_iff]
      refine ⟨fun hne hK ↦ hne (Set.eq_univ_of_forall fun x ↦ ?_), fun hne heq ↦ hne ?_⟩
      · rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨i, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨i, hK ▸ Finset.mem_univ i, by rw [hA_eq]; rfl⟩)
      · refine Finset.eq_univ_iff_forall.mpr fun i ↦ ?_
        rcases (heq ▸ Set.mem_univ (i.succ : Fin 4) : (i.succ : Fin 4) ∈ X) with h0 | hU
        · exact (Fin.succ_ne_zero i h0).elim
        · obtain ⟨j, hjK, hj⟩ := Set.mem_iUnion₂.mp hU
          rw [hA_eq, Set.mem_singleton_iff] at hj; exact Fin.succ_injective _ hj ▸ hjK
    have hconn : hypergraphConnEdges H X Xᶜ = if Xᶜ.Nonempty then {Set.univ} else ∅ := by
      ext F
      simp only [mem_hypergraphConnEdges_iff, H, singleEdgeFourHypergraph_edgeSet,
        Set.mem_singleton_iff, Set.sdiff_compl, Set.inter_self, show Xᶜ \ X = Xᶜ by ext; simp]
      split_ifs with hXc
      · exact ⟨fun h ↦ h.1, fun h ↦ by subst h; simpa using ⟨⟨0, Or.inl rfl⟩, hXc⟩⟩
      · simp only [Set.mem_empty_iff_false, iff_false, not_and]
        intro hF _ h2; rw [hF, Set.univ_inter] at h2; exact hXc h2
    rw [hypergraphCut_apply, hconn]; by_cases hK : K = Finset.univ <;> simp [hK, hc]
  rw [alternatingSum_def]
  change ∑ K : Finset (Fin 3), (-1 : ℝ) ^ K.card *
      hypergraphCut H (fun _ ↦ 1) ({(0 : Fin 4)} ∪ ⋃ i ∈ K, A i) = 1
  have hterm : ∀ K : Finset (Fin 3), (-1 : ℝ) ^ K.card *
        hypergraphCut H (fun _ ↦ 1) ({(0 : Fin 4)} ∪ ⋃ i ∈ K, A i) =
      (-1 : ℝ) ^ K.card -
        if K = Finset.univ then (-1 : ℝ) ^ (Finset.univ : Finset (Fin 3)).card else 0 :=
    fun K ↦ by rw [hcut_val K]; by_cases hK : K = Finset.univ <;> simp [hK]
  have hconst : ∑ K : Finset (Fin 3), (-1 : ℝ) ^ K.card = 0 := by
    simpa [alternatingSum_def] using
      alternatingSum_const_eq_zero (J := Fin 4) (k := 3) (by decide) 1 {0} A
  rw [Finset.sum_congr rfl fun K _ ↦ hterm K, Finset.sum_sub_distrib, Finset.sum_ite_eq', hconst]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, Fintype.card_fin]; norm_num

/-- The hypergraph cut function of `singleEdgeFourHypergraph` is neither weakly `3`-alternating
nor weakly $\infty$-alternating on `Set.univ`. -/
theorem not_isWeaklyKAlternatingOn_three_hypergraphCut_singleEdgeFour :
    ¬ IsWeaklyKAlternatingOn Set.univ 3 (hypergraphCut singleEdgeFourHypergraph (fun _ ↦ 1)) ∧
      ¬ IsWeaklyInfAlternatingOn Set.univ
          (hypergraphCut singleEdgeFourHypergraph (fun _ ↦ 1)) := by
  have hnot3 : ¬ IsWeaklyKAlternatingOn Set.univ 3
      (hypergraphCut singleEdgeFourHypergraph (fun _ ↦ 1)) := by
    intro hw
    let A : Fin 3 → Set (Fin 4) := ![{1}, {2}, {3}]
    have hA_eq : ∀ j : Fin 3, A j = {j.succ} := fun j ↦ by fin_cases j <;> rfl
    have hdj : Pairwise (Disjoint on Fin.cons ({0} : Set (Fin 4)) A) :=
      pairwise_disjoint_cons_iff.mpr
        ⟨fun i ↦ by rw [hA_eq, Set.disjoint_singleton]; exact (Fin.succ_ne_zero i).symm,
         fun i j hij ↦ by dsimp only [Function.onFun]; rw [hA_eq, hA_eq, Set.disjoint_singleton]
                          exact (Fin.succ_injective 3).ne hij⟩
    have hle := ((isWeaklyKAlternatingOn_iff _ _ _).mp hw).2 (Set.mem_univ _) A
      (fun _ ↦ Set.mem_univ _) hdj
    rw [hypergraphCut_singleEdgeFourHypergraph_alternatingSum] at hle; norm_num at hle
  exact ⟨hnot3, fun hw ↦ hnot3 (((isWeaklyInfAlternatingOn_iff _ _).mp hw).2 3 (by decide))⟩

end HypergraphCutRemark

/-! ### 6. Loopless Matroid Rank Example -/

section LooplessMatroidRank

private lemma ncard_le_two_of_isKAlternatingOn_three {J : Type*} [Finite J] {M : Matroid J}
    (h3 : IsKAlternatingOn Set.univ 3 (fun X ↦ (M.rk X : ℝ))) {C : Set J} (hC : M.IsCircuit C) :
    C.ncard ≤ 2 := by
  classical
  by_contra hlt
  have hC_fin : C.Finite := C.toFinite
  obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp (by
    rw [← Set.ncard_coe_finset, hC_fin.coe_toFinset]; omega : 1 < hC_fin.toFinset.card)
  rw [hC_fin.mem_toFinset] at hx₁ hx₂
  let A : Fin 3 → Set J := ![{x₁}, {x₂}, C \ {x₁, x₂}]
  have hA_sub : ∀ i, A i ⊆ C := fun i ↦ by fin_cases i <;> simp [A, hx₁, hx₂]
  have hA_ne : ∀ i, (A i).Nonempty := fun i ↦ by
    fin_cases i
    · exact Set.singleton_nonempty x₁
    · exact Set.singleton_nonempty x₂
    · by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hle2 : C.ncard ≤ 2 := (Set.ncard_le_ncard (Set.sdiff_eq_empty.mp hemp)
        (Set.toFinite _)).trans ((Set.ncard_insert_le x₁ {x₂}).trans (by simp))
      omega
  have hdj : Pairwise (Disjoint on Fin.cons (∅ : Set J) A) := by
    refine pairwise_disjoint_cons_iff.mpr ⟨fun _ ↦ disjoint_bot_left, fun i j hij ↦ ?_⟩
    have hd13 : Disjoint ({x₁} : Set J) (C \ {x₁, x₂}) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 (Or.inl (Set.mem_singleton_iff.mp h1))
    have hd23 : Disjoint ({x₂} : Set J) (C \ {x₁, x₂}) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 (Or.inr (Set.mem_singleton_iff.mp h1))
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    exacts [Set.disjoint_singleton.mpr hx12, hd13, Set.disjoint_singleton.mpr hx12.symm, hd23,
      hd13.symm, hd23.symm]
  have hunion_univ : (∅ ∪ ⋃ i ∈ (Finset.univ : Finset (Fin 3)), A i) = C := by
    ext x; simp only [Set.empty_union, Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    refine ⟨fun ⟨i, hi⟩ ↦ hA_sub i hi, fun hxC ↦ ?_⟩
    by_cases h1 : x = x₁; · exact ⟨0, by simpa [A] using h1⟩
    by_cases h2 : x = x₂; · exact ⟨1, by simpa [A] using h2⟩
    exact ⟨2, hxC, fun hmem ↦ hmem.elim h1 h2⟩
  have hss_of_ne : ∀ K : Finset (Fin 3), K ≠ Finset.univ → (∅ ∪ ⋃ i ∈ K, A i) ⊂ C := fun K hK ↦ by
    obtain ⟨j, -, hjK⟩ := Finset.not_subset.mp fun h ↦
      hK (Finset.Subset.antisymm (Finset.subset_univ _) h)
    obtain ⟨y, hyA⟩ := hA_ne j
    refine ssubset_iff_subset_ne.mpr
      ⟨(by rw [Set.empty_union]; exact Set.iUnion₂_subset fun i _ ↦ hA_sub i), fun heq ↦ ?_⟩
    have hyC : y ∈ C := hA_sub j hyA
    rw [← heq, Set.empty_union, Set.mem_iUnion₂] at hyC
    obtain ⟨i, hiK, hyAi⟩ := hyC
    have hij : i ≠ j := fun h ↦ hjK (h ▸ hiK)
    exact ((pairwise_disjoint_cons_iff.mp hdj).2 hij).le_bot ⟨hyAi, hyA⟩
  have hrk_C : (M.rk C : ℝ) = (C.ncard : ℝ) - 1 := by
    obtain ⟨e, heC⟩ := hC.nonempty
    linarith [show ((M.rk C : ℕ) : ℝ) + 1 = (C.ncard : ℝ) by
      rw [(hC.sdiff_singleton_isBasis heC).rk_eq_ncard]
      exact_mod_cast Set.ncard_sdiff_singleton_add_one heC hC_fin]
  have hncard_sum : alternatingSum (fun X : Set J ↦ (X.ncard : ℝ)) ∅ A = 0 :=
    alternatingSum_eq_zero_of_isModularOn isSetAlgebra_univ
      (((isChargeOn_iff Set.univ (fun X : Set J ↦ (X.ncard : ℝ))).mpr ⟨by simp, fun X _ Y _ hXY ↦
        by exact_mod_cast Set.ncard_union_eq hXY X.toFinite Y.toFinite⟩).isModularOn
        isSetAlgebra_univ) (by decide) (mem_univ _) A (fun _ ↦ mem_univ _) hdj
  have hdiff : alternatingSum (fun X ↦ (M.rk X : ℝ)) ∅ A -
      alternatingSum (fun X : Set J ↦ (X.ncard : ℝ)) ∅ A = 1 := by
    rw [alternatingSum_def, alternatingSum_def, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Finset.univ : Finset (Fin 3))),
      Finset.sum_eq_zero (fun K hK ↦ by
        rw [(hC.ssubset_indep (hss_of_ne K (Finset.ne_of_mem_erase hK))).rk_eq_ncard, sub_self]),
      add_zero, hunion_univ, hrk_C, Finset.card_univ, Fintype.card_fin]; ring
  linarith [h3.alternatingSum_nonpos (Set.mem_univ ∅) (A := A) (fun _ ↦ Set.mem_univ _)]

/-- **Loopless Matroid Rank Equivalence**: for a finite loopless matroid `M` on `Set.univ`,
$3$-alternating rank, $\infty$-alternating rank, and being a unit-capacity partition matroid
(`IsUnitPartitionMatroid M`) are all equivalent. -/
theorem loopless_matroid_rk_tfae {J : Type*} [Finite J] (M : Matroid J) (hE : M.E = Set.univ)
    [M.Loopless] :
    List.TFAE
      [ IsKAlternatingOn Set.univ 3 (fun X ↦ (M.rk X : ℝ))
      , IsInfAlternatingOn Set.univ (fun X ↦ (M.rk X : ℝ))
      , IsUnitPartitionMatroid M ] := by
  classical
  tfae_have 2 → 1 := fun h ↦ h.isKAlternatingOn (by decide)
  tfae_have 3 → 2 := fun hunit ↦ by
    obtain ⟨q, P, d, hP, hd, rfl⟩ := (isUnitPartitionMatroid_iff M).mp hunit
    rw [show (fun X : Set J ↦ (((Matroid.partitionMatroid Set.univ P d hP).rk X : ℕ) : ℝ)) =
        fun X ↦ ∑ i ∈ (Finset.univ : Finset (Fin q)), (d i : ℝ) * hitIndicator (P i) X from
      funext fun X ↦ partitionMatroid_rk_eq_sum_hitIndicator P d hP hd X]
    exact isInfAlternatingOn_sum Finset.univ (fun i ↦ (d i : ℝ))
      (fun i _ ↦ Nat.cast_nonneg _) _ fun i _ ↦ isInfAlternatingOn_hitIndicator Set.univ (P i)
  tfae_have 1 → 3 := fun h3 ↦ by
    have hnl : ∀ x : J, M.IsNonloop x := fun x ↦ M.isNonloop_of_loopless (hE ▸ Set.mem_univ x)
    let s : Setoid J :=
      { r := fun x y ↦ M.closure {x} = M.closure {y}
        iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }
    let _ : Fintype J := Fintype.ofFinite J; let _ : Fintype (Quotient s) := Fintype.ofFinite _
    let q := Fintype.card (Quotient s)
    let eqv : Fin q ≃ Quotient s := (Fintype.equivFin (Quotient s)).symm
    let P : Fin q → Set J := fun i ↦ {x : J | Quotient.mk s x = eqv i}
    have hP : Pairwise (Disjoint on P) := fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦
      hij (eqv.injective (hxi.symm.trans hxj))
    rw [isUnitPartitionMatroid_iff]
    refine ⟨q, P, fun _ ↦ 1, hP, fun _ ↦ le_rfl, Matroid.ext_indep (by simp [hE]) fun I _ ↦ ?_⟩
    have hcov : (Set.univ : Set J) ⊆ ⋃ i, P i := fun x _ ↦
      Set.mem_iUnion.mpr ⟨eqv.symm (Quotient.mk s x), (eqv.apply_symm_apply _).symm⟩
    rw [Matroid.partitionMatroid_indep_iff_of_subset hcov, and_iff_right (Set.subset_univ I)]
    constructor
    · intro hI i; rw [Nat.cast_one, Set.encard_le_one_iff]
      rintro x y ⟨hxI, hxP⟩ ⟨hyI, hyP⟩; by_contra hne
      have hC := ((hnl x).closure_eq_closure_iff_isCircuit_of_ne hne).mp
        (Quotient.exact (hxP.trans hyP.symm))
      exact hC.not_indep (hI.subset (Set.pair_subset hxI hyI))
    · intro hcap; by_contra hnot
      obtain ⟨C, hCI, hC⟩ := Matroid.Dep.exists_isCircuit_subset ⟨hnot, hE ▸ Set.subset_univ I⟩
      obtain ⟨x, hxC, y, hyC, hxy⟩ :=
        (Matroid.loopless_iff_forall_isCircuit.mp inferInstance) C hC
      have hC_eq : C = {x, y} := (Set.eq_of_subset_of_ncard_le (Set.pair_subset hxC hyC)
        ((Set.ncard_pair hxy).symm ▸ ncard_le_two_of_isKAlternatingOn_three h3 hC)
        C.toFinite).symm
      have hpar : M.closure {x} = M.closure {y} :=
        ((hnl x).closure_eq_closure_iff_isCircuit_of_ne hxy).mpr (hC_eq ▸ hC)
      let i := eqv.symm (Quotient.mk s x)
      have hxP : x ∈ P i := (eqv.apply_symm_apply _).symm
      have hle1 : (I ∩ P i).encard ≤ 1 := by simpa using hcap i
      exact hxy (Set.encard_le_one_iff.mp hle1 x y ⟨hCI hxC, hxP⟩
        ⟨hCI hyC, (Quotient.sound hpar).symm.trans hxP⟩)
  tfae_finish

/-- Sharpness witness for `loopless_matroid_rk_tfae`: `Matroid.unif 2 3` is a loopless matroid on
`Set.univ` with a circuit of size `3`, so its rank function is neither $3$-alternating nor
$\infty$-alternating, and it is not a unit-capacity partition matroid. -/
theorem unif_two_three_loopless_witness :
    (Matroid.unif 2 3).E = Set.univ ∧
      (Matroid.unif 2 3).Loopless ∧
      (Matroid.unif 2 3).IsCircuit Set.univ ∧
      (Set.univ : Set (Fin 3)).ncard = 3 ∧
      ¬ IsKAlternatingOn Set.univ 3 (fun X : Set (Fin 3) ↦ ((Matroid.unif 2 3).rk X : ℝ)) ∧
      ¬ IsInfAlternatingOn Set.univ (fun X : Set (Fin 3) ↦ ((Matroid.unif 2 3).rk X : ℝ)) ∧
      ¬ IsUnitPartitionMatroid (Matroid.unif 2 3) := by
  have hL : (Matroid.unif 2 3).Loopless :=
    Matroid.loopless_iff_forall_isCircuit.mpr fun C hC ↦ Set.one_lt_encard_iff_nontrivial.mp
      (by rw [(Matroid.unif_isCircuit_iff).mp hC]; decide)
  have hC : (Matroid.unif 2 3).IsCircuit Set.univ := by
    rw [Matroid.unif_isCircuit_iff]; simp [Set.encard_univ]; norm_num
  have hnot3 := not_isKAlternatingOn_three_unif_two_three_rk
  let _ := hL
  have htfae := loopless_matroid_rk_tfae (Matroid.unif 2 3) (Matroid.unif_ground 2 3)
  refine ⟨Matroid.unif_ground 2 3, hL, hC, by simp, hnot3,
    fun hinf ↦ hnot3 ((htfae.out 2 1).mp hinf), fun hunit ↦ hnot3 ((htfae.out 3 1).mp hunit)⟩

end LooplessMatroidRank

end Papers.arxiv_2406_04728
