module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Besselman, Mika Göös, Siyao Guo,
   Gilbert Maystre, Weiqiang Yuan, "Direct Sums for Parity Decision Trees", arXiv:2412.06552,
   https://arxiv.org/abs/2412.06552. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06552.CompressionView
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternative View (`Algorithm 4`) and Exact Conditional Distributions

Formalization of `algorithm:compressed_bounded_bias_alternative` (`altAlgQueriesAux`), the skew
query counter (`sqAlgQueriesAux`), query equivalence (`compressedBoundedAux_queries_eq_alt`), and
the exact conditional distribution characterizations (`claim:cR_equiv`, `claim:cX_equiv`,
`claim:alternative_distributions`) of Section 6.1 and Appendix A.5 of `arXiv:2412.06552`.

## Main definitions

* `altLoopStep`, `altAlgQueriesAux`: `Algorithm 4` query count.
* `sqAlgQueriesAux`: skew query counter matching `q(T_ρ, x)`.
* `explicitXWeight`, `explicitRWeight`: explicit densities of `\widehat{𝒳}^{v, p}` and
  `\widehat{ℛ}^{p, x}`.

## Main results

* `sqAlgQueriesAux_root_eq`: `sqAlgQueriesAux` equals `(pruneWithFixing ρ T).queriesMade x`.
* `compressedBoundedAux_queries_eq_alt`: `Algorithm 3` and `Algorithm 4` have equal expected
  query counts.
* `alternative_distributions`: exact one-step conditional factorization
  (`claim:alternative_distributions`).
-/

public section

namespace Papers.arxiv_2412_06552

open scoped BigOperators ENNReal NNReal
open Cslib.Probability

section CompressionDistributions

variable {ι β : Type*} [Fintype ι]

/-! ### `Algorithm 4`, Exact Conditional Distributions (`claim:alternative_distributions`), and
Efficiency (`lemma:efficiency_bounded_distribution`) -/

/-- Deterministic `for`-loop update of `Algorithm 4` given `ρ`: scans `L` until hitting the first
`j` with `ρ j = .star`, returning `(updated view p', coordinate queries made)`. -/
@[expose] noncomputable def altLoopStep (ρ : PartialFixing ι) :
    PartialView ι → List ι → PartialView ι × ℕ
  | p, [] => (p, 0)
  | p, j :: js =>
    let _ : DecidableEq ι := Classical.decEq ι
    if ρ j = .star then (Function.update p j TriState.star, 1)
    else
      let res := altLoopStep ρ (Function.update p j TriState.zero) js
      (res.1, res.2 + 1)

omit [Fintype ι] in
theorem altLoopStep_nil (ρ : PartialFixing ι) (p : PartialView ι) :
    altLoopStep ρ p [] = (p, 0) :=
  rfl

omit [Fintype ι] in
theorem altLoopStep_cons [DecidableEq ι] (ρ : PartialFixing ι) (p : PartialView ι)
    (j : ι) (js : List ι) :
    altLoopStep ρ p (j :: js) =
      if ρ j = .star then (Function.update p j TriState.star, 1)
      else
        let res := altLoopStep ρ (Function.update p j TriState.zero) js
        (res.1, res.2 + 1) := by
  conv_lhs => unfold altLoopStep
  exact congrArg (fun d : DecidableEq ι =>
    let _ : DecidableEq ι := d
    if ρ j = .star then (Function.update p j TriState.star, 1)
    else
      let res := altLoopStep ρ (Function.update p j TriState.zero) js
      (res.1, res.2 + 1)) (Subsingleton.elim (Classical.decEq ι) ‹DecidableEq ι›)

/-- Query count `B(x, ρ)` of `Algorithm 4` (`algorithm:compressed_bounded_bias_alternative`) on
input `(x, ρ)` starting from `(T, M, p)`. -/
@[expose] noncomputable def altAlgQueriesAux :
    ParityTree ι β → Submodule (ZMod 2) (ι → ZMod 2) → PartialView ι →
    (ι → ZMod 2) → PartialFixing ι → ℕ
  | .leaf _, _, _, _, _ => 0
  | .node a t₀ t₁, M, p, x, ρ =>
    let _ : DecidableEq ι := Classical.decEq ι
    let M' := M ⊔ Submodule.span (ZMod 2) {a}
    let D := (coordOrder ι).filter fun j => decide (j ∈ activeCoords M a p)
    if D = [] then
      if dotProduct a x = 0 then altAlgQueriesAux t₀ M' p x ρ
      else altAlgQueriesAux t₁ M' p x ρ
    else
      let (p', qLoop) := altLoopStep ρ p D
      let qSub :=
        if dotProduct a x = 0 then altAlgQueriesAux t₀ M' p' x ρ
        else altAlgQueriesAux t₁ M' p' x ρ
      qLoop + 1 + qSub

theorem altAlgQueriesAux_leaf (b : β) (M : Submodule (ZMod 2) (ι → ZMod 2))
    (p : PartialView ι) (x : ι → ZMod 2) (ρ : PartialFixing ι) :
    altAlgQueriesAux (.leaf b) M p x ρ = 0 :=
  rfl

theorem altAlgQueriesAux_node [DecidableEq ι] (a : ι → ZMod 2) (t₀ t₁ : ParityTree ι β)
    (M : Submodule (ZMod 2) (ι → ZMod 2)) (p : PartialView ι) (x : ι → ZMod 2)
    (ρ : PartialFixing ι) :
    altAlgQueriesAux (.node a t₀ t₁) M p x ρ =
      let M' := M ⊔ Submodule.span (ZMod 2) {a}
      let D := (coordOrder ι).filter fun j => decide (j ∈ activeCoords M a p)
      if D = [] then
        if dotProduct a x = 0 then altAlgQueriesAux t₀ M' p x ρ
        else altAlgQueriesAux t₁ M' p x ρ
      else
        let (p', qLoop) := altLoopStep ρ p D
        let qSub :=
          if dotProduct a x = 0 then altAlgQueriesAux t₀ M' p' x ρ
          else altAlgQueriesAux t₁ M' p' x ρ
        qLoop + 1 + qSub := by
  conv_lhs => unfold altAlgQueriesAux
  exact congrArg (fun d : DecidableEq ι =>
    let _ : DecidableEq ι := d
    let M' := M ⊔ Submodule.span (ZMod 2) {a}
    let D := (coordOrder ι).filter fun j => decide (j ∈ activeCoords M a p)
    if D = [] then
      if dotProduct a x = 0 then altAlgQueriesAux t₀ M' p x ρ
      else altAlgQueriesAux t₁ M' p x ρ
    else
      let (p', qLoop) := altLoopStep ρ p D
      let qSub :=
        if dotProduct a x = 0 then altAlgQueriesAux t₀ M' p' x ρ
        else altAlgQueriesAux t₁ M' p' x ρ
      qLoop + 1 + qSub) (Subsingleton.elim (Classical.decEq ι) ‹DecidableEq ι›)

/-- Query count `A(x, ρ)` of `Algorithm 2` (`algorithm:altervative_view`) on `(x, ρ)` starting
from `(T, M)`. -/
@[expose] noncomputable def sqAlgQueriesAux :
    ParityTree ι β → Submodule (ZMod 2) (ι → ZMod 2) → (ι → ZMod 2) → PartialFixing ι → ℕ
  | .leaf _, _, _, _ => 0
  | .node a t₀ t₁, M, x, ρ =>
    let M' := M ⊔ Submodule.span (ZMod 2) {a}
    let inc := if coordRank (fixingStarSet ρ) M' = coordRank (fixingStarSet ρ) M + 1 then 1 else 0
    let qSub :=
      if dotProduct a x = 0 then sqAlgQueriesAux t₀ M' x ρ
      else sqAlgQueriesAux t₁ M' x ρ
    inc + qSub

theorem sqAlgQueriesAux_leaf (b : β) (M : Submodule (ZMod 2) (ι → ZMod 2))
    (x : ι → ZMod 2) (ρ : PartialFixing ι) :
    sqAlgQueriesAux (.leaf b) M x ρ = 0 :=
  rfl

theorem sqAlgQueriesAux_node (a : ι → ZMod 2) (t₀ t₁ : ParityTree ι β)
    (M : Submodule (ZMod 2) (ι → ZMod 2)) (x : ι → ZMod 2) (ρ : PartialFixing ι) :
    sqAlgQueriesAux (.node a t₀ t₁) M x ρ =
      (if coordRank (fixingStarSet ρ) (M ⊔ Submodule.span (ZMod 2) {a}) =
          coordRank (fixingStarSet ρ) M + 1 then 1 else 0) +
        (if dotProduct a x = 0 then sqAlgQueriesAux t₀ (M ⊔ Submodule.span (ZMod 2) {a}) x ρ
         else sqAlgQueriesAux t₁ (M ⊔ Submodule.span (ZMod 2) {a}) x ρ) :=
  rfl

/-- `sqAlgQueriesAux T M x ρ + coordRank (fixingStarSet ρ) M` equals
`coordRank (fixingStarSet ρ) (M ⊔ span (pathQuerySet T x))`. -/
private theorem sqAlgQueriesAux_add_coordRank (T : ParityTree ι β) (x : ι → ZMod 2)
    (ρ : PartialFixing ι) :
    ∀ M : Submodule (ZMod 2) (ι → ZMod 2),
      sqAlgQueriesAux T M x ρ + coordRank (fixingStarSet ρ) M =
        coordRank (fixingStarSet ρ) (M ⊔ Submodule.span (ZMod 2) (pathQuerySet T x)) := by
  classical
  induction T with
  | leaf _ =>
    intro M; simp [sqAlgQueriesAux, pathQuerySet_leaf]
  | node a t₀ t₁ ih₀ ih₁ =>
    intro M
    have hle1 := coordRank_mono_sub (S := fixingStarSet ρ)
      (le_sup_left : M ≤ M ⊔ Submodule.span (ZMod 2) {a})
    have hle2 := coordRank_sup_singleton_le (fixingStarSet ρ) M a
    have hinc :
        (if coordRank (fixingStarSet ρ) (M ⊔ Submodule.span (ZMod 2) {a}) =
            coordRank (fixingStarSet ρ) M + 1 then 1 else 0) +
          coordRank (fixingStarSet ρ) M =
          coordRank (fixingStarSet ρ) (M ⊔ Submodule.span (ZMod 2) {a}) := by
      split_ifs <;> omega
    have hspan_ins : ∀ R : Set (ι → ZMod 2),
        M ⊔ Submodule.span (ZMod 2) (insert a R) =
          (M ⊔ Submodule.span (ZMod 2) {a}) ⊔ Submodule.span (ZMod 2) R := fun R => by
      rw [Submodule.span_insert, sup_assoc]
    simp only [sqAlgQueriesAux, pathQuerySet_node]
    by_cases hax : dotProduct a x = 0
    · simp only [hax, ↓reduceIte, hspan_ins]
      have h := ih₀ (M ⊔ Submodule.span (ZMod 2) {a})
      omega
    · simp only [hax, ↓reduceIte, hspan_ins]
      have h := ih₁ (M ⊔ Submodule.span (ZMod 2) {a})
      omega

theorem sqAlgQueriesAux_root_eq (T : ParityTree ι β) {x : ι → ZMod 2} {ρ : PartialFixing ι}
    (hx : x ∈ fixSubcube ρ) :
    sqAlgQueriesAux T ⊥ x ρ = (pruneWithFixing ρ T).queriesMade x := by
  have h := sqAlgQueriesAux_add_coordRank T x ρ ⊥
  rw [bot_sup_eq, coordRank_eq_finrank_maskByFixing,
    ← queriesMade_pruneWithFixing_eq_finrank T hx] at h
  have h0 : coordRank (fixingStarSet ρ) (⊥ : Submodule (ZMod 2) (ι → ZMod 2)) = 0 :=
    coordRank_bot (fixingStarSet ρ)
  omega

/-- Exact weight of the explicit distribution `\widehat{𝒳}^{v, p}` (`claim:cX_equiv`):
`1_{x ∈ A ∧ x|_{S(p, 0)} = 0} · ∏_{j ∈ S(p, ?)} μ_j(x_j)`. -/
@[expose] noncomputable def explicitXWeight (μ : PMF (ι → ZMod 2))
    (A : AffineSubspace (ZMod 2) (ι → ZMod 2)) (p : PartialView ι) (x : ι → ZMod 2) : ℝ :=
  let _ := Classical.propDecidable
  if x ∈ A ∧ ∀ j ∈ viewZero p, x j = 0 then
    ∏ j ∈ viewUnknown p, (μ.map (fun y => y j) (x j)).toReal
  else 0

theorem explicitXWeight_eq (μ : PMF (ι → ZMod 2)) (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (p : PartialView ι) (x : ι → ZMod 2) [Decidable (x ∈ A ∧ ∀ j ∈ viewZero p, x j = 0)] :
    explicitXWeight μ A p x =
      if x ∈ A ∧ ∀ j ∈ viewZero p, x j = 0 then
        ∏ j ∈ viewUnknown p, (μ.map (fun y => y j) (x j)).toReal
      else 0 := by
  unfold explicitXWeight
  by_cases h : x ∈ A ∧ ∀ j ∈ viewZero p, x j = 0
  · exact ((@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn => (hn h).elim).trans
      (ite_eq_left_iff.mpr fun hn => (hn h).elim).symm
  · exact ((@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hp => (h hp).elim).trans
      (ite_eq_right_iff.mpr fun hp => (h hp).elim).symm

/-- Exact weight of the explicit conditional fixing distribution `\widehat{ℛ}^{p, x}`
(`claim:cR_equiv`): fixes `ρ_j = p_j` on `S(p, ≠ ?)` and uses `ℛ_μ^x` on `S(p, ?)`. -/
@[expose] noncomputable def explicitRWeight (μ : PMF (ι → ZMod 2)) (p : PartialView ι)
    (x : ι → ZMod 2) (ρ : PartialFixing ι) : ℝ :=
  let _ := Classical.propDecidable
  if FixingConsistent ρ p then
    ∏ j ∈ viewUnknown p,
      if x j = 1 then (if ρ j = .star then (1 : ℝ) else 0)
      else (if ρ j = .star then condStarProb μ j else 1 - condStarProb μ j)
  else 0

theorem explicitRWeight_of_consistent {μ : PMF (ι → ZMod 2)} {p : PartialView ι}
    {x : ι → ZMod 2} {ρ : PartialFixing ι} (hc : FixingConsistent ρ p) :
    explicitRWeight μ p x ρ =
      ∏ j ∈ viewUnknown p,
        if x j = 1 then (if ρ j = .star then (1 : ℝ) else 0)
        else (if ρ j = .star then condStarProb μ j else 1 - condStarProb μ j) := by
  unfold explicitRWeight
  refine ((@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn => (hn hc).elim).trans
    ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hx : x j = 1 <;> by_cases hρ : ρ j = .star <;> simp [hx, hρ]

theorem explicitRWeight_of_not_consistent {μ : PMF (ι → ZMod 2)} {p : PartialView ι}
    {x : ι → ZMod 2} {ρ : PartialFixing ι} (hnc : ¬FixingConsistent ρ p) :
    explicitRWeight μ p x ρ = 0 := by
  unfold explicitRWeight
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hp => (hnc hp).elim

theorem explicitXWeight_nonneg (μ : PMF (ι → ZMod 2)) (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (p : PartialView ι) (x : ι → ZMod 2) : 0 ≤ explicitXWeight μ A p x := by
  classical
  rw [explicitXWeight_eq]
  split_ifs
  · exact Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  · exact le_rfl

theorem explicitRWeight_nonneg (μ : PMF (ι → ZMod 2)) (p : PartialView ι) (x : ι → ZMod 2)
    (ρ : PartialFixing ι) : 0 ≤ explicitRWeight μ p x ρ := by
  by_cases hc : FixingConsistent ρ p
  · rw [explicitRWeight_of_consistent hc]
    refine Finset.prod_nonneg fun j _ => ?_
    have h0 := condStarProb_nonneg μ j
    have h1 := condStarProb_le_one μ j
    split_ifs <;> linarith
  · rw [explicitRWeight_of_not_consistent hc]

theorem sum_explicitRWeight_eq_one [DecidableEq ι] (μ : PMF (ι → ZMod 2)) (p : PartialView ι)
    (x : ι → ZMod 2) :
    ∑ ρ : PartialFixing ι, explicitRWeight μ p x ρ = 1 := by
  classical
  let w : ι → FixingVal → ℝ := fun j v =>
    match p j with
    | .zero => if v = .zero then 1 else 0
    | .star => if v = .star then 1 else 0
    | .unknown =>
      if x j = 1 then (if v = .star then 1 else 0)
      else (if v = .star then condStarProb μ j else 1 - condStarProb μ j)
  have hterm : ∀ ρ : PartialFixing ι, explicitRWeight μ p x ρ = ∏ j : ι, w j (ρ j) := by
    intro ρ
    by_cases hc : FixingConsistent ρ p
    · rw [explicitRWeight_of_consistent hc]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : ι => p j = .unknown)]
      have h1 : (∏ j ∈ Finset.univ.filter (fun j : ι => p j = .unknown), w j (ρ j)) =
          ∏ j ∈ viewUnknown p,
            if x j = 1 then (if ρ j = .star then (1 : ℝ) else 0)
            else (if ρ j = .star then condStarProb μ j else 1 - condStarProb μ j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hpu : p j = .unknown := (Finset.mem_filter.mp hj).2
        simp [w, hpu]
      have h2 : (∏ j ∈ Finset.univ.filter (fun j : ι => ¬p j = .unknown), w j (ρ j)) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hnu : p j ≠ .unknown := (Finset.mem_filter.mp hj).2
        cases hp : p j
        · simp [w, hp, (hc j).1 hp]
        · simp [w, hp, (hc j).2 hp]
        · exact (hnu hp).elim
      rw [h1, h2, mul_one]
    · rw [explicitRWeight_of_not_consistent hc]
      have hex : ∃ j₀ : ι, (p j₀ = .zero ∧ ρ j₀ ≠ .zero) ∨ (p j₀ = .star ∧ ρ j₀ ≠ .star) := by
        by_contra! hall
        exact hc hall
      obtain ⟨j₀, ⟨hp, hne⟩ | ⟨hp, hne⟩⟩ := hex
      · symm; exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [w, hp, hne])
      · symm; exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [w, hp, hne])
  simp_rw [hterm, ← Fintype.prod_sum w]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [show (Finset.univ : Finset FixingVal) = {FixingVal.zero, FixingVal.star} by rfl,
    Finset.sum_pair (by decide : FixingVal.zero ≠ FixingVal.star)]
  cases hp : p j <;> simp [w, hp]
  split_ifs <;> ring

theorem sum_explicitXWeight_eq_one [DecidableEq ι] {μ : PMF (ι → ZMod 2)}
    {M : Submodule (ZMod 2) (ι → ZMod 2)} {A : AffineSubspace (ZMod 2) (ι → ZMod 2)}
    {p : PartialView ι} (hinv : RankInvariant M p) (hdir : A.direction = orthSub M)
    (hne : ∃ x₀ ∈ A, ∀ j ∈ viewZero p, x₀ j = 0) :
    ∑ x : ι → ZMod 2, explicitXWeight μ A p x = 1 := by
  classical
  let e : {x : ι → ZMod 2 // x ∈ A ∧ ∀ j ∈ viewZero p, x j = 0} ≃ (viewUnknown p → ZMod 2) :=
    Equiv.ofBijective _ (equiv_unknown_of_rankInvariant hinv hdir hne)
  have hsum_sub :
      (∑ x : ι → ZMod 2, explicitXWeight μ A p x) =
        ∑ x : {x : ι → ZMod 2 // x ∈ A ∧ ∀ j ∈ viewZero p, x j = 0},
          ∏ j : viewUnknown p, (μ.map (fun y => y j.1) (e x j)).toReal := by
    simp only [explicitXWeight_eq]
    rw [← Finset.sum_filter]
    let S := Finset.univ.filter fun x : ι → ZMod 2 => x ∈ A ∧ ∀ j ∈ viewZero p, x j = 0
    have h1 : (∑ x ∈ S, ∏ j ∈ viewUnknown p, (μ.map (fun y => y j) (x j)).toReal) =
        ∑ x : S, ∏ j ∈ viewUnknown p, (μ.map (fun y => y j) (x.1 j)).toReal :=
      (Finset.sum_coe_sort S _).symm
    let eS : S ≃ {x : ι → ZMod 2 // x ∈ A ∧ ∀ j ∈ viewZero p, x j = 0} :=
      Equiv.subtypeEquivRight fun x => by simp [S]
    change (∑ x ∈ S, ∏ j ∈ viewUnknown p, (μ.map (fun y => y j) (x j)).toReal) = _
    rw [h1]
    refine Fintype.sum_equiv eS _ _ fun x => ?_
    exact (Finset.prod_coe_sort (viewUnknown p)
      (fun j => (μ.map (fun y => y j) (x.1 j)).toReal)).symm
  rw [hsum_sub, Fintype.sum_equiv e _ (fun w => ∏ j : viewUnknown p,
      (μ.map (fun y => y j.1) (w j)).toReal) (fun _ => rfl),
    ← Fintype.prod_sum (fun (j : viewUnknown p) (b : ZMod 2) => (μ.map (fun y => y j.1) b).toReal)]
  refine Finset.prod_eq_one fun j _ => PMF.sum_toReal _

/-- **Equivalence of `Algorithm 3` and `Algorithm 4` expected queries**: for any state
`(T, M, A, p)` and any `x ∈ A` with `∀ j ∈ viewZero p, x j = 0`, the expected queries of
`compressedBoundedAux` at `x` equal the expectation over `ρ ~ \widehat{ℛ}^{p, x}` of
`altAlgQueriesAux T M p x ρ`. -/
theorem compressedBoundedAux_queries_eq_alt [DecidableEq ι] (μ : PMF (ι → ZMod 2))
    (T : ParityTree ι β) :
    ∀ (M : Submodule (ZMod 2) (ι → ZMod 2)) (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
      (p : PartialView ι) (x : ι → ZMod 2),
      RankInvariant M p → A.direction = orthSub M →
      x ∈ A → (∀ j ∈ viewZero p, x j = 0) →
      ∑ T' ∈ (compressedBoundedAux μ T M A p).supportFinset,
          ((compressedBoundedAux μ T M A p).toPMF T').toReal * (T'.queriesMade x : ℝ) =
        ∑ ρ : PartialFixing ι, explicitRWeight μ p x ρ * (altAlgQueriesAux T M p x ρ : ℝ) := by
  classical
  induction T with
  | leaf b =>
    intro M A p x _ _ _ _
    simp only [compressedBoundedAux_leaf, altAlgQueriesAux_leaf, Nat.cast_zero, mul_zero,
      Finset.sum_const_zero]
    have hs : (RandParityTree.pure (ParityTree.leaf b : ParityTree ι β)).supportFinset =
        {ParityTree.leaf b} := by ext T'; simp [RandParityTree.toPMF_pure]
    rw [hs, Finset.sum_singleton]; simp
  | node a t₀ t₁ ih₀ ih₁ =>
    intro M A p x hinv hdir hxA hxz
    set M' := M ⊔ Submodule.span (ZMod 2) {a}
    set D := (coordOrder ι).filter fun j => decide (j ∈ activeCoords M a p)
    have hdir_b : ∀ (b : ZMod 2) (hb : dotProduct a x = b),
        (A ⊓ ParityTree.parityHyperplane a b).direction = orthSub M' := by
      intro b hb
      have hxH : x ∈ ParityTree.parityHyperplane a b :=
        (ParityTree.mem_parityHyperplane a b x).mpr hb
      rw [AffineSubspace.direction_inf_of_mem hxA hxH, hdir, direction_parityHyperplane hxH,
        ← orthSub_sup]
    have hnode_q : ∀ (p' : PartialView ι),
        RankInvariant M' p' → (∀ j ∈ viewZero p', x j = 0) →
        ∑ T' ∈ (nodeRandTree a
          (compressedBoundedAux μ t₀ M' (A ⊓ ParityTree.parityHyperplane a 0) p')
          (compressedBoundedAux μ t₁ M' (A ⊓ ParityTree.parityHyperplane a 1) p')).supportFinset,
            ((nodeRandTree a
              (compressedBoundedAux μ t₀ M' (A ⊓ ParityTree.parityHyperplane a 0) p')
              (compressedBoundedAux μ t₁ M'
                (A ⊓ ParityTree.parityHyperplane a 1) p')).toPMF T').toReal *
              (T'.queriesMade x : ℝ) =
          1 + ∑ ρ : PartialFixing ι, explicitRWeight μ p' x ρ *
            ((if dotProduct a x = 0 then altAlgQueriesAux t₀ M' p' x ρ
              else altAlgQueriesAux t₁ M' p' x ρ : ℕ) : ℝ) := by
      intro p' hinv' hxz'
      rw [nodeRandTree_expect]
      by_cases hax : dotProduct a x = 0
      · have hq : ∀ T₀ T₁ : ParityTree ι β,
            ((ParityTree.node a T₀ T₁).queriesMade x : ℝ) = 1 + (T₀.queriesMade x : ℝ) :=
          fun T₀ T₁ => by simp [ParityTree.queriesMade_node, hax, add_comm]
        simp_rw [hq, ← Finset.sum_mul, RandParityTree.sum_supportFinset_toReal, one_mul,
          mul_add, Finset.sum_add_distrib, mul_one, RandParityTree.sum_supportFinset_toReal]
        simp only [hax, ↓reduceIte]
        congr 1
        exact ih₀ M' (A ⊓ ParityTree.parityHyperplane a 0) p' x hinv' (hdir_b 0 hax)
          ⟨hxA, (ParityTree.mem_parityHyperplane a 0 x).mpr hax⟩ hxz'
      · have hax1 : dotProduct a x = 1 := (zmod2_eq_zero_or_one _).resolve_left hax
        have hq : ∀ T₀ T₁ : ParityTree ι β,
            ((ParityTree.node a T₀ T₁).queriesMade x : ℝ) = 1 + (T₁.queriesMade x : ℝ) :=
          fun T₀ T₁ => by simp [ParityTree.queriesMade_node, hax, add_comm]
        simp_rw [hq, mul_add, Finset.sum_add_distrib, mul_one,
          RandParityTree.sum_supportFinset_toReal, ← Finset.sum_mul,
          RandParityTree.sum_supportFinset_toReal, one_mul]
        simp only [hax, ↓reduceIte]
        congr 1
        exact ih₁ M' (A ⊓ ParityTree.parityHyperplane a 1) p' x hinv' (hdir_b 1 hax1)
          ⟨hxA, (ParityTree.mem_parityHyperplane a 1 x).mpr hax1⟩ hxz'
    simp only [compressedBoundedAux_node, altAlgQueriesAux_node]
    have hD_eq : ((coordOrder ι).filter fun j => decide (j ∈ activeCoords M a p)) = D := rfl
    by_cases hD : D = []
    · simp only [hD_eq, hD, ↓reduceIte]
      have hD_empty : activeCoords M a p = ∅ := by
        ext j; simp only [Finset.notMem_empty, iff_false]
        intro hj
        have hmem : j ∈ D := List.mem_filter.mpr ⟨mem_coordOrder j, decide_eq_true hj⟩
        rw [hD] at hmem; simp at hmem
      obtain ⟨hinv', hcr⟩ := (rank_invariant hinv).1 hD_empty
      have hinf := inferredBit_eq_dotProduct hdir hcr hxA hxz
      by_cases hax : dotProduct a x = 0
      · have hb : inferredBit A p a = 0 := hinf.trans hax
        simp only [hb, hax, ↓reduceIte]
        exact ih₀ M' (A ⊓ ParityTree.parityHyperplane a 0) p x hinv' (hdir_b 0 hax)
          ⟨hxA, (ParityTree.mem_parityHyperplane a 0 x).mpr hax⟩ hxz
      · have hax1 : dotProduct a x = 1 := (zmod2_eq_zero_or_one _).resolve_left hax
        have hb : inferredBit A p a ≠ 0 := by rw [hinf]; exact hax
        simp only [hb, hax, ↓reduceIte]
        exact ih₁ M' (A ⊓ ParityTree.parityHyperplane a 1) p x hinv' (hdir_b 1 hax1)
          ⟨hxA, (ParityTree.mem_parityHyperplane a 1 x).mpr hax1⟩ hxz
    · simp only [hD_eq, hD, ↓reduceIte]
      -- Single-coordinate splitting of `explicitRWeight μ q x ρ` at an unknown `j`!
      have hR_split : ∀ (q : PartialView ι) (j : ι), q j = .unknown →
          ∀ ρ : PartialFixing ι,
            explicitRWeight μ q x ρ =
              (if x j = 1 then (1 : ℝ) else condStarProb μ j) *
                explicitRWeight μ (Function.update q j TriState.star) x ρ +
              (if x j = 1 then (0 : ℝ) else 1 - condStarProb μ j) *
                explicitRWeight μ (Function.update q j TriState.zero) x ρ := by
        intro q j hqj ρ
        have hjU : j ∈ viewUnknown q := mem_viewUnknown.mpr hqj
        have hU_upd : ∀ v : TriState, v ≠ .unknown →
            viewUnknown (Function.update q j v) = (viewUnknown q).erase j := fun v hv => by
          ext k
          simp only [mem_viewUnknown, Finset.mem_erase]
          by_cases hkj : k = j
          · subst hkj; simp [hv]
          · simp [hkj]
        have hcons_iff : ∀ (v : TriState) (fv : FixingVal),
            (v = .zero ∧ fv = .zero ∨ v = .star ∧ fv = .star) →
            (FixingConsistent ρ (Function.update q j v) ↔ FixingConsistent ρ q ∧ ρ j = fv) := by
          intro v fv hvf
          constructor
          · intro hc
            refine ⟨fun k => ?_, ?_⟩
            · by_cases hkj : k = j
              · subst hkj; simp [hqj]
              · simpa [Function.update_of_ne hkj] using hc k
            · rcases hvf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (hc j).1 (by simp)
              · exact (hc j).2 (by simp)
          · rintro ⟨hc, hρj⟩ k
            by_cases hkj : k = j
            · subst hkj
              rcases hvf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hρj]
            · simpa [Function.update_of_ne hkj] using hc k
        by_cases hc : FixingConsistent ρ q
        · have hmul := Finset.mul_prod_erase (viewUnknown q)
            (fun k : ι =>
              if x k = 1 then (if ρ k = .star then (1 : ℝ) else 0)
              else (if ρ k = .star then condStarProb μ k else 1 - condStarProb μ k)) hjU
          cases hρj : ρ j
          · have hcs : ¬FixingConsistent ρ (Function.update q j TriState.star) := by
              rw [hcons_iff TriState.star FixingVal.star (Or.inr ⟨rfl, rfl⟩)]; simp [hρj]
            have hc0 : FixingConsistent ρ (Function.update q j TriState.zero) := by
              rw [hcons_iff TriState.zero FixingVal.zero (Or.inl ⟨rfl, rfl⟩)]; exact ⟨hc, hρj⟩
            rw [explicitRWeight_of_consistent hc, explicitRWeight_of_not_consistent hcs,
              explicitRWeight_of_consistent hc0, hU_upd TriState.zero (by decide)]
            simp [hρj, ← hmul]
          · have hcs : FixingConsistent ρ (Function.update q j TriState.star) := by
              rw [hcons_iff TriState.star FixingVal.star (Or.inr ⟨rfl, rfl⟩)]; exact ⟨hc, hρj⟩
            have hc0 : ¬FixingConsistent ρ (Function.update q j TriState.zero) := by
              rw [hcons_iff TriState.zero FixingVal.zero (Or.inl ⟨rfl, rfl⟩)]; simp [hρj]
            rw [explicitRWeight_of_consistent hc, explicitRWeight_of_consistent hcs,
              explicitRWeight_of_not_consistent hc0, hU_upd TriState.star (by decide)]
            simp [hρj, ← hmul]
        · have hcs : ¬FixingConsistent ρ (Function.update q j TriState.star) := by
            rw [hcons_iff TriState.star FixingVal.star (Or.inr ⟨rfl, rfl⟩)]; simp [hc]
          have hc0 : ¬FixingConsistent ρ (Function.update q j TriState.zero) := by
            rw [hcons_iff TriState.zero FixingVal.zero (Or.inl ⟨rfl, rfl⟩)]; simp [hc]
          simp [explicitRWeight_of_not_consistent hc, explicitRWeight_of_not_consistent hcs,
            explicitRWeight_of_not_consistent hc0]
      -- Induct on the loop list `L ⊆ D`!
      have hloop : ∀ (L : List ι) (q : PartialView ι),
          (∀ j ∈ L, j ∈ activeCoords M a p) →
          (∀ j ∈ L, q j = .unknown) →
          L.Nodup →
          viewStar q = viewStar p →
          viewNeZero q ⊆ viewNeZero p →
          (viewNeZero q \ {j | j ∈ L}.toFinset = viewNeZero p \ activeCoords M a p) →
          (∀ j ∈ viewZero q, x j = 0) →
          ∑ T' ∈ (forLoopBounded μ (fun p' =>
              nodeRandTree a
                (compressedBoundedAux μ t₀ M' (A ⊓ ParityTree.parityHyperplane a 0) p')
                (compressedBoundedAux μ t₁ M' (A ⊓ ParityTree.parityHyperplane a 1) p'))
              q L).supportFinset,
            ((forLoopBounded μ (fun p' =>
              nodeRandTree a
                (compressedBoundedAux μ t₀ M' (A ⊓ ParityTree.parityHyperplane a 0) p')
                (compressedBoundedAux μ t₁ M' (A ⊓ ParityTree.parityHyperplane a 1) p'))
              q L).toPMF T').toReal * (T'.queriesMade x : ℝ) =
          ∑ ρ : PartialFixing ι, explicitRWeight μ q x ρ *
            (((altLoopStep ρ q L).2 + 1 +
              if dotProduct a x = 0 then altAlgQueriesAux t₀ M' (altLoopStep ρ q L).1 x ρ
              else altAlgQueriesAux t₁ M' (altLoopStep ρ q L).1 x ρ : ℕ) : ℝ) := by
        intro L
        induction L with
        | nil =>
          intro q _ _ _ hstar _ hdiff hxzq
          simp only [forLoopBounded_nil, altLoopStep_nil, zero_add, Nat.cast_add, Nat.cast_one]
          have hne0' : viewNeZero q = viewNeZero p \ activeCoords M a p := by simpa using hdiff
          rw [hnode_q q ((rank_invariant hinv).2.1 q hstar hne0') hxzq]
          simp_rw [mul_add, Finset.sum_add_distrib, mul_one, sum_explicitRWeight_eq_one]
        | cons j js ihL =>
          intro q hLsub hLunk hLnd hstar hne0_sub hdiff hxzq
          have hjD : j ∈ activeCoords M a p := hLsub j (by simp)
          have hqj : q j = .unknown := hLunk j (by simp)
          have hj_not_js : j ∉ js := (List.nodup_cons.mp hLnd).1
          set pStar := Function.update q j TriState.star
          set pZero := Function.update q j TriState.zero
          have hinv_star : RankInvariant M' pStar := by
            refine (rank_invariant hinv).2.2 j pStar hjD ?_ ?_
            · ext k
              simp only [pStar, mem_viewStar, Finset.mem_insert]
              by_cases hkj : k = j
              · subst hkj; simp
              · have hqk : q k = .star ↔ p k = .star := by
                  simpa [mem_viewStar] using congr_arg (k ∈ ·) hstar
                simp [hkj, hqk]
            · intro k hk
              simp only [pStar, mem_viewNeZero] at hk
              by_cases hkj : k = j
              · subst hkj
                have hu := mem_viewUnknown.mp (activeCoords_subset_unknown M a p hjD)
                simp [mem_viewNeZero, hu]
              · simp only [Function.update_of_ne hkj] at hk
                exact hne0_sub (mem_viewNeZero.mpr hk)
          have hxz_star : ∀ k ∈ viewZero pStar, x k = 0 := by
            intro k hk
            simp only [pStar, mem_viewZero] at hk
            by_cases hkj : k = j
            · subst hkj; simp at hk
            · simp only [Function.update_of_ne hkj] at hk
              exact hxzq k (mem_viewZero.mpr hk)
          -- Evaluate the RHS via `hR_split q j hqj`!
          have hrhs_split :
              (∑ ρ : PartialFixing ι, explicitRWeight μ q x ρ *
                  (((altLoopStep ρ q (j :: js)).2 + 1 +
                    if dotProduct a x =
                      0 then altAlgQueriesAux t₀ M' (altLoopStep ρ q (j :: js)).1 x ρ
                    else altAlgQueriesAux t₁ M' (altLoopStep ρ q (j :: js)).1 x ρ : ℕ) : ℝ)) =
                1 +
                (if x j = 1 then (1 : ℝ) else condStarProb μ j) *
                  (1 + ∑ ρ : PartialFixing ι, explicitRWeight μ pStar x ρ *
                    ((if dotProduct a x = 0 then altAlgQueriesAux t₀ M' pStar x ρ
                      else altAlgQueriesAux t₁ M' pStar x ρ : ℕ) : ℝ)) +
                (if x j = 1 then (0 : ℝ) else 1 - condStarProb μ j) *
                  (∑ ρ : PartialFixing ι, explicitRWeight μ pZero x ρ *
                    (((altLoopStep ρ pZero js).2 + 1 +
                      if dotProduct a x =
                        0 then altAlgQueriesAux t₀ M' (altLoopStep ρ pZero js).1 x ρ
                      else altAlgQueriesAux t₁ M' (altLoopStep ρ pZero js).1 x ρ : ℕ) : ℝ)) := by
            simp_rw [hR_split q j hqj, add_mul, Finset.sum_add_distrib, mul_assoc,
              ← Finset.mul_sum]
            have hstar_sum :
                (∑ ρ : PartialFixing ι, explicitRWeight μ pStar x ρ *
                    (((altLoopStep ρ q (j :: js)).2 + 1 +
                      if dotProduct a x =
                        0 then altAlgQueriesAux t₀ M' (altLoopStep ρ q (j :: js)).1 x ρ
                      else altAlgQueriesAux t₁ M' (altLoopStep ρ q (j :: js)).1 x ρ : ℕ) : ℝ)) =
                  2 + ∑ ρ : PartialFixing ι, explicitRWeight μ pStar x ρ *
                    ((if dotProduct a x = 0 then altAlgQueriesAux t₀ M' pStar x ρ
                      else altAlgQueriesAux t₁ M' pStar x ρ : ℕ) : ℝ) := by
              have hcongr :
                  (∑ ρ : PartialFixing ι, explicitRWeight μ pStar x ρ *
                      (((altLoopStep ρ q (j :: js)).2 + 1 +
                        if dotProduct a x =
                          0 then altAlgQueriesAux t₀ M' (altLoopStep ρ q (j :: js)).1 x ρ
                        else altAlgQueriesAux t₁ M' (altLoopStep ρ q (j :: js)).1 x ρ : ℕ) : ℝ)) =
                    ∑ ρ : PartialFixing ι, explicitRWeight μ pStar x ρ *
                      (2 + ((if dotProduct a x = 0 then altAlgQueriesAux t₀ M' pStar x ρ
                        else altAlgQueriesAux t₁ M' pStar x ρ : ℕ) : ℝ)) := by
                refine Finset.sum_congr rfl fun ρ _ => ?_
                by_cases hc : FixingConsistent ρ pStar
                · have hρs : ρ j = .star := (hc j).2 (by simp [pStar])
                  simp only [altLoopStep_cons, hρs, ↓reduceIte]; push_cast; ring
                · simp [explicitRWeight_of_not_consistent hc]
              rw [hcongr]
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
                sum_explicitRWeight_eq_one, one_mul]
            have hzero_sum :
                (∑ ρ : PartialFixing ι, explicitRWeight μ pZero x ρ *
                    (((altLoopStep ρ q (j :: js)).2 + 1 +
                      if dotProduct a x =
                        0 then altAlgQueriesAux t₀ M' (altLoopStep ρ q (j :: js)).1 x ρ
                      else altAlgQueriesAux t₁ M' (altLoopStep ρ q (j :: js)).1 x ρ : ℕ) : ℝ)) =
                  1 + ∑ ρ : PartialFixing ι, explicitRWeight μ pZero x ρ *
                    (((altLoopStep ρ pZero js).2 + 1 +
                      if dotProduct a x =
                        0 then altAlgQueriesAux t₀ M' (altLoopStep ρ pZero js).1 x ρ
                      else altAlgQueriesAux t₁ M' (altLoopStep ρ pZero js).1 x ρ : ℕ) : ℝ) := by
              have hcongr :
                  (∑ ρ : PartialFixing ι, explicitRWeight μ pZero x ρ *
                      (((altLoopStep ρ q (j :: js)).2 + 1 +
                        if dotProduct a x =
                          0 then altAlgQueriesAux t₀ M' (altLoopStep ρ q (j :: js)).1 x ρ
                        else altAlgQueriesAux t₁ M' (altLoopStep ρ q (j :: js)).1 x ρ : ℕ) : ℝ)) =
                    ∑ ρ : PartialFixing ι, explicitRWeight μ pZero x ρ *
                      (1 + (((altLoopStep ρ pZero js).2 + 1 +
                        if dotProduct a x =
                          0 then altAlgQueriesAux t₀ M' (altLoopStep ρ pZero js).1 x ρ
                        else altAlgQueriesAux t₁ M' (altLoopStep ρ pZero js).1 x ρ : ℕ) : ℝ)) := by
                refine Finset.sum_congr rfl fun ρ _ => ?_
                by_cases hc : FixingConsistent ρ pZero
                · have hρ0 : ρ j = .zero := (hc j).1 (by simp [pZero])
                  simp only [altLoopStep_cons, hρ0, show FixingVal.zero ≠ FixingVal.star by decide,
                    ↓reduceIte, pZero]; push_cast; ring
                · simp [explicitRWeight_of_not_consistent hc]
              rw [hcongr]
              simp_rw [mul_add, Finset.sum_add_distrib, mul_one, sum_explicitRWeight_eq_one]
            rw [hstar_sum, hzero_sum]
            split_ifs <;> ring
          rw [hrhs_split, forLoopBounded_cons, nodeRandTree_expect]
          by_cases hxj : x j = 0
          · have hxj1 : x j ≠ 1 := by rw [hxj]; decide
            have hq : ∀ T₀ T₁ : ParityTree ι β,
                ((ParityTree.node (Pi.single j 1) T₀ T₁).queriesMade x : ℝ) =
                  1 + (T₀.queriesMade x : ℝ) := fun T₀ T₁ => by
              simp [ParityTree.queriesMade_node, single_dotProduct, hxj, add_comm]
            simp_rw [hq, ← Finset.sum_mul, RandParityTree.sum_supportFinset_toReal, one_mul,
              mul_add, Finset.sum_add_distrib, mul_one, RandParityTree.sum_supportFinset_toReal]
            simp only [hxj1, ↓reduceIte]
            rw [biasedMixRandTree_expect, hnode_q pStar hinv_star hxz_star,
              ihL pZero (fun k hk => hLsub k (List.mem_cons_of_mem j hk))
                (fun k hk => by
                  have hkj : k ≠ j := fun h => hj_not_js (h ▸ hk)
                  simp [pZero, Function.update_of_ne hkj, hLunk k (List.mem_cons_of_mem j hk)])
                (List.nodup_cons.mp hLnd).2
                (by
                  ext k; simp only [pZero, mem_viewStar]
                  by_cases hkj : k = j
                  · subst hkj
                    have hu := mem_viewUnknown.mp (activeCoords_subset_unknown M a p hjD)
                    simp [hu]
                  · have hqk : q k = .star ↔ p k = .star := by
                      simpa [mem_viewStar] using congr_arg (k ∈ ·) hstar
                    simp [Function.update_of_ne hkj, hqk])
                (by
                  intro k hk
                  simp only [pZero, mem_viewNeZero] at hk
                  by_cases hkj : k = j
                  · subst hkj; simp at hk
                  · simp only [Function.update_of_ne hkj] at hk
                    exact hne0_sub (mem_viewNeZero.mpr hk))
                (by
                  rw [← hdiff]; ext k
                  simp only [pZero, Finset.mem_sdiff, Set.mem_toFinset, Set.mem_ofPred_eq,
                    mem_viewNeZero, List.mem_cons, not_or]
                  by_cases hkj : k = j
                  · subst hkj; simp
                  · simp [hkj])
                (by
                  intro k hk
                  simp only [pZero, mem_viewZero] at hk
                  by_cases hkj : k = j
                  · subst hkj; exact hxj
                  · simp only [Function.update_of_ne hkj] at hk
                    exact hxzq k (mem_viewZero.mpr hk))]
            ring
          · have hxj1 : x j = 1 := (zmod2_eq_zero_or_one _).resolve_left hxj
            have hq : ∀ T₀ T₁ : ParityTree ι β,
                ((ParityTree.node (Pi.single j 1) T₀ T₁).queriesMade x : ℝ) =
                  1 + (T₁.queriesMade x : ℝ) := fun T₀ T₁ => by
              simp [ParityTree.queriesMade_node, single_dotProduct, hxj, add_comm]
            simp_rw [hq, mul_add, Finset.sum_add_distrib, mul_one,
              RandParityTree.sum_supportFinset_toReal, ← Finset.sum_mul,
              RandParityTree.sum_supportFinset_toReal, one_mul]
            simp only [hxj1, ↓reduceIte, zero_mul, add_zero, one_mul]
            rw [hnode_q pStar hinv_star hxz_star]
      exact hloop D p (fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2)
        (fun j hj => (Finset.mem_filter.mp (activeCoords_subset_unknown M a p
          (of_decide_eq_true (List.mem_filter.mp hj).2))).2)
        (nodup_coordOrder.filter _) rfl (Finset.Subset.refl _) (by
          ext j
          simp only [Finset.mem_sdiff, Set.mem_toFinset, Set.mem_ofPred_eq, D, List.mem_filter,
            mem_coordOrder, true_and, decide_eq_true_eq]) hxz

/-- **Exact one-step transition factorization** (core of `claim:cR_equiv`, `claim:cX_equiv`, and
`claim:alternative_distributions`): under `(x, ρ) ~ (explicitXWeight, explicitRWeight)`,
conditioning on `FixingConsistent ρ p'` and `dotProduct a x = b` produces a constant factor times
the child `(explicitXWeight, explicitRWeight)`! -/
theorem one_step_joint_factorization [DecidableEq ι] {μ : PMF (ι → ZMod 2)}
    (hprod : IsProductDist μ) (hzb : IsZeroBiased μ)
    {A : AffineSubspace (ZMod 2) (ι → ZMod 2)} {a : ι → ZMod 2} {p p' : PartialView ι}
    (hstar_sub : viewStar p ⊆ viewStar p') (hzero_sub : viewZero p ⊆ viewZero p')
    (hunk_sub : viewUnknown p' ⊆ viewUnknown p)
    (b : ZMod 2) (x : ι → ZMod 2) (ρ : PartialFixing ι)
    [Decidable (FixingConsistent ρ p' ∧ dotProduct a x = b)] :
    let Δ0 := viewZero p' \ viewZero p
    let Δs := viewStar p' \ viewStar p
    (if FixingConsistent ρ p' ∧ dotProduct a x = b then
        explicitXWeight μ A p x * explicitRWeight μ p x ρ
      else 0) =
      (∏ j ∈ Δ0, (1 - coordDelta μ j)) * (∏ j ∈ Δs, (coordDelta μ j / 2)) *
        (explicitXWeight μ (A ⊓ ParityTree.parityHyperplane a b) p' x *
          explicitRWeight μ p' x ρ) := by
  classical
  set Δ0 := viewZero p' \ viewZero p
  set Δs := viewStar p' \ viewStar p
  have hdisj : Disjoint Δ0 Δs := Finset.disjoint_left.mpr fun j h0 hs => by
    have e0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h0).1).2
    have es := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).2
    rw [e0] at es; exact TriState.noConfusion es
  have hpart : viewUnknown p = viewUnknown p' ∪ (Δ0 ∪ Δs) := by
    ext j
    simp only [Δ0, Δs, Finset.mem_union, Finset.mem_sdiff, mem_viewUnknown, mem_viewZero,
      mem_viewStar]
    constructor
    · intro hpu
      cases hp' : p' j <;> simp [hpu]
    · rintro (h | ⟨h0, hn0⟩ | ⟨hs, hns⟩)
      · exact mem_viewUnknown.mp (hunk_sub (mem_viewUnknown.mpr h))
      · cases hp : p j
        · exact (hn0 hp).elim
        · have := mem_viewStar.mp (hstar_sub (mem_viewStar.mpr hp))
          rw [h0] at this; exact TriState.noConfusion this
        · rfl
      · cases hp : p j
        · have := mem_viewZero.mp (hzero_sub (mem_viewZero.mpr hp))
          rw [hs] at this; exact TriState.noConfusion this
        · exact (hns hp).elim
        · rfl
  have hdisj_u : Disjoint (viewUnknown p') (Δ0 ∪ Δs) := Finset.disjoint_left.mpr fun j hu hds => by
    have eu := (Finset.mem_filter.mp hu).2
    rcases Finset.mem_union.mp hds with h0 | hs
    · have e0 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h0).1).2
      rw [eu] at e0; exact TriState.noConfusion e0
    · have es := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hs).1).2
      rw [eu] at es; exact TriState.noConfusion es
  have hcons_imp : FixingConsistent ρ p' → FixingConsistent ρ p := fun hc j =>
    ⟨fun h0 =>
      (hc j).1 (Finset.mem_filter.mp (hzero_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))).2,
     fun hs =>
      (hc j).2 (Finset.mem_filter.mp (hstar_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))).2⟩
  -- Compute per-coordinate factor `(μ_j x_j) * (R_μ^x)_j(ρ_j)`!
  obtain ⟨q, rfl⟩ := hprod
  have hcoord_zero : ∀ j, (PMF.pi q |>.map (fun y => y j) 0).toReal *
      (1 - condStarProb (PMF.pi q) j) = 1 - coordDelta (PMF.pi q) j := fun j => by
    rw [map_eval_pi]
    have hδ := coordDelta_eq_of_isZeroBiased hzb j
    rw [map_eval_pi] at hδ
    have hsum : (q j 0).toReal + (q j 1).toReal = 1 := by
      have h := PMF.sum_toReal (q j)
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
        Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at h
      exact h
    have hδ1 := coordDelta_le_one (PMF.pi q) j
    have hden : 2 - coordDelta (PMF.pi q) j ≠ 0 := by linarith
    have hq0 : (q j 0).toReal = 1 - coordDelta (PMF.pi q) j / 2 := by linarith
    rw [hq0, condStarProb_eq]; field_simp [hden]; ring
  have hcoord_star : ∀ j (v : ZMod 2), (PMF.pi q |>.map (fun y => y j) v).toReal *
      (if v = 1 then (1 : ℝ) else condStarProb (PMF.pi q) j) = coordDelta (PMF.pi q) j / 2 := by
    intro j v
    rw [map_eval_pi]
    have hδ := coordDelta_eq_of_isZeroBiased hzb j
    rw [map_eval_pi] at hδ
    have hsum : (q j 0).toReal + (q j 1).toReal = 1 := by
      have h := PMF.sum_toReal (q j)
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
        Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at h
      exact h
    have hδ1 := coordDelta_le_one (PMF.pi q) j
    have hden : 2 - coordDelta (PMF.pi q) j ≠ 0 := by linarith
    rcases zmod2_eq_zero_or_one v with rfl | rfl
    · have hq0 : (q j 0).toReal = 1 - coordDelta (PMF.pi q) j / 2 := by linarith
      simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, hq0, condStarProb_eq]
      field_simp [hden]
    · simp only [↓reduceIte, mul_one]; linarith
  by_cases hcond : FixingConsistent ρ p' ∧ dotProduct a x = b
  · obtain ⟨hcp', hax⟩ := hcond
    have hcp : FixingConsistent ρ p := hcons_imp hcp'
    simp only [hcp', hax, and_self, ↓reduceIte, explicitXWeight_eq,
      explicitRWeight_of_consistent hcp, explicitRWeight_of_consistent hcp',
      AffineSubspace.mem_inf_iff, ParityTree.mem_parityHyperplane]
    by_cases hxAp : x ∈ A ∧ ∀ j ∈ viewZero p, x j = 0
    · have hp_true : (∀ j ∈ viewZero p, x j = 0) ↔ True := iff_true_intro hxAp.2
      by_cases hxz' : ∀ j ∈ viewZero p', x j = 0
      · have hp'_true : (∀ j ∈ viewZero p', x j = 0) ↔ True := iff_true_intro hxz'
        simp only [hxAp.1, hp_true, hp'_true, and_self, ↓reduceIte]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, hpart,
          Finset.prod_union hdisj_u, Finset.prod_union hdisj]
        have hΔ0 : (∏ j ∈ Δ0, ((PMF.pi q |>.map (fun y => y j) (x j)).toReal *
            if x j = 1 then (if ρ j = .star then (1 : ℝ) else 0)
            else (if ρ j = .star then condStarProb (PMF.pi q) j
              else 1 - condStarProb (PMF.pi q) j))) =
            ∏ j ∈ Δ0, (1 - coordDelta (PMF.pi q) j) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hj0 : j ∈ viewZero p' := (Finset.mem_sdiff.mp hj).1
          have hxj0 : x j = 0 := hxz' j hj0
          have hρj0 : ρ j = .zero := (hcp' j).1 (Finset.mem_filter.mp hj0).2
          simp only [hxj0, show (0 : ZMod 2) ≠ 1 by decide, hρj0,
            show FixingVal.zero ≠ FixingVal.star by decide, ↓reduceIte]
          exact hcoord_zero j
        have hΔs : (∏ j ∈ Δs, ((PMF.pi q |>.map (fun y => y j) (x j)).toReal *
            if x j = 1 then (if ρ j = .star then (1 : ℝ) else 0)
            else (if ρ j = .star then condStarProb (PMF.pi q) j
              else 1 - condStarProb (PMF.pi q) j))) =
            ∏ j ∈ Δs, (coordDelta (PMF.pi q) j / 2) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hjs : j ∈ viewStar p' := (Finset.mem_sdiff.mp hj).1
          have hρjs : ρ j = .star := (hcp' j).2 (Finset.mem_filter.mp hjs).2
          simp only [hρjs, ↓reduceIte]
          exact hcoord_star j (x j)
        rw [hΔ0, hΔs]
        ring
      · -- Some `j ∈ Δ0` has `x j = 1`, while `ρ j = 0` (`hcp'`), so LHS `explicitRWeight` is `0`!
        simp only [hxAp.1, hp_true, hxz', true_and, and_false, ↓reduceIte, zero_mul, mul_zero]
        push Not at hxz'
        obtain ⟨j₀, hj₀, hxj₀ne⟩ := hxz'
        have hxj₀1 : x j₀ = 1 := (zmod2_eq_zero_or_one _).resolve_left hxj₀ne
        have hj₀_not_p : j₀ ∉ viewZero p := fun h => hxj₀ne (hxAp.2 j₀ h)
        have hj₀_unk : j₀ ∈ viewUnknown p := by
          rw [hpart]; exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj₀, hj₀_not_p⟩))
        have hρj₀ : ρ j₀ = .zero := (hcp' j₀).1 (Finset.mem_filter.mp hj₀).2
        have hprod0 : (∏ j ∈ viewUnknown p,
            if x j = 1 then (if ρ j = .star then (1 : ℝ) else 0)
            else (if ρ j = .star then condStarProb (PMF.pi q) j
              else 1 - condStarProb (PMF.pi q) j)) = 0 := by
          refine Finset.prod_eq_zero hj₀_unk ?_
          simp [hxj₀1, hρj₀]
        rw [hprod0, mul_zero]
    · have hnot' : ¬((x ∈ A ∧ True) ∧ ∀ j ∈ viewZero p', x j = 0) := by
        rintro ⟨⟨hxA, _⟩, hxz'⟩
        exact hxAp ⟨hxA, fun j hj => hxz' j (hzero_sub hj)⟩
      simp only [hxAp, hnot', ↓reduceIte, zero_mul, mul_zero]
  · simp only [hcond, ↓reduceIte, explicitXWeight_eq, AffineSubspace.mem_inf_iff,
      ParityTree.mem_parityHyperplane]
    by_cases hcp' : FixingConsistent ρ p'
    · have hax : dotProduct a x ≠ b := fun h => hcond ⟨hcp', h⟩
      simp [hax]
    · simp [explicitRWeight_of_not_consistent hcp']

/-- **Claims (`claim:cR_equiv`, `claim:cX_equiv`, `claim:alternative_distributions`)**:
Given a state `(M, A, p)` with `RankInvariant M p` and a valid successor `(p', b)` whose reach
probability `Z = ∑_{x, ρ} 1_{ρ ~ p' ∧ a⬝x = b} Xhat(x) Rhat(x, ρ)` is positive, the posterior
joint distribution of `(x, ρ)` conditioned on `(ρ ~ p', a⬝x = b)` factors as
`explicitXWeight μ (A ⊓ H(a, b)) p' x * explicitRWeight μ p' x ρ`. -/
theorem alternative_distributions [DecidableEq ι] {μ : PMF (ι → ZMod 2)}
    (hprod : IsProductDist μ) (hzb : IsZeroBiased μ) {M : Submodule (ZMod 2) (ι → ZMod 2)}
    {A : AffineSubspace (ZMod 2) (ι → ZMod 2)} {a : ι → ZMod 2} {p p' : PartialView ι}
    [DecidablePred (FixingConsistent · p')]
    (hinv' : RankInvariant (M ⊔ Submodule.span (ZMod 2) {a}) p')
    (hdir : A.direction = orthSub M)
    (hstar_sub : viewStar p ⊆ viewStar p') (hzero_sub : viewZero p ⊆ viewZero p')
    (hunk_sub : viewUnknown p' ⊆ viewUnknown p)
    {b : ZMod 2} (hne' : ∃ x₀ ∈ A ⊓ ParityTree.parityHyperplane a b, ∀ j ∈ viewZero p', x₀ j = 0)
    (x : ι → ZMod 2) (ρ : PartialFixing ι) :
    let Z : ℝ := ∑ x' : ι → ZMod 2, ∑ ρ' : PartialFixing ι,
      if FixingConsistent ρ' p' ∧ dotProduct a x' = b then
        explicitXWeight μ A p x' * explicitRWeight μ p x' ρ'
      else 0
    (if FixingConsistent ρ p' ∧ dotProduct a x = b then
        explicitXWeight μ A p x * explicitRWeight μ p x ρ
      else 0) =
      Z * (explicitXWeight μ (A ⊓ ParityTree.parityHyperplane a b) p' x *
        explicitRWeight μ p' x ρ) := by
  classical
  set c : ℝ := (∏ j ∈ viewZero p' \ viewZero p, (1 - coordDelta μ j)) *
    (∏ j ∈ viewStar p' \ viewStar p, (coordDelta μ j / 2))
  have hfac := fun x' ρ' =>
    one_step_joint_factorization hprod hzb (A := A) (a := a) hstar_sub hzero_sub hunk_sub
      b x' ρ'
  have ⟨x₀, hx₀, _⟩ := hne'
  have hdir' : (A ⊓ ParityTree.parityHyperplane a b).direction =
      orthSub (M ⊔ Submodule.span (ZMod 2) {a}) := by
    rw [AffineSubspace.direction_inf_of_mem hx₀.1 hx₀.2, hdir,
      direction_parityHyperplane hx₀.2, ← orthSub_sup]
  have hZ : (∑ x' : ι → ZMod 2, ∑ ρ' : PartialFixing ι,
      if FixingConsistent ρ' p' ∧ dotProduct a x' = b then
        explicitXWeight μ A p x' * explicitRWeight μ p x' ρ'
      else 0) = c := by
    simp_rw [hfac]
    have hpull :
        (∑ x' : ι → ZMod 2, ∑ ρ' : PartialFixing ι,
            c * (explicitXWeight μ (A ⊓ ParityTree.parityHyperplane a b) p' x' *
              explicitRWeight μ p' x' ρ')) =
          c * ∑ x' : ι → ZMod 2, explicitXWeight μ (A ⊓ ParityTree.parityHyperplane a b) p' x' *
            ∑ ρ' : PartialFixing ι, explicitRWeight μ p' x' ρ' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hpull]
    simp_rw [sum_explicitRWeight_eq_one, mul_one]
    rw [sum_explicitXWeight_eq_one hinv' hdir' hne', mul_one]
  simpa only [hZ] using hfac x ρ


end CompressionDistributions

end Papers.arxiv_2412_06552
