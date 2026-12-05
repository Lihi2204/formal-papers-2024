module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Karam, "Three Applications of
   Coverings to Difference Patterns", arXiv:2408.06812, https://arxiv.org/abs/2408.06812, DOI:
   https://doi.org/10.1137/24m1720111. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.PolynomialDifference
public import PaperLib.Combinatorics.Ramsey.PowerDifference
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for *Three Applications of Coverings to Difference Patterns*

Shared definitions and APIs for the formalization of Thomas Karam's
*Three Applications of Coverings to Difference Patterns* (`arXiv:2408.06812`):
finite uniform expectation/variance/probability, window and ordered-subset reindexing (`h_I`,
`h_{(X, <)}`, `ℱ_I`, `𝒞(I, U)`), symmetric tuple sets, multi-degree uniform hypergraphs (on
`TauCeti.UniformHypergraph`), and the statements of Theorem 1.11(i)–(v).

## Main declarations

* `Papers.arxiv_2408_06812.uniformAvg`, `Papers.arxiv_2408_06812.uniformVar`,
  `Papers.arxiv_2408_06812.uniformProb`, `Papers.arxiv_2408_06812.subsetProb`,
  `Papers.arxiv_2408_06812.uniformVar_eq_avg_sq_sub_sq_avg`,
  `Papers.arxiv_2408_06812.chebyshev_uniformProb_le`.
* `Papers.arxiv_2408_06812.intervalEmb`, `Papers.arxiv_2408_06812.intervalFinset`,
  `Papers.arxiv_2408_06812.orderedSubsetEmb`, `Papers.arxiv_2408_06812.reindTuple`,
  `Papers.arxiv_2408_06812.windowImage`, `Papers.arxiv_2408_06812.windowRestrict`,
  `Papers.arxiv_2408_06812.windowFamily`, `Papers.arxiv_2408_06812.coveringCollection`.
* `Papers.arxiv_2408_06812.IsSymmetricTupleSet`, `Papers.arxiv_2408_06812.symmetricSubsets`,
  `Papers.arxiv_2408_06812.MultiUniformHypergraph`,
  `Papers.arxiv_2408_06812.IsMultiHypergraphSub`,
  `Papers.arxiv_2408_06812.IsMultiCliqueDiff`,
  `Papers.arxiv_2408_06812.EqualDegreePolyDiffStmt`,
  `Papers.arxiv_2408_06812.EqualDegreePolyDiffLiteralStmt`,
  `Papers.arxiv_2408_06812.RelativePowerDiffStmt`,
  `Papers.arxiv_2408_06812.SymmetricPowerDiffStmt`,
  `Papers.arxiv_2408_06812.MultiHypergraphCliqueDiffStmt`.
-/

public section

namespace Papers.arxiv_2408_06812

open Combinatorics

/-! ### Finite uniform expectation, variance, and probability -/

section UniformProb

/-- Uniform expectation of a real-valued function on a finite type `α`. -/
noncomputable def uniformAvg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x : α, f x) / (Fintype.card α : ℝ)

/-- Unfolding equality for `uniformAvg`. -/
lemma uniformAvg_def {α : Type*} [Fintype α] (f : α → ℝ) :
    uniformAvg f = (∑ x : α, f x) / (Fintype.card α : ℝ) := by rfl

/-- Uniform variance of a real-valued function on a finite type `α`. -/
noncomputable def uniformVar {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  uniformAvg fun x ↦ (f x - uniformAvg f) ^ 2

/-- Unfolding equality for `uniformVar`. -/
lemma uniformVar_def {α : Type*} [Fintype α] (f : α → ℝ) :
    uniformVar f = uniformAvg fun x ↦ (f x - uniformAvg f) ^ 2 := by rfl

/-- Uniform probability of a predicate `P` on a finite type `α`. -/
noncomputable def uniformProb {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] : ℝ :=
  uniformAvg fun x ↦ if P x then (1 : ℝ) else 0

/-- Unfolding equality for `uniformProb`. -/
lemma uniformProb_def {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    uniformProb P = uniformAvg fun x ↦ if P x then (1 : ℝ) else 0 := by rfl

/-- Empirical probability of a predicate `P` on a finite set `𝒜`. -/
noncomputable def subsetProb {α : Type*} (𝒜 : Finset α) (P : α → Prop) [DecidablePred P] : ℝ :=
  ((𝒜.filter P).card : ℝ) / (𝒜.card : ℝ)

/-- Unfolding equality for `subsetProb`. -/
lemma subsetProb_def {α : Type*} (𝒜 : Finset α) (P : α → Prop) [DecidablePred P] :
    subsetProb 𝒜 P = ((𝒜.filter P).card : ℝ) / (𝒜.card : ℝ) := by rfl

/-- Uniform expectation of a constant on a nonempty finite type. -/
@[simp]
lemma uniformAvg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    uniformAvg (fun _ : α ↦ c) = c := by
  rw [uniformAvg_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hpos]

/-- Additivity of `uniformAvg`. -/
lemma uniformAvg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    uniformAvg (fun x ↦ f x + g x) = uniformAvg f + uniformAvg g := by
  simp only [uniformAvg_def, Finset.sum_add_distrib, add_div]

/-- Linearity of `uniformAvg` under subtraction. -/
lemma uniformAvg_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    uniformAvg (fun x ↦ f x - g x) = uniformAvg f - uniformAvg g := by
  simp only [uniformAvg_def, Finset.sum_sub_distrib, sub_div]

/-- Scalar homogeneity of `uniformAvg`. -/
lemma uniformAvg_mul_left {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    uniformAvg (fun x ↦ c * f x) = c * uniformAvg f := by
  simp only [uniformAvg_def, ← Finset.mul_sum, mul_div_assoc]

/-- Finite-sum linearity of `uniformAvg`. -/
lemma uniformAvg_sum {α ι : Type*} [Fintype α] (s : Finset ι) (f : ι → α → ℝ) :
    uniformAvg (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, uniformAvg (f i) := by
  simp only [uniformAvg_def, Finset.sum_comm (s := Finset.univ) (t := s), Finset.sum_div]

/-- Monotonicity of `uniformAvg`. -/
lemma uniformAvg_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    uniformAvg f ≤ uniformAvg g := by
  rw [uniformAvg_def, uniformAvg_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ h x) (Nat.cast_nonneg _)

/-- Nonnegativity of `uniformAvg`. -/
lemma uniformAvg_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ uniformAvg f := by
  rw [uniformAvg_def]
  exact div_nonneg (Finset.sum_nonneg fun x _ ↦ h x) (Nat.cast_nonneg _)

/-- Nonnegativity of `uniformVar`. -/
lemma uniformVar_nonneg {α : Type*} [Fintype α] (f : α → ℝ) : 0 ≤ uniformVar f :=
  uniformAvg_nonneg fun _ ↦ sq_nonneg _

/-- Standard expansion `Var(f) = E[f²] - E[f]²` on a nonempty finite type. -/
theorem uniformVar_eq_avg_sq_sub_sq_avg {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    uniformVar f = uniformAvg (fun x ↦ f x ^ 2) - (uniformAvg f) ^ 2 := by
  rw [uniformVar_def]
  have h1 : (fun x ↦ (f x - uniformAvg f) ^ 2) =
      fun x ↦ f x ^ 2 + (- (2 * uniformAvg f) * f x + (uniformAvg f) ^ 2) := by
    ext x; ring
  rw [h1, uniformAvg_add, uniformAvg_add, uniformAvg_mul_left, uniformAvg_const]
  ring

/-- `uniformProb P` equals the proportion of elements satisfying `P`. -/
lemma uniformProb_eq_card_div {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    uniformProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [uniformProb_def, uniformAvg_def]
  congr 1
  rw [Finset.sum_boole]

/-- Nonnegativity of `uniformProb`. -/
lemma uniformProb_nonneg {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    0 ≤ uniformProb P :=
  uniformAvg_nonneg fun x ↦ by split_ifs <;> norm_num

/-- Upper bound `uniformProb P ≤ 1`. -/
lemma uniformProb_le_one {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop) [DecidablePred P] :
    uniformProb P ≤ 1 := by
  calc uniformProb P
      ≤ uniformAvg (fun _ : α ↦ (1 : ℝ)) := uniformAvg_mono fun x ↦ by split_ifs <;> norm_num
    _ = 1 := uniformAvg_const 1

/-- Complement law for `uniformProb`. -/
lemma uniformProb_not {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop) [DecidablePred P] :
    uniformProb (fun x ↦ ¬ P x) = 1 - uniformProb P := by
  have h : (fun x : α ↦ if ¬ P x then (1 : ℝ) else 0) =
      fun x ↦ (1 : ℝ) - (if P x then 1 else 0) := by
    ext x; by_cases hx : P x <;> simp [hx]
  rw [uniformProb_def, h, uniformAvg_sub, uniformAvg_const, ← uniformProb_def]

/-- Nonnegativity of `subsetProb`. -/
lemma subsetProb_nonneg {α : Type*} (𝒜 : Finset α) (P : α → Prop) [DecidablePred P] :
    0 ≤ subsetProb 𝒜 P :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound `subsetProb 𝒜 P ≤ 1`. -/
lemma subsetProb_le_one {α : Type*} (𝒜 : Finset α) (P : α → Prop) [DecidablePred P] :
    subsetProb 𝒜 P ≤ 1 := by
  rw [subsetProb_def]
  by_cases h0 : 𝒜.card = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

/-- Complement law for `subsetProb` on a nonempty finite set. -/
lemma subsetProb_not {α : Type*} {𝒜 : Finset α} (h𝒜 : 𝒜.Nonempty) (P : α → Prop)
    [DecidablePred P] :
    subsetProb 𝒜 (fun x ↦ ¬ P x) = 1 - subsetProb 𝒜 P := by
  classical
  rw [subsetProb_def, subsetProb_def]
  have hpos : (𝒜.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr h𝒜)
  have hdisj : Disjoint (𝒜.filter P) (𝒜.filter fun x ↦ ¬ P x) :=
    Finset.disjoint_filter.mpr fun _ _ hp hnp ↦ hnp hp
  have hunion : 𝒜.filter P ∪ 𝒜.filter (fun x ↦ ¬ P x) = 𝒜 := by
    ext x; by_cases hx : P x <;> simp [hx]
  have hcard : (𝒜.filter P).card + (𝒜.filter fun x ↦ ¬ P x).card = 𝒜.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hadd : ((𝒜.filter P).card : ℝ) + ((𝒜.filter (fun x ↦ ¬ P x)).card : ℝ) = (𝒜.card : ℝ) := by
    exact_mod_cast hcard
  field_simp [hpos]
  linarith

/-- Chebyshev's inequality for uniform expectation and variance on a finite type. -/
theorem chebyshev_uniformProb_le {α : Type*} [Fintype α] (f : α → ℝ) {t : ℝ} (ht : 0 < t) :
    uniformProb (fun x ↦ t ≤ |f x - uniformAvg f|) ≤ uniformVar f / t ^ 2 := by
  rw [uniformProb_def, uniformVar_def, le_div_iff₀ (sq_pos_of_pos ht)]
  rw [← mul_comm (t ^ 2), ← uniformAvg_mul_left]
  refine uniformAvg_mono fun x ↦ ?_
  by_cases hx : t ≤ |f x - uniformAvg f|
  · simp only [hx, ↓reduceIte, mul_one]
    calc t ^ 2 ≤ |f x - uniformAvg f| ^ 2 := by nlinarith [abs_nonneg (f x - uniformAvg f)]
      _ = (f x - uniformAvg f) ^ 2 := sq_abs _
  · simp only [hx, ↓reduceIte, mul_zero]
    exact sq_nonneg _

end UniformProb

/-! ### Window and ordered-subset reindexing (`h_I`, `h_{(X, <)}`, `ℱ_I`, `𝒞(I, U)`) -/

section WindowReindexing

/-- Canonical embedding of `Fin m` into `Fin n` as the contiguous interval `[l, l + m)`. -/
def intervalEmb {n m : ℕ} (l : ℕ) (h : l + m ≤ n) : Fin m ↪ Fin n where
  toFun j := ⟨l + j.1, by omega⟩
  inj' j₁ j₂ hjeq := Fin.ext (by
    have hval : l + j₁.1 = l + j₂.1 := congrArg Fin.val hjeq
    omega)

/-- Evaluation lemma for `intervalEmb`. -/
@[simp]
lemma intervalEmb_apply {n m : ℕ} (l : ℕ) (h : l + m ≤ n) (j : Fin m) :
    (intervalEmb l h j).1 = l + j.1 := by rfl

/-- The contiguous interval `{l, l + 1, …, l + m - 1} ⊆ Fin n`. -/
def intervalFinset {n m : ℕ} (l : ℕ) (h : l + m ≤ n) : Finset (Fin n) :=
  Finset.univ.map (intervalEmb l h)

/-- Unfolding equality for `intervalFinset`. -/
lemma intervalFinset_def {n m : ℕ} (l : ℕ) (h : l + m ≤ n) :
    intervalFinset l h = Finset.univ.map (intervalEmb l h) := by rfl

/-- Cardinality of `intervalFinset`. -/
@[simp]
lemma card_intervalFinset {n m : ℕ} (l : ℕ) (h : l + m ≤ n) :
    (intervalFinset l h).card = m := by
  simp [intervalFinset]

/-- Membership characterization for `intervalFinset`. -/
lemma mem_intervalFinset_iff {n m : ℕ} (l : ℕ) (h : l + m ≤ n) (x : Fin n) :
    x ∈ intervalFinset l h ↔ l ≤ x.1 ∧ x.1 < l + m := by
  simp only [intervalFinset, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    simp only [intervalEmb_apply]
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨x.1 - l, by omega⟩, Fin.ext ?_⟩
    simp only [intervalEmb_apply]
    omega

/-- Embedding `Fin m ↪ Fin n` enumerating a subset `X ⊆ Fin n` of size `m` in ascending order
with respect to a total order `lo` on `X` (the inverse of `h_{(X, <)}` on coordinates). -/
noncomputable def orderedSubsetEmb {n m : ℕ} (X : Finset (Fin n)) (lo : LinearOrder X)
    (hm : X.card = m) : Fin m ↪ Fin n :=
  let e := (@Finset.orderIsoOfFin X lo (Finset.univ : Finset X) m
    (by rw [Finset.card_univ, Fintype.card_coe, hm])).toEquiv
  ⟨fun j ↦ (e j).1.1, fun _ _ h ↦ e.injective (Subtype.ext (Subtype.ext h))⟩

/-- The image of `orderedSubsetEmb X lo hm` is `X`. -/
@[simp]
lemma map_univ_orderedSubsetEmb {n m : ℕ} (X : Finset (Fin n)) (lo : LinearOrder X)
    (hm : X.card = m) :
    Finset.univ.map (orderedSubsetEmb X lo hm) = X := by
  let e := (@Finset.orderIsoOfFin X lo (Finset.univ : Finset X) m
    (by rw [Finset.card_univ, Fintype.card_coe, hm])).toEquiv
  ext x
  simp only [orderedSubsetEmb, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact (e j).1.2
  · intro hx
    refine ⟨e.symm ⟨⟨x, hx⟩, Finset.mem_univ _⟩, ?_⟩
    exact congrArg (fun p : (Finset.univ : Finset X) ↦ p.1.1)
      (e.apply_symm_apply ⟨⟨x, hx⟩, Finset.mem_univ _⟩)

/-- Reindexing embedding on `MultiDegTuple s d` induced by a coordinate embedding
`e : Fin m ↪ Fin n`. -/
def reindTuple {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n) :
    MultiDegTuple s d m ↪ MultiDegTuple s d n where
  toFun p := ⟨p.1, fun k ↦ e (p.2 k)⟩
  inj' p q hpq := by
    rcases p with ⟨i, u⟩
    rcases q with ⟨j, v⟩
    simp only [Sigma.mk.inj_iff] at hpq
    rcases hpq with ⟨rfl, huv⟩
    have huv' : (fun k ↦ e (u k)) = (fun k ↦ e (v k)) := eq_of_heq huv
    congr 1
    exact funext fun k ↦ e.injective (congrFun huv' k)

/-- Evaluation lemma for `reindTuple`. -/
@[simp]
lemma reindTuple_apply {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (p : MultiDegTuple s d m) :
    reindTuple (d := d) e p = ⟨p.1, fun k ↦ e (p.2 k)⟩ := by rfl

/-- Embedding a subset of `[m]^{d₁} ⊔ ⋯ ⊔ [m]^{dₛ}` into `X^{d₁} ⊔ ⋯ ⊔ X^{dₛ}` via `e`
(the inverse `h_{(X, <)}⁻¹`). -/
def windowImage {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (F : Finset (MultiDegTuple s d m)) : Finset (MultiDegTuple s d n) :=
  F.map (reindTuple e)

/-- Unfolding equality for `windowImage`. -/
lemma windowImage_def {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (F : Finset (MultiDegTuple s d m)) :
    windowImage e F = F.map (reindTuple e) := by rfl

/-- Membership in `windowImage`. -/
@[simp]
lemma mem_windowImage {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (F : Finset (MultiDegTuple s d m)) (q : MultiDegTuple s d n) :
    q ∈ windowImage e F ↔ ∃ p ∈ F, reindTuple e p = q := by
  simp [windowImage]

/-- `windowImage e` is injective. -/
lemma windowImage_injective {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n) :
    Function.Injective (windowImage (s := s) (d := d) e) :=
  Finset.map_injective (reindTuple e)

/-- `windowImage e` preserves `multiDegPower`. -/
lemma windowImage_multiDegPower {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (S : Finset (Fin m)) :
    windowImage (d := d) e (multiDegPower S) = multiDegPower (S.map e) := by
  ext ⟨i, u⟩
  simp only [mem_windowImage, mem_multiDegPower, Finset.mem_map]
  constructor
  · rintro ⟨⟨j, v⟩, hv, hEq⟩
    simp only [reindTuple_apply, Sigma.mk.inj_iff] at hEq
    rcases hEq with ⟨rfl, huv⟩
    have huv' : (fun k ↦ e (v k)) = u := eq_of_heq huv
    intro k
    rw [← congrFun huv' k]
    exact ⟨v k, hv k, rfl⟩
  · intro hu
    choose v hv hev using hu
    refine ⟨⟨i, v⟩, hv, ?_⟩
    simp only [reindTuple_apply, Sigma.mk.inj_iff, true_and]
    exact heq_of_eq (funext hev)

/-- Every `windowImage e F` is contained in `multiDegPower (Finset.univ.map e)`. -/
lemma windowImage_subset_multiDegPower {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (F : Finset (MultiDegTuple s d m)) :
    windowImage e F ⊆ multiDegPower (Finset.univ.map e) := by
  intro q hq
  rcases (mem_windowImage e F q).mp hq with ⟨⟨i, u⟩, _, rfl⟩
  simp [mem_multiDegPower]

/-- The restriction-reindexing map `h_{(X, <)}(A ∩ (X^{d₁} ⊔ ⋯ ⊔ X^{dₛ}))`. -/
def windowRestrict {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (A : Finset (MultiDegTuple s d n)) : Finset (MultiDegTuple s d m) :=
  Finset.univ.filter fun p ↦ reindTuple e p ∈ A

/-- Unfolding equality for `windowRestrict`. -/
lemma windowRestrict_def {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (A : Finset (MultiDegTuple s d n)) :
    windowRestrict e A = Finset.univ.filter fun p ↦ reindTuple e p ∈ A := by rfl

/-- Membership characterization for `windowRestrict`. -/
@[simp]
lemma mem_windowRestrict {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (A : Finset (MultiDegTuple s d n)) (p : MultiDegTuple s d m) :
    p ∈ windowRestrict e A ↔ reindTuple e p ∈ A := by
  simp [windowRestrict]

/-- `windowRestrict e` is a left inverse of `windowImage e`. -/
@[simp]
lemma windowRestrict_windowImage {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (F : Finset (MultiDegTuple s d m)) :
    windowRestrict e (windowImage e F) = F := by
  ext p
  simp only [mem_windowRestrict, mem_windowImage]
  constructor
  · rintro ⟨q, hq, heq⟩
    exact (reindTuple e).injective heq ▸ hq
  · intro hp
    exact ⟨p, hp, rfl⟩

/-- `windowRestrict e (U ∪ windowImage e F) = F` when `U` is disjoint from the window power. -/
lemma windowRestrict_union_windowImage {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    {U : Finset (MultiDegTuple s d n)} (hU : Disjoint U (multiDegPower (Finset.univ.map e)))
    (F : Finset (MultiDegTuple s d m)) :
    windowRestrict e (U ∪ windowImage e F) = F := by
  ext p
  simp only [mem_windowRestrict, Finset.mem_union, mem_windowImage]
  constructor
  · rintro (hpU | ⟨q, hq, heq⟩)
    · exfalso
      exact Finset.disjoint_left.mp hU hpU (by simp [mem_multiDegPower])
    · exact (reindTuple e).injective heq ▸ hq
  · intro hp
    exact Or.inr ⟨p, hp, rfl⟩

/-- Reconstructing `A` from `A \ multiDegPower (univ.map e)` and `windowRestrict e A`. -/
lemma sdiff_union_windowImage_windowRestrict {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (A : Finset (MultiDegTuple s d n)) :
    (A \ multiDegPower (Finset.univ.map e)) ∪ windowImage e (windowRestrict e A) = A := by
  ext ⟨i, u⟩
  simp only [Finset.mem_union, Finset.mem_sdiff, mem_windowImage, mem_windowRestrict,
    mem_multiDegPower, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨hA, _⟩ | ⟨p, hp, hEq⟩)
    · exact hA
    · exact hEq ▸ hp
  · intro hA
    by_cases hu : ∀ k, ∃ j : Fin m, e j = u k
    · right
      choose v hv using hu
      have hEq : reindTuple (d := d) e ⟨i, v⟩ = ⟨i, u⟩ := by
        simp only [reindTuple_apply, Sigma.mk.inj_iff, true_and]
        exact heq_of_eq (funext hv)
      exact ⟨⟨i, v⟩, hEq.symm ▸ hA, hEq⟩
    · exact Or.inl ⟨hA, hu⟩

/-- The transported family `ℱ_I = {A ⊆ I^{d₁} ⊔ ⋯ ⊔ I^{dₛ} : h_I(A) ∈ ℱ}` (expressed via `e`). -/
def windowFamily {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (ℱ : Finset (Finset (MultiDegTuple s d m))) :
    Finset (Finset (MultiDegTuple s d n)) :=
  ℱ.image (windowImage e)

/-- Unfolding equality for `windowFamily`. -/
lemma windowFamily_def {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (ℱ : Finset (Finset (MultiDegTuple s d m))) :
    windowFamily e ℱ = ℱ.image (windowImage e) := by rfl

/-- Membership characterization for `windowFamily`. -/
@[simp]
lemma mem_windowFamily {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (ℱ : Finset (Finset (MultiDegTuple s d m))) (G : Finset (MultiDegTuple s d n)) :
    G ∈ windowFamily e ℱ ↔ ∃ F ∈ ℱ, windowImage e F = G := by
  simp [windowFamily]

/-- The covering collection
`𝒞(I, U) = {A : h_I(A ∩ (I^{d₁} ⊔ ⋯ ⊔ I^{dₛ})) ∈ 𝒜_m ∧ A \ (I^{d₁} ⊔ ⋯ ⊔ I^{dₛ}) = U}`. -/
def coveringCollection {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (𝒜m : Finset (Finset (MultiDegTuple s d m))) (U : Finset (MultiDegTuple s d n)) :
    Finset (Finset (MultiDegTuple s d n)) :=
  Finset.univ.filter fun A ↦
    windowRestrict e A ∈ 𝒜m ∧ A \ multiDegPower (Finset.univ.map e) = U

/-- Unfolding equality for `coveringCollection`. -/
lemma coveringCollection_def {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (𝒜m : Finset (Finset (MultiDegTuple s d m))) (U : Finset (MultiDegTuple s d n)) :
    coveringCollection e 𝒜m U =
      Finset.univ.filter fun A ↦
        windowRestrict e A ∈ 𝒜m ∧ A \ multiDegPower (Finset.univ.map e) = U := by rfl

/-- Membership characterization for `coveringCollection`. -/
@[simp]
lemma mem_coveringCollection {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (𝒜m : Finset (Finset (MultiDegTuple s d m))) (U A : Finset (MultiDegTuple s d n)) :
    A ∈ coveringCollection e 𝒜m U ↔
      windowRestrict e A ∈ 𝒜m ∧ A \ multiDegPower (Finset.univ.map e) = U := by
  simp [coveringCollection]

/-- When `U` is disjoint from the window power, `coveringCollection e 𝒜m U` is the image of `𝒜m`
under `F ↦ U ∪ windowImage e F`. -/
lemma coveringCollection_eq_image {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (𝒜m : Finset (Finset (MultiDegTuple s d m))) {U : Finset (MultiDegTuple s d n)}
    (hU : Disjoint U (multiDegPower (Finset.univ.map e))) :
    coveringCollection e 𝒜m U = 𝒜m.image (fun F ↦ U ∪ windowImage e F) := by
  ext A
  simp only [mem_coveringCollection, Finset.mem_image]
  constructor
  · rintro ⟨hres, hsdiff⟩
    refine ⟨windowRestrict e A, hres, ?_⟩
    rw [← hsdiff, sdiff_union_windowImage_windowRestrict]
  · rintro ⟨F, hF, rfl⟩
    refine ⟨?_, ?_⟩
    · rwa [windowRestrict_union_windowImage e hU F]
    · rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hU,
        Finset.sdiff_eq_empty_iff_subset.mpr (windowImage_subset_multiDegPower e F),
        Finset.union_empty]

/-- Exact cardinality of `coveringCollection e 𝒜m U` for exterior `U`. -/
lemma card_coveringCollection {s : ℕ} {d : Fin s → ℕ} {m n : ℕ} (e : Fin m ↪ Fin n)
    (𝒜m : Finset (Finset (MultiDegTuple s d m))) {U : Finset (MultiDegTuple s d n)}
    (hU : Disjoint U (multiDegPower (Finset.univ.map e))) :
    (coveringCollection e 𝒜m U).card = 𝒜m.card := by
  rw [coveringCollection_eq_image e 𝒜m hU, Finset.card_image_of_injective]
  intro F₁ F₂ hEq
  have h1 := congrArg (windowRestrict e) hEq
  rwa [windowRestrict_union_windowImage e hU, windowRestrict_union_windowImage e hU] at h1

end WindowReindexing

/-! ### Symmetric sets, multi-degree uniform hypergraphs, and Theorem 1.11 statements -/

section EquivStatements

/-- A subset `A ⊆ [n]^d` is symmetric if it is invariant under all coordinate permutations. -/
def IsSymmetricTupleSet {d n : ℕ} (A : Finset (Fin d → Fin n)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin d)) (x : Fin d → Fin n), x ∈ A ↔ (x ∘ σ) ∈ A

/-- Unfolding equality for `IsSymmetricTupleSet`. -/
lemma isSymmetricTupleSet_def {d n : ℕ} (A : Finset (Fin d → Fin n)) :
    IsSymmetricTupleSet A =
      (∀ (σ : Equiv.Perm (Fin d)) (x : Fin d → Fin n), x ∈ A ↔ (x ∘ σ) ∈ A) := by rfl

/-- Logical characterization of `IsSymmetricTupleSet`. -/
@[simp]
lemma isSymmetricTupleSet_iff {d n : ℕ} (A : Finset (Fin d → Fin n)) :
    IsSymmetricTupleSet A ↔
      ∀ (σ : Equiv.Perm (Fin d)) (x : Fin d → Fin n), x ∈ A ↔ (x ∘ σ) ∈ A := by rfl

/-- The collection `𝒫([n]^d)_Sym` of symmetric subsets of `[n]^d`. -/
noncomputable def symmetricSubsets (d n : ℕ) : Finset (Finset (Fin d → Fin n)) := by
  classical
  exact Finset.univ.filter IsSymmetricTupleSet

/-- Membership characterization for `symmetricSubsets`. -/
@[simp]
lemma mem_symmetricSubsets {d n : ℕ} {A : Finset (Fin d → Fin n)} :
    A ∈ symmetricSubsets d n ↔ IsSymmetricTupleSet A := by
  classical
  simp [symmetricSubsets]

/-- Disjoint union of `d_i`-uniform hypergraphs on `Fin n` using canonical
`TauCeti.UniformHypergraph`. -/
abbrev MultiUniformHypergraph (s : ℕ) (d : Fin s → ℕ) (n : ℕ) : Type :=
  ∀ i : Fin s, TauCeti.UniformHypergraph (d i) (Fin n)

/-- Componentwise subhypergraph inclusion `H ⊆ G`. -/
def IsMultiHypergraphSub {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    (H G : MultiUniformHypergraph s d n) : Prop :=
  ∀ i : Fin s, (H i).edges ⊆ (G i).edges

/-- Unfolding equality for `IsMultiHypergraphSub`. -/
lemma isMultiHypergraphSub_def {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    (H G : MultiUniformHypergraph s d n) :
    IsMultiHypergraphSub H G = (∀ i : Fin s, (H i).edges ⊆ (G i).edges) := by rfl

/-- Logical characterization of `IsMultiHypergraphSub`. -/
@[simp]
lemma isMultiHypergraphSub_iff {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    (H G : MultiUniformHypergraph s d n) :
    IsMultiHypergraphSub H G ↔ ∀ i : Fin s, (H i).edges ⊆ (G i).edges := by rfl

/-- Componentwise clique difference `G \ H = K(S, d₁) ⊔ ⋯ ⊔ K(S, dₛ)`. -/
def IsMultiCliqueDiff {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    (H G : MultiUniformHypergraph s d n) (S : Finset (Fin n)) : Prop :=
  ∀ i : Fin s, (G i).edges \ (H i).edges = S.powersetCard (d i)

/-- Unfolding equality for `IsMultiCliqueDiff`. -/
lemma isMultiCliqueDiff_def {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    (H G : MultiUniformHypergraph s d n) (S : Finset (Fin n)) :
    IsMultiCliqueDiff H G S =
      (∀ i : Fin s, (G i).edges \ (H i).edges = S.powersetCard (d i)) := by rfl

/-- Logical characterization of `IsMultiCliqueDiff`. -/
@[simp]
lemma isMultiCliqueDiff_iff {s : ℕ} {d : Fin s → ℕ} {n : ℕ}
    (H G : MultiUniformHypergraph s d n) (S : Finset (Fin n)) :
    IsMultiCliqueDiff H G S ↔
      ∀ i : Fin s, (G i).edges \ (H i).edges = S.powersetCard (d i) := by rfl

/-- Theorem 1.11(i) (repaired quantifier order: `N` depends on `s, d, δ`): equal-degree
polynomial difference conjecture. -/
def EqualDegreePolyDiffStmt : Prop :=
  ∀ s d : ℕ, 1 ≤ s → 1 ≤ d → PolynomialDifferenceConjectureAt s (fun _ ↦ d)

/-- Unfolding equality for `EqualDegreePolyDiffStmt`. -/
lemma equalDegreePolyDiffStmt_def :
    EqualDegreePolyDiffStmt =
      (∀ s d : ℕ, 1 ≤ s → 1 ≤ d → PolynomialDifferenceConjectureAt s (fun _ ↦ d)) := by rfl

/-- Logical characterization of `EqualDegreePolyDiffStmt`. -/
@[simp]
lemma equalDegreePolyDiffStmt_iff :
    EqualDegreePolyDiffStmt ↔
      ∀ s d : ℕ, 1 ≤ s → 1 ≤ d → PolynomialDifferenceConjectureAt s (fun _ ↦ d) := by rfl

/-- Literal compiled wording of Theorem 1.11(i) (`main.tex:218`), where `N` depends on `d` and `δ`
only (independent of `s`); refuted in `ErrataCounterexamples.lean`. -/
def EqualDegreePolyDiffLiteralStmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ s : ℕ, 1 ≤ s →
      ∀ 𝒜 : Finset (Finset (MultiDegTuple s (fun _ ↦ d) n)),
        δ * (Fintype.card (Finset (MultiDegTuple s (fun _ ↦ d) n)) : ℝ) ≤ (𝒜.card : ℝ) →
        ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
          ∃ S : Finset (Fin n), B \ A = multiDegPower (d := fun _ ↦ d) S

/-- Unfolding equality for `EqualDegreePolyDiffLiteralStmt`. -/
lemma equalDegreePolyDiffLiteralStmt_def :
    EqualDegreePolyDiffLiteralStmt =
      (∀ d : ℕ, 1 ≤ d → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ s : ℕ, 1 ≤ s →
          ∀ 𝒜 : Finset (Finset (MultiDegTuple s (fun _ ↦ d) n)),
            δ * (Fintype.card (Finset (MultiDegTuple s (fun _ ↦ d) n)) : ℝ) ≤ (𝒜.card : ℝ) →
            ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
              ∃ S : Finset (Fin n), B \ A = multiDegPower (d := fun _ ↦ d) S) := by rfl

/-- Theorem 1.11(iii): relative power-difference statement. -/
def RelativePowerDiffStmt : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    ∃ 𝒜seq : (m : ℕ) → Finset (Finset (Fin d → Fin m)),
      ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
        ∀ 𝒜 : Finset (Finset (Fin d → Fin m)),
          𝒜 ⊆ 𝒜seq m → δ * ((𝒜seq m).card : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
            ∃ S : Finset (Fin m), B \ A = Fintype.piFinset (fun _ : Fin d ↦ S)

/-- Unfolding equality for `RelativePowerDiffStmt`. -/
lemma relativePowerDiffStmt_def :
    RelativePowerDiffStmt =
      (∀ d : ℕ, 1 ≤ d →
        ∃ 𝒜seq : (m : ℕ) → Finset (Finset (Fin d → Fin m)),
          ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
            ∀ 𝒜 : Finset (Finset (Fin d → Fin m)),
              𝒜 ⊆ 𝒜seq m → δ * ((𝒜seq m).card : ℝ) ≤ (𝒜.card : ℝ) →
              ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
                ∃ S : Finset (Fin m), B \ A = Fintype.piFinset (fun _ : Fin d ↦ S)) := by rfl

/-- Logical characterization of `RelativePowerDiffStmt`. -/
@[simp]
lemma relativePowerDiffStmt_iff :
    RelativePowerDiffStmt ↔
      ∀ d : ℕ, 1 ≤ d →
        ∃ 𝒜seq : (m : ℕ) → Finset (Finset (Fin d → Fin m)),
          ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
            ∀ 𝒜 : Finset (Finset (Fin d → Fin m)),
              𝒜 ⊆ 𝒜seq m → δ * ((𝒜seq m).card : ℝ) ≤ (𝒜.card : ℝ) →
              ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
                ∃ S : Finset (Fin m), B \ A = Fintype.piFinset (fun _ : Fin d ↦ S) := by rfl

/-- Theorem 1.11(iv): symmetric power-difference statement. -/
def SymmetricPowerDiffStmt : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ 𝒜 : Finset (Finset (Fin d → Fin n)),
      𝒜 ⊆ symmetricSubsets d n → δ * ((symmetricSubsets d n).card : ℝ) ≤ (𝒜.card : ℝ) →
      ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
        ∃ S : Finset (Fin n), B \ A = Fintype.piFinset (fun _ : Fin d ↦ S)

/-- Unfolding equality for `SymmetricPowerDiffStmt`. -/
lemma symmetricPowerDiffStmt_def :
    SymmetricPowerDiffStmt =
      (∀ d : ℕ, 1 ≤ d → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ 𝒜 : Finset (Finset (Fin d → Fin n)),
          𝒜 ⊆ symmetricSubsets d n → δ * ((symmetricSubsets d n).card : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
            ∃ S : Finset (Fin n), B \ A = Fintype.piFinset (fun _ : Fin d ↦ S)) := by rfl

/-- Logical characterization of `SymmetricPowerDiffStmt`. -/
@[simp]
lemma symmetricPowerDiffStmt_iff :
    SymmetricPowerDiffStmt ↔
      ∀ d : ℕ, 1 ≤ d → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ 𝒜 : Finset (Finset (Fin d → Fin n)),
          𝒜 ⊆ symmetricSubsets d n → δ * ((symmetricSubsets d n).card : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
            ∃ S : Finset (Fin n), B \ A = Fintype.piFinset (fun _ : Fin d ↦ S) := by rfl

/-- Theorem 1.11(v): multi-degree uniform hypergraph clique-difference statement on
`TauCeti.UniformHypergraph`. -/
def MultiHypergraphCliqueDiffStmt : Prop :=
  ∀ s : ℕ, 1 ≤ s → ∀ d : Fin s → ℕ, (∀ i, 1 ≤ d i) →
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ 𝒢 : Finset (MultiUniformHypergraph s d n),
        δ * (∏ i : Fin s, (2 : ℝ) ^ (n.choose (d i))) ≤ (𝒢.card : ℝ) →
        ∃ H ∈ 𝒢, ∃ G ∈ 𝒢, H ≠ G ∧ IsMultiHypergraphSub H G ∧
          ∃ S : Finset (Fin n), IsMultiCliqueDiff H G S

/-- Unfolding equality for `MultiHypergraphCliqueDiffStmt`. -/
lemma multiHypergraphCliqueDiffStmt_def :
    MultiHypergraphCliqueDiffStmt =
      (∀ s : ℕ, 1 ≤ s → ∀ d : Fin s → ℕ, (∀ i, 1 ≤ d i) →
        ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ∀ 𝒢 : Finset (MultiUniformHypergraph s d n),
            δ * (∏ i : Fin s, (2 : ℝ) ^ (n.choose (d i))) ≤ (𝒢.card : ℝ) →
            ∃ H ∈ 𝒢, ∃ G ∈ 𝒢, H ≠ G ∧ IsMultiHypergraphSub H G ∧
              ∃ S : Finset (Fin n), IsMultiCliqueDiff H G S) := by rfl

/-- Logical characterization of `MultiHypergraphCliqueDiffStmt`. -/
@[simp]
lemma multiHypergraphCliqueDiffStmt_iff :
    MultiHypergraphCliqueDiffStmt ↔
      ∀ s : ℕ, 1 ≤ s → ∀ d : Fin s → ℕ, (∀ i, 1 ≤ d i) →
        ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ∀ 𝒢 : Finset (MultiUniformHypergraph s d n),
            δ * (∏ i : Fin s, (2 : ℝ) ^ (n.choose (d i))) ≤ (𝒢.card : ℝ) →
            ∃ H ∈ 𝒢, ∃ G ∈ 𝒢, H ≠ G ∧ IsMultiHypergraphSub H G ∧
              ∃ S : Finset (Fin n), IsMultiCliqueDiff H G S := by rfl

end EquivStatements

end Papers.arxiv_2408_06812
