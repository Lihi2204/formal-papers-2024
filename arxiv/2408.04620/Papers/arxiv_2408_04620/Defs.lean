module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhui Zhu, Samik Basu, A. Pavan,
   "Regularized Unconstrained Weakly Submodular Maximization", arXiv:2408.04620,
   https://arxiv.org/abs/2408.04620, DOI: https://doi.org/10.1145/3627673.3679651. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Regularized Unconstrained Weakly Submodular Maximization

This module formalizes Section 2 (`sec:preliminaries`, `main.tex:727-759`) and the directed vertex
cover application (`main.tex:1264-1270`) of Yanhui Zhu, Samik Basu, and A. Pavan,
*Regularized Unconstrained Weakly Submodular Maximization* (`arXiv:2408.04620`).

We reuse `Cslib.Algorithms.Lean.Submodular.IsSubmodular`, `marginalGain`, `modularSum`, and
`weightedCoverage` from `CslibFrontier.Algorithms.Lean.Submodular.Basic` directly.

## Main definitions

* `Papers.arxiv_2408_04620.IsSubmodular`: Definition 1 (`def:sub`), recalled from `CslibFrontier`.
* `Papers.arxiv_2408_04620.marginalGain`: marginal gain `f (insert x S) - f S`.
* `Papers.arxiv_2408_04620.IsWeaklySubmodular`: Definition 2 (`def:weak-sub`),
  `γ`-weak submodularity `γ * (f T - f S) ≤ ∑ u ∈ T \ S, marginalGain f S u`.
* `Papers.arxiv_2408_04620.IsDeltaApprox`: Definition 3 (`def:approximate`),
  `∀ S, |f S - g S| ≤ δ`.
* `Papers.arxiv_2408_04620.modularCost`: modular cost function `c(S) = ∑ x ∈ S, w x`.
* `Papers.arxiv_2408_04620.density`, `profit`, `IsOptimalSet`, `logRegTerm`.
* `Papers.arxiv_2408_04620.directedVertexCover`: weighted directed vertex cover utility function
  (`main.tex:1264-1270`).

## Main results

* `isSubmodular_iff_diminishing_returns`: Definition 1 (`def:sub`, `eq:marginal-gain`).
* `isWeaklySubmodular_one_iff_isSubmodular`: exact equivalence between `1`-weak submodularity and
  submodularity (`main.tex:749`).
* `IsWeaklySubmodular.sub_le_sum_marginalGain_of_monotone`: union-free marginal-gain bound for
  monotone `γ`-weakly submodular functions.
* `isSubmodular_directedVertexCover`, `monotone_directedVertexCover`: submodularity and
  monotonicity of directed vertex cover (`main.tex:1266`).
-/

public section

namespace Papers.arxiv_2408_04620

open Cslib.Algorithms.Lean.Submodular

/-! ## Definition 1: Submodularity and Marginal Gains -/

/-- Submodularity of a set function `f : Finset α → β` (`def:sub`, `main.tex:732-739`), directly
reusing `Cslib.Algorithms.Lean.Submodular.IsSubmodular`. -/
public abbrev IsSubmodular {α : Type*} {β : Type*} [DecidableEq α] [AddCommMonoid β] [Preorder β]
    (f : Finset α → β) : Prop :=
  Cslib.Algorithms.Lean.Submodular.IsSubmodular f

/-- Marginal gain `f (insert x S) - f S` of adding `x` to `S` (`main.tex:730`), directly reusing
`Cslib.Algorithms.Lean.Submodular.marginalGain`. -/
public abbrev marginalGain {α : Type*} {β : Type*} [DecidableEq α] [Sub β]
    (f : Finset α → β) (S : Finset α) (x : α) : β :=
  Cslib.Algorithms.Lean.Submodular.marginalGain f S x

/-- Expansion of `marginalGain` as the finite difference `f (insert x S) - f S`. -/
theorem marginalGain_eq_sub {α : Type*} {β : Type*} [DecidableEq α] [Sub β]
    (f : Finset α → β) (S : Finset α) (x : α) :
    marginalGain f S x = f (insert x S) - f S :=
  rfl

/-- Diminishing-returns characterization of submodularity (`def:sub`, `eq:marginal-gain`,
`main.tex:732-739`): `f` is submodular iff `f(T ∪ {x}) - f(T) ≤ f(S ∪ {x}) - f(S)` for all
`S ⊆ T` and `x ∉ T`. -/
theorem isSubmodular_iff_diminishing_returns {α : Type*} [DecidableEq α] {f : Finset α → ℝ} :
    IsSubmodular f ↔
      ∀ ⦃S T : Finset α⦄ (x : α), S ⊆ T → x ∉ T → marginalGain f T x ≤ marginalGain f S x :=
  Cslib.Algorithms.Lean.Submodular.isSubmodular_iff_marginalGain_le

/-! ## Definition 2: `γ`-Weak Submodularity -/

/-- A set function `f : Finset α → ℝ` is `γ`-weakly submodular (`def:weak-sub`,
`eq:weak-submodularity`, `main.tex:742-750`) if for all `S ⊆ T`,
`γ * (f T - f S) ≤ ∑ u ∈ T \ S, marginalGain f S u`. -/
def IsWeaklySubmodular {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (γ : ℝ) : Prop :=
  ∀ ⦃S T : Finset α⦄, S ⊆ T → γ * (f T - f S) ≤ ∑ u ∈ T \ S, marginalGain f S u

theorem isWeaklySubmodular_iff {α : Type*} [DecidableEq α] {f : Finset α → ℝ} {γ : ℝ} :
    IsWeaklySubmodular f γ ↔
      ∀ ⦃S T : Finset α⦄, S ⊆ T → γ * (f T - f S) ≤ ∑ u ∈ T \ S, marginalGain f S u :=
  Iff.rfl

/-- Every submodular function is `1`-weakly submodular. -/
theorem IsSubmodular.isWeaklySubmodular_one {α : Type*} [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsSubmodular f) : IsWeaklySubmodular f 1 := by
  intro S T hST
  rw [one_mul]
  simpa only [Finset.union_eq_right.mpr hST] using hf.sub_le_sum_marginalGain_sdiff S T

/-- Every `1`-weakly submodular function is submodular (`main.tex:749`). -/
theorem IsWeaklySubmodular.isSubmodular_of_one {α : Type*} [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsWeaklySubmodular f 1) : IsSubmodular f := by
  rw [isSubmodular_iff_diminishing_returns]
  intro S T x hST hxT
  suffices hcard : ∀ k : ℕ, ∀ ⦃A B : Finset α⦄, A ⊆ B → x ∉ B → (B \ A).card = k →
      marginalGain f B x ≤ marginalGain f A x from
    hcard (T \ S).card hST hxT rfl
  intro k
  induction k with
  | zero =>
    intro A B hAB _ h0
    have hBA : B \ A = ∅ := Finset.card_eq_zero.mp h0
    have heq : B = A := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hBA) hAB
    rw [heq]
  | succ k ihk =>
    intro A B hAB hxB hk
    have hne : (B \ A).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z, hz⟩ := hne
    have hzB : z ∈ B := (Finset.mem_sdiff.mp hz).1
    have hzA : z ∉ A := (Finset.mem_sdiff.mp hz).2
    have hxz : x ≠ z := fun h => hxB (h ▸ hzB)
    have hAsub : A ⊆ B.erase z := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => hzA (h ▸ hw), hAB hw⟩
    have hxBz : x ∉ B.erase z := fun h => hxB (Finset.mem_of_mem_erase h)
    have hcard' : (B.erase z \ A).card = k := by
      have heq : B.erase z \ A = (B \ A).erase z := by
        ext w
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        tauto
      rw [heq, Finset.card_erase_of_mem hz, hk]
      omega
    have h1 : marginalGain f (B.erase z) x ≤ marginalGain f A x := ihk hAsub hxBz hcard'
    have h2 : marginalGain f B x ≤ marginalGain f (B.erase z) x := by
      have hBz : insert z (B.erase z) = B := Finset.insert_erase hzB
      have hsub : B.erase z ⊆ insert x B :=
        (Finset.erase_subset z B).trans (Finset.subset_insert x B)
      have hws := hf hsub
      have hsdiff : insert x B \ B.erase z = {x, z} := by
        ext w
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hwB, hw⟩
          · exact Or.inl rfl
          · by_cases hwz : w = z
            · exact Or.inr hwz
            · exact absurd ⟨hwz, hwB⟩ hw
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, fun h => hxB h.2⟩
          · exact ⟨Or.inr hzB, fun h => h.1 rfl⟩
      rw [one_mul, hsdiff, Finset.sum_pair hxz] at hws
      have hdecomp : f (insert x B) - f (B.erase z) =
          marginalGain f B x + marginalGain f (B.erase z) z := by
        simp only [marginalGain, Cslib.Algorithms.Lean.Submodular.marginalGain, hBz]
        ring
      linarith
    exact h2.trans h1

/-- Exact equivalence between `1`-weak submodularity and submodularity (`def:weak-sub`,
`main.tex:749`). -/
theorem isWeaklySubmodular_one_iff_isSubmodular {α : Type*} [DecidableEq α] {f : Finset α → ℝ} :
    IsWeaklySubmodular f 1 ↔ IsSubmodular f :=
  ⟨IsWeaklySubmodular.isSubmodular_of_one, IsSubmodular.isWeaklySubmodular_one⟩

/-- For monotone `γ`-weakly submodular `f` with `0 ≤ γ`, the marginal-gain sum over `T \ S`
controls `γ * (f T - f S)` for arbitrary (not necessarily nested) finite sets `S, T`. -/
theorem IsWeaklySubmodular.sub_le_sum_marginalGain_of_monotone {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (hmono : Monotone f)
    (hf : IsWeaklySubmodular f γ) (S T : Finset α) :
    γ * (f T - f S) ≤ ∑ u ∈ T \ S, marginalGain f S u := by
  have h1 : γ * (f T - f S) ≤ γ * (f (S ∪ T) - f S) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (hmono Finset.subset_union_right) (f S)) hγ
  have h2 := hf (Finset.subset_union_left (s₁ := S) (s₂ := T))
  have hsdiff : (S ∪ T) \ S = T \ S := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hsdiff] at h2
  exact h1.trans h2

/-- Weak submodularity is downward closed in `γ` when `f` is monotone. -/
theorem IsWeaklySubmodular.anti {α : Type*} [DecidableEq α] {f : Finset α → ℝ} {γ γ' : ℝ}
    (hmono : Monotone f) (hf : IsWeaklySubmodular f γ) (hγγ' : γ' ≤ γ) :
    IsWeaklySubmodular f γ' := by
  intro S T hST
  have hdiff : 0 ≤ f T - f S := sub_nonneg.mpr (hmono hST)
  exact (mul_le_mul_of_nonneg_right hγγ' hdiff).trans (hf hST)

/-! ## Definition 3: `δ`-Approximate Oracles -/

/-- A set function `g` is `δ`-approximate to `f` (`def:approximate`, `main.tex:752-756`) if
`|f S - g S| ≤ δ` for every `S : Finset α`. -/
def IsDeltaApprox {α : Type*} (f g : Finset α → ℝ) (δ : ℝ) : Prop :=
  ∀ S : Finset α, |f S - g S| ≤ δ

theorem isDeltaApprox_iff {α : Type*} {f g : Finset α → ℝ} {δ : ℝ} :
    IsDeltaApprox f g δ ↔ ∀ S : Finset α, |f S - g S| ≤ δ :=
  Iff.rfl

theorem isDeltaApprox_self {α : Type*} (f : Finset α → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsDeltaApprox f f δ := fun S => by
  simpa only [sub_self, abs_zero] using hδ

theorem IsDeltaApprox.symm {α : Type*} {f g : Finset α → ℝ} {δ : ℝ}
    (h : IsDeltaApprox f g δ) : IsDeltaApprox g f δ := fun S => by
  rw [abs_sub_comm]; exact h S

theorem IsDeltaApprox.le_add {α : Type*} {f g : Finset α → ℝ} {δ : ℝ}
    (h : IsDeltaApprox f g δ) (S : Finset α) : f S ≤ g S + δ := by
  linarith [(abs_le.mp (h S)).2]

theorem IsDeltaApprox.sub_le {α : Type*} {f g : Finset α → ℝ} {δ : ℝ}
    (h : IsDeltaApprox f g δ) (S : Finset α) : g S - δ ≤ f S := by
  linarith [(abs_le.mp (h S)).1]

theorem IsDeltaApprox.marginalGain_le_add {α : Type*} [DecidableEq α]
    {f g : Finset α → ℝ} {δ : ℝ} (h : IsDeltaApprox f g δ) (S : Finset α) (x : α) :
    marginalGain f S x ≤ marginalGain g S x + 2 * δ := by
  have h1 := h.le_add (insert x S)
  have h2 := h.sub_le S
  simp only [marginalGain, Cslib.Algorithms.Lean.Submodular.marginalGain]
  linarith

/-! ## Modular Cost, Density, Profit, Optimality, and Logarithmic Regularizer -/

/-- Modular (additive) cost function `c(S) = ∑ x ∈ S, w x` (`main.tex:658, 758`), reusing
`Cslib.Algorithms.Lean.Submodular.modularSum`. -/
public abbrev modularCost {α : Type*} (w : α → ℝ) (S : Finset α) : ℝ :=
  Cslib.Algorithms.Lean.Submodular.modularSum w S

theorem modularCost_eq_sum {α : Type*} (w : α → ℝ) (S : Finset α) :
    modularCost w S = ∑ x ∈ S, w x :=
  rfl

theorem modularCost_empty {α : Type*} (w : α → ℝ) : modularCost w ∅ = 0 :=
  Finset.sum_empty

@[simp] theorem modularCost_singleton {α : Type*} (w : α → ℝ) (x : α) :
    modularCost w {x} = w x :=
  Finset.sum_singleton w x

theorem modularCost_pair {α : Type*} [DecidableEq α] (w : α → ℝ) {x y : α} (hxy : x ≠ y) :
    modularCost w {x, y} = w x + w y :=
  Finset.sum_pair hxy

theorem modularCost_insert {α : Type*} [DecidableEq α] (w : α → ℝ) {S : Finset α} {x : α}
    (hx : x ∉ S) : modularCost w (insert x S) = modularCost w S + w x := by
  simp only [modularCost, modularSum, Finset.sum_insert hx, add_comm]

theorem modularCost_nonneg {α : Type*} {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (S : Finset α) :
    0 ≤ modularCost w S :=
  Finset.sum_nonneg fun x _ => hw x

theorem modularCost_pos_of_nonempty {α : Type*} {w : α → ℝ} (hw : ∀ x, 0 < w x)
    {S : Finset α} (hS : S.Nonempty) : 0 < modularCost w S :=
  Finset.sum_pos (fun x _ => hw x) hS

/-- Density `f(e | S) / c(e)` of adding element `e` to set `S` (`main.tex:758`). -/
@[expose] noncomputable def density {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (w : α → ℝ)
    (S : Finset α) (e : α) : ℝ :=
  marginalGain f S e / w e

theorem density_eq_div {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (w : α → ℝ)
    (S : Finset α) (e : α) :
    density f w S e = marginalGain f S e / w e :=
  rfl

theorem density_eq_sub_div {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (w : α → ℝ)
    (S : Finset α) (e : α) :
    density f w S e = (f (insert e S) - f S) / w e :=
  rfl

theorem density_mul_cost {α : Type*} [DecidableEq α] (f : Finset α → ℝ) {w : α → ℝ}
    (S : Finset α) {e : α} (hw : w e ≠ 0) :
    density f w S e * w e = marginalGain f S e :=
  div_mul_cancel₀ _ hw

theorem density_le_one_iff {α : Type*} [DecidableEq α] {f : Finset α → ℝ} {w : α → ℝ}
    {S : Finset α} {e : α} (hw : 0 < w e) :
    density f w S e ≤ 1 ↔ marginalGain f S e ≤ w e :=
  div_le_one hw

/-- Regularized profit objective `h(S) = f(S) - c(S)` (`main.tex:664`). -/
@[expose] def profit {α : Type*} (f : Finset α → ℝ) (w : α → ℝ) (S : Finset α) : ℝ :=
  f S - modularCost w S

theorem profit_eq_sub {α : Type*} (f : Finset α → ℝ) (w : α → ℝ) (S : Finset α) :
    profit f w S = f S - modularCost w S :=
  rfl

@[simp] theorem profit_empty_of_map_empty {α : Type*} {f : Finset α → ℝ} (w : α → ℝ)
    (hf0 : f ∅ = 0) : profit f w ∅ = 0 := by
  simp [profit, modularCost, hf0]

/-- `OPT` maximizes `f(S) - c(S)` over all subsets `S ⊆ V` (`main.tex:664, 1174`). -/
def IsOptimalSet {α : Type*} (f : Finset α → ℝ) (w : α → ℝ) (OPT : Finset α) : Prop :=
  ∀ S : Finset α, profit f w S ≤ profit f w OPT

theorem isOptimalSet_iff {α : Type*} {f : Finset α → ℝ} {w : α → ℝ} {OPT : Finset α} :
    IsOptimalSet f w OPT ↔ ∀ S : Finset α, profit f w S ≤ profit f w OPT :=
  Iff.rfl

theorem IsOptimalSet.cost_le_val {α : Type*} {f : Finset α → ℝ} {w : α → ℝ} {OPT : Finset α}
    (hf0 : f ∅ = 0) (hopt : IsOptimalSet f w OPT) : modularCost w OPT ≤ f OPT := by
  have h := hopt ∅
  simp only [profit, modularCost, modularSum_empty, hf0, sub_self] at h
  linarith

/-- Logarithmic term `A = c(OPT) * log (f(OPT) / c(OPT))` appearing in Theorems 1–3
(`main.tex:829, 1179, 1199`). -/
@[expose] noncomputable def logRegTerm {α : Type*} (f : Finset α → ℝ) (w : α → ℝ)
    (OPT : Finset α) : ℝ :=
  modularCost w OPT * Real.log (f OPT / modularCost w OPT)

theorem logRegTerm_eq_mul_log {α : Type*} (f : Finset α → ℝ) (w : α → ℝ) (OPT : Finset α) :
    logRegTerm f w OPT = modularCost w OPT * Real.log (f OPT / modularCost w OPT) :=
  rfl

@[simp] theorem logRegTerm_empty {α : Type*} (f : Finset α → ℝ) (w : α → ℝ) :
    logRegTerm f w ∅ = 0 := by
  simp [logRegTerm, modularCost]

theorem logRegTerm_nonneg {α : Type*} {f : Finset α → ℝ} {w : α → ℝ} {OPT : Finset α}
    (hf0 : f ∅ = 0) (hw : ∀ x, 0 < w x) (hopt : IsOptimalSet f w OPT) :
    0 ≤ logRegTerm f w OPT := by
  by_cases hE : OPT = ∅
  · subst hE; simp [logRegTerm, modularCost]
  · have hcpos : 0 < modularCost w OPT :=
      modularCost_pos_of_nonempty hw (Finset.nonempty_iff_ne_empty.mpr hE)
    have hle : modularCost w OPT ≤ f OPT := hopt.cost_le_val hf0
    have h1 : 1 ≤ f OPT / modularCost w OPT := (one_le_div hcpos).mpr hle
    exact mul_nonneg hcpos.le (Real.log_nonneg h1)

/-- Minimum single-element cost `c_min = min_{e ∈ V} c(e)` on a nonempty finite ground set
(`main.tex:758`). -/
noncomputable def costMin {α : Type*} [Fintype α] [Nonempty α] (w : α → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty w

/-- Maximum single-element cost `c_max = max_{e ∈ V} c(e)` on a nonempty finite ground set
(`main.tex:758`). -/
noncomputable def costMax {α : Type*} [Fintype α] [Nonempty α] (w : α → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty w

theorem costMin_le {α : Type*} [Fintype α] [Nonempty α] (w : α → ℝ) (x : α) :
    costMin w ≤ w x :=
  Finset.inf'_le w (Finset.mem_univ x)

theorem le_costMax {α : Type*} [Fintype α] [Nonempty α] (w : α → ℝ) (x : α) :
    w x ≤ costMax w :=
  Finset.le_sup' w (Finset.mem_univ x)

theorem le_costMin_iff {α : Type*} [Fintype α] [Nonempty α] {w : α → ℝ} {a : ℝ} :
    a ≤ costMin w ↔ ∀ x, a ≤ w x := by
  simpa only [costMin, Finset.mem_univ, forall_const] using
    Finset.le_inf'_iff Finset.univ_nonempty w

theorem costMax_le_iff {α : Type*} [Fintype α] [Nonempty α] {w : α → ℝ} {a : ℝ} :
    costMax w ≤ a ↔ ∀ x, w x ≤ a := by
  simpa only [costMax, Finset.mem_univ, forall_const] using
    Finset.sup'_le_iff Finset.univ_nonempty w

theorem costMin_pos {α : Type*} [Fintype α] [Nonempty α] {w : α → ℝ} (hw : ∀ x, 0 < w x) :
    0 < costMin w :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ => hw x

theorem costMin_le_modularCost {α : Type*} [Fintype α] [Nonempty α] {w : α → ℝ}
    (hw : ∀ x, 0 < w x) {S : Finset α} (hS : S.Nonempty) :
    costMin w ≤ modularCost w S := by
  obtain ⟨x, hx⟩ := hS
  calc
    costMin w ≤ w x := costMin_le w x
    _ ≤ ∑ y ∈ S, w y := Finset.single_le_sum (fun y _ => (hw y).le) hx

/-! ## Application: Directed Vertex Cover (`main.tex:1264-1270`) -/

/-- Weighted directed vertex cover utility function `f(S) = ∑_{u ∈ N(S) ∪ S} w(u)`
(`main.tex:1264-1270`), expressed via `Cslib.Algorithms.Lean.Submodular.weightedCoverage`. -/
@[expose] def directedVertexCover {α : Type*} [DecidableEq α] (outNbrs : α → Finset α)
    (wt : α → ℝ) (S : Finset α) : ℝ :=
  weightedCoverage (fun u => insert u (outNbrs u)) wt S

theorem directedVertexCover_eq_sum {α : Type*} [DecidableEq α] (outNbrs : α → Finset α)
    (wt : α → ℝ) (S : Finset α) :
    directedVertexCover outNbrs wt S = ∑ u ∈ S.biUnion (fun v => insert v (outNbrs v)), wt u :=
  rfl

@[simp] theorem directedVertexCover_empty {α : Type*} [DecidableEq α]
    (outNbrs : α → Finset α) (wt : α → ℝ) :
    directedVertexCover outNbrs wt ∅ = 0 :=
  weightedCoverage_empty _ _

/-- Weighted directed vertex cover is monotone (`main.tex:1266`). -/
theorem monotone_directedVertexCover {α : Type*} [DecidableEq α]
    (outNbrs : α → Finset α) {wt : α → ℝ} (hwt : ∀ u, 0 ≤ wt u) :
    Monotone (directedVertexCover outNbrs wt) :=
  monotone_weightedCoverage _ hwt

/-- Weighted directed vertex cover is submodular (`main.tex:1266`). -/
theorem isSubmodular_directedVertexCover {α : Type*} [DecidableEq α]
    (outNbrs : α → Finset α) {wt : α → ℝ} (hwt : ∀ u, 0 ≤ wt u) :
    IsSubmodular (directedVertexCover outNbrs wt) :=
  isSubmodular_weightedCoverage _ hwt

end Papers.arxiv_2408_04620
