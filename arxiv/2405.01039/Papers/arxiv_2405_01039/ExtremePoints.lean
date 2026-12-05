module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasuko Matsui, Takeshi Naitoh, Ping Zhan,
   "A first efficient algorithm for enumerating all the extreme points of a bisubmodular
   polyhedron", arXiv:2405.01039, https://arxiv.org/abs/2405.01039. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2405_01039.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Extreme Point Theorem for Bisubmodular Polyhedra

This module formalizes the topological/polyhedral properties of `P_*(f)`, the signed-ring closure
property `(†)` of `ℱ(x)`, and Theorem `th:ext` (the Extreme point theorem [cu, bc, ck]) from
Section 2.1–2.2 of Yasuko Matsui, Takeshi Naitoh, and Ping Zhan, *"A first efficient algorithm
for enumerating all the extreme points of a bisubmodular polyhedron"* (`arXiv:2405.01039`).

## Main results

* `convex_bisubmodularPolyhedron`, `isClosed_bisubmodularPolyhedron`,
  `isBounded_bisubmodularPolyhedron`, `isCompact_bisubmodularPolyhedron`,
  `nonempty_bisubmodularPolyhedron`: convexity, compactness, and nonemptiness of `P_*(f)`.
* `tightFamily_closed_reducedUnion_reducedInter`: property `(†)`, closure of `ℱ(x)` under
  `⊔` and `⊓`.
* `mem_extremePoints_bisubmodularPolyhedron_iff` (Theorem `th:ext`, Extreme point theorem):
  `x ∈ extremePoints ℝ (P_*(f))` iff `x` arises from a maximal signed chain
  `(U₀, W₀) ⊏ (U₁, W₁) ⊏ ⋯ ⊏ (Uₙ, Wₙ)` satisfying eq. `eq:chain_2`.
-/

public section

namespace Papers.arxiv_2405_01039

open Finset Set

section BasicPolyhedron

variable {N : Type*}

/-- `P_*(f)` is convex. -/
theorem convex_bisubmodularPolyhedron (f : SignedSubset N → ℝ) :
    Convex ℝ (bisubmodularPolyhedron f) := by
  rw [bisubmodularPolyhedron_eq_tauCeti_polyhedron]
  exact TauCeti.convex_polyhedron

/-- `P_*(f)` is closed in `N → ℝ`. -/
theorem isClosed_bisubmodularPolyhedron (f : SignedSubset N → ℝ) :
    IsClosed (bisubmodularPolyhedron f) := by
  have h : bisubmodularPolyhedron f =
      ⋂ A : SignedSubset N, (fun x : N → ℝ => evalSigned x A) ⁻¹' Set.Iic (f A) := by
    ext x
    simp [mem_bisubmodularPolyhedron_iff]
  rw [h]
  refine isClosed_iInter fun A => isClosed_Iic.preimage ?_
  have heq : (fun x : N → ℝ => evalSigned x A) =
      fun x => (∑ i ∈ A.pos, x i) - ∑ i ∈ A.neg, x i := by
    funext x; exact evalSigned_eq_sum_sub x A
  rw [heq]
  fun_prop

/-- Every `x ∈ P_*(f)` has coordinates bounded by `-f(∅, {i}) ≤ x i ≤ f({i}, ∅)`. -/
theorem coord_bounds_of_mem_bisubmodularPolyhedron {f : SignedSubset N → ℝ} {x : N → ℝ}
    (hx : x ∈ bisubmodularPolyhedron f) (i : N) :
    -f (SignedSubset.singleNeg i) ≤ x i ∧ x i ≤ f (SignedSubset.singlePos i) := by
  have h1 := mem_bisubmodularPolyhedron_iff.1 hx (SignedSubset.singlePos i)
  have h2 := mem_bisubmodularPolyhedron_iff.1 hx (SignedSubset.singleNeg i)
  simp only [evalSigned_singlePos, evalSigned_singleNeg] at h1 h2
  exact ⟨by linarith, h1⟩

/-- `P_*(f)` is bounded in `N → ℝ` when `N` is finite. -/
theorem isBounded_bisubmodularPolyhedron [Finite N] (f : SignedSubset N → ℝ) :
    Bornology.IsBounded (bisubmodularPolyhedron f) := by
  have := Fintype.ofFinite N
  let b : N → ℝ := fun j => |f (SignedSubset.singlePos j)| + |f (SignedSubset.singleNeg j)|
  let R : ℝ := ∑ i : N, b i
  rw [Metric.isBounded_iff_subset_closedBall (0 : N → ℝ)]
  refine ⟨R, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg]
  · intro i
    have ⟨hl, hu⟩ := coord_bounds_of_mem_bisubmodularPolyhedron hx i
    have hterm : ‖x i‖ ≤ b i := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [le_abs_self (f (SignedSubset.singleNeg i)),
          abs_nonneg (f (SignedSubset.singlePos i))],
        by linarith [le_abs_self (f (SignedSubset.singlePos i)),
          abs_nonneg (f (SignedSubset.singleNeg i))]⟩
    exact hterm.trans (Finset.single_le_sum (f := b) (fun j _ => by positivity) (Finset.mem_univ i))
  · exact Finset.sum_nonneg fun j _ => by positivity

/-- `P_*(f)` is compact in `N → ℝ` when `N` is finite. -/
theorem isCompact_bisubmodularPolyhedron [Finite N] (f : SignedSubset N → ℝ) :
    IsCompact (bisubmodularPolyhedron f) := by
  have := Fintype.ofFinite N
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_bisubmodularPolyhedron f)
    (isBounded_bisubmodularPolyhedron f)

/-- Kernel characterization of extreme points of `P_*(f)` via
`TauCeti.mem_extremePoints_polyhedron_iff`. -/
theorem mem_extremePoints_bisubmodularPolyhedron_iff_ker [Finite N]
    {f : SignedSubset N → ℝ} {x : N → ℝ} :
    x ∈ extremePoints ℝ (bisubmodularPolyhedron f) ↔
      x ∈ bisubmodularPolyhedron f ∧
        ∀ w : N → ℝ, (∀ A ∈ tightFamily f x, evalSigned w A = 0) → w = 0 := by
  classical
  have := Fintype.ofFinite N
  rw [bisubmodularPolyhedron_eq_tauCeti_polyhedron, TauCeti.mem_extremePoints_polyhedron_iff]
  constructor
  · rintro ⟨hx, hker⟩
    refine ⟨hx, fun w hw => hker w fun A hA => ?_⟩
    rw [TauCeti.mem_activeSet, negEvalSignedDual_apply, neg_inj] at hA
    rw [negEvalSignedDual_apply, hw A (mem_tightFamily_iff.2 hA), neg_zero]
  · rintro ⟨hx, hker⟩
    refine ⟨hx, fun w hw => hker w fun A hA => ?_⟩
    have hact : A ∈ TauCeti.activeSet negEvalSignedDual (fun B => -f B) x := by
      rw [TauCeti.mem_activeSet, negEvalSignedDual_apply, mem_tightFamily_iff.1 hA]
    have h0 := hw A hact
    rw [negEvalSignedDual_apply, neg_eq_zero] at h0
    exact h0

end BasicPolyhedron

/-! ### Closure of `ℱ(x)` under `⊔` and `⊓`, and signed ring family structure -/

section TightFamily

variable {N : Type*}

/-- `(∅, ∅) ∈ ℱ(x)` whenever `f(∅, ∅) = 0`. -/
theorem empty_mem_tightFamily {f : SignedSubset N → ℝ} (hf0 : f ∅ = 0) (x : N → ℝ) :
    (∅ : SignedSubset N) ∈ tightFamily f x := by
  rw [mem_tightFamily_iff, evalSigned_empty, hf0]

variable [DecidableEq N]

/-- Property `(†)` (Section 2.2): `ℱ(x)` is closed under `⊔` and `⊓` for `x ∈ P_*(f)`. -/
theorem tightFamily_closed_reducedUnion_reducedInter [Finite N]
    {f : SignedSubset N → ℝ} (hf : IsBisubmodular f) {x : N → ℝ}
    (hx : x ∈ bisubmodularPolyhedron f) {A B : SignedSubset N}
    (hA : A ∈ tightFamily f x) (hB : B ∈ tightFamily f x) :
    A.reducedUnion B ∈ tightFamily f x ∧ A.reducedInter B ∈ tightFamily f x := by
  have hmod := evalSigned_reducedUnion_add_reducedInter x A B
  have hbis := hf.le A B
  have hu := mem_bisubmodularPolyhedron_iff.1 hx (A.reducedUnion B)
  have hi := mem_bisubmodularPolyhedron_iff.1 hx (A.reducedInter B)
  simp only [mem_tightFamily_iff] at hA hB ⊢
  exact ⟨by linarith, by linarith⟩

/-- `ℱ(x)` is closed under conformal union `A ⊔ (A ⊔ B)`. -/
theorem tightFamily_closed_conformalUnion [Finite N]
    {f : SignedSubset N → ℝ} (hf : IsBisubmodular f) {x : N → ℝ}
    (hx : x ∈ bisubmodularPolyhedron f) {A B : SignedSubset N}
    (hA : A ∈ tightFamily f x) (hB : B ∈ tightFamily f x) :
    A.conformalUnion B ∈ tightFamily f x := by
  rw [SignedSubset.conformalUnion_eq]
  have h1 := (tightFamily_closed_reducedUnion_reducedInter hf hx hA hB).1
  exact (tightFamily_closed_reducedUnion_reducedInter hf hx hA h1).1

/-- Every maximal element of a `⊔`-closed family `F ⊆ 3^N` has support containing the support
of every element of `F` (so all maximal elements share the same support `Supp(F)`). -/
theorem support_subset_of_maximal_conformal {F : Set (SignedSubset N)}
    (hconf : ∀ A ∈ F, ∀ B ∈ F, A.conformalUnion B ∈ F)
    {A : SignedSubset N} (hA : A ∈ F) (hmax : ∀ C ∈ F, A ≤ C → C = A)
    {B : SignedSubset N} (hB : B ∈ F) : B.support ⊆ A.support := by
  have hC : A.conformalUnion B ∈ F := hconf A hA B hB
  have hle : A ≤ A.conformalUnion B := SignedSubset.le_conformalUnion A B
  have heq : A.conformalUnion B = A := hmax _ hC hle
  have hsupp : A.support ∪ B.support = A.support := by
    rw [← SignedSubset.support_conformalUnion, heq]
  exact Finset.subset_union_right.trans hsupp.subset

/-- For an extreme point `x` of `P_*(f)`, `ℱ(x)` is spanning: every `i ∈ N` lies in the support
of some tight signed subset. -/
theorem exists_mem_tightFamily_support_of_extreme [Finite N]
    {f : SignedSubset N → ℝ} {x : N → ℝ}
    (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) (i : N) :
    ∃ A ∈ tightFamily f x, i ∈ A.support := by
  by_contra h
  push Not at h
  have hker := (mem_extremePoints_bisubmodularPolyhedron_iff_ker.1 hx).2 (Pi.single i (1 : ℝ))
  have hzero : ∀ A ∈ tightFamily f x, evalSigned (Pi.single i (1 : ℝ)) A = 0 := by
    intro A hA
    have hi := h A hA
    rw [SignedSubset.mem_support, not_or] at hi
    rw [evalSigned_eq_sum_sub]
    have hp : ∑ j ∈ A.pos, (Pi.single i (1 : ℝ) : N → ℝ) j = 0 :=
      Finset.sum_eq_zero fun j hj => Pi.single_eq_of_ne (fun heq : j = i => hi.1 (heq ▸ hj)) _
    have hn : ∑ j ∈ A.neg, (Pi.single i (1 : ℝ) : N → ℝ) j = 0 :=
      Finset.sum_eq_zero fun j hj => Pi.single_eq_of_ne (fun heq : j = i => hi.2 (heq ▸ hj)) _
    rw [hp, hn, sub_self]
  have h1 := congrFun (hker hzero) i
  simp at h1

/-- Every extreme point `x` of `P_*(f)` admits an orthant `(S, T) ∈ ℱ(x)` (i.e., lies in some
base polyhedron `B_{(S, T)}(f)`). -/
theorem exists_orthant_mem_tightFamily_of_extreme [Fintype N]
    {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f) {x : N → ℝ}
    (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) :
    ∃ O : SignedSubset N, IsOrthant O ∧ O ∈ tightFamily f x := by
  classical
  let S : Finset (SignedSubset N) := Finset.univ.filter (fun A => A ∈ tightFamily f x)
  have hSne : S.Nonempty := ⟨∅, Finset.mem_filter.2
    ⟨Finset.mem_univ _, empty_mem_tightFamily hf.map_empty x⟩⟩
  obtain ⟨O, hOS, hOmax⟩ := S.exists_max_image (fun A => A.support.card) hSne
  have hOmem : O ∈ tightFamily f x := (Finset.mem_filter.1 hOS).2
  have hmax : ∀ C ∈ tightFamily f x, O ≤ C → C = O := by
    intro C hC hOC
    by_contra hne
    have hlt : O < C := lt_of_le_of_ne hOC (Ne.symm hne)
    have hss : O.support ⊂ C.support := (SignedSubset.lt_iff_le_and_support_ssubset.1 hlt).2
    have hcard := Finset.card_lt_card hss
    have hle := hOmax C (Finset.mem_filter.2 ⟨Finset.mem_univ _, hC⟩)
    omega
  refine ⟨O, ?_, hOmem⟩
  rw [isOrthant_iff]
  intro i
  obtain ⟨B, hB, hiB⟩ := exists_mem_tightFamily_support_of_extreme hx i
  have hsub := support_subset_of_maximal_conformal
    (fun A hA B hB => tightFamily_closed_conformalUnion hf.isBisubmodular hx.1 hA hB) hOmem hmax hB
  exact SignedSubset.mem_support.1 (hsub hiB)

/-- For an extreme point `x` and an orthant `O ∈ ℱ(x)`, the subfamily `{A ∈ ℱ(x) | A ≤ O}`
separates every pair of distinct elements `i ≠ j`. -/
theorem orthantSubfamily_separates [Fintype N]
    {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f) {x : N → ℝ}
    (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {O : SignedSubset N} (hO : IsOrthant O) (hOm : O ∈ tightFamily f x)
    {i j : N} (hij : i ≠ j) :
    ∃ A ∈ tightFamily f x, A ≤ O ∧
      ((i ∈ A.support ∧ j ∉ A.support) ∨ (j ∈ A.support ∧ i ∉ A.support)) := by
  by_contra h
  push Not at h
  have hsep : ∀ A ∈ tightFamily f x, A ≤ O → (i ∈ A.support ↔ j ∈ A.support) := by
    intro A hA hAO
    have ⟨h1, h2⟩ := h A hA hAO
    exact ⟨h1, h2⟩
  have hO_supp : ∀ k : N, O.charVec k = 1 ∨ O.charVec k = -1 := by
    intro k
    rcases isOrthant_iff.1 hO k with hp | hn
    · exact Or.inl (SignedSubset.charVec_of_mem_pos hp)
    · exact Or.inr (SignedSubset.charVec_of_mem_neg hn)
  have hle_union : ∀ B : SignedSubset N, B.reducedUnion O ≤ O := by
    intro B
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rcases SignedSubset.mem_reducedUnion_pos.1 hk with ⟨_, _, hOn⟩
      exact (isOrthant_iff.1 hO k).resolve_right hOn
    · rcases SignedSubset.mem_reducedUnion_neg.1 hk with ⟨_, _, hOp⟩
      exact (isOrthant_iff.1 hO k).resolve_left hOp
  have hrel : ∀ B ∈ tightFamily f x,
      O.charVec i * B.charVec i = O.charVec j * B.charVec j := by
    intro B hB
    have hcl := tightFamily_closed_reducedUnion_reducedInter hf.isBisubmodular hx.1 hB hOm
    have hI := hsep (B.reducedInter O) hcl.2 (SignedSubset.reducedInter_le_right B O)
    have hU := hsep (B.reducedUnion O) hcl.1 (hle_union B)
    have hmemI : ∀ k : N, k ∈ (B.reducedInter O).support ↔ O.charVec k * B.charVec k = 1 := by
      intro k
      simp only [SignedSubset.mem_support, SignedSubset.mem_reducedInter_pos,
        SignedSubset.mem_reducedInter_neg]
      have hpO := SignedSubset.charVec_eq_one_iff (A := O) (i := k)
      have hnO := SignedSubset.charVec_eq_neg_one_iff (A := O) (i := k)
      have hpB := SignedSubset.charVec_eq_one_iff (A := B) (i := k)
      have hnB := SignedSubset.charVec_eq_neg_one_iff (A := B) (i := k)
      have hzB := SignedSubset.charVec_eq_zero_iff (A := B) (i := k)
      rcases SignedSubset.charVec_range B k with hBk | hBk | hBk <;>
        rcases hO_supp k with hOk | hOk <;> simp_all
    have hmemU : ∀ k : N, k ∈ (B.reducedUnion O).support ↔ O.charVec k * B.charVec k ≠ -1 := by
      intro k
      simp only [SignedSubset.mem_support, SignedSubset.mem_reducedUnion_pos,
        SignedSubset.mem_reducedUnion_neg]
      have hpO := SignedSubset.charVec_eq_one_iff (A := O) (i := k)
      have hnO := SignedSubset.charVec_eq_neg_one_iff (A := O) (i := k)
      have hpB := SignedSubset.charVec_eq_one_iff (A := B) (i := k)
      have hnB := SignedSubset.charVec_eq_neg_one_iff (A := B) (i := k)
      have hzB := SignedSubset.charVec_eq_zero_iff (A := B) (i := k)
      rcases SignedSubset.charVec_range B k with hBk | hBk | hBk <;>
        rcases hO_supp k with hOk | hOk <;> simp_all
    rw [hmemI i, hmemI j] at hI
    rw [hmemU i, hmemU j] at hU
    rcases SignedSubset.charVec_range B i with hBi | hBi | hBi <;>
      rcases SignedSubset.charVec_range B j with hBj | hBj | hBj <;>
      rcases hO_supp i with hOi | hOi <;>
      rcases hO_supp j with hOj | hOj <;>
      simp_all
  let w : N → ℝ :=
    Pi.single i (O.charVec i : ℝ) - Pi.single j (O.charVec j : ℝ)
  have hw0 : w = 0 := by
    refine (mem_extremePoints_bisubmodularPolyhedron_iff_ker.1 hx).2 w fun B hB => ?_
    rw [evalSigned_eq_sum_charVec]
    have hwsum : ∑ k : N, (B.charVec k : ℝ) * w k =
        (B.charVec i : ℝ) * (O.charVec i : ℝ) - (B.charVec j : ℝ) * (O.charVec j : ℝ) := by
      simp [w, mul_sub, Pi.single_apply, Finset.sum_sub_distrib]
    rw [hwsum]
    have hr : ((O.charVec i * B.charVec i : ℤ) : ℝ) = ((O.charVec j * B.charVec j : ℤ) : ℝ) := by
      exact_mod_cast hrel B hB
    push_cast at hr
    linarith
  have hwi := congrFun hw0 i
  simp only [w, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, sub_zero,
    Pi.zero_apply] at hwi
  rcases hO_supp i with hOi | hOi <;> simp [hOi] at hwi

end TightFamily

/-! ### Maximal signed chains and the Extreme Point Theorem (Theorem `th:ext`) -/

section ExtremePointTheorem

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- A maximal signed chain `(U₀, W₀) ⊏ (U₁, W₁) ⊏ ⋯ ⊏ (Uₙ, Wₙ)` in `3^N` with
`(U₀, W₀) = (∅, ∅)` (eq. `eq:chain_1`). -/
def IsMaximalSignedChain (c : Fin (Fintype.card N + 1) → SignedSubset N) : Prop :=
  c 0 = ∅ ∧ StrictMono c

omit [DecidableEq N] in
theorem isMaximalSignedChain_iff {c : Fin (Fintype.card N + 1) → SignedSubset N} :
    IsMaximalSignedChain c ↔ c 0 = ∅ ∧ StrictMono c := Iff.rfl

/-- A vector `x : N → ℝ` satisfies the chain increment equations (eq. `eq:chain_2`) with respect
to a chain `c` and function `f`. -/
def MatchesChain (f : SignedSubset N → ℝ) (x : N → ℝ)
    (c : Fin (Fintype.card N + 1) → SignedSubset N) : Prop :=
  ∀ k : Fin (Fintype.card N),
    ((c k.castSucc).pos ⊂ (c k.succ).pos ∧ (c k.castSucc).neg = (c k.succ).neg ∧
      f (c k.succ) - f (c k.castSucc) = ∑ i ∈ (c k.succ).pos \ (c k.castSucc).pos, x i) ∨
    ((c k.castSucc).neg ⊂ (c k.succ).neg ∧ (c k.castSucc).pos = (c k.succ).pos ∧
      f (c k.succ) - f (c k.castSucc) = -∑ i ∈ (c k.succ).neg \ (c k.castSucc).neg, x i)

/-- In a maximal signed chain of length `n + 1`, the `k`-th signed subset has support cardinality
exactly `k`. -/
theorem card_support_of_isMaximalSignedChain
    {c : Fin (Fintype.card N + 1) → SignedSubset N} (hc : IsMaximalSignedChain c)
    (k : Fin (Fintype.card N + 1)) : (c k).support.card = k.val := by
  have hmono : ∀ a b : Fin (Fintype.card N + 1), a < b → (c a).support.card < (c b).support.card :=
    fun _ _ hab => Finset.card_lt_card ((SignedSubset.lt_iff_le_and_support_ssubset.1 (hc.2 hab)).2)
  have hge : ∀ (m : ℕ) (hm : m < Fintype.card N + 1), m ≤ (c ⟨m, hm⟩).support.card := by
    intro m
    induction m with
    | zero => intro hm; exact Nat.zero_le _
    | succ r ih =>
      intro hm
      have h1 := ih (Nat.lt_of_succ_lt hm)
      have h2 := hmono ⟨r, Nat.lt_of_succ_lt hm⟩ ⟨r + 1, hm⟩ (Nat.lt_succ_self r)
      omega
  have hle : ∀ d : ℕ, ∀ (m : ℕ) (hm : m < Fintype.card N + 1), m + d = Fintype.card N →
      (c ⟨m, hm⟩).support.card + d ≤ Fintype.card N := by
    intro d
    induction d with
    | zero =>
      intro m hm _
      simpa using Finset.card_le_univ (c ⟨m, hm⟩).support
    | succ r ih =>
      intro m hm hsum
      have hnext : m + 1 < Fintype.card N + 1 := by omega
      have h1 := ih (m + 1) hnext (by omega)
      have h2 := hmono ⟨m, hm⟩ ⟨m + 1, hnext⟩ (Nat.lt_succ_self m)
      omega
  have h1 := hge k.val k.isLt
  have h2 := hle (Fintype.card N - k.val) k.val k.isLt (by omega)
  have hk : (⟨k.val, k.isLt⟩ : Fin (Fintype.card N + 1)) = k := Fin.eta k k.isLt
  rw [hk] at h1 h2
  omega

/-- Each step `k → k + 1` of a maximal signed chain inserts a unique element `e ∉ (c k).support`
into either `pos` or `neg`. -/
theorem step_of_isMaximalSignedChain
    {c : Fin (Fintype.card N + 1) → SignedSubset N} (hc : IsMaximalSignedChain c)
    (k : Fin (Fintype.card N)) :
    ∃ e : N, e ∉ (c k.castSucc).support ∧
      (c k.succ = (c k.castSucc).insertPos e ∨ c k.succ = (c k.castSucc).insertNeg e) := by
  have hlt : c k.castSucc < c k.succ := hc.2 Fin.castSucc_lt_succ
  have ⟨hle, hss⟩ := SignedSubset.lt_iff_le_and_support_ssubset.1 hlt
  have hcard_diff : ((c k.succ).support \ (c k.castSucc).support).card = 1 := by
    rw [Finset.card_sdiff_of_subset hss.subset,
      card_support_of_isMaximalSignedChain hc k.succ,
      card_support_of_isMaximalSignedChain hc k.castSucc]
    simp
  obtain ⟨e, heq⟩ := Finset.card_eq_one.1 hcard_diff
  have he_mem : e ∈ (c k.succ).support \ (c k.castSucc).support := heq ▸ Finset.mem_singleton_self e
  have ⟨he_succ, he_not⟩ := Finset.mem_sdiff.1 he_mem
  have he_not' : e ∉ (c k.castSucc).pos ∧ e ∉ (c k.castSucc).neg := by
    simpa [SignedSubset.mem_support, not_or] using he_not
  refine ⟨e, he_not, ?_⟩
  rcases SignedSubset.mem_support.1 he_succ with hep | hen
  · left
    ext i
    · simp only [SignedSubset.pos_insertPos, Finset.mem_insert]
      constructor
      · intro hi
        by_cases hie : i = e
        · exact Or.inl hie
        · right
          have hi_supp : i ∈ (c k.castSucc).support := by
            by_contra hni
            have hmem : i ∈ (c k.succ).support \ (c k.castSucc).support :=
              Finset.mem_sdiff.2 ⟨SignedSubset.mem_support.2 (Or.inl hi), hni⟩
            rw [heq, Finset.mem_singleton] at hmem
            exact hie hmem
          rcases SignedSubset.mem_support.1 hi_supp with hp | hn
          · exact hp
          · exact absurd (hle.2 hn) (Finset.disjoint_left.1 (c k.succ).disjoint hi)
      · rintro (rfl | hi)
        · exact hep
        · exact hle.1 hi
    · simp only [SignedSubset.neg_insertPos, Finset.erase_eq_of_notMem he_not'.2]
      constructor
      · intro hi
        have hie : i ≠ e := fun h => Finset.disjoint_left.1 (c k.succ).disjoint hep (h ▸ hi)
        have hi_supp : i ∈ (c k.castSucc).support := by
          by_contra hni
          have hmem : i ∈ (c k.succ).support \ (c k.castSucc).support :=
            Finset.mem_sdiff.2 ⟨SignedSubset.mem_support.2 (Or.inr hi), hni⟩
          rw [heq, Finset.mem_singleton] at hmem
          exact hie hmem
        rcases SignedSubset.mem_support.1 hi_supp with hp | hn
        · exact absurd (hle.1 hp) (Finset.disjoint_right.1 (c k.succ).disjoint hi)
        · exact hn
      · exact fun hi => hle.2 hi
  · right
    ext i
    · simp only [SignedSubset.pos_insertNeg, Finset.erase_eq_of_notMem he_not'.1]
      constructor
      · intro hi
        have hie : i ≠ e := fun h => Finset.disjoint_right.1 (c k.succ).disjoint hen (h ▸ hi)
        have hi_supp : i ∈ (c k.castSucc).support := by
          by_contra hni
          have hmem : i ∈ (c k.succ).support \ (c k.castSucc).support :=
            Finset.mem_sdiff.2 ⟨SignedSubset.mem_support.2 (Or.inl hi), hni⟩
          rw [heq, Finset.mem_singleton] at hmem
          exact hie hmem
        rcases SignedSubset.mem_support.1 hi_supp with hp | hn
        · exact hp
        · exact absurd (hle.2 hn) (Finset.disjoint_left.1 (c k.succ).disjoint hi)
      · exact fun hi => hle.1 hi
    · simp only [SignedSubset.neg_insertNeg, Finset.mem_insert]
      constructor
      · intro hi
        by_cases hie : i = e
        · exact Or.inl hie
        · right
          have hi_supp : i ∈ (c k.castSucc).support := by
            by_contra hni
            have hmem : i ∈ (c k.succ).support \ (c k.castSucc).support :=
              Finset.mem_sdiff.2 ⟨SignedSubset.mem_support.2 (Or.inr hi), hni⟩
            rw [heq, Finset.mem_singleton] at hmem
            exact hie hmem
          rcases SignedSubset.mem_support.1 hi_supp with hp | hn
          · exact absurd (hle.1 hp) (Finset.disjoint_right.1 (c k.succ).disjoint hi)
          · exact hn
      · rintro (rfl | hi)
        · exact hen
        · exact hle.2 hi

/-- For a maximal signed chain `c` and `f ∅ = 0`, `MatchesChain f x c` is equivalent to every
chain element being tight: `∀ k, evalSigned x (c k) = f (c k)`. -/
theorem matchesChain_iff_forall_evalSigned_eq {f : SignedSubset N → ℝ} (hf0 : f ∅ = 0)
    {x : N → ℝ} {c : Fin (Fintype.card N + 1) → SignedSubset N} (hc : IsMaximalSignedChain c) :
    MatchesChain f x c ↔ ∀ k : Fin (Fintype.card N + 1), evalSigned x (c k) = f (c k) := by
  constructor
  · intro hm ⟨k, hk⟩
    induction k with
    | zero =>
      change evalSigned x (c 0) = f (c 0)
      rw [hc.1, evalSigned_empty, hf0]
    | succ m ih =>
      have hm_prev := ih (Nat.lt_of_succ_lt hk)
      have hk' : m < Fintype.card N := Nat.lt_of_succ_lt_succ hk
      let kf : Fin (Fintype.card N) := ⟨m, hk'⟩
      have hstep := hm kf
      have hprev_eq : (⟨m, Nat.lt_of_succ_lt hk⟩ : Fin (Fintype.card N + 1)) = kf.castSucc := rfl
      have hsucc_eq : (⟨m + 1, hk⟩ : Fin (Fintype.card N + 1)) = kf.succ := rfl
      rw [hprev_eq] at hm_prev
      rw [hsucc_eq]
      rcases hstep with ⟨hpos, hneg, hval⟩ | ⟨hneg, hpos, hval⟩
      · have hdiff : evalSigned x (c kf.succ) - evalSigned x (c kf.castSucc) =
            ∑ i ∈ (c kf.succ).pos \ (c kf.castSucc).pos, x i := by
          rw [evalSigned_eq_sum_sub, evalSigned_eq_sum_sub, ← hneg,
            Finset.sum_sdiff_eq_sub hpos.subset]
          ring
        linarith
      · have hdiff : evalSigned x (c kf.succ) - evalSigned x (c kf.castSucc) =
            -∑ i ∈ (c kf.succ).neg \ (c kf.castSucc).neg, x i := by
          rw [evalSigned_eq_sum_sub, evalSigned_eq_sum_sub, ← hpos,
            Finset.sum_sdiff_eq_sub hneg.subset]
          ring
        linarith
  · intro hall k
    obtain ⟨e, he, hstep⟩ := step_of_isMaximalSignedChain hc k
    have he' : e ∉ (c k.castSucc).pos ∧ e ∉ (c k.castSucc).neg := by
      simpa [SignedSubset.mem_support, not_or] using he
    rcases hstep with hpos | hneg
    · left
      refine ⟨?_, ?_, ?_⟩
      · rw [hpos, SignedSubset.pos_insertPos]
        exact Finset.ssubset_insert he'.1
      · rw [hpos, SignedSubset.neg_insertPos, Finset.erase_eq_of_notMem he'.2]
      · rw [← hall k.succ, ← hall k.castSucc, hpos, evalSigned_insertPos_of_notMem x he]
        simp [SignedSubset.pos_insertPos, Finset.insert_sdiff_of_notMem _ he'.1]
    · right
      refine ⟨?_, ?_, ?_⟩
      · rw [hneg, SignedSubset.neg_insertNeg]
        exact Finset.ssubset_insert he'.2
      · rw [hneg, SignedSubset.pos_insertNeg, Finset.erase_eq_of_notMem he'.1]
      · rw [← hall k.succ, ← hall k.castSucc, hneg, evalSigned_insertNeg_of_notMem x he]
        simp [SignedSubset.neg_insertNeg, Finset.insert_sdiff_of_notMem _ he'.2]

/-- Construct the unique vector `x : N → ℝ` determined by a maximal signed chain `c` via
eq. `eq:chain_2`. -/
noncomputable def chainVector (f : SignedSubset N → ℝ)
    (c : Fin (Fintype.card N + 1) → SignedSubset N) (i : N) : ℝ := by
  classical
  exact if h : ∃ k : Fin (Fintype.card N),
      i ∈ (c k.succ).support ∧ i ∉ (c k.castSucc).support then
    let k := h.choose
    if i ∈ (c k.succ).pos then f (c k.succ) - f (c k.castSucc)
    else -(f (c k.succ) - f (c k.castSucc))
  else 0

theorem matchesChain_chainVector {f : SignedSubset N → ℝ}
    {c : Fin (Fintype.card N + 1) → SignedSubset N} (hc : IsMaximalSignedChain c) :
    MatchesChain f (chainVector f c) c := by
  classical
  intro k
  obtain ⟨e, he, hstep⟩ := step_of_isMaximalSignedChain hc k
  have he' : e ∉ (c k.castSucc).pos ∧ e ∉ (c k.castSucc).neg := by
    simpa [SignedSubset.mem_support, not_or] using he
  have he_in : e ∈ (c k.succ).support := by
    rcases hstep with hp | hn
    · rw [hp, SignedSubset.support_insertPos]; exact Finset.mem_insert_self _ _
    · rw [hn, SignedSubset.support_insertNeg]; exact Finset.mem_insert_self _ _
  have huniq : ∀ k' : Fin (Fintype.card N),
      e ∈ (c k'.succ).support → e ∉ (c k'.castSucc).support → k' = k := by
    intro k' h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : k'.succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.2 hlt
      exact he (SignedSubset.support_mono (hc.2.monotone hle) h1)
    · have hle : k.succ ≤ k'.castSucc := Fin.succ_le_castSucc_iff.2 hgt
      exact h2 (SignedSubset.support_mono (hc.2.monotone hle) he_in)
  have hex : ∃ k' : Fin (Fintype.card N),
      e ∈ (c k'.succ).support ∧ e ∉ (c k'.castSucc).support := ⟨k, he_in, he⟩
  have hch : hex.choose = k := huniq hex.choose hex.choose_spec.1 hex.choose_spec.2
  have hcv : chainVector f c e =
      if e ∈ (c k.succ).pos then f (c k.succ) - f (c k.castSucc)
      else -(f (c k.succ) - f (c k.castSucc)) := by
    unfold chainVector
    rw [dite_eq_left hex, hch]
  rcases hstep with hpos | hneg
  · left
    refine ⟨?_, ?_, ?_⟩
    · rw [hpos, SignedSubset.pos_insertPos]; exact Finset.ssubset_insert he'.1
    · rw [hpos, SignedSubset.neg_insertPos, Finset.erase_eq_of_notMem he'.2]
    · have hsdiff : (c k.succ).pos \ (c k.castSucc).pos = {e} := by
        rw [hpos, SignedSubset.pos_insertPos, Finset.insert_sdiff_of_notMem _ he'.1,
          Finset.sdiff_self]
        rfl
      have hep : e ∈ (c k.succ).pos := by
        rw [hpos, SignedSubset.pos_insertPos]; exact Finset.mem_insert_self _ _
      rw [hsdiff, Finset.sum_singleton, hcv, ite_eq_left hep]
  · right
    refine ⟨?_, ?_, ?_⟩
    · rw [hneg, SignedSubset.neg_insertNeg]; exact Finset.ssubset_insert he'.2
    · rw [hneg, SignedSubset.pos_insertNeg, Finset.erase_eq_of_notMem he'.1]
    · have hsdiff : (c k.succ).neg \ (c k.castSucc).neg = {e} := by
        rw [hneg, SignedSubset.neg_insertNeg, Finset.insert_sdiff_of_notMem _ he'.2,
          Finset.sdiff_self]
        rfl
      have hen : e ∉ (c k.succ).pos := by
        rw [hneg, SignedSubset.pos_insertNeg]; exact Finset.notMem_erase _ _
      rw [hsdiff, Finset.sum_singleton, hcv, ite_eq_right hen, neg_neg]

/-- Any vector matching a maximal signed chain is uniquely determined by the chain. -/
theorem eq_of_matchesChain {f : SignedSubset N → ℝ} (hf0 : f ∅ = 0)
    {x y : N → ℝ} {c : Fin (Fintype.card N + 1) → SignedSubset N}
    (hc : IsMaximalSignedChain c) (hx : MatchesChain f x c) (hy : MatchesChain f y c) :
    x = y := by
  have hx' := (matchesChain_iff_forall_evalSigned_eq hf0 hc).1 hx
  have hy' := (matchesChain_iff_forall_evalSigned_eq hf0 hc).1 hy
  have hagree : ∀ (k : ℕ) (hk : k < Fintype.card N + 1),
      ∀ i ∈ (c ⟨k, hk⟩).support, x i = y i := by
    intro k
    induction k with
    | zero =>
      intro hk i hi
      change i ∈ (c 0).support at hi
      simp [hc.1] at hi
    | succ m ih =>
      intro hk i hi
      let kf : Fin (Fintype.card N) := ⟨m, Nat.lt_of_succ_lt_succ hk⟩
      obtain ⟨e, he, hstep⟩ := step_of_isMaximalSignedChain hc kf
      have hsucc_eq : (⟨m + 1, hk⟩ : Fin (Fintype.card N + 1)) = kf.succ := rfl
      have hprev_eq : (⟨m, Nat.lt_of_succ_lt hk⟩ : Fin (Fintype.card N + 1)) = kf.castSucc := rfl
      rw [hsucc_eq] at hi
      by_cases hie : i = e
      · subst hie
        have hxs := hx' kf.succ
        have hxp := hx' kf.castSucc
        have hys := hy' kf.succ
        have hyp := hy' kf.castSucc
        rcases hstep with hpos | hneg
        · rw [hpos, evalSigned_insertPos_of_notMem x he] at hxs
          rw [hpos, evalSigned_insertPos_of_notMem y he] at hys
          linarith
        · rw [hneg, evalSigned_insertNeg_of_notMem x he] at hxs
          rw [hneg, evalSigned_insertNeg_of_notMem y he] at hys
          linarith
      · have hsupp_eq : (c kf.succ).support = insert e (c kf.castSucc).support := by
          rcases hstep with hpos | hneg
          · rw [hpos, SignedSubset.support_insertPos]
          · rw [hneg, SignedSubset.support_insertNeg]
        have hi_prev : i ∈ (c kf.castSucc).support :=
          (Finset.mem_insert.1 (hsupp_eq ▸ hi)).resolve_left hie
        exact ih (Nat.lt_of_succ_lt hk) i (hprev_eq.symm ▸ hi_prev)
  funext i
  have hlast : (c (Fin.last (Fintype.card N))).support = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using card_support_of_isMaximalSignedChain hc (Fin.last _))
  have hi_last : i ∈ (c ⟨Fintype.card N, Nat.lt_succ_self _⟩).support := by
    change i ∈ (c (Fin.last (Fintype.card N))).support
    rw [hlast]; exact Finset.mem_univ i
  exact hagree (Fintype.card N) (Nat.lt_succ_self _) i hi_last

omit [Fintype N] in
private lemma reducedUnion_twice_eq_step {A Cprev Ccur : SignedSubset N} {e : N}
    (he : e ∉ Cprev.support)
    (hstep : Ccur = Cprev.insertPos e ∨ Ccur = Cprev.insertNeg e)
    (hA : A.support ⊆ Ccur.support) (hchar : Ccur.charVec e = A.charVec e) :
    (A.reducedUnion Cprev).reducedUnion Cprev = Ccur := by
  have he' : e ∉ Cprev.pos ∧ e ∉ Cprev.neg := by
    simpa [SignedSubset.mem_support, not_or] using he
  have hCcur_supp : Ccur.support = insert e Cprev.support := by
    rcases hstep with rfl | rfl
    · exact SignedSubset.support_insertPos Cprev e
    · exact SignedSubset.support_insertNeg Cprev e
  have hAe_pos : e ∈ A.pos ↔ e ∈ Ccur.pos := by
    rw [← SignedSubset.charVec_eq_one_iff, ← SignedSubset.charVec_eq_one_iff, hchar]
  have hAe_neg : e ∈ A.neg ↔ e ∈ Ccur.neg := by
    rw [← SignedSubset.charVec_eq_neg_one_iff, ← SignedSubset.charVec_eq_neg_one_iff, hchar]
  ext i
  · rw [SignedSubset.mem_reducedUnion_pos, SignedSubset.mem_reducedUnion_pos,
      SignedSubset.mem_reducedUnion_neg]
    by_cases hie : i = e
    · subst hie
      have hdisj : i ∈ A.pos → i ∉ A.neg := fun h => Finset.disjoint_left.1 A.disjoint h
      have h1 : i ∉ Cprev.pos := he'.1
      have h2 : i ∉ Cprev.neg := he'.2
      by_cases hp : i ∈ A.pos <;> by_cases hn : i ∈ A.neg <;> simp_all
    · have hCp : i ∈ Ccur.pos ↔ i ∈ Cprev.pos := by
        rcases hstep with rfl | rfl <;> simp [hie]
      have hdisjP : i ∈ Cprev.pos → i ∉ Cprev.neg :=
        fun h => Finset.disjoint_left.1 Cprev.disjoint h
      have hdisjA : i ∈ A.pos → i ∉ A.neg :=
        fun h => Finset.disjoint_left.1 A.disjoint h
      have hi_imp : i ∈ A.pos → i ∈ Cprev.pos ∨ i ∈ Cprev.neg := fun hp => by
        have := (Finset.mem_insert.1
          (hCcur_supp ▸ hA (SignedSubset.mem_support.2 (Or.inl hp)))).resolve_left hie
        exact SignedSubset.mem_support.1 this
      rw [hCp]
      by_cases h1 : i ∈ A.pos <;> by_cases h2 : i ∈ A.neg <;>
        by_cases h3 : i ∈ Cprev.pos <;> by_cases h4 : i ∈ Cprev.neg <;> simp_all
  · rw [SignedSubset.mem_reducedUnion_neg, SignedSubset.mem_reducedUnion_neg,
      SignedSubset.mem_reducedUnion_pos]
    by_cases hie : i = e
    · subst hie
      have hdisj : i ∈ A.pos → i ∉ A.neg := fun h => Finset.disjoint_left.1 A.disjoint h
      have h1 : i ∉ Cprev.pos := he'.1
      have h2 : i ∉ Cprev.neg := he'.2
      by_cases hp : i ∈ A.pos <;> by_cases hn : i ∈ A.neg <;> simp_all
    · have hCn : i ∈ Ccur.neg ↔ i ∈ Cprev.neg := by
        rcases hstep with rfl | rfl <;> simp [hie]
      have hdisjP : i ∈ Cprev.pos → i ∉ Cprev.neg :=
        fun h => Finset.disjoint_left.1 Cprev.disjoint h
      have hdisjA : i ∈ A.pos → i ∉ A.neg :=
        fun h => Finset.disjoint_left.1 A.disjoint h
      have hi_imp : i ∈ A.neg → i ∈ Cprev.pos ∨ i ∈ Cprev.neg := fun hn => by
        have := (Finset.mem_insert.1
          (hCcur_supp ▸ hA (SignedSubset.mem_support.2 (Or.inr hn)))).resolve_left hie
        exact SignedSubset.mem_support.1 this
      rw [hCn]
      by_cases h1 : i ∈ A.pos <;> by_cases h2 : i ∈ A.neg <;>
        by_cases h3 : i ∈ Cprev.pos <;> by_cases h4 : i ∈ Cprev.neg <;> simp_all

/-- **Greedy feasibility lemma**: every vector `x` matching a maximal signed chain `c` of a
bisubmodular system `(3^N, f)` lies in the bisubmodular polyhedron `P_*(f)`. -/
theorem mem_bisubmodularPolyhedron_of_matchesChain {f : SignedSubset N → ℝ}
    (hf : IsBisubmodularSystem f) {x : N → ℝ}
    {c : Fin (Fintype.card N + 1) → SignedSubset N}
    (hc : IsMaximalSignedChain c) (hm : MatchesChain f x c) :
    x ∈ bisubmodularPolyhedron f := by
  have hall := (matchesChain_iff_forall_evalSigned_eq hf.map_empty hc).1 hm
  have hind : ∀ (k : ℕ) (hk : k < Fintype.card N + 1),
      ∀ A : SignedSubset N, A.support ⊆ (c ⟨k, hk⟩).support → evalSigned x A ≤ f A := by
    intro k
    induction k with
    | zero =>
      intro hk A hA
      have h0 : (c ⟨0, hk⟩).support = ∅ := by
        change (c 0).support = ∅
        simp [hc.1]
      rw [h0, Finset.subset_empty] at hA
      have hAe : A = ∅ := by
        ext i
        · simp only [SignedSubset.pos_empty, Finset.notMem_empty, iff_false]
          intro hp; exact Finset.notMem_empty i (hA ▸ SignedSubset.mem_support.2 (Or.inl hp))
        · simp only [SignedSubset.neg_empty, Finset.notMem_empty, iff_false]
          intro hn; exact Finset.notMem_empty i (hA ▸ SignedSubset.mem_support.2 (Or.inr hn))
      rw [hAe, evalSigned_empty, hf.map_empty]
    | succ m ih =>
      intro hk A hA
      let kf : Fin (Fintype.card N) := ⟨m, Nat.lt_of_succ_lt_succ hk⟩
      have hprev_eq : (⟨m, Nat.lt_of_succ_lt hk⟩ : Fin (Fintype.card N + 1)) = kf.castSucc := rfl
      have hsucc_eq : (⟨m + 1, hk⟩ : Fin (Fintype.card N + 1)) = kf.succ := rfl
      have hIH : ∀ B : SignedSubset N, B.support ⊆ (c kf.castSucc).support → evalSigned x B ≤ f B :=
        fun B hB => ih (Nat.lt_of_succ_lt hk) B (hprev_eq.symm ▸ hB)
      rw [hsucc_eq] at hA
      obtain ⟨e, he, hstep⟩ := step_of_isMaximalSignedChain hc kf
      have hCcur_supp : (c kf.succ).support = insert e (c kf.castSucc).support := by
        rcases hstep with hp | hn
        · rw [hp, SignedSubset.support_insertPos]
        · rw [hn, SignedSubset.support_insertNeg]
      by_cases heA : e ∉ A.support
      · refine hIH A fun i hi => ?_
        exact (Finset.mem_insert.1 (hCcur_supp ▸ hA hi)).resolve_left
          (fun h : i = e => heA (h ▸ hi))
      · push Not at heA
        have hsame : (c kf.succ).charVec e = A.charVec e → evalSigned x A ≤ f A := by
          intro hchar_e
          let U := A.reducedUnion (c kf.castSucc)
          let B := A.reducedInter (c kf.castSucc)
          let D := U.reducedInter (c kf.castSucc)
          have hUC : U.reducedUnion (c kf.castSucc) = c kf.succ :=
            reducedUnion_twice_eq_step he hstep hA hchar_e
          have hB_le := hIH B (SignedSubset.support_mono (SignedSubset.reducedInter_le_right _ _))
          have hD_le := hIH D (SignedSubset.support_mono (SignedSubset.reducedInter_le_right _ _))
          have hbis1 := hf.isBisubmodular.le A (c kf.castSucc)
          have hbis2 : f (c kf.succ) + f D ≤ f U + f (c kf.castSucc) := by
            rw [← hUC]; exact hf.isBisubmodular.le U (c kf.castSucc)
          have hmod1 := evalSigned_reducedUnion_add_reducedInter x A (c kf.castSucc)
          have hmod2 : evalSigned x (c kf.succ) + evalSigned x D =
              evalSigned x U + evalSigned x (c kf.castSucc) := by
            rw [← hUC]; exact evalSigned_reducedUnion_add_reducedInter x U (c kf.castSucc)
          have hCp_eq := hall kf.castSucc
          have hCc_eq := hall kf.succ
          linarith
        have hopp : (c kf.succ).charVec e = -A.charVec e → evalSigned x A ≤ f A := by
          intro hchar_e
          let U' := A.reducedUnion (c kf.succ)
          let B' := A.reducedInter (c kf.succ)
          have hB'_not : e ∉ B'.support := by
            intro hi
            rcases SignedSubset.mem_support.1 hi with hp | hn
            · have hp' := SignedSubset.mem_reducedInter_pos.1 hp
              have h1 := SignedSubset.charVec_of_mem_pos hp'.1
              have h2 := SignedSubset.charVec_of_mem_pos hp'.2
              omega
            · have hn' := SignedSubset.mem_reducedInter_neg.1 hn
              have h1 := SignedSubset.charVec_of_mem_neg hn'.1
              have h2 := SignedSubset.charVec_of_mem_neg hn'.2
              omega
          have hU'_supp : U'.support ⊆ (c kf.castSucc).support := by
            intro i hi
            by_cases hie : i = e
            · subst hie
              exfalso
              have h1 := SignedSubset.charVec_reducedUnion_add_reducedInter A (c kf.succ) i
              have h2 := SignedSubset.charVec_of_notMem_support hB'_not
              have hU0 : U'.charVec i = 0 := by
                change U'.charVec i + B'.charVec i = A.charVec i + (c kf.succ).charVec i at h1
                linarith
              have hU0' := SignedSubset.charVec_eq_zero_iff.1 hU0
              exact absurd (SignedSubset.mem_support.1 hi) (by simp [hU0'])
            · have hi_in : i ∈ (c kf.succ).support := by
                rcases SignedSubset.mem_support.1 hi with hp | hn
                · rcases (SignedSubset.mem_reducedUnion_pos.1 hp).1 with h1 | h2
                  · exact hA (SignedSubset.mem_support.2 (Or.inl h1))
                  · exact SignedSubset.mem_support.2 (Or.inl h2)
                · rcases (SignedSubset.mem_reducedUnion_neg.1 hn).1 with h1 | h2
                  · exact hA (SignedSubset.mem_support.2 (Or.inr h1))
                  · exact SignedSubset.mem_support.2 (Or.inr h2)
              exact (Finset.mem_insert.1 (hCcur_supp ▸ hi_in)).resolve_left hie
          have hB'_supp : B'.support ⊆ (c kf.castSucc).support := by
            intro i hi
            have hie : i ≠ e := fun h => hB'_not (h ▸ hi)
            have hi_in := SignedSubset.support_mono (SignedSubset.reducedInter_le_right A _) hi
            exact (Finset.mem_insert.1 (hCcur_supp ▸ hi_in)).resolve_left hie
          have hU'_le := hIH U' hU'_supp
          have hB'_le := hIH B' hB'_supp
          have hbis := hf.isBisubmodular.le A (c kf.succ)
          have hmod := evalSigned_reducedUnion_add_reducedInter x A (c kf.succ)
          have hCc_eq := hall kf.succ
          linarith
        have hCcur_e : (c kf.succ).charVec e = 1 ∨ (c kf.succ).charVec e = -1 := by
          rcases hstep with hp | hn
          · left; apply SignedSubset.charVec_of_mem_pos
            rw [hp, SignedSubset.pos_insertPos]; exact Finset.mem_insert_self _ _
          · right; apply SignedSubset.charVec_of_mem_neg
            rw [hn, SignedSubset.neg_insertNeg]; exact Finset.mem_insert_self _ _
        have hA_e : A.charVec e = 1 ∨ A.charVec e = -1 := by
          rcases SignedSubset.mem_support.1 heA with hp | hn
          · exact Or.inl (SignedSubset.charVec_of_mem_pos hp)
          · exact Or.inr (SignedSubset.charVec_of_mem_neg hn)
        rcases hCcur_e with hCe | hCe <;> rcases hA_e with hAe | hAe
        · exact hsame (by omega)
        · exact hopp (by omega)
        · exact hopp (by omega)
        · exact hsame (by omega)
  rw [mem_bisubmodularPolyhedron_iff]
  intro A
  have hlast : (c (Fin.last (Fintype.card N))).support = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using card_support_of_isMaximalSignedChain hc (Fin.last _))
  exact hind (Fintype.card N) (Nat.lt_succ_self _) A (by
    change A.support ⊆ (c (Fin.last _)).support
    rw [hlast]; exact Finset.subset_univ _)

/-- **Theorem `th:ext` (Extreme point theorem [cu, bc, ck], Section 2.1)**:
A vector `x : N → ℝ` is an extreme point of `P_*(f)` if and only if there exists a maximal signed
chain `(U₀, W₀) ⊏ (U₁, W₁) ⊏ ⋯ ⊏ (Uₙ, Wₙ)` with `(U₀, W₀) = (∅, ∅)` satisfying eq. `eq:chain_2`. -/
theorem mem_extremePoints_bisubmodularPolyhedron_iff {f : SignedSubset N → ℝ}
    (hf : IsBisubmodularSystem f) {x : N → ℝ} :
    x ∈ extremePoints ℝ (bisubmodularPolyhedron f) ↔
      ∃ c : Fin (Fintype.card N + 1) → SignedSubset N,
        IsMaximalSignedChain c ∧ MatchesChain f x c := by
  classical
  constructor
  · intro hx
    obtain ⟨O, hO, hOm⟩ := exists_orthant_mem_tightFamily_of_extreme hf hx
    let L : Set (Finset N) := {Z | ∃ A ∈ tightFamily f x, A ≤ O ∧ A.support = Z}
    have hL_empty : (∅ : Finset N) ∈ L :=
      ⟨∅, empty_mem_tightFamily hf.map_empty x, SignedSubset.empty_le O, SignedSubset.support_empty⟩
    have hL_univ : (Finset.univ : Finset N) ∈ L := ⟨O, hOm, le_rfl, hO.support_eq⟩
    have hL_union_inter : ∀ Z₁ ∈ L, ∀ Z₂ ∈ L, Z₁ ∪ Z₂ ∈ L ∧ Z₁ ∩ Z₂ ∈ L := by
      rintro Z₁ ⟨A₁, hA₁, hA₁O, rfl⟩ Z₂ ⟨A₂, hA₂, hA₂O, rfl⟩
      have hcl := tightFamily_closed_reducedUnion_reducedInter hf.isBisubmodular hx.1 hA₁ hA₂
      have hU_le : A₁.reducedUnion A₂ ≤ O := by
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · rcases (SignedSubset.mem_reducedUnion_pos.1 hi).1 with h1 | h2
          · exact hA₁O.1 h1
          · exact hA₂O.1 h2
        · rcases (SignedSubset.mem_reducedUnion_neg.1 hi).1 with h1 | h2
          · exact hA₁O.2 h1
          · exact hA₂O.2 h2
      have hU_supp : (A₁.reducedUnion A₂).support = A₁.support ∪ A₂.support := by
        ext i
        simp only [SignedSubset.mem_support, Finset.mem_union,
          SignedSubset.mem_reducedUnion_pos, SignedSubset.mem_reducedUnion_neg]
        have h1 : i ∈ A₁.pos → i ∉ A₂.neg := fun hp hn =>
          Finset.disjoint_left.1 O.disjoint (hA₁O.1 hp) (hA₂O.2 hn)
        have h2 : i ∈ A₂.pos → i ∉ A₁.neg := fun hp hn =>
          Finset.disjoint_left.1 O.disjoint (hA₂O.1 hp) (hA₁O.2 hn)
        have h3 : i ∈ A₁.pos → i ∉ A₁.neg := fun hp => Finset.disjoint_left.1 A₁.disjoint hp
        have h4 : i ∈ A₂.pos → i ∉ A₂.neg := fun hp => Finset.disjoint_left.1 A₂.disjoint hp
        tauto
      have hI_supp : (A₁.reducedInter A₂).support = A₁.support ∩ A₂.support := by
        ext i
        simp only [SignedSubset.mem_support, Finset.mem_inter,
          SignedSubset.mem_reducedInter_pos, SignedSubset.mem_reducedInter_neg]
        have h1 : i ∈ A₁.pos → i ∉ A₂.neg := fun hp hn =>
          Finset.disjoint_left.1 O.disjoint (hA₁O.1 hp) (hA₂O.2 hn)
        have h2 : i ∈ A₂.pos → i ∉ A₁.neg := fun hp hn =>
          Finset.disjoint_left.1 O.disjoint (hA₂O.1 hp) (hA₁O.2 hn)
        tauto
      exact ⟨⟨_, hcl.1, hU_le, hU_supp⟩,
        ⟨_, hcl.2, (SignedSubset.reducedInter_le_left A₁ A₂).trans hA₁O, hI_supp⟩⟩
    have hL_sep : ∀ i j : N, i ≠ j → ∃ Z ∈ L, (i ∈ Z ∧ j ∉ Z) ∨ (j ∈ Z ∧ i ∉ Z) := by
      intro i j hij
      obtain ⟨A, hA, hAO, hsep⟩ := orthantSubfamily_separates hf hx hO hOm hij
      exact ⟨A.support, ⟨A, hA, hAO, rfl⟩, hsep⟩
    have hstep_L : ∀ Z ∈ L, Z ≠ Finset.univ →
        ∃ Z' ∈ L, Z ⊂ Z' ∧ Z'.card = Z.card + 1 := by
      intro Z hZ hne
      let S : Finset (Finset N) := Finset.univ.filter (fun W => W ∈ L ∧ Z ⊂ W)
      have hSne : S.Nonempty := ⟨Finset.univ, Finset.mem_filter.2
        ⟨Finset.mem_univ _, hL_univ, Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, hne⟩⟩⟩
      obtain ⟨Z', hZ'S, hZ'min⟩ := S.exists_min_image Finset.card hSne
      have ⟨hZ'L, hZZ'⟩ := (Finset.mem_filter.1 hZ'S).2
      refine ⟨Z', hZ'L, hZZ', ?_⟩
      have hgt : Z.card < Z'.card := Finset.card_lt_card hZZ'
      by_contra hne_card
      have hge2 : 2 ≤ (Z' \ Z).card := by
        rw [Finset.card_sdiff_of_subset hZZ'.subset]; omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (by omega : 1 < (Z' \ Z).card)
      obtain ⟨W, hWL, hsep⟩ := hL_sep i j hij
      let M := Z ∪ (Z' ∩ W)
      have hML : M ∈ L := (hL_union_inter Z hZ (Z' ∩ W) (hL_union_inter Z' hZ'L W hWL).2).1
      have hZM : Z ⊆ M := Finset.subset_union_left
      have hMZ' : M ⊆ Z' := Finset.union_subset hZZ'.subset Finset.inter_subset_left
      rcases hsep with ⟨hiW, hjW⟩ | ⟨hjW, hiW⟩
      · have hiM : i ∈ M :=
          Finset.mem_union_right _ (Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hi).1, hiW⟩)
        have hjM : j ∉ M := by
          simp only [M, Finset.mem_union, Finset.mem_inter, not_or, not_and]
          exact ⟨(Finset.mem_sdiff.1 hj).2, fun _ => hjW⟩
        have hZ_lt_M : Z ⊂ M := Finset.ssubset_iff_subset_ne.2
          ⟨hZM, fun h => (Finset.mem_sdiff.1 hi).2 (h ▸ hiM)⟩
        have hM_lt_Z' : M ⊂ Z' := Finset.ssubset_iff_subset_ne.2
          ⟨hMZ', fun h => hjM (h ▸ (Finset.mem_sdiff.1 hj).1)⟩
        have hmin := hZ'min M (Finset.mem_filter.2 ⟨Finset.mem_univ _, hML, hZ_lt_M⟩)
        have hlt_c := Finset.card_lt_card hM_lt_Z'
        omega
      · have hjM : j ∈ M :=
          Finset.mem_union_right _ (Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hj).1, hjW⟩)
        have hiM : i ∉ M := by
          simp only [M, Finset.mem_union, Finset.mem_inter, not_or, not_and]
          exact ⟨(Finset.mem_sdiff.1 hi).2, fun _ => hiW⟩
        have hZ_lt_M : Z ⊂ M := Finset.ssubset_iff_subset_ne.2
          ⟨hZM, fun h => (Finset.mem_sdiff.1 hj).2 (h ▸ hjM)⟩
        have hM_lt_Z' : M ⊂ Z' := Finset.ssubset_iff_subset_ne.2
          ⟨hMZ', fun h => hiM (h ▸ (Finset.mem_sdiff.1 hi).1)⟩
        have hmin := hZ'min M (Finset.mem_filter.2 ⟨Finset.mem_univ _, hML, hZ_lt_M⟩)
        have hlt_c := Finset.card_lt_card hM_lt_Z'
        omega
    have hex_chain : ∀ k ≤ Fintype.card N,
        ∃ g : Fin (k + 1) → Finset N, g 0 = ∅ ∧ StrictMono g ∧
          (∀ r, g r ∈ L) ∧ ∀ r, (g r).card = r.val := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨fun _ => ∅, rfl, fun a b hab => by omega, fun _ => hL_empty, fun r => ?_⟩
        have hr : r.val = 0 := by omega
        rw [hr]; simp
      | succ m ih =>
        intro hm
        obtain ⟨g, hg0, hgmono, hgL, hgcard⟩ := ih (Nat.le_of_succ_le hm)
        have hlast_ne : g (Fin.last m) ≠ Finset.univ := by
          intro h
          have hc := hgcard (Fin.last m)
          rw [h, Finset.card_univ] at hc
          simp only [Fin.val_last] at hc
          omega
        obtain ⟨Z', hZ'L, hZ'ss, hZ'card⟩ := hstep_L (g (Fin.last m)) (hgL _) hlast_ne
        let g' : Fin (m + 2) → Finset N := Fin.snoc (α := fun _ => Finset N) g Z'
        refine ⟨g', ?_, ?_, ?_, ?_⟩
        · change Fin.snoc (α := fun _ => Finset N) g Z' (Fin.castSucc 0) = ∅
          rw [Fin.snoc_castSucc]; exact hg0
        · intro a b hab
          refine Fin.lastCases (motive := fun b => a < b → g' a < g' b) ?_ (fun b' => ?_) b hab
          · refine Fin.lastCases
              (motive := fun a => a < Fin.last (m + 1) → g' a < g' (Fin.last (m + 1)))
              (fun h => absurd h (lt_irrefl _)) (fun a' _ => ?_) a
            simp only [g', Fin.snoc_castSucc, Fin.snoc_last]
            exact (hgmono.monotone (Fin.le_last a')).trans_lt hZ'ss
          · refine Fin.lastCases (motive := fun a => a < b'.castSucc → g' a < g' b'.castSucc)
              (fun h => by exfalso; exact not_lt_of_ge (Fin.le_last b'.castSucc) h)
              (fun a' h => ?_) a
            simp only [g', Fin.snoc_castSucc]
            exact hgmono (Fin.castSucc_lt_castSucc_iff.1 h)
        · intro r
          refine Fin.lastCases ?_ (fun r' => ?_) r
          · simp [g', hZ'L]
          · simp [g', hgL r']
        · intro r
          refine Fin.lastCases ?_ (fun r' => ?_) r
          · simp [g', hZ'card, hgcard (Fin.last m)]
          · simp [g', hgcard r']
    obtain ⟨g, hg0, hgmono, hgL, _⟩ := hex_chain (Fintype.card N) le_rfl
    let lift : Finset N → SignedSubset N := fun Z =>
      ⟨O.pos ∩ Z, O.neg ∩ Z, O.disjoint.mono Finset.inter_subset_left Finset.inter_subset_left⟩
    have hlift_supp : ∀ Z : Finset N, (lift Z).support = Z := by
      intro Z; ext i
      simp only [lift, SignedSubset.mem_support, Finset.mem_inter]
      have hi := isOrthant_iff.1 hO i
      tauto
    have hlift_eq : ∀ {A : SignedSubset N}, A ≤ O → lift A.support = A := by
      intro A hAO
      ext i
      · simp only [lift, Finset.mem_inter, SignedSubset.mem_support]
        constructor
        · rintro ⟨hOp, hp | hn⟩
          · exact hp
          · exact absurd hOp (Finset.disjoint_right.1 O.disjoint (hAO.2 hn))
        · exact fun hp => ⟨hAO.1 hp, Or.inl hp⟩
      · simp only [lift, Finset.mem_inter, SignedSubset.mem_support]
        constructor
        · rintro ⟨hOn, hp | hn⟩
          · exact absurd hOn (Finset.disjoint_left.1 O.disjoint (hAO.1 hp))
          · exact hn
        · exact fun hn => ⟨hAO.2 hn, Or.inr hn⟩
    have hlift_mem : ∀ r, lift (g r) ∈ tightFamily f x := by
      intro r
      obtain ⟨A, hA, hAO, hAs⟩ := hgL r
      rw [← hAs, hlift_eq hAO]
      exact hA
    have hc_max : IsMaximalSignedChain (fun r => lift (g r)) := by
      refine ⟨?_, ?_⟩
      · ext i <;> simp [lift, hg0]
      · intro a b hab
        have hss := hgmono hab
        refine SignedSubset.lt_iff_le_and_support_ssubset.2
          ⟨⟨Finset.inter_subset_inter_left hss.subset,
            Finset.inter_subset_inter_left hss.subset⟩, ?_⟩
        rw [hlift_supp, hlift_supp]
        exact hss
    refine ⟨fun r => lift (g r), hc_max, ?_⟩
    exact (matchesChain_iff_forall_evalSigned_eq hf.map_empty hc_max).2 fun r =>
      mem_tightFamily_iff.1 (hlift_mem r)
  · rintro ⟨c, hc, hm⟩
    have hxmem : x ∈ bisubmodularPolyhedron f :=
      mem_bisubmodularPolyhedron_of_matchesChain hf hc hm
    rw [mem_extremePoints_bisubmodularPolyhedron_iff_ker]
    refine ⟨hxmem, fun w hw => ?_⟩
    have hall := (matchesChain_iff_forall_evalSigned_eq hf.map_empty hc).1 hm
    have hw_zero : ∀ k : Fin (Fintype.card N + 1), evalSigned w (c k) = 0 :=
      fun k => hw (c k) (mem_tightFamily_iff.2 (hall k))
    have hmatch_w : MatchesChain (fun _ => (0 : ℝ)) w c :=
      (matchesChain_iff_forall_evalSigned_eq rfl hc).2 hw_zero
    have hmatch_0 : MatchesChain (fun _ => (0 : ℝ)) (0 : N → ℝ) c :=
      (matchesChain_iff_forall_evalSigned_eq rfl hc).2 fun k => evalSigned_zero (c k)
    exact eq_of_matchesChain rfl hc hmatch_w hmatch_0

end ExtremePointTheorem

/-- Every bisubmodular polyhedron `P_*(f)` of a bisubmodular system is nonempty. -/
theorem nonempty_bisubmodularPolyhedron {N : Type*} [Finite N] [DecidableEq N]
    {f : SignedSubset N → ℝ} (hf : IsBisubmodularSystem f) :
    (bisubmodularPolyhedron f).Nonempty := by
  classical
  have := Fintype.ofFinite N
  let e := Fintype.equivFin N
  let c : Fin (Fintype.card N + 1) → SignedSubset N := fun k =>
    ⟨Finset.univ.filter (fun i => (e i).val < k.val), ∅, Finset.disjoint_empty_right _⟩
  have hc : IsMaximalSignedChain c := by
    refine ⟨?_, ?_⟩
    · ext i <;> simp [c]
    · intro a b hab
      refine SignedSubset.lt_iff_le_and_support_ssubset.2 ⟨⟨?_, Finset.Subset.refl _⟩, ?_⟩
      · intro i hi
        simp only [c, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      · refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun heq => ?_⟩
        · intro i hi
          simp only [c, SignedSubset.mem_support, Finset.mem_filter, Finset.mem_univ,
            Finset.notMem_empty, or_false, true_and] at hi ⊢
          omega
        · have ha_lt : a.val < Fintype.card N := by omega
          let i₀ := e.symm ⟨a.val, ha_lt⟩
          have hi_in : i₀ ∈ (c b).support := by
            simp only [c, SignedSubset.mem_support, Finset.mem_filter, Finset.mem_univ,
              Finset.notMem_empty, or_false, true_and, i₀, Equiv.apply_symm_apply]
            exact hab
          have hi_not : i₀ ∉ (c a).support := by
            simp [c, SignedSubset.mem_support, i₀]
          exact hi_not (heq ▸ hi_in)
  exact ⟨chainVector f c,
    mem_bisubmodularPolyhedron_of_matchesChain hf hc (matchesChain_chainVector hc)⟩

end Papers.arxiv_2405_01039
