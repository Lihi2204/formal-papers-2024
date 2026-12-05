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

public import Papers.arxiv_2412_06552.SkewMeasure
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Single-Instance Extractor for the Skew Measure

Formalization of `Alg:Extractor_Uni` and its simulation and rank-subadditivity properties from
Section 5 of `arXiv:2412.06552`: copy projections/embeddings, the critical-node dichotomy,
randomized tree combinators (`coinMixRandTree`, `nodeRandTree`), `extractorUni`, the exact
simulation identity (`claim:uniform_simulation`), and the query-span inequality feeding
`lemma:depth_Ti`.

## Main definitions

* `projCopy`, `embCopy`, `insertStarCopy`, `updateCopyFixing`: `k`-copy coordinate maps and
  partial-fixing updates.
* `coinMixRandTree`, `nodeRandTree`: randomized parity-tree combinators.
* `extractorUniAux`, `extractorUni`: the uniform single-instance extractor `Ext(T, i)`
  (`Alg:Extractor_Uni`).

## Main results

* `extractorUniAux_simulation`, `uniform_simulation`: `Ext(T, i)` simulates `T` on `(y, x^{-i})`
  with `x^{-i} ~ 𝒰_{ρ^{-i}}` (`claim:uniform_simulation`).
* `extractorUniAux_skew_queries_le`: expected rank of masked queries of `Ext(T, i)` is bounded by
  the fiber average of copy-`i` pure rank.
-/

public section

namespace Papers.arxiv_2412_06552

open scoped BigOperators ENNReal NNReal
open Cslib.Probability

section SkewExtractorBasic

variable {ι β : Type*}

/-- Projection onto copy `i` of `(Fin k × ι) → ZMod 2`. -/
@[expose] def projCopy {k : ℕ} (i : Fin k) :
    (Fin k × ι → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun x j := x (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem projCopy_apply {k : ℕ} (i : Fin k) (x : Fin k × ι → ZMod 2) (j : ι) :
    projCopy i x j = x (i, j) := rfl

/-- Embedding of copy `i` into `(Fin k × ι) → ZMod 2` (zeros on all copies `j ≠ i`). -/
@[expose] def embCopy {k : ℕ} (i : Fin k) :
    (ι → ZMod 2) →ₗ[ZMod 2] (Fin k × ι → ZMod 2) where
  toFun v p := if p.1 = i then v p.2 else 0
  map_add' u v := by ext ⟨j, a⟩; by_cases h : j = i <;> simp [h]
  map_smul' c v := by ext ⟨j, a⟩; by_cases h : j = i <;> simp [h]

theorem embCopy_apply {k : ℕ} (i : Fin k) (v : ι → ZMod 2) (p : Fin k × ι) :
    embCopy i v p = if p.1 = i then v p.2 else 0 := rfl

theorem embCopy_mem_pureCoordSubspace {k : ℕ} (i : Fin k) (w : ι → ZMod 2) :
    embCopy i w ∈ pureCoordSubspace k ι i := fun p hp => by
  simp [embCopy, hp]

/-- Replace copy `i` of a partial fixing `ρ` on `Fin k × ι` with `★` everywhere, producing `ρ̃`. -/
@[expose] def insertStarCopy {k : ℕ} (i : Fin k) (ρ : PartialFixing (Fin k × ι)) :
    PartialFixing (Fin k × ι) :=
  fun p => if p.1 = i then FixingVal.star else ρ p

theorem insertStarCopy_apply {k : ℕ} (i : Fin k) (ρ : PartialFixing (Fin k × ι)) (p : Fin k × ι) :
    insertStarCopy i ρ p = if p.1 = i then FixingVal.star else ρ p := rfl

/-- Combine a copy-`i` fixing `ρᵢ` with a `k`-copy fixing `ρ` (overwriting copy `i`). -/
@[expose] def updateCopyFixing {k : ℕ} (i : Fin k) (ρ : PartialFixing (Fin k × ι))
    (ρᵢ : PartialFixing ι) : PartialFixing (Fin k × ι) :=
  fun p => if p.1 = i then ρᵢ p.2 else ρ p

theorem updateCopyFixing_apply {k : ℕ} (i : Fin k) (ρ : PartialFixing (Fin k × ι))
    (ρᵢ : PartialFixing ι) (p : Fin k × ι) :
    updateCopyFixing i ρ ρᵢ p = if p.1 = i then ρᵢ p.2 else ρ p := rfl

end SkewExtractorBasic

section SkewExtractor

variable {ι β : Type*} [Fintype ι]

theorem dotProduct_embCopy {k : ℕ} (i : Fin k) (w : ι → ZMod 2) (x : Fin k × ι → ZMod 2) :
    dotProduct (embCopy i w) x = dotProduct w (projCopy i x) := by
  simp only [dotProduct, Fintype.sum_prod_type, embCopy, projCopy, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hne; simp [hne]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Helper: given an affine subspace `S` and query `a` splitting `S` into two nonempty halves
`S₀ = S ⊓ H(a, 0)` and `S₁ = S ⊓ H(a, 1)`, either `a` is critical for copy `i` (some copy-`i`
parity `w` separates `S₀` from `S₁`) or every fiber over `y ∈ projCopy i '' S` hits both halves. -/
private theorem critical_dichotomy {k : ℕ} (i : Fin k)
    (S : AffineSubspace (ZMod 2) (Fin k × ι → ZMod 2)) (a : Fin k × ι → ZMod 2)
    (h0 : ∃ x, x ∈ S ⊓ ParityTree.parityHyperplane a 0)
    (h1 : ∃ x, x ∈ S ⊓ ParityTree.parityHyperplane a 1) :
    (∃ (w : ι → ZMod 2) (b₀ : ZMod 2),
      embCopy i w ∈ orthSub (S ⊓ ParityTree.parityHyperplane a 0).direction ∧
      (∀ x ∈ S ⊓ ParityTree.parityHyperplane a 0, dotProduct w (projCopy i x) = b₀) ∧
      (∀ x ∈ S ⊓ ParityTree.parityHyperplane a 1, dotProduct w (projCopy i x) = b₀ + 1)) ∨
    (∀ y : ι → ZMod 2,
      (∃ x ∈ S, projCopy i x = y) →
        (∃ x ∈ S ⊓ ParityTree.parityHyperplane a 0, projCopy i x = y) ∧
        (∃ x ∈ S ⊓ ParityTree.parityHyperplane a 1, projCopy i x = y)) := by
  classical
  set S₀ := S ⊓ ParityTree.parityHyperplane a 0
  set S₁ := S ⊓ ParityTree.parityHyperplane a 1
  obtain ⟨x₀, hx₀⟩ := h0
  obtain ⟨x₁, hx₁⟩ := h1
  set V := S.direction
  set V₀ := S₀.direction
  have hV₀_le : V₀ ≤ V := AffineSubspace.direction_le inf_le_left
  have hV₀_eq : ∀ v : Fin k × ι → ZMod 2, v ∈ V₀ ↔ v ∈ V ∧ dotProduct a v = 0 := fun v => by
    dsimp only [V₀, V, S₀]
    rw [AffineSubspace.direction_inf_of_mem hx₀.1 hx₀.2, direction_parityHyperplane hx₀.2,
      Submodule.mem_inf, mem_orthSub]
    refine and_congr Iff.rfl
      ⟨fun hv => by rw [dotProduct_comm]; exact hv a (Submodule.subset_span rfl), ?_⟩
    intro hav w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [dotProduct_smul, dotProduct_comm, hav, smul_zero]
  have hdx : x₁ - x₀ ∈ V := AffineSubspace.vsub_mem_direction hx₁.1 hx₀.1
  have hdx_a : dotProduct a (x₁ - x₀) = 1 := by
    rw [dotProduct_sub, (ParityTree.mem_parityHyperplane a 1 x₁).mp hx₁.2,
      (ParityTree.mem_parityHyperplane a 0 x₀).mp hx₀.2, sub_zero]
  by_cases hmem : projCopy i (x₁ - x₀) ∈ Submodule.map (projCopy i) V₀
  · right
    obtain ⟨v₀, hv₀, hv₀_eq⟩ := Submodule.mem_map.mp hmem
    let d : Fin k × ι → ZMod 2 := (x₁ - x₀) - v₀
    have hdV : d ∈ V := V.sub_mem hdx (hV₀_le hv₀)
    have hd_proj : projCopy i d = 0 := by simp only [d, map_sub, hv₀_eq, sub_self]
    have hd_a : dotProduct a d = 1 := by
      simp only [d, dotProduct_sub, hdx_a, (hV₀_eq v₀).mp hv₀ |>.2, sub_zero]
    intro y ⟨x, hxS, hxy⟩
    have hxdS : d + x ∈ S := AffineSubspace.vadd_mem_of_mem_direction hdV hxS
    have hxd_proj : projCopy i (d + x) = y := by rw [map_add, hd_proj, zero_add, hxy]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_eq_zero_or_one (dotProduct a x) with hax0 | hax1
    · refine ⟨⟨x, ⟨hxS, (ParityTree.mem_parityHyperplane a 0 x).mpr hax0⟩, hxy⟩,
        ⟨d + x, ⟨hxdS, (ParityTree.mem_parityHyperplane a 1 (d + x)).mpr ?_⟩, hxd_proj⟩⟩
      rw [dotProduct_add, hd_a, hax0, add_zero]
    · refine ⟨⟨d + x, ⟨hxdS, (ParityTree.mem_parityHyperplane a 0 (d + x)).mpr ?_⟩, hxd_proj⟩,
        ⟨x, ⟨hxS, (ParityTree.mem_parityHyperplane a 1 x).mpr hax1⟩, hxy⟩⟩
      rw [dotProduct_add, hd_a, hax1, h11]
  · left
    set P₀ : Submodule (ZMod 2) (ι → ZMod 2) := Submodule.map (projCopy i) V₀
    have hex_w : ∃ w ∈ orthSub P₀, dotProduct w (projCopy i (x₁ - x₀)) ≠ 0 := by
      by_contra! hall
      apply hmem
      rw [← orthSub_orthSub P₀]
      intro w hw
      rw [dotProduct_comm]
      exact hall w hw
    obtain ⟨w, hw, hwne⟩ := hex_w
    have hw1 : dotProduct w (projCopy i (x₁ - x₀)) = 1 :=
      (zmod2_eq_zero_or_one _).resolve_left hwne
    refine ⟨w, dotProduct w (projCopy i x₀), ?_, ?_, ?_⟩
    · intro v hv
      rw [dotProduct_embCopy]
      exact hw (projCopy i v) (Submodule.mem_map_of_mem hv)
    · intro x hx
      have hv : x - x₀ ∈ V₀ := AffineSubspace.vsub_mem_direction hx hx₀
      have h0' : dotProduct w (projCopy i (x - x₀)) = 0 :=
        hw (projCopy i (x - x₀)) (Submodule.mem_map_of_mem hv)
      rw [map_sub, dotProduct_sub, sub_eq_zero] at h0'
      exact h0'
    · intro x hx
      have hv : x - x₁ ∈ V₀ := by
        rw [hV₀_eq]
        refine ⟨AffineSubspace.vsub_mem_direction hx.1 hx₁.1, ?_⟩
        rw [dotProduct_sub, (ParityTree.mem_parityHyperplane a 1 x).mp hx.2,
          (ParityTree.mem_parityHyperplane a 1 x₁).mp hx₁.2, sub_self]
      have h0' : dotProduct w (projCopy i (x - x₁)) = 0 :=
        hw (projCopy i (x - x₁)) (Submodule.mem_map_of_mem hv)
      rw [map_sub, dotProduct_sub, sub_eq_zero] at h0'
      rw [h0']
      have hx1_eq : projCopy i x₁ = projCopy i x₀ + projCopy i (x₁ - x₀) := by
        rw [← map_add]; congr 1; abel
      rw [hx1_eq, dotProduct_add, hw1]

/-- Helper: if `S₀ = S ⊓ H(a, 0)` and `S₁ = S ⊓ H(a, 1)` both have nonempty fiber over `y`,
then the two fibers have equal cardinality (each half of the fiber of `S` over `y`). -/
private theorem card_fiber_split_half [DecidableEq ι] {k : ℕ} (i : Fin k)
    (S : AffineSubspace (ZMod 2) (Fin k × ι → ZMod 2)) [DecidablePred (· ∈ S)]
    (a : Fin k × ι → ZMod 2) (y : ι → ZMod 2)
    (h0 : ∃ x ∈ S ⊓ ParityTree.parityHyperplane a 0, projCopy i x = y)
    (h1 : ∃ x ∈ S ⊓ ParityTree.parityHyperplane a 1, projCopy i x = y) :
    2 * (Finset.univ.filter fun x : Fin k × ι → ZMod 2 =>
          x ∈ S ∧ dotProduct a x = 0 ∧ projCopy i x = y).card =
        (Finset.univ.filter fun x : Fin k × ι → ZMod 2 =>
          x ∈ S ∧ projCopy i x = y).card ∧
      2 * (Finset.univ.filter fun x : Fin k × ι → ZMod 2 =>
          x ∈ S ∧ dotProduct a x = 1 ∧ projCopy i x = y).card =
        (Finset.univ.filter fun x : Fin k × ι → ZMod 2 =>
          x ∈ S ∧ projCopy i x = y).card := by
  classical
  obtain ⟨x₀, ⟨hx₀S, hx₀a⟩, hx₀y⟩ := h0
  obtain ⟨x₁, ⟨hx₁S, hx₁a⟩, hx₁y⟩ := h1
  let d : Fin k × ι → ZMod 2 := x₁ - x₀
  have hdV : d ∈ S.direction := AffineSubspace.vsub_mem_direction hx₁S hx₀S
  have hd_proj : projCopy i d = 0 := by simp [d, hx₁y, hx₀y]
  have hd_a : dotProduct a d = 1 := by
    simp only [d, dotProduct_sub, (ParityTree.mem_parityHyperplane a 1 x₁).mp hx₁a,
      (ParityTree.mem_parityHyperplane a 0 x₀).mp hx₀a, sub_zero]
  set F := Finset.univ.filter fun x : Fin k × ι → ZMod 2 => x ∈ S ∧ projCopy i x = y
  set F₀ := Finset.univ.filter fun x : Fin k × ι → ZMod 2 =>
    x ∈ S ∧ dotProduct a x = 0 ∧ projCopy i x = y
  set F₁ := Finset.univ.filter fun x : Fin k × ι → ZMod 2 =>
    x ∈ S ∧ dotProduct a x = 1 ∧ projCopy i x = y
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have heq : F₀.card = F₁.card := by
    refine Finset.card_bij (fun x _ => d + x) ?_ ?_ ?_
    · intro x hx
      simp only [F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨AffineSubspace.vadd_mem_of_mem_direction hdV hx.1, ?_, ?_⟩
      · rw [dotProduct_add, hd_a, hx.2.1, add_zero]
      · rw [map_add, hd_proj, zero_add, hx.2.2]
    · intro a₁ _ a₂ _ hab
      exact add_left_cancel hab
    · intro x hx
      simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨d + x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        AffineSubspace.vadd_mem_of_mem_direction hdV hx.1, ?_, ?_⟩, ?_⟩
      · rw [dotProduct_add, hd_a, hx.2.1, h11]
      · rw [map_add, hd_proj, zero_add, hx.2.2]
      · rw [← add_assoc, zmod2_add_self, zero_add]
  have hdisj : Disjoint F₀ F₁ := by
    rw [Finset.disjoint_left]
    intro x h0' h1'
    have e0 := (Finset.mem_filter.mp h0').2.2.1
    have e1 := (Finset.mem_filter.mp h1').2.2.1
    rw [e0] at e1
    exact (by decide : (0 : ZMod 2) ≠ 1) e1
  have hunion : F₀ ∪ F₁ = F := by
    ext x
    simp only [F₀, F₁, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hS, _, hy⟩ | ⟨hS, _, hy⟩) <;> exact ⟨hS, hy⟩
    · rintro ⟨hS, hy⟩
      rcases zmod2_eq_zero_or_one (dotProduct a x) with h | h
      · exact Or.inl ⟨hS, h, hy⟩
      · exact Or.inr ⟨hS, h, hy⟩
  have hsum : F₀.card + F₁.card = F.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

end SkewExtractor

section RandTreeCombinators

variable {ι β : Type*}

/-! ### Randomized Parity Tree Combinators -/

/-- Fair coin combination of two randomized parity trees (`(1/2) cT₀ + (1/2) cT₁`). -/
noncomputable def coinMixRandTree (cT₀ cT₁ : RandParityTree ι β) : RandParityTree ι β :=
  (RandParityTree.ofPMF (bernoulliZMod2 (1 / 2) (by norm_num))
    (fun b : ZMod 2 => (ParityTree.leaf b : ParityTree ι (ZMod 2)))).bind fun T =>
      match T with
      | .leaf b => if b = 0 then cT₀ else cT₁
      | .node _ _ _ => cT₁

theorem coinMixRandTree_expect (cT₀ cT₁ : RandParityTree ι β) (G : ParityTree ι β → ℝ) :
    ∑ T ∈ (coinMixRandTree cT₀ cT₁).supportFinset,
        ((coinMixRandTree cT₀ cT₁).toPMF T).toReal * G T =
      (1 / 2 : ℝ) * (∑ T ∈ cT₀.supportFinset, (cT₀.toPMF T).toReal * G T) +
        (1 / 2 : ℝ) * (∑ T ∈ cT₁.supportFinset, (cT₁.toPMF T).toReal * G T) := by
  classical
  let base : RandParityTree ι (ZMod 2) :=
    RandParityTree.ofPMF (bernoulliZMod2 (1 / 2) (by norm_num))
      (fun b : ZMod 2 => (ParityTree.leaf b : ParityTree ι (ZMod 2)))
  have hsupp_base : base.supportFinset = {ParityTree.leaf 0, ParityTree.leaf 1} := by
    ext T
    rw [RandParityTree.mem_supportFinset]
    dsimp only [base]
    rw [RandParityTree.toPMF_ofPMF, PMF.mem_support_map_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨b, _, rfl⟩
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · refine ⟨0, (PMF.mem_support_iff _ _).mpr ?_, rfl⟩
        rw [bernoulliZMod2_zero]; norm_num
      · refine ⟨1, (PMF.mem_support_iff _ _).mpr ?_, rfl⟩
        rw [bernoulliZMod2_one]; norm_num
  have hmass : ∀ b : ZMod 2, (base.toPMF (ParityTree.leaf b)).toReal = 1 / 2 := fun b => by
    dsimp only [base]
    rw [RandParityTree.toPMF_ofPMF, PMF.map_apply, tsum_eq_single b]
    · simp only [↓reduceIte]
      rcases zmod2_eq_zero_or_one b with rfl | rfl
      · rw [bernoulliZMod2_zero_toReal]; norm_num
      · rw [bernoulliZMod2_one_toReal]; norm_num
    · intro b' hb'
      have hne : (ParityTree.leaf b : ParityTree ι (ZMod 2)) ≠ ParityTree.leaf b' :=
        fun h => hb' (ParityTree.leaf.inj h).symm
      simp [hne]
  have hpt : ∀ T : ParityTree ι β,
      ((coinMixRandTree cT₀ cT₁).toPMF T).toReal =
        (1 / 2 : ℝ) * (cT₀.toPMF T).toReal + (1 / 2 : ℝ) * (cT₁.toPMF T).toReal := by
    intro T
    rw [coinMixRandTree, RandParityTree.toPMF_bind, PMF.bind_apply,
      tsum_eq_sum (s := base.supportFinset)]
    · rw [ENNReal.toReal_sum (fun _ _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      rw [hsupp_base, Finset.sum_pair (by
        intro h; exact (by decide : (0 : ZMod 2) ≠ 1) (ParityTree.leaf.inj h))]
      simp only [ENNReal.toReal_mul, ↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide]
      rw [show (RandParityTree.ofPMF (bernoulliZMod2 (1 / 2) (by norm_num))
          (fun b : ZMod 2 => (ParityTree.leaf b : ParityTree ι (ZMod 2)))).toPMF
          (ParityTree.leaf 0) = base.toPMF (ParityTree.leaf 0) from rfl,
        show (RandParityTree.ofPMF (bernoulliZMod2 (1 / 2) (by norm_num))
          (fun b : ZMod 2 => (ParityTree.leaf b : ParityTree ι (ZMod 2)))).toPMF
          (ParityTree.leaf 1) = base.toPMF (ParityTree.leaf 1) from rfl,
        hmass 0, hmass 1]
    · intro T' hT'
      have h0 : base.toPMF T' = 0 := by
        rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff, not_not] at hT'
        exact hT'
      change base.toPMF T' * _ = 0
      simp [h0]
  simp_rw [hpt, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hsub0 : cT₀.supportFinset ⊆ (coinMixRandTree cT₀ cT₁).supportFinset := fun T hT => by
    rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff] at hT ⊢
    intro h0
    have hr := hpt T
    rw [h0, ENNReal.toReal_zero] at hr
    have hpos : 0 < (cT₀.toPMF T).toReal := ENNReal.toReal_pos hT (PMF.apply_ne_top _ _)
    have hnn : 0 ≤ (cT₁.toPMF T).toReal := ENNReal.toReal_nonneg
    linarith
  have hsub1 : cT₁.supportFinset ⊆ (coinMixRandTree cT₀ cT₁).supportFinset := fun T hT => by
    rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff] at hT ⊢
    intro h0
    have hr := hpt T
    rw [h0, ENNReal.toReal_zero] at hr
    have hpos : 0 < (cT₁.toPMF T).toReal := ENNReal.toReal_pos hT (PMF.apply_ne_top _ _)
    have hnn : 0 ≤ (cT₀.toPMF T).toReal := ENNReal.toReal_nonneg
    linarith
  have heq0 :
      (∑ T ∈ (coinMixRandTree cT₀ cT₁).supportFinset, (cT₀.toPMF T).toReal * G T) =
        ∑ T ∈ cT₀.supportFinset, (cT₀.toPMF T).toReal * G T := by
    symm
    refine Finset.sum_subset hsub0 fun T _ hT => ?_
    rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff, not_not] at hT
    simp [hT]
  have heq1 :
      (∑ T ∈ (coinMixRandTree cT₀ cT₁).supportFinset, (cT₁.toPMF T).toReal * G T) =
        ∑ T ∈ cT₁.supportFinset, (cT₁.toPMF T).toReal * G T := by
    symm
    refine Finset.sum_subset hsub1 fun T _ hT => ?_
    rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff, not_not] at hT
    simp [hT]
  rw [heq0, heq1]

/-- Combine two independent randomized parity trees into a single node querying `w`. -/
noncomputable def nodeRandTree (w : ι → ZMod 2) (cT₀ cT₁ : RandParityTree ι β) :
    RandParityTree ι β :=
  cT₀.bind fun T₀ => cT₁.mapTree fun T₁ => ParityTree.node w T₀ T₁

theorem nodeRandTree_eq (w : ι → ZMod 2) (cT₀ cT₁ : RandParityTree ι β) :
    nodeRandTree w cT₀ cT₁ =
      cT₀.bind fun T₀ => cT₁.mapTree fun T₁ => ParityTree.node w T₀ T₁ := by
  rw [nodeRandTree]

theorem nodeRandTree_expect (w : ι → ZMod 2) (cT₀ cT₁ : RandParityTree ι β)
    (G : ParityTree ι β → ℝ) :
    ∑ T ∈ (nodeRandTree w cT₀ cT₁).supportFinset,
        ((nodeRandTree w cT₀ cT₁).toPMF T).toReal * G T =
      ∑ T₀ ∈ cT₀.supportFinset, (cT₀.toPMF T₀).toReal *
        ∑ T₁ ∈ cT₁.supportFinset, (cT₁.toPMF T₁).toReal * G (ParityTree.node w T₀ T₁) := by
  classical
  have hpt : ∀ T : ParityTree ι β,
      ((nodeRandTree w cT₀ cT₁).toPMF T).toReal =
        ∑ T₀ ∈ cT₀.supportFinset, (cT₀.toPMF T₀).toReal *
          ∑ T₁ ∈ cT₁.supportFinset,
            if ParityTree.node w T₀ T₁ = T then (cT₁.toPMF T₁).toReal else 0 := by
    intro T
    rw [nodeRandTree, RandParityTree.toPMF_bind, PMF.bind_apply,
      tsum_eq_sum (s := cT₀.supportFinset)]
    · rw [ENNReal.toReal_sum (fun _ _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun T₀ _ => ?_
      rw [ENNReal.toReal_mul]
      congr 1
      rw [RandParityTree.toPMF_mapTree, PMF.map_apply, tsum_eq_sum (s := cT₁.supportFinset)]
      · rw [ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top])]
        refine Finset.sum_congr rfl fun T₁ _ => ?_
        by_cases h : ParityTree.node w T₀ T₁ = T
        · simp [h]
        · simp [h, Ne.symm h]
      · intro T₁ hT₁
        rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff, not_not] at hT₁
        simp [hT₁]
    · intro T₀ hT₀
      rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff, not_not] at hT₀
      simp [hT₀]
  simp_rw [hpt, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T₀ hT₀ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T₁ hT₁ => ?_
  rw [Finset.sum_eq_single (ParityTree.node w T₀ T₁)]
  · simp
  · intro T _ hne; simp [Ne.symm hne]
  · intro hnot
    exfalso
    apply hnot
    rw [RandParityTree.mem_supportFinset, nodeRandTree, RandParityTree.toPMF_bind,
      PMF.mem_support_bind_iff]
    refine ⟨T₀, (cT₀.mem_supportFinset T₀).mp hT₀, ?_⟩
    rw [RandParityTree.toPMF_mapTree, PMF.mem_support_map_iff]
    exact ⟨T₁, (cT₁.mem_supportFinset T₁).mp hT₁, rfl⟩

end RandTreeCombinators

section SkewExtractorMain

variable {ι β : Type*} [Fintype ι]

/-! ### `extractorUni` (`Alg:Extractor_Uni`) -/

/-- Recursive core of the uniform single-instance extractor `Ext(T, i)` (`Alg:Extractor_Uni`),
tracking the consistent affine subspace `S` of inputs in `Fin k × ι → ZMod 2`. -/
noncomputable def extractorUniAux {k : ℕ} (i : Fin k) :
    AffineSubspace (ZMod 2) (Fin k × ι → ZMod 2) →
    ParityTree (Fin k × ι) (Fin k → β) → RandParityTree ι β
  | _, .leaf out => RandParityTree.pure (.leaf (out i))
  | S, .node a t₀ t₁ =>
    let _ := Classical.propDecidable
    let S₀ := S ⊓ ParityTree.parityHyperplane a 0
    let S₁ := S ⊓ ParityTree.parityHyperplane a 1
    if ¬∃ x, x ∈ S₀ then
      extractorUniAux i S t₁
    else if ¬∃ x, x ∈ S₁ then
      extractorUniAux i S t₀
    else
      if hcrit : ∃ (w : ι → ZMod 2) (b₀ : ZMod 2),
          embCopy i w ∈ orthSub S₀.direction ∧
          (∀ x ∈ S₀, dotProduct w (projCopy i x) = b₀) ∧
          (∀ x ∈ S₁, dotProduct w (projCopy i x) = b₀ + 1) then
        let w := hcrit.choose
        let b₀ := hcrit.choose_spec.choose
        let cT₀ := extractorUniAux i S₀ t₀
        let cT₁ := extractorUniAux i S₁ t₁
        if b₀ = 0 then nodeRandTree w cT₀ cT₁ else nodeRandTree w cT₁ cT₀
      else
        coinMixRandTree (extractorUniAux i S₀ t₀) (extractorUniAux i S₁ t₁)

/-- Uniform single-instance extractor `Ext(T, i)` (`Alg:Extractor_Uni`) on a tree `T` over the
subcube `C_ρ`. -/
noncomputable def extractorUni {k : ℕ} (i : Fin k) (ρ : PartialFixing (Fin k × ι))
    (T : ParityTree (Fin k × ι) (Fin k → β)) : RandParityTree ι β :=
  extractorUniAux i (fixSubcubeAffine ρ) T

theorem extractorUni_eq {k : ℕ} (i : Fin k) (ρ : PartialFixing (Fin k × ι))
    (T : ParityTree (Fin k × ι) (Fin k → β)) :
    extractorUni i ρ T = extractorUniAux i (fixSubcubeAffine ρ) T := by
  rw [extractorUni]

/-! ### Exact Simulation Identity (`claim:uniform_simulation`) and Query-Span Inclusion -/

/-- Helper: fiber probability on `m ≠ i` coordinates equals `|F|⁻¹` on `fixSubcubeAffine ρ̃` and
`0` outside. -/
theorem prod_erase_uniformSubcubeDist_eq [DecidableEq ι] {k : ℕ} (i : Fin k)
    (ρ : PartialFixing (Fin k × ι)) [DecidablePred (· ∈ fixSubcubeAffine (insertStarCopy i ρ))]
    (y : ι → ZMod 2) (x : Fin k × ι → ZMod 2) (hxy : projCopy i x = y) :
    (∏ m ∈ Finset.univ.erase i,
        (uniformSubcubeDist (fun j => ρ (m, j)) (fun j => x (m, j))).toReal) =
      if x ∈ fixSubcubeAffine (insertStarCopy i ρ) then
        ((Finset.univ.filter fun x' : Fin k × ι → ZMod 2 =>
          x' ∈ fixSubcubeAffine (insertStarCopy i ρ) ∧ projCopy i x' = y).card : ℝ)⁻¹
      else 0 := by
  classical
  set ρtilde := insertStarCopy i ρ
  set S := fixSubcubeAffine ρtilde
  set F := Finset.univ.filter fun x' : Fin k × ι → ZMod 2 => x' ∈ S ∧ projCopy i x' = y
  have hzero_out : ∀ x' : Fin k × ι → ZMod 2, x' ∉ S →
      (∏ m ∈ Finset.univ.erase i,
        (uniformSubcubeDist (fun j => ρ (m, j)) (fun j => x' (m, j))).toReal) = 0 := by
    intro x' hx'S
    have hx'C : x' ∉ fixSubcube ρtilde := fun hc =>
      hx'S ((mem_fixSubcubeAffine ρtilde x').mpr hc)
    rw [mem_fixSubcube] at hx'C
    push Not at hx'C
    obtain ⟨⟨m, j⟩, hm0, hxmj⟩ := hx'C
    have hmi : m ≠ i := fun h => by subst h; simp [ρtilde, insertStarCopy] at hm0
    have hρmj : ρ (m, j) = .zero := by simpa [ρtilde, insertStarCopy, hmi] using hm0
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩) ?_
    have hnotm : (fun a => x' (m, a)) ∉ fixSubcube (fun a => ρ (m, a)) := fun hm =>
      hxmj (hm j hρmj)
    rw [uniformSubcubeDist_eq_zero_of_not_mem hnotm, ENNReal.toReal_zero]
  set c : ℝ := (2 : ℝ)⁻¹ ^ (∑ m ∈ Finset.univ.erase i,
    (Finset.univ.filter fun j : ι => ρ (m, j) = .star).card)
  have hval_in : ∀ x' : Fin k × ι → ZMod 2, x' ∈ S →
      (∏ m ∈ Finset.univ.erase i,
        (uniformSubcubeDist (fun j => ρ (m, j)) (fun j => x' (m, j))).toReal) = c := by
    intro x' hx'S
    have hx'C : x' ∈ fixSubcube ρtilde := (mem_fixSubcubeAffine ρtilde x').mp hx'S
    rw [Finset.prod_congr rfl fun m hm => ?_]
    · rw [Finset.prod_pow_eq_pow_sum]
    · have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
      have hxm : (fun j => x' (m, j)) ∈ fixSubcube (fun j => ρ (m, j)) := fun j hj => by
        apply hx'C (m, j); simp [ρtilde, insertStarCopy, hmi, hj]
      rw [uniformSubcubeDist_of_mem hxm, ENNReal.toReal_inv, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat, inv_pow]
  by_cases hxS : x ∈ S
  · have hxS' : x ∈ fixSubcubeAffine (insertStarCopy i ρ) := hxS
    simp only [hxS', ↓reduceIte]
    have hfull :
        (∑ x' : Fin k × ι → ZMod 2,
            if projCopy i x' = y then
              ∏ m ∈ Finset.univ.erase i,
                (uniformSubcubeDist (fun j => ρ (m, j)) (fun j => x' (m, j))).toReal
            else 0) = 1 := by
      have hbij :
          (∑ x' : Fin k × ι → ZMod 2,
              if projCopy i x' = y then
                ∏ m ∈ Finset.univ.erase i,
                  (uniformSubcubeDist (fun j => ρ (m, j)) (fun j => x' (m, j))).toReal
              else 0) =
            ∑ xs : Fin k → (ι → ZMod 2),
              ∏ m : Fin k,
                if m = i then (if xs m = y then (1 : ℝ) else 0)
                else (uniformSubcubeDist (fun j => ρ (m, j)) (xs m)).toReal := by
        refine Fintype.sum_equiv (Equiv.curry (Fin k) ι (ZMod 2)) _ _ fun x' => ?_
        by_cases h : projCopy i x' = y
        · simp only [h, ↓reduceIte]
          have hmul := Finset.mul_prod_erase Finset.univ
            (fun m : Fin k => if m = i then
                (if Equiv.curry (Fin k) ι (ZMod 2) x' m = y then (1 : ℝ) else 0)
              else (uniformSubcubeDist (fun j => ρ (m, j))
                (Equiv.curry (Fin k) ι (ZMod 2) x' m)).toReal)
            (Finset.mem_univ i)
          rw [← hmul]
          have hi_eq : Equiv.curry (Fin k) ι (ZMod 2) x' i = y := h
          simp only [↓reduceIte, hi_eq, one_mul]
          refine Finset.prod_congr rfl fun m hm => ?_
          have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
          simp only [hmi, ↓reduceIte]
          rfl
        · simp only [h, ↓reduceIte]
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          have hne : Function.curry x' i ≠ y := h
          simp [hne]
      rw [hbij, ← Fintype.prod_sum
        (fun (m : Fin k) (v : ι → ZMod 2) =>
          if m = i then (if v = y then (1 : ℝ) else 0)
          else (uniformSubcubeDist (fun j => ρ (m, j)) v).toReal)]
      refine Finset.prod_eq_one fun m _ => ?_
      by_cases hmi : m = i
      · subst hmi; simp
      · simp only [hmi, ↓reduceIte, PMF.sum_toReal]
    have hsum1 : (F.card : ℝ) * c = 1 := by
      calc
        (F.card : ℝ) * c = ∑ _x' ∈ F, c := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ x' ∈ F, ∏ m ∈ Finset.univ.erase i,
              (uniformSubcubeDist (fun j => ρ (m, j)) (fun j => x' (m, j))).toReal :=
            Finset.sum_congr rfl fun x' hx' => (hval_in x' (Finset.mem_filter.mp hx').2.1).symm
        _ = ∑ x' : Fin k × ι → ZMod 2,
              if projCopy i x' = y then
                ∏ m ∈ Finset.univ.erase i,
                  (uniformSubcubeDist (fun j => ρ (m, j)) (fun j => x' (m, j))).toReal
              else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun x' _ => ?_
            by_cases h' : projCopy i x' = y
            · by_cases hx'S : x' ∈ S
              · simp [h', hx'S]
              · simp [h', hx'S, hzero_out x' hx'S]
            · simp [h']
        _ = 1 := hfull
    have hFpos : (0 : ℝ) < (F.card : ℝ) := by
      have hpos : 0 < F.card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS, hxy⟩⟩
      exact_mod_cast hpos
    rw [hval_in x hxS]
    suffices h : c = (F.card : ℝ)⁻¹ by
      rw [h]; congr 3; ext x'; simp [F, S, ρtilde]
    field_simp [hFpos.ne']
    linarith
  · have hxS' : x ∉ fixSubcubeAffine (insertStarCopy i ρ) := hxS
    simp only [hxS', ↓reduceIte]
    exact hzero_out x hxS

/-- **Generalized `claim:uniform_simulation`**: For any tree `T`, affine subspace `S`, copy `i`,
input `y : ι → ZMod 2` in `projCopy i '' S`, and test function `Φ : β → ℝ`, the expectation of
`Φ(T_ext.eval y)` under `T_ext ~ extractorUniAux i S T` equals the uniform average of
`Φ((T.eval x) i)` over the fiber `{x ∈ S | projCopy i x = y}`. -/
theorem extractorUniAux_simulation [DecidableEq ι] {k : ℕ} (i : Fin k)
    (T : ParityTree (Fin k × ι) (Fin k → β)) (y : ι → ZMod 2) (Φ : β → ℝ) :
    ∀ (S : AffineSubspace (ZMod 2) (Fin k × ι → ZMod 2)) [DecidablePred (· ∈ S)],
      (∃ x ∈ S, projCopy i x = y) →
      ∑ T' ∈ (extractorUniAux i S T).supportFinset,
          ((extractorUniAux i S T).toPMF T').toReal * Φ (T'.eval y) =
        ((Finset.univ.filter fun x : Fin k × ι → ZMod 2 =>
            x ∈ S ∧ projCopy i x = y).card : ℝ)⁻¹ *
          ∑ x ∈ Finset.univ.filter (fun x : Fin k × ι → ZMod 2 => x ∈ S ∧ projCopy i x = y),
            Φ (T.eval x i) := by
  classical
  induction T with
  | leaf out =>
    intro S _ ⟨x₀, hx₀S, hx₀y⟩
    simp only [extractorUniAux]
    have hsupp : (RandParityTree.pure (ParityTree.leaf (out i) : ParityTree ι β)).supportFinset =
        {ParityTree.leaf (out i)} := by
      ext T'; simp [RandParityTree.toPMF_pure]
    rw [hsupp, Finset.sum_singleton]
    simp only [RandParityTree.toPMF_pure, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
      ParityTree.eval_leaf, Finset.sum_const, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) <
        ((Finset.univ.filter fun x : Fin k × ι → ZMod 2 =>
          x ∈ S ∧ projCopy i x = y).card : ℝ) := by
      have hpos : 0 < (Finset.univ.filter fun x : Fin k × ι → ZMod 2 =>
          x ∈ S ∧ projCopy i x = y).card :=
        Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀S, hx₀y⟩⟩
      exact_mod_cast hpos
    field_simp [hcard_pos.ne']
  | node a t₀ t₁ ih₀ ih₁ =>
    intro S _ hy
    set S₀ := S ⊓ ParityTree.parityHyperplane a 0
    set S₁ := S ⊓ ParityTree.parityHyperplane a 1
    set F := Finset.univ.filter fun x : Fin k × ι → ZMod 2 => x ∈ S ∧ projCopy i x = y
    set F₀ := Finset.univ.filter fun x : Fin k × ι → ZMod 2 => x ∈ S₀ ∧ projCopy i x = y
    set F₁ := Finset.univ.filter fun x : Fin k × ι → ZMod 2 => x ∈ S₁ ∧ projCopy i x = y
    simp only [extractorUniAux]
    by_cases h0 : ¬∃ x, x ∈ S ⊓ ParityTree.parityHyperplane a 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
      rw [ih₁ S hy]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxS : x ∈ S := (Finset.mem_filter.mp hx).2.1
      have hax : dotProduct a x ≠ 0 := fun hz =>
        h0 ⟨x, hxS, (ParityTree.mem_parityHyperplane a 0 x).mpr hz⟩
      simp [ParityTree.eval_node, hax]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
      by_cases h1 : ¬∃ x, x ∈ S ⊓ ParityTree.parityHyperplane a 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
        rw [ih₀ S hy]
        congr 1
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxS : x ∈ S := (Finset.mem_filter.mp hx).2.1
        have hax : dotProduct a x = 0 := by
          rcases zmod2_eq_zero_or_one (dotProduct a x) with hz | h1'
          · exact hz
          · exact (h1 ⟨x, hxS, (ParityTree.mem_parityHyperplane a 1 x).mpr h1'⟩).elim
        simp [ParityTree.eval_node, hax]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
        by_cases hcrit : ∃ (w : ι → ZMod 2) (b₀ : ZMod 2),
            embCopy i w ∈ orthSub (S ⊓ ParityTree.parityHyperplane a 0).direction ∧
            (∀ x ∈ S ⊓ ParityTree.parityHyperplane a 0, dotProduct w (projCopy i x) = b₀) ∧
            (∀ x ∈ S ⊓ ParityTree.parityHyperplane a 1, dotProduct w (projCopy i x) = b₀ + 1)
        · set w := hcrit.choose
          set b₀ := hcrit.choose_spec.choose
          have hspec := hcrit.choose_spec.choose_spec
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          simp only [hcrit, ↓reduceDIte]
          -- Unified helper for the two critical branches
          have hbranch0 : dotProduct w y = b₀ →
              (∑ T' ∈ (extractorUniAux i S₀ t₀).supportFinset,
                  ((extractorUniAux i S₀ t₀).toPMF T').toReal * Φ (T'.eval y)) =
                (F.card : ℝ)⁻¹ * ∑ x ∈ F, Φ ((ParityTree.node a t₀ t₁).eval x i) := by
            intro hwy
            have hF_eq : F = F₀ := by
              ext x
              simp only [F, F₀, S₀, Finset.mem_filter, Finset.mem_univ, true_and,
                AffineSubspace.mem_inf_iff, ParityTree.mem_parityHyperplane]
              refine ⟨fun ⟨hxS, hxy⟩ => ⟨⟨hxS, ?_⟩, hxy⟩, fun ⟨⟨hxS, _⟩, hxy⟩ => ⟨hxS, hxy⟩⟩
              rcases zmod2_eq_zero_or_one (dotProduct a x) with hz | h1'
              · exact hz
              · exfalso
                have hc := hspec.2.2 x ⟨hxS, (ParityTree.mem_parityHyperplane a 1 x).mpr h1'⟩
                rw [hxy] at hc
                have hc' : b₀ = b₀ + 1 := hwy.symm.trans hc
                have h01 : b₀ + 0 = b₀ + 1 := (add_zero b₀).trans hc'
                exact (by decide : (0 : ZMod 2) ≠ 1) (add_left_cancel h01)
            have hy0 : ∃ x ∈ S₀, projCopy i x = y := by
              obtain ⟨x, hxS, hxy⟩ := hy
              have hxF₀ : x ∈ F₀ := hF_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS, hxy⟩
              exact ⟨x, (Finset.mem_filter.mp hxF₀).2.1, hxy⟩
            rw [ih₀ S₀ hy0, show F = F₀ from hF_eq]
            congr 1
            refine Finset.sum_congr rfl fun x hx => ?_
            have hx0 : dotProduct a x = 0 :=
              (ParityTree.mem_parityHyperplane a 0 x).mp (Finset.mem_filter.mp hx).2.1.2
            simp [ParityTree.eval_node, hx0]
          have hbranch1 : dotProduct w y = b₀ + 1 →
              (∑ T' ∈ (extractorUniAux i S₁ t₁).supportFinset,
                  ((extractorUniAux i S₁ t₁).toPMF T').toReal * Φ (T'.eval y)) =
                (F.card : ℝ)⁻¹ * ∑ x ∈ F, Φ ((ParityTree.node a t₀ t₁).eval x i) := by
            intro hwy
            have hF_eq : F = F₁ := by
              ext x
              simp only [F, F₁, S₁, Finset.mem_filter, Finset.mem_univ, true_and,
                AffineSubspace.mem_inf_iff, ParityTree.mem_parityHyperplane]
              refine ⟨fun ⟨hxS, hxy⟩ => ⟨⟨hxS, ?_⟩, hxy⟩, fun ⟨⟨hxS, _⟩, hxy⟩ => ⟨hxS, hxy⟩⟩
              rcases zmod2_eq_zero_or_one (dotProduct a x) with hz | h1'
              · exfalso
                have hc := hspec.2.1 x ⟨hxS, (ParityTree.mem_parityHyperplane a 0 x).mpr hz⟩
                rw [hxy] at hc
                have hc' : b₀ + 1 = b₀ := hwy.symm.trans hc
                have h10 : b₀ + 1 = b₀ + 0 := hc'.trans (add_zero b₀).symm
                exact (by decide : (1 : ZMod 2) ≠ 0) (add_left_cancel h10)
              · exact h1'
            have hy1 : ∃ x ∈ S₁, projCopy i x = y := by
              obtain ⟨x, hxS, hxy⟩ := hy
              have hxF₁ : x ∈ F₁ := hF_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS, hxy⟩
              exact ⟨x, (Finset.mem_filter.mp hxF₁).2.1, hxy⟩
            rw [ih₁ S₁ hy1, show F = F₁ from hF_eq]
            congr 1
            refine Finset.sum_congr rfl fun x hx => ?_
            have hx1 : dotProduct a x = 1 :=
              (ParityTree.mem_parityHyperplane a 1 x).mp (Finset.mem_filter.mp hx).2.1.2
            have hx0 : dotProduct a x ≠ 0 := by rw [hx1]; decide
            simp [ParityTree.eval_node, hx0]
          have hw_eq : hcrit.choose = w := rfl
          by_cases hb0 : b₀ = 0
          · have hb0' : hcrit.choose_spec.choose = 0 := hb0
            simp only [hb0', hw_eq, ↓reduceIte]
            rw [nodeRandTree_expect]
            by_cases hwy : dotProduct w y = 0
            · have hev : ∀ T₀ T₁ : ParityTree ι β,
                  Φ ((ParityTree.node w T₀ T₁).eval y) = Φ (T₀.eval y) := fun T₀ T₁ => by
                simp [ParityTree.eval_node, hwy]
              simp_rw [hev, ← Finset.sum_mul, RandParityTree.sum_supportFinset_toReal, one_mul]
              exact hbranch0 (hwy.trans hb0.symm)
            · have hwy1 : dotProduct w y = 1 := (zmod2_eq_zero_or_one _).resolve_left hwy
              have hev : ∀ T₀ T₁ : ParityTree ι β,
                  Φ ((ParityTree.node w T₀ T₁).eval y) = Φ (T₁.eval y) := fun T₀ T₁ => by
                simp [ParityTree.eval_node, hwy]
              simp_rw [hev, ← Finset.sum_mul, RandParityTree.sum_supportFinset_toReal, one_mul]
              exact hbranch1 (by rw [hwy1, hb0, zero_add])
          · have hb1 : b₀ = 1 := (zmod2_eq_zero_or_one _).resolve_left hb0
            have hb0' : hcrit.choose_spec.choose ≠ 0 := hb0
            simp only [hb0', hw_eq, ↓reduceIte]
            rw [nodeRandTree_expect]
            by_cases hwy : dotProduct w y = 0
            · have hev : ∀ T₁ T₀ : ParityTree ι β,
                  Φ ((ParityTree.node w T₁ T₀).eval y) = Φ (T₁.eval y) := fun T₁ T₀ => by
                simp [ParityTree.eval_node, hwy]
              simp_rw [hev, ← Finset.sum_mul, RandParityTree.sum_supportFinset_toReal, one_mul]
              exact hbranch1 (by rw [hwy, hb1, h11])
            · have hwy1 : dotProduct w y = 1 := (zmod2_eq_zero_or_one _).resolve_left hwy
              have hev : ∀ T₁ T₀ : ParityTree ι β,
                  Φ ((ParityTree.node w T₁ T₀).eval y) = Φ (T₀.eval y) := fun T₁ T₀ => by
                simp [ParityTree.eval_node, hwy]
              simp_rw [hev, ← Finset.sum_mul, RandParityTree.sum_supportFinset_toReal, one_mul]
              exact hbranch0 (hwy1.trans hb1.symm)
        · rw [dite_eq_right_of_eq_false (eq_false hcrit)]
          rw [coinMixRandTree_expect]
          have hdich :=
            (critical_dichotomy i S a (not_not.mp h0) (not_not.mp h1)).resolve_left hcrit
          obtain ⟨hy0, hy1⟩ := hdich y hy
          rw [ih₀ S₀ hy0, ih₁ S₁ hy1]
          obtain ⟨hc0, hc1⟩ := card_fiber_split_half i S a y hy0 hy1
          have hF₀_card : F₀.card = (Finset.univ.filter fun x : Fin k × ι → ZMod 2 =>
              x ∈ S ∧ dotProduct a x = 0 ∧ projCopy i x = y).card := by
            congr 1; ext x
            simp only [F₀, S₀, Finset.mem_filter, Finset.mem_univ, true_and,
              AffineSubspace.mem_inf_iff, ParityTree.mem_parityHyperplane, and_assoc]
          have hF₁_card : F₁.card = (Finset.univ.filter fun x : Fin k × ι → ZMod 2 =>
              x ∈ S ∧ dotProduct a x = 1 ∧ projCopy i x = y).card := by
            congr 1; ext x
            simp only [F₁, S₁, Finset.mem_filter, Finset.mem_univ, true_and,
              AffineSubspace.mem_inf_iff, ParityTree.mem_parityHyperplane, and_assoc]
          rw [← hF₀_card] at hc0
          rw [← hF₁_card] at hc1
          have hcard_F : (0 : ℝ) < (F.card : ℝ) := by
            obtain ⟨x, hxS, hxy⟩ := hy
            have hpos : 0 < F.card :=
              Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS, hxy⟩⟩
            exact_mod_cast hpos
          have hcard_F₀ : (F₀.card : ℝ) = (F.card : ℝ) / 2 := by
            have : (2 : ℝ) * (F₀.card : ℝ) = (F.card : ℝ) := by exact_mod_cast hc0
            linarith
          have hcard_F₁ : (F₁.card : ℝ) = (F.card : ℝ) / 2 := by
            have : (2 : ℝ) * (F₁.card : ℝ) = (F.card : ℝ) := by exact_mod_cast hc1
            linarith
          have hdisj : Disjoint F₀ F₁ := by
            rw [Finset.disjoint_left]
            intro x h0' h1'
            have e0 := (ParityTree.mem_parityHyperplane a 0 x).mp (Finset.mem_filter.mp h0').2.1.2
            have e1 := (ParityTree.mem_parityHyperplane a 1 x).mp (Finset.mem_filter.mp h1').2.1.2
            rw [e0] at e1; exact (by decide : (0 : ZMod 2) ≠ 1) e1
          have hunion : F₀ ∪ F₁ = F := by
            ext x
            simp only [F₀, F₁, F, S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, AffineSubspace.mem_inf_iff, ParityTree.mem_parityHyperplane]
            constructor
            · rintro (⟨⟨hS, _⟩, hy'⟩ | ⟨⟨hS, _⟩, hy'⟩) <;> exact ⟨hS, hy'⟩
            · rintro ⟨hS, hy'⟩
              rcases zmod2_eq_zero_or_one (dotProduct a x) with h | h
              · exact Or.inl ⟨⟨hS, h⟩, hy'⟩
              · exact Or.inr ⟨⟨hS, h⟩, hy'⟩
          have hsum_split :
              (∑ x ∈ F, Φ ((ParityTree.node a t₀ t₁).eval x i)) =
                (∑ x ∈ F₀, Φ (t₀.eval x i)) + (∑ x ∈ F₁, Φ (t₁.eval x i)) := by
            rw [← hunion, Finset.sum_union hdisj]
            congr 1
            · refine Finset.sum_congr rfl fun x hx => ?_
              have hax := (ParityTree.mem_parityHyperplane a 0 x).mp (Finset.mem_filter.mp hx).2.1.2
              simp [ParityTree.eval_node, hax]
            · refine Finset.sum_congr rfl fun x hx => ?_
              have hax1 :=
                (ParityTree.mem_parityHyperplane a 1 x).mp (Finset.mem_filter.mp hx).2.1.2
              have hax0 : dotProduct a x ≠ 0 := by rw [hax1]; decide
              simp [ParityTree.eval_node, hax0]
          rw [hsum_split, hcard_F₀, hcard_F₁]
          dsimp only [F₀, F₁, S₀, S₁]
          field_simp [hcard_F.ne']

/-- **Claim (`claim:uniform_simulation`)**: For any fixing `ρ̃ = insertStarCopy i ρ`, any input
`y : ι → ZMod 2`, and any test function `Φ : β → ℝ`, running `Ext(T, i)` on `y` has the exact
same output distribution as running `T` on `(y, x^{-i})` with `x^{-i} ~ 𝒰_{ρ^{-i}}`. -/
theorem uniform_simulation [DecidableEq ι] {k : ℕ} (i : Fin k) (ρ : PartialFixing (Fin k × ι))
    (T : ParityTree (Fin k × ι) (Fin k → β)) (y : ι → ZMod 2) (Φ : β → ℝ) :
    ∑ T' ∈ (extractorUni i (insertStarCopy i ρ) T).supportFinset,
        ((extractorUni i (insertStarCopy i ρ) T).toPMF T').toReal * Φ (T'.eval y) =
      (∑ x : Fin k × ι → ZMod 2,
          if projCopy i x = y then
            (∏ m ∈ Finset.univ.erase i,
                (uniformSubcubeDist (fun j => ρ (m, j)) (fun j => x (m, j))).toReal) *
              Φ (T.eval x i)
          else 0) := by
  classical
  set ρtilde := insertStarCopy i ρ
  set S := fixSubcubeAffine ρtilde
  have hyS : ∃ x ∈ S, projCopy i x = y := by
    refine ⟨embCopy i y, ?_, ?_⟩
    · rw [mem_fixSubcubeAffine]
      intro ⟨m, j⟩ hm
      have hmi : m ≠ i := fun h => by subst h; simp [ρtilde, insertStarCopy] at hm
      simp [embCopy, hmi]
    · ext j; simp [projCopy, embCopy]
  rw [extractorUni, extractorUniAux_simulation i T y Φ S hyS, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hxy : projCopy i x = y
  · rw [prod_erase_uniformSubcubeDist_eq i ρ y x hxy]
    by_cases hxS : x ∈ S <;> simp [hxy, hxS, S, ρtilde]
  · simp [hxy]

/-- **Query-span bound for `extractorUniAux`** (the core inductive invariant of `lemma:depth_Ti`):
the expected rank of masked queries of `Ext(T, i)` on `y` is bounded by the fiber average of
copy-`i` pure rank of the masked queries of `T`. -/
theorem extractorUniAux_skew_queries_le [DecidableEq ι] {k : ℕ} (i : Fin k)
    (ρ : PartialFixing (Fin k × ι)) (T : ParityTree (Fin k × ι) (Fin k → β))
    (y : ι → ZMod 2) :
    ∀ (S : AffineSubspace (ZMod 2) (Fin k × ι → ZMod 2)) [DecidablePred (· ∈ S)]
      (Q : Set (Fin k × ι → ZMod 2))
      (P : Set (ι → ZMod 2)),
      (∃ x ∈ S, projCopy i x = y) →
      S.direction =
        fixSubcubeSubmodule (insertStarCopy i ρ) ⊓
          orthSub (Submodule.span (ZMod 2) (maskByFixing (insertStarCopy i ρ) '' Q)) →
      (∀ w ∈ P, embCopy i w ∈
        Submodule.span (ZMod 2) (maskByFixing (insertStarCopy i ρ) '' Q)) →
      ∑ T' ∈ (extractorUniAux i S T).supportFinset,
          ((extractorUniAux i S T).toPMF T').toReal *
            (Module.finrank (ZMod 2)
              (Submodule.span (ZMod 2)
                (maskByFixing (fun j => ρ (i, j)) '' (P ∪ pathQuerySet T' y))) : ℝ) ≤
        ((Finset.univ.filter fun x : Fin k × ι → ZMod 2 =>
            x ∈ S ∧ projCopy i x = y).card : ℝ)⁻¹ *
          ∑ x ∈ Finset.univ.filter (fun x : Fin k × ι → ZMod 2 => x ∈ S ∧ projCopy i x = y),
            (pureRank (Submodule.span (ZMod 2)
              (maskByFixing ρ '' (Q ∪ pathQuerySet T x))) i : ℝ) := by
  classical
  set ρtilde := insertStarCopy i ρ
  set ρᵢ : PartialFixing ι := fun j => ρ (i, j)
  -- Helper: any vector supported on `fixSubcubeSubmodule ρtilde` in `(C_{ρ̃} ⊓ M^⊥)^⊥` lies in `M`
  have hmem_span_of_orth_supp :
      ∀ (Q' : Set (Fin k × ι → ZMod 2)) (z : Fin k × ι → ZMod 2),
        z ∈ fixSubcubeSubmodule ρtilde →
        z ∈ orthSub (fixSubcubeSubmodule ρtilde ⊓
          orthSub (Submodule.span (ZMod 2) (maskByFixing ρtilde '' Q'))) →
        z ∈ Submodule.span (ZMod 2) (maskByFixing ρtilde '' Q') := by
    intro Q' z hzC hz
    set M := Submodule.span (ZMod 2) (maskByFixing ρtilde '' Q')
    rw [orthSub_inf, orthSub_orthSub] at hz
    obtain ⟨u, hu, m, hm, hsum⟩ := Submodule.mem_sup.mp hz
    have hM_supp : ∀ v ∈ M, v ∈ fixSubcubeSubmodule ρtilde := fun v hv => by
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => (fixSubcubeSubmodule ρtilde).add_mem ha hb)
        (fun c a _ ha => (fixSubcubeSubmodule ρtilde).smul_mem c ha) hv
      rintro _ ⟨q, _, rfl⟩ p hp; simp [maskByFixing_apply, hp]
    have hu0 : u = 0 := by
      ext p
      cases hρp : ρtilde p
      · have hm0 : m p = 0 := hM_supp m hm p hρp
        have hz0 : z p = 0 := hzC p hρp
        have heq : u p + m p = z p := congr_fun hsum p
        rw [hm0, add_zero] at heq; exact heq.trans hz0
      · have he : Pi.single p (1 : ZMod 2) ∈ fixSubcubeSubmodule ρtilde := fun q hq => by
          have hne : q ≠ p := fun h => by rw [h, hρp] at hq; exact FixingVal.noConfusion hq
          simp [Pi.single_eq_of_ne hne]
        simpa [dotProduct_single] using hu (Pi.single p 1) he
    rw [hu0, zero_add] at hsum
    exact hsum ▸ hm
  have hfinrank_le_pure :
      ∀ (Q' : Set (Fin k × ι → ZMod 2)) (P' : Set (ι → ZMod 2)),
        (∀ w ∈ P', embCopy i w ∈ Submodule.span (ZMod 2) (maskByFixing ρtilde '' Q')) →
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (maskByFixing ρᵢ '' P')) ≤
          pureRank (Submodule.span (ZMod 2) (maskByFixing ρ '' Q')) i := by
    intro Q' P' hPQ
    have hmap_le :
        Submodule.map (embCopy i) (Submodule.span (ZMod 2) (maskByFixing ρᵢ '' P')) ≤
          Submodule.span (ZMod 2) (maskByFixing ρ '' Q') ⊓ pureCoordSubspace k ι i := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨w, hwP, rfl⟩, rfl⟩
      refine ⟨?_, embCopy_mem_pureCoordSubspace i _⟩
      have heq : embCopy i (maskByFixing ρᵢ w) = maskByFixing ρ (embCopy i w) := by
        ext ⟨m, j⟩
        by_cases hmi : m = i
        · subst hmi; simp [embCopy, maskByFixing_apply, ρᵢ]
        · simp [embCopy, maskByFixing_apply, hmi]
      rw [heq]
      have hmask_comp : ∀ q : Fin k × ι → ZMod 2,
          maskByFixingLinear ρ (maskByFixing ρtilde q) = maskByFixing ρ q := fun q => by
        ext ⟨m, j⟩
        by_cases hmi : m = i
        · subst hmi; simp [maskByFixingLinear_apply, maskByFixing_apply, ρtilde, insertStarCopy]
        · simp only [maskByFixingLinear_apply, maskByFixing_apply,
            ρtilde, insertStarCopy, hmi, ↓reduceIte]
          cases ρ (m, j) <;> simp
      have hmapped : maskByFixingLinear ρ (embCopy i w) ∈
          Submodule.map (maskByFixingLinear ρ)
            (Submodule.span (ZMod 2) (maskByFixing ρtilde '' Q')) :=
        Submodule.mem_map_of_mem (hPQ w hwP)
      rw [Submodule.map_span] at hmapped
      have himg : maskByFixingLinear ρ '' (maskByFixing ρtilde '' Q') = maskByFixing ρ '' Q' := by
        ext v; simp only [Set.mem_image, exists_exists_and_eq_and, hmask_comp]
      rw [himg] at hmapped
      exact hmapped
    have hinj : Function.Injective (embCopy (ι := ι) i) := fun u v huv => by
      ext j; simpa [embCopy] using congr_fun huv (i, j)
    have heq_dim :
        Module.finrank (ZMod 2)
          (Submodule.map (embCopy i) (Submodule.span (ZMod 2) (maskByFixing ρᵢ '' P'))) =
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (maskByFixing ρᵢ '' P')) :=
      (Submodule.equivMapOfInjective (embCopy (ι := ι) i) hinj _).finrank_eq.symm
    rw [← heq_dim]
    exact Submodule.finrank_mono hmap_le
  induction T with
  | leaf out =>
    intro S _ Q P ⟨x₀, hx₀S, hx₀y⟩ _ hPQ
    simp only [extractorUniAux, pathQuerySet_leaf, Set.union_empty]
    have hsupp : (RandParityTree.pure (ParityTree.leaf (out i) : ParityTree ι β)).supportFinset =
        {ParityTree.leaf (out i)} := by
      ext T'; simp [RandParityTree.toPMF_pure]
    rw [hsupp, Finset.sum_singleton]
    simp only [RandParityTree.toPMF_pure, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
      Finset.sum_const, nsmul_eq_mul]
    have hdim_eq :
        Module.finrank (ZMod 2)
            (Submodule.span (ZMod 2)
              (maskByFixing ρᵢ ''
                (P ∪ pathQuerySet (ParityTree.leaf (out i) : ParityTree ι β) y))) =
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (maskByFixing ρᵢ '' P)) :=
      congrArg (fun M : Submodule (ZMod 2) (ι → ZMod 2) => Module.finrank (ZMod 2) M)
        (congrArg (fun s => Submodule.span (ZMod 2) (maskByFixing ρᵢ '' s)) (Set.union_empty P))
    rw [hdim_eq]
    set F := Finset.univ.filter fun x : Fin k × ι → ZMod 2 => x ∈ S ∧ projCopy i x = y
    have hcard_pos : (0 : ℝ) < (F.card : ℝ) := by
      have hpos : 0 < F.card :=
        Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀S, hx₀y⟩⟩
      exact_mod_cast hpos
    have hle_real :
        (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (maskByFixing ρᵢ '' P)) : ℝ) ≤
          (pureRank (Submodule.span (ZMod 2) (maskByFixing ρ '' Q)) i : ℝ) := by
      exact_mod_cast hfinrank_le_pure Q P hPQ
    calc
      (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (maskByFixing ρᵢ '' P)) : ℝ)
        ≤ (pureRank (Submodule.span (ZMod 2) (maskByFixing ρ '' Q)) i : ℝ) := hle_real
      _ = (F.card : ℝ)⁻¹ * ((F.card : ℝ) *
            (pureRank (Submodule.span (ZMod 2) (maskByFixing ρ '' Q)) i : ℝ)) := by
            field_simp [hcard_pos.ne']
  | node a t₀ t₁ ih₀ ih₁ =>
    intro S _ Q P hy hdir hPQ
    set S₀ := S ⊓ ParityTree.parityHyperplane a 0
    set S₁ := S ⊓ ParityTree.parityHyperplane a 1
    set F := Finset.univ.filter fun x : Fin k × ι → ZMod 2 => x ∈ S ∧ projCopy i x = y
    set F₀ := Finset.univ.filter fun x : Fin k × ι → ZMod 2 => x ∈ S₀ ∧ projCopy i x = y
    set F₁ := Finset.univ.filter fun x : Fin k × ι → ZMod 2 => x ∈ S₁ ∧ projCopy i x = y
    have hPQ_ins : ∀ w ∈ P, embCopy i w ∈
        Submodule.span (ZMod 2) (maskByFixing ρtilde '' insert a Q) := fun w hw =>
      Submodule.span_mono (Set.image_mono (Set.subset_insert a Q)) (hPQ w hw)
    have hQ_union : ∀ (R : Set (Fin k × ι → ZMod 2)),
        Q ∪ insert a R = insert a Q ∪ R := fun R => by
      ext z; simp only [Set.mem_union, Set.mem_insert_iff]; tauto
    have hdir_branch : ∀ (b : ZMod 2),
        (∃ x, x ∈ S ⊓ ParityTree.parityHyperplane a b) →
        (S ⊓ ParityTree.parityHyperplane a b).direction =
          fixSubcubeSubmodule ρtilde ⊓
            orthSub (Submodule.span (ZMod 2) (maskByFixing ρtilde '' insert a Q)) := by
      intro b ⟨xb, hxbS, hxba⟩
      rw [AffineSubspace.direction_inf_of_mem hxbS hxba, hdir, direction_parityHyperplane hxba,
        Set.image_insert_eq, Submodule.span_insert, sup_comm, orthSub_sup, inf_assoc]
      ext v
      simp only [Submodule.mem_inf, mem_orthSub, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨hvC, hQ, ha⟩
        refine ⟨hvC, hQ, ?_⟩
        rintro _ ⟨c, rfl⟩
        rw [dotProduct_smul, dotProduct_comm, dotProduct_maskByFixing_of_mem hvC,
          dotProduct_comm, show dotProduct v a = 0 from by simpa using ha a ⟨1, one_smul _ _⟩,
          smul_zero]
      · rintro ⟨hvC, hQ, ha⟩
        refine ⟨hvC, hQ, ?_⟩
        rintro _ ⟨c, rfl⟩
        rw [dotProduct_smul, dotProduct_comm, ← dotProduct_maskByFixing_of_mem hvC,
          dotProduct_comm, show dotProduct v (maskByFixing ρtilde a) = 0 from by
            simpa using ha (maskByFixing ρtilde a) ⟨1, one_smul _ _⟩, smul_zero]
    have hQ_same_of_const : ∀ b : ZMod 2, (∀ x ∈ S, dotProduct a x = b) →
        Submodule.span (ZMod 2) (maskByFixing ρtilde '' insert a Q) =
          Submodule.span (ZMod 2) (maskByFixing ρtilde '' Q) := by
      intro b hconst
      apply le_antisymm
      · rw [Set.image_insert_eq, Submodule.span_insert, sup_le_iff]
        refine ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_), le_rfl⟩
        apply hmem_span_of_orth_supp Q (maskByFixing ρtilde a)
        · intro p hp; simp [maskByFixing_apply, hp]
        · rw [← hdir]
          intro v hv
          obtain ⟨xs, hxsS, _⟩ := hy
          have hvC : v ∈ fixSubcube ρtilde := (hdir ▸ hv).1
          rw [dotProduct_maskByFixing_of_mem hvC]
          have h1 := hconst xs hxsS
          have h2 := hconst (v + xs) (AffineSubspace.vadd_mem_of_mem_direction hv hxsS)
          rw [dotProduct_add, h1] at h2
          exact add_right_cancel (h2.trans (zero_add b).symm)
      · exact Submodule.span_mono (Set.image_mono (Set.subset_insert a Q))
    simp only [extractorUniAux]
    by_cases h0 : ¬∃ x, x ∈ S ⊓ ParityTree.parityHyperplane a 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
      have hconst1 : ∀ x ∈ S, dotProduct a x = 1 := fun x hxS =>
        (zmod2_eq_zero_or_one _).resolve_left fun hz =>
          h0 ⟨x, hxS, (ParityTree.mem_parityHyperplane a 0 x).mpr hz⟩
      have hQ_same := hQ_same_of_const 1 hconst1
      have hstep := ih₁ S (insert a Q) P hy (by rw [hQ_same]; exact hdir) hPQ_ins
      refine hstep.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      have hax : dotProduct a x ≠ 0 := by rw [hconst1 x (Finset.mem_filter.mp hx).2.1]; decide
      have hset : Q ∪ pathQuerySet (ParityTree.node a t₀ t₁) x =
          insert a Q ∪ pathQuerySet t₁ x := by
        simp only [pathQuerySet_node, hax, ↓reduceIte, hQ_union]
      rw [hset]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
      by_cases h1 : ¬∃ x, x ∈ S ⊓ ParityTree.parityHyperplane a 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
        have hconst0 : ∀ x ∈ S, dotProduct a x = 0 := fun x hxS => by
          rcases zmod2_eq_zero_or_one (dotProduct a x) with hz | h1'
          · exact hz
          · exact (h1 ⟨x, hxS, (ParityTree.mem_parityHyperplane a 1 x).mpr h1'⟩).elim
        have hQ_same := hQ_same_of_const 0 hconst0
        have hstep := ih₀ S (insert a Q) P hy (by rw [hQ_same]; exact hdir) hPQ_ins
        refine hstep.trans_eq ?_
        congr 1
        refine Finset.sum_congr rfl fun x hx => ?_
        have hax : dotProduct a x = 0 := hconst0 x (Finset.mem_filter.mp hx).2.1
        have hset : Q ∪ pathQuerySet (ParityTree.node a t₀ t₁) x =
            insert a Q ∪ pathQuerySet t₀ x := by
          simp only [pathQuerySet_node, hax, ↓reduceIte, hQ_union]
        rw [hset]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
        by_cases hcrit : ∃ (w : ι → ZMod 2) (b₀ : ZMod 2),
            embCopy i w ∈ orthSub (S ⊓ ParityTree.parityHyperplane a 0).direction ∧
            (∀ x ∈ S ⊓ ParityTree.parityHyperplane a 0, dotProduct w (projCopy i x) = b₀) ∧
            (∀ x ∈ S ⊓ ParityTree.parityHyperplane a 1, dotProduct w (projCopy i x) = b₀ + 1)
        · set w := hcrit.choose
          set b₀ := hcrit.choose_spec.choose
          have hspec := hcrit.choose_spec.choose_spec
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          simp only [hcrit, ↓reduceDIte]
          have hdir0 := hdir_branch 0 (not_not.mp h0)
          have hdir1 := hdir_branch 1 (not_not.mp h1)
          have hw_supp : embCopy i w ∈ fixSubcubeSubmodule ρtilde := fun p hp => by
            have hpi : p.1 ≠ i := fun h => by simp [ρtilde, insertStarCopy, h] at hp
            simp [embCopy, hpi]
          have hw_mem :
              embCopy i w ∈ Submodule.span (ZMod 2) (maskByFixing ρtilde '' insert a Q) :=
            hmem_span_of_orth_supp (insert a Q) (embCopy i w) hw_supp (hdir0 ▸ hspec.1)
          have hPQ_w : ∀ u ∈ insert w P,
              embCopy i u ∈ Submodule.span (ZMod 2) (maskByFixing ρtilde '' insert a Q) := by
            intro u hu
            rcases Set.mem_insert_iff.mp hu with rfl | huP
            · exact hw_mem
            · exact hPQ_ins u huP
          have hP_union : ∀ (R : Set (ι → ZMod 2)), P ∪ insert w R = insert w P ∪ R := fun R => by
            ext z; simp only [Set.mem_union, Set.mem_insert_iff]; tauto
          have hbranch0 : dotProduct w y = b₀ →
              (∑ T' ∈ (extractorUniAux i S₀ t₀).supportFinset,
                  ((extractorUniAux i S₀ t₀).toPMF T').toReal *
                    (Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
                      (maskByFixing ρᵢ '' (insert w P ∪ pathQuerySet T' y))) : ℝ)) ≤
                (F.card : ℝ)⁻¹ * ∑ x ∈ F,
                  (pureRank (Submodule.span (ZMod 2)
                    (maskByFixing ρ '' (Q ∪ pathQuerySet (ParityTree.node a t₀ t₁) x))) i : ℝ) := by
            intro hwy
            have hF_eq : F = F₀ := by
              ext x
              simp only [F, F₀, S₀, Finset.mem_filter, Finset.mem_univ, true_and,
                AffineSubspace.mem_inf_iff, ParityTree.mem_parityHyperplane]
              refine ⟨fun ⟨hxS, hxy⟩ => ⟨⟨hxS, ?_⟩, hxy⟩, fun ⟨⟨hxS, _⟩, hxy⟩ => ⟨hxS, hxy⟩⟩
              rcases zmod2_eq_zero_or_one (dotProduct a x) with hz | h1'
              · exact hz
              · exfalso
                have hc := hspec.2.2 x ⟨hxS, (ParityTree.mem_parityHyperplane a 1 x).mpr h1'⟩
                rw [hxy] at hc
                have hc' : b₀ = b₀ + 1 := hwy.symm.trans hc
                have h01 : b₀ + 0 = b₀ + 1 := (add_zero b₀).trans hc'
                exact (by decide : (0 : ZMod 2) ≠ 1) (add_left_cancel h01)
            have hy0 : ∃ x ∈ S₀, projCopy i x = y := by
              obtain ⟨x, hxS, hxy⟩ := hy
              have hxF₀ : x ∈ F₀ := hF_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS, hxy⟩
              exact ⟨x, (Finset.mem_filter.mp hxF₀).2.1, hxy⟩
            refine (ih₀ S₀ (insert a Q) (insert w P) hy0 hdir0 hPQ_w).trans_eq ?_
            rw [show F = F₀ from hF_eq]
            congr 1
            refine Finset.sum_congr rfl fun x hx => ?_
            have hx0 := (ParityTree.mem_parityHyperplane a 0 x).mp (Finset.mem_filter.mp hx).2.1.2
            have hset : insert a Q ∪ pathQuerySet t₀ x =
                Q ∪ pathQuerySet (ParityTree.node a t₀ t₁) x := by
              simp only [pathQuerySet_node, hx0, ↓reduceIte, hQ_union]
            rw [hset]
          have hbranch1 : dotProduct w y = b₀ + 1 →
              (∑ T' ∈ (extractorUniAux i S₁ t₁).supportFinset,
                  ((extractorUniAux i S₁ t₁).toPMF T').toReal *
                    (Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
                      (maskByFixing ρᵢ '' (insert w P ∪ pathQuerySet T' y))) : ℝ)) ≤
                (F.card : ℝ)⁻¹ * ∑ x ∈ F,
                  (pureRank (Submodule.span (ZMod 2)
                    (maskByFixing ρ '' (Q ∪ pathQuerySet (ParityTree.node a t₀ t₁) x))) i : ℝ) := by
            intro hwy
            have hF_eq : F = F₁ := by
              ext x
              simp only [F, F₁, S₁, Finset.mem_filter, Finset.mem_univ, true_and,
                AffineSubspace.mem_inf_iff, ParityTree.mem_parityHyperplane]
              refine ⟨fun ⟨hxS, hxy⟩ => ⟨⟨hxS, ?_⟩, hxy⟩, fun ⟨⟨hxS, _⟩, hxy⟩ => ⟨hxS, hxy⟩⟩
              rcases zmod2_eq_zero_or_one (dotProduct a x) with hz | h1'
              · exfalso
                have hc := hspec.2.1 x ⟨hxS, (ParityTree.mem_parityHyperplane a 0 x).mpr hz⟩
                rw [hxy] at hc
                have hc' : b₀ + 1 = b₀ := hwy.symm.trans hc
                have h10 : b₀ + 1 = b₀ + 0 := hc'.trans (add_zero b₀).symm
                exact (by decide : (1 : ZMod 2) ≠ 0) (add_left_cancel h10)
              · exact h1'
            have hy1 : ∃ x ∈ S₁, projCopy i x = y := by
              obtain ⟨x, hxS, hxy⟩ := hy
              have hxF₁ : x ∈ F₁ := hF_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS, hxy⟩
              exact ⟨x, (Finset.mem_filter.mp hxF₁).2.1, hxy⟩
            refine (ih₁ S₁ (insert a Q) (insert w P) hy1 hdir1 hPQ_w).trans_eq ?_
            rw [show F = F₁ from hF_eq]
            congr 1
            refine Finset.sum_congr rfl fun x hx => ?_
            have hx1 := (ParityTree.mem_parityHyperplane a 1 x).mp (Finset.mem_filter.mp hx).2.1.2
            have hx0 : dotProduct a x ≠ 0 := by rw [hx1]; decide
            have hset : insert a Q ∪ pathQuerySet t₁ x =
                Q ∪ pathQuerySet (ParityTree.node a t₀ t₁) x := by
              simp only [pathQuerySet_node, hx0, ↓reduceIte, hQ_union]
            rw [hset]
          have hw_eq : hcrit.choose = w := rfl
          by_cases hb0 : b₀ = 0
          · have hb0' : hcrit.choose_spec.choose = 0 := hb0
            simp only [hb0', hw_eq, ↓reduceIte]
            rw [nodeRandTree_expect]
            by_cases hwy : dotProduct w y = 0
            · have hdim : ∀ T₀ T₁ : ParityTree ι β,
                  Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
                      (maskByFixing ρᵢ '' (P ∪ pathQuerySet (ParityTree.node w T₀ T₁) y))) =
                    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
                      (maskByFixing ρᵢ '' (insert w P ∪ pathQuerySet T₀ y))) := fun T₀ T₁ =>
                congrArg (fun M : Submodule (ZMod 2) (ι → ZMod 2) => Module.finrank (ZMod 2) M)
                  (congrArg (fun s => Submodule.span (ZMod 2) (maskByFixing ρᵢ '' s))
                    (by simp [pathQuerySet_node, hwy, hP_union]))
              simp_rw [hdim, ← Finset.sum_mul, RandParityTree.sum_supportFinset_toReal, one_mul]
              exact hbranch0 (hwy.trans hb0.symm)
            · have hwy1 : dotProduct w y = 1 := (zmod2_eq_zero_or_one _).resolve_left hwy
              have hdim : ∀ T₀ T₁ : ParityTree ι β,
                  Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
                      (maskByFixing ρᵢ '' (P ∪ pathQuerySet (ParityTree.node w T₀ T₁) y))) =
                    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
                      (maskByFixing ρᵢ '' (insert w P ∪ pathQuerySet T₁ y))) := fun T₀ T₁ =>
                congrArg (fun M : Submodule (ZMod 2) (ι → ZMod 2) => Module.finrank (ZMod 2) M)
                  (congrArg (fun s => Submodule.span (ZMod 2) (maskByFixing ρᵢ '' s))
                    (by simp [pathQuerySet_node, hwy, hP_union]))
              simp_rw [hdim, ← Finset.sum_mul, RandParityTree.sum_supportFinset_toReal, one_mul]
              exact hbranch1 (by rw [hwy1, hb0, zero_add])
          · have hb1 : b₀ = 1 := (zmod2_eq_zero_or_one _).resolve_left hb0
            have hb0' : hcrit.choose_spec.choose ≠ 0 := hb0
            simp only [hb0', hw_eq, ↓reduceIte]
            rw [nodeRandTree_expect]
            by_cases hwy : dotProduct w y = 0
            · have hdim : ∀ T₁ T₀ : ParityTree ι β,
                  Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
                      (maskByFixing ρᵢ '' (P ∪ pathQuerySet (ParityTree.node w T₁ T₀) y))) =
                    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
                      (maskByFixing ρᵢ '' (insert w P ∪ pathQuerySet T₁ y))) := fun T₁ T₀ =>
                congrArg (fun M : Submodule (ZMod 2) (ι → ZMod 2) => Module.finrank (ZMod 2) M)
                  (congrArg (fun s => Submodule.span (ZMod 2) (maskByFixing ρᵢ '' s))
                    (by simp [pathQuerySet_node, hwy, hP_union]))
              simp_rw [hdim, ← Finset.sum_mul, RandParityTree.sum_supportFinset_toReal, one_mul]
              exact hbranch1 (by rw [hwy, hb1, h11])
            · have hwy1 : dotProduct w y = 1 := (zmod2_eq_zero_or_one _).resolve_left hwy
              have hdim : ∀ T₁ T₀ : ParityTree ι β,
                  Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
                      (maskByFixing ρᵢ '' (P ∪ pathQuerySet (ParityTree.node w T₁ T₀) y))) =
                    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
                      (maskByFixing ρᵢ '' (insert w P ∪ pathQuerySet T₀ y))) := fun T₁ T₀ =>
                congrArg (fun M : Submodule (ZMod 2) (ι → ZMod 2) => Module.finrank (ZMod 2) M)
                  (congrArg (fun s => Submodule.span (ZMod 2) (maskByFixing ρᵢ '' s))
                    (by simp [pathQuerySet_node, hwy, hP_union]))
              simp_rw [hdim, ← Finset.sum_mul, RandParityTree.sum_supportFinset_toReal, one_mul]
              exact hbranch0 (hwy1.trans hb1.symm)
        · rw [dite_eq_right_of_eq_false (eq_false hcrit)]
          rw [coinMixRandTree_expect]
          have hdich :=
            (critical_dichotomy i S a (not_not.mp h0) (not_not.mp h1)).resolve_left hcrit
          obtain ⟨hy0, hy1⟩ := hdich y hy
          have hdir0 := hdir_branch 0 (not_not.mp h0)
          have hdir1 := hdir_branch 1 (not_not.mp h1)
          have hle0 := ih₀ S₀ (insert a Q) P hy0 hdir0 hPQ_ins
          have hle1 := ih₁ S₁ (insert a Q) P hy1 hdir1 hPQ_ins
          obtain ⟨hc0, hc1⟩ := card_fiber_split_half i S a y hy0 hy1
          have hF₀_card : F₀.card = (Finset.univ.filter fun x : Fin k × ι → ZMod 2 =>
              x ∈ S ∧ dotProduct a x = 0 ∧ projCopy i x = y).card := by
            congr 1; ext x
            simp only [F₀, S₀, Finset.mem_filter, Finset.mem_univ, true_and,
              AffineSubspace.mem_inf_iff, ParityTree.mem_parityHyperplane, and_assoc]
          have hF₁_card : F₁.card = (Finset.univ.filter fun x : Fin k × ι → ZMod 2 =>
              x ∈ S ∧ dotProduct a x = 1 ∧ projCopy i x = y).card := by
            congr 1; ext x
            simp only [F₁, S₁, Finset.mem_filter, Finset.mem_univ, true_and,
              AffineSubspace.mem_inf_iff, ParityTree.mem_parityHyperplane, and_assoc]
          rw [← hF₀_card] at hc0
          rw [← hF₁_card] at hc1
          have hcard_F : (0 : ℝ) < (F.card : ℝ) := by
            obtain ⟨x, hxS, hxy⟩ := hy
            have hpos : 0 < F.card :=
              Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS, hxy⟩⟩
            exact_mod_cast hpos
          have hcard_F₀ : (F₀.card : ℝ) = (F.card : ℝ) / 2 := by
            have : (2 : ℝ) * (F₀.card : ℝ) = (F.card : ℝ) := by exact_mod_cast hc0
            linarith
          have hcard_F₁ : (F₁.card : ℝ) = (F.card : ℝ) / 2 := by
            have : (2 : ℝ) * (F₁.card : ℝ) = (F.card : ℝ) := by exact_mod_cast hc1
            linarith
          have hdisj : Disjoint F₀ F₁ := by
            rw [Finset.disjoint_left]
            intro x h0' h1'
            have e0 := (ParityTree.mem_parityHyperplane a 0 x).mp (Finset.mem_filter.mp h0').2.1.2
            have e1 := (ParityTree.mem_parityHyperplane a 1 x).mp (Finset.mem_filter.mp h1').2.1.2
            rw [e0] at e1; exact (by decide : (0 : ZMod 2) ≠ 1) e1
          have hunion : F₀ ∪ F₁ = F := by
            ext x
            simp only [F₀, F₁, F, S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, AffineSubspace.mem_inf_iff, ParityTree.mem_parityHyperplane]
            constructor
            · rintro (⟨⟨hS, _⟩, hy'⟩ | ⟨⟨hS, _⟩, hy'⟩) <;> exact ⟨hS, hy'⟩
            · rintro ⟨hS, hy'⟩
              rcases zmod2_eq_zero_or_one (dotProduct a x) with h | h
              · exact Or.inl ⟨⟨hS, h⟩, hy'⟩
              · exact Or.inr ⟨⟨hS, h⟩, hy'⟩
          have hsum_split :
              (∑ x ∈ F, (pureRank (Submodule.span (ZMod 2)
                  (maskByFixing ρ '' (Q ∪ pathQuerySet (ParityTree.node a t₀ t₁) x))) i : ℝ)) =
                (∑ x ∈ F₀, (pureRank (Submodule.span (ZMod 2)
                  (maskByFixing ρ '' (insert a Q ∪ pathQuerySet t₀ x))) i : ℝ)) +
                (∑ x ∈ F₁, (pureRank (Submodule.span (ZMod 2)
                  (maskByFixing ρ '' (insert a Q ∪ pathQuerySet t₁ x))) i : ℝ)) := by
            rw [← hunion, Finset.sum_union hdisj]
            congr 1
            · refine Finset.sum_congr rfl fun x hx => ?_
              have hax := (ParityTree.mem_parityHyperplane a 0 x).mp (Finset.mem_filter.mp hx).2.1.2
              have hset : Q ∪ pathQuerySet (ParityTree.node a t₀ t₁) x =
                  insert a Q ∪ pathQuerySet t₀ x := by
                simp only [pathQuerySet_node, hax, ↓reduceIte, hQ_union]
              rw [hset]
            · refine Finset.sum_congr rfl fun x hx => ?_
              have hax1 :=
                (ParityTree.mem_parityHyperplane a 1 x).mp (Finset.mem_filter.mp hx).2.1.2
              have hax0 : dotProduct a x ≠ 0 := by rw [hax1]; decide
              have hset : Q ∪ pathQuerySet (ParityTree.node a t₀ t₁) x =
                  insert a Q ∪ pathQuerySet t₁ x := by
                simp only [pathQuerySet_node, hax0, ↓reduceIte, hQ_union]
              rw [hset]
          have hcomb :
              (1 / 2 : ℝ) * ((F₀.card : ℝ)⁻¹ *
                  ∑ x ∈ F₀, (pureRank (Submodule.span (ZMod 2)
                    (maskByFixing ρ '' (insert a Q ∪ pathQuerySet t₀ x))) i : ℝ)) +
                (1 / 2 : ℝ) * ((F₁.card : ℝ)⁻¹ *
                  ∑ x ∈ F₁, (pureRank (Submodule.span (ZMod 2)
                    (maskByFixing ρ '' (insert a Q ∪ pathQuerySet t₁ x))) i : ℝ)) =
                (F.card : ℝ)⁻¹ * ∑ x ∈ F,
                  (pureRank (Submodule.span (ZMod 2)
                    (maskByFixing ρ '' (Q ∪ pathQuerySet (ParityTree.node a t₀ t₁) x))) i : ℝ) := by
            rw [hsum_split, hcard_F₀, hcard_F₁]
            field_simp [hcard_F.ne']
          linarith

end SkewExtractorMain

end Papers.arxiv_2412_06552
