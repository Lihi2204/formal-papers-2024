module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsófia Dornai, Miklós Pintér, "TU-games
   with utilities: the prenucleolus and its characterization set", arXiv:2407.15372 (v1),
   https://arxiv.org/abs/2407.15372. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15372.Defs

import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Tactic.Linarith

/-!
# Generalized Kohlberg's Theorem and Utility Invariance Results

This module formalizes the generalized Kohlberg characterization of the `u`-prenucleolus, the
necessary balancedness condition for nonemptiness of the `u`-prenucleolus, and the utility
invariance results from Sections 6 and 9 of Dornai and Pintér (`arXiv:2407.15372v1`):

- Upper level coalition sets `upperLevelCoalitions` ($\mathcal{D}_{\mathbf{u}}(\alpha, x)$).
- Generalized Kohlberg's theorem (`mem_uPrenucleolus_iff_kohlberg`) and its classical
  specialization (`mem_prenucleolus_iff_kohlberg`), proved self-containedly via Farkas duality
  (`Matrix.xor_exists_mulVec_le`).
- Necessary condition for nonemptiness of the `u`-prenucleolus
  (`isBalancedSystem_of_uPrenucleolus_nonempty`).
- Order-equivalence invariance of the `u`-prenucleolus (`uPrenucleolus_eq_of_order_equiv`,
  `uPrenucleolus_eq_prenucleolus_of_common_fn`) and sign-equivalence invariance of the `u`-core
  and `u`-balancedness (`uCore_eq_of_nonpos_iff`, `uCore_eq_classical_of_map_zero`,
  `isUBalanced_iff_classical_of_map_zero`).

## Main declarations

- `Papers.«arxiv-2407.15372».upperLevelCoalitions`,
  `Papers.«arxiv-2407.15372».upperLevelCoalitions_def`,
  `Papers.«arxiv-2407.15372».mem_upperLevelCoalitions_iff`,
  `Papers.«arxiv-2407.15372».upperLevelCoalitions_subset`.
- `Papers.«arxiv-2407.15372».mem_uPrenucleolus_iff_kohlberg`,
  `Papers.«arxiv-2407.15372».mem_prenucleolus_iff_kohlberg`,
  `Papers.«arxiv-2407.15372».isBalancedSystem_of_uPrenucleolus_nonempty`.
- `Papers.«arxiv-2407.15372».uPrenucleolus_eq_of_order_equiv`,
  `Papers.«arxiv-2407.15372».uPrenucleolus_eq_prenucleolus_of_common_fn`,
  `Papers.«arxiv-2407.15372».uCore_eq_of_nonpos_iff`,
  `Papers.«arxiv-2407.15372».uCore_eq_classical_of_map_zero`,
  `Papers.«arxiv-2407.15372».isUBalanced_iff_classical_of_map_zero`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15372v1`):
- Section 6 (`\label{sec:existence}`): `\label{th:Kohlberg}` (lines 539–541), classical
  Kohlberg theorem (lines 532–535), and Proposition `\label{th:Katsev1}` (lines 545–553).
- Section 9 (`\label{sec:invariance}`): Lemma `\label{lemma:invariance:prenuc}`
  (lines 1193–1243) and Lemma `\label{lemma:invariance:core}` (lines 1271–1290).

Note: `uPrenucleolus_eq_of_order_equiv` is proved directly from
`mem_uPrenucleolus_iff_kohlberg`, avoiding comparing excesses across distinct payoff vectors.
-/

public section

namespace Papers.arxiv_2407_15372

open scoped BigOperators Matrix

section UpperLevelCoalitions

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The upper level coalition set `𝒟_u(α, x) = {S ∈ 𝒜* | α ≤ u_S(e_v(S, x))}`. -/
noncomputable def upperLevelCoalitions (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (α : ℝ) (x : N → ℝ) : Finset (Finset N) :=
  (nontrivialCoalitions 𝒜).filter fun S ↦ α ≤ uExcess v u S x

theorem upperLevelCoalitions_def (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (α : ℝ) (x : N → ℝ) :
    upperLevelCoalitions 𝒜 v u α x =
      (nontrivialCoalitions 𝒜).filter fun S ↦ α ≤ uExcess v u S x := by
  rfl

@[simp]
theorem mem_upperLevelCoalitions_iff {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {α : ℝ} {x : N → ℝ} {S : Finset N} :
    S ∈ upperLevelCoalitions 𝒜 v u α x ↔
      S ∈ nontrivialCoalitions 𝒜 ∧ α ≤ uExcess v u S x :=
  Finset.mem_filter

theorem upperLevelCoalitions_subset (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (α : ℝ) (x : N → ℝ) :
    upperLevelCoalitions 𝒜 v u α x ⊆ nontrivialCoalitions 𝒜 :=
  Finset.filter_subset _ _

end UpperLevelCoalitions

section KohlbergTheorem

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Perturbing a preimputation `x` along a zero-sum direction `y` that is nonnegative on
`𝒟_u(α, x)` and strictly positive at some `S₀ ∈ 𝒟_u(α, x)` yields a preimputation with strictly
smaller lexicographic `u`-excess vector. -/
private lemma exists_lexLT_of_improving_dir {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u) {x y : N → ℝ} (hx : x ∈ preimputations v)
    (hyN : coalitionSum y Finset.univ = 0) {α : ℝ} {S₀ : Finset N}
    (hS₀ : S₀ ∈ upperLevelCoalitions 𝒜 v u α x)
    (hy_nonneg : ∀ S ∈ upperLevelCoalitions 𝒜 v u α x, 0 ≤ coalitionSum y S)
    (hy_pos : 0 < coalitionSum y S₀) :
    ∃ z ∈ preimputations v, lexLT (uExcessVec 𝒜 v u z) (uExcessVec 𝒜 v u x) := by
  let 𝒟 := upperLevelCoalitions 𝒜 v u α x
  let ℬ := (nontrivialCoalitions 𝒜).filter fun S ↦ S ∉ 𝒟
  have hexcess_pert (S : Finset N) (t : ℝ) :
      excess v S (x + t • y) = excess v S x - t * coalitionSum y S := by
    simp only [excess_apply, coalitionSum_add, coalitionSum_smul]
    ring
  have hδ_ex : ∀ S : Finset N, ∃ δ : ℝ, 0 < δ ∧
      (S ∈ ℬ → ∀ t : ℝ, 0 < t → t < δ → uExcess v u S (x + t • y) < α) := by
    intro S
    by_cases hSℬ : S ∈ ℬ
    · have hSmem : S ∈ nontrivialCoalitions 𝒜 := (Finset.mem_filter.mp hSℬ).1
      have hSnot𝒟 : S ∉ 𝒟 := (Finset.mem_filter.mp hSℬ).2
      have hSlt : uExcess v u S x < α := by
        by_contra hge
        rw [not_lt] at hge
        exact hSnot𝒟 (mem_upperLevelCoalitions_iff.mpr ⟨hSmem, hge⟩)
      let f : ℝ → ℝ := fun t ↦ u S (excess v S x - t * coalitionSum y S)
      have hf_cont : Continuous f :=
        (hu.continuous hSmem).comp (continuous_const.sub (continuous_id.mul continuous_const))
      have hf0 : f 0 ∈ Set.Iio α := by
        simpa [f] using hSlt
      have hnhds : f ⁻¹' Set.Iio α ∈ nhds (0 : ℝ) :=
        (isOpen_Iio.preimage hf_cont).mem_nhds hf0
      obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      refine ⟨δ, hδpos, fun _ t ht0 htδ ↦ ?_⟩
      have hmem : t ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
        exact htδ
      have hlt := hball hmem
      dsimp only [f] at hlt
      rw [uExcess_apply, hexcess_pert]
      exact hlt
    · exact ⟨1, one_pos, fun h ↦ False.elim (hSℬ h)⟩
  choose δ hδpos hδ_lt using hδ_ex
  let t : ℝ := if hℬ : ℬ.Nonempty then (ℬ.inf' hℬ δ) / 2 else 1
  have ht_pos : 0 < t := by
    dsimp only [t]
    split_ifs with hℬ
    · obtain ⟨S, _, hSeq⟩ := Finset.exists_mem_eq_inf' hℬ δ
      rw [hSeq]
      exact half_pos (hδpos S)
    · exact one_pos
  have hℬ_lt : ∀ S ∈ ℬ, uExcess v u S (x + t • y) < α := by
    intro S hS
    have ht_lt : t < δ S := by
      dsimp only [t]
      split_ifs with hℬ
      · have hinf_le : ℬ.inf' hℬ δ ≤ δ S := Finset.inf'_le δ hS
        have hinf_pos : 0 < ℬ.inf' hℬ δ := by
          obtain ⟨S', _, hS'eq⟩ := Finset.exists_mem_eq_inf' hℬ δ
          rw [hS'eq]
          exact hδpos S'
        linarith
      · exact False.elim (hℬ ⟨S, hS⟩)
    exact hδ_lt S hS t ht_pos ht_lt
  have hmem_pre : x + t • y ∈ preimputations v := by
    rw [mem_preimputations_iff, coalitionSum_add, coalitionSum_smul,
      mem_preimputations_iff.mp hx, hyN, mul_zero, add_zero]
  refine ⟨x + t • y, hmem_pre, ?_⟩
  let Dpos := 𝒟.filter fun S ↦ 0 < coalitionSum y S
  have hS₀Dpos : S₀ ∈ Dpos := Finset.mem_filter.mpr ⟨hS₀, hy_pos⟩
  have hDpos_ne : Dpos.Nonempty := ⟨S₀, hS₀Dpos⟩
  let t₀ : ℝ := Dpos.sup' hDpos_ne fun S ↦ uExcess v u S x
  have hα_le_t₀ : α ≤ t₀ := by
    have h1 : α ≤ uExcess v u S₀ x := (mem_upperLevelCoalitions_iff.mp hS₀).2
    have h2 : uExcess v u S₀ x ≤ t₀ := Finset.le_sup' (fun S ↦ uExcess v u S x) hS₀Dpos
    exact h1.trans h2
  have hnot𝒟_lt : ∀ S ∈ nontrivialCoalitions 𝒜, S ∉ 𝒟 →
      uExcess v u S x < α ∧ uExcess v u S (x + t • y) < α := by
    intro S hSA hSnot
    have hSℬ : S ∈ ℬ := Finset.mem_filter.mpr ⟨hSA, hSnot⟩
    refine ⟨?_, hℬ_lt S hSℬ⟩
    by_contra hge
    rw [not_lt] at hge
    exact hSnot (mem_upperLevelCoalitions_iff.mpr ⟨hSA, hge⟩)
  have h𝒟_le : ∀ S ∈ 𝒟, uExcess v u S (x + t • y) ≤ uExcess v u S x := by
    intro S hS𝒟
    have hSA : S ∈ nontrivialCoalitions 𝒜 := (mem_upperLevelCoalitions_iff.mp hS𝒟).1
    have hle : excess v S (x + t • y) ≤ excess v S x := by
      rw [hexcess_pert]
      linarith [mul_nonneg ht_pos.le (hy_nonneg S hS𝒟)]
    simpa only [uExcess_apply] using (hu.strictMono hSA).monotone hle
  have hDpos_lt : ∀ S ∈ Dpos, uExcess v u S (x + t • y) < uExcess v u S x := by
    intro S hSDpos
    have hS𝒟 : S ∈ 𝒟 := (Finset.mem_filter.mp hSDpos).1
    have hSA : S ∈ nontrivialCoalitions 𝒜 := (mem_upperLevelCoalitions_iff.mp hS𝒟).1
    have hyS : 0 < coalitionSum y S := (Finset.mem_filter.mp hSDpos).2
    have hlt : excess v S (x + t • y) < excess v S x := by
      rw [hexcess_pert]
      linarith [mul_pos ht_pos hyS]
    simpa only [uExcess_apply] using hu.strictMono hSA hlt
  have h𝒟_zero_eq : ∀ S ∈ 𝒟, ¬ 0 < coalitionSum y S →
      uExcess v u S (x + t • y) = uExcess v u S x := by
    intro S hS𝒟 hnotpos
    have hy0 : coalitionSum y S = 0 := le_antisymm (not_lt.mp hnotpos) (hy_nonneg S hS𝒟)
    rw [uExcess_apply, hexcess_pert, hy0, mul_zero, sub_zero, uExcess_apply]
  rw [uExcessVec_lexLT_iff_card]
  refine ⟨t₀, fun r hr ↦ ?_, ?_⟩
  · have heq : ((nontrivialCoalitions 𝒜).filter fun S ↦ r ≤ uExcess v u S (x + t • y)) =
        (nontrivialCoalitions 𝒜).filter fun S ↦ r ≤ uExcess v u S x := by
      ext S
      simp only [Finset.mem_filter]
      refine and_congr_right fun hSA ↦ ?_
      by_cases hS𝒟 : S ∈ 𝒟
      · by_cases hyS : 0 < coalitionSum y S
        · have hSDpos : S ∈ Dpos := Finset.mem_filter.mpr ⟨hS𝒟, hyS⟩
          have hle_t₀ : uExcess v u S x ≤ t₀ := Finset.le_sup' (fun T ↦ uExcess v u T x) hSDpos
          have hlt_r1 : ¬ r ≤ uExcess v u S (x + t • y) := by
            linarith [hDpos_lt S hSDpos]
          have hlt_r2 : ¬ r ≤ uExcess v u S x := by linarith
          exact iff_of_false hlt_r1 hlt_r2
        · rw [h𝒟_zero_eq S hS𝒟 hyS]
      · obtain ⟨_, h2⟩ := hnot𝒟_lt S hSA hS𝒟
        have hlt_r1 : ¬ r ≤ uExcess v u S (x + t • y) := by linarith
        have hlt_r2 : ¬ r ≤ uExcess v u S x := by linarith [hnot𝒟_lt S hSA hS𝒟]
        exact iff_of_false hlt_r1 hlt_r2
    rw [heq]
  · obtain ⟨S₁, hS₁Dpos, hS₁_eq⟩ :=
      Finset.exists_mem_eq_sup' hDpos_ne fun S ↦ uExcess v u S x
    have hS₁𝒟 : S₁ ∈ 𝒟 := (Finset.mem_filter.mp hS₁Dpos).1
    have hS₁A : S₁ ∈ nontrivialCoalitions 𝒜 := (mem_upperLevelCoalitions_iff.mp hS₁𝒟).1
    have hsub : ((nontrivialCoalitions 𝒜).filter fun S ↦ t₀ ≤ uExcess v u S (x + t • y)) ⊂
        (nontrivialCoalitions 𝒜).filter fun S ↦ t₀ ≤ uExcess v u S x := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun S hS ↦ ?_, fun heq ↦ ?_⟩
      · simp only [Finset.mem_filter] at hS ⊢
        rcases hS with ⟨hSA, hge⟩
        by_cases hS𝒟 : S ∈ 𝒟
        · exact ⟨hSA, hge.trans (h𝒟_le S hS𝒟)⟩
        · exfalso
          linarith [(hnot𝒟_lt S hSA hS𝒟).2]
      · have hS₁_rhs : S₁ ∈ (nontrivialCoalitions 𝒜).filter fun S ↦ t₀ ≤ uExcess v u S x :=
          Finset.mem_filter.mpr ⟨hS₁A, hS₁_eq.symm.ge⟩
        rw [← heq, Finset.mem_filter] at hS₁_rhs
        linarith [hDpos_lt S₁ hS₁Dpos]
    exact Finset.card_lt_card hsub

/-- By Farkas duality, at a `u`-prenucleolus point `x`, every `S₀ ∈ 𝒟_u(α, x)` admits
nonnegative balancing weights assigning strictly positive weight to `S₀`. -/
private lemma exists_nonneg_balancing_pos_at {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u) {x : N → ℝ} (hx : x ∈ preimputations v)
    (hxpren : x ∈ uPrenucleolus 𝒜 v u) {α : ℝ} {S₀ : Finset N}
    (hS₀ : S₀ ∈ upperLevelCoalitions 𝒜 v u α x) :
    ∃ w : Finset N → ℝ, (∀ S ∈ upperLevelCoalitions 𝒜 v u α x, 0 ≤ w S) ∧
      0 < w S₀ ∧ ∑ S ∈ upperLevelCoalitions 𝒜 v u α x, w S • charVec S = charVec Finset.univ := by
  let 𝒟 := upperLevelCoalitions 𝒜 v u α x
  let Dmat : Matrix (Bool ⊕ ↥𝒟 ⊕ Unit) N ℝ := Matrix.of fun r i ↦
    match r with
    | Sum.inl true => charVec Finset.univ i
    | Sum.inl false => -charVec Finset.univ i
    | Sum.inr (Sum.inl S) => -charVec S.1 i
    | Sum.inr (Sum.inr ()) => -charVec S₀ i
  let dvec : (Bool ⊕ ↥𝒟 ⊕ Unit) → ℝ := fun r ↦
    match r with
    | Sum.inl true => 0
    | Sum.inl false => 0
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr ()) => -1
  have hno : ¬ ∃ y : N → ℝ, Dmat *ᵥ y ≤ dvec := by
    rintro ⟨y, hy⟩
    have hytrue : coalitionSum y Finset.univ ≤ 0 := by
      have h := hy (Sum.inl true)
      simpa [Dmat, dvec, Matrix.mulVec, dotProduct, coalitionSum_eq_dotProduct_charVec] using h
    have hyfalse : -coalitionSum y Finset.univ ≤ 0 := by
      have h := hy (Sum.inl false)
      simpa [Dmat, dvec, Matrix.mulVec, dotProduct, coalitionSum_eq_dotProduct_charVec] using h
    have hyN : coalitionSum y Finset.univ = 0 := le_antisymm hytrue (neg_nonpos.mp hyfalse)
    have hy_nonneg : ∀ S ∈ 𝒟, 0 ≤ coalitionSum y S := by
      intro S hS
      have h := hy (Sum.inr (Sum.inl ⟨S, hS⟩))
      simp only [Dmat, dvec, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
        Finset.sum_neg_distrib, neg_nonpos] at h
      simpa [coalitionSum_eq_dotProduct_charVec] using h
    have hy_pos : 0 < coalitionSum y S₀ := by
      have h := hy (Sum.inr (Sum.inr ()))
      simp only [Dmat, dvec, Matrix.mulVec, dotProduct, Matrix.of_apply, neg_mul,
        Finset.sum_neg_distrib] at h
      rw [← coalitionSum_eq_dotProduct_charVec] at h
      linarith
    obtain ⟨z, hzmem, hzlt⟩ := exists_lexLT_of_improving_dir hu hx hyN hS₀ hy_nonneg hy_pos
    exact not_lexLT_of_lexLE ((mem_uPrenucleolus_iff.mp hxpren).2 z hzmem) hzlt
  obtain ⟨dual, hdual_nonneg, hdual_eq, hdual_dot⟩ :=
    ((Dmat.xor_exists_mulVec_le dvec).resolve_left fun h ↦ hno h.1).1
  let a : ℝ := dual (Sum.inl true)
  let b : ℝ := dual (Sum.inl false)
  let c₀ : ℝ := dual (Sum.inr (Sum.inr ()))
  have hc₀_pos : 0 < c₀ := by
    have h := hdual_dot
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_unique, dvec,
      mul_zero, add_zero, zero_add, Finset.sum_const_zero, mul_neg, mul_one] at h
    dsimp only [c₀]
    change 0 < dual (Sum.inr (Sum.inr default))
    linarith
  let w₀ : Finset N → ℝ := fun S ↦
    (if h : S ∈ 𝒟 then dual (Sum.inr (Sum.inl ⟨S, h⟩)) else 0) + (if S = S₀ then c₀ else 0)
  have hw₀_nonneg : ∀ S ∈ 𝒟, 0 ≤ w₀ S := fun S hS ↦ by
    have hnn : 0 ≤ dual (Sum.inr (Sum.inl ⟨S, hS⟩)) := hdual_nonneg _
    dsimp only [w₀]
    split_ifs <;> linarith [hnn, hc₀_pos]
  have hw₀_pos : 0 < w₀ S₀ := by
    have hnn : 0 ≤ dual (Sum.inr (Sum.inl ⟨S₀, hS₀⟩)) := hdual_nonneg _
    dsimp only [w₀]
    split_ifs
    all_goals first | linarith | contradiction
  have hw₀_sum : ∑ S ∈ 𝒟, w₀ S • charVec S = (a - b) • charVec Finset.univ := by
    ext i
    have hi := congrFun hdual_eq i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_unique, Dmat, neg_mul,
      Pi.zero_apply, Finset.sum_neg_distrib] at hi
    have hsum1 : ∑ S ∈ 𝒟, (if h : S ∈ 𝒟 then dual (Sum.inr (Sum.inl ⟨S, h⟩)) else 0) *
        charVec S i = ∑ S : ↥𝒟, charVec S.1 i * dual (Sum.inr (Sum.inl S)) := by
      rw [← Finset.sum_coe_sort 𝒟 (fun S ↦
        (if h : S ∈ 𝒟 then dual (Sum.inr (Sum.inl ⟨S, h⟩)) else 0) * charVec S i)]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      split_ifs with h
      · exact mul_comm _ _
      · exact False.elim (h S.2)
    have hsum2 : ∑ S ∈ 𝒟, (if S = S₀ then c₀ else 0) * charVec S i = c₀ * charVec S₀ i := by
      have hite : ∀ S ∈ 𝒟, (if S = S₀ then c₀ else 0) * charVec S i =
          if S = S₀ then c₀ * charVec S₀ i else 0 := fun S _ ↦ by
        split_ifs with h
        · rw [h]
        · rw [zero_mul]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' 𝒟 S₀ (fun _ ↦ c₀ * charVec S₀ i),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hS₀)]
    have ha : charVec Finset.univ i * dual (Sum.inl true) = a * charVec Finset.univ i :=
      mul_comm _ _
    have hb : charVec Finset.univ i * dual (Sum.inl false) = b * charVec Finset.univ i :=
      mul_comm _ _
    have hc : charVec S₀ i * dual (Sum.inr (Sum.inr default)) = c₀ * charVec S₀ i :=
      mul_comm _ _
    rw [ha, hb, hc] at hi
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w₀, add_mul, Finset.sum_add_distrib,
      hsum1, hsum2]
    linarith [hi]
  have hab_pos : 0 < a - b := by
    have hS₀_ne : S₀.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mem_nontrivialCoalitions_iff.mp
        (upperLevelCoalitions_subset 𝒜 v u α x hS₀)).2.1
    obtain ⟨i, hiS₀⟩ := hS₀_ne
    have hterm_nonneg : ∀ S ∈ 𝒟, 0 ≤ w₀ S * charVec S i := fun S hS ↦ by
      refine mul_nonneg (hw₀_nonneg S hS) ?_
      simp only [charVec_apply]
      split_ifs <;> norm_num
    have hle_sum : w₀ S₀ * charVec S₀ i ≤ ∑ S ∈ 𝒟, w₀ S * charVec S i :=
      Finset.single_le_sum hterm_nonneg hS₀
    have hsum_i := congrFun hw₀_sum i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum_i
    have huniv_i : charVec Finset.univ i = 1 := by simp [charVec_apply]
    have hS₀_i : charVec S₀ i = 1 := by simp [charVec_apply, hiS₀]
    rw [huniv_i, mul_one] at hsum_i
    rw [hS₀_i, mul_one, hsum_i] at hle_sum
    linarith
  refine ⟨fun S ↦ (a - b)⁻¹ * w₀ S, fun S hS ↦ mul_nonneg (inv_pos.mpr hab_pos).le
    (hw₀_nonneg S hS), mul_pos (inv_pos.mpr hab_pos) hw₀_pos, ?_⟩
  have hpull : ∑ S ∈ 𝒟, ((a - b)⁻¹ * w₀ S) • charVec S =
      (a - b)⁻¹ • ∑ S ∈ 𝒟, w₀ S • charVec S := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [smul_smul]
  rw [hpull, hw₀_sum, smul_smul, inv_mul_cancel₀ hab_pos.ne', one_smul]

/-- **Generalized Kohlberg's Theorem** (`\label{th:Kohlberg}`).
A preimputation `x ∈ I*(v)` belongs to `uPrenucleolus 𝒜 v u` if and only if every nonempty upper
level coalition set `upperLevelCoalitions 𝒜 v u α x` is a balanced coalition system. -/
theorem mem_uPrenucleolus_iff_kohlberg {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u) {x : N → ℝ} (hx : x ∈ preimputations v) :
    x ∈ uPrenucleolus 𝒜 v u ↔
      ∀ α : ℝ, (upperLevelCoalitions 𝒜 v u α x).Nonempty →
        IsBalancedSystem (upperLevelCoalitions 𝒜 v u α x) := by
  constructor
  · intro hxpren α h𝒟ne
    let 𝒟 := upperLevelCoalitions 𝒜 v u α x
    have hw_ex : ∀ S₀ : Finset N, ∃ w : Finset N → ℝ, (∀ S ∈ 𝒟, 0 ≤ w S) ∧
        (S₀ ∈ 𝒟 → 0 < w S₀ ∧ ∑ S ∈ 𝒟, w S • charVec S = charVec Finset.univ) := by
      intro S₀
      by_cases hS₀ : S₀ ∈ 𝒟
      · obtain ⟨w, hw1, hw2, hw3⟩ := exists_nonneg_balancing_pos_at hu hx hxpren hS₀
        exact ⟨w, hw1, fun _ ↦ ⟨hw2, hw3⟩⟩
      · exact ⟨0, fun _ _ ↦ le_rfl, fun h ↦ False.elim (hS₀ h)⟩
    choose w hw_nonneg hw_pos using hw_ex
    let lam : Finset N → ℝ := fun S ↦ (𝒟.card : ℝ)⁻¹ * ∑ S₀ ∈ 𝒟, w S₀ S
    have hcard_pos : (0 : ℝ) < (𝒟.card : ℝ) := by
      exact_mod_cast h𝒟ne.card_pos
    rw [isBalancedSystem_iff]
    refine ⟨lam, isBalancingWeights_iff.mpr ⟨fun S hS ↦ ?_, ?_⟩⟩
    · refine mul_pos (inv_pos.mpr hcard_pos) ?_
      have hposS : 0 < w S S := (hw_pos S hS).1
      have hle : w S S ≤ ∑ S₀ ∈ 𝒟, w S₀ S :=
        Finset.single_le_sum (fun S₀ _ ↦ hw_nonneg S₀ S hS) hS
      linarith
    · have hswap : ∑ S ∈ 𝒟, lam S • charVec S =
          (𝒟.card : ℝ)⁻¹ • ∑ S₀ ∈ 𝒟, ∑ S ∈ 𝒟, w S₀ S • charVec S := by
        calc ∑ S ∈ 𝒟, ((𝒟.card : ℝ)⁻¹ * ∑ S₀ ∈ 𝒟, w S₀ S) • charVec S
            = (𝒟.card : ℝ)⁻¹ • ∑ S ∈ 𝒟, (∑ S₀ ∈ 𝒟, w S₀ S) • charVec S := by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun S _ ↦ ?_
                rw [smul_smul]
          _ = (𝒟.card : ℝ)⁻¹ • ∑ S ∈ 𝒟, ∑ S₀ ∈ 𝒟, w S₀ S • charVec S := by
                congr 1
                refine Finset.sum_congr rfl fun S _ ↦ ?_
                rw [Finset.sum_smul]
          _ = (𝒟.card : ℝ)⁻¹ • ∑ S₀ ∈ 𝒟, ∑ S ∈ 𝒟, w S₀ S • charVec S := by
                rw [Finset.sum_comm]
      rw [hswap]
      have hconst : ∑ S₀ ∈ 𝒟, ∑ S ∈ 𝒟, w S₀ S • charVec S =
          ∑ _S₀ ∈ 𝒟, charVec Finset.univ :=
        Finset.sum_congr rfl fun S₀ hS₀ ↦ (hw_pos S₀ hS₀).2
      rw [hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hcard_pos.ne', one_smul]
  · intro hbal
    rw [mem_uPrenucleolus_iff]
    refine ⟨hx, fun y hy ↦ ?_⟩
    by_contra hnot
    have hyx : lexLE (uExcessVec 𝒜 v u y) (uExcessVec 𝒜 v u x) :=
      (lexLE_total _ _).resolve_left hnot
    have hnotlt : ¬ lexLT (uExcessVec 𝒜 v u x) (uExcessVec 𝒜 v u y) := not_lexLT_of_lexLE hyx
    let z : N → ℝ := y - x
    have hzN : coalitionSum z Finset.univ = 0 := by
      rw [coalitionSum_sub, mem_preimputations_iff.mp hy, mem_preimputations_iff.mp hx, sub_self]
    have hexcess_z (S : Finset N) : excess v S y = excess v S x - coalitionSum z S := by
      simp only [excess_apply, z, coalitionSum_sub]
      ring
    let D : Finset (Finset N) := (nontrivialCoalitions 𝒜).filter fun S ↦ coalitionSum z S ≠ 0
    have hDne : D.Nonempty := by
      by_contra hDempty
      rw [Finset.not_nonempty_iff_eq_empty] at hDempty
      have hz_all : ∀ S ∈ nontrivialCoalitions 𝒜, uExcess v u S x = uExcess v u S y := by
        intro S hS
        have hz0 : coalitionSum z S = 0 := by
          by_contra hne
          have hmem : S ∈ D := Finset.mem_filter.mpr ⟨hS, hne⟩
          rw [hDempty] at hmem
          exact Finset.notMem_empty S hmem
        rw [uExcess_apply, uExcess_apply, hexcess_z S, hz0, sub_zero]
      have heq_vec : uExcessVec 𝒜 v u x = uExcessVec 𝒜 v u y := by
        rw [uExcessVec_eq_iff_card]
        intro t
        congr 1
        refine Finset.filter_congr fun S hS ↦ ?_
        rw [hz_all S hS]
      exact hnot (heq_vec ▸ lexLE_refl _)
    let α : ℝ := D.sup' hDne fun S ↦ uExcess v u S x
    obtain ⟨S₀, hS₀D, hS₀_eq⟩ := Finset.exists_mem_eq_sup' hDne fun S ↦ uExcess v u S x
    have hS₀A : S₀ ∈ nontrivialCoalitions 𝒜 := (Finset.mem_filter.mp hS₀D).1
    have hS₀z : coalitionSum z S₀ ≠ 0 := (Finset.mem_filter.mp hS₀D).2
    let 𝒟 := upperLevelCoalitions 𝒜 v u α x
    have hS₀𝒟 : S₀ ∈ 𝒟 := mem_upperLevelCoalitions_iff.mpr ⟨hS₀A, hS₀_eq.symm.ge⟩
    obtain ⟨lam, hlam⟩ := isBalancedSystem_iff.mp (hbal α ⟨S₀, hS₀𝒟⟩)
    obtain ⟨hlam_pos, hlam_sum⟩ := isBalancingWeights_iff.mp hlam
    have hz_above : ∀ S ∈ nontrivialCoalitions 𝒜, α < uExcess v u S x → coalitionSum z S = 0 := by
      intro S hSA hlt
      by_contra hne
      have hle : uExcess v u S x ≤ α :=
        Finset.le_sup' (fun T ↦ uExcess v u T x) (Finset.mem_filter.mpr ⟨hSA, hne⟩)
      linarith
    have hu_above : ∀ S ∈ nontrivialCoalitions 𝒜, α < uExcess v u S x →
        uExcess v u S y = uExcess v u S x := by
      intro S hSA hlt
      rw [uExcess_apply, uExcess_apply, hexcess_z S, hz_above S hSA hlt, sub_zero]
    have hz_nonneg : ∀ S ∈ 𝒟, 0 ≤ coalitionSum z S := by
      intro S hS𝒟
      by_contra hlt
      rw [not_le] at hlt
      have hSA : S ∈ nontrivialCoalitions 𝒜 := (mem_upperLevelCoalitions_iff.mp hS𝒟).1
      have hS_ge : α ≤ uExcess v u S x := (mem_upperLevelCoalitions_iff.mp hS𝒟).2
      have hS_le : uExcess v u S x ≤ α := by
        by_contra hgt
        rw [not_le] at hgt
        exact hlt.ne (hz_above S hSA hgt)
      have hS_ylt : α < uExcess v u S y := by
        have hxy : excess v S x < excess v S y := by
          rw [hexcess_z S]
          linarith
        have hu_lt := hu.strictMono hSA hxy
        simp only [uExcess_apply] at hS_ge ⊢
        linarith
      let L : Finset (Finset N) := (nontrivialCoalitions 𝒜).filter fun T ↦
        α < uExcess v u T y ∧ uExcess v u T x ≤ α
      have hSL : S ∈ L := Finset.mem_filter.mpr ⟨hSA, hS_ylt, hS_le⟩
      have hLne : L.Nonempty := ⟨S, hSL⟩
      let M : ℝ := L.sup' hLne fun T ↦ uExcess v u T y
      obtain ⟨Sₘ, hSₘL, hSₘ_eq⟩ := Finset.exists_mem_eq_sup' hLne fun T ↦ uExcess v u T y
      have hSₘA : Sₘ ∈ nontrivialCoalitions 𝒜 := (Finset.mem_filter.mp hSₘL).1
      have hSₘ_y : α < uExcess v u Sₘ y := (Finset.mem_filter.mp hSₘL).2.1
      have hSₘ_x : uExcess v u Sₘ x ≤ α := (Finset.mem_filter.mp hSₘL).2.2
      have hα_lt_M : α < M := lt_of_lt_of_eq hSₘ_y hSₘ_eq.symm
      apply hnotlt
      rw [uExcessVec_lexLT_iff_card]
      refine ⟨M, fun r hr ↦ ?_, ?_⟩
      · have hfilt : ((nontrivialCoalitions 𝒜).filter fun T ↦ r ≤ uExcess v u T x) =
            (nontrivialCoalitions 𝒜).filter fun T ↦ r ≤ uExcess v u T y := by
          ext T
          simp only [Finset.mem_filter]
          refine and_congr_right fun hTA ↦ ?_
          by_cases hTα : α < uExcess v u T x
          · rw [hu_above T hTA hTα]
          · rw [not_lt] at hTα
            have h1 : ¬ r ≤ uExcess v u T x := by linarith
            have h2 : ¬ r ≤ uExcess v u T y := by
              intro hry
              have hTL : T ∈ L := Finset.mem_filter.mpr ⟨hTA, by linarith, hTα⟩
              have hleM : uExcess v u T y ≤ M := Finset.le_sup' (fun R ↦ uExcess v u R y) hTL
              linarith
            exact iff_of_false h1 h2
        rw [hfilt]
      · refine Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨fun T hT ↦ ?_, fun heq ↦ ?_⟩)
        · simp only [Finset.mem_filter] at hT ⊢
          have hTα : α < uExcess v u T x := hα_lt_M.trans_le hT.2
          exact ⟨hT.1, (hu_above T hT.1 hTα).symm ▸ hT.2⟩
        · have hSₘ_rhs : Sₘ ∈ (nontrivialCoalitions 𝒜).filter fun T ↦ M ≤ uExcess v u T y :=
            Finset.mem_filter.mpr ⟨hSₘA, hSₘ_eq.symm.ge⟩
          rw [← heq, Finset.mem_filter] at hSₘ_rhs
          linarith [hSₘ_rhs.2]
    have hsum0 : ∑ S ∈ 𝒟, lam S * coalitionSum z S = 0 := by
      calc ∑ S ∈ 𝒟, lam S * coalitionSum z S
          = ∑ S ∈ 𝒟, lam S * ∑ i : N, charVec S i * z i :=
              Finset.sum_congr rfl fun S _ ↦ by rw [coalitionSum_eq_dotProduct_charVec]
        _ = ∑ S ∈ 𝒟, ∑ i : N, (lam S * charVec S i) * z i := by
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
        _ = ∑ i : N, (∑ S ∈ 𝒟, lam S * charVec S i) * z i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul]
        _ = ∑ i : N, charVec Finset.univ i * z i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hi := congrFun hlam_sum i
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
              rw [hi]
        _ = coalitionSum z Finset.univ := (coalitionSum_eq_dotProduct_charVec z Finset.univ).symm
        _ = 0 := hzN
    have hterm0 : lam S₀ * coalitionSum z S₀ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun S hS ↦
        mul_nonneg (hlam_pos S hS).le (hz_nonneg S hS)).mp hsum0 S₀ hS₀𝒟
    rcases mul_eq_zero.mp hterm0 with hlam0 | hz0
    · exact (hlam_pos S₀ hS₀𝒟).ne' hlam0
    · exact hS₀z hz0

/-- **Classical Kohlberg's Theorem.**
A preimputation `x ∈ I*(v)` belongs to the classical prenucleolus if and only if for every
`α : ℝ`, the upper level coalition set `{S ∈ 𝒫*(N) | α ≤ e_v(S, x)}` is either empty or
balanced. -/
theorem mem_prenucleolus_iff_kohlberg {v : Finset N → ℝ} {x : N → ℝ}
    (hx : x ∈ preimputations v) :
    x ∈ prenucleolus (Finset.univ : Finset (Finset N)) v ↔
      ∀ α : ℝ,
        ((nontrivialCoalitions (Finset.univ : Finset (Finset N))).filter
          fun S ↦ α ≤ excess v S x).Nonempty →
        IsBalancedSystem
          ((nontrivialCoalitions (Finset.univ : Finset (Finset N))).filter
            fun S ↦ α ≤ excess v S x) := by
  rw [prenucleolus_def, ← idUtility_def, mem_uPrenucleolus_iff_kohlberg
    (idUtility_isUtilityFn (Finset.univ : Finset (Finset N))) hx]
  have heq : ∀ α : ℝ,
      upperLevelCoalitions (Finset.univ : Finset (Finset N)) v idUtility α x =
        (nontrivialCoalitions (Finset.univ : Finset (Finset N))).filter
          fun S ↦ α ≤ excess v S x := by
    intro α
    ext S
    simp
  simp only [heq]

/-- **Necessary condition for nonempty `u`-prenucleolus** (`\label{th:Katsev1}`).
If `𝒜*` is nonempty and `uPrenucleolus 𝒜 v u` is nonempty, then `𝒜*` is a balanced coalition
system. -/
theorem isBalancedSystem_of_uPrenucleolus_nonempty {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty) (hu : IsUtilityFn 𝒜 u)
    (hne : (uPrenucleolus 𝒜 v u).Nonempty) :
    IsBalancedSystem (nontrivialCoalitions 𝒜) := by
  obtain ⟨x, hxpren⟩ := hne
  have hx : x ∈ preimputations v := (mem_uPrenucleolus_iff.mp hxpren).1
  let α : ℝ := (nontrivialCoalitions 𝒜).inf' h𝒜ne fun S ↦ uExcess v u S x
  have h𝒟eq : upperLevelCoalitions 𝒜 v u α x = nontrivialCoalitions 𝒜 := by
    ext S
    simp only [mem_upperLevelCoalitions_iff, and_iff_left_iff_imp]
    intro hS
    exact Finset.inf'_le (fun T ↦ uExcess v u T x) hS
  have hbal := (mem_uPrenucleolus_iff_kohlberg hu hx).mp hxpren α (h𝒟eq ▸ h𝒜ne)
  rwa [h𝒟eq] at hbal

end KohlbergTheorem

section InvarianceResults

variable {N : Type*} [Fintype N] [DecidableEq N]

private lemma uPrenucleolus_subset_of_order_equiv {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u₁ u₂ : Finset N → ℝ → ℝ} (hu₁ : IsUtilityFn 𝒜 u₁) (hu₂ : IsUtilityFn 𝒜 u₂)
    (hord : ∀ S ∈ nontrivialCoalitions 𝒜, ∀ T ∈ nontrivialCoalitions 𝒜,
      ∀ x ∈ preimputations v,
        u₁ S (excess v S x) ≤ u₁ T (excess v T x) ↔
          u₂ S (excess v S x) ≤ u₂ T (excess v T x)) :
    uPrenucleolus 𝒜 v u₁ ⊆ uPrenucleolus 𝒜 v u₂ := by
  intro x hx₁
  have hx : x ∈ preimputations v := (mem_uPrenucleolus_iff.mp hx₁).1
  rw [mem_uPrenucleolus_iff_kohlberg hu₂ hx]
  intro α h𝒟₂ne
  let 𝒟₂ := upperLevelCoalitions 𝒜 v u₂ α x
  obtain ⟨Sₘ, hSₘ𝒟₂, hSₘ_eq⟩ := Finset.exists_mem_eq_inf' h𝒟₂ne fun S ↦ uExcess v u₂ S x
  have hSₘA : Sₘ ∈ nontrivialCoalitions 𝒜 := (mem_upperLevelCoalitions_iff.mp hSₘ𝒟₂).1
  have hα_le_Sₘ : α ≤ uExcess v u₂ Sₘ x := (mem_upperLevelCoalitions_iff.mp hSₘ𝒟₂).2
  have hSₘ_min : ∀ T ∈ 𝒟₂, uExcess v u₂ Sₘ x ≤ uExcess v u₂ T x := by
    intro T hT
    rw [← hSₘ_eq]
    exact Finset.inf'_le (fun R ↦ uExcess v u₂ R x) hT
  let β : ℝ := uExcess v u₁ Sₘ x
  have heq : upperLevelCoalitions 𝒜 v u₁ β x = 𝒟₂ := by
    ext T
    simp only [mem_upperLevelCoalitions_iff, 𝒟₂]
    constructor
    · rintro ⟨hTA, hβT⟩
      simp only [β, uExcess_apply] at hβT
      have h₂ : uExcess v u₂ Sₘ x ≤ uExcess v u₂ T x := by
        simpa only [uExcess_apply] using (hord Sₘ hSₘA T hTA x hx).mp hβT
      exact ⟨hTA, hα_le_Sₘ.trans h₂⟩
    · rintro ⟨hTA, hαT⟩
      have h₂ : uExcess v u₂ Sₘ x ≤ uExcess v u₂ T x :=
        hSₘ_min T (mem_upperLevelCoalitions_iff.mpr ⟨hTA, hαT⟩)
      simp only [uExcess_apply] at h₂
      exact ⟨hTA, by simpa only [β, uExcess_apply] using (hord Sₘ hSₘA T hTA x hx).mpr h₂⟩
  have h𝒟₁ne : (upperLevelCoalitions 𝒜 v u₁ β x).Nonempty := heq ▸ h𝒟₂ne
  have hbal := (mem_uPrenucleolus_iff_kohlberg hu₁ hx).mp hx₁ β h𝒟₁ne
  rwa [heq] at hbal

/-- **Order-equivalence invariance of the `u`-prenucleolus** (`\label{lemma:invariance:prenuc}`).
If `u₁` and `u₂` induce the same coalitional excess order at every preimputation `x ∈ I*(v)`,
then `uPrenucleolus 𝒜 v u₁ = uPrenucleolus 𝒜 v u₂`. -/
theorem uPrenucleolus_eq_of_order_equiv {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u₁ u₂ : Finset N → ℝ → ℝ} (hu₁ : IsUtilityFn 𝒜 u₁) (hu₂ : IsUtilityFn 𝒜 u₂)
    (hord : ∀ S ∈ nontrivialCoalitions 𝒜, ∀ T ∈ nontrivialCoalitions 𝒜,
      ∀ x ∈ preimputations v,
        u₁ S (excess v S x) ≤ u₁ T (excess v T x) ↔
          u₂ S (excess v S x) ≤ u₂ T (excess v T x)) :
    uPrenucleolus 𝒜 v u₁ = uPrenucleolus 𝒜 v u₂ :=
  Set.Subset.antisymm
    (uPrenucleolus_subset_of_order_equiv hu₁ hu₂ hord)
    (uPrenucleolus_subset_of_order_equiv hu₂ hu₁ fun S hS T hT x hx ↦
      (hord S hS T hT x hx).symm)

/-- **Common utility invariance of the `u`-prenucleolus.**
If all nontrivial coalitions share the same utility function `u S = u T`, then
`uPrenucleolus 𝒜 v u = prenucleolus 𝒜 v`. -/
theorem uPrenucleolus_eq_prenucleolus_of_common_fn {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hcommon : ∀ S ∈ nontrivialCoalitions 𝒜, ∀ T ∈ nontrivialCoalitions 𝒜, u S = u T) :
    uPrenucleolus 𝒜 v u = prenucleolus 𝒜 v := by
  rw [prenucleolus_def, ← idUtility_def]
  refine uPrenucleolus_eq_of_order_equiv hu (idUtility_isUtilityFn 𝒜) fun S hS T hT x _ ↦ ?_
  rw [hcommon S hS T hT]
  simpa only [idUtility_apply] using (hu.strictMono hT).le_iff_le

/-- **Sign-equivalence invariance of the `u`-core** (`\label{lemma:invariance:core}`).
If `u₁` and `u₂` preserve nonpositivity of excesses on `𝒜*` at every preimputation `x ∈ I*(v)`,
then `uCore 𝒜 v u₁ = uCore 𝒜 v u₂`. -/
theorem uCore_eq_of_nonpos_iff {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u₁ u₂ : Finset N → ℝ → ℝ}
    (hiff : ∀ S ∈ nontrivialCoalitions 𝒜, ∀ x ∈ preimputations v,
      u₁ S (excess v S x) ≤ 0 ↔ u₂ S (excess v S x) ≤ 0) :
    uCore 𝒜 v u₁ = uCore 𝒜 v u₂ := by
  ext x
  simp only [mem_uCore_iff, uExcess_apply]
  exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, fun S hS ↦ (hiff S hS x hx).mp (h S hS)⟩,
    fun ⟨hx, h⟩ ↦ ⟨hx, fun S hS ↦ (hiff S hS x hx).mpr (h S hS)⟩⟩

/-- **Classical core invariance when `u_S(0) = 0`.**
If `u S 0 = 0` for all `S ∈ 𝒜*`, then the `u`-core coincides with the classical core
`uCore 𝒜 v idUtility`. -/
theorem uCore_eq_classical_of_map_zero {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hzero : ∀ S ∈ nontrivialCoalitions 𝒜, u S 0 = 0) :
    uCore 𝒜 v u = uCore 𝒜 v idUtility := by
  refine uCore_eq_of_nonpos_iff fun S hS x _ ↦ ?_
  calc u S (excess v S x) ≤ 0
      ↔ u S (excess v S x) ≤ u S 0 := by rw [hzero S hS]
    _ ↔ excess v S x ≤ 0 := (hu.strictMono hS).le_iff_le
    _ ↔ idUtility S (excess v S x) ≤ 0 := by simp

/-- **Classical balancedness equivalence when `u_S(0) = 0`.**
If `u S 0 = 0` for all `S ∈ 𝒜*`, then `v` is `u`-balanced if and only if it is classically
balanced (`IsUBalanced 𝒜 v idUtility`). -/
theorem isUBalanced_iff_classical_of_map_zero {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hzero : ∀ S ∈ nontrivialCoalitions 𝒜, u S 0 = 0) :
    IsUBalanced 𝒜 v u ↔ IsUBalanced 𝒜 v idUtility := by
  simp only [isUBalanced_def]
  have h0u : (0 : ℝ) ∈ utilityRange 𝒜 u := by
    by_cases h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty
    · obtain ⟨S₀, hS₀⟩ := h𝒜ne
      simpa [hzero S₀ hS₀] using u_mem_utilityRange hu hS₀ 0
    · rw [Finset.not_nonempty_iff_eq_empty] at h𝒜ne
      simp [utilityRange_def, h𝒜ne]
  have h0id : (0 : ℝ) ∈ utilityRange 𝒜 (idUtility (N := N)) := by
    by_cases h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty
    · obtain ⟨S₀, hS₀⟩ := h𝒜ne
      simpa using u_mem_utilityRange (idUtility_isUtilityFn 𝒜) hS₀ 0
    · rw [Finset.not_nonempty_iff_eq_empty] at h𝒜ne
      simp [utilityRange_def, h𝒜ne]
  have hnot_u : ¬ utilityRange 𝒜 u ⊆ Set.Iio 0 := fun hsub ↦ lt_irrefl (0 : ℝ) (hsub h0u)
  have hnot_id : ¬ utilityRange 𝒜 (idUtility (N := N)) ⊆ Set.Iio 0 :=
    fun hsub ↦ lt_irrefl (0 : ℝ) (hsub h0id)
  simp only [hnot_u, hnot_id, h0u, h0id, false_or, true_and]
  refine forall₂_congr fun ℬ lam ↦ imp_congr_right fun hℬsub ↦ imp_congr_right fun _ ↦ ?_
  have hsum : ∑ S ∈ ℬ.erase Finset.univ, lam S * (v S - uInv u S 0) =
      ∑ S ∈ ℬ.erase Finset.univ, lam S * (v S - uInv (idUtility (N := N)) S 0) := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSA : S ∈ nontrivialCoalitions 𝒜 := by
      have hmem := hℬsub (Finset.erase_subset _ _ hS)
      rcases Finset.mem_insert.mp hmem with rfl | hSA
      · exact False.elim ((Finset.mem_erase.mp hS).1 rfl)
      · exact hSA
    have hu0 : uInv u S 0 = 0 := by
      simpa [hzero S hSA] using uInv_u hu hSA 0
    have hid0 : uInv (idUtility (N := N)) S 0 = 0 := by
      simpa using uInv_u (idUtility_isUtilityFn 𝒜) hSA 0
    rw [hu0, hid0]
  rw [hsum]

end InvarianceResults

end Papers.arxiv_2407_15372
