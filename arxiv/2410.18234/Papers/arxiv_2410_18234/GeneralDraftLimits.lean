module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Khisti, M. Reza Ebrahimi, Hassan
   Dbouk, Arash Behboodi, Roland Memisevic, Christos Louizos, "Multi-Draft Speculative Sampling:
   Canonical Decomposition and Theoretical Limits", arXiv:2410.18234 (v1),
   https://arxiv.org/abs/2410.18234. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.BipartiteCoupling
public import Papers.arxiv_2410_18234.CanonicalDecomposition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# General Multi-Draft Optimal Acceptance Limits (`arXiv:2410.18234v1`)

This module establishes the unconditional bipartite-coupling duality characterization and exact
subset-minimization formulas for optimal multi-draft speculative sampling across all `K ≥ 1` drafts,
resolving the general-`K` conjecture posed in Remark `\ref{rem:conj2}` of Ashish Khisti, M. Reza
Ebrahimi, Hassan Dbouk, Arash Behboodi, Roland Memisevic, and Christos Louizos, *Multi-Draft
Speculative Sampling: Canonical Decomposition and Theoretical Limits* (`arXiv:2410.18234v1`), as
well as its extensions to arbitrary joint and independent heterogeneous draft models (Remark
`\ref{rem:thm1_gen}`):

1. **Slack-augmented bipartite coupling equivalence**: for every `K ≥ 1` and threshold `t ≤ 1`,
   existence of an importance-weighted kernel `β` with `importanceAcceptProb pJoint q β ≥ t` is
   equivalent to existence of an edge-supported coupling (`TauCeti.IsEdgeSupportedCoupling`)
   between `(pJoint, 1 - t)` and `(q, 1 - t)`, which by weighted Hall duality
   (`TauCeti.exists_isEdgeSupportedCoupling_iff`) reduces to the `2^|Ω|` subset inequalities
   `t ≤ ∑_{s ∈ S} q(s) + 1 - Pr(X_1, ..., X_K ∈ S)`.
2. **General joint-draft optimal acceptance and unit-acceptance criterion**: exact closed-form
   subset minimum `optimalAcceptProb_joint_eq_inf_subset` and necessary and sufficient condition
   `optimalAcceptProb_joint_eq_one_iff` for unit acceptance under any joint `K`-draft distribution.
3. **Heterogeneous and i.i.d. product specializations**: exact factorization
   `sum_nonIidProductDraftDist_filter_eq_prod` for `nonIidProductDraftDist`, yielding closed-form
   acceptance limits and unit-acceptance criteria for both independent non-identical drafts and
   i.i.d. drafts (`generalDrafts_optimalAcceptProb_eq_inf_sub_pow` and
   `generalDrafts_unitAccept_iff_forall_subset`, resolving Remark `\ref{rem:conj2}` for all
   `K ≥ 1`), together with monotonicity in `K` (`optimalAcceptProb_iid_mono`).
4. **Nontrivial witnesses**: a binary three-draft witness
   (`exists_nontrivial_threeDraft_unitAccept`) where `K = 3` achieves unit acceptance while `K = 2`
   achieves `7/8 < 1`, and a ternary two-draft witness
   (`exists_nontrivial_twoDraft_acceptProb_lt_one`) achieving `13/18 < 1`.

## Main declarations

* `Papers.«arxiv-2410.18234».exists_importanceAcceptProb_ge_iff`,
  `Papers.«arxiv-2410.18234».optimalAcceptProb_joint_eq_inf_subset`,
  `Papers.«arxiv-2410.18234».optimalAcceptProb_joint_eq_one_iff`.
* `Papers.«arxiv-2410.18234».sum_nonIidProductDraftDist_filter_eq_prod`,
  `Papers.«arxiv-2410.18234».optimalAcceptProb_nonIid_eq_inf_subset`,
  `Papers.«arxiv-2410.18234».optimalAcceptProb_nonIid_eq_one_iff`.
* `Papers.«arxiv-2410.18234».generalDrafts_optimalAcceptProb_eq_inf_sub_pow`,
  `Papers.«arxiv-2410.18234».generalDrafts_unitAccept_iff_forall_subset`,
  `Papers.«arxiv-2410.18234».optimalAcceptProb_iid_mono`.
* `Papers.«arxiv-2410.18234».exists_nontrivial_threeDraft_unitAccept`,
  `Papers.«arxiv-2410.18234».exists_nontrivial_twoDraft_acceptProb_lt_one`.

## Source correspondence

* `iclr2025.tex` (`\label{rem:conj2}`, Eq. `\eqref{eq:opt_old}`,
  lines 298--305, and `\label{rem:thm1_gen}`, lines 224--231): general `K ≥ 1` optimal acceptance
  formula, unit-acceptance condition, and joint / heterogeneous draft extensions.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2410_18234

open ProbabilityTheory

/-! ### Bipartite coupling characterization for general joint drafts (`K ≥ 1`) -/

section BipartiteCharacterization

private def draftSlackRel {Ω : Type*} [DecidableEq Ω] (K : ℕ) :
    (Fin K → Ω) ⊕ Unit → Ω ⊕ Unit → Prop
  | Sum.inl x, Sum.inl y => y ∈ Finset.univ.image x
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => True
  | Sum.inr _, Sum.inr _ => True

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

private lemma exists_coupling_of_importanceAcceptProb_ge {K : ℕ}
    {pJoint : (Fin K → Ω) → ℝ} (hp : IsProbDist pJoint) {q : Ω → ℝ} (hq : IsProbDist q)
    {t : ℝ} {β : (Fin K → Ω) → Ω → ℝ} (hβ : IsImportanceWeightedKernel β)
    (ht : t ≤ importanceAcceptProb pJoint q β) :
    ∃ F : (Fin K → Ω) ⊕ Unit → Ω ⊕ Unit → ℝ,
      TauCeti.IsEdgeSupportedCoupling (draftSlackRel K)
        (Sum.elim pJoint (fun _ ↦ 1 - t)) (Sum.elim q (fun _ ↦ 1 - t)) F := by
  rcases (isImportanceWeightedKernel_iff β).mp hβ with ⟨hβ_sel, hβ_supp⟩
  have hpI := isProbDist_importanceMarginal hp hβ_sel
  rw [isSelectionKernel_iff] at hβ_sel
  let pI : Ω → ℝ := importanceMarginal pJoint β
  let m : Ω → ℝ := fun y ↦ min (q y) (pI y)
  have hm_nonneg : ∀ y, 0 ≤ m y := fun y ↦ le_min (hq.nonneg y) (hpI.nonneg y)
  have hm_le_q : ∀ y, m y ≤ q y := fun y ↦ min_le_left _ _
  have hm_le_pI : ∀ y, m y ≤ pI y := fun y ↦ min_le_right _ _
  let θ : Ω → ℝ := fun y ↦ if pI y = 0 then 1 else m y / pI y
  have hθ_nonneg : ∀ y, 0 ≤ θ y := fun y ↦ by
    dsimp only [θ]
    split_ifs
    · exact zero_le_one
    · exact div_nonneg (hm_nonneg y) (hpI.nonneg y)
  have hθ_le_one : ∀ y, θ y ≤ 1 := fun y ↦ by
    dsimp only [θ]
    split_ifs with hp0
    · exact le_rfl
    · exact (div_le_one (lt_of_le_of_ne (hpI.nonneg y) (Ne.symm hp0))).2 (hm_le_pI y)
  have hpI_mul_θ : ∀ y, pI y * θ y = m y := fun y ↦ by
    dsimp only [θ]
    split_ifs with hp0
    · have hm0 : m y = 0 := le_antisymm ((hm_le_pI y).trans_eq hp0) (hm_nonneg y)
      rw [hp0, zero_mul, hm0]
    · exact mul_div_cancel₀ _ hp0
  let F : (Fin K → Ω) ⊕ Unit → Ω ⊕ Unit → ℝ
    | Sum.inl x, Sum.inl y => pJoint x * β x y * θ y
    | Sum.inl x, Sum.inr _ => pJoint x - ∑ y : Ω, pJoint x * β x y * θ y
    | Sum.inr _, Sum.inl y => q y - m y
    | Sum.inr _, Sum.inr _ => (∑ y : Ω, m y) - t
  refine ⟨F, (TauCeti.isEdgeSupportedCoupling_iff _ _ _ F).mpr
    ⟨fun u v ↦ ?_, fun u v huv ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩⟩
  · rcases u with x | ⟨⟩ <;> rcases v with y | ⟨⟩
    · exact mul_nonneg (mul_nonneg (hp.nonneg x) ((hβ_sel x).nonneg y)) (hθ_nonneg y)
    · have hrow : ∑ y : Ω, pJoint x * β x y * θ y ≤ pJoint x := by
        calc
          ∑ y : Ω, pJoint x * β x y * θ y
            ≤ ∑ y : Ω, pJoint x * β x y := Finset.sum_le_sum fun y _ ↦
              mul_le_of_le_one_right (mul_nonneg (hp.nonneg x) ((hβ_sel x).nonneg y)) (hθ_le_one y)
          _ = pJoint x * ∑ y : Ω, β x y := (Finset.mul_sum _ _ _).symm
          _ = pJoint x := by rw [(hβ_sel x).sum_eq_one, mul_one]
      exact sub_nonneg.2 hrow
    · exact sub_nonneg.2 (hm_le_q y)
    · exact sub_nonneg.2 (by simpa [importanceAcceptProb_apply, m, pI] using ht)
  · rcases u with x | ⟨⟩ <;> rcases v with y | ⟨⟩
    · dsimp only [F]; rw [hβ_supp x y huv, mul_zero, zero_mul]
    all_goals exact False.elim (huv trivial)
  · rcases u with x | ⟨⟩ <;> rw [Fintype.sum_sum_type]
    · simp only [Fintype.sum_unique, F, Sum.elim_inl]; ring
    · simp only [Fintype.sum_unique, F, Sum.elim_inr, Finset.sum_sub_distrib, hq.sum_eq_one]; ring
  · have hcol : ∀ y : Ω, ∑ x : Fin K → Ω, pJoint x * β x y * θ y = m y := fun y ↦ by
      rw [← Finset.sum_mul, ← importanceMarginal_apply]
      exact hpI_mul_θ y
    rcases v with y | ⟨⟩ <;> rw [Fintype.sum_sum_type]
    · simp only [Fintype.sum_unique, F, Sum.elim_inl, hcol]; ring
    · simp only [Fintype.sum_unique, F, Sum.elim_inr, Finset.sum_sub_distrib, hp.sum_eq_one]
      rw [Finset.sum_comm]
      simp_rw [hcol]
      ring

private lemma exists_importanceAcceptProb_ge_of_coupling {K : ℕ} [NeZero K]
    {pJoint : (Fin K → Ω) → ℝ} (hp : IsProbDist pJoint) {q : Ω → ℝ}
    {t : ℝ} {F : (Fin K → Ω) ⊕ Unit → Ω ⊕ Unit → ℝ}
    (hF : TauCeti.IsEdgeSupportedCoupling (draftSlackRel K)
      (Sum.elim pJoint (fun _ ↦ 1 - t)) (Sum.elim q (fun _ ↦ 1 - t)) F) :
    ∃ β : (Fin K → Ω) → Ω → ℝ,
      IsImportanceWeightedKernel β ∧ t ≤ importanceAcceptProb pJoint q β := by
  let f : (Fin K → Ω) → Ω → ℝ := fun x y ↦ F (Sum.inl x) (Sum.inl y)
  have hf_nonneg : ∀ x y, 0 ≤ f x y := fun x y ↦ hF.nonneg (Sum.inl x) (Sum.inl y)
  have hf_supp : ∀ x y, y ∉ Finset.univ.image x → f x y = 0 := fun x y hy ↦
    hF.eq_zero_of_not_rel (x := Sum.inl x) (y := Sum.inl y) hy
  have hf_row : ∀ x, ∑ y : Ω, f x y ≤ pJoint x := fun x ↦ by
    have hr := hF.sum_right (Sum.inl x)
    rw [Fintype.sum_sum_type] at hr
    simp only [Fintype.sum_unique, Sum.elim_inl] at hr
    linarith [hF.nonneg (Sum.inl x) (Sum.inr ())]
  have hf_col : ∀ y, ∑ x : Fin K → Ω, f x y ≤ q y := fun y ↦ by
    have hc := hF.sum_left (Sum.inl y)
    rw [Fintype.sum_sum_type] at hc
    simp only [Fintype.sum_unique, Sum.elim_inl] at hc
    linarith [hF.nonneg (Sum.inr ()) (Sum.inl y)]
  let β : (Fin K → Ω) → Ω → ℝ := fun x y ↦
    if pJoint x = 0 then (if y = x 0 then 1 else 0)
    else f x y / pJoint x + (if y = x 0 then (pJoint x - ∑ z : Ω, f x z) / pJoint x else 0)
  have hβ_mem : IsImportanceWeightedKernel β := by
    rw [isImportanceWeightedKernel_iff, isSelectionKernel_iff]
    refine ⟨fun x ↦ isProbDist_iff.mpr ⟨fun y ↦ ?_, ?_⟩, fun x y hy ↦ ?_⟩
    · dsimp only [β]
      split_ifs with hp0 hy0
      · exact zero_le_one
      · exact le_rfl
      · exact add_nonneg (div_nonneg (hf_nonneg x y) (hp.nonneg x))
          (div_nonneg (sub_nonneg.2 (hf_row x)) (hp.nonneg x))
      · rw [add_zero]
        exact div_nonneg (hf_nonneg x y) (hp.nonneg x)
    · dsimp only [β]
      split_ifs with hp0
      · simp
      · simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true, ← add_div, add_sub_cancel]
        exact div_self hp0
    · have hy0 : y ≠ x 0 := fun heq ↦ hy (heq ▸ Finset.mem_image_of_mem x (Finset.mem_univ 0))
      dsimp only [β]
      split_ifs <;> simp [hf_supp x y hy]
  have hf_le : ∀ x y, f x y ≤ pJoint x * β x y := fun x y ↦ by
    have hf0_of_hp0 : pJoint x = 0 → f x y = 0 := fun hp0 ↦ by
      have hle : ∑ z : Ω, f x z ≤ 0 := (hf_row x).trans_eq hp0
      exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ hf_nonneg x z).1
        (le_antisymm hle (Finset.sum_nonneg fun z _ ↦ hf_nonneg x z)) y (Finset.mem_univ y)
    dsimp only [β]
    split_ifs with hp0 hy0
    · rw [hf0_of_hp0 hp0, hp0, zero_mul]
    · rw [hf0_of_hp0 hp0, hp0, zero_mul]
    · rw [mul_add, mul_div_cancel₀ _ hp0, mul_div_cancel₀ _ hp0]
      exact le_add_of_nonneg_right (sub_nonneg.2 (hf_row x))
    · rw [add_zero, mul_div_cancel₀ _ hp0]
  refine ⟨β, hβ_mem, ?_⟩
  have hcol_inr := hF.sum_left (Sum.inr ())
  rw [Fintype.sum_sum_type] at hcol_inr
  simp only [Fintype.sum_unique, Sum.elim_inr] at hcol_inr
  have hslack_le : ∑ x : Fin K → Ω, F (Sum.inl x) (Sum.inr ()) ≤ 1 - t := by
    linarith [hF.nonneg (Sum.inr ()) (Sum.inr ())]
  have hmass_ge : t ≤ ∑ y : Ω, ∑ x : Fin K → Ω, f x y := by
    have hsum_rows : (∑ x : Fin K → Ω, ∑ y : Ω, f x y) +
        (∑ x : Fin K → Ω, F (Sum.inl x) (Sum.inr ())) = 1 := by
      rw [← Finset.sum_add_distrib]
      have heq : ∀ x : Fin K → Ω,
          (∑ y : Ω, f x y) + F (Sum.inl x) (Sum.inr ()) = pJoint x := fun x ↦ by
        have hr := hF.sum_right (Sum.inl x)
        rw [Fintype.sum_sum_type] at hr
        simpa [f] using hr
      simp_rw [heq, hp.sum_eq_one]
    rw [Finset.sum_comm]
    linarith
  rw [importanceAcceptProb_apply]
  refine hmass_ge.trans (Finset.sum_le_sum fun y _ ↦ le_min (hf_col y) ?_)
  rw [importanceMarginal_apply]
  exact Finset.sum_le_sum fun x _ ↦ hf_le x y

/-- For `K ≥ 1` drafts, any joint draft probability distribution `pJoint`, any target probability
distribution `q`, and any threshold `t ≤ 1`, there exists an importance-weighted selection kernel
`β` with `t ≤ importanceAcceptProb pJoint q β` if and only if
`t ≤ (∑ s ∈ S, q s) + 1 - ∑ x ∈ {x | ∀ i, x i ∈ S}, pJoint x` holds for every subset `S ⊆ Ω`. -/
theorem exists_importanceAcceptProb_ge_iff {K : ℕ} [NeZero K]
    {pJoint : (Fin K → Ω) → ℝ} (hp : IsProbDist pJoint) {q : Ω → ℝ} (hq : IsProbDist q)
    {t : ℝ} (ht1 : t ≤ 1) :
    (∃ β : (Fin K → Ω) → Ω → ℝ,
      IsImportanceWeightedKernel β ∧ t ≤ importanceAcceptProb pJoint q β) ↔
      ∀ S : Finset Ω,
        t ≤ (∑ s ∈ S, q s) + 1 -
          ∑ x ∈ Finset.univ.filter (fun x : Fin K → Ω ↦ ∀ i, x i ∈ S), pJoint x := by
  let w₁ : (Fin K → Ω) ⊕ Unit → ℝ := Sum.elim pJoint (fun _ ↦ 1 - t)
  let w₂ : Ω ⊕ Unit → ℝ := Sum.elim q (fun _ ↦ 1 - t)
  have hw₁ : ∀ u, 0 ≤ w₁ u := Sum.rec hp.nonneg fun _ ↦ sub_nonneg.2 ht1
  have hw₂ : ∀ v, 0 ≤ w₂ v := Sum.rec hq.nonneg fun _ ↦ sub_nonneg.2 ht1
  have hbal : ∑ u, w₁ u = ∑ v, w₂ v := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, w₁, w₂, Sum.elim_inl, Sum.elim_inr, hp.sum_eq_one,
      hq.sum_eq_one]
  refine ⟨?_, fun hS ↦ ?_⟩
  · rintro ⟨β, hβ, ht⟩ S
    obtain ⟨F, hF⟩ := exists_coupling_of_importanceAcceptProb_ge hp hq hβ ht
    let A : Finset ((Fin K → Ω) ⊕ Unit) :=
      (Finset.univ.filter (fun x : Fin K → Ω ↦ ∀ i, x i ∈ S)).map Function.Embedding.inl
    let B : Finset (Ω ⊕ Unit) :=
      S.map Function.Embedding.inl ∪ {Sum.inr ()}
    have hclosed : ∀ u ∈ A, ∀ v, draftSlackRel K u v → v ∈ B := by
      intro u hu v huv
      rcases Finset.mem_map.1 hu with ⟨x, hx, rfl⟩
      have hxS : ∀ i, x i ∈ S := (Finset.mem_filter.1 hx).2
      rcases v with y | ⟨⟩
      · refine Finset.mem_union_left _ (Finset.mem_map.2 ⟨y, ?_, rfl⟩)
        rcases Finset.mem_image.1 huv with ⟨i, _, rfl⟩
        exact hxS i
      · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    have hle := hF.sum_le_of_closed hclosed
    have hsumA : ∑ u ∈ A, w₁ u =
        ∑ x ∈ Finset.univ.filter (fun x : Fin K → Ω ↦ ∀ i, x i ∈ S), pJoint x := by
      simp [A, w₁]
    have hsumB : ∑ v ∈ B, w₂ v = (∑ s ∈ S, q s) + (1 - t) := by
      have hdisj : Disjoint (S.map Function.Embedding.inl) {Sum.inr ()} := by
        rw [Finset.disjoint_singleton_right, Finset.mem_map]
        rintro ⟨s, _, hs⟩
        cases hs
      rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_singleton]
      simp [w₂]
    linarith
  · have hhall : ∀ (A : Finset ((Fin K → Ω) ⊕ Unit)) (B : Finset (Ω ⊕ Unit)),
        (∀ u ∈ A, ∀ v, draftSlackRel K u v → v ∈ B) → ∑ u ∈ A, w₁ u ≤ ∑ v ∈ B, w₂ v := by
      intro A B hAB
      by_cases hu : Sum.inr () ∈ A
      · have hB_univ : B = Finset.univ := by
          ext v
          exact ⟨fun _ ↦ Finset.mem_univ v,
            fun _ ↦ hAB (Sum.inr ()) hu v (by cases v <;> trivial)⟩
        rw [hB_univ, ← hbal]
        exact Finset.sum_le_univ_sum_of_nonneg hw₁
      · by_cases hv : Sum.inr () ∈ B
        · let S : Finset Ω := B.toLeft
          have hA_sub : A.toLeft ⊆ Finset.univ.filter (fun x : Fin K → Ω ↦ ∀ i, x i ∈ S) := by
            intro x hx
            refine Finset.mem_filter.2 ⟨Finset.mem_univ x, fun i ↦ ?_⟩
            have hmem : Sum.inl (x i) ∈ B :=
              hAB (Sum.inl x) (Finset.mem_toLeft.1 hx) (Sum.inl (x i))
                (Finset.mem_image_of_mem x (Finset.mem_univ i))
            exact Finset.mem_toLeft.2 hmem
          have hA_eq : ∑ u ∈ A, w₁ u = ∑ x ∈ A.toLeft, pJoint x := by
            have hR0 : A.toRight = ∅ := by ext ⟨⟩; simp [hu]
            conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := A), hR0]
            simp [w₁]
          have hB_eq : ∑ v ∈ B, w₂ v = (∑ s ∈ S, q s) + (1 - t) := by
            have hR1 : B.toRight = {()} := by ext ⟨⟩; simp [hv]
            conv_lhs => rw [← Finset.toLeft_disjSum_toRight (u := B), hR1]
            simp [S, w₂]
          have hle1 : ∑ x ∈ A.toLeft, pJoint x ≤
              ∑ x ∈ Finset.univ.filter (fun x : Fin K → Ω ↦ ∀ i, x i ∈ S), pJoint x :=
            Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun x _ _ ↦ hp.nonneg x
          linarith [hS S]
        · have hA_empty : A = ∅ := by
            by_contra hne
            obtain ⟨u, huA⟩ := Finset.nonempty_iff_ne_empty.2 hne
            rcases u with x | ⟨⟩
            · exact hv (hAB (Sum.inl x) huA (Sum.inr ()) (by simp [draftSlackRel]))
            · exact hu huA
          rw [hA_empty, Finset.sum_empty]
          exact Finset.sum_nonneg fun v _ ↦ hw₂ v
    obtain ⟨F, hF⟩ := (TauCeti.exists_isEdgeSupportedCoupling_iff hw₁ hw₂).2 ⟨hbal, hhall⟩
    exact exists_importanceAcceptProb_ge_of_coupling hp hF

private lemma inf'_subset_le_one {K : ℕ} [NeZero K]
    (pJoint : (Fin K → Ω) → ℝ) (q : Ω → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun S : Finset Ω ↦
      (∑ s ∈ S, q s) + 1 -
        ∑ x ∈ Finset.univ.filter (fun x : Fin K → Ω ↦ ∀ i, x i ∈ S), pJoint x) ≤ 1 := by
  have hfilt : Finset.univ.filter (fun x : Fin K → Ω ↦ ∀ i, x i ∈ (∅ : Finset Ω)) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty, true_and, iff_false,
      not_forall]
    exact ⟨0, id⟩
  have h0 := Finset.inf'_le (fun S : Finset Ω ↦
    (∑ s ∈ S, q s) + 1 -
      ∑ x ∈ Finset.univ.filter (fun x : Fin K → Ω ↦ ∀ i, x i ∈ S), pJoint x)
    (Finset.mem_univ (∅ : Finset Ω))
  simpa only [hfilt, Finset.sum_empty, zero_add, sub_zero] using h0

/-- For `K ≥ 1` drafts and any joint draft probability distribution `pJoint` and target probability
distribution `q` on `Ω`, the optimal multi-draft acceptance probability equals the minimum over all
subsets `S ⊆ Ω` of `(∑ s ∈ S, q s) + 1 - ∑ x ∈ {x | ∀ i, x i ∈ S}, pJoint x`. -/
theorem optimalAcceptProb_joint_eq_inf_subset {K : ℕ} [NeZero K]
    {pJoint : (Fin K → Ω) → ℝ} (hp : IsProbDist pJoint) {q : Ω → ℝ} (hq : IsProbDist q) :
    optimalSelectionAcceptProb pJoint q =
      Finset.univ.inf' Finset.univ_nonempty fun S ↦
        (∑ s ∈ S, q s) + 1 -
          ∑ x ∈ Finset.univ.filter (fun x : Fin K → Ω ↦ ∀ i, x i ∈ S), pJoint x := by
  obtain ⟨β₀, hβ₀_mem, hβ₀_max⟩ := exists_isMaxOn_importanceAcceptProb pJoint q
  obtain ⟨_, _, hopt_eq⟩ :=
    composedSpeculativeKernel_attains_optimalSelectionAcceptProb hp hq hβ₀_mem hβ₀_max
  rw [← hopt_eq]
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro S _
    exact (exists_importanceAcceptProb_ge_iff hp hq
      (importanceAcceptProb_le_one pJoint hq β₀)).1 ⟨β₀, hβ₀_mem, le_rfl⟩ S
  · obtain ⟨β, hβ_mem, hle⟩ :=
      (exists_importanceAcceptProb_ge_iff hp hq (inf'_subset_le_one pJoint q)).2
        fun S ↦ Finset.inf'_le _ (Finset.mem_univ S)
    exact hle.trans (hβ₀_max hβ_mem)

/-- For `K ≥ 1` drafts and any joint draft probability distribution `pJoint` and target probability
distribution `q` on `Ω`, `optimalSelectionAcceptProb pJoint q = 1` holds if and only if
`∑ x ∈ {x | ∀ i, x i ∈ S}, pJoint x ≤ ∑ s ∈ S, q s` for every subset `S ⊆ Ω`. -/
theorem optimalAcceptProb_joint_eq_one_iff {K : ℕ} [NeZero K]
    {pJoint : (Fin K → Ω) → ℝ} (hp : IsProbDist pJoint) {q : Ω → ℝ} (hq : IsProbDist q) :
    optimalSelectionAcceptProb pJoint q = 1 ↔
      ∀ S : Finset Ω,
        (∑ x ∈ Finset.univ.filter (fun x : Fin K → Ω ↦ ∀ i, x i ∈ S), pJoint x) ≤
          ∑ s ∈ S, q s := by
  rw [optimalAcceptProb_joint_eq_inf_subset hp hq]
  refine ⟨fun h S ↦ ?_, fun h ↦ le_antisymm (inf'_subset_le_one pJoint q) ?_⟩
  · have hS := h ▸ Finset.inf'_le (fun T : Finset Ω ↦
      (∑ s ∈ T, q s) + 1 -
        ∑ x ∈ Finset.univ.filter (fun x : Fin K → Ω ↦ ∀ i, x i ∈ T), pJoint x)
      (Finset.mem_univ S)
    linarith
  · rw [Finset.le_inf'_iff]
    intro S _
    linarith [h S]

end BipartiteCharacterization

/-! ### Heterogeneous and i.i.d. product draft specializations -/

section ProductDraftLimits

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Under the independent heterogeneous `K`-draft product distribution
`nonIidProductDraftDist pVec`, the probability mass of draft tuples whose coordinates all lie in
`S ⊆ Ω` factors as `∏ i : Fin K, ∑ s ∈ S, pVec i s`. -/
theorem sum_nonIidProductDraftDist_filter_eq_prod
    {K : ℕ} (pVec : Fin K → Ω → ℝ) (S : Finset Ω) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin K → Ω ↦ ∀ i, x i ∈ S),
        nonIidProductDraftDist pVec x =
      ∏ i : Fin K, ∑ s ∈ S, pVec i s := by
  have hS : ∀ i : Fin K, ∑ s ∈ S, pVec i s = ∑ s : ↥S, pVec i s.1 :=
    fun i ↦ (Finset.sum_coe_sort S (pVec i)).symm
  simp_rw [hS]
  rw [Fintype.prod_sum (fun (i : Fin K) (s : ↥S) ↦ pVec i s.1)]
  symm
  refine Finset.sum_bij (fun (x : Fin K → ↥S) _ i ↦ (x i).1)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ (x i).2⟩)
    (fun x₁ x₂ _ _ h ↦ funext fun i ↦ Subtype.ext (congr_fun h i))
    (fun y hy ↦ ⟨fun i ↦ ⟨y i, (Finset.mem_filter.mp hy).2 i⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ (nonIidProductDraftDist_apply pVec fun i ↦ (x i).1).symm)

/-- For `K ≥ 1` independent heterogeneous drafts with marginal distributions `pVec i` targeting `q`,
the optimal acceptance probability equals the minimum over `S ⊆ Ω` of
`(∑ s ∈ S, q s) + 1 - ∏ i : Fin K, ∑ s ∈ S, pVec i s`. -/
theorem optimalAcceptProb_nonIid_eq_inf_subset {K : ℕ} [NeZero K]
    {pVec : Fin K → Ω → ℝ} (hp : ∀ i : Fin K, IsProbDist (pVec i))
    {q : Ω → ℝ} (hq : IsProbDist q) :
    optimalSelectionAcceptProb (nonIidProductDraftDist pVec) q =
      Finset.univ.inf' Finset.univ_nonempty fun S ↦
        (∑ s ∈ S, q s) + 1 - ∏ i : Fin K, ∑ s ∈ S, pVec i s := by
  rw [optimalAcceptProb_joint_eq_inf_subset (isProbDist_nonIidProductDraftDist hp) hq]
  refine Finset.inf'_congr Finset.univ_nonempty rfl fun S _ ↦ ?_
  rw [sum_nonIidProductDraftDist_filter_eq_prod]

/-- For `K ≥ 1` independent heterogeneous drafts with marginal distributions `pVec i` targeting `q`,
unit optimal acceptance probability is achieved if and only if
`(∏ i : Fin K, ∑ s ∈ S, pVec i s) ≤ ∑ s ∈ S, q s` for every subset `S ⊆ Ω`. -/
theorem optimalAcceptProb_nonIid_eq_one_iff {K : ℕ} [NeZero K]
    {pVec : Fin K → Ω → ℝ} (hp : ∀ i : Fin K, IsProbDist (pVec i))
    {q : Ω → ℝ} (hq : IsProbDist q) :
    optimalSelectionAcceptProb (nonIidProductDraftDist pVec) q = 1 ↔
      ∀ S : Finset Ω, (∏ i : Fin K, ∑ s ∈ S, pVec i s) ≤ ∑ s ∈ S, q s := by
  rw [optimalAcceptProb_joint_eq_one_iff (isProbDist_nonIidProductDraftDist hp) hq]
  refine forall_congr' fun S ↦ ?_
  rw [sum_nonIidProductDraftDist_filter_eq_prod]

/-- For `K ≥ 1` independent identically distributed drafts drawn from `p` targeting `q`, the optimal
acceptance probability equals the minimum over `S ⊆ Ω` of
`(∑ s ∈ S, q s) - (∑ s ∈ S, p s) ^ K + 1`. -/
theorem generalDrafts_optimalAcceptProb_eq_inf_sub_pow (K : ℕ) [NeZero K]
    {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    optimalSelectionAcceptProb (iidDraftDist K p) q =
      Finset.univ.inf' Finset.univ_nonempty fun S ↦
        (∑ s ∈ S, q s) - (∑ s ∈ S, p s) ^ K + 1 := by
  rw [optimalAcceptProb_joint_eq_inf_subset (isProbDist_iidDraftDist K hp) hq]
  refine Finset.inf'_congr Finset.univ_nonempty rfl fun S _ ↦ ?_
  rw [sum_iidDraftDist_filter_eq_pow]
  ring

/-- For `K ≥ 1` independent identically distributed drafts drawn from `p` targeting `q`, unit
optimal acceptance probability is achieved if and only if `(∑ s ∈ S, p s) ^ K ≤ ∑ s ∈ S, q s` for
every subset `S ⊆ Ω`. -/
theorem generalDrafts_unitAccept_iff_forall_subset (K : ℕ) [NeZero K]
    {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    optimalSelectionAcceptProb (iidDraftDist K p) q = 1 ↔
      ∀ S : Finset Ω, (∑ s ∈ S, p s) ^ K ≤ ∑ s ∈ S, q s := by
  rw [optimalAcceptProb_joint_eq_one_iff (isProbDist_iidDraftDist K hp) hq]
  refine forall_congr' fun S ↦ ?_
  rw [sum_iidDraftDist_filter_eq_pow]

/-- Increasing the number of i.i.d. drafts (`K ≤ L`, with `K, L ≥ 1`) monotonically increases the
optimal acceptance probability `optimalSelectionAcceptProb (iidDraftDist K p) q`. -/
theorem optimalAcceptProb_iid_mono {K L : ℕ} [NeZero K] [NeZero L] (hKL : K ≤ L)
    {p q : Ω → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) :
    optimalSelectionAcceptProb (iidDraftDist K p) q ≤
      optimalSelectionAcceptProb (iidDraftDist L p) q := by
  rw [generalDrafts_optimalAcceptProb_eq_inf_sub_pow K hp hq,
    generalDrafts_optimalAcceptProb_eq_inf_sub_pow L hp hq, Finset.le_inf'_iff]
  intro S _
  have hle := Finset.inf'_le (fun T : Finset Ω ↦ (∑ s ∈ T, q s) - (∑ s ∈ T, p s) ^ K + 1)
    (Finset.mem_univ S)
  have h0 : 0 ≤ ∑ s ∈ S, p s := Finset.sum_nonneg fun s _ ↦ hp.nonneg s
  have h1 : ∑ s ∈ S, p s ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg hp.nonneg).trans_eq hp.sum_eq_one
  have hpow : (∑ s ∈ S, p s) ^ L ≤ (∑ s ∈ S, p s) ^ K := pow_le_pow_of_le_one h0 h1 hKL
  linarith

end ProductDraftLimits

/-! ### Nontrivial multi-draft acceptance witnesses -/

section Witnesses

private lemma sum_finset_eq_sum_ite {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : Finset Ω) (f : Ω → ℝ) :
    ∑ s ∈ S, f s = ∑ s : Ω, if s ∈ S then f s else 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Binary nontrivial witness separating `K = 2` and `K = 3` i.i.d. drafts: for `p = (1/2, 1/2)` and
`q = (1/8, 7/8)` on `Fin 2` (`p ≠ q`), three drafts achieve unit optimal acceptance probability
`optimalSelectionAcceptProb (iidDraftDist 3 p) q = 1`, whereas two drafts achieve strictly smaller
optimal acceptance probability `optimalSelectionAcceptProb (iidDraftDist 2 p) q = 7 / 8 < 1`. -/
theorem exists_nontrivial_threeDraft_unitAccept :
    ∃ (p q : Fin 2 → ℝ),
      IsProbDist p ∧ IsProbDist q ∧ p ≠ q ∧
      optimalSelectionAcceptProb (iidDraftDist 3 p) q = 1 ∧
      optimalSelectionAcceptProb (iidDraftDist 2 p) q = 7 / 8 ∧
      optimalSelectionAcceptProb (iidDraftDist 2 p) q < 1 := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let q : Fin 2 → ℝ := ![1 / 8, 7 / 8]
  have hp : IsProbDist p := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [p]⟩
  have hq : IsProbDist q :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> dsimp [q] <;> norm_num, by simp [q]; norm_num⟩
  have hpq : p ≠ q := fun h ↦ by have h0 := congr_fun h 0; simp [p, q] at h0
  have h3 : optimalSelectionAcceptProb (iidDraftDist 3 p) q = 1 := by
    rw [generalDrafts_unitAccept_iff_forall_subset 3 hp hq]
    intro S
    rw [sum_finset_eq_sum_ite S p, sum_finset_eq_sum_ite S q, Fin.sum_univ_two, Fin.sum_univ_two]
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;>
      simp [h0, h1, p, q] <;> norm_num
  have h2 : optimalSelectionAcceptProb (iidDraftDist 2 p) q = 7 / 8 := by
    rw [generalDrafts_optimalAcceptProb_eq_inf_sub_pow 2 hp hq]
    refine le_antisymm ?_ ?_
    · have h0 := Finset.inf'_le (fun S : Finset (Fin 2) ↦
        (∑ s ∈ S, q s) - (∑ s ∈ S, p s) ^ 2 + 1) (Finset.mem_univ ({0} : Finset (Fin 2)))
      simp only [Finset.sum_singleton, p, q, Matrix.cons_val_zero] at h0
      linarith
    · rw [Finset.le_inf'_iff]
      intro S _
      rw [sum_finset_eq_sum_ite S p, sum_finset_eq_sum_ite S q, Fin.sum_univ_two, Fin.sum_univ_two]
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;>
        simp [h0, h1, p, q] <;> norm_num
  exact ⟨p, q, hp, hq, hpq, h3, h2, by linarith⟩

/-- Ternary nontrivial witness on `Fin 3` with `K = 2` i.i.d. drafts: for `p = (1/3, 1/3, 1/3)` and
`q = (1/6, 0, 5/6)` (`p ≠ q`), the optimal acceptance probability equals `13 / 18 < 1`. -/
theorem exists_nontrivial_twoDraft_acceptProb_lt_one :
    ∃ (p q : Fin 3 → ℝ),
      IsProbDist p ∧ IsProbDist q ∧ p ≠ q ∧
      optimalSelectionAcceptProb (iidDraftDist 2 p) q = 13 / 18 ∧
      optimalSelectionAcceptProb (iidDraftDist 2 p) q < 1 := by
  let p : Fin 3 → ℝ := fun _ ↦ 1 / 3
  let q : Fin 3 → ℝ := ![1 / 6, 0, 5 / 6]
  have hp : IsProbDist p := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp [p]⟩
  have hq : IsProbDist q :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> dsimp [q] <;> norm_num, by
      simp [Fin.sum_univ_three, q]; norm_num⟩
  have hpq : p ≠ q := fun h ↦ by have h0 := congr_fun h 0; simp [p, q] at h0
  have hval : optimalSelectionAcceptProb (iidDraftDist 2 p) q = 13 / 18 := by
    rw [generalDrafts_optimalAcceptProb_eq_inf_sub_pow 2 hp hq]
    refine le_antisymm ?_ ?_
    · have h01 := Finset.inf'_le (fun S : Finset (Fin 3) ↦
        (∑ s ∈ S, q s) - (∑ s ∈ S, p s) ^ 2 + 1) (Finset.mem_univ ({0, 1} : Finset (Fin 3)))
      rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)] at h01
      simp only [p, q, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
      linarith
    · rw [Finset.le_inf'_iff]
      intro S _
      rw [sum_finset_eq_sum_ite S p, sum_finset_eq_sum_ite S q,
        Fin.sum_univ_three, Fin.sum_univ_three]
      by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
        by_cases h2 : (2 : Fin 3) ∈ S <;> simp [h0, h1, h2, p, q] <;> norm_num
  exact ⟨p, q, hp, hq, hpq, hval, by linarith⟩

end Witnesses

end Papers.arxiv_2410_18234
