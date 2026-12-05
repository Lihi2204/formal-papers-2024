module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge and Zixiang Xu and Chi Hoi Yip
   and Shengtong Zhang and Xiaochen Zhao, "The Frankl-Pach upper bound is not tight for any
   uniformity", arXiv:2412.11901 (v2), https://arxiv.org/abs/2412.11901 (DOI:
   https://doi.org/10.1016/j.jcta.2025.106078). Original paper copyright (c) 2024-2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.FranklPach
public import Mathlib.Combinatorics.SetFamily.Shadow
public import Papers.arxiv_2412_11901.Polynomials

import PaperLib.Combinatorics.SetFamily.LovaszShadow
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Shadow Upper Bound, Polynomial Linear Independence, and Sharpness at $n = 2d + 1$

Warm-up multilinear polynomial proof of the shadow bound `#ℱ ≤ #(∂ ℱ)` for `(d + 1)`-uniform set
families of VC-dimension at most `d`, derivation of the Frankl–Pach upper bound and Katona's
intersecting shadow bound, and optimality of the `n ≥ 2d + 2` threshold at `n = 2d + 1` from
Gennian Ge, Zixiang Xu, Chi Hoi Yip, Shengtong Zhang, and Xiaochen Zhao's paper
*The Frankl-Pach upper bound is not tight for any uniformity*
(`JCTA_RevisionV1.tex`, Sections 1 and 2).

## Main declarations

* `mem_shadow_iff_card_eq_and_exists_subset`: for any `(d + 1)`-uniform family `ℱ`,
  `T ∈ ∂ ℱ ↔ #T = d ∧ ∃ F ∈ ℱ, T ⊆ F`, bridging `Finset.shadow` with the paper's `d`-shadow
  `∂_d ℱ`.
* `shadowClaimMvPoly`, `shadowClaimMvPoly_def`, `shadowClaimMvPoly_inl`,
  `shadowClaimMvPoly_inr_inl`, `shadowClaimMvPoly_inr_inr`,
  `totalDegree_shadowClaimMvPoly_le`,
  `evalCharVecLinearMap_shadowClaimMvPoly_mem_multilinearSubmodule`: combined polynomial
  system `{f_{F_i}}_{F_i ∈ ℱ} ⊔ {h_H}_{#H < d} ⊔ {g_G}_{G ∈ powersetCard d univ \ ∂ ℱ}` in
  `MvPolynomial α ℝ`, with total-degree bound `≤ d` and Boolean-cube image inside
  `Finset.multilinearSubmodule ℝ α d`.
* `linearIndependent_evalCharVecLinearMap_shadowClaimMvPoly`,
  `linearIndependent_shadowClaimMvPoly`: `ℝ`-linear independence of the combined system
  both on characteristic vectors in `Finset α → ℝ` and in `MvPolynomial α ℝ` via the six-case
  triangular evaluation criterion.
* `card_le_card_shadow_of_sized_hasForbiddenSubset`,
  `card_le_card_shadow_of_sized_vcDim_le`,
  `card_le_card_shadow_of_subset_powersetCard_vcDim_le`,
  `vcDim_le_of_sized_intersecting`,
  `card_le_card_shadow_of_sized_intersecting`: the shadow bound `#ℱ ≤ #(∂ ℱ)` for
  `(d + 1)`-uniform families admitting forbidden subsets or having `ℱ.vcDim ≤ d` (over arbitrary
  `[DecidableEq α]` without `[Fintype α]`, as well as on `[Fintype α]`), together with the Katona
  intersecting-family shadow specialization.
* `card_le_choose_of_card_le_card_shadow`,
  `card_le_choose_of_subset_powersetCard_vcDim_le`: the Frankl–Pach upper bound
  `#ℱ ≤ (Fintype.card α).choose d` deduced through `#ℱ ≤ #(∂ ℱ) ≤ (Fintype.card α).choose d`.
* `vcDim_powersetCard_succ_le_of_card_le`,
  `sized_vcDim_le_and_card_powersetCard_succ_of_card_eq`: when `Fintype.card α ≤ 2 * d + 1`,
  `powersetCard (d + 1) univ` has VC-dimension at most `d`, and at `Fintype.card α = 2 * d + 1` it
  attains `#ℱ = #(∂ ℱ) = (Fintype.card α).choose d` for every `d : ℕ`.
* `exists_nontrivial_shadowClaimMvPoly_and_shadow_bound`,
  `exists_nontrivial_shadow_bound_counterexamples`: `[Nontrivial]` non-vacuity and
  hypothesis-sharpness witnesses.

## Source correspondence

From `JCTA_RevisionV1.tex`:

- `∂_d ℱ` notation (lines 162, 171): `mem_shadow_iff_card_eq_and_exists_subset`.
- Claim 2.3 (lines 180–205): `shadowClaimMvPoly`,
  `shadowClaimMvPoly_def`, `shadowClaimMvPoly_inl`,
  `shadowClaimMvPoly_inr_inl`, `shadowClaimMvPoly_inr_inr`,
  `totalDegree_shadowClaimMvPoly_le`,
  `evalCharVecLinearMap_shadowClaimMvPoly_mem_multilinearSubmodule`,
  `linearIndependent_evalCharVecLinearMap_shadowClaimMvPoly`,
  `linearIndependent_shadowClaimMvPoly`.
- Theorem 2.2 and Katona's shadow theorem remark (lines 171–174, 206–207):
  `card_le_card_shadow_of_sized_hasForbiddenSubset`,
  `card_le_card_shadow_of_sized_vcDim_le`,
  `card_le_card_shadow_of_subset_powersetCard_vcDim_le`,
  `vcDim_le_of_sized_intersecting`,
  `card_le_card_shadow_of_sized_intersecting`.
- Theorem 1.3 via the shadow inequality (lines 147–149, 171–174, 206):
  `card_le_choose_of_card_le_card_shadow`,
  `card_le_choose_of_subset_powersetCard_vcDim_le`.
- Sharpness of `n ≥ 2d + 2` at `n = 2d + 1` (line 160):
  `vcDim_powersetCard_succ_le_of_card_le`,
  `sized_vcDim_le_and_card_powersetCard_succ_of_card_eq`.
-/

@[expose] public section

open scoped FinsetFamily

namespace Papers.arxiv_2412_11901

open Finset

/-! ### 1. Shadow characterization for `(d + 1)`-uniform families -/

section ShadowCharacterization

variable {α : Type*} [DecidableEq α]

/-- For a `(d + 1)`-uniform finite set family `ℱ`, a subset `T` belongs to the lower shadow `∂ ℱ`
if and only if `#T = d` and `T ⊆ F` for some `F ∈ ℱ`. -/
theorem mem_shadow_iff_card_eq_and_exists_subset {ℱ : Finset (Finset α)} {T : Finset α} {d : ℕ}
    (hℱ : (ℱ : Set (Finset α)).Sized (d + 1)) :
    T ∈ ∂ ℱ ↔ #T = d ∧ ∃ F ∈ ℱ, T ⊆ F := by
  rw [mem_shadow_iff_exists_mem_card_add_one]
  constructor
  · rintro ⟨F, hF, hTF, hcard⟩
    have hFcard : #F = d + 1 := hℱ hF
    exact ⟨by omega, F, hF, hTF⟩
  · rintro ⟨hTcard, F, hF, hTF⟩
    exact ⟨F, hF, hTF, by rw [hℱ hF, hTcard]⟩

end ShadowCharacterization

/-! ### 2. Combined polynomial system and linear independence -/

section ShadowClaimMvPoly

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The combined multilinear polynomial family on
`↥ℱ ⊕ ↥(univ.filter (fun H : Finset α ↦ #H < d)) ⊕ ↥(powersetCard d (univ : Finset α) \ ∂ ℱ)`,
mapping `Sum.inl F` to `forbiddenMvPoly ℝ F.1 (B F.1)`, `Sum.inr (Sum.inl H)` to
`degDropMvPoly ℝ d H.1`, and `Sum.inr (Sum.inr G)` to `setMonomialMvPoly ℝ G.1`. -/
noncomputable def shadowClaimMvPoly (d : ℕ) (ℱ : Finset (Finset α))
    (B : Finset α → Finset α) :
    ↥ℱ ⊕ ↥(univ.filter (fun H : Finset α ↦ #H < d)) ⊕
      ↥(powersetCard d (univ : Finset α) \ ∂ ℱ) → MvPolynomial α ℝ :=
  Sum.elim (fun F ↦ forbiddenMvPoly ℝ F.1 (B F.1))
    (Sum.elim (fun H ↦ degDropMvPoly ℝ d H.1)
      (fun G ↦ setMonomialMvPoly ℝ G.1))

/-- Definitional unfolding of `shadowClaimMvPoly`. -/
theorem shadowClaimMvPoly_def (d : ℕ) (ℱ : Finset (Finset α)) (B : Finset α → Finset α) :
    shadowClaimMvPoly d ℱ B =
      Sum.elim (fun F ↦ forbiddenMvPoly ℝ F.1 (B F.1))
        (Sum.elim (fun H ↦ degDropMvPoly ℝ d H.1)
          (fun G ↦ setMonomialMvPoly ℝ G.1)) :=
  rfl

/-- Evaluating `shadowClaimMvPoly d ℱ B` on the left `↥ℱ` summand yields `forbiddenMvPoly`. -/
@[simp, grind =]
theorem shadowClaimMvPoly_inl (d : ℕ) (ℱ : Finset (Finset α)) (B : Finset α → Finset α)
    (F : ↥ℱ) :
    shadowClaimMvPoly d ℱ B (Sum.inl F) = forbiddenMvPoly ℝ F.1 (B F.1) :=
  rfl

/-- Evaluating `shadowClaimMvPoly d ℱ B` on the middle `#H < d` summand yields `degDropMvPoly`. -/
@[simp, grind =]
theorem shadowClaimMvPoly_inr_inl (d : ℕ) (ℱ : Finset (Finset α)) (B : Finset α → Finset α)
    (H : ↥(univ.filter (fun H : Finset α ↦ #H < d))) :
    shadowClaimMvPoly d ℱ B (Sum.inr (Sum.inl H)) = degDropMvPoly ℝ d H.1 :=
  rfl

/-- Evaluating `shadowClaimMvPoly d ℱ B` on the right `powersetCard d univ \ ∂ ℱ` summand yields
`setMonomialMvPoly`. -/
@[simp, grind =]
theorem shadowClaimMvPoly_inr_inr (d : ℕ) (ℱ : Finset (Finset α)) (B : Finset α → Finset α)
    (G : ↥(powersetCard d (univ : Finset α) \ ∂ ℱ)) :
    shadowClaimMvPoly d ℱ B (Sum.inr (Sum.inr G)) = setMonomialMvPoly ℝ G.1 :=
  rfl

/-- If `ℱ` is `(d + 1)`-uniform and `B F ⊂ F` for every `F ∈ ℱ`, then every polynomial in
`shadowClaimMvPoly d ℱ B` has total degree at most `d`. -/
theorem totalDegree_shadowClaimMvPoly_le {d : ℕ} {ℱ : Finset (Finset α)}
    {B : Finset α → Finset α} (hℱ : (ℱ : Set (Finset α)).Sized (d + 1))
    (hB : ∀ F ∈ ℱ, B F ⊂ F)
    (i : ↥ℱ ⊕ ↥(univ.filter (fun H : Finset α ↦ #H < d)) ⊕
      ↥(powersetCard d (univ : Finset α) \ ∂ ℱ)) :
    (shadowClaimMvPoly d ℱ B i).totalDegree ≤ d := by
  rcases i with F | H | G
  · rw [shadowClaimMvPoly_inl]
    exact totalDegree_forbiddenMvPoly_le (hℱ F.2) (hB F.1 F.2)
  · rw [shadowClaimMvPoly_inr_inl]
    exact totalDegree_degDropMvPoly_le (mem_filter.mp H.2).2
  · rw [shadowClaimMvPoly_inr_inr]
    have hG : #G.1 = d := (mem_powersetCard.mp (mem_sdiff.mp G.2).1).2
    exact (totalDegree_setMonomialMvPoly_le G.1).trans hG.le

/-- If `ℱ` is `(d + 1)`-uniform and `B F ⊂ F` for every `F ∈ ℱ`, then the Boolean-cube evaluation
of every polynomial in `shadowClaimMvPoly d ℱ B` lies in `multilinearSubmodule ℝ α d`. -/
theorem evalCharVecLinearMap_shadowClaimMvPoly_mem_multilinearSubmodule {d : ℕ}
    {ℱ : Finset (Finset α)} {B : Finset α → Finset α}
    (hℱ : (ℱ : Set (Finset α)).Sized (d + 1)) (hB : ∀ F ∈ ℱ, B F ⊂ F)
    (i : ↥ℱ ⊕ ↥(univ.filter (fun H : Finset α ↦ #H < d)) ⊕
      ↥(powersetCard d (univ : Finset α) \ ∂ ℱ)) :
    evalCharVecLinearMap ℝ α (shadowClaimMvPoly d ℱ B i) ∈ multilinearSubmodule ℝ α d :=
  evalCharVecLinearMap_mem_multilinearSubmodule_of_totalDegree_le
    (totalDegree_shadowClaimMvPoly_le hℱ hB i)

/-- If `ℱ` is `(d + 1)`-uniform and `B F` is a forbidden subset of `F` in `ℱ` for every `F ∈ ℱ`,
then the Boolean-cube evaluations `fun i ↦ evalCharVecLinearMap ℝ α (shadowClaimMvPoly d ℱ B i)`
are `ℝ`-linearly independent in `Finset α → ℝ`. -/
theorem linearIndependent_evalCharVecLinearMap_shadowClaimMvPoly {d : ℕ}
    {ℱ : Finset (Finset α)} {B : Finset α → Finset α}
    (hℱ : (ℱ : Set (Finset α)).Sized (d + 1))
    (hB : ∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F)) :
    LinearIndependent ℝ (fun i ↦ evalCharVecLinearMap ℝ α (shadowClaimMvPoly d ℱ B i)) := by
  let ι := ↥ℱ ⊕ ↥(univ.filter (fun H : Finset α ↦ #H < d)) ⊕
    ↥(powersetCard d (univ : Finset α) \ ∂ ℱ)
  let enc : Finset α ≃ Fin (Fintype.card (Finset α)) := Fintype.equivFin (Finset α)
  let v : ι → Finset α := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  let tag : ι → ℕ := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2))
  let key : ι → ℕ ×ₗ (ℕ ×ₗ Fin (Fintype.card (Finset α))) :=
    fun i ↦ toLex (tag i, toLex (#(v i), enc (v i)))
  have hkey_inj : Function.Injective key := by
    intro i j h
    have hpair := congr_arg ofLex h
    have htag : tag i = tag j := congr_arg Prod.fst hpair
    have hv : v i = v j :=
      enc.injective (congr_arg (Prod.snd ∘ ofLex ∘ Prod.snd) hpair)
    rcases i with F₁ | H₁ | G₁ <;> rcases j with F₂ | H₂ | G₂
    · exact congr_arg Sum.inl (Subtype.ext hv)
    · simp only [tag, Sum.elim_inl, Sum.elim_inr] at htag; omega
    · simp only [tag, Sum.elim_inl, Sum.elim_inr] at htag; omega
    · simp only [tag, Sum.elim_inl, Sum.elim_inr] at htag; omega
    · exact congr_arg (Sum.inr ∘ Sum.inl) (Subtype.ext hv)
    · simp only [tag, Sum.elim_inl, Sum.elim_inr] at htag; omega
    · simp only [tag, Sum.elim_inl, Sum.elim_inr] at htag; omega
    · simp only [tag, Sum.elim_inl, Sum.elim_inr] at htag; omega
    · exact congr_arg (Sum.inr ∘ Sum.inr) (Subtype.ext hv)
  let instLO : LinearOrder ι := LinearOrder.lift' key hkey_inj
  refine @linearIndependent_pi_of_eval_triangular ℝ ι (Finset α) _ _ instLO
    (fun i ↦ evalCharVecLinearMap ℝ α (shadowClaimMvPoly d ℱ B i)) v ?_ ?_
  · rintro (F | H | G)
    · rw [evalCharVecLinearMap_apply, shadowClaimMvPoly_inl]
      change MvPolynomial.eval (charVec ℝ F.1) (forbiddenMvPoly ℝ F.1 (B F.1)) ≠ 0
      rw [eval_charVec_forbiddenMvPoly_self (hB F.1 F.2).ssubset]
      exact neg_ne_zero.mpr one_ne_zero
    · rw [evalCharVecLinearMap_apply, shadowClaimMvPoly_inr_inl]
      change MvPolynomial.eval (charVec ℝ H.1) (degDropMvPoly ℝ d H.1) ≠ 0
      rw [eval_charVec_degDropMvPoly_self]
      have hHlt : (#H.1 : ℝ) < (d : ℝ) := Nat.cast_lt.mpr (mem_filter.mp H.2).2
      linarith
    · rw [evalCharVecLinearMap_apply, shadowClaimMvPoly_inr_inr]
      change MvPolynomial.eval (charVec ℝ G.1) (setMonomialMvPoly ℝ G.1) ≠ 0
      rw [eval_charVec_setMonomialMvPoly, ite_eq_left Subset.rfl]
      exact one_ne_zero
  · intro i j hlt
    have hlt_lex : key j < key i := hlt
    have hne_ji : j ≠ i := fun heq ↦ hlt_lex.ne (congr_arg key heq)
    obtain ⟨htag_le, htag_eq⟩ := Prod.Lex.toLex_lt_toLex'.mp hlt_lex
    rcases i with Fi | Hi | Gi <;> rcases j with Fj | Hj | Gj
    · have hFne : Fj.1 ≠ Fi.1 := fun heq ↦ hne_ji (congr_arg Sum.inl (Subtype.ext heq))
      rw [evalCharVecLinearMap_apply, shadowClaimMvPoly_inl]
      change MvPolynomial.eval (charVec ℝ Fj.1) (forbiddenMvPoly ℝ Fi.1 (B Fi.1)) = 0
      rw [eval_charVec_forbiddenMvPoly_of_card_eq_of_ne (hB Fi.1 Fi.2).subset
        ((hℱ Fj.2).trans (hℱ Fi.2).symm) hFne, ite_eq_right ((hB Fi.1 Fi.2).inter_ne_right Fj.2)]
    · simp only [tag, Sum.elim_inl, Sum.elim_inr] at htag_le; omega
    · simp only [tag, Sum.elim_inl, Sum.elim_inr] at htag_le; omega
    · rw [evalCharVecLinearMap_apply, shadowClaimMvPoly_inr_inl]
      change MvPolynomial.eval (charVec ℝ Fj.1) (degDropMvPoly ℝ d Hi.1) = 0
      exact eval_charVec_degDropMvPoly_of_card_eq Hi.1 (hℱ Fj.2)
    · have hHle : #Hj.1 ≤ #Hi.1 := (Prod.Lex.toLex_lt_toLex'.mp (htag_eq rfl)).1
      have hHne : Hj.1 ≠ Hi.1 :=
        fun heq ↦ hne_ji (congr_arg (Sum.inr ∘ Sum.inl) (Subtype.ext heq))
      have hnot_sub : ¬ Hi.1 ⊆ Hj.1 :=
        fun hsub ↦ hHne (eq_of_subset_of_card_le hsub hHle).symm
      rw [evalCharVecLinearMap_apply, shadowClaimMvPoly_inr_inl]
      change MvPolynomial.eval (charVec ℝ Hj.1) (degDropMvPoly ℝ d Hi.1) = 0
      rw [eval_charVec_degDropMvPoly, ite_eq_right hnot_sub]
    · simp only [tag, Sum.elim_inl, Sum.elim_inr] at htag_le; omega
    · obtain ⟨hGi_pow, hGi_not_shad⟩ := mem_sdiff.mp Gi.2
      have hGi_card : #Gi.1 = d := (mem_powersetCard.mp hGi_pow).2
      have hnot_sub : ¬ Gi.1 ⊆ Fj.1 := fun hsub ↦
        hGi_not_shad ((mem_shadow_iff_card_eq_and_exists_subset hℱ).mpr
          ⟨hGi_card, Fj.1, Fj.2, hsub⟩)
      rw [evalCharVecLinearMap_apply, shadowClaimMvPoly_inr_inr]
      change MvPolynomial.eval (charVec ℝ Fj.1) (setMonomialMvPoly ℝ Gi.1) = 0
      rw [eval_charVec_setMonomialMvPoly, ite_eq_right hnot_sub]
    · have hGi_card : #Gi.1 = d := (mem_powersetCard.mp (mem_sdiff.mp Gi.2).1).2
      have hHj_lt : #Hj.1 < d := (mem_filter.mp Hj.2).2
      have hnot_sub : ¬ Gi.1 ⊆ Hj.1 := fun hsub ↦ by
        have hle := card_le_card hsub
        omega
      rw [evalCharVecLinearMap_apply, shadowClaimMvPoly_inr_inr]
      change MvPolynomial.eval (charVec ℝ Hj.1) (setMonomialMvPoly ℝ Gi.1) = 0
      rw [eval_charVec_setMonomialMvPoly, ite_eq_right hnot_sub]
    · have hGi_card : #Gi.1 = d := (mem_powersetCard.mp (mem_sdiff.mp Gi.2).1).2
      have hGj_card : #Gj.1 = d := (mem_powersetCard.mp (mem_sdiff.mp Gj.2).1).2
      have hGne : Gj.1 ≠ Gi.1 :=
        fun heq ↦ hne_ji (congr_arg (Sum.inr ∘ Sum.inr) (Subtype.ext heq))
      have hnot_sub : ¬ Gi.1 ⊆ Gj.1 := fun hsub ↦
        hGne (eq_of_subset_of_card_le hsub (hGj_card.trans hGi_card.symm).le).symm
      rw [evalCharVecLinearMap_apply, shadowClaimMvPoly_inr_inr]
      change MvPolynomial.eval (charVec ℝ Gj.1) (setMonomialMvPoly ℝ Gi.1) = 0
      rw [eval_charVec_setMonomialMvPoly, ite_eq_right hnot_sub]

/-- If `ℱ` is `(d + 1)`-uniform and `B F` is a forbidden subset of `F` in `ℱ` for every `F ∈ ℱ`,
then the combined polynomial family `shadowClaimMvPoly d ℱ B` is `ℝ`-linearly independent in
`MvPolynomial α ℝ`. -/
theorem linearIndependent_shadowClaimMvPoly {d : ℕ} {ℱ : Finset (Finset α)}
    {B : Finset α → Finset α} (hℱ : (ℱ : Set (Finset α)).Sized (d + 1))
    (hB : ∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F)) :
    LinearIndependent ℝ (shadowClaimMvPoly d ℱ B) :=
  LinearIndependent.of_comp (evalCharVecLinearMap ℝ α)
    (linearIndependent_evalCharVecLinearMap_shadowClaimMvPoly hℱ hB)

end ShadowClaimMvPoly

/-! ### 3. Shadow cardinality lower bounds and Katona's shadow remark -/

section ShadowBound

private lemma shadow_subset_powersetCard_univ {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {d : ℕ} (hℱ : (ℱ : Set (Finset α)).Sized (d + 1)) :
    ∂ ℱ ⊆ powersetCard d (univ : Finset α) := fun T hT ↦
  mem_powersetCard.mpr ⟨subset_univ T, (mem_shadow_iff_card_eq_and_exists_subset hℱ).mp hT |>.1⟩

/-- Over any ground type `α` with `[DecidableEq α]`, if `ℱ` is `(d + 1)`-uniform and `B F` is a
forbidden subset of `F` in `ℱ` for every `F ∈ ℱ`, then `#ℱ ≤ #(∂ ℱ)`. -/
theorem card_le_card_shadow_of_sized_hasForbiddenSubset {α : Type*} [DecidableEq α] {d : ℕ}
    {ℱ : Finset (Finset α)} {B : Finset α → Finset α}
    (hℱ : (ℱ : Set (Finset α)).Sized (d + 1))
    (hB : ∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F)) :
    #ℱ ≤ #(∂ ℱ) := by
  let U : Finset α := ℱ.sup id
  let emb : ↥U ↪ α := Function.Embedding.subtype (· ∈ U)
  let restrictU : Finset α → Finset ↥U := fun S ↦ U.attach.filter (fun x ↦ x.1 ∈ S)
  have hsubU : ∀ ⦃F : Finset α⦄, F ∈ ℱ → F ⊆ U := fun F hF ↦ le_sup (f := id) hF
  have hmap_restrictU : ∀ ⦃S : Finset α⦄, S ⊆ U → (restrictU S).map emb = S := by
    intro S hSU
    ext a
    simp only [restrictU, emb, mem_map, mem_filter, mem_attach, true_and,
      Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨x, _, hxS, hxa⟩ ↦ hxa ▸ hxS, fun haS ↦ ⟨a, hSU haS, haS, rfl⟩⟩
  have hinj_ℱ : Set.InjOn restrictU (ℱ : Set (Finset α)) := fun F₁ hF₁ F₂ hF₂ heq ↦ by
    rw [← hmap_restrictU (hsubU (mem_coe.mp hF₁)), ← hmap_restrictU (hsubU (mem_coe.mp hF₂)), heq]
  let ℱ' : Finset (Finset ↥U) := ℱ.image restrictU
  let B' : Finset ↥U → Finset ↥U := fun F' ↦ restrictU (B (F'.map emb))
  have hℱ'_card : #ℱ' = #ℱ := card_image_of_injOn hinj_ℱ
  have hℱ'_sz : (ℱ' : Set (Finset ↥U)).Sized (d + 1) := by
    intro F' hF'
    obtain ⟨F, hF, rfl⟩ := mem_image.mp (mem_coe.mp hF')
    rw [← card_map emb, hmap_restrictU (hsubU hF)]
    exact hℱ hF
  have hB' : ∀ F' ∈ ℱ', ℱ'.HasForbiddenSubset F' (B' F') := by
    intro F' hF'
    obtain ⟨F, hF, rfl⟩ := mem_image.mp hF'
    have hFU : F ⊆ U := hsubU hF
    have hBF_U : B F ⊆ U := (hB F hF).subset.trans hFU
    have hB'F : B' (restrictU F) = restrictU (B F) := by
      simp only [B', hmap_restrictU hFU]
    rw [hB'F, hasForbiddenSubset_iff]
    refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      simp only [restrictU, mem_filter, mem_attach, true_and] at hx ⊢
      exact (hB F hF).subset hx
    · intro heq
      have hmap_eq := congr_arg (Finset.map emb) heq
      rw [hmap_restrictU hBF_U, hmap_restrictU hFU] at hmap_eq
      exact (hB F hF).ssubset.ne hmap_eq
    · intro G' hG' hinter
      obtain ⟨G, hG, rfl⟩ := mem_image.mp hG'
      have hmap_eq := congr_arg (Finset.map emb) hinter
      rw [map_inter, hmap_restrictU (hsubU hG), hmap_restrictU hFU,
        hmap_restrictU hBF_U] at hmap_eq
      exact (hB F hF).inter_ne hG hmap_eq
  have hshad_eq : (∂ ℱ').image (Finset.map emb) = ∂ ℱ := by
    ext T
    rw [mem_image, mem_shadow_iff]
    constructor
    · rintro ⟨T', hT', rfl⟩
      obtain ⟨F', hF', x, hxF', rfl⟩ := mem_shadow_iff.mp hT'
      obtain ⟨F, hF, rfl⟩ := mem_image.mp hF'
      have hxF : x.1 ∈ F := (mem_filter.mp hxF').2
      exact ⟨F, hF, x.1, hxF, by rw [map_erase, hmap_restrictU (hsubU hF)]; rfl⟩
    · rintro ⟨F, hF, a, haF, rfl⟩
      have haU : a ∈ U := hsubU hF haF
      have hx_mem : (⟨a, haU⟩ : ↥U) ∈ restrictU F :=
        mem_filter.mpr ⟨mem_attach U ⟨a, haU⟩, haF⟩
      refine ⟨(restrictU F).erase ⟨a, haU⟩,
        erase_mem_shadow (mem_image_of_mem restrictU hF) hx_mem, ?_⟩
      rw [map_erase, hmap_restrictU (hsubU hF)]
      rfl
  have hshad_card : #(∂ ℱ') = #(∂ ℱ) := by
    rw [← hshad_eq, card_image_of_injective _ (map_injective emb)]
  let ι := ↥ℱ' ⊕ ↥(univ.filter (fun H : Finset ↥U ↦ #H < d)) ⊕
    ↥(powersetCard d (univ : Finset ↥U) \ ∂ ℱ')
  let g : ι → multilinearSubmodule ℝ ↥U d := fun i ↦
    ⟨evalCharVecLinearMap ℝ ↥U (shadowClaimMvPoly d ℱ' B' i),
      evalCharVecLinearMap_shadowClaimMvPoly_mem_multilinearSubmodule hℱ'_sz
        (fun F' hF' ↦ (hB' F' hF').ssubset) i⟩
  have hli : LinearIndependent ℝ g :=
    LinearIndependent.of_comp (multilinearSubmodule ℝ ↥U d).subtype
      (linearIndependent_evalCharVecLinearMap_shadowClaimMvPoly hℱ'_sz hB')
  have hdim := hli.fintype_card_le_finrank
  rw [finrank_multilinearSubmodule, sum_range_succ] at hdim
  have hcard_ι : Fintype.card ι =
      #ℱ' + (∑ i ∈ range d, (Fintype.card ↥U).choose i) +
        #(powersetCard d (univ : Finset ↥U) \ ∂ ℱ') := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
      ← add_assoc]
    congr 2
    exact card_filter_card_lt_eq_sum_choose d
  have hsdiff :
      #(powersetCard d (univ : Finset ↥U) \ ∂ ℱ') + #(∂ ℱ') = (Fintype.card ↥U).choose d := by
    rw [card_sdiff_add_card_eq_card (shadow_subset_powersetCard_univ hℱ'_sz), card_powersetCard,
      card_univ]
  omega

/-- **Shadow Upper Bound for VC-Bounded Uniform Families**: over any ground type `α` with
`[DecidableEq α]`, every `(d + 1)`-uniform finite set family `ℱ` of VC-dimension at most `d`
satisfies `#ℱ ≤ #(∂ ℱ)`. -/
theorem card_le_card_shadow_of_sized_vcDim_le {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    {d : ℕ} (hℱ : (ℱ : Set (Finset α)).Sized (d + 1)) (hvc : ℱ.vcDim ≤ d) :
    #ℱ ≤ #(∂ ℱ) := by
  have hforb := exists_hasForbiddenSubset_of_sized_vcDim_le hℱ hvc
  let B : Finset α → Finset α := fun F ↦ if hF : F ∈ ℱ then (hforb F hF).choose else ∅
  have hB : ∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F) := fun F hF ↦ by
    simpa only [B, dite_eq_left hF] using (hforb F hF).choose_spec
  exact card_le_card_shadow_of_sized_hasForbiddenSubset hℱ hB

/-- On a finite ground type `α`, every subfamily `ℱ ⊆ powersetCard (d + 1) univ` of VC-dimension
at most `d` satisfies `#ℱ ≤ #(∂ ℱ)`. -/
theorem card_le_card_shadow_of_subset_powersetCard_vcDim_le {α : Type*} [Fintype α]
    [DecidableEq α] {ℱ : Finset (Finset α)} {d : ℕ}
    (hℱ : ℱ ⊆ powersetCard (d + 1) (univ : Finset α)) (hvc : ℱ.vcDim ≤ d) :
    #ℱ ≤ #(∂ ℱ) :=
  card_le_card_shadow_of_sized_vcDim_le
    ((Set.sized_powersetCard univ (d + 1)).mono (coe_subset.mpr hℱ)) hvc

/-- Every `(d + 1)`-uniform intersecting finite set family `ℱ` has VC-dimension at most `d`. -/
theorem vcDim_le_of_sized_intersecting {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    {d : ℕ} (hℱ : (ℱ : Set (Finset α)).Sized (d + 1))
    (hint : (ℱ : Set (Finset α)).Intersecting) :
    ℱ.vcDim ≤ d := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · rw [vcDim_empty]
    exact Nat.zero_le d
  · obtain ⟨S, hcard, hS⟩ := exists_shatters_card_eq_vcDim hne
    rw [← hcard]
    by_contra! hlt
    have hsh := shatters_iff_forall_subset_exists_inter_eq.mp hS
    obtain ⟨F₀, hF₀, hdisj⟩ := hsh ∅ (empty_subset S)
    obtain ⟨F₁, hF₁, hsub⟩ := hsh S Subset.rfl
    have hSF₁ : S = F₁ :=
      eq_of_subset_of_card_le (inter_eq_right.mp hsub) (by rw [hℱ hF₁]; omega)
    rw [hSF₁] at hdisj
    exact hint hF₀ hF₁ (disjoint_iff_inter_eq_empty.mpr hdisj)

/-- **Katona's Intersecting Shadow Bound (`t = 1`)**: every `(d + 1)`-uniform intersecting finite
set family `ℱ` satisfies `#ℱ ≤ #(∂ ℱ)`, proved via `card_le_card_shadow_of_sized_hasForbiddenSubset`
with the constant forbidden subset `∅`. -/
theorem card_le_card_shadow_of_sized_intersecting {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {d : ℕ} (hℱ : (ℱ : Set (Finset α)).Sized (d + 1))
    (hint : (ℱ : Set (Finset α)).Intersecting) :
    #ℱ ≤ #(∂ ℱ) := by
  refine card_le_card_shadow_of_sized_hasForbiddenSubset (B := fun _ ↦ ∅) hℱ fun F hF ↦ ?_
  rw [hasForbiddenSubset_iff]
  refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset F, fun heq ↦ ?_⟩, fun F' hF' hFF' ↦ ?_⟩
  · have hcard := congr_arg Finset.card heq
    rw [card_empty, hℱ hF] at hcard
    omega
  · exact hint hF' hF (disjoint_iff_inter_eq_empty.mpr hFF')

end ShadowBound

/-! ### 4. Frankl–Pach upper bound via the shadow inequality -/

section FranklPachViaShadow

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- On a finite ground type `α`, if `ℱ` is `(d + 1)`-uniform and `#ℱ ≤ #(∂ ℱ)`, then
`#ℱ ≤ (Fintype.card α).choose d`. -/
theorem card_le_choose_of_card_le_card_shadow {ℱ : Finset (Finset α)} {d : ℕ}
    (hℱ : (ℱ : Set (Finset α)).Sized (d + 1)) (hshad : #ℱ ≤ #(∂ ℱ)) :
    #ℱ ≤ (Fintype.card α).choose d := by
  calc
    #ℱ ≤ #(∂ ℱ) := hshad
    _ ≤ #(powersetCard d (univ : Finset α)) := card_le_card (shadow_subset_powersetCard_univ hℱ)
    _ = (Fintype.card α).choose d := by rw [card_powersetCard, card_univ]

/-- **Frankl–Pach Upper Bound**: on a finite ground type `α`, every subfamily
`ℱ ⊆ powersetCard (d + 1) univ` of VC-dimension at most `d` satisfies
`#ℱ ≤ (Fintype.card α).choose d`. -/
theorem card_le_choose_of_subset_powersetCard_vcDim_le {ℱ : Finset (Finset α)} {d : ℕ}
    (hℱ : ℱ ⊆ powersetCard (d + 1) (univ : Finset α)) (hvc : ℱ.vcDim ≤ d) :
    #ℱ ≤ (Fintype.card α).choose d :=
  card_le_choose_of_card_le_card_shadow
    ((Set.sized_powersetCard univ (d + 1)).mono (coe_subset.mpr hℱ))
    (card_le_card_shadow_of_subset_powersetCard_vcDim_le hℱ hvc)

end FranklPachViaShadow

/-! ### 5. Optimality of `n ≥ 2d + 2` at `n = 2d + 1` -/

section SharpnessAtTwoDPlusOne

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Whenever `Fintype.card α ≤ 2 * d + 1`, the full `(d + 1)`-uniform family
`powersetCard (d + 1) univ` has VC-dimension at most `d`, because the complement of any subset `S`
of size at least `d + 1` has size at most `d` and therefore contains no `(d + 1)`-element set. -/
theorem vcDim_powersetCard_succ_le_of_card_le {d : ℕ} (hcard : Fintype.card α ≤ 2 * d + 1) :
    (powersetCard (d + 1) (univ : Finset α)).vcDim ≤ d := by
  let ℱ : Finset (Finset α) := powersetCard (d + 1) univ
  rcases ℱ.eq_empty_or_nonempty with hemp | hne
  · change ℱ.vcDim ≤ d
    rw [hemp, vcDim_empty]
    exact Nat.zero_le d
  · obtain ⟨S, hScard, hS⟩ := exists_shatters_card_eq_vcDim hne
    change ℱ.vcDim ≤ d
    rw [← hScard]
    by_contra! hlt
    obtain ⟨F, hF, hFS⟩ :=
      (shatters_iff_forall_subset_exists_inter_eq.mp hS) ∅ (empty_subset S)
    have hFcard : #F = d + 1 := (mem_powersetCard.mp hF).2
    have hsub : F ⊆ univ \ S :=
      subset_sdiff.mpr ⟨subset_univ F, disjoint_iff_inter_eq_empty.mpr hFS⟩
    have hle : #F ≤ #(univ \ S) := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ S), card_univ, hFcard] at hle
    omega

/-- **Sharpness at `n = 2 * d + 1`**: for every `d : ℕ`, when `Fintype.card α = 2 * d + 1`, the
full `(d + 1)`-uniform family `ℱ = powersetCard (d + 1) univ` is `(d + 1)`-uniform, has
VC-dimension at most `d`, and attains `#ℱ = #(∂ ℱ) = (Fintype.card α).choose d`. -/
theorem sized_vcDim_le_and_card_powersetCard_succ_of_card_eq {d : ℕ}
    (hn : Fintype.card α = 2 * d + 1) :
    let ℱ : Finset (Finset α) := powersetCard (d + 1) univ
    (ℱ : Set (Finset α)).Sized (d + 1) ∧
      ℱ.vcDim ≤ d ∧
      #ℱ = #(∂ ℱ) ∧
      #ℱ = (Fintype.card α).choose d := by
  dsimp only
  have hcard_ℱ : #(powersetCard (d + 1) (univ : Finset α)) = (Fintype.card α).choose d := by
    rw [card_powersetCard, card_univ, hn,
      ← Nat.choose_symm (by omega : d + 1 ≤ 2 * d + 1)]
    congr 1
    omega
  have hshad : ∂ (powersetCard (d + 1) (univ : Finset α)) =
      powersetCard d (univ : Finset α) :=
    shadow_powersetCard (Nat.succ_pos d) (by rw [card_univ, hn]; omega)
  have hcard_shad : #(∂ (powersetCard (d + 1) (univ : Finset α))) =
      (Fintype.card α).choose d := by
    rw [hshad, card_powersetCard, card_univ]
  exact ⟨Set.sized_powersetCard univ (d + 1), vcDim_powersetCard_succ_le_of_card_le hn.le,
    hcard_ℱ.trans hcard_shad.symm, hcard_ℱ⟩

end SharpnessAtTwoDPlusOne

/-! ### 6. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 6` at `d = 2` (`n = 2 * d + 2`): the `3`-uniform star
family `ℱ = (powersetCard 3 univ).filter ((0 : Fin 6) ∈ ·)` is `(2 + 1)`-uniform, intersecting,
and of VC-dimension at most `2`, its combined polynomial system `shadowClaimMvPoly 2 ℱ (fun _ ↦ ∅)`
is `ℝ`-linearly independent, and `0 < #ℱ ≤ #(∂ ℱ)`. -/
theorem exists_nontrivial_shadowClaimMvPoly_and_shadow_bound :
    Nontrivial (Fin 6) ∧
      ∃ (d : ℕ) (ℱ : Finset (Finset (Fin 6))) (B : Finset (Fin 6) → Finset (Fin 6)),
        1 ≤ d ∧
        (ℱ : Set (Finset (Fin 6))).Sized (d + 1) ∧
        ℱ.vcDim ≤ d ∧
        (∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F)) ∧
        LinearIndependent ℝ (shadowClaimMvPoly d ℱ B) ∧
        0 < #ℱ ∧
        #ℱ ≤ #(∂ ℱ) := by
  let ℱ : Finset (Finset (Fin 6)) :=
    (powersetCard 3 (univ : Finset (Fin 6))).filter ((0 : Fin 6) ∈ ·)
  have hsz : (ℱ : Set (Finset (Fin 6))).Sized (2 + 1) := fun F hF ↦
    (mem_powersetCard.mp (mem_filter.mp (mem_coe.mp hF)).1).2
  have hint : (ℱ : Set (Finset (Fin 6))).Intersecting := fun F hF G hG hdisj ↦
    Finset.disjoint_left.mp hdisj
      (mem_filter.mp (mem_coe.mp hF)).2 (mem_filter.mp (mem_coe.mp hG)).2
  have hvc : ℱ.vcDim ≤ 2 := vcDim_le_of_sized_intersecting hsz hint
  have hforb : ∀ F ∈ ℱ, ℱ.HasForbiddenSubset F ∅ := by
    intro F hF
    rw [hasForbiddenSubset_iff]
    refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨empty_subset F, fun heq ↦ ?_⟩, fun F' hF' hFF' ↦ ?_⟩
    · have hcard := congr_arg Finset.card heq
      rw [card_empty, hsz (mem_coe.mpr hF)] at hcard
      omega
    · exact hint (mem_coe.mpr hF') (mem_coe.mpr hF) (disjoint_iff_inter_eq_empty.mpr hFF')
  have hpos : 0 < #ℱ :=
    card_pos.mpr ⟨{0, 1, 2},
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by decide⟩, by decide⟩⟩
  exact ⟨inferInstance, 2, ℱ, fun _ ↦ ∅, by omega, hsz, hvc, hforb,
    linearIndependent_shadowClaimMvPoly hsz hforb, hpos,
    card_le_card_shadow_of_sized_vcDim_le hsz hvc⟩

/-- Hypothesis-sharpness counterexamples on `[Nontrivial]` finite types:
1. Dropping `ℱ.vcDim ≤ d`: on `Fin 5` at `d = 1`, `ℱ = powersetCard 2 univ` is `(1 + 1)`-uniform
   with `#ℱ = 10` and `#(∂ ℱ) = 5`, so `#(∂ ℱ) < #ℱ` (`1 < ℱ.vcDim`).
2. Dropping `(ℱ : Set (Finset α)).Sized (d + 1)`: on `Fin 2` at `d = 1`, `{∅}` has
   `{∅}.vcDim = 0 ≤ 1`, yet `#(∂ {∅}) = 0 < 1 = #{∅}`. -/
theorem exists_nontrivial_shadow_bound_counterexamples :
    (Nontrivial (Fin 5) ∧
      let ℱ : Finset (Finset (Fin 5)) := powersetCard 2 univ
      (ℱ : Set (Finset (Fin 5))).Sized (1 + 1) ∧ 1 < ℱ.vcDim ∧ #(∂ ℱ) < #ℱ) ∧
    (Nontrivial (Fin 2) ∧
      ({∅} : Finset (Finset (Fin 2))).vcDim ≤ 1 ∧
      #(∂ ({∅} : Finset (Finset (Fin 2)))) < #({∅} : Finset (Finset (Fin 2)))) := by
  refine ⟨⟨inferInstance, ?_⟩, ⟨inferInstance, ?_, ?_⟩⟩
  · dsimp only
    have hsz : (powersetCard 2 (univ : Finset (Fin 5)) : Set (Finset (Fin 5))).Sized 2 :=
      Set.sized_powersetCard univ 2
    have hshad : ∂ (powersetCard 2 (univ : Finset (Fin 5))) =
        powersetCard 1 (univ : Finset (Fin 5)) :=
      shadow_powersetCard (by omega) (by decide)
    have hlt_shad : #(∂ (powersetCard 2 (univ : Finset (Fin 5)))) <
        #(powersetCard 2 (univ : Finset (Fin 5))) := by
      rw [hshad, card_powersetCard, card_powersetCard, card_univ]
      decide
    have hvc : 1 < (powersetCard 2 (univ : Finset (Fin 5))).vcDim := by
      by_contra! hle
      exact hlt_shad.not_ge (card_le_card_shadow_of_sized_vcDim_le hsz hle)
    exact ⟨hsz, hvc, hlt_shad⟩
  · rw [vcDim_singleton]
    exact Nat.zero_le 1
  · rw [shadow_singleton_empty, card_empty, card_singleton]
    exact Nat.zero_lt_one

end Witnesses

end Papers.arxiv_2412_11901
