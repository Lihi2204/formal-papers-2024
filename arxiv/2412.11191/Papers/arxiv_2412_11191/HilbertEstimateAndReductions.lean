module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Piotr Koszmider,
   "Products of C*-algebras that do not embed into the Calkin algebra", arXiv:2412.11191,
   https://arxiv.org/abs/2412.11191, DOI: https://doi.org/10.4064/fm250516-22-9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11191.BooleanQuotientAndProjections

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Hilbert-Space Contradiction Estimate, $Fin_1(\sqrt{\mathbb{Q}})$ Enumeration, and Reductions

Reusable Hilbert-space estimates, countable enumeration of $Fin_1(\sqrt{\mathbb{Q}})$, trivial-ideal
reduced-product identification, and Calkin non-degeneracy for Damian Głodkowski and Piotr
Koszmider, *Products of C*-algebras that do not embed into the Calkin algebra*
(`arXiv:2412.11191`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_11191.countable_finOneSqrtRat`,
  `Papers.arxiv_2412_11191.infinite_finOneSqrtRat`,
  `Papers.arxiv_2412_11191.cardinal_mk_finOneSqrtRat`, and
  `Papers.arxiv_2412_11191.equivFinOneSqrtRatNat`: countability, infinitude, $\aleph_0$
  cardinality, and bijection with $\mathbb{N}$ for $Fin_1(\sqrt{\mathbb{Q}})$.
- `Papers.arxiv_2412_11191.norm_inner_proj_le_nineteen_hundredths` and
  `Papers.arxiv_2412_11191.false_of_proj_compact_estimates`: the final Cauchy–Schwarz inner
  product upper bound and contradiction closing Proposition `\label{non-compact}`.
- `Papers.arxiv_2412_11191.mem_reducedIdeal_bot_iff`,
  `Papers.arxiv_2412_11191.reducedProductBotStarAlgEquiv`, and
  `Papers.arxiv_2412_11191.exists_emb_reducedProduct_bot_product`: vanishing of the closed ideal
  $\bigoplus_{\{\emptyset\}} \mathcal{A}_n$ and canonical $*$-isomorphism between
  $\prod_{n \in \mathbb{N}} \mathcal{A}_n / \bigoplus_{\{\emptyset\}} \mathcal{A}_n$ and
  $\prod_{n \in \mathbb{N}} \mathcal{A}_n$.
- `Papers.arxiv_2412_11191.nontrivial_calkinAlgebra`,
  `Papers.arxiv_2412_11191.calkinMk_one_ne_zero`, and
  `Papers.arxiv_2412_11191.one_notMem_compactTwoSidedIdeal`: nontriviality of the Calkin algebra
  $\mathcal{Q}(\ell_2)$ and non-compactness of the identity on $\ell_2$.

## Source correspondence

- Definition `\label{def-fin}` and Section 3 enumeration of $Fin_1(\sqrt{\mathbb{Q}})$:
  `countable_finOneSqrtRat`, `infinite_finOneSqrtRat`, `equivFinOneSqrtRatNat`.
- Proposition `\label{non-compact}` (`main.tex`, equations (27)–(30) and final displayed chain):
  `norm_inner_proj_le_nineteen_hundredths`, `false_of_proj_compact_estimates`.
- Corollary `\label{cor_products}` (specializing $\mathcal{I}$ to $\{\emptyset\}$):
  `mem_reducedIdeal_bot_iff`, `reducedProductBotStarAlgEquiv`,
  `exists_emb_reducedProduct_bot_product`.
-/

public section

open Set
open scoped CStarAlgebra ENNReal InnerProductSpace lp

namespace Papers.arxiv_2412_11191

/-! ### 1. Countably Infinite Enumeration of $Fin_1(\sqrt{\mathbb{Q}})$ -/

section EnumerationFinOneSqrtRat

/-- Explicit bijection between normalized finite rational-square-root codes `FinOneSqrtRatCode`
and the subtype `↥FinOneSqrtRat`. -/
@[expose] noncomputable def equivFinOneSqrtRatCode : FinOneSqrtRatCode ≃ ↥FinOneSqrtRat :=
  Equiv.ofBijective FinOneSqrtRatCode.toFinOneSqrtRat
    ⟨FinOneSqrtRatCode.toFinOneSqrtRat_injective, FinOneSqrtRatCode.toFinOneSqrtRat_surjective⟩

/-- Evaluation of `equivFinOneSqrtRatCode` agrees with `FinOneSqrtRatCode.toFinOneSqrtRat`. -/
@[simp]
theorem equivFinOneSqrtRatCode_apply (code : FinOneSqrtRatCode) :
    equivFinOneSqrtRatCode code = code.toFinOneSqrtRat := by
  rfl

/-- The carrier `↥FinOneSqrtRat` of $Fin_1(\sqrt{\mathbb{Q}})$ is countable. -/
theorem countable_finOneSqrtRat : Countable ↥FinOneSqrtRat :=
  Function.Surjective.countable FinOneSqrtRatCode.toFinOneSqrtRat_surjective

private noncomputable def basisFinOneSqrtRat (n : ℕ) : ↥FinOneSqrtRat :=
  ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1, single_mem_finOneSqrtRat n⟩

private lemma basisFinOneSqrtRat_injective : Function.Injective basisFinOneSqrtRat := by
  intro m n hmn
  by_contra hne
  have heval : (basisFinOneSqrtRat m).1 m = (basisFinOneSqrtRat n).1 m :=
    congrArg (fun x : ↥FinOneSqrtRat ↦ x.1 m) hmn
  simp only [basisFinOneSqrtRat, lp.single_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne hne] at heval
  exact one_ne_zero heval

/-- The carrier `↥FinOneSqrtRat` of $Fin_1(\sqrt{\mathbb{Q}})$ is infinite, witnessed by the
standard orthonormal basis vectors $e_n \in Fin_1(\sqrt{\mathbb{Q}})$. -/
theorem infinite_finOneSqrtRat : Infinite ↥FinOneSqrtRat :=
  Infinite.of_injective basisFinOneSqrtRat basisFinOneSqrtRat_injective

/-- The subtype `↥FinOneSqrtRat` has cardinality $\aleph_0$. -/
theorem cardinal_mk_finOneSqrtRat : Cardinal.mk ↥FinOneSqrtRat = Cardinal.aleph0 := by
  have : Infinite ↥FinOneSqrtRat := infinite_finOneSqrtRat
  exact Cardinal.mk_eq_aleph0 ↥FinOneSqrtRat

/-- There exists a bijection between `↥FinOneSqrtRat` and `ℕ`. -/
theorem equivFinOneSqrtRatNat : Nonempty (↥FinOneSqrtRat ≃ ℕ) :=
  Cardinal.eq.mp (cardinal_mk_finOneSqrtRat.trans Cardinal.mk_nat.symm)

end EnumerationFinOneSqrtRat

/-! ### 2. Section 3 Hilbert-Space Cauchy–Schwarz Contradiction -/

section HilbertContradiction

private lemma norm_proj_apply_le {P : L2 →L[ℂ] L2} (hP : IsStarProjection P) (x : L2) :
    ‖P x‖ ≤ ‖x‖ := by
  calc ‖P x‖ ≤ ‖P‖ * ‖x‖ := P.le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hP.norm_le (norm_nonneg x)
    _ = ‖x‖ := one_mul ‖x‖

private lemma inner_proj_left_eq_right {B : L2 →L[ℂ] L2} (hB : IsStarProjection B)
    (x y : L2) : inner ℂ (B x) y = inner ℂ x (B y) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, hB.isSelfAdjoint.adjoint_eq]

private lemma norm_mul_proj_eval_le {Q B₁ B₂ : L2 →L[ℂ] L2} {v : L2}
    (hB₁ : IsStarProjection B₁) (hB₂ : IsStarProjection B₂) :
    ‖(B₁ * B₂) (Q v)‖ ≤ ‖(B₁ * B₂) v‖ + ‖Q v - v‖ := by
  have hsplit : Q v = v + (Q v - v) := (add_sub_cancel v (Q v)).symm
  have hrem : ‖(B₁ * B₂) (Q v - v)‖ ≤ ‖Q v - v‖ := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact (norm_proj_apply_le hB₁ (B₂ (Q v - v))).trans (norm_proj_apply_le hB₂ (Q v - v))
  calc ‖(B₁ * B₂) (Q v)‖
      = ‖(B₁ * B₂) (v + (Q v - v))‖ := by rw [← hsplit]
    _ = ‖(B₁ * B₂) v + (B₁ * B₂) (Q v - v)‖ := by rw [map_add]
    _ ≤ ‖(B₁ * B₂) v‖ + ‖(B₁ * B₂) (Q v - v)‖ := norm_add_le _ _
    _ ≤ ‖(B₁ * B₂) v‖ + ‖Q v - v‖ := add_le_add_right hrem _

/-- Upper bound from the final displayed Cauchy–Schwarz chain in Proposition `\label{non-compact}`:
for star projections $P, Q, B_1, B_2 \in \mathcal{B}(\ell_2)$ and a unit vector $v \in \ell_2$
with $\|Q v\| > 99 / 100$, $\|(P - B_1 P) v\| \le 1 / 100$, $\|(Q - B_2 Q) v\| \le 1 / 100$, and
$\|B_1 B_2 v\| \le 1 / 100$, one has $|\langle P v, Q v \rangle| \le 19 / 100$. -/
theorem norm_inner_proj_le_nineteen_hundredths
    {P Q B₁ B₂ : L2 →L[ℂ] L2} {v : L2}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hB₁ : IsStarProjection B₁) (hB₂ : IsStarProjection B₂)
    (hv : ‖v‖ = 1)
    (hQv : (99 / 100 : ℝ) < ‖Q v‖)
    (hK₁ : ‖(P - B₁ * P) v‖ ≤ 1 / 100)
    (hK₂ : ‖(Q - B₂ * Q) v‖ ≤ 1 / 100)
    (hBB : ‖(B₁ * B₂) v‖ ≤ 1 / 100) :
    ‖inner ℂ (P v) (Q v)‖ ≤ 19 / 100 := by
  let K₁ : L2 →L[ℂ] L2 := P - B₁ * P
  let K₂ : L2 →L[ℂ] L2 := Q - B₂ * Q
  have hPv_le : ‖P v‖ ≤ 1 := (norm_proj_apply_le hP v).trans hv.le
  have hQv_le : ‖Q v‖ ≤ 1 := (norm_proj_apply_le hQ v).trans hv.le
  have hBP_le : ‖(B₁ * P) v‖ ≤ 1 := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact (norm_proj_apply_le hB₁ (P v)).trans hPv_le
  have hBQ_le : ‖(B₂ * Q) v‖ ≤ 1 := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact (norm_proj_apply_le hB₂ (Q v)).trans hQv_le
  have hQv_sub : ‖Q v - v‖ < 15 / 100 := norm_proj_sub_lt_of_gt hQ hv hQv
  have hP_decomp : P v = K₁ v + (B₁ * P) v := by
    dsimp [K₁]; rw [← add_apply, sub_add_cancel]
  have hQ_decomp : Q v = K₂ v + (B₂ * Q) v := by
    dsimp [K₂]; rw [← add_apply, sub_add_cancel]
  have hexpand : inner ℂ (P v) (Q v) =
      inner ℂ (K₁ v) (K₂ v) + inner ℂ (K₁ v) ((B₂ * Q) v) +
        inner ℂ ((B₁ * P) v) (K₂ v) + inner ℂ ((B₁ * P) v) ((B₂ * Q) v) := by
    rw [hP_decomp, hQ_decomp, inner_add_left, inner_add_right, inner_add_right]
    abel
  have htri : ‖inner ℂ (P v) (Q v)‖ ≤
      ‖inner ℂ (K₁ v) (K₂ v)‖ + ‖inner ℂ (K₁ v) ((B₂ * Q) v)‖ +
        ‖inner ℂ ((B₁ * P) v) (K₂ v)‖ + ‖inner ℂ ((B₁ * P) v) ((B₂ * Q) v)‖ := by
    rw [hexpand]
    have h1 := norm_add_le
      (inner ℂ (K₁ v) (K₂ v) + inner ℂ (K₁ v) ((B₂ * Q) v) + inner ℂ ((B₁ * P) v) (K₂ v))
      (inner ℂ ((B₁ * P) v) ((B₂ * Q) v))
    have h2 := norm_add_le
      (inner ℂ (K₁ v) (K₂ v) + inner ℂ (K₁ v) ((B₂ * Q) v))
      (inner ℂ ((B₁ * P) v) (K₂ v))
    have h3 := norm_add_le (inner ℂ (K₁ v) (K₂ v)) (inner ℂ (K₁ v) ((B₂ * Q) v))
    linarith
  have hterm1 : ‖inner ℂ (K₁ v) (K₂ v)‖ ≤ 1 / 100 := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (K₁ v) (K₂ v)
    have hmul : ‖K₁ v‖ * ‖K₂ v‖ ≤ (1 / 100) * (1 / 100) :=
      mul_le_mul hK₁ hK₂ (norm_nonneg (K₂ v)) (by norm_num)
    linarith
  have hterm2 : ‖inner ℂ (K₁ v) ((B₂ * Q) v)‖ ≤ 1 / 100 := by
    calc ‖inner ℂ (K₁ v) ((B₂ * Q) v)‖
        ≤ ‖K₁ v‖ * ‖(B₂ * Q) v‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ (1 / 100) * 1 := mul_le_mul hK₁ hBQ_le (norm_nonneg _) (by norm_num)
      _ = 1 / 100 := mul_one _
  have hterm3 : ‖inner ℂ ((B₁ * P) v) (K₂ v)‖ ≤ 1 / 100 := by
    calc ‖inner ℂ ((B₁ * P) v) (K₂ v)‖
        ≤ ‖(B₁ * P) v‖ * ‖K₂ v‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ 1 * (1 / 100) := mul_le_mul hBP_le hK₂ (norm_nonneg _) zero_le_one
      _ = 1 / 100 := one_mul _
  have hterm4 : ‖inner ℂ ((B₁ * P) v) ((B₂ * Q) v)‖ ≤ 16 / 100 := by
    have hadj : inner ℂ ((B₁ * P) v) ((B₂ * Q) v) = inner ℂ (P v) ((B₁ * B₂) (Q v)) := by
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact inner_proj_left_eq_right hB₁ (P v) (B₂ (Q v))
    rw [hadj]
    have hcs : ‖inner ℂ (P v) ((B₁ * B₂) (Q v))‖ ≤ ‖(B₁ * B₂) (Q v)‖ := by
      calc ‖inner ℂ (P v) ((B₁ * B₂) (Q v))‖
          ≤ ‖P v‖ * ‖(B₁ * B₂) (Q v)‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
        _ ≤ 1 * ‖(B₁ * B₂) (Q v)‖ := mul_le_mul_of_nonneg_right hPv_le (norm_nonneg _)
        _ = ‖(B₁ * B₂) (Q v)‖ := one_mul _
    have hbb_eval := norm_mul_proj_eval_le (v := v) (Q := Q) hB₁ hB₂
    linarith
  linarith

/-- Final Hilbert-space contradiction in Proposition `\label{non-compact}`: no unit vector
$v \in \ell_2$ and star projections $P, Q, B_1, B_2 \in \mathcal{B}(\ell_2)$ can simultaneously
satisfy $\|P v\| > 99 / 100$, $\|Q v\| > 99 / 100$, $\|(P - B_1 P) v\| < 1 / 100$,
$\|(Q - B_2 Q) v\| < 1 / 100$, and $\|B_1 B_2 v\| \le 1 / 100$. -/
theorem false_of_proj_compact_estimates
    {P Q B₁ B₂ : L2 →L[ℂ] L2} {v : L2}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hB₁ : IsStarProjection B₁) (hB₂ : IsStarProjection B₂)
    (hv : ‖v‖ = 1)
    (hPv : (99 / 100 : ℝ) < ‖P v‖)
    (hQv : (99 / 100 : ℝ) < ‖Q v‖)
    (hK₁ : ‖(P - B₁ * P) v‖ < 1 / 100)
    (hK₂ : ‖(Q - B₂ * Q) v‖ < 1 / 100)
    (hBB : ‖(B₁ * B₂) v‖ ≤ 1 / 100) : False := by
  have hlow : (1 / 2 : ℝ) < ‖inner ℂ (P v) (Q v)‖ :=
    norm_inner_proj_gt_of_gt hP hQ hv hPv hQv
  have hupp : ‖inner ℂ (P v) (Q v)‖ ≤ 19 / 100 :=
    norm_inner_proj_le_nineteen_hundredths hP hQ hB₁ hB₂ hv hQv hK₁.le hK₂.le hBB
  linarith

end HilbertContradiction

/-! ### 3. Trivial-Ideal Reduced Product and Corollary `\label{cor_products}` Bridge -/

section ReducedProductBot

universe u

private lemma mem_bot_ideal_set_nat_iff {s : Set ℕ} :
    s ∈ (⊥ : Order.Ideal (Set ℕ)) ↔ s = ∅ := by
  constructor
  · intro hs
    have hprin : s ∈ Order.Ideal.principal (∅ : Set ℕ) :=
      (bot_le : (⊥ : Order.Ideal (Set ℕ)) ≤ Order.Ideal.principal (∅ : Set ℕ)) hs
    exact Set.subset_empty_iff.mp (Order.Ideal.mem_principal.mp hprin)
  · rintro rfl
    obtain ⟨t, ht⟩ := (⊥ : Order.Ideal (Set ℕ)).nonempty
    exact (⊥ : Order.Ideal (Set ℕ)).lower (Set.empty_subset t) ht

/-- A bounded sequence in `lp A ⊤` has support in `(⊥ : Order.Ideal (Set ℕ))` if and only if it is
zero. -/
theorem mem_reducedRawIdeal_bot_iff {A : ℕ → Type u} [∀ n, NonUnitalCStarAlgebra (A n)]
    {a : lp A ⊤} :
    a ∈ reducedRawIdeal A (⊥ : Order.Ideal (Set ℕ)) ↔ a = 0 := by
  rw [mem_reducedRawIdeal_iff, mem_bot_ideal_set_nat_iff]
  constructor
  · intro hsupp
    ext n
    by_contra han
    have hmem : n ∈ ({k : ℕ | a k ≠ 0} : Set ℕ) := han
    rw [hsupp] at hmem
    exact Set.notMem_empty n hmem
  · rintro rfl
    ext n
    simp

/-- For the bottom ideal `⊥ = {∅}` on `Set ℕ`, the closed reduced ideal
`reducedIdeal A (⊥ : Order.Ideal (Set ℕ))` contains only `0`. -/
@[simp, grind =]
theorem mem_reducedIdeal_bot_iff {A : ℕ → Type u} [∀ n, NonUnitalCStarAlgebra (A n)]
    {a : lp A ⊤} :
    a ∈ reducedIdeal A (⊥ : Order.Ideal (Set ℕ)) ↔ a = 0 := by
  rw [mem_reducedIdeal_iff]
  have hset : {b : lp A ⊤ | {n : ℕ | b n ≠ 0} ∈ (⊥ : Order.Ideal (Set ℕ))} = {(0 : lp A ⊤)} := by
    ext b
    simpa [Set.mem_singleton_iff] using (mem_reducedRawIdeal_bot_iff (A := A) (a := b))
  rw [hset, closure_singleton, Set.mem_singleton_iff]

/-- Canonical $*$-algebra isomorphism between the quotient by `reducedIdeal A ⊥` and the full
$C^*$-product `lp A ⊤`. -/
noncomputable def reducedProductBotStarAlgEquiv
    (A : ℕ → Type u) [∀ n, NonUnitalCStarAlgebra (A n)] :
    ((lp A ⊤) ⧸ reducedIdeal A (⊥ : Order.Ideal (Set ℕ))) ≃⋆ₐ[ℂ] lp A ⊤ where
  toFun :=
    TwoSidedIdeal.Quotient.liftStarAlgHom (reducedIdeal A (⊥ : Order.Ideal (Set ℕ)))
      (NonUnitalStarAlgHom.id ℂ (lp A ⊤)) fun _ ha ↦ mem_reducedIdeal_bot_iff.mp ha
  invFun := TwoSidedIdeal.Quotient.mkStarAlgHom (reducedIdeal A (⊥ : Order.Ideal (Set ℕ)))
  left_inv x := by
    obtain ⟨a, rfl⟩ :=
      TwoSidedIdeal.Quotient.mk_surjective (reducedIdeal A (⊥ : Order.Ideal (Set ℕ))) x
    simp [TwoSidedIdeal.Quotient.mkStarAlgHom_apply]
  right_inv a := by
    simp [TwoSidedIdeal.Quotient.mkStarAlgHom_apply]
  map_mul' := map_mul _
  map_add' := map_add _
  map_smul' := map_smul _
  map_star' := map_star _

/-- `reducedProductBotStarAlgEquiv` sends the quotient class of `a` back to `a`. -/
@[simp]
theorem reducedProductBotStarAlgEquiv_mk
    (A : ℕ → Type u) [∀ n, NonUnitalCStarAlgebra (A n)] (a : lp A ⊤) :
    reducedProductBotStarAlgEquiv A
      (TwoSidedIdeal.Quotient.mk (reducedIdeal A (⊥ : Order.Ideal (Set ℕ))) a) = a := by
  simp [reducedProductBotStarAlgEquiv]

/-- Bridge for Corollary `\label{cor_products}`: the reduced product modulo the trivial ideal
`⊥ : Order.Ideal (Set ℕ)` embeds into the full product `lp A ⊤` via a non-unital $*$-algebra
homomorphism. -/
theorem exists_emb_reducedProduct_bot_product
    (A : ℕ → Type u) [∀ n, NonUnitalCStarAlgebra (A n)] :
    ∃ Ψ : ((lp A ⊤) ⧸ reducedIdeal A (⊥ : Order.Ideal (Set ℕ))) →⋆ₙₐ[ℂ] lp A ⊤,
      Function.Injective Ψ :=
  ⟨(reducedProductBotStarAlgEquiv A).toNonUnitalStarAlgHom,
    (reducedProductBotStarAlgEquiv A).injective⟩

end ReducedProductBot

/-! ### 4. Non-Degeneracy of the Calkin Algebra $\mathcal{Q}(\ell_2)$ -/

section NontrivialCalkin

/-- The Calkin algebra $\mathcal{Q}(\ell_2)$ is nontrivial. -/
theorem nontrivial_calkinAlgebra : Nontrivial (ContinuousLinearMap.CalkinAlgebra ℂ L2) := by
  obtain ⟨p, _, _, _, hne⟩ := hasContinuumOrthogonalProjections_calkin.exists_indexed_nonzero
  have hpos : (0 : Cardinal.{0}) < Cardinal.continuum.{0} :=
    Cardinal.aleph0_pos.trans Cardinal.aleph0_lt_continuum
  have hmk : Cardinal.mk Cardinal.continuum.{0}.out ≠ 0 := by
    rw [Cardinal.mk_out]
    exact hpos.ne'
  obtain ⟨α⟩ : Nonempty Cardinal.continuum.{0}.out := Cardinal.mk_ne_zero_iff.mp hmk
  exact ⟨⟨p α, 0, hne α⟩⟩

/-- The Calkin quotient class of the identity operator `1 : L2 →L[ℂ] L2` is nonzero. -/
theorem calkinMk_one_ne_zero :
    ContinuousLinearMap.calkinMk ℂ L2 (1 : L2 →L[ℂ] L2) ≠ 0 := by
  have : Nontrivial (ContinuousLinearMap.CalkinAlgebra ℂ L2) := nontrivial_calkinAlgebra
  rw [← ContinuousLinearMap.calkinStarAlgHom_apply, map_one]
  exact one_ne_zero

/-- The identity operator `1 : L2 →L[ℂ] L2` is not compact. -/
theorem one_notMem_compactTwoSidedIdeal :
    (1 : L2 →L[ℂ] L2) ∉ ContinuousLinearMap.compactTwoSidedIdeal ℂ L2 := by
  intro hmem
  apply calkinMk_one_ne_zero
  rw [ContinuousLinearMap.calkinMk_eq_quotientMk, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
  exact hmem

end NontrivialCalkin

end Papers.arxiv_2412_11191
