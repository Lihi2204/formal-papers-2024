module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Zaimi, "On the distances between
   Pisot numbers generating the same number field", arXiv:2402.06182,
   https://arxiv.org/abs/2402.06182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Papers.arxiv_2402_06182.TotallyRealLemmas

import PaperLib.NumberTheory.AlgebraicIntegers.RealWeil
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.QuadraticCharacter
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Index.Basic
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Characterization and Structure of Difference Sets for Totally Real Fields (Theorem 1.3)

This module formalizes Section 5 of Toufik Zaïmi, *On the distances between Pisot numbers
generating the same number field* (`arXiv:2402.06182v1`, lines 853--977), establishing all six
parts of Theorem 1.3 (lines 230--249) and the prime-degree Theorem 1.3(vi) criteria
(lines 252--255) for a totally real number field `K` of degree `d ≥ 2`:

- Theorem 1.3(i) (`diffSet_eq_smallConjSet_of_totallyReal`): $D_K = E_K$, proved by density of
  non-identity Pisot conjugates (`lemma_3_4_ii_pisot_conjugates_dense`).
- Theorem 1.3(ii) (`rootOfUnityTraceSet_eq_smallConjSet_inter_Ioo`,
  `rootOfUnityTraceSet_eq_diffSet_inter_Ioo`): $U_K = E_K \cap (0, 2) = D_K \cap (0, 2)$, proved
  via the Joukowsky--Weil polynomial lift `Polynomial.weilLiftPoly` and Kronecker's
  root-of-unity theorem.
- Theorem 1.3(iii) (`two_notMem_smallConjSet_of_totallyReal`,
  `salemTraceSet_union_rootOfUnityTraceSet`, `disjoint_salemTraceSet_rootOfUnityTraceSet`,
  `natDegree_of_mem_salemTraceSet`): $T_K$ and $U_K$ partition $D_K$, and every element of $T_K$
  is a Salem trace number of degree $d$.
- Theorem 1.3(iv) (`two_pow_le_ncard_consecDiffSet`): $\mathrm{card}(\mathcal{F}_K) \ge
  2^{d - 1}$, proved by sign-pattern approximation and infinite pigeonhole.
- Theorem 1.3(v) (`consecDiffSet_inter_Ioo_subset_rootOfUnityTraceSet`,
  `sInf_consecDiffSet_eq_sInf_rootOfUnityTraceSet`,
  `second_consecDiffSet_eq_second_rootOfUnityTraceSet`,
  `third_consecDiffSet_eq_third_rootOfUnityTraceSet`): $\mathcal{F}_K \cap (0, 2) \subseteq U_K$,
  $d_1 = u_1 \le 1$, $d_2 = u_2$ when $\mathrm{card}(U_K) \ge 2$, and the remark $d_3 = u_3$
  when $\mathrm{card}(U_K) \ge 3$ and $u_3$ is not a $\mathbb{N}$-linear combination of
  $u_1, u_2$.
- Theorem 1.3(vi) (`consecDiffSet_eq_one_and_second_eq_min_salemTraceSet`): when
  $\mathrm{card}(U_K) = 1$, $U_K = \{1\}$, $d_1 = 1$, and $d_2 = \min T_K$.
- Prime-degree Theorem 1.3(vi) criteria (`main.tex:252-254`):
  `rootOfUnityTraceSet_eq_one_of_prime_not_totient`, `theorem_1_3_vi_of_prime_not_totient`,
  `rootOfUnityTraceSet_eq_one_of_prime_large_discr`, `theorem_1_3_vi_of_prime_large_discr`, and
  `exists_discr_bound_theorem_1_3_vi_of_prime`.
- Cyclotomic non-embeddability erratum (`main.tex:254-255`):
  `erratum_main_tex_L254_branch_large_discr`, `erratum_main_tex_L254_branch_not_totient`, and
  `erratum_main_tex_L254_cyclotomic_embedding`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2402.06182».diffSet_eq_smallConjSet_of_totallyReal`
- `Papers.«arxiv-2402.06182».rootOfUnityTraceSet_eq_smallConjSet_inter_Ioo`
- `Papers.«arxiv-2402.06182».rootOfUnityTraceSet_eq_diffSet_inter_Ioo`
- `Papers.«arxiv-2402.06182».two_notMem_smallConjSet_of_totallyReal`
- `Papers.«arxiv-2402.06182».salemTraceSet_union_rootOfUnityTraceSet`
- `Papers.«arxiv-2402.06182».disjoint_salemTraceSet_rootOfUnityTraceSet`
- `Papers.«arxiv-2402.06182».natDegree_of_mem_salemTraceSet`
- `Papers.«arxiv-2402.06182».two_pow_le_ncard_consecDiffSet`
- `Papers.«arxiv-2402.06182».consecDiffSet_inter_Ioo_subset_rootOfUnityTraceSet`
- `Papers.«arxiv-2402.06182».sInf_consecDiffSet_eq_sInf_rootOfUnityTraceSet`
- `Papers.«arxiv-2402.06182».second_consecDiffSet_eq_second_rootOfUnityTraceSet`
- `Papers.«arxiv-2402.06182».third_consecDiffSet_eq_third_rootOfUnityTraceSet`
- `Papers.«arxiv-2402.06182».consecDiffSet_eq_one_and_second_eq_min_salemTraceSet`
- `Papers.«arxiv-2402.06182».rootOfUnityTraceSet_eq_one_of_prime_not_totient`
- `Papers.«arxiv-2402.06182».theorem_1_3_vi_of_prime_not_totient`
- `Papers.«arxiv-2402.06182».rootOfUnityTraceSet_eq_one_of_prime_large_discr`
- `Papers.«arxiv-2402.06182».theorem_1_3_vi_of_prime_large_discr`
- `Papers.«arxiv-2402.06182».exists_discr_bound_theorem_1_3_vi_of_prime`
- `Papers.«arxiv-2402.06182».erratum_main_tex_L254_branch_large_discr`
- `Papers.«arxiv-2402.06182».erratum_main_tex_L254_branch_not_totient`
- `Papers.«arxiv-2402.06182».erratum_main_tex_L254_cyclotomic_embedding`

## Source correspondence

- `main.tex` (`arXiv:2402.06182v1`, lines 230--255 and Section 5,
  lines 853--977).
-/

namespace Papers.arxiv_2402_06182

open Polynomial NumberField
open scoped IntermediateField

public section

section Helpers

private lemma minpoly_rat_algebraMap_real' {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (a : K) :
    minpoly ℚ (algebraMap K ℝ a) = minpoly ℚ a :=
  minpoly.algHom_eq ((Algebra.ofId K ℝ).restrictScalars ℚ) (RingHom.injective _) a

private noncomputable def realEmbeddingEquivComplex {K : Type*} [Field K]
    [NumberField.IsTotallyReal K] :
    (K →+* ℝ) ≃ (K →+* ℂ) where
  toFun σ := Complex.ofRealHom.comp σ
  invFun φ :=
    ComplexEmbedding.IsReal.embedding (NumberField.IsTotallyReal.complexEmbedding_isReal φ)
  left_inv σ := by ext x; apply Complex.ofReal_injective; simp
  right_inv φ := by ext x; simp

private lemma realEmbeddingEquivComplex_algebraMap {K : Type*} [Field K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] :
    realEmbeddingEquivComplex (K := K) (algebraMap K ℝ) = identityEmbedding K :=
  rfl

private lemma exists_ne_algebraMap_real {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K) :
    ∃ σ : K →+* ℝ, σ ≠ algebraMap K ℝ := by
  have hcard : 1 < (Finset.univ : Finset (K →+* ℂ)).card := by
    rw [Finset.card_univ, NumberField.Embeddings.card K ℂ]; omega
  obtain ⟨φ, -, hne⟩ := Finset.exists_mem_ne hcard (identityEmbedding K)
  refine ⟨realEmbeddingEquivComplex.symm φ, fun h ↦ hne ?_⟩
  rw [← realEmbeddingEquivComplex_algebraMap (K := K), ← h,
    realEmbeddingEquivComplex.apply_symm_apply]

private lemma card_nonidentity_real_embeddings {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ]
    [Fintype {σ : K →+* ℝ // σ ≠ algebraMap K ℝ}] :
    Fintype.card {σ : K →+* ℝ // σ ≠ algebraMap K ℝ} = Module.finrank ℚ K - 1 := by
  classical
  let e : {σ : K →+* ℝ // σ ≠ algebraMap K ℝ} ≃ {φ : K →+* ℂ // φ ≠ identityEmbedding K} :=
    Equiv.subtypeEquiv realEmbeddingEquivComplex fun _ ↦
      (realEmbeddingEquivComplex.injective.ne_iff' realEmbeddingEquivComplex_algebraMap).symm
  have hcard : Fintype.card {φ : K →+* ℂ // φ ≠ identityEmbedding K} =
      (Finset.univ.erase (identityEmbedding K)).card := by
    rw [Fintype.card_subtype]; congr 1; ext φ; simp [Finset.mem_erase]
  rw [Fintype.card_congr e, hcard, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, NumberField.Embeddings.card K ℂ]

private lemma norm_eq_one_of_add_inv_real_Ioo {z : ℂ} (hz : z ≠ 0) (him : (z + z⁻¹).im = 0)
    (hre : |(z + z⁻¹).re| < 2) : z.im ≠ 0 ∧ ‖z‖ = 1 := by
  set y : ℝ := (z + z⁻¹).re
  have hy_eq : z + z⁻¹ = (y : ℂ) := Complex.ext rfl him
  have hquad : z ^ 2 - (y : ℂ) * z + 1 = 0 := by
    calc z ^ 2 - (y : ℂ) * z + 1 = z * (z + z⁻¹ - (y : ℂ)) := by
          rw [mul_sub, mul_add, mul_inv_cancel₀ hz]; ring
      _ = 0 := by rw [hy_eq, sub_self, mul_zero]
  have hzim : z.im ≠ 0 := by
    intro h0
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl h0
    have hzx : z.re ≠ 0 := fun hx0 ↦ hz (by rw [hz_eq, hx0, Complex.ofReal_zero])
    have hyR : y = z.re + z.re⁻¹ := by dsimp only [y]; conv_lhs => rw [hz_eq]; simp
    have hlt : y ^ 2 < 2 ^ 2 := sq_lt_sq' (abs_lt.mp hre).1 (abs_lt.mp hre).2
    have hmul : z.re * z.re⁻¹ = 1 := mul_inv_cancel₀ hzx
    rw [hyR] at hlt; nlinarith [sq_nonneg (z.re - z.re⁻¹)]
  have him_quad := congrArg Complex.im hquad
  simp only [sq, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.add_im,
    Complex.sub_im, Complex.one_im, Complex.zero_im, zero_mul, add_zero] at him_quad
  have hy_val : y = 2 * z.re := by
    have hfac : (2 * z.re - y) * z.im = 0 := by linarith
    linarith [(mul_eq_zero.mp hfac).resolve_right hzim]
  have hre_quad := congrArg Complex.re hquad
  simp only [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.sub_re, Complex.one_re, Complex.zero_re, zero_mul, sub_zero] at hre_quad
  rw [hy_val] at hre_quad
  have hns : Complex.normSq z = 1 := by rw [Complex.normSq_apply]; linarith
  have hnorm : ‖z‖ = 1 := by
    have h1 : ‖z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hns]
    nlinarith [norm_nonneg z]
  exact ⟨hzim, hnorm⟩

private lemma sInf_mem_of_finite_nonempty {S : Set ℝ} (hfin : S.Finite) (hne : S.Nonempty) :
    sInf S ∈ S ∧ ∀ x ∈ S, sInf S ≤ x :=
  ⟨hfin.isClosed.csInf_mem hne hfin.bddBelow, fun _ hx ↦ csInf_le hfin.bddBelow hx⟩

private lemma second_sInf_spec_of_finite {S : Set ℝ} (hfin : S.Finite) (hcard : 2 ≤ S.ncard) :
    let a := sInf S
    let b := sInf (S \ {a})
    (S \ {a}).Nonempty ∧ b ∈ S ∧ a < b ∧ ∀ x ∈ S, x ≠ a → b ≤ x := by
  obtain ⟨ha_mem, ha_le⟩ :=
    sInf_mem_of_finite_nonempty hfin (Set.nonempty_of_ncard_ne_zero (by omega))
  have hcard_sdiff : (S \ {sInf S}).ncard = S.ncard - 1 :=
    Set.ncard_sdiff_singleton_of_mem ha_mem
  have hne2 : (S \ {sInf S}).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨⟨hb_mem, hb_ne⟩, hb_le⟩ :=
    sInf_mem_of_finite_nonempty (hfin.subset Set.sdiff_subset) hne2
  have ha_lt_b : sInf S < sInf (S \ {sInf S}) :=
    lt_of_le_of_ne (ha_le _ hb_mem) (Ne.symm (Set.mem_singleton_iff.not.mp hb_ne))
  exact ⟨hne2, hb_mem, ha_lt_b, fun x hx hxa ↦ hb_le x ⟨hx, hxa⟩⟩

private lemma third_sInf_spec_of_finite {S : Set ℝ} (hfin : S.Finite) (hcard : 3 ≤ S.ncard) :
    let a := sInf S
    let b := sInf (S \ {a})
    let c := sInf (S \ {a, b})
    (S \ {a, b}).Nonempty ∧ c ∈ S ∧ b < c ∧ c ≠ a ∧ c ≠ b ∧
      ∀ x ∈ S, x ≠ a → x ≠ b → c ≤ x := by
  obtain ⟨_, hb_mem, ha_lt_b, hb_le⟩ := second_sInf_spec_of_finite hfin (by omega)
  obtain ⟨ha_mem, _⟩ :=
    sInf_mem_of_finite_nonempty hfin (Set.nonempty_of_ncard_ne_zero (by omega))
  have hdiff_eq : S \ {sInf S, sInf (S \ {sInf S})} = (S \ {sInf S}) \ {sInf (S \ {sInf S})} := by
    ext x; simp [not_or, and_assoc]
  have hb_diff : sInf (S \ {sInf S}) ∈ S \ {sInf S} := ⟨hb_mem, ha_lt_b.ne'⟩
  have hcard2 : (S \ {sInf S, sInf (S \ {sInf S})}).ncard = S.ncard - 2 := by
    rw [hdiff_eq, Set.ncard_sdiff_singleton_of_mem hb_diff,
      Set.ncard_sdiff_singleton_of_mem ha_mem]
    omega
  have hne3 : (S \ {sInf S, sInf (S \ {sInf S})}).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨⟨hc_mem, hc_not⟩, hc_le⟩ :=
    sInf_mem_of_finite_nonempty (hfin.subset Set.sdiff_subset) hne3
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc_not
  have hb_lt_c : sInf (S \ {sInf S}) < sInf (S \ {sInf S, sInf (S \ {sInf S})}) :=
    lt_of_le_of_ne (hb_le _ hc_mem hc_not.1) (Ne.symm hc_not.2)
  exact ⟨hne3, hc_mem, hb_lt_c, hc_not.1, hc_not.2,
    fun x hx hxa hxb ↦ hc_le x ⟨hx, by simp [hxa, hxb]⟩⟩

private lemma nat_comb_eq_or_sum_s0_of_mem_diffSet {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] {x B : ℝ} (hx : x ∈ diffSet K)
    (hB : B ∈ (consecDiffSet_finite K).toFinset)
    (S₀ : Finset ℝ) (hS₀ : S₀ ⊆ (consecDiffSet_finite K).toFinset)
    (hmin : ∀ d ∈ (consecDiffSet_finite K).toFinset, d ∉ S₀ → B ≤ d)
    (hle : x ≤ B) :
    x = B ∨ ∃ l : ℝ → ℕ, (∃ d ∈ S₀, 0 < l d) ∧ x = ∑ d ∈ S₀, (l d : ℝ) * d := by
  classical
  by_cases hxeq : x = B
  · exact Or.inl hxeq
  right
  let F : Finset ℝ := (consecDiffSet_finite K).toFinset
  obtain ⟨l, ⟨d₀, hd₀F, hd₀_pos⟩, hx_sum⟩ := exists_nat_comb_of_mem_diffSet hx
  have hF_pos : ∀ d ∈ F, 0 < d := fun d hd ↦
    pos_of_mem_diffSet (consecDiffSet_subset_diffSet K ((Set.Finite.mem_toFinset _).mp hd))
  have hB_pos : 0 < B := hF_pos B hB
  have h_zero_outside : ∀ d ∈ F, d ∉ S₀ → l d = 0 := by
    intro d hdF hdS₀
    by_contra! hl_pos
    have hBd : B ≤ d := hmin d hdF hdS₀
    have hd_pos : 0 < d := hF_pos d hdF
    have hl1 : (1 : ℝ) ≤ (l d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hl_pos
    have hterm_ge : B ≤ (l d : ℝ) * d := by nlinarith
    have hsum_ge : (l d : ℝ) * d ≤ x := by
      rw [hx_sum, ← Finset.add_sum_erase F (fun d' ↦ (l d' : ℝ) * d') hdF]
      have hrest_nn : 0 ≤ ∑ d' ∈ F.erase d, (l d' : ℝ) * d' :=
        Finset.sum_nonneg fun d' hd' ↦
          mul_nonneg (Nat.cast_nonneg _) (hF_pos d' (Finset.mem_of_mem_erase hd')).le
      linarith
    exact hxeq (by linarith)
  have hd₀_S₀ : d₀ ∈ S₀ := by
    by_contra hd₀_not; have := h_zero_outside d₀ hd₀F hd₀_not; omega
  have hx_S₀ : x = ∑ d ∈ S₀, (l d : ℝ) * d := by
    rw [hx_sum, ← Finset.sum_sdiff hS₀]
    have hrem : ∑ d ∈ F \ S₀, (l d : ℝ) * d = 0 := Finset.sum_eq_zero fun d hd ↦ by
      rw [Finset.mem_sdiff] at hd; rw [h_zero_outside d hd.1 hd.2, Nat.cast_zero, zero_mul]
    rw [hrem, zero_add]
  exact ⟨l, ⟨d₀, hd₀_S₀, hd₀_pos⟩, hx_S₀⟩

private lemma minpoly_rat_natCast_natDegree (n : ℕ) :
    (minpoly ℚ (n : ℝ)).natDegree = 1 := by
  have hmin : minpoly ℚ (n : ℝ) = X - C (n : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C (n : ℚ)) (by simp)
      (monic_X_sub_C (n : ℚ))).symm
  rw [hmin, natDegree_X_sub_C]

end Helpers

section Theorem1_3_i

/-- **Theorem 1.3(i)** (`main.tex:233`, `859-881`): for a totally real number field `K` of degree
`d ≥ 2`, `diffSet K = smallConjSet K`. -/
theorem diffSet_eq_smallConjSet_of_totallyReal {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K) :
    diffSet K = smallConjSet K := by
  classical
  refine Set.Subset.antisymm (diffSet_subset_smallConjSet K) fun β hβ ↦ ?_
  rcases (mem_smallConjSet_iff_totallyReal).mp hβ with ⟨hβ_pos, a, ha, hσ⟩
  let S := {σ : K →+* ℝ // σ ≠ algebraMap K ℝ}
  let _ : Finite S := Subtype.finite
  let _ : Fintype S := Fintype.ofFinite S
  obtain ⟨σ₀, hσ₀⟩ := exists_ne_algebraMap_real hd
  have hS_ne : (Finset.univ : Finset S).Nonempty := ⟨⟨σ₀, hσ₀⟩, Finset.mem_univ _⟩
  let r : S → ℝ := fun j ↦ -(j.1 (a : K)) / 2
  have hr_Icc : ∀ j : S, r j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by
    have ⟨hlo, hhi⟩ := abs_lt.mp (abs_lt.mpr (hσ j.1 j.2))
    exact ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩
  let margin : S → ℝ := fun j ↦ 1 - |j.1 (a : K)| / 2
  have hmargin_pos : ∀ j : S, 0 < margin j := fun j ↦ by
    have hlt : |j.1 (a : K)| < 2 := abs_lt.mpr (hσ j.1 j.2)
    dsimp only [margin]; linarith
  let ε : ℝ := Finset.univ.inf' hS_ne margin
  have hε_pos : 0 < ε := by rw [Finset.lt_inf'_iff]; exact fun j _ ↦ hmargin_pos j
  have hε_le : ∀ j : S, ε ≤ margin j := fun j ↦ Finset.inf'_le margin (Finset.mem_univ j)
  obtain ⟨θ, hθ_mem, hθ_gt, b, hb, hb_close⟩ :=
    lemma_3_4_ii_pisot_conjugates_dense hd r hr_Icc hε_pos 1
  let c : 𝓞 K := a + b
  have hc_real : algebraMap K ℝ (c : K) = β + θ := by
    change algebraMap K ℝ ((a : K) + (b : K)) = β + θ; rw [map_add, ha, hb]
  have hc_lt : ∀ φ : K →+* ℂ, φ ≠ identityEmbedding K → ‖φ (c : K)‖ < 1 := by
    intro φ hφ
    let σ : K →+* ℝ := realEmbeddingEquivComplex.symm φ
    have hφ_eq : Complex.ofRealHom.comp σ = φ := realEmbeddingEquivComplex.apply_symm_apply φ
    have hσ_ne : σ ≠ algebraMap K ℝ := fun h ↦
      hφ (by rw [← hφ_eq, h, identityEmbedding_def])
    let j : S := ⟨σ, hσ_ne⟩
    have hφc : φ (c : K) = ((j.1 (a : K) + j.1 (b : K) : ℝ) : ℂ) := by
      rw [← hφ_eq]; change Complex.ofRealHom (σ ((a : K) + (b : K))) = _; simp [j]
    have hclose := hb_close j
    have hm := hε_le j
    have hsum_eq : j.1 (a : K) + j.1 (b : K) = (j.1 (b : K) - r j) + j.1 (a : K) / 2 := by
      dsimp only [r]; ring
    have habs : |j.1 (a : K) + j.1 (b : K)| < 1 := by
      calc |j.1 (a : K) + j.1 (b : K)|
          = |(j.1 (b : K) - r j) + j.1 (a : K) / 2| := by rw [hsum_eq]
        _ ≤ |j.1 (b : K) - r j| + |j.1 (a : K) / 2| := abs_add_le _ _
        _ < ε + |j.1 (a : K)| / 2 := by rw [abs_div, abs_two]; linarith
        _ ≤ margin j + |j.1 (a : K)| / 2 := by linarith
        _ = 1 := by dsimp only [margin]; ring
    rw [hφc, Complex.norm_real, Real.norm_eq_abs]; exact habs
  have hc_pisot : β + θ ∈ pisotFieldSet K :=
    hc_real ▸ (primitive_of_pisot_embedding c (by rw [hc_real]; linarith) hc_lt).2
  exact ⟨β + θ, hc_pisot, θ, hθ_mem, by linarith, by ring⟩

end Theorem1_3_i

section Theorem1_3_ii

/-- **Theorem 1.3(ii)** (`main.tex:235`, `885-900`): `rootOfUnityTraceSet K = smallConjSet K ∩
Set.Ioo 0 2`. -/
theorem rootOfUnityTraceSet_eq_smallConjSet_inter_Ioo {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] :
    rootOfUnityTraceSet K = smallConjSet K ∩ Set.Ioo 0 2 := by
  refine Set.Subset.antisymm (rootOfUnityTraceSet_subset_smallConjSet K) fun β ⟨hβE, hβ_Ioo⟩ ↦ ?_
  rcases (mem_smallConjSet_iff_totallyReal).mp hβE with ⟨hβ_pos, a, ha, hσ⟩
  have hβ_lt2 : β < 2 := hβ_Ioo.2
  have hβ_int : IsIntegral ℤ β := ha ▸ a.isIntegral_coe.map ((Algebra.ofId K ℝ).restrictScalars ℤ)
  have hconj_Ioo : ∀ γ ∈ (minpoly ℚ β).rootSet ℂ, γ.im = 0 ∧ |γ.re| < 2 := by
    intro γ hγ
    rw [← ha, minpoly_rat_algebraMap_real',
      ← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ (a : K)] at hγ
    obtain ⟨φ, rfl⟩ := hγ
    let σ : K →+* ℝ := realEmbeddingEquivComplex.symm φ
    have hφ_eq : Complex.ofRealHom.comp σ = φ := realEmbeddingEquivComplex.apply_symm_apply φ
    have hφa : φ (a : K) = ((σ (a : K) : ℝ) : ℂ) := by rw [← hφ_eq]; rfl
    dsimp only; rw [hφa]; refine ⟨by simp, ?_⟩
    by_cases hσ_id : σ = algebraMap K ℝ
    · rw [hσ_id, ha, Complex.ofReal_re, abs_of_pos hβ_pos]; exact hβ_lt2
    · simpa [abs_lt] using hσ σ hσ_id
  let y : ℝ := Real.sqrt (1 - (β / 2) ^ 2)
  have hy_sq : y ^ 2 = 1 - (β / 2) ^ 2 := Real.sq_sqrt (by nlinarith)
  let ζ : ℂ := ((β / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have hζ_ns : Complex.normSq ζ = 1 := by
    dsimp only [ζ]; rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    nlinarith [hy_sq]
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hζ_ns; norm_num at hζ_ns
  have hζ_inv : ζ⁻¹ = starRingEnd ℂ ζ := by rw [Complex.inv_def, hζ_ns]; simp
  have hζ_sum : ζ + ζ⁻¹ = (β : ℂ) := by
    rw [hζ_inv, Complex.add_conj]; have hre : ζ.re = β / 2 := by simp [ζ]
    rw [hre]; push_cast; ring
  let d' : ℕ := (minpoly ℚ β).natDegree
  let h : ℤ[X] := minpoly ℤ β
  have hh_mon : h.Monic := minpoly.monic hβ_int
  have hh_deg : h.natDegree = d' := hβ_int.natDegree_minpoly_rat_eq.symm
  let P : ℤ[X] := Polynomial.weilLiftPoly 1 d' h
  have hP_mon : P.Monic := Polynomial.monic_weilLiftPoly 1 hh_mon hh_deg
  have hP_c0 : P.coeff 0 = 1 := by
    dsimp only [P]
    rw [Polynomial.coeff_zero_weilLiftPoly, ← hh_deg, hh_mon.coeff_natDegree]; norm_num
  have hP_ζ : aeval ζ P = 0 := by
    dsimp only [P]
    rw [Polynomial.aeval_weilLiftPoly 1 d' hh_deg.le hζ_ne, Nat.cast_one, one_div, hζ_sum]
    have haeval : aeval (β : ℂ) h = ((aeval β h : ℝ) : ℂ) := by
      simpa using Polynomial.aeval_algebraMap_apply ℂ β h
    rw [haeval, minpoly.aeval ℤ β, Complex.ofReal_zero, mul_zero]
  have hζ_int : IsIntegral ℤ ζ := ⟨P, hP_mon, by rwa [← aeval_def]⟩
  have hdvd : minpoly ℤ ζ ∣ P := minpoly.isIntegrallyClosed_dvd hζ_int hP_ζ
  have hζ_roots : ∀ γ ∈ (minpoly ℚ ζ).rootSet ℂ, ‖γ‖ ≤ 1 := by
    intro γ hγ
    rw [hζ_int.rootSet_minpoly_rat_eq] at hγ
    have hPγ : aeval γ P = 0 :=
      aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (aeval_eq_zero_of_mem_rootSet hγ)
    have hγ_ne : γ ≠ 0 := by
      rintro rfl
      have hc0 : (P.coeff 0 : ℂ) = 0 := by simpa [aeval_def, eval₂_at_zero] using hPγ
      rw [hP_c0] at hc0; norm_num at hc0
    have hγ_h : aeval (γ + γ⁻¹) h = 0 := by
      dsimp only [P] at hPγ
      rw [Polynomial.aeval_weilLiftPoly 1 d' hh_deg.le hγ_ne, Nat.cast_one, one_div] at hPγ
      exact (mul_eq_zero.mp hPγ).resolve_left (pow_ne_zero d' hγ_ne)
    have hγ_mem : γ + γ⁻¹ ∈ (minpoly ℚ β).rootSet ℂ := by
      rw [hβ_int.rootSet_minpoly_rat_eq, mem_rootSet_of_ne hh_mon.ne_zero]; exact hγ_h
    obtain ⟨him, hre⟩ := hconj_Ioo (γ + γ⁻¹) hγ_mem
    exact (norm_eq_one_of_add_inv_real_Ioo hγ_ne him hre).2.le
  have hζ_fin : IsOfFinOrder ζ :=
    (hζ_int.eq_zero_or_isOfFinOrder_of_norm_rootSet_le_one hζ_roots).resolve_left hζ_ne
  let n : ℕ := orderOf ζ
  have hn_pos : 0 < n := orderOf_pos_iff.mpr hζ_fin
  obtain ⟨k, hk_lt, hk_cop, hζ_exp⟩ :=
    (Complex.isPrimitiveRoot_iff ζ n hn_pos.ne').mp (IsPrimitiveRoot.orderOf ζ)
  have hβ_cos : β = 2 * Real.cos (2 * (k : ℝ) * Real.pi / n) := by
    apply Complex.ofReal_injective
    have hexp_neg : ζ⁻¹ = Complex.exp (-(2 * Real.pi * Complex.I * ((k : ℂ) / n))) := by
      rw [← hζ_exp, ← Complex.exp_neg]
    have hsumC : ((2 * Real.cos (2 * (k : ℝ) * Real.pi / n) : ℝ) : ℂ) = ζ + ζ⁻¹ := by
      rw [hexp_neg, ← hζ_exp, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
      push_cast; rw [Complex.cos]
      have h1 : (2 * (k : ℂ) * Real.pi / n) * Complex.I =
          2 * Real.pi * Complex.I * ((k : ℂ) / n) := by ring
      have h2 : -(2 * (k : ℂ) * Real.pi / n) * Complex.I =
          -(2 * Real.pi * Complex.I * ((k : ℂ) / n)) := by ring
      rw [h1, h2]; ring
    exact hζ_sum.symm.trans hsumC.symm
  have hk_pos : 1 ≤ k := by
    by_contra! hk0
    obtain rfl : k = 0 := by omega
    rw [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one] at hβ_cos
    linarith
  have hk_le : k ≤ n - 1 := by omega
  have hn5 : 5 ≤ n := by
    by_contra! hle4
    rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4) with hn_eq | hn_eq | hn_eq
    · obtain rfl : k = 1 := by omega
      rw [hn_eq, show 2 * ((1 : ℕ) : ℝ) * Real.pi / ((2 : ℕ) : ℝ) = Real.pi by ring,
        Real.cos_pi] at hβ_cos; linarith
    · rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · rw [hn_eq,
          show 2 * ((1 : ℕ) : ℝ) * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_three] at hβ_cos; linarith
      · rw [hn_eq,
          show 2 * ((2 : ℕ) : ℝ) * Real.pi / ((3 : ℕ) : ℝ) = Real.pi / 3 + Real.pi by ring,
          Real.cos_add_pi, Real.cos_pi_div_three] at hβ_cos; linarith
    · rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
      · rw [hn_eq, show 2 * ((1 : ℕ) : ℝ) * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 by ring,
          Real.cos_pi_div_two] at hβ_cos; linarith
      · rw [hn_eq] at hk_cop; exact absurd hk_cop (by decide)
      · rw [hn_eq,
          show 2 * ((3 : ℕ) : ℝ) * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 + Real.pi by ring,
          Real.cos_add_pi, Real.cos_pi_div_two] at hβ_cos; linarith
  refine ⟨⟨hβ_pos, n, k, by omega, hk_pos, hk_le, hk_cop, hβ_cos⟩, (a : K), ha⟩

/-- **Theorem 1.3(ii)** (`main.tex:235`, `899-900`): `rootOfUnityTraceSet K = diffSet K ∩
Set.Ioo 0 2`. -/
theorem rootOfUnityTraceSet_eq_diffSet_inter_Ioo {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K) :
    rootOfUnityTraceSet K = diffSet K ∩ Set.Ioo 0 2 := by
  rw [diffSet_eq_smallConjSet_of_totallyReal hd, rootOfUnityTraceSet_eq_smallConjSet_inter_Ioo]

end Theorem1_3_ii

section Theorem1_3_iii

/-- The integer `2` never belongs to `smallConjSet K` when `K` is totally real of degree
`d ≥ 2`. -/
theorem two_notMem_smallConjSet_of_totallyReal {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K) :
    (2 : ℝ) ∉ smallConjSet K := by
  intro h2
  rw [mem_smallConjSet_iff_totallyReal] at h2
  obtain ⟨_, a, ha, hσ⟩ := h2
  obtain ⟨σ, hσ_ne⟩ := exists_ne_algebraMap_real hd
  have ha_eq : (a : K) = 2 := (RingHom.injective (algebraMap K ℝ)) (by rw [ha, map_ofNat])
  have hIoo := hσ σ hσ_ne
  rw [ha_eq, map_ofNat] at hIoo
  linarith [hIoo.2]

/-- Characterization `salemTraceSet K = diffSet K ∩ Set.Ioi 2` when `K` is totally real of
degree `d ≥ 2` (`main.tex:237`). -/
theorem salemTraceSet_eq_diffSet_inter_Ioi {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K) :
    salemTraceSet K = diffSet K ∩ Set.Ioi 2 := by
  rw [salemTraceSet_def, diffSet_eq_smallConjSet_of_totallyReal hd]

/-- **Theorem 1.3(iii)** (`main.tex:237-239`, `904-905`): `salemTraceSet K ∪
rootOfUnityTraceSet K = diffSet K`. -/
theorem salemTraceSet_union_rootOfUnityTraceSet {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K) :
    salemTraceSet K ∪ rootOfUnityTraceSet K = diffSet K := by
  rw [salemTraceSet_eq_diffSet_inter_Ioi hd, rootOfUnityTraceSet_eq_diffSet_inter_Ioo hd]
  ext x
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    have hx_pos : 0 < x := pos_of_mem_diffSet hx
    have hx_ne2 : x ≠ 2 := fun h ↦
      two_notMem_smallConjSet_of_totallyReal hd (diffSet_subset_smallConjSet K (h ▸ hx))
    rcases lt_or_gt_of_ne hx_ne2 with hlt | hgt
    · exact Or.inr ⟨hx, hx_pos, hlt⟩
    · exact Or.inl ⟨hx, hgt⟩

/-- **Theorem 1.3(iii)** (`main.tex:237-239`): `salemTraceSet K` and `rootOfUnityTraceSet K` are
disjoint. -/
theorem disjoint_salemTraceSet_rootOfUnityTraceSet {K : Type*} [Field K] [Algebra K ℝ] :
    Disjoint (salemTraceSet K) (rootOfUnityTraceSet K) := by
  rw [Set.disjoint_iff]
  intro x ⟨hxT, hxU⟩
  have hgt : 2 < x := hxT.2
  have hlt : x < 2 := (rootOfUnityTraceSet_subset_Ioo K hxU).2
  linarith

/-- **Theorem 1.3(iii)** (`main.tex:238-239`, `905-908`): every element of `salemTraceSet K` is
a Salem trace number of degree equal to `Module.finrank ℚ K`. -/
theorem natDegree_of_mem_salemTraceSet {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K) {β : ℝ}
    (hβ : β ∈ salemTraceSet K) :
    IsSalemTrace β ∧ (minpoly ℚ β).natDegree = Module.finrank ℚ K := by
  obtain ⟨hS, a, ha, hadj⟩ := (mem_salemTraceSet_iff_isSalemTrace hd).mp hβ
  have hadj_if : ℚ⟮a⟯ = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic a)).mpr hadj
  have hint : IsIntegral ℚ a :=
    (isIntegral_algebraMap_iff (A := K) (B := ℝ)).mp (ha ▸ hS.1).tower_top
  refine ⟨hS, ?_⟩
  rw [← ha, minpoly_rat_algebraMap_real', ← IntermediateField.adjoin.finrank hint, hadj_if,
    IntermediateField.finrank_top']

/-- Every element of `salemTraceSet K` is at least `sInf (salemTraceSet K)`. -/
theorem sInf_salemTraceSet_le {K : Type*} [Field K] [Algebra K ℝ] {β : ℝ}
    (hβ : β ∈ salemTraceSet K) :
    sInf (salemTraceSet K) ≤ β :=
  csInf_le ⟨2, fun _ hx ↦ (mem_salemTraceSet_iff.mp hx).2.le⟩ hβ

/-- When `K` is totally real of degree `d ≥ 2`, `sInf (salemTraceSet K)` belongs to
`salemTraceSet K`. -/
theorem sInf_salemTraceSet_mem {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K) :
    sInf (salemTraceSet K) ∈ salemTraceSet K := by
  classical
  obtain ⟨β₀, hβ₀, -⟩ := exists_salemTrace_primitive_of_totallyReal hd
  let F : Finset ℝ := (finite_smallConjSet_Iic (K := K) β₀).toFinset.filter (fun x ↦ 2 < x)
  have hβ₀_F : β₀ ∈ F := by
    simp [F, (mem_salemTraceSet_iff.mp hβ₀).1, (mem_salemTraceSet_iff.mp hβ₀).2]
  let m : ℝ := F.min' ⟨β₀, hβ₀_F⟩
  have hm_F : m ∈ F := Finset.min'_mem F ⟨β₀, hβ₀_F⟩
  simp only [F, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
    Set.mem_Iic] at hm_F
  have hm_mem : m ∈ salemTraceSet K := ⟨hm_F.1.1, hm_F.2⟩
  have hm_le : ∀ x ∈ salemTraceSet K, m ≤ x := by
    intro x hx
    rcases le_or_gt x β₀ with hle | hgt
    · exact Finset.min'_le F x
        (Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hx.1, hle⟩, hx.2⟩)
    · exact hm_F.1.2.trans hgt.le
  rw [IsLeast.csInf_eq ⟨hm_mem, hm_le⟩]
  exact hm_mem

end Theorem1_3_iii

section Theorem1_3_iv

/-- **Theorem 1.3(iv)** (`main.tex:241`, `912-937`): for a totally real number field `K` of
degree `d ≥ 2`, `2 ^ (d - 1) ≤ (consecDiffSet K).ncard`. -/
theorem two_pow_le_ncard_consecDiffSet {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K) :
    2 ^ (Module.finrank ℚ K - 1) ≤ (consecDiffSet K).ncard := by
  classical
  let S := {σ : K →+* ℝ // σ ≠ algebraMap K ℝ}
  let _ : Finite S := Subtype.finite
  let _ : Fintype S := Fintype.ofFinite S
  let F : Finset ℝ := (consecDiffSet_finite K).toFinset
  have h_exists_diff : ∀ ε : S → Bool,
      ∃ d ∈ F, ∃ c : K, algebraMap K ℝ c = (d : ℝ) ∧
        ∀ j : S, (ε j = true → j.1 c < 0) ∧ (ε j = false → 0 < j.1 c) := by
    intro ε
    let r : S → ℝ := fun j ↦ if ε j then 1 else -1
    have hr : ∀ j : S, r j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by
      dsimp only [r]
      cases ε j <;> norm_num
    obtain ⟨f, a, _, ha_eq, ha_lim⟩ := lemma_3_4_ii_pisotSeq_tendsto hd r hr
    let δ : ℕ → F := fun n ↦ ⟨pisotSeq K (f n + 1) - pisotSeq K (f n),
      (Set.Finite.mem_toFinset _).mpr ⟨f n, rfl⟩⟩
    obtain ⟨dStar, hdStar_inf⟩ := Finite.exists_infinite_fiber δ
    have hdStar_mem : (dStar : ℝ) ∈ consecDiffSet K :=
      (Set.Finite.mem_toFinset _).mp dStar.2
    have hdStar_pos : 0 < (dStar : ℝ) :=
      pos_of_mem_diffSet (consecDiffSet_subset_diffSet K hdStar_mem)
    obtain ⟨_, c, hc_eq, _⟩ :=
      mem_smallConjSet_iff_totallyReal.mp (diffSet_subset_smallConjSet K
        (consecDiffSet_subset_diffSet K hdStar_mem))
    have hc_ne : (c : K) ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hc_eq
      linarith
    have hN_inf : {n : ℕ | δ n = dStar}.Infinite := Set.infinite_coe_iff.mp hdStar_inf
    refine ⟨dStar, dStar.2, (c : K), hc_eq, fun j ↦ ?_⟩
    have hc_j_ne : j.1 (c : K) ≠ 0 := (map_ne_zero j.1).mpr hc_ne
    have h_step : ∀ n : ℕ, δ n = dStar → |j.1 (a n : K) + j.1 (c : K)| < 1 := by
      intro n hn
      obtain ⟨b, hb_eq, _, hb_lt⟩ :=
        mem_pisotFieldSet_iff_totallyReal.mp (pisotSeq_mem K (f n + 1))
      have hdiff_eq : algebraMap K ℝ ((b : K) - (a n : K)) = algebraMap K ℝ (c : K) := by
        rw [map_sub, hb_eq, ha_eq, hc_eq]
        exact congrArg Subtype.val hn
      have hba : (b : K) = (a n : K) + (c : K) :=
        (sub_eq_iff_eq_add.mp (RingHom.injective (algebraMap K ℝ) hdiff_eq)).trans (add_comm _ _)
      rw [← map_add, ← hba]
      exact hb_lt j.1 j.2
    constructor
    · intro htrue
      by_contra! hnn
      have hpos : 0 < j.1 (c : K) := lt_of_le_of_ne hnn (Ne.symm hc_j_ne)
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (ha_lim j) (j.1 (c : K)) hpos
      obtain ⟨n, hn_mem, hMn⟩ := hN_inf.exists_gt M
      have hdist : |j.1 (a n : K) - 1| < j.1 (c : K) := by
        simpa [r, htrue, Real.dist_eq] using hM n hMn.le
      linarith [(abs_lt.mp hdist).1, (abs_lt.mp (h_step n hn_mem)).2]
    · intro hfalse
      by_contra! hnp
      have hneg : j.1 (c : K) < 0 := lt_of_le_of_ne hnp hc_j_ne
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (ha_lim j) (-j.1 (c : K)) (neg_pos.mpr hneg)
      obtain ⟨n, hn_mem, hMn⟩ := hN_inf.exists_gt M
      have hdist : |j.1 (a n : K) - (-1)| < -j.1 (c : K) := by
        simpa [r, hfalse, Real.dist_eq] using hM n hMn.le
      linarith [(abs_lt.mp hdist).2, (abs_lt.mp (h_step n hn_mem)).1]
  let g : (S → Bool) → F := fun ε ↦
    ⟨Classical.choose (h_exists_diff ε), (Classical.choose_spec (h_exists_diff ε)).1⟩
  have hg_inj : Function.Injective g := by
    intro ε₁ ε₂ heq
    obtain ⟨_, c₁, hc₁_eq, hsign₁⟩ := Classical.choose_spec (h_exists_diff ε₁)
    obtain ⟨_, c₂, hc₂_eq, hsign₂⟩ := Classical.choose_spec (h_exists_diff ε₂)
    have hc_eq : c₁ = c₂ := RingHom.injective (algebraMap K ℝ)
      (hc₁_eq.trans ((congrArg Subtype.val heq).trans hc₂_eq.symm))
    ext j
    rcases h1 : ε₁ j <;> rcases h2 : ε₂ j
    · rfl
    · exfalso; linarith [hc_eq ▸ (hsign₁ j).2 h1, (hsign₂ j).1 h2]
    · exfalso; linarith [hc_eq ▸ (hsign₁ j).1 h1, (hsign₂ j).2 h2]
    · rfl
  have hle_card : Fintype.card (S → Bool) ≤ F.card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective g hg_inj
  have hpow : 2 ^ (Module.finrank ℚ K - 1) = Fintype.card (S → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, card_nonidentity_real_embeddings]
  rw [Set.ncard_eq_toFinset_card _ (consecDiffSet_finite K)]
  exact hpow ▸ hle_card

end Theorem1_3_iv

section Theorem1_3_v

/-- **Theorem 1.3(v), first part** (`main.tex:243`, `941-942`): `consecDiffSet K ∩ Set.Ioo 0 2 ⊆
rootOfUnityTraceSet K`. -/
theorem consecDiffSet_inter_Ioo_subset_rootOfUnityTraceSet {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K) :
    consecDiffSet K ∩ Set.Ioo 0 2 ⊆ rootOfUnityTraceSet K := by
  rw [rootOfUnityTraceSet_eq_diffSet_inter_Ioo hd]
  exact Set.inter_subset_inter_left _ (consecDiffSet_subset_diffSet K)

/-- **Theorem 1.3(v), second part** (`main.tex:243`, `942-949`): `d₁ = u₁ ≤ 1`, i.e.,
`sInf (consecDiffSet K) = sInf (rootOfUnityTraceSet K)` and `sInf (rootOfUnityTraceSet K) ≤ 1`. -/
theorem sInf_consecDiffSet_eq_sInf_rootOfUnityTraceSet {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K) :
    sInf (consecDiffSet K) = sInf (rootOfUnityTraceSet K) ∧
      sInf (rootOfUnityTraceSet K) ≤ 1 := by
  let u₁ : ℝ := sInf (rootOfUnityTraceSet K)
  let d₁ : ℝ := sInf (consecDiffSet K)
  obtain ⟨hu₁_mem, hu₁_le⟩ :=
    sInf_mem_of_finite_nonempty (rootOfUnityTraceSet_finite K) (rootOfUnityTraceSet_nonempty K)
  obtain ⟨hd₁_mem, hd₁_le⟩ :=
    sInf_mem_of_finite_nonempty (consecDiffSet_finite K) (consecDiffSet_nonempty K)
  have hu₁_le_one : u₁ ≤ 1 := hu₁_le 1 (one_mem_rootOfUnityTraceSet K)
  have hu₁_diff : u₁ ∈ diffSet K :=
    ((rootOfUnityTraceSet_eq_diffSet_inter_Ioo hd).subset hu₁_mem).1
  have hd₁_pos : 0 < d₁ := sInf_consecDiffSet_pos K
  have hu₁_le_d₁ : u₁ ≤ d₁ := by
    by_cases hd₁_lt2 : d₁ < 2
    · exact hu₁_le d₁
        (consecDiffSet_inter_Ioo_subset_rootOfUnityTraceSet hd ⟨hd₁_mem, hd₁_pos, hd₁_lt2⟩)
    · linarith
  have hd₁_Fin : d₁ ∈ (consecDiffSet_finite K).toFinset :=
    (Set.Finite.mem_toFinset _).mpr hd₁_mem
  have hmin : ∀ d ∈ (consecDiffSet_finite K).toFinset, d ∉ (∅ : Finset ℝ) → d₁ ≤ d :=
    fun d hdF _ ↦ hd₁_le d ((Set.Finite.mem_toFinset _).mp hdF)
  rcases nat_comb_eq_or_sum_s0_of_mem_diffSet hu₁_diff hd₁_Fin ∅ (Finset.empty_subset _)
      hmin hu₁_le_d₁ with heq | ⟨_, ⟨d₀, hd₀, _⟩, _⟩
  · exact ⟨heq.symm, hu₁_le_one⟩
  · exact absurd hd₀ (Finset.notMem_empty d₀)

private lemma two_le_ncard_consecDiffSet_of_totallyReal {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K) :
    2 ≤ (consecDiffSet K).ncard := by
  have hpow : 2 ≤ 2 ^ (Module.finrank ℚ K - 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ Module.finrank ℚ K - 1)
  exact hpow.trans (two_pow_le_ncard_consecDiffSet hd)

private lemma not_mem_rootOfUnityTraceSet_eq_nat_mul {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ rootOfUnityTraceSet K) (hu₂ : u₂ ∈ rootOfUnityTraceSet K)
    {m : ℕ} (hm : 2 ≤ m) (heq : u₂ = (m : ℝ) * u₁) : False := by
  have hu₁E := rootOfUnityTraceSet_subset_smallConjSet K hu₁
  have hu₂E := rootOfUnityTraceSet_subset_smallConjSet K hu₂
  obtain ⟨hu₁_pos, a₁, ha₁, _⟩ := mem_smallConjSet_iff_totallyReal.mp hu₁E.1
  obtain ⟨_, a₂, ha₂, hσ₂⟩ := mem_smallConjSet_iff_totallyReal.mp hu₂E.1
  have hu₂_lt2 : u₂ < 2 := hu₂E.2.2
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hu₁_lt1 : u₁ < 1 := by nlinarith
  have ha_eq : (a₂ : K) = (m : K) * (a₁ : K) :=
    RingHom.injective (algebraMap K ℝ) <| by rw [ha₂, map_mul, map_natCast, ha₁, heq]
  have hu₁_int : IsIntegral ℤ u₁ :=
    ha₁ ▸ a₁.isIntegral_coe.map ((Algebra.ofId K ℝ).restrictScalars ℤ)
  have hu₁_roots : ∀ γ ∈ (minpoly ℚ u₁).rootSet ℂ, ‖γ‖ ≤ 1 := by
    intro γ hγ
    rw [← ha₁, minpoly_rat_algebraMap_real',
      ← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ (a₁ : K)] at hγ
    obtain ⟨φ, rfl⟩ := hγ
    let σ : K →+* ℝ := realEmbeddingEquivComplex.symm φ
    have hφ_eq : Complex.ofRealHom.comp σ = φ := realEmbeddingEquivComplex.apply_symm_apply φ
    have hφa : φ (a₁ : K) = ((σ (a₁ : K) : ℝ) : ℂ) := by rw [← hφ_eq]; rfl
    dsimp only; rw [hφa, Complex.norm_real, Real.norm_eq_abs]
    by_cases hσ_id : σ = algebraMap K ℝ
    · rw [hσ_id, ha₁, abs_of_pos hu₁_pos]; exact hu₁_lt1.le
    · have hσ_eq : (m : ℝ) * σ (a₁ : K) = σ (a₂ : K) := by
        rw [ha_eq, map_mul, map_natCast]
      have habs2 : |σ (a₂ : K)| < 2 := abs_lt.mpr (hσ₂ σ hσ_id)
      have hmul_abs : (m : ℝ) * |σ (a₁ : K)| < 2 := by
        rw [← abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m), ← abs_mul, hσ_eq]; exact habs2
      nlinarith [abs_nonneg (σ (a₁ : K))]
  have hfin : IsOfFinOrder u₁ :=
    (hu₁_int.eq_zero_or_isOfFinOrder_of_norm_rootSet_le_one hu₁_roots).resolve_left hu₁_pos.ne'
  obtain ⟨k, hk_pos, hk_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  linarith [pow_lt_one₀ hu₁_pos.le hu₁_lt1 hk_pos.ne']

/-- **Theorem 1.3(v), third part** (`main.tex:244`, `951-960`): whenever
`2 ≤ (rootOfUnityTraceSet K).ncard`, the second smallest consecutive difference equals the second
smallest root-of-unity trace number (`d₂ = u₂`). -/
theorem second_consecDiffSet_eq_second_rootOfUnityTraceSet {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K)
    (hcard : 2 ≤ (rootOfUnityTraceSet K).ncard) :
    let u₁ := sInf (rootOfUnityTraceSet K)
    let d₁ := sInf (consecDiffSet K)
    let u₂ := sInf (rootOfUnityTraceSet K \ {u₁})
    let d₂ := sInf (consecDiffSet K \ {d₁})
    d₂ = u₂ := by
  intro u₁ d₁ u₂ d₂
  obtain ⟨hu₁_mem, _⟩ :=
    sInf_mem_of_finite_nonempty (rootOfUnityTraceSet_finite K) (rootOfUnityTraceSet_nonempty K)
  obtain ⟨hd₁_mem, _⟩ :=
    sInf_mem_of_finite_nonempty (consecDiffSet_finite K) (consecDiffSet_nonempty K)
  obtain ⟨_, hu₂_mem, hu₁_lt_u₂, hu₂_le⟩ :=
    second_sInf_spec_of_finite (rootOfUnityTraceSet_finite K) hcard
  obtain ⟨_, hd₂_mem, hd₁_lt_d₂, hd₂_le⟩ :=
    second_sInf_spec_of_finite (consecDiffSet_finite K)
      (two_le_ncard_consecDiffSet_of_totallyReal hd)
  have hd₁_eq_u₁ : d₁ = u₁ := (sInf_consecDiffSet_eq_sInf_rootOfUnityTraceSet hd).1
  have hu₂_lt2 : u₂ < 2 := (rootOfUnityTraceSet_subset_Ioo K hu₂_mem).2
  have hu₂_diff : u₂ ∈ diffSet K :=
    ((rootOfUnityTraceSet_eq_diffSet_inter_Ioo hd).subset hu₂_mem).1
  have hd₂_pos : 0 < d₂ := pos_of_mem_diffSet (consecDiffSet_subset_diffSet K hd₂_mem)
  have hu₂_le_d₂ : u₂ ≤ d₂ := by
    by_cases hd₂_lt2 : d₂ < 2
    · have hd₂_U : d₂ ∈ rootOfUnityTraceSet K :=
        consecDiffSet_inter_Ioo_subset_rootOfUnityTraceSet hd ⟨hd₂_mem, hd₂_pos, hd₂_lt2⟩
      exact hu₂_le d₂ hd₂_U <| by
        dsimp only [d₁, u₁] at hd₁_eq_u₁; rw [← hd₁_eq_u₁]; exact hd₁_lt_d₂.ne'
    · linarith
  have hd₁_Fin : d₁ ∈ (consecDiffSet_finite K).toFinset := (Set.Finite.mem_toFinset _).mpr hd₁_mem
  have hd₂_Fin : d₂ ∈ (consecDiffSet_finite K).toFinset := (Set.Finite.mem_toFinset _).mpr hd₂_mem
  have hmin : ∀ d ∈ (consecDiffSet_finite K).toFinset, d ∉ ({d₁} : Finset ℝ) → d₂ ≤ d := by
    intro d hdF hd_not; rw [Finset.mem_singleton] at hd_not
    exact hd₂_le d ((Set.Finite.mem_toFinset _).mp hdF) hd_not
  rcases nat_comb_eq_or_sum_s0_of_mem_diffSet hu₂_diff hd₂_Fin {d₁}
      (Finset.singleton_subset_iff.mpr hd₁_Fin) hmin hu₂_le_d₂ with
      heq | ⟨l, ⟨d₀, hd₀, hl_pos⟩, hsum⟩
  · exact heq.symm
  · exfalso
    rw [Finset.mem_singleton] at hd₀; subst hd₀
    rw [Finset.sum_singleton] at hsum
    dsimp only [d₁, u₁] at hd₁_eq_u₁ hsum hl_pos; rw [hd₁_eq_u₁] at hsum hl_pos
    have hl_pos' : 0 < l u₁ := hl_pos
    have hm2 : 2 ≤ l u₁ := by
      by_contra! hlt2; have hl1 : l u₁ = 1 := by omega
      rw [hl1, Nat.cast_one, one_mul] at hsum; linarith
    exact not_mem_rootOfUnityTraceSet_eq_nat_mul hu₁_mem hu₂_mem hm2 hsum

/-- **Theorem 1.3(v), remark** (`main.tex:961-963`): whenever `3 ≤ (rootOfUnityTraceSet K).ncard`
and `u₃` is not a nonnegative integer linear combination of `u₁` and `u₂`, we have
`3 ≤ (consecDiffSet K).ncard` and `d₃ = u₃`. -/
theorem third_consecDiffSet_eq_third_rootOfUnityTraceSet {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K)
    (hcard : 3 ≤ (rootOfUnityTraceSet K).ncard) :
    let u₁ := sInf (rootOfUnityTraceSet K)
    let u₂ := sInf (rootOfUnityTraceSet K \ {u₁})
    let u₃ := sInf (rootOfUnityTraceSet K \ {u₁, u₂})
    let d₁ := sInf (consecDiffSet K)
    let d₂ := sInf (consecDiffSet K \ {d₁})
    let d₃ := sInf (consecDiffSet K \ {d₁, d₂})
    (¬ ∃ l₁ l₂ : ℕ, u₃ = (l₁ : ℝ) * u₁ + (l₂ : ℝ) * u₂) →
      3 ≤ (consecDiffSet K).ncard ∧ d₃ = u₃ := by
  intro u₁ u₂ u₃ d₁ d₂ d₃ hnot
  have hd₁_eq_u₁ : d₁ = u₁ := (sInf_consecDiffSet_eq_sInf_rootOfUnityTraceSet hd).1
  have hd₂_eq_u₂ : d₂ = u₂ := second_consecDiffSet_eq_second_rootOfUnityTraceSet hd (by omega)
  obtain ⟨_, hu₃_mem, _, hu₃_ne1, hu₃_ne2, hu₃_le⟩ :=
    third_sInf_spec_of_finite (rootOfUnityTraceSet_finite K) hcard
  have hu₃_diff : u₃ ∈ diffSet K :=
    ((rootOfUnityTraceSet_eq_diffSet_inter_Ioo hd).subset hu₃_mem).1
  obtain ⟨hd₁_mem, _⟩ :=
    sInf_mem_of_finite_nonempty (consecDiffSet_finite K) (consecDiffSet_nonempty K)
  obtain ⟨_, hd₂_mem, hd₁_lt_d₂, _⟩ :=
    second_sInf_spec_of_finite (consecDiffSet_finite K)
      (two_le_ncard_consecDiffSet_of_totallyReal hd)
  have hcard_F3 : 3 ≤ (consecDiffSet K).ncard := by
    by_contra! hlt3
    have hsub_pair : ({d₁, d₂} : Set ℝ) ⊆ consecDiffSet K := by
      intro x hx; rcases hx with rfl | rfl <;> assumption
    have hpair_card : ({d₁, d₂} : Set ℝ).ncard = 2 := Set.ncard_pair hd₁_lt_d₂.ne
    have hF_eq_pair : consecDiffSet K = {d₁, d₂} :=
      (Set.eq_of_subset_of_ncard_le hsub_pair (by omega) (consecDiffSet_finite K)).symm
    have hFin_eq_pair : (consecDiffSet_finite K).toFinset = {d₁, d₂} := by
      ext x
      rw [Set.Finite.mem_toFinset, hF_eq_pair, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
    obtain ⟨l, _, hsum⟩ := exists_nat_comb_of_mem_diffSet hu₃_diff
    rw [hFin_eq_pair, Finset.sum_pair hd₁_lt_d₂.ne] at hsum
    dsimp only [d₁, d₂, u₁, u₂] at hd₁_eq_u₁ hd₂_eq_u₂ hsum
    rw [hd₂_eq_u₂, hd₁_eq_u₁] at hsum
    exact hnot ⟨l u₁, l u₂, hsum⟩
  refine ⟨hcard_F3, ?_⟩
  obtain ⟨_, hd₃_mem, _, hd₃_ne1, hd₃_ne2, hd₃_le⟩ :=
    third_sInf_spec_of_finite (consecDiffSet_finite K) hcard_F3
  have hu₃_lt2 : u₃ < 2 := (rootOfUnityTraceSet_subset_Ioo K hu₃_mem).2
  have hd₃_pos : 0 < d₃ := pos_of_mem_diffSet (consecDiffSet_subset_diffSet K hd₃_mem)
  have hu₃_le_d₃ : u₃ ≤ d₃ := by
    by_cases hd₃_lt2 : d₃ < 2
    · refine hu₃_le d₃
        (consecDiffSet_inter_Ioo_subset_rootOfUnityTraceSet hd ⟨hd₃_mem, hd₃_pos, hd₃_lt2⟩) ?_ ?_
      · dsimp only [d₁, u₁] at hd₁_eq_u₁; rw [← hd₁_eq_u₁]; exact hd₃_ne1
      · dsimp only [d₂, u₂] at hd₂_eq_u₂; rw [← hd₂_eq_u₂]; exact hd₃_ne2
    · linarith
  have hd₁_Fin : d₁ ∈ (consecDiffSet_finite K).toFinset := (Set.Finite.mem_toFinset _).mpr hd₁_mem
  have hd₂_Fin : d₂ ∈ (consecDiffSet_finite K).toFinset := (Set.Finite.mem_toFinset _).mpr hd₂_mem
  have hd₃_Fin : d₃ ∈ (consecDiffSet_finite K).toFinset := (Set.Finite.mem_toFinset _).mpr hd₃_mem
  have hS₀_sub : ({d₁, d₂} : Finset ℝ) ⊆ (consecDiffSet_finite K).toFinset := by
    intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hmin : ∀ d ∈ (consecDiffSet_finite K).toFinset, d ∉ ({d₁, d₂} : Finset ℝ) → d₃ ≤ d := by
    intro d hdF hd_not
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hd_not
    exact hd₃_le d ((Set.Finite.mem_toFinset _).mp hdF) hd_not.1 hd_not.2
  rcases nat_comb_eq_or_sum_s0_of_mem_diffSet hu₃_diff hd₃_Fin {d₁, d₂}
      hS₀_sub hmin hu₃_le_d₃ with heq | ⟨l, _, hsum⟩
  · exact heq.symm
  · exfalso
    rw [Finset.sum_pair hd₁_lt_d₂.ne] at hsum
    dsimp only [d₁, d₂, u₁, u₂] at hd₁_eq_u₁ hd₂_eq_u₂ hsum
    rw [hd₂_eq_u₂, hd₁_eq_u₁] at hsum
    exact hnot ⟨l u₁, l u₂, hsum⟩

end Theorem1_3_v

section Theorem1_3_vi

/-- **Theorem 1.3(vi)** (`main.tex:246-248`, `967-973`): if `(rootOfUnityTraceSet K).ncard = 1`,
then `rootOfUnityTraceSet K = {1}`, `sInf (consecDiffSet K) = 1`, `(salemTraceSet K).Nonempty`,
and `sInf (consecDiffSet K \ {1}) = sInf (salemTraceSet K)`, which is the smallest Salem trace
number of degree `d` lying in `K`. -/
theorem consecDiffSet_eq_one_and_second_eq_min_salemTraceSet {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hd : 2 ≤ Module.finrank ℚ K)
    (hcard : (rootOfUnityTraceSet K).ncard = 1) :
    rootOfUnityTraceSet K = {1} ∧
      sInf (consecDiffSet K) = 1 ∧
      (salemTraceSet K).Nonempty ∧
      sInf (consecDiffSet K \ {1}) = sInf (salemTraceSet K) ∧
      sInf (salemTraceSet K) ∈ salemTraceSet K ∧
      IsSalemTrace (sInf (salemTraceSet K)) ∧
      (minpoly ℚ (sInf (salemTraceSet K))).natDegree = Module.finrank ℚ K := by
  have hU_eq : rootOfUnityTraceSet K = {1} := by
    obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hcard
    have h1 : (1 : ℝ) ∈ ({u} : Set ℝ) := hu ▸ one_mem_rootOfUnityTraceSet K
    rw [Set.mem_singleton_iff] at h1; rw [← h1] at hu; exact hu
  have hd₁_eq : sInf (consecDiffSet K) = 1 := by
    rw [(sInf_consecDiffSet_eq_sInf_rootOfUnityTraceSet hd).1, hU_eq, csInf_singleton]
  obtain ⟨_, hd₂_mem, hd₁_lt_d₂, hd₂_le⟩ :=
    second_sInf_spec_of_finite (consecDiffSet_finite K)
      (two_le_ncard_consecDiffSet_of_totallyReal hd)
  let d₂ : ℝ := sInf (consecDiffSet K \ {1})
  have hd₂_eq : d₂ = sInf (consecDiffSet K \ {sInf (consecDiffSet K)}) := by
    dsimp only [d₂]; rw [hd₁_eq]
  have hd₂_ne1 : d₂ ≠ 1 := by dsimp only [d₂]; rw [← hd₁_eq]; exact hd₁_lt_d₂.ne'
  have hd₂_F : d₂ ∈ consecDiffSet K := hd₂_eq ▸ hd₂_mem
  have hd₂_T : d₂ ∈ salemTraceSet K := by
    have hd₂_diff : d₂ ∈ diffSet K := consecDiffSet_subset_diffSet K hd₂_F
    rw [← salemTraceSet_union_rootOfUnityTraceSet hd, Set.mem_union, hU_eq,
      Set.mem_singleton_iff] at hd₂_diff
    exact hd₂_diff.resolve_right hd₂_ne1
  let m : ℝ := sInf (salemTraceSet K)
  have hm_T : m ∈ salemTraceSet K := sInf_salemTraceSet_mem hd
  have hm_spec := natDegree_of_mem_salemTraceSet hd hm_T
  have hm_le_d₂ : m ≤ d₂ := sInf_salemTraceSet_le hd₂_T
  have hm_diff : m ∈ diffSet K := (salemTraceSet_eq_diffSet_inter_Ioi hd).subset hm_T |>.1
  have h1_Fin : (1 : ℝ) ∈ (consecDiffSet_finite K).toFinset :=
    (Set.Finite.mem_toFinset _).mpr (hd₁_eq ▸ sInf_consecDiffSet_mem K)
  have hd₂_Fin : d₂ ∈ (consecDiffSet_finite K).toFinset :=
    (Set.Finite.mem_toFinset _).mpr hd₂_F
  have hmin : ∀ d ∈ (consecDiffSet_finite K).toFinset, d ∉ ({1} : Finset ℝ) → d₂ ≤ d := by
    intro d hdF hd_not
    rw [Finset.mem_singleton] at hd_not; rw [hd₂_eq]
    exact hd₂_le d ((Set.Finite.mem_toFinset _).mp hdF) (hd₁_eq.symm ▸ hd_not)
  have hd₂_eq_m : d₂ = m := by
    rcases nat_comb_eq_or_sum_s0_of_mem_diffSet hm_diff hd₂_Fin {1}
        (Finset.singleton_subset_iff.mpr h1_Fin) hmin hm_le_d₂ with
        heq | ⟨l, _, hsum⟩
    · exact heq.symm
    · exfalso
      rw [Finset.sum_singleton, mul_one] at hsum
      have hdeg1 : (minpoly ℚ m).natDegree = 1 := hsum ▸ minpoly_rat_natCast_natDegree (l 1)
      have hdeg_ge2 : 2 ≤ (minpoly ℚ m).natDegree := hm_spec.2 ▸ hd
      omega
  exact ⟨hU_eq, hd₁_eq, ⟨d₂, hd₂_T⟩, hd₂_eq_m, hm_T, hm_spec.1, hm_spec.2⟩

end Theorem1_3_vi

section PrimeDegreeCriteria

private lemma natDegree_eq_finrank_of_mem_rootOfUnityTraceSet_ne_one
    {K : Type*} [Field K] [NumberField K] [Algebra K ℝ]
    (hp : Nat.Prime (Module.finrank ℚ K)) {u : ℝ}
    (hu : u ∈ rootOfUnityTraceSet K) (hne : u ≠ 1) :
    (minpoly ℚ u).natDegree = Module.finrank ℚ K ∧
      ∃ a : K, algebraMap K ℝ a = u ∧ Algebra.adjoin ℚ {a} = ⊤ := by
  rcases hu with ⟨hu_trace, a, ha⟩
  let E : IntermediateField ℚ K := ℚ⟮a⟯
  have hint_a : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hdvd : Module.finrank ℚ E ∣ Module.finrank ℚ K :=
    ⟨Module.finrank E K, (Module.finrank_mul_finrank ℚ E K).symm⟩
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hd
  · exfalso
    have hbot : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
    have ha_mem : a ∈ (⊥ : IntermediateField ℚ K) :=
      hbot ▸ IntermediateField.mem_adjoin_simple_self ℚ a
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp ha_mem
    have huq : algebraMap ℚ ℝ q = u := by
      rw [← ha, ← hq]
      simp
    have hq_int : IsIntegral ℤ q :=
      (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℝ)).mp (huq ▸ hu_trace.isIntegral)
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
    have hum : u = (m : ℝ) := by
      rw [← huq, ← hm]
      simp
    have hIoo := hu_trace.mem_Ioo
    rw [hum] at hIoo
    have hlt0 : (0 : ℤ) < m := by exact_mod_cast hIoo.1
    have hlt2 : m < 2 := by exact_mod_cast hIoo.2
    have hm1 : m = 1 := by omega
    exact hne (by rw [hum, hm1, Int.cast_one])
  · have htop : E = ⊤ := IntermediateField.eq_of_le_of_finrank_le le_top <| by
      rw [IntermediateField.finrank_top', hd]
    have hadj : Algebra.adjoin ℚ {a} = ⊤ :=
      (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic a)).mp htop
    have hdeg : (minpoly ℚ u).natDegree = Module.finrank ℚ K := by
      rw [← ha, minpoly_rat_algebraMap_real', ← IntermediateField.adjoin.finrank hint_a]
      change Module.finrank ℚ E = Module.finrank ℚ K
      rw [htop, IntermediateField.finrank_top']
    exact ⟨hdeg, a, ha, hadj⟩

/-- **Prime-degree totient criterion for `U_K = {1}`** (`main.tex:253-254`): if `d = [K : ℚ]`
is prime and `2 * d` is not in the range of Euler's totient function, then
`rootOfUnityTraceSet K = {1}`. -/
theorem rootOfUnityTraceSet_eq_one_of_prime_not_totient {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] (hp : Nat.Prime (Module.finrank ℚ K))
    (hnot : ∀ n : ℕ, n.totient ≠ 2 * Module.finrank ℚ K) :
    rootOfUnityTraceSet K = {1} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (one_mem_rootOfUnityTraceSet K))
  intro u hu
  by_contra hne
  obtain ⟨hdeg, -⟩ := natDegree_eq_finrank_of_mem_rootOfUnityTraceSet_ne_one hp hu hne
  rcases hu.1 with ⟨hu_pos, n, k, hn4, hk1, hkn, hcop, hu_eq⟩
  have htot := (IsRootOfUnityTrace.natDegree_minpoly hn4 hk1 hkn hcop hu_pos hu_eq).2
  rw [hdeg] at htot
  exact hnot n htot.symm

/-- **Prime-degree totient criterion for Theorem 1.3(vi)** (`main.tex:252-254`): when `K` is
totally real of prime degree `d` and `2 * d` is not a totient number, Theorem 1.3(vi) holds. -/
theorem theorem_1_3_vi_of_prime_not_totient {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hp : Nat.Prime (Module.finrank ℚ K))
    (hnot : ∀ n : ℕ, n.totient ≠ 2 * Module.finrank ℚ K) :
    rootOfUnityTraceSet K = {1} ∧
      sInf (consecDiffSet K) = 1 ∧
      (salemTraceSet K).Nonempty ∧
      sInf (consecDiffSet K \ {1}) = sInf (salemTraceSet K) ∧
      sInf (salemTraceSet K) ∈ salemTraceSet K ∧
      IsSalemTrace (sInf (salemTraceSet K)) ∧
      (minpoly ℚ (sInf (salemTraceSet K))).natDegree = Module.finrank ℚ K := by
  have hU := rootOfUnityTraceSet_eq_one_of_prime_not_totient hp hnot
  have hcard : (rootOfUnityTraceSet K).ncard = 1 := by rw [hU, Set.ncard_singleton]
  exact consecDiffSet_eq_one_and_second_eq_min_salemTraceSet hp.two_le hcard

/-- **Prime-degree large-discriminant criterion for `U_K = {1}`** (`main.tex:252-253`): if
`d = [K : ℚ]` is prime and `4 ^ (d * (d - 1)) < (NumberField.discr K).natAbs`, then
`rootOfUnityTraceSet K = {1}`. -/
theorem rootOfUnityTraceSet_eq_one_of_prime_large_discr {K : Type*} [Field K] [NumberField K]
    [Algebra K ℝ] (hp : Nat.Prime (Module.finrank ℚ K))
    (hdiscr : 4 ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1)) <
      (NumberField.discr K).natAbs) :
    rootOfUnityTraceSet K = {1} := by
  classical
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (one_mem_rootOfUnityTraceSet K))
  intro u hu
  by_contra hne
  obtain ⟨hdeg, a, ha, hadj⟩ :=
    natDegree_eq_finrank_of_mem_rootOfUnityTraceSet_ne_one hp hu hne
  have hint_u : IsIntegral ℤ u := hu.1.isIntegral
  have hint_a : IsIntegral ℤ a := (isIntegral_algebraMap_iff (A := K) (B := ℝ)).mp (ha ▸ hint_u)
  let x : 𝓞 K := ⟨a, hint_a⟩
  let θ : TauCeti.NumberField.IntegralPrimitiveElement K := ⟨x, hadj⟩
  have hidx : (minpoly ℤ x).discr = (θ.index : ℤ) ^ 2 * NumberField.discr K :=
    θ.discr_minpoly_eq_index_sq_mul_discr
  have hdiscr_le : (NumberField.discr K).natAbs ≤ (minpoly ℤ x).discr.natAbs := by
    have hnat : (minpoly ℤ x).discr.natAbs = θ.index ^ 2 * (NumberField.discr K).natAbs := by
      rw [hidx, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    rw [hnat]
    exact Nat.le_mul_of_pos_left _ (pow_pos θ.index_pos 2)
  have hmin_rat : minpoly ℚ u = (minpoly ℤ x).map (algebraMap ℤ ℚ) := by
    rw [← ha, minpoly_rat_algebraMap_real']
    exact NumberField.RingOfIntegers.minpoly_rat_coe x
  have hdiscr_rat : (minpoly ℚ u).discr = ((minpoly ℤ x).discr : ℚ) := by
    rw [hmin_rat, (minpoly.monic x.isIntegral).discr_map]
    simp
  have hsep : (minpoly ℚ u).Separable := (minpoly.irreducible hint_u.tower_top).separable
  have hcard : Fintype.card ((minpoly ℚ u).rootSet ℂ) = (minpoly ℚ u).natDegree :=
    Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  let e : Fin (minpoly ℚ u).natDegree ≃ (minpoly ℚ u).rootSet ℂ :=
    (Fintype.equivFinOfCardEq hcard).symm
  have hsq := (minpoly.monic hint_u.tower_top).discrSqrt_sq e
  have hdiscrC : ((minpoly ℤ x).discr : ℂ) = TauCeti.discrSqrt e ^ 2 := by
    rw [hsq, hdiscr_rat]
    simp
  have hnorm_root : ∀ i : Fin (minpoly ℚ u).natDegree, ‖(e i : ℂ)‖ < 2 := by
    intro i
    obtain ⟨him, hre⟩ := hu.1.conjugates_mem_Ioo (e i : ℂ) (e i).2
    have hce : (e i : ℂ) = ((e i : ℂ).re : ℂ) := Complex.ext rfl (by simpa using him)
    rw [hce, Complex.norm_real, Real.norm_eq_abs]
    exact hre
  have hsum_card : ∑ i : Fin (minpoly ℚ u).natDegree, (Finset.Ioi i).card =
      (minpoly ℚ u).natDegree * ((minpoly ℚ u).natDegree - 1) / 2 := by
    simp only [Fin.card_Ioi,
      Fin.sum_univ_eq_sum_range fun i ↦ (minpoly ℚ u).natDegree - 1 - i]
    rw [Finset.sum_range_reflect (fun i ↦ i) (minpoly ℚ u).natDegree, Finset.sum_range_id]
  have hnorm_sqrt : ‖TauCeti.discrSqrt e‖ ≤
      (4 : ℝ) ^ ((minpoly ℚ u).natDegree * ((minpoly ℚ u).natDegree - 1) / 2) := by
    rw [TauCeti.discrSqrt_def, norm_prod]
    calc ∏ i : Fin (minpoly ℚ u).natDegree,
          ‖∏ j ∈ Finset.Ioi i, ((e i : ℂ) - (e j : ℂ))‖
        = ∏ i : Fin (minpoly ℚ u).natDegree,
            ∏ j ∈ Finset.Ioi i, ‖(e i : ℂ) - (e j : ℂ)‖ :=
            Finset.prod_congr rfl fun _ _ ↦ norm_prod _ _
      _ ≤ ∏ i : Fin (minpoly ℚ u).natDegree, ∏ _j ∈ Finset.Ioi i, (4 : ℝ) := by
            refine Finset.prod_le_prod₀
              (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              fun i _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
            calc ‖(e i : ℂ) - (e j : ℂ)‖ ≤ ‖(e i : ℂ)‖ + ‖(e j : ℂ)‖ := norm_sub_le _ _
              _ ≤ 2 + 2 := add_le_add (hnorm_root i).le (hnorm_root j).le
              _ = 4 := by norm_num
      _ = ∏ i : Fin (minpoly ℚ u).natDegree, (4 : ℝ) ^ (Finset.Ioi i).card :=
            Finset.prod_congr rfl fun _ _ ↦ Finset.prod_const (4 : ℝ)
      _ = (4 : ℝ) ^ ∑ i : Fin (minpoly ℚ u).natDegree, (Finset.Ioi i).card := by
            rw [Finset.prod_pow_eq_pow_sum]
      _ = (4 : ℝ) ^ ((minpoly ℚ u).natDegree * ((minpoly ℚ u).natDegree - 1) / 2) := by
            rw [hsum_card]
  have hnorm_discr : ((minpoly ℤ x).discr.natAbs : ℝ) ≤
      (4 : ℝ) ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1)) := by
    have hnormC : ‖((minpoly ℤ x).discr : ℂ)‖ = ((minpoly ℤ x).discr.natAbs : ℝ) := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [← hnormC, hdiscrC, norm_pow]
    calc ‖TauCeti.discrSqrt e‖ ^ 2
        ≤ ((4 : ℝ) ^ ((minpoly ℚ u).natDegree * ((minpoly ℚ u).natDegree - 1) / 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_sqrt 2
      _ = (4 : ℝ) ^ (2 * ((minpoly ℚ u).natDegree * ((minpoly ℚ u).natDegree - 1) / 2)) := by
            rw [← pow_mul, mul_comm _ 2]
      _ ≤ (4 : ℝ) ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1)) := by
            rw [hdeg]
            exact pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le _ 2)
  have hnat_bound : (minpoly ℤ x).discr.natAbs ≤
      4 ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1)) := by
    exact_mod_cast hnorm_discr
  omega

/-- **Prime-degree large-discriminant criterion for Theorem 1.3(vi)** (`main.tex:252-253`):
when `K` is totally real of prime degree `d` and
`4 ^ (d * (d - 1)) < (NumberField.discr K).natAbs`, Theorem 1.3(vi) holds. -/
theorem theorem_1_3_vi_of_prime_large_discr {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] [Algebra K ℝ] (hp : Nat.Prime (Module.finrank ℚ K))
    (hdiscr : 4 ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1)) <
      (NumberField.discr K).natAbs) :
    rootOfUnityTraceSet K = {1} ∧
      sInf (consecDiffSet K) = 1 ∧
      (salemTraceSet K).Nonempty ∧
      sInf (consecDiffSet K \ {1}) = sInf (salemTraceSet K) ∧
      sInf (salemTraceSet K) ∈ salemTraceSet K ∧
      IsSalemTrace (sInf (salemTraceSet K)) ∧
      (minpoly ℚ (sInf (salemTraceSet K))).natDegree = Module.finrank ℚ K := by
  have hU := rootOfUnityTraceSet_eq_one_of_prime_large_discr hp hdiscr
  have hcard : (rootOfUnityTraceSet K).ncard = 1 := by rw [hU, Set.ncard_singleton]
  exact consecDiffSet_eq_one_and_second_eq_min_salemTraceSet hp.two_le hcard

/-- **Existential discriminant threshold for Theorem 1.3(vi) in prime degree**
(`main.tex:252-253`): for every prime degree `d`, there exists `B : ℕ`
(namely `4 ^ (d * (d - 1))`) such that every totally real number field `K` of degree `d`
with `(B : ℤ) < NumberField.discr K` satisfies `U_K = {1}` and Theorem 1.3(vi). -/
theorem exists_discr_bound_theorem_1_3_vi_of_prime.{u} {d : ℕ} (hd : Nat.Prime d) :
    ∃ B : ℕ, ∀ (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
      [Algebra K ℝ], Module.finrank ℚ K = d → (B : ℤ) < NumberField.discr K →
      rootOfUnityTraceSet K = {1} ∧
        sInf (consecDiffSet K) = 1 ∧
        (salemTraceSet K).Nonempty ∧
        sInf (consecDiffSet K \ {1}) = sInf (salemTraceSet K) ∧
        sInf (salemTraceSet K) ∈ salemTraceSet K ∧
        IsSalemTrace (sInf (salemTraceSet K)) ∧
        (minpoly ℚ (sInf (salemTraceSet K))).natDegree = Module.finrank ℚ K := by
  refine ⟨4 ^ (d * (d - 1)), fun K _ _ _ _ hfin hlt ↦ ?_⟩
  have hnat : 4 ^ (d * (d - 1)) < (NumberField.discr K).natAbs := by
    exact_mod_cast lt_of_lt_of_le hlt Int.le_natAbs
  rw [← hfin] at hd hnat
  exact theorem_1_3_vi_of_prime_large_discr hd hnat

end PrimeDegreeCriteria

section ErratumL254

private lemma not_totient_eq_fourteen (m : ℕ) : m.totient ≠ 14 := by
  intro hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have hprod : ∏ p ∈ m.primeFactors, (p ^ (m.factorization p - 1) * (p - 1)) = 14 := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      (Nat.totient_eq_prod_factorization hm0).symm.trans hm
  have h7_dvd : 7 ∣ ∏ p ∈ m.primeFactors, (p ^ (m.factorization p - 1) * (p - 1)) := by
    rw [hprod]
    decide
  obtain ⟨p, hp_mem, h7_fac⟩ :=
    Prime.exists_mem_finset_dvd (Nat.prime_iff.mp (by decide : Nat.Prime 7)) h7_dvd
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hfac_dvd : p ^ (m.factorization p - 1) * (p - 1) ∣ 14 :=
    hprod ▸ Finset.dvd_prod_of_mem _ hp_mem
  have hp1_dvd : p - 1 ∣ 14 := dvd_trans (dvd_mul_left _ _) hfac_dvd
  have hp_le : p ≤ 15 := by
    have := Nat.le_of_dvd (by decide) hp1_dvd
    omega
  have hp2 : 2 ≤ p := hp_prime.two_le
  interval_cases p
  · rcases (by decide : Nat.Prime 7).dvd_mul.mp h7_fac with hpow | h1
    · exact absurd ((by decide : Nat.Prime 7).dvd_of_dvd_pow hpow) (by decide)
    · exact absurd h1 (by decide)
  · rcases (by decide : Nat.Prime 7).dvd_mul.mp h7_fac with hpow | h1
    · exact absurd ((by decide : Nat.Prime 7).dvd_of_dvd_pow hpow) (by decide)
    · exact absurd h1 (by decide)
  all_goals first | exact absurd hp_prime (by decide) | exact absurd hp1_dvd (by decide)

/-- **Erratum (`main.tex:254-255`), large-discriminant branch**: for every `B : ℕ`, there exists
a totally real field `K = ℚ(√p)` of prime degree `2` with `B < NumberField.discr K` that embeds
into the cyclotomic field `ℚ(ζ_p)`. -/
theorem erratum_main_tex_L254_branch_large_discr :
    ∃ d : ℕ, Nat.Prime d ∧ ∀ B : ℕ,
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : NumberField.IsTotallyReal K)
        (_ : Algebra K ℝ),
        Module.finrank ℚ K = d ∧ (B : ℤ) < NumberField.discr K ∧
        ∃ (n : ℕ) (L : Type) (_ : Field L) (_ : NumberField L),
          1 ≤ n ∧ IsCyclotomicExtension {n} ℚ L ∧ Nonempty (K →ₐ[ℚ] L) := by
  refine ⟨2, Nat.prime_two, fun B ↦ ?_⟩
  obtain ⟨p, hp_gt, hp_prime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B 2) (q := 4) (a := 1) (by decide) (by decide)
  have hB_lt : B < p := lt_of_le_of_lt (le_max_left B 2) hp_gt
  have hp2 : 2 < p := lt_of_le_of_lt (le_max_right B 2) hp_gt
  have hp4_nat : p % 4 = 1 := by
    simpa [Nat.ModEq] using hmod
  have hp4 : (p : ℤ) % 4 = 1 := by exact_mod_cast hp4_nat
  have hsf : Squarefree (p : ℤ) := Prime.squarefree (Nat.prime_iff_prime_int.mp hp_prime)
  let s : ℝ := Real.sqrt (p : ℝ)
  have hs_sq : s ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hint_s : IsIntegral ℚ s :=
    ⟨X ^ 2 - C (p : ℚ), monic_X_pow_sub_C _ two_ne_zero, by simp [hs_sq]⟩
  let K_if : IntermediateField ℚ ℝ := ℚ⟮s⟯
  let _ : FiniteDimensional ℚ ↥K_if := IntermediateField.adjoin.finiteDimensional hint_s
  let _ : NumberField ↥K_if := ⟨⟩
  let θK : ↥K_if := IntermediateField.AdjoinSimple.gen ℚ s
  have hθK_sq : θK ^ 2 = algebraMap ℚ ↥K_if (p : ℚ) := Subtype.ext <| by
    change s ^ 2 = ((p : ℚ) : ℝ)
    simp [hs_sq]
  have hirr : Irrational s := hp_prime.irrational_sqrt
  have hmin_s : minpoly ℚ s = X ^ 2 - C (p : ℚ) := by
    have haev : aeval s (X ^ 2 - C (p : ℚ)) = 0 := by simp [hs_sq]
    have hdvd : minpoly ℚ s ∣ X ^ 2 - C (p : ℚ) := minpoly.dvd ℚ s haev
    have hle2 : (minpoly ℚ s).natDegree ≤ 2 := by
      calc (minpoly ℚ s).natDegree
          ≤ (X ^ 2 - C (p : ℚ)).natDegree :=
              natDegree_le_of_dvd hdvd (X_pow_sub_C_ne_zero (by omega : 0 < 2) (p : ℚ))
        _ = 2 := natDegree_X_pow_sub_C _
    have hne1 : (minpoly ℚ s).natDegree ≠ 1 := fun h1 ↦ by
      obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.mp h1
      exact hirr.ne_rat q (by simpa using hq.symm)
    have hpos : 0 < (minpoly ℚ s).natDegree := minpoly.natDegree_pos hint_s
    have hdeg2 : (minpoly ℚ s).natDegree = 2 := by omega
    exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint_s)
      (monic_X_pow_sub_C _ two_ne_zero) hdvd
      (by rw [natDegree_X_pow_sub_C _, hdeg2])).symm
  have hfinK : Module.finrank ℚ ↥K_if = 2 := by
    rw [IntermediateField.adjoin.finrank hint_s, hmin_s, natDegree_X_pow_sub_C _]
  have hmin_θK : minpoly ℚ θK = X ^ 2 - C (p : ℚ) := by
    have h1 : minpoly ℚ (K_if.val θK) = minpoly ℚ θK :=
      minpoly.algHom_eq K_if.val K_if.val.injective θK
    change minpoly ℚ s = minpoly ℚ θK at h1
    exact h1.symm.trans hmin_s
  have hint_θK : IsIntegral ℚ θK := Algebra.IsIntegral.isIntegral θK
  have hadjK : Algebra.adjoin ℚ {θK} = ⊤ := by
    have htop : (ℚ⟮θK⟯ : IntermediateField ℚ ↥K_if) = ⊤ :=
      IntermediateField.eq_of_le_of_finrank_le le_top <| by
        rw [IntermediateField.finrank_top', hfinK, IntermediateField.adjoin.finrank hint_θK,
          hmin_θK, natDegree_X_pow_sub_C _]
    exact (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic θK)).mp htop
  have htr : NumberField.IsTotallyReal ↥K_if :=
    NumberField.isTotallyReal_of_sq_ratCast_of_nonneg hθK_sq hadjK (Nat.cast_nonneg p)
  have hint_Z : IsIntegral ℤ θK :=
    ⟨X ^ 2 - C (p : ℤ), monic_X_pow_sub_C _ two_ne_zero, by
      simp [hθK_sq]⟩
  let θO : 𝓞 ↥K_if := ⟨θK, hint_Z⟩
  have hminZ : minpoly ℤ θO = X ^ 2 - C (p : ℤ) := by
    have hrat := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θO.isIntegral_coe
    rw [NumberField.RingOfIntegers.minpoly_coe] at hrat
    change minpoly ℚ θK = (minpoly ℤ θO).map (algebraMap ℤ ℚ) at hrat
    rw [hmin_θK] at hrat
    have hmap : ((X ^ 2 - C (p : ℤ) : ℤ[X]).map (algebraMap ℤ ℚ)) =
        (X ^ 2 - C (p : ℚ) : ℚ[X]) := by simp
    rw [← hmap] at hrat
    exact Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
      hrat.symm
  have hadjO : Algebra.adjoin ℚ {(θO : ↥K_if)} = ⊤ := hadjK
  have hdiscrK : NumberField.discr ↥K_if = (p : ℤ) :=
    NumberField.discr_eq_of_squarefree_of_mod_four_eq_one hminZ hadjO hsf hp4
  have hD : Int.IsFundamentalDiscr (p : ℤ) :=
    Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨hp4, hsf⟩)
  let _ : NeZero p := ⟨by omega⟩
  let _ : NeZero (p : ℚ) := ⟨by exact_mod_cast (by omega : p ≠ 0)⟩
  let _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let g : CyclotomicField p ℚ :=
    TauCeti.Multiquadratic.fundamentalDiscriminantGaussSum (p : ℤ) hD
  have hg_sq : g ^ 2 = (p : CyclotomicField p ℚ) :=
    TauCeti.Multiquadratic.fundamentalDiscriminantGaussSum_sq (p : ℤ) hD
  let pb : PowerBasis ℚ ↥K_if := IntermediateField.adjoin.powerBasis hint_s
  have hg_root : aeval g (minpoly ℚ pb.gen) = 0 := by
    have hpb_min : minpoly ℚ pb.gen = X ^ 2 - C (p : ℚ) := hmin_θK
    rw [hpb_min, map_sub, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_natCast, hg_sq,
      sub_self]
  let f : ↥K_if →ₐ[ℚ] CyclotomicField p ℚ := pb.lift g hg_root
  refine ⟨↥K_if, inferInstance, inferInstance, htr, inferInstance, hfinK, ?_,
    p, CyclotomicField p ℚ, inferInstance, inferInstance, by omega, inferInstance, ⟨f⟩⟩
  rw [hdiscrK]; exact_mod_cast hB_lt

/-- **Erratum (`main.tex:254-255`), non-totient branch**: the degree-`7` totally real subfield
`K` of `ℚ(ζ_29)` has prime degree `7`, satisfies `m.totient ≠ 2 * 7` for all `m : ℕ`, and
embeds into `ℚ(ζ_29)`. -/
theorem erratum_main_tex_L254_branch_not_totient :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : NumberField.IsTotallyReal K)
      (_ : Algebra K ℝ),
      Nat.Prime (Module.finrank ℚ K) ∧ (∀ m : ℕ, m.totient ≠ 2 * Module.finrank ℚ K) ∧
      ∃ (n : ℕ) (L : Type) (_ : Field L) (_ : NumberField L),
        1 ≤ n ∧ IsCyclotomicExtension {n} ℚ L ∧ Nonempty (K →ₐ[ℚ] L) := by
  let _ : NeZero 29 := ⟨by decide⟩
  let _ : NeZero (29 : ℚ) := ⟨by norm_num⟩
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  let _ : IsCyclotomicExtension {29} ℚ (CyclotomicField 29 ℚ) :=
    CyclotomicField.isCyclotomicExtension 29 ℚ
  have hfinL : Module.finrank ℚ (CyclotomicField 29 ℚ) = 28 := by
    rw [IsCyclotomicExtension.Rat.finrank 29 (CyclotomicField 29 ℚ),
      Nat.totient_prime (by decide)]
  let u₁₂ : (ZMod 29)ˣ := ZMod.unitOfCoprime 12 (by decide)
  have hu₁₂_sq : u₁₂ ^ 2 = -1 := by decide
  have hord : orderOf u₁₂ = 4 := by
    rw [orderOf_eq_iff (by decide : 0 < 4)]
    refine ⟨by decide, fun m hm0 hm4 ↦ ?_⟩
    interval_cases m <;> decide
  let H : Subgroup (ZMod 29)ˣ := Subgroup.zpowers u₁₂
  have hH_card : Nat.card H = 4 := by
    rw [Nat.card_zpowers, hord]
  let e : Gal(CyclotomicField 29 ℚ/ℚ) ≃* (ZMod 29)ˣ :=
    IsCyclotomicExtension.Rat.galEquivZMod 29 (CyclotomicField 29 ℚ)
  let G_sub : Subgroup Gal(CyclotomicField 29 ℚ/ℚ) := Subgroup.comap e.toMonoidHom H
  have hG_equiv : G_sub ≃ H :=
    { toFun := fun σ ↦ ⟨e σ.1, σ.2⟩
      invFun := fun u ↦ ⟨e.symm u.1, by simp [G_sub]⟩
      left_inv := fun σ ↦ Subtype.ext (e.symm_apply_apply σ.1)
      right_inv := fun u ↦ Subtype.ext (e.apply_symm_apply u.1) }
  have hG_card : Nat.card G_sub = 4 := (Nat.card_congr hG_equiv).trans hH_card
  let K_mid : IntermediateField ℚ (CyclotomicField 29 ℚ) := IntermediateField.fixedField G_sub
  let _ : IsGalois ℚ (CyclotomicField 29 ℚ) := IsCyclotomicExtension.isGalois {29} ℚ _
  have hfin_mid_L : Module.finrank K_mid (CyclotomicField 29 ℚ) = 4 := by
    rw [IntermediateField.finrank_fixedField_eq_card, hG_card]
  have hfin_mid : Module.finrank ℚ K_mid = 7 := by
    have hmul := Module.finrank_mul_finrank ℚ K_mid (CyclotomicField 29 ℚ)
    rw [hfin_mid_L, hfinL] at hmul
    omega
  have hconj_mem : Subgroup.zpowers (e.symm (-1)) ≤ G_sub := by
    rw [Subgroup.zpowers_le]
    change e (e.symm (-1)) ∈ H
    rw [e.apply_symm_apply]
    exact ⟨2, by simp [hu₁₂_sq]⟩
  have hK_mid_le :
      K_mid.toSubfield ≤ NumberField.maximalRealSubfield (CyclotomicField 29 ℚ) := by
    have hmax :=
      TauCeti.IsCyclotomicExtension.Rat.toSubfield_fixedField_zpowers_galEquivZMod_symm_neg_one
        29 (CyclotomicField 29 ℚ)
    rw [← hmax]
    exact IntermediateField.fixedField_antitone hconj_mem
  let _ : NumberField.IsTotallyReal K_mid.toSubfield :=
    NumberField.isTotallyReal_iff_le_maximalRealSubfield.mpr hK_mid_le
  let ψ : CyclotomicField 29 ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift (R := ℚ)
  have him_zero : ∀ x : K_mid, (ψ (x : CyclotomicField 29 ℚ)).im = 0 := by
    intro x
    have hx_max : (x : CyclotomicField 29 ℚ) ∈
        NumberField.maximalRealSubfield (CyclotomicField 29 ℚ) := hK_mid_le x.2
    have hstar := (NumberField.mem_maximalRealSubfield_iff (x : CyclotomicField 29 ℚ)).mp
      hx_max ψ.toRingHom
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RCLike.star_def] at hstar
    exact Complex.conj_eq_iff_im.mp hstar
  have hre_eq : ∀ x : K_mid,
      ((ψ (x : CyclotomicField 29 ℚ)).re : ℂ) = ψ (x : CyclotomicField 29 ℚ) := fun x ↦
    Complex.ext rfl (him_zero x).symm
  let σ_rat : K_mid →ₐ[ℚ] ℝ :=
    { toFun := fun x ↦ (ψ (x : CyclotomicField 29 ℚ)).re
      map_one' := by simp
      map_mul' := fun x y ↦ Complex.ofReal_injective <| by
        rw [Complex.ofReal_mul, hre_eq, hre_eq, hre_eq]
        simp [map_mul]
      map_zero' := by simp
      map_add' := fun x y ↦ Complex.ofReal_injective <| by
        rw [Complex.ofReal_add, hre_eq, hre_eq, hre_eq]
        simp [map_add]
      commutes' := fun q ↦ by simp }
  let K_if : IntermediateField ℚ ℝ := σ_rat.fieldRange
  let e_iso : K_mid ≃ₐ[ℚ] ↥K_if := σ_rat.equivFieldRange
  let _ : FiniteDimensional ℚ ↥K_if := Module.Finite.equiv e_iso.toLinearEquiv
  let _ : NumberField ↥K_if := ⟨⟩
  have hfinK : Module.finrank ℚ ↥K_if = 7 := by
    rw [← e_iso.toLinearEquiv.finrank_eq, hfin_mid]
  let e_sub_mid : K_mid.toSubfield ≃+* K_mid :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have htr : NumberField.IsTotallyReal ↥K_if :=
    NumberField.IsTotallyReal.ofRingEquiv (e_sub_mid.trans e_iso.toRingEquiv)
  let emb : ↥K_if →ₐ[ℚ] CyclotomicField 29 ℚ := K_mid.val.comp e_iso.symm.toAlgHom
  refine ⟨↥K_if, inferInstance, inferInstance, htr, inferInstance, ?_, ?_,
    29, CyclotomicField 29 ℚ, inferInstance, inferInstance, by decide, inferInstance, ⟨emb⟩⟩
  · rw [hfinK]; decide
  · intro m
    rw [hfinK]
    exact not_totient_eq_fourteen m

/-- **Erratum (`main.tex:254-255`)**: combined refutation of the literal sub-clause
*"so that the field K cannot be embedded in a cyclotomic field"* across both the
large-discriminant branch and the non-totient branch of `main.tex:252-255`. -/
theorem erratum_main_tex_L254_cyclotomic_embedding :
    (∃ d : ℕ, Nat.Prime d ∧ ∀ B : ℕ,
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : NumberField.IsTotallyReal K)
        (_ : Algebra K ℝ),
        Module.finrank ℚ K = d ∧ (B : ℤ) < NumberField.discr K ∧
        ∃ (n : ℕ) (L : Type) (_ : Field L) (_ : NumberField L),
          1 ≤ n ∧ IsCyclotomicExtension {n} ℚ L ∧ Nonempty (K →ₐ[ℚ] L)) ∧
    (∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : NumberField.IsTotallyReal K)
      (_ : Algebra K ℝ),
      Nat.Prime (Module.finrank ℚ K) ∧ (∀ m : ℕ, m.totient ≠ 2 * Module.finrank ℚ K) ∧
      ∃ (n : ℕ) (L : Type) (_ : Field L) (_ : NumberField L),
        1 ≤ n ∧ IsCyclotomicExtension {n} ℚ L ∧ Nonempty (K →ₐ[ℚ] L)) :=
  ⟨erratum_main_tex_L254_branch_large_discr, erratum_main_tex_L254_branch_not_totient⟩

end ErratumL254

end

end Papers.arxiv_2402_06182
