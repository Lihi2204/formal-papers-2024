module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Wolfgang Erb, "The
   Fekete problem in segmental polynomial interpolation", arXiv:2403.09378,
   https://arxiv.org/abs/2403.09378, DOI: https://doi.org/10.1007/s10543-024-01047-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2403_09378.Vandermonde

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generalized Lagrange Cardinal Polynomials and Zero Localization

Formalizes the unisolvence of regular support sets, normalized and non-normalized cardinal Lagrange
basis polynomials via Cramer's rule, and zero localization and strict positivity of segmental
Lagrange bases from Ludovico Bruni Bruno and Wolfgang Erb, *The Fekete problem in segmental
polynomial interpolation* (`arXiv:2403.09378`).

## Main declarations

* `Papers.arxiv_2403_09378.IsRegular.isUnisolvent`: regular support families of size `r ≥ 1` are
  unisolvent for `Polynomial.degreeLE ℝ (r - 1 : ℕ)`.
* `Papers.arxiv_2403_09378.lagrangeSupport`, `Papers.arxiv_2403_09378.lagrangeSegment`:
  normalized (`\ell_{a_i}`) and non-normalized (`\widehat{\ell}_{s_i}`) Lagrange cardinal
  polynomials, with Cramer's rule (`eval_lagrangeSupport_eq_det_div`,
  `eval_lagrangeSegment_eq_det_div`), duality (`avg_lagrangeSupport`, `integral_lagrangeSegment`),
  row-replacement average identities, and `lagrangeSupport_eq_length_mul_lagrangeSegment`.
* `Papers.arxiv_2403_09378.ncard_roots_lagrangeSegment_in_segment`,
  `Papers.arxiv_2403_09378.lagrangeSegment_pos_on_self`: root localization (`1 - \delta_{i,j}`
  zeros in `s_j`) and strict positivity on `s_j` for segmental Lagrange bases.

## Source correspondence

`main.tex` (`arXiv:2403.09378`):
* Cramer formulas, Lagrange duality, and `\eqref{eq:relationshipavgseg}` (`main.tex:168-270`):
  `lagrangeSupport`, `lagrangeSegment`, `eval_lagrangeSupport_eq_det_div`,
  `eval_lagrangeSegment_eq_det_div`, `lagrangeSupport_eq_length_mul_lagrangeSegment`.
* Localization of segmental Lagrange zeros and positivity (`\label{prop:localisaationbases}`,
  `main.tex:201-210`): `ncard_roots_lagrangeSegment_in_segment`, `lagrangeSegment_pos_on_self`,
  `isRegular_of_isPureSegmental_of_pairwise_disjoint`.
* Unisolvence of regular support sets (`\label{def:unisolvence}`, `main.tex:311`):
  `IsRegular.isUnisolvent`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Polynomial Topology

namespace Papers.arxiv_2403_09378


private lemma continuous_poly (p : ℝ[X]) : Continuous (fun x : ℝ ↦ p.eval x) :=
  p.continuous

private lemma integral_pos_of_pos_on_Ioo {α β : ℝ} (hαβ : α < β) {p : ℝ[X]}
    (hpos : ∀ x ∈ Set.Ioo α β, 0 < p.eval x) :
    0 < ∫ x in α..β, p.eval x := by
  have hnonneg_Icc : ∀ x ∈ Set.Icc α β, 0 ≤ p.eval x := by
    have hcl : closure (Set.Ioo α β) = Set.Icc α β := closure_Ioo hαβ.ne
    have hsub : Set.Ioo α β ⊆ {x : ℝ | 0 ≤ p.eval x} := fun x hx ↦ (hpos x hx).le
    have hclosed : IsClosed {x : ℝ | 0 ≤ p.eval x} :=
      isClosed_le continuous_const (continuous_poly p)
    have hcl_sub := closure_minimal hsub hclosed
    rwa [hcl] at hcl_sub
  let m : ℝ := (α + β) / 2
  have hm_mem : m ∈ Set.Ioo α β := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hpm : 0 < p.eval m := hpos m hm_mem
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.continuousAt_iff.mp (continuous_poly p).continuousAt (p.eval m / 2) (half_pos hpm)
  let rad : ℝ := min (δ / 2) ((β - α) / 4)
  have hrad_pos : 0 < rad := lt_min (half_pos hδ_pos) (by linarith)
  have hα_mr : α ≤ m - rad := by
    have : rad ≤ (β - α) / 4 := min_le_right _ _
    dsimp [m]; linarith
  have hmr_pr : m - rad ≤ m + rad := by linarith
  have hpr_β : m + rad ≤ β := by
    have : rad ≤ (β - α) / 4 := min_le_right _ _
    dsimp [m]; linarith
  have hint_left : 0 ≤ ∫ x in α..(m - rad), p.eval x :=
    intervalIntegral.integral_nonneg hα_mr fun x hx ↦
      hnonneg_Icc x ⟨hx.1, hx.2.trans (hmr_pr.trans hpr_β)⟩
  have hint_right : 0 ≤ ∫ x in (m + rad)..β, p.eval x :=
    intervalIntegral.integral_nonneg hpr_β fun x hx ↦
      hnonneg_Icc x ⟨(hα_mr.trans hmr_pr).trans hx.1, hx.2⟩
  have hmid_le : ∀ x ∈ Set.Icc (m - rad) (m + rad), p.eval m / 2 ≤ p.eval x := by
    intro x hx
    have hdist : dist x m < δ := by
      rw [Real.dist_eq]
      have h1 : |x - m| ≤ rad := abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h2 : rad ≤ δ / 2 := min_le_left _ _
      linarith [half_lt_self hδ_pos]
    have hval := hδ_ball hdist
    rw [Real.dist_eq] at hval
    linarith [(abs_lt.mp hval).1]
  have hint_mid : (2 * rad) * (p.eval m / 2) ≤ ∫ x in (m - rad)..(m + rad), p.eval x := by
    have hconst : ∫ _x in (m - rad)..(m + rad), p.eval m / 2 =
        ((m + rad) - (m - rad)) * (p.eval m / 2) := by
      simp [smul_eq_mul]
      ring
    have hle := intervalIntegral.integral_mono_on hmr_pr
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      ((continuous_poly p).intervalIntegrable _ _) hmid_le
    rw [hconst] at hle
    linarith
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_poly p).intervalIntegrable (μ := MeasureTheory.volume) α (m - rad))
    ((continuous_poly p).intervalIntegrable (μ := MeasureTheory.volume) (m - rad) (m + rad))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_poly p).intervalIntegrable (μ := MeasureTheory.volume) α (m + rad))
    ((continuous_poly p).intervalIntegrable (μ := MeasureTheory.volume) (m + rad) β)
  have hprod : 0 < (2 * rad) * (p.eval m / 2) := by positivity
  linarith [hsplit1, hsplit2, hprod]

private lemma exists_root_in_Ioo_of_integral_eq_zero {α β : ℝ} (hαβ : α < β) {p : ℝ[X]}
    (hint : ∫ x in α..β, p.eval x = 0) :
    ∃ z ∈ Set.Ioo α β, p.eval z = 0 := by
  by_contra! hno
  let m : ℝ := (α + β) / 2
  have hm_mem : m ∈ Set.Ioo α β := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  rcases lt_trichotomy (p.eval m) 0 with hneg | heq | hpos
  · have hall_neg : ∀ x ∈ Set.Ioo α β, p.eval x < 0 := by
      intro x hx
      by_contra! hge
      have hx_gt : 0 < p.eval x := lt_of_le_of_ne hge (hno x hx).symm
      have h0 : (0 : ℝ) ∈ Set.Icc (p.eval m) (p.eval x) := ⟨hneg.le, hx_gt.le⟩
      obtain ⟨z, hz_mem, hzeq⟩ :=
        intermediate_value_uIcc (continuous_poly p).continuousOn
          (Set.Icc_subset_uIcc (a := p.eval m) (b := p.eval x) h0)
      have hz_Ioo : z ∈ Set.Ioo α β := by
        rcases le_total m x with hmx | hxm
        · rw [Set.uIcc_of_le hmx] at hz_mem
          exact ⟨lt_of_lt_of_le hm_mem.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hx.2⟩
        · rw [Set.uIcc_of_ge hxm] at hz_mem
          exact ⟨lt_of_lt_of_le hx.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hm_mem.2⟩
      exact hno z hz_Ioo hzeq
    have hpos_neg : 0 < ∫ x in α..β, (-p).eval x :=
      integral_pos_of_pos_on_Ioo hαβ fun x hx ↦ by simp [hall_neg x hx]
    have hneg_int : ∫ x in α..β, (-p).eval x = 0 := by
      simp_rw [Polynomial.eval_neg, intervalIntegral.integral_neg, hint, neg_zero]
    linarith
  · exact hno m hm_mem heq
  · have hall_pos : ∀ x ∈ Set.Ioo α β, 0 < p.eval x := by
      intro x hx
      by_contra! hle
      have hx_lt : p.eval x < 0 := lt_of_le_of_ne hle (hno x hx)
      have h0 : (0 : ℝ) ∈ Set.Icc (p.eval x) (p.eval m) := ⟨hx_lt.le, hpos.le⟩
      obtain ⟨z, hz_mem, hzeq⟩ :=
        intermediate_value_uIcc (continuous_poly p).continuousOn
          (Set.Icc_subset_uIcc (a := p.eval x) (b := p.eval m) h0)
      have hz_Ioo : z ∈ Set.Ioo α β := by
        rcases le_total x m with hxm | hmx
        · rw [Set.uIcc_of_le hxm] at hz_mem
          exact ⟨lt_of_lt_of_le hx.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hm_mem.2⟩
        · rw [Set.uIcc_of_ge hmx] at hz_mem
          exact ⟨lt_of_lt_of_le hm_mem.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hx.2⟩
      exact hno z hz_Ioo hzeq
    linarith [integral_pos_of_pos_on_Ioo hαβ hall_pos]

private lemma exists_root_in_interiorSet_of_avg_eq_zero {a : Support} (ha : a.IsSegment)
    {p : ℝ[X]} (havg : a.avg (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = 0) :
    ∃ z ∈ a.interiorSet, p.eval z = 0 := by
  have hlen : a.length ≠ 0 := ((a.isSegment_iff_length_pos).mp ha).ne'
  rw [a.avg_poly_of_isSegment ha, mul_eq_zero, inv_eq_zero] at havg
  have hint : ∫ x in a.left..a.right, p.eval x = 0 := havg.resolve_left hlen
  obtain ⟨z, hz, hpz⟩ := exists_root_in_Ioo_of_integral_eq_zero ((a.isSegment_iff).mp ha) hint
  exact ⟨z, (a.mem_interiorSet_iff).mpr hz, hpz⟩

private lemma exists_support_root_of_avg_eq_zero (a : Support) {p : ℝ[X]}
    (havg : a.avg (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = 0) :
    ∃ z : ℝ, (a.IsNode → z = a.left) ∧ (a.IsSegment → z ∈ a.interiorSet) ∧ p.eval z = 0 := by
  rcases a.isNode_or_isSegment with hnode | hseg
  · refine ⟨a.left, fun _ ↦ rfl, fun hs ↦ False.elim (a.not_isNode_and_isSegment ⟨hnode, hs⟩), ?_⟩
    have hval := a.avg_of_isNode hnode (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))
    rw [havg] at hval
    simpa using hval.symm
  · obtain ⟨z, hz_mem, hpz⟩ := exists_root_in_interiorSet_of_avg_eq_zero hseg havg
    exact ⟨z, fun hn ↦ False.elim (a.not_isNode_and_isSegment ⟨hn, hseg⟩), fun _ ↦ hz_mem, hpz⟩

/-- Every regular family of `r` supports (`1 ≤ r`) is unisolvent for
`Polynomial.degreeLE ℝ (r - 1 : ℕ)`: by the mean value theorem, a polynomial whose normalized
averages vanish on `A` has at least `r` distinct real zeros, hence vanishes identically. -/
theorem IsRegular.isUnisolvent {r : ℕ} (hr : 1 ≤ r) {A : Fin r → Support} (hA : IsRegular A) :
    IsUnisolvent A := by
  classical
  obtain ⟨hNN, hSS, hNS⟩ := (isRegular_iff A).mp hA
  rw [isUnisolvent_iff]
  intro p hp havg
  by_contra hp_ne
  have hdeg : p.natDegree ≤ r - 1 :=
    Polynomial.natDegree_le_iff_degree_le.mpr (Polynomial.mem_degreeLE.mp hp)
  choose z hz_node hz_seg hz_eval using fun i : Fin r ↦
    exists_support_root_of_avg_eq_zero (A i) (havg i)
  have hinj : Function.Injective z := by
    intro i j hij
    by_contra hne
    rcases (A i).isNode_or_isSegment with hni | hsi <;>
      rcases (A j).isNode_or_isSegment with hnj | hsj
    · exact hNN hni hnj hne ((hz_node i hni).symm.trans (hij.trans (hz_node j hnj)))
    · have hmem : (A i).left ∈ (A j).interiorSet := by
        rw [← hz_node i hni, hij]
        exact hz_seg j hsj
      exact hNS hni hsj hmem
    · have hmem : (A j).left ∈ (A i).interiorSet := by
        rw [← hz_node j hnj, ← hij]
        exact hz_seg i hsi
      exact hNS hnj hsi hmem
    · have hdisj := hSS hsi hsj hne
      have hmem_j : z i ∈ (A j).interiorSet := hij ▸ hz_seg j hsj
      exact Set.disjoint_left.mp hdisj (hz_seg i hsi) hmem_j
  have hsub : Finset.image z Finset.univ ⊆ p.roots.toFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
    exact hz_eval i
  have hcard_img : (Finset.image z Finset.univ).card = r := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hcard_le : (Finset.image z Finset.univ).card ≤ p.natDegree :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))
  omega

/-! ### 2. Normalized and Non-Normalized Lagrange Bases and Cramer's Rule -/

private lemma det_updateRow_eq_sum_mul_adjugate {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (k : Fin r) (b : Fin r → ℝ) :
    (M.updateRow k b).det = ∑ j : Fin r, b j * M.adjugate j k := by
  rw [← Matrix.cramer_transpose_apply]
  have hb : b = ∑ j : Fin r, b j • Pi.single j (1 : ℝ) := by
    ext m
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hb]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, Matrix.adjugate_def, Matrix.of_apply]

/-- Normalized cardinal Lagrange polynomial `\ell_{a_k} \in \mathbb{P}_{r-1}` associated with the
`k`-th support of `A : Fin r → Support`, defined via Cramer's rule in the monomial basis. -/
def lagrangeSupport {r : ℕ} (A : Fin r → Support) (k : Fin r) : ℝ[X] :=
  let hr : 1 ≤ r := Nat.one_le_of_lt k.2
  let V := vandermondeSupport (monomialBasis hr) A
  ∑ j : Fin r, Polynomial.C (V.adjugate j k / V.det) * (monomialBasis hr j : ℝ[X])

theorem lagrangeSupport_def {r : ℕ} (A : Fin r → Support) (k : Fin r) :
    lagrangeSupport A k =
      let hr : 1 ≤ r := Nat.one_le_of_lt k.2
      let V := vandermondeSupport (monomialBasis hr) A
      ∑ j : Fin r, Polynomial.C (V.adjugate j k / V.det) * (monomialBasis hr j : ℝ[X]) := by rfl

/-- Non-normalized segmental Lagrange polynomial `\widehat{\ell}_{s_k} \in \mathbb{P}_{r-1}`
associated with the `k`-th support of `S : Fin r → Support`. -/
def lagrangeSegment {r : ℕ} (S : Fin r → Support) (k : Fin r) : ℝ[X] :=
  let hr : 1 ≤ r := Nat.one_le_of_lt k.2
  let V := vandermondeSegment (monomialBasis hr) S
  ∑ j : Fin r, Polynomial.C (V.adjugate j k / V.det) * (monomialBasis hr j : ℝ[X])

theorem lagrangeSegment_def {r : ℕ} (S : Fin r → Support) (k : Fin r) :
    lagrangeSegment S k =
      let hr : 1 ≤ r := Nat.one_le_of_lt k.2
      let V := vandermondeSegment (monomialBasis hr) S
      ∑ j : Fin r, Polynomial.C (V.adjugate j k / V.det) * (monomialBasis hr j : ℝ[X]) := by rfl

/-- Every normalized Lagrange polynomial has degree at most `r - 1`. -/
theorem lagrangeSupport_mem_degreeLE {r : ℕ} (A : Fin r → Support) (k : Fin r) :
    lagrangeSupport A k ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ) := by
  rw [lagrangeSupport_def]
  dsimp only
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hj := (monomialBasis (Nat.one_le_of_lt k.2) j).2
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ hj

/-- Every non-normalized segmental Lagrange polynomial has degree at most `r - 1`. -/
theorem lagrangeSegment_mem_degreeLE {r : ℕ} (S : Fin r → Support) (k : Fin r) :
    lagrangeSegment S k ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ) := by
  rw [lagrangeSegment_def]
  dsimp only
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hj := (monomialBasis (Nat.one_le_of_lt k.2) j).2
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ hj

private lemma vandermondeSupportReplace_basis_change {r : ℕ}
    (B B' : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    (A : Fin r → Support) (k : Fin r) (x : ℝ) :
    vandermondeSupportReplace B' A k x = vandermondeSupportReplace B A k x * B.toMatrix B' := by
  ext i j
  rw [vandermondeSupportReplace_apply, Matrix.mul_apply]
  have hsum : B' j = ∑ m : Fin r, B.toMatrix B' m j • B m := (B.sum_toMatrix_smul_self B' j).symm
  have hcoe : (B' j : ℝ[X]) = ∑ m : Fin r, B.toMatrix B' m j • (B m : ℝ[X]) := by
    have h := congrArg (Submodule.subtype _) hsum
    simpa only [map_sum, Submodule.coe_subtype, SetLike.val_smul] using h
  split_ifs with hik
  · simp only [vandermondeSupportReplace_apply, hik, ↓reduceIte]
    rw [hcoe, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.eval_smul, smul_eq_mul, mul_comm]
  · simp only [vandermondeSupportReplace_apply, hik, ↓reduceIte]
    have hcm := congrArg (fun M ↦ M i j) (vandermondeSupport_basis_change B B' A)
    simpa [vandermondeSupport_apply, Matrix.mul_apply] using hcm

private lemma vandermondeSegmentReplace_basis_change {r : ℕ}
    (B B' : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    (S : Fin r → Support) (k : Fin r) (x : ℝ) :
    vandermondeSegmentReplace B' S k x = vandermondeSegmentReplace B S k x * B.toMatrix B' := by
  ext i j
  rw [vandermondeSegmentReplace_apply, Matrix.mul_apply]
  have hsum : B' j = ∑ m : Fin r, B.toMatrix B' m j • B m := (B.sum_toMatrix_smul_self B' j).symm
  have hcoe : (B' j : ℝ[X]) = ∑ m : Fin r, B.toMatrix B' m j • (B m : ℝ[X]) := by
    have h := congrArg (Submodule.subtype _) hsum
    simpa only [map_sum, Submodule.coe_subtype, SetLike.val_smul] using h
  split_ifs with hik
  · simp only [vandermondeSegmentReplace_apply, hik, ↓reduceIte]
    rw [hcoe, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.eval_smul, smul_eq_mul, mul_comm]
  · simp only [vandermondeSegmentReplace_apply, hik, ↓reduceIte]
    have hcm := congrArg (fun M ↦ M i j) (vandermondeSegment_basis_change B B' S)
    simpa [vandermondeSegment_apply, Matrix.mul_apply] using hcm

/-- Cramer's rule `\ell_{a_k}(x) = \det V_k^B(\mathcal{A})(x) / \det V^B(\mathcal{A})` for any
basis `B` of `Polynomial.degreeLE ℝ (r - 1 : ℕ)`. -/
theorem eval_lagrangeSupport_eq_det_div {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    (A : Fin r → Support) (k : Fin r) (x : ℝ) :
    (lagrangeSupport A k).eval x =
      (vandermondeSupportReplace B A k x).det / (vandermondeSupport B A).det := by
  let hr : 1 ≤ r := Nat.one_le_of_lt k.2
  let B₀ := monomialBasis hr
  have hupd : vandermondeSupportReplace B₀ A k x =
      (vandermondeSupport B₀ A).updateRow k (fun j ↦ (B₀ j : ℝ[X]).eval x) := by
    ext i j
    simp [Matrix.updateRow_apply]
  have heval₀ : (lagrangeSupport A k).eval x =
      (vandermondeSupportReplace B₀ A k x).det / (vandermondeSupport B₀ A).det := by
    rw [lagrangeSupport_def, hupd, det_updateRow_eq_sum_mul_adjugate, Finset.sum_div]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heval₀]
  have hM_ne : (B₀.toMatrix B).det ≠ 0 := by
    exact isUnit_iff_ne_zero.mp (B₀.isUnit_det B)
  rw [vandermondeSupportReplace_basis_change B₀ B A k x, vandermondeSupport_basis_change B₀ B A,
    Matrix.det_mul, Matrix.det_mul, mul_div_mul_right _ _ hM_ne]

/-- Segmental Cramer's rule
`\widehat{\ell}_{s_k}(x) = \det \widehat{V}_k^B(\mathcal{S})(x) / \det \widehat{V}^B(\mathcal{S})`
for any basis `B` of `Polynomial.degreeLE ℝ (r - 1 : ℕ)`. -/
theorem eval_lagrangeSegment_eq_det_div {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    (S : Fin r → Support) (k : Fin r) (x : ℝ) :
    (lagrangeSegment S k).eval x =
      (vandermondeSegmentReplace B S k x).det / (vandermondeSegment B S).det := by
  let hr : 1 ≤ r := Nat.one_le_of_lt k.2
  let B₀ := monomialBasis hr
  have hupd : vandermondeSegmentReplace B₀ S k x =
      (vandermondeSegment B₀ S).updateRow k (fun j ↦ (B₀ j : ℝ[X]).eval x) := by
    ext i j
    simp [Matrix.updateRow_apply]
  have heval₀ : (lagrangeSegment S k).eval x =
      (vandermondeSegmentReplace B₀ S k x).det / (vandermondeSegment B₀ S).det := by
    rw [lagrangeSegment_def, hupd, det_updateRow_eq_sum_mul_adjugate, Finset.sum_div]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heval₀]
  have hM_ne : (B₀.toMatrix B).det ≠ 0 := isUnit_iff_ne_zero.mp (B₀.isUnit_det B)
  rw [vandermondeSegmentReplace_basis_change B₀ B S k x, vandermondeSegment_basis_change B₀ B S,
    Matrix.det_mul, Matrix.det_mul, mul_div_mul_right _ _ hM_ne]

/-- Row-replacement determinant identity: the normalized average of `\ell_{a_k}` over any support
`a` equals `\det V^B(\text{update } \mathcal{A}\; k\; a) / \det V^B(\mathcal{A})`. -/
theorem avg_lagrangeSupport_eq_det_div {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    (A : Fin r → Support) (k : Fin r) (a : Support) :
    a.avg ((lagrangeSupport A k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      (vandermondeSupport B (Function.update A k a)).det / (vandermondeSupport B A).det := by
  let hr : 1 ≤ r := Nat.one_le_of_lt k.2
  let B₀ := monomialBasis hr
  have hupd : vandermondeSupport B₀ (Function.update A k a) =
      (vandermondeSupport B₀ A).updateRow k
        (fun j ↦ a.avg ((B₀ j : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))) := by
    ext i j
    by_cases hik : i = k <;> simp [Matrix.updateRow_apply, hik]
  have hmap : (lagrangeSupport A k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) =
      ∑ j : Fin r, ((vandermondeSupport B₀ A).adjugate j k / (vandermondeSupport B₀ A).det) •
        ((B₀ j : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by
    ext x
    rw [lagrangeSupport_def]
    simp [B₀, Polynomial.eval_finsetSum]
  rw [hmap, a.avg_finsetSum]
  have hsum : (∑ j : Fin r,
      a.avg (((vandermondeSupport B₀ A).adjugate j k / (vandermondeSupport B₀ A).det) •
        ((B₀ j : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)))) =
      (vandermondeSupport B₀ (Function.update A k a)).det / (vandermondeSupport B₀ A).det := by
    rw [hupd, det_updateRow_eq_sum_mul_adjugate, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [a.avg_smul]
    ring
  rw [hsum]
  have hM_ne : (B₀.toMatrix B).det ≠ 0 := isUnit_iff_ne_zero.mp (B₀.isUnit_det B)
  rw [vandermondeSupport_basis_change B₀ B (Function.update A k a),
    vandermondeSupport_basis_change B₀ B A, Matrix.det_mul, Matrix.det_mul,
    mul_div_mul_right _ _ hM_ne]

/-- Row-replacement integral identity for non-normalized segmental Lagrange polynomials:
`\int_a \widehat{\ell}_{s_k} = \det \widehat{V}^B(\text{update } \mathcal{S}\; k\; a) /`
`\det \widehat{V}^B(\mathcal{S})`. -/
theorem integral_lagrangeSegment_eq_det_div {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    (S : Fin r → Support) (k : Fin r) (a : Support) :
    ∫ x in a.left..a.right, (lagrangeSegment S k).eval x =
      (vandermondeSegment B (Function.update S k a)).det / (vandermondeSegment B S).det := by
  let hr : 1 ≤ r := Nat.one_le_of_lt k.2
  let B₀ := monomialBasis hr
  have hupd : vandermondeSegment B₀ (Function.update S k a) =
      (vandermondeSegment B₀ S).updateRow k
        (fun j ↦ ∫ x in a.left..a.right, (B₀ j : ℝ[X]).eval x) := by
    ext i j
    by_cases hik : i = k <;> simp [Matrix.updateRow_apply, hik]
  rw [← a.rawIntegral_poly]
  have hmap : (lagrangeSegment S k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) =
      ∑ j : Fin r, ((vandermondeSegment B₀ S).adjugate j k / (vandermondeSegment B₀ S).det) •
        ((B₀ j : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by
    ext x
    rw [lagrangeSegment_def]
    simp [B₀, Polynomial.eval_finsetSum]
  rw [hmap, a.rawIntegral_eq_length_mul_avg, a.avg_finsetSum, Finset.mul_sum]
  have hsum : (∑ j : Fin r,
      a.length * a.avg (((vandermondeSegment B₀ S).adjugate j k / (vandermondeSegment B₀ S).det) •
        ((B₀ j : ℝ[X]).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)))) =
      (vandermondeSegment B₀ (Function.update S k a)).det / (vandermondeSegment B₀ S).det := by
    rw [hupd, det_updateRow_eq_sum_mul_adjugate, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [a.avg_smul, ← mul_assoc, mul_comm a.length _, mul_assoc, ← a.rawIntegral_eq_length_mul_avg,
      a.rawIntegral_poly]
    ring
  rw [hsum]
  have hM_ne : (B₀.toMatrix B).det ≠ 0 := isUnit_iff_ne_zero.mp (B₀.isUnit_det B)
  rw [vandermondeSegment_basis_change B₀ B (Function.update S k a),
    vandermondeSegment_basis_change B₀ B S, Matrix.det_mul, Matrix.det_mul,
    mul_div_mul_right _ _ hM_ne]

/-- Normalized Lagrange duality
`\frac{1}{|a_i|} \int_{a_i} \ell_{a_k}(x)\,\mathrm{d}x = \delta_{i,k}` for unisolvent support
families. -/
theorem avg_lagrangeSupport {r : ℕ} {A : Fin r → Support} (hA : IsUnisolvent A)
    (i k : Fin r) :
    (A i).avg ((lagrangeSupport A k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      if i = k then 1 else 0 := by
  let hr : 1 ≤ r := Nat.one_le_of_lt k.2
  let B₀ := monomialBasis hr
  have hdet_ne : (vandermondeSupport B₀ A).det ≠ 0 :=
    (isUnisolvent_iff_det_vandermondeSupport_ne_zero B₀ A).mp hA
  rw [avg_lagrangeSupport_eq_det_div B₀ A k (A i)]
  split_ifs with hik
  · subst hik
    rw [Function.update_eq_self, div_self hdet_ne]
  · have hzero : (vandermondeSupport B₀ (Function.update A k (A i))).det = 0 := by
      refine Matrix.det_zero_of_row_eq hik ?_
      ext j
      simp [hik]
    rw [hzero, zero_div]

/-- Uniqueness characterization of `lagrangeSupport A k` in `Polynomial.degreeLE ℝ (r - 1 : ℕ)`. -/
theorem eq_lagrangeSupport_of_avg {r : ℕ} {A : Fin r → Support} (hA : IsUnisolvent A)
    {k : Fin r} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ))
    (havg : ∀ i : Fin r, (A i).avg (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      if i = k then 1 else 0) :
    p = lagrangeSupport A k := by
  have hsub_mem : p - lagrangeSupport A k ∈ Polynomial.degreeLE ℝ (r - 1 : ℕ) :=
    Submodule.sub_mem _ hp (lagrangeSupport_mem_degreeLE A k)
  have hsub_zero : p - lagrangeSupport A k = 0 := by
    refine (isUnisolvent_iff A).mp hA _ hsub_mem fun i ↦ ?_
    have hmap : (p - lagrangeSupport A k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) =
        p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) -
          (lagrangeSupport A k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) := by
      ext x; simp
    rw [hmap, (A i).avg_sub, havg i, avg_lagrangeSupport hA i k, sub_self]
  exact sub_eq_zero.mp hsub_zero

/-- On pure pairwise-distinct nodes `\xi`, `lagrangeSupport` coincides with Mathlib's
`Lagrange.basis Finset.univ ξ`. -/
theorem lagrangeSupport_nodeSupports {r : ℕ} {ξ : Fin r → ℝ}
    (hξ : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) (hinj : Function.Injective ξ) (k : Fin r) :
    lagrangeSupport (nodeSupports ξ hξ) k = Lagrange.basis Finset.univ ξ k := by
  have hr : 1 ≤ r := Nat.one_le_of_lt k.2
  have hreg : IsRegular (nodeSupports ξ hξ) := (isRegular_nodeSupports_iff hξ).mpr hinj
  have hunis : IsUnisolvent (nodeSupports ξ hξ) := hreg.isUnisolvent hr
  symm
  refine eq_lagrangeSupport_of_avg hunis ?_ fun i ↦ ?_
  · rw [Polynomial.mem_degreeLE, Lagrange.degree_basis hinj.injOn (Finset.mem_univ k)]
    simp
  · rw [nodeSupports_apply, Support.avg_node]
    change (Lagrange.basis Finset.univ ξ k).eval (ξ i) = if i = k then 1 else 0
    split_ifs with hik
    · subst hik
      exact Lagrange.eval_basis_self hinj.injOn (Finset.mem_univ i)
    · exact Lagrange.eval_basis_of_ne (Ne.symm hik) (Finset.mem_univ i)

/-- Non-normalized segmental Vandermonde determinant is nonzero iff `S` is pure-segmental and
unisolvent. -/
theorem det_vandermondeSegment_ne_zero_iff {r : ℕ}
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ))) (S : Fin r → Support) :
    (vandermondeSegment B S).det ≠ 0 ↔ IsPureSegmental S ∧ IsUnisolvent S := by
  rw [vandermondeSegment_eq_diagonal_mul_vandermondeSupport, Matrix.det_mul, Matrix.det_diagonal,
    mul_ne_zero_iff, Finset.prod_ne_zero_iff, isPureSegmental_iff,
    isUnisolvent_iff_det_vandermondeSupport_ne_zero B S]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h i
    have hne : (S i).length ≠ 0 := h i (Finset.mem_univ i)
    exact ((S i).isSegment_iff_length_pos).mpr (lt_of_le_of_ne (S i).length_nonneg hne.symm)
  · intro h i _
    exact (((S i).isSegment_iff_length_pos).mp (h i)).ne'

/-- Segmental Lagrange duality `\int_{s_i} \widehat{\ell}_{s_k}(x)\,\mathrm{d}x = \delta_{i,k}`. -/
theorem integral_lagrangeSegment {r : ℕ} {S : Fin r → Support} (hS : IsPureSegmental S)
    (hunis : IsUnisolvent S) (i k : Fin r) :
    ∫ x in (S i).left..(S i).right, (lagrangeSegment S k).eval x =
      if i = k then 1 else 0 := by
  let hr : 1 ≤ r := Nat.one_le_of_lt k.2
  let B₀ := monomialBasis hr
  have hdet_ne : (vandermondeSegment B₀ S).det ≠ 0 :=
    (det_vandermondeSegment_ne_zero_iff B₀ S).mpr ⟨hS, hunis⟩
  rw [integral_lagrangeSegment_eq_det_div B₀ S k (S i)]
  split_ifs with hik
  · subst hik
    rw [Function.update_eq_self, div_self hdet_ne]
  · have hzero : (vandermondeSegment B₀ (Function.update S k (S i))).det = 0 := by
      refine Matrix.det_zero_of_row_eq hik ?_
      ext j
      simp [hik]
    rw [hzero, zero_div]

/-- Relation `\ell_{s_k}(x) = |s_k|\, \widehat{\ell}_{s_k}(x)` between normalized and
non-normalized segmental Lagrange basis polynomials. -/
theorem lagrangeSupport_eq_length_mul_lagrangeSegment {r : ℕ} {S : Fin r → Support}
    (hS : IsPureSegmental S) (hunis : IsUnisolvent S) (k : Fin r) :
    lagrangeSupport S k = Polynomial.C (S k).length * lagrangeSegment S k := by
  symm
  refine eq_lagrangeSupport_of_avg hunis ?_ fun i ↦ ?_
  · rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (lagrangeSegment_mem_degreeLE S k)
  · have hseg_i : (S i).IsSegment := (isPureSegmental_iff S).mp hS i
    rw [(S i).avg_poly_of_isSegment hseg_i]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, intervalIntegral.integral_const_mul]
    rw [integral_lagrangeSegment hS hunis i k]
    split_ifs with hik
    · subst hik
      have hlen : (S i).length ≠ 0 := (((S i).isSegment_iff_length_pos).mp hseg_i).ne'
      field_simp [hlen]
    · ring

/-! ### 3. Zero Localization and Positivity of Segmental Lagrange Bases -/

/-- Root localization for segmental Lagrange basis polynomials: for any pure-segmental regular
family `S` (segments overlapping at most in their endpoints, including disjoint segments),
`\widehat{\ell}_{s_i}` has `1 - \delta_{i,j}` zeros in segment `s_j`. -/
theorem ncard_roots_lagrangeSegment_in_segment {r : ℕ} {S : Fin r → Support}
    (hS : IsPureSegmental S) (hreg : IsRegular S) (i j : Fin r) :
    Set.ncard {x ∈ (S j).toSet | (lagrangeSegment S i).eval x = 0} =
      if i = j then 0 else 1 := by
  classical
  have hr : 1 ≤ r := Nat.one_le_of_lt i.2
  have hunis : IsUnisolvent S := hreg.isUnisolvent hr
  have hseg_all : ∀ m, (S m).IsSegment := (isPureSegmental_iff S).mp hS
  obtain ⟨_, hdisj_int, _⟩ := (isRegular_iff S).mp hreg
  let p : ℝ[X] := lagrangeSegment S i
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hint := integral_lagrangeSegment hS hunis i i
    simp [p, hp0] at hint
  have hp_deg : p.natDegree ≤ r - 1 :=
    Polynomial.natDegree_le_iff_degree_le.mpr
      (Polynomial.mem_degreeLE.mp (lagrangeSegment_mem_degreeLE S i))
  have hex_other : ∀ m : {m : Fin r // m ≠ i},
      ∃ z ∈ (S m.1).interiorSet, p.eval z = 0 := by
    intro ⟨m, hmi⟩
    have hint := integral_lagrangeSegment hS hunis m i
    simp only [hmi, ↓reduceIte] at hint
    obtain ⟨z, hz, hpz⟩ := exists_root_in_Ioo_of_integral_eq_zero
      (((S m).isSegment_iff).mp (hseg_all m)) hint
    exact ⟨z, ((S m).mem_interiorSet_iff).mpr hz, hpz⟩
  choose z hz_mem hz_root using hex_other
  have hz_inj : Function.Injective z := by
    intro a b hab
    by_contra hne
    have hne_val : a.1 ≠ b.1 := fun hv ↦ hne (Subtype.ext hv)
    exact Set.disjoint_left.mp (hdisj_int (hseg_all a.1) (hseg_all b.1) hne_val)
      (hz_mem a) (hab ▸ hz_mem b)
  let Z : Finset ℝ := Finset.image z Finset.univ
  have hZ_card : Z.card = r - 1 := by
    rw [Finset.card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique]
  have hZ_sub : Z ⊆ p.roots.toFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨m, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
    exact hz_root m
  have hcard_roots_le : p.roots.toFinset.card ≤ r - 1 :=
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)).trans hp_deg
  have hZ_eq : Z = p.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hZ_sub (by omega)
  have hall_roots : ∀ x : ℝ, p.eval x = 0 ↔ ∃ m : {m : Fin r // m ≠ i}, z m = x := by
    intro x
    have hx_iff : p.eval x = 0 ↔ x ∈ p.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
    rw [hx_iff, ← hZ_eq, Finset.mem_image]
    simp
  have hdisj_int_toSet : ∀ {m n : Fin r}, m ≠ n →
      Disjoint (S m).interiorSet (S n).toSet := by
    intro m n hmn
    have hd := ((S m).disjoint_interiorSet_iff (S n) (hseg_all m) (hseg_all n)).mp
      (hdisj_int (hseg_all m) (hseg_all n) hmn)
    rw [Set.disjoint_left]
    intro x hxm hxn
    rw [(S m).mem_interiorSet_iff] at hxm
    rw [(S n).mem_toSet_iff] at hxn
    rcases hd with hmn_le | hnm_le <;> linarith
  split_ifs with hij
  · subst hij
    have hempty : {x ∈ (S i).toSet | p.eval x = 0} = ∅ := by
      ext x
      simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxi hpx
      obtain ⟨m, rfl⟩ := (hall_roots _).mp hpx
      exact Set.disjoint_left.mp (hdisj_int_toSet m.2) (hz_mem m) hxi
    change Set.ncard {x ∈ (S i).toSet | p.eval x = 0} = 0
    rw [hempty, Set.ncard_empty]
  · have hji : j ≠ i := Ne.symm hij
    let m₀ : {m : Fin r // m ≠ i} := ⟨j, hji⟩
    have hsingle : {x ∈ (S j).toSet | p.eval x = 0} = {z m₀} := by
      ext x
      simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxj, hpx⟩
        obtain ⟨m, rfl⟩ := (hall_roots _).mp hpx
        by_cases hmj : m.1 = j
        · have hm_eq : m = m₀ := Subtype.ext hmj
          rw [hm_eq]
        · exact False.elim (Set.disjoint_left.mp (hdisj_int_toSet hmj) (hz_mem m) hxj)
      · rintro rfl
        have hzm := ((S j).mem_interiorSet_iff).mp (hz_mem m₀)
        exact ⟨((S j).mem_toSet_iff).mpr ⟨hzm.1.le, hzm.2.le⟩, hz_root m₀⟩
    change Set.ncard {x ∈ (S j).toSet | p.eval x = 0} = 1
    rw [hsingle, Set.ncard_singleton]

/-- Strict positivity of `\widehat{\ell}_{s_j}` on its own segment `s_j`. -/
theorem lagrangeSegment_pos_on_self {r : ℕ} {S : Fin r → Support}
    (hS : IsPureSegmental S) (hreg : IsRegular S) (j : Fin r) {x : ℝ}
    (hx : x ∈ (S j).toSet) :
    0 < (lagrangeSegment S j).eval x := by
  have hr : 1 ≤ r := Nat.one_le_of_lt j.2
  have hunis : IsUnisolvent S := hreg.isUnisolvent hr
  have hseg_j : (S j).IsSegment := (isPureSegmental_iff S).mp hS j
  have hlt_j : (S j).left < (S j).right := ((S j).isSegment_iff).mp hseg_j
  have hncard := ncard_roots_lagrangeSegment_in_segment hS hreg j j
  simp only [↓reduceIte] at hncard
  have hfinite : {y ∈ (S j).toSet | (lagrangeSegment S j).eval y = 0}.Finite := by
    let p := lagrangeSegment S j
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hint := integral_lagrangeSegment hS hunis j j
      simp [p, hp0] at hint
    refine p.roots.toFinset.finite_toSet.subset ?_
    rintro y ⟨_, hpy⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
    exact hpy
  have hempty : {y ∈ (S j).toSet | (lagrangeSegment S j).eval y = 0} = ∅ :=
    (Set.ncard_eq_zero (hs := hfinite)).mp hncard
  have hno_zero : ∀ y ∈ (S j).toSet, (lagrangeSegment S j).eval y ≠ 0 := by
    intro y hy hpy
    have hmem : y ∈ ({w ∈ (S j).toSet | (lagrangeSegment S j).eval w = 0} : Set ℝ) := ⟨hy, hpy⟩
    rw [hempty] at hmem
    exact hmem
  by_contra! hle
  have hx_neg : (lagrangeSegment S j).eval x < 0 := lt_of_le_of_ne hle (hno_zero x hx)
  have hall_neg : ∀ y ∈ (S j).toSet, (lagrangeSegment S j).eval y ≤ 0 := by
    intro y hy
    by_contra! hy_pos
    have h0 : (0 : ℝ) ∈ Set.Icc ((lagrangeSegment S j).eval x)
        ((lagrangeSegment S j).eval y) := ⟨hx_neg.le, hy_pos.le⟩
    obtain ⟨z, hz_mem, hzeq⟩ :=
      intermediate_value_uIcc (continuous_poly (lagrangeSegment S j)).continuousOn
        (Set.Icc_subset_uIcc h0)
    have hz_in : z ∈ (S j).toSet := by
      rw [Support.mem_toSet_iff] at hx hy ⊢
      rcases le_total x y with hxy | hyx
      · rw [Set.uIcc_of_le hxy] at hz_mem
        exact ⟨hx.1.trans hz_mem.1, hz_mem.2.trans hy.2⟩
      · rw [Set.uIcc_of_ge hyx] at hz_mem
        exact ⟨hy.1.trans hz_mem.1, hz_mem.2.trans hx.2⟩
    exact hno_zero z hz_in hzeq
  have hint_le : ∫ y in (S j).left..(S j).right, (lagrangeSegment S j).eval y ≤ 0 := by
    have h1 : 0 ≤ ∫ y in (S j).left..(S j).right, -(lagrangeSegment S j).eval y :=
      intervalIntegral.integral_nonneg hlt_j.le fun y hy ↦
        neg_nonneg.mpr (hall_neg y (((S j).mem_toSet_iff).mpr hy))
    rw [intervalIntegral.integral_neg] at h1
    linarith
  have hint_one := integral_lagrangeSegment hS hunis j j
  simp only [↓reduceIte] at hint_one
  linarith


/-- Pairwise disjoint proper segments automatically form a regular support family. -/
theorem isRegular_of_isPureSegmental_of_pairwise_disjoint {r : ℕ} {S : Fin r → Support}
    (hS : IsPureSegmental S) (hdisj : Pairwise fun i j ↦ Disjoint (S i).toSet (S j).toSet) :
    IsRegular S := by
  rw [isRegular_iff]
  have hseg : ∀ m, (S m).IsSegment := (isPureSegmental_iff S).mp hS
  refine ⟨fun {i} _ hni ↦ False.elim ((S i).not_isNode_and_isSegment ⟨hni, hseg i⟩), ?_,
    fun {i} _ hni ↦ False.elim ((S i).not_isNode_and_isSegment ⟨hni, hseg i⟩)⟩
  intro i j _ _ hij
  exact (hdisj hij).mono (fun x hx ↦ by
    have h := ((S i).mem_interiorSet_iff).mp hx
    exact ((S i).mem_toSet_iff).mpr ⟨h.1.le, h.2.le⟩) (fun x hx ↦ by
    have h := ((S j).mem_interiorSet_iff).mp hx
    exact ((S j).mem_toSet_iff).mpr ⟨h.1.le, h.2.le⟩)

end Papers.arxiv_2403_09378
