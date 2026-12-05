module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xizhi Liu, Jie Ma, Tianhen Wang, Tianming
   Zhu, "Uniquely colorable hypergraphs", arXiv:2409.01654, https://arxiv.org/abs/2409.01654v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01654.LargeKRegime
public import Papers.arxiv_2409_01654.PositiveIDegree

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-$k$ Regime, Main Codegree Theorem, and Positive $i$-Degree Corollary for `arXiv:2409.01654`

Formalization of the small-$k$ regime ($k < \frac{4r - 2}{3}$), the main positive-codegree unique
$k$-colorability theorem and exact evaluation of $\Phi_{k,r}$, the isolated-vertex necessity
counterexample, and the unconditional positive minimum $i$-degree threshold upper bound and exact
tight regime ($k \le \frac{4i + 2}{3}$) from Xizhi Liu, Jie Ma, Tianhen Wang, and Tianming Zhu,
*Uniquely colorable hypergraphs* (`arXiv:2409.01654`), proved in Lean with standard Lean axioms.

## Main declarations

- `isUniquelyKColorable_of_k_small`, `k_small_induction_claim`, `k_small_bad_part_claim`,
  `k_small_good_part_claim`
- `isUniquelyKColorable_of_mainCodegreeThresholdVal_lt`,
  `isUniquelyKColorable_of_piecewise_codegree_gt`, `main_theorem`,
  `phiCodegree_eq_mainCodegreeThresholdVal`, `phiCodegree_eq_max`,
  `isolated_vertex_counterexample`
- `phiIDegree_le_choose_mul_pow`, `phiIDegree_eq_choose_mul_pow_of_le`

## Source correspondence

- `main.tex`:
  - Lines `202–229` (`\label{THM:main}`, and post-theorem remarks):
    `isUniquelyKColorable_of_mainCodegreeThresholdVal_lt`,
    `isUniquelyKColorable_of_piecewise_codegree_gt`, `main_theorem`,
    `phiCodegree_eq_mainCodegreeThresholdVal`, `phiCodegree_eq_max`,
    `isolated_vertex_counterexample`.
  - Lines `371–384`: `phiIDegree_le_choose_mul_pow`,
    `phiIDegree_eq_choose_mul_pow_of_le`.
  - Lines `660–662`, `1088–1273`: `isUniquelyKColorable_of_k_small`,
    `k_small_induction_claim`, `k_small_bad_part_claim`, `k_small_good_part_claim`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2409_01654

/-! ### 1. Inductive proof of unique $k$-colorability in the small-$k$ regime ($k <
\frac{4r - 2}{3}$) -/

section SmallKRegimeProof

private lemma k_small_link_codegree_gt {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 3 ≤ r) (hrk : r ≤ k)
    (hregime : (k : ℝ) < (4 * (r : ℝ) - 2) / 3) (hno : HasNoIsolatedVertices H)
    (hdeg : ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) {i : Fin k} (hi : i ∈ goodColors k φ)
    {v : V} (hv : v ∈ fiberFinset φ i) :
    (((k - 1 : ℕ) : ℝ) - ((r - 1 : ℕ) : ℝ) + 1) / (((k - 1 : ℕ) : ℝ) + 2) *
        (#(H.neighborhood {v}) : ℝ) < ((vertexLinkGraph H v).minPosCodegree : ℝ) ∧
      (3 * ((k - 1 : ℕ) : ℝ) - 3 * ((r - 1 : ℕ) : ℝ) + 1) / (3 * ((k - 1 : ℕ) : ℝ) - 2) *
        (#(H.neighborhood {v}) : ℝ) < ((vertexLinkGraph H v).minPosCodegree : ℝ) := by
  have hN_add : (#(H.neighborhood {v}) : ℝ) + (#(fiberFinset φ i) : ℝ) ≤ (Fintype.card V : ℝ) :=
    by exact_mod_cast card_vertexNeighborhood_add_card_fiberFinset_le hφ hv
  have hi_good := isGoodSet_iff.mp (mem_goodColors_iff.mp hi)
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hrk' : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
  have hN_le : (#(H.neighborhood {v}) : ℝ) ≤
      ((k : ℝ) + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) := by
    have hsub : (Fintype.card V : ℝ) - (Fintype.card V : ℝ) / ((k : ℝ) + 2) =
        ((k : ℝ) + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) := by
      field_simp [hk2_pos.ne']; ring
    linarith
  have hcoef_eq : (((k - 1 : ℕ) : ℝ) - ((r - 1 : ℕ) : ℝ) + 1) / (((k - 1 : ℕ) : ℝ) + 2) =
      ((k : ℝ) - r + 1) / ((k : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; ring
  have hlink_ge : (H.minPosCodegree : ℝ) ≤ ((vertexLinkGraph H v).minPosCodegree : ℝ) := by
    exact_mod_cast minPosCodegree_le_vertexLinkGraph H v hr (hasNoIsolatedVertices_iff.mp hno v)
  have hmul_le := mul_le_mul_of_nonneg_left hN_le
    (div_nonneg (by linarith : 0 ≤ (k : ℝ) - r + 1) hk1_pos.le)
  have hcancel : ((k : ℝ) - r + 1) / ((k : ℝ) + 1) *
      (((k : ℝ) + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ)) =
      ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) := by
    field_simp [hk1_pos.ne', hk2_pos.ne']
  have hsmall_lt : (((k - 1 : ℕ) : ℝ) - ((r - 1 : ℕ) : ℝ) + 1) / (((k - 1 : ℕ) : ℝ) + 2) *
      (#(H.neighborhood {v}) : ℝ) < ((vertexLinkGraph H v).minPosCodegree : ℝ) := by
    rw [hcoef_eq]; linarith
  refine ⟨hsmall_lt, ?_⟩
  have h3k_le : 3 * k ≤ 4 * r - 3 := by
    have hlt : 3 * k + 2 < 4 * r := by exact_mod_cast (by linarith : 3 * (k : ℝ) + 2 < 4 * (r : ℝ))
    omega
  have hreg_L : ((k - 1 : ℕ) : ℝ) ≤ (4 * ((r - 1 : ℕ) : ℝ) - 2) / 3 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ r)]
    have : (3 * k : ℝ) ≤ 4 * (r : ℝ) - 3 := by
      have h1 : ((3 * k : ℕ) : ℝ) ≤ ((4 * r - 3 : ℕ) : ℝ) := by exact_mod_cast h3k_le
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ 4 * r), Nat.cast_mul] at h1
      push_cast at h1; exact h1
    linarith
  have hright_le_left :
      (3 * ((k - 1 : ℕ) : ℝ) - 3 * ((r - 1 : ℕ) : ℝ) + 1) / (3 * ((k - 1 : ℕ) : ℝ) - 2) ≤
        (((k - 1 : ℕ) : ℝ) - ((r - 1 : ℕ) : ℝ) + 1) / (((k - 1 : ℕ) : ℝ) + 2) := by
    rcases lt_or_eq_of_le hreg_L with hlt | hEq
    · exact ((right_lt_left_iff (k := k - 1) (r := r - 1) (by omega)).mpr hlt).le
    · have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
      have hden1 : (((k - 1 : ℕ) : ℝ) + 2) ≠ 0 := by positivity
      have hden2 : (3 * ((k - 1 : ℕ) : ℝ) - 2) ≠ 0 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; linarith
      rw [div_le_div_iff₀ (by rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; linarith)
        (by positivity)]
      nlinarith
  exact (mul_le_mul_of_nonneg_right hright_le_left (Nat.cast_nonneg _)).trans_lt hsmall_lt

private lemma k_small_bad_alg {N K R : ℝ} (hk1 : 1 ≤ K) (hn : 0 < N)
    (hreg : K < (4 * R - 2) / 3) :
    N / (3 * (K + 2)) <
      (K - R + 1) / (K + 2) * N - (K - R) * (3 * N / (3 * K - 2)) := by
  have hk2 : (0 : ℝ) < K + 2 := by linarith
  have hk3 : (0 : ℝ) < 3 * K - 2 := by linarith
  have h3k2 : (0 : ℝ) < 3 * (K + 2) := by positivity
  have hden : (0 : ℝ) < 3 * (K + 2) * (3 * K - 2) := mul_pos h3k2 hk3
  have hEq : (K - R + 1) / (K + 2) * N -
      (N / (3 * (K + 2)) + (K - R) * (3 * N / (3 * K - 2))) =
      ((24 * R - 18 * K - 4) * N) / (3 * (K + 2) * (3 * K - 2)) := by
    rw [div_mul_eq_mul_div, ← mul_div_assoc (K - R), div_add_div _ _ h3k2.ne' hk3.ne',
      div_sub_div _ _ hk2.ne' hden.ne', div_eq_div_iff (mul_ne_zero hk2.ne' hden.ne') hden.ne']
    ring
  linarith [div_pos (mul_pos (by linarith : 0 < 24 * R - 18 * K - 4) hn) hden]

private lemma k_small_bad_part_aux {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 3 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hregime : (k : ℝ) < (4 * (r : ℝ) - 2) / 3)
    (hno : HasNoIsolatedVertices H)
    (hdeg : ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ)
    (hclaim1 : ∀ j₀ ∈ goodColors k φ, ∀ u ∈ fiberFinset φ j₀, ∀ j ∈ univ.erase j₀,
      #((H.neighborhood {u} ∩ fiberFinset φ j).image ϑ) = 1)
    {i : Fin k} (hi : i ∉ goodColors k φ) : #((fiberFinset φ i).image ϑ) ≤ 2 := by
  have hdeg_main : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ) :=
    by rwa [mainCodegreeThresholdVal_eq_left (by omega) hregime]
  have hgood_ge := prelim_D_card_goodColors_ge (by omega) hrk hkV hno hdeg_main hφ
  obtain ⟨j₀, hj₀⟩ := card_pos.mp (by omega : 0 < #(goodColors k φ))
  have hj₀_ne : j₀ ≠ i := fun hEq ↦ hi (hEq ▸ hj₀)
  refine card_image_le_two_of_three_mul_inter_gt fun v hv ↦ ?_
  obtain ⟨e, he, hv_e, hj₀_img, _, hnot_large, _⟩ := prelim_B_pair_ordered (by omega) hrk hkV hno
    hdeg_main hφ hv (mem_erase.mpr ⟨hj₀_ne, mem_univ _⟩)
  obtain ⟨u, hu_e, hu_φ⟩ := mem_image.mp hj₀_img
  have huv : u ≠ v := fun hEq ↦ hj₀_ne (hu_φ.symm.trans (hEq ▸ mem_fiberFinset_iff.mp hv))
  have hcodeg_real : (H.minPosCodegree : ℝ) ≤ (#(colorClass ϑ v ∩ fiberFinset φ i) : ℝ) +
      ∑ j ∈ (e.image φ)ᶜ, (#(fiberFinset φ j) : ℝ) := by
    exact_mod_cast codegree_le_colorClass_inter_add_compl (ϑ := ϑ) (by omega) hφ he hv hv_e hu_e
      huv (hclaim1 j₀ hj₀ u (mem_fiberFinset_iff.mpr hu_φ) i
        (mem_erase.mpr ⟨hj₀_ne.symm, mem_univ _⟩))
  have hcompl_card : #((e.image φ)ᶜ) = k - r := by
    rw [card_compl, Fintype.card_fin, mem_edges_complete.mp (hφ.image_mem he)]
  have hcompl_le : ∑ j ∈ (e.image φ)ᶜ, (#(fiberFinset φ j) : ℝ) ≤
      ((k : ℝ) - r) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
    refine (sum_le_sum fun j hj ↦ ?_).trans_eq
      (by rw [sum_const, nsmul_eq_mul, hcompl_card, Nat.cast_sub hrk])
    exact (not_le.mp (isLargeSet_iff.not.mp (hnot_large j hj))).le
  have hi_bad : (#(fiberFinset φ i) : ℝ) < (Fintype.card V : ℝ) / ((k : ℝ) + 2) :=
    not_le.mp (isGoodSet_iff.not.mp (mem_goodColors_iff.not.mp hi))
  have halg := k_small_bad_alg (N := (Fintype.card V : ℝ)) (K := (k : ℝ)) (R := (r : ℝ))
    (by exact_mod_cast (by omega : 1 ≤ k)) (Nat.cast_pos.mpr (by omega)) hregime
  have h3div : (Fintype.card V : ℝ) / ((k : ℝ) + 2) =
      3 * ((Fintype.card V : ℝ) / (3 * ((k : ℝ) + 2))) := by
    have : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  exact_mod_cast (by linarith :
    (#(fiberFinset φ i) : ℝ) < 3 * (#(colorClass ϑ v ∩ fiberFinset φ i) : ℝ))

private lemma four_mul_sum_compl_le_sum_selected {k r : ℕ} (f : Fin k → ℕ)
    {E P₃ S : Finset (Fin k)} (hrk : r ≤ k) (hE_card : #E = r) (hP₃ : S ⊆ P₃ᶜ)
    (hS_card : #S = 4 * (k - r)) {i m : Fin k} (him_sub : ({i, m} : Finset (Fin k)) ⊆ P₃)
    (hord : ∀ ℓ₁ ∈ E \ {i, m}, ∀ ℓ₂ ∈ Eᶜ, f ℓ₂ ≤ f ℓ₁) :
    4 * ∑ c ∈ Eᶜ, f c ≤ ∑ s ∈ S, f s := by
  have hC_card : #(Eᶜ) = k - r := by rw [card_compl, Fintype.card_fin, hE_card]
  by_cases hkr : k = r
  · rw [card_eq_zero.mp (by omega : #(Eᶜ) = 0), card_eq_zero.mp (by omega : #S = 0)]; simp
  · obtain ⟨c₀, hc₀, hc₀_max⟩ :=
      exists_max_image Eᶜ f (card_pos.mp (by omega : 0 < #(Eᶜ)))
    let M : ℕ := f c₀
    let A : Finset (Fin k) := Eᶜ ∩ P₃ᶜ
    have hC_part : #(Eᶜ \ A) + #A = #(Eᶜ) := card_sdiff_add_card_eq_card inter_subset_left
    have hSA_eq : S \ (S ∩ A) = S \ A := by ext x; simp
    have hAS_eq : A \ (A ∩ S) = A \ S := by ext x; simp
    have hS_part : #(S \ A) + #(S ∩ A) = #S := by
      rw [← hSA_eq]; exact card_sdiff_add_card_eq_card inter_subset_left
    have hA_part : #(A \ S) + #(S ∩ A) = #A := by
      rw [inter_comm S A, ← hAS_eq]; exact card_sdiff_add_card_eq_card inter_subset_left
    have hSA_card : #(S \ A) = #(A \ S) + 3 * #A + 4 * #(Eᶜ \ A) := by omega
    have hsum_C : ∑ c ∈ Eᶜ, f c = ∑ c ∈ Eᶜ \ A, f c + ∑ a ∈ A, f a :=
      (sum_sdiff inter_subset_left).symm
    have hsum_A : ∑ a ∈ A, f a = ∑ a ∈ A \ S, f a + ∑ a ∈ S ∩ A, f a := by
      rw [inter_comm S A, ← hAS_eq]; exact (sum_sdiff inter_subset_left).symm
    have hsum_S : ∑ s ∈ S, f s = ∑ q ∈ S \ A, f q + ∑ a ∈ S ∩ A, f a := by
      rw [← hSA_eq]; exact (sum_sdiff inter_subset_left).symm
    have hle_CA : ∑ c ∈ Eᶜ \ A, f c ≤ #(Eᶜ \ A) * M := by
      simpa using sum_le_card_nsmul (Eᶜ \ A) f M fun c hc ↦ hc₀_max c (sdiff_subset hc)
    have hle_A : ∑ a ∈ A, f a ≤ #A * M := by
      simpa using sum_le_card_nsmul A f M fun a ha ↦ hc₀_max a (inter_subset_left ha)
    have hle_AS : ∑ a ∈ A \ S, f a ≤ #(A \ S) * M := by
      simpa using sum_le_card_nsmul (A \ S) f M fun a ha ↦
        hc₀_max a (inter_subset_left (sdiff_subset ha))
    have hge_SA : #(S \ A) * M ≤ ∑ q ∈ S \ A, f q := by
      simpa using card_nsmul_le_sum (S \ A) f M fun q hq ↦ by
        obtain ⟨hqS, hq_not_A⟩ := mem_sdiff.mp hq
        have hqK' : q ∈ P₃ᶜ := hP₃ hqS
        have hqE : q ∈ E := by
          by_contra hq_not_E; exact hq_not_A (mem_inter.mpr ⟨mem_compl.mpr hq_not_E, hqK'⟩)
        exact hord q (mem_sdiff.mpr ⟨hqE, fun hq_im ↦ (mem_compl.mp hqK') (him_sub hq_im)⟩) c₀ hc₀
    rw [hSA_card, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 3, Nat.mul_assoc 4] at hge_SA
    omega

private lemma k_small_good_part_aux {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 3 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hregime : (k : ℝ) < (4 * (r : ℝ) - 2) / 3)
    (hno : HasNoIsolatedVertices H)
    (hdeg : ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) {i : Fin k} (hi : i ∈ goodColors k φ)
    (h1 : ∀ v ∈ fiberFinset φ i, ∀ j ∈ univ.erase i,
      #((H.neighborhood {v} ∩ fiberFinset φ j).image ϑ) = 1)
    (h2 : ∀ v ∈ fiberFinset φ i, ∀ j ∈ univ.erase i,
      ϑ v ∉ (H.neighborhood {v} ∩ fiberFinset φ j).image ϑ)
    (h3_inj : ∀ v ∈ fiberFinset φ i, ∀ j₁ ∈ univ.erase i, ∀ j₂ ∈ univ.erase i, j₁ ≠ j₂ →
      (H.neighborhood {v} ∩ fiberFinset φ j₁).image ϑ ≠
        (H.neighborhood {v} ∩ fiberFinset φ j₂).image ϑ) :
    #((fiberFinset φ i).image ϑ) ≤ 2 := by
  by_contra hgt
  have hdeg_main : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ) :=
    by rwa [mainCodegreeThresholdVal_eq_left (by omega) hregime]
  have h3k_le : 3 * k ≤ 4 * r - 3 := by
    have hlt : 3 * k + 2 < 4 * r := by exact_mod_cast (by linarith : 3 * (k : ℝ) + 2 < 4 * (r : ℝ))
    omega
  obtain ⟨i_star, j_star, hi_ne, hj_ne, hij_ne, v_ell, hv_ell, m, hm_pair, h4min⟩ :=
    exists_min_neighborhood_pair_of_three_colors (H := H) (by omega) h1 h2 h3_inj
  have hm_ne_i : m ≠ i :=
    (mem_insert.mp hm_pair).elim (· ▸ hi_ne) (fun h ↦ mem_singleton.mp h ▸ hj_ne)
  obtain ⟨e, he, hv_e, hm_img, _, _, hord⟩ := prelim_B_pair_ordered (by omega) hrk hkV hno
    hdeg_main hφ hv_ell (mem_erase.mpr ⟨hm_ne_i, mem_univ _⟩)
  obtain ⟨u, hu_e, hu_φ⟩ := mem_image.mp hm_img
  have huv_ne : u ≠ v_ell :=
    fun hEq ↦ hm_ne_i (hu_φ.symm.trans (hEq ▸ mem_fiberFinset_iff.mp hv_ell))
  have hcodeg := (codegree_le_inter_neighborhood_add_compl (by omega) hφ he hv_e hu_e huv_ne hu_φ).2
  have h4codeg : 4 * H.minPosCodegree ≤
      #(fiberFinset φ i_star) + #(fiberFinset φ j_star) +
        4 * ∑ c ∈ (e.image φ)ᶜ, #(fiberFinset φ c) := by
    have := Nat.mul_le_mul_left 4 hcodeg; omega
  let P₃ : Finset (Fin k) := {i, i_star, j_star}; let K' : Finset (Fin k) := P₃ᶜ
  have hK'_card : #K' = k - 3 := by
    rw [card_compl, Fintype.card_fin, card_insert_of_notMem (by simp [hi_ne.symm, hj_ne.symm]),
      card_pair hij_ne]
  obtain ⟨S, hS_K', hS_card, hS_dom⟩ :=
    exists_subset_card_le_compl K' (fun j ↦ #(fiberFinset φ j)) (by omega : 4 * (k - r) ≤ #K')
  have h4C_le_S : 4 * ∑ c ∈ (e.image φ)ᶜ, #(fiberFinset φ c) ≤ ∑ s ∈ S, #(fiberFinset φ s) :=
    four_mul_sum_compl_le_sum_selected (fun j ↦ #(fiberFinset φ j)) hrk
      (mem_edges_complete.mp (hφ.image_mem he)) hS_K' hS_card
      (fun x hx ↦ (mem_insert.mp hx).elim (fun h ↦ h ▸ mem_insert_self i _)
        (fun h ↦ mem_singleton.mp h ▸ mem_insert_of_mem hm_pair)) hord
  let T : Finset (Fin k) := K' \ S
  have hgood_ge := prelim_D_card_goodColors_ge (by omega) hrk hkV hno hdeg_main hφ
  have hT_good : T ⊆ goodColors k φ := fun t ht ↦ by
    by_contra ht_bad
    have hins_sub : insert t S ⊆ (goodColors k φ)ᶜ := fun x hx ↦ mem_compl.mpr <| by
      rcases mem_insert.mp hx with rfl | hxS
      · exact ht_bad
      · exact fun hx_good ↦ ht_bad (mem_goodColors_iff_nat.mpr
          ((mem_goodColors_iff_nat.mp hx_good).trans
            (Nat.mul_le_mul_left (k + 2) (hS_dom x hxS t ht))))
    have hcard_ins : #(insert t S) = 4 * (k - r) + 1 := by
      rw [card_insert_of_notMem (mem_sdiff.mp ht).2, hS_card]
    have hcard_le := (card_le_card hins_sub).trans_eq (by rw [card_compl, Fintype.card_fin])
    omega
  have hT_card : #T = 4 * r - 3 * k - 3 := by
    dsimp [T]; rw [card_sdiff_of_subset hS_K', hK'_card, hS_card]; omega
  have hT_sum : (((4 * (r : ℝ) - 3 * (k : ℝ) - 3)) * ((Fintype.card V : ℝ) / ((k : ℝ) + 2))) ≤
      ∑ t ∈ T, (#(fiberFinset φ t) : ℝ) := by
    have hcast : ((4 * r - 3 * k - 3 : ℕ) : ℝ) = 4 * (r : ℝ) - 3 * (k : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ 4 * r - 3 * k), Nat.cast_sub (by omega : 3 * k ≤ 4 * r)]
      push_cast; rfl
    rw [← hcast]
    refine (by rw [sum_const, nsmul_eq_mul, hT_card] : _ = ∑ _t ∈ T, _).trans_le
      (sum_le_sum fun t ht ↦ isGoodSet_iff.mp (mem_goodColors_iff.mp (hT_good ht)))
  have h4codeg_S : (4 * (H.minPosCodegree : ℝ)) ≤
      (#(fiberFinset φ i_star) : ℝ) + (#(fiberFinset φ j_star) : ℝ) +
        ∑ s ∈ S, (#(fiberFinset φ s) : ℝ) := by
    exact_mod_cast h4codeg.trans (Nat.add_le_add_left h4C_le_S _)
  have htot_real : ((#(fiberFinset φ i) : ℝ) +
      ((#(fiberFinset φ i_star) : ℝ) + (#(fiberFinset φ j_star) : ℝ))) +
      (∑ s ∈ S, (#(fiberFinset φ s) : ℝ) + ∑ t ∈ T, (#(fiberFinset φ t) : ℝ)) =
      (Fintype.card V : ℝ) := by
    exact_mod_cast sum_three_add_sdiff_eq_card φ hi_ne hj_ne hij_ne hS_K'
  have hi_good := isGoodSet_iff.mp (mem_goodColors_iff.mp hi)
  have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
  have halg : (Fintype.card V : ℝ) / ((k : ℝ) + 2) +
      4 * (((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ)) +
      (4 * (r : ℝ) - 3 * (k : ℝ) - 3) * ((Fintype.card V : ℝ) / ((k : ℝ) + 2)) =
      (Fintype.card V : ℝ) := by field_simp [hk2_ne]; ring
  linarith

private lemma k_small_induction_aux {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 3 ≤ r) (hrk : r ≤ k)
    (hregime : (k : ℝ) < (4 * (r : ℝ) - 2) / 3) (hno : HasNoIsolatedVertices H)
    (hdeg : ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    {i : Fin k} (hi : i ∈ goodColors k φ) {v : V} (hv : v ∈ fiberFinset φ i)
    (ih : k - 1 ≤ Fintype.card (H.neighborhood {v}) →
      ((k - 1 : ℕ) : ℝ) < (4 * ((r - 1 : ℕ) : ℝ) - 2) / 3 →
      (vertexLinkGraph H v).IsKPartite (k - 1) → HasNoIsolatedVertices (vertexLinkGraph H v) →
      (((k - 1 : ℕ) : ℝ) - (r - 1 : ℕ) + 1) / (((k - 1 : ℕ) : ℝ) + 2) *
        (Fintype.card (H.neighborhood {v}) : ℝ) < ((vertexLinkGraph H v).minPosCodegree : ℝ) →
      IsUniquelyKColorable (k - 1) (vertexLinkGraph H v)) :
    (∀ j ∈ univ.erase i, #((H.neighborhood {v} ∩ fiberFinset φ j).image ϑ) = 1) ∧
      (∀ j ∈ univ.erase i, ϑ v ∉ (H.neighborhood {v} ∩ fiberFinset φ j).image ϑ) ∧
      (∀ j₁ ∈ univ.erase i, ∀ j₂ ∈ univ.erase i, j₁ ≠ j₂ →
        (H.neighborhood {v} ∩ fiberFinset φ j₁).image ϑ ≠
          (H.neighborhood {v} ∩ fiberFinset φ j₂).image ϑ) := by
  obtain ⟨hsmall_L, hlarge_L⟩ := k_small_link_codegree_gt hr hrk hregime hno hdeg hφ hi hv
  obtain ⟨hcol_L, hcard_L⟩ := vertexLinkGraph_isKPartite_and_card_ge hr hrk hφ
    (hasNoIsolatedVertices_iff.mp hno v) hlarge_L
  have hno_L := vertexLinkGraph_hasNoIsolatedVertices H v
  have huniq_L : IsUniquelyKColorable (k - 1) (vertexLinkGraph H v) := by
    by_cases hlt : ((k - 1 : ℕ) : ℝ) < (4 * ((r - 1 : ℕ) : ℝ) - 2) / 3
    · exact ih hcard_L hlt hcol_L hno_L (by rwa [Fintype.card_coe])
    · exact isUniquelyKColorable_of_k_large (by omega) (by omega) hcard_L (not_lt.mp hlt)
        hcol_L hno_L (by rwa [Fintype.card_coe])
  exact vertexLink_neighborhood_claims_of_unique hr hrk hφ hϑ hv
    (hasNoIsolatedVertices_iff.mp hno v) hlarge_L huniq_L

private lemma isUniquelyKColorable_of_k_small_aux.{u} :
    ∀ (r : ℕ) {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V] {H : UniformHypergraph r V},
      2 ≤ r → r ≤ k → k ≤ Fintype.card V → (k : ℝ) < (4 * (r : ℝ) - 2) / 3 → H.IsKPartite k →
      HasNoIsolatedVertices H →
      ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ) →
      IsUniquelyKColorable k H := by
  intro r; induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro k V _ _ H hr hrk hkV hregime hcol hno hdeg
    by_cases hr2 : r = 2
    · subst hr2; have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
      exfalso; norm_num at hregime; linarith
    · have hr3 : 3 ≤ r := by omega
      obtain ⟨φ, hφ⟩ := isKPartite_iff.mp hcol
      have hlink := fun ϑ (hϑ : H.IsHom (complete r (Fin k)) ϑ) i (hi : i ∈ goodColors k φ)
          v (hv : v ∈ fiberFinset φ i) ↦ k_small_induction_aux hr3 hrk hregime hno hdeg hφ hϑ
          hi hv (ih (r - 1) (by omega) (by omega) (by omega))
      have h_equiv_φ : ∀ ϑ : V → Fin k, H.IsHom (complete r (Fin k)) ϑ →
          HomEquiv H (complete r (Fin k)) ϑ φ := fun ϑ hϑ ↦
        homEquiv_of_card_image_fiber_le_two_of_k_small hr hrk hkV hregime hno hdeg hφ hϑ
          fun i ↦ if hi : i ∈ goodColors k φ then
            k_small_good_part_aux hr3 hrk hkV hregime hno hdeg hφ hi
              (fun v hv ↦ (hlink ϑ hϑ i hi v hv).1) (fun v hv ↦ (hlink ϑ hϑ i hi v hv).2.1)
              (fun v hv ↦ (hlink ϑ hϑ i hi v hv).2.2)
          else k_small_bad_part_aux hr3 hrk hkV hregime hno hdeg hφ
              (fun j₀ hj₀ u hu ↦ (hlink ϑ hϑ j₀ hj₀ u hu).1) hi
      exact isUniquelyKColorable_iff.mpr ⟨hcol, fun ψ₁ ψ₂ hψ₁ hψ₂ ↦
        (h_equiv_φ ψ₁ hψ₁).trans (h_equiv_φ ψ₂ hψ₂).symm⟩

/-- Unique $k$-colorability in the small-$k$ regime ($k < \frac{4r - 2}{3}$, $n \ge k \ge r \ge 2$)
above codegree $\frac{k - r + 1}{k + 2} n$. -/
theorem isUniquelyKColorable_of_k_small {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (hr : 2 ≤ r) (hrk : r ≤ k) (hkV : k ≤ Fintype.card V)
    (hregime : (k : ℝ) < (4 * (r : ℝ) - 2) / 3) (hcol : H.IsKPartite k)
    (hno : HasNoIsolatedVertices H)
    (hdeg : ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ)) :
    IsUniquelyKColorable k H :=
  isUniquelyKColorable_of_k_small_aux r hr hrk hkV hregime hcol hno hdeg

/-- Vertex-link neighborhood structure on good color classes ($i \in I_\varphi$) in the small-$k$
regime ($k < \frac{4r - 2}{3}$, $r \ge 3$). -/
theorem k_small_induction_claim {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 3 ≤ r) (hrk : r ≤ k)
    (hregime : (k : ℝ) < (4 * (r : ℝ) - 2) / 3) (hno : HasNoIsolatedVertices H)
    (hdeg : ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    {i : Fin k} (hi : i ∈ goodColors k φ) {v : V} (hv : v ∈ fiberFinset φ i) :
    (∀ j ∈ univ.erase i, #((H.neighborhood {v} ∩ fiberFinset φ j).image ϑ) = 1) ∧
      (∀ j ∈ univ.erase i, ϑ v ∉ (H.neighborhood {v} ∩ fiberFinset φ j).image ϑ) ∧
      (∀ j₁ ∈ univ.erase i, ∀ j₂ ∈ univ.erase i, j₁ ≠ j₂ →
        (H.neighborhood {v} ∩ fiberFinset φ j₁).image ϑ ≠
          (H.neighborhood {v} ∩ fiberFinset φ j₂).image ϑ) :=
  k_small_induction_aux hr hrk hregime hno hdeg hφ hϑ hi hv
    (isUniquelyKColorable_of_k_small (by omega) (by omega))

/-- Two-color bound $|\vartheta(\varphi^{-1}(i))| \le 2$ on non-good color fibers ($i \notin
I_\varphi$) in the small-$k$ regime ($k < \frac{4r - 2}{3}$, $r \ge 3$). -/
theorem k_small_bad_part_claim {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 3 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hregime : (k : ℝ) < (4 * (r : ℝ) - 2) / 3)
    (hno : HasNoIsolatedVertices H)
    (hdeg : ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    {i : Fin k} (hi : i ∉ goodColors k φ) : #((fiberFinset φ i).image ϑ) ≤ 2 :=
  k_small_bad_part_aux hr hrk hkV hregime hno hdeg hφ
    (fun _ hj₀ _ hu ↦ (k_small_induction_claim hr hrk hregime hno hdeg hφ hϑ hj₀ hu).1) hi

/-- Two-color bound $|\vartheta(\varphi^{-1}(i))| \le 2$ on good color fibers ($i \in I_\varphi$)
in the small-$k$ regime ($k < \frac{4r - 2}{3}$, $r \ge 3$). -/
theorem k_small_good_part_claim {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 3 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hregime : (k : ℝ) < (4 * (r : ℝ) - 2) / 3)
    (hno : HasNoIsolatedVertices H)
    (hdeg : ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    {i : Fin k} (hi : i ∈ goodColors k φ) : #((fiberFinset φ i).image ϑ) ≤ 2 :=
  k_small_good_part_aux hr hrk hkV hregime hno hdeg hφ hi
    (fun _ hv ↦ (k_small_induction_claim hr hrk hregime hno hdeg hφ hϑ hi hv).1)
    (fun _ hv ↦ (k_small_induction_claim hr hrk hregime hno hdeg hφ hϑ hi hv).2.1)
    (fun _ hv ↦ (k_small_induction_claim hr hrk hregime hno hdeg hφ hϑ hi hv).2.2)

end SmallKRegimeProof

/-! ### 2. Main positive-codegree unique $k$-colorability theorem and exact threshold $\Phi_{k,r}$
-/

section MainCodegreeTheorem

/-- Any isolated-vertex-free $k$-colorable $r$-uniform hypergraph on $n \ge k \ge r \ge 2$ vertices
satisfying $\delta_{r-1}^+(\mathcal{H}) > \text{`mainCodegreeThresholdVal`}\,k\,r \cdot n$ is
uniquely $k$-colorable. -/
theorem isUniquelyKColorable_of_mainCodegreeThresholdVal_lt {r k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph r V} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hcol : H.IsKPartite k) (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ)) :
    IsUniquelyKColorable k H := by
  by_cases hregime : (k : ℝ) < (4 * (r : ℝ) - 2) / 3
  · exact isUniquelyKColorable_of_k_small hr hrk hkV hregime hcol hno
      (left_mul_lt_of_mainCodegreeThresholdVal_mul_lt hdeg)
  · exact isUniquelyKColorable_of_k_large hr hrk hkV (not_lt.mp hregime) hcol hno
      (right_mul_lt_of_mainCodegreeThresholdVal_mul_lt hdeg)

/-- Piecewise positive-codegree unique $k$-colorability criterion: for integers $n \ge k \ge r \ge
2$, every isolated-vertex-free $k$-colorable $r$-graph $\mathcal{H}$ on $n$ vertices whose positive
minimum codegree strictly exceeds $\frac{k - r + 1}{k + 2} n$ (when $k < \frac{4r - 2}{3}$) or
$\frac{3k - 3r + 1}{3k - 2} n$ (when $k \ge \frac{4r - 2}{3}$) is uniquely $k$-colorable. -/
theorem isUniquelyKColorable_of_piecewise_codegree_gt {r k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph r V} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hcol : H.IsKPartite k) (hno : HasNoIsolatedVertices H)
    (hdeg : (if (k : ℝ) < (4 * (r : ℝ) - 2) / 3 then ((k : ℝ) - r + 1) / ((k : ℝ) + 2)
      else (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2)) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ)) :
    IsUniquelyKColorable k H := by
  rw [← mainCodegreeThresholdVal_eq_piecewise (by omega)] at hdeg
  exact isUniquelyKColorable_of_mainCodegreeThresholdVal_lt hr hrk hkV hcol hno hdeg

/-- Main positive-codegree unique $k$-colorability theorem ($2 \le r \le k$), packaging unique
$k$-colorability above the piecewise threshold together with optimality of both constants
$\frac{k - r + 1}{k + 2}$ and $\frac{3k - 3r + 1}{3k - 2}$. -/
theorem main_theorem {r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] {H : UniformHypergraph r V},
      k ≤ Fintype.card V → H.IsKPartite k → HasNoIsolatedVertices H →
        (if (k : ℝ) < (4 * (r : ℝ) - 2) / 3 then ((k : ℝ) - r + 1) / ((k : ℝ) + 2)
          else (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2)) * (Fintype.card V : ℝ) <
          (H.minPosCodegree : ℝ) → IsUniquelyKColorable k H) ∧
      (∀ {c : ℝ}, c < ((k : ℝ) - r + 1) / ((k : ℝ) + 2) → ∀ m : ℕ, 1 ≤ m →
        ∃ H : UniformHypergraph r (Fin ((k + 2) * m)),
          k ≤ (k + 2) * m ∧ H.IsKPartite k ∧ HasNoIsolatedVertices H ∧
          c * (((k + 2) * m : ℕ) : ℝ) < (H.minPosCodegree : ℝ) ∧ ¬ IsUniquelyKColorable k H) ∧
      (∀ {c : ℝ}, c < (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) → ∀ m : ℕ, 1 ≤ m →
        ∃ H : UniformHypergraph r (Fin ((3 * k - 2) * m)),
          k ≤ (3 * k - 2) * m ∧ H.IsKPartite k ∧ HasNoIsolatedVertices H ∧
          c * (((3 * k - 2) * m : ℕ) : ℝ) < (H.minPosCodegree : ℝ) ∧
          ¬ IsUniquelyKColorable k H) :=
  ⟨fun hkV hcol hno hdeg ↦ isUniquelyKColorable_of_piecewise_codegree_gt hr hrk hkV hcol hno hdeg,
    fun hc m hm ↦ main_threshold_optimal_one hr hrk hc m hm,
    fun hc m hm ↦ main_threshold_optimal_three hr hrk hc m hm⟩

/-- Exact evaluation $\Phi_{k,r} = \text{`mainCodegreeThresholdVal`}\,k\,r$ for all $2 \le r \le k$.
-/
theorem phiCodegree_eq_mainCodegreeThresholdVal {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) :
    phiCodegree k r = mainCodegreeThresholdVal k r := by
  refine le_antisymm ((isLeast_phiCodegree hr hrk).2 ?_)
    (by rw [mainCodegreeThresholdVal_def]; exact max_le_phiCodegree hr hrk)
  rw [mem_codegreeThresholdSet_iff]; intro n hkn H hcol hno hlt
  exact isUniquelyKColorable_of_mainCodegreeThresholdVal_lt hr hrk
    (by simpa using hkn) hcol hno (by simpa using hlt)

/-- Exact closed-form evaluation
$\Phi_{k,r} = \max\left\{\frac{k - r + 1}{k + 2},\ \frac{3k - 3r + 1}{3k - 2}\right\}$ for all
$2 \le r \le k$. -/
theorem phiCodegree_eq_max {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) :
    phiCodegree k r =
      max (((k : ℝ) - r + 1) / ((k : ℝ) + 2)) ((3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2)) :=
  (phiCodegree_eq_mainCodegreeThresholdVal hr hrk).trans (mainCodegreeThresholdVal_def k r)

private def isolatedPartiteColoring₀ {k m : ℕ} (hk : 2 ≤ k) : (Fin k × Fin m) ⊕ Unit → Fin k
  | Sum.inl p => p.1
  | Sum.inr () => ⟨0, by omega⟩

private def isolatedPartiteColoring₁ {k m : ℕ} (hk : 2 ≤ k) : (Fin k × Fin m) ⊕ Unit → Fin k
  | Sum.inl p => p.1
  | Sum.inr () => ⟨1, by omega⟩

private def isolatedPartiteHypergraph {k : ℕ} (hk : 2 ≤ k) (r m : ℕ) :
    UniformHypergraph r ((Fin k × Fin m) ⊕ Unit) where
  edges := (univ.powersetCard r).filter
    (fun e ↦ Sum.inr () ∉ e ∧ #(e.image (isolatedPartiteColoring₀ hk)) = r)
  edge_card _e he := (mem_powersetCard.mp (mem_filter.mp he).1).2

private lemma mem_isolatedPartiteHypergraph_edges_iff {k r m : ℕ} (hk : 2 ≤ k)
    {e : Finset ((Fin k × Fin m) ⊕ Unit)} :
    e ∈ (isolatedPartiteHypergraph hk r m).edges ↔
      #e = r ∧ Sum.inr () ∉ e ∧ #(e.image (isolatedPartiteColoring₀ hk)) = r := by
  simp only [isolatedPartiteHypergraph, mem_filter, mem_powersetCard, subset_univ, true_and]

private lemma isHom_isolatedPartiteColoring₀ {k r m : ℕ} (hk : 2 ≤ k) :
    (isolatedPartiteHypergraph hk r m).IsHom (complete r (Fin k)) (isolatedPartiteColoring₀ hk) :=
  isHom_iff.mpr fun _ he ↦ mem_edges_complete.mpr
    (mem_isolatedPartiteHypergraph_edges_iff hk |>.mp he).2.2

private lemma minPosCodegree_isolatedPartiteHypergraph_ge {k r m : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hm : 1 ≤ m) :
    (k - r + 1) * m ≤ (isolatedPartiteHypergraph (by omega : 2 ≤ k) r m).minPosCodegree := by
  have hk2 : 2 ≤ k := by omega
  let H₀ := isolatedPartiteHypergraph hk2 r m
  have hφ₀ := isHom_isolatedPartiteColoring₀ (r := r) (m := m) hk2
  let emb : Fin r ↪ (Fin k × Fin m) ⊕ Unit :=
    ⟨fun a ↦ Sum.inl (⟨a.1, by omega⟩, ⟨0, hm⟩), fun a b h ↦ by
      simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h; exact Fin.ext h.1⟩
  have he₀ : univ.map emb ∈ H₀.edges := by
    refine (mem_isolatedPartiteHypergraph_edges_iff hk2).mpr
      ⟨by rw [card_map, card_univ, Fintype.card_fin], by simp [emb], ?_⟩
    rw [card_image_of_injOn, card_map, card_univ, Fintype.card_fin]
    intro x hx y hy hEq
    obtain ⟨a, _, rfl⟩ := mem_map.mp (mem_coe.mp hx)
    obtain ⟨b, _, rfl⟩ := mem_map.mp (mem_coe.mp hy)
    have hab : (⟨a.1, by omega⟩ : Fin k) = ⟨b.1, by omega⟩ := hEq
    exact congrArg emb (Fin.ext (Fin.mk.inj_iff.mp hab))
  rw [le_minPosCodegree_iff_shadow (by omega) ⟨univ.map emb, he₀⟩]; intro S hS
  rw [← H₀.card_neighborhood_eq_codegree (by omega) (card_eq_of_mem_shadow hS)]
  obtain ⟨e, he, x, hx, rfl⟩ := mem_shadow_iff_exists_erase.mp hS
  obtain ⟨he_card, he_no_inr, _⟩ := (mem_isolatedPartiteHypergraph_edges_iff hk2).mp he
  have hS_card : #(e.erase x) = r - 1 := by rw [card_erase_of_mem hx, he_card]
  have hS_img_card : #((e.erase x).image (isolatedPartiteColoring₀ hk2)) = r - 1 := by
    rw [card_image_of_injOn ((hφ₀.injOn he).mono (erase_subset x e)), hS_card]
  let P : Finset (Fin k × Fin m) := ((e.erase x).image (isolatedPartiteColoring₀ hk2))ᶜ ×ˢ univ
  let inlEmb : Fin k × Fin m ↪ (Fin k × Fin m) ⊕ Unit := Function.Embedding.inl
  have hsub : P.map inlEmb ⊆ H₀.neighborhood (e.erase x) := by
    intro w hw; obtain ⟨⟨c, t⟩, hct, rfl⟩ := mem_map.mp hw
    change Sum.inl (c, t) ∈ H₀.neighborhood (e.erase x)
    have hc_not : c ∉ (e.erase x).image (isolatedPartiteColoring₀ hk2) :=
      mem_compl.mp (mem_product.mp hct).1
    have hw_not_S : Sum.inl (c, t) ∉ e.erase x :=
      fun hmem ↦ hc_not (mem_image.mpr ⟨Sum.inl (c, t), hmem, rfl⟩)
    refine (mem_neighborhood_iff_insert_edges (by omega) hS_card).mpr
      ((mem_isolatedPartiteHypergraph_edges_iff hk2).mpr
        ⟨(by rw [card_insert_of_notMem hw_not_S, hS_card]; omega), ?_, ?_⟩)
    · simp only [mem_insert, reduceCtorEq, false_or]; exact fun h ↦ he_no_inr (erase_subset x e h)
    · rw [image_insert]; change #(insert c ((e.erase x).image (isolatedPartiteColoring₀ hk2))) = r
      rw [card_insert_of_notMem hc_not, hS_img_card]; omega
  calc (k - r + 1) * m
      = #P := by
        rw [card_product, card_compl, Fintype.card_fin, hS_img_card, card_univ, Fintype.card_fin]
        congr 1; omega
    _ = #(P.map inlEmb) := (card_map _).symm
    _ ≤ #(H₀.neighborhood (e.erase x)) := card_le_card hsub

/-- Necessity of `HasNoIsolatedVertices`: for all integers $2 \le r \le k$, there exist $n \ge k$
and a $k$-colorable $r$-graph $\mathcal{H}$ on `Fin n` satisfying
$\delta_{r-1}^+(\mathcal{H}) > \text{`mainCodegreeThresholdVal`}\,k\,r \cdot n$ that has an isolated
vertex and is not uniquely $k$-colorable. -/
theorem isolated_vertex_counterexample {r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) :
    ∃ (n : ℕ) (H : UniformHypergraph r (Fin n)),
      k ≤ n ∧ H.IsKPartite k ∧ mainCodegreeThresholdVal k r * (n : ℝ) < (H.minPosCodegree : ℝ) ∧
      ¬ HasNoIsolatedVertices H ∧ ¬ IsUniquelyKColorable k H := by
  let m : ℕ := 2 * k; let n : ℕ := k * m + 1
  have hk2 : 2 ≤ k := by omega
  have hm1 : 1 ≤ m := by omega
  let W := (Fin k × Fin m) ⊕ Unit
  let eqv : W ≃ Fin n := (Fintype.equivFin W).trans
    (finCongr (by simp [W, n, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]))
  let H₀ := isolatedPartiteHypergraph hk2 r m
  have hφ₀ := isHom_isolatedPartiteColoring₀ (r := r) (m := m) hk2
  have hφ₁ : H₀.IsHom (complete r (Fin k)) (isolatedPartiteColoring₁ hk2) := by
    rw [isHom_iff]; intro e he; rw [mem_edges_complete]
    obtain ⟨_, hno_inr, himg⟩ := (mem_isolatedPartiteHypergraph_edges_iff hk2).mp he
    have heq_img :
        e.image (isolatedPartiteColoring₁ hk2) = e.image (isolatedPartiteColoring₀ hk2) :=
      image_congr fun x hx ↦ by rcases x with _ | ⟨⟩; exacts [rfl, absurd hx hno_inr]
    rwa [heq_img]
  have hnot_iso : ¬ HasNoIsolatedVertices H₀ := fun hno ↦ by
    obtain ⟨e, he, hmem⟩ := hasNoIsolatedVertices_iff_exists_mem_edges.mp hno (Sum.inr ())
    exact ((mem_isolatedPartiteHypergraph_edges_iff hk2).mp he).2.1 hmem
  have hnot_uniq : ¬ IsUniquelyKColorable k H₀ := fun huniq ↦ by
    obtain ⟨σ, hσ⟩ := homEquiv_complete_iff_exists_perm.mp
      ((isUniquelyKColorable_iff.mp huniq).2 _ _ hφ₀ hφ₁)
    have h0 := hσ (Sum.inl (⟨0, by omega⟩, ⟨0, hm1⟩)); have h1 := hσ (Sum.inr ())
    simp only [isolatedPartiteColoring₀, isolatedPartiteColoring₁] at h0 h1
    have h01 : (0 : ℕ) = 1 := Fin.mk.inj_iff.mp (h0.trans h1.symm); omega
  have hmin_ge : (((k - r + 1) * m : ℕ) : ℝ) ≤ ((H₀.mapEquiv eqv).minPosCodegree : ℝ) := by
    rw [minPosCodegree_mapEquiv]
    exact_mod_cast minPosCodegree_isolatedPartiteHypergraph_ge hr hrk hm1
  have hthresh_lt : mainCodegreeThresholdVal k r * (n : ℝ) < (((k - r + 1) * m : ℕ) : ℝ) := by
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hr_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hrk_r : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
    rw [mainCodegreeThresholdVal_def, max_mul_of_nonneg _ _ (Nat.cast_nonneg n), max_lt_iff,
      show (n : ℝ) = 2 * (k : ℝ) ^ 2 + 1 by dsimp [n, m]; push_cast; ring,
      show (((k - r + 1) * m : ℕ) : ℝ) = ((k : ℝ) - r + 1) * (2 * (k : ℝ)) by
        dsimp [m]; rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hrk]; push_cast; ring]
    exact ⟨by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith,
      by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith⟩
  exact ⟨n, H₀.mapEquiv eqv, by dsimp [n, m]; nlinarith,
    (isKPartite_mapEquiv_iff eqv H₀).mpr (isKPartite_iff.mpr ⟨_, hφ₀⟩),
    hthresh_lt.trans_le hmin_ge,
    (Iso.hasNoIsolatedVertices_iff (H₀.isoMapEquiv eqv)).not.mp hnot_iso,
    (isUniquelyKColorable_mapEquiv_iff eqv H₀).not.mpr hnot_uniq⟩

end MainCodegreeTheorem

/-! ### 3. Unconditional positive minimum $i$-degree upper bound and tight regime -/

section PositiveIDegreeCorollary

/-- Unconditional upper bound on $\Phi_{k,r,i}$ for all integers $1 \le i < r \le k$. -/
theorem phiIDegree_le_choose_mul_pow {k r i : ℕ} (hi : 1 ≤ i) (hir : i < r) (hrk : r ≤ k) :
    phiIDegree k r i ≤ ((k - i).choose (r - i) : ℝ) * (1 / ((k : ℝ) - (i : ℝ)) *
      max (((k : ℝ) - (i : ℝ)) / ((k : ℝ) + 2))
        ((3 * (k : ℝ) - 3 * (i : ℝ) - 2) / (3 * (k : ℝ) - 2))) ^ (r - i) := by
  have h := phiIDegree_le_of_phiCodegree_sub hi hir hrk
  rwa [phiCodegree_eq_mainCodegreeThresholdVal (by omega) (by omega),
    mainCodegreeThresholdVal_succ_eq_max] at h

/-- Exact positive minimum $i$-degree threshold $\Phi_{k,r,i} = \binom{k - i}{r - i} (k + 2)^{-(r -
i)}$ when $1 \le i < r \le k$ and $k \le \frac{4i + 2}{3}$. -/
theorem phiIDegree_eq_choose_mul_pow_of_le {k r i : ℕ} (hi : 1 ≤ i) (hir : i < r) (hrk : r ≤ k)
    (hki : (k : ℝ) ≤ (4 * (i : ℝ) + 2) / 3) :
    phiIDegree k r i = ((k - i).choose (r - i) : ℝ) * (1 / ((k : ℝ) + 2)) ^ (r - i) := by
  refine le_antisymm ?_ (choose_mul_pow_le_phiIDegree hi hir hrk)
  have h := phiIDegree_le_of_phiCodegree_sub hi hir hrk
  rwa [phiCodegree_eq_mainCodegreeThresholdVal (by omega) (by omega),
    one_div_sub_mul_mainCodegreeThresholdVal_succ_eq (by omega) hki] at h

end PositiveIDegreeCorollary

end Papers.arxiv_2409_01654
