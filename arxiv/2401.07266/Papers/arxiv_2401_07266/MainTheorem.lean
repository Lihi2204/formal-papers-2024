module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Dheer Noal Desai, Michael Tait,
   "A general theorem in spectral extremal graph theory", arXiv:2401.07266,
   https://arxiv.org/abs/2401.07266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07266.Theorem11Cases

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Theorem 1.1 (Case (f), Unified) and `k = 0` Sharpness

Section 2.4 (`\label{subsection proof}`, `main2.tex` lines 459–480) and Section 1.2
(`main2.tex` lines 110–125) of Byrne, Desai, and Tait, *A general theorem in spectral extremal
graph theory* (`arXiv:2401.07266`, `main2.tex`). Corollary 1.3 and applications appear in
`MainCorollary.lean`.

1. **Theorem 1.1 Case (f) (`spexFamily_case_f`)**: good/bad eigenweight estimates and bootstrap.
2. **Unified Theorem 1.1 (`thm_big_ex_spex`)**: all six branches (a)–(f) combined.
3. **`k = 0` sharpness (`not_spex_subset_ex_zero_join_p3`)**: failure at `k = 0` for `{P₃}`.

## Main declarations

- `Papers.«arxiv-2401.07266».spexFamily_case_f`, `Papers.«arxiv-2401.07266».thm_big_ex_spex`
- `Papers.«arxiv-2401.07266».not_spex_subset_ex_zero_join_p3`

## Source correspondence

Corresponds to `main2.tex`, Theorem 1.1 (`\label{Thm big ex spex}`,
lines 110–125 and 459–480).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph
open scoped Matrix

/-! ### 1. Theorem 1.1 Case (f): Second-Order Eigenweight Perturbation and Two-Step Bootstrap -/

private lemma sum_edgeFinset_sdiff_quad_ge {U : Type*} [Fintype U] (X : SimpleGraph U)
    [DecidableRel X.Adj] {y : U → ℝ} {S_bad : Finset U}
    [DecidablePred fun e : Sym2 U ↦ ∃ v ∈ S_bad, v ∈ e] {E_b : Finset (Sym2 U)}
    (h_sup : X.edgeFinset.filter (fun e ↦ ∃ v ∈ S_bad, v ∈ e) ⊆ E_b)
    (h_sub : E_b ⊆ X.edgeFinset) {N : ℕ} (h_card : E_b.card = N)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hya : ∀ u, a ≤ y u) (hyc : ∀ u ∉ S_bad, c ≤ y u) :
    ((X.edgeFinset.card : ℝ) - (N : ℝ)) * (2 * c ^ 2) + (N : ℝ) * (2 * a ^ 2) ≤
      y ⬝ᵥ (X.adjMatrix ℝ *ᵥ y) := by
  classical
  rw [X.dotProduct_adjMatrix_mulVec_eq_sum_edgeFinset, ← Finset.sum_sdiff h_sub]
  have hbd : ∀ (S : Finset (Sym2 U)) (b : ℝ), 0 ≤ b → (∀ e ∈ S, ∀ u ∈ e, b ≤ y u) →
      (S.card : ℝ) * (2 * b ^ 2) ≤ ∑ e ∈ S,
        Sym2.lift ⟨fun u v ↦ y u * y v + y v * y u, fun _ _ ↦ add_comm _ _⟩ e := by
    intro S b hb hS; rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e he ↦ ?_; induction e using Sym2.ind with | _ u v =>
    have hu := hS _ he u (Sym2.mem_mk_left u v); have hv := hS _ he v (Sym2.mem_mk_right u v)
    have := mul_le_mul hu hv hb (hb.trans hu); simp only [Sym2.lift_mk]; linarith
  have h1 := hbd (X.edgeFinset \ E_b) c hc fun e he v hv ↦ hyc v fun h ↦
    (Finset.mem_sdiff.mp he).2
      (h_sup (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1, v, h, hv⟩))
  have h2 := hbd E_b a ha fun _ _ v _ ↦ hya v
  have hcs : ((X.edgeFinset \ E_b).card : ℝ) + (N : ℝ) = (X.edgeFinset.card : ℝ) := by
    exact_mod_cast (h_card ▸ Finset.card_sdiff_add_card_eq_card h_sub)
  have hN : (E_b.card : ℝ) = (N : ℝ) := by exact_mod_cast h_card
  rw [show ((X.edgeFinset \ E_b).card : ℝ) = (X.edgeFinset.card : ℝ) - (N : ℝ) by linarith] at h1
  rw [hN] at h2; linarith

private lemma sum_edgeFinset_sdiff_quad_le {U : Type*} [Fintype U] (Y : SimpleGraph U)
    [DecidableRel Y.Adj] {y : U → ℝ} {S_bad : Finset U}
    [DecidablePred fun e : Sym2 U ↦ ∃ v ∈ S_bad, v ∈ e] {E_b : Finset (Sym2 U)}
    (h_sup : Y.edgeFinset.filter (fun e ↦ ∃ v ∈ S_bad, v ∈ e) ⊆ E_b)
    (h_sub : E_b ⊆ Y.edgeFinset) {N : ℕ} (h_card : E_b.card = N)
    {a_ub c_ub : ℝ} (hy_nn : ∀ u, 0 ≤ y u) (hya : ∀ u, y u ≤ a_ub)
    (hyc : ∀ u ∉ S_bad, y u ≤ c_ub) :
    y ⬝ᵥ (Y.adjMatrix ℝ *ᵥ y) ≤
      ((Y.edgeFinset.card : ℝ) - (N : ℝ)) * (2 * c_ub ^ 2) + (N : ℝ) * (2 * a_ub ^ 2) := by
  classical
  rw [Y.dotProduct_adjMatrix_mulVec_eq_sum_edgeFinset, ← Finset.sum_sdiff h_sub]
  have hbd : ∀ (S : Finset (Sym2 U)) (b : ℝ), (∀ e ∈ S, ∀ u ∈ e, y u ≤ b) →
      ∑ e ∈ S, Sym2.lift ⟨fun u v ↦ y u * y v + y v * y u, fun _ _ ↦ add_comm _ _⟩ e ≤
        (S.card : ℝ) * (2 * b ^ 2) := by
    intro S b hS; rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e he ↦ ?_; induction e using Sym2.ind with | _ u v =>
    have hu := hS _ he u (Sym2.mem_mk_left u v); have hv := hS _ he v (Sym2.mem_mk_right u v)
    have := mul_le_mul hu hv (hy_nn v) ((hy_nn u).trans hu); simp only [Sym2.lift_mk]; linarith
  have h1 := hbd (Y.edgeFinset \ E_b) c_ub fun e he v hv ↦ hyc v fun h ↦
    (Finset.mem_sdiff.mp he).2
      (h_sup (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp he).1, v, h, hv⟩))
  have h2 := hbd E_b a_ub fun _ _ v _ ↦ hya v
  have hcs : ((Y.edgeFinset \ E_b).card : ℝ) + (N : ℝ) = (Y.edgeFinset.card : ℝ) := by
    exact_mod_cast (h_card ▸ Finset.card_sdiff_add_card_eq_card h_sub)
  have hN : (E_b.card : ℝ) = (N : ℝ) := by exact_mod_cast h_card
  rw [show ((Y.edgeFinset \ E_b).card : ℝ) = (Y.edgeFinset.card : ℝ) - (N : ℝ) by linarith] at h1
  rw [hN] at h2; linarith

private lemma join_bad_quad_diff_le {k m : ℕ} {r : ℝ}
    (hk : 1 ≤ k) (hr_pos : 0 < r) (hr_gt : (k : ℝ) + 2 * (m : ℝ) < r) :
    2 * (((k : ℝ) / r + 2 * (k : ℝ) * (m : ℝ) / r ^ 2) ^ 2 - ((k : ℝ) / r) ^ 2) ≤
      2 * ((k : ℝ) / r) ^ 2 * (6 * (m : ℝ) / r) := by
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hmr_nn : 0 ≤ (m : ℝ) / r := by positivity
  have hmr_le : (m : ℝ) / r ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hr_pos zero_lt_two]; linarith only [hr_gt, hk_r]
  have hmr_sq : ((m : ℝ) / r) ^ 2 ≤ (1 / 2) * ((m : ℝ) / r) := by nlinarith
  have hid :
      2 * (((k : ℝ) / r + 2 * (k : ℝ) * (m : ℝ) / r ^ 2) ^ 2 - ((k : ℝ) / r) ^ 2) =
        2 * ((k : ℝ) / r) ^ 2 * (4 * ((m : ℝ) / r) + 4 * ((m : ℝ) / r) ^ 2) := by
    field_simp [hr_pos.ne']; ring
  rw [hid]
  have hlin : 4 * ((m : ℝ) / r) + 4 * ((m : ℝ) / r) ^ 2 ≤ 6 * ((m : ℝ) / r) := by linarith
  exact (mul_le_mul_of_nonneg_left hlin (by positivity)).trans_eq (by ring)

private lemma join_good_quad_diff_le {k d m : ℕ} {r : ℝ}
    (hk : 1 ≤ k) (hr_pos : 0 < r) (hr_gt : (k : ℝ) + 2 * (m : ℝ) < r) (hdm : d ≤ m) :
    2 * (((k : ℝ) / r + (k : ℝ) * (d : ℝ) / r ^ 2 +
          (k : ℝ) * (d : ℝ) ^ 2 / (r ^ 2 * (r - (m : ℝ)))) ^ 2 -
        ((k : ℝ) / r + (k : ℝ) * (d : ℝ) / r ^ 2 + (k : ℝ) * (d : ℝ) ^ 2 / r ^ 3) ^ 2) ≤
      2 * ((k : ℝ) / r) ^ 2 * (8 * (d : ℝ) ^ 2 * (m : ℝ) / r ^ 3) := by
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hd_le_m : (d : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hdm
  have hrm_ge : r / 2 ≤ r - (m : ℝ) := by linarith
  have hrm_pos : 0 < r - (m : ℝ) := by linarith
  set a : ℝ := (k : ℝ) / r
  set c_good : ℝ := (k : ℝ) / r + (k : ℝ) * (d : ℝ) / r ^ 2 + (k : ℝ) * (d : ℝ) ^ 2 / r ^ 3
  set δ_good : ℝ :=
    (k : ℝ) * (d : ℝ) ^ 2 / (r ^ 2 * (r - (m : ℝ))) - (k : ℝ) * (d : ℝ) ^ 2 / r ^ 3
  have ha_pos : 0 < a := by positivity
  have hδg_nn : 0 ≤ δ_good := sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (by rw [show r ^ 3 = r ^ 2 * r by ring]; gcongr; linarith only [hm_nn]))
  have hδg_ub : δ_good ≤ 2 * (k : ℝ) * (d : ℝ) ^ 2 * (m : ℝ) / r ^ 4 := by
    have hid : δ_good = (k : ℝ) * (d : ℝ) ^ 2 * (m : ℝ) / (r ^ 3 * (r - (m : ℝ))) := by
      dsimp only [δ_good]; field_simp [hr_pos.ne', hrm_pos.ne']; ring
    rw [hid]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hrm_ge (by positivity))).trans_eq (by field_simp [hr_pos.ne'])
  have hdr_le : (d : ℝ) / r ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hr_pos zero_lt_two]; linarith only [hr_gt, hk_r, hd_le_m]
  have hd_sq : (d : ℝ) ^ 2 / r ^ 2 ≤ 1 / 4 := by
    rw [show (d : ℝ) ^ 2 / r ^ 2 = ((d : ℝ) / r) ^ 2 by ring]
    exact (pow_le_pow_left₀ (by positivity) hdr_le 2).trans_eq (by norm_num)
  have h12 : 1 + (d : ℝ) / r + 2 * ((d : ℝ) ^ 2 / r ^ 2) ≤ 2 := by linarith only [hdr_le, hd_sq]
  have hcg1 : c_good ≤ 2 * a := by
    have h11 : 1 + (d : ℝ) / r + (d : ℝ) ^ 2 / r ^ 2 ≤ 2 := by
      linarith only [h12, show (0 : ℝ) ≤ (d : ℝ) ^ 2 / r ^ 2 by positivity]
    rw [show c_good = a * (1 + (d : ℝ) / r + (d : ℝ) ^ 2 / r ^ 2) by
      dsimp only [a, c_good]; ring]
    exact (mul_le_mul_of_nonneg_left h11 ha_pos.le).trans_eq (by ring)
  have hcg2 : c_good + δ_good ≤ 2 * a := by
    have hdm_div : (d : ℝ) ^ 2 / (r * (r - (m : ℝ))) ≤ 2 * ((d : ℝ) ^ 2 / r ^ 2) :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hrm_ge hr_pos.le)).trans_eq (by field_simp [hr_pos.ne'])
    have h13 : 1 + (d : ℝ) / r + (d : ℝ) ^ 2 / (r * (r - (m : ℝ))) ≤ 2 := by
      linarith only [h12, hdm_div]
    rw [show c_good + δ_good = a * (1 + (d : ℝ) / r + (d : ℝ) ^ 2 / (r * (r - (m : ℝ)))) by
      dsimp only [a, c_good, δ_good]; field_simp [hr_pos.ne', hrm_pos.ne']; ring]
    exact (mul_le_mul_of_nonneg_left h13 ha_pos.le).trans_eq (by ring)
  have hcg_nn : 0 ≤ c_good := by dsimp only [c_good]; positivity
  have hcg2' : a + (k : ℝ) * (d : ℝ) / r ^ 2 +
      (k : ℝ) * (d : ℝ) ^ 2 / (r ^ 2 * (r - (m : ℝ))) = c_good + δ_good := by
    dsimp only [a, c_good, δ_good]; ring
  rw [hcg2']
  rw [show 2 * ((c_good + δ_good) ^ 2 - c_good ^ 2) = 2 * δ_good * (2 * c_good + δ_good) by ring]
  have hc2 : 2 * c_good + δ_good ≤ 4 * a := by linarith only [hcg1, hcg2]
  have h1 : 2 * δ_good * (2 * c_good + δ_good) ≤
      2 * (2 * (k : ℝ) * (d : ℝ) ^ 2 * (m : ℝ) / r ^ 4) * (4 * a) := by gcongr
  have heq : 2 * (2 * (k : ℝ) * (d : ℝ) ^ 2 * (m : ℝ) / r ^ 4) * (4 * a) =
      2 * a ^ 2 * (8 * (d : ℝ) ^ 2 * (m : ℝ) / r ^ 3) := by
    dsimp only [a]; field_simp [hr_pos.ne']; ring
  linarith only [h1, heq]

private lemma card_edgeFinset_sub_le_of_good_bad_join {U : Type*} [Fintype U]
    {k d m : ℕ} (hk : 1 ≤ k) (Y X : SimpleGraph U) [DecidableRel Y.Adj] [DecidableRel X.Adj]
    (hY_deg : ∀ u : U, Y.degree u ≤ m)
    {r : ℝ} (hr_gt : (k : ℝ) + 2 * (m : ℝ) < r)
    (hr_eq : r = ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius)
    (hspec : ((⊤ : SimpleGraph (Fin k)).join X).adjSpectralRadius ≤
      ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius)
    (S_bad : Finset U) [DecidablePred fun e : Sym2 U ↦ ∃ v ∈ S_bad, v ∈ e]
    (hgood : ∀ v ∉ S_bad, Y.degree v = d ∧ ∀ w ∈ Y.neighborFinset v, Y.degree w = d)
    {N : ℕ} (hN_Y : (Y.edgeFinset.filter fun e ↦ ∃ v ∈ S_bad, v ∈ e).card ≤ N)
    (hN_X : (X.edgeFinset.filter fun e ↦ ∃ v ∈ S_bad, v ∈ e).card ≤ N)
    (hN_le_X : N ≤ X.edgeFinset.card) (hN_le_Y : N ≤ Y.edgeFinset.card) :
    ((X.edgeFinset.card : ℝ) - (Y.edgeFinset.card : ℝ)) ≤
      8 * (Y.edgeFinset.card : ℝ) * (d : ℝ) ^ 2 * (m : ℝ) / r ^ 3 +
        6 * (m : ℝ) * (N : ℝ) / r := by
  classical
  set H_Y := (⊤ : SimpleGraph (Fin k)).join Y; set H_X := (⊤ : SimpleGraph (Fin k)).join X
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hr_pos : 0 < r := by linarith
  have : Nonempty (Fin k ⊕ U) := ⟨.inl ⟨0, hk⟩⟩
  obtain ⟨x, z, hx_nn, hx_le, hxz, heig⟩ := exists_maxNorm_eigenvector_adjSpectralRadius H_Y
  rw [← hr_eq] at heig
  obtain ⟨hinl, hinr_lb, _, hinr_ub⟩ := perron_bounds_of_join_top hk Y hY_deg
    (by linarith) hx_nn hx_le hxz (by simpa [H_Y, hr_eq] using heig)
  have hx_ne : x ≠ 0 := fun h0 ↦ by have := congrFun h0 z; simp [hxz] at this
  have hquad_le : x ⬝ᵥ ((H_X.adjMatrix ℝ - H_Y.adjMatrix ℝ) *ᵥ x) ≤ 0 := by
    by_contra! hpos
    exact (adjSpectralRadius_lt_of_quad_sub_pos hx_ne (by rwa [← hr_eq]) hpos).not_ge hspec
  rw [dotProduct_join_sub_join_mulVec', sub_self, Matrix.zero_mulVec, dotProduct_zero, zero_add,
    Matrix.sub_mulVec, dotProduct_sub] at hquad_le
  set a : ℝ := (k : ℝ) / r; set δ_bad : ℝ := 2 * (k : ℝ) * (m : ℝ) / r ^ 2
  set c_good : ℝ := (k : ℝ) / r + (k : ℝ) * (d : ℝ) / r ^ 2 + (k : ℝ) * (d : ℝ) ^ 2 / r ^ 3
  set δ_good : ℝ :=
    (k : ℝ) * (d : ℝ) ^ 2 / (r ^ 2 * (r - (m : ℝ))) - (k : ℝ) * (d : ℝ) ^ 2 / r ^ 3
  have ha_pos : 0 < a := by positivity
  have hc_ge_a : a ≤ c_good := by
    dsimp only [a, c_good]
    linarith [show 0 ≤ (k : ℝ) * (d : ℝ) / r ^ 2 + (k : ℝ) * (d : ℝ) ^ 2 / r ^ 3 by positivity]
  have hbad_ub : ∀ u : U, x (.inr u) ≤ a + δ_bad :=
    join_inr_le_add_two_mul' hr_pos (by linarith only [hr_gt, hk_r]) hY_deg
      (by rwa [← hr_eq] at hinr_ub)
  have hgood_bds : ∀ u ∉ S_bad, c_good ≤ x (.inr u) ∧ x (.inr u) ≤ c_good + δ_good :=
    fun u hu ↦ by
      obtain ⟨hd1, hd2⟩ := hgood u hu
      have hb := good_vertex_eigenweight_bounds hk Y hY_deg (by linarith only [hr_gt, hm_nn])
        hx_nn hx_le hxz (by simpa [H_Y] using heig) hr_eq hd1 hd2
      exact ⟨hb.1, hb.2.trans_eq (by dsimp only [c_good, δ_good]; ring)⟩
  obtain ⟨E_X_b, hEX_b_sup, hEX_b_sub, hEX_b_card⟩ :=
    exists_between_card_eq (Finset.filter_subset _ X.edgeFinset) hN_X hN_le_X
  obtain ⟨E_Y_b, hEY_b_sup, hEY_b_sub, hEY_b_card⟩ :=
    exists_between_card_eq (Finset.filter_subset _ Y.edgeFinset) hN_Y hN_le_Y
  have hX_split := sum_edgeFinset_sdiff_quad_ge X hEX_b_sup hEX_b_sub hEX_b_card ha_pos.le
    (ha_pos.le.trans hc_ge_a) (fun u ↦ by simpa [a, hr_eq] using hinr_lb u)
    fun u hu ↦ (hgood_bds u hu).1
  have hY_split := sum_edgeFinset_sdiff_quad_le Y hEY_b_sup hEY_b_sub hEY_b_card
    (fun u ↦ hx_nn (.inr u)) hbad_ub fun u hu ↦ (hgood_bds u hu).2
  have hdiff_nonpos : ((X.edgeFinset.card : ℝ) - (Y.edgeFinset.card : ℝ)) * (2 * a ^ 2) ≤
      ((Y.edgeFinset.card : ℝ) - (N : ℝ)) * (2 * ((c_good + δ_good) ^ 2 - c_good ^ 2)) +
        (N : ℝ) * (2 * ((a + δ_bad) ^ 2 - a ^ 2)) := by
    have hXY_dot : (fun u ↦ x (.inr u)) ⬝ᵥ (X.adjMatrix ℝ *ᵥ fun u ↦ x (.inr u)) ≤
        (fun u ↦ x (.inr u)) ⬝ᵥ (Y.adjMatrix ℝ *ᵥ fun u ↦ x (.inr u)) := by
      simpa [Function.comp_def] using sub_nonpos.mp hquad_le
    have h2 : ((X.edgeFinset.card : ℝ) - (Y.edgeFinset.card : ℝ)) * (2 * c_good ^ 2) ≤
        ((Y.edgeFinset.card : ℝ) - (N : ℝ)) * (2 * ((c_good + δ_good) ^ 2 - c_good ^ 2)) +
          (N : ℝ) * (2 * ((a + δ_bad) ^ 2 - a ^ 2)) := by
      linarith only [hXY_dot, hX_split, hY_split]
    have hc2_ge_a2 : 2 * a ^ 2 ≤ 2 * c_good ^ 2 := by
      have := pow_le_pow_left₀ ha_pos.le hc_ge_a 2; linarith only [this]
    by_cases hXY : (Y.edgeFinset.card : ℝ) ≤ (X.edgeFinset.card : ℝ)
    · linarith only [h2, mul_le_mul_of_nonneg_left hc2_ge_a2 (sub_nonneg.mpr hXY)]
    · have hneg : ((X.edgeFinset.card : ℝ) - (Y.edgeFinset.card : ℝ)) * (2 * a ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hXY)) (by positivity)
      have hc_nn : 0 ≤ c_good := ha_pos.le.trans hc_ge_a
      have hδb_nn : 0 ≤ δ_bad := by dsimp only [δ_bad]; positivity
      have hrm_pos : 0 < r - (m : ℝ) := by linarith
      have hδg_nn : 0 ≤ δ_good := sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (by rw [show r ^ 3 = r ^ 2 * r by ring]; gcongr; linarith only [hm_nn]))
      have hcg_d : 0 ≤ 2 * ((c_good + δ_good) ^ 2 - c_good ^ 2) := by
        rw [show 2 * ((c_good + δ_good) ^ 2 - c_good ^ 2) = 2 * δ_good * (2 * c_good + δ_good) by
          ring]; positivity
      have hbd_d : 0 ≤ 2 * ((a + δ_bad) ^ 2 - a ^ 2) := by
        rw [show 2 * ((a + δ_bad) ^ 2 - a ^ 2) = 2 * δ_bad * (2 * a + δ_bad) by ring]; positivity
      have hY_nn : 0 ≤ (Y.edgeFinset.card : ℝ) - (N : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hN_le_Y)
      linarith only [hneg, mul_nonneg hY_nn hcg_d, mul_nonneg (Nat.cast_nonneg N) hbd_d]
  have hbad_term : 2 * ((a + δ_bad) ^ 2 - a ^ 2) ≤ 2 * a ^ 2 * (6 * (m : ℝ) / r) :=
    join_bad_quad_diff_le hk hr_pos hr_gt
  have hgood_term :
      ((Y.edgeFinset.card : ℝ) - (N : ℝ)) * (2 * ((c_good + δ_good) ^ 2 - c_good ^ 2)) ≤
        (Y.edgeFinset.card : ℝ) * (2 * a ^ 2 * (8 * (d : ℝ) ^ 2 * (m : ℝ) / r ^ 3)) := by
    by_cases hYN : (Y.edgeFinset.card : ℝ) = (N : ℝ)
    · rw [hYN, sub_self, zero_mul]; positivity
    · have hYN_lt : N < Y.edgeFinset.card :=
        lt_of_le_of_ne hN_le_Y fun heq ↦ hYN (by exact_mod_cast heq.symm)
      obtain ⟨v₀, hv₀⟩ : (Finset.univ \ S_bad).Nonempty := by
        by_contra h_emp; rw [Finset.not_nonempty_iff_eq_empty] at h_emp
        have hY_all : Y.edgeFinset ⊆ Y.edgeFinset.filter fun e ↦ ∃ v ∈ S_bad, v ∈ e :=
          fun e he ↦ by
            induction e using Sym2.ind with | _ u v =>
            refine Finset.mem_filter.mpr ⟨he, u, ?_, Sym2.mem_mk_left u v⟩
            by_contra hu
            exact Finset.notMem_empty u (h_emp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)
        have := (Finset.card_le_card hY_all).trans hN_Y; omega
      have hdm : d ≤ m := (hgood v₀ (Finset.mem_sdiff.mp hv₀).2).1 ▸ hY_deg v₀
      have hdiff_c : 2 * ((c_good + δ_good) ^ 2 - c_good ^ 2) ≤
          2 * a ^ 2 * (8 * (d : ℝ) ^ 2 * (m : ℝ) / r ^ 3) := by
        have h1 := join_good_quad_diff_le (k := k) hk hr_pos hr_gt hdm
        dsimp only [a, c_good, δ_good] at h1 ⊢
        convert h1 using 3; ring
      have hYN_le : (Y.edgeFinset.card : ℝ) - (N : ℝ) ≤ (Y.edgeFinset.card : ℝ) := by
        linarith only [Nat.cast_nonneg (α := ℝ) N]
      exact (mul_le_mul_of_nonneg_left hdiff_c (sub_nonneg.mpr (Nat.cast_le.mpr hN_le_Y))).trans
        (mul_le_mul_of_nonneg_right hYN_le (by positivity))
  have hrhs_eq :
      (Y.edgeFinset.card : ℝ) * (2 * a ^ 2 * (8 * (d : ℝ) ^ 2 * (m : ℝ) / r ^ 3)) +
        (N : ℝ) * (2 * a ^ 2 * (6 * (m : ℝ) / r)) =
      (8 * (Y.edgeFinset.card : ℝ) * (d : ℝ) ^ 2 * (m : ℝ) / r ^ 3 +
        6 * (m : ℝ) * (N : ℝ) / r) * (2 * a ^ 2) := by ring
  have hmul_N :
      (N : ℝ) * (2 * ((a + δ_bad) ^ 2 - a ^ 2)) ≤ (N : ℝ) * (2 * a ^ 2 * (6 * (m : ℝ) / r)) :=
    mul_le_mul_of_nonneg_left hbad_term (Nat.cast_nonneg (α := ℝ) N)
  have hfinal :
      ((X.edgeFinset.card : ℝ) - (Y.edgeFinset.card : ℝ)) * (2 * a ^ 2) ≤
        (8 * (Y.edgeFinset.card : ℝ) * (d : ℝ) ^ 2 * (m : ℝ) / r ^ 3 +
          6 * (m : ℝ) * (N : ℝ) / r) * (2 * a ^ 2) := by
    linarith only [hdiff_nonpos, hgood_term, hmul_N, hrhs_eq]
  exact le_of_mul_le_mul_right hfinal (by positivity)

private lemma case_f_pert_bound {U : Type*} [Fintype U] {n k d M_all : ℕ} {C_lin A_f : ℝ}
    (hk : 1 ≤ k) (hn_pos : 0 < (n : ℝ)) (hC_lin : 0 ≤ C_lin)
    (Y X : SimpleGraph U) [DecidableRel Y.Adj] [DecidableRel X.Adj]
    (hY_deg_u : ∀ u : U, Y.degree u ≤ M_all) (hY_le_X : Y.edgeFinset.card ≤ X.edgeFinset.card)
    (hY_ub : (Y.edgeFinset.card : ℝ) ≤ C_lin * (n : ℝ))
    (hsqrt_le_r :
      Real.sqrt ((n : ℝ) / 2) ≤ ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius)
    (hr_gt : (k : ℝ) + 2 * (M_all : ℝ) < ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius)
    (hspec : ((⊤ : SimpleGraph (Fin k)).join X).adjSpectralRadius ≤
      ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius)
    (hAf_eq : A_f = 16 * Real.sqrt 2 * C_lin * (d : ℝ) ^ 2 * (M_all : ℝ))
    (S_bad : Finset U) [DecidablePred fun e : Sym2 U ↦ ∃ v ∈ S_bad, v ∈ e]
    (hgood : ∀ v ∉ S_bad, Y.degree v = d ∧ ∀ w ∈ Y.neighborFinset v, Y.degree w = d)
    {N : ℕ} (hNY : (Y.edgeFinset.filter fun e ↦ ∃ v ∈ S_bad, v ∈ e).card ≤ N)
    (hNX : (X.edgeFinset.filter fun e ↦ ∃ v ∈ S_bad, v ∈ e).card ≤ N) :
    ((X.edgeFinset.card : ℝ) - (Y.edgeFinset.card : ℝ)) ≤
      (A_f + 6 * Real.sqrt 2 * (M_all : ℝ) * (N : ℝ)) / Real.sqrt (n : ℝ) := by
  obtain ⟨r, hr_eq⟩ : ∃ r : ℝ, r = ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius := ⟨_, rfl⟩
  have hr_pos_sqrt : 0 < Real.sqrt ((n : ℝ) / 2) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_le_r' : Real.sqrt ((n : ℝ) / 2) ≤ r := hr_eq ▸ hsqrt_le_r
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hdiv_N : ∀ m₀ : ℝ, m₀ ≤ (N : ℝ) → 6 * (M_all : ℝ) * m₀ / r ≤
      6 * Real.sqrt 2 * (M_all : ℝ) * (N : ℝ) / Real.sqrt (n : ℝ) := fun m₀ hm₀ ↦
    (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hm₀ (by positivity))
      hr_pos_sqrt hsqrt_le_r').trans_eq
      (by rw [Real.sqrt_div hn_pos.le 2]; field_simp [hsqrt_n_pos.ne', hsqrt2_pos.ne'])
  by_cases hN_le : N ≤ Y.edgeFinset.card
  · have hp := card_edgeFinset_sub_le_of_good_bad_join hk Y X hY_deg_u (hr_eq ▸ hr_gt) hr_eq
      hspec S_bad hgood hNY hNX (hN_le.trans hY_le_X) hN_le
    have hsqrt_cube : ((n : ℝ) / 2) * Real.sqrt ((n : ℝ) / 2) ≤ r ^ 3 := by
      have h1 : Real.sqrt ((n : ℝ) / 2) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hr_pos_sqrt.le hsqrt_le_r' 3
      have hsq : Real.sqrt ((n : ℝ) / 2) ^ 2 = (n : ℝ) / 2 := Real.sq_sqrt (by linarith); nlinarith
    have hterm1 : 8 * (Y.edgeFinset.card : ℝ) * (d : ℝ) ^ 2 * (M_all : ℝ) / r ^ 3 ≤
        A_f / Real.sqrt (n : ℝ) := by
      have hnum : 8 * (Y.edgeFinset.card : ℝ) * (d : ℝ) ^ 2 * (M_all : ℝ) ≤
          8 * (C_lin * (n : ℝ)) * (d : ℝ) ^ 2 * (M_all : ℝ) := by
        have : 0 ≤ 8 * (d : ℝ) ^ 2 * (M_all : ℝ) := by positivity
        nlinarith [hY_ub]
      refine (div_le_div₀ (by positivity) hnum (by positivity) hsqrt_cube).trans_eq ?_
      rw [hAf_eq, Real.sqrt_div hn_pos.le 2]
      field_simp [hn_pos.ne', hsqrt_n_pos.ne', hsqrt2_pos.ne']; ring
    rw [add_div]; linarith [hdiv_N (N : ℝ) le_rfl]
  · have hYN : (Y.edgeFinset.card : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_not_ge hN_le)
    have hbase := card_edgeFinset_sub_le_of_join_spectral_ge hk Y X hY_deg_u hr_gt hspec
    rw [← hr_eq] at hbase
    have hAf_nn : 0 ≤ A_f / Real.sqrt (n : ℝ) := by rw [hAf_eq]; positivity
    rw [add_div]; linarith [hdiv_N (Y.edgeFinset.card : ℝ) hYN]

private lemma case_f_bootstrap_card_eq
    {n M_all K_bad B₁ N_const eX eY s_ne s_bad incX incY : ℕ}
    {C_e A_f M_step1 : ℝ} (hn1 : 1 ≤ n) (hCe_nn : 0 ≤ C_e) (hAf_nn : 0 ≤ A_f)
    (hMstep : M_step1 = 6 * Real.sqrt 2 * (M_all : ℝ) * (1 + (M_all : ℝ)) * (M_all : ℝ))
    (hB1_ge : A_f + 2 * M_step1 * C_e + M_step1 * (K_bad : ℝ) + 1 ≤ (B₁ : ℝ))
    (hNconst : (1 + M_all) * (2 * B₁ + K_bad) * M_all ≤ N_const)
    (hB_t2 : A_f + 6 * Real.sqrt 2 * (M_all : ℝ) * (N_const : ℝ) + 1 ≤ Real.sqrt ((n : ℝ) / 2))
    (hB_t3 : 12 * (M_all : ℝ) ≤ Real.sqrt ((n : ℝ) / 2))
    (he_le : eY ≤ eX) (hsqrt_e : (eX : ℝ) - C_e * Real.sqrt (n : ℝ) ≤ (eY : ℝ))
    (hsne_le : s_ne ≤ 2 * (eX - eY) + K_bad) (hsbad_le : s_bad ≤ (1 + M_all) * s_ne)
    (hinc_Y : incY ≤ s_bad * M_all) (hinc_X : incX ≤ s_bad * M_all)
    (hpert : ∀ N : ℕ, incY ≤ N → incX ≤ N → (eX : ℝ) - (eY : ℝ) ≤
      (A_f + 6 * Real.sqrt 2 * (M_all : ℝ) * (N : ℝ)) / Real.sqrt (n : ℝ)) :
    eX = eY := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_n_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
  have hsqrt_half_le : Real.sqrt ((n : ℝ) / 2) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by linarith)
  have hMstep_nn : 0 ≤ M_step1 := by rw [hMstep]; positivity
  have h6m_le_sqrt : 6 * Real.sqrt 2 * (M_all : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hsq2_le : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
    have : 6 * Real.sqrt 2 * (M_all : ℝ) ≤ 12 * (M_all : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) M_all]
    linarith
  have hdiff_le_B1 : eX - eY ≤ B₁ := by
    let N₁ : ℕ :=
      Nat.ceil ((1 + (M_all : ℝ)) * (2 * C_e * Real.sqrt (n : ℝ) + (K_bad : ℝ)) * (M_all : ℝ))
    have hSbad_M : (s_bad : ℝ) * (M_all : ℝ) ≤ (N₁ : ℝ) := by
      have hsb : (s_bad : ℝ) ≤ (1 + (M_all : ℝ)) * (s_ne : ℝ) := by exact_mod_cast hsbad_le
      have hsn : (s_ne : ℝ) ≤ 2 * C_e * Real.sqrt (n : ℝ) + (K_bad : ℝ) := by
        have hsn0 : (s_ne : ℝ) ≤ 2 * (((eX - eY : ℕ) : ℝ)) + (K_bad : ℝ) := by
          exact_mod_cast hsne_le
        rw [Nat.cast_sub he_le] at hsn0; linarith
      have h1 : (s_bad : ℝ) * (M_all : ℝ) ≤ (1 + (M_all : ℝ)) * (s_ne : ℝ) * (M_all : ℝ) :=
        mul_le_mul_of_nonneg_right hsb (Nat.cast_nonneg _)
      have h2 : (1 + (M_all : ℝ)) * (s_ne : ℝ) * (M_all : ℝ) ≤
          (1 + (M_all : ℝ)) * (2 * C_e * Real.sqrt (n : ℝ) + (K_bad : ℝ)) * (M_all : ℝ) := by
        have : 0 ≤ (1 + (M_all : ℝ)) * (M_all : ℝ) := by positivity
        nlinarith
      exact h1.trans (h2.trans (Nat.le_ceil _))
    have hinc_le : ∀ {v : ℕ}, v ≤ s_bad * M_all → v ≤ N₁ := fun {v} hv ↦ by
      have h1 : (v : ℝ) ≤ (s_bad : ℝ) * (M_all : ℝ) := by exact_mod_cast hv
      exact_mod_cast (h1.trans hSbad_M)
    have hp1 := hpert N₁ (hinc_le hinc_Y) (hinc_le hinc_X)
    have hN1_ub : (N₁ : ℝ) ≤
        (1 + (M_all : ℝ)) * (2 * C_e * Real.sqrt (n : ℝ) + (K_bad : ℝ)) * (M_all : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hAf_le : A_f / Real.sqrt (n : ℝ) ≤ A_f := div_le_self hAf_nn hsqrt_n_ge1
    have h1_le : 6 * Real.sqrt 2 * (M_all : ℝ) / Real.sqrt (n : ℝ) ≤ 1 :=
      (div_le_one hsqrt_n_pos).mpr h6m_le_sqrt
    have hK_le : M_step1 * (K_bad : ℝ) / Real.sqrt (n : ℝ) ≤ M_step1 * (K_bad : ℝ) :=
      div_le_self (mul_nonneg hMstep_nn (Nat.cast_nonneg _)) hsqrt_n_ge1
    have hterm_eq :
        (A_f + 6 * Real.sqrt 2 * (M_all : ℝ) *
          ((1 + (M_all : ℝ)) * (2 * C_e * Real.sqrt (n : ℝ) + (K_bad : ℝ)) * (M_all : ℝ) + 1)) /
          Real.sqrt (n : ℝ) = A_f / Real.sqrt (n : ℝ) + 2 * M_step1 * C_e +
          M_step1 * (K_bad : ℝ) / Real.sqrt (n : ℝ) +
          6 * Real.sqrt 2 * (M_all : ℝ) / Real.sqrt (n : ℝ) := by
      rw [hMstep]; field_simp [hsqrt_n_pos.ne']; ring
    have hmul : (A_f + 6 * Real.sqrt 2 * (M_all : ℝ) * (N₁ : ℝ)) / Real.sqrt (n : ℝ) ≤
        (A_f + 6 * Real.sqrt 2 * (M_all : ℝ) *
          ((1 + (M_all : ℝ)) * (2 * C_e * Real.sqrt (n : ℝ) + (K_bad : ℝ)) * (M_all : ℝ) + 1)) /
          Real.sqrt (n : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hsqrt_n_pos.le
      have : 0 ≤ 6 * Real.sqrt 2 * (M_all : ℝ) := by positivity
      nlinarith
    exact_mod_cast (by rw [Nat.cast_sub he_le] at *; linarith : ((eX - eY : ℕ) : ℝ) ≤ (B₁ : ℝ))
  have hSbad_const : s_bad * M_all ≤ N_const :=
    (Nat.mul_le_mul_right M_all (hsbad_le.trans (Nat.mul_le_mul_left _ (by omega)))).trans hNconst
  have hp2 := hpert N_const (hinc_Y.trans hSbad_const) (hinc_X.trans hSbad_const)
  have hlt_one :
      (A_f + 6 * Real.sqrt 2 * (M_all : ℝ) * (N_const : ℝ)) / Real.sqrt (n : ℝ) < 1 := by
    rw [div_lt_one hsqrt_n_pos]; linarith
  have hdiff_lt_one : ((eX - eY : ℕ) : ℝ) < 1 := by
    rw [Nat.cast_sub he_le]; exact hp2.trans_lt hlt_one
  have : eX - eY < 1 := by exact_mod_cast hdiff_lt_one
  omega

/-- **Theorem 1.1 Case (f) (`\label{Thm big ex spex}`, `main2.tex` lines 118, 122, 459–480)**:
under Case (e) hypotheses together with a constant `d : ℕ` such that all but boundedly many
vertices of `X n` have degree `d` and `¬ FamilyFree ℱ (infiniteJoinStars k d)`, eventually
`SPEXFamily n ℱ ⊆ EXContains n (K_k + \overline{K_{n - k}}) ℱ`. -/
theorem spexFamily_case_f {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ} (hk : 1 ≤ k)
    (hex : (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ))
    (hfin : ℱ.Finite) (X : ∀ n : ℕ, SimpleGraph (Fin (n - k)))
    (hEX : ∀ᶠ n : ℕ in Filter.atTop,
      IsGraphInEXContains (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
        ((⊤ : SimpleGraph (Fin k)).join (X n)))
    {Q : ℝ} (hQ : 3 / 4 ≤ Q)
    (hX_edges : ∃ C₀ : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      (by classical exact ((X n).edgeFinset.card : ℝ)) ≤ Q * (n : ℝ) + C₀)
    (d : ℕ)
    (hX_deg_const : ∃ B_d : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      (by classical exact {u : Fin (n - k) | (X n).degree u ≠ d}.ncard) ≤ B_d)
    (hnot_stars : ¬ FamilyFree ℱ (infiniteJoinStars k d)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      SPEXFamily n ℱ ⊆
        EXContains n ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))) ℱ := by
  classical
  obtain ⟨C₀, hC₀⟩ := hX_edges
  obtain ⟨C_e, M_deg, hC_e_nn, hev_e⟩ :=
    spexFamily_case_e hk hex hnot_bip hfin X hEX hQ ⟨C₀, hC₀⟩
  obtain ⟨M_X, hM_X_ex⟩ := exists_maxDegree_le_of_not_familyFree_bipartite hnot_bip
    (CommonCaseSetup.of_join_finite hfin X hEX).eventually_familyFree_completeBipartite
  obtain ⟨B_d, hB_d⟩ := hX_deg_const
  obtain ⟨B_over, hB_over⟩ :=
    card_filter_deg_gt_le_of_not_familyFree_stars (M_deg := M_deg) hnot_stars
  let M_all : ℕ := max M_deg M_X
  let C_lin : ℝ := max 1 (Q + max 0 C₀ + 1)
  let K_bad : ℕ := B_d * d + B_over * (M_all + 1)
  let A_f : ℝ := 16 * Real.sqrt 2 * C_lin * (d : ℝ) ^ 2 * (M_all : ℝ)
  let M_step1 : ℝ := 6 * Real.sqrt 2 * (M_all : ℝ) * (1 + (M_all : ℝ)) * (M_all : ℝ)
  let B₁ : ℕ := Nat.ceil (A_f + 2 * M_step1 * C_e + M_step1 * (K_bad : ℝ) + 1)
  let N_const : ℕ := (1 + M_all) * (2 * B₁ + K_bad) * M_all
  let B_thresh : ℝ := (2 * (M_all : ℝ) + (k : ℝ) + 2) ^ 2 + (12 * (M_all : ℝ)) ^ 2 +
    (A_f + 6 * Real.sqrt 2 * (M_all : ℝ) * (N_const : ℝ) + 1) ^ 2
  let N_thr : ℕ := max (2 * k + 2) (2 * Nat.ceil B_thresh + 2)
  filter_upwards [hev_e, hEX, hC₀, hB_d, Filter.eventually_ge_atTop N_thr] with
    n hn_e hn_EX hn_C0 hn_Bd hn_ge G hG
  have hkn : k ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨Y, ⟨eGY⟩, hY_sqrt, hY_deg⟩ := hn_e G hG
  have hG_free : FamilyFree ℱ G := (mem_SPEXFamily_iff.mp hG).1
  have hY_free : FamilyFree ℱ ((⊤ : SimpleGraph (Fin k)).join Y) :=
    (eGY.familyFree_iff).mp hG_free
  obtain ⟨_, hX_free, hEX_eq⟩ := isGraphInEXContains_iff.mp hn_EX
  have hcard_sum : Fintype.card (Fin k ⊕ Fin (n - k)) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  rw [hcard_sum] at hEX_eq
  have hX_deg_u : ∀ u : Fin (n - k), (X n).degree u ≤ M_all := fun u ↦
    ((X n).degree_le_maxDegree u).trans ((hM_X_ex (X n) hX_free).trans (le_max_right _ _))
  have hY_deg_u : ∀ u : Fin (n - k), Y.degree u ≤ M_all := fun u ↦
    (Y.degree_le_maxDegree u).trans (hY_deg.trans (le_max_left _ _))
  have hY_le_X : Y.edgeFinset.card ≤ (X n).edgeFinset.card := by
    have h1 := card_edgeFinset_le_exContains_of_fintype
      ⟨Copy.ofLE _ _ (completeBipartiteGraph_le_join_top k Y)⟩ hY_free
    rw [hcard_sum, ← hEX_eq, card_edgeFinset_join_top_eq, card_edgeFinset_join_top_eq] at h1
    omega
  have hY_ub : (Y.edgeFinset.card : ℝ) ≤ C_lin * (n : ℝ) := by
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hC0 : C₀ ≤ max 0 C₀ * (n : ℝ) :=
      (by linarith [le_max_right (0 : ℝ) C₀] : C₀ ≤ max 0 C₀ * 1).trans
        (mul_le_mul_of_nonneg_left hn1_r (le_max_left 0 C₀))
    have hlin0 : ((X n).edgeFinset.card : ℝ) ≤ (Q + max 0 C₀ + 1) * (n : ℝ) := by
      linarith [hn_C0, hC0, hn_pos]
    exact (Nat.cast_le.mpr hY_le_X).trans
      (hlin0.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) hn_pos.le))
  have hY_gt : (Finset.univ.filter fun v : Fin (n - k) ↦ d + 1 ≤ Y.degree v).card ≤ B_over :=
    hB_over Y hY_free (fun u ↦ (Y.degree_le_maxDegree u).trans hY_deg)
  have hX_ne : (Finset.univ.filter fun u : Fin (n - k) ↦ (X n).degree u ≠ d).card ≤ B_d := by
    rw [card_deg_ne_eq_ncard]; simpa using hn_Bd
  have hY_ne_bound := card_deg_ne_le_of_deficit (X n) Y hY_deg_u hX_ne hY_gt
  let S_ne : Finset (Fin (n - k)) := Finset.univ.filter fun v ↦ Y.degree v ≠ d
  let S_bad : Finset (Fin (n - k)) := S_ne ∪ S_ne.biUnion fun w ↦ Y.neighborFinset w
  have hS_ne_le : S_ne.card ≤ 2 * ((X n).edgeFinset.card - Y.edgeFinset.card) + K_bad := by
    have hnat : (((X n).edgeFinset.card : ℤ) - (Y.edgeFinset.card : ℤ)).natAbs =
        (X n).edgeFinset.card - Y.edgeFinset.card := by omega
    rw [hnat] at hY_ne_bound; simpa [S_ne, K_bad, add_assoc] using hY_ne_bound
  have hS_bad_le : S_bad.card ≤ (1 + M_all) * S_ne.card := by
    have hbi : (S_ne.biUnion fun w ↦ Y.neighborFinset w).card ≤ M_all * S_ne.card :=
      Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ ↦ M_all) fun w _ ↦ by
        rw [Y.card_neighborFinset_eq_degree]; exact hY_deg_u w).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul, mul_comm]))
    have hu := (Finset.card_union_le S_ne _).trans (Nat.add_le_add_left hbi _)
    linarith [show S_ne.card + M_all * S_ne.card = (1 + M_all) * S_ne.card by ring]
  have hgood : ∀ v ∉ S_bad, Y.degree v = d ∧ ∀ w ∈ Y.neighborFinset v, Y.degree w = d := by
    intro v hv
    have hv1 : v ∉ S_ne := fun h ↦ hv (Finset.mem_union_left _ h)
    have hv2 : ∀ w ∈ Y.neighborFinset v, w ∉ S_ne := fun w hw hw_ne ↦ hv
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨w, hw_ne, (Y.mem_neighborFinset w v).mpr ((Y.mem_neighborFinset v w).mp hw).symm⟩))
    exact ⟨by by_contra h; exact hv1 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩),
      fun w hw ↦ by by_contra h; exact hv2 w hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)⟩
  have hinc_le : ∀ (Z : SimpleGraph (Fin (n - k))) [DecidableRel Z.Adj],
      (∀ u : Fin (n - k), Z.degree u ≤ M_all) →
      (Z.edgeFinset.filter fun e ↦ ∃ v ∈ S_bad, v ∈ e).card ≤ S_bad.card * M_all := fun Z _ hZd ↦
    (Finset.card_le_card fun e he ↦ by
      obtain ⟨heZ, v, hvS, hve⟩ := Finset.mem_filter.mp he
      exact Finset.mem_biUnion.mpr
        ⟨v, hvS, Z.mem_incidenceFinset.mpr ⟨Z.mem_edgeFinset.mp heZ, hve⟩⟩).trans
      (Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ ↦ M_all) fun v _ ↦ by
        rw [Z.card_incidenceFinset_eq_degree]; exact hZd v).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul])))
  have hsqrt_le_r :
      Real.sqrt ((n : ℝ) / 2) ≤ ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius := by
    have hk_r : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have h2k : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ n)
    have hsub : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by rw [Nat.cast_sub hkn]; linarith
    exact (Real.sqrt_le_sqrt
      (show (n : ℝ) / 2 ≤ (k : ℝ) * ((n - k : ℕ) : ℝ) by nlinarith)).trans (by
      simpa [Fintype.card_fin] using adjSpectralRadius_join_top_ge_sqrt k Y)
  have hr_ge_B : ∀ {b : ℝ}, 0 ≤ b → b ^ 2 ≤ B_thresh → b ≤ Real.sqrt ((n : ℝ) / 2) := by
    intro b hb0 hb2
    have h2c : (2 : ℝ) * (Nat.ceil B_thresh : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : 2 * Nat.ceil B_thresh ≤ n)
    rw [← Real.sqrt_sq hb0]
    exact Real.sqrt_le_sqrt (hb2.trans (by linarith [Nat.le_ceil B_thresh]))
  have hB_t1 : 2 * (M_all : ℝ) + (k : ℝ) + 2 ≤ Real.sqrt ((n : ℝ) / 2) :=
    hr_ge_B (by positivity)
      (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (sq_nonneg _)) (sq_nonneg _))
  have hB_t3 : 12 * (M_all : ℝ) ≤ Real.sqrt ((n : ℝ) / 2) := hr_ge_B (by positivity)
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_le_of_nonneg le_rfl (sq_nonneg _)))
  have hB_t2 : A_f + 6 * Real.sqrt 2 * (M_all : ℝ) * (N_const : ℝ) + 1 ≤
      Real.sqrt ((n : ℝ) / 2) :=
    hr_ge_B (by positivity) (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hr_gt : (k : ℝ) + 2 * (M_all : ℝ) <
      ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius := by linarith [hsqrt_le_r, hB_t1]
  let eqvV : Fin n ≃ Fin k ⊕ Fin (n - k) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_sum])
  let H_X : SimpleGraph (Fin n) := ((⊤ : SimpleGraph (Fin k)).join (X n)).comap eqvV
  have hiso_X : H_X ≃g (⊤ : SimpleGraph (Fin k)).join (X n) := Iso.comap eqvV _
  have hspec : ((⊤ : SimpleGraph (Fin k)).join (X n)).adjSpectralRadius ≤
      ((⊤ : SimpleGraph (Fin k)).join Y).adjSpectralRadius := by
    have hle := (isGraphInSPEX_iff_forall_le.mp (isGraphInSPEX_fin_iff.mpr hG)).2
      (hiso_X.familyFree_iff.mpr hX_free)
    rwa [hiso_X.adjSpectralRadius_eq, eGY.adjSpectralRadius_eq] at hle
  have hpert_any : ∀ N : ℕ,
      (Y.edgeFinset.filter fun e ↦ ∃ v ∈ S_bad, v ∈ e).card ≤ N →
      ((X n).edgeFinset.filter fun e ↦ ∃ v ∈ S_bad, v ∈ e).card ≤ N →
      ((X n).edgeFinset.card : ℝ) - (Y.edgeFinset.card : ℝ) ≤
        (A_f + 6 * Real.sqrt 2 * (M_all : ℝ) * (N : ℝ)) / Real.sqrt (n : ℝ) :=
    fun N hNY hNX ↦ case_f_pert_bound hk hn_pos (le_trans zero_le_one (le_max_left _ _))
      Y (X n) hY_deg_u hY_le_X hY_ub hsqrt_le_r hr_gt hspec rfl S_bad hgood hNY hNX
  have hcard_eq : (X n).edgeFinset.card = Y.edgeFinset.card :=
    case_f_bootstrap_card_eq hn1 hC_e_nn (by dsimp only [A_f]; positivity) rfl
      (Nat.le_ceil _) le_rfl hB_t2 hB_t3 hY_le_X hY_sqrt hS_ne_le hS_bad_le
      (hinc_le Y hY_deg_u) (hinc_le (X n) hX_deg_u) hpert_any
  exact mem_EXContains_join_bot_of_iso_join_card_eq hkn eGY hn_EX hG_free hcard_eq

/-! ### 2. Unified Theorem 1.1 -/

/-- **Theorem 1.1 (`\label{Thm big ex spex}`, `main2.tex` lines 110–125)**: unified six-branch
classification of `SPEXFamily n ℱ` when `1 ≤ k`, `ex(n, ℱ) = O(n)`, and `K_{k + 1, ∞}` is not
`ℱ`-free. -/
theorem thm_big_ex_spex {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} {k : ℕ} (hk : 1 ≤ k)
    (hex : (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)))
    (hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin (k + 1)) ℕ)) :
    ((∀ᶠ n : ℕ in Filter.atTop, IsGraphInEXContains
        (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
        (completeBipartiteGraph (Fin k) (Fin (n - k)))) →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
        G ∈ SPEXFamily n ℱ ↔
          Nonempty (G ≃g completeBipartiteGraph (Fin k) (Fin (n - k)))) ∧
    ((∀ᶠ n : ℕ in Filter.atTop, IsGraphInEXContains
        (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
        ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
        G ∈ SPEXFamily n ℱ ↔
          Nonempty (G ≃g (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k))))) ∧
    ((∀ᶠ n : ℕ in Filter.atTop, IsGraphInEXContains
        (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ (joinTopEdgeBot k (n - k))) →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ G : SimpleGraph (Fin n),
        G ∈ SPEXFamily n ℱ ↔ Nonempty (G ≃g joinTopEdgeBot k (n - k))) ∧
    (∀ (_ : ℱ.Finite) {Q : ℝ}, 0 ≤ Q → Q < 3 / 4 →
      ∀ (X : ∀ n : ℕ, SimpleGraph (Fin (n - k))),
      (∀ᶠ n : ℕ in Filter.atTop, IsGraphInEXContains
        (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
        ((⊤ : SimpleGraph (Fin k)).join (X n))) →
      (∃ C₀ : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
        (by classical exact ((X n).edgeFinset.card : ℝ)) ≤ Q * (n : ℝ) + C₀) →
      ∀ᶠ n : ℕ in Filter.atTop,
        SPEXFamily n ℱ ⊆
          EXContains n ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))) ℱ) ∧
    (∀ (_ : ℱ.Finite) {Q : ℝ}, 3 / 4 ≤ Q →
      ∀ (X : ∀ n : ℕ, SimpleGraph (Fin (n - k))),
      (∀ᶠ n : ℕ in Filter.atTop, IsGraphInEXContains
        (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
        ((⊤ : SimpleGraph (Fin k)).join (X n))) →
      (∃ C₀ : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
        (by classical exact ((X n).edgeFinset.card : ℝ)) ≤ Q * (n : ℝ) + C₀) →
      ∃ (C_e : ℝ) (M_deg : ℕ), 0 ≤ C_e ∧
        ∀ᶠ n : ℕ in Filter.atTop, ∀ G ∈ SPEXFamily n ℱ,
          ∃ Y : SimpleGraph (Fin (n - k)),
            Nonempty (G ≃g (⊤ : SimpleGraph (Fin k)).join Y) ∧
            (by classical exact ((X n).edgeFinset.card : ℝ) - C_e * Real.sqrt (n : ℝ) ≤
              (Y.edgeFinset.card : ℝ)) ∧
            (by classical exact Y.maxDegree) ≤ M_deg) ∧
    (∀ (_ : ℱ.Finite) {Q : ℝ}, 3 / 4 ≤ Q →
      ∀ (X : ∀ n : ℕ, SimpleGraph (Fin (n - k))),
      (∀ᶠ n : ℕ in Filter.atTop, IsGraphInEXContains
        (completeBipartiteGraph (Fin k) (Fin (n - k))) ℱ
        ((⊤ : SimpleGraph (Fin k)).join (X n))) →
      (∃ C₀ : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
        (by classical exact ((X n).edgeFinset.card : ℝ)) ≤ Q * (n : ℝ) + C₀) →
      ∀ d : ℕ, (∃ B_d : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
        (by classical exact {u : Fin (n - k) | (X n).degree u ≠ d}.ncard) ≤ B_d) →
      ¬ FamilyFree ℱ (infiniteJoinStars k d) →
      ∀ᶠ n : ℕ in Filter.atTop,
        SPEXFamily n ℱ ⊆
          EXContains n ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))) ℱ) :=
  ⟨spexFamily_case_a hk hex hnot_bip, spexFamily_case_b hk hex hnot_bip,
    spexFamily_case_c hk hex hnot_bip,
    fun hfin _ hQ0 hQ X hEX hX ↦ spexFamily_case_d hk hex hnot_bip hfin hQ0 hQ X hEX hX,
    fun hfin _ hQ X hEX hX ↦ spexFamily_case_e hk hex hnot_bip hfin X hEX hQ hX,
    fun hfin _ hQ X hEX hX d hd hs ↦
      spexFamily_case_f hk hex hnot_bip hfin X hEX hQ hX d hd hs⟩

/-! ### 3. `k = 0` Sharpness of Theorem 1.1 (`ℱ = {P₃}`) -/

private lemma familyFree_p3_iff_maxDegree_le_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    FamilyFree {toFinGraphSigma (pathGraph 3)} G ↔ G.maxDegree ≤ 1 := by
  classical
  rw [familyFree_singleton_toFinGraphSigma]
  refine ⟨fun hfree ↦ G.maxDegree_le_of_forall_degree_le 1 fun v ↦ ?_, fun hdeg ⟨f⟩ ↦ ?_⟩
  · by_contra! hgt
    rw [← card_neighborFinset_eq_degree] at hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    have hva : G.Adj v a := (SimpleGraph.mem_neighborFinset G v a).mp ha
    have hvb : G.Adj v b := (SimpleGraph.mem_neighborFinset G v b).mp hb
    let g : Fin 3 → V := ![a, v, b]
    refine hfree ⟨⟨⟨g, fun {i j} hij ↦ ?_⟩, fun i j heq ↦ ?_⟩⟩
    · rw [pathGraph_adj] at hij; fin_cases i <;> fin_cases j <;> simp_all [g, hva.symm, hvb.symm]
    · fin_cases i <;> fin_cases j <;> simp_all [g, hab.symm, hva.ne, hva.symm.ne, hvb.ne,
        hvb.symm.ne]
  · have hpair : ({f 0, f 2} : Finset V) ⊆ G.neighborFinset (f 1) := fun x hx ↦ by
      rcases mem_insert.mp hx with rfl | hx2
      · exact (SimpleGraph.mem_neighborFinset G _ _).mpr
          (f.toHom.map_adj (by rw [pathGraph_adj]; left; rfl : (pathGraph 3).Adj 0 1)).symm
      · exact (mem_singleton.mp hx2) ▸ (SimpleGraph.mem_neighborFinset G _ _).mpr
          (f.toHom.map_adj (by rw [pathGraph_adj]; left; rfl : (pathGraph 3).Adj 1 2))
    have hcard := (card_le_card hpair).trans
      ((card_neighborFinset_eq_degree G (f 1)).trans_le ((G.degree_le_maxDegree _).trans hdeg))
    have h02 : f (0 : Fin 3) ≠ f (2 : Fin 3) := f.injective.ne (by decide : (0 : Fin 3) ≠ 2)
    rw [card_pair h02] at hcard; omega

private lemma one_le_adjSpectralRadius_of_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    1 ≤ G.adjSpectralRadius := by
  classical
  let c : V → ℝ := fun z ↦ if z = u ∨ z = v then 1 else 0
  have hc_ne : c ≠ 0 := fun h0 ↦ by have := congrFun h0 u; simp [c] at this
  have hcc : c ⬝ᵥ c = 2 := by
    have hfilt : (Finset.univ.filter fun z : V ↦ z = u ∨ z = v) = {u, v} := by ext z; simp
    calc c ⬝ᵥ c = ∑ z : V, (if z = u ∨ z = v then (1 : ℝ) else 0) :=
          sum_congr rfl fun z _ ↦ by dsimp only [c]; split_ifs <;> ring
      _ = ((Finset.univ.filter fun z : V ↦ z = u ∨ z = v).card : ℝ) := by
          rw [← sum_filter]; simp only [sum_const, nsmul_eq_mul, mul_one]
      _ = 2 := by rw [hfilt, card_pair huv.ne]; norm_num
  refine G.le_adjSpectralRadius_of_dotProduct_mulVec hc_ne ?_
  rw [one_mul, hcc, G.dotProduct_adjMatrix_mulVec_eq_sum_edgeFinset c c]
  have hval : (2 : ℝ) ≤ Sym2.lift
      ⟨fun a b ↦ c a * c b + c b * c a, fun _ _ ↦ add_comm _ _⟩ s(u, v) := by
    simp only [Sym2.lift_mk, c, true_or, or_true, ↓reduceIte]; linarith
  refine hval.trans (single_le_sum (fun e _ ↦ ?_) (G.mem_edgeFinset.mpr huv))
  induction e using Sym2.ind with | _ a b =>
  simp only [Sym2.lift_mk]; dsimp only [c]; split_ifs <;> norm_num

/-- **`k = 0` sharpness of Theorem 1.1**: `1 ≤ k` cannot be relaxed to `k = 0`. For
`ℱ = {toFinGraphSigma (pathGraph 3)}`, `ex(n, ℱ) = n / 2 = O(n)`, `K_{1, ∞}` is not `ℱ`-free,
`joinTopEdgeBot 0 n ∈ SPEX(n, ℱ)` (`edgePlusBot n ∈ SPEX(n, ℱ)`) for `n ≥ 2`, and
`K₀ + maximalUnion P₂ n ∈ EX^{K_{0, n}}(n, ℱ)`, yet `edgePlusBot n ∉ EX(n, ℱ)` and
`edgePlusBot n ∉ EX^{K₀ + \overline{K_n}}(n, ℱ)` for all `n ≥ 4`. -/
theorem not_spex_subset_ex_zero_join_p3 :
    let ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m)) := {toFinGraphSigma (pathGraph 3)}
    (∀ n : ℕ, exFamily n ℱ = n / 2) ∧
    ((fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))) ∧
    (¬ FamilyFree ℱ (completeBipartiteGraph (Fin 1) ℕ)) ∧
    (∀ n : ℕ, 2 ≤ n →
      IsGraphInSPEX ℱ (joinTopEdgeBot 0 n) ∧ edgePlusBot n ∈ SPEXFamily n ℱ) ∧
    (∀ n : ℕ, maximalUnion (pathGraph 2) n ∈ EXFamily n ℱ ∧
      IsGraphInEXContains (completeBipartiteGraph (Fin 0) (Fin n)) ℱ
        ((⊤ : SimpleGraph (Fin 0)).join (maximalUnion (pathGraph 2) n))) ∧
    (∀ n : ℕ, 4 ≤ n → edgePlusBot n ∉ EXFamily n ℱ ∧
      edgePlusBot n ∉
        EXContains n ((⊤ : SimpleGraph (Fin 0)).join (⊥ : SimpleGraph (Fin n))) ℱ) := by
  intro ℱ; classical
  have hp2_deg : (pathGraph 2).maxDegree ≤ 1 :=
    (pathGraph 2).maxDegree_le_of_forall_degree_le 1 fun i ↦ by
      have := (pathGraph 2).degree_lt_card_verts i; rw [Fintype.card_fin] at this; omega
  have hp2_e : (pathGraph 2).edgeFinset.card = 1 := by decide
  have hmu_free : ∀ n : ℕ, FamilyFree ℱ (maximalUnion (pathGraph 2) n) := fun n ↦
    familyFree_p3_iff_maxDegree_le_one.mpr
      ((maxDegree_maximalUnion_le (pathGraph 2) n).trans hp2_deg)
  have hmu_e : ∀ n : ℕ, (maximalUnion (pathGraph 2) n).edgeFinset.card = n / 2 := fun n ↦ by
    rw [show (maximalUnion (pathGraph 2) n).edgeFinset =
        @edgeFinset _ _ (@fintypeEdgeSet _ _ _ (instDecidableRelMaximalUnionAdj _ n)) from rfl,
      card_edgeFinset_maximalUnion (by omega : 1 ≤ 2) (pathGraph 2) n, hp2_e, mul_one]
  have hex_eq : ∀ n : ℕ, exFamily n ℱ = n / 2 := fun n ↦ le_antisymm
    (exFamily_le_iff.mpr fun G _ hG ↦ by
      have hdeg := familyFree_p3_iff_maxDegree_le_one.mp hG
      have hhs := G.sum_degrees_eq_twice_card_edges
      have hsum : ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, 1 :=
        Finset.sum_le_sum fun v _ ↦ (G.degree_le_maxDegree v).trans hdeg
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
      omega)
    ((hmu_e n) ▸ card_edgeFinset_le_exFamily (hmu_free n))
  have hex_O : (fun n : ℕ ↦ (exFamily n ℱ : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    (isBigO_exFamily_iff ℱ).mpr ⟨1, zero_lt_one, fun n ↦ by
      rw [hex_eq n, one_mul]; exact_mod_cast Nat.div_le_self n 2⟩
  have hnot_bip : ¬ FamilyFree ℱ (completeBipartiteGraph (Fin 1) ℕ) := fun hfree ↦
    (familyFree_singleton_toFinGraphSigma (pathGraph 3) _).mp hfree
      ⟨⟨⟨![.inr 0, .inl 0, .inr 1], fun {a b} hab ↦ by
          rw [pathGraph_adj] at hab; fin_cases a <;> fin_cases b <;> simp_all⟩,
        fun a b heq ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩⟩
  let heqv0 : ∀ n : ℕ, Fin 0 ⊕ Fin n ≃ Fin n := fun n ↦
    ⟨fun | .inl i => i.elim0 | .inr j => j, Sum.inr,
      fun | .inl i => i.elim0 | .inr _ => rfl, fun _ ↦ rfl⟩
  have hspex : ∀ n : ℕ, 2 ≤ n →
      IsGraphInSPEX ℱ (joinTopEdgeBot 0 n) ∧ edgePlusBot n ∈ SPEXFamily n ℱ := fun n hn ↦ by
    have hiso : joinTopEdgeBot 0 n ≃g edgePlusBot n :=
      ⟨heqv0 n, fun {x y} ↦ by
        rcases x with i | j <;> rcases y with i' | j' <;>
          first | exact i.elim0 | exact i'.elim0 | simp [heqv0]⟩
    have hmem : edgePlusBot n ∈ SPEXFamily n ℱ := by
      rw [← isGraphInSPEX_fin_iff, isGraphInSPEX_iff_forall_le]
      refine ⟨familyFree_p3_iff_maxDegree_le_one.mpr (maxDegree_edgePlusBot_le_one n),
        fun K _ hK ↦ ?_⟩
      have hK_le1 : K.adjSpectralRadius ≤ 1 := by
        rw [← K.convexAdjSpectralRadius_zero]
        exact (K.convexAdjSpectralRadius_le_maxDegree le_rfl zero_le_one).trans
          (by exact_mod_cast familyFree_p3_iff_maxDegree_le_one.mp hK)
      exact hK_le1.trans (one_le_adjSpectralRadius_of_adj
        (edgePlusBot_adj.mpr (Or.inl ⟨rfl, rfl⟩) :
          (edgePlusBot n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩))
    exact ⟨(isGraphInSPEX_iso_iff hiso).mpr (isGraphInSPEX_fin_iff.mpr hmem), hmem⟩
  have hEX_all : ∀ n : ℕ, maximalUnion (pathGraph 2) n ∈ EXFamily n ℱ ∧
      IsGraphInEXContains (completeBipartiteGraph (Fin 0) (Fin n)) ℱ
        ((⊤ : SimpleGraph (Fin 0)).join (maximalUnion (pathGraph 2) n)) := fun n ↦ by
    let J := (⊤ : SimpleGraph (Fin 0)).join (maximalUnion (pathGraph 2) n)
    have hiso : J ≃g maximalUnion (pathGraph 2) n :=
      ⟨heqv0 n, fun {x y} ↦ by
        rcases x with i | j <;> rcases y with i' | j' <;>
          first | exact i.elim0 | exact i'.elim0 | simp [J, heqv0]⟩
    have hmu_mem : maximalUnion (pathGraph 2) n ∈ EXFamily n ℱ :=
      mem_EXFamily_iff.mpr ⟨hmu_free n, (hmu_e n).trans (hex_eq n).symm⟩
    have hsub : completeBipartiteGraph (Fin 0) (Fin n) ⊑ J :=
      ⟨Copy.ofLE _ _ (completeBipartiteGraph_le_join_top 0 _)⟩
    have hcard : Fintype.card (Fin 0 ⊕ Fin n) = n := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, zero_add]
    have hEX_le : exContains n (completeBipartiteGraph (Fin 0) (Fin n)) ℱ ≤ n / 2 :=
      (exContains_le_exFamily n _ ℱ).trans_eq (hex_eq n)
    have hEX_ge : n / 2 ≤ exContains n (completeBipartiteGraph (Fin 0) (Fin n)) ℱ := by
      have := card_edgeFinset_le_exContains (hsub.trans ⟨hiso.toCopy⟩) (hmu_free n)
      rwa [hmu_e n] at this
    refine ⟨hmu_mem, isGraphInEXContains_iff.mpr ⟨hsub, (hiso.familyFree_iff).mpr (hmu_free n), ?_⟩⟩
    rw [hcard, hiso.card_edgeFinset_eq, hmu_e n]; omega
  have hnot_ex : ∀ n : ℕ, 4 ≤ n → edgePlusBot n ∉ EXFamily n ℱ ∧
      edgePlusBot n ∉ EXContains n ((⊤ : SimpleGraph (Fin 0)).join (⊥ : SimpleGraph (Fin n))) ℱ :=
    fun n hn ↦ by
      have hepb : (edgePlusBot n).edgeFinset.card = 1 :=
        card_edgeFinset_edgePlusBot_of_le (by omega)
      have hsub_bot : (⊤ : SimpleGraph (Fin 0)).join (⊥ : SimpleGraph (Fin n)) ⊑
          maximalUnion (pathGraph 2) n :=
        ⟨⟨⟨heqv0 n, fun {x y} hxy ↦ by
          rcases x with i | j <;> rcases y with i' | j' <;>
            first | exact i.elim0 | exact i'.elim0 | exact (join_adj_inr.mp hxy).elim⟩,
          (heqv0 n).injective⟩⟩
      have hle_c := card_edgeFinset_le_exContains hsub_bot (hmu_free n)
      rw [hmu_e n] at hle_c
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have := (mem_EXFamily_iff.mp h).2; rw [hepb, hex_eq n] at this; omega
      · have := (mem_EXContains_iff.mp h).2.2; rw [hepb] at this; omega
  exact ⟨hex_eq, hex_O, hnot_bip, hspex, hEX_all, hnot_ex⟩

end Papers.arxiv_2401_07266
