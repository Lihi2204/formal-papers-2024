module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richárd Grünwald, Zsolt Páles, "Comparison
   of Gini means with fixed number of variables", arXiv:2408.07658,
   https://arxiv.org/abs/2408.07658v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Star
public import Papers.arxiv_2408_07658.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.Basic

/-!
# Structural Properties and Conditional Extremum Characterization of Gini Mean Comparison Sets

This module establishes, under standard Lean axioms, the structural properties of the
$n$-variable Gini mean comparison sets $\Gamma_n(I)$ and their conditional-minimum
characterization via the generator $\chi_{p,q}$, following Section 3 of Richárd Grünwald and
Zsolt Páles, *Comparison of Gini means with fixed number of variables* (`arXiv:2408.07658v1`).

## Main declarations

* `Papers.arxiv_2408_07658.giniCompSet_anti`: the comparison sets $(\Gamma_n(I))_{n \ge 1}$ form
  a decreasing chain $\Gamma_m(I) \subseteq \Gamma_n(I)$ for $1 \le n \le m$ on any order-connected
  subset $I \subseteq (0, \infty)$.
* `Papers.arxiv_2408_07658.giniCompSet_subset_of_sInf_mul_inv_le`,
  `Papers.arxiv_2408_07658.giniCompSet_anti_set`,
  `Papers.arxiv_2408_07658.giniCompSet_eq_of_sInf_mul_inv_eq`: monotonicity and invariance of
  $\Gamma_n(I)$ with respect to the spread ratio $\inf(I \cdot I^{-1})$.
* `Papers.arxiv_2408_07658.giniCompSet_smul`, `Papers.arxiv_2408_07658.giniCompSet_inv`,
  `Papers.arxiv_2408_07658.giniCompSet_eq_Ioi_of_sInf_mul_inv_eq_zero`,
  `Papers.arxiv_2408_07658.giniCompSet_eq_Icc_of_bddAbove_sInf_pos`: invariance under positive
  dilation and inversion, together with canonical reductions to $(0, \infty)$ and
  $[\inf I, \sup I]$.
* `Papers.arxiv_2408_07658.giniCompSet_intervalRpow`,
  `Papers.arxiv_2408_07658.giniCompSet_eq_neg_swap`,
  `Papers.arxiv_2408_07658.giniCompSet_eq_image_neg_swap`: power-scaling duality
  $\Gamma_n(I^t) = t^{-1} \Gamma_n(I)$ and negation-transpose symmetry of $\Gamma_n(I)$.
* `Papers.arxiv_2408_07658.giniCompSet_smul_eq_of_sInf_mul_inv_eq_zero`,
  `Papers.arxiv_2408_07658.giniCompSet_smul_subset_of_sInf_mul_inv_pos`,
  `Papers.arxiv_2408_07658.starConvex_zero_giniCompSet_of_sInf_mul_inv_pos`,
  `Papers.arxiv_2408_07658.giniCompSet_add_quadrant_subset`: cone invariance when
  $\inf(I \cdot I^{-1}) = 0$, star-convexity at the origin when $\inf(I \cdot I^{-1}) > 0$, and
  recession along $(-\infty, 0]^2 \times [0, \infty)^2$.
* `Papers.arxiv_2408_07658.giniCompSet_nonempty`,
  `Papers.arxiv_2408_07658.isClosed_giniCompSet`: nonemptiness and topological closedness of
  $\Gamma_n(I)$ in $\mathbb{R}^2 \times \mathbb{R}^2$.
* `Papers.arxiv_2408_07658.relComp_giniCompSet_subset`: relational composition inclusion
  $\Gamma_n(I) \circ \Gamma_m(I) \subseteq \Gamma_{\min(n, m)}(I)$.
* `Papers.arxiv_2408_07658.mem_giniCompSet_iff_forall_sum_giniChi_nonneg`: characterization of
  $((r, s), (p, q)) \in \Gamma_n(I)$ via nonnegativity of $\sum_i \chi_{p,q}(u_i)$ subject to
  $\sum_i \chi_{r,s}(u_i) = 0$ and $\max_i u_i \cdot \inf(I \cdot I^{-1}) \le \min_i u_i$.

## Source correspondence

* Section 3, Theorem 4: `giniCompSet_anti`.
* Section 3, Theorem 5:
  - assertion (i): `giniCompSet_subset_of_sInf_mul_inv_le`, `giniCompSet_anti_set`,
    `giniCompSet_eq_of_sInf_mul_inv_eq`, `giniCompSet_smul`, `giniCompSet_inv`,
    `giniCompSet_eq_Ioi_of_sInf_mul_inv_eq_zero`, `giniCompSet_eq_Icc_of_bddAbove_sInf_pos`;
  - assertion (ii): `giniCompSet_intervalRpow`, `neg_swap_mem_giniCompSet_iff`,
    `giniCompSet_eq_neg_swap`, `giniCompSet_eq_image_neg_swap`;
  - assertion (iii): `giniCompSet_smul_eq_of_sInf_mul_inv_eq_zero`,
    `giniCompSet_smul_subset_of_sInf_mul_inv_eq_zero`,
    `giniCompSet_smul_subset_of_sInf_mul_inv_pos`,
    `starConvex_zero_giniCompSet_of_sInf_mul_inv_pos`, `giniCompSet_add_quadrant_subset`;
  - assertion (iv): `self_mem_giniCompSet`, `giniCompSet_nonempty`, `isClosed_giniCompSet`;
  - assertion (v): `relComp_giniCompSet_subset`.
* Section 3, Theorem 6: `mem_giniCompSet_iff_forall_sum_giniChi_nonneg`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2408_07658

/-! ### Decreasing chain property in the number of variables -/

private theorem giniMean_mem_of_ordConnected {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0)
    (hIint : I.OrdConnected) {n : ℕ} (hn : 1 ≤ n) (p q : ℝ) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ I) :
    giniMean n p q x ∈ I := by
  have hx_pos : ∀ i, 0 < x i := fun i ↦ hIpos (hx i)
  have hne : (Set.range x).Nonempty := ⟨x ⟨0, hn⟩, ⟨0, hn⟩, rfl⟩
  have hfin : (Set.range x).Finite := Set.finite_range x
  obtain ⟨i₀, hi₀⟩ := hne.csInf_mem hfin
  obtain ⟨i₁, hi₁⟩ := hne.csSup_mem hfin
  have hlo : x i₀ ≤ giniMean n p q x := hi₀ ▸ sInf_range_le_giniMean hn hx_pos
  have hhi : giniMean n p q x ≤ x i₁ := hi₁ ▸ giniMean_le_sSup_range hn hx_pos
  exact hIint.out (hx i₀) (hx i₁) ⟨hlo, hhi⟩

private theorem sum_pad_giniMean_eq {n m : ℕ} (hnm : n ≤ m) {t : ℝ} (ht : 0 < t)
    (x : Fin n → ℝ) {f : ℝ → ℝ} (hf1 : f 1 = 0) :
    (∑ j : Fin m, f ((if hj : j.1 < n then x ⟨j.1, hj⟩ else t) / t)) =
      ∑ i : Fin n, f (x i / t) := by
  let S : Finset (Fin m) := Finset.univ.image (Fin.castLE hnm)
  have hsub :
      (∑ j : Fin m, f ((if hj : j.1 < n then x ⟨j.1, hj⟩ else t) / t)) =
        ∑ j ∈ S, f ((if hj : j.1 < n then x ⟨j.1, hj⟩ else t) / t) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
    have hge : ¬ j.1 < n := by
      intro hjlt
      exact hjS (Finset.mem_image.mpr ⟨⟨j.1, hjlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [dite_eq_right hge, div_self ht.ne', hf1]
  rw [hsub, Finset.sum_image fun a _ b _ hab ↦ Fin.castLE_injective hnm hab]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hilt : (Fin.castLE hnm i).1 < n := i.2
  rw [dite_eq_left hilt]
  rfl

/-- Antitonicity of $\Gamma_n(I)$ in the number of variables: for any order-connected subset
$I \subseteq (0, \infty)$ and $1 \le n \le m$, $\Gamma_m(I) \subseteq \Gamma_n(I)$. -/
theorem giniCompSet_anti {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0) (hIint : I.OrdConnected)
    {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    giniCompSet m I ⊆ giniCompSet n I := by
  intro param hparam
  rw [mem_giniCompSet_iff] at hparam ⊢
  intro x hx
  have hm : 1 ≤ m := hn.trans hnm
  have hx_pos : ∀ i, 0 < x i := fun i ↦ hIpos (hx i)
  let r := param.1.1
  let s := param.1.2
  let p := param.2.1
  let q := param.2.2
  let t := giniMean n r s x
  have ht_pos : 0 < t := giniMean_pos hn hx_pos
  have ht_mem : t ∈ I := giniMean_mem_of_ordConnected hIpos hIint hn r s hx
  let y : Fin m → ℝ := fun j ↦ if hj : j.1 < n then x ⟨j.1, hj⟩ else t
  have hy_mem : ∀ j, y j ∈ I := by
    intro j
    dsimp only [y]
    split_ifs with hj
    · exact hx ⟨j.1, hj⟩
    · exact ht_mem
  have hy_pos : ∀ j, 0 < y j := fun j ↦ hIpos (hy_mem j)
  have hsum_rs_x : 0 = ∑ i, giniChi r s (x i / t) :=
    (eq_giniMean_iff_sum_giniChi_eq_zero hn ht_pos hx_pos).mp rfl
  have hsum_rs_y : 0 = ∑ j, giniChi r s (y j / t) := by
    dsimp only [y]
    rw [sum_pad_giniMean_eq hnm ht_pos x (giniChi_one r s)]
    exact hsum_rs_x
  have ht_eq_m : t = giniMean m r s y :=
    (eq_giniMean_iff_sum_giniChi_eq_zero hm ht_pos hy_pos).mpr hsum_rs_y
  have hle_m : t ≤ giniMean m p q y := ht_eq_m.trans_le (hparam y hy_mem)
  have hsum_pq_y : 0 ≤ ∑ j, giniChi p q (y j / t) :=
    (le_giniMean_iff_sum_giniChi_nonneg hm ht_pos hy_pos).mp hle_m
  have hsum_pq_x : 0 ≤ ∑ i, giniChi p q (x i / t) := by
    dsimp only [y] at hsum_pq_y
    rwa [sum_pad_giniMean_eq hnm ht_pos x (giniChi_one p q)] at hsum_pq_y
  exact (le_giniMean_iff_sum_giniChi_nonneg hn ht_pos hx_pos).mpr hsum_pq_x

/-! ### Dependence of $\Gamma_n(I)$ on the spread ratio $\inf(I \cdot I^{-1})$ -/

private theorem exists_seq_tendsto_mem_strict_bounds {J : Set ℝ}
    (hJpos : J ⊆ Set.Ioi 0) (hJint : J.OrdConnected) (hJnt : J.Nontrivial)
    {x : ℝ} (hx : x ∈ J) :
    ∃ seq : ℕ → ℝ,
      (∀ k, seq k ∈ J ∧ sInf J < seq k ∧ sInf J⁻¹ < (seq k)⁻¹) ∧
        Filter.Tendsto seq Filter.atTop (nhds x) := by
  have hJne : J.Nonempty := hJnt.nonempty
  have hbddBelowJ : BddBelow J := bddBelow_of_subset_Ioi_zero hJpos
  have hx_ge : sInf J ≤ x := csInf_le hbddBelowJ hx
  by_cases hbddJ : BddAbove J
  · obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hJnt
    have hlt_sup : sInf J < sSup J := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact lt_of_le_of_lt (csInf_le hbddBelowJ hu₁) (lt_of_lt_of_le hlt (le_csSup hbddJ hu₂))
      · exact lt_of_le_of_lt (csInf_le hbddBelowJ hu₂) (lt_of_lt_of_le hgt (le_csSup hbddJ hu₁))
    have hx_le : x ≤ sSup J := le_csSup hbddJ hx
    let m : ℝ := (sInf J + sSup J) / 2
    have hm_gt : sInf J < m := by dsimp only [m]; linarith
    have hm_lt : m < sSup J := by dsimp only [m]; linarith
    let θ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let seq : ℕ → ℝ := fun k ↦ (1 - θ k) * x + θ k * m
    refine ⟨seq, fun k ↦ ?_, ?_⟩
    · have hθ_pos : 0 < θ k := by
        dsimp only [θ]; positivity
      have hθ_lt : θ k < 1 := by
        dsimp only [θ]
        rw [div_lt_one (by positivity)]
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have h1θ_pos : 0 < 1 - θ k := sub_pos.mpr hθ_lt
      have hseq_gt : sInf J < seq k := by
        dsimp only [seq]
        nlinarith
      have hseq_lt : seq k < sSup J := by
        dsimp only [seq]
        nlinarith
      obtain ⟨y₁, hy₁, hy₁_lt⟩ := exists_lt_of_csInf_lt hJne hseq_gt
      obtain ⟨y₂, hy₂, hy₂_gt⟩ := exists_lt_of_lt_csSup hJne hseq_lt
      have hseq_mem : seq k ∈ J := hJint.out hy₁ hy₂ ⟨hy₁_lt.le, hy₂_gt.le⟩
      have hseq_pos : 0 < seq k := hJpos hseq_mem
      have hsSup_pos : 0 < sSup J := lt_trans hseq_pos hseq_lt
      have hinv_lt : sInf J⁻¹ < (seq k)⁻¹ := by
        rw [sInf_inv_of_bddAbove hJpos hJne hbddJ]
        exact (inv_lt_inv₀ hsSup_pos hseq_pos).mpr hseq_lt
      exact ⟨hseq_mem, hseq_gt, hinv_lt⟩
    · have hθ_tendsto : Filter.Tendsto θ Filter.atTop (nhds 0) := by
        have hshift : θ = fun k : ℕ ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
          ext k; dsimp only [θ]; push_cast; ring
        rw [hshift]
        exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
      have hlim :
          Filter.Tendsto seq Filter.atTop (nhds ((1 - (0 : ℝ)) * x + (0 : ℝ) * m)) :=
        ((tendsto_const_nhds.sub hθ_tendsto).mul tendsto_const_nhds).add
          (hθ_tendsto.mul tendsto_const_nhds)
      simpa using hlim
  · let seq : ℕ → ℝ := fun k ↦ x + 1 / ((k : ℝ) + 1)
    refine ⟨seq, fun k ↦ ?_, ?_⟩
    · have hδ_pos : 0 < 1 / ((k : ℝ) + 1) := by positivity
      have hseq_gt : sInf J < seq k := by dsimp only [seq]; linarith
      obtain ⟨y₁, hy₁, hy₁_lt⟩ := exists_lt_of_csInf_lt hJne hseq_gt
      obtain ⟨y₂, hy₂, hy₂_gt⟩ := not_bddAbove_iff.mp hbddJ (seq k)
      have hseq_mem : seq k ∈ J := hJint.out hy₁ hy₂ ⟨hy₁_lt.le, hy₂_gt.le⟩
      have hseq_pos : 0 < seq k := hJpos hseq_mem
      have hinv_lt : sInf J⁻¹ < (seq k)⁻¹ := by
        rw [sInf_inv_of_not_bddAbove hJpos hJne hbddJ]
        exact inv_pos.mpr hseq_pos
      exact ⟨hseq_mem, hseq_gt, hinv_lt⟩
    · have hlim :
          Filter.Tendsto seq Filter.atTop (nhds (x + (0 : ℝ))) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using hlim

private theorem exists_pos_scale_mem_of_strict_bounds {I : Set ℝ}
    (hIpos : I ⊆ Set.Ioi 0) (hIne : I.Nonempty) (hIint : I.OrdConnected)
    {n : ℕ} (hn : 1 ≤ n) {y : Fin n → ℝ} (hy_pos : ∀ i, 0 < y i)
    (hstrict : ∀ i j, sInf (I * I⁻¹) < y i * (y j)⁻¹) :
    ∃ t > 0, ∀ i, t * y i ∈ I := by
  have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsInfI_nonneg : 0 ≤ sInf I := le_csInf hIne fun w hw ↦ (hIpos hw).le
  let L : ℝ := Finset.univ.sup' hfin_ne (fun j : Fin n ↦ (y j)⁻¹ * sInf I)
  have hL_nonneg : 0 ≤ L := by
    refine le_trans ?_ (Finset.le_sup' (fun j : Fin n ↦ (y j)⁻¹ * sInf I) (Finset.mem_univ ⟨0, hn⟩))
    exact mul_nonneg (inv_nonneg.mpr (hy_pos ⟨0, hn⟩).le) hsInfI_nonneg
  by_cases hbddI : BddAbove I
  · obtain ⟨w₀, hw₀⟩ := hIne
    have hsSupI_pos : 0 < sSup I := lt_of_lt_of_le (hIpos hw₀) (le_csSup hbddI hw₀)
    let U : ℝ := Finset.univ.inf' hfin_ne (fun i : Fin n ↦ (y i)⁻¹ * sSup I)
    have hLU : L < U := by
      rw [Finset.sup'_lt_iff]
      intro j _
      rw [Finset.lt_inf'_iff]
      intro i _
      have hij := hstrict j i
      rw [sInf_mul_inv_eq_div hIpos ⟨w₀, hw₀⟩ hbddI] at hij
      have hyi := hy_pos i
      have hyj := hy_pos j
      have hmul : y i * sInf I < y j * sSup I := by
        have h1 : sInf I < y j * (y i)⁻¹ * sSup I := (div_lt_iff₀ hsSupI_pos).mp hij
        have h2 := mul_lt_mul_of_pos_left h1 hyi
        have hcancel : y i * (y j * (y i)⁻¹ * sSup I) = y j * sSup I := by
          field_simp
        linarith
      rw [inv_mul_eq_div, inv_mul_eq_div, div_lt_div_iff₀ hyj hyi]
      linarith
    let t : ℝ := (L + U) / 2
    have hLt : L < t := by dsimp only [t]; linarith
    have htU : t < U := by dsimp only [t]; linarith
    have ht_pos : 0 < t := lt_of_le_of_lt hL_nonneg hLt
    refine ⟨t, ht_pos, fun i ↦ ?_⟩
    have hlo_div : (y i)⁻¹ * sInf I < t :=
      lt_of_le_of_lt (Finset.le_sup' (fun j : Fin n ↦ (y j)⁻¹ * sInf I) (Finset.mem_univ i)) hLt
    have hhi_div : t < (y i)⁻¹ * sSup I :=
      lt_of_lt_of_le htU (Finset.inf'_le (fun k : Fin n ↦ (y k)⁻¹ * sSup I) (Finset.mem_univ i))
    have hlo : sInf I < t * y i := by
      have h := mul_lt_mul_of_pos_right hlo_div (hy_pos i)
      have hcancel : (y i)⁻¹ * sInf I * y i = sInf I := by
        have hyne : y i ≠ 0 := (hy_pos i).ne'
        field_simp
      linarith
    have hhi : t * y i < sSup I := by
      have h := mul_lt_mul_of_pos_right hhi_div (hy_pos i)
      have hcancel : (y i)⁻¹ * sSup I * y i = sSup I := by
        have hyne : y i ≠ 0 := (hy_pos i).ne'
        field_simp
      linarith
    obtain ⟨a₁, ha₁, ha₁_lt⟩ := exists_lt_of_csInf_lt ⟨w₀, hw₀⟩ hlo
    obtain ⟨a₂, ha₂, ha₂_gt⟩ := exists_lt_of_lt_csSup ⟨w₀, hw₀⟩ hhi
    exact hIint.out ha₁ ha₂ ⟨ha₁_lt.le, ha₂_gt.le⟩
  · let t : ℝ := L + 1
    have ht_pos : 0 < t := by dsimp only [t]; linarith
    have hLt : L < t := by dsimp only [t]; linarith
    refine ⟨t, ht_pos, fun i ↦ ?_⟩
    have hlo_div : (y i)⁻¹ * sInf I < t :=
      lt_of_le_of_lt (Finset.le_sup' (fun j : Fin n ↦ (y j)⁻¹ * sInf I) (Finset.mem_univ i)) hLt
    have hlo : sInf I < t * y i := by
      have h := mul_lt_mul_of_pos_right hlo_div (hy_pos i)
      have hcancel : (y i)⁻¹ * sInf I * y i = sInf I := by
        have hyne : y i ≠ 0 := (hy_pos i).ne'
        field_simp
      linarith
    obtain ⟨a₁, ha₁, ha₁_lt⟩ := exists_lt_of_csInf_lt hIne hlo
    obtain ⟨a₂, ha₂, ha₂_gt⟩ := not_bddAbove_iff.mp hbddI (t * y i)
    exact hIint.out ha₁ ha₂ ⟨ha₁_lt.le, ha₂_gt.le⟩

/-- Monotonicity of $\Gamma_n(I)$ in the spread ratio: for nonempty order-connected
$I \subseteq (0, \infty)$ and order-connected $J \subseteq (0, \infty)$ with $1 \le n$,
$\inf(I \cdot I^{-1}) \le \inf(J \cdot J^{-1})$ implies $\Gamma_n(I) \subseteq \Gamma_n(J)$. -/
theorem giniCompSet_subset_of_sInf_mul_inv_le {I J : Set ℝ}
    (hIpos : I ⊆ Set.Ioi 0) (hIne : I.Nonempty) (hIint : I.OrdConnected)
    (hJpos : J ⊆ Set.Ioi 0) (hJint : J.OrdConnected) {n : ℕ} (hn : 1 ≤ n)
    (hinf : sInf (I * I⁻¹) ≤ sInf (J * J⁻¹)) :
    giniCompSet n I ⊆ giniCompSet n J := by
  by_cases hJsub : J.Subsingleton
  · rw [giniCompSet_subsingleton hJpos hJsub hn]
    exact Set.subset_univ _
  · have hJnt : J.Nontrivial := Set.not_subsingleton_iff.mp hJsub
    have hJne : J.Nonempty := hJnt.nonempty
    obtain ⟨w₀, hw₀⟩ := hJne
    have hJinv_ne : J⁻¹.Nonempty := ⟨w₀⁻¹, by simpa using hw₀⟩
    have hsInfJ_nonneg : 0 ≤ sInf J := le_csInf ⟨w₀, hw₀⟩ fun w hw ↦ (hJpos hw).le
    intro param hparam
    rw [mem_giniCompSet_iff] at hparam ⊢
    intro x hx
    have hx_pos : ∀ i, 0 < x i := fun i ↦ hJpos (hx i)
    choose seq hseq_mem hseq_tendsto using fun i ↦
      exists_seq_tendsto_mem_strict_bounds hJpos hJint hJnt (hx i)
    let z : ℕ → Fin n → ℝ := fun k i ↦ seq i k
    have hz_tendsto : Filter.Tendsto z Filter.atTop (nhds x) :=
      tendsto_pi_nhds.mpr fun i ↦ hseq_tendsto i
    have hz_pos : ∀ k i, 0 < z k i := fun k i ↦ hJpos (hseq_mem i k).1
    have hz_le : ∀ k,
        giniMean n param.1.1 param.1.2 (z k) ≤ giniMean n param.2.1 param.2.2 (z k) := by
      intro k
      have hstrict : ∀ i j, sInf (I * I⁻¹) < z k i * (z k j)⁻¹ := by
        intro i j
        have hi : sInf J < z k i := (hseq_mem i k).2.1
        have hj : sInf J⁻¹ < (z k j)⁻¹ := (hseq_mem j k).2.2
        have hmul_J : sInf (J * J⁻¹) < z k i * (z k j)⁻¹ := by
          rw [sInf_mul_pos hJpos ⟨w₀, hw₀⟩ (inv_subset_Ioi_zero hJpos) hJinv_ne]
          have h1 : sInf J * sInf J⁻¹ ≤ sInf J * (z k j)⁻¹ :=
            mul_le_mul_of_nonneg_left hj.le hsInfJ_nonneg
          have h2 : sInf J * (z k j)⁻¹ < z k i * (z k j)⁻¹ :=
            mul_lt_mul_of_pos_right hi (inv_pos.mpr (hz_pos k j))
          exact lt_of_le_of_lt h1 h2
        exact lt_of_le_of_lt hinf hmul_J
      obtain ⟨t, ht_pos, ht_mem⟩ :=
        exists_pos_scale_mem_of_strict_bounds hIpos hIne hIint hn (hz_pos k) hstrict
      have hscaled := hparam (fun i ↦ t * z k i) ht_mem
      rw [giniMean_homog hn ht_pos (hz_pos k), giniMean_homog hn ht_pos (hz_pos k)] at hscaled
      exact le_of_mul_le_mul_left hscaled ht_pos
    let U : Set (Fin n → ℝ) := {w : Fin n → ℝ | ∀ i, 0 < w i}
    have hz_nhdsWithin : Filter.Tendsto z Filter.atTop (nhdsWithin x U) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hz_tendsto
        (Filter.Eventually.of_forall fun k ↦ hz_pos k)
    have hcont_lhs :
        Filter.Tendsto (fun k ↦ giniMean n param.1.1 param.1.2 (z k)) Filter.atTop
          (nhds (giniMean n param.1.1 param.1.2 x)) :=
      (continuousOn_giniMean hn param.1.1 param.1.2 x hx_pos).tendsto.comp hz_nhdsWithin
    have hcont_rhs :
        Filter.Tendsto (fun k ↦ giniMean n param.2.1 param.2.2 (z k)) Filter.atTop
          (nhds (giniMean n param.2.1 param.2.2 x)) :=
      (continuousOn_giniMean hn param.2.1 param.2.2 x hx_pos).tendsto.comp hz_nhdsWithin
    exact le_of_tendsto_of_tendsto hcont_lhs hcont_rhs (Filter.Eventually.of_forall hz_le)

/-- Inclusion antitonicity: if $J \subseteq I$, then $\Gamma_n(I) \subseteq \Gamma_n(J)$. -/
theorem giniCompSet_anti_set {I J : Set ℝ} (hJI : J ⊆ I) (n : ℕ) :
    giniCompSet n I ⊆ giniCompSet n J := by
  intro param hparam
  rw [mem_giniCompSet_iff] at hparam ⊢
  exact fun x hx ↦ hparam x fun i ↦ hJI (hx i)

/-- Equality of comparison sets under equal spread ratios: if nonempty order-connected subsets
$I, J \subseteq (0, \infty)$ satisfy $\inf(I \cdot I^{-1}) = \inf(J \cdot J^{-1})$, then
$\Gamma_n(I) = \Gamma_n(J)$ for every $1 \le n$. -/
theorem giniCompSet_eq_of_sInf_mul_inv_eq {I J : Set ℝ}
    (hIpos : I ⊆ Set.Ioi 0) (hIne : I.Nonempty) (hIint : I.OrdConnected)
    (hJpos : J ⊆ Set.Ioi 0) (hJne : J.Nonempty) (hJint : J.OrdConnected)
    {n : ℕ} (hn : 1 ≤ n) (hinf : sInf (I * I⁻¹) = sInf (J * J⁻¹)) :
    giniCompSet n I = giniCompSet n J :=
  Set.Subset.antisymm
    (giniCompSet_subset_of_sInf_mul_inv_le hIpos hIne hIint hJpos hJint hn hinf.le)
    (giniCompSet_subset_of_sInf_mul_inv_le hJpos hJne hJint hIpos hIint hn hinf.ge)

/-- Positive dilation invariance $\Gamma_n(t \cdot I) = \Gamma_n(I)$ for $I \subseteq (0, \infty)$,
$1 \le n$, and $t > 0$. -/
theorem giniCompSet_smul {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) :
    giniCompSet n (t • I) = giniCompSet n I := by
  ext param
  rw [mem_giniCompSet_iff, mem_giniCompSet_iff]
  constructor
  · intro h x hx
    have hx_pos : ∀ i, 0 < x i := fun i ↦ hIpos (hx i)
    have hscaled := h (fun i ↦ t * x i) fun i ↦ ⟨x i, hx i, rfl⟩
    rw [giniMean_homog hn ht hx_pos, giniMean_homog hn ht hx_pos] at hscaled
    exact le_of_mul_le_mul_left hscaled ht
  · intro h y hy
    have hinv_mem : ∀ i, t⁻¹ * y i ∈ I := by
      intro i
      rcases hy i with ⟨x, hx, hx_eq⟩
      change t * x = y i at hx_eq
      rw [← hx_eq, inv_mul_cancel_left₀ ht.ne']
      exact hx
    have hinv_pos : ∀ i, 0 < t⁻¹ * y i := fun i ↦ hIpos (hinv_mem i)
    have hy_eq : y = fun i ↦ t * (t⁻¹ * y i) :=
      funext fun i ↦ (mul_inv_cancel_left₀ ht.ne' (y i)).symm
    rw [hy_eq, giniMean_homog hn ht hinv_pos, giniMean_homog hn ht hinv_pos]
    exact mul_le_mul_of_nonneg_left (h (fun i ↦ t⁻¹ * y i) hinv_mem) ht.le

/-- Inversion invariance $\Gamma_n(I^{-1}) = \Gamma_n(I)$ for any nonempty order-connected subset
$I \subseteq (0, \infty)$ and $1 \le n$. -/
theorem giniCompSet_inv {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0) (hIne : I.Nonempty)
    (hIint : I.OrdConnected) {n : ℕ} (hn : 1 ≤ n) :
    giniCompSet n I⁻¹ = giniCompSet n I := by
  obtain ⟨x₀, hx₀⟩ := hIne
  have hinv_ne : I⁻¹.Nonempty := ⟨x₀⁻¹, by simpa using hx₀⟩
  have hinf : sInf (I⁻¹ * (I⁻¹)⁻¹) = sInf (I * I⁻¹) := by
    rw [inv_inv, mul_comm]
  exact giniCompSet_eq_of_sInf_mul_inv_eq (inv_subset_Ioi_zero hIpos) hinv_ne
    (ordConnected_inv hIpos hIint) hIpos ⟨x₀, hx₀⟩ hIint hn hinf

/-- Canonical reduction to $(0, \infty)$: if a nonempty order-connected subset
$I \subseteq (0, \infty)$ satisfies $\inf(I \cdot I^{-1}) = 0$, then
$\Gamma_n(I) = \Gamma_n((0, \infty))$ for every $1 \le n$. -/
theorem giniCompSet_eq_Ioi_of_sInf_mul_inv_eq_zero {I : Set ℝ}
    (hIpos : I ⊆ Set.Ioi 0) (hIne : I.Nonempty) (hIint : I.OrdConnected)
    {n : ℕ} (hn : 1 ≤ n) (h0 : sInf (I * I⁻¹) = 0) :
    giniCompSet n I = giniCompSet n (Set.Ioi 0) := by
  have hJne : (Set.Ioi (0 : ℝ)).Nonempty := ⟨1, zero_lt_one⟩
  have hunbdd : ¬ BddAbove (Set.Ioi (0 : ℝ)) := by
    rintro ⟨M, hM⟩
    have hgt : 0 < max M 0 + 1 := by positivity
    have hle : max M 0 + 1 ≤ M := hM hgt
    linarith [le_max_left M 0]
  have hJ0 : sInf (Set.Ioi (0 : ℝ) * (Set.Ioi (0 : ℝ))⁻¹) = 0 :=
    (sInf_mul_inv_eq_zero_iff Set.Subset.rfl hJne).mpr (Or.inr hunbdd)
  exact giniCompSet_eq_of_sInf_mul_inv_eq hIpos hIne hIint Set.Subset.rfl hJne
    Set.ordConnected_Ioi hn (h0.trans hJ0.symm)

/-- Canonical reduction to $[\inf I, \sup I]$: for an order-connected bounded-above subset
$I \subseteq (0, \infty)$ with $0 < \inf I \le \sup I$ and $1 \le n$,
$\Gamma_n(I) = \Gamma_n([\inf I, \sup I])$. -/
theorem giniCompSet_eq_Icc_of_bddAbove_sInf_pos {I : Set ℝ}
    (hIpos : I ⊆ Set.Ioi 0) (hIint : I.OrdConnected) (hbdd : BddAbove I)
    (ha : 0 < sInf I) (hab : sInf I ≤ sSup I) {n : ℕ} (hn : 1 ≤ n) :
    giniCompSet n I = giniCompSet n (Set.Icc (sInf I) (sSup I)) := by
  have hIne : I.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at ha
  let J : Set ℝ := Set.Icc (sInf I) (sSup I)
  have hJpos : J ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le ha hx.1
  have hJne : J.Nonempty := Set.nonempty_Icc.mpr hab
  have hinf : sInf (I * I⁻¹) = sInf (J * J⁻¹) := by
    rw [sInf_mul_inv_eq_div hIpos hIne hbdd, sInf_mul_inv_eq_div hJpos hJne bddAbove_Icc,
      csInf_Icc hab, csSup_Icc hab]
  exact giniCompSet_eq_of_sInf_mul_inv_eq hIpos hIne hIint hJpos hJne Set.ordConnected_Icc hn hinf

/-! ### Power scaling and parameter negation-reversal symmetry -/

/-- Power-scaling identity $\Gamma_n(I^t) = t^{-1} \Gamma_n(I)$ for $I \subseteq (0, \infty)$,
$1 \le n$, and $t > 0$. -/
theorem giniCompSet_intervalRpow {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) :
    giniCompSet n (intervalRpow I t) = t⁻¹ • giniCompSet n I := by
  ext param
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero ht.ne'), inv_inv,
    mem_giniCompSet_iff, mem_giniCompSet_iff]
  constructor
  · intro h u hu
    have hu_pos : ∀ i, 0 < u i := fun i ↦ hIpos (hu i)
    have hut_mem : ∀ i, u i ^ t ∈ intervalRpow I t :=
      fun i ↦ mem_intervalRpow_iff.mpr ⟨u i, hu i, rfl⟩
    have hut_pos : ∀ i, 0 < u i ^ t := fun i ↦ Real.rpow_pos_of_pos (hu_pos i) t
    have hle := h (fun i ↦ u i ^ t) hut_mem
    have hrpow := Real.rpow_le_rpow (giniMean_pos hn hut_pos).le hle (one_div_pos.mpr ht).le
    change giniMean n (t * param.1.1) (t * param.1.2) u ≤
      giniMean n (t * param.2.1) (t * param.2.2) u
    rwa [giniMean_mul_params hn ht.ne' hu_pos, giniMean_mul_params hn ht.ne' hu_pos]
  · intro h x hx
    have hx_pos : ∀ i, 0 < x i := fun i ↦ intervalRpow_subset_Ioi_zero hIpos t (hx i)
    let u : Fin n → ℝ := fun i ↦ x i ^ (1 / t)
    have hu_mem : ∀ i, u i ∈ I := by
      intro i
      obtain ⟨y, hy, hy_eq⟩ := mem_intervalRpow_iff.mp (hx i)
      have hy_pos : 0 < y := hIpos hy
      dsimp only [u]
      rw [← hy_eq, ← Real.rpow_mul hy_pos.le, mul_one_div_cancel ht.ne', Real.rpow_one]
      exact hy
    have hu_pos : ∀ i, 0 < u i := fun i ↦ hIpos (hu_mem i)
    have hut_eq : (fun i ↦ u i ^ t) = x := by
      ext i
      dsimp only [u]
      rw [← Real.rpow_mul (hx_pos i).le, one_div_mul_cancel ht.ne', Real.rpow_one]
    have hle : giniMean n (t * param.1.1) (t * param.1.2) u ≤
        giniMean n (t * param.2.1) (t * param.2.2) u := h u hu_mem
    rw [giniMean_mul_params hn ht.ne' hu_pos, giniMean_mul_params hn ht.ne' hu_pos,
      hut_eq] at hle
    have hrpow := Real.rpow_le_rpow
      (Real.rpow_pos_of_pos (giniMean_pos hn hx_pos) _).le hle ht.le
    rwa [← Real.rpow_mul (giniMean_pos hn hx_pos).le,
      ← Real.rpow_mul (giniMean_pos hn hx_pos).le,
      one_div_mul_cancel ht.ne', Real.rpow_one, Real.rpow_one] at hrpow

/-- Parameter negation-transpose equivalence: for any nonempty order-connected subset
$I \subseteq (0, \infty)$ and $1 \le n$, $((-p, -q), (-r, -s)) \in \Gamma_n(I)$ holds if and only
if $((r, s), (p, q)) \in \Gamma_n(I)$. -/
theorem neg_swap_mem_giniCompSet_iff {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0) (hIne : I.Nonempty)
    (hIint : I.OrdConnected) {n : ℕ} (hn : 1 ≤ n) {r s p q : ℝ} :
    ((-p, -q), (-r, -s)) ∈ giniCompSet n I ↔ ((r, s), (p, q)) ∈ giniCompSet n I := by
  conv_lhs => rw [← giniCompSet_inv hIpos hIne hIint hn]
  rw [mem_giniCompSet_iff, mem_giniCompSet_iff]
  have hneg1 : (-1 : ℝ) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hmean_neg : ∀ (a b : ℝ) (u : Fin n → ℝ), (∀ i, 0 < u i) →
      giniMean n (-a) (-b) u = (giniMean n a b (fun i ↦ (u i)⁻¹))⁻¹ := by
    intro a b u hu_pos
    have h1 := giniMean_mul_params hn hneg1 hu_pos (p := a) (q := b)
    simp only [neg_one_mul, div_neg, div_one] at h1
    have hu_rpow : (fun i ↦ u i ^ (-1 : ℝ)) = fun i ↦ (u i)⁻¹ :=
      funext fun i ↦ Real.rpow_neg_one (u i)
    rw [h1, hu_rpow, Real.rpow_neg_one]
  constructor
  · intro h x hx
    have hx_pos : ∀ i, 0 < x i := fun i ↦ hIpos (hx i)
    let u : Fin n → ℝ := fun i ↦ (x i)⁻¹
    have hu_mem : ∀ i, u i ∈ I⁻¹ := fun i ↦ by
      change ((x i)⁻¹)⁻¹ ∈ I
      simpa using hx i
    have hu_pos : ∀ i, 0 < u i := fun i ↦ inv_pos.mpr (hx_pos i)
    have hle := h u hu_mem
    rw [hmean_neg p q u hu_pos, hmean_neg r s u hu_pos] at hle
    have hu_inv : (fun i ↦ (u i)⁻¹) = x := funext fun i ↦ inv_inv (x i)
    rw [hu_inv] at hle
    exact (inv_le_inv₀ (giniMean_pos hn hx_pos) (giniMean_pos hn hx_pos)).mp hle
  · intro h u hu
    have hu_pos : ∀ i, 0 < u i := fun i ↦ inv_subset_Ioi_zero hIpos (hu i)
    have hinv_mem : ∀ i, (u i)⁻¹ ∈ I := fun i ↦ hu i
    have hinv_pos : ∀ i, 0 < (u i)⁻¹ := fun i ↦ hIpos (hinv_mem i)
    rw [hmean_neg p q u hu_pos, hmean_neg r s u hu_pos]
    exact (inv_le_inv₀ (giniMean_pos hn hinv_pos) (giniMean_pos hn hinv_pos)).mpr
      (h (fun i ↦ (u i)⁻¹) hinv_mem)

/-- Negation-reversal fixed-point identity
$\Gamma_n(I) = \{((r, s), (p, q)) \mid ((-p, -q), (-r, -s)) \in \Gamma_n(I)\}$ for nonempty
order-connected $I \subseteq (0, \infty)$ and $1 \le n$. -/
theorem giniCompSet_eq_neg_swap {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0) (hIne : I.Nonempty)
    (hIint : I.OrdConnected) {n : ℕ} (hn : 1 ≤ n) :
    giniCompSet n I =
      { param | ((-param.2.1, -param.2.2), (-param.1.1, -param.1.2)) ∈ giniCompSet n I } := by
  ext ⟨⟨r, s⟩, ⟨p, q⟩⟩
  exact (neg_swap_mem_giniCompSet_iff hIpos hIne hIint hn).symm

/-- Image form of negation-reversal symmetry
$\Gamma_n(I) = \{((-p, -q), (-r, -s)) \mid ((r, s), (p, q)) \in \Gamma_n(I)\}$ for nonempty
order-connected $I \subseteq (0, \infty)$ and $1 \le n$. -/
theorem giniCompSet_eq_image_neg_swap {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0) (hIne : I.Nonempty)
    (hIint : I.OrdConnected) {n : ℕ} (hn : 1 ≤ n) :
    giniCompSet n I =
      { ((-param.2.1, -param.2.2), (-param.1.1, -param.1.2)) | param ∈ giniCompSet n I } := by
  ext ⟨⟨r, s⟩, ⟨p, q⟩⟩
  constructor
  · intro h
    refine ⟨((-p, -q), (-r, -s)),
      (neg_swap_mem_giniCompSet_iff hIpos hIne hIint hn).mpr h, ?_⟩
    simp
  · rintro ⟨⟨⟨r', s'⟩, ⟨p', q'⟩⟩, hmem, hpair⟩
    rcases Prod.mk.inj hpair with ⟨h1, h2⟩
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact (neg_swap_mem_giniCompSet_iff hIpos hIne hIint hn).mpr hmem

/-! ### Cone property, star-convexity at the origin, and quadrant recession -/

/-- Cone scaling equality: when $\inf(I \cdot I^{-1}) = 0$ on a nonempty order-connected subset
$I \subseteq (0, \infty)$ with $1 \le n$, $t \cdot \Gamma_n(I) = \Gamma_n(I)$ for every
$t > 0$. -/
theorem giniCompSet_smul_eq_of_sInf_mul_inv_eq_zero {I : Set ℝ}
    (hIpos : I ⊆ Set.Ioi 0) (hIne : I.Nonempty) (hIint : I.OrdConnected)
    {n : ℕ} (hn : 1 ≤ n) (h0 : sInf (I * I⁻¹) = 0) {t : ℝ} (ht : 0 < t) :
    t • giniCompSet n I = giniCompSet n I := by
  let τ : ℝ := t⁻¹
  have hτ : 0 < τ := inv_pos.mpr ht
  have hsmul : t • giniCompSet n I = giniCompSet n (intervalRpow I τ) := by
    rw [giniCompSet_intervalRpow hIpos hn hτ, inv_inv]
  rw [hsmul]
  obtain ⟨x₀, hx₀⟩ := hIne
  have hmul_ne : (I * I⁻¹).Nonempty := ⟨x₀ * x₀⁻¹, x₀, hx₀, x₀⁻¹, by simpa using hx₀, rfl⟩
  have hmul_pos : I * I⁻¹ ⊆ Set.Ioi 0 := mul_subset_Ioi_zero hIpos (inv_subset_Ioi_zero hIpos)
  have hinf_eq :
      sInf (intervalRpow I τ * (intervalRpow I τ)⁻¹) = sInf (I * I⁻¹) := by
    rw [intervalRpow_mul_inv hIpos hτ, sInf_intervalRpow_pos hmul_pos hmul_ne hτ,
      h0, Real.zero_rpow hτ.ne']
  have hrpow_ne : (intervalRpow I τ).Nonempty :=
    ⟨x₀ ^ τ, mem_intervalRpow_iff.mpr ⟨x₀, hx₀, rfl⟩⟩
  exact giniCompSet_eq_of_sInf_mul_inv_eq (intervalRpow_subset_Ioi_zero hIpos τ)
    hrpow_ne (ordConnected_intervalRpow hIpos hIint hτ.ne')
    hIpos ⟨x₀, hx₀⟩ hIint hn hinf_eq

/-- Cone scaling inclusion: when $\inf(I \cdot I^{-1}) = 0$ on a nonempty order-connected subset
$I \subseteq (0, \infty)$ with $1 \le n$, $t \cdot \Gamma_n(I) \subseteq \Gamma_n(I)$ for every
$t > 0$. -/
theorem giniCompSet_smul_subset_of_sInf_mul_inv_eq_zero {I : Set ℝ}
    (hIpos : I ⊆ Set.Ioi 0) (hIne : I.Nonempty) (hIint : I.OrdConnected)
    {n : ℕ} (hn : 1 ≤ n) (h0 : sInf (I * I⁻¹) = 0) {t : ℝ} (ht : 0 < t) :
    t • giniCompSet n I ⊆ giniCompSet n I :=
  (giniCompSet_smul_eq_of_sInf_mul_inv_eq_zero hIpos hIne hIint hn h0 ht).subset

/-- Contraction stability on $[0, 1]$: when $\inf(I \cdot I^{-1}) > 0$ on an order-connected subset
$I \subseteq (0, \infty)$ with $1 \le n$, $t \cdot \Gamma_n(I) \subseteq \Gamma_n(I)$ for every
$t \in [0, 1]$. -/
theorem giniCompSet_smul_subset_of_sInf_mul_inv_pos {I : Set ℝ}
    (hIpos : I ⊆ Set.Ioi 0) (hIint : I.OrdConnected) {n : ℕ} (hn : 1 ≤ n)
    (hpos : 0 < sInf (I * I⁻¹)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • giniCompSet n I ⊆ giniCompSet n I := by
  have hIne : I.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hpos
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rintro _ ⟨param, _, rfl⟩
    change (0 : ℝ) • param ∈ giniCompSet n I
    rw [zero_smul, mem_giniCompSet_iff]
    exact fun _ _ ↦ le_rfl
  · obtain ⟨x₀, hx₀⟩ := hIne
    have hmul_ne : (I * I⁻¹).Nonempty := ⟨x₀ * x₀⁻¹, x₀, hx₀, x₀⁻¹, by simpa using hx₀, rfl⟩
    have hmul_pos : I * I⁻¹ ⊆ Set.Ioi 0 := mul_subset_Ioi_zero hIpos (inv_subset_Ioi_zero hIpos)
    have hle1 : sInf (I * I⁻¹) ≤ 1 := sInf_mul_inv_le_one hIpos ⟨x₀, hx₀⟩
    have hinf_le :
        sInf (I * I⁻¹) ≤ sInf (intervalRpow I t * (intervalRpow I t)⁻¹) := by
      rw [intervalRpow_mul_inv hIpos ht_pos, sInf_intervalRpow_pos hmul_pos hmul_ne ht_pos]
      have hpow := Real.rpow_le_rpow_of_exponent_ge hpos hle1 ht.2
      rwa [Real.rpow_one] at hpow
    have hsub : giniCompSet n I ⊆ t⁻¹ • giniCompSet n I := by
      rw [← giniCompSet_intervalRpow hIpos hn ht_pos]
      exact giniCompSet_subset_of_sInf_mul_inv_le hIpos ⟨x₀, hx₀⟩ hIint
        (intervalRpow_subset_Ioi_zero hIpos t)
        (ordConnected_intervalRpow hIpos hIint ht_pos.ne') hn hinf_le
    intro w hw
    rcases hw with ⟨param, hparam, rfl⟩
    obtain ⟨q, hq, hparam_eq⟩ := hsub hparam
    change t • param ∈ giniCompSet n I
    change t⁻¹ • q = param at hparam_eq
    rw [← hparam_eq, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
    exact hq

/-- Star-convexity of $\Gamma_n(I)$ with respect to $((0, 0), (0, 0))$ whenever
$I \subseteq (0, \infty)$ is order-connected, $1 \le n$, and $\inf(I \cdot I^{-1}) > 0$. -/
theorem starConvex_zero_giniCompSet_of_sInf_mul_inv_pos {I : Set ℝ}
    (hIpos : I ⊆ Set.Ioi 0) (hIint : I.OrdConnected) {n : ℕ} (hn : 1 ≤ n)
    (hpos : 0 < sInf (I * I⁻¹)) :
    StarConvex ℝ 0 (giniCompSet n I) := by
  intro y hy a b ha hb hab
  rw [smul_zero, zero_add]
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  exact giniCompSet_smul_subset_of_sInf_mul_inv_pos hIpos hIint hn hpos hb_mem ⟨y, hy, rfl⟩

/-- Recession of $\Gamma_n(I)$ along the orthant $(-\infty, 0]^2 \times [0, \infty)^2$ for
$I \subseteq (0, \infty)$ and $1 \le n$. -/
theorem giniCompSet_add_quadrant_subset {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0)
    {n : ℕ} (hn : 1 ≤ n) :
    giniCompSet n I +
      (Set.Iic (0 : ℝ) ×ˢ Set.Iic (0 : ℝ)) ×ˢ (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ⊆
      giniCompSet n I := by
  rintro _ ⟨param, hparam, δ, hδ, rfl⟩
  rw [mem_giniCompSet_iff] at hparam ⊢
  intro x hx
  have hx_pos : ∀ i, 0 < x i := fun i ↦ hIpos (hx i)
  have hdr : δ.1.1 ≤ 0 := hδ.1.1
  have hds : δ.1.2 ≤ 0 := hδ.1.2
  have hdp : 0 ≤ δ.2.1 := hδ.2.1
  have hdq : 0 ≤ δ.2.2 := hδ.2.2
  have h1 : giniMean n (param + δ).1.1 (param + δ).1.2 x ≤
      giniMean n param.1.1 param.1.2 x :=
    giniMean_mono_params hn (add_le_of_nonpos_right hdr) (add_le_of_nonpos_right hds) hx_pos
  have h2 : giniMean n param.1.1 param.1.2 x ≤ giniMean n param.2.1 param.2.2 x := hparam x hx
  have h3 : giniMean n param.2.1 param.2.2 x ≤
      giniMean n (param + δ).2.1 (param + δ).2.2 x :=
    giniMean_mono_params hn (le_add_of_nonneg_right hdp) (le_add_of_nonneg_right hdq) hx_pos
  exact (h1.trans h2).trans h3

/-! ### Nonemptiness, closedness, and relational composition -/

/-- Reflexivity of $\Gamma_n(I)$: every diagonal pair $((p, q), (p, q))$ belongs to
$\Gamma_n(I)$. -/
theorem self_mem_giniCompSet (n : ℕ) (I : Set ℝ) (pq : ℝ × ℝ) :
    (pq, pq) ∈ giniCompSet n I :=
  mem_giniCompSet_iff.mpr fun _ _ ↦ le_rfl

/-- Nonemptiness of the comparison relation $\Gamma_n(I)$ for every $n \in \mathbb{N}$ and
$I \subseteq \mathbb{R}$. -/
theorem giniCompSet_nonempty (n : ℕ) (I : Set ℝ) : (giniCompSet n I).Nonempty :=
  ⟨((0, 0), (0, 0)), self_mem_giniCompSet n I (0, 0)⟩

/-- Topological closedness of $\Gamma_n(I)$ in $\mathbb{R}^2 \times \mathbb{R}^2$ for any
$I \subseteq (0, \infty)$ and $1 \le n$. -/
theorem isClosed_giniCompSet {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0) {n : ℕ} (hn : 1 ≤ n) :
    IsClosed (giniCompSet n I) := by
  have heq : giniCompSet n I =
      ⋂ (x : Fin n → ℝ) (_ : ∀ i, x i ∈ I),
        { param : (ℝ × ℝ) × (ℝ × ℝ) |
          giniMean n param.1.1 param.1.2 x ≤ giniMean n param.2.1 param.2.2 x } := by
    ext param
    simp [mem_giniCompSet_iff]
  rw [heq]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun hx ↦ ?_
  have hx_pos : ∀ i, 0 < x i := fun i ↦ hIpos (hx i)
  exact isClosed_le
    ((continuous_giniMean_params hn hx_pos).comp continuous_fst)
    ((continuous_giniMean_params hn hx_pos).comp continuous_snd)

/-- Relational composition inclusion
$\Gamma_n(I) \circ \Gamma_m(I) \subseteq \Gamma_{\min(n, m)}(I)$ for order-connected
$I \subseteq (0, \infty)$ and $1 \le n, m$. -/
theorem relComp_giniCompSet_subset {I : Set ℝ} (hIpos : I ⊆ Set.Ioi 0) (hIint : I.OrdConnected)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    relComp (giniCompSet n I) (giniCompSet m I) ⊆ giniCompSet (min n m) I := by
  let k := min n m
  have hk : 1 ≤ k := le_min hn hm
  have hsub_n : giniCompSet n I ⊆ giniCompSet k I :=
    giniCompSet_anti hIpos hIint hk (min_le_left n m)
  have hsub_m : giniCompSet m I ⊆ giniCompSet k I :=
    giniCompSet_anti hIpos hIint hk (min_le_right n m)
  intro param hparam
  obtain ⟨uv, h1, h2⟩ := mem_relComp_iff.mp hparam
  have h1k := mem_giniCompSet_iff.mp (hsub_n h1)
  have h2k := mem_giniCompSet_iff.mp (hsub_m h2)
  exact mem_giniCompSet_iff.mpr fun x hx ↦ (h1k x hx).trans (h2k x hx)

/-! ### Characterization via conditional extremum problem -/

/-- Characterization of $((r, s), (p, q)) \in \Gamma_n(I)$ for nonempty order-connected
$I \subseteq (0, \infty)$ and $1 \le n$: membership holds if and only if
$0 \le \sum_i \chi_{p,q}(u_i)$ for all $u_1, \dots, u_n > 0$ satisfying
$\sum_i \chi_{r,s}(u_i) = 0$ and $\max_i u_i \cdot \inf(I \cdot I^{-1}) \le \min_i u_i$. -/
theorem mem_giniCompSet_iff_forall_sum_giniChi_nonneg {I : Set ℝ}
    (hIpos : I ⊆ Set.Ioi 0) (hIne : I.Nonempty) (hIint : I.OrdConnected)
    {n : ℕ} (hn : 1 ≤ n) (r s p q : ℝ) :
    ((r, s), (p, q)) ∈ giniCompSet n I ↔
      ∀ u : Fin n → ℝ, (∀ i, 0 < u i) →
        ∑ i, giniChi r s (u i) = 0 →
        sSup (Set.range u) * sInf (I * I⁻¹) ≤ sInf (Set.range u) →
        0 ≤ ∑ i, giniChi p q (u i) := by
  constructor
  · intro hmem u hu hsum0 hspread
    have hdiv1 : ∀ (a b : ℝ), (∑ i, giniChi a b (u i / 1)) = ∑ i, giniChi a b (u i) :=
      fun a b ↦ Finset.sum_congr rfl fun i _ ↦ by rw [div_one]
    have hGrs_one : 1 = giniMean n r s u := by
      rw [eq_giniMean_iff_sum_giniChi_eq_zero hn zero_lt_one hu, hdiv1]
      exact hsum0.symm
    suffices hle : giniMean n r s u ≤ giniMean n p q u by
      have h1le : 1 ≤ giniMean n p q u := hGrs_one.trans_le hle
      rw [le_giniMean_iff_sum_giniChi_nonneg hn zero_lt_one hu, hdiv1] at h1le
      exact h1le
    rcases eq_or_lt_of_le (sInf_mul_inv_nonneg hIpos hIne) with h0 | hpos
    · have hmem_Ioi : ((r, s), (p, q)) ∈ giniCompSet n (Set.Ioi 0) := by
        rwa [← giniCompSet_eq_Ioi_of_sInf_mul_inv_eq_zero hIpos hIne hIint hn h0.symm]
      exact mem_giniCompSet_iff.mp hmem_Ioi u hu
    · have hsInf_nonneg : 0 ≤ sInf I := le_csInf hIne fun w hw ↦ (hIpos hw).le
      have hnot_zero_or_unbdd : ¬ (sInf I = 0 ∨ ¬ BddAbove I) :=
        fun hor ↦ hpos.ne' ((sInf_mul_inv_eq_zero_iff hIpos hIne).mpr hor)
      have ha : 0 < sInf I :=
        lt_of_le_of_ne hsInf_nonneg fun h0I ↦ hnot_zero_or_unbdd (Or.inl h0I.symm)
      have hbdd : BddAbove I := by
        by_contra hunbdd
        exact hnot_zero_or_unbdd (Or.inr hunbdd)
      have hab : sInf I ≤ sSup I := by
        obtain ⟨w₀, hw₀⟩ := hIne
        exact (csInf_le (bddBelow_of_subset_Ioi_zero hIpos) hw₀).trans (le_csSup hbdd hw₀)
      have hb : 0 < sSup I := lt_of_lt_of_le ha hab
      have hmem_Icc : ((r, s), (p, q)) ∈ giniCompSet n (Set.Icc (sInf I) (sSup I)) := by
        rwa [← giniCompSet_eq_Icc_of_bddAbove_sInf_pos hIpos hIint hbdd ha hab hn]
      have hfin_u : (Set.range u).Finite := Set.finite_range u
      have hfin_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      let L : ℝ := Finset.univ.sup' hfin_ne (fun j : Fin n ↦ (u j)⁻¹ * sInf I)
      let U : ℝ := Finset.univ.inf' hfin_ne (fun i : Fin n ↦ (u i)⁻¹ * sSup I)
      have hLU : L ≤ U := by
        rw [Finset.sup'_le_iff]
        intro j _
        rw [Finset.le_inf'_iff]
        intro i _
        have hui_le : u i ≤ sSup (Set.range u) := le_csSup hfin_u.bddAbove ⟨i, rfl⟩
        have huj_ge : sInf (Set.range u) ≤ u j := csInf_le hfin_u.bddBelow ⟨j, rfl⟩
        have hij : u i * sInf (I * I⁻¹) ≤ u j :=
          (mul_le_mul_of_nonneg_right hui_le hpos.le).trans (hspread.trans huj_ge)
        rw [sInf_mul_inv_eq_div hIpos hIne hbdd] at hij
        have hmul : u i * sInf I ≤ u j * sSup I := by
          have h1 : u i * sInf I / sSup I ≤ u j := by
            rwa [mul_div_assoc]
          exact (div_le_iff₀ hb).mp h1
        rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ (hu j) (hu i)]
        linarith
      have hL_pos : 0 < L := by
        refine lt_of_lt_of_le ?_
          (Finset.le_sup' (fun j : Fin n ↦ (u j)⁻¹ * sInf I) (Finset.mem_univ ⟨0, hn⟩))
        exact mul_pos (inv_pos.mpr (hu ⟨0, hn⟩)) ha
      have hscale_mem : ∀ i, L * u i ∈ Set.Icc (sInf I) (sSup I) := by
        intro i
        have hlo_div : (u i)⁻¹ * sInf I ≤ L :=
          Finset.le_sup' (fun j : Fin n ↦ (u j)⁻¹ * sInf I) (Finset.mem_univ i)
        have hhi_div : L ≤ (u i)⁻¹ * sSup I :=
          hLU.trans (Finset.inf'_le (fun k : Fin n ↦ (u k)⁻¹ * sSup I) (Finset.mem_univ i))
        have huine : u i ≠ 0 := (hu i).ne'
        constructor
        · have h := mul_le_mul_of_nonneg_right hlo_div (hu i).le
          have hcancel : (u i)⁻¹ * sInf I * u i = sInf I := by field_simp
          linarith
        · have h := mul_le_mul_of_nonneg_right hhi_div (hu i).le
          have hcancel : (u i)⁻¹ * sSup I * u i = sSup I := by field_simp
          linarith
      have hscaled := mem_giniCompSet_iff.mp hmem_Icc (fun i ↦ L * u i) hscale_mem
      rw [giniMean_homog hn hL_pos hu, giniMean_homog hn hL_pos hu] at hscaled
      exact le_of_mul_le_mul_left hscaled hL_pos
  · intro hcond
    rw [mem_giniCompSet_iff]
    intro x hx
    have hx_pos : ∀ i, 0 < x i := fun i ↦ hIpos (hx i)
    let t := giniMean n r s x
    have ht_pos : 0 < t := giniMean_pos hn hx_pos
    let u : Fin n → ℝ := fun i ↦ x i / t
    have hu_pos : ∀ i, 0 < u i := fun i ↦ div_pos (hx_pos i) ht_pos
    have hsum0 : ∑ i, giniChi r s (u i) = 0 :=
      ((eq_giniMean_iff_sum_giniChi_eq_zero hn ht_pos hx_pos).mp rfl).symm
    have hne_u : (Set.range u).Nonempty := ⟨u ⟨0, hn⟩, ⟨0, hn⟩, rfl⟩
    have hfin_u : (Set.range u).Finite := Set.finite_range u
    obtain ⟨i₀, hi₀⟩ := hne_u.csInf_mem hfin_u
    obtain ⟨i₁, hi₁⟩ := hne_u.csSup_mem hfin_u
    have hspread : sSup (Set.range u) * sInf (I * I⁻¹) ≤ sInf (Set.range u) := by
      rw [← hi₁, ← hi₀]
      dsimp only [u]
      have hprod_mem : x i₀ * (x i₁)⁻¹ ∈ I * I⁻¹ :=
        ⟨x i₀, hx i₀, (x i₁)⁻¹, by simpa using hx i₁, rfl⟩
      have hinf_le : sInf (I * I⁻¹) ≤ x i₀ * (x i₁)⁻¹ :=
        csInf_le
          (bddBelow_of_subset_Ioi_zero (mul_subset_Ioi_zero hIpos (inv_subset_Ioi_zero hIpos)))
          hprod_mem
      have hmul := mul_le_mul_of_nonneg_left hinf_le (div_pos (hx_pos i₁) ht_pos).le
      have hcancel : x i₁ / t * (x i₀ * (x i₁)⁻¹) = x i₀ / t := by
        have hx₁_ne : x i₁ ≠ 0 := (hx_pos i₁).ne'
        have ht_ne : t ≠ 0 := ht_pos.ne'
        field_simp
      rwa [hcancel] at hmul
    have hnonneg : 0 ≤ ∑ i, giniChi p q (x i / t) := hcond u hu_pos hsum0 hspread
    exact (le_giniMean_iff_sum_giniChi_nonneg hn ht_pos hx_pos).mpr hnonneg

end Papers.arxiv_2408_07658
