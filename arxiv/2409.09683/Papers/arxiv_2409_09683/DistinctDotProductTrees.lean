module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Autry, Slade Gunter, Christopher
   Housholder, and Steven Senger, "Bounds on distinct and repeated dot product trees",
   arXiv:2409.09683 (2024), https://arxiv.org/abs/2409.09683. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2409_09683.Defs

import Papers.arxiv_2409_09683.PinnedDotProductTrees
import Papers.arxiv_2409_09683.TreeDecomposition
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Distinct Dot-Product Trees in the Plane

Formalizes Theorem 1.1 of `arXiv:2409.09683` (`dpTree3arxiv.tex`,
lines 81–83 and 253–260): for any finite tree `T` on `k` edges and any sufficiently large finite
planar point set `E ⊆ ℝ²`, there are `Ω(|E|^(2k/3))` distinct `k`-tuples of dot-product edge
weights realized by isomorphic copies of `T` in `E`.

## Main declarations

- `exists_card_realizedDotProductWeights_ge`: Theorem 1.1.

## Source correspondence

Corresponds to `dpTree3arxiv.tex` (`arXiv:2409.09683`):
- Theorem 1.1 (`\label{main1}`, lines 81–83; proof on lines 253–260):
  `exists_card_realizedDotProductWeights_ge`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_09683

open AffineSubspace SimpleGraph
open scoped InnerProductSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

section DistinctDotProductTreesTheorem

private lemma rpow_two_thirds_gt_of_cube_lt {x n : ℝ}
    (hn : 0 < n) (hlt : x ^ (3 : ℕ) < n ^ (2 : ℕ)) :
    x < n ^ ((2 : ℝ) / 3) := by
  by_contra hle; push Not at hle
  have hcube := pow_le_pow_left₀ (Real.rpow_nonneg hn.le _) hle 3
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le] at hcube; norm_num at hcube; linarith

private lemma exists_card_realizedDotProductWeights_radialCase {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {k : ℕ} (hk_pos : 1 ≤ k)
    (hk : Nat.card T.edgeSet = k) {E : Finset E2}
    (hn_ge : (4 * k + 4) ^ 3 + 8 ≤ E.card)
    {ℓ : AffineSubspace ℝ E2} (hℓ : IsLineThroughOrigin ℓ)
    (hheavy : (E.card : ℝ) ^ ((2 : ℝ) / 3) <
      ((by classical exact (E.filter (· ∈ ℓ)).card : ℕ) : ℝ)) :
    ((1 / (4 * (k : ℝ))) ^ k) * (E.card : ℝ) ^ ((2 * (k : ℝ)) / 3) ≤
      ((realizedDotProductWeights T E).card : ℝ) := by
  classical
  set n : ℕ := E.card
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have h4k4_lt : 4 * (k : ℝ) + 4 < (n : ℝ) ^ ((2 : ℝ) / 3) := by
    refine rpow_two_thirds_gt_of_cube_lt hn_pos ?_
    have hlt1 : (4 * (k : ℝ) + 4) ^ (3 : ℕ) < (n : ℝ) := by
      exact_mod_cast (by omega : (4 * k + 4) ^ 3 < n)
    nlinarith
  obtain ⟨e₀, he₀_ne, hℓ_rad, _⟩ := (isLineThroughOrigin_iff_exists_span_singleton ℓ).mp hℓ
  have he₀_sq : ⟪e₀, e₀⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr he₀_ne
  let L₀ : Finset E2 := (E.filter (· ∈ ℓ)).erase 0
  have hL₀_sub : L₀ ⊆ E := (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  have hL₀_line : ∀ y ∈ L₀, ∃ a : ℝ, a ≠ 0 ∧ y = a • e₀ := by
    intro y hy
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    have hyl : y ∈ ℓ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)).2
    rw [hℓ_rad, mem_mk', vsub_eq_sub, sub_zero, Submodule.mem_span_singleton] at hyl
    obtain ⟨a, ha_eq⟩ := hyl
    exact ⟨a, fun ha0 ↦ hy0 (by rw [← ha_eq, ha0, zero_smul]), ha_eq.symm⟩
  have hL₀_card_ge : ((E.filter (· ∈ ℓ)).card : ℝ) - 1 ≤ (L₀.card : ℝ) := by
    have h1 : (E.filter (· ∈ ℓ)).card - 1 ≤ L₀.card := Finset.pred_card_le_card_erase
    exact sub_le_iff_le_add.mpr
      (by exact_mod_cast (by omega : (E.filter (· ∈ ℓ)).card ≤ L₀.card + 1))
  have hL₀_pos : 0 < L₀.card := by
    have : (0 : ℝ) < (L₀.card : ℝ) := by linarith
    exact Nat.cast_pos.mp this
  obtain ⟨x₀, hx₀_L₀⟩ := Finset.card_pos.mp hL₀_pos
  have hx₀_mem : x₀ ∈ E := hL₀_sub hx₀_L₀
  obtain ⟨a₀, ha₀_ne, hx₀_eq⟩ := hL₀_line x₀ hx₀_L₀
  have hx₀_inner : ⟪x₀, e₀⟫_ℝ ≠ 0 := by
    rw [hx₀_eq, inner_smul_left, RCLike.conj_to_real]
    exact mul_ne_zero ha₀_ne he₀_sq
  let LF : Finset E2 := L₀.erase x₀
  have hLF_sub : LF ⊆ E := (Finset.erase_subset _ _).trans hL₀_sub
  have hx₀_notMem : x₀ ∉ LF := Finset.notMem_erase _ _
  let r : ℕ := ⌈(1 / (4 * (k : ℝ))) * (n : ℝ) ^ ((2 : ℝ) / 3)⌉₊
  have hLF_card : k * r ≤ LF.card := by
    have hcard_ge : ((E.filter (· ∈ ℓ)).card : ℝ) - 2 ≤ (LF.card : ℝ) := by
      have h2 : L₀.card - 1 ≤ LF.card := Finset.pred_card_le_card_erase
      have h2r : (L₀.card : ℝ) - 1 ≤ (LF.card : ℝ) :=
        sub_le_iff_le_add.mpr (by exact_mod_cast (by omega : L₀.card ≤ LF.card + 1))
      linarith
    have hr_lt : (r : ℝ) < (1 / (4 * (k : ℝ))) * (n : ℝ) ^ ((2 : ℝ) / 3) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hkr_lt : ((k * r : ℕ) : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) - 2 := by
      push_cast
      have hmul : (k : ℝ) * ((1 / (4 * (k : ℝ))) * (n : ℝ) ^ ((2 : ℝ) / 3) + 1) =
          (1 / 4 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) + (k : ℝ) := by field_simp
      have hkr_le : (k : ℝ) * (r : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) + (k : ℝ) := by
        nlinarith [mul_lt_mul_of_pos_left hr_lt hk_real_pos]
      linarith
    have hlt_real : ((k * r : ℕ) : ℝ) < (LF.card : ℝ) := by linarith
    exact le_of_lt (Nat.cast_lt.mp hlt_real)
  have hV_card : Fintype.card V = k + 1 := by rw [card_vert_eq_edgeSet_add_one hT, hk]
  have hV_ne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, parent, _, hparent⟩ := exists_sequential_ordering_with_root hT (Classical.arbitrary V)
  obtain ⟨S, hS_sub, hS_card, hS_disj⟩ :=
    exists_pairwiseDisjoint_subsets_of_card_ge (Nat.card T.edgeSet) r (hk ▸ hLF_card)
  have hprod_le := card_realizedDotProductWeights_radialLine_ge hT v parent hparent
    hx₀_mem hx₀_inner S
    (fun i ↦ (hS_sub i).trans hLF_sub)
    (fun i hi ↦ hx₀_notMem (hS_sub i hi))
    hS_disj
    (fun i y hy ↦ hL₀_line y (Finset.mem_of_mem_erase (hS_sub i hy)))
  simp only [hS_card, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hk] at hprod_le
  have hpow_real :
      ((1 / (4 * (k : ℝ))) ^ k) * (n : ℝ) ^ ((2 * (k : ℝ)) / 3) ≤ ((r ^ k : ℕ) : ℝ) := by
    push_cast
    have hr_ge : (1 / (4 * (k : ℝ))) * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (r : ℝ) := Nat.le_ceil _
    have hexp_eq : ((2 : ℝ) / 3) * (k : ℝ) = (2 * (k : ℝ)) / 3 := by ring
    conv_lhs =>
      rw [← hexp_eq, Real.rpow_mul hn_pos.le, Real.rpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hr_ge k
  exact hpow_real.trans (by exact_mod_cast hprod_le)

/-- **Theorem 1.1**: For any `k : ℕ`, there exist `c > 0` and `N₀ : ℕ` such
that for every finite tree `T` on `k` edges and every finite planar point set `E ⊆ ℝ²` with
`|E| ≥ N₀`, the number of distinct dot-product edge-weight `k`-tuples realized by isomorphic
copies of `T` in `E` is at least `c * |E|^(2k/3)`. -/
theorem exists_card_realizedDotProductWeights_ge.{u} (k : ℕ) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ {V : Type u} [Fintype V] (T : SimpleGraph V),
        T.IsTree → Nat.card T.edgeSet = k →
        ∀ (E : Finset (EuclideanSpace ℝ (Fin 2))),
          N₀ ≤ E.card →
          c * (E.card : ℝ) ^ ((2 * (k : ℝ)) / 3) ≤
            ((realizedDotProductWeights T E).card : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨1, 1, zero_lt_one, fun {V} _ T hT hk E hn_ge ↦ ?_⟩
    have hV1 : Fintype.card V = 1 := by rw [card_vert_eq_edgeSet_add_one hT, hk]
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < E.card)
    have hpos : 1 ≤ (realizedDotProductWeights T E).card := by
      refine Finset.card_pos.mpr ⟨dotProductEdgeWeights T (fun _ ↦ x₀), ?_⟩
      rw [mem_realizedDotProductWeights_iff]
      exact ⟨fun _ ↦ x₀, fun a b _ ↦ Subsingleton.elim a b, fun _ ↦ hx₀, rfl⟩
    rw [show (E.card : ℝ) ^ ((2 * ((0 : ℕ) : ℝ)) / 3) = 1 by simp, one_mul]
    exact_mod_cast hpos
  · obtain ⟨c_pin, N_pin, hc_pin, hpin⟩ :=
      exists_subset_card_realizedPinnedDotProductWeights_ge.{u} k (C_rad := 1) zero_lt_one
    let c_rad : ℝ := (1 / (4 * (k : ℝ))) ^ k
    have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hc_rad : 0 < c_rad := by positivity
    let N₀ : ℕ := max (max N_pin (2 ^ k)) ((4 * k + 4) ^ 3 + 8)
    refine ⟨min c_pin c_rad, N₀, lt_min hc_pin hc_rad, ?_⟩
    intro V _ T hT hk E hn_ge
    by_cases hex_heavy : ∃ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ ∧
        (E.card : ℝ) ^ ((2 : ℝ) / 3) < ((by classical exact (E.filter (· ∈ ℓ)).card : ℕ) : ℝ)
    · obtain ⟨ℓ, hℓ, hheavy⟩ := hex_heavy
      have hbound := exists_card_realizedDotProductWeights_radialCase hT hk_pos hk
        (le_trans (le_max_right _ _) hn_ge) hℓ hheavy
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hbound
    · push Not at hex_heavy
      have hV_card : Fintype.card V = k + 1 := by rw [card_vert_eq_edgeSet_add_one hT, hk]
      have hV_ne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      let v₀ : V := Classical.arbitrary V
      have hrad_E : ∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
          ((by classical exact (E.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
            1 * (E.card : ℝ) ^ ((2 : ℝ) / 3) := by
        intro ℓ hℓ; simpa using hex_heavy ℓ hℓ
      have hNpin_le : N_pin ≤ E.card :=
        (le_max_left N_pin (2 ^ k)).trans ((le_max_left _ _).trans hn_ge)
      obtain ⟨E', hE'_sub, hE'_card, hgood⟩ := hpin T hT hk v₀ E E hNpin_le rfl hrad_E
      have h2pow_le : 2 ^ k ≤ E.card :=
        (le_max_right N_pin (2 ^ k)).trans ((le_max_left _ _).trans hn_ge)
      have hE'_pos : 0 < E'.card := by
        have hE'_real : (0 : ℝ) < (E'.card : ℝ) := by
          have h1 : (0 : ℝ) < (1 / (2 : ℝ) ^ k) * (E.card : ℝ) := by
            have : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr (by omega)
            positivity
          linarith
        exact Nat.cast_pos.mp hE'_real
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hE'_pos
      have hsub_card :
          ((realizedPinnedDotProductWeights T v₀ x E).card : ℝ) ≤
            ((realizedDotProductWeights T E).card : ℝ) := by
        exact_mod_cast Finset.card_le_card
          (realizedPinnedDotProductWeights_subset T v₀ (hE'_sub hx))
      have hpin_bound : c_pin * (E.card : ℝ) ^ ((2 * (k : ℝ)) / 3) ≤
          ((realizedDotProductWeights T E).card : ℝ) :=
        (hgood x hx).trans hsub_card
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hpin_bound

end DistinctDotProductTreesTheorem

end Papers.arxiv_2409_09683
