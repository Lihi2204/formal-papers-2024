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

import Papers.arxiv_2409_09683.PinnedDotProducts
import Papers.arxiv_2409_09683.TreeDecomposition
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pinned Distinct Dot-Product Trees in the Plane

Formalizes Theorem 2.5 of `arXiv:2409.09683` (`dpTree3arxiv.tex`,
lines 215–251), proving that for any finite tree `T` on `k` edges, root vertex `v`, and radial-line
concentration constant `C_rad > 0`, equal-size planar point sets `E, F` with at most
`C_rad * |E|^(2/3)` points of `E` on every line through the origin admit a linear-size subset
`E' ⊆ E` of good pins `x ∈ E'` each realizing `Ω(|E|^(2k/3))` distinct dot-product edge-weight
`k`-tuples for `(T, v)` in `F`.

## Main declarations

- `not_exists_iso_leaf_neighbor_of_two_le_edges`: in any finite tree `T` on at least `2` edges, a
  leaf `v` and its unique neighbor `u` satisfy `2 ≤ T.degree u`, admit no rooted automorphism
  sending `v ↦ u`, and admit no pinned realization of `(T, v)` at `x ∉ F` sending `u ↦ x`.
- `exists_subset_card_realizedPinnedDotProductWeights_one_sub_eps_ge`: `(1 - ε) * |E|` high-density
  pinned tree theorem for every `ε > 0`.
- `exists_subset_card_realizedPinnedDotProductWeights_ge`: Theorem 2.5 with
  `|E'| ≥ (1 / 2 ^ k) * |E|`.

## Source correspondence

Corresponds to `dpTree3arxiv.tex` (`arXiv:2409.09683`):
- Theorem 2.5 (`\label{tech1}`, lines 215–251):
  `not_exists_iso_leaf_neighbor_of_two_le_edges`,
  `exists_subset_card_realizedPinnedDotProductWeights_one_sub_eps_ge`,
  `exists_subset_card_realizedPinnedDotProductWeights_ge`.

## Formalization Notes

In the leaf-case paragraph of the proof of Theorem 2.5 (`dpTree3arxiv.tex`, line 222), applying
the induction hypothesis to `(S, u)` on `(E, F)` roots `S'` at `u ↦ x ∈ E'`, so attaching an edge
`{x, y}` (`y ∈ F'`) glues at `u` (`2 ≤ T.degree u` for `k + 1 ≥ 2`) rather than at the leaf `v`
(`not_exists_iso_leaf_neighbor_of_two_le_edges`). Placing `u ∈ F` via a heavy-vs-light radial-line
dichotomy on `F` and amplifying pin density on `E \ E'` establishes Theorem 2.5 at full `(1 - ε)`
and `2^{-k}` pin density (`exists_subset_card_realizedPinnedDotProductWeights_one_sub_eps_ge`,
`exists_subset_card_realizedPinnedDotProductWeights_ge`).
-/

@[expose] public section

namespace Papers.arxiv_2409_09683

open AffineSubspace SimpleGraph
open scoped InnerProductSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

section PinnedDotProductTreesTheorem

private lemma card_realizedPinnedDotProductWeights_pos_of_subsingleton {V : Type*} [Fintype V]
    [Subsingleton V] (T : SimpleGraph V) (v : V) (x : E2) (F : Finset E2) :
    1 ≤ (realizedPinnedDotProductWeights T v x F).card := by
  refine Finset.card_pos.mpr ⟨dotProductEdgeWeights T (fun _ ↦ x), ?_⟩
  rw [mem_realizedPinnedDotProductWeights_iff]
  exact ⟨fun _ ↦ x, fun a b _ ↦ Subsingleton.elim a b, rfl,
    fun u hu ↦ False.elim (hu (Subsingleton.elim u v)), rfl⟩

private lemma rpow_two_thirds_le_of_mul_le {a b C : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hC : 0 < C) (h : a ≤ C * b) :
    a ^ ((2 : ℝ) / 3) ≤ C ^ ((2 : ℝ) / 3) * b ^ ((2 : ℝ) / 3) :=
  (Real.rpow_le_rpow ha h (by norm_num)).trans_eq (Real.mul_rpow hC.le hb.le)

private lemma rpow_two_thirds_le_self_of_one_le {C : ℝ} (hC : 1 ≤ C) :
    C ^ ((2 : ℝ) / 3) ≤ C :=
  (Real.rpow_le_rpow_of_exponent_le hC (by norm_num)).trans_eq (Real.rpow_one _)

private lemma radialLineBound_of_subset_of_card_le {A B : Finset E2}
    (hsub : A ⊆ B) {C_rad C_scale : ℝ} (hC_rad : 0 ≤ C_rad) (hC_scale : 1 ≤ C_scale)
    (hA_pos : 0 < (A.card : ℝ)) (hB_le : (B.card : ℝ) ≤ C_scale * (A.card : ℝ))
    (hrad_B : ∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
      ((by classical exact (B.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
        C_rad * (B.card : ℝ) ^ ((2 : ℝ) / 3)) :
    ∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
      ((by classical exact (A.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
        (C_scale * C_rad) * (A.card : ℝ) ^ ((2 : ℝ) / 3) := by
  intro ℓ hℓ
  have h1 : ((by classical exact (A.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
      ((by classical exact (B.filter (· ∈ ℓ)).card : ℕ) : ℝ) := by
    classical exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  have hpow := rpow_two_thirds_le_of_mul_le (Nat.cast_nonneg _) hA_pos (by linarith) hB_le
  have hC_pow := rpow_two_thirds_le_self_of_one_le hC_scale
  have hA_rpow_nn : 0 ≤ (A.card : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hA_pos.le _
  calc ((by classical exact (A.filter (· ∈ ℓ)).card : ℕ) : ℝ)
      ≤ ((by classical exact (B.filter (· ∈ ℓ)).card : ℕ) : ℝ) := h1
    _ ≤ C_rad * (B.card : ℝ) ^ ((2 : ℝ) / 3) := hrad_B ℓ hℓ
    _ ≤ C_rad * (C_scale ^ ((2 : ℝ) / 3) * (A.card : ℝ) ^ ((2 : ℝ) / 3)) := by gcongr
    _ ≤ C_rad * (C_scale * (A.card : ℝ) ^ ((2 : ℝ) / 3)) := by gcongr
    _ = (C_scale * C_rad) * (A.card : ℝ) ^ ((2 : ℝ) / 3) := by ring

private lemma rpow_one_third_gt_of_pow_three_lt {x n : ℝ} (hn : 0 < n) (hlt : x ^ (3 : ℕ) < n) :
    x < n ^ ((1 : ℝ) / 3) := by
  by_contra hle; push Not at hle
  have hcube := pow_le_pow_left₀ (Real.rpow_nonneg hn.le _) hle 3
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le] at hcube; norm_num at hcube; linarith

private lemma rpow_two_thirds_gt_of_pow_three_lt {x n : ℝ}
    (hn : 0 < n) (hlt : x ^ (3 : ℕ) < n ^ (2 : ℕ)) :
    x < n ^ ((2 : ℝ) / 3) := by
  by_contra hle; push Not at hle
  have hcube := pow_le_pow_left₀ (Real.rpow_nonneg hn.le _) hle 3
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le] at hcube; norm_num at hcube; linarith

private lemma rpow_mul_scale_le {a n scale exp : ℝ} (hn : 0 < n) (hscale : 0 < scale)
    (hexp : 0 ≤ exp) (h : scale * n ≤ a) :
    scale ^ exp * n ^ exp ≤ a ^ exp := by
  rw [← Real.mul_rpow hscale.le hn.le]
  exact Real.rpow_le_rpow (by positivity) h hexp

private lemma exists_split_disjoint_card_eq {α : Type*} (A : Finset α) :
    ∃ A₁ A₂ : Finset α,
      A₁ ⊆ A ∧ A₂ ⊆ A ∧ Disjoint A₁ A₂ ∧
      A₁.card = A.card / 2 ∧ A₂.card = (A.card + 1) / 2 := by
  classical
  obtain ⟨A₁, hA₁_sub, hA₁_card⟩ := Finset.exists_subset_card_eq (Nat.div_le_self A.card 2)
  refine ⟨A₁, A \ A₁, hA₁_sub, Finset.sdiff_subset, Finset.disjoint_sdiff, hA₁_card, ?_⟩
  rw [Finset.card_sdiff_of_subset hA₁_sub, hA₁_card]; omega

private lemma exists_disjoint_half_subsets (E F : Finset E2) (hEF : E.card = F.card) :
    ∃ E_disj F_half : Finset E2,
      E_disj ⊆ E ∧ F_half ⊆ F ∧ Disjoint E_disj F_half ∧
      E.card / 2 ≤ F_half.card ∧ F_half.card ≤ E_disj.card := by
  classical
  obtain ⟨Fa, Fb, hFa_sub, hFb_sub, hFab_disj, hFa_card, hFb_card⟩ :=
    exists_split_disjoint_card_eq F
  let Ea : Finset E2 := E.filter (· ∉ Fa)
  let Eb : Finset E2 := E.filter (· ∉ Fb)
  have hEab_union : Ea ∪ Eb = E := by
    ext x; simp only [Ea, Eb, Finset.mem_union, Finset.mem_filter]
    refine ⟨by rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx, fun hx ↦ ?_⟩
    by_cases hxa : x ∈ Fa
    · exact Or.inr ⟨hx, fun hxb ↦ Finset.disjoint_left.mp hFab_disj hxa hxb⟩
    · exact Or.inl ⟨hx, hxa⟩
  have hEab_sum : E.card ≤ Ea.card + Eb.card :=
    (congrArg Finset.card hEab_union).symm.trans_le (Finset.card_union_le _ _)
  by_cases hEb_big : (E.card + 1) / 2 ≤ Eb.card
  · exact ⟨Eb, Fb, Finset.filter_subset _ _, hFb_sub,
      Finset.disjoint_left.mpr fun _ hxE hxF ↦ (Finset.mem_filter.mp hxE).2 hxF,
      by omega, by omega⟩
  · exact ⟨Ea, Fa, Finset.filter_subset _ _, hFa_sub,
      Finset.disjoint_left.mpr fun _ hxE hxF ↦ (Finset.mem_filter.mp hxE).2 hxF,
      by omega, by omega⟩

private lemma scale_step_bounds (n m_idx base sz N_req : ℕ)
    (hn_pos : 0 < (n : ℝ)) (hm_idx_pos : 1 ≤ m_idx) (h16 : (n : ℝ) ≤ 16 * (base : ℝ))
    (hsz : (1 / (2 : ℝ) ^ (5 * m_idx - 2)) * (base : ℝ) ≤ (sz : ℝ))
    (hN : ((2 ^ (5 * m_idx + 2) * N_req : ℕ) : ℝ) ≤ (n : ℝ)) :
    (n : ℝ) ≤ (2 : ℝ) ^ (5 * m_idx + 2) * (sz : ℝ) ∧ 0 < (sz : ℝ) ∧ N_req ≤ sz := by
  have hpow_eq : (2 : ℝ) ^ (5 * m_idx + 2) = (2 : ℝ) ^ (5 * m_idx - 2) * 16 := by
    have hexp : 5 * m_idx + 2 = (5 * m_idx - 2) + 4 := by omega
    rw [hexp, pow_add]; norm_num
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (5 * m_idx + 2) * (sz : ℝ) :=
    calc (n : ℝ) ≤ 16 * (base : ℝ) := h16
      _ = (2 : ℝ) ^ (5 * m_idx + 2) * ((1 / (2 : ℝ) ^ (5 * m_idx - 2)) * (base : ℝ)) := by
          rw [hpow_eq]; field_simp
      _ ≤ (2 : ℝ) ^ (5 * m_idx + 2) * (sz : ℝ) := by gcongr
  have hsz_pos : (0 : ℝ) < (sz : ℝ) := by
    by_contra h0; push Not at h0
    have hsz0 : (sz : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg sz)
    rw [hsz0, mul_zero] at hn_le; linarith
  have hN_le : N_req ≤ sz := by
    have h2 := hN.trans hn_le; push_cast at h2
    exact_mod_cast le_of_mul_le_mul_left h2 (by positivity : (0 : ℝ) < (2 : ℝ) ^ (5 * m_idx + 2))
  exact ⟨hn_le, hsz_pos, hN_le⟩

private lemma exists_subset_card_realizedPinnedDotProductWeights_heavyLine_ge
    {k : ℕ} (hk_pos : 1 ≤ k) {C_rad : ℝ} (_hC : 0 < C_rad) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 1 ≤ N₀ ∧
      ∀ {V : Type*} [Fintype V] (T : SimpleGraph V),
        T.IsTree → Nat.card T.edgeSet = k → ∀ (v : V)
        (E F : Finset E2),
          N₀ ≤ E.card → E.card = F.card →
          (∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
            ((by classical exact (E.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
              C_rad * (E.card : ℝ) ^ ((2 : ℝ) / 3)) →
          (∃ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ ∧
            (E.card : ℝ) ^ ((2 : ℝ) / 3) <
              ((by classical exact (F.filter (· ∈ ℓ)).card : ℕ) : ℝ)) →
          ∃ E' ⊆ E,
            (1 / (2 : ℝ) ^ (5 * k - 2)) * (E.card : ℝ) ≤ (E'.card : ℝ) ∧
            ∀ x ∈ E',
              c * (E.card : ℝ) ^ ((2 * (k : ℝ)) / 3) ≤
                ((realizedPinnedDotProductWeights T v x F).card : ℝ) := by
  let c : ℝ := (1 / (4 * (k : ℝ))) ^ k
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hc_pos : 0 < c := by positivity
  let N₀ : ℕ := ⌈(2 * C_rad) ^ (3 : ℕ)⌉₊ + (4 * k + 4) ^ 3 + 8
  refine ⟨c, N₀, hc_pos, by omega, ?_⟩
  intro V _ T hT hk v E F hn_ge _ hrad_E ⟨ℓ, hℓ, hheavy_F⟩
  classical
  set n : ℕ := E.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨e₀, he₀_ne, hℓ_rad, _⟩ := (isLineThroughOrigin_iff_exists_span_singleton ℓ).mp hℓ
  let ℓ_orth : AffineSubspace ℝ E2 := innerEqHyperplane e₀ 0
  have hℓ_orth : IsLineThroughOrigin ℓ_orth :=
    ⟨by simp [ℓ_orth], finrank_direction_innerEqHyperplane he₀_ne 0⟩
  let E_orth : Finset E2 := E.filter fun x ↦ ⟪x, e₀⟫_ℝ = 0
  let E' : Finset E2 := E.filter fun x ↦ ¬ (⟪x, e₀⟫_ℝ = 0)
  have hE_part : E_orth.card + E'.card = n := Finset.card_filter_add_card_filter_not _
  have hE_orth_le : (E_orth.card : ℝ) ≤ C_rad * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have heq : E_orth = E.filter (· ∈ ℓ_orth) := by
      ext x; simp only [E_orth, ℓ_orth, Finset.mem_filter, mem_innerEqHyperplane_iff]
      exact ⟨fun ⟨hx, h⟩ ↦ ⟨hx, by rwa [real_inner_comm]⟩,
        fun ⟨hx, h⟩ ↦ ⟨hx, by rwa [real_inner_comm]⟩⟩
    rw [heq]; simpa [n] using hrad_E ℓ_orth hℓ_orth
  have hn_ge_real : ((⌈(2 * C_rad) ^ (3 : ℕ)⌉₊ + (4 * k + 4) ^ 3 + 8 : ℕ) : ℝ) ≤
      (n : ℝ) := by exact_mod_cast hn_ge
  push_cast at hn_ge_real
  have h2C : 2 * C_rad < (n : ℝ) ^ ((1 : ℝ) / 3) := rpow_one_third_gt_of_pow_three_lt hn_pos
    (by linarith [Nat.le_ceil ((2 * C_rad) ^ (3 : ℕ)),
      (show (0 : ℝ) ≤ (4 * (k : ℝ) + 4) ^ (3 : ℕ) by positivity)])
  have hE_orth_lt_half : (E_orth.card : ℝ) < (1 / 2 : ℝ) * (n : ℝ) := by
    have h1 : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h2 : (2 * C_rad) * (n : ℝ) ^ ((2 : ℝ) / 3) < (n : ℝ) :=
      (mul_lt_mul_of_pos_right h2C (Real.rpow_pos_of_pos hn_pos _)).trans_eq h1
    linarith
  have hE'_card : (1 / (2 : ℝ) ^ (5 * k - 2)) * (n : ℝ) ≤ (E'.card : ℝ) := by
    have hsum_real : (E_orth.card : ℝ) + (E'.card : ℝ) = (n : ℝ) := by exact_mod_cast hE_part
    have hpow_le : (1 / (2 : ℝ) ^ (5 * k - 2)) ≤ (1 / 2 : ℝ) := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (5 * k - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  have h4k4_lt : 4 * (k : ℝ) + 4 < (n : ℝ) ^ ((2 : ℝ) / 3) := by
    refine rpow_two_thirds_gt_of_pow_three_lt hn_pos ?_
    have hlt1 : (4 * (k : ℝ) + 4) ^ (3 : ℕ) < (n : ℝ) := by
      linarith [Nat.le_ceil ((2 * C_rad) ^ (3 : ℕ))]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  refine ⟨E', Finset.filter_subset _ _, hE'_card, fun x hx ↦ ?_⟩
  have hx_inner : ⟪x, e₀⟫_ℝ ≠ 0 := (Finset.mem_filter.mp hx).2
  let LF : Finset E2 := ((F.filter (· ∈ ℓ)).erase 0).erase x
  have hLF_sub : LF ⊆ F :=
    (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
  have hx_notMem : x ∉ LF := Finset.notMem_erase _ _
  have hLF_line : ∀ y ∈ LF, ∃ a : ℝ, a ≠ 0 ∧ y = a • e₀ := by
    intro y hy
    have hy1 := Finset.mem_of_mem_erase hy
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy1).1
    have hyl : y ∈ ℓ := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hy1)).2
    rw [hℓ_rad, mem_mk', vsub_eq_sub, sub_zero, Submodule.mem_span_singleton] at hyl
    obtain ⟨a, ha_eq⟩ := hyl
    exact ⟨a, fun ha0 ↦ hy0 (by rw [← ha_eq, ha0, zero_smul]), ha_eq.symm⟩
  let r : ℕ := ⌈(1 / (4 * (k : ℝ))) * (n : ℝ) ^ ((2 : ℝ) / 3)⌉₊
  have hLF_card : k * r ≤ LF.card := by
    have hcard_ge : ((F.filter (· ∈ ℓ)).card : ℝ) - 2 ≤ (LF.card : ℝ) := by
      have h1 : (F.filter (· ∈ ℓ)).card - 1 ≤ ((F.filter (· ∈ ℓ)).erase 0).card :=
        Finset.pred_card_le_card_erase
      have h2 : ((F.filter (· ∈ ℓ)).erase 0).card - 1 ≤ LF.card :=
        Finset.pred_card_le_card_erase
      have h12 : ((F.filter (· ∈ ℓ)).card : ℝ) ≤ (LF.card : ℝ) + 2 := by
        exact_mod_cast (by omega : (F.filter (· ∈ ℓ)).card ≤ LF.card + 2)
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
  obtain ⟨S, hS_sub, hS_card, hS_disj⟩ :=
    exists_pairwiseDisjoint_subsets_of_card_ge (Nat.card T.edgeSet) r (hk ▸ hLF_card)
  have hprod_le := card_realizedPinnedDotProductWeights_radialLine_root_ge hT v hx_inner S
    (fun i ↦ (hS_sub i).trans hLF_sub)
    (fun i hi ↦ hx_notMem (hS_sub i hi))
    hS_disj
    (fun i y hy ↦ hLF_line y (hS_sub i hy))
  simp only [hS_card, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hk] at hprod_le
  have hpow_real : c * (n : ℝ) ^ ((2 * (k : ℝ)) / 3) ≤ ((r ^ k : ℕ) : ℝ) := by
    push_cast
    have hr_ge : (1 / (4 * (k : ℝ))) * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (r : ℝ) := Nat.le_ceil _
    have hexp_eq : ((2 : ℝ) / 3) * (k : ℝ) = (2 * (k : ℝ)) / 3 := by ring
    dsimp [c]
    conv_lhs =>
      rw [← hexp_eq, Real.rpow_mul hn_pos.le, Real.rpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hr_ge k
  exact hpow_real.trans (by exact_mod_cast hprod_le)

private lemma exists_subset_card_realizedPinnedDotProductWeights_leafStep.{u}
    {k : ℕ} {C_rad C_F c_leaf_ih c_pin : ℝ} {N_leaf_ih N_pin : ℕ}
    (hC : 0 < C_rad) (hCF : 0 < C_F) (hc_leaf_ih : 0 < c_leaf_ih) (hc_pin : 0 < c_pin)
    (hIH_leaf : ∀ {V : Type u} [Fintype V] (T : SimpleGraph V),
      T.IsTree → Nat.card T.edgeSet = k + 1 → ∀ (v : V)
      (E F : Finset E2),
        N_leaf_ih ≤ E.card → E.card = F.card →
        (∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
          ((by classical exact (E.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
            (4 * C_F) * (E.card : ℝ) ^ ((2 : ℝ) / 3)) →
        (∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
          ((by classical exact (F.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
            (4 * C_F) * (F.card : ℝ) ^ ((2 : ℝ) / 3)) →
        ∃ E' ⊆ E,
          (1 / (2 : ℝ) ^ (5 * (k + 1) - 2)) * (E.card : ℝ) ≤ (E'.card : ℝ) ∧
          ∀ x ∈ E',
            c_leaf_ih * (E.card : ℝ) ^ ((2 * ((k + 1 : ℕ) : ℝ)) / 3) ≤
              ((realizedPinnedDotProductWeights T v x F).card : ℝ))
    (hpin : ∀ (E F : Finset E2),
      N_pin ≤ E.card → E.card = F.card →
      (∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
        ((by classical exact (E.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
          ((2 : ℝ) ^ (5 * (k + 1) + 2) * C_rad) * (E.card : ℝ) ^ ((2 : ℝ) / 3)) →
      ∃ E' ⊆ E, E.card ≤ 2 * E'.card ∧
        ∀ x ∈ E', c_pin * (E.card : ℝ) ^ ((2 : ℝ) / 3) ≤ ((pinnedDotProducts x F).card : ℝ))
    {V : Type u} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hk : Nat.card T.edgeSet = k + 2) (v : V) (hdeg1 : T.degree v = 1)
    (E F : Finset E2)
    (hn_ge : 4 * N_leaf_ih + 2 ^ (5 * (k + 1) + 2) * N_pin +
      ⌈((2 * (2 : ℝ) ^ (5 * (k + 1) + 2)) / c_pin) ^ (3 : ℕ)⌉₊ + 16 ≤ E.card)
    (hEF : E.card = F.card)
    (hrad_E : ∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
      ((by classical exact (E.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
        C_rad * (E.card : ℝ) ^ ((2 : ℝ) / 3))
    (hrad_F : ∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
      ((by classical exact (F.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
        C_F * (F.card : ℝ) ^ ((2 : ℝ) / 3)) :
    ∃ E' ⊆ E,
      (1 / (2 : ℝ) ^ (5 * (k + 2) - 2)) * (E.card : ℝ) ≤ (E'.card : ℝ) ∧
      ∀ x ∈ E',
        ((c_pin / 2) * (1 / (2 : ℝ) ^ (5 * (k + 1) + 2)) ^ ((2 : ℝ) / 3) *
          (c_leaf_ih * (1 / 4 : ℝ) ^ ((2 * ((k + 1 : ℕ) : ℝ)) / 3))) *
          (E.card : ℝ) ^ ((2 * ((k + 2 : ℕ) : ℝ)) / 3) ≤
          ((realizedPinnedDotProductWeights T v x F).card : ℝ) := by
  classical
  set n : ℕ := E.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hV_card : Fintype.card V = k + 3 := by rw [card_vert_eq_edgeSet_add_one hT, hk]
  obtain ⟨u, hvu, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg1
  let S : SimpleGraph {z : V // z ≠ v} := T.induce ({v}ᶜ : Set V)
  let u' : {z : V // z ≠ v} := ⟨u, (T.ne_of_adj hvu).symm⟩
  have hS_tree : S.IsTree := isTree_induce_compl_of_degree_eq_one hT hdeg1
  have hS_edges : Nat.card S.edgeSet = k + 1 := by
    have := card_vert_eq_edgeSet_add_one hS_tree
    have hcV' : Fintype.card {z : V // z ≠ v} = k + 2 := by
      rw [Fintype.card_subtype_compl]; simp [hV_card]
    omega
  obtain ⟨E_disj, F_half, hEdisj_sub, hFhalf_sub, hdisj_EF, hFhalf_ge, hFhalf_le_Edisj⟩ :=
    exists_disjoint_half_subsets E F hEF
  have hFhalf_pos : (0 : ℝ) < (F_half.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_le_4Fhalf : (n : ℝ) ≤ 4 * (F_half.card : ℝ) := by
    exact_mod_cast (by omega : n ≤ 4 * F_half.card)
  have hrad_Fhalf := radialLineBound_of_subset_of_card_le hFhalf_sub hCF.le
    (by norm_num : (1 : ℝ) ≤ 4) hFhalf_pos (by rw [← hEF]; exact hn_le_4Fhalf) hrad_F
  obtain ⟨F_good, hFgood_sub, hFgood_card, hFgood_bound⟩ :=
    hIH_leaf S hS_tree hS_edges u' F_half F_half (by omega) rfl hrad_Fhalf hrad_Fhalf
  let m : ℕ := ⌈(1 / (2 : ℝ) ^ (5 * (k + 1) - 2)) * (F_half.card : ℝ)⌉₊
  have hm_le_Fgood : m ≤ F_good.card := Nat.ceil_le.mpr hFgood_card
  obtain ⟨F₁, hF₁_sub, hF₁_card⟩ := Finset.exists_subset_card_eq hm_le_Fgood
  obtain ⟨E₁, hE₁_sub, hE₁_card⟩ := Finset.exists_subset_card_eq
    (hm_le_Fgood.trans ((Finset.card_le_card hFgood_sub).trans hFhalf_le_Edisj))
  obtain ⟨hn_le_mul_m, hm_pos, hNpin_le_m⟩ := scale_step_bounds n (k + 1) F_half.card m N_pin
    hn_pos (by omega : 1 ≤ k + 1) (by linarith) (Nat.le_ceil _)
    (by exact_mod_cast (by omega : 2 ^ (5 * (k + 1) + 2) * N_pin ≤ n))
  have hrad_E₁ : ∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
      ((by classical exact (E₁.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
        ((2 : ℝ) ^ (5 * (k + 1) + 2) * C_rad) * (E₁.card : ℝ) ^ ((2 : ℝ) / 3) := by
    simpa [hE₁_card] using radialLineBound_of_subset_of_card_le
      (hE₁_sub.trans hEdisj_sub) hC.le (one_le_pow₀ (by norm_num))
      (by rw [hE₁_card]; exact hm_pos) (by rw [hE₁_card]; exact hn_le_mul_m) hrad_E
  obtain ⟨E', hE'_sub, hE'_card, hgood_pin⟩ :=
    hpin E₁ F₁ (by rw [hE₁_card]; exact hNpin_le_m) (hE₁_card.trans hF₁_card.symm) hrad_E₁
  let B_leaf : ℝ := (2 * (2 : ℝ) ^ (5 * (k + 1) + 2)) / c_pin
  have h2_le_pin : 2 ≤ c_pin * (m : ℝ) ^ ((2 : ℝ) / 3) := by
    have hn_gt_B3 : B_leaf ^ (3 : ℕ) < (n : ℝ) := by
      have hceil_le : ((⌈B_leaf ^ (3 : ℕ)⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        dsimp [B_leaf]
        exact_mod_cast (by omega :
          ⌈((2 * (2 : ℝ) ^ (5 * (k + 1) + 2)) / c_pin) ^ (3 : ℕ)⌉₊ + 1 ≤ n)
      push_cast at hceil_le; linarith [Nat.le_ceil (B_leaf ^ (3 : ℕ))]
    have hB_lt := rpow_one_third_gt_of_pow_three_lt hn_pos hn_gt_B3
    have hn1_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have h13_le : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hn1_ge (by norm_num)
    have hpow_cmp := rpow_two_thirds_le_of_mul_le hn_pos.le hm_pos (by positivity) hn_le_mul_m
    have hpow_self : ((2 : ℝ) ^ (5 * (k + 1) + 2)) ^ ((2 : ℝ) / 3) ≤
        (2 : ℝ) ^ (5 * (k + 1) + 2) :=
      rpow_two_thirds_le_self_of_one_le (one_le_pow₀ (by norm_num))
    dsimp [B_leaf] at hB_lt; rw [div_lt_iff₀ hc_pin] at hB_lt
    have hm_rpow_nn : 0 ≤ (m : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hm_pos.le _
    calc (2 : ℝ) ≤ (2 * (2 : ℝ) ^ (5 * (k + 1) + 2)) / (2 : ℝ) ^ (5 * (k + 1) + 2) := by
          field_simp; norm_num
      _ ≤ (c_pin * (n : ℝ) ^ ((2 : ℝ) / 3)) / (2 : ℝ) ^ (5 * (k + 1) + 2) :=
          div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ (c_pin * (((2 : ℝ) ^ (5 * (k + 1) + 2)) ^ ((2 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3))) /
            (2 : ℝ) ^ (5 * (k + 1) + 2) := by gcongr
      _ ≤ (c_pin * ((2 : ℝ) ^ (5 * (k + 1) + 2) * (m : ℝ) ^ ((2 : ℝ) / 3))) /
            (2 : ℝ) ^ (5 * (k + 1) + 2) := by gcongr
      _ = c_pin * (m : ℝ) ^ ((2 : ℝ) / 3) := by field_simp
  refine ⟨E', hE'_sub.trans (hE₁_sub.trans hEdisj_sub), ?_, fun x hx ↦ ?_⟩
  · have hE'_real : (m : ℝ) ≤ 2 * (E'.card : ℝ) := by rw [← hE₁_card]; exact_mod_cast hE'_card
    have hpow_cmp : (1 / (2 : ℝ) ^ (5 * (k + 2) - 2)) ≤ (1 / (2 : ℝ) ^ (5 * (k + 1) + 3)) := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hm_lb : (1 / (2 : ℝ) ^ (5 * (k + 1) + 2)) * (n : ℝ) ≤ (m : ℝ) := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀' (by positivity)]; exact hn_le_mul_m
    have hstep : (1 / (2 : ℝ) ^ (5 * (k + 1) + 3)) * (n : ℝ) ≤ (E'.card : ℝ) := by
      calc (1 / (2 : ℝ) ^ (5 * (k + 1) + 3)) * (n : ℝ)
          = (1 / 2 : ℝ) * ((1 / (2 : ℝ) ^ (5 * (k + 1) + 2)) * (n : ℝ)) := by rw [pow_succ']; ring
        _ ≤ (1 / 2 : ℝ) * (m : ℝ) := by gcongr
        _ ≤ (E'.card : ℝ) := by linarith
    exact (mul_le_mul_of_nonneg_right hpow_cmp hn_pos.le).trans hstep
  · have hx_notMem_Fhalf : x ∉ F_half :=
      Finset.disjoint_left.mp hdisj_EF (hE₁_sub (hE'_sub hx))
    have hpin_x : c_pin * (m : ℝ) ^ ((2 : ℝ) / 3) ≤ ((pinnedDotProducts x F₁).card : ℝ) := by
      rw [← hE₁_card]; exact hgood_pin x hx
    let R : ℕ := ⌈c_leaf_ih * (F_half.card : ℝ) ^ ((2 * ((k + 1 : ℕ) : ℝ)) / 3)⌉₊
    have hleaf := card_realizedPinnedDotProductWeights_leaf_ge hvu x F F_half F₁
      hFhalf_sub hx_notMem_Fhalf (hF₁_sub.trans hFgood_sub) R
      (fun y hy ↦ Nat.ceil_le.mpr (hFgood_bound y (hF₁_sub hy)))
    have hm_lb : (1 / (2 : ℝ) ^ (5 * (k + 1) + 2)) * (n : ℝ) ≤ (m : ℝ) := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀' (by positivity)]; exact hn_le_mul_m
    have hm_rpow := rpow_mul_scale_le (exp := (2 : ℝ) / 3) hn_pos
      (by positivity) (by norm_num) hm_lb
    have hFhalf_rpow := rpow_mul_scale_le (exp := (2 * ((k + 1 : ℕ) : ℝ)) / 3)
      hn_pos (by positivity) (by positivity)
      (by linarith : (1 / 4 : ℝ) * (n : ℝ) ≤ (F_half.card : ℝ))
    have hR_ceil := Nat.le_ceil (c_leaf_ih * (F_half.card : ℝ) ^ ((2 * ((k + 1 : ℕ) : ℝ)) / 3))
    have hR_real : (c_leaf_ih * (1 / 4 : ℝ) ^ ((2 * ((k + 1 : ℕ) : ℝ)) / 3)) *
        (n : ℝ) ^ ((2 * ((k + 1 : ℕ) : ℝ)) / 3) ≤ (R : ℝ) := by
      calc (c_leaf_ih * (1 / 4 : ℝ) ^ ((2 * ((k + 1 : ℕ) : ℝ)) / 3)) *
            (n : ℝ) ^ ((2 * ((k + 1 : ℕ) : ℝ)) / 3)
          = c_leaf_ih * ((1 / 4 : ℝ) ^ ((2 * ((k + 1 : ℕ) : ℝ)) / 3) *
              (n : ℝ) ^ ((2 * ((k + 1 : ℕ) : ℝ)) / 3)) := by ring
        _ ≤ c_leaf_ih * (F_half.card : ℝ) ^ ((2 * ((k + 1 : ℕ) : ℝ)) / 3) :=
            mul_le_mul_of_nonneg_left hFhalf_rpow hc_leaf_ih.le
        _ ≤ (R : ℝ) := hR_ceil
    have hpin_real : ((c_pin / 2) * (1 / (2 : ℝ) ^ (5 * (k + 1) + 2)) ^ ((2 : ℝ) / 3)) *
        (n : ℝ) ^ ((2 : ℝ) / 3) ≤ ((pinnedDotProducts x F₁).card : ℝ) := by
      calc ((c_pin / 2) * (1 / (2 : ℝ) ^ (5 * (k + 1) + 2)) ^ ((2 : ℝ) / 3)) *
            (n : ℝ) ^ ((2 : ℝ) / 3)
          = (1 / 2 : ℝ) * (c_pin * ((1 / (2 : ℝ) ^ (5 * (k + 1) + 2)) ^ ((2 : ℝ) / 3) *
              (n : ℝ) ^ ((2 : ℝ) / 3))) := by ring
        _ ≤ (1 / 2 : ℝ) * (c_pin * (m : ℝ) ^ ((2 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_rpow hc_pin.le) (by norm_num)
        _ ≤ ((pinnedDotProducts x F₁).card : ℝ) := by linarith
    have hleaf_real : ((pinnedDotProducts x F₁).card : ℝ) * (R : ℝ) ≤
        ((realizedPinnedDotProductWeights T v x F).card : ℝ) := by exact_mod_cast hleaf
    have hexp_succ : (n : ℝ) ^ ((2 * ((k + 2 : ℕ) : ℝ)) / 3) =
        (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 * ((k + 1 : ℕ) : ℝ)) / 3) := by
      rw [← Real.rpow_add hn_pos]; congr 1; push_cast; ring
    rw [hexp_succ]
    calc (((c_pin / 2) * (1 / (2 : ℝ) ^ (5 * (k + 1) + 2)) ^ ((2 : ℝ) / 3)) *
          (c_leaf_ih * (1 / 4 : ℝ) ^ ((2 * ((k + 1 : ℕ) : ℝ)) / 3))) *
          ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 * ((k + 1 : ℕ) : ℝ)) / 3))
        = (((c_pin / 2) * (1 / (2 : ℝ) ^ (5 * (k + 1) + 2)) ^ ((2 : ℝ) / 3)) *
            (n : ℝ) ^ ((2 : ℝ) / 3)) *
          ((c_leaf_ih * (1 / 4 : ℝ) ^ ((2 * ((k + 1 : ℕ) : ℝ)) / 3)) *
            (n : ℝ) ^ ((2 * ((k + 1 : ℕ) : ℝ)) / 3)) := by ring
      _ ≤ ((pinnedDotProducts x F₁).card : ℝ) * (R : ℝ) :=
          mul_le_mul hpin_real hR_real (by positivity) (Nat.cast_nonneg _)
      _ ≤ ((realizedPinnedDotProductWeights T v x F).card : ℝ) := hleaf_real

private lemma exists_subset_card_realizedPinnedDotProductWeights_splitStep.{u}
    {k k₁ k₂ : ℕ} (hk₁_pos : 1 ≤ k₁) (hk₂_pos : 1 ≤ k₂) (hk_sum : k₁ + k₂ = k + 2)
    {C_rad C_F c₁ c₂ : ℝ} {N₁ N₂ : ℕ}
    (hC : 0 < C_rad) (hCF : 0 < C_F) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (ih₁ : ∀ {V : Type u} [Fintype V] (T : SimpleGraph V),
      T.IsTree → Nat.card T.edgeSet = k₁ → ∀ (v : V) (E F : Finset E2),
        N₁ ≤ E.card → E.card = F.card →
        (∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
          ((by classical exact (E.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
            (4 * C_rad) * (E.card : ℝ) ^ ((2 : ℝ) / 3)) →
        (∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
          ((by classical exact (F.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
            (4 * C_F) * (F.card : ℝ) ^ ((2 : ℝ) / 3)) →
        ∃ E' ⊆ E,
          (1 / (2 : ℝ) ^ (5 * k₁ - 2)) * (E.card : ℝ) ≤ (E'.card : ℝ) ∧
          ∀ x ∈ E',
            c₁ * (E.card : ℝ) ^ ((2 * (k₁ : ℝ)) / 3) ≤
              ((realizedPinnedDotProductWeights T v x F).card : ℝ))
    (ih₂ : ∀ {V : Type u} [Fintype V] (T : SimpleGraph V),
      T.IsTree → Nat.card T.edgeSet = k₂ → ∀ (v : V) (E F : Finset E2),
        N₂ ≤ E.card → E.card = F.card →
        (∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
          ((by classical exact (E.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
            ((2 : ℝ) ^ (5 * k₁ + 2) * C_rad) * (E.card : ℝ) ^ ((2 : ℝ) / 3)) →
        (∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
          ((by classical exact (F.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
            ((2 : ℝ) ^ (5 * k₁ + 2) * C_F) * (F.card : ℝ) ^ ((2 : ℝ) / 3)) →
        ∃ E' ⊆ E,
          (1 / (2 : ℝ) ^ (5 * k₂ - 2)) * (E.card : ℝ) ≤ (E'.card : ℝ) ∧
          ∀ x ∈ E',
            c₂ * (E.card : ℝ) ^ ((2 * (k₂ : ℝ)) / 3) ≤
              ((realizedPinnedDotProductWeights T v x F).card : ℝ))
    {V : Type u} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) (v u₀ : V)
    (hadj₀ : T.Adj v u₀) (hk₁ : Nat.card (cutLeftTree T v u₀).edgeSet = k₁)
    (hk₂ : Nat.card (cutRightTree T v u₀).edgeSet = k₂)
    (E F : Finset E2) (hn_ge : 4 * N₁ + 2 ^ (5 * k₁ + 2) * N₂ + 8 ≤ E.card)
    (hEF : E.card = F.card)
    (hrad_E : ∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
      ((by classical exact (E.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
        C_rad * (E.card : ℝ) ^ ((2 : ℝ) / 3))
    (hrad_F : ∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
      ((by classical exact (F.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
        C_F * (F.card : ℝ) ^ ((2 : ℝ) / 3)) :
    ∃ E'' ⊆ E,
      (1 / (2 : ℝ) ^ (5 * (k + 2) - 2)) * (E.card : ℝ) ≤ (E''.card : ℝ) ∧
      ∀ x ∈ E'',
        ((c₁ * (1 / 4 : ℝ) ^ ((2 * (k₁ : ℝ)) / 3)) *
          (c₂ * (1 / (2 : ℝ) ^ (5 * k₁ + 2)) ^ ((2 * (k₂ : ℝ)) / 3))) *
          (E.card : ℝ) ^ ((2 * ((k + 2 : ℕ) : ℝ)) / 3) ≤
          ((realizedPinnedDotProductWeights T v x F).card : ℝ) := by
  classical
  set n : ℕ := E.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let T₁ := cutLeftTree T v u₀
  let T₂ := cutRightTree T v u₀
  let r₁ := cutLeftRoot T v u₀
  let r₂ := cutRightRoot T v u₀
  have hT₁ : T₁.IsTree := isTree_cutLeftTree hT hadj₀
  have hT₂ : T₂.IsTree := isTree_cutRightTree hT hadj₀
  obtain ⟨E_half, _, hEhalf_sub, _, _, hEhalf_card, _⟩ := exists_split_disjoint_card_eq E
  obtain ⟨F₁, F₂, hF₁_sub, hF₂_sub, hF12_disj, hF₁_card, hF₂_card⟩ :=
    exists_split_disjoint_card_eq F
  have hF₁_eq_Ehalf : F₁.card = E_half.card := by omega
  have hm₁_pos : (0 : ℝ) < (E_half.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_le_4m₁ : (n : ℝ) ≤ 4 * (E_half.card : ℝ) := by
    exact_mod_cast (by omega : n ≤ 4 * E_half.card)
  have hrad_Ehalf := radialLineBound_of_subset_of_card_le hEhalf_sub hC.le
    (by norm_num : (1 : ℝ) ≤ 4) hm₁_pos hn_le_4m₁ hrad_E
  have hrad_F₁ := radialLineBound_of_subset_of_card_le hF₁_sub hCF.le
    (by norm_num : (1 : ℝ) ≤ 4) (by rw [hF₁_eq_Ehalf]; exact hm₁_pos)
    (by rw [← hEF, hF₁_eq_Ehalf]; exact hn_le_4m₁) hrad_F
  obtain ⟨E', hE'_sub, hE'_card, hgood₁⟩ :=
    ih₁ T₁ hT₁ hk₁ r₁ E_half F₁ (by omega) (by omega) hrad_Ehalf hrad_F₁
  have hE'_le_F₂ : E'.card ≤ F₂.card := by have := Finset.card_le_card hE'_sub; omega
  obtain ⟨F₂', hF₂'_sub, hF₂'_card⟩ := Finset.exists_subset_card_eq hE'_le_F₂
  obtain ⟨hn_le_E', hm₂_pos, hN₂_le⟩ := scale_step_bounds n k₁ E_half.card E'.card N₂
    hn_pos hk₁_pos (by linarith) hE'_card
    (by exact_mod_cast (by omega : 2 ^ (5 * k₁ + 2) * N₂ ≤ n))
  have hrad_E' := radialLineBound_of_subset_of_card_le (hE'_sub.trans hEhalf_sub) hC.le
    (one_le_pow₀ (by norm_num)) hm₂_pos hn_le_E' hrad_E
  have hrad_F₂' := radialLineBound_of_subset_of_card_le (hF₂'_sub.trans hF₂_sub) hCF.le
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := 5 * k₁ + 2))
    (by rw [hF₂'_card]; exact hm₂_pos)
    (by rw [← hEF, hF₂'_card]; exact hn_le_E') hrad_F
  obtain ⟨E'', hE''_sub, hE''_card, hgood₂⟩ :=
    ih₂ T₂ hT₂ hk₂ r₂ E' F₂' hN₂_le hF₂'_card.symm hrad_E' hrad_F₂'
  refine ⟨E'', hE''_sub.trans (hE'_sub.trans hEhalf_sub), ?_, fun x hx ↦ ?_⟩
  · have hexp_eq : 5 * (k + 2) - 2 = (5 * k₁ - 2) + (5 * k₂ - 2) + 2 := by omega
    have hpow_split : (1 / (2 : ℝ) ^ (5 * (k + 2) - 2)) =
        (1 / (2 : ℝ) ^ (5 * k₂ - 2)) * ((1 / (2 : ℝ) ^ (5 * k₁ - 2)) * (1 / 4 : ℝ)) := by
      rw [hexp_eq, pow_add, pow_add]; norm_num; ring
    have hEhalf_lb : (1 / 4 : ℝ) * (n : ℝ) ≤ (E_half.card : ℝ) := by linarith
    rw [hpow_split]
    calc ((1 / (2 : ℝ) ^ (5 * k₂ - 2)) * ((1 / (2 : ℝ) ^ (5 * k₁ - 2)) * (1 / 4 : ℝ))) * (n : ℝ)
        = (1 / (2 : ℝ) ^ (5 * k₂ - 2)) *
            ((1 / (2 : ℝ) ^ (5 * k₁ - 2)) * ((1 / 4 : ℝ) * (n : ℝ))) := by ring
      _ ≤ (1 / (2 : ℝ) ^ (5 * k₂ - 2)) *
            ((1 / (2 : ℝ) ^ (5 * k₁ - 2)) * (E_half.card : ℝ)) := by gcongr
      _ ≤ (1 / (2 : ℝ) ^ (5 * k₂ - 2)) * (E'.card : ℝ) := by gcongr
      _ ≤ (E''.card : ℝ) := hE''_card
  · have h1_x := hgood₁ x (hE''_sub hx)
    have h2_x := hgood₂ x hx
    have hglue_real :
        ((realizedPinnedDotProductWeights T₁ r₁ x F₁).card : ℝ) *
          ((realizedPinnedDotProductWeights T₂ r₂ x F₂').card : ℝ) ≤
          ((realizedPinnedDotProductWeights T v x F).card : ℝ) := by
      exact_mod_cast card_realizedPinnedDotProductWeights_split_ge T v u₀ x F F₁ F₂'
        hF₁_sub (hF₂'_sub.trans hF₂_sub) (hF12_disj.mono_right hF₂'_sub)
    have hEhalf_rpow := rpow_mul_scale_le (exp := (2 * (k₁ : ℝ)) / 3)
      hn_pos (by norm_num) (by positivity)
      (by linarith : (1 / 4 : ℝ) * (n : ℝ) ≤ (E_half.card : ℝ))
    have hE'_lb : (1 / (2 : ℝ) ^ (5 * k₁ + 2)) * (n : ℝ) ≤ (E'.card : ℝ) := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀' (by positivity)]; exact hn_le_E'
    have hE'_rpow := rpow_mul_scale_le (exp := (2 * (k₂ : ℝ)) / 3)
      hn_pos (by positivity) (by positivity) hE'_lb
    have hterm1 : (c₁ * (1 / 4 : ℝ) ^ ((2 * (k₁ : ℝ)) / 3)) *
        (n : ℝ) ^ ((2 * (k₁ : ℝ)) / 3) ≤
        ((realizedPinnedDotProductWeights T₁ r₁ x F₁).card : ℝ) := by
      calc (c₁ * (1 / 4 : ℝ) ^ ((2 * (k₁ : ℝ)) / 3)) * (n : ℝ) ^ ((2 * (k₁ : ℝ)) / 3)
          = c₁ * ((1 / 4 : ℝ) ^ ((2 * (k₁ : ℝ)) / 3) * (n : ℝ) ^ ((2 * (k₁ : ℝ)) / 3)) := by ring
        _ ≤ c₁ * (E_half.card : ℝ) ^ ((2 * (k₁ : ℝ)) / 3) :=
            mul_le_mul_of_nonneg_left hEhalf_rpow hc₁.le
        _ ≤ ((realizedPinnedDotProductWeights T₁ r₁ x F₁).card : ℝ) := h1_x
    have hterm2 : (c₂ * (1 / (2 : ℝ) ^ (5 * k₁ + 2)) ^ ((2 * (k₂ : ℝ)) / 3)) *
        (n : ℝ) ^ ((2 * (k₂ : ℝ)) / 3) ≤
        ((realizedPinnedDotProductWeights T₂ r₂ x F₂').card : ℝ) := by
      calc (c₂ * (1 / (2 : ℝ) ^ (5 * k₁ + 2)) ^ ((2 * (k₂ : ℝ)) / 3)) *
            (n : ℝ) ^ ((2 * (k₂ : ℝ)) / 3)
          = c₂ * ((1 / (2 : ℝ) ^ (5 * k₁ + 2)) ^ ((2 * (k₂ : ℝ)) / 3) *
              (n : ℝ) ^ ((2 * (k₂ : ℝ)) / 3)) := by ring
        _ ≤ c₂ * (E'.card : ℝ) ^ ((2 * (k₂ : ℝ)) / 3) :=
            mul_le_mul_of_nonneg_left hE'_rpow hc₂.le
        _ ≤ ((realizedPinnedDotProductWeights T₂ r₂ x F₂').card : ℝ) := h2_x
    have hexp_sum : (n : ℝ) ^ ((2 * ((k + 2 : ℕ) : ℝ)) / 3) =
        (n : ℝ) ^ ((2 * (k₁ : ℝ)) / 3) * (n : ℝ) ^ ((2 * (k₂ : ℝ)) / 3) := by
      rw [← hk_sum, ← Real.rpow_add hn_pos]; congr 1; push_cast; ring
    rw [hexp_sum]
    calc ((c₁ * (1 / 4 : ℝ) ^ ((2 * (k₁ : ℝ)) / 3)) *
          (c₂ * (1 / (2 : ℝ) ^ (5 * k₁ + 2)) ^ ((2 * (k₂ : ℝ)) / 3))) *
          ((n : ℝ) ^ ((2 * (k₁ : ℝ)) / 3) * (n : ℝ) ^ ((2 * (k₂ : ℝ)) / 3))
        = ((c₁ * (1 / 4 : ℝ) ^ ((2 * (k₁ : ℝ)) / 3)) * (n : ℝ) ^ ((2 * (k₁ : ℝ)) / 3)) *
          ((c₂ * (1 / (2 : ℝ) ^ (5 * k₁ + 2)) ^ ((2 * (k₂ : ℝ)) / 3)) *
            (n : ℝ) ^ ((2 * (k₂ : ℝ)) / 3)) := by ring
      _ ≤ ((realizedPinnedDotProductWeights T₁ r₁ x F₁).card : ℝ) *
            ((realizedPinnedDotProductWeights T₂ r₂ x F₂').card : ℝ) :=
          mul_le_mul hterm1 hterm2 (by positivity) (Nat.cast_nonneg _)
      _ ≤ ((realizedPinnedDotProductWeights T v x F).card : ℝ) := hglue_real

private lemma exists_subset_card_realizedPinnedDotProductWeights_lightF_ge.{u} :
    ∀ (k : ℕ) {C_rad C_F : ℝ}, 0 < C_rad → 0 < C_F →
      ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧ 1 ≤ N₀ ∧
        ∀ {V : Type u} [Fintype V] (T : SimpleGraph V),
          T.IsTree → Nat.card T.edgeSet = k → ∀ (v : V)
          (E F : Finset E2),
            N₀ ≤ E.card → E.card = F.card →
            (∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
              ((by classical exact (E.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
                C_rad * (E.card : ℝ) ^ ((2 : ℝ) / 3)) →
            (∀ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ →
              ((by classical exact (F.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
                C_F * (F.card : ℝ) ^ ((2 : ℝ) / 3)) →
            ∃ E' ⊆ E,
              (1 / (2 : ℝ) ^ (5 * k - 2)) * (E.card : ℝ) ≤ (E'.card : ℝ) ∧
              ∀ x ∈ E',
                c * (E.card : ℝ) ^ ((2 * (k : ℝ)) / 3) ≤
                  ((realizedPinnedDotProductWeights T v x F).card : ℝ)
  | 0, _, _, _, _ => by
    refine ⟨1, 1, zero_lt_one, le_rfl, fun {V} _ T hT hk v E F _ _ _ _ ↦ ?_⟩
    refine ⟨E, Finset.Subset.refl _, by simp, fun x _ ↦ ?_⟩
    have hV1 : Fintype.card V = 1 := by rw [card_vert_eq_edgeSet_add_one hT, hk]
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hpos := card_realizedPinnedDotProductWeights_pos_of_subsingleton T v x F
    have hpow0 : (E.card : ℝ) ^ ((2 * ((0 : ℕ) : ℝ)) / 3) = 1 := by simp
    rw [hpow0, one_mul]; exact_mod_cast hpos
  | 1, C_rad, _, hC, _ => by
    obtain ⟨c_pin, N_pin, hc_pin, hpin⟩ := exists_subset_card_pinnedDotProducts_ge_two_sets hC
    let N₀ : ℕ := N_pin + ⌈(2 / c_pin) ^ (3 : ℕ)⌉₊ + 4
    refine ⟨c_pin / 2, N₀, half_pos hc_pin, by omega, ?_⟩
    intro V _ T hT hk v E F hn_ge hEF hrad_E _
    classical
    set n : ℕ := E.card
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    obtain ⟨E', hE'_sub, hE'_card, hgood⟩ := hpin E F (by omega) hEF hrad_E
    have hV2 : Fintype.card V = 2 := by rw [card_vert_eq_edgeSet_add_one hT, hk]
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨y_ne, hy_ne⟩ := exists_ne v; obtain ⟨w⟩ := hT.connected v y_ne
    obtain ⟨u, hvu⟩ : ∃ u : V, T.Adj v u := by
      cases w with | nil => exact absurd rfl hy_ne | @cons _ u _ hadj _ => exact ⟨u, hadj⟩
    have hn_ge_real : ((N_pin + ⌈(2 / c_pin) ^ (3 : ℕ)⌉₊ + 4 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn_ge
    push_cast at hn_ge_real
    have h2_le_pin : 2 ≤ c_pin * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have h13 : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
      have hgt : 2 / c_pin < (n : ℝ) ^ ((1 : ℝ) / 3) := rpow_one_third_gt_of_pow_three_lt hn_pos
        (by linarith [Nat.le_ceil ((2 / c_pin) ^ (3 : ℕ)),
          (show (0 : ℝ) ≤ (N_pin : ℝ) by positivity)])
      rw [div_lt_iff₀ hc_pin] at hgt; nlinarith
    refine ⟨E', hE'_sub, ?_, fun x hx ↦ ?_⟩
    · have hE'_real : (n : ℝ) ≤ 2 * (E'.card : ℝ) := by exact_mod_cast hE'_card
      have hpow5 : (1 / (2 : ℝ) ^ (5 * 1 - 2)) ≤ (1 / 2 : ℝ) := by norm_num
      nlinarith
    · have hpin_x := hgood x hx
      have hsub_erase : pinnedDotProducts x F ⊆
          insert ⟪x, x⟫_ℝ (pinnedDotProducts x (F.erase x)) := by
        intro α hα; rw [mem_pinnedDotProducts_iff] at hα; obtain ⟨q, hqF, rfl⟩ := hα
        by_cases hqx : q = x
        · subst hqx; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem ((mem_pinnedDotProducts_iff x (F.erase x) _).mpr
            ⟨q, Finset.mem_erase.mpr ⟨hqx, hqF⟩, rfl⟩)
      have hcard_erase : ((pinnedDotProducts x F).card : ℝ) ≤
          ((pinnedDotProducts x (F.erase x)).card : ℝ) + 1 := by
        exact_mod_cast (Finset.card_le_card hsub_erase).trans (Finset.card_insert_le _ _)
      have herase_ge : (c_pin / 2) * (n : ℝ) ^ ((2 * ((1 : ℕ) : ℝ)) / 3) ≤
          ((pinnedDotProducts x (F.erase x)).card : ℝ) := by
        have hexp1 : ((2 * ((1 : ℕ) : ℝ)) / 3) = (2 : ℝ) / 3 := by norm_num
        rw [hexp1]; linarith
      have hsub' : Subsingleton {z : V // z ≠ v} := by
        rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_subtype_compl]; simp [hV2]
      have hleaf := card_realizedPinnedDotProductWeights_leaf_ge hvu x F (F.erase x) (F.erase x)
        (Finset.erase_subset _ _) (Finset.notMem_erase _ _) (Finset.Subset.refl _) 1
        (fun y _ ↦ @card_realizedPinnedDotProductWeights_pos_of_subsingleton _ _ hsub' _ _ y _)
      rw [mul_one] at hleaf; exact herase_ge.trans (by exact_mod_cast hleaf)
  | k + 2, C_rad, C_F, hC, hCF => by
    obtain ⟨c_leaf_ih, N_leaf_ih, hc_leaf_ih, _, hIH_leaf⟩ :=
      exists_subset_card_realizedPinnedDotProductWeights_lightF_ge (k + 1)
        (C_rad := 4 * C_F) (C_F := 4 * C_F) (by positivity) (by positivity)
    obtain ⟨c_pin, N_pin, hc_pin, hpin⟩ :=
      exists_subset_card_pinnedDotProducts_ge_two_sets
        (C_rad := (2 : ℝ) ^ (5 * (k + 1) + 2) * C_rad) (by positivity)
    let c_leaf : ℝ := (c_pin / 2) * (1 / (2 : ℝ) ^ (5 * (k + 1) + 2)) ^ ((2 : ℝ) / 3) *
      (c_leaf_ih * (1 / 4 : ℝ) ^ ((2 * ((k + 1 : ℕ) : ℝ)) / 3))
    have hc_leaf_pos : 0 < c_leaf := by positivity
    have rec₁ (k₁ : ℕ) (hk₁ : k₁ ≤ k + 1) :=
      exists_subset_card_realizedPinnedDotProductWeights_lightF_ge k₁
        (C_rad := 4 * C_rad) (C_F := 4 * C_F) (by positivity) (by positivity)
    have rec₂ (k₁ k₂ : ℕ) (hk₂ : k₂ ≤ k + 1) :=
      exists_subset_card_realizedPinnedDotProductWeights_lightF_ge k₂
        (C_rad := (2 : ℝ) ^ (5 * k₁ + 2) * C_rad)
        (C_F := (2 : ℝ) ^ (5 * k₁ + 2) * C_F) (by positivity) (by positivity)
    let c₁Of (k₁ : ℕ) : ℝ := if hk₁ : k₁ ≤ k + 1 then (rec₁ k₁ hk₁).choose else 1
    let N₁Of (k₁ : ℕ) : ℕ := if hk₁ : k₁ ≤ k + 1 then (rec₁ k₁ hk₁).choose_spec.choose else 1
    have hc₁Of (k₁ : ℕ) : 0 < c₁Of k₁ := by
      dsimp [c₁Of]
      split_ifs with hk₁
      · exact (rec₁ k₁ hk₁).choose_spec.choose_spec.1
      · exact zero_lt_one
    let c₂Of (k₁ k₂ : ℕ) : ℝ := if hk₂ : k₂ ≤ k + 1 then (rec₂ k₁ k₂ hk₂).choose else 1
    let N₂Of (k₁ k₂ : ℕ) : ℕ :=
      if hk₂ : k₂ ≤ k + 1 then (rec₂ k₁ k₂ hk₂).choose_spec.choose else 1
    have hc₂Of (k₁ k₂ : ℕ) : 0 < c₂Of k₁ k₂ := by
      dsimp [c₂Of]; split_ifs with hk₂
      · exact (rec₂ k₁ k₂ hk₂).choose_spec.choose_spec.1
      · exact zero_lt_one
    let c_split_of (k₁ k₂ : ℕ) : ℝ := (c₁Of k₁ * (1 / 4 : ℝ) ^ ((2 * (k₁ : ℝ)) / 3)) *
      (c₂Of k₁ k₂ * (1 / (2 : ℝ) ^ (5 * k₁ + 2)) ^ ((2 * (k₂ : ℝ)) / 3))
    have hc_split_of_pos : ∀ k₁ k₂, 0 < c_split_of k₁ k₂ := fun k₁ k₂ ↦ by
      have := hc₁Of k₁; have := hc₂Of k₁ k₂; dsimp [c_split_of]; positivity
    let N_split_of (k₁ k₂ : ℕ) : ℕ := 4 * N₁Of k₁ + (2 ^ (5 * k₁ + 2)) * N₂Of k₁ k₂ + 8
    let pairs : Finset (ℕ × ℕ) :=
      (Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter fun p ↦ p.1 + p.2 = k + 2
    have hpairs_ne : pairs.Nonempty := ⟨(1, k + 1), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, by omega⟩⟩
    let c_split : ℝ := pairs.inf' hpairs_ne fun p ↦ c_split_of p.1 p.2
    have hc_split_pos : 0 < c_split := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hc_split_of_pos p.1 p.2
    let N_split : ℕ := pairs.sup' hpairs_ne fun p ↦ N_split_of p.1 p.2
    let B_leaf : ℝ := (2 * (2 : ℝ) ^ (5 * (k + 1) + 2)) / c_pin
    let N_leaf : ℕ := 4 * N_leaf_ih + (2 ^ (5 * (k + 1) + 2)) * N_pin + ⌈B_leaf ^ (3 : ℕ)⌉₊ + 16
    refine ⟨min c_leaf c_split, max N_leaf N_split, lt_min hc_leaf_pos hc_split_pos,
      le_trans (Nat.succ_le_succ (Nat.zero_le _)) (le_max_left _ _), ?_⟩
    intro V _ T hT hk v E F hn_ge hEF hrad_E hrad_F
    classical
    have hV_card : Fintype.card V = k + 3 := by rw [card_vert_eq_edgeSet_add_one hT, hk]
    have hdeg_pos : 1 ≤ T.degree v := by
      have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨y, hy⟩ := exists_ne v; obtain ⟨w⟩ := hT.connected v y
      cases w with
      | nil => exact absurd rfl hy
      | @cons _ u _ hadj _ => exact Finset.card_pos.mpr ⟨u, (T.mem_neighborFinset v u).mpr hadj⟩
    by_cases hdeg1 : T.degree v = 1
    · obtain ⟨E', hE'_sub, hE'_card, hgood⟩ :=
        exists_subset_card_realizedPinnedDotProductWeights_leafStep
          hC hCF hc_leaf_ih hc_pin hIH_leaf hpin T hT hk v hdeg1 E F
          (le_trans (le_max_left _ _) hn_ge) hEF hrad_E hrad_F
      exact ⟨E', hE'_sub, hE'_card, fun x hx ↦
        (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (hgood x hx)⟩
    · have h2_deg : 2 ≤ T.degree v := by omega
      have hnb_pos : 0 < (T.neighborFinset v).card := by change 0 < T.degree v; omega
      obtain ⟨u₀, hu₀_mem⟩ := Finset.card_pos.mp hnb_pos
      have hadj₀ : T.Adj v u₀ := (T.mem_neighborFinset v u₀).mp hu₀_mem
      obtain ⟨hk₁_pos, hk₂_pos, hk_sum⟩ := card_edgeSet_cut_split hT hadj₀ h2_deg
      rw [hk] at hk_sum
      set k₁ : ℕ := Nat.card (cutLeftTree T v u₀).edgeSet
      set k₂ : ℕ := Nat.card (cutRightTree T v u₀).edgeSet
      have hk₁_le : k₁ ≤ k + 1 := by omega
      have hk₂_le : k₂ ≤ k + 1 := by omega
      have hc₁_eq : c₁Of k₁ = (rec₁ k₁ hk₁_le).choose := by unfold c₁Of; split_ifs; rfl
      have hN₁_eq : N₁Of k₁ = (rec₁ k₁ hk₁_le).choose_spec.choose := by unfold N₁Of; split_ifs; rfl
      have hc₂_eq : c₂Of k₁ k₂ = (rec₂ k₁ k₂ hk₂_le).choose := by unfold c₂Of; split_ifs; rfl
      have hN₂_eq : N₂Of k₁ k₂ = (rec₂ k₁ k₂ hk₂_le).choose_spec.choose := by
        unfold N₂Of; split_ifs; rfl
      have hmem_pairs : (k₁, k₂) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hk_sum⟩
      have hc_le : c_split ≤ c_split_of k₁ k₂ :=
        Finset.inf'_le (f := fun p : ℕ × ℕ ↦ c_split_of p.1 p.2) hmem_pairs
      have hN_split_le : N_split_of k₁ k₂ ≤ E.card :=
        (Finset.le_sup' (f := fun p : ℕ × ℕ ↦ N_split_of p.1 p.2) hmem_pairs).trans
          ((le_max_right _ _).trans hn_ge)
      obtain ⟨E'', hE''_sub, hE''_card, hgood⟩ :=
        exists_subset_card_realizedPinnedDotProductWeights_splitStep hk₁_pos hk₂_pos hk_sum
          hC hCF (hc₁Of k₁) (hc₂Of k₁ k₂)
          (fun {W} _ U hU hkU w A B hA hAB hrA hrB ↦ by
            rw [hc₁_eq]
            exact (rec₁ k₁ hk₁_le).choose_spec.choose_spec.2.2
              U hU hkU w A B (hN₁_eq ▸ hA) hAB hrA hrB)
          (fun {W} _ U hU hkU w A B hA hAB hrA hrB ↦ by
            rw [hc₂_eq]
            exact (rec₂ k₁ k₂ hk₂_le).choose_spec.choose_spec.2.2
              U hU hkU w A B (hN₂_eq ▸ hA) hAB hrA hrB)
          T hT v u₀ hadj₀ rfl rfl E F hN_split_le hEF hrad_E hrad_F
      exact ⟨E'', hE''_sub, hE''_card, fun x hx ↦
        (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hc_le)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (hgood x hx)⟩
termination_by k => k

private lemma exists_subset_card_realizedPinnedDotProductWeights_dyadic_aux.{u}
    (k : ℕ) {C_rad : ℝ} (hC : 0 < C_rad) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ {V : Type u} [Fintype V] (T : SimpleGraph V),
        T.IsTree → Nat.card T.edgeSet = k → ∀ (v : V)
        (E F : Finset (EuclideanSpace ℝ (Fin 2))),
          N₀ ≤ E.card → E.card = F.card →
          (∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
            IsLineThroughOrigin ℓ →
              ((by classical exact (E.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
                C_rad * (E.card : ℝ) ^ ((2 : ℝ) / 3)) →
          ∃ E' ⊆ E,
            (1 / (2 : ℝ) ^ (5 * k)) * (E.card : ℝ) ≤ (E'.card : ℝ) ∧
            ∀ x ∈ E',
              c * (E.card : ℝ) ^ ((2 * (k : ℝ)) / 3) ≤
                ((realizedPinnedDotProductWeights T v x F).card : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨1, 1, zero_lt_one, fun {V} _ T hT hk v E F _ _ _ ↦ ?_⟩
    have hV1 : Fintype.card V = 1 := by rw [card_vert_eq_edgeSet_add_one hT, hk]
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨E, Finset.Subset.refl _, by simp, fun x _ ↦ ?_⟩
    have hpos := card_realizedPinnedDotProductWeights_pos_of_subsingleton T v x F
    rw [show (E.card : ℝ) ^ ((2 * ((0 : ℕ) : ℝ)) / 3) = 1 by simp, one_mul]; exact_mod_cast hpos
  · obtain ⟨c_light, N_light, hc_light, _, hlight⟩ :=
      exists_subset_card_realizedPinnedDotProductWeights_lightF_ge.{u} k hC zero_lt_one
    obtain ⟨c_heavy, N_heavy, hc_heavy, _, hheavy⟩ :=
      exists_subset_card_realizedPinnedDotProductWeights_heavyLine_ge hk_pos hC
    refine ⟨min c_light c_heavy, max N_light N_heavy, lt_min hc_light hc_heavy, ?_⟩
    intro V _ T hT hk v E F hn hEF hrad_E
    have hpow_le : (1 / (2 : ℝ) ^ (5 * k)) ≤ (1 / (2 : ℝ) ^ (5 * k - 2)) := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    by_cases hex_heavy : ∃ ℓ : AffineSubspace ℝ E2, IsLineThroughOrigin ℓ ∧
        (E.card : ℝ) ^ ((2 : ℝ) / 3) < ((by classical exact (F.filter (· ∈ ℓ)).card : ℕ) : ℝ)
    · obtain ⟨E', hE'_sub, hE'_card, hgood⟩ :=
        hheavy T hT hk v E F (le_trans (le_max_right _ _) hn) hEF hrad_E hex_heavy
      exact ⟨E', hE'_sub, (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)).trans hE'_card,
        fun x hx ↦ (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (hgood x hx)⟩
    · push Not at hex_heavy
      obtain ⟨E', hE'_sub, hE'_card, hgood⟩ :=
        hlight T hT hk v E F (le_trans (le_max_left _ _) hn) hEF hrad_E fun ℓ hℓ ↦ by
          simpa [hEF] using hex_heavy ℓ hℓ
      exact ⟨E', hE'_sub, (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)).trans hE'_card,
        fun x hx ↦ (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (hgood x hx)⟩

/-- **Leaf-neighbor vertex-role obstruction (`dpTree3arxiv.tex`, line 222)**: in any finite tree `T`
with at least `2` edges, if `v` is a leaf (`T.degree v = 1`) adjacent to `u`, then `2 ≤ T.degree u`,
no graph automorphism of `T` sends `v` to `u`, and for `x ∉ F` no map `f` sending `u ↦ x` is a
pinned dot-product realization of `(T, v)` at `x` in `F`. -/
theorem not_exists_iso_leaf_neighbor_of_two_le_edges {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (hk : 2 ≤ Nat.card T.edgeSet) {v u : V} (hdeg_v : T.degree v = 1) (hvu : T.Adj v u) :
    2 ≤ T.degree u ∧
      (¬ ∃ e : T ≃g T, e v = u) ∧
      ∀ (x : EuclideanSpace ℝ (Fin 2)) (F : Finset (EuclideanSpace ℝ (Fin 2)))
        (w : T.edgeSet → ℝ) (f : V → EuclideanSpace ℝ (Fin 2)),
        x ∉ F → f u = x → ¬ IsPinnedDotProductRealization T v x F w f := by
  classical
  obtain ⟨u₀, _, huniq_v⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_v
  have hu_eq : u = u₀ := huniq_v u hvu
  have hcard_V : 3 ≤ Fintype.card V := by have := card_vert_eq_edgeSet_add_one hT; omega
  have hsdiff_pos : 0 < (Finset.univ \ ({v, u} : Finset V)).card := by
    have hle2 : ({v, u} : Finset V).card ≤ 2 := Finset.card_le_two
    have hs := Finset.le_card_sdiff ({v, u} : Finset V) Finset.univ
    rw [Finset.card_univ] at hs; omega
  obtain ⟨z, hz_mem⟩ := Finset.card_pos.mp hsdiff_pos
  have hzv : z ≠ v := fun h ↦ (Finset.mem_sdiff.mp hz_mem).2 (by simp [h])
  have hzu : z ≠ u := fun h ↦ (Finset.mem_sdiff.mp hz_mem).2 (by simp [h])
  obtain ⟨p_raw⟩ := hT.connected v z
  let p : T.Path v z := p_raw.toPath
  obtain ⟨w, hwv, huw⟩ : ∃ w : V, w ≠ v ∧ T.Adj u w := by
    cases hwalk : (p : T.Walk v z) with
    | nil => exact absurd rfl hzv.symm
    | @cons _ y₁ _ hvy₁ rest =>
      have hp_path : (Walk.cons hvy₁ rest).IsPath := hwalk ▸ p.2
      have hv_notMem : v ∉ rest.support := (Walk.cons_isPath_iff hvy₁ rest).mp hp_path |>.2
      have hy₁_eq : y₁ = u := (huniq_v y₁ hvy₁).trans hu_eq.symm
      cases rest with
      | nil => exact absurd hy₁_eq hzu
      | @cons _ w _ hy₁w rest₂ =>
        exact ⟨w, fun h ↦ hv_notMem (by rw [← h]; simp [Walk.support_cons]), hy₁_eq ▸ hy₁w⟩
  have hdeg_u : 2 ≤ T.degree u := by
    have hsub : ({v, w} : Finset V) ⊆ T.neighborFinset u := fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with hy_eq | hy'
      · rw [hy_eq]; exact (T.mem_neighborFinset u v).mpr hvu.symm
      · rw [Finset.mem_singleton.mp hy']; exact (T.mem_neighborFinset u w).mpr huw
    have hpair : ({v, w} : Finset V).card = 2 := Finset.card_pair hwv.symm
    exact hpair ▸ Finset.card_le_card hsub
  refine ⟨hdeg_u, ?_,
    fun x F wt f hxF hfu hreal ↦ hxF (hfu ▸ hreal.2.2.1 u (T.ne_of_adj hvu).symm)⟩
  rintro ⟨e, hev⟩
  have hadj1 : T.Adj v (e.symm v) := by
    refine e.map_rel_iff.mp ?_; rw [hev, e.apply_symm_apply]; exact hvu.symm
  have hadj2 : T.Adj v (e.symm w) := by
    refine e.map_rel_iff.mp ?_; rw [hev, e.apply_symm_apply]; exact huw
  have heq_symm : e.symm v = e.symm w := (huniq_v _ hadj1).trans (huniq_v _ hadj2).symm
  exact hwv (e.symm.injective heq_symm).symm

/-- **High-density form of Theorem 2.5**: for any `k : ℕ`, `C_rad > 0`, and
`ε > 0`, there exist `c > 0` and `N₀ : ℕ` such that for any finite tree `T` on `k` edges, root
vertex `v`, and equal-size planar point sets `E, F` with `|E| = |F| ≥ N₀` where every line through
the origin contains at most `C_rad * |E|^(2/3)` points of `E`, there is a subset `E' ⊆ E` with
`(1 - ε) * |E| ≤ |E'|` such that every `x ∈ E'` determines at least `c * |E|^(2k/3)` distinct
dot-product edge-weight `k`-tuples for `(T, v)` in `F`. -/
theorem exists_subset_card_realizedPinnedDotProductWeights_one_sub_eps_ge.{u}
    (k : ℕ) {C_rad ε : ℝ} (hC : 0 < C_rad) (hε : 0 < ε) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ {V : Type u} [Fintype V] (T : SimpleGraph V),
        T.IsTree → Nat.card T.edgeSet = k → ∀ (v : V)
        (E F : Finset (EuclideanSpace ℝ (Fin 2))),
          N₀ ≤ E.card → E.card = F.card →
          (∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
            IsLineThroughOrigin ℓ →
              ((by classical exact (E.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
                C_rad * (E.card : ℝ) ^ ((2 : ℝ) / 3)) →
          ∃ E' ⊆ E,
            (1 - ε) * (E.card : ℝ) ≤ (E'.card : ℝ) ∧
            ∀ x ∈ E',
              c * (E.card : ℝ) ^ ((2 * (k : ℝ)) / 3) ≤
                ((realizedPinnedDotProductWeights T v x F).card : ℝ) := by
  let ε₀ : ℝ := min ε (1 / 2)
  have hε₀ : 0 < ε₀ := lt_min hε (by norm_num)
  let C_scale : ℝ := max 1 (1 / ε₀)
  have hC_scale_ge1 : 1 ≤ C_scale := le_max_left _ _
  have hC_scale_pos : 0 < C_scale := lt_of_lt_of_le zero_lt_one hC_scale_ge1
  obtain ⟨c₁, N₁, hc₁, haux⟩ :=
    exists_subset_card_realizedPinnedDotProductWeights_dyadic_aux.{u} k
      (C_rad := C_scale * C_rad) (mul_pos hC_scale_pos hC)
  let c : ℝ := c₁ * ε₀ ^ ((2 * (k : ℝ)) / 3)
  let N₀ : ℕ := ⌈((max N₁ 1 : ℕ) : ℝ) / ε₀⌉₊ + 2
  refine ⟨c, N₀, by positivity, ?_⟩
  intro V _ T hT hk v E F hn_ge hEF hrad_E
  classical
  set n : ℕ := E.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let P : E2 → Prop := fun x ↦
    c * (n : ℝ) ^ ((2 * (k : ℝ)) / 3) ≤
      ((realizedPinnedDotProductWeights T v x F).card : ℝ)
  let E' : Finset E2 := E.filter P
  let B : Finset E2 := E.filter fun x ↦ ¬ P x
  have hpart_nat : E'.card + B.card = n := Finset.card_filter_add_card_filter_not _
  have hpart : (E'.card : ℝ) + (B.card : ℝ) = (n : ℝ) := by exact_mod_cast hpart_nat
  refine ⟨E', Finset.filter_subset _ _, ?_, fun x hx ↦ (Finset.mem_filter.mp hx).2⟩
  have hε_le : (1 - ε) * (n : ℝ) ≤ (1 - ε₀) * (n : ℝ) := by
    have : ε₀ ≤ ε := min_le_left _ _
    nlinarith
  refine hε_le.trans ?_
  by_contra hlt
  push Not at hlt
  have hB_gt : ε₀ * (n : ℝ) < (B.card : ℝ) := by linarith
  have hn_gt_div : ((max N₁ 1 : ℕ) : ℝ) / ε₀ < (n : ℝ) := by
    have hceil : (⌈((max N₁ 1 : ℕ) : ℝ) / ε₀⌉₊ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn_ge
    linarith [Nat.le_ceil (((max N₁ 1 : ℕ) : ℝ) / ε₀)]
  have hB_gt_max : ((max N₁ 1 : ℕ) : ℝ) < (B.card : ℝ) := by
    have := (div_lt_iff₀ hε₀).mp hn_gt_div
    linarith
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := lt_trans (mul_pos hε₀ hn_pos) hB_gt
  have hN₁_le_B : N₁ ≤ B.card :=
    (le_max_left N₁ 1).trans (le_of_lt (Nat.cast_lt.mp hB_gt_max))
  have hn_le_CB : (n : ℝ) ≤ C_scale * (B.card : ℝ) := by
    have hdiv : (n : ℝ) ≤ (1 / ε₀) * (B.card : ℝ) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀' hε₀]
      exact hB_gt.le
    exact hdiv.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) hB_pos.le)
  have hrad_B := radialLineBound_of_subset_of_card_le
    (Finset.filter_subset _ E) hC.le hC_scale_ge1 hB_pos hn_le_CB hrad_E
  have hB_le_F : B.card ≤ F.card := hEF ▸ Finset.card_le_card (Finset.filter_subset _ E)
  obtain ⟨F_B, hFB_sub, hFB_card⟩ := Finset.exists_subset_card_eq hB_le_F
  obtain ⟨B', hB'_sub, hB'_card, hB'_good⟩ :=
    haux T hT hk v B F_B hN₁_le_B hFB_card.symm hrad_B
  have hB'_pos : 0 < B'.card := by
    have h1 : (0 : ℝ) < (1 / (2 : ℝ) ^ (5 * k)) * (B.card : ℝ) := by positivity
    exact Nat.cast_pos.mp (h1.trans_le hB'_card)
  obtain ⟨x, hxB'⟩ := Finset.card_pos.mp hB'_pos
  have hxB : x ∈ B := hB'_sub hxB'
  have hx_FB := hB'_good x hxB'
  have hmono : ((realizedPinnedDotProductWeights T v x F_B).card : ℝ) ≤
      ((realizedPinnedDotProductWeights T v x F).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (realizedPinnedDotProductWeights_mono T v x hFB_sub)
  have hrpow := rpow_mul_scale_le (exp := (2 * (k : ℝ)) / 3)
    hn_pos hε₀ (by positivity) hB_gt.le
  have hx_F : c * (n : ℝ) ^ ((2 * (k : ℝ)) / 3) ≤
      ((realizedPinnedDotProductWeights T v x F).card : ℝ) := by
    calc c * (n : ℝ) ^ ((2 * (k : ℝ)) / 3)
        = c₁ * (ε₀ ^ ((2 * (k : ℝ)) / 3) * (n : ℝ) ^ ((2 * (k : ℝ)) / 3)) := by
            dsimp [c]; ring
      _ ≤ c₁ * (B.card : ℝ) ^ ((2 * (k : ℝ)) / 3) :=
            mul_le_mul_of_nonneg_left hrpow hc₁.le
      _ ≤ ((realizedPinnedDotProductWeights T v x F_B).card : ℝ) := hx_FB
      _ ≤ ((realizedPinnedDotProductWeights T v x F).card : ℝ) := hmono
  exact (Finset.mem_filter.mp hxB).2 hx_F

/-- **Theorem 2.5 (`\label{tech1}`, `dpTree3arxiv.tex` lines 215–217)**: for any `k : ℕ` and
`C_rad > 0`, there exist `c > 0` and `N₀ : ℕ` such that for any finite tree `T` on `k` edges,
root vertex `v`, and equal-size planar point sets `E, F` with `|E| = |F| ≥ N₀` where every line
through the origin contains at most `C_rad * |E|^(2/3)` points of `E`, there is a subset `E' ⊆ E`
with `|E'| ≥ (1 / 2 ^ k) * |E|` such that every `x ∈ E'` determines at least `c * |E|^(2k/3)`
distinct dot-product edge-weight `k`-tuples for `(T, v)` in `F`. -/
theorem exists_subset_card_realizedPinnedDotProductWeights_ge.{u}
    (k : ℕ) {C_rad : ℝ} (hC : 0 < C_rad) :
    ∃ (c : ℝ) (N₀ : ℕ), 0 < c ∧
      ∀ {V : Type u} [Fintype V] (T : SimpleGraph V),
        T.IsTree → Nat.card T.edgeSet = k → ∀ (v : V)
        (E F : Finset (EuclideanSpace ℝ (Fin 2))),
          N₀ ≤ E.card → E.card = F.card →
          (∀ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
            IsLineThroughOrigin ℓ →
              ((by classical exact (E.filter (· ∈ ℓ)).card : ℕ) : ℝ) ≤
                C_rad * (E.card : ℝ) ^ ((2 : ℝ) / 3)) →
          ∃ E' ⊆ E,
            (1 / (2 : ℝ) ^ k) * (E.card : ℝ) ≤ (E'.card : ℝ) ∧
            ∀ x ∈ E',
              c * (E.card : ℝ) ^ ((2 * (k : ℝ)) / 3) ≤
                ((realizedPinnedDotProductWeights T v x F).card : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · refine ⟨1, 1, zero_lt_one, fun {V} _ T hT hk v E F _ _ _ ↦ ?_⟩
    have hV1 : Fintype.card V = 1 := by rw [card_vert_eq_edgeSet_add_one hT, hk]
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨E, Finset.Subset.refl _, by simp, fun x _ ↦ ?_⟩
    have hpos := card_realizedPinnedDotProductWeights_pos_of_subsingleton T v x F
    rw [show (E.card : ℝ) ^ ((2 * ((0 : ℕ) : ℝ)) / 3) = 1 by simp, one_mul]; exact_mod_cast hpos
  · obtain ⟨c, N₀, hc, hhalf⟩ :=
      exists_subset_card_realizedPinnedDotProductWeights_one_sub_eps_ge.{u} k hC
        (ε := 1 / 2) (by norm_num)
    refine ⟨c, N₀, hc, fun {V} _ T hT hk v E F hn hEF hrad_E ↦ ?_⟩
    obtain ⟨E', hE'_sub, hE'_card, hgood⟩ := hhalf T hT hk v E F hn hEF hrad_E
    have hpow_le : (1 / (2 : ℝ) ^ k) ≤ 1 - (1 / 2 : ℝ) := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / (2 : ℝ) ^ (1 : ℕ) by norm_num,
        one_div_le_one_div (by positivity) (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) hk_pos
    exact ⟨E', hE'_sub,
      (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)).trans hE'_card, hgood⟩

end PinnedDotProductTreesTheorem

end Papers.arxiv_2409_09683
