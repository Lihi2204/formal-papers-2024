module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrzej Dudek, Jarosław Grytczuk, Andrzej Ruciński, "Largest bipartite sub-matchings of a random
ordered matching or a problem with socks", arXiv:2402.02223v1, https://arxiv.org/abs/2402.02223.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2402_02223.EdgeLength

/-!
# Exact Expectations for Random Ordered Matchings

Exact single-edge containment probability, expected sockuence `E[X_k^{(r)}]`, expected average
sockuence `E[X̄^{(r)}]`, and expected normalized edge length `E[L̄^{(r)}]` for Andrzej Dudek,
Jarosław Grytczuk, and Andrzej Ruciński, *Largest bipartite sub-matchings of a random ordered
matching or a problem with socks* (`arXiv:2402.02223v1`, `main.tex`).

## Main declarations

- `Papers.arxiv_2402_02223.OrderedMatching.uniformMeasure_real_mem_parts`: single-edge
  containment probability `1 / (r * n - 1).choose (r - 1)`.
- `Papers.arxiv_2402_02223.OrderedMatching.integral_sockuence`,
  `Papers.arxiv_2402_02223.OrderedMatching.integral_sockuence_two`,
  `Papers.arxiv_2402_02223.OrderedMatching.integral_sockuence_eq_mul_one_sub`: exact formula
  for `E[X_k^{(r)}]`, its `r = 2` specialization, and its ratio form.
- `Papers.arxiv_2402_02223.OrderedMatching.integral_avgSockuence`,
  `Papers.arxiv_2402_02223.OrderedMatching.integral_avgSockuence_two`,
  `Papers.arxiv_2402_02223.OrderedMatching.integral_avgLength`,
  `Papers.arxiv_2402_02223.OrderedMatching.integral_avgLength_two`: exact expectations
  `E[X̄^{(r)}]` and `E[L̄^{(r)}]` (for general `r ≥ 1` and `r = 2`).

## Source correspondence

- `main.tex`:
  - Section 1 (`lines 330–403`): expectation parts of `thm1:r=2`, `thm1:general`, `thm1:r=2,L`,
    `thm1:general,L`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_02223

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Nat

namespace OrderedMatching

/-! ### 1. Single-Edge Containment Probability and Expected Sockuence -/

section SingleEdgeAndSockuence

private lemma exists_perm_map_finset_eq {N : ℕ} {e₁ e₂ : Finset (Fin N)} (hcard : #e₁ = #e₂) :
    ∃ π : Equiv.Perm (Fin N), e₁.map π.toEmbedding = e₂ := by
  let φ₁ : e₁ ≃ e₂ := Fintype.equivOfCardEq (by simpa [Fintype.card_coe] using hcard)
  have hcomp : #(Finset.univ \ e₁) = #(Finset.univ \ e₂) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard]
  let φ₂ : (Finset.univ \ e₁ : Finset (Fin N)) ≃ (Finset.univ \ e₂ : Finset (Fin N)) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hcomp)
  let f : Fin N → Fin N := fun x ↦
    if hx : x ∈ e₁ then (φ₁ ⟨x, hx⟩).1
    else (φ₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
  let g : Fin N → Fin N := fun y ↦
    if hy : y ∈ e₂ then (φ₁.symm ⟨y, hy⟩).1
    else (φ₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1
  have hf_mem : ∀ x, x ∈ e₁ → f x ∈ e₂ := fun x hx ↦ by
    dsimp [f]; rw [dite_eq_left hx]; exact (φ₁ ⟨x, hx⟩).2
  have hf_notMem : ∀ x, x ∉ e₁ → f x ∉ e₂ := fun x hx ↦ by
    dsimp [f]; rw [dite_eq_right hx]
    exact (Finset.mem_sdiff.mp (φ₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2).2
  have hg_mem : ∀ y, y ∈ e₂ → g y ∈ e₁ := fun y hy ↦ by
    dsimp [g]; rw [dite_eq_left hy]; exact (φ₁.symm ⟨y, hy⟩).2
  have hg_notMem : ∀ y, y ∉ e₂ → g y ∉ e₁ := fun y hy ↦ by
    dsimp [g]; rw [dite_eq_right hy]
    exact (Finset.mem_sdiff.mp (φ₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).2).2
  let π : Equiv.Perm (Fin N) :=
    { toFun := f
      invFun := g
      left_inv := fun x ↦ by
        by_cases hx : x ∈ e₁
        · have hfx_eq : f x = (φ₁ ⟨x, hx⟩).1 := by dsimp [f]; rw [dite_eq_left hx]
          have hfx : f x ∈ e₂ := hf_mem x hx
          have hsub : (⟨f x, hfx⟩ : e₂) = φ₁ ⟨x, hx⟩ := Subtype.ext hfx_eq
          dsimp [g]
          rw [dite_eq_left hfx, hsub]
          exact congrArg Subtype.val (φ₁.symm_apply_apply ⟨x, hx⟩)
        · have hfx_eq : f x = (φ₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1 := by
            dsimp [f]; rw [dite_eq_right hx]
          have hfx : f x ∉ e₂ := hf_notMem x hx
          have hsub : (⟨f x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ (f x), hfx⟩⟩ :
              (Finset.univ \ e₂ : Finset (Fin N))) =
              φ₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩ := Subtype.ext hfx_eq
          dsimp [g]
          rw [dite_eq_right hfx, hsub]
          exact congrArg Subtype.val
            (φ₂.symm_apply_apply ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩)
      right_inv := fun y ↦ by
        by_cases hy : y ∈ e₂
        · have hgy_eq : g y = (φ₁.symm ⟨y, hy⟩).1 := by dsimp [g]; rw [dite_eq_left hy]
          have hgy : g y ∈ e₁ := hg_mem y hy
          have hsub : (⟨g y, hgy⟩ : e₁) = φ₁.symm ⟨y, hy⟩ := Subtype.ext hgy_eq
          dsimp [f]
          rw [dite_eq_left hgy, hsub]
          exact congrArg Subtype.val (φ₁.apply_symm_apply ⟨y, hy⟩)
        · have hgy_eq :
              g y = (φ₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩).1 := by
            dsimp [g]; rw [dite_eq_right hy]
          have hgy : g y ∉ e₁ := hg_notMem y hy
          have hsub : (⟨g y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ (g y), hgy⟩⟩ :
              (Finset.univ \ e₁ : Finset (Fin N))) =
              φ₂.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩ := Subtype.ext hgy_eq
          dsimp [f]
          rw [dite_eq_right hgy, hsub]
          exact congrArg Subtype.val
            (φ₂.apply_symm_apply ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩⟩) }
  refine ⟨π, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hf_mem x hx
  · intro hy
    refine ⟨g y, hg_mem y hy, ?_⟩
    exact π.right_inv y

private lemma card_filter_mem_parts_eq {r n : ℕ} {e₁ e₂ : Finset (Fin (r * n))}
    (hcard : #e₁ = #e₂) :
    #(Finset.univ.filter fun M : OrderedMatching r n ↦ e₁ ∈ M.parts) =
      #(Finset.univ.filter fun M : OrderedMatching r n ↦ e₂ ∈ M.parts) := by
  obtain ⟨π, hπ⟩ := exists_perm_map_finset_eq hcard
  refine Finset.card_bij (fun M _ ↦ π • M) (fun M hM ↦ ?_) (fun M₁ _ M₂ _ h ↦ ?_)
    (fun M₂ hM₂ ↦ ?_)
  · rw [Finset.mem_filter] at hM ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [mem_parts_smul_iff]
    exact ⟨e₁, hM.2, hπ⟩
  · exact MulAction.injective π h
  · refine ⟨π⁻¹ • M₂, ?_, by simp⟩
    rw [Finset.mem_filter] at hM₂ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have he2 : e₂ ∈ (π • (π⁻¹ • M₂)).parts := by simpa using hM₂.2
    rw [mem_parts_smul_iff] at he2
    rcases he2 with ⟨f, hf, hfe⟩
    rw [← hπ] at hfe
    rwa [← Finset.map_inj.mp hfe]

private lemma mul_choose_eq_mul_choose {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (r * n) * (r * n - 1).choose (r - 1) = r * (r * n).choose r := by
  have h1 : (r * n - 1) + 1 = r * n := Nat.sub_add_cancel (Nat.mul_pos hr hn)
  have h2 : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  have h := Nat.add_one_mul_choose_eq (r * n - 1) (r - 1)
  rw [h1, h2] at h
  linarith

/-- For `1 ≤ r`, `1 ≤ n`, and any `r`-element subset `e ⊆ Fin (r * n)`, the probability that `e`
appears as an edge of a uniform random ordered `r`-matching is `1 / (r * n - 1).choose (r - 1)`.
-/
theorem uniformMeasure_real_mem_parts {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {e : Finset (Fin (r * n))} (he : #e = r) :
    (uniformMeasure r n).real {M | e ∈ M.parts} = ((r * n - 1).choose (r - 1) : ℝ)⁻¹ := by
  classical
  let C : ℕ := #(Finset.univ.filter fun M : OrderedMatching r n ↦ e ∈ M.parts)
  let S : Finset (Finset (Fin (r * n))) := Finset.univ.powersetCard r
  have hleft : ∑ f ∈ S, #(Finset.univ.filter fun M : OrderedMatching r n ↦ f ∈ M.parts) =
      (r * n).choose r * C := by
    rw [Finset.sum_congr rfl fun f hf ↦
      card_filter_mem_parts_eq ((Finset.mem_powersetCard.mp hf).2.trans he.symm),
      Finset.sum_const, smul_eq_mul]
    congr 1
    simp [Finset.card_powersetCard]
  have hright : ∑ f ∈ S, #(Finset.univ.filter fun M : OrderedMatching r n ↦ f ∈ M.parts) =
      Fintype.card (OrderedMatching r n) * n := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    calc ∑ M : OrderedMatching r n, ∑ f ∈ S, (if f ∈ M.parts then 1 else 0)
        = ∑ M : OrderedMatching r n, #(S.filter (· ∈ M.parts)) := by
            simp_rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ M : OrderedMatching r n, #M.parts := by
            refine Finset.sum_congr rfl fun M _ ↦ congrArg Finset.card ?_
            ext f
            simp only [Finset.mem_filter, S, Finset.mem_powersetCard, Finset.subset_univ,
              true_and, and_iff_right_iff_imp]
            exact M.card_mem_parts
      _ = ∑ _M : OrderedMatching r n, n := Finset.sum_congr rfl fun M _ ↦ M.card_parts hr
      _ = Fintype.card (OrderedMatching r n) * n := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hmul_nat : C * (r * n - 1).choose (r - 1) = Fintype.card (OrderedMatching r n) := by
    have hrn_pos : 0 < r * n := Nat.mul_pos hr hn
    apply Nat.eq_of_mul_eq_mul_left hrn_pos
    calc (r * n) * (C * (r * n - 1).choose (r - 1))
        = C * ((r * n) * (r * n - 1).choose (r - 1)) := by ring
      _ = C * (r * (r * n).choose r) := by rw [mul_choose_eq_mul_choose hr hn]
      _ = r * ((r * n).choose r * C) := by ring
      _ = r * (Fintype.card (OrderedMatching r n) * n) := by rw [← hleft, hright]
      _ = (r * n) * Fintype.card (OrderedMatching r n) := by ring
  rw [uniformMeasure_real_setOf]
  have hcard_pos : (0 : ℝ) < (Fintype.card (OrderedMatching r n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hch_pos : (0 : ℝ) < ((r * n - 1).choose (r - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right (Nat.le_mul_of_pos_right r hn) 1)
  have hmul_real : (C : ℝ) * ((r * n - 1).choose (r - 1) : ℝ) =
      (Fintype.card (OrderedMatching r n) : ℝ) := by
    exact_mod_cast hmul_nat
  rw [div_eq_iff hcard_pos.ne']
  calc (C : ℝ)
      = ((C : ℝ) * ((r * n - 1).choose (r - 1) : ℝ)) *
          ((r * n - 1).choose (r - 1) : ℝ)⁻¹ := (mul_inv_cancel_right₀ hch_pos.ne' (C : ℝ)).symm
    _ = ((r * n - 1).choose (r - 1) : ℝ)⁻¹ * (Fintype.card (OrderedMatching r n) : ℝ) := by
        rw [hmul_real, mul_comm]

/-- Expected `k`-th sockuence entry under the uniform ordered `r`-matching measure (`1 ≤ r`,
`1 ≤ n`, `k ≤ r * n`): `E[X_k^{(r)}] = k - r * k.choose r / (r * n - 1).choose (r - 1)`. -/
theorem integral_sockuence {r n k : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (hk : k ≤ r * n) :
    ∫ M, (M.sockuence k : ℝ) ∂uniformMeasure r n =
      (k : ℝ) - (r : ℝ) * ((k.choose r : ℝ) / ((r * n - 1).choose (r - 1) : ℝ)) := by
  classical
  have hle : ∀ M : OrderedMatching r n,
      r * #(M.parts.filter (· ⊆ prefixFinset (r * n) k)) ≤ k := by
    intro M
    have hdisj : (M.parts.filter (· ⊆ prefixFinset (r * n) k) :
        Set (Finset (Fin (r * n)))).PairwiseDisjoint id := fun e₁ he₁ e₂ he₂ hne ↦
      M.toFinpartition.disjoint (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).1
        (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).1 hne
    have hbi : (M.parts.filter (· ⊆ prefixFinset (r * n) k)).biUnion id ⊆
        prefixFinset (r * n) k := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
      exact (Finset.mem_filter.mp he).2 hxe
    have hcard_bi : #((M.parts.filter (· ⊆ prefixFinset (r * n) k)).biUnion id) =
        r * #(M.parts.filter (· ⊆ prefixFinset (r * n) k)) := by
      have hsum_r : ∑ u ∈ M.parts.filter (· ⊆ prefixFinset (r * n) k), #(id u) =
          ∑ _u ∈ M.parts.filter (· ⊆ prefixFinset (r * n) k), r :=
        Finset.sum_congr rfl fun e he ↦ M.card_mem_parts (Finset.mem_filter.mp he).1
      rw [Finset.card_biUnion hdisj, hsum_r, Finset.sum_const, smul_eq_mul, mul_comm]
    calc r * #(M.parts.filter (· ⊆ prefixFinset (r * n) k))
        = #((M.parts.filter (· ⊆ prefixFinset (r * n) k)).biUnion id) := hcard_bi.symm
      _ ≤ #(prefixFinset (r * n) k) := Finset.card_le_card hbi
      _ = k := by rw [card_prefixFinset, min_eq_left hk]
  have hsub_real : ∀ M : OrderedMatching r n, (M.sockuence k : ℝ) =
      (k : ℝ) - (r : ℝ) * (#(M.parts.filter (· ⊆ prefixFinset (r * n) k)) : ℝ) := by
    intro M
    rw [M.sockuence_eq_sub_mul_card_subset, min_eq_left hk, Nat.cast_sub (hle M), Nat.cast_mul]
  have hsub_eq : ∀ M : OrderedMatching r n,
      #(M.parts.filter (· ⊆ prefixFinset (r * n) k)) =
        ∑ e ∈ (prefixFinset (r * n) k).powersetCard r, if e ∈ M.parts then 1 else 0 := by
    intro M
    have hflt : M.parts.filter (· ⊆ prefixFinset (r * n) k) =
        ((prefixFinset (r * n) k).powersetCard r).filter (· ∈ M.parts) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨heM, heSub⟩ ↦ ⟨⟨heSub, M.card_mem_parts heM⟩, heM⟩,
        fun ⟨⟨heSub, _⟩, heM⟩ ↦ ⟨heM, heSub⟩⟩
    rw [hflt, Finset.card_filter]
  have hsum_sub :
      (Fintype.card (OrderedMatching r n) : ℝ)⁻¹ *
          ∑ M : OrderedMatching r n, (#(M.parts.filter (· ⊆ prefixFinset (r * n) k)) : ℝ) =
        (k.choose r : ℝ) / ((r * n - 1).choose (r - 1) : ℝ) := by
    simp_rw [hsub_eq, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ e ∈ (prefixFinset (r * n) k).powersetCard r,
        (Fintype.card (OrderedMatching r n) : ℝ)⁻¹ *
            ∑ M : OrderedMatching r n, (if e ∈ M.parts then (1 : ℝ) else 0) =
          ((r * n - 1).choose (r - 1) : ℝ)⁻¹ := by
      intro e he
      have hcard_e : #e = r := (Finset.mem_powersetCard.mp he).2
      have hprob := uniformMeasure_real_mem_parts hr hn hcard_e
      rw [uniformMeasure_real_setOf] at hprob
      have hcnt : (∑ M : OrderedMatching r n, if e ∈ M.parts then (1 : ℝ) else 0) =
          ((#(Finset.univ.filter fun M : OrderedMatching r n ↦ e ∈ M.parts) : ℕ) : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        simp
      rw [hcnt, ← div_eq_inv_mul, hprob]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
      card_prefixFinset, min_eq_left hk, div_eq_mul_inv]
  rw [integral_uniformMeasure, smul_eq_mul]
  simp_rw [hsub_real, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, mul_sub]
  have hcard_ne : (Fintype.card (OrderedMatching r n) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr Fintype.card_pos).ne'
  calc (Fintype.card (OrderedMatching r n) : ℝ)⁻¹ *
        ((Fintype.card (OrderedMatching r n) : ℝ) * (k : ℝ)) -
      (Fintype.card (OrderedMatching r n) : ℝ)⁻¹ *
        ((r : ℝ) * ∑ M : OrderedMatching r n,
          (#(M.parts.filter (· ⊆ prefixFinset (r * n) k)) : ℝ))
      = (k : ℝ) - (r : ℝ) * ((Fintype.card (OrderedMatching r n) : ℝ)⁻¹ *
          ∑ M : OrderedMatching r n,
            (#(M.parts.filter (· ⊆ prefixFinset (r * n) k)) : ℝ)) := by
        rw [inv_mul_cancel_left₀ hcard_ne, mul_left_comm]
    _ = (k : ℝ) - (r : ℝ) * ((k.choose r : ℝ) / ((r * n - 1).choose (r - 1) : ℝ)) := by
        rw [hsum_sub]

/-- Expected `k`-th sockuence entry for `r = 2` (`1 ≤ n`, `k ≤ 2 * n`):
`E[X_k] = k * (2 * n - k) / (2 * n - 1)`. -/
theorem integral_sockuence_two {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ 2 * n) :
    ∫ M, (M.sockuence k : ℝ) ∂uniformMeasure 2 n =
      (k : ℝ) * ((2 * n : ℝ) - k) / (2 * (n : ℝ) - 1) := by
  rw [integral_sockuence (by omega) hn hk]
  have hden_nat : 1 ≤ 2 * n := by omega
  have hden_pos : 2 * (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hch1 : (((2 * n - 1).choose (2 - 1) : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    simp only [Nat.reduceSubDiff, Nat.choose_one_right]
    rw [Nat.cast_sub hden_nat]
    push_cast
    ring
  have hch2 : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    have h2 : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have h2r : (2 : ℝ) * (k.choose 2 : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast h2
      rw [h2r, Nat.cast_mul, Nat.cast_sub hkpos, Nat.cast_one]
  rw [hch1]
  calc (k : ℝ) - (2 : ℝ) * ((k.choose 2 : ℝ) / (2 * (n : ℝ) - 1))
      = (k : ℝ) - ((2 : ℝ) * (k.choose 2 : ℝ)) / (2 * (n : ℝ) - 1) := by ring
    _ = (k : ℝ) - (k : ℝ) * ((k : ℝ) - 1) / (2 * (n : ℝ) - 1) := by rw [hch2]
    _ = (k : ℝ) * ((2 * n : ℝ) - k) / (2 * (n : ℝ) - 1) := by
        field_simp
        ring

/-- Ratio form of the expected `k`-th sockuence entry (`1 ≤ r`, `1 ≤ n`, `1 ≤ k ≤ r * n`):
`E[X_k^{(r)}] = k * (1 - (k - 1).choose (r - 1) / (r * n - 1).choose (r - 1))`. -/
theorem integral_sockuence_eq_mul_one_sub {r n k : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ r * n) :
    ∫ M, (M.sockuence k : ℝ) ∂uniformMeasure r n =
      (k : ℝ) * (1 - ((k - 1).choose (r - 1) : ℝ) / ((r * n - 1).choose (r - 1) : ℝ)) := by
  rw [integral_sockuence hr hn hk2]
  have hmul : r * k.choose r = k * (k - 1).choose (r - 1) := by
    have h := Nat.add_one_mul_choose_eq (k - 1) (r - 1)
    rw [Nat.sub_add_cancel hk1, Nat.sub_add_cancel hr] at h
    linarith
  have hmulR : (r : ℝ) * (k.choose r : ℝ) = (k : ℝ) * ((k - 1).choose (r - 1) : ℝ) := by
    exact_mod_cast hmul
  calc (k : ℝ) - (r : ℝ) * ((k.choose r : ℝ) / ((r * n - 1).choose (r - 1) : ℝ))
      = (k : ℝ) - ((r : ℝ) * (k.choose r : ℝ)) / ((r * n - 1).choose (r - 1) : ℝ) := by ring
    _ = (k : ℝ) - ((k : ℝ) * ((k - 1).choose (r - 1) : ℝ)) /
          ((r * n - 1).choose (r - 1) : ℝ) := by rw [hmulR]
    _ = (k : ℝ) * (1 - ((k - 1).choose (r - 1) : ℝ) /
          ((r * n - 1).choose (r - 1) : ℝ)) := by ring

end SingleEdgeAndSockuence

/-! ### 2. Exact Expectations of Average Sockuence and Average Edge Length -/

section AverageExpectations

/-- Exact expectation of the average sockuence `X̄^{(r)}` for `1 ≤ r`, `1 ≤ n`:
`E[X̄^{(r)}] = (r - 1) * (r * n + 1) / (2 * (r + 1))`. -/
theorem integral_avgSockuence {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    ∫ M, M.avgSockuence ∂uniformMeasure r n =
      ((r - 1 : ℝ) * (r * n + 1 : ℝ)) / (2 * (r + 1 : ℝ)) := by
  have hrn : 1 ≤ r * n := Nat.mul_pos hr hn
  have hdrop : ∀ M : OrderedMatching r n,
      ∑ k ∈ Finset.Icc 1 (r * n), (M.sockuence k : ℝ) =
        ∑ k ∈ Finset.Icc 1 (r * n - 1), (M.sockuence k : ℝ) := by
    intro M
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hrn,
      M.sockuence_eq_zero_of_le le_rfl, Nat.cast_zero, add_zero]
    have hIco : Finset.Ico 1 (r * n) = Finset.Icc 1 (r * n - 1) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco]
  have hsum_id : ∑ k ∈ Finset.Icc 1 (r * n - 1), (k : ℝ) =
      ((r * n : ℝ) * ((r * n : ℝ) - 1)) / 2 := by
    have h0 : Finset.range (r * n) = insert 0 (Finset.Icc 1 (r * n - 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hid_nat : 2 * ∑ k ∈ Finset.Icc 1 (r * n - 1), k = (r * n) * (r * n - 1) := by
      have hsum0 : ∑ k ∈ Finset.Icc 1 (r * n - 1), k = ∑ k ∈ Finset.range (r * n), k := by
        rw [h0, Finset.sum_insert (by simp), zero_add]
      rw [hsum0, mul_comm, Finset.sum_range_id_mul_two]
    have hcast : (2 : ℝ) * ∑ k ∈ Finset.Icc 1 (r * n - 1), (k : ℝ) =
        ((r * n * (r * n - 1) : ℕ) : ℝ) := by
      simpa [Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ) hid_nat
    rw [Nat.cast_mul, Nat.cast_sub hrn, Nat.cast_one] at hcast
    push_cast at hcast
    linarith
  have hsum_ch : ∑ k ∈ Finset.Icc 1 (r * n - 1), k.choose r = (r * n).choose (r + 1) := by
    rcases lt_or_ge (r * n - 1) r with hlt | hle
    · have hzero : ∀ k ∈ Finset.Icc 1 (r * n - 1), k.choose r = 0 := fun k hk ↦
        Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hlt)
      rw [Finset.sum_eq_zero hzero, Nat.choose_eq_zero_of_lt (by omega)]
    · have hsub : Finset.Icc r (r * n - 1) ⊆ Finset.Icc 1 (r * n - 1) :=
        Finset.Icc_subset_Icc_left hr
      rw [← Finset.sum_subset hsub fun k hk hnot ↦ ?_]
      · rw [Nat.sum_Icc_choose (r * n - 1) r, Nat.sub_add_cancel hrn]
      · rw [Finset.mem_Icc] at hk hnot
        exact Nat.choose_eq_zero_of_lt (by omega)
  have hint_sum : ∑ k ∈ Finset.Icc 1 (r * n - 1),
      ∫ M, (M.sockuence k : ℝ) ∂uniformMeasure r n =
        (r * n : ℝ) * ((r * n : ℝ) - 1) / 2 -
          (r : ℝ) * ((r * n).choose (r + 1) : ℝ) / ((r * n - 1).choose (r - 1) : ℝ) := by
    have hterm : ∀ k ∈ Finset.Icc 1 (r * n - 1),
        ∫ M, (M.sockuence k : ℝ) ∂uniformMeasure r n =
          (k : ℝ) - (r : ℝ) * ((k.choose r : ℝ) / ((r * n - 1).choose (r - 1) : ℝ)) :=
      fun k hk ↦ integral_sockuence hr hn ((Finset.mem_Icc.mp hk).2.trans (Nat.sub_le _ _))
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hsum_id]
    simp_rw [← Finset.mul_sum, ← Finset.sum_div]
    have hchR : ∑ k ∈ Finset.Icc 1 (r * n - 1), (k.choose r : ℝ) =
        ((r * n).choose (r + 1) : ℝ) := by
      exact_mod_cast hsum_ch
    rw [hchR]
    ring
  have havg_eq : ∫ M, M.avgSockuence ∂uniformMeasure r n =
      (∑ k ∈ Finset.Icc 1 (r * n - 1), ∫ M, (M.sockuence k : ℝ) ∂uniformMeasure r n) /
        ((r * n : ℕ) : ℝ) := by
    simp_rw [avgSockuence_def, hdrop, integral_uniformMeasure, smul_eq_mul]
    rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_comm, mul_div_assoc']
  rw [havg_eq, hint_sum]
  have hratio_eq :
      (r : ℝ) * ((r * n).choose (r + 1) : ℝ) /
          (((r * n : ℕ) : ℝ) * ((r * n - 1).choose (r - 1) : ℝ)) =
        ((r * n : ℝ) - (r : ℝ)) / ((r : ℝ) + 1) := by
    have hmul_ch : (r * n) * (r * n - 1).choose (r - 1) = r * (r * n).choose r :=
      mul_choose_eq_mul_choose hr hn
    have hsucc : (r * n).choose (r + 1) * (r + 1) = (r * n).choose r * (r * n - r) :=
      Nat.choose_succ_right_eq (r * n) r
    have hrn_le : r ≤ r * n := Nat.le_mul_of_pos_right r hn
    have hch_pos : (0 : ℝ) < ((r * n).choose r : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hrn_le)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
    have hmul_chR : ((r * n : ℕ) : ℝ) * ((r * n - 1).choose (r - 1) : ℝ) =
        (r : ℝ) * ((r * n).choose r : ℝ) := by exact_mod_cast hmul_ch
    have hsuccR : ((r * n).choose (r + 1) : ℝ) * ((r : ℝ) + 1) =
        ((r * n).choose r : ℝ) * ((r * n : ℝ) - (r : ℝ)) := by
      have hc : (((r * n).choose (r + 1) * (r + 1) : ℕ) : ℝ) =
          (((r * n).choose r * (r * n - r) : ℕ) : ℝ) := by exact_mod_cast hsucc
      push_cast [Nat.cast_sub hrn_le] at hc
      exact hc
    rw [hmul_chR, div_eq_div_iff (mul_ne_zero hr_pos.ne' hch_pos.ne') hr1_pos.ne']
    calc (r : ℝ) * ((r * n).choose (r + 1) : ℝ) * ((r : ℝ) + 1)
        = (r : ℝ) * (((r * n).choose (r + 1) : ℝ) * ((r : ℝ) + 1)) := by ring
      _ = (r : ℝ) * (((r * n).choose r : ℝ) * ((r * n : ℝ) - (r : ℝ))) := by rw [hsuccR]
      _ = ((r * n : ℝ) - (r : ℝ)) * ((r : ℝ) * ((r * n).choose r : ℝ)) := by ring
  have hrnR_pos : (0 : ℝ) < ((r * n : ℕ) : ℝ) := Nat.cast_pos.mpr hrn
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  calc ((r * n : ℝ) * ((r * n : ℝ) - 1) / 2 -
          (r : ℝ) * ((r * n).choose (r + 1) : ℝ) / ((r * n - 1).choose (r - 1) : ℝ)) /
        ((r * n : ℕ) : ℝ)
      = ((r * n : ℝ) - 1) / 2 -
          (r : ℝ) * ((r * n).choose (r + 1) : ℝ) /
            (((r * n : ℕ) : ℝ) * ((r * n - 1).choose (r - 1) : ℝ)) := by
          push_cast
          field_simp
    _ = ((r * n : ℝ) - 1) / 2 - ((r * n : ℝ) - (r : ℝ)) / ((r : ℝ) + 1) := by rw [hratio_eq]
    _ = ((r - 1 : ℝ) * (r * n + 1 : ℝ)) / (2 * (r + 1 : ℝ)) := by
        field_simp
        ring

/-- Exact expectation of the average sockuence for `r = 2` (`1 ≤ n`):
`E[X̄] = (2 * n + 1) / 6`. -/
theorem integral_avgSockuence_two {n : ℕ} (hn : 1 ≤ n) :
    ∫ M, M.avgSockuence ∂uniformMeasure 2 n = (2 * (n : ℝ) + 1) / 6 := by
  rw [integral_avgSockuence (by omega) hn]
  norm_num

/-- Exact expectation of the normalized total edge length `L̄^{(r)}` for `1 ≤ r`, `1 ≤ n`:
`E[L̄^{(r)}] = r * (r - 1) * (r * n + 1) / (2 * (r + 1))`. -/
theorem integral_avgLength {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    ∫ M, M.avgLength ∂uniformMeasure r n =
      ((r : ℝ) * (r - 1 : ℝ) * (r * n + 1 : ℝ)) / (2 * (r + 1 : ℝ)) := by
  have hfun : (fun M : OrderedMatching r n ↦ M.avgLength) =
      fun M ↦ (r : ℝ) * M.avgSockuence :=
    funext fun M ↦ M.avgLength_eq_mul_avgSockuence (by omega) (by omega)
  rw [hfun, integral_const_mul, integral_avgSockuence hr hn]
  ring

/-- Exact expectation of the normalized total edge length for `r = 2` (`1 ≤ n`):
`E[L̄] = (2 * n + 1) / 3`. -/
theorem integral_avgLength_two {n : ℕ} (hn : 1 ≤ n) :
    ∫ M, M.avgLength ∂uniformMeasure 2 n = (2 * (n : ℝ) + 1) / 3 := by
  rw [integral_avgLength (by omega) hn]
  norm_num
  ring

end AverageExpectations

end OrderedMatching

end Papers.arxiv_2402_02223
