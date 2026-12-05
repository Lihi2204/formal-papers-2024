module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryann Cartor, Rafael G. L. D'Oliveira,
   Salim El Rouayheb, Daniel Heinlein, David Karpuk, Freeman Slaughter, Alex Sprintson, "Secure
   Distributed Matrix Multiplication with Precomputation", arXiv:2405.06121 (v3),
   https://arxiv.org/abs/2405.06121. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2405.06121/README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2405_06121.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Server Counts for $\mathsf{GASP}_r$ with Precomputation

This module formalizes Section 2.3, Section 3, and Appendix Sections B–C of Cartor, D'Oliveira,
El Rouayheb, Heinlein, Karpuk, Slaughter, and Sprintson, *Secure Distributed Matrix Multiplication
with Precomputation* (`arXiv:2405.06121v3`), built under standard Lean axioms:

1. **Motivating examples** (Section 2.3 & Section 3.4): exact precomputation server counts for
   `(K, L, T) = (4, 4, 4)` and `(4, 4, 11)` (Section 2.3), and the tie example `(3, 3, 5)`
   (cf. Section 3.4).
2. **Closed-form server count for $\mathsf{GASP}_r$** (Section 3.1, Theorem 1, Appendix B):
   exact formula for `N_r^{pre}` via interval partitioning of the shifted degree table blocks
   `α_I + β_R - KL` and `α_R + β_I - KL`.
3. **$\mathsf{GASP}_{\mathrm{small}}$ and $\mathsf{GASP}_{\mathrm{big}}$ with precomputation**
   (Sections 3.2–3.3): closed-form expressions for `N_{small}^{pre}`, `\widehat{N}_{small}^{pre}`,
   `N_{big}^{pre}`, and the case-by-case symmetrized counts `\widehat{N}_{big}^{pre}`.
4. **Comparison between $\mathsf{GASP}_{\mathrm{small}}$ and $\mathsf{GASP}_{\mathrm{big}}$**
   (Section 3.4, Theorem 2, Appendix C): equality when `min K L = 1` or `T = 1`, superiority of
   `\mathsf{GASP}_{small}` for `2 ≤ T ≤ min K L` (with equality iff `min K L = T = 2`), and
   superiority of `\mathsf{GASP}_{big}` for `(max K L * (min K L)^2 - 2) / (min K L - 1) < T`.

## Main declarations

* `Papers.«arxiv-2405.06121».gaspPrecompServers_eq`: Theorem 1 (`\label{thm:GasprServers1}`),
  closed-form server count `N_r^{pre}` for `\mathsf{GASP}_r` with precomputation.
* `Papers.«arxiv-2405.06121».example_KLT4_precomp`,
  `Papers.«arxiv-2405.06121».example_KL4_T11_precomp`,
  `Papers.«arxiv-2405.06121».example_KL3_T5_precomp`: Section 2.3 motivating examples and
  `(3, 3, 5)` tie example.
* `Papers.«arxiv-2405.06121».gaspSmallPrecompServers`,
  `Papers.«arxiv-2405.06121».symmGaspSmallPrecompServers`,
  `Papers.«arxiv-2405.06121».gaspSmallPrecompServers_eq`,
  `Papers.«arxiv-2405.06121».symmGaspSmallPrecompServers_eq`: Section 3.2 server counts for
  `\mathsf{GASP}_{small}` with precomputation.
* `Papers.«arxiv-2405.06121».gaspBigPrecompServers`,
  `Papers.«arxiv-2405.06121».symmGaspBigPrecompServers`,
  `Papers.«arxiv-2405.06121».gaspBigPrecompServers_eq`,
  `Papers.«arxiv-2405.06121».symmGaspBigPrecompServers_of_min_eq_one`,
  `Papers.«arxiv-2405.06121».symmGaspBigPrecompServers_of_le_min`,
  `Papers.«arxiv-2405.06121».symmGaspBigPrecompServers_of_max_le`: Section 3.3 server counts for
  `\mathsf{GASP}_{big}` with precomputation.
* `Papers.«arxiv-2405.06121».comparison_gaspBig_gaspSmall_part1`,
  `Papers.«arxiv-2405.06121».comparison_gaspBig_gaspSmall_part2`,
  `Papers.«arxiv-2405.06121».comparison_gaspBig_gaspSmall_part3`: Theorem 2
  (`\label{thm:comparison_Gbig_Gsmall_new}`).

## Source correspondence

`main.tex`:
* Section 2.3 (`main.tex:314-316`, `example_degree_tables.tex:1-83`): `example_KLT4_precomp`,
  `example_KL4_T11_precomp` (and `example_KL3_T5_precomp`, illustrating ties as discussed in
  Section 3.4, `main.tex:439-441`).
* Section 3.1 (`Theorem \ref{thm:GasprServers1}`, `main.tex:351-365`) and Appendix Section B
  (`\label{pf:GasprServers1}`, `main.tex:1065-1095`): `gaspPrecompServers_eq`.
* Section 3.2 (`\eqref{Eq:GsmallNpre}`, `\eqref{Eq:GsmallNpre_symm}`, `main.tex:371-382`):
  `gaspSmallPrecompServers`, `symmGaspSmallPrecompServers`, `gaspSmallPrecompServers_eq`,
  `symmGaspSmallPrecompServers_eq`.
* Section 3.3 (`\eqref{Eq:GbigNpre}`, `\eqref{Eq:GbigNpre_symm}`, `main.tex:386-410`):
  `gaspBigPrecompServers`, `symmGaspBigPrecompServers`, `gaspBigPrecompServers_eq`,
  `symmGaspBigPrecompServers_of_min_eq_one`, `symmGaspBigPrecompServers_of_le_min`,
  `symmGaspBigPrecompServers_of_max_le`.
* Section 3.4 (`Theorem \ref{thm:comparison_Gbig_Gsmall_new}`, `main.tex:419-426`) and Appendix
  Section C (`\label{pf:comp}`, `main.tex:1098-1109`): `comparison_gaspBig_gaspSmall_part1`,
  `comparison_gaspBig_gaspSmall_part2`, `comparison_gaspBig_gaspSmall_part3`.
-/

public section

namespace Papers.arxiv_2405_06121

/-! ### Section 3.1 & Appendix B: Server Count for `\mathsf{GASP}_r` with Precomputation -/

private def shiftKL (S : Finset ℤ) (K L : ℕ) : Finset ℤ :=
  S.image (fun z ↦ z - (K * L : ℤ))

private lemma card_shiftKL (S : Finset ℤ) (K L : ℕ) : (shiftKL S K L).card = S.card :=
  Finset.card_image_of_injective S fun _ _ h ↦ by linarith

private lemma shiftKL_union (S₁ S₂ : Finset ℤ) (K L : ℕ) :
    shiftKL (S₁ ∪ S₂) K L = shiftKL S₁ K L ∪ shiftKL S₂ K L :=
  Finset.image_union S₁ S₂

private lemma mem_shiftKL_iff {S : Finset ℤ} {K L : ℕ} {z : ℤ} :
    z ∈ shiftKL S K L ↔ z + (K * L : ℤ) ∈ S := by
  simp only [shiftKL, Finset.mem_image, sub_eq_iff_eq_add]
  exact ⟨fun ⟨_, hw, h⟩ ↦ h ▸ hw, fun hz ↦ ⟨z + (K * L : ℤ), hz, rfl⟩⟩

private def blockJ (K w : ℕ) : Finset ℤ :=
  Finset.Icc ((w : ℤ) * K) (((w + 1 : ℕ) : ℤ) * K - 1)

private def prefixJ (K w a : ℕ) : Finset ℤ :=
  Finset.Icc ((w : ℤ) * K) ((w : ℤ) * K + (a : ℤ) - 1)

private lemma mem_blockJ_iff {K w : ℕ} {z : ℤ} :
    z ∈ blockJ K w ↔ (w : ℤ) * K ≤ z ∧ z ≤ (((w + 1 : ℕ) : ℤ) * K - 1) :=
  Finset.mem_Icc

private lemma mem_prefixJ_iff {K w a : ℕ} {z : ℤ} :
    z ∈ prefixJ K w a ↔ (w : ℤ) * K ≤ z ∧ z ≤ (w : ℤ) * K + (a : ℤ) - 1 :=
  Finset.mem_Icc

private lemma prefixJ_subset_blockJ {K w a : ℕ} (ha : a ≤ K) :
    prefixJ K w a ⊆ blockJ K w := by
  intro z hz
  rw [mem_prefixJ_iff] at hz
  rw [mem_blockJ_iff, Nat.cast_succ]
  have haZ : (a : ℤ) ≤ (K : ℤ) := Int.ofNat_le.mpr ha
  exact ⟨hz.1, by linarith⟩

private lemma card_prefixJ (K w a : ℕ) : (prefixJ K w a).card = a := by
  simp only [prefixJ, Int.card_Icc]
  omega

private lemma prefixJ_union_prefixJ (K w a b : ℕ) :
    prefixJ K w a ∪ prefixJ K w b = prefixJ K w (max a b) := by
  ext z
  simp only [Finset.mem_union, mem_prefixJ_iff]
  omega

private lemma pairwiseDisjoint_blockJ (K : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (blockJ K) := by
  intro w₁ _ w₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro z hz₁ hz₂
  rw [mem_blockJ_iff] at hz₁ hz₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmul : ((w₁ + 1 : ℕ) : ℤ) * K ≤ (w₂ : ℤ) * K :=
      mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (by omega)) (Int.natCast_nonneg K)
    linarith
  · have hmul : ((w₂ + 1 : ℕ) : ℤ) * K ≤ (w₁ : ℤ) * K :=
      mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (by omega)) (Int.natCast_nonneg K)
    linarith

private lemma shiftKL_blueBlockSet {K L T : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) :
    shiftKL (blueBlockSet (gaspAlphaI K) (gaspBetaR K L T)) K L =
      Finset.Icc (0 : ℤ) ((K + T - 2 : ℕ) : ℤ) := by
  ext z
  rw [mem_shiftKL_iff, mem_blueBlockSet_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨k, t, hEq⟩
    simp only [gaspAlphaI_apply, gaspBetaR_apply] at hEq
    have hk : k.1 < K := k.2
    have ht : t.1 < T := t.2
    omega
  · rintro ⟨hz0, hz1⟩
    set m : ℕ := z.toNat
    have hm_eq : (m : ℤ) = z := Int.toNat_of_nonneg hz0
    have hm_le : m ≤ K + T - 2 := by omega
    let k₀ : ℕ := min m (K - 1)
    let t₀ : ℕ := m - k₀
    refine ⟨⟨k₀, by omega⟩, ⟨t₀, by omega⟩, ?_⟩
    simp only [gaspAlphaI_apply, gaspBetaR_apply]
    omega

private lemma shiftKL_greenBlockSet {K L T r : ℕ} (hL : 1 ≤ L) (hr1 : 1 ≤ r) (hrT : r ≤ T) :
    shiftKL (greenBlockSet (gaspAlphaR K L T r) (gaspBetaI K L)) K L =
      ((Finset.range (L + T / r - 1)).biUnion fun w ↦ prefixJ K w r) ∪
        prefixJ K (L + T / r - 1) (T % r) := by
  set U := T / r
  set r₀ := T % r
  set W := L + U - 1
  have hU1 : 1 ≤ U := Nat.div_pos hrT hr1
  have hr_pos : 0 < r := by omega
  have hdiv_mod : U * r + r₀ = T := Nat.div_add_mod' T r
  have hr₀_lt : r₀ < r := Nat.mod_lt T hr_pos
  ext z
  rw [mem_shiftKL_iff, mem_greenBlockSet_iff, Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ⟨t, ℓ, hEq⟩
    simp only [gaspAlphaR_apply, gaspBetaI_apply] at hEq
    have ht : t.1 < T := t.2
    have hℓ : ℓ.1 < L := ℓ.2
    set u := t.1 / r
    set j := t.1 % r
    have huj : u * r + j = t.1 := Nat.div_add_mod' t.1 r
    have hj_lt : j < r := Nat.mod_lt t.1 hr_pos
    have hu_le : u ≤ U := by
      by_contra hgt
      have hmul : (U + 1) * r ≤ u * r := Nat.mul_le_mul_right r (by omega)
      have hexp : (U + 1) * r = U * r + r := by ring
      omega
    have hz_eq : z = (((u + ℓ.1 : ℕ) : ℤ) * K + (j : ℤ)) := by
      rw [Nat.cast_add]; linarith
    by_cases hw_lt : u + ℓ.1 < W
    · left
      refine ⟨u + ℓ.1, Finset.mem_range.mpr hw_lt, ?_⟩
      rw [mem_prefixJ_iff]; omega
    · have hw_eq : u + ℓ.1 = W := by omega
      have hu_eq : u = U := by omega
      have hj_lt₀ : j < r₀ := by rw [hu_eq] at huj; omega
      right
      rw [mem_prefixJ_iff]; rw [hw_eq] at hz_eq; omega
  · rintro (⟨w, hw, hz⟩ | hz)
    · rw [Finset.mem_range] at hw
      rw [mem_prefixJ_iff] at hz
      set j : ℕ := (z - (w : ℤ) * K).toNat
      have hj_eq : (j : ℤ) = z - (w : ℤ) * K := Int.toNat_of_nonneg (by omega)
      have hj_lt : j < r := by omega
      let u : ℕ := min w (U - 1)
      let ℓ₀ : ℕ := w - u
      have hu_lt : u < U := by omega
      have hℓ₀_lt : ℓ₀ < L := by omega
      have huℓ : u + ℓ₀ = w := by omega
      let t₀ : ℕ := u * r + j
      have ht₀_lt : t₀ < T := by
        have hmul : (u + 1) * r ≤ U * r := Nat.mul_le_mul_right r (by omega)
        have hexp : (u + 1) * r = u * r + r := by ring
        omega
      have ht₀_div : t₀ / r = u := by
        dsimp only [t₀]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr_pos, Nat.div_eq_of_lt hj_lt, zero_add]
      have ht₀_mod : t₀ % r = j := by
        dsimp only [t₀]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj_lt]
      refine ⟨⟨t₀, ht₀_lt⟩, ⟨ℓ₀, hℓ₀_lt⟩, ?_⟩
      simp only [gaspAlphaR_apply, gaspBetaI_apply, ht₀_div, ht₀_mod]
      have huℓZ : (u : ℤ) + (ℓ₀ : ℤ) = (w : ℤ) := by exact_mod_cast huℓ
      have hmulZ : (w : ℤ) * K = (u : ℤ) * K + (K : ℤ) * ℓ₀ := by rw [← huℓZ]; ring
      linarith
    · rw [mem_prefixJ_iff] at hz
      have hr₀_pos : 1 ≤ r₀ := by omega
      set j : ℕ := (z - (W : ℤ) * K).toNat
      have hj_eq : (j : ℤ) = z - (W : ℤ) * K := Int.toNat_of_nonneg (by omega)
      have hj_lt₀ : j < r₀ := by omega
      have hj_lt : j < r := by omega
      let t₀ : ℕ := U * r + j
      let ℓ₀ : ℕ := L - 1
      have ht₀_lt : t₀ < T := by omega
      have hℓ₀_lt : ℓ₀ < L := by omega
      have ht₀_div : t₀ / r = U := by
        dsimp only [t₀]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr_pos, Nat.div_eq_of_lt hj_lt, zero_add]
      have ht₀_mod : t₀ % r = j := by
        dsimp only [t₀]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj_lt]
      refine ⟨⟨t₀, ht₀_lt⟩, ⟨ℓ₀, hℓ₀_lt⟩, ?_⟩
      simp only [gaspAlphaR_apply, gaspBetaI_apply, ht₀_div, ht₀_mod]
      have hW_eq : U + ℓ₀ = W := by omega
      have hWZ : (U : ℤ) + (ℓ₀ : ℤ) = (W : ℤ) := by exact_mod_cast hW_eq
      have hmulZ : (W : ℤ) * K = (U : ℤ) * K + (K : ℤ) * ℓ₀ := by rw [← hWZ]; ring
      linarith

private lemma shiftKL_blue_inter_blockJ {K T w : ℕ} (hK : 1 ≤ K) (hT : 1 ≤ T) :
    Finset.Icc (0 : ℤ) ((K + T - 2 : ℕ) : ℤ) ∩ blockJ K w =
      prefixJ K w (if w < (K + T - 1) / K then K else if w = (K + T - 1) / K then
        (K + T - 1) % K else 0) := by
  have hdiv_mod : (K + T - 1) / K * K + (K + T - 1) % K = K + T - 1 :=
    Nat.div_add_mod' (K + T - 1) K
  have hK₀_lt : (K + T - 1) % K < K := Nat.mod_lt (K + T - 1) (by omega)
  generalize (K + T - 1) / K = V at hdiv_mod ⊢
  generalize (K + T - 1) % K = K₀ at hdiv_mod hK₀_lt ⊢
  have hVKZ : (V : ℤ) * K + (K₀ : ℤ) = ((K + T - 2 : ℕ) : ℤ) + 1 := by
    have : ((K + T - 1 : ℕ) : ℤ) = ((K + T - 2 : ℕ) : ℤ) + 1 := by omega
    have hdm : (V : ℤ) * K + (K₀ : ℤ) = ((K + T - 1 : ℕ) : ℤ) := by exact_mod_cast hdiv_mod
    linarith
  have hK₀Z : (K₀ : ℤ) < (K : ℤ) := Int.ofNat_lt.mpr hK₀_lt
  ext z
  simp only [Finset.mem_inter, Finset.mem_Icc, mem_blockJ_iff]
  split_ifs with hlt heq
  · rw [mem_prefixJ_iff, Nat.cast_succ]
    have hwK : (0 : ℤ) ≤ (w : ℤ) * K := mul_nonneg (Int.natCast_nonneg w) (Int.natCast_nonneg K)
    have hmul : ((w + 1 : ℕ) : ℤ) * K ≤ (V : ℤ) * K :=
      mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (by omega)) (Int.natCast_nonneg K)
    rw [Nat.cast_succ] at hmul
    have hexp : ((w : ℤ) + 1) * K = (w : ℤ) * K + K := by ring
    omega
  · subst w
    rw [mem_prefixJ_iff, Nat.cast_succ]
    have hexp : ((V : ℤ) + 1) * K = (V : ℤ) * K + K := by ring
    omega
  · rw [mem_prefixJ_iff, Nat.cast_succ]
    have hmul : ((V + 1 : ℕ) : ℤ) * K ≤ (w : ℤ) * K :=
      mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (by omega)) (Int.natCast_nonneg K)
    rw [Nat.cast_succ] at hmul
    have hexp : ((V : ℤ) + 1) * K = (V : ℤ) * K + K := by ring
    omega

private lemma shiftKL_green_inter_blockJ {K T r w : ℕ} (hr1 : 1 ≤ r) (hrK : r ≤ K)
    (W : ℕ) :
    (((Finset.range W).biUnion fun w' ↦ prefixJ K w' r) ∪ prefixJ K W (T % r)) ∩ blockJ K w =
      prefixJ K w (if w < W then r else if w = W then T % r else 0) := by
  have hr₀_le : T % r ≤ K := le_trans (Nat.le_of_lt (Nat.mod_lt T (by omega))) hrK
  have hdisj := pairwiseDisjoint_blockJ K
  ext z
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
  split_ifs with hlt heq
  · constructor
    · rintro ⟨⟨w', hw', hz'⟩ | hzW, hzw⟩
      · by_cases hw'_eq : w' = w
        · subst w'; exact hz'
        · exact absurd (prefixJ_subset_blockJ hrK hz')
            (Finset.disjoint_left.mp (hdisj trivial trivial hw'_eq) · hzw)
      · exact absurd (prefixJ_subset_blockJ hr₀_le hzW)
          (Finset.disjoint_left.mp (hdisj trivial trivial (by omega : W ≠ w)) · hzw)
    · intro hz; exact ⟨Or.inl ⟨w, hlt, hz⟩, prefixJ_subset_blockJ hrK hz⟩
  · subst w
    constructor
    · rintro ⟨⟨w', hw', hz'⟩ | hzW, hzw⟩
      · exact absurd (prefixJ_subset_blockJ hrK hz')
          (Finset.disjoint_left.mp (hdisj trivial trivial (by omega : w' ≠ W)) · hzw)
      · exact hzW
    · intro hz; exact ⟨Or.inr hz, prefixJ_subset_blockJ hr₀_le hz⟩
  · constructor
    · rintro ⟨⟨w', hw', hz'⟩ | hzW, hzw⟩
      · exact absurd (prefixJ_subset_blockJ hrK hz')
          (Finset.disjoint_left.mp (hdisj trivial trivial (by omega : w' ≠ w)) · hzw)
      · exact absurd (prefixJ_subset_blockJ hr₀_le hzW)
          (Finset.disjoint_left.mp (hdisj trivial trivial (by omega : W ≠ w)) · hzw)
    · intro hz; rw [mem_prefixJ_iff] at hz; omega

/-- **Theorem 1 (`\label{thm:GasprServers1}`)**: Exact server count `N_r^{pre}` required by
`\mathsf{GASP}_r` in the precomputation setting for all `1 ≤ K, L, T` and `1 ≤ r ≤ min K T`. -/
theorem gaspPrecompServers_eq {K L T r : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T)
    (hr1 : 1 ≤ r) (hrK : r ≤ K) (hrT : r ≤ T) :
    let U := T / r
    let r₀ := T % r
    let V := (K + T - 1) / K
    let K₀ := (K + T - 1) % K
    let W := L + U - 1
    gaspPrecompServers K L T r = K * L + V * K +
      if V < W then max r K₀ + r * (W - (V + 1)) + r₀
      else if V = W then max r₀ K₀
      else K₀ := by
  dsimp only
  set U := T / r
  set r₀ := T % r
  set V := (K + T - 1) / K
  set K₀ := (K + T - 1) % K
  set W := L + U - 1
  have hvalid := (gasp_isValidDegreeTable (K := K) (L := L) (T := T) (r := r) hr1 hrK).toPrecomp
  rw [gaspPrecompServers_def, precompServerCount_eq_add_union hvalid, add_assoc]
  refine congrArg (K * L + ·) ?_
  set B := blueBlockSet (gaspAlphaI K) (gaspBetaR K L T)
  set G := greenBlockSet (gaspAlphaR K L T r) (gaspBetaI K L)
  rw [← card_shiftKL (B ∪ G) K L, shiftKL_union]
  have hB : shiftKL B K L = Finset.Icc (0 : ℤ) ((K + T - 2 : ℕ) : ℤ) :=
    shiftKL_blueBlockSet hK hT
  have hG : shiftKL G K L =
      ((Finset.range W).biUnion fun w ↦ prefixJ K w r) ∪ prefixJ K W r₀ :=
    shiftKL_greenBlockSet hL hr1 hrT
  let a : ℕ → ℕ := fun w ↦ if w < V then K else if w = V then K₀ else 0
  let b : ℕ → ℕ := fun w ↦ if w < W then r else if w = W then r₀ else 0
  have hinter : ∀ w : ℕ, (shiftKL B K L ∪ shiftKL G K L) ∩ blockJ K w =
      prefixJ K w (max (a w) (b w)) := fun w ↦ by
    rw [Finset.union_inter_distrib_right, hB, hG,
      shiftKL_blue_inter_blockJ hK hT, shiftKL_green_inter_blockJ hr1 hrK W,
      prefixJ_union_prefixJ]
  have hsub : shiftKL B K L ∪ shiftKL G K L ⊆
      (Finset.range (max V W + 1)).biUnion (blockJ K) := by
    intro z hz
    rw [Finset.mem_biUnion]
    rcases Finset.mem_union.mp hz with hzB | hzG
    · rw [hB, Finset.mem_Icc] at hzB
      have hdiv_mod : V * K + K₀ = K + T - 1 := Nat.div_add_mod' (K + T - 1) K
      have hK₀_lt : K₀ < K := Nat.mod_lt (K + T - 1) (by omega)
      have hz_lt : z < (((V + 1 : ℕ) : ℤ) * K) := by
        have hdm : (V : ℤ) * K + (K₀ : ℤ) = ((K + T - 1 : ℕ) : ℤ) := by exact_mod_cast hdiv_mod
        have hVK : (V : ℤ) * K + (K₀ : ℤ) = ((K + T - 2 : ℕ) : ℤ) + 1 := by omega
        rw [Nat.cast_succ]
        have hexp : ((V : ℤ) + 1) * K = (V : ℤ) * K + K := by ring
        omega
      have hw_le : z.toNat / K ≤ V := by
        by_contra hgt
        have hmul : ((V + 1 : ℕ) : ℤ) * K ≤ ((z.toNat / K : ℕ) : ℤ) * K :=
          mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (by omega)) (Int.natCast_nonneg K)
        have hdiv_le : z.toNat / K * K ≤ z.toNat := Nat.div_mul_le_self z.toNat K
        have hdiv_leZ : ((z.toNat / K : ℕ) : ℤ) * K ≤ z := by
          have : ((z.toNat / K : ℕ) : ℤ) * K ≤ (z.toNat : ℤ) := by exact_mod_cast hdiv_le
          omega
        linarith
      refine ⟨z.toNat / K, Finset.mem_range.mpr
        (Nat.lt_succ_of_le (le_trans hw_le (Nat.le_max_left V W))), ?_⟩
      rw [mem_blockJ_iff]
      have h1 : z.toNat / K * K ≤ z.toNat := Nat.div_mul_le_self z.toNat K
      have h2 : z.toNat < (z.toNat / K + 1) * K := by
        rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ z.toNat (Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
      have h1Z : ((z.toNat / K : ℕ) : ℤ) * K ≤ z := by
        have : ((z.toNat / K : ℕ) : ℤ) * K ≤ (z.toNat : ℤ) := by exact_mod_cast h1
        omega
      have h2Z : z < (((z.toNat / K + 1 : ℕ) : ℤ) * K) := by
        have : (z.toNat : ℤ) < (((z.toNat / K + 1 : ℕ) : ℤ) * K) := by exact_mod_cast h2
        omega
      exact ⟨h1Z, Int.le_sub_one_of_lt h2Z⟩
    · rw [hG, Finset.mem_union, Finset.mem_biUnion] at hzG
      rcases hzG with ⟨w, hw, hzw⟩ | hzW
      · rw [Finset.mem_range] at hw
        exact ⟨w, Finset.mem_range.mpr
          (Nat.lt_succ_of_le (le_trans (Nat.le_of_lt hw) (Nat.le_max_right V W))),
          prefixJ_subset_blockJ hrK hzw⟩
      · exact ⟨W, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_max_right V W)),
          prefixJ_subset_blockJ (le_trans (Nat.le_of_lt (Nat.mod_lt T (by omega))) hrK) hzW⟩
  have hcover : shiftKL B K L ∪ shiftKL G K L =
      (Finset.range (max V W + 1)).biUnion fun w ↦
        (shiftKL B K L ∪ shiftKL G K L) ∩ blockJ K w := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    exact ⟨fun hz ↦ let ⟨w, hw, hzw⟩ := Finset.mem_biUnion.mp (hsub hz); ⟨w, hw, hz, hzw⟩,
      fun ⟨_, _, hz, _⟩ ↦ hz⟩
  have hdisj : Set.PairwiseDisjoint ↑(Finset.range (max V W + 1))
      (fun w ↦ (shiftKL B K L ∪ shiftKL G K L) ∩ blockJ K w) := by
    intro w₁ _ w₂ _ hne
    exact (pairwiseDisjoint_blockJ K trivial trivial hne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  rw [hcover, Finset.card_biUnion hdisj]
  have hsum_eq : ∑ w ∈ Finset.range (max V W + 1),
      ((shiftKL B K L ∪ shiftKL G K L) ∩ blockJ K w).card =
      ∑ w ∈ Finset.range (max V W + 1), max (a w) (b w) :=
    Finset.sum_congr rfl fun w _ ↦ by rw [hinter w, card_prefixJ]
  rw [hsum_eq]
  have hK₀_le : K₀ ≤ K := Nat.le_of_lt (Nat.mod_lt _ (by omega))
  have hr₀_lt : r₀ < r := Nat.mod_lt T (by omega)
  have hsV_range : ∑ w ∈ Finset.range V, max (a w) (b w) = V * K := by
    have : ∀ w ∈ Finset.range V, max (a w) (b w) = K := fun w hw ↦ by
      rw [Finset.mem_range] at hw
      have haw : a w = K := ite_eq_left_iff.mpr fun h ↦ absurd hw h
      have hbw : b w ≤ K := by dsimp [b]; split_ifs <;> omega
      rw [haw, max_eq_left hbw]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul]
  split_ifs with hlt heq
  · have hmax : max V W + 1 = W + 1 := by omega
    rw [hmax, Finset.sum_range_succ]
    have hsplitW : W = (V + 1) + (W - (V + 1)) := by omega
    rw [hsplitW, Finset.sum_range_add, Finset.sum_range_succ, ← hsplitW]
    have hsV : max (a V) (b V) = max r K₀ := by
      have haV : a V = K₀ := by simp [a]
      have hbV : b V = r := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
      rw [haV, hbV, Nat.max_comm]
    have hs2 : ∑ i ∈ Finset.range (W - (V + 1)), max (a (V + 1 + i)) (b (V + 1 + i)) =
        r * (W - (V + 1)) := by
      have : ∀ i ∈ Finset.range (W - (V + 1)), max (a (V + 1 + i)) (b (V + 1 + i)) = r :=
        fun i hi ↦ by
          rw [Finset.mem_range] at hi
          have hai : a (V + 1 + i) = 0 := by
            dsimp [a]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
          have hbi : b (V + 1 + i) = r := ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h
          rw [hai, hbi, Nat.zero_max]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, smul_eq_mul,
        Nat.mul_comm]
    have hsW : max (a W) (b W) = r₀ := by
      have haW : a W = 0 := by simp [a, show ¬(W < V) by omega, show W ≠ V by omega]
      have hbW : b W = r₀ := by simp [b]
      rw [haW, hbW, Nat.zero_max]
    rw [hsV_range, hsV, hs2, hsW]
    omega
  · rw [heq, max_self, Finset.sum_range_succ]
    have hsW : max (a W) (b W) = max r₀ K₀ := by
      have haW : a W = K₀ := by simp [a, heq]
      have hbW : b W = r₀ := by simp [b]
      rw [haW, hbW, Nat.max_comm]
    rw [← heq, hsV_range, heq, hsW]
  · have hmax : max V W + 1 = V + 1 := by omega
    rw [hmax, Finset.sum_range_succ]
    have hsV : max (a V) (b V) = K₀ := by
      have haV : a V = K₀ := by simp [a]
      have hbV : b V = 0 := by simp [b, show ¬(V < W) by omega, show V ≠ W by omega]
      rw [haV, hbV, Nat.max_zero]
    rw [hsV_range, hsV]

/-! ### Section 2.3 & Section 3: Motivating Examples -/

/-- Section 2.3 example (`K = L = T = 4`, with precomputation): `\mathsf{GASP}_1` uses `28`
servers and `\mathsf{GASP}_2` uses `29` servers. -/
theorem example_KLT4_precomp :
    gaspPrecompServers 4 4 4 1 = 28 ∧ gaspPrecompServers 4 4 4 2 = 29 := by
  rw [gaspPrecompServers_eq, gaspPrecompServers_eq] <;> decide

/-- Section 2.3 example (`K = L = 4, T = 11`, with precomputation): `\mathsf{GASP}_1` uses `40`
servers while `\mathsf{GASP}_4` uses `39` servers. -/
theorem example_KL4_T11_precomp :
    gaspPrecompServers 4 4 11 1 = 40 ∧ gaspPrecompServers 4 4 11 4 = 39 := by
  rw [gaspPrecompServers_eq, gaspPrecompServers_eq] <;> decide

/-- Tie example (`K = L = 3, T = 5`, with precomputation; cf. Section 3.4): `N_r^{pre} = 20` for
`r = 1, 2, 3`. -/
theorem example_KL3_T5_precomp :
    gaspPrecompServers 3 3 5 1 = 20 ∧
    gaspPrecompServers 3 3 5 2 = 20 ∧
    gaspPrecompServers 3 3 5 3 = 20 := by
  rw [gaspPrecompServers_eq, gaspPrecompServers_eq, gaspPrecompServers_eq] <;> decide

/-! ### Section 3.2: `\mathsf{GASP}_{\mathrm{small}}` with Precomputation -/

/-- Number of servers `N_{\mathrm{small}}^{\mathrm{pre}} = N_1^{\mathrm{pre}}` required by
`\mathsf{GASP}_{\mathrm{small}}` in the precomputation setting. -/
@[expose] def gaspSmallPrecompServers (K L T : ℕ) : ℕ :=
  gaspPrecompServers K L T 1

/-- Unfolding lemma for `gaspSmallPrecompServers`. -/
theorem gaspSmallPrecompServers_def (K L T : ℕ) :
    gaspSmallPrecompServers K L T = gaspPrecompServers K L T 1 :=
  rfl

/-- Symmetrized server count `\widehat{N}_{\mathrm{small}}^{\mathrm{pre}}` for
`\mathsf{GASP}_{\mathrm{small}}` in the precomputation setting. -/
@[expose] def symmGaspSmallPrecompServers (K L T : ℕ) : ℕ :=
  symmGaspPrecompServers K L T 1

/-- Unfolding lemma for `symmGaspSmallPrecompServers`. -/
theorem symmGaspSmallPrecompServers_def (K L T : ℕ) :
    symmGaspSmallPrecompServers K L T = symmGaspPrecompServers K L T 1 :=
  rfl

private lemma neg_one_ediv_of_one_le {K : ℕ} (hK : 1 ≤ K) : (-1 : ℤ) / (K : ℤ) = -1 := by
  have h1 : (-1 : ℤ) = ((K : ℤ) - 1) + (-1) * (K : ℤ) := by ring
  conv_lhs => rw [h1]
  rw [Int.add_mul_ediv_right ((K : ℤ) - 1) (-1) (by omega),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

private lemma ediv_anti_of_nonneg {a b c : ℤ} (ha : 0 ≤ a) (hc : 1 ≤ c) (hcb : c ≤ b) :
    a / b ≤ a / c := by
  by_contra hlt
  have hq : a / c + 1 ≤ a / b := by omega
  have h1 : (a / c + 1) * c ≤ (a / b) * c := mul_le_mul_of_nonneg_right hq (by omega)
  have h2 : (a / b) * c ≤ (a / b) * b :=
    mul_le_mul_of_nonneg_left hcb (Int.ediv_nonneg ha (by omega))
  have h3 : (a / b) * b ≤ a := Int.ediv_mul_le a (by omega)
  have h4 : a < (a / c + 1) * c := by
    have hdm := Int.mul_ediv_add_emod a c
    have hmod := Int.emod_lt_of_pos a (by omega : 0 < c)
    nlinarith
  linarith

/-- Closed-form server count (`\eqref{Eq:GsmallNpre}`) for `\mathsf{GASP}_{\mathrm{small}}` with
precomputation:
`N_{\mathrm{small}}^{\mathrm{pre}} = KL + K + L + 2T - 4 - \lfloor (T-2)/K \rfloor`. -/
theorem gaspSmallPrecompServers_eq {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    (gaspSmallPrecompServers K L T : ℤ) =
      (K : ℤ) * L + K + L + 2 * T - 4 - ((T : ℤ) - 2) / (K : ℤ) := by
  rw [gaspSmallPrecompServers_def, gaspPrecompServers_eq hK hL hT (le_refl 1) hK hT]
  simp only [Nat.div_one, Nat.mod_one]
  by_cases hT1 : T = 1
  · subst T
    have hV : (K + 1 - 1) / K = 1 := by rw [Nat.add_sub_cancel]; exact Nat.div_self (by omega)
    have hK₀ : (K + 1 - 1) % K = 0 := by rw [Nat.add_sub_cancel]; exact Nat.mod_self K
    norm_num only
    rw [hV, hK₀, neg_one_ediv_of_one_le hK]
    split_ifs <;> omega
  · have hT2 : 2 ≤ T := by omega
    have hrem_lt : (T - 2) % K < K := Nat.mod_lt (T - 2) (by omega)
    have hqr : (T - 2) / K * K + (T - 2) % K = T - 2 := Nat.div_add_mod' (T - 2) K
    have hqZ : ((T : ℤ) - 2) / (K : ℤ) = (((T - 2) / K : ℕ) : ℤ) := by
      have hcast : ((T - 2 : ℕ) : ℤ) = (T : ℤ) - 2 := by omega
      rw [← hcast]
      exact Int.natCast_ediv (T - 2) K
    rw [hqZ]
    generalize (T - 2) / K = q at hqr ⊢
    generalize (T - 2) % K = rem at hrem_lt hqr ⊢
    by_cases hrem_last : rem + 1 = K
    · have hqK2 : (q + 2) * K = q * K + 2 * K := by ring
      have hKT : K + T - 1 = (q + 2) * K + 0 := by omega
      have hV : (K + T - 1) / K = q + 2 := by
        rw [hKT, Nat.add_zero, Nat.mul_div_cancel _ (by omega)]
      have hK₀ : (K + T - 1) % K = 0 := by rw [hKT, Nat.add_zero, Nat.mul_mod_left]
      have hq_le : q ≤ q * K := Nat.le_mul_of_pos_right q (by omega)
      have hVKZ : (((q + 2) * K : ℕ) : ℤ) = (q : ℤ) * K + 2 * K := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]; ring
      have hTZ : (T : ℤ) = (q : ℤ) * K + (K : ℤ) + 1 := by
        have : T = q * K + K + 1 := by omega
        exact_mod_cast this
      rw [hV, hK₀]
      split_ifs <;> omega
    · have hrem1_lt : rem + 1 < K := by omega
      have hqK1 : (q + 1) * K = q * K + K := by ring
      have hKT : K + T - 1 = (q + 1) * K + (rem + 1) := by omega
      have hV : (K + T - 1) / K = q + 1 := by
        rw [hKT, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt hrem1_lt, zero_add]
      have hK₀ : (K + T - 1) % K = rem + 1 := by
        rw [hKT, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem1_lt]
      have hqK : q ≤ q * K := Nat.le_mul_of_pos_right q (by omega)
      have hlt : q + 1 < L + T - 1 := by omega
      rw [hV, hK₀, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        Nat.max_eq_right (by omega : 1 ≤ rem + 1)]
      have hTZ : (T : ℤ) = (q : ℤ) * K + (rem : ℤ) + 2 := by
        have : T = q * K + rem + 2 := by omega
        exact_mod_cast this
      have hsub : ((L + T - 1 - (q + 1 + 1) : ℕ) : ℤ) =
          (L : ℤ) + (T : ℤ) - 1 - ((q : ℤ) + 1 + 1) := by omega
      clear hV hK₀ hKT hqr
      simp only [one_mul, add_zero]
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, hsub]
      push_cast; ring_nf at hTZ ⊢; omega

/-- Symmetrized closed-form server count (`\eqref{Eq:GsmallNpre_symm}`) for
`\mathsf{GASP}_{\mathrm{small}}` with precomputation. -/
theorem symmGaspSmallPrecompServers_eq {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    (symmGaspSmallPrecompServers K L T : ℤ) =
      (K : ℤ) * L + K + L + 2 * T - 4 - ((T : ℤ) - 2) / (min K L : ℤ) := by
  rw [symmGaspSmallPrecompServers_def, symmGaspPrecompServers_def, ← gaspSmallPrecompServers_def,
    ← gaspSmallPrecompServers_def, Nat.cast_min,
    gaspSmallPrecompServers_eq hK hL hT, gaspSmallPrecompServers_eq hL hK hT]
  have hsym : (L : ℤ) * K + L + K + 2 * T - 4 = (K : ℤ) * L + K + L + 2 * T - 4 := by ring
  rw [hsym]
  by_cases hT1 : T = 1
  · subst T
    norm_num only
    have h3 : (-1 : ℤ) / min (K : ℤ) (L : ℤ) = -1 := by
      rw [← Nat.cast_min]; exact neg_one_ediv_of_one_le (le_min hK hL)
    rw [neg_one_ediv_of_one_le hK, neg_one_ediv_of_one_le hL, h3]
    omega
  · have hT2 : 0 ≤ (T : ℤ) - 2 := by omega
    rcases le_total K L with hKL | hLK
    · have hmin : min (K : ℤ) (L : ℤ) = (K : ℤ) := min_eq_left (Int.ofNat_le.mpr hKL)
      have hle := ediv_anti_of_nonneg hT2 (by omega) (Int.ofNat_le.mpr hKL)
      rw [hmin]; omega
    · have hmin : min (K : ℤ) (L : ℤ) = (L : ℤ) := min_eq_right (Int.ofNat_le.mpr hLK)
      have hle := ediv_anti_of_nonneg hT2 (by omega) (Int.ofNat_le.mpr hLK)
      rw [hmin]; omega

/-! ### Section 3.3: `\mathsf{GASP}_{\mathrm{big}}` with Precomputation -/

/-- Number of servers `N_{\mathrm{big}}^{\mathrm{pre}} = N_{\min(K,T)}^{\mathrm{pre}}` required by
`\mathsf{GASP}_{\mathrm{big}}` in the precomputation setting. -/
@[expose] def gaspBigPrecompServers (K L T : ℕ) : ℕ :=
  gaspPrecompServers K L T (min K T)

/-- Unfolding lemma for `gaspBigPrecompServers`. -/
theorem gaspBigPrecompServers_def (K L T : ℕ) :
    gaspBigPrecompServers K L T = gaspPrecompServers K L T (min K T) :=
  rfl

/-- Symmetrized server count `\widehat{N}_{\mathrm{big}}^{\mathrm{pre}}` obtained by transposing
`A` and `B`. -/
@[expose] def symmGaspBigPrecompServers (K L T : ℕ) : ℕ :=
  min (gaspBigPrecompServers K L T) (gaspBigPrecompServers L K T)

/-- Unfolding lemma for `symmGaspBigPrecompServers`. -/
theorem symmGaspBigPrecompServers_def (K L T : ℕ) :
    symmGaspBigPrecompServers K L T =
      min (gaspBigPrecompServers K L T) (gaspBigPrecompServers L K T) :=
  rfl

/-- Closed-form piecewise server count (`\eqref{Eq:GbigNpre}`) for `\mathsf{GASP}_{\mathrm{big}}`
with precomputation. -/
theorem gaspBigPrecompServers_eq {K L T : ℕ} (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) :
    gaspBigPrecompServers K L T =
      if L = 1 then 2 * K + T - 1
      else if T ≤ K then K * L + L * T + K - T
      else 2 * K * L - K + T := by
  rw [gaspBigPrecompServers_def,
    gaspPrecompServers_eq hK hL hT (le_min hK hT) (Nat.min_le_left K T) (Nat.min_le_right K T)]
  by_cases hTK : T ≤ K
  · have hmin : min K T = T := Nat.min_eq_right hTK
    have hr₀ : T % min K T = 0 := by rw [hmin]; exact Nat.mod_self T
    have hW : L + T / min K T - 1 = L := by rw [hmin, Nat.div_self (by omega)]; omega
    have hV : (K + T - 1) / K = 1 := by rw [Nat.div_eq_iff (by omega)]; omega
    have hK₀ : (K + T - 1) % K = T - 1 := by
      have hmod := Nat.div_add_mod' (K + T - 1) K
      rw [hV] at hmod
      omega
    rw [hW, hV, hK₀, hr₀, hmin]
    by_cases hL1 : L = 1
    · subst L
      simp only [↓reduceIte, lt_self_iff_false, Nat.mul_one, Nat.zero_max]
      omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hL1,
        ite_eq_left_iff.mpr fun h ↦ absurd hTK h,
        ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 1 < L) h,
        Nat.max_eq_left (by omega : T - 1 ≤ T)]
      have hsub2 : L - (1 + 1) = L - 2 := by omega
      have hmul : T * (L - 2) + 2 * T = L * T := by
        calc
          T * (L - 2) + 2 * T = T * (L - 2 + 2) := by ring
          _ = L * T := by rw [Nat.sub_add_cancel (by omega), Nat.mul_comm]
      have h2T : T ≤ L * T := Nat.le_mul_of_pos_left T (by omega)
      rw [hsub2]; omega
  · have hKT : K < T := by omega
    rw [Nat.min_eq_left (by omega : K ≤ T)]
    have hdiv_mod : T / K * K + T % K = T := Nat.div_add_mod' T K
    have hr₀_lt : T % K < K := Nat.mod_lt T (by omega)
    have hU1 : 1 ≤ T / K := Nat.div_pos (by omega) (by omega)
    generalize T / K = U at hdiv_mod hU1 ⊢
    generalize T % K = r₀ at hdiv_mod hr₀_lt ⊢
    have hUK_ge : K ≤ U * K := Nat.le_mul_of_pos_left K hU1
    have h2KL : 2 * K * L = 2 * (K * L) := by ring
    by_cases hr₀_zero : r₀ = 0
    · have hKT1 : K + T - 1 = U * K + (K - 1) := by omega
      have hV : (K + T - 1) / K = U := by
        rw [hKT1, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt (by omega : K - 1 < K), zero_add]
      have hK₀ : (K + T - 1) % K = K - 1 := by
        rw [hKT1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : K - 1 < K)]
      rw [hV, hK₀, hr₀_zero]
      by_cases hL1 : L = 1
      · subst L
        have hWU : 1 + U - 1 = U := by omega
        simp only [↓reduceIte, hWU, lt_self_iff_false, Nat.zero_max]
        omega
      · have h2L : 2 ≤ L := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hL1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hTK,
          ite_eq_left_iff.mpr fun h ↦ absurd (by omega : U < L + U - 1) h,
          max_eq_left (by omega : K - 1 ≤ K)]
        have hexp1 : U * K = T := by omega
        have hexp2 : K * (L + U - 1 - (U + 1)) = K * (L - 2) := by congr 1; omega
        have hexp3 : K * (L - 2) + 2 * K = K * L := by
          calc
            K * (L - 2) + 2 * K = K * (L - 2 + 2) := by ring
            _ = K * L := by rw [Nat.sub_add_cancel h2L]
        have hKL_ge : K ≤ K * L := by
          have : K * 1 ≤ K * L := Nat.mul_le_mul_left K hL
          omega
        omega
    · have hr₀_pos : 1 ≤ r₀ := by omega
      have hUKZ : (U + 1) * K = U * K + K := by ring
      have hKT1 : K + T - 1 = (U + 1) * K + (r₀ - 1) := by omega
      have hV : (K + T - 1) / K = U + 1 := by
        rw [hKT1, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt (by omega : r₀ - 1 < K), zero_add]
      have hK₀ : (K + T - 1) % K = r₀ - 1 := by
        rw [hKT1, Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega : r₀ - 1 < K)]
      rw [hV, hK₀]
      by_cases hL1 : L = 1
      · subst L
        simp only [↓reduceIte]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hL1,
          ite_eq_right_iff.mpr fun h ↦ absurd h hTK]
        by_cases hL2 : L = 2
        · subst L
          have hW2 : 2 + U - 1 = U + 1 := by omega
          simp only [hW2, lt_self_iff_false, ↓reduceIte]
          rw [max_eq_left (by omega : r₀ - 1 ≤ r₀)]
          omega
        · have h3L : 3 ≤ L := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : U + 1 < L + U - 1) h,
            max_eq_left (by omega : r₀ - 1 ≤ K)]
          have hexp2 : K * (L + U - 1 - (U + 1 + 1)) = K * (L - 3) := by congr 1; omega
          have hexp3 : K * (L - 3) + 3 * K = K * L := by
            calc
              K * (L - 3) + 3 * K = K * (L - 3 + 3) := by ring
              _ = K * L := by rw [Nat.sub_add_cancel h3L]
          have hKL_ge : K ≤ K * L := by
            have : K * 1 ≤ K * L := Nat.mul_le_mul_left K hL
            omega
          omega

/-- Case `m = min(K, L) = 1` of `\eqref{Eq:GbigNpre_symm}`:
`\widehat{N}_{\mathrm{big}}^{\mathrm{pre}} = 2M + T - 1`. -/
theorem symmGaspBigPrecompServers_of_min_eq_one {K L T : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) (hm : min K L = 1) :
    symmGaspBigPrecompServers K L T = 2 * max K L + T - 1 := by
  have wlog_le : ∀ {a b : ℕ}, 1 ≤ b → a ≤ b → min a b = 1 →
      symmGaspBigPrecompServers a b T = 2 * max a b + T - 1 := by
    intro a b hb hab hm_ab
    have ha1 : a = 1 := by omega
    have hmax : max a b = b := Nat.max_eq_right hab
    subst a
    rw [symmGaspBigPrecompServers_def, gaspBigPrecompServers_eq (le_refl 1) hb hT,
      gaspBigPrecompServers_eq hb (le_refl 1) hT]
    simp only [hmax, ↓reduceIte, Nat.one_mul]
    by_cases hT1 : T = 1
    · subst T; simp only [Nat.mul_one]; split_ifs <;> omega
    · have hT2 : ¬(T ≤ 1) := by omega
      simp only [hT2, ↓reduceIte]
      have hLT : T ≤ b * T := Nat.le_mul_of_pos_left T hb
      have hsub : (b + b * T + 1 - T) + T = b + b * T + 1 := Nat.sub_add_cancel (by omega)
      split_ifs <;> omega
  rcases le_total K L with hKL | hLK
  · exact wlog_le hL hKL hm
  · rw [symmGaspBigPrecompServers_def, Nat.min_comm, ← symmGaspBigPrecompServers_def, Nat.max_comm]
    exact wlog_le hK hLK (by rwa [Nat.min_comm])

/-- Case `2 ≤ m` and `T ≤ m` of `\eqref{Eq:GbigNpre_symm}`:
`\widehat{N}_{\mathrm{big}}^{\mathrm{pre}} = KL + mT + M - T`. -/
theorem symmGaspBigPrecompServers_of_le_min {K L T : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) (hm : 2 ≤ min K L) (hTm : T ≤ min K L) :
    symmGaspBigPrecompServers K L T = K * L + min K L * T + max K L - T := by
  rw [symmGaspBigPrecompServers_def, gaspBigPrecompServers_eq hK hL hT,
    gaspBigPrecompServers_eq hL hK hT]
  have hK2 : 2 ≤ K := le_trans hm (Nat.min_le_left K L)
  have hL2 : 2 ≤ L := le_trans hm (Nat.min_le_right K L)
  have hTK : T ≤ K := le_trans hTm (Nat.min_le_left K L)
  have hTL : T ≤ L := le_trans hTm (Nat.min_le_right K L)
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun h ↦ absurd hTK h,
    ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun h ↦ absurd hTL h,
    Nat.mul_comm L K]
  rcases le_total K L with hKL | hLK
  · rw [Nat.min_eq_left hKL, Nat.max_eq_right hKL]
    have hdiff : K * T + L ≤ L * T + K := by
      have : (L - K) * 1 ≤ (L - K) * T := Nat.mul_le_mul_left (L - K) hT
      have h2 : (L - K) * T + K * T = L * T := by rw [← Nat.add_mul, Nat.sub_add_cancel hKL]
      omega
    exact Nat.min_eq_right (by omega)
  · rw [Nat.min_eq_right hLK, Nat.max_eq_left hLK]
    have hdiff : L * T + K ≤ K * T + L := by
      have : (K - L) * 1 ≤ (K - L) * T := Nat.mul_le_mul_left (K - L) hT
      have h2 : (K - L) * T + L * T = K * T := by rw [← Nat.add_mul, Nat.sub_add_cancel hLK]
      omega
    exact Nat.min_eq_left (by omega)

/-- Case `2 ≤ m` and `M ≤ T` of `\eqref{Eq:GbigNpre_symm}`:
`\widehat{N}_{\mathrm{big}}^{\mathrm{pre}} = 2KL - M + T`. -/
theorem symmGaspBigPrecompServers_of_max_le {K L T : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) (hm : 2 ≤ min K L) (hMT : max K L ≤ T) :
    symmGaspBigPrecompServers K L T = 2 * K * L - max K L + T := by
  have hside : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → 2 ≤ a → b ≤ T → a * b = K * L →
      gaspBigPrecompServers b a T = 2 * K * L - b + T := by
    intro a b ha hb ha2 hbT hab
    rw [gaspBigPrecompServers_eq hb ha hT, ite_eq_right_iff.mpr (by omega)]
    have hba : b * a = K * L := by rw [Nat.mul_comm, hab]
    have h2KL : 2 * K * L = 2 * (b * a) := by rw [Nat.mul_assoc, hba]
    have hba_ge : b ≤ b * a := by have : b * 1 ≤ b * a := Nat.mul_le_mul_left b ha; omega
    rw [h2KL]
    split_ifs with hTb
    · have hTeq : T = b := le_antisymm hTb hbT
      subst T
      have : b * a + a * b + b - b = 2 * (b * a) := by
        rw [Nat.mul_comm a b, Nat.add_sub_cancel]; ring
      omega
    · rw [Nat.mul_assoc]
  rw [symmGaspBigPrecompServers_def,
    hside hL hK (le_trans hm (Nat.min_le_right K L)) (le_trans (Nat.le_max_left K L) hMT)
      (Nat.mul_comm L K),
    hside hK hL (le_trans hm (Nat.min_le_left K L)) (le_trans (Nat.le_max_right K L) hMT) rfl]
  have hKL_ge_K : K ≤ K * L := by have : K * 1 ≤ K * L := Nat.mul_le_mul_left K hL; omega
  have hKL_ge_L : L ≤ K * L := by have : 1 * L ≤ K * L := Nat.mul_le_mul_right L hK; omega
  rcases le_total K L with hKL | hLK
  · rw [Nat.max_eq_right hKL]; exact Nat.min_eq_right (by omega)
  · rw [Nat.max_eq_left hLK]; exact Nat.min_eq_left (by omega)

/-! ### Section 3.4 & Appendix C: Comparison of `\mathsf{GASP}_{\mathrm{small}}` and
`\mathsf{GASP}_{\mathrm{big}}` -/

/-- **Theorem 2 (`\label{thm:comparison_Gbig_Gsmall_new}`), Part 1**: If `min(K, L) = 1` or `T = 1`,
then `\widehat{N}_{\mathrm{small}}^{\mathrm{pre}} = \widehat{N}_{\mathrm{big}}^{\mathrm{pre}}`. -/
theorem comparison_gaspBig_gaspSmall_part1 {K L T : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT : 1 ≤ T) (h : min K L = 1 ∨ T = 1) :
    symmGaspSmallPrecompServers K L T = symmGaspBigPrecompServers K L T := by
  have hmin1_eq : min K L = 1 →
      (K : ℤ) * L + K + L + 2 * T - 4 - ((T : ℤ) - 2) / min (K : ℤ) (L : ℤ) =
        ((2 * max K L + T - 1 : ℕ) : ℤ) := by
    intro hm1
    have hm1Z : min (K : ℤ) (L : ℤ) = 1 := by rw [← Nat.cast_min, hm1, Nat.cast_one]
    rw [hm1Z, Int.ediv_one]
    rcases le_total K L with hKL | hLK
    · have hK1 : K = 1 := by omega
      subst K; rw [Nat.max_eq_right hKL]; omega
    · have hL1 : L = 1 := by omega
      subst L; rw [Nat.max_eq_left hLK]; omega
  rcases h with hm1 | hT1
  · rw [symmGaspBigPrecompServers_of_min_eq_one hK hL hT hm1]
    have hsm := symmGaspSmallPrecompServers_eq (T := T) hK hL hT
    rw [hmin1_eq hm1] at hsm; exact Int.ofNat_inj.mp hsm
  · subst T
    by_cases hm1 : min K L = 1
    · rw [symmGaspBigPrecompServers_of_min_eq_one hK hL (le_refl 1) hm1]
      have hsm := symmGaspSmallPrecompServers_eq (T := 1) hK hL (le_refl 1)
      rw [hmin1_eq hm1] at hsm; exact Int.ofNat_inj.mp hsm
    · have hsm := symmGaspSmallPrecompServers_eq (T := 1) hK hL (le_refl 1)
      norm_num only at hsm
      rw [← Nat.cast_min, neg_one_ediv_of_one_le (le_min hK hL)] at hsm
      rw [symmGaspBigPrecompServers_of_le_min hK hL (le_refl 1) (by omega) (by omega)]
      have hmin_max : min K L + max K L = K + L := min_add_max K L
      omega

/-- **Theorem 2 (`\label{thm:comparison_Gbig_Gsmall_new}`), Part 2**: If `2 ≤ T ≤ min(K, L)`, then
`\widehat{N}_{\mathrm{small}}^{\mathrm{pre}} ≤ \widehat{N}_{\mathrm{big}}^{\mathrm{pre}}`, with
equality if and only if `min(K, L) = T = 2`. -/
theorem comparison_gaspBig_gaspSmall_part2 {K L T : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hT2 : 2 ≤ T) (hTm : T ≤ min K L) :
    symmGaspSmallPrecompServers K L T ≤ symmGaspBigPrecompServers K L T ∧
      (symmGaspSmallPrecompServers K L T = symmGaspBigPrecompServers K L T ↔
        min K L = 2 ∧ T = 2) := by
  have wlog_le : ∀ {a b : ℕ}, 1 ≤ a → 1 ≤ b → a ≤ b → T ≤ a →
      symmGaspSmallPrecompServers a b T ≤ symmGaspBigPrecompServers a b T ∧
        (symmGaspSmallPrecompServers a b T = symmGaspBigPrecompServers a b T ↔
          a = 2 ∧ T = 2) := by
    intro a b ha hb hab hTa
    have ha2 : 2 ≤ a := le_trans hT2 hTa
    have hmin_ab : min a b = a := Nat.min_eq_left hab
    rw [symmGaspBigPrecompServers_of_le_min ha hb (by omega) (by rwa [hmin_ab])
      (by rwa [hmin_ab]), hmin_ab, Nat.max_eq_right hab]
    have hsm := symmGaspSmallPrecompServers_eq (T := T) ha hb (by omega)
    rw [min_eq_left (Int.ofNat_le.mpr hab)] at hsm
    have hdiv : ((T : ℤ) - 2) / (a : ℤ) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    rw [hdiv, sub_zero] at hsm
    have hsm_nat : symmGaspSmallPrecompServers a b T = a * b + a + b + 2 * T - 4 := by omega
    have hmul : (a - 2) * (T - 2) + 2 * a + 2 * T = a * T + 4 := by
      calc
        (a - 2) * (T - 2) + 2 * a + 2 * T = (a - 2) * (T - 2) + (a - 2) * 2 + 2 * T + 4 := by
          have : (a - 2 + 2) * 2 = 2 * a := by rw [Nat.sub_add_cancel ha2]; ring
          linarith
        _ = (a - 2) * (T - 2 + 2) + 2 * T + 4 := by ring
        _ = (a - 2) * T + 2 * T + 4 := by rw [Nat.sub_add_cancel hT2]
        _ = (a - 2 + 2) * T + 4 := by ring
        _ = a * T + 4 := by rw [Nat.sub_add_cancel ha2]
    have hT_le : T ≤ a * T := Nat.le_mul_of_pos_left T (by omega)
    have hsub1 : (a * b + a * T + b - T) + T = a * b + a * T + b :=
      Nat.sub_add_cancel (by nlinarith)
    have hsub2 : (a - T) + T = a := Nat.sub_add_cancel hTa
    have hsub3 : (a * b + a + b + 2 * T - 4) + 4 = a * b + a + b + 2 * T :=
      Nat.sub_add_cancel (by omega)
    have hbig_nat : a * b + a * T + b - T = symmGaspSmallPrecompServers a b T +
        ((a - 2) * (T - 2) + (a - T)) := by omega
    rw [hbig_nat]
    refine ⟨Nat.le_add_right _ _, ?_⟩
    constructor
    · intro heq
      have hzero : (a - 2) * (T - 2) + (a - T) = 0 := by omega
      have hmul0 : (a - 2) * (T - 2) = 0 := by omega
      rcases Nat.mul_eq_zero.mp hmul0 with h1 | h2 <;> omega
    · rintro ⟨ha_eq, hT_eq⟩
      simp [ha_eq, hT_eq]
  rcases le_total K L with hKL | hLK
  · rw [Nat.min_eq_left hKL]
    exact wlog_le hK hL hKL (by rwa [Nat.min_eq_left hKL] at hTm)
  · rw [Nat.min_eq_right hLK, symmGaspSmallPrecompServers_def, symmGaspPrecompServers_def,
      Nat.min_comm, ← symmGaspPrecompServers_def, ← symmGaspSmallPrecompServers_def,
      symmGaspBigPrecompServers_def, Nat.min_comm, ← symmGaspBigPrecompServers_def]
    exact wlog_le hL hK hLK (by rwa [Nat.min_eq_right hLK] at hTm)

/-- **Theorem 2 (`\label{thm:comparison_Gbig_Gsmall_new}`), Part 3**: If `2 ≤ min(K, L)` and
`(max(K, L) * (min(K, L))^2 - 2) / (min(K, L) - 1) < T`, then
`\widehat{N}_{\mathrm{big}}^{\mathrm{pre}} < \widehat{N}_{\mathrm{small}}^{\mathrm{pre}}`. -/
theorem comparison_gaspBig_gaspSmall_part3 {K L T : ℕ}
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hm : 2 ≤ min K L)
    (hT : ((max K L : ℝ) * (min K L : ℝ) ^ 2 - 2) / ((min K L : ℝ) - 1) < (T : ℝ)) :
    symmGaspBigPrecompServers K L T < symmGaspSmallPrecompServers K L T := by
  set m := min K L
  set M := max K L
  have hmM : m ≤ M := le_trans (Nat.min_le_left K L) (Nat.le_max_left K L)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  have hm_cast : min (K : ℝ) (L : ℝ) = (m : ℝ) := by exact_mod_cast (rfl : min K L = m)
  have hM_cast : max (K : ℝ) (L : ℝ) = (M : ℝ) := by exact_mod_cast (rfl : max K L = M)
  rw [hm_cast, hM_cast, div_lt_iff₀ hm1_pos] at hT
  have hT_int_ineq : (M : ℤ) * (m : ℤ) ^ 2 - 2 < (T : ℤ) * ((m : ℤ) - 1) := by exact_mod_cast hT
  have hMT : M ≤ T := by
    by_contra hlt
    have hTM : (T : ℤ) ≤ (M : ℤ) - 1 := by omega
    have hmZ : (2 : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
    have hMZ : (2 : ℤ) ≤ (M : ℤ) := by omega
    have h1 : (T : ℤ) * ((m : ℤ) - 1) ≤ ((M : ℤ) - 1) * ((m : ℤ) - 1) :=
      mul_le_mul_of_nonneg_right hTM (by omega)
    have h2 : ((M : ℤ) - 1) * ((m : ℤ) - 1) = (M : ℤ) * ((m : ℤ) - 1) - ((m : ℤ) - 1) := by ring
    have h3 : 2 * (M : ℤ) ≤ (M : ℤ) * (m : ℤ) := by nlinarith
    have h4 : 2 * ((M : ℤ) * (m : ℤ)) ≤ (M : ℤ) * (m : ℤ) ^ 2 := by nlinarith
    linarith
  have hT1 : 1 ≤ T := by omega
  rw [symmGaspBigPrecompServers_of_max_le hK hL hT1 hm hMT]
  change 2 * K * L - M + T < symmGaspSmallPrecompServers K L T
  have hsm := symmGaspSmallPrecompServers_eq (T := T) hK hL hT1
  rw [← Nat.cast_min] at hsm
  change (symmGaspSmallPrecompServers K L T : ℤ) =
    (K : ℤ) * L + K + L + 2 * T - 4 - ((T : ℤ) - 2) / (m : ℤ) at hsm
  have hKL_eq : K * L = M * m := by
    rcases le_total K L with hKL | hLK
    · simp [m, M, Nat.min_eq_left hKL, Nat.max_eq_right hKL, Nat.mul_comm]
    · simp [m, M, Nat.min_eq_right hLK, Nat.max_eq_left hLK]
  have hKL_add : K + L = M + m := by have := min_add_max K L; omega
  have hdiv_le : ((T : ℤ) - 2) / (m : ℤ) * (m : ℤ) ≤ (T : ℤ) - 2 :=
    Int.ediv_mul_le ((T : ℤ) - 2) (by omega)
  have hmul_strict : (M : ℤ) * (m : ℤ) * (m : ℤ) <
      ((T : ℤ) - ((T : ℤ) - 2) / (m : ℤ)) * (m : ℤ) := by
    have hsq : (M : ℤ) * (m : ℤ) ^ 2 = (M : ℤ) * (m : ℤ) * (m : ℤ) := by ring
    have hrhs : ((T : ℤ) - ((T : ℤ) - 2) / (m : ℤ)) * (m : ℤ) =
        (T : ℤ) * (m : ℤ) - ((T : ℤ) - 2) / (m : ℤ) * (m : ℤ) := by ring
    linarith
  have hMm_lt : (M : ℤ) * (m : ℤ) < (T : ℤ) - ((T : ℤ) - 2) / (m : ℤ) :=
    lt_of_mul_lt_mul_right hmul_strict (by omega)
  have h2KL : 2 * K * L = 2 * (K * L) := by ring
  have hM_le_2KL : M ≤ 2 * K * L := by
    have : 1 * M ≤ m * M := Nat.mul_le_mul_right M (by omega)
    have : m * M = M * m := Nat.mul_comm m M
    omega
  have hsub_big : (2 * K * L - M) + M = 2 * K * L := Nat.sub_add_cancel hM_le_2KL
  have hKLZ : (K : ℤ) * L = (M : ℤ) * (m : ℤ) := by exact_mod_cast hKL_eq
  have haddZ : (K : ℤ) + (L : ℤ) = (M : ℤ) + (m : ℤ) := by exact_mod_cast hKL_add
  have hmZ : (2 : ℤ) ≤ (m : ℤ) := Int.ofNat_le.mpr hm
  have hMZ : (2 : ℤ) ≤ (M : ℤ) := by omega
  omega

end Papers.arxiv_2405_06121
