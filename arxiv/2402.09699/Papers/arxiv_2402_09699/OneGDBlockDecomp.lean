module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Maharana, J. K. Sahoo, Néstor Thome,
   "G-Drazin inverse combined with inner inverse", arXiv:2402.09699 (v1),
   https://arxiv.org/abs/2402.09699, DOI: https://doi.org/10.1080/03081087.2024.2316786.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09699.OneGDInverse

/-!
# Core–Nilpotent Block Representation and Exactness of 1GD Inverses

This module formalizes the core–nilpotent block decomposition results at the end of Section 3 of
Maharana, Sahoo, and Thome (`arXiv:2402.09699v1`) under standard Lean axioms:

1. **Core–nilpotent block representation (`Theorem 3.16`)**: Greville block representation of
   `oneGDInverse A G_in G_gd` for arbitrary $V, L$ and $N_r^- \in N_r\{1\}$
   (`oneGDInverse_eq_fromBlocks_of_decomp`, `isInnerInverse_and_oneGDInverse_of_fromBlocks_decomp`,
   `exists_isInnerInverse_oneGDInverse_iff_fromBlocks_decomp`, and the constrained `W`-form
   `exists_isInnerInverse_oneGDInverse_iff_fromBlocks_W`).
2. **Coincidence and intersection exactness (`Corollary 3.17`)**: coincidence with `oneDInverse`
   (`oneGDInverse_eq_oneDInverse_iff_decomp`), G-Drazin membership vs `G_gd` equality together with
   a `3 × 3` counterexample (`isGDrazinInverse_oneGDInverse_iff_decomp`,
   `oneGDInverse_eq_gd_iff_decomp`, `counterexample_cor317_ii`), and the fixed-$N^-$ slice vs full
   $A\{\mathrm{GD}\} \cap A\{1\mathrm{GD}\}$ union together with a `3 × 3` counterexample
   (`oneGDInverse_intersection_fixed_gd_eq`, `oneGDInverse_intersection_eq_union`,
   `counterexample_cor317_iii_fixed_Nin`).
3. **Block alignment for `≤^{1GD}` (`Theorem 3.18`)**: fixed-witness vs existential block alignment
   characterizations (`oneGDInverse_alignment_iff_block`, `isOneGDLe_iff_exists_fromBlocks`) and
   a `2 × 2` counterexample separating them (`counterexample_thm318_fixed_vs_existential`).

## Main declarations

* `Papers.arxiv_2402_09699.oneGDInverse_eq_fromBlocks_of_decomp`,
  `isInnerInverse_and_oneGDInverse_of_fromBlocks_decomp`,
  `exists_isInnerInverse_oneGDInverse_iff_fromBlocks_decomp`,
  `exists_isInnerInverse_oneGDInverse_iff_fromBlocks_W`.
* `Papers.arxiv_2402_09699.oneGDInverse_eq_oneDInverse_iff_decomp`,
  `isGDrazinInverse_oneGDInverse_iff_decomp`, `oneGDInverse_eq_gd_iff_decomp`,
  `counterexample_cor317_ii`, `oneGDInverse_intersection_fixed_gd_eq`,
  `oneGDInverse_intersection_eq_union`, `counterexample_cor317_iii_fixed_Nin`.
* `Papers.arxiv_2402_09699.oneGDInverse_alignment_iff_block`,
  `isOneGDLe_iff_exists_fromBlocks`, `counterexample_thm318_fixed_vs_existential`.

## Source correspondence

* Section 3 (`Manuscript_LAMA-2023-0455.tex`, `arXiv:2402.09699v1`, lines 684–713):
  - Theorem 3.16 (`\label{1gd-dec}`, lines 684–693): `oneGDInverse_eq_fromBlocks_of_decomp`,
    `isInnerInverse_and_oneGDInverse_of_fromBlocks_decomp`,
    `exists_isInnerInverse_oneGDInverse_iff_fromBlocks_decomp`,
    `exists_isInnerInverse_oneGDInverse_iff_fromBlocks_W`.
  - Corollary 3.17 (lines 695–704): `oneGDInverse_eq_oneDInverse_iff_decomp`,
    `isGDrazinInverse_oneGDInverse_iff_decomp`, `oneGDInverse_eq_gd_iff_decomp`,
    `counterexample_cor317_ii`, `oneGDInverse_intersection_fixed_gd_eq`,
    `oneGDInverse_intersection_eq_union`, `counterexample_cor317_iii_fixed_Nin`.
  - Theorem 3.18 (lines 705–713): `oneGDInverse_alignment_iff_block`,
    `isOneGDLe_iff_exists_fromBlocks`, `counterexample_thm318_fixed_vs_existential`.

## Formalization Notes

* Corollary 3.17(ii) (line 699): $(I - N^- N) V = 0$ characterizes `IsGDrazinInverse A
  (oneGDInverse A G_in G_gd)` (`isGDrazinInverse_oneGDInverse_iff_decomp`), not equality with the
  fixed `G_gd` (`counterexample_cor317_ii`).
* Corollary 3.17(iii) (lines 700–702): the fixed-$N^-$ block formula describes only the
  fixed-$A^{\mathrm{GD}}$ slice (`oneGDInverse_intersection_fixed_gd_eq`), whereas
  $A\{\mathrm{GD}\} \cap A\{1\mathrm{GD}\}$ is the union over $N^- \in N\{1\}$
  (`counterexample_cor317_iii_fixed_Nin`).
* Theorem 3.18 (lines 705–713): item `(i)` prints `$A <^{1\mathrm{GD}} B$` where
  `$A \leq^{1\mathrm{GD}} B$` (`IsOneGDLe`) is intended, and condition `(ii)` characterizes
  fixed-witness alignment `A * X = B * X ∧ X * A = X * B` (`oneGDInverse_alignment_iff_block`),
  whereas `IsOneGDLe A B` is existential over $X \in A\{1\mathrm{GD}\}$
  (`counterexample_thm318_fixed_vs_existential`).
-/

@[expose] public section

namespace Papers.arxiv_2402_09699

open Matrix PaperLib

/-! ### Core–nilpotent block representation and exactness analysis -/

section CoreNilpotentHelpers

private lemma fromBlocks_toBlocks_eq {r s : Type*} (M : Matrix (r ⊕ s) (r ⊕ s) ℂ) :
    Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ = M := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

variable {s : Type*} [Fintype s] [DecidableEq s]

private lemma mul_one_sub_inner_mul {N N_in : Matrix s s ℂ} (hN : N.IsInnerInverse N_in) :
    N * (1 - N_in * N) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hN.mul_mul_eq_self, sub_self]

private lemma inner_mul_inner_mul_sub_one {N N_in : Matrix s s ℂ} (hN : N.IsInnerInverse N_in) :
    (N_in * N * N_in) * (N * N_in - 1) = 0 := by
  calc (N_in * N * N_in) * (N * N_in - 1)
      = N_in * (N * N_in * N) * N_in - N_in * N * N_in := by
          rw [Matrix.mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hN.mul_mul_eq_self, sub_self]

private lemma mul_Z_eq_mul_inner {N N_in W : Matrix s s ℂ} (hN : N.IsInnerInverse N_in) :
    N * (N_in * N * N_in + (1 - N_in * N) * W) = N * N_in := by
  calc N * (N_in * N * N_in + (1 - N_in * N) * W)
      = (N * N_in * N) * N_in + (N * (1 - N_in * N)) * W := by
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
    _ = N * N_in := by rw [hN.mul_mul_eq_self, mul_one_sub_inner_mul hN, Matrix.zero_mul, add_zero]

private lemma isInnerInverse_Z_of_W {N N_in W : Matrix s s ℂ} (hN : N.IsInnerInverse N_in) :
    N.IsInnerInverse (N_in * N * N_in + (1 - N_in * N) * W) := by
  rw [Matrix.isInnerInverse_iff, mul_Z_eq_mul_inner hN, hN.mul_mul_eq_self]

variable {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

private lemma isGDrazinInverse_iff_fromBlocks_of_decomp {A G_gd : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) :
    IsGDrazinInverse A G_gd ↔
      ∃ N_in : Matrix s s ℂ, N.IsInnerInverse N_in ∧
        G_gd = conjReindexRingEquiv e P hd.isUnit_P (Matrix.fromBlocks C⁻¹ 0 0 N_in) := by
  let E := conjReindexRingEquiv e P hd.isUnit_P
  rw [isGDrazinInverse_iff_isInnerInverse_and_commute_pow]
  refine ⟨fun ⟨hin, hcomm⟩ ↦ ?_, ?_⟩
  · have hinBlk : (Matrix.fromBlocks C 0 0 N).IsInnerInverse (E.symm G_gd) := by
      have hEA : E (Matrix.fromBlocks C 0 0 N) = A := hd.eq_conjReindexRingEquiv.symm
      have hEG : E (E.symm G_gd) = G_gd := E.apply_symm_apply G_gd
      rwa [← hEA, ← hEG, isInnerInverse_conjReindexRingEquiv_iff] at hin
    rw [← fromBlocks_toBlocks_eq (E.symm G_gd)] at hinBlk
    obtain ⟨h1, _, _, h4⟩ := (isInnerInverse_fromBlocks_core_iff hd.isUnit_C).mp hinBlk
    have hAk : E (Matrix.fromBlocks (C ^ drazinIndex A) 0 0 0) = A ^ drazinIndex A := by
      simpa only [E, conjReindexRingEquiv_apply] using hd.pow_drazinIndex_eq.symm
    have hcommBlk :
        Matrix.fromBlocks (C ^ drazinIndex A) (0 : Matrix r s ℂ) (0 : Matrix s r ℂ) 0 *
            E.symm G_gd =
          E.symm G_gd *
            Matrix.fromBlocks (C ^ drazinIndex A) (0 : Matrix r s ℂ) (0 : Matrix s r ℂ) 0 := by
      apply E.injective; rwa [map_mul, map_mul, E.apply_symm_apply, hAk]
    rw [← fromBlocks_toBlocks_eq (E.symm G_gd), Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hcommBlk
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero] at hcommBlk
    have hCkdet := (Matrix.isUnit_iff_isUnit_det _).mp (hd.isUnit_C.pow (drazinIndex A))
    have h12 : (E.symm G_gd).toBlocks₁₂ = 0 := by
      calc (E.symm G_gd).toBlocks₁₂
          = (C ^ drazinIndex A)⁻¹ * (C ^ drazinIndex A * (E.symm G_gd).toBlocks₁₂) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hCkdet, Matrix.one_mul]
        _ = 0 := by rw [hcommBlk.2.1, Matrix.mul_zero]
    have h21 : (E.symm G_gd).toBlocks₂₁ = 0 := by
      calc (E.symm G_gd).toBlocks₂₁
          = ((E.symm G_gd).toBlocks₂₁ * C ^ drazinIndex A) * (C ^ drazinIndex A)⁻¹ := by
              rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hCkdet, Matrix.mul_one]
        _ = 0 := by rw [← hcommBlk.2.2.1, Matrix.zero_mul]
    let B₂₂ := (E.symm G_gd).toBlocks₂₂
    refine ⟨B₂₂, h4, ?_⟩
    apply E.symm.injective
    rw [E.symm_apply_apply]
    conv_lhs => rw [← fromBlocks_toBlocks_eq (E.symm G_gd), h1, h12, h21]
  · rintro ⟨N_in, hN, rfl⟩
    have hin : A.IsInnerInverse (E (Matrix.fromBlocks C⁻¹ 0 0 N_in)) := by
      rw [hd.eq_conjReindexRingEquiv, isInnerInverse_conjReindexRingEquiv_iff,
        isInnerInverse_fromBlocks_core_iff hd.isUnit_C]
      exact ⟨rfl, Matrix.zero_mul N, Matrix.mul_zero N, hN⟩
    refine ⟨hin, ?_⟩
    have hCdet := (Matrix.isUnit_iff_isUnit_det C).mp hd.isUnit_C
    have hCinv : C ^ drazinIndex A * C⁻¹ = C⁻¹ * C ^ drazinIndex A := by
      rcases Nat.eq_zero_or_pos (drazinIndex A) with hk0 | hkpos
      · rw [hk0, pow_zero, Matrix.one_mul, Matrix.mul_one]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hkpos)
        rw [hm]
        calc C ^ (m + 1) * C⁻¹ = C ^ m * (C * C⁻¹) := by rw [pow_succ, Matrix.mul_assoc]
          _ = C ^ m := by rw [Matrix.mul_nonsing_inv C hCdet, Matrix.mul_one]
          _ = (C⁻¹ * C) * C ^ m := by rw [Matrix.nonsing_inv_mul C hCdet, Matrix.one_mul]
          _ = C⁻¹ * C ^ (m + 1) := by rw [Matrix.mul_assoc, ← pow_succ']
    have hAk : A ^ drazinIndex A = E (Matrix.fromBlocks (C ^ drazinIndex A) 0 0 0) := by
      simpa only [E, conjReindexRingEquiv_apply] using hd.pow_drazinIndex_eq
    change A ^ drazinIndex A * E _ = E _ * A ^ drazinIndex A
    rw [hAk, ← map_mul, ← map_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, hCinv]

end CoreNilpotentHelpers

section OneGDCoreNilpotent

variable {n r s : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  [Fintype s] [DecidableEq s]

/-- **Core–nilpotent representation of 1GD inverses (forward form)**: given a core–nilpotent
block decomposition `hd` of `A`, a G-Drazin inverse `G_gd` represented by `N_in ∈ N{1}`, an inner
`{1}`-inverse `G_in` of `A`, and any inner `{1}`-inverse `N_r_in` of `N * N_in - 1`, there exist
`V` and `L` such that `oneGDInverse A G_in G_gd` has the explicit block formula with `(2, 1)`
block `(1 - N_in * N) * V` and `(2, 2)` block
`N_in * N * N_in + (1 - N_in * N) * L - (1 - N_in * N) * L * (N * N_in - 1) * N_r_in`. -/
theorem oneGDInverse_eq_fromBlocks_of_decomp {A G_in G_gd : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N N_in N_r_in : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) (hin : A.IsInnerInverse G_in)
    (hN : N.IsInnerInverse N_in)
    (hgd : G_gd = conjReindexRingEquiv e P hd.isUnit_P (Matrix.fromBlocks C⁻¹ 0 0 N_in))
    (hNr : (N * N_in - 1).IsInnerInverse N_r_in) :
    ∃ (V : Matrix s r ℂ) (L : Matrix s s ℂ),
      oneGDInverse A G_in G_gd =
        conjReindexRingEquiv e P hd.isUnit_P
          (Matrix.fromBlocks C⁻¹ 0 ((1 - N_in * N) * V)
            (N_in * N * N_in + (1 - N_in * N) * L -
              (1 - N_in * N) * L * (N * N_in - 1) * N_r_in)) := by
  let E := conjReindexRingEquiv e P hd.isUnit_P
  have hGgd := (isGDrazinInverse_iff_fromBlocks_of_decomp hd).mpr ⟨N_in, hN, hgd⟩
  have hinBlk : (Matrix.fromBlocks C 0 0 N).IsInnerInverse (E.symm G_in) := by
    have hEA : E (Matrix.fromBlocks C 0 0 N) = A := hd.eq_conjReindexRingEquiv.symm
    have hEG : E (E.symm G_in) = G_in := E.apply_symm_apply G_in
    rwa [← hEA, ← hEG, isInnerInverse_conjReindexRingEquiv_iff] at hin
  rw [← fromBlocks_toBlocks_eq (E.symm G_in)] at hinBlk
  obtain ⟨hM1, hM2N, hNM3, hNM4⟩ := (isInnerInverse_fromBlocks_core_iff hd.isUnit_C).mp hinBlk
  have hCdet := (Matrix.isUnit_iff_isUnit_det C).mp hd.isUnit_C
  let T : Matrix s r ℂ := (E.symm G_in).toBlocks₂₁
  let Z : Matrix s s ℂ := (E.symm G_in).toBlocks₂₂ * N * N_in
  have hXblk : E.symm (oneGDInverse A G_in G_gd) = Matrix.fromBlocks C⁻¹ 0 T Z := by
    rw [oneGDInverse_def, map_mul, map_mul, hd.symm_apply_self, hgd, E.symm_apply_apply,
      ← fromBlocks_toBlocks_eq (E.symm G_in), hM1, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hM2N,
      Matrix.nonsing_inv_mul C hCdet, Matrix.one_mul]
    simp only [T, Z, Matrix.mul_assoc, Matrix.mul_nonsing_inv C hCdet, Matrix.mul_one]
  obtain ⟨V, hV⟩ := (mul_eq_zero_left_iff_exists_of_isInnerInverse hN).mp hNM3
  have hNZ : N * Z = N * N_in := by
    dsimp [Z]; rw [← Matrix.mul_assoc N _ N_in, ← Matrix.mul_assoc N _ N, hNM4.mul_mul_eq_self]
  obtain ⟨W, hW⟩ := (mul_eq_mul_inner_iff_exists_of_isInnerInverse hN).mp hNZ
  have hZNZ : Z * N * Z = Z := by
    have hblk := congrArg E.symm
      (isReflexiveInverse_oneGDInverse hin hGgd).isOuterInverse.mul_mul_eq_right
    rw [map_mul, map_mul, hd.symm_apply_self, hXblk, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hblk
    simpa only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] using hblk.2.2.2
  have hNlWNr : (1 - N_in * N) * W * (N * N_in - 1) = 0 := by
    have hinner : (N_in * N * N_in) * (N * N_in) = N_in * N * N_in := by
      have h := inner_mul_inner_mul_sub_one hN
      rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
    have hsub : (1 - N_in * N) * W * (N * N_in) = (1 - N_in * N) * W := by
      apply add_left_cancel (a := N_in * N * N_in)
      calc N_in * N * N_in + (1 - N_in * N) * W * (N * N_in)
          = (N_in * N * N_in + (1 - N_in * N) * W) * (N * N_in) := by
              rw [Matrix.add_mul, hinner]
        _ = Z * (N * Z) := by rw [← hW, hNZ]
        _ = N_in * N * N_in + (1 - N_in * N) * W := by rw [← Matrix.mul_assoc, hZNZ, hW]
    rw [Matrix.mul_sub, Matrix.mul_one, hsub, sub_self]
  obtain ⟨L, hL⟩ := (mul_mul_eq_zero_iff_exists_of_isInnerInverse
    (isInnerInverse_one_sub_inner_mul_one hN) hNr).mp hNlWNr
  have hNlW : (1 - N_in * N) * W =
      (1 - N_in * N) * L - (1 - N_in * N) * L * (N * N_in - 1) * N_r_in := by
    rw [hL, Matrix.mul_sub, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 - N_in * N) (1 - N_in * N),
      (isIdempotentElem_one_sub_inner_mul hN).eq]
  refine ⟨V, L, E.symm.injective ?_⟩
  rw [E.symm_apply_apply, hXblk]
  change Matrix.fromBlocks C⁻¹ 0 T Z = _
  dsimp [T]; rw [hV, hW, hNlW, add_sub_assoc]

/-- **Core–nilpotent representation of 1GD inverses (converse)**: for any matrices `V`, `L` and
any inner `{1}`-inverse `N_r_in` of `N * N_in - 1`, the block matrix produced by the Section 3
core–nilpotent formula is itself an inner `{1}`-inverse `G_in` of `A` satisfying
`oneGDInverse A G_in G_gd = G_in`. -/
theorem isInnerInverse_and_oneGDInverse_of_fromBlocks_decomp {A G_gd : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N N_in N_r_in : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) (hN : N.IsInnerInverse N_in)
    (hgd : G_gd = conjReindexRingEquiv e P hd.isUnit_P (Matrix.fromBlocks C⁻¹ 0 0 N_in))
    (hNr : (N * N_in - 1).IsInnerInverse N_r_in) (V : Matrix s r ℂ) (L : Matrix s s ℂ) :
    let G_in := conjReindexRingEquiv e P hd.isUnit_P
      (Matrix.fromBlocks C⁻¹ 0 ((1 - N_in * N) * V)
        (N_in * N * N_in + (1 - N_in * N) * L -
          (1 - N_in * N) * L * (N * N_in - 1) * N_r_in))
    A.IsInnerInverse G_in ∧ oneGDInverse A G_in G_gd = G_in := by
  intro G_in
  let E := conjReindexRingEquiv e P hd.isUnit_P
  let Z : Matrix s s ℂ :=
    N_in * N * N_in + (1 - N_in * N) * L - (1 - N_in * N) * L * (N * N_in - 1) * N_r_in
  have hNNl := mul_one_sub_inner_mul hN
  have hNZ : N * Z = N * N_in := by
    calc N * Z = N * (N_in * N * N_in + (1 - N_in * N) * L) -
          (N * (1 - N_in * N)) * L * (N * N_in - 1) * N_r_in := by
            dsimp [Z]; rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
      _ = N * N_in := by
            rw [mul_Z_eq_mul_inner hN, hNNl, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
              sub_zero]
  have hZNr : Z * (N * N_in - 1) = 0 := by
    calc Z * (N * N_in - 1) = (N_in * N * N_in) * (N * N_in - 1) +
          ((1 - N_in * N) * L * (N * N_in - 1) -
            (1 - N_in * N) * L * ((N * N_in - 1) * N_r_in * (N * N_in - 1))) := by
            dsimp [Z]; rw [Matrix.sub_mul, Matrix.add_mul, add_sub_assoc]
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [inner_mul_inner_mul_sub_one hN, hNr.mul_mul_eq_self, sub_self, add_zero]
  have hZNN : Z * (N * N_in) = Z := by
    rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hZNr
  have hCdet := (Matrix.isUnit_iff_isUnit_det C).mp hd.isUnit_C
  refine ⟨?_, E.symm.injective ?_⟩
  · rw [hd.eq_conjReindexRingEquiv, isInnerInverse_conjReindexRingEquiv_iff,
      isInnerInverse_fromBlocks_core_iff hd.isUnit_C]
    exact ⟨rfl, Matrix.zero_mul N, by rw [← Matrix.mul_assoc, hNNl, Matrix.zero_mul],
      by rw [Matrix.isInnerInverse_iff, hNZ, hN.mul_mul_eq_self]⟩
  · rw [oneGDInverse_def, map_mul, map_mul, hd.symm_apply_self, hgd, E.symm_apply_apply,
      E.symm_apply_apply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.nonsing_inv_mul C hCdet, Matrix.one_mul]
    rw [Matrix.mul_assoc ((1 - N_in * N) * V) C C⁻¹, Matrix.mul_nonsing_inv C hCdet,
      Matrix.mul_one, Matrix.mul_assoc Z N N_in, hZNN]

/-- Full equivalence characterizing `{X | ∃ G_in, A.IsInnerInverse G_in ∧ X = oneGDInverse A G_in
G_gd}` via the block representation with parameters `V` and `L`. -/
theorem exists_isInnerInverse_oneGDInverse_iff_fromBlocks_decomp {A G_gd X : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N N_in N_r_in : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) (hN : N.IsInnerInverse N_in)
    (hgd : G_gd = conjReindexRingEquiv e P hd.isUnit_P (Matrix.fromBlocks C⁻¹ 0 0 N_in))
    (hNr : (N * N_in - 1).IsInnerInverse N_r_in) :
    (∃ G_in, A.IsInnerInverse G_in ∧ X = oneGDInverse A G_in G_gd) ↔
      ∃ (V : Matrix s r ℂ) (L : Matrix s s ℂ),
        X = conjReindexRingEquiv e P hd.isUnit_P
          (Matrix.fromBlocks C⁻¹ 0 ((1 - N_in * N) * V)
            (N_in * N * N_in + (1 - N_in * N) * L -
              (1 - N_in * N) * L * (N * N_in - 1) * N_r_in)) := by
  refine ⟨fun ⟨G_in, hin, hX⟩ ↦
    let ⟨V, L, hrep⟩ := oneGDInverse_eq_fromBlocks_of_decomp hd hin hN hgd hNr
    ⟨V, L, hX.trans hrep⟩, ?_⟩
  rintro ⟨V, L, rfl⟩
  obtain ⟨hin, heq⟩ := isInnerInverse_and_oneGDInverse_of_fromBlocks_decomp hd hN hgd hNr V L
  exact ⟨_, hin, heq.symm⟩

/-- Constrained `W`-parameterization of `{X | ∃ G_in, A.IsInnerInverse G_in ∧ X = oneGDInverse A
G_in G_gd}` with `(1 - N_in * N) * W * (N * N_in - 1) = 0`. -/
theorem exists_isInnerInverse_oneGDInverse_iff_fromBlocks_W {A G_gd X : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N N_in : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) (hN : N.IsInnerInverse N_in)
    (hgd : G_gd = conjReindexRingEquiv e P hd.isUnit_P (Matrix.fromBlocks C⁻¹ 0 0 N_in)) :
    (∃ G_in, A.IsInnerInverse G_in ∧ X = oneGDInverse A G_in G_gd) ↔
      ∃ (V : Matrix s r ℂ) (W : Matrix s s ℂ),
        (1 - N_in * N) * W * (N * N_in - 1) = 0 ∧
        X = conjReindexRingEquiv e P hd.isUnit_P
          (Matrix.fromBlocks C⁻¹ 0 ((1 - N_in * N) * V)
            (N_in * N * N_in + (1 - N_in * N) * W)) := by
  have hNr := isInnerInverse_mul_inner_sub_one_neg hN
  rw [exists_isInnerInverse_oneGDInverse_iff_fromBlocks_decomp hd hN hgd hNr]
  refine ⟨?_, fun ⟨V, W, hW, hX⟩ ↦ ⟨V, W, by rwa [hW, Matrix.zero_mul, sub_zero]⟩⟩
  rintro ⟨V, L, rfl⟩
  refine ⟨V, L - L * (N * N_in - 1) * (N * N_in - 1), ?_, ?_⟩
  · have hid : (L - L * (N * N_in - 1) * (N * N_in - 1)) * (N * N_in - 1) = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc L, Matrix.mul_assoc L, hNr.mul_mul_eq_self, sub_self]
    rw [Matrix.mul_assoc, hid, Matrix.mul_zero]
  · congr 2
    rw [add_sub_assoc, Matrix.mul_assoc (1 - N_in * N) L (N * N_in - 1),
      Matrix.mul_assoc (1 - N_in * N) (L * (N * N_in - 1)) (N * N_in - 1),
      ← Matrix.mul_sub (1 - N_in * N)]

/-- **Coincidence of 1GD and 1D inverses in core–nilpotent coordinates**: under the representation
of `oneGDInverse A G_in G_gd` with parameters `V` and `L`, `oneGDInverse A G_in G_gd = oneDInverse
A G_in` holds if and only if
`N_in * N * N_in = (N_in * N - 1) * L + (1 - N_in * N) * L * (N * N_in - 1) * N_r_in`. -/
theorem oneGDInverse_eq_oneDInverse_iff_decomp {A G_in G_gd : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N N_in N_r_in : Matrix s s ℂ}
    {V : Matrix s r ℂ} {L : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) (hN : N.IsInnerInverse N_in)
    (hgd : G_gd = conjReindexRingEquiv e P hd.isUnit_P (Matrix.fromBlocks C⁻¹ 0 0 N_in))
    (hrep :
      oneGDInverse A G_in G_gd =
        conjReindexRingEquiv e P hd.isUnit_P
          (Matrix.fromBlocks C⁻¹ 0 ((1 - N_in * N) * V)
            (N_in * N * N_in + (1 - N_in * N) * L -
              (1 - N_in * N) * L * (N * N_in - 1) * N_r_in))) :
    oneGDInverse A G_in G_gd = oneDInverse A G_in ↔
      N_in * N * N_in =
        (N_in * N - 1) * L + (1 - N_in * N) * L * (N * N_in - 1) * N_r_in := by
  let E := conjReindexRingEquiv e P hd.isUnit_P
  have hGgd := (isGDrazinInverse_iff_fromBlocks_of_decomp hd).mpr ⟨N_in, hN, hgd⟩
  have h1D_eq : oneDInverse A G_in = oneGDInverse A G_in G_gd * A * drazinInverse A := by
    rw [oneGDInverse_mul hGgd, oneDInverse_def]
  have hCdet := (Matrix.isUnit_iff_isUnit_det C).mp hd.isUnit_C
  have h1D_blk :
      E.symm (oneDInverse A G_in) = Matrix.fromBlocks C⁻¹ 0 ((1 - N_in * N) * V) 0 := by
    have hD : E.symm (drazinInverse A) = Matrix.fromBlocks C⁻¹ 0 0 0 := by
      rw [hd.drazinInverse_eq, ← conjReindexRingEquiv_apply e P hd.isUnit_P, E.symm_apply_apply]
    rw [h1D_eq, map_mul, map_mul, hrep, E.symm_apply_apply, hd.symm_apply_self, hD,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.nonsing_inv_mul C hCdet, Matrix.one_mul]
    rw [Matrix.mul_assoc ((1 - N_in * N) * V) C C⁻¹, Matrix.mul_nonsing_inv C hCdet,
      Matrix.mul_one]
  rw [← E.symm.injective.eq_iff, hrep, E.symm_apply_apply, h1D_blk, Matrix.fromBlocks_inj]
  have hneg : (N_in * N - 1) * L = -((1 - N_in * N) * L) := by
    rw [← neg_sub (1 : Matrix s s ℂ) (N_in * N), Matrix.neg_mul]
  refine ⟨fun ⟨_, _, _, h22⟩ ↦ ?_, fun h ↦ ⟨rfl, rfl, rfl, ?_⟩⟩
  · rw [hneg, ← sub_eq_zero]; rw [← h22]; abel
  · rw [h, hneg]; abel

/-- **When `oneGDInverse A G_in G_gd` is itself a G-Drazin inverse of `A`**: this holds if and
only if `(1 - N_in * N) * V = 0`. -/
theorem isGDrazinInverse_oneGDInverse_iff_decomp {A G_in G_gd : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N N_in N_r_in : Matrix s s ℂ}
    {V : Matrix s r ℂ} {L : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) (hN : N.IsInnerInverse N_in)
    (hrep :
      oneGDInverse A G_in G_gd =
        conjReindexRingEquiv e P hd.isUnit_P
          (Matrix.fromBlocks C⁻¹ 0 ((1 - N_in * N) * V)
            (N_in * N * N_in + (1 - N_in * N) * L -
              (1 - N_in * N) * L * (N * N_in - 1) * N_r_in))) :
    IsGDrazinInverse A (oneGDInverse A G_in G_gd) ↔ (1 - N_in * N) * V = 0 := by
  let E := conjReindexRingEquiv e P hd.isUnit_P
  let Z : Matrix s s ℂ :=
    N_in * N * N_in + (1 - N_in * N) * L - (1 - N_in * N) * L * (N * N_in - 1) * N_r_in
  have hNNl := mul_one_sub_inner_mul hN
  have hNZ : N * Z = N * N_in := by
    calc N * Z = N * (N_in * N * N_in + (1 - N_in * N) * L) -
          (N * (1 - N_in * N)) * L * (N * N_in - 1) * N_r_in := by
            dsimp [Z]; rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
      _ = N * N_in := by
            rw [mul_Z_eq_mul_inner hN, hNNl, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
              sub_zero]
  rw [isGDrazinInverse_iff_fromBlocks_of_decomp hd]
  refine ⟨fun ⟨_, _, hX⟩ ↦ (Matrix.fromBlocks_inj.mp (E.injective (hrep.symm.trans hX))).2.2.1,
    fun hV ↦ ⟨Z, by rw [Matrix.isInnerInverse_iff, hNZ, hN.mul_mul_eq_self], ?_⟩⟩
  change oneGDInverse A G_in G_gd = E (Matrix.fromBlocks C⁻¹ 0 0 Z); rw [hrep, hV]

/-- **Exact equality `oneGDInverse A G_in G_gd = G_gd`**: holds if and only if both
`(1 - N_in * N) * V = 0` and the `(2, 2)` block equals `N_in`. -/
theorem oneGDInverse_eq_gd_iff_decomp {A G_in G_gd : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N N_in N_r_in : Matrix s s ℂ}
    {V : Matrix s r ℂ} {L : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N)
    (hgd : G_gd = conjReindexRingEquiv e P hd.isUnit_P (Matrix.fromBlocks C⁻¹ 0 0 N_in))
    (hrep :
      oneGDInverse A G_in G_gd =
        conjReindexRingEquiv e P hd.isUnit_P
          (Matrix.fromBlocks C⁻¹ 0 ((1 - N_in * N) * V)
            (N_in * N * N_in + (1 - N_in * N) * L -
              (1 - N_in * N) * L * (N * N_in - 1) * N_r_in))) :
    oneGDInverse A G_in G_gd = G_gd ↔
      (1 - N_in * N) * V = 0 ∧
        N_in * N * N_in + (1 - N_in * N) * L -
          (1 - N_in * N) * L * (N * N_in - 1) * N_r_in = N_in := by
  rw [hrep, hgd, (conjReindexRingEquiv e P hd.isUnit_P).injective.eq_iff, Matrix.fromBlocks_inj]
  exact ⟨fun ⟨_, _, h21, h22⟩ ↦ ⟨h21, h22⟩, fun ⟨h21, h22⟩ ↦ ⟨rfl, rfl, h21, h22⟩⟩

/-- **Counterexample on `Fin 3` showing that `(1 - N_in * N) * V = 0` does not imply
`oneGDInverse A G_in G_gd = G_gd`**: with `A = diag(1) ⊕ J_2(0)`, `N_in = ![![0, 1], ![1, 0]]`,
and `G_in = G_gd`, we have `V = 0` and `IsGDrazinInverse A (oneGDInverse A G_in G_gd)`, yet
`oneGDInverse A G_in G_gd ≠ G_gd`. -/
theorem counterexample_cor317_ii :
    ∃ (e : Fin 1 ⊕ Fin 2 ≃ Fin 3) (A P : Matrix (Fin 3) (Fin 3) ℂ) (hP : IsUnit P)
      (C : Matrix (Fin 1) (Fin 1) ℂ) (N N_in N_r_in L : Matrix (Fin 2) (Fin 2) ℂ)
      (V : Matrix (Fin 2) (Fin 1) ℂ) (G_in G_gd : Matrix (Fin 3) (Fin 3) ℂ),
      IsCoreNilpotentBlockDecomp A e P C N ∧
      A.IsInnerInverse G_in ∧ N.IsInnerInverse N_in ∧
      G_gd = conjReindexRingEquiv e P hP (Matrix.fromBlocks C⁻¹ 0 0 N_in) ∧
      (N * N_in - 1).IsInnerInverse N_r_in ∧
      oneGDInverse A G_in G_gd =
        conjReindexRingEquiv e P hP
          (Matrix.fromBlocks C⁻¹ 0 ((1 - N_in * N) * V)
            (N_in * N * N_in + (1 - N_in * N) * L -
              (1 - N_in * N) * L * (N * N_in - 1) * N_r_in)) ∧
      (1 - N_in * N) * V = 0 ∧
      IsGDrazinInverse A (oneGDInverse A G_in G_gd) ∧
      oneGDInverse A G_in G_gd ≠ G_gd := by
  let e : Fin 1 ⊕ Fin 2 ≃ Fin 3 := finSumFinEquiv
  let C : Matrix (Fin 1) (Fin 1) ℂ := 1
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
  let N_in : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
  let hP : IsUnit (1 : Matrix (Fin 3) (Fin 3) ℂ) := isUnit_one
  let E := conjReindexRingEquiv e (1 : Matrix (Fin 3) (Fin 3) ℂ) hP
  let A : Matrix (Fin 3) (Fin 3) ℂ := E (Matrix.fromBlocks C 0 0 N)
  let G : Matrix (Fin 3) (Fin 3) ℂ := E (Matrix.fromBlocks C⁻¹ 0 0 N_in)
  have hN_nil : IsNilpotent N := ⟨2, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hd : IsCoreNilpotentBlockDecomp A e 1 C N :=
    isCoreNilpotentBlockDecomp_iff.mpr ⟨hP, isUnit_one, hN_nil, rfl⟩
  have hN : N.IsInnerInverse N_in := by
    rw [Matrix.isInnerInverse_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, N_in, Matrix.mul_apply, Fin.sum_univ_two]
  have hG_gd := (isGDrazinInverse_iff_fromBlocks_of_decomp hd).mpr ⟨N_in, hN, rfl⟩
  have hNr := isInnerInverse_mul_inner_sub_one_neg hN
  have hrep :
      oneGDInverse A G G =
        E (Matrix.fromBlocks C⁻¹ 0 ((1 - N_in * N) * (0 : Matrix (Fin 2) (Fin 1) ℂ))
          (N_in * N * N_in + (1 - N_in * N) * 0 -
            (1 - N_in * N) * 0 * (N * N_in - 1) * (N * N_in - 1))) := by
    apply E.symm.injective
    rw [oneGDInverse_def, map_mul, map_mul, hd.symm_apply_self, E.symm_apply_apply,
      E.symm_apply_apply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [C]
  have hne : oneGDInverse A G G ≠ G := by
    intro heq
    have hblk := (Matrix.fromBlocks_inj.mp (E.injective (hrep.symm.trans heq))).2.2.2
    simp only [Matrix.mul_zero, add_zero] at hblk
    have h01 := congrFun (congrFun hblk 0) 1
    simp [N, N_in] at h01
  exact ⟨e, A, 1, hP, C, N, N_in, N * N_in - 1, 0, 0, G, G, hd, hG_gd.isInnerInverse, hN, rfl,
    hNr, hrep, Matrix.mul_zero _,
    (isGDrazinInverse_oneGDInverse_iff_decomp hd hN hrep).mpr (Matrix.mul_zero _), hne⟩

/-- **Fixed-`G_gd` slice of $A\{\mathrm{GD}\} \cap A\{1\mathrm{GD}\}$**: for a fixed `G_gd`
represented by `N_in ∈ N{1}`, the set of G-Drazin inverses of `A` of the form
`oneGDInverse A G_in G_gd` equals the block family
`E (fromBlocks C⁻¹ 0 0 (N_in * N * N_in + (1 - N_in * N) * W))` with
`(1 - N_in * N) * W * (N * N_in - 1) = 0`. -/
theorem oneGDInverse_intersection_fixed_gd_eq {A G_gd : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N N_in : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) (hN : N.IsInnerInverse N_in)
    (hgd : G_gd = conjReindexRingEquiv e P hd.isUnit_P (Matrix.fromBlocks C⁻¹ 0 0 N_in)) :
    {X : Matrix n n ℂ | IsGDrazinInverse A X ∧
        ∃ G_in, A.IsInnerInverse G_in ∧ X = oneGDInverse A G_in G_gd} =
      {X : Matrix n n ℂ | ∃ W : Matrix s s ℂ,
        (1 - N_in * N) * W * (N * N_in - 1) = 0 ∧
        X = conjReindexRingEquiv e P hd.isUnit_P
          (Matrix.fromBlocks C⁻¹ 0 0 (N_in * N * N_in + (1 - N_in * N) * W))} := by
  let E := conjReindexRingEquiv e P hd.isUnit_P
  refine Set.ext fun X ↦ ⟨?_, ?_⟩
  · rintro ⟨hXgd, hX1gd⟩
    obtain ⟨V, W, hW, hrep⟩ :=
      (exists_isInnerInverse_oneGDInverse_iff_fromBlocks_W hd hN hgd).mp hX1gd
    obtain ⟨_, _, hXgd'⟩ := (isGDrazinInverse_iff_fromBlocks_of_decomp hd).mp hXgd
    have hV := (Matrix.fromBlocks_inj.mp (E.injective (hrep.symm.trans hXgd'))).2.2.1
    exact ⟨W, hW, by rw [hrep, hV]⟩
  · rintro ⟨W, hW, rfl⟩
    exact ⟨(isGDrazinInverse_iff_fromBlocks_of_decomp hd).mpr ⟨_, isInnerInverse_Z_of_W hN, rfl⟩,
      (exists_isInnerInverse_oneGDInverse_iff_fromBlocks_W hd hN hgd).mpr
        ⟨0, W, hW, by rw [Matrix.mul_zero]⟩⟩

/-- **Full intersection $A\{\mathrm{GD}\} \cap A\{1\mathrm{GD}\}$**: equals the union of the
block families over all `N_in ∈ N{1}`. -/
theorem oneGDInverse_intersection_eq_union {A : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) :
    {X : Matrix n n ℂ | IsGDrazinInverse A X ∧ IsOneGDInverse A X} =
      {X : Matrix n n ℂ | ∃ N_in W : Matrix s s ℂ, N.IsInnerInverse N_in ∧
        (1 - N_in * N) * W * (N * N_in - 1) = 0 ∧
        X = conjReindexRingEquiv e P hd.isUnit_P
          (Matrix.fromBlocks C⁻¹ 0 0 (N_in * N * N_in + (1 - N_in * N) * W))} := by
  let E := conjReindexRingEquiv e P hd.isUnit_P
  refine Set.ext fun X ↦ ⟨?_, ?_⟩
  · rintro ⟨hXgd, G_in, G_gd, hin, hgd, rfl⟩
    obtain ⟨N_in, hN, hGgd⟩ := (isGDrazinInverse_iff_fromBlocks_of_decomp hd).mp hgd
    have hmem : oneGDInverse A G_in G_gd ∈
        {Y | IsGDrazinInverse A Y ∧ ∃ G, A.IsInnerInverse G ∧ Y = oneGDInverse A G G_gd} :=
      ⟨hXgd, G_in, hin, rfl⟩
    rw [oneGDInverse_intersection_fixed_gd_eq hd hN hGgd] at hmem
    obtain ⟨W, hW, hX⟩ := hmem
    exact ⟨N_in, W, hN, hW, hX⟩
  · rintro ⟨N_in, W, hN, hW, rfl⟩
    let G_gd := E (Matrix.fromBlocks C⁻¹ 0 0 N_in)
    have hgd := (isGDrazinInverse_iff_fromBlocks_of_decomp hd).mpr ⟨N_in, hN, rfl⟩
    have hmem : E (Matrix.fromBlocks C⁻¹ 0 0 (N_in * N * N_in + (1 - N_in * N) * W)) ∈
        {Y | ∃ W' : Matrix s s ℂ, (1 - N_in * N) * W' * (N * N_in - 1) = 0 ∧
          Y = E (Matrix.fromBlocks C⁻¹ 0 0 (N_in * N * N_in + (1 - N_in * N) * W'))} :=
      ⟨W, hW, rfl⟩
    rw [← oneGDInverse_intersection_fixed_gd_eq hd hN rfl] at hmem
    exact ⟨hmem.1, let ⟨G_in, hin, hX⟩ := hmem.2; ⟨G_in, G_gd, hin, hgd, hX⟩⟩

/-- **Counterexample on `Fin 3` showing `A{GD} ∩ A{1GD}` strictly contains a fixed-`N_in` slice**:
for `A = diag(1) ⊕ J_2(0)` and `N_in = ![![0, 0], ![1, 0]]`, the reflexive G-Drazin inverse using
`N_in' = ![![0, 0], ![1, 1]]` lies in `A{GD} ∩ A{1GD}` but cannot be written as
`oneGDInverse A G_in G_gd` for `G_gd` built from `N_in`. -/
theorem counterexample_cor317_iii_fixed_Nin :
    ∃ (e : Fin 1 ⊕ Fin 2 ≃ Fin 3) (A P : Matrix (Fin 3) (Fin 3) ℂ) (hP : IsUnit P)
      (C : Matrix (Fin 1) (Fin 1) ℂ) (N N_in : Matrix (Fin 2) (Fin 2) ℂ)
      (G_gd X : Matrix (Fin 3) (Fin 3) ℂ),
      IsCoreNilpotentBlockDecomp A e P C N ∧ N.IsInnerInverse N_in ∧
      G_gd = conjReindexRingEquiv e P hP (Matrix.fromBlocks C⁻¹ 0 0 N_in) ∧
      IsGDrazinInverse A X ∧ IsOneGDInverse A X ∧
      ¬ (∃ G_in, A.IsInnerInverse G_in ∧ X = oneGDInverse A G_in G_gd) := by
  let e : Fin 1 ⊕ Fin 2 ≃ Fin 3 := finSumFinEquiv
  let C : Matrix (Fin 1) (Fin 1) ℂ := 1
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
  let N_in : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 0]]
  let N_in' : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 1]]
  let hP : IsUnit (1 : Matrix (Fin 3) (Fin 3) ℂ) := isUnit_one
  let E := conjReindexRingEquiv e (1 : Matrix (Fin 3) (Fin 3) ℂ) hP
  let A : Matrix (Fin 3) (Fin 3) ℂ := E (Matrix.fromBlocks C 0 0 N)
  let G_gd : Matrix (Fin 3) (Fin 3) ℂ := E (Matrix.fromBlocks C⁻¹ 0 0 N_in)
  let X : Matrix (Fin 3) (Fin 3) ℂ := E (Matrix.fromBlocks C⁻¹ 0 0 N_in')
  have hN_nil : IsNilpotent N := ⟨2, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, sq, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hd : IsCoreNilpotentBlockDecomp A e 1 C N :=
    isCoreNilpotentBlockDecomp_iff.mpr ⟨hP, isUnit_one, hN_nil, rfl⟩
  have hN : N.IsInnerInverse N_in := by
    rw [Matrix.isInnerInverse_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, N_in, Matrix.mul_apply, Fin.sum_univ_two]
  have hN' : N.IsInnerInverse N_in' := by
    rw [Matrix.isInnerInverse_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, N_in', Matrix.mul_apply, Fin.sum_univ_two]
  have hXgd := (isGDrazinInverse_iff_fromBlocks_of_decomp hd).mpr ⟨N_in', hN', rfl⟩
  have hXX : oneGDInverse A X X = X := by
    apply E.symm.injective
    rw [oneGDInverse_def, map_mul, map_mul, hd.symm_apply_self, E.symm_apply_apply,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [C, inv_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;>
      simp [N, N_in', Matrix.mul_apply, Fin.sum_univ_two]
  have hnot : ¬ (∃ G_in, A.IsInnerInverse G_in ∧ X = oneGDInverse A G_in G_gd) := by
    intro h
    have hmem : X ∈ {Y : Matrix (Fin 3) (Fin 3) ℂ | IsGDrazinInverse A Y ∧
        ∃ G_in, A.IsInnerInverse G_in ∧ Y = oneGDInverse A G_in G_gd} := ⟨hXgd, h⟩
    rw [oneGDInverse_intersection_fixed_gd_eq hd hN rfl] at hmem
    obtain ⟨W, _, hXeq⟩ := hmem
    have hNZ := congrArg (fun M ↦ N * M) (Matrix.fromBlocks_inj.mp (E.injective hXeq)).2.2.2
    rw [mul_Z_eq_mul_inner hN] at hNZ
    have h01 := congrFun (congrFun hNZ 0) 1
    simp [N, N_in, N_in', Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact ⟨e, A, 1, hP, C, N, N_in, G_gd, X, hd, hN, rfl, hXgd,
    ⟨X, X, hXgd.isInnerInverse, hXgd, hXX.symm⟩, hnot⟩

/-- **Fixed-witness core–nilpotent alignment equivalence**: for fixed `G_in`, `G_gd` with block
parameters `V`, `W` satisfying `(1 - N_in * N) * W * (N * N_in - 1) = 0` and
`Z = N_in * N * N_in + (1 - N_in * N) * W`, the alignment equations
`A * oneGDInverse A G_in G_gd = B * oneGDInverse A G_in G_gd` and
`oneGDInverse A G_in G_gd * A = oneGDInverse A G_in G_gd * B` hold if and only if `B` has the
block form with `(1, 1)` block `C`, `(1, 2)` block `0`, `(2, 1)` block
`-B₄ * (1 - N_in * N) * V * C`, and `(2, 2)` block `B₄` satisfying `B₄ * Z = N * N_in` and
`Z * B₄ = N_in * N + (1 - N_in * N) * W * N`. -/
theorem oneGDInverse_alignment_iff_block {A B G_in G_gd : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N N_in W : Matrix s s ℂ}
    {V : Matrix s r ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) (hN : N.IsInnerInverse N_in)
    (_hW : (1 - N_in * N) * W * (N * N_in - 1) = 0)
    (hrep :
      oneGDInverse A G_in G_gd =
        conjReindexRingEquiv e P hd.isUnit_P
          (Matrix.fromBlocks C⁻¹ 0 ((1 - N_in * N) * V)
            (N_in * N * N_in + (1 - N_in * N) * W))) :
    A * oneGDInverse A G_in G_gd = B * oneGDInverse A G_in G_gd ∧
        oneGDInverse A G_in G_gd * A = oneGDInverse A G_in G_gd * B ↔
      ∃ B₄ : Matrix s s ℂ,
        B₄ * (N_in * N * N_in + (1 - N_in * N) * W) = N * N_in ∧
        (N_in * N * N_in + (1 - N_in * N) * W) * B₄ = N_in * N + (1 - N_in * N) * W * N ∧
        B = conjReindexRingEquiv e P hd.isUnit_P
          (Matrix.fromBlocks C 0 (-B₄ * (1 - N_in * N) * V * C) B₄) := by
  let E := conjReindexRingEquiv e P hd.isUnit_P
  let Z : Matrix s s ℂ := N_in * N * N_in + (1 - N_in * N) * W
  let T : Matrix s r ℂ := (1 - N_in * N) * V
  have hCdet := (Matrix.isUnit_iff_isUnit_det C).mp hd.isUnit_C
  have hNT : N * T = 0 := by
    dsimp [T]; rw [← Matrix.mul_assoc, mul_one_sub_inner_mul hN, Matrix.zero_mul]
  have hNZ : N * Z = N * N_in := mul_Z_eq_mul_inner hN
  have hZN : Z * N = N_in * N + (1 - N_in * N) * W * N := by
    dsimp [Z]; rw [Matrix.add_mul, Matrix.mul_assoc (N_in * N) N_in N,
      Matrix.mul_assoc N_in N (N_in * N), ← Matrix.mul_assoc N N_in N, hN.mul_mul_eq_self]
  have hAX_blk :
      E.symm (A * oneGDInverse A G_in G_gd) = Matrix.fromBlocks 1 0 0 (N * N_in) := by
    rw [map_mul, hd.symm_apply_self, hrep, E.symm_apply_apply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_nonsing_inv C hCdet]
    change Matrix.fromBlocks 1 0 (N * T) (N * Z) = _; rw [hNT, hNZ]
  have hXA_blk : E.symm (oneGDInverse A G_in G_gd * A) =
      Matrix.fromBlocks 1 0 (T * C) (N_in * N + (1 - N_in * N) * W * N) := by
    rw [map_mul, hrep, hd.symm_apply_self, E.symm_apply_apply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.nonsing_inv_mul C hCdet]
    change Matrix.fromBlocks 1 0 (T * C) (Z * N) = _; rw [hZN]
  refine ⟨fun ⟨hAXB, hXAB⟩ ↦ ?_, ?_⟩
  · have hAXB_blk := congrArg E.symm hAXB
    have hXAB_blk := congrArg E.symm hXAB
    rw [hAX_blk, map_mul, hrep, E.symm_apply_apply, ← fromBlocks_toBlocks_eq (E.symm B),
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hAXB_blk
    rw [hXA_blk, map_mul, hrep, E.symm_apply_apply, ← fromBlocks_toBlocks_eq (E.symm B),
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at hXAB_blk
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hAXB_blk hXAB_blk
    let B₁ := (E.symm B).toBlocks₁₁; let B₂ := (E.symm B).toBlocks₁₂
    let B₃ := (E.symm B).toBlocks₂₁; let B₄ := (E.symm B).toBlocks₂₂
    have hB1 : B₁ = C := by
      calc B₁ = C * (C⁻¹ * B₁) := by
              rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv C hCdet, Matrix.one_mul]
        _ = C := by rw [← hXAB_blk.1, Matrix.mul_one]
    have hB2 : B₂ = 0 := by
      calc B₂ = C * (C⁻¹ * B₂) := by
              rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv C hCdet, Matrix.one_mul]
        _ = 0 := by rw [← hXAB_blk.2.1, Matrix.mul_zero]
    have hB3 : B₃ = -B₄ * T * C := by
      have h0 : B₃ * C⁻¹ = -(B₄ * T) := eq_neg_of_add_eq_zero_left hAXB_blk.2.2.1.symm
      calc B₃ = (B₃ * C⁻¹) * C := by
              rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul C hCdet, Matrix.mul_one]
        _ = -B₄ * T * C := by rw [h0]; simp only [Matrix.neg_mul]
    have hZB4 : Z * B₄ = N_in * N + (1 - N_in * N) * W * N := by
      have h22 := hXAB_blk.2.2.2.symm
      change T * B₂ + Z * B₄ = N_in * N + (1 - N_in * N) * W * N at h22
      rwa [hB2, Matrix.mul_zero, zero_add] at h22
    refine ⟨B₄, hAXB_blk.2.2.2.symm, hZB4, E.symm.injective ?_⟩
    rw [E.symm_apply_apply, ← fromBlocks_toBlocks_eq (E.symm B)]
    change Matrix.fromBlocks B₁ B₂ B₃ B₄ = _
    rw [hB1, hB2, hB3]; simp only [T, Matrix.mul_assoc]
  · rintro ⟨B₄, hB4Z, hZB4, rfl⟩
    have hZB4T : Z * (B₄ * T) = 0 := by
      calc Z * (B₄ * T) = (Z * B₄) * T := (Matrix.mul_assoc Z B₄ T).symm
        _ = (N_in * N + (1 - N_in * N) * W * N) * T := by rw [hZB4]
        _ = 0 := by rw [Matrix.add_mul, Matrix.mul_assoc N_in N,
            Matrix.mul_assoc ((1 - N_in * N) * W) N, hNT, Matrix.mul_zero, Matrix.mul_zero,
            add_zero]
    refine ⟨E.symm.injective ?_, E.symm.injective ?_⟩
    · rw [hAX_blk, map_mul, hrep, E.symm_apply_apply, E.symm_apply_apply,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.mul_nonsing_inv C hCdet]
      have h21 : (-B₄ * (1 - N_in * N) * V * C) * C⁻¹ + B₄ * ((1 - N_in * N) * V) = 0 := by
        rw [Matrix.mul_assoc (-B₄ * (1 - N_in * N) * V) C C⁻¹,
          Matrix.mul_nonsing_inv C hCdet, Matrix.mul_one, Matrix.neg_mul, Matrix.neg_mul,
          Matrix.mul_assoc B₄, neg_add_cancel]
      rw [h21]
      change Matrix.fromBlocks 1 0 0 (N * N_in) = Matrix.fromBlocks 1 0 0 (B₄ * Z)
      rw [hB4Z]
    · rw [hXA_blk, map_mul, hrep, E.symm_apply_apply, E.symm_apply_apply,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.nonsing_inv_mul C hCdet]
      have hterm : Z * (-B₄ * (1 - N_in * N) * V * C) = 0 := by
        calc Z * (-B₄ * (1 - N_in * N) * V * C)
            = -(Z * (B₄ * T) * C) := by
                simp only [T, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
          _ = 0 := by rw [hZB4T, Matrix.zero_mul, neg_zero]
      rw [hterm, add_zero]
      change Matrix.fromBlocks 1 0 (T * C) (N_in * N + (1 - N_in * N) * W * N) =
        Matrix.fromBlocks 1 0 (T * C) (Z * B₄)
      rw [hZB4]

/-- **Existential core–nilpotent characterization of `IsOneGDLe A B`**: `IsOneGDLe A B` holds if
and only if there exist `N_in`, `W`, `B₄`, `V` satisfying `N.IsInnerInverse N_in`,
`(1 - N_in * N) * W * (N * N_in - 1) = 0`, and the fixed-witness block alignment equations for
`B`. -/
theorem isOneGDLe_iff_exists_fromBlocks {A B : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) :
    IsOneGDLe A B ↔
      ∃ (N_in W B₄ : Matrix s s ℂ) (V : Matrix s r ℂ),
        N.IsInnerInverse N_in ∧
        (1 - N_in * N) * W * (N * N_in - 1) = 0 ∧
        B₄ * (N_in * N * N_in + (1 - N_in * N) * W) = N * N_in ∧
        (N_in * N * N_in + (1 - N_in * N) * W) * B₄ = N_in * N + (1 - N_in * N) * W * N ∧
        B = conjReindexRingEquiv e P hd.isUnit_P
          (Matrix.fromBlocks C 0 (-B₄ * (1 - N_in * N) * V * C) B₄) := by
  let E := conjReindexRingEquiv e P hd.isUnit_P
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨G_in, G_gd, hin, hgd, rfl⟩, hAXB, hXAB⟩
    obtain ⟨N_in, hN, hGgd⟩ := (isGDrazinInverse_iff_fromBlocks_of_decomp hd).mp hgd
    obtain ⟨V, W, hW, hrep⟩ :=
      (exists_isInnerInverse_oneGDInverse_iff_fromBlocks_W hd hN hGgd).mp ⟨G_in, hin, rfl⟩
    obtain ⟨B₄, h1, h2, hB⟩ := (oneGDInverse_alignment_iff_block hd hN hW hrep).mp ⟨hAXB, hXAB⟩
    exact ⟨N_in, W, B₄, V, hN, hW, h1, h2, hB⟩
  · rintro ⟨N_in, W, B₄, V, hN, hW, h1, h2, hB⟩
    let G_gd := E (Matrix.fromBlocks C⁻¹ 0 0 N_in)
    have hgd := (isGDrazinInverse_iff_fromBlocks_of_decomp hd).mpr ⟨N_in, hN, rfl⟩
    obtain ⟨G_in, hin, hrep⟩ :=
      (exists_isInnerInverse_oneGDInverse_iff_fromBlocks_W hd hN rfl).mpr ⟨V, W, hW, rfl⟩
    exact ⟨oneGDInverse A G_in G_gd, isOneGDInverse_oneGDInverse hin hgd,
      (oneGDInverse_alignment_iff_block hd hN hW hrep.symm).mpr ⟨B₄, h1, h2, hB⟩⟩

/-- **Counterexample on `Fin 2` separating fixed-parameter alignment from `IsOneGDLe A B`**:
taking `A = diag(1, 0)` and `B = 1` on `Fin 2`, `IsOneGDLe A B` holds (`IsLeftSharpLe A B`),
yet for the fixed choices `G_in = ![![1, 0], ![1, 0]]` (`V = 1`) and `G_gd = A` (`N_in = 0`), the
fixed witness `X = oneGDInverse A G_in G_gd` fails `A * X = B * X ∧ X * A = X * B` and `B` does
not match the fixed-parameter block form (noting also that `<^{1GD}` in the source theorem
stands for `≤^{1GD}`). -/
theorem counterexample_thm318_fixed_vs_existential :
    ∃ (e : Fin 1 ⊕ Fin 1 ≃ Fin 2) (A B P : Matrix (Fin 2) (Fin 2) ℂ) (hP : IsUnit P)
      (G_in G_gd : Matrix (Fin 2) (Fin 2) ℂ) (C : Matrix (Fin 1) (Fin 1) ℂ)
      (N N_in W : Matrix (Fin 1) (Fin 1) ℂ) (V : Matrix (Fin 1) (Fin 1) ℂ),
      IsCoreNilpotentBlockDecomp A e P C N ∧
      A.IsInnerInverse G_in ∧ IsGDrazinInverse A G_gd ∧ N.IsInnerInverse N_in ∧
      (1 - N_in * N) * W * (N * N_in - 1) = 0 ∧
      oneGDInverse A G_in G_gd =
        conjReindexRingEquiv e P hP
          (Matrix.fromBlocks C⁻¹ 0 ((1 - N_in * N) * V)
            (N_in * N * N_in + (1 - N_in * N) * W)) ∧
      IsOneGDLe A B ∧
      ¬ (A * oneGDInverse A G_in G_gd = B * oneGDInverse A G_in G_gd ∧
          oneGDInverse A G_in G_gd * A = oneGDInverse A G_in G_gd * B) ∧
      ¬ ∃ B₄ : Matrix (Fin 1) (Fin 1) ℂ,
          B = conjReindexRingEquiv e P hP
            (Matrix.fromBlocks C 0 (-B₄ * (1 - N_in * N) * V * C) B₄) := by
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
  let hP : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℂ) := isUnit_one
  let E := conjReindexRingEquiv e (1 : Matrix (Fin 2) (Fin 2) ℂ) hP
  let C : Matrix (Fin 1) (Fin 1) ℂ := 1
  let N : Matrix (Fin 1) (Fin 1) ℂ := 0
  let A : Matrix (Fin 2) (Fin 2) ℂ := E (Matrix.fromBlocks C 0 0 N)
  let B : Matrix (Fin 2) (Fin 2) ℂ := 1
  let G_in : Matrix (Fin 2) (Fin 2) ℂ := E (Matrix.fromBlocks C⁻¹ 0 1 0)
  let G_gd : Matrix (Fin 2) (Fin 2) ℂ := E (Matrix.fromBlocks C⁻¹ 0 0 0)
  have hd : IsCoreNilpotentBlockDecomp A e 1 C N :=
    isCoreNilpotentBlockDecomp_iff.mpr ⟨hP, isUnit_one, IsNilpotent.zero, rfl⟩
  have hN : N.IsInnerInverse 0 := by rw [Matrix.isInnerInverse_iff]; simp [N]
  have hGgd := (isGDrazinInverse_iff_fromBlocks_of_decomp hd).mpr ⟨0, hN, rfl⟩
  have hGin : A.IsInnerInverse G_in := by
    rw [hd.eq_conjReindexRingEquiv, isInnerInverse_conjReindexRingEquiv_iff,
      isInnerInverse_fromBlocks_core_iff hd.isUnit_C]
    exact ⟨rfl, Matrix.zero_mul N, Matrix.zero_mul 1, hN⟩
  have hrep :
      oneGDInverse A G_in G_gd =
        E (Matrix.fromBlocks C⁻¹ 0 ((1 - (0 : Matrix (Fin 1) (Fin 1) ℂ) * N) * 1)
          (0 * N * 0 + (1 - 0 * N) * 0)) := by
    apply E.symm.injective
    rw [oneGDInverse_def, map_mul, map_mul, hd.symm_apply_self, E.symm_apply_apply,
      E.symm_apply_apply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp [C, N]
  have hLe : IsOneGDLe A B := by
    refine ⟨G_gd, ⟨G_gd, G_gd, hGgd.isInnerInverse, hGgd, ?_⟩, ?_, ?_⟩
    · apply E.symm.injective
      rw [oneGDInverse_def, map_mul, map_mul, hd.symm_apply_self, E.symm_apply_apply,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp [C, N]
    · simp only [B, Matrix.one_mul]; apply E.symm.injective
      rw [map_mul, hd.symm_apply_self, E.symm_apply_apply, Matrix.fromBlocks_multiply]
      simp [C, N]
    · simp only [B, Matrix.mul_one]; apply E.symm.injective
      rw [map_mul, hd.symm_apply_self, E.symm_apply_apply, Matrix.fromBlocks_multiply]
      simp [C, N]
  have hfailB :
      ¬ ∃ B₄ : Matrix (Fin 1) (Fin 1) ℂ,
          B = E (Matrix.fromBlocks C 0 (-B₄ * (1 - 0 * N) * 1 * C) B₄) := by
    rintro ⟨B₄, hBeq⟩
    have hblk := congrArg E.symm hBeq
    rw [map_one, ← Matrix.fromBlocks_one, E.symm_apply_apply, Matrix.fromBlocks_inj] at hblk
    have h21 : -B₄ = 0 := by simpa [C, N] using hblk.2.2.1.symm
    have h22 : B₄ = 1 := hblk.2.2.2.symm
    rw [h22] at h21
    exact one_ne_zero (neg_eq_zero.mp (congrFun (congrFun h21 0) 0))
  have hfailAlign :
      ¬ (A * oneGDInverse A G_in G_gd = B * oneGDInverse A G_in G_gd ∧
          oneGDInverse A G_in G_gd * A = oneGDInverse A G_in G_gd * B) := fun halign ↦
    let ⟨B₄, _, _, hBeq⟩ := (oneGDInverse_alignment_iff_block hd hN (by simp) hrep).mp halign
    hfailB ⟨B₄, hBeq⟩
  exact ⟨e, A, B, 1, hP, G_in, G_gd, C, N, 0, 0, 1, hd, hGin, hGgd, hN, by simp, hrep, hLe,
    hfailAlign, hfailB⟩

end OneGDCoreNilpotent

end Papers.arxiv_2402_09699
