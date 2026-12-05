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

public import Papers.arxiv_2402_09699.GD1Inverse

/-!
# Core–Nilpotent Block Representation of `GD1` Inverses and Partial Order

Formalization of Subsection 2.2 (`GD1` inverse via core–nilpotent block decomposition) of
Maharana, Sahoo, and Thome (`arXiv:2402.09699v1`) under standard Lean axioms:

1. **Core–nilpotent block parametrizations**: block characterization of `IsGDrazinInverse`
   (`isGDrazinInverse_iff_exists_fromBlocks_of_decomp`), forward and converse block
   representations of `gdOneInverse A G_gd G_in` (`exists_gdOneInverse_block_eq_of_isInnerInverse`,
   `exists_isInnerInverse_gdOneInverse_eq_block`), full characterization of `IsGDOneInverse`
   (`isGDOneInverse_iff_exists_block_of_decomp`), and `W`-parametrized form
   (`exists_block_W_of_gdOneInverse`).
2. **Coincidence with `D,-` and `G`-Drazin inverses, and `≤^{GD1}` block characterizations**:
   `gdOneInverse_eq_dOneInverse_iff`, `isGDrazinInverse_gdOneInverse_iff`,
   `gdOneInverse_eq_gd_iff`, `set_isGDrazinInverse_and_gdOneInverse_eq_of_decomp`,
   `set_isGDrazinInverse_inter_isGDOneInverse_eq_of_decomp`, fixed-witness alignment
   (`gdOneInverse_alignment_iff_block`), and existential block characterization of `IsGDOneLe`
   (`isGDOneLe_iff_exists_block_of_decomp`).
3. **Concrete counterexamples for source discrepancies**: four verified matrix counterexamples
   (`counterexample_thm216_literal_formula`, `counterexample_cor217_ii_eq_gd`,
   `counterexample_cor217_iii_fixed_Nin`, `counterexample_cor218_fixed_vs_existential`).

## Source correspondence

* Section 2, Subsection 2.2 (`Manuscript_LAMA-2023-0455.tex`, `arXiv:2402.09699v1`,
  lines 476–546): Eq. `(3)`, Theorem 2.16, and
  Corollaries 2.17–2.18.
-/

@[expose] public section

namespace Papers.arxiv_2402_09699

open Matrix PaperLib
open scoped ComplexOrder

section BlockHelpers

variable {r : Type*} [Fintype r] [DecidableEq r]

private lemma inv_mul_pow_comm_of_isUnit {C : Matrix r r ℂ} (hC : IsUnit C) (k : ℕ) :
    C ^ k * C⁻¹ = C⁻¹ * C ^ k := by
  rcases hC with ⟨u, rfl⟩
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp ⟨u, rfl⟩
  have hinv : (u : Matrix r r ℂ)⁻¹ = ↑u⁻¹ := by
    calc (u : Matrix r r ℂ)⁻¹ = (u : Matrix r r ℂ)⁻¹ * ((u : Matrix r r ℂ) * ↑u⁻¹) := by
          rw [Units.mul_inv, Matrix.mul_one]
      _ = ↑u⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  have hcomm : Commute (u : Matrix r r ℂ) ↑u⁻¹ := by
    rw [Commute, SemiconjBy, Units.mul_inv, Units.inv_mul]
  rw [hinv]; exact (hcomm.pow_left k).eq

private lemma eq_inv_of_mul_eq_one {C M : Matrix r r ℂ} (hC : IsUnit C) (h : M * C = 1) :
    M = C⁻¹ := by
  have hCdet := (Matrix.isUnit_iff_isUnit_det C).mp hC
  calc M = (M * C) * C⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv C hCdet, Matrix.mul_one]
    _ = C⁻¹ := by rw [h, Matrix.one_mul]

private lemma eq_zero_of_mul_unit {s : Type*} {C : Matrix r r ℂ} {M : Matrix s r ℂ} (hC : IsUnit C)
    (h : M * C = 0) : M = 0 := by
  have hCdet := (Matrix.isUnit_iff_isUnit_det C).mp hC
  calc M = (M * C) * C⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv C hCdet, Matrix.mul_one]
    _ = 0 := by rw [h, Matrix.zero_mul]

private lemma eq_zero_of_unit_mul {s : Type*} {C : Matrix r r ℂ} {M : Matrix r s ℂ} (hC : IsUnit C)
    (h : C * M = 0) : M = 0 := by
  have hCdet := (Matrix.isUnit_iff_isUnit_det C).mp hC
  calc M = C⁻¹ * (C * M) := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul C hCdet, Matrix.one_mul]
    _ = 0 := by rw [h, Matrix.mul_zero]

end BlockHelpers

section CoreNilpotentGD1

variable {n r s : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
  [Fintype s] [DecidableEq s]

/-- Block characterization of G-Drazin inverses under a core–nilpotent block decomposition. -/
theorem isGDrazinInverse_iff_exists_fromBlocks_of_decomp {A G_gd : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) :
    IsGDrazinInverse A G_gd ↔
      ∃ N_in : Matrix s s ℂ, N.IsInnerInverse N_in ∧
        G_gd = conjReindexRingEquiv e P hd.isUnit_P (Matrix.fromBlocks C⁻¹ 0 0 N_in) := by
  let Φ := conjReindexRingEquiv e P hd.isUnit_P; let k : ℕ := drazinIndex A
  have hA_eq : A = Φ (Matrix.fromBlocks C 0 0 N) := hd.eq_conjReindexRingEquiv
  have hAk_eq : A ^ k = Φ (Matrix.fromBlocks (C ^ k) 0 0 0) := by
    rw [hA_eq, ← map_pow, fromBlocks_diag_pow, hd.pow_drazinIndex_nilpotent_eq_zero]
  rw [isGDrazinInverse_iff_isInnerInverse_and_commute_pow]
  refine ⟨fun ⟨hin, hcomm⟩ ↦ ?_, ?_⟩
  · let M := Φ.symm G_gd; have hM_eq : Φ M = G_gd := Φ.apply_symm_apply G_gd
    have hM_blk : M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
      (Matrix.fromBlocks_toBlocks M).symm
    have hin' : (Matrix.fromBlocks C 0 0 N).IsInnerInverse
        (Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂) := by
      rw [← hM_blk, ← isInnerInverse_conjReindexRingEquiv_iff e P hd.isUnit_P, ← hA_eq, hM_eq]
      exact hin
    obtain ⟨hM11, _, _, hM22⟩ := (isInnerInverse_fromBlocks_core_iff hd.isUnit_C).mp hin'
    have hcomm' : Matrix.fromBlocks (C ^ k) 0 0 (0 : Matrix s s ℂ) * M =
        M * Matrix.fromBlocks (C ^ k) 0 0 (0 : Matrix s s ℂ) := by
      apply Φ.injective; rw [map_mul, map_mul, ← hAk_eq, hM_eq, hcomm]
    rw [hM_blk, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hcomm'
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.fromBlocks_inj] at hcomm'
    refine ⟨M.toBlocks₂₂, hM22, ?_⟩
    conv_lhs =>
      rw [← hM_eq, hM_blk, hM11, eq_zero_of_unit_mul (hd.isUnit_C.pow k) hcomm'.2.1,
        eq_zero_of_mul_unit (hd.isUnit_C.pow k) hcomm'.2.2.1.symm]
  · rintro ⟨N_in, hN, rfl⟩
    refine ⟨?_, ?_⟩
    · suffices (Φ (Matrix.fromBlocks C 0 0 N)).IsInnerInverse
          (Φ (Matrix.fromBlocks C⁻¹ 0 0 N_in)) by
        rwa [← hA_eq] at this
      rw [isInnerInverse_conjReindexRingEquiv_iff, isInnerInverse_fromBlocks_core_iff hd.isUnit_C]
      exact ⟨rfl, Matrix.zero_mul N, Matrix.mul_zero N, hN⟩
    · rw [hAk_eq, ← map_mul, ← map_mul]; congr 1
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [inv_mul_pow_comm_of_isUnit hd.isUnit_C k]

private lemma one_sub_mul_inner_mul_eq_zero {N N_in : Matrix s s ℂ}
    (hN : N.IsInnerInverse N_in) : (1 - N * N_in) * N = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, hN.mul_mul_eq_self, sub_self]

private lemma add_mul_one_sub_mul_N {N N_in K : Matrix s s ℂ} (hN : N.IsInnerInverse N_in) :
    (N_in * N * N_in + K * (1 - N * N_in)) * N = N_in * N := by
  rw [Matrix.add_mul, Matrix.mul_assoc K, one_sub_mul_inner_mul_eq_zero hN, Matrix.mul_zero,
    add_zero, Matrix.mul_assoc (N_in * N) N_in N, Matrix.mul_assoc N_in N (N_in * N),
    ← Matrix.mul_assoc N N_in N, hN.mul_mul_eq_self]

private lemma gdOneInverse_block_mul_N {N N_in N_l_in L : Matrix s s ℂ}
    (hN : N.IsInnerInverse N_in) :
    (N_in * N * N_in + L * (1 - N * N_in) -
      N_l_in * (1 - N_in * N) * L * (1 - N * N_in)) * N = N_in * N := by
  rw [Matrix.sub_mul, add_mul_one_sub_mul_N hN, Matrix.mul_assoc (N_l_in * (1 - N_in * N) * L),
    one_sub_mul_inner_mul_eq_zero hN, Matrix.mul_zero, sub_zero]

private lemma sub_idem_annihilated_eq {N N_in W : Matrix s s ℂ}
    (hW : (1 - N_in * N) * W * (1 - N * N_in) = 0) :
    N_in * N * N_in + W * (1 - N * N_in) -
        (1 - N_in * N) * (1 - N_in * N) * W * (1 - N * N_in) =
      N_in * N * N_in + W * (1 - N * N_in) := by
  rw [Matrix.mul_assoc ((1 - N_in * N) * (1 - N_in * N)),
    Matrix.mul_assoc (1 - N_in * N) (1 - N_in * N) (W * (1 - N * N_in)),
    ← Matrix.mul_assoc (1 - N_in * N) W (1 - N * N_in), hW, Matrix.mul_zero, sub_zero]

/-- Forward core–nilpotent block representation of `gdOneInverse A G_gd G_in` for any inner
`{1}`-inverse `N_l_in` of `1 - N_in * N` (repaired form with `L * (1 - N * N_in)`). -/
theorem exists_gdOneInverse_block_eq_of_isInnerInverse {A G_gd G_in : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N N_in N_l_in : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) (hN : N.IsInnerInverse N_in)
    (hGgd : G_gd = conjReindexRingEquiv e P hd.isUnit_P (Matrix.fromBlocks C⁻¹ 0 0 N_in))
    (hNl : (1 - N_in * N).IsInnerInverse N_l_in) (hin : A.IsInnerInverse G_in) :
    ∃ (V : Matrix r s ℂ) (L : Matrix s s ℂ),
      gdOneInverse A G_gd G_in = conjReindexRingEquiv e P hd.isUnit_P
        (Matrix.fromBlocks C⁻¹ (V * (1 - N * N_in)) 0
          (N_in * N * N_in + L * (1 - N * N_in) -
            N_l_in * (1 - N_in * N) * L * (1 - N * N_in))) := by
  let Φ := conjReindexRingEquiv e P hd.isUnit_P
  have hgd := (isGDrazinInverse_iff_exists_fromBlocks_of_decomp hd).mpr ⟨N_in, hN, hGgd⟩
  have hCdet := (Matrix.isUnit_iff_isUnit_det C).mp hd.isUnit_C
  let M := Φ.symm (gdOneInverse A G_gd G_in); have hM_eq : Φ M = _ := Φ.apply_symm_apply _
  have hM_blk : M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks M).symm
  have hXA : M * Matrix.fromBlocks C 0 0 N =
      Matrix.fromBlocks C⁻¹ 0 0 N_in * Matrix.fromBlocks C 0 0 N := by
    apply Φ.injective
    rw [map_mul, map_mul, hM_eq, ← hd.eq_conjReindexRingEquiv, ← hGgd, gdOneInverse_mul hin]
  rw [hM_blk, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hXA
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.nonsing_inv_mul C hCdet, Matrix.fromBlocks_inj] at hXA
  have hM11 := eq_inv_of_mul_eq_one hd.isUnit_C hXA.1
  have hM21 := eq_zero_of_mul_unit hd.isUnit_C hXA.2.2.1
  obtain ⟨V, hM12⟩ := (mul_eq_zero_right_iff_exists_of_isInnerInverse hN).mp hXA.2.1
  obtain ⟨W, hM22⟩ := (mul_eq_inner_mul_iff_exists_of_isInnerInverse hN).mp hXA.2.2.2
  have hXAX : M * Matrix.fromBlocks C 0 0 N * M = M := by
    apply Φ.injective; rw [map_mul, map_mul, hM_eq, ← hd.eq_conjReindexRingEquiv]
    exact (isReflexiveInverse_gdOneInverse hgd hin).isOuterInverse
  have hMA : M * Matrix.fromBlocks C 0 0 N = Matrix.fromBlocks 1 0 0 (N_in * N) := by
    rw [hM_blk, hM11, hM21, Matrix.fromBlocks_multiply]
    simp [Matrix.nonsing_inv_mul C hCdet, hXA.2.1, hXA.2.2.2]
  rw [hMA] at hXAX
  conv_lhs at hXAX => rw [hM_blk, hM11, hM21, Matrix.fromBlocks_multiply]
  conv_rhs at hXAX => rw [hM_blk, hM11, hM21]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    Matrix.fromBlocks_inj] at hXAX
  have hNNX := hXAX.2.2.2
  have hNW : (1 - N_in * N) * W * (1 - N * N_in) = 0 := by
    have h1 : N_in * N * (N_in * N * N_in) = N_in * N * N_in := by
      rw [Matrix.mul_assoc N_in N ((N_in * N) * N_in), ← Matrix.mul_assoc N (N_in * N) N_in,
        ← Matrix.mul_assoc N N_in N, hN.mul_mul_eq_self, ← Matrix.mul_assoc N_in N N_in]
    rw [hM22, Matrix.mul_add, h1, add_right_inj] at hNNX
    rw [Matrix.mul_assoc (1 - N_in * N) W (1 - N * N_in), Matrix.sub_mul, Matrix.one_mul, hNNX,
      sub_self]
  obtain ⟨L, hW⟩ := (mul_mul_eq_zero_iff_exists_of_isInnerInverse hNl
    (isInnerInverse_one_sub_mul_inner_self hN)).mp hNW
  have hNr_idem := (isIdempotentElem_one_sub_mul_inner hN).eq
  have hWNr : W * (1 - N * N_in) =
      L * (1 - N * N_in) - N_l_in * (1 - N_in * N) * L * (1 - N * N_in) := by
    rw [hW, Matrix.sub_mul]; simp only [Matrix.mul_assoc, hNr_idem]
  exact ⟨V, L, by rw [← hM_eq, hM_blk, hM11, hM12, hM21, hM22, hWNr, add_sub_assoc]⟩

/-- Reflexive `{1,2}`-inverse property for the repaired `(2,2)` block of Theorem 2.16. -/
theorem isReflexiveInverse_gdOneInverse_block {N N_in N_l_in L : Matrix s s ℂ}
    (hN : N.IsInnerInverse N_in) (hNl : (1 - N_in * N).IsInnerInverse N_l_in) :
    N.IsReflexiveInverse
      (N_in * N * N_in + L * (1 - N * N_in) -
        N_l_in * (1 - N_in * N) * L * (1 - N * N_in)) := by
  let N_l := 1 - N_in * N; let N_r := 1 - N * N_in
  let Z := N_in * N * N_in + L * N_r - N_l_in * N_l * L * N_r
  have hZN : Z * N = N_in * N := gdOneInverse_block_mul_N hN
  have hNinZ : N_in * N * Z = Z := by
    have hNin_eq : N_in * N = 1 - N_l := (sub_sub_cancel 1 (N_in * N)).symm
    have h1 : N_in * N * (N_in * N * N_in) = N_in * N * N_in := by
      rw [Matrix.mul_assoc N_in N ((N_in * N) * N_in), ← Matrix.mul_assoc N (N_in * N) N_in,
        ← Matrix.mul_assoc N N_in N, hN.mul_mul_eq_self, ← Matrix.mul_assoc N_in N N_in]
    have h2 : N_in * N * (N_l_in * N_l) = N_l_in * N_l - N_l := by
      rw [hNin_eq, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc N_l N_l_in N_l,
        hNl.mul_mul_eq_self]
    calc N_in * N * Z
        = N_in * N * (N_in * N * N_in) + (1 - N_l) * (L * N_r) -
            (N_in * N * (N_l_in * N_l)) * (L * N_r) := by
          dsimp only [Z]
          rw [Matrix.mul_sub, Matrix.mul_add]
          congr 1
          · congr 1
            rw [hNin_eq]
          · simp only [Matrix.mul_assoc]
      _ = N_in * N * N_in + (L * N_r - N_l * (L * N_r)) -
            (N_l_in * N_l * (L * N_r) - N_l * (L * N_r)) := by
          rw [h1, h2, Matrix.sub_mul 1 N_l (L * N_r), Matrix.one_mul,
            Matrix.sub_mul (N_l_in * N_l) N_l (L * N_r)]
      _ = Z := by simp only [Z, Matrix.mul_assoc]; abel
  refine Matrix.isReflexiveInverse_iff.mpr ⟨?_, ?_⟩
  · change N * Z * N = N
    rw [Matrix.mul_assoc N Z N, hZN, ← Matrix.mul_assoc N N_in N, hN.mul_mul_eq_self]
  · change Z * N * Z = Z
    rw [hZN, hNinZ]

/-- Converse realization for Theorem 2.16: every `(V, L)` yields `G_in ∈ A{1}` realizing the
repaired block matrix as `gdOneInverse A G_gd G_in`. -/
theorem exists_isInnerInverse_gdOneInverse_eq_block {A G_gd : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N N_in N_l_in : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) (hN : N.IsInnerInverse N_in)
    (hGgd : G_gd = conjReindexRingEquiv e P hd.isUnit_P (Matrix.fromBlocks C⁻¹ 0 0 N_in))
    (hNl : (1 - N_in * N).IsInnerInverse N_l_in) (V : Matrix r s ℂ) (L : Matrix s s ℂ) :
    ∃ G_in : Matrix n n ℂ, A.IsInnerInverse G_in ∧
      gdOneInverse A G_gd G_in = conjReindexRingEquiv e P hd.isUnit_P
        (Matrix.fromBlocks C⁻¹ (V * (1 - N * N_in)) 0
          (N_in * N * N_in + L * (1 - N * N_in) -
            N_l_in * (1 - N_in * N) * L * (1 - N * N_in))) := by
  have hP := hd.isUnit_P; let Φ := conjReindexRingEquiv e P hP
  have hA_eq : A = Φ (Matrix.fromBlocks C 0 0 N) := hd.eq_conjReindexRingEquiv
  have hGgd' : G_gd = Φ (Matrix.fromBlocks C⁻¹ 0 0 N_in) := hGgd
  let Z := N_in * N * N_in + L * (1 - N * N_in) - N_l_in * (1 - N_in * N) * L * (1 - N * N_in)
  have hZref := isReflexiveInverse_gdOneInverse_block (L := L) hN hNl
  let G_in := Φ (Matrix.fromBlocks C⁻¹ (V * (1 - N * N_in)) 0 Z)
  have hCdet := (Matrix.isUnit_iff_isUnit_det C).mp hd.isUnit_C
  have hNinZ : N_in * N * Z = Z := by
    rw [← gdOneInverse_block_mul_N (N_l_in := N_l_in) (L := L) hN]
    exact hZref.isOuterInverse.mul_mul_eq_right
  refine ⟨G_in, ?_, ?_⟩
  · suffices (Φ (Matrix.fromBlocks C 0 0 N)).IsInnerInverse G_in by
      rwa [← hA_eq] at this
    rw [isInnerInverse_conjReindexRingEquiv_iff, isInnerInverse_fromBlocks_core_iff hd.isUnit_C]
    exact ⟨rfl, by rw [Matrix.mul_assoc, one_sub_mul_inner_mul_eq_zero hN, Matrix.mul_zero],
      Matrix.mul_zero _, hZref.isInnerInverse⟩
  · calc gdOneInverse A G_gd G_in
        = Φ (Matrix.fromBlocks C⁻¹ 0 0 N_in) * Φ (Matrix.fromBlocks C 0 0 N) *
            Φ (Matrix.fromBlocks C⁻¹ (V * (1 - N * N_in)) 0 Z) := by
          rw [gdOneInverse_def, hGgd', hA_eq]
      _ = Φ (Matrix.fromBlocks C⁻¹ (V * (1 - N * N_in)) 0 Z) := by
          rw [← map_mul, ← map_mul]; congr 1
          rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
          simp [Matrix.nonsing_inv_mul C hCdet, hNinZ]

/-- Fixed-`G_gd` block characterization of `GD1` inverses under a core–nilpotent decomposition. -/
theorem exists_isInnerInverse_eq_gdOneInverse_iff_exists_block {A G_gd X : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N N_in N_l_in : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) (hN : N.IsInnerInverse N_in)
    (hGgd : G_gd = conjReindexRingEquiv e P hd.isUnit_P (Matrix.fromBlocks C⁻¹ 0 0 N_in))
    (hNl : (1 - N_in * N).IsInnerInverse N_l_in) :
    (∃ G_in, A.IsInnerInverse G_in ∧ X = gdOneInverse A G_gd G_in) ↔
      ∃ (V : Matrix r s ℂ) (L : Matrix s s ℂ),
        X = conjReindexRingEquiv e P hd.isUnit_P
          (Matrix.fromBlocks C⁻¹ (V * (1 - N * N_in)) 0
            (N_in * N * N_in + L * (1 - N * N_in) -
              N_l_in * (1 - N_in * N) * L * (1 - N * N_in))) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨G_in, hin, rfl⟩
    exact exists_gdOneInverse_block_eq_of_isInnerInverse hd hN hGgd hNl hin
  · rintro ⟨V, L, rfl⟩
    obtain ⟨G_in, hin, hgd1⟩ := exists_isInnerInverse_gdOneInverse_eq_block hd hN hGgd hNl V L
    exact ⟨G_in, hin, hgd1.symm⟩

/-- Full core–nilpotent block characterization of `IsGDOneInverse A X`. -/
theorem isGDOneInverse_iff_exists_block_of_decomp {A X : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) :
    IsGDOneInverse A X ↔
      ∃ (N_in : Matrix s s ℂ) (_ : N.IsInnerInverse N_in) (V : Matrix r s ℂ) (L : Matrix s s ℂ),
        X = conjReindexRingEquiv e P hd.isUnit_P
          (Matrix.fromBlocks C⁻¹ (V * (1 - N * N_in)) 0
            (N_in * N * N_in + L * (1 - N * N_in) -
              (1 - N_in * N) * L * (1 - N * N_in))) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨G_gd, G_in, hgd, hin, rfl⟩
    obtain ⟨N_in, hN, hGgd⟩ := (isGDrazinInverse_iff_exists_fromBlocks_of_decomp hd).mp hgd
    obtain ⟨V, L, hX⟩ := exists_gdOneInverse_block_eq_of_isInnerInverse hd hN hGgd
      (isInnerInverse_one_sub_inner_mul_self hN) hin
    rw [(isIdempotentElem_one_sub_inner_mul hN).eq] at hX
    exact ⟨N_in, hN, V, L, hX⟩
  · rintro ⟨N_in, hN, V, L, rfl⟩
    let G_gd := conjReindexRingEquiv e P hd.isUnit_P (Matrix.fromBlocks C⁻¹ 0 0 N_in)
    have hgd := (isGDrazinInverse_iff_exists_fromBlocks_of_decomp hd).mpr ⟨N_in, hN, rfl⟩
    obtain ⟨G_in, hin, hX⟩ := exists_isInnerInverse_gdOneInverse_eq_block hd hN (G_gd := G_gd) rfl
      (isInnerInverse_one_sub_inner_mul_self hN) V L
    rw [(isIdempotentElem_one_sub_inner_mul hN).eq] at hX
    exact ⟨G_gd, G_in, hgd, hin, hX.symm⟩

/-- `W`-parameterized block representation of `gdOneInverse A G_gd G_in` with
`(1 - N_in * N) * W * (1 - N * N_in) = 0`. -/
theorem exists_block_W_of_gdOneInverse {A G_gd G_in : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N N_in : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) (hN : N.IsInnerInverse N_in)
    (hGgd : G_gd = conjReindexRingEquiv e P hd.isUnit_P (Matrix.fromBlocks C⁻¹ 0 0 N_in))
    (hin : A.IsInnerInverse G_in) :
    ∃ (V : Matrix r s ℂ) (W : Matrix s s ℂ),
      (1 - N_in * N) * W * (1 - N * N_in) = 0 ∧
        gdOneInverse A G_gd G_in = conjReindexRingEquiv e P hd.isUnit_P
          (Matrix.fromBlocks C⁻¹ (V * (1 - N * N_in)) 0
            (N_in * N * N_in + W * (1 - N * N_in))) := by
  obtain ⟨V, L, hX⟩ := exists_gdOneInverse_block_eq_of_isInnerInverse hd hN hGgd
    (isInnerInverse_one_sub_inner_mul_self hN) hin
  let N_l := 1 - N_in * N; let N_r := 1 - N * N_in; let W := L - N_l * L * N_r
  have hNl_idem := (isIdempotentElem_one_sub_inner_mul hN).eq
  have hNr_idem := (isIdempotentElem_one_sub_mul_inner hN).eq
  have hW : N_l * W * N_r = 0 := by
    calc N_l * W * N_r = N_l * L * N_r - (N_l * N_l) * L * (N_r * N_r) := by
          simp only [W, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hNl_idem, hNr_idem, sub_self]
  have hWNr : W * N_r = L * N_r - N_l * N_l * L * N_r := by
    rw [Matrix.sub_mul, Matrix.mul_assoc (N_l * L), hNr_idem, hNl_idem]
  exact ⟨V, W, hW, by rw [hX, hWNr, add_sub_assoc]⟩

private lemma finTwoNilp_decomp :
    IsCoreNilpotentBlockDecomp
      (conjReindexRingEquiv (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3) 1 isUnit_one
        (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (Matrix.of ![![0, 1], ![0, 0]])))
      finSumFinEquiv 1 1 (Matrix.of ![![0, 1], ![0, 0]]) :=
  isCoreNilpotentBlockDecomp_iff.mpr ⟨isUnit_one, isUnit_one, ⟨2, by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
    (conjReindexRingEquiv_apply (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3) 1 isUnit_one _).symm⟩

private lemma finTwoNilp_inner :
    (Matrix.of ![![(0 : ℂ), 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ).IsInnerInverse
      (Matrix.of ![![0, 0], ![1, 0]]) := by
  rw [Matrix.isInnerInverse_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma finTwoNilp_inner_alt :
    (Matrix.of ![![(0 : ℂ), 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ).IsInnerInverse
      (Matrix.of ![![0, 0], ![1, 1]]) := by
  rw [Matrix.isInnerInverse_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete `3 × 3` counterexample showing that the literal displayed `(2,2)` block formula
`N_in * N * N_in + L * N_l_in - N_l_in * N_l * L * N_r` fails soundness and completeness. -/
theorem counterexample_thm216_literal_formula :
    let C : Matrix (Fin 1) (Fin 1) ℂ := 1
    let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
    let N_in : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 0]]
    let N_l := 1 - N_in * N; let N_r := 1 - N * N_in; let N_l_in := N_l
    let e : Fin 1 ⊕ Fin 2 ≃ Fin 3 := finSumFinEquiv; let P : Matrix (Fin 3) (Fin 3) ℂ := 1
    let Φ := conjReindexRingEquiv e P isUnit_one
    let A := Φ (Matrix.fromBlocks C 0 0 N); let G_gd := Φ (Matrix.fromBlocks C⁻¹ 0 0 N_in)
    let L₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 0]]
    let X_lit := Φ (Matrix.fromBlocks C⁻¹ 0 0
      (N_in * N * N_in + L₀ * N_l_in - N_l_in * N_l * L₀ * N_r))
    let G_in := Φ (Matrix.fromBlocks C⁻¹ 0 0 (Matrix.of ![![0, 0], ![1, 1]]))
    IsCoreNilpotentBlockDecomp A e P C N ∧ N.IsInnerInverse N_in ∧ IsGDrazinInverse A G_gd ∧
      N_l.IsInnerInverse N_l_in ∧ N_l.pinv = N_l_in ∧ ¬ IsGDOneInverse A X_lit ∧
      ¬ (∃ G, A.IsInnerInverse G ∧ gdOneInverse A G_gd G = X_lit) ∧ A.IsInnerInverse G_in ∧
      ∀ (V : Matrix (Fin 1) (Fin 2) ℂ) (L : Matrix (Fin 2) (Fin 2) ℂ),
        gdOneInverse A G_gd G_in ≠ Φ (Matrix.fromBlocks C⁻¹ (V * N_r) 0
          (N_in * N * N_in + L * N_l_in - N_l_in * N_l * L * N_r)) := by
  intro C N N_in N_l N_r N_l_in e P Φ A G_gd L₀ X_lit G_in
  have hd := finTwoNilp_decomp; have hN := finTwoNilp_inner
  have hgd := (isGDrazinInverse_iff_exists_fromBlocks_of_decomp hd).mpr ⟨N_in, hN, rfl⟩
  have hNl := isInnerInverse_one_sub_inner_mul_self hN
  have hNl_eq : N_l = Matrix.of ![![1, 0], ![0, 0]] := by
    rw [show N_l = 1 - N_in * N from rfl]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, N_in]
  have hNr_eq : N_r = Matrix.of ![![0, 0], ![0, 1]] := by
    rw [show N_r = 1 - N * N_in from rfl]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, N_in]
  have hNl_pinv : N_l.pinv = N_l_in := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr (Matrix.isMoorePenroseInverse_iff.mpr
      ⟨hNl, hNl, Matrix.IsHermitian.ext fun i j ↦ ?_, Matrix.IsHermitian.ext fun i j ↦ ?_⟩) <;>
    · fin_cases i <;> fin_cases j <;> simp [N_l_in, hNl_eq]
  have hnot_gd1 : ¬ IsGDOneInverse A X_lit := by
    rintro ⟨G₁, G₂, hgd1, hin1, h⟩
    have hinX := h ▸ (isReflexiveInverse_gdOneInverse hgd1 hin1).isInnerInverse
    change (Φ (Matrix.fromBlocks C 0 0 N)).IsInnerInverse (Φ _) at hinX
    rw [isInnerInverse_conjReindexRingEquiv_iff, isInnerInverse_fromBlocks_core_iff hd.isUnit_C]
      at hinX
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hinX.2.2.2.mul_mul_eq_self
    simp [N, N_in, N_l_in, hNl_eq, hNr_eq, L₀, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hGin : A.IsInnerInverse G_in := by
    change (Φ (Matrix.fromBlocks C 0 0 N)).IsInnerInverse (Φ _)
    rw [isInnerInverse_conjReindexRingEquiv_iff, isInnerInverse_fromBlocks_core_iff hd.isUnit_C]
    exact ⟨rfl, Matrix.zero_mul N, Matrix.mul_zero N, finTwoNilp_inner_alt⟩
  refine ⟨hd, hN, hgd, hNl, hNl_pinv, hnot_gd1,
    fun ⟨G, hin, heq⟩ ↦ hnot_gd1 ⟨G_gd, G, hgd, hin, heq.symm⟩, hGin, fun V L heq ↦ ?_⟩
  rw [gdOneInverse_def] at heq
  change Φ (Matrix.fromBlocks C⁻¹ 0 0 N_in) * Φ (Matrix.fromBlocks C 0 0 N) *
      Φ (Matrix.fromBlocks C⁻¹ 0 0 (Matrix.of ![![0, 0], ![1, 1]])) = Φ _ at heq
  rw [← map_mul, ← map_mul] at heq
  have heq' := Φ.injective heq
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at heq'
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1)
    (Matrix.fromBlocks_inj.mp heq').2.2.2
  simp [N, N_in, N_l_in, hNl_eq, hNr_eq, Matrix.mul_apply, Fin.sum_univ_two] at h11

/-- Coincidence with `dOneInverse`:
`gdOneInverse A G_gd G_in = dOneInverse A G_in ↔ N_in * N * N_in = W * (N * N_in - 1)`. -/
theorem gdOneInverse_eq_dOneInverse_iff {A G_gd G_in : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N N_in : Matrix s s ℂ}
    {V : Matrix r s ℂ} {W : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) (_hN : N.IsInnerInverse N_in)
    (hGgd : G_gd = conjReindexRingEquiv e P hd.isUnit_P (Matrix.fromBlocks C⁻¹ 0 0 N_in))
    (hin : A.IsInnerInverse G_in)
    (hX : gdOneInverse A G_gd G_in = conjReindexRingEquiv e P hd.isUnit_P
      (Matrix.fromBlocks C⁻¹ (V * (1 - N * N_in)) 0
        (N_in * N * N_in + W * (1 - N * N_in)))) :
    gdOneInverse A G_gd G_in = dOneInverse A G_in ↔ N_in * N * N_in = W * (N * N_in - 1) := by
  have hP := hd.isUnit_P; let Φ := conjReindexRingEquiv e P hP
  have hCdet := (Matrix.isUnit_iff_isUnit_det C).mp hd.isUnit_C
  have hA_eq : A = Φ (Matrix.fromBlocks C 0 0 N) := hd.eq_conjReindexRingEquiv
  have hGgd' : G_gd = Φ (Matrix.fromBlocks C⁻¹ 0 0 N_in) := hGgd
  let G' := Φ.symm G_in; have hG'_eq : Φ G' = G_in := Φ.apply_symm_apply G_in
  have hG'_blk : G' = Matrix.fromBlocks G'.toBlocks₁₁ G'.toBlocks₁₂ G'.toBlocks₂₁ G'.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks G').symm
  have hin' : (Matrix.fromBlocks C 0 0 N).IsInnerInverse
      (Matrix.fromBlocks G'.toBlocks₁₁ G'.toBlocks₁₂ G'.toBlocks₂₁ G'.toBlocks₂₂) := by
    rw [← hG'_blk, ← isInnerInverse_conjReindexRingEquiv_iff e P hP, ← hA_eq, hG'_eq]; exact hin
  obtain ⟨hG1, _, hG3, _⟩ := (isInnerInverse_fromBlocks_core_iff hd.isUnit_C).mp hin'
  have hGD1_blk : Φ.symm (gdOneInverse A G_gd G_in) =
      Matrix.fromBlocks C⁻¹ G'.toBlocks₁₂ 0 (N_in * N * G'.toBlocks₂₂) := by
    apply Φ.injective
    rw [Φ.apply_symm_apply, gdOneInverse_def, hGgd', hA_eq, ← hG'_eq, hG'_blk, hG1,
      ← map_mul, ← map_mul]
    congr 1; rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.nonsing_inv_mul C hCdet, Matrix.mul_assoc, hG3]
  have hG2 : G'.toBlocks₁₂ = V * (1 - N * N_in) :=
    (Matrix.fromBlocks_inj.mp ((Φ.symm_apply_eq.mpr hX).symm.trans hGD1_blk)).2.1.symm
  have hd_eq : Φ.symm (drazinInverse A) = Matrix.fromBlocks C⁻¹ 0 0 0 := by
    rw [Φ.symm_apply_eq, hd.drazinInverse_eq, conjReindexRingEquiv_apply]
  have hD1_blk : dOneInverse A G_in = Φ (Matrix.fromBlocks C⁻¹ (V * (1 - N * N_in)) 0 0) := by
    rw [dOneInverse_def, ← Φ.apply_symm_apply (drazinInverse A), hd_eq, hA_eq, ← hG'_eq,
      hG'_blk, hG1, hG2, ← map_mul, ← map_mul]
    congr 1; rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.nonsing_inv_mul C hCdet]
  rw [hX, hD1_blk, Φ.injective.eq_iff, Matrix.fromBlocks_inj]; simp only [true_and]
  rw [show W * (N * N_in - 1) = -(W * (1 - N * N_in)) by rw [← Matrix.mul_neg, neg_sub],
    eq_neg_iff_add_eq_zero]

/-- Membership criterion
`IsGDrazinInverse A (gdOneInverse A G_gd G_in) ↔ V * (1 - N * N_in) = 0`. -/
theorem isGDrazinInverse_gdOneInverse_iff {A G_gd G_in : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N N_in : Matrix s s ℂ}
    {V : Matrix r s ℂ} {W : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) (hN : N.IsInnerInverse N_in)
    (hX : gdOneInverse A G_gd G_in = conjReindexRingEquiv e P hd.isUnit_P
      (Matrix.fromBlocks C⁻¹ (V * (1 - N * N_in)) 0
        (N_in * N * N_in + W * (1 - N * N_in)))) :
    IsGDrazinInverse A (gdOneInverse A G_gd G_in) ↔ V * (1 - N * N_in) = 0 := by
  let Φ := conjReindexRingEquiv e P hd.isUnit_P
  let Z := N_in * N * N_in + W * (1 - N * N_in)
  rw [isGDrazinInverse_iff_exists_fromBlocks_of_decomp hd, hX]
  refine ⟨fun ⟨_, _, heq⟩ ↦ (Matrix.fromBlocks_inj.mp (Φ.injective heq)).2.1, fun hV ↦ ⟨Z, ?_, ?_⟩⟩
  · rw [Matrix.isInnerInverse_iff]
    calc N * Z * N = N * (N_in * (N * N_in * N) + W * ((1 - N * N_in) * N)) := by
          simp only [Z, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = N := by
          rw [hN.mul_mul_eq_self, one_sub_mul_inner_mul_eq_zero hN, Matrix.mul_zero, add_zero,
            ← Matrix.mul_assoc, hN.mul_mul_eq_self]
  · rw [hV]

/-- Exact equality characterization `gdOneInverse A G_gd G_in = G_gd`. -/
theorem gdOneInverse_eq_gd_iff {A G_gd G_in : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N N_in : Matrix s s ℂ}
    {V : Matrix r s ℂ} {W : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N)
    (hGgd : G_gd = conjReindexRingEquiv e P hd.isUnit_P (Matrix.fromBlocks C⁻¹ 0 0 N_in))
    (hX : gdOneInverse A G_gd G_in = conjReindexRingEquiv e P hd.isUnit_P
      (Matrix.fromBlocks C⁻¹ (V * (1 - N * N_in)) 0
        (N_in * N * N_in + W * (1 - N * N_in)))) :
    gdOneInverse A G_gd G_in = G_gd ↔
      V * (1 - N * N_in) = 0 ∧ N_in * N * N_in + W * (1 - N * N_in) = N_in := by
  let Φ := conjReindexRingEquiv e P hd.isUnit_P
  rw [hX, hGgd, Φ.injective.eq_iff, Matrix.fromBlocks_inj]; simp only [true_and]

/-- Concrete `3 × 3` counterexample showing `V * (1 - N * N_in) = 0` yields `IsGDrazinInverse`
without implying `gdOneInverse A G_gd G_in = G_gd`. -/
theorem counterexample_cor217_ii_eq_gd :
    let C : Matrix (Fin 1) (Fin 1) ℂ := 1
    let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
    let N_in : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 0]]
    let e : Fin 1 ⊕ Fin 2 ≃ Fin 3 := finSumFinEquiv; let P : Matrix (Fin 3) (Fin 3) ℂ := 1
    let Φ := conjReindexRingEquiv e P isUnit_one
    let A := Φ (Matrix.fromBlocks C 0 0 N); let G_gd := Φ (Matrix.fromBlocks C⁻¹ 0 0 N_in)
    let G_in := Φ (Matrix.fromBlocks C⁻¹ 0 0 (Matrix.of ![![0, 0], ![1, 1]]))
    let V : Matrix (Fin 1) (Fin 2) ℂ := 0
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![0, 1]]
    IsCoreNilpotentBlockDecomp A e P C N ∧ N.IsInnerInverse N_in ∧ IsGDrazinInverse A G_gd ∧
      A.IsInnerInverse G_in ∧ (1 - N_in * N) * W * (1 - N * N_in) = 0 ∧
      V * (1 - N * N_in) = 0 ∧
      gdOneInverse A G_gd G_in = Φ (Matrix.fromBlocks C⁻¹ (V * (1 - N * N_in)) 0
        (N_in * N * N_in + W * (1 - N * N_in))) ∧
      IsGDrazinInverse A (gdOneInverse A G_gd G_in) ∧ gdOneInverse A G_gd G_in ≠ G_gd := by
  intro C N N_in e P Φ A G_gd G_in V W
  have hd := finTwoNilp_decomp; have hN := finTwoNilp_inner
  have hgd := (isGDrazinInverse_iff_exists_fromBlocks_of_decomp hd).mpr ⟨N_in, hN, rfl⟩
  have hGin : A.IsInnerInverse G_in := by
    change (Φ (Matrix.fromBlocks C 0 0 N)).IsInnerInverse (Φ _)
    rw [isInnerInverse_conjReindexRingEquiv_iff, isInnerInverse_fromBlocks_core_iff hd.isUnit_C]
    exact ⟨rfl, Matrix.zero_mul N, Matrix.mul_zero N, finTwoNilp_inner_alt⟩
  have hW : (1 - N_in * N) * W * (1 - N * N_in) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, N_in, W, Matrix.mul_apply, Fin.sum_univ_two]
  have hV : V * (1 - N * N_in) = 0 := Matrix.zero_mul _
  have hZeq : N_in * N * N_in + W * (1 - N * N_in) = Matrix.of ![![0, 0], ![1, 1]] := by
    rw [Matrix.mul_sub, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, N_in, W]
  have hX : gdOneInverse A G_gd G_in = Φ (Matrix.fromBlocks C⁻¹ (V * (1 - N * N_in)) 0
      (N_in * N * N_in + W * (1 - N * N_in))) := by
    rw [gdOneInverse_def]
    change Φ (Matrix.fromBlocks C⁻¹ 0 0 N_in) * Φ (Matrix.fromBlocks C 0 0 N) *
        Φ (Matrix.fromBlocks C⁻¹ 0 0 (Matrix.of ![![0, 0], ![1, 1]])) = Φ _
    rw [← map_mul, ← map_mul]; congr 1
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hV, hZeq,
      Matrix.fromBlocks_inj, true_and]
    refine ⟨by simp [C], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, N_in, Matrix.mul_apply, Fin.sum_univ_two]
  have hne : gdOneInverse A G_gd G_in ≠ G_gd := by
    intro heq; have hblk := (gdOneInverse_eq_gd_iff hd rfl hX).mp heq; rw [hZeq] at hblk
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hblk.2
    simp [N_in] at h11
  exact ⟨hd, hN, hgd, hGin, hW, hV, hX, (isGDrazinInverse_gdOneInverse_iff hd hN hX).mpr hV, hne⟩

/-- Fixed-`N_in` block parametrization of `G`-Drazin inverses realized via `G_gd`. -/
theorem set_isGDrazinInverse_and_gdOneInverse_eq_of_decomp {A G_gd : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N N_in : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) (hN : N.IsInnerInverse N_in)
    (hGgd : G_gd = conjReindexRingEquiv e P hd.isUnit_P (Matrix.fromBlocks C⁻¹ 0 0 N_in)) :
    {X : Matrix n n ℂ | IsGDrazinInverse A X ∧
        ∃ G_in, A.IsInnerInverse G_in ∧ X = gdOneInverse A G_gd G_in} =
      {X : Matrix n n ℂ | ∃ W : Matrix s s ℂ,
        (1 - N_in * N) * W * (1 - N * N_in) = 0 ∧
        X = conjReindexRingEquiv e P hd.isUnit_P
          (Matrix.fromBlocks C⁻¹ 0 0 (N_in * N * N_in + W * (1 - N * N_in)))} := by
  ext X; simp only [Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · rintro ⟨hXgd, G_in, hin, rfl⟩
    obtain ⟨V, W, hW, hX⟩ := exists_block_W_of_gdOneInverse hd hN hGgd hin
    rw [(isGDrazinInverse_gdOneInverse_iff hd hN hX).mp hXgd] at hX; exact ⟨W, hW, hX⟩
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨G_in, hin, hgd1⟩ := exists_isInnerInverse_gdOneInverse_eq_block hd hN hGgd
      (isInnerInverse_one_sub_inner_mul_self hN) 0 W
    rw [Matrix.zero_mul, sub_idem_annihilated_eq hW] at hgd1
    have hgdX : IsGDrazinInverse A (conjReindexRingEquiv e P hd.isUnit_P
        (Matrix.fromBlocks C⁻¹ 0 0 (N_in * N * N_in + W * (1 - N * N_in)))) := by
      rw [← hgd1]
      exact (isGDrazinInverse_gdOneInverse_iff hd hN (V := 0) (W := W)
        (by rw [hgd1, Matrix.zero_mul])).mpr (Matrix.zero_mul _)
    exact ⟨hgdX, G_in, hin, hgd1.symm⟩

/-- Full intersection `A{GD} ∩ A{GD1}` under a core–nilpotent block decomposition. -/
theorem set_isGDrazinInverse_inter_isGDOneInverse_eq_of_decomp {A : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) :
    {X : Matrix n n ℂ | IsGDrazinInverse A X ∧ IsGDOneInverse A X} =
      {X : Matrix n n ℂ | ∃ N_in W : Matrix s s ℂ, N.IsInnerInverse N_in ∧
        (1 - N_in * N) * W * (1 - N * N_in) = 0 ∧
        X = conjReindexRingEquiv e P hd.isUnit_P
          (Matrix.fromBlocks C⁻¹ 0 0 (N_in * N * N_in + W * (1 - N * N_in)))} := by
  ext X; simp only [Set.mem_ofPred_eq]; refine ⟨?_, ?_⟩
  · rintro ⟨hXgd, G_gd, G_in, hgd, hin, rfl⟩
    obtain ⟨N_in, hN, hGgd⟩ := (isGDrazinInverse_iff_exists_fromBlocks_of_decomp hd).mp hgd
    have hmem : gdOneInverse A G_gd G_in ∈
        {Y | IsGDrazinInverse A Y ∧ ∃ G, A.IsInnerInverse G ∧ Y = gdOneInverse A G_gd G} :=
      ⟨hXgd, G_in, hin, rfl⟩
    rw [set_isGDrazinInverse_and_gdOneInverse_eq_of_decomp hd hN hGgd] at hmem
    rcases hmem with ⟨W, hW, hXeq⟩; exact ⟨N_in, W, hN, hW, hXeq⟩
  · rintro ⟨N_in, W, hN, hW, hXeq⟩
    let G_gd := conjReindexRingEquiv e P hd.isUnit_P (Matrix.fromBlocks C⁻¹ 0 0 N_in)
    have hgd := (isGDrazinInverse_iff_exists_fromBlocks_of_decomp hd).mpr ⟨N_in, hN, rfl⟩
    have hmem : X ∈ {Y | ∃ W', (1 - N_in * N) * W' * (1 - N * N_in) = 0 ∧
        Y = conjReindexRingEquiv e P hd.isUnit_P
          (Matrix.fromBlocks C⁻¹ 0 0 (N_in * N * N_in + W' * (1 - N * N_in)))} := ⟨W, hW, hXeq⟩
    rw [← set_isGDrazinInverse_and_gdOneInverse_eq_of_decomp hd hN rfl] at hmem
    rcases hmem with ⟨hXgd, G_in, hin, rfl⟩; exact ⟨hXgd, G_gd, G_in, hgd, hin, rfl⟩

/-- Concrete `3 × 3` counterexample showing that fixing `N_in` omits elements of
`A{GD} ∩ A{GD1}` arising from another inner inverse of `N`. -/
theorem counterexample_cor217_iii_fixed_Nin :
    let C : Matrix (Fin 1) (Fin 1) ℂ := 1
    let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
    let N_in : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 0], ![1, 0]]
    let e : Fin 1 ⊕ Fin 2 ≃ Fin 3 := finSumFinEquiv; let P : Matrix (Fin 3) (Fin 3) ℂ := 1
    let Φ := conjReindexRingEquiv e P isUnit_one; let A := Φ (Matrix.fromBlocks C 0 0 N)
    let Z' : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![1, 0]]
    let X' := Φ (Matrix.fromBlocks C⁻¹ 0 0 Z')
    IsCoreNilpotentBlockDecomp A e P C N ∧ N.IsInnerInverse N_in ∧ IsGDrazinInverse A X' ∧
      IsGDOneInverse A X' ∧ ∀ W : Matrix (Fin 2) (Fin 2) ℂ,
        X' ≠ Φ (Matrix.fromBlocks C⁻¹ 0 0 (N_in * N * N_in + W * (1 - N * N_in))) := by
  intro C N N_in e P Φ A Z' X'
  have hd := finTwoNilp_decomp; have hN := finTwoNilp_inner
  have hZ' : N.IsReflexiveInverse Z' := by
    rw [Matrix.isReflexiveInverse_iff]
    refine ⟨?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [N, Z', Matrix.mul_apply, Fin.sum_univ_two])
  have hX'gd :=
    (isGDrazinInverse_iff_exists_fromBlocks_of_decomp hd).mpr ⟨Z', hZ'.isInnerInverse, rfl⟩
  have hX'gd1 : IsGDOneInverse A X' := by
    refine ⟨X', X', hX'gd, hX'gd.isInnerInverse, ?_⟩; rw [gdOneInverse_def]
    change Φ (Matrix.fromBlocks C⁻¹ 0 0 Z') =
      Φ (Matrix.fromBlocks C⁻¹ 0 0 Z') * Φ (Matrix.fromBlocks C 0 0 N) *
        Φ (Matrix.fromBlocks C⁻¹ 0 0 Z')
    rw [← map_mul, ← map_mul]; congr 1; rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [C, hZ'.isOuterInverse.mul_mul_eq_right]
  refine ⟨hd, hN, hX'gd, hX'gd1, fun W heq ↦ ?_⟩
  have hmulN := congrArg (· * N) (Matrix.fromBlocks_inj.mp (Φ.injective heq)).2.2.2
  rw [add_mul_one_sub_mul_N hN] at hmulN
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hmulN
  simp [N, Z', Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Fixed-witness alignment equivalence for `gdOneInverse A G_gd G_in`. -/
theorem gdOneInverse_alignment_iff_block {A B G_gd G_in : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N N_in : Matrix s s ℂ}
    {V : Matrix r s ℂ} {W : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) (hN : N.IsInnerInverse N_in)
    (hX : gdOneInverse A G_gd G_in = conjReindexRingEquiv e P hd.isUnit_P
      (Matrix.fromBlocks C⁻¹ (V * (1 - N * N_in)) 0
        (N_in * N * N_in + W * (1 - N * N_in)))) :
    A * gdOneInverse A G_gd G_in = B * gdOneInverse A G_gd G_in ∧
        gdOneInverse A G_gd G_in * A = gdOneInverse A G_gd G_in * B ↔
      ∃ B₄ : Matrix s s ℂ,
        (N_in * N * N_in + W * (1 - N * N_in)) * B₄ = N_in * N ∧
        B₄ * (N_in * N * N_in + W * (1 - N * N_in)) = N * N_in + N * W * (1 - N * N_in) ∧
        B = conjReindexRingEquiv e P hd.isUnit_P
          (Matrix.fromBlocks C (-C * V * (1 - N * N_in) * B₄) 0 B₄) := by
  have hP := hd.isUnit_P; let Φ := conjReindexRingEquiv e P hP
  let N_r := 1 - N * N_in; let Y := V * N_r; let Z := N_in * N * N_in + W * N_r
  have hCdet := (Matrix.isUnit_iff_isUnit_det C).mp hd.isUnit_C
  have hYN : Y * N = 0 := by
    rw [Matrix.mul_assoc, one_sub_mul_inner_mul_eq_zero hN, Matrix.mul_zero]
  have hZN : Z * N = N_in * N := add_mul_one_sub_mul_N hN
  have hNZ : N * Z = N * N_in + N * W * N_r := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc N (N_in * N) N_in, ← Matrix.mul_assoc N N_in N,
      hN.mul_mul_eq_self, Matrix.mul_assoc N W N_r]
  have hA_eq : A = Φ (Matrix.fromBlocks C 0 0 N) := hd.eq_conjReindexRingEquiv
  have hX' : gdOneInverse A G_gd G_in = Φ (Matrix.fromBlocks C⁻¹ Y 0 Z) := hX
  let B' := Φ.symm B; have hB'_eq : Φ B' = B := Φ.apply_symm_apply B
  have hB'_blk : B' = Matrix.fromBlocks B'.toBlocks₁₁ B'.toBlocks₁₂ B'.toBlocks₂₁ B'.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks B').symm
  refine ⟨fun ⟨hAX, hXA⟩ ↦ ?_, ?_⟩
  · have hAX' : Matrix.fromBlocks C 0 0 N * Matrix.fromBlocks C⁻¹ Y 0 Z =
        B' * Matrix.fromBlocks C⁻¹ Y 0 Z := by
      apply Φ.injective; rw [map_mul, map_mul, ← hA_eq, ← hX', hB'_eq, hAX]
    have hXA' : Matrix.fromBlocks C⁻¹ Y 0 Z * Matrix.fromBlocks C 0 0 N =
        Matrix.fromBlocks C⁻¹ Y 0 Z * B' := by
      apply Φ.injective; rw [map_mul, map_mul, ← hA_eq, ← hX', hB'_eq, hXA]
    nth_rw 1 [hB'_blk] at hAX'; nth_rw 1 [hB'_blk] at hXA'
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hAX' hXA'
    simp only [Matrix.mul_nonsing_inv C hCdet, Matrix.nonsing_inv_mul C hCdet, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, hYN, hZN, Matrix.fromBlocks_inj] at hAX' hXA'
    have hCinv : IsUnit C⁻¹ := (Matrix.isUnit_iff_isUnit_det C⁻¹).mpr (by
      rw [Matrix.det_nonsing_inv]; exact hCdet.ringInverse)
    have hB1 : B'.toBlocks₁₁ = C := by
      calc B'.toBlocks₁₁ = (B'.toBlocks₁₁ * C⁻¹) * C := by
            rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul C hCdet, Matrix.mul_one]
        _ = C := by rw [← hAX'.1, Matrix.one_mul]
    have hB3 := eq_zero_of_mul_unit hCinv hAX'.2.2.1.symm
    have hB2 : B'.toBlocks₁₂ = -C * Y * B'.toBlocks₂₂ := by
      have h12 : C⁻¹ * B'.toBlocks₁₂ = -(Y * B'.toBlocks₂₂) :=
        eq_neg_of_add_eq_zero_left (by simpa [hB3] using hXA'.2.1.symm)
      calc B'.toBlocks₁₂ = C * (C⁻¹ * B'.toBlocks₁₂) := by
            rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv C hCdet, Matrix.one_mul]
        _ = -C * Y * B'.toBlocks₂₂ := by
            simp only [h12, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    refine ⟨B'.toBlocks₂₂, by simpa [hB3] using hXA'.2.2.2.symm,
      by rw [← hNZ]; simpa [hB3] using hAX'.2.2.2.symm, ?_⟩
    conv_lhs => rw [← hB'_eq, hB'_blk, hB1, hB2, hB3]
    change Φ (Matrix.fromBlocks C (-C * Y * B'.toBlocks₂₂) 0 B'.toBlocks₂₂) =
      Φ (Matrix.fromBlocks C (-C * V * (1 - N * N_in) * B'.toBlocks₂₂) 0 B'.toBlocks₂₂)
    dsimp only [Y, N_r]; rw [Matrix.mul_assoc (-C) V]
  · rintro ⟨B₄, hZB, hBZ, hB⟩
    have hCYB : -C * V * (1 - N * N_in) * B₄ = -C * Y * B₄ := by
      dsimp only [Y, N_r]; rw [Matrix.mul_assoc (-C) V]
    have hB' : B = Φ (Matrix.fromBlocks C (-C * Y * B₄) 0 B₄) := by rwa [hCYB] at hB
    rw [hX', hA_eq, hB']
    change Φ (Matrix.fromBlocks C 0 0 N) * Φ (Matrix.fromBlocks C⁻¹ Y 0 Z) =
        Φ (Matrix.fromBlocks C (-C * Y * B₄) 0 B₄) * Φ (Matrix.fromBlocks C⁻¹ Y 0 Z) ∧
      Φ (Matrix.fromBlocks C⁻¹ Y 0 Z) * Φ (Matrix.fromBlocks C 0 0 N) =
        Φ (Matrix.fromBlocks C⁻¹ Y 0 Z) * Φ (Matrix.fromBlocks C (-C * Y * B₄) 0 B₄)
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
    have hYBZ : Y * (B₄ * Z) = 0 := by rw [hBZ, ← hNZ, ← Matrix.mul_assoc, hYN, Matrix.zero_mul]
    refine ⟨congrArg Φ ?_, congrArg Φ ?_⟩
    · rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_nonsing_inv C hCdet, Matrix.zero_mul, Matrix.mul_zero, add_zero,
        zero_add, Matrix.fromBlocks_inj, true_and]
      refine ⟨?_, by rw [hNZ, hBZ]⟩
      rw [Matrix.mul_assoc (-C * Y) B₄ Z, Matrix.mul_assoc (-C) Y (B₄ * Z), hYBZ,
        Matrix.mul_zero, add_zero]
    · rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.nonsing_inv_mul C hCdet, Matrix.zero_mul, Matrix.mul_zero, add_zero,
        zero_add, Matrix.fromBlocks_inj, true_and]
      refine ⟨?_, by rw [hZN, hZB]⟩
      rw [hYN, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc C Y B₄,
        ← Matrix.mul_assoc C⁻¹ C (Y * B₄), Matrix.nonsing_inv_mul C hCdet, Matrix.one_mul,
        neg_add_cancel]

/-- Existential block characterization of `IsGDOneLe A B` under a core–nilpotent block
decomposition. -/
theorem isGDOneLe_iff_exists_block_of_decomp {A B : Matrix n n ℂ}
    {e : r ⊕ s ≃ n} {P : Matrix n n ℂ} {C : Matrix r r ℂ} {N : Matrix s s ℂ}
    (hd : IsCoreNilpotentBlockDecomp A e P C N) :
    IsGDOneLe A B ↔
      ∃ (N_in : Matrix s s ℂ) (_ : N.IsInnerInverse N_in) (V : Matrix r s ℂ)
        (W B₄ : Matrix s s ℂ),
        (1 - N_in * N) * W * (1 - N * N_in) = 0 ∧
        (N_in * N * N_in + W * (1 - N * N_in)) * B₄ = N_in * N ∧
        B₄ * (N_in * N * N_in + W * (1 - N * N_in)) = N * N_in + N * W * (1 - N * N_in) ∧
        B = conjReindexRingEquiv e P hd.isUnit_P
          (Matrix.fromBlocks C (-C * V * (1 - N * N_in) * B₄) 0 B₄) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨G_gd, G_in, hgd, hin, rfl⟩, hAX, hXA⟩
    obtain ⟨N_in, hN, hGgd⟩ := (isGDrazinInverse_iff_exists_fromBlocks_of_decomp hd).mp hgd
    obtain ⟨V, W, hW, hX⟩ := exists_block_W_of_gdOneInverse hd hN hGgd hin
    obtain ⟨B₄, hZB, hBZ, hB⟩ := (gdOneInverse_alignment_iff_block hd hN hX).mp ⟨hAX, hXA⟩
    exact ⟨N_in, hN, V, W, B₄, hW, hZB, hBZ, hB⟩
  · rintro ⟨N_in, hN, V, W, B₄, hW, hZB, hBZ, hB⟩
    let Φ := conjReindexRingEquiv e P hd.isUnit_P
    let G_gd := Φ (Matrix.fromBlocks C⁻¹ 0 0 N_in)
    have hgd := (isGDrazinInverse_iff_exists_fromBlocks_of_decomp hd).mpr ⟨N_in, hN, rfl⟩
    obtain ⟨G_in, hin, hgd1⟩ := exists_isInnerInverse_gdOneInverse_eq_block hd hN (G_gd := G_gd) rfl
      (isInnerInverse_one_sub_inner_mul_self hN) V W
    rw [sub_idem_annihilated_eq hW] at hgd1
    obtain ⟨hAX, hXA⟩ := (gdOneInverse_alignment_iff_block hd hN hgd1).mpr ⟨B₄, hZB, hBZ, hB⟩
    exact ⟨gdOneInverse A G_gd G_in, isGDOneInverse_gdOneInverse hgd hin, hAX, hXA⟩

/-- Concrete `2 × 2` counterexample showing `IsGDOneLe A B` can hold via another choice of `GD1`
inverse when fixed-witness alignment fails for `V = 0, W = 0`. -/
theorem counterexample_cor218_fixed_vs_existential :
    let C : Matrix (Fin 1) (Fin 1) ℂ := 1; let N : Matrix (Fin 1) (Fin 1) ℂ := 0
    let N_in : Matrix (Fin 1) (Fin 1) ℂ := 0; let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
    let P : Matrix (Fin 2) (Fin 2) ℂ := 1; let Φ := conjReindexRingEquiv e P isUnit_one
    let A := Φ (Matrix.fromBlocks C 0 0 N); let G_gd := Φ (Matrix.fromBlocks C⁻¹ 0 0 N_in)
    let G_in := Φ (Matrix.fromBlocks C⁻¹ 0 0 0); let V : Matrix (Fin 1) (Fin 1) ℂ := 0
    let W : Matrix (Fin 1) (Fin 1) ℂ := 0; let B := Φ (Matrix.fromBlocks C (-1) 0 1)
    IsCoreNilpotentBlockDecomp A e P C N ∧ N.IsInnerInverse N_in ∧ IsGDrazinInverse A G_gd ∧
      A.IsInnerInverse G_in ∧
      gdOneInverse A G_gd G_in = Φ (Matrix.fromBlocks C⁻¹ (V * (1 - N * N_in)) 0
        (N_in * N * N_in + W * (1 - N * N_in))) ∧
      IsGDOneLe A B ∧
      ¬ (A * gdOneInverse A G_gd G_in = B * gdOneInverse A G_gd G_in ∧
          gdOneInverse A G_gd G_in * A = gdOneInverse A G_gd G_in * B) ∧
      ¬ ∃ B₄ : Matrix (Fin 1) (Fin 1) ℂ,
          B = Φ (Matrix.fromBlocks C (-C * V * (1 - N * N_in) * B₄) 0 B₄) := by
  intro C N N_in e P Φ A G_gd G_in V W B
  have hd : IsCoreNilpotentBlockDecomp A e P C N := isCoreNilpotentBlockDecomp_iff.mpr
    ⟨isUnit_one, isUnit_one, IsNilpotent.zero,
      (conjReindexRingEquiv_apply e P isUnit_one (Matrix.fromBlocks C 0 0 N)).symm⟩
  have hN : N.IsInnerInverse N_in := Matrix.isInnerInverse_zero 0
  have hgd := (isGDrazinInverse_iff_exists_fromBlocks_of_decomp hd).mpr ⟨N_in, hN, rfl⟩
  have hGin : A.IsInnerInverse G_in := by
    change (Φ (Matrix.fromBlocks C 0 0 N)).IsInnerInverse (Φ (Matrix.fromBlocks C⁻¹ 0 0 0))
    rw [isInnerInverse_conjReindexRingEquiv_iff, isInnerInverse_fromBlocks_core_iff hd.isUnit_C]
    exact ⟨rfl, Matrix.zero_mul 0, Matrix.mul_zero 0, hN⟩
  have hX : gdOneInverse A G_gd G_in = Φ (Matrix.fromBlocks C⁻¹ (V * (1 - N * N_in)) 0
      (N_in * N * N_in + W * (1 - N * N_in))) := by
    rw [gdOneInverse_def]
    change Φ (Matrix.fromBlocks C⁻¹ 0 0 N_in) * Φ (Matrix.fromBlocks C 0 0 N) *
        Φ (Matrix.fromBlocks C⁻¹ 0 0 0) = Φ _
    rw [← map_mul, ← map_mul]; congr 1
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp [C, N, N_in, V, W]
  have hle : IsGDOneLe A B := by
    rw [isGDOneLe_iff_exists_block_of_decomp hd]
    refine ⟨0, hN, 1, 0, 1, by simp [N], by simp [N], by simp [N], ?_⟩
    change Φ (Matrix.fromBlocks C (-1) 0 1) =
      Φ (Matrix.fromBlocks C (-C * 1 * (1 - N * 0) * 1) 0 1)
    congr 1; simp [C, N]
  have hnot_align : ¬ (A * gdOneInverse A G_gd G_in = B * gdOneInverse A G_gd G_in ∧
      gdOneInverse A G_gd G_in * A = gdOneInverse A G_gd G_in * B) := by
    rintro ⟨_, hXA⟩
    rw [gdOneInverse_def] at hXA
    change Φ (Matrix.fromBlocks C⁻¹ 0 0 N_in) * Φ (Matrix.fromBlocks C 0 0 N) *
        Φ (Matrix.fromBlocks C⁻¹ 0 0 0) * Φ (Matrix.fromBlocks C 0 0 N) =
      Φ (Matrix.fromBlocks C⁻¹ 0 0 N_in) * Φ (Matrix.fromBlocks C 0 0 N) *
        Φ (Matrix.fromBlocks C⁻¹ 0 0 0) * Φ (Matrix.fromBlocks C (-1) 0 1) at hXA
    simp only [← map_mul, Matrix.fromBlocks_multiply] at hXA
    have h12 := (Matrix.fromBlocks_inj.mp (Φ.injective hXA)).2.1
    simp [C, N] at h12
  have hnot_blk : ¬ ∃ B₄ : Matrix (Fin 1) (Fin 1) ℂ,
      B = Φ (Matrix.fromBlocks C (-C * V * (1 - N * N_in) * B₄) 0 B₄) := by
    rintro ⟨B₄, heq⟩
    have h12 := (Matrix.fromBlocks_inj.mp (Φ.injective heq)).2.1
    simp [C, V] at h12
  exact ⟨hd, hN, hgd, hGin, hX, hle, hnot_align, hnot_blk⟩

end CoreNilpotentGD1

end Papers.arxiv_2402_09699
