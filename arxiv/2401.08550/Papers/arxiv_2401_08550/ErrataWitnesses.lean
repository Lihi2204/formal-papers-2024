module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v2), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.Applications.RealSpaceDynamics
public import Papers.arxiv_2401_08550.Applications.SpatialSearchExamples
public import Papers.arxiv_2401_08550.Applications.SpatialSearchStatePrep

import PaperLib.InformationTheory.QuantumCode.PauliStabilizer

/-!
# Formal Counterexamples and Repair Witnesses for Paper Errata

Provides machine-checked standard-Lean-axiom counterexamples for the remaining errata across
`arXiv:2401.08550v2` not already witnessed in the section modules, complementing the section
errata witnesses (`unary_fiveNodeChain_table_shifted`,
`oneHotPenFree_fiveNodeChain_unscaled_erratum`, `circUnaryHpen_two_eq_zero`,
`circAntiferroHpen_two_eq_zero`, `oneHot_three_spectrum`, `chainNegLaplacian_antiferro_erratum`,
`gluedTrees14Literal_erratum`, `spatialSearch_4by4_remark_erratum`,
`cycle6TableCode_caption_erratum`, `unaryPrep_printed_denominator_erratum`,
`unaryPrep_loop_bounds_erratum`, `oneHotPrep_printed_erratum`,
`subspaceFidelity_printed_denom_erratum`, `oneHotFockX_paper_not_isBlockDiag`,
`hRealSpaceText_n5_ne_repaired`, `paperDetuning_n3_not_degenerate`).

## Main declarations

- `Papers.«arxiv-2401.08550».rules_addition_requires_shared_frame_erratum` (`main.tex:312`).
- `Papers.«arxiv-2401.08550».unaryQ_diag_pauliWeight_one_erratum` (`appendix.tex:401, 492`).
- `Papers.«arxiv-2401.08550».antiferro_offdiag_sign_and_gamma_erratum`
  (`appendix.tex:453-454, 464, 493`).
- `Papers.«arxiv-2401.08550».circulant_cycle_wrap_edge_erratum` (`appendix.tex:574, 645`).
- `Papers.«arxiv-2401.08550».oneHot_imaginary_swap_sign_erratum` (`appendix.tex:785`).
- `Papers.«arxiv-2401.08550».oneHot_sumZ_shift_erratum` (`appendix.tex:732, 739`).
- `Papers.«arxiv-2401.08550».spatialSearch_endpoint_typo_erratum` (`appendix.tex:1193-1194`).

## Source correspondence

Corresponds to `arXiv:2401.08550v2` errata cataloged in `README.md#formalization-notes`.

## Formalization notes

Each theorem in this file exhibits a verified counterexample to a misprinted formula or omitted
hypothesis in `arXiv:2401.08550v2` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator

noncomputable section

private lemma hasMaxPauliWeight_zero_eq_diag {q : ℕ} {M : QubitOp q} (hM : HasMaxPauliWeight 0 M)
    (σ τ : QubitBasis q) : M σ σ = M τ τ := by
  rw [hasMaxPauliWeight_def] at hM
  refine Submodule.span_induction
    (p := fun X _ ↦ X σ σ = X τ τ) ?_ (by simp)
    (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2])
    (fun r _ _ h ↦ by simp [h]) hM
  rintro X ⟨a, b, hw, rfl⟩
  have hw0 : QuantumCode.pauliSymplecticWeight a b = 0 := Nat.eq_zero_of_le_zero hw
  obtain ⟨rfl, rfl⟩ := (QuantumCode.pauliSymplecticWeight_eq_zero_iff a b).mp hw0
  rw [Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.pauliOp_zero_zero]
  simp

/-- Erratum witness for `main.tex:312` (`thm:rules` part 1): omitting the shared `(V, U)` frame
hypothesis of `lem:addition` (`appendix.tex:41`) renders the Addition rule false: `H₁ = Z₀` embeds
`[1]` via `|0⟩` and `H₂ = Z₀` embeds `[-1]` via `|1⟩`, yet `H₁ + H₂ = 2 Z₀` has spectrum `{2, -2}`
and cannot `(1, 0, 0)`-embed `A₁ + A₂ = [0]` for any `(V, U)`. -/
theorem rules_addition_requires_shared_frame_erratum :
    let H₁ : QubitOp 1 := pauliZAt (0 : Fin 1)
    let H₂ : QubitOp 1 := pauliZAt (0 : Fin 1)
    let A₁ : TargetOp (Fin 1) := Matrix.diagonal ![1]
    let A₂ : TargetOp (Fin 1) := Matrix.diagonal ![-1]
    let V₁ : Matrix (QubitBasis 1) (Fin 1) ℂ := basisLift (fun _ ↦ (0 : QubitBasis 1))
    let V₂ : Matrix (QubitBasis 1) (Fin 1) ℂ := basisLift (fun _ ↦ fun _ ↦ 1)
    IsEmbeddingWith 1 0 0 H₁ A₁ V₁ 1 ∧
    IsEmbeddingWith 1 0 0 H₂ A₂ V₂ 1 ∧
    ¬ IsEmbedding 1 0 0 (H₁ + H₂) (A₁ + A₂) := by
  intro H₁ H₂ A₁ A₂ V₁ V₂
  have hV₁ : IsIsometry V₁ := isIsometry_basisLift fun i j _ ↦ Subsingleton.elim i j
  have hV₂ : IsIsometry V₂ := isIsometry_basisLift fun i j _ ↦ Subsingleton.elim i j
  have hbd_diag : ∀ (p : QubitBasis 1 → Prop) [DecidablePred p],
      IsBlockDiag (basisDiagProj p) (pauliZAt (0 : Fin 1)) := fun p _ ↦ by
    refine isBlockDiag_of_isHermitian (isHermitian_basisDiagProj p) (isHermitian_pauliZAt 0) ?_
    ext σ τ
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, basisDiagProj_apply,
      pauliZAt_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    by_cases hρτ : ρ = τ
    · subst hρτ
      by_cases hp : p ρ
      · simp [hp]
      · simp only [hp, and_false, ↓reduceIte, sub_zero, mul_one]
        refine Finset.sum_eq_zero fun μ _ ↦ ?_
        by_cases hμρ : μ = ρ
        · subst hμρ
          by_cases hσμ : σ = μ
          · subst hσμ; simp [hp]
          · simp [hσμ]
        · simp [hμρ]
    · simp [hρτ]
  refine ⟨isEmbeddingWith_exact hV₁ ?_ ?_, isEmbeddingWith_exact hV₂ ?_ ?_, ?_⟩
  · have hP1 : V₁ * V₁ᴴ = basisDiagProj (fun σ ↦ σ = 0) := by
      ext σ τ; rw [basisLift_proj_apply (fun i j _ ↦ Subsingleton.elim i j), basisDiagProj_apply]
      simp [Set.range_const]
    rw [hP1]; exact hbd_diag _
  · ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [V₁, H₁, A₁, basisLift_conjTranspose_mul_mul, pauliZAt_apply]
  · have hP2 : V₂ * V₂ᴴ = basisDiagProj (fun σ ↦ σ = fun _ ↦ 1) := by
      ext σ τ; rw [basisLift_proj_apply (fun i j _ ↦ Subsingleton.elim i j), basisDiagProj_apply]
      simp [Set.range_const]
    rw [hP2]; exact hbd_diag _
  · ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [V₂, H₂, A₂, basisLift_conjTranspose_mul_mul, pauliZAt_apply,
      show (1 : ZMod 2).val = 1 by rfl]
  · rintro ⟨V, U, hV, hU, hbd, _, hε⟩
    have hA0 : A₁ + A₂ = 0 := by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [A₁, A₂]
    have hZsq : (H₁ + H₂) * (H₁ + H₂) = (4 : ℂ) • (1 : QubitOp 1) := by
      have hH : H₁ + H₂ = (2 : ℂ) • pauliZAt (0 : Fin 1) := by simp [H₁, H₂, two_smul]
      rw [hH, smul_mul_smul_comm, pauliZAt_mul_self]
      norm_num
    have hUU : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
    have hUU' : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    set M := Uᴴ * (H₁ + H₂) * U
    have hMsq : M * M = (4 : ℂ) • (1 : QubitOp 1) := by
      calc M * M = Uᴴ * (H₁ + H₂) * (U * Uᴴ) * (H₁ + H₂) * U := by
            simp only [M, Matrix.mul_assoc]
        _ = Uᴴ * ((H₁ + H₂) * (H₁ + H₂)) * U := by
            rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (4 : ℂ) • (Uᴴ * U) := by
            rw [hZsq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        _ = (4 : ℂ) • 1 := by rw [hUU']
    have hVcomp : Vᴴ * M * V = 0 := by
      have h0 := norm_le_zero_iff.mp hε
      rwa [hA0, sub_zero] at h0
    have hMV : M * V = 0 := by
      have hPV : (V * Vᴴ) * V = V := by rw [Matrix.mul_assoc, hV.eq, Matrix.mul_one]
      have hbd2 : (1 - V * Vᴴ) * M * V = 0 := by
        calc (1 - V * Vᴴ) * M * V = (1 - V * Vᴴ) * M * ((V * Vᴴ) * V) := by rw [hPV]
          _ = ((1 - V * Vᴴ) * M * (V * Vᴴ)) * V := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hbd.2, Matrix.zero_mul]
      calc M * V = (1 - V * Vᴴ) * (M * V) + (V * Vᴴ) * (M * V) := by
            rw [Matrix.sub_mul, Matrix.one_mul, sub_add_cancel]
        _ = 0 + (V * Vᴴ) * (M * V) := by rw [← Matrix.mul_assoc, hbd2]
        _ = V * (Vᴴ * M * V) := by rw [zero_add]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hVcomp, Matrix.mul_zero]
    have h4V : (4 : ℂ) • V = 0 := by
      calc (4 : ℂ) • V = ((4 : ℂ) • (1 : QubitOp 1)) * V := by simp
        _ = (M * M) * V := by rw [hMsq]
        _ = M * (M * V) := Matrix.mul_assoc M M V
        _ = 0 := by rw [hMV, Matrix.mul_zero]
    have h41 : Vᴴ * ((4 : ℂ) • V) = (4 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [Matrix.mul_smul, hV.eq]
    rw [h4V, Matrix.mul_zero] at h41
    have h00 := congr_fun₂ h41 0 0
    simp at h00

/-- Erratum witness for `appendix.tex:401, 492`: for a diagonal matrix `A` (`d = 0`),
`unaryQ A` and `antiferroQ A` still contain single-qubit number operators `\hat{n}_j` and
therefore have Pauli weight `1 = max 0 1`, NOT `0`. -/
theorem unaryQ_diag_pauliWeight_one_erratum :
    let A : TargetOp (Fin 2) := Matrix.diagonal ![(1 : ℂ), 0]
    IsBandMatrix 0 A ∧
    unaryQ A = 1 - numberOpAt (0 : Fin 1) ∧
    antiferroQ A = 1 - numberOpAt (0 : Fin 1) ∧
    ¬ HasMaxPauliWeight 0 (unaryQ A) ∧
    ¬ HasMaxPauliWeight 0 (antiferroQ A) ∧
    HasMaxPauliWeight (max 0 1) (unaryQ A) ∧
    HasMaxPauliWeight (max 0 1) (antiferroQ A) := by
  intro A
  have hBand : IsBandMatrix 0 A := fun i j hij ↦ by
    have hne : i ≠ j := fun h ↦ by subst h; simp at hij
    simp [A, hne]
  have hU : unaryQ A = 1 - numberOpAt (0 : Fin 1) := by
    rw [unaryQ_def]
    simp only [show 1 ≤ 2 by omega, ↓reduceDIte, Fin.sum_univ_two, A]
    simp [show (⟨0, by omega⟩ : Fin 2) = 0 by rfl,
      show (⟨1, by omega⟩ : Fin 2) = 1 by rfl, sub_eq_add_neg]
  have hAF : antiferroQ A = 1 - numberOpAt (0 : Fin 1) := by
    rw [antiferroQ_def]
    simp only [show 1 ≤ 2 by omega, ↓reduceDIte, Fin.sum_univ_two, A]
    have hgam : antiferroGamma (Matrix.diagonal ![(1 : ℂ), 0]) = 1 := by
      rw [antiferroGamma_def]; simp [show 1 ≤ 2 by omega]
    simp [hgam, show (⟨0, by omega⟩ : Fin 2) = 0 by rfl,
      show (⟨1, by omega⟩ : Fin 2) = 1 by rfl, sub_eq_add_neg]
  have hnot : ¬ HasMaxPauliWeight 0 (1 - numberOpAt (0 : Fin 1)) := by
    intro h0
    have heq := hasMaxPauliWeight_zero_eq_diag h0 0 (fun _ ↦ 1)
    simp [Matrix.sub_apply, numberOpAt_apply] at heq
  refine ⟨hBand, hU, hAF, ?_, ?_,
    hasMaxPauliWeight_unaryQ_of_bound hBand, hasMaxPauliWeight_antiferroQ_of_bound hBand⟩
  · rwa [hU]
  · rwa [hAF]

/-- Erratum witness for `appendix.tex:453-454, 464, 493`:
1. At `n = 3`, 0-based `j = 1, k = 2` (1-based `a_2, a_3`), the off-diagonal Pauli string gives `+i`
   rather than `-i`, so the printed operator compresses to the wrong imaginary sign while
   `antiferroQ` repairs it with alternating `(-1)^j Y_j` (`appendix.tex:453-454`).
2. At `n = 2` with `A = diag(1, 3)`, the printed formula `γ = ∑ (-1)^{j+1} α_j = -2` includes the
   spurious `n`-th term, compressing to `diag(-2, 0) ≠ A`, whereas `antiferroGamma A = 1`
   (`appendix.tex:464`).
3. `antiferroHpen 3 ≠ unaryHpen 3` (`appendix.tex:493` prints `\Hpen_{\mathrm{unary}}`). -/
theorem antiferro_offdiag_sign_and_gamma_erratum :
    (pauliXRange (q := 2) 2 2 * pauliYAt (1 : Fin 2))
      (antiferroCode 3 1) (antiferroCode 3 2) = Complex.I ∧
    (let A_im : TargetOp (Fin 3) :=
      Matrix.of fun a b ↦
        if a = 1 ∧ b = 2 then -Complex.I else if a = 2 ∧ b = 1 then Complex.I else 0
     let Q_print_im : QubitOp 2 :=
       pauliXRange (q := 2) 2 2 * ((1 : ℂ) • pauliYAt (1 : Fin 2))
     A_im.IsHermitian ∧
     (antiferroIsometry 3)ᴴ * Q_print_im * antiferroIsometry 3 ≠ A_im ∧
     (antiferroIsometry 3)ᴴ * antiferroQ A_im * antiferroIsometry 3 = A_im) ∧
    (let A_diag : TargetOp (Fin 2) := Matrix.diagonal ![(1 : ℂ), 3]
     let Q_print_gam : QubitOp 1 := (-2 : ℂ) • 1 + ((2 : ℂ)) • numberOpAt (0 : Fin 1)
     (∑ j : Fin 2, (-1 : ℝ) ^ j.1 * (A_diag j j).re) = (-2 : ℝ) ∧
     antiferroGamma A_diag = 1 ∧
     (antiferroIsometry 2)ᴴ * Q_print_gam * antiferroIsometry 2 =
       Matrix.diagonal ![(-2 : ℂ), 0] ∧
     (antiferroIsometry 2)ᴴ * Q_print_gam * antiferroIsometry 2 ≠ A_diag ∧
     (antiferroIsometry 2)ᴴ * antiferroQ A_diag * antiferroIsometry 2 = A_diag) ∧
    antiferroHpen 3 ≠ unaryHpen 3 := by
  have hc21 : antiferroCode 3 2 1 = 0 := by simp [antiferroCode_apply]
  have hcode_add : antiferroCode 3 1 = antiferroCode 3 2 + Pi.single (1 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp [antiferroCode_apply]
  have hX22 : pauliXRange (q := 2) 2 2 = 1 := by
    simp [pauliXRange_succ, pauliXRange_zero]
  have hmat1 : (pauliXRange (q := 2) 2 2 * pauliYAt (1 : Fin 2))
      (antiferroCode 3 1) (antiferroCode 3 2) = Complex.I := by
    rw [hX22, Matrix.one_mul, pauliYAt_apply]
    simp only [hcode_add, ↓reduceIte, hc21, ZMod.val_zero, pow_zero, mul_one]
  refine ⟨hmat1, ?_, ?_, ?_⟩
  · intro A_im Q_print_im
    have hAherm : A_im.IsHermitian := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [A_im, Matrix.conjTranspose_apply]
    refine ⟨hAherm, ?_, antiferroQ_compress_eq hAherm⟩
    intro hEq
    have h12 := congr_fun₂ hEq 1 2
    rw [antiferroIsometry_def, basisLift_conjTranspose_mul_mul] at h12
    have hq12 : Q_print_im (antiferroCode 3 1) (antiferroCode 3 2) = Complex.I := by
      simp only [Q_print_im, one_smul, hmat1]
    have ha12 : A_im 1 2 = -Complex.I := by simp [A_im]
    rw [hq12, ha12] at h12
    exact absurd (congrArg Complex.im h12) (by norm_num)
  · intro A_diag Q_print_gam
    have hAherm : A_diag.IsHermitian := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [A_diag, Matrix.conjTranspose_apply]
    have hsum : (∑ j : Fin 2, (-1 : ℝ) ^ j.1 * (A_diag j j).re) = (-2 : ℝ) := by
      simp [A_diag, Fin.sum_univ_two]; norm_num
    have hgam : antiferroGamma A_diag = 1 := by
      rw [antiferroGamma_def]; simp [A_diag]
    have hne01 : antiferroCode 2 0 ≠ antiferroCode 2 1 :=
      (antiferroCode_injective 2).ne (by decide)
    have hcomp : (antiferroIsometry 2)ᴴ * Q_print_gam * antiferroIsometry 2 =
        Matrix.diagonal ![(-2 : ℂ), 0] := by
      ext i j
      rw [antiferroIsometry_def, basisLift_conjTranspose_mul_mul]
      fin_cases i <;> fin_cases j <;>
        simp [Q_print_gam, Matrix.add_apply, Matrix.smul_apply, numberOpAt_apply,
          antiferroCode_apply, hne01, hne01.symm]
    refine ⟨hsum, hgam, hcomp, ?_, antiferroQ_compress_eq hAherm⟩
    intro hEq
    have h00 := congr_fun₂ (hcomp.symm.trans hEq) 0 0
    simp [A_diag] at h00
    norm_num at h00
  · intro hEq
    have h00 := congr_fun₂ hEq (codeBits 2 0b00) (codeBits 2 0b00)
    rw [antiferroHpen_def, unaryHpen_def] at h00
    simp only [show 2 ≤ 3 by omega, ↓reduceDIte, Matrix.add_apply, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      pauliZAt_mul_pauliZAt_apply, pauliZAt_apply, codeBits_apply] at h00
    norm_num [Nat.testBit, show (0 : ZMod 2).val = 0 by rfl] at h00

/-- Erratum witness for `appendix.tex:574, 645`: at `m = 3` (`n = 6`), vertices `0` and `5`
have `|0 - 5| = 5 ≠ 1`, yet both circulant operators `circUnaryQ 3` and `circAntiferroQ 3` produce
unit cyclic wrap-around entry `1 ≠ 0` at `(0, 5)`, embedding the full cycle graph `cycleGraph 6`.
-/
theorem circulant_cycle_wrap_edge_erratum :
    Int.natAbs ((0 : ℤ) - 5) = 5 ∧
    ((circUnaryIsometry 3)ᴴ * circUnaryQ 3 * circUnaryIsometry 3) (0 : Fin 6) 5 = 1 ∧
    ((circAntiferroIsometry 3)ᴴ * circAntiferroQ 3 * circAntiferroIsometry 3) (0 : Fin 6) 5 = 1 :=
  by
  have hadj : (SimpleGraph.cycleGraph 6).Adj (0 : Fin 6) 5 := by
    rw [SimpleGraph.cycleGraph_adj']; decide
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [circUnaryQ_compress_eq (by omega), SimpleGraph.adjMatrix_apply]
    simp only [hadj, ↓reduceIte]
  · rw [circAntiferroQ_compress_eq (by omega), SimpleGraph.adjMatrix_apply]
    simp only [hadj, ↓reduceIte]

/-- Erratum witness for `appendix.tex:785`: for `n = 2` (`j = 0, k = 1`), the misprinted imaginary
swap `(1/2)(X₁ X₀ - Y₁ Y₀)` vanishes identically on the one-hot subspace (`Vᴴ H_print V = 0 ≠ A_im`)
and instead creates coherence `|00⟩ ↔ |11⟩` (`1 ≠ 0`) outside the one-hot subspace, whereas the
repaired `(1/2)(X₁ Y₀ - Y₁ X₀)` embeds `A_im` exactly (`Vᴴ H_repair V = A_im`), vanishes between
`|00⟩` and `|11⟩`, and preserves `IsBlockDiag`. -/
theorem oneHot_imaginary_swap_sign_erratum :
    let H_print : QubitOp 2 :=
      ((2 : ℂ)⁻¹) • (pauliXAt (1 : Fin 2) * pauliXAt 0 - pauliYAt (1 : Fin 2) * pauliYAt 0)
    let H_repair : QubitOp 2 :=
      ((2 : ℂ)⁻¹) • (pauliXAt (1 : Fin 2) * pauliYAt 0 - pauliYAt (1 : Fin 2) * pauliXAt 0)
    let A_im : TargetOp (Fin 2) := Matrix.of fun j k ↦
      if j = 0 ∧ k = 1 then Complex.I else if j = 1 ∧ k = 0 then -Complex.I else 0
    let P := oneHotIsometry 2 * (oneHotIsometry 2)ᴴ
    H_print (codeBits 2 0b00) (codeBits 2 0b11) = 1 ∧
    (oneHotIsometry 2)ᴴ * H_print * oneHotIsometry 2 = 0 ∧
    (oneHotIsometry 2)ᴴ * H_print * oneHotIsometry 2 ≠ A_im ∧
    H_repair (codeBits 2 0b00) (codeBits 2 0b11) = 0 ∧
    (oneHotIsometry 2)ᴴ * H_repair * oneHotIsometry 2 = A_im ∧
    IsBlockDiag P H_repair := by
  intro H_print H_repair A_im P
  have hx_mul : ∀ σ τ : QubitBasis 2,
      ((pauliXAt (1 : Fin 2) * pauliXAt (0 : Fin 2) : QubitOp 2) σ τ) =
        if σ = τ + Pi.single 0 1 + Pi.single 1 1 then (1 : ℂ) else 0 := fun σ τ ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (τ + Pi.single 0 1)
      (fun ρ _ hρ ↦ by simp only [pauliXAt_apply, hρ, ↓reduceIte, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [pauliXAt_apply, ↓reduceIte, mul_one]
  have hy_mul : ∀ σ τ : QubitBasis 2,
      ((pauliYAt (1 : Fin 2) * pauliYAt (0 : Fin 2) : QubitOp 2) σ τ) =
        if σ = τ + Pi.single 0 1 + Pi.single 1 1 then
          -( (-1 : ℂ) ^ (τ 1).val * (-1 : ℂ) ^ (τ 0).val )
        else 0 := fun σ τ ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single (τ + Pi.single 0 1)
      (fun ρ _ hρ ↦ by simp only [pauliYAt_apply, hρ, ↓reduceIte, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hbit : ((τ + Pi.single (0 : Fin 2) 1 : QubitBasis 2) 1) = τ 1 := by simp
    simp only [pauliYAt_apply, ↓reduceIte, hbit]
    split_ifs with h
    · rw [show Complex.I * (-1 : ℂ) ^ (τ 1).val * (Complex.I * (-1 : ℂ) ^ (τ 0).val) =
          (Complex.I * Complex.I) * ((-1 : ℂ) ^ (τ 1).val * (-1 : ℂ) ^ (τ 0).val) by ring,
        Complex.I_mul_I, neg_one_mul]
    · simp
  have h0011 : codeBits 2 0b00 =
      codeBits 2 0b11 + Pi.single (0 : Fin 2) 1 + Pi.single (1 : Fin 2) 1 := by
    ext i; fin_cases i <;>
      simp only [codeBits_apply, Pi.add_apply, Pi.single_apply] <;> decide
  have hA_herm : A_im.IsHermitian := by
    ext j k; fin_cases j <;> fin_cases k <;> simp [A_im, Matrix.conjTranspose_apply]
  have hRep_eq : H_repair = oneHotPenFreeH A_im := by
    rw [oneHotPenFreeH_def]
    simp only [Fin.sum_univ_two, Matrix.of_apply, A_im]
    norm_num [H_repair]
  have h01_swap : oneHotCode 2 0 =
      oneHotCode 2 1 + Pi.single (0 : Fin 2) 1 + Pi.single (1 : Fin 2) 1 := by
    ext i; fin_cases i <;>
      simp only [oneHotCode_apply, Pi.add_apply, Pi.single_apply] <;> decide
  have h10_swap : oneHotCode 2 1 =
      oneHotCode 2 0 + Pi.single (0 : Fin 2) 1 + Pi.single (1 : Fin 2) 1 := by
    ext i; fin_cases i <;>
      simp only [oneHotCode_apply, Pi.add_apply, Pi.single_apply] <;> decide
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
    fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hP_comp : (oneHotIsometry 2)ᴴ * H_print * oneHotIsometry 2 = 0 := by
    ext j k
    rw [oneHotIsometry_def, basisLift_conjTranspose_mul_mul]
    dsimp only [H_print]
    rw [Matrix.smul_apply, Matrix.sub_apply, hx_mul, hy_mul, Matrix.zero_apply]
    rcases hfin2 j with rfl | rfl <;> rcases hfin2 k with rfl | rfl
    · split_ifs with h
      · exfalso; have h0 := congrFun h 0; simp [oneHotCode_apply] at h0
      · simp
    · simp only [h01_swap, ↓reduceIte, oneHotCode_apply, show (1 : ZMod 2).val = 1 by rfl]
      norm_num
    · simp only [h10_swap, ↓reduceIte, oneHotCode_apply, show (1 : ZMod 2).val = 1 by rfl]
      norm_num
    · split_ifs with h
      · exfalso; have h0 := congrFun h 0; simp [oneHotCode_apply] at h0
      · simp
  refine ⟨?_, hP_comp, ?_, ?_, ?_, ?_⟩
  · dsimp only [H_print]
    rw [Matrix.smul_apply, Matrix.sub_apply, hx_mul, hy_mul]
    have hb0 : (codeBits 2 0b11 0).val = 1 := by
      simp [codeBits_apply, Nat.testBit, show (1 : ZMod 2).val = 1 by rfl]
    have hb1 : (codeBits 2 0b11 1).val = 1 := by
      simp [codeBits_apply, Nat.testBit, show (1 : ZMod 2).val = 1 by rfl]
    simp only [h0011, ↓reduceIte, hb0, hb1]
    norm_num
  · intro hEq
    have h01 : ((oneHotIsometry 2)ᴴ * H_print * oneHotIsometry 2) 0 1 = A_im 0 1 :=
      congr_fun₂ hEq 0 1
    rw [hP_comp, Matrix.zero_apply] at h01
    simp only [A_im, Matrix.of_apply] at h01
    exact absurd (congrArg Complex.im h01) (by norm_num)
  · dsimp only [H_repair]
    rw [Matrix.smul_apply, Matrix.sub_apply]
    have hxy : ((pauliXAt (1 : Fin 2) * pauliYAt (0 : Fin 2) : QubitOp 2)
        (codeBits 2 0b00) (codeBits 2 0b11)) =
        Complex.I * (-1 : ℂ) ^ (codeBits 2 0b11 0).val := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (codeBits 2 0b11 + Pi.single 0 1)
        (fun ρ _ hρ ↦ by simp only [pauliYAt_apply, hρ, ↓reduceIte, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [pauliYAt_apply, ↓reduceIte, pauliXAt_apply, h0011, one_mul]
    have hyx : ((pauliYAt (1 : Fin 2) * pauliXAt (0 : Fin 2) : QubitOp 2)
        (codeBits 2 0b00) (codeBits 2 0b11)) =
        Complex.I *
          (-1 : ℂ) ^ ((codeBits 2 0b11 + Pi.single (0 : Fin 2) 1 : QubitBasis 2) 1).val := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (codeBits 2 0b11 + Pi.single 0 1)
        (fun ρ _ hρ ↦ by simp only [pauliXAt_apply, hρ, ↓reduceIte, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [pauliXAt_apply, ↓reduceIte, pauliYAt_apply, h0011, mul_one]
    have hb0 : (codeBits 2 0b11 0).val = 1 := by
      simp [codeBits_apply, Nat.testBit, show (1 : ZMod 2).val = 1 by rfl]
    have hb1 : ((codeBits 2 0b11 + Pi.single (0 : Fin 2) 1 : QubitBasis 2) 1).val = 1 := by
      simp [codeBits_apply, Nat.testBit, show (1 : ZMod 2).val = 1 by rfl]
    rw [hxy, hyx, hb0, hb1, sub_self, smul_zero]
  · rw [hRep_eq]; exact oneHotPenFreeH_compress_eq hA_herm
  · rw [hRep_eq]; exact isBlockDiag_oneHotPenFreeH A_im

/-- Erratum witness for `appendix.tex:1193-1194`:
1. `appendix.tex:1193` misprints `H_{v_1}` for the right endpoint `H_{v_N} = \hat{n}_{N-1}`: at
   `N = 3`, `numberOpAt 1 = unaryVertexOracle 3 2` embeds `markedProj 2` (NOT `markedProj 0`),
   and `unaryVertexOracle 3 2 ≠ unaryVertexOracle 3 0`.
2. `appendix.tex:1194` refers to the "(N-1)-th and N-th bits" for an interior vertex `v_j`, whereas
   `unaryVertexOracle 4 1` (interior `v_2`) acts on bits `0` and `1` (1-based `1` and `2`, not
   nonexistent bits `3` and `4`), matching the formula `(I - \hat{n}_j) \otimes \hat{n}_{j-1}`. -/
theorem spatialSearch_endpoint_typo_erratum :
    unaryVertexOracle 3 2 = numberOpAt (1 : Fin 2) ∧
    IsEmbeddingWith 2 0 0 (numberOpAt (1 : Fin 2)) (markedProj (2 : Fin 3)) (unaryIsometry 3) 1 ∧
    unaryVertexOracle 3 2 ≠ unaryVertexOracle 3 0 ∧
    unaryVertexOracle 4 1 = (1 - numberOpAt (1 : Fin 3)) * numberOpAt 0 ∧
    (unaryCode 4 1 0 = 1 ∧ unaryCode 4 1 1 = 0) := by
  have h32 : unaryVertexOracle 3 2 = numberOpAt (1 : Fin 2) := by
    rw [unaryVertexOracle_def]
    simp
  have h30 : unaryVertexOracle 3 0 = 1 - numberOpAt (0 : Fin 2) := by
    rw [unaryVertexOracle_def]
    simp
  have h41 : unaryVertexOracle 4 1 = (1 - numberOpAt (1 : Fin 3)) * numberOpAt 0 := by
    rw [unaryVertexOracle_def]
    simp
  refine ⟨h32, h32 ▸ unaryVertexOracle_isEmbeddingWith 3 2, ?_, h41, ?_, ?_⟩
  · intro hEq
    have h00 := congr_fun₂ (h32.symm.trans (hEq.trans h30)) (0 : QubitBasis 2) (0 : QubitBasis 2)
    simp [numberOpAt_apply] at h00
  · simp [unaryCode_apply]
  · simp [unaryCode_apply]

/-- Erratum witness for `appendix.tex:732, 739`: the printed penalty `oneHotHpenSumZ n`
compresses to `(n - 2) • 1` on the one-hot subspace, shifting the embedded matrix at `n = 3` by
`g • 1 ≠ 0` (`((oneHotIsometry 3)ᴴ * H_print * oneHotIsometry 3) 0 0 ≠ A 0 0` for any `g ≠ 0`),
and has the one-hot codewords as an interior eigenspace (`-3 < -1 < 1 < 3`), whereas
`oneHotHpenGround 3` vanishes on the one-hot subspace with ground gap `1` and yields `A`. -/
theorem oneHot_sumZ_shift_erratum {g : ℝ} (hg : g ≠ 0) (A : TargetOp (Fin 3))
    (hA : A.IsHermitian) :
    let H_print : QubitOp 3 := (g : ℂ) • oneHotHpenSumZ 3 + oneHotQ A
    (oneHotIsometry 3)ᴴ * H_print * oneHotIsometry 3 = A + (g : ℂ) • 1 ∧
    ((oneHotIsometry 3)ᴴ * H_print * oneHotIsometry 3) 0 0 ≠ A 0 0 ∧
    (oneHotHpenSumZ 3 (codeBits 3 0b111) (codeBits 3 0b111) = (-3 : ℂ) ∧
     oneHotHpenSumZ 3 (codeBits 3 0b011) (codeBits 3 0b011) = (-1 : ℂ) ∧
     oneHotHpenSumZ 3 (oneHotCode 3 0) (oneHotCode 3 0) = (1 : ℂ) ∧
     oneHotHpenSumZ 3 (codeBits 3 0b000) (codeBits 3 0b000) = (3 : ℂ)) ∧
    ((oneHotIsometry 3)ᴴ * oneHotHpenGround 3 * oneHotIsometry 3 = 0 ∧
     (oneHotIsometry 3)ᴴ * ((g : ℂ) • oneHotHpenGround 3 + oneHotQ A) * oneHotIsometry 3 =
       A) := by
  intro H_print
  have hS : (oneHotIsometry 3)ᴴ * oneHotHpenSumZ 3 * oneHotIsometry 3 = (1 : ℂ) • 1 := by
    simpa [show ((3 : ℝ) - 2 : ℝ) = 1 by norm_num] using oneHotHpenSumZ_compress_eq 3
  have hcomp : (oneHotIsometry 3)ᴴ * H_print * oneHotIsometry 3 = A + (g : ℂ) • 1 := by
    calc (oneHotIsometry 3)ᴴ * ((g : ℂ) • oneHotHpenSumZ 3 + oneHotQ A) * oneHotIsometry 3
        = (g : ℂ) • ((oneHotIsometry 3)ᴴ * oneHotHpenSumZ 3 * oneHotIsometry 3) +
            (oneHotIsometry 3)ᴴ * oneHotQ A * oneHotIsometry 3 := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = (g : ℂ) • ((1 : ℂ) • (1 : TargetOp (Fin 3))) + A := by
          rw [hS, oneHotQ_compress_eq hA]
      _ = A + (g : ℂ) • 1 := by rw [one_smul, add_comm]
  have hne : ((oneHotIsometry 3)ᴴ * H_print * oneHotIsometry 3) 0 0 ≠ A 0 0 := by
    rw [hcomp]
    intro heq
    have hg0 : (g : ℂ) = 0 := by simpa using heq
    exact hg (Complex.ofReal_eq_zero.mp hg0)
  have hspec := oneHot_three_spectrum
  have hoh0 : oneHotCode 3 0 = codeBits 3 0b001 := by
    ext i; fin_cases i <;> simp [oneHotCode_apply, codeBits_apply, Nat.testBit]
  have hgnd : (oneHotIsometry 3)ᴴ * ((g : ℂ) • oneHotHpenGround 3 + oneHotQ A) *
      oneHotIsometry 3 = A := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      oneHotHpenGround_compress_eq 3, smul_zero, zero_add, oneHotQ_compress_eq hA]
  refine ⟨hcomp, hne, ⟨hspec.1, hspec.2.1 _ (by simp), ?_, hspec.2.2.2.1⟩,
    ⟨oneHotHpenGround_compress_eq 3, hgnd⟩⟩
  rw [hoh0]
  exact hspec.2.2.1 _ (by simp)

end

end Papers.arxiv_2401_08550
