module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haibo Li, "Characterizing GSVD by singular
   value expansion of linear operators and its computation", arXiv:2404.00655 (v1),
   https://arxiv.org/abs/2404.00655. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00655.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.KanielPaigeSaad

import Papers.arxiv_2404_00655.GolubKahanTermination
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Kaniel–Paige–Saad Ritz-Value Convergence for Generalized Golub–Kahan GSVD

This module formalizes Section 5.2 (`\label{thm:conv}`, Eqs. (5.10)–(5.11)) of
`arXiv:2404.00655v1` under standard Lean axioms, reducing coordinate `gGKB` on $(A, M, b)$
with $M = A^\top A + L^\top L$ to symmetric Lanczos on $C^\top C = \mathrm{diag}(c_j^2)$ via
the range-projected basis $\bar{X}_1$ and applying
`Matrix.IsHermitian.sub_eigenvalues₀_lanczosT_le_chebyshev` and
`Matrix.IsHermitian.sub_eigenvalues₀_lanczosT_le_chebyshev_linear`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2404.00655v1`),
Section 5.2, Theorem 5.4 (`\label{thm:conv}`).

Note: `ggkbGSVD_ritz_convergence` uses the Chebyshev degree $j = k - i$ (`Polynomial.Chebyshev.T`)
and establishes both the sharp squared bound and the displayed linear bound of Eq. (5.10) under
the spectral separation and non-orthogonality hypotheses.
-/

public section

namespace Papers.arxiv_2404_00655

open Polynomial
open scoped Matrix

private lemma ggkbAlpha_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) : 0 ≤ ggkbAlpha A M 1 b i := by
  cases i <;> [rw [ggkbAlpha_zero]; rw [ggkbAlpha_succ]] <;> exact mNorm_nonneg _ _

private lemma ggkbBeta_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : ℕ) : 0 ≤ ggkbBeta A M 1 b i := by
  cases i <;> [rw [ggkbBeta_zero]; rw [ggkbBeta_succ]] <;> exact mNorm_nonneg _ _

private lemma ggkbBidiag_apply_ne {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (i : Fin (k + 1)) (j : Fin k)
    (h1 : i.1 ≠ j.1) (h2 : i.1 ≠ j.1 + 1) : ggkbBidiag A M 1 b k i j = 0 := by
  rw [ggkbBidiag_def, Matrix.lsqrBidiagMatrix_def, Matrix.of_apply]
  split_ifs; exacts [Matrix.lowerBidiag_apply_ne _ _ ⟨h1, h2⟩, absurd (by omega) h2, rfl]

private lemma ggkbBidiag_apply_succ {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ) (j : Fin k) :
    ggkbBidiag A M 1 b k j.succ j = ggkbBeta A M 1 b (j.1 + 1) := by
  rw [ggkbBidiag_def, Matrix.lsqrBidiagMatrix_def, Matrix.of_apply]
  split_ifs with hr hlast
  · exact Matrix.lowerBidiag_apply_of_eq_add_one _ _ rfl
  · exact congrArg (ggkbBeta A M 1 b) hlast.symm
  · exfalso; simp only [Fin.val_succ] at hr; omega

private lemma gram_stack_posSemidef_proj {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin p) (Fin n) ℝ) :
    (Aᵀ * A + Lᵀ * L).PosSemidef ∧
      (Aᵀ * A + Lᵀ * L) * (Aᵀ * A + Lᵀ * L).pinv * Aᵀ = Aᵀ := by
  have hAtA : (Aᵀ * A).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A
  have hLtL : (Lᵀ * L).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self L
  refine ⟨hAtA.add hLtL, ?_⟩
  let M := Aᵀ * A + Lᵀ * L; let P := (1 : Matrix (Fin n) (Fin n) ℝ) - M * M.pinv
  have hMP_symm : (M * M.pinv)ᵀ = M * M.pinv := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_mul_pinv M).eq
  have hP_symm : Pᵀ = P := by simp [P, Matrix.transpose_sub, Matrix.transpose_one, hMP_symm]
  have hsum0 : (A * P)ᵀ * (A * P) + (L * P)ᵀ * (L * P) = 0 := by
    calc (A * P)ᵀ * (A * P) + (L * P)ᵀ * (L * P) = Pᵀ * M * P := by
          simp only [M, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
      _ = (M - M * M.pinv * M) * P := by rw [hP_symm]; simp [P, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.mul_pinv_mul_self, sub_self, Matrix.zero_mul]
  have hAP0 : A * P = 0 := by
    ext i j; have hdiag := congrFun (congrFun hsum0 j) j
    change (∑ k : Fin m, (A * P) k j * (A * P) k j) +
      (∑ k : Fin p, (L * P) k j * (L * P) k j) = 0 at hdiag
    have h1 : 0 ≤ ∑ k : Fin m, (A * P) k j * (A * P) k j :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    have h2 : 0 ≤ ∑ k : Fin p, (L * P) k j * (L * P) k j :=
      Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun k _ ↦ mul_self_nonneg ((A * P) k j)).mp (by linarith) i (Finset.mem_univ i))
  have ht := congrArg Matrix.transpose (show A * (M * M.pinv) = A by
    simpa [P, Matrix.mul_sub, Matrix.mul_one] using congrArg (A - ·) hAP0)
  simpa [Matrix.transpose_mul, hMP_symm, Matrix.mul_assoc] using ht

private lemma orth_conj_gram {m k r : ℕ} {P : Matrix (Fin m) (Fin k) ℝ}
    (hP : Pᵀ * P = 1) (B : Matrix (Fin k) (Fin r) ℝ) : (P * B)ᵀ * (P * B) = Bᵀ * B := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ P B, hP, Matrix.one_mul]

private lemma eigenvalues₀_of_orth_conj_diagonal {k : ℕ} {T Q : Matrix (Fin k) (Fin k) ℝ}
    (hT : T.IsHermitian) (hQ : Qᵀ * Q = 1) {d : Fin k → ℝ} (hd : Antitone d)
    (hT_eq : T = Q * Matrix.diagonal d * Qᵀ) (j : Fin k) :
    hT.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j) = d j := by
  have hT_cp : T.charpoly = (Matrix.diagonal d).charpoly := by
    rw [hT_eq, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hQ, Matrix.mul_one]
  have hroots : T.charpoly.roots = ↑(List.ofFn d) := by
    rw [hT_cp, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero _)]
    simp_rw [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    have hfin : (Finset.univ : Finset (Fin k)).val = ↑(List.finRange k) := rfl
    rw [hfin, Multiset.map_coe]
    exact congrArg (↑· : List ℝ → Multiset ℝ) (List.ext_getElem (by simp) fun i _ _ ↦ by simp)
  have hsort : (T.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn d := by
    rw [hroots]; simp only [RCLike.re_to_real, Multiset.map_id', Multiset.coe_sort]
    exact List.mergeSort_eq_self (· ≥ ·)
      (List.sortedGE_iff_pairwise.mp (List.sortedGE_ofFn_iff.mpr hd))
  have heq := hT.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort
  simpa [List.getElem?_ofFn, j.2] using congrArg (fun l : List ℝ ↦ l[j.1]?) heq

private lemma proj_X₁_props {m n p : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M = Aᵀ * A + Lᵀ * L)
    (D : PaperGSVD A L) :
    let Xbar₁ := rangeProj M * D.X.submatrix id (Fin.castLE D.le_n)
    Xbar₁ᵀ * M * Xbar₁ = 1 ∧ M.pinv = Xbar₁ * Xbar₁ᵀ ∧
      A * Xbar₁ = D.P_A * sigmaA m D.rank D.q₁ D.q₂ D.cMid ∧
      (A * Xbar₁)ᵀ * (A * Xbar₁) =
        Matrix.diagonal (fun j : Fin D.rank ↦ gsvdCos D.rank D.q₁ D.q₂ D.cMid j ^ 2) := by
  let X₁ : Matrix (Fin n) (Fin D.rank) ℝ := D.X.submatrix id (Fin.castLE D.le_n)
  let Xbar₁ : Matrix (Fin n) (Fin D.rank) ℝ := rangeProj M * X₁
  obtain ⟨hM_psd, hMMAt⟩ := gram_stack_posSemidef_proj A L
  have hMMLt := (gram_stack_posSemidef_proj L A).2; rw [add_comm] at hMMLt
  rw [← hM] at hM_psd hMMAt hMMLt
  have hMs : Mᵀ = M := hM_psd.isHermitian.isSymm.eq
  have hMP_symm : (M * M.pinv)ᵀ = M * M.pinv := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_mul_pinv M).eq
  have hMp_symm : M.pinvᵀ = M.pinv := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.pinv_conjTranspose M).symm.trans (congrArg Matrix.pinv hMs)
  have hMpM : M.pinv * M = M * M.pinv := by
    have hH : (M.pinv * M)ᵀ = M.pinv * M := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_pinv_mul M).eq
    rw [← hH, Matrix.transpose_mul, hMs, hMp_symm]
  have hAMp : A * (M * M.pinv) = A := by
    have ht := congrArg Matrix.transpose hMMAt
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, hMP_symm] at ht
  have hLMp : L * (M * M.pinv) = L := by
    have ht := congrArg Matrix.transpose hMMLt
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, hMP_symm] at ht
  have hX_det : IsUnit D.X.det := (Matrix.isUnit_iff_isUnit_det D.X).mp D.X_isUnit
  have hADX : A * D.X = D.P_A * factorCA D.le_n D.q₁ D.q₂ D.cMid := by
    conv_lhs => arg 1; rw [D.A_eq]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hX_det, Matrix.mul_one]
  have hLDX : L * D.X = D.P_L * factorSL D.le_n D.q₁ D.q₂ D.sMid := by
    conv_lhs => arg 1; rw [D.L_eq]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hX_det, Matrix.mul_one]
  have hAX₁ : A * X₁ = D.P_A * sigmaA m D.rank D.q₁ D.q₂ D.cMid := by
    ext i j; have h := congrFun (congrFun hADX i) (Fin.castLE D.le_n j)
    have hj_eq : (Fin.castLE D.le_n j).1 = j.1 := rfl
    have hj : j.1 < D.q₁ + D.q₂ + D.q₃ := by rw [← PaperGSVD.rank_def]; exact j.2
    simp only [Matrix.mul_apply, factorCA_apply, sigmaA_apply, X₁, Matrix.submatrix_apply,
      id_eq, hj_eq] at h ⊢
    simp only [hj, ↓reduceDIte] at h
    exact h
  have hLX₁ : L * X₁ = D.P_L * sigmaL p D.rank D.q₁ D.q₂ D.sMid := by
    ext i j; have h := congrFun (congrFun hLDX i) (Fin.castLE D.le_n j)
    have hj_eq : (Fin.castLE D.le_n j).1 = j.1 := rfl
    have hj : j.1 < D.q₁ + D.q₂ + D.q₃ := by rw [← PaperGSVD.rank_def]; exact j.2
    simp only [Matrix.mul_apply, factorSL_apply, sigmaL_apply, X₁, Matrix.submatrix_apply,
      id_eq, hj_eq] at h ⊢
    simp only [PaperGSVD.rank_def, hj, ↓reduceDIte] at h ⊢
    exact h
  have hAXbar : A * Xbar₁ = D.P_A * sigmaA m D.rank D.q₁ D.q₂ D.cMid := by
    rw [show A * Xbar₁ = (A * (M * M.pinv)) * X₁ by simp [Xbar₁, rangeProj_def, Matrix.mul_assoc],
      hAMp, hAX₁]
  have hLXbar : L * Xbar₁ = D.P_L * sigmaL p D.rank D.q₁ D.q₂ D.sMid := by
    rw [show L * Xbar₁ = (L * (M * M.pinv)) * X₁ by simp [Xbar₁, rangeProj_def, Matrix.mul_assoc],
      hLMp, hLX₁]
  have hPA : D.P_Aᵀ * D.P_A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp D.P_A_mem_orth
  have hPL : D.P_Lᵀ * D.P_L = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp D.P_L_mem_orth
  have hAtA_bar : (A * Xbar₁)ᵀ * (A * Xbar₁) =
      (sigmaA m D.rank D.q₁ D.q₂ D.cMid)ᵀ * sigmaA m D.rank D.q₁ D.q₂ D.cMid := by
    rw [hAXbar]; exact orth_conj_gram hPA _
  have hLtL_bar : (L * Xbar₁)ᵀ * (L * Xbar₁) =
      (sigmaL p D.rank D.q₁ D.q₂ D.sMid)ᵀ * sigmaL p D.rank D.q₁ D.q₂ D.sMid := by
    rw [hLXbar]; exact orth_conj_gram hPL _
  have hXbar_orth : Xbar₁ᵀ * M * Xbar₁ = 1 := by
    calc Xbar₁ᵀ * M * Xbar₁ = (A * Xbar₁)ᵀ * (A * Xbar₁) + (L * Xbar₁)ᵀ * (L * Xbar₁) := by
          simp only [hM, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by
          rw [hAtA_bar, hLtL_bar]
          exact Matrix.gsvdSigmaB_transpose_mul_self_add_sigmaC D.le_m
            (by have := D.rank_def; have := D.le_p; omega) (fun i ↦ (D.mid_spec i).2.2.2.2)
  have hdiag_cos : (A * Xbar₁)ᵀ * (A * Xbar₁) =
      Matrix.diagonal (fun j : Fin D.rank ↦ gsvdCos D.rank D.q₁ D.q₂ D.cMid j ^ 2) := by
    rw [hAtA_bar, sigmaA_def, Matrix.gsvdSigmaB_transpose_mul_self D.le_m D.cMid]
    ext a b; by_cases hab : a = b
    · subst hab; simp only [Matrix.diagonal_apply_eq, gsvdCos_def]; split_ifs <;> simp [sq]
    · simp [Matrix.diagonal_apply_ne _ hab]
  have hMpinv_eq : M.pinv = Xbar₁ * Xbar₁ᵀ := by
    let P_r : Matrix (Fin n) (Fin D.rank) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let I_r : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.diagonal fun j : Fin n ↦ if j.1 < D.rank then (1 : ℝ) else 0
    let W := Xbar₁ * Xbar₁ᵀ
    have hX₁_eq : X₁ = D.X * P_r := by
      ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE D.le_n j)
        (fun s _ hs ↦ by simp [P_r, show s.1 ≠ j.1 from fun h ↦ hs (Fin.ext h)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hv : (Fin.castLE D.le_n j).1 = j.1 := rfl; simp [X₁, P_r, hv]; rfl
    have hPr_mul : P_r * P_rᵀ = I_r := by
      ext a b; by_cases ha : a.1 < D.rank
      · rw [Matrix.mul_apply, Finset.sum_eq_single ⟨a.1, ha⟩
          (fun s _ hs ↦ by simp [P_r, show a.1 ≠ s.1 from fun h ↦ hs (Fin.ext h.symm)])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        by_cases hab : a = b
        · subst hab; simp [P_r, I_r, ha]
        · simp [P_r, I_r, hab, Fin.val_ne_of_ne (Ne.symm hab)]
      · have hno : ∀ s : Fin D.rank, a.1 ≠ s.1 := fun s ↦ by omega
        have hif : (if a = b then (if a.1 < D.rank then (1 : ℝ) else 0) else 0) = 0 := by simp [ha]
        simp [Matrix.mul_apply, P_r, I_r, hno, Matrix.diagonal_apply, hif]
    have hIr_Pr : I_r * P_r = P_r := by
      ext a b; by_cases hab : a.1 = b.1
      · simp [I_r, P_r, hab]
      · simp [I_r, P_r, hab]
    have hDXMDX : D.Xᵀ * M * D.X = I_r := by
      calc D.Xᵀ * M * D.X = (A * D.X)ᵀ * (A * D.X) + (L * D.X)ᵀ * (L * D.X) := by
            simp only [hM, Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (factorCA (m := m) D.le_n D.q₁ D.q₂ D.cMid)ᵀ *
              factorCA (m := m) D.le_n D.q₁ D.q₂ D.cMid +
            (factorSL (p := p) D.le_n D.q₁ D.q₂ D.sMid)ᵀ *
              factorSL (p := p) D.le_n D.q₁ D.q₂ D.sMid := by
            rw [hADX, hLDX, orth_conj_gram hPA, orth_conj_gram hPL]
        _ = I_r := by
            have hgram := Matrix.gsvdSigmaB_transpose_mul_self_add_sigmaC (m := m) (p := p)
              (k := D.q₁ + D.q₂ + D.q₃) D.le_m (by have := D.le_p; omega)
              (fun i ↦ (D.mid_spec i).2.2.2.2)
            ext a b; by_cases ha : a.1 < D.rank <;> by_cases hb : b.1 < D.rank
            · have ha' : a.1 < D.q₁ + D.q₂ + D.q₃ := by rw [← PaperGSVD.rank_def]; exact ha
              have hb' : b.1 < D.q₁ + D.q₂ + D.q₃ := by rw [← PaperGSVD.rank_def]; exact hb
              have hg := congrFun (congrFun hgram ⟨a.1, ha'⟩) ⟨b.1, hb'⟩
              simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
                Matrix.one_apply, Fin.ext_iff] at hg ⊢
              simp only [factorCA_apply, factorSL_apply, sigmaA_def, sigmaL_def, ha', hb',
                ↓reduceDIte]
              simpa [I_r, Matrix.diagonal_apply, ha, Fin.ext_iff] using hg
            all_goals
              have hrank_eq := D.rank_def
              simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
                factorCA_apply, factorSL_apply, I_r, Matrix.diagonal_apply]
              split_ifs <;> first | (simp; done) | omega
    have hDX_M_Xbar : D.Xᵀ * M * Xbar₁ = P_r := by
      have hMMp : M * (M * M.pinv) = M := by
        rw [← hMpM, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
      calc D.Xᵀ * M * Xbar₁ = D.Xᵀ * (M * (M * M.pinv)) * X₁ := by
            simp [Xbar₁, rangeProj_def, Matrix.mul_assoc]
        _ = (D.Xᵀ * M * D.X) * P_r := by rw [hMMp, hX₁_eq]; simp [Matrix.mul_assoc]
        _ = P_r := by rw [hDXMDX, hIr_Pr]
    have hMWM_conj : D.Xᵀ * (M * W * M) * D.X = D.Xᵀ * M * D.X := by
      have hXbar_M_DX : Xbar₁ᵀ * M * D.X = P_rᵀ := by
        simpa [Matrix.transpose_mul, hMs, Matrix.mul_assoc] using
          congrArg Matrix.transpose hDX_M_Xbar
      calc D.Xᵀ * (M * W * M) * D.X = (D.Xᵀ * M * Xbar₁) * (Xbar₁ᵀ * M * D.X) := by
            simp only [W, Matrix.mul_assoc]
        _ = P_r * P_rᵀ := by rw [hDX_M_Xbar, hXbar_M_DX]
        _ = D.Xᵀ * M * D.X := by rw [hPr_mul, hDXMDX]
    have hMWM : M * W * M = M := by
      have hcancel : ∀ Z : Matrix (Fin n) (Fin n) ℝ,
          (D.X⁻¹)ᵀ * (D.Xᵀ * Z * D.X) * D.X⁻¹ = Z := fun Z ↦ by
        have hXL : (D.X⁻¹)ᵀ * D.Xᵀ = 1 := by
          rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hX_det, Matrix.transpose_one]
        calc (D.X⁻¹)ᵀ * (D.Xᵀ * Z * D.X) * D.X⁻¹
            = ((D.X⁻¹)ᵀ * D.Xᵀ) * Z * (D.X * D.X⁻¹) := by simp only [Matrix.mul_assoc]
          _ = Z := by rw [hXL, Matrix.one_mul, Matrix.mul_nonsing_inv _ hX_det, Matrix.mul_one]
      have h1 := congrArg (fun Z ↦ (D.X⁻¹)ᵀ * Z * D.X⁻¹) hMWM_conj
      rw [hcancel (M * W * M), hcancel M] at h1; exact h1
    have hP_W : M * M.pinv * W = W := by
      simp [W, Xbar₁, rangeProj_def, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
    have hWM_eq : W * M = M * M.pinv := by
      have h1 := congrArg (M.pinv * ·) hMWM
      simp only [Matrix.mul_assoc] at h1
      rw [← Matrix.mul_assoc M.pinv M, hMpM, ← Matrix.mul_assoc (M * M.pinv) W M, hP_W] at h1
      exact h1
    have hMW_eq : M * W = M * M.pinv := by
      have ht := congrArg Matrix.transpose hWM_eq
      rwa [Matrix.transpose_mul, hMs, show Wᵀ = W by simp [W, Matrix.transpose_mul], hMP_symm] at ht
    calc M.pinv = M.pinv * (M * M.pinv) := by rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
      _ = (M.pinv * M) * W := by rw [← hMW_eq, Matrix.mul_assoc]
      _ = W := by rw [hMpM, hP_W]
  exact ⟨hXbar_orth, hMpinv_eq, hAXbar, hdiag_cos⟩

private lemma ggkb_coord_equiv_of_pinv {m n r : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (Xbar₁ : Matrix (Fin n) (Fin r) ℝ) (b : Fin m → ℝ)
    (hX_orth : Xbar₁ᵀ * M * Xbar₁ = 1) (hM_pinv : M.pinv = Xbar₁ * Xbar₁ᵀ) (k : ℕ) :
    let C := A * Xbar₁
    (∀ t : ℕ, ggkbBeta A M 1 b t = ggkbBeta C 1 1 b t ∧
      ggkbU A M 1 b t = ggkbU C 1 1 b t ∧
      ggkbAlpha A M 1 b t = ggkbAlpha C 1 1 b t ∧
      ggkbV A M 1 b t = Xbar₁ *ᵥ ggkbV C 1 1 b t) ∧
    ggkbBidiag A M 1 b k = ggkbBidiag C 1 1 b k := by
  intro C
  have hmNorm_eq : ∀ w : Fin r → ℝ, mNorm M (Xbar₁ *ᵥ w) = mNorm 1 w := fun w ↦ by
    have hinner : mInner M (Xbar₁ *ᵥ w) (Xbar₁ *ᵥ w) = mInner 1 w w := by
      rw [mInner_def, mInner_def]
      calc (Xbar₁ *ᵥ w) ⬝ᵥ (M *ᵥ (Xbar₁ *ᵥ w)) = (M *ᵥ (Xbar₁ *ᵥ w)) ⬝ᵥ (Xbar₁ *ᵥ w) :=
            dotProduct_comm _ _
        _ = w ⬝ᵥ (Xbar₁ᵀ *ᵥ (M *ᵥ (Xbar₁ *ᵥ w))) :=
            (Matrix.dotProduct_transpose_mulVec Xbar₁ w _).symm
        _ = w ⬝ᵥ (1 *ᵥ w) := by simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hX_orth]
    rw [mNorm_def, mNorm_def, hinner]
  have hstep_rec : ∀ t : ℕ, ggkbBeta A M 1 b t = ggkbBeta C 1 1 b t ∧
      ggkbU A M 1 b t = ggkbU C 1 1 b t ∧ ggkbAlpha A M 1 b t = ggkbAlpha C 1 1 b t ∧
      ggkbV A M 1 b t = Xbar₁ *ᵥ ggkbV C 1 1 b t := by
    intro t; induction t with
    | zero =>
      have hs : M.pinv *ᵥ (Aᵀ *ᵥ ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ ggkbU A M 1 b 0)) =
          Xbar₁ *ᵥ (Cᵀ *ᵥ ggkbU C 1 1 b 0) := by
        rw [hM_pinv, show ggkbU A M 1 b 0 = ggkbU C 1 1 b 0 from rfl, Matrix.one_mulVec,
          ← Matrix.mulVec_mulVec _ Xbar₁ Xbar₁ᵀ, Matrix.mulVec_mulVec _ Xbar₁ᵀ Aᵀ,
          ← Matrix.transpose_mul]
      have hα : ggkbAlpha A M 1 b 0 = ggkbAlpha C 1 1 b 0 := by
        rw [ggkbAlpha_zero, ggkbAlpha_zero, hs, Matrix.pinv_one, Matrix.one_mulVec,
          Matrix.one_mulVec]; exact hmNorm_eq _
      have hv : ggkbV A M 1 b 0 = Xbar₁ *ᵥ ggkbV C 1 1 b 0 := by
        rw [ggkbV_zero, ggkbV_zero]; dsimp only
        rw [hs, Matrix.pinv_one, Matrix.one_mulVec, Matrix.one_mulVec, hmNorm_eq]; split_ifs
        exacts [(Matrix.mulVec_zero _).symm, (Matrix.mulVec_smul _ _ _).symm]
      exact ⟨rfl, rfl, hα, hv⟩
    | succ t ih =>
      obtain ⟨_, hu, hα, hv⟩ := ih
      have hq : A *ᵥ ggkbV A M 1 b t - ggkbAlpha A M 1 b t • ggkbU A M 1 b t =
          C *ᵥ ggkbV C 1 1 b t - ggkbAlpha C 1 1 b t • ggkbU C 1 1 b t := by
        rw [hv, hu, hα, Matrix.mulVec_mulVec]
      have hβ1 : ggkbBeta A M 1 b (t + 1) = ggkbBeta C 1 1 b (t + 1) := by
        rw [ggkbBeta_succ, ggkbBeta_succ, hq]
      have hu1 : ggkbU A M 1 b (t + 1) = ggkbU C 1 1 b (t + 1) := by
        rw [ggkbU_succ, ggkbU_succ]; dsimp only; rw [hq, hβ1]
      have hs1 : M.pinv *ᵥ (Aᵀ *ᵥ ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ ggkbU A M 1 b (t + 1))) -
            ggkbBeta A M 1 b (t + 1) • ggkbV A M 1 b t =
          Xbar₁ *ᵥ (Cᵀ *ᵥ ggkbU C 1 1 b (t + 1) - ggkbBeta C 1 1 b (t + 1) • ggkbV C 1 1 b t) := by
        rw [hM_pinv, hu1, hβ1, hv, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
          ← Matrix.mulVec_mulVec _ Xbar₁ Xbar₁ᵀ, Matrix.mulVec_mulVec _ Xbar₁ᵀ Aᵀ,
          ← Matrix.transpose_mul]
      have hα1 : ggkbAlpha A M 1 b (t + 1) = ggkbAlpha C 1 1 b (t + 1) := by
        rw [ggkbAlpha_succ, ggkbAlpha_succ, hs1, Matrix.pinv_one, Matrix.one_mulVec,
          Matrix.one_mulVec]; exact hmNorm_eq _
      have hv1 : ggkbV A M 1 b (t + 1) = Xbar₁ *ᵥ ggkbV C 1 1 b (t + 1) := by
        rw [ggkbV_succ, ggkbV_succ]; dsimp only
        rw [hs1, hα1, Matrix.pinv_one, Matrix.one_mulVec, Matrix.one_mulVec]; split_ifs
        exacts [(Matrix.mulVec_zero _).symm, (Matrix.mulVec_smul _ _ _).symm]
      exact ⟨hβ1, hu1, hα1, hv1⟩
  refine ⟨hstep_rec, ?_⟩
  simp only [ggkbBidiag_def, (hstep_rec _).1, (hstep_rec _).2.2.1]

private lemma ggkb_eq_lanczosT {m r : ℕ} (C : Matrix (Fin m) (Fin r) ℝ) (b : Fin m → ℝ)
    (k : ℕ) (hk_pos : 0 < k)
    (hk_nb : ∀ j < k, ggkbAlpha C 1 1 b j ≠ 0 ∧ ggkbBeta C 1 1 b j ≠ 0) :
    let H := Cᵀ * C
    let v₀ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (Cᵀ *ᵥ b)
    (∀ j < k, Matrix.lanczosVec H v₀ j = WithLp.toLp 2 (ggkbV C 1 1 b j)) ∧
    (∀ j, j + 1 < k → Matrix.lanczosSubdiag H v₀ j =
      ggkbAlpha C 1 1 b (j + 1) * ggkbBeta C 1 1 b (j + 1)) ∧
    (∀ j < k, Matrix.lanczosDiag H v₀ j =
      ggkbAlpha C 1 1 b j ^ 2 + ggkbBeta C 1 1 b (j + 1) ^ 2) ∧
    Module.finrank ℝ (Module.End.krylovSubspace H.toEuclideanLin v₀ k) = k ∧
    Matrix.lanczosT H v₀ k = (ggkbBidiag C 1 1 b k)ᵀ * ggkbBidiag C 1 1 b k := by
  intro H v₀
  have hI_psd : (1 : Matrix (Fin r) (Fin r) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hI_pd : (1 : Matrix (Fin m) (Fin m) ℝ).PosDef := Matrix.PosDef.one
  have hH : H.IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self C).isHermitian
  obtain ⟨hb0, hstep⟩ := ggkb_step_relations hI_psd hI_pd b (A := C)
  have hstep' : ∀ i : ℕ, C *ᵥ ggkbV C 1 1 b i =
        ggkbAlpha C 1 1 b i • ggkbU C 1 1 b i +
          ggkbBeta C 1 1 b (i + 1) • ggkbU C 1 1 b (i + 1) ∧
      Cᵀ *ᵥ ggkbU C 1 1 b i =
        (if i = 0 then 0 else ggkbBeta C 1 1 b i • ggkbV C 1 1 b (i - 1)) +
          ggkbAlpha C 1 1 b i • ggkbV C 1 1 b i := fun i ↦ by
    have hs := hstep i; rwa [Matrix.pinv_one, Matrix.one_mulVec, Matrix.one_mulVec] at hs
  obtain ⟨hV_orth, hU_orth, _, _⟩ := ggkb_orthonormal_and_krylov hI_psd hI_pd b hk_nb
  have hV_dot : ∀ i < k, ∀ j < k,
      ggkbV C 1 1 b i ⬝ᵥ ggkbV C 1 1 b j = if i = j then 1 else 0 := fun i hi j hj ↦ by
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply, ggkbVMat_apply, Fin.ext_iff] using
      congrFun (congrFun hV_orth ⟨i, hi⟩) ⟨j, hj⟩
  have hU_dot : ∀ i < k, ∀ j < k,
      ggkbU C 1 1 b i ⬝ᵥ ggkbU C 1 1 b j = if i = j then 1 else 0 := fun i hi j hj ↦ by
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply, ggkbUMat_apply, Fin.ext_iff] using
      congrFun (congrFun hU_orth ⟨i, hi⟩) ⟨j, hj⟩
  have hV_norm : ∀ i < k, ‖WithLp.toLp 2 (ggkbV C 1 1 b i)‖ = 1 := fun i hi ↦ by
    have hsq : ‖WithLp.toLp 2 (ggkbV C 1 1 b i)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simpa [dotProduct, sq] using hV_dot i hi i hi
    nlinarith [norm_nonneg (WithLp.toLp 2 (ggkbV C 1 1 b i))]
  have hC_norm : ∀ j < k, (C *ᵥ ggkbV C 1 1 b j) ⬝ᵥ (C *ᵥ ggkbV C 1 1 b j) =
      ggkbAlpha C 1 1 b j ^ 2 + ggkbBeta C 1 1 b (j + 1) ^ 2 := fun j hj ↦ by
    rw [(hstep' j).1]; have hu1 : ggkbU C 1 1 b j ⬝ᵥ ggkbU C 1 1 b j = 1 := by
      simpa using hU_dot j hj j hj
    by_cases hβj1 : ggkbBeta C 1 1 b (j + 1) = 0
    · rw [hβj1, zero_smul, add_zero, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        hu1]; ring
    · have hu_orth : ggkbU C 1 1 b j ⬝ᵥ ggkbU C 1 1 b (j + 1) = 0 := by
        have hdot_Cv : ggkbU C 1 1 b j ⬝ᵥ (C *ᵥ ggkbV C 1 1 b j) = ggkbAlpha C 1 1 b j := by
          rw [← Matrix.dotProduct_transpose_mulVec C (ggkbV C 1 1 b j) (ggkbU C 1 1 b j),
            dotProduct_comm, (hstep' j).2, add_dotProduct, smul_dotProduct, smul_eq_mul,
            hV_dot j hj j hj, ite_eq_left rfl, mul_one]
          split_ifs with hj0
          · simp
          · rw [smul_dotProduct, smul_eq_mul, hV_dot (j - 1) (by omega) j hj,
              ite_eq_right_iff.mpr (by omega), mul_zero, zero_add]
        rw [ggkbU_succ]; dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hβj1)]
        rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul, hdot_Cv,
          hu1, mul_one, sub_self, mul_zero]
      have hu2 : ggkbU C 1 1 b (j + 1) ⬝ᵥ ggkbU C 1 1 b (j + 1) = 1 := by
        have hnn : 0 ≤ (C *ᵥ ggkbV C 1 1 b j - ggkbAlpha C 1 1 b j • ggkbU C 1 1 b j) ⬝ᵥ
            (C *ᵥ ggkbV C 1 1 b j - ggkbAlpha C 1 1 b j • ggkbU C 1 1 b j) :=
          Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
        have hsq : (C *ᵥ ggkbV C 1 1 b j - ggkbAlpha C 1 1 b j • ggkbU C 1 1 b j) ⬝ᵥ
            (C *ᵥ ggkbV C 1 1 b j - ggkbAlpha C 1 1 b j • ggkbU C 1 1 b j) =
            ggkbBeta C 1 1 b (j + 1) ^ 2 := by
          rw [ggkbBeta_succ, mNorm_def, mInner_def, Matrix.one_mulVec, Real.sq_sqrt hnn]
        rw [ggkbU_succ]; dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hβj1),
          dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hsq]; field_simp
      simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        hu1, hu_orth, hu2, dotProduct_comm (ggkbU C 1 1 b (j + 1)) (ggkbU C 1 1 b j)]; ring
  have hα_pos : ∀ j < k, 0 < ggkbAlpha C 1 1 b j := fun j hj ↦
    lt_of_le_of_ne (ggkbAlpha_nonneg C 1 b j) (hk_nb j hj).1.symm
  have hβ_pos : ∀ j < k, 0 < ggkbBeta C 1 1 b j := fun j hj ↦
    lt_of_le_of_ne (ggkbBeta_nonneg C 1 b j) (hk_nb j hj).2.symm
  have hray : ∀ w : Fin r → ℝ,
      inner ℝ (WithLp.toLp 2 w) (H.toEuclideanLin (WithLp.toLp 2 w)) = w ⬝ᵥ (H *ᵥ w) := fun w ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hv₀_eq : v₀ = (ggkbBeta C 1 1 b 0 * ggkbAlpha C 1 1 b 0) •
      WithLp.toLp 2 (ggkbV C 1 1 b 0) := by
    apply WithLp.ofLp_injective 2
    have h0 := (hstep' 0).2; simp only [↓reduceIte, zero_add] at h0
    calc Cᵀ *ᵥ b = Cᵀ *ᵥ (ggkbBeta C 1 1 b 0 • ggkbU C 1 1 b 0) := by rw [hb0]
      _ = (ggkbBeta C 1 1 b 0 * ggkbAlpha C 1 1 b 0) • ggkbV C 1 1 b 0 := by
          rw [Matrix.mulVec_smul, h0, smul_smul]
  have hv₀_ne : v₀ ≠ 0 := by
    rw [hv₀_eq, smul_ne_zero_iff]
    exact ⟨mul_ne_zero (hβ_pos 0 hk_pos).ne' (hα_pos 0 hk_pos).ne', fun h0 ↦ by
      have hn := congrArg norm h0; rw [hV_norm 0 hk_pos, norm_zero] at hn; exact one_ne_zero hn⟩
  have hH_mul_v : ∀ t : ℕ, H *ᵥ ggkbV C 1 1 b t =
      (if t = 0 then 0 else (ggkbAlpha C 1 1 b t * ggkbBeta C 1 1 b t) • ggkbV C 1 1 b (t - 1)) +
        (ggkbAlpha C 1 1 b t ^ 2 + ggkbBeta C 1 1 b (t + 1) ^ 2) • ggkbV C 1 1 b t +
        (ggkbAlpha C 1 1 b (t + 1) * ggkbBeta C 1 1 b (t + 1)) • ggkbV C 1 1 b (t + 1) := by
    intro t; have h1 := (hstep' t).2; have h2 := (hstep' (t + 1)).2
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h2
    rw [← Matrix.mulVec_mulVec, (hstep' t).1, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, h1, h2]
    split_ifs <;> ext s <;> simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      ring
  have hind : ∀ j : ℕ, j < k →
      Matrix.lanczosVec H v₀ j = WithLp.toLp 2 (ggkbV C 1 1 b j) ∧
      Matrix.lanczosDiag H v₀ j = ggkbAlpha C 1 1 b j ^ 2 + ggkbBeta C 1 1 b (j + 1) ^ 2 ∧
      (j + 1 < k → Matrix.lanczosRes H v₀ j =
        (ggkbAlpha C 1 1 b (j + 1) * ggkbBeta C 1 1 b (j + 1)) •
          WithLp.toLp 2 (ggkbV C 1 1 b (j + 1)) ∧
        Matrix.lanczosSubdiag H v₀ j = ggkbAlpha C 1 1 b (j + 1) * ggkbBeta C 1 1 b (j + 1)) := by
    intro j; induction j with
    | zero =>
      intro hj
      have hnorm_v0 : ‖v₀‖ = ggkbBeta C 1 1 b 0 * ggkbAlpha C 1 1 b 0 := by
        rw [hv₀_eq, norm_smul, Real.norm_eq_abs,
          abs_of_pos (mul_pos (hβ_pos 0 hj) (hα_pos 0 hj)), hV_norm 0 hj, mul_one]
      have hvec0 : Matrix.lanczosVec H v₀ 0 = WithLp.toLp 2 (ggkbV C 1 1 b 0) := by
        rw [Matrix.lanczosVec_zero, hnorm_v0, hv₀_eq]
        simp only [RCLike.ofReal_real_eq_id, id_eq]
        exact inv_smul_smul₀ (mul_pos (hβ_pos 0 hj) (hα_pos 0 hj)).ne' _
      have hdiag0 : Matrix.lanczosDiag H v₀ 0 =
          ggkbAlpha C 1 1 b 0 ^ 2 + ggkbBeta C 1 1 b 1 ^ 2 := by
        rw [Matrix.lanczosDiag_zero, hvec0, hray, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
        exact hC_norm 0 hj
      refine ⟨hvec0, hdiag0, fun h1k ↦ ?_⟩
      have hres0 : Matrix.lanczosRes H v₀ 0 =
          (ggkbAlpha C 1 1 b 1 * ggkbBeta C 1 1 b 1) • WithLp.toLp 2 (ggkbV C 1 1 b 1) := by
        ext s; rw [Matrix.lanczosRes_zero, hvec0, hdiag0]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        change (H *ᵥ ggkbV C 1 1 b 0) s - _ = _; rw [hH_mul_v 0]
        simp only [↓reduceIte, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hsub0 : Matrix.lanczosSubdiag H v₀ 0 = ggkbAlpha C 1 1 b 1 * ggkbBeta C 1 1 b 1 := by
        rw [Matrix.lanczosSubdiag_def, hres0, norm_smul, Real.norm_eq_abs,
          abs_of_pos (mul_pos (hα_pos 1 h1k) (hβ_pos 1 h1k)), hV_norm 1 h1k, mul_one]
      exact ⟨hres0, hsub0⟩
    | succ j ih =>
      intro hj1; obtain ⟨hvec_j, _, hres_sub_j⟩ := ih (Nat.lt_of_succ_lt hj1)
      obtain ⟨hres_j, hsub_j⟩ := hres_sub_j hj1
      have hvec_j1 : Matrix.lanczosVec H v₀ (j + 1) = WithLp.toLp 2 (ggkbV C 1 1 b (j + 1)) := by
        rw [Matrix.lanczosVec_succ, hsub_j, hres_j]; simp only [RCLike.ofReal_real_eq_id, id_eq]
        exact inv_smul_smul₀ (mul_pos (hα_pos (j + 1) hj1) (hβ_pos (j + 1) hj1)).ne' _
      have hdiag_j1 : Matrix.lanczosDiag H v₀ (j + 1) =
          ggkbAlpha C 1 1 b (j + 1) ^ 2 + ggkbBeta C 1 1 b (j + 2) ^ 2 := by
        rw [Matrix.lanczosDiag_eq_inner, hvec_j1, hray, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
        exact hC_norm (j + 1) hj1
      refine ⟨hvec_j1, hdiag_j1, fun hj2 ↦ ?_⟩
      have hres_j1 : Matrix.lanczosRes H v₀ (j + 1) =
          (ggkbAlpha C 1 1 b (j + 2) * ggkbBeta C 1 1 b (j + 2)) •
            WithLp.toLp 2 (ggkbV C 1 1 b (j + 2)) := by
        ext s; rw [Matrix.lanczosRes_succ, hvec_j, hvec_j1, hsub_j, hdiag_j1]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq]
        change (H *ᵥ ggkbV C 1 1 b (j + 1)) s - _ - _ = _; rw [hH_mul_v (j + 1)]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        ring
      have hsub_j1 : Matrix.lanczosSubdiag H v₀ (j + 1) =
          ggkbAlpha C 1 1 b (j + 2) * ggkbBeta C 1 1 b (j + 2) := by
        rw [Matrix.lanczosSubdiag_def, hres_j1, norm_smul, Real.norm_eq_abs,
          abs_of_pos (mul_pos (hα_pos (j + 2) hj2) (hβ_pos (j + 2) hj2)), hV_norm (j + 2) hj2,
          mul_one]
      exact ⟨hres_j1, hsub_j1⟩
  have hdim : Module.finrank ℝ (Module.End.krylovSubspace H.toEuclideanLin v₀ k) = k :=
    (Matrix.finrank_krylovSubspace_eq_iff_lanczosSubdiag_ne_zero hH hk_pos).mpr ⟨hv₀_ne,
      fun r hr ↦ by
        rw [((hind r (Nat.lt_of_succ_lt hr)).2.2 hr).2]
        exact mul_ne_zero (hα_pos _ hr).ne' (hβ_pos _ hr).ne'⟩
  have hT_eq : Matrix.lanczosT H v₀ k = (ggkbBidiag C 1 1 b k)ᵀ * ggkbBidiag C 1 1 b k := by
    have hB_diag : ∀ j : Fin k,
        ggkbBidiag C 1 1 b k j.castSucc j = ggkbAlpha C 1 1 b j.1 := fun j ↦ by
      rw [ggkbBidiag_def, Matrix.lsqrBidiagMatrix_apply_castSucc, Matrix.lowerBidiag_apply_self]
    have hB_sub : ∀ j : Fin k, ggkbBidiag C 1 1 b k j.succ j = ggkbBeta C 1 1 b (j.1 + 1) :=
      fun j ↦ ggkbBidiag_apply_succ C 1 b j
    ext a c; rw [Matrix.lanczosT_apply, Matrix.mul_apply]
    have hsum : ∑ s : Fin (k + 1), (ggkbBidiag C 1 1 b k)ᵀ a s * ggkbBidiag C 1 1 b k s c =
        ggkbBidiag C 1 1 b k a.castSucc a * ggkbBidiag C 1 1 b k a.castSucc c +
          ggkbBidiag C 1 1 b k a.succ a * ggkbBidiag C 1 1 b k a.succ c := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a.castSucc), Finset.sum_eq_single a.succ]
      · simp [Matrix.transpose_apply]
      · intro s hs hns
        rw [Matrix.transpose_apply, ggkbBidiag_apply_ne _ _ _ s a
          (fun h ↦ (Finset.mem_erase.mp hs).1 (Fin.ext h)) (fun h ↦ hns (Fin.ext h)), zero_mul]
      · intro h; exact absurd (Finset.mem_erase.mpr
          ⟨fun he ↦ by have := congrArg Fin.val he; simp at this, Finset.mem_univ a.succ⟩) h
    rw [hsum]; split_ifs with hac hsub hsup
    · cases Fin.ext hac; rw [(hind a.1 a.2).2.1, hB_diag a, hB_sub a]; ring
    · have hc_lt : c.1 + 1 < k := by omega
      rw [((hind c.1 (Nat.lt_of_succ_lt hc_lt)).2.2 hc_lt).2, RCLike.ofReal_real_eq_id, id_eq,
        hB_diag a, show a.castSucc = c.succ from Fin.ext (by simp [hsub]), hB_sub c,
        ggkbBidiag_apply_ne _ _ _ a.succ c (by simp; omega) (by simp; omega),
        mul_zero, add_zero, show c.1 + 1 = a.1 by omega, mul_comm]
    · have ha_lt : a.1 + 1 < k := by omega
      rw [((hind a.1 (Nat.lt_of_succ_lt ha_lt)).2.2 ha_lt).2, RCLike.ofReal_real_eq_id, id_eq,
        hB_sub a, show a.succ = c.castSucc from Fin.ext (by simp [hsup]), hB_diag c,
        ggkbBidiag_apply_ne _ _ _ a.castSucc c (by simp; omega) (by simp; omega),
        mul_zero, zero_add, show a.1 + 1 = c.1 by omega, mul_comm]
    · rw [ggkbBidiag_apply_ne _ _ _ a.castSucc c (by simp; omega) (by simp; omega),
        ggkbBidiag_apply_ne _ _ _ a.succ c (by simp; omega) (by simp; omega),
        mul_zero, mul_zero, add_zero]
  exact ⟨fun j hj ↦ (hind j hj).1, fun j hj ↦ ((hind j (Nat.lt_of_succ_lt hj)).2.2 hj).2,
    fun j hj ↦ (hind j hj).2.1, hdim, hT_eq⟩

private lemma simple_diag_eigenvector_sq {r : ℕ} {d : Fin r → ℝ} (hd : Antitone d)
    {H : Matrix (Fin r) (Fin r) ℝ} (hH : H.IsHermitian) (hH_diag : H = Matrix.diagonal d)
    {i0 : Fin r} (huniq : ∀ j : Fin r, j ≠ i0 → d j ≠ d i0) (v₀ : EuclideanSpace ℝ (Fin r)) :
    let hn : Fintype.card (Fin r) = r := Fintype.card_fin r
    let φ_i := hH.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))
      (Fin.cast hn.symm i0))
    (inner ℝ φ_i v₀) ^ 2 = (v₀ i0) ^ 2 := by
  intro hn φ_i; let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))
  have heig : hH.eigenvalues (e (Fin.cast hn.symm i0)) = d i0 := by
    rw [show hH.eigenvalues (e (Fin.cast hn.symm i0)) = hH.eigenvalues₀ (Fin.cast hn.symm i0) by
      simp [Matrix.IsHermitian.eigenvalues, e]]
    exact eigenvalues₀_of_orth_conj_diagonal (Q := 1) hH (by simp [Matrix.transpose_one]) hd
      (by rw [hH_diag]; simp) i0
  have hmul : Matrix.diagonal d *ᵥ φ_i.ofLp = d i0 • φ_i.ofLp := by
    rw [← hH_diag, ← heig]; exact hH.mulVec_eigenvectorBasis (e (Fin.cast hn.symm i0))
  have hzero : ∀ j : Fin r, j ≠ i0 → φ_i j = 0 := fun j hj ↦ by
    have hrow := congrFun hmul j
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hrow
    exact (mul_eq_zero.mp (by linarith : (d j - d i0) * φ_i j = 0)).resolve_left
      (sub_ne_zero.mpr (huniq j hj))
  have hsq1 : (φ_i i0) ^ 2 = 1 := by
    have hnorm : ‖φ_i‖ ^ 2 = 1 := by rw [hH.eigenvectorBasis.orthonormal.1 _, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i0 (fun j _ hj ↦ by simp [hzero j hj])
      (fun h ↦ absurd (Finset.mem_univ i0) h)] at hnorm
    simpa [Real.norm_eq_abs, sq_abs] using hnorm
  have hinner : inner ℝ φ_i v₀ = φ_i i0 * v₀ i0 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i0 (fun j _ hj ↦ by simp [hzero j hj])
      (fun h ↦ absurd (Finset.mem_univ i0) h)]
    simp [mul_comm]
  rw [hinner, mul_pow, hsq1, one_mul]

/-- **Theorem 5.4 (`\label{thm:conv}`)**: Kaniel–Paige–Saad Ritz-value convergence for
`gGKB_GSVD`. Proves both the sharp squared Chebyshev convergence bound and the paper's
displayed un-squared Chebyshev bound on $c_i^2 - (\theta_i^{(k)})^2$. -/
theorem ggkbGSVD_ritz_convergence {m n p k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {L : Matrix (Fin p) (Fin n) ℝ} (D : PaperGSVD A L) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M = Aᵀ * A + Lᵀ * L) (b : Fin m → ℝ)
    (hk_nb : ∀ j < k, ggkbAlpha A M 1 b j ≠ 0 ∧ ggkbBeta A M 1 b j ≠ 0)
    {Y_k : Matrix (Fin (k + 1)) (Fin k) ℝ} {H_k : Matrix (Fin k) (Fin k) ℝ} {θ : Fin k → ℝ}
    (hB : ggkbBidiag A M 1 b k = Y_k * Matrix.diagonal θ * H_kᵀ)
    (hY : Y_kᵀ * Y_k = 1) (hH : H_kᵀ * H_k = 1)
    (hθ_nn : ∀ j : Fin k, 0 ≤ θ j) (hθ_anti : Antitone θ)
    (i : Fin k) (hi_q12 : i.1 < D.q₁ + D.q₂) (hi1 : i.1 + 1 < D.rank)
    (hsep : gsvdCos D.rank D.q₁ D.q₂ D.cMid ⟨i.1 + 1, hi1⟩ ^ 2 <
      gsvdCos D.rank D.q₁ D.q₂ D.cMid ⟨i.1, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩ ^ 2)
    (hbot : gsvdCos D.rank D.q₁ D.q₂ D.cMid
        ⟨D.rank - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hi1) Nat.one_pos⟩ ^ 2 <
      gsvdCos D.rank D.q₁ D.q₂ D.cMid ⟨i.1 + 1, hi1⟩ ^ 2)
    (hritz : ∀ j : Fin k, j.1 < i.1 →
      gsvdCos D.rank D.q₁ D.q₂ D.cMid ⟨i.1, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩ ^ 2 < θ j ^ 2)
    (hpA : (fun row ↦ D.P_A row ⟨i.1, Nat.lt_of_lt_of_le hi_q12 D.le_m⟩) ⬝ᵥ b ≠ 0) :
    let r := D.rank
    let hr_pos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hi1
    let c := gsvdCos r D.q₁ D.q₂ D.cMid
    let i0 : Fin r := ⟨i.1, Nat.lt_trans (Nat.lt_succ_self _) hi1⟩
    let ip1 : Fin r := ⟨i.1 + 1, hi1⟩
    let last : Fin r := ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩
    let pAi : Fin m → ℝ := fun row ↦ D.P_A row ⟨i.1, Nat.lt_of_lt_of_le hi_q12 D.le_m⟩
    let ang_i := Real.arccos (|c i0 * (pAi ⬝ᵥ b)| /
      ‖WithLp.toLp 2 ((sigmaA m r D.q₁ D.q₂ D.cMid)ᵀ *ᵥ (D.P_Aᵀ *ᵥ b))‖)
    let γ_i := (c i0 ^ 2 - c ip1 ^ 2) / (c ip1 ^ 2 - c last ^ 2)
    let κ_i := ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < i.1),
      (θ j ^ 2 - c last ^ 2) / (θ j ^ 2 - c i0 ^ 2)
    let chebVal := (Polynomial.Chebyshev.T ℝ ((k - (i.1 + 1) : ℕ) : ℤ)).eval (1 + 2 * γ_i)
    0 ≤ c i0 ^ 2 - θ i ^ 2 ∧
      c i0 ^ 2 - θ i ^ 2 ≤
        (c ⟨0, hr_pos⟩ ^ 2 - c last ^ 2) * (κ_i * Real.tan ang_i / chebVal) ^ 2 ∧
      c i0 ^ 2 - θ i ^ 2 ≤
        (c ⟨0, hr_pos⟩ ^ 2 - c last ^ 2) * (κ_i * Real.tan ang_i / chebVal) := by
  intro r hr_pos c i0 ip1 last pAi ang_i γ_i κ_i chebVal
  let Xbar₁ : Matrix (Fin n) (Fin r) ℝ := rangeProj M * D.X.submatrix id (Fin.castLE D.le_n)
  obtain ⟨hX_orth, hM_pinv, hAXbar, hdiag_cos⟩ := proj_X₁_props hM D
  let C : Matrix (Fin m) (Fin r) ℝ := A * Xbar₁
  obtain ⟨hstep_eq, hB_eq⟩ := ggkb_coord_equiv_of_pinv A M Xbar₁ b hX_orth hM_pinv k
  have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2
  obtain ⟨_, _, _, hdim, hT_eq⟩ := ggkb_eq_lanczosT C b k hk_pos fun j hj ↦
    ⟨(hstep_eq j).2.2.1 ▸ (hk_nb j hj).1, (hstep_eq j).1 ▸ (hk_nb j hj).2⟩
  let H : Matrix (Fin r) (Fin r) ℝ := Cᵀ * C
  let v₀ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (Cᵀ *ᵥ b)
  let d : Fin r → ℝ := fun j ↦ c j ^ 2
  have hc_bounds : ∀ t : Fin r, 0 ≤ c t ∧ c t ≤ 1 := fun t ↦ by
    dsimp only [c]; rw [gsvdCos_def]; split_ifs with h1 h2
    exacts [⟨zero_le_one, le_rfl⟩, ⟨(D.mid_spec _).1.le, (D.mid_spec _).2.1.le⟩,
      ⟨le_rfl, zero_le_one⟩]
  have hd_anti : Antitone d := fun a b hab ↦ by
    have hc_anti : c b ≤ c a := by
      dsimp only [c]; rcases lt_or_ge a.1 D.q₁ with ha1 | ha1 <;>
        rcases lt_or_ge b.1 (D.q₁ + D.q₂) with hb2 | hb2
      · rw [gsvdCos_of_lt _ ha1]; exact (hc_bounds b).2
      · rw [gsvdCos_of_lt _ ha1, gsvdCos_of_ge _ hb2]; exact zero_le_one
      · have hb1 : D.q₁ ≤ b.1 := le_trans ha1 hab
        rcases lt_or_ge a.1 (D.q₁ + D.q₂) with ha2 | ha2
        · rw [gsvdCos_of_mid _ ha1 ha2, gsvdCos_of_mid _ hb1 hb2]
          exact D.cMid_anti (Fin.mk_le_mk.mpr (by omega))
        · omega
      · rw [gsvdCos_of_ge _ hb2]; exact (hc_bounds a).1
    exact sq_le_sq' (by linarith [(hc_bounds a).1, (hc_bounds b).1]) hc_anti
  have hH_diag : H = Matrix.diagonal d := hdiag_cos
  have hH_herm : H.IsHermitian := by rw [hH_diag]; exact Matrix.isHermitian_diagonal d
  let hn : Fintype.card (Fin r) = r := Fintype.card_fin r
  have hμ_eq : ∀ j : Fin r, hH_herm.eigenvalues₀ (Fin.cast hn.symm j) = d j := fun j ↦
    eigenvalues₀_of_orth_conj_diagonal (Q := 1) hH_herm (by simp [Matrix.transpose_one])
      hd_anti (by rw [hH_diag]; simp) j
  have hT_herm : (Matrix.lanczosT H v₀ k).IsHermitian := Matrix.isHermitian_lanczosT hH_herm v₀ k
  have hT_diag : Matrix.lanczosT H v₀ k = H_k * Matrix.diagonal (fun j ↦ θ j ^ 2) * H_kᵀ := by
    rw [hT_eq, ← hB_eq, hB, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Y_kᵀ Y_k, hY, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal θ),
      Matrix.diagonal_mul_diagonal]; simp only [sq]
  have hν_eq : ∀ j : Fin k, hT_herm.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j) = θ j ^ 2 :=
    fun j ↦ eigenvalues₀_of_orth_conj_diagonal hT_herm hH
      (fun a b hab ↦ sq_le_sq' (by linarith [hθ_nn a, hθ_nn b]) (hθ_anti hab)) hT_diag j
  have huniq : ∀ j : Fin r, j ≠ i0 → d j ≠ d i0 := fun j hj ↦ by
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hj_k : j.1 < k := Nat.lt_trans hlt i.2
      have hν_le : θ ⟨j.1, hj_k⟩ ^ 2 ≤ d j := by
        have := hH_herm.eigenvalues₀_lanczosT_le hdim ⟨j.1, hj_k⟩
        rwa [hν_eq, show (⟨(⟨j.1, hj_k⟩ : Fin k).1, _⟩ : Fin (Fintype.card (Fin r))) =
          Fin.cast hn.symm j from rfl, hμ_eq] at this
      exact ne_of_gt (lt_of_lt_of_le (hritz ⟨j.1, hj_k⟩ hlt) hν_le)
    · exact ne_of_lt (lt_of_le_of_lt (hd_anti (Fin.mk_le_mk.mpr hgt)) hsep)
  have hv₀_i0 : v₀ i0 = c i0 * (pAi ⬝ᵥ b) := by
    have hCt : Cᵀ *ᵥ b = (sigmaA m r D.q₁ D.q₂ D.cMid)ᵀ *ᵥ (D.P_Aᵀ *ᵥ b) := by
      rw [show C = D.P_A * sigmaA m r D.q₁ D.q₂ D.cMid from hAXbar, Matrix.transpose_mul,
        ← Matrix.mulVec_mulVec]
    have hrow := congrFun hCt i0
    rw [show v₀ i0 = (Cᵀ *ᵥ b) i0 from rfl, hrow, Matrix.mulVec, dotProduct]
    let i_m : Fin m := ⟨i.1, Nat.lt_of_lt_of_le hi_q12 D.le_m⟩
    have hcol_s : ∀ row : Fin m,
        (sigmaA m r D.q₁ D.q₂ D.cMid)ᵀ i0 row = if row = i_m then c i0 else 0 := fun row ↦ by
      rw [Matrix.transpose_apply, sigmaA_apply]; dsimp only [c, i0]; rw [gsvdCos_def]
      by_cases hri : row = i_m
      · subst hri; dsimp only [i_m, i0]
        rcases lt_or_ge i.1 D.q₁ with h1 | h1
        · simp [h1]
        · simp [h1, Nat.not_lt.mpr h1, hi_q12]
      · have : row.1 ≠ i.1 := fun h ↦ hri (Fin.ext h)
        simp [hri, this]
    simp only [hcol_s, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp [Matrix.mulVec, dotProduct, pAi, i_m]
  have hproj_sq : (inner ℝ (hH_herm.eigenvectorBasis
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))
        (Fin.cast hn.symm i0))) v₀) ^ 2 = (c i0 * (pAi ⬝ᵥ b)) ^ 2 := by
    rw [simple_diag_eigenvector_sq hd_anti hH_herm hH_diag huniq v₀, hv₀_i0]
  have hci0_ne : c i0 ≠ 0 := fun h0 ↦ by
    have : 0 ≤ c ip1 ^ 2 := sq_nonneg _
    nlinarith [show d i0 = 0 by simp [d, h0], show d ip1 < d i0 from hsep]
  have hproj : inner ℝ (hH_herm.eigenvectorBasis (Fintype.equivOfCardEq
      (Fintype.card_fin (Fintype.card (Fin r))) (Fin.cast hn.symm i0))) v₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hproj_sq
    exact mul_ne_zero hci0_ne hpA (sq_eq_zero_iff.mp hproj_sq.symm)
  have hsep' : hH_herm.eigenvalues₀ (Fin.cast hn.symm ip1) <
      hH_herm.eigenvalues₀ (Fin.cast hn.symm i0) := by rwa [hμ_eq, hμ_eq]
  have hbot' : hH_herm.eigenvalues₀ (Fin.cast hn.symm last) <
      hH_herm.eigenvalues₀ (Fin.cast hn.symm ip1) := by rwa [hμ_eq, hμ_eq]
  have hritz' : ∀ j : Fin k, j.1 < i.1 → hH_herm.eigenvalues₀ (Fin.cast hn.symm i0) <
      hT_herm.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j) := fun j hj ↦ by
    rw [hμ_eq, hν_eq]; exact hritz j hj
  have hsq_kps := hH_herm.sub_eigenvalues₀_lanczosT_le_chebyshev hdim hn hr_pos i hi1 hsep' hbot'
    hritz' hproj
  have hlin_kps := hH_herm.sub_eigenvalues₀_lanczosT_le_chebyshev_linear hdim hn hr_pos i hi1 hsep'
    hbot' hritz' hproj
  have hv₀_norm : ‖v₀‖ = ‖WithLp.toLp 2 ((sigmaA m r D.q₁ D.q₂ D.cMid)ᵀ *ᵥ (D.P_Aᵀ *ᵥ b))‖ := by
    congr 1; apply WithLp.ofLp_injective 2
    change Cᵀ *ᵥ b = (sigmaA m r D.q₁ D.q₂ D.cMid)ᵀ *ᵥ (D.P_Aᵀ *ᵥ b)
    rw [show C = D.P_A * sigmaA m r D.q₁ D.q₂ D.cMid from hAXbar, Matrix.transpose_mul,
      ← Matrix.mulVec_mulVec]
  have htan_eq : Real.tan ang_i = Real.sqrt ((‖v₀‖ ^ 2 - (inner ℝ (hH_herm.eigenvectorBasis
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))
        (Fin.cast hn.symm i0))) v₀) ^ 2) / (inner ℝ (hH_herm.eigenvectorBasis
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))
        (Fin.cast hn.symm i0))) v₀) ^ 2) := by
    let num := |c i0 * (pAi ⬝ᵥ b)|; let den := ‖v₀‖
    have hnum_pos : 0 < num := abs_pos.mpr (mul_ne_zero hci0_ne hpA)
    have hden_ge : num ≤ den := by
      have hsq : num ^ 2 ≤ den ^ 2 := by
        rw [sq_abs, ← hproj_sq]
        have h1 : ‖hH_herm.eigenvectorBasis (Fintype.equivOfCardEq
            (Fintype.card_fin (Fintype.card (Fin r))) (Fin.cast hn.symm i0))‖ = 1 :=
          hH_herm.eigenvectorBasis.orthonormal.1 _
        calc (inner ℝ _ v₀) ^ 2 ≤ (‖_‖ * ‖v₀‖) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
          _ = den ^ 2 := by rw [h1, one_mul]
      nlinarith [norm_nonneg v₀]
    have hden_pos : 0 < den := lt_of_lt_of_le hnum_pos hden_ge
    have hsub_nn : 0 ≤ den ^ 2 - num ^ 2 := sub_nonneg.mpr (by nlinarith)
    dsimp only [ang_i]; rw [← hv₀_norm, Real.tan_arccos]
    rw [show 1 - (num / den) ^ 2 = (den ^ 2 - num ^ 2) / den ^ 2 by field_simp [hden_pos.ne'],
      Real.sqrt_div hsub_nn, Real.sqrt_sq hden_pos.le, div_div_div_cancel_right₀ hden_pos.ne']
    rw [show |c i0 * (pAi ⬝ᵥ b)| = Real.sqrt (num ^ 2) from (Real.sqrt_sq hnum_pos.le).symm]
    rw [← Real.sqrt_div hsub_nn, sq_abs, hproj_sq]
  simp_rw [hμ_eq, hν_eq] at hsq_kps hlin_kps
  refine ⟨hsq_kps.1, ?_, ?_⟩
  · simpa only [d, γ_i, κ_i, chebVal, htan_eq] using hsq_kps.2
  · simpa only [d, γ_i, κ_i, chebVal, htan_eq] using hlin_kps.2

end Papers.arxiv_2404_00655
