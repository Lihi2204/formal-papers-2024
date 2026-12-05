module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto, Hildeberto Jardón Kojakhmetov, "On the Eigenvalues of Graphs with Mixed
Algebraic Structure", arXiv:2408.00487 (staged source dated 2024-08-01),
https://arxiv.org/abs/2408.00487v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2408_00487.Bifurcation

/-!
# Unconditional Signature Monotonicity and Transition Bounds

This module resolves Conjecture 1 (`\label{conj:monotone}`, Section 3, `sections/dynamics.tex`)
and its general positive semidefinite matrix-pencil extension from Riccardo Bonetto and
Hildeberto Jardón Kojakhmetov, *On the Eigenvalues of Graphs with Mixed Algebraic Structure*
(`arXiv:2408.00487`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Loewner monotonicity**: if `Q₁, Q₂ : Matrix V V ℝ` are Hermitian with `(Q₂ - Q₁).PosSemidef`,
   then `posEigenCount hQ₁ ≤ posEigenCount hQ₂`, `negEigenCount hQ₂ ≤ negEigenCount hQ₁`, and
   `hQ₁.signature ≤ hQ₂.signature`.
2. **Unconditional pencil and `mixedMatrix` monotonicity**: for `A.PosSemidef`, `B.IsHermitian`,
   and `0 < ε₁ ≤ ε₂`, congruence by `(1 / Real.sqrt ε) • 1` reduces `A + ε • B` to
   `ε⁻¹ • A + B`, yielding `signature (A + ε₂ • B) ≤ signature (A + ε₁ • B)` and
   `signature_mixedMatrix_antitone`.
3. **Sharp range and unconditional transition bounds**: combining `signature_mixedMatrix_antitone`
   with `signature_adjMatrix_le_mixedMatrix` (`Bifurcation.lean`) and `signature ≤ Fintype.card V`
   bounds signature transitions along any monotone positive grid (even without `IsUnit`) by
   `n - s(A_H)` and hence Eq. `\label{eq:upp_after}`, and along regular grids by the `min` of
   `n - dim(ker(A_H))` and `n - s(A_H)` (hence the Section 3 `min` bound unconditionally).
4. **Sharpness witness for `IsUnit` in Proposition 4**: `prop4_singular_grid_sharpness_witness`
   exhibits connected `G` and nontrivial `H` on `Fin 5` (`Disjoint G H`, `dim(ker(A_H)) = 2`,
   `s(A_H) = -1`) and a 5-point positive grid hitting singular points at `ε = 1, 2` with
   signatures `5, 4, 3, 2, 1`, giving `4 > 3 = 5 - dim(ker(A_H))` transitions.

## Source correspondence

- `arXiv:2408.00487`, Section 2.2 & Section 3:
  - Conjecture 1: `signature_mixedMatrix_antitone`,
    `signature_psd_pencil_antitone`.
  - Conditional Section 3 transition bound (Eq. `\label{eq:upp_after}`) proved unconditionally:
    `signature_transitions_le_of_pos_grid`, `signature_transitions_le_upp_after_of_pos_grid`,
    `signature_transitions_le_min_of_regular_grid`.
  - Sharpness of Proposition 4's regularity assumption:
    `prop4_singular_grid_sharpness_witness`.

## Formalization Notes

None (all results proved unconditionally; `prop4_singular_grid_sharpness_witness` confirms that the
regularity assumption on grid points in `signature_transitions_le_of_regular_grid` is essential).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2408_00487

open Finset Matrix SimpleGraph

section LoewnerMonotonicity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Loewner monotonicity of `posEigenCount`: if `Q₁, Q₂ : Matrix V V ℝ` are Hermitian and
`Q₂ - Q₁` is positive semidefinite, then `posEigenCount hQ₁ ≤ posEigenCount hQ₂`. -/
theorem posEigenCount_mono_of_sub_posSemidef
    {Q₁ Q₂ : Matrix V V ℝ} (hQ₁ : Q₁.IsHermitian) (hQ₂ : Q₂.IsHermitian)
    (hdiff : (Q₂ - Q₁).PosSemidef) :
    posEigenCount hQ₁ ≤ posEigenCount hQ₂ := by
  classical
  let Wpos := eigenCoordSubmodule hQ₁ fun i ↦ 0 < hQ₁.eigenvalues i
  have hle := posEigenCount_ge_finrank_of_pos hQ₂ Wpos fun x hx hne ↦ by
    have hQ₁_pos : 0 < x ⬝ᵥ (Q₁ *ᵥ x) := by
      rw [quadraticForm_eigenCoordSubmodule hQ₁ _ hx]
      refine Finset.sum_pos' (fun i hi ↦
        mul_nonneg (Finset.mem_filter.mp hi).2.le (sq_nonneg _)) ?_
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp fun h ↦
        hne ((eigenvectorUnitary_transpose_mulVec_eq_zero_iff hQ₁ x).mp h)
      have hi₀_pos : 0 < hQ₁.eigenvalues i₀ := by
        by_contra hle
        exact hi₀ (mem_eigenCoordSubmodule_iff.mp hx i₀ hle)
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_pos⟩,
        mul_pos hi₀_pos (sq_pos_of_ne_zero hi₀)⟩
    have hdiff_nonneg : 0 ≤ x ⬝ᵥ ((Q₂ - Q₁) *ᵥ x) := by
      simpa [star_trivial] using hdiff.dotProduct_mulVec_nonneg x
    rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff_nonneg
    linarith
  rwa [finrank_eigenCoordSubmodule, ← posEigenCount_def] at hle

/-- Loewner antitonicity of `negEigenCount`: if `Q₁, Q₂ : Matrix V V ℝ` are Hermitian and
`Q₂ - Q₁` is positive semidefinite, then `negEigenCount hQ₂ ≤ negEigenCount hQ₁`. -/
theorem negEigenCount_antitone_of_sub_posSemidef
    {Q₁ Q₂ : Matrix V V ℝ} (hQ₁ : Q₁.IsHermitian) (hQ₂ : Q₂.IsHermitian)
    (hdiff : (Q₂ - Q₁).PosSemidef) :
    negEigenCount hQ₂ ≤ negEigenCount hQ₁ := by
  classical
  let Wnonneg := eigenCoordSubmodule hQ₁ fun i ↦ 0 ≤ hQ₁.eigenvalues i
  have hbound := negEigenCount_add_finrank_le_of_nonneg hQ₂ Wnonneg fun x hx ↦ by
    have hQ₁_nonneg : 0 ≤ x ⬝ᵥ (Q₁ *ᵥ x) := by
      rw [quadraticForm_eigenCoordSubmodule hQ₁ _ hx]
      exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (Finset.mem_filter.mp hi).2 (sq_nonneg _)
    have hdiff_nonneg : 0 ≤ x ⬝ᵥ ((Q₂ - Q₁) *ᵥ x) := by
      simpa [star_trivial] using hdiff.dotProduct_mulVec_nonneg x
    rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff_nonneg
    linarith
  rw [finrank_eigenCoordSubmodule] at hbound
  have hsplit := Finset.card_filter_add_card_filter_not
    (p := fun i : V ↦ hQ₁.eigenvalues i < 0) (s := (Finset.univ : Finset V))
  have hc : (Finset.univ : Finset V).filter (fun i ↦ ¬hQ₁.eigenvalues i < 0) =
      Finset.univ.filter (fun i ↦ 0 ≤ hQ₁.eigenvalues i) := by
    ext i; simp
  rw [hc, Finset.card_univ, ← negEigenCount_def] at hsplit
  omega

omit [DecidableEq V] in
/-- Loewner monotonicity of `Matrix.IsHermitian.signature`: if `Q₁, Q₂ : Matrix V V ℝ` are
Hermitian and `Q₂ - Q₁` is positive semidefinite, then `hQ₁.signature ≤ hQ₂.signature`. -/
theorem signature_mono_of_sub_posSemidef
    {Q₁ Q₂ : Matrix V V ℝ} (hQ₁ : Q₁.IsHermitian) (hQ₂ : Q₂.IsHermitian)
    (hdiff : (Q₂ - Q₁).PosSemidef) :
    hQ₁.signature ≤ hQ₂.signature := by
  classical
  rw [signature_eq_posEigenCount_sub_negEigenCount hQ₁,
    signature_eq_posEigenCount_sub_negEigenCount hQ₂]
  have hpos := posEigenCount_mono_of_sub_posSemidef hQ₁ hQ₂ hdiff
  have hneg := negEigenCount_antitone_of_sub_posSemidef hQ₁ hQ₂ hdiff
  omega

end LoewnerMonotonicity

section UnconditionalMonotonicity

private lemma signature_eq_of_matrix_eq {V : Type*} [Fintype V]
    {M₁ M₂ : Matrix V V ℝ} (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian) (heq : M₁ = M₂) :
    h₁.signature = h₂.signature := by
  subst heq
  rfl

private lemma posSemidef_smul_real {V : Type*} [Finite V]
    {A : Matrix V V ℝ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).PosSemidef := by
  let _ := Fintype.ofFinite V
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hA.isHermitian.smul (IsSelfAdjoint.all c))
    fun x ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (by simpa [star_trivial] using hA.dotProduct_mulVec_nonneg x)

private lemma signature_pencil_eq_inv {V : Type*} [Fintype V]
    {A B : Matrix V V ℝ} (hA : A.PosSemidef) (hB : B.IsHermitian) {ε : ℝ} (hε : 0 < ε) :
    (hA.isHermitian.add (hB.smul (IsSelfAdjoint.all ε))).signature =
      ((posSemidef_smul_real hA (inv_nonneg.mpr hε.le)).isHermitian.add hB).signature := by
  classical
  let hQ := hA.isHermitian.add (hB.smul (IsSelfAdjoint.all ε))
  let hinv := (posSemidef_smul_real hA (inv_nonneg.mpr hε.le)).isHermitian.add hB
  let P : Matrix V V ℝ := (1 / Real.sqrt ε) • (1 : Matrix V V ℝ)
  have hsq : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hP_det : IsUnit P.det := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact Ne.isUnit (pow_ne_zero _ (one_div_ne_zero hsq))
  have hcongr : P * (A + ε • B) * Pᴴ = ε⁻¹ • A + B := by
    have hPH : Pᴴ = P := by
      simp [P, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul]
    have hcoeff : (1 / Real.sqrt ε) * (1 / Real.sqrt ε) = ε⁻¹ := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hε.le, one_div]
    rw [hPH]
    calc
      P * (A + ε • B) * P
          = ((1 / Real.sqrt ε) * (1 / Real.sqrt ε)) • (A + ε • B) := by
            dsimp only [P]
            rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
      _ = ε⁻¹ • A + (ε⁻¹ * ε) • B := by
            rw [hcoeff, smul_add, smul_smul]
      _ = ε⁻¹ • A + B := by rw [inv_mul_cancel₀ hε.ne', one_smul]
  have h1 : (Matrix.isHermitian_mul_mul_conjTranspose P hQ).signature = hQ.signature :=
    hQ.signature_congr hP_det
  have h2 : (Matrix.isHermitian_mul_mul_conjTranspose P hQ).signature = hinv.signature :=
    signature_eq_of_matrix_eq _ hinv hcongr
  exact h1.symm.trans h2

/-- General PSD-pencil monotonicity (resolving the matrix-pencil extension of Conjecture 1
unconditionally): for any positive semidefinite `A : Matrix V V ℝ` and Hermitian
`B : Matrix V V ℝ`, the signature of `A + ε • B` is monotone non-increasing for `ε > 0`. -/
theorem signature_psd_pencil_antitone
    {V : Type*} [Fintype V] {A B : Matrix V V ℝ}
    (hA : A.PosSemidef) (hB : B.IsHermitian)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    (hA.isHermitian.add (hB.smul (IsSelfAdjoint.all ε₂))).signature ≤
      (hA.isHermitian.add (hB.smul (IsSelfAdjoint.all ε₁))).signature := by
  classical
  have hε₂ : 0 < ε₂ := lt_of_lt_of_le hε₁ hle
  rw [signature_pencil_eq_inv hA hB hε₁, signature_pencil_eq_inv hA hB hε₂]
  have hinv_le : ε₂⁻¹ ≤ ε₁⁻¹ := inv_anti₀ hε₁ hle
  have hdiff : ((ε₁⁻¹ • A + B) - (ε₂⁻¹ • A + B)).PosSemidef := by
    have heq : (ε₁⁻¹ • A + B) - (ε₂⁻¹ • A + B) = (ε₁⁻¹ - ε₂⁻¹) • A := by
      rw [sub_smul]; abel
    rw [heq]
    exact posSemidef_smul_real hA (sub_nonneg.mpr hinv_le)
  exact signature_mono_of_sub_posSemidef
    ((posSemidef_smul_real hA (inv_nonneg.mpr hε₂.le)).isHermitian.add hB)
    ((posSemidef_smul_real hA (inv_nonneg.mpr hε₁.le)).isHermitian.add hB) hdiff

/-- Unconditional proof of Conjecture 1 (`\label{conj:monotone}`, `dynamics.tex:56-58`): for any
simple graphs `G, H : SimpleGraph V` and `0 < ε₁ ≤ ε₂`,
`(isHermitian_mixedMatrix G H ε₂).signature ≤ (isHermitian_mixedMatrix G H ε₁).signature`. -/
theorem signature_mixedMatrix_antitone
    {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    (isHermitian_mixedMatrix G H ε₂).signature ≤
      (isHermitian_mixedMatrix G H ε₁).signature := by
  have hL := SimpleGraph.posSemidef_lapMatrix ℝ G
  have hA := H.isHermitian_adjMatrix ℝ
  have hmono := signature_psd_pencil_antitone hL hA hε₁ hle
  have h1 := signature_eq_of_matrix_eq (isHermitian_mixedMatrix G H ε₁)
    (hL.isHermitian.add (hA.smul (IsSelfAdjoint.all ε₁))) (mixedMatrix_def G H ε₁)
  have h2 := signature_eq_of_matrix_eq (isHermitian_mixedMatrix G H ε₂)
    (hL.isHermitian.add (hA.smul (IsSelfAdjoint.all ε₂))) (mixedMatrix_def G H ε₂)
  omega

end UnconditionalMonotonicity

section RangeAndTransitionBounds

/-- For any real Hermitian matrix `Q : Matrix V V ℝ`, `hQ.signature ≤ Fintype.card V`. -/
theorem signature_le_card {V : Type*} [Fintype V]
    {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) :
    hQ.signature ≤ Fintype.card V := by
  classical
  have hpart := negEigenCount_add_zeroEigenCount_add_posEigenCount hQ
  rw [signature_eq_posEigenCount_sub_negEigenCount hQ]
  omega

/-- For any simple graphs `G, H : SimpleGraph V` and `ε : ℝ`,
`(isHermitian_mixedMatrix G H ε).signature ≤ Fintype.card V`. -/
theorem signature_mixedMatrix_le_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (ε : ℝ) :
    (isHermitian_mixedMatrix G H ε).signature ≤ Fintype.card V :=
  signature_le_card (isHermitian_mixedMatrix G H ε)

private lemma sum_sub_succ_eq :
    ∀ {m : ℕ} (s : Fin (m + 1) → ℤ),
      (∑ j : Fin m, (s j.castSucc - s j.succ)) = s 0 - s (Fin.last m)
  | 0, s => by
      simp [Fin.last]
  | m + 1, s => by
      rw [Fin.sum_univ_castSucc]
      have ih := sum_sub_succ_eq (fun k : Fin (m + 1) ↦ s k.castSucc)
      have hcast : (∑ j : Fin m, (s j.castSucc.castSucc - s j.succ.castSucc)) =
          ∑ j : Fin m, (s j.castSucc.castSucc - s j.castSucc.succ) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Fin.succ_castSucc]
      rw [hcast] at ih
      simp only [Fin.castSucc_zero] at ih
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      rw [← hlast]
      linarith

/-- Along any antitone sequence `s : Fin (m + 1) → ℤ`, the number of strict decreases
`s j.castSucc ≠ s j.succ` is bounded above by `s 0 - s (Fin.last m)`. -/
theorem card_ne_succ_le_sub_of_antitone
    {m : ℕ} {s : Fin (m + 1) → ℤ} (hs : Antitone s) :
    ((Finset.univ.filter fun j : Fin m ↦ s j.castSucc ≠ s j.succ).card : ℤ) ≤
      s 0 - s (Fin.last m) := by
  have hind : (∑ j : Fin m, if s j.castSucc ≠ s j.succ then (1 : ℤ) else 0) =
      ((Finset.univ.filter fun j : Fin m ↦ s j.castSucc ≠ s j.succ).card : ℤ) := by
    rw [Finset.sum_boole]
  rw [← hind, ← sum_sub_succ_eq s]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hle : s j.succ ≤ s j.castSucc := hs (Fin.castSucc_le_succ j)
  by_cases hne : s j.castSucc ≠ s j.succ
  · simp [hne]; omega
  · simp [hne]; omega

/-- Natural-number version of `card_ne_succ_le_sub_of_antitone`: for any antitone
`s : Fin (m + 1) → ℤ`, the number of transitions is at most `(s 0 - s (Fin.last m)).toNat`. -/
theorem card_ne_succ_le_toNat_sub_of_antitone
    {m : ℕ} {s : Fin (m + 1) → ℤ} (hs : Antitone s) :
    (Finset.univ.filter fun j : Fin m ↦ s j.castSucc ≠ s j.succ).card ≤
      (s 0 - s (Fin.last m)).toNat := by
  have h := card_ne_succ_le_sub_of_antitone hs
  omega

/-- Unconditional transition bound along ANY monotone positive parameter grid (without assuming
`IsUnit` at any grid point): the number of signature changes along `ε : Fin (m + 1) → ℝ` with
`0 < ε 0` and `Monotone ε` is at most `Fintype.card V - (H.isHermitian_adjMatrix ℝ).signature`. -/
theorem signature_transitions_le_of_pos_grid
    {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {m : ℕ} (ε : Fin (m + 1) → ℝ) (hmono : Monotone ε) (hpos : 0 < ε 0) :
    ((Finset.univ.filter fun j : Fin m ↦
        (isHermitian_mixedMatrix G H (ε j.castSucc)).signature ≠
          (isHermitian_mixedMatrix G H (ε j.succ)).signature).card : ℤ) ≤
      (Fintype.card V : ℤ) - (H.isHermitian_adjMatrix ℝ).signature := by
  let s : Fin (m + 1) → ℤ := fun k ↦ (isHermitian_mixedMatrix G H (ε k)).signature
  have hs_anti : Antitone s := fun i j hij ↦
    signature_mixedMatrix_antitone G H (lt_of_lt_of_le hpos (hmono (Fin.zero_le i))) (hmono hij)
  have hcard := card_ne_succ_le_sub_of_antitone hs_anti
  have htop : s 0 ≤ Fintype.card V := signature_mixedMatrix_le_card G H (ε 0)
  have hbot : (H.isHermitian_adjMatrix ℝ).signature ≤ s (Fin.last m) :=
    signature_adjMatrix_le_mixedMatrix G H
      (lt_of_lt_of_le hpos (hmono (Fin.zero_le (Fin.last m))))
  have hbound : ((Finset.univ.filter fun j : Fin m ↦ s j.castSucc ≠ s j.succ).card : ℤ) ≤
      (Fintype.card V : ℤ) - (H.isHermitian_adjMatrix ℝ).signature := by
    omega
  exact hbound

/-- Unconditional form of Eq. `\label{eq:upp_after}` (`dynamics.tex:62`) along any monotone
positive grid (without `IsUnit` or `Conjecture 1`): the number of signature transitions is at most
`n - s(A_H) + dim(ker(A_H))`. -/
theorem signature_transitions_le_upp_after_of_pos_grid
    {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {m : ℕ} (ε : Fin (m + 1) → ℝ) (hmono : Monotone ε) (hpos : 0 < ε 0) :
    ((Finset.univ.filter fun j : Fin m ↦
        (isHermitian_mixedMatrix G H (ε j.castSucc)).signature ≠
          (isHermitian_mixedMatrix G H (ε j.succ)).signature).card : ℤ) ≤
      (Fintype.card V : ℤ) - (H.isHermitian_adjMatrix ℝ).signature +
        (zeroEigenCount (H.isHermitian_adjMatrix ℝ) : ℤ) := by
  have h := signature_transitions_le_of_pos_grid G H ε hmono hpos
  omega

/-- Sharp unconditional `min` transition bound along any strictly increasing positive grid of
regular parameters: at most `min (n - dim(ker(A_H))) (n - s(A_H))` transitions. -/
theorem signature_transitions_le_sharp_min_of_regular_grid
    {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {m : ℕ} (ε : Fin (m + 1) → ℝ) (hmono : StrictMono ε)
    (hpos : ∀ k : Fin (m + 1), 0 < ε k)
    (hreg : ∀ k : Fin (m + 1), IsUnit (mixedMatrix G H (ε k))) :
    ((Finset.univ.filter fun j : Fin m ↦
        (isHermitian_mixedMatrix G H (ε j.castSucc)).signature ≠
          (isHermitian_mixedMatrix G H (ε j.succ)).signature).card : ℤ) ≤
      min ((Fintype.card V - zeroEigenCount (H.isHermitian_adjMatrix ℝ) : ℕ) : ℤ)
        ((Fintype.card V : ℤ) - (H.isHermitian_adjMatrix ℝ).signature) :=
  le_min (Int.ofNat_le.mpr (signature_transitions_le_of_regular_grid G H ε hmono hpos hreg))
    (signature_transitions_le_of_pos_grid G H ε hmono.monotone (hpos 0))

/-- Unconditional Section 3 `min` bound (`dynamics.tex:66`) along any strictly increasing positive
grid of regular parameters: at most `min (n - dim(ker(A_H))) (n - s(A_H) + dim(ker(A_H)))`
transitions. -/
theorem signature_transitions_le_min_of_regular_grid
    {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {m : ℕ} (ε : Fin (m + 1) → ℝ) (hmono : StrictMono ε)
    (hpos : ∀ k : Fin (m + 1), 0 < ε k)
    (hreg : ∀ k : Fin (m + 1), IsUnit (mixedMatrix G H (ε k))) :
    ((Finset.univ.filter fun j : Fin m ↦
        (isHermitian_mixedMatrix G H (ε j.castSucc)).signature ≠
          (isHermitian_mixedMatrix G H (ε j.succ)).signature).card : ℤ) ≤
      min ((Fintype.card V - zeroEigenCount (H.isHermitian_adjMatrix ℝ) : ℕ) : ℤ)
        ((Fintype.card V : ℤ) - (H.isHermitian_adjMatrix ℝ).signature +
          (zeroEigenCount (H.isHermitian_adjMatrix ℝ) : ℤ)) :=
  le_min (Int.ofNat_le.mpr (signature_transitions_le_of_regular_grid G H ε hmono hpos hreg))
    (signature_transitions_le_upp_after_of_pos_grid G H ε hmono.monotone (hpos 0))

end RangeAndTransitionBounds

section SharpnessWitness

private abbrev singWitnessGAdj (i j : Fin 5) : Prop :=
  (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
  (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
  (i = 0 ∧ j = 4) ∨ (i = 4 ∧ j = 0) ∨
  (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
  (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1)

private abbrev singWitnessHAdj (i j : Fin 5) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
  (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
  (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)

private def singWitnessG : SimpleGraph (Fin 5) where
  Adj := singWitnessGAdj
  symm := ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩
  loopless := ⟨fun i ↦ by fin_cases i <;> decide⟩

private def singWitnessH : SimpleGraph (Fin 5) where
  Adj := singWitnessHAdj
  symm := ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩
  loopless := ⟨fun i ↦ by fin_cases i <;> decide⟩

private noncomputable def singWitnessL (ε : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![1, 0, -1, 0, 0],
    ![-1 / 2, 0, -1 / 2, 1, 0],
    ![-1 / 3, -1 / 3, -1 / 3, 0, 1],
    ![(3 * ε - 1) / 2, 1, (3 * ε - 1) / 2, 0, 0],
    ![1 / 2, 0, 1 / 2, 0, 0]]

private noncomputable def singWitnessLInv (ε : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![1 / 2, 0, 0, 0, 1],
    ![0, 0, 0, 1, 1 - 3 * ε],
    ![-1 / 2, 0, 0, 0, 1],
    ![0, 1, 0, 0, 1],
    ![0, 0, 1, 1 / 3, 1 - ε]]

private noncomputable def singWitnessD (ε : ℝ) : Fin 5 → ℝ :=
  ![(2 - ε) / 2, 2, 3, 2 / 3, 6 * ε * (1 - ε)]

private noncomputable def singWitnessHL : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![1, 0, -1, 0, 0],
    ![1 / 2, 1, 1 / 2, 0, 0],
    ![0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1]]

private noncomputable def singWitnessHLInv : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![1 / 2, 1, -1, 0, 0],
    ![0, 0, 1, 0, 0],
    ![-1 / 2, 1, -1, 0, 0],
    ![0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1]]

private noncomputable def singWitnessHD : Fin 5 → ℝ :=
  ![-1 / 2, 2, -2, 0, 0]

private lemma signature_and_rank_of_congr_diagonal
    {V : Type*} [Fintype V] [DecidableEq V]
    {Q L L_inv : Matrix V V ℝ} (hQ : Q.IsHermitian) {d : V → ℝ}
    (hL : L * L_inv = 1) (hfac : Lᵀ * Matrix.diagonal d * L = Q) :
    hQ.signature =
        (∑ i : V, if 0 < d i then (1 : ℤ) else if d i < 0 then -1 else 0) ∧
      Fintype.card V = (Finset.univ.filter fun i : V ↦ d i ≠ 0).card + zeroEigenCount hQ ∧
      ((∃ i : V, d i = 0) → ¬IsUnit Q) := by
  classical
  let P : Matrix V V ℝ := L_invᵀ
  have hPt : P * Lᵀ = 1 := by
    rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
  have hP_det : IsUnit P.det := by
    refine isUnit_iff_exists_inv.mpr ⟨Lᵀ.det, ?_⟩
    rw [← Matrix.det_mul, hPt, Matrix.det_one]
  have hPH_det : IsUnit Pᴴ.det := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose]
    exact hP_det
  have hcongr : P * Q * Pᴴ = Matrix.diagonal d := by
    have hPH : Pᴴ = L_inv := by
      simp [P, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hPH, ← hfac]
    calc
      L_invᵀ * (Lᵀ * Matrix.diagonal d * L) * L_inv
          = (L_invᵀ * Lᵀ) * Matrix.diagonal d * (L * L_inv) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hPt, hL, Matrix.one_mul, Matrix.mul_one]
  have hsig : hQ.signature =
      ∑ i : V, if 0 < d i then (1 : ℤ) else if d i < 0 then -1 else 0 := by
    refine hQ.signature_eq_of_congr_diagonal hP_det ?_
    simpa [RCLike.ofReal_real_eq_id] using hcongr
  have hrank : Q.rank = (Finset.univ.filter fun i : V ↦ d i ≠ 0).card := by
    have hr1 : (Matrix.diagonal d).rank = (P * Q * Pᴴ).rank := by rw [hcongr]
    have hr2 : (P * Q * Pᴴ).rank = Q.rank :=
      (Matrix.rank_mul_eq_left_of_isUnit_det Pᴴ (P * Q) hPH_det).trans
        (Matrix.rank_mul_eq_right_of_isUnit_det P Q hP_det)
    rw [← hr2, ← hr1, Matrix.rank_diagonal, Fintype.card_subtype]
  have hcard := card_eq_rank_add_zeroEigenCount hQ
  rw [hrank] at hcard
  refine ⟨hsig, hcard, ?_⟩
  rintro ⟨i₀, hi₀⟩ hunit
  have hdet0 : Q.det = 0 := by
    rw [← hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀, mul_zero, zero_mul]
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det Q).mp hunit)) hdet0

private lemma singWitnessL_mul_inv (ε : ℝ) :
    singWitnessL ε * singWitnessLInv ε = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;>
    simp [singWitnessL, singWitnessLInv] <;> ring

private lemma singWitnessHL_mul_inv :
    singWitnessHL * singWitnessHLInv = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;>
    simp [singWitnessHL, singWitnessHLInv] <;> norm_num

private lemma singWitnessH_congr [DecidableRel singWitnessH.Adj] :
    singWitnessHLᵀ * Matrix.diagonal singWitnessHD * singWitnessHL =
      singWitnessH.adjMatrix ℝ := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  simp_rw [Matrix.mul_apply, Fin.sum_univ_five, Matrix.transpose_apply, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;>
    simp [singWitnessHL, singWitnessHD, SimpleGraph.adjMatrix, singWitnessH,
      singWitnessHAdj] <;> norm_num

private lemma singWitnessG_congr
    [DecidableRel singWitnessG.Adj] [DecidableRel singWitnessH.Adj] (ε : ℝ) :
    (singWitnessL ε)ᵀ * Matrix.diagonal (singWitnessD ε) * singWitnessL ε =
      mixedMatrix singWitnessG singWitnessH ε := by
  have hf0 : singWitnessG.neighborFinset 0 = {3, 4} := by
    ext b; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    fin_cases b <;> simp [singWitnessG, singWitnessGAdj]
  have hf1 : singWitnessG.neighborFinset 1 = {4} := by
    ext b; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    fin_cases b <;> simp [singWitnessG, singWitnessGAdj]
  have hf2 : singWitnessG.neighborFinset 2 = {3, 4} := by
    ext b; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    fin_cases b <;> simp [singWitnessG, singWitnessGAdj]
  have hf3 : singWitnessG.neighborFinset 3 = {0, 2} := by
    ext b; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    fin_cases b <;> simp [singWitnessG, singWitnessGAdj]
  have hf4 : singWitnessG.neighborFinset 4 = {0, 1, 2} := by
    ext b; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    fin_cases b <;> simp [singWitnessG, singWitnessGAdj]
  have hdeg : ∀ i : Fin 5, singWitnessG.degree i = ![2, 1, 2, 2, 3] i := by
    intro i
    fin_cases i
    · simp [SimpleGraph.degree, hf0]
    · simp [SimpleGraph.degree, hf1]
    · simp [SimpleGraph.degree, hf2]
    · simp [SimpleGraph.degree, hf3]
    · simp [SimpleGraph.degree, hf4]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  simp_rw [Matrix.mul_apply, Fin.sum_univ_five, Matrix.transpose_apply, Matrix.diagonal_apply]
  rw [mixedMatrix_def]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply, hdeg]
  fin_cases i <;> fin_cases j <;>
    simp [singWitnessL, singWitnessD, SimpleGraph.adjMatrix,
      singWitnessG, singWitnessH, singWitnessGAdj, singWitnessHAdj] <;> ring

/-- Sharpness witness for Proposition 4's `IsUnit` hypothesis (`sections/definitions.tex`): on
`Fin 5`, with connected `G` (`5` edges) and `H = K₃ ⊔ K₁ ⊔ K₁`
(`Disjoint G H`, `zeroEigenCount A_H = 2`, `(H.isHermitian_adjMatrix ℝ).signature = -1`), the
strictly increasing positive grid `ε = ![1/2, 1, 3/2, 2, 3]` passes through singular points at
`ε 1 = 1` and `ε 3 = 2` with signatures `![5, 4, 3, 2, 1]`, producing `4` transitions while
`5 - zeroEigenCount A_H = 3 < 4`. -/
theorem prop4_singular_grid_sharpness_witness :
    ∃ (G H : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
      (ε : Fin 5 → ℝ),
      G ≠ ⊥ ∧ H ≠ ⊥ ∧ Disjoint G H ∧ G.Connected ∧
      StrictMono ε ∧ (∀ k : Fin 5, 0 < ε k) ∧
      zeroEigenCount (H.isHermitian_adjMatrix ℝ) = 2 ∧
      (H.isHermitian_adjMatrix ℝ).signature = -1 ∧
      ¬IsUnit (mixedMatrix G H (ε 1)) ∧ ¬IsUnit (mixedMatrix G H (ε 3)) ∧
      (∀ k : Fin 5,
        (isHermitian_mixedMatrix G H (ε k)).signature = (![5, 4, 3, 2, 1] : Fin 5 → ℤ) k) ∧
      Fintype.card (Fin 5) - zeroEigenCount (H.isHermitian_adjMatrix ℝ) <
        (Finset.univ.filter fun j : Fin 4 ↦
          (isHermitian_mixedMatrix G H (ε j.castSucc)).signature ≠
            (isHermitian_mixedMatrix G H (ε j.succ)).signature).card := by
  let G := singWitnessG
  let H := singWitnessH
  let dG : DecidableRel G.Adj := fun i j ↦ inferInstanceAs (Decidable (singWitnessGAdj i j))
  let dH : DecidableRel H.Adj := fun i j ↦ inferInstanceAs (Decidable (singWitnessHAdj i j))
  let ε : Fin 5 → ℝ := ![1 / 2, 1, 3 / 2, 2, 3]
  have hGne : G ≠ ⊥ := fun h ↦ by
    have hadj : G.Adj 0 3 := by simp [G, singWitnessG, singWitnessGAdj]
    rw [h] at hadj; exact hadj
  have hHne : H ≠ ⊥ := fun h ↦ by
    have hadj : H.Adj 0 1 := by simp [H, singWitnessH, singWitnessHAdj]
    rw [h] at hadj; exact hadj
  have hdisj : Disjoint G H := by
    rw [disjoint_iff, SimpleGraph.ext_iff]; funext i j
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, eq_iff_iff, iff_false, not_and]
    intro hg hh
    fin_cases i <;> fin_cases j <;> simp [G, H, singWitnessG, singWitnessH,
      singWitnessGAdj, singWitnessHAdj] at hg hh
  have hconn : G.Connected := by
    have h0 : ∀ v : Fin 5, G.Reachable 0 v := fun v ↦ by
      have h03 : G.Adj 0 3 := by simp [G, singWitnessG, singWitnessGAdj]
      have h32 : G.Adj 3 2 := by simp [G, singWitnessG, singWitnessGAdj]
      have h04 : G.Adj 0 4 := by simp [G, singWitnessG, singWitnessGAdj]
      have h41 : G.Adj 4 1 := by simp [G, singWitnessG, singWitnessGAdj]
      fin_cases v
      · exact SimpleGraph.Reachable.refl 0
      · exact h04.reachable.trans h41.reachable
      · exact h03.reachable.trans h32.reachable
      · exact h03.reachable
      · exact h04.reachable
    exact ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩
  have hmono : StrictMono ε := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [ε]
  have hpos : ∀ k : Fin 5, 0 < ε k := fun k ↦ by
    fin_cases k <;> norm_num [ε]
  have hH_spec := signature_and_rank_of_congr_diagonal (H.isHermitian_adjMatrix ℝ)
    singWitnessHL_mul_inv (@singWitnessH_congr dH)
  have hH_sig : (H.isHermitian_adjMatrix ℝ).signature = -1 := by
    rw [hH_spec.1]
    norm_num [Fin.sum_univ_five, singWitnessHD]
  have hH_zero : zeroEigenCount (H.isHermitian_adjMatrix ℝ) = 2 := by
    have hcard := hH_spec.2.1
    have hfilt : (Finset.univ.filter fun i : Fin 5 ↦ singWitnessHD i ≠ 0).card = 3 := by
      have hset : (Finset.univ.filter fun i : Fin 5 ↦ singWitnessHD i ≠ 0) = {0, 1, 2} := by
        ext i; fin_cases i <;> norm_num [singWitnessHD]
      rw [hset]
      decide
    rw [Fintype.card_fin, hfilt] at hcard
    omega
  have hM_spec : ∀ t : ℝ,
      (isHermitian_mixedMatrix G H t).signature =
          (∑ i : Fin 5, if 0 < singWitnessD t i then (1 : ℤ)
            else if singWitnessD t i < 0 then -1 else 0) ∧
        ((∃ i : Fin 5, singWitnessD t i = 0) → ¬IsUnit (mixedMatrix G H t)) := fun t ↦
    let hr := signature_and_rank_of_congr_diagonal (isHermitian_mixedMatrix G H t)
      (singWitnessL_mul_inv t) (@singWitnessG_congr dG dH t)
    ⟨hr.1, hr.2.2⟩
  have hsing1 : ¬IsUnit (mixedMatrix G H (ε 1)) :=
    (hM_spec (ε 1)).2 ⟨4, by norm_num [ε, singWitnessD]⟩
  have hsing3 : ¬IsUnit (mixedMatrix G H (ε 3)) :=
    (hM_spec (ε 3)).2 ⟨0, by norm_num [ε, singWitnessD]⟩
  have hsigs : ∀ k : Fin 5,
      (isHermitian_mixedMatrix G H (ε k)).signature = (![5, 4, 3, 2, 1] : Fin 5 → ℤ) k := by
    intro k
    rw [(hM_spec (ε k)).1]
    fin_cases k <;> norm_num [ε, Fin.sum_univ_five, singWitnessD]
  have htrans : Fintype.card (Fin 5) - zeroEigenCount (H.isHermitian_adjMatrix ℝ) <
      (Finset.univ.filter fun j : Fin 4 ↦
        (isHermitian_mixedMatrix G H (ε j.castSucc)).signature ≠
          (isHermitian_mixedMatrix G H (ε j.succ)).signature).card := by
    have hall : (Finset.univ.filter fun j : Fin 4 ↦
        (isHermitian_mixedMatrix G H (ε j.castSucc)).signature ≠
          (isHermitian_mixedMatrix G H (ε j.succ)).signature) = Finset.univ := by
      rw [Finset.filter_eq_self]
      intro j _
      fin_cases j <;> simp [hsigs]
    rw [hall, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, hH_zero]
    decide
  exact ⟨G, H, dG, dH, ε, hGne, hHne, hdisj, hconn, hmono, hpos,
    hH_zero, hH_sig, hsing1, hsing3, hsigs, htrans⟩

end SharpnessWitness

end Papers.arxiv_2408_00487
