module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Yue Wu, Cunqing Hua, "DoF Analysis
   for (M, N)-Channels through a Number-Filling Puzzle", arXiv:2402.02189 (v1),
   https://arxiv.org/abs/2402.02189. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02189.Puzzle

import Mathlib.Tactic

/-!
# Symmetric Cyclic-Band Channels, Corollary 1, and Basic IA Comparison

This module formalizes Section III-A (Eq. (14) `\label{eqn:special_case}` and Corollary 1 Eq. (15)),
Section IV ($K = 5, m = 2$ example, Eqs. (16)–(19)), Section V (general precoding index matrix
construction Eqs. (20)–(26) and proof of the Corollary 1 lower bound, plus the $K = 6, m = 4$
example), and Appendix A (basic IA scheme score calculation Eqs. (40)–(47) and comparison) of
`arXiv:2402.02189v1`.

## Main declarations

- `Papers.«arxiv-2402.02189».cyclicBandMatrix`,
  `Papers.«arxiv-2402.02189».cyclicBandMatrixForward`, `Papers.«arxiv-2402.02189».revPerm`
- `Papers.«arxiv-2402.02189».sectionVPrecodingMatrix`,
  `Papers.«arxiv-2402.02189».sectionVPrecodingMatrix_isValid`,
  `Papers.«arxiv-2402.02189».matrixL0Norm_sectionVPrecodingMatrix`,
  `Papers.«arxiv-2402.02189».rowLoad_sectionVPrecodingMatrix`,
  `Papers.«arxiv-2402.02189».puzzleScore_sectionVPrecodingMatrix`
- `Papers.«arxiv-2402.02189».corollary1_sumDoFLb_ge`,
  `Papers.«arxiv-2402.02189».corollary1_sumDoFLb_forward_ge`,
  `Papers.«arxiv-2402.02189».puzzleScore_sectionVPrecodingMatrix_self`,
  `Papers.«arxiv-2402.02189».puzzleScore_sectionVPrecodingMatrix_sub_one`
- `Papers.«arxiv-2402.02189».sectionIV_example_K5_m2`,
  `Papers.«arxiv-2402.02189».sectionV_example_K6_m4`
- `Papers.«arxiv-2402.02189».classicPrecodingMatrix`,
  `Papers.«arxiv-2402.02189».gCount_classicPrecodingMatrix`,
  `Papers.«arxiv-2402.02189».puzzleScore_classicPrecodingMatrix`,
  `Papers.«arxiv-2402.02189».classic_score_le_sectionV_score`
- `Papers.«arxiv-2402.02189».cyclicBandForward_sectionV_not_valid`,
  `Papers.«arxiv-2402.02189».sumDoFLb_strict_gt_cor1_K3_m2`

## Source correspondence

In `conference_isit_sudoku_verlong.tex` (`arXiv:2402.02189v1`):
- Section III-A, `\label{eqn:special_case}` (lines 298–304): `cyclicBandMatrix`,
  `cyclicBandMatrixForward`
- Section III-A, Corollary 1, `\label{cor:dof_lower_bounds}` (lines 306–329):
  `corollary1_sumDoFLb_ge`, `corollary1_sumDoFLb_forward_ge`,
  `puzzleScore_sectionVPrecodingMatrix_self`, `puzzleScore_sectionVPrecodingMatrix_sub_one`
- Section IV (lines 330–375): `sectionIV_example_K5_m2`
- Section V, `\label{eqn:G_step2}`, `\label{eqn:G_step3}`, `\label{eqn:G0}`,
  `\label{eqn:example_M64}`, `\label{eqn:example_M64_G}`, `\label{eqn:T_GN}` (lines 407–495):
  `sectionVPrecodingMatrix`, `sectionVPrecodingMatrix_isValid`,
  `matrixL0Norm_sectionVPrecodingMatrix`, `gCount_sectionVPrecodingMatrix_of_lt`,
  `gCount_sectionVPrecodingMatrix_of_ge`, `rowLoad_sectionVPrecodingMatrix`,
  `puzzleScore_sectionVPrecodingMatrix`, `sectionV_example_K6_m4`
- Appendix A, `\label{eqn:non-zeros_columns}`, `\label{eqn:naive_SDoF}` (lines 640–703):
  `classicPrecodingMatrix`, `gCount_classicPrecodingMatrix`,
  `puzzleScore_classicPrecodingMatrix`, `classic_score_le_sectionV_score`

## Formalization Notes

1. Section III-A Eq. (14) (`\label{eqn:special_case}`, lines 298–304) writes
   $(q - p) \bmod \mathsf{K} < m$, whereas Section IV Eq. (16) (lines 332–341), Section V
   Step 3 Eq. (21) (`\label{eqn:G_step3}`, lines 422–428) and Eq. (23) (`\label{eqn:example_M64}`,
   lines 436–446), and Appendix A Eqs. (40) & (43) (`\label{eqn:non-zeros_columns}`, lines 650–659
   and 682–684) use $(p - q) \bmod \mathsf{K} < m$ (`cyclicBandForward_sectionV_not_valid`).
2. Section III-A Corollary 1 Eq. (15) (`\label{cor:dof_lower_bounds}`, lines 306–311) writes
   $\mathrm{Sum\text{-}DoF}_{\mathrm{Lb}} = \frac{\mathsf{K} m - (\mathsf{K} \bmod m)}{2 m - 1}$
   for the score achieved by the Section V construction; for $\mathsf{K} = 3, m = 2$, the supremum
   $\mathrm{Sum\text{-}DoF}_{\mathrm{Lb}} = \sup_{\mathbf{G} \in \mathcal{G}_{\mathbf{M}}}
   \mathsf{S}(\mathbf{G})$ equals $2 > 5/3$ (`sumDoFLb_strict_gt_cor1_K3_m2`). See
   `Papers/arxiv-2402.02189/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2402_02189

open scoped BigOperators

/-! ### 1. Cyclic-Band Matrices (Section III-A, Section IV, Section V, Appendix A) -/

section CyclicBandMatrices

/-- The backward cyclic-band connectivity/message matrix
$\mathbf{M}[p, q] = \mathbf{N}[p, q] = 1$ if $(p - q) \bmod \mathsf{K} < m$ and $0$ otherwise,
matching Section IV Eq. (16), Section V Eqs. (21) & (23) (`\label{eqn:G_step3}`,
`\label{eqn:example_M64}`), and Appendix A Eqs. (40) & (43) (`\label{eqn:non-zeros_columns}`). -/
def cyclicBandMatrix (K m : ℕ) : Matrix (Fin K) (Fin K) ℕ :=
  Matrix.of fun p q ↦ if (p.1 + K - q.1) % K < m then 1 else 0

/-- The forward cyclic-band connectivity/message matrix
$\mathbf{M}[p, q] = \mathbf{N}[p, q] = 1$ if $(q - p) \bmod \mathsf{K} < m$ and $0$ otherwise,
matching the literal formula in Section III-A Eq. (14) (`\label{eqn:special_case}`,
lines 299–304). -/
def cyclicBandMatrixForward (K m : ℕ) : Matrix (Fin K) (Fin K) ℕ :=
  Matrix.of fun p q ↦ if (q.1 + K - p.1) % K < m then 1 else 0

private lemma cyclicBandMatrix_eq_one_iff {K m : ℕ} (p q : Fin K) :
    cyclicBandMatrix K m p q = 1 ↔ (p.1 + K - q.1) % K < m := by simp [cyclicBandMatrix]

private lemma cyclicBandMatrix_pos_iff {K m : ℕ} (p q : Fin K) :
    0 < cyclicBandMatrix K m p q ↔ (p.1 + K - q.1) % K < m := by
  dsimp [cyclicBandMatrix]; split_ifs <;> omega

/-- `cyclicBandMatrix K m` is a `{0, 1}`-matrix. -/
theorem isZeroOneMatrix_cyclicBandMatrix (K m : ℕ) : IsZeroOneMatrix (cyclicBandMatrix K m) := by
  intro p q; dsimp [cyclicBandMatrix]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- `cyclicBandMatrixForward K m` is a `{0, 1}`-matrix. -/
theorem isZeroOneMatrix_cyclicBandMatrixForward (K m : ℕ) :
    IsZeroOneMatrix (cyclicBandMatrixForward K m) := by
  intro p q; dsimp [cyclicBandMatrixForward]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- The transpose of `cyclicBandMatrix K m` is `cyclicBandMatrixForward K m`. -/
theorem cyclicBandMatrix_transpose (K m : ℕ) :
    (cyclicBandMatrix K m).transpose = cyclicBandMatrixForward K m := by ext p q; rfl

/-- The index-reversal involution $p \mapsto \mathsf{K} - 1 - p$ on `Fin K`. -/
def revPerm (K : ℕ) : Fin K ≃ Fin K :=
  ⟨fun p ↦ ⟨K - 1 - p.1, by omega⟩, fun p ↦ ⟨K - 1 - p.1, by omega⟩,
   fun p ↦ by ext; dsimp; omega, fun p ↦ by ext; dsimp; omega⟩

/-- Conjugating `cyclicBandMatrix K m` by `revPerm K` yields `cyclicBandMatrixForward K m`. -/
theorem cyclicBandMatrixForward_eq_revPerm (K m : ℕ) (p q : Fin K) :
    cyclicBandMatrixForward K m p q = cyclicBandMatrix K m (revPerm K p) (revPerm K q) := by
  have hp : p.1 < K := p.2; have hq : q.1 < K := q.2
  dsimp [cyclicBandMatrixForward, cyclicBandMatrix, revPerm]
  rw [show (K - 1 - p.1) + K - (K - 1 - q.1) = q.1 + K - p.1 by omega]

private lemma cyclicDiff_eq_nat {K a b : ℕ} (ha : a < K) (hb : b < K) :
    (a + K - b) % K = if b ≤ a then a - b else a + K - b := by
  split_ifs with hle
  · rw [show a + K - b = (a - b) + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma cyclicDiff_eq {K : ℕ} (p q : Fin K) :
    (p.1 + K - q.1) % K = if q.1 ≤ p.1 then p.1 - q.1 else p.1 + K - q.1 :=
  cyclicDiff_eq_nat p.2 q.2

private lemma cyclicDiff_involutive {K : ℕ} (p q : Fin K) :
    (p.1 + K - (p.1 + K - q.1) % K) % K = q.1 := by
  have hp : p.1 < K := p.2; have hq : q.1 < K := q.2
  rw [cyclicDiff_eq_nat p.2 (Nat.mod_lt _ (by omega)), cyclicDiff_eq_nat p.2 q.2]
  split_ifs <;> omega

/-- Every row of `cyclicBandMatrix K m` has $\ell_0$-norm equal to $m$ when $m \le K$. -/
theorem rowL0Norm_cyclicBandMatrix {K m : ℕ} (hmK : m ≤ K) (p : Fin K) :
    rowL0Norm (cyclicBandMatrix K m) p = m := by
  have hK : 0 < K := Nat.zero_lt_of_lt p.2; rw [rowL0Norm_def]
  refine (Finset.card_bij (fun q _ ↦ (p.1 + K - q.1) % K) ?_ ?_ ?_).trans (Finset.card_range m)
  · intro q hq; rw [Finset.mem_filter, cyclicBandMatrix_pos_iff] at hq
    exact Finset.mem_range.mpr hq.2
  · intro q₁ _ q₂ _ heq
    have h1 := cyclicDiff_involutive p q₁; have h2 := cyclicDiff_involutive p q₂
    rw [heq] at h1; exact Fin.ext (h1.symm.trans h2)
  · intro d hd; rw [Finset.mem_range] at hd
    let q : Fin K := ⟨(p.1 + K - d) % K, Nat.mod_lt _ hK⟩
    have hinv : (p.1 + K - q.1) % K = d := cyclicDiff_involutive p ⟨d, lt_of_lt_of_le hd hmK⟩
    refine ⟨q, ?_, hinv⟩
    rw [Finset.mem_filter, cyclicBandMatrix_pos_iff, hinv]; exact ⟨Finset.mem_univ q, hd⟩

/-- The matrix $\ell_0$-norm of `cyclicBandMatrix K m` is $K m$ when $m \le K$. -/
theorem matrixL0Norm_cyclicBandMatrix {K m : ℕ} (hmK : m ≤ K) :
    matrixL0Norm (cyclicBandMatrix K m) = K * m := by
  rw [matrixL0Norm_eq_sum_rowL0Norm]; simp [rowL0Norm_cyclicBandMatrix hmK]

end CyclicBandMatrices

/-! ### 2. Section V Precoding Index Matrix Construction and Proof of Corollary 1 -/

section SectionVConstruction

/-- **Section V, Steps 1–3 (Eqs. (20)–(21), `\label{eqn:G_step2}`, `\label{eqn:G_step3}`,
lines 415–428)**: The precoding index matrix $\mathbf{G}$ for `cyclicBandMatrix K m`. -/
def sectionVPrecodingMatrix (K m : ℕ) : Matrix (Fin K) (Fin K) ℕ :=
  Matrix.of fun p q ↦
    if p.1 < (K / m) * m then if cyclicBandMatrix K m p q = 1 then modOne (p.1 + 1) m else 0
    else if p.1 + 1 ≤ q.1 + m ∧ q.1 < p.1 then q.1 + m - p.1 else 0

private lemma le_div_mul_of_le {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K) : m ≤ (K / m) * m :=
  le_mul_of_one_le_left (Nat.zero_le m) ((Nat.le_div_iff_mul_le hm).mpr (by omega))

private lemma mod_le_and_le_of_lt_div_mul {K m a : ℕ} (ha : a < (K / m) * m) :
    a % m ≤ a ∧ a ≤ (K / m) * m - m + a % m := by
  have hdiv : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
  have hmul : m * (a / m) = (a / m) * m := Nat.mul_comm _ _
  have hlt : a / m < K / m := by
    by_contra hge
    have hle : (K / m) * m ≤ (a / m) * m := Nat.mul_le_mul_right m (le_of_not_gt hge); omega
  have hle1 : (a / m + 1) * m ≤ (K / m) * m := Nat.mul_le_mul_right m hlt
  have h2 : (a / m + 1) * m = (a / m) * m + m := Nat.add_one_mul (a / m) m; omega

private lemma add_le_and_sub_le_of_mod_eq {K m a b : ℕ} (hb : b < (K / m) * m)
    (hmod : a % m = b % m) (hab : a < b) : a + m ≤ b ∧ b - a ≤ K - m := by
  have ha_eq : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
  have hb_eq : b = m * (b / m) + b % m := (Nat.div_add_mod b m).symm
  have hlt_div : a / m < b / m := by
    by_contra hge
    have hle : m * (b / m) ≤ m * (a / m) := Nat.mul_le_mul_left m (le_of_not_gt hge); omega
  have h1 : m * (a / m + 1) ≤ m * (b / m) := Nat.mul_le_mul_left m hlt_div
  have h2 : m * (a / m + 1) = m * (a / m) + m := Nat.mul_add_one m (a / m)
  have hb_bound := (mod_le_and_le_of_lt_div_mul hb).2
  have hK : (K / m) * m ≤ K := Nat.div_mul_le_self K m
  have hm_div : m ≤ (K / m) * m := le_mul_of_one_le_left (Nat.zero_le m) (by
    by_contra h0; simp [Nat.eq_zero_of_le_zero (le_of_not_gt h0)] at hb)
  omega

private lemma sectionVPrecodingMatrix_pos_iff {K m : ℕ} (hm : 0 < m) (r q : Fin K) :
    0 < sectionVPrecodingMatrix K m r q ↔
      (r.1 < (K / m) * m ∧ (r.1 + K - q.1) % K < m ∧
        sectionVPrecodingMatrix K m r q = (r.1 % m) + 1) ∨
      ((K / m) * m ≤ r.1 ∧ r.1 + 1 ≤ q.1 + m ∧ q.1 < r.1 ∧
        sectionVPrecodingMatrix K m r q = q.1 + m - r.1) := by
  have hpos_mod : 0 < modOne (r.1 + 1) m := modOne_pos (r.1 + 1) hm
  have hmod_eq : modOne (r.1 + 1) m = (r.1 % m) + 1 := modOne_succ_eq r.1 m hm
  by_cases hr : r.1 < (K / m) * m
  · by_cases hM : cyclicBandMatrix K m r q = 1
    · have hM' : (r.1 + K - q.1) % K < m := (cyclicBandMatrix_eq_one_iff r q).mp hM
      have hval : sectionVPrecodingMatrix K m r q = (r.1 % m) + 1 := by
        dsimp [sectionVPrecodingMatrix]; rw [ite_eq_left hr, ite_eq_left hM, hmod_eq]
      omega
    · have hM' : ¬ (r.1 + K - q.1) % K < m := fun h ↦ hM ((cyclicBandMatrix_eq_one_iff r q).mpr h)
      have hval : sectionVPrecodingMatrix K m r q = 0 := by
        dsimp [sectionVPrecodingMatrix]; rw [ite_eq_left hr, ite_eq_right hM]
      omega
  · by_cases hstep3 : r.1 + 1 ≤ q.1 + m ∧ q.1 < r.1
    · have hval : sectionVPrecodingMatrix K m r q = q.1 + m - r.1 := by
        dsimp [sectionVPrecodingMatrix]; rw [ite_eq_right hr, ite_eq_left hstep3]
      omega
    · have hval : sectionVPrecodingMatrix K m r q = 0 := by
        dsimp [sectionVPrecodingMatrix]; rw [ite_eq_right hr, ite_eq_right hstep3]
      refine ⟨by omega, fun h ↦ ?_⟩
      rcases h with ⟨h1, _⟩ | ⟨_, h2, h3, _⟩ <;> [exact False.elim (hr h1);
        exact False.elim (hstep3 ⟨h2, h3⟩)]

/-- The Section V matrix `sectionVPrecodingMatrix K m` is a valid precoding index matrix for
`cyclicBandMatrix K m` whenever $0 < m \le K$. -/
theorem sectionVPrecodingMatrix_isValid {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K) :
    IsValidPrecodingMatrix (cyclicBandMatrix K m) (sectionVPrecodingMatrix K m) := by
  have hm_div : m ≤ (K / m) * m := le_div_mul_of_le hm hmK
  refine ⟨fun p q hM0 ↦ ?_, fun p p' q hne heq ↦ ?_⟩
  · dsimp [sectionVPrecodingMatrix]; split_ifs with hp hM1 hstep3
    · omega
    · rfl
    · exfalso
      have hlt : (p.1 + K - q.1) % K < m := by rw [cyclicDiff_eq_nat p.2 q.2]; split_ifs <;> omega
      have h1 : cyclicBandMatrix K m p q = 1 := (cyclicBandMatrix_eq_one_iff p q).mpr hlt; omega
    · rfl
  · by_contra hpos
    have hg : 0 < sectionVPrecodingMatrix K m p q := Nat.pos_of_ne_zero hpos
    have hg' : 0 < sectionVPrecodingMatrix K m p' q := heq ▸ hg
    rcases (sectionVPrecodingMatrix_pos_iff hm p q).mp hg with
      ⟨hp1, hp2, hp3⟩ | ⟨hp1, hp2, hp3, hp4⟩
    · rcases (sectionVPrecodingMatrix_pos_iff hm p' q).mp hg' with
        ⟨hp'1, hp'2, hp'3⟩ | ⟨hp'1, hp'2, hp'3, hp'4⟩
      · have hmod : p.1 % m = p'.1 % m := by omega
        rw [cyclicDiff_eq] at hp2 hp'2
        rcases lt_or_gt_of_ne (fun h : p.1 = p'.1 ↦ hne (Fin.ext h)) with hlt | hgt
        · have hbounds := add_le_and_sub_le_of_mod_eq hp'1 hmod hlt; split_ifs at hp2 hp'2 <;> omega
        · have hbounds := add_le_and_sub_le_of_mod_eq hp1 hmod.symm hgt
          split_ifs at hp2 hp'2 <;> omega
      · have heq' : (p.1 % m) + 1 = q.1 + m - p'.1 := by omega
        rw [cyclicDiff_eq] at hp2
        have hbounds := mod_le_and_le_of_lt_div_mul hp1; have hp'K : p'.1 < K := p'.2
        split_ifs at hp2 <;> omega
    · rcases (sectionVPrecodingMatrix_pos_iff hm p' q).mp hg' with
        ⟨hp'1, hp'2, hp'3⟩ | ⟨hp'1, hp'2, hp'3, hp'4⟩
      · have heq' : q.1 + m - p.1 = (p'.1 % m) + 1 := by omega
        rw [cyclicDiff_eq] at hp'2
        have hbounds := mod_le_and_le_of_lt_div_mul hp'1; have hpK : p.1 < K := p.2
        split_ifs at hp'2 <;> omega
      · exact hne (Fin.ext (by omega))

/-- For rows $p < \lfloor K / m \rfloor m$ in the first block, $\|\mathbf{G}[p, :]\|_0 = m$. -/
theorem rowL0Norm_sectionVPrecodingMatrix_of_lt {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K)
    {p : Fin K} (hp : p.1 < (K / m) * m) : rowL0Norm (sectionVPrecodingMatrix K m) p = m := by
  refine (?_ : rowL0Norm (sectionVPrecodingMatrix K m) p =
    rowL0Norm (cyclicBandMatrix K m) p).trans (rowL0Norm_cyclicBandMatrix hmK p)
  rw [rowL0Norm_def, rowL0Norm_def]; congr 1; ext q
  rw [Finset.mem_filter, Finset.mem_filter, cyclicBandMatrix_pos_iff,
    sectionVPrecodingMatrix_pos_iff hm]
  have hval : (p.1 + K - q.1) % K < m → sectionVPrecodingMatrix K m p q = (p.1 % m) + 1 :=
    fun hlt ↦ by
      have h1 : cyclicBandMatrix K m p q = 1 := (cyclicBandMatrix_eq_one_iff p q).mpr hlt
      dsimp [sectionVPrecodingMatrix]; rw [ite_eq_left hp, ite_eq_left h1, modOne_succ_eq p.1 m hm]
  refine ⟨?_, fun ⟨hq, hlt⟩ ↦ ⟨hq, Or.inl ⟨hp, hlt, hval hlt⟩⟩⟩
  rintro ⟨hq, ⟨_, h2, _⟩ | ⟨h1, _⟩⟩ <;> [exact ⟨hq, h2⟩; omega]

/-- For rows $p \ge \lfloor K / m \rfloor m$ in the last $K \bmod m$ rows,
$\|\mathbf{G}[p, :]\|_0 = m - 1$. -/
theorem rowL0Norm_sectionVPrecodingMatrix_of_ge {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K)
    {p : Fin K} (hp : (K / m) * m ≤ p.1) : rowL0Norm (sectionVPrecodingMatrix K m) p = m - 1 := by
  have hm_div : m ≤ (K / m) * m := le_div_mul_of_le hm hmK
  have hnot : ¬ p.1 < (K / m) * m := not_lt.mpr hp
  rw [rowL0Norm_def, ← Finset.card_range (m - 1)]
  refine Finset.card_bij (fun q _ ↦ q.1 + m - (p.1 + 1)) ?_ ?_ ?_
  · intro q hq; rw [Finset.mem_range]
    rw [Finset.mem_filter, sectionVPrecodingMatrix_pos_iff hm] at hq
    rcases hq.2 with ⟨h1, _⟩ | ⟨_, h2, h3, _⟩ <;> omega
  · intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_filter, sectionVPrecodingMatrix_pos_iff hm] at hq₁ hq₂
    rcases hq₁.2 with ⟨h1, _⟩ | ⟨_, h2, h3, _⟩ <;>
    rcases hq₂.2 with ⟨h1', _⟩ | ⟨_, h2', h3', _⟩ <;> (ext; omega)
  · intro i hi; rw [Finset.mem_range] at hi; have hpK : p.1 < K := p.2
    let q : Fin K := ⟨p.1 + 1 - m + i, by omega⟩
    refine ⟨q, ?_, by dsimp [q]; omega⟩
    rw [Finset.mem_filter, sectionVPrecodingMatrix_pos_iff hm]
    refine ⟨Finset.mem_univ q, Or.inr ⟨hp, by dsimp [q]; omega, by dsimp [q]; omega, ?_⟩⟩
    have hstep3 : p.1 + 1 ≤ q.1 + m ∧ q.1 < p.1 := by dsimp [q]; omega
    dsimp [sectionVPrecodingMatrix]; rw [ite_eq_right hnot, ite_eq_left hstep3]

/-- **Section V (`\label{eqn:G0}`, line 431)**: The total number of non-zero entries in
`sectionVPrecodingMatrix K m` is $\|\mathbf{G}\|_0 = K m - (K \bmod m)$. -/
theorem matrixL0Norm_sectionVPrecodingMatrix {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K) :
    matrixL0Norm (sectionVPrecodingMatrix K m) = K * m - K % m := by
  rw [matrixL0Norm_eq_sum_rowL0Norm]
  have hcongr : ∀ p : Fin K, rowL0Norm (sectionVPrecodingMatrix K m) p =
      if p.1 < (K / m) * m then m else m - 1 := fun p ↦ by
    split_ifs with hp <;> [exact rowL0Norm_sectionVPrecodingMatrix_of_lt hm hmK hp;
      exact rowL0Norm_sectionVPrecodingMatrix_of_ge hm hmK (not_lt.mp hp)]
  simp_rw [hcongr, Fin.sum_univ_eq_sum_range (fun i ↦ if i < (K / m) * m then m else m - 1)]
  have hK_eq : K = (K / m) * m + K % m := (Nat.div_add_mod' K m).symm
  rw [show Finset.range K = Finset.range ((K / m) * m + K % m) by rw [← hK_eq],
    Finset.sum_range_add, Finset.sum_ite_of_true (fun x hx ↦ Finset.mem_range.mp hx),
    Finset.sum_ite_of_false (fun x _ ↦ by omega)]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  calc
    (K / m) * m * m + (K % m) * (m - 1)
      = (K / m) * m * m + ((K % m) * m - K % m) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    _ = ((K / m) * m + K % m) * m - K % m := by
        rw [Nat.add_mul, Nat.add_sub_assoc (Nat.le_mul_of_pos_right _ hm)]
    _ = K * m - K % m := by rw [← hK_eq]

private lemma sectionVPrecodingMatrix_le_m {K m : ℕ} (hm : 0 < m) (p q : Fin K) :
    sectionVPrecodingMatrix K m p q ≤ m := by
  dsimp [sectionVPrecodingMatrix]
  split_ifs with hp hM hstep3 <;> [exact modOne_le (p.1 + 1) hm; exact Nat.zero_le m; omega;
    exact Nat.zero_le m]

/-- For rows $p < \lfloor K / m \rfloor m$ in the first block, the distinct positive symbols in
$\mathbf{G}^{(p)}$ are $\{1, \dots, m\} \setminus \{(p + 1) \;\mathsf{mod}_1\; m\}$. -/
theorem submatrixSymbols_sectionVPrecodingMatrix_of_lt {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K)
    {p : Fin K} (hp : p.1 < (K / m) * m) :
    submatrixSymbols (cyclicBandMatrix K m) (sectionVPrecodingMatrix K m) p =
      (Finset.Icc 1 m).erase (modOne (p.1 + 1) m) := by
  have hm_div : m ≤ (K / m) * m := le_div_mul_of_le hm hmK
  have hvalid := sectionVPrecodingMatrix_isValid hm hmK
  ext g; rw [mem_submatrixSymbols_iff, Finset.mem_erase, Finset.mem_Icc]
  constructor
  · rintro ⟨hg0, p', hp', q, hNq, hGpq⟩
    refine ⟨fun hgeq ↦ hp' ?_, hg0, hGpq ▸ sectionVPrecodingMatrix_le_m hm p' q⟩
    have hGpp : sectionVPrecodingMatrix K m p q = g := by
      dsimp [sectionVPrecodingMatrix]; rw [ite_eq_left hp, ite_eq_left hNq, hgeq]
    exact hvalid.eq_of_pos_of_eq (hGpq ▸ hg0) (hGpq.trans hGpp.symm)
  · rintro ⟨hne, hg1, hgm⟩; refine ⟨by omega, ?_⟩
    have hne_mod : g - 1 ≠ p.1 % m := by
      intro h; apply hne; rw [modOne_succ_eq p.1 m hm]; omega
    have hbounds := mod_le_and_le_of_lt_div_mul hp
    have hp_decomp : p.1 = (p.1 / m) * m + p.1 % m := by rw [Nat.mul_comm, Nat.div_add_mod]
    have hp'_lt_div : (p.1 / m) * m + (g - 1) < (K / m) * m := by omega
    let p' : Fin K :=
      ⟨(p.1 / m) * m + (g - 1), lt_of_lt_of_le hp'_lt_div (Nat.div_mul_le_self K m)⟩
    have hp'_val : p'.1 = (p.1 / m) * m + (g - 1) := rfl
    have hp'ne : p' ≠ p := fun h ↦ by have hval : p'.1 = p.1 := congrArg Fin.val h; omega
    have hmod_lt : p.1 % m < m := Nat.mod_lt p.1 hm
    have hp'_lt : (p'.1 < p.1 ∧ p.1 < p'.1 + m) ∨ (p.1 < p'.1 ∧ p'.1 < p.1 + m) := by
      rw [hp'_val]; omega
    have hp'_mod : modOne (p'.1 + 1) m = g := by
      rw [modOne_succ_eq p'.1 m hm, hp'_val, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]; omega
    rcases hp'_lt with ⟨hlt1, hlt2⟩ | ⟨hgt1, hgt2⟩
    · refine ⟨p', hp'ne, p', ?_, ?_⟩
      · rw [cyclicBandMatrix_eq_one_iff, cyclicDiff_eq]; split_ifs <;> omega
      · have hdiag : cyclicBandMatrix K m p' p' = 1 := by
          rw [cyclicBandMatrix_eq_one_iff]; simp [hm]
        dsimp [sectionVPrecodingMatrix]
        rw [ite_eq_left hp'_lt_div, ite_eq_left hdiag, hp'_mod]
    · refine ⟨p', hp'ne, p, by rw [cyclicBandMatrix_eq_one_iff]; simp [hm], ?_⟩
      have hband : cyclicBandMatrix K m p' p = 1 := by
        rw [cyclicBandMatrix_eq_one_iff, cyclicDiff_eq]; split_ifs <;> omega
      dsimp [sectionVPrecodingMatrix]; rw [ite_eq_left hp'_lt_div, ite_eq_left hband, hp'_mod]

/-- For rows $p < \lfloor K / m \rfloor m$ in the first block, $g^{(p)} = m - 1$. -/
theorem gCount_sectionVPrecodingMatrix_of_lt {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K)
    {p : Fin K} (hp : p.1 < (K / m) * m) :
    gCount (cyclicBandMatrix K m) (sectionVPrecodingMatrix K m) p = m - 1 := by
  rw [gCount_def, submatrixSymbols_sectionVPrecodingMatrix_of_lt hm hmK hp]
  have hmem : modOne (p.1 + 1) m ∈ Finset.Icc 1 m :=
    Finset.mem_Icc.mpr ⟨modOne_pos (p.1 + 1) hm, modOne_le (p.1 + 1) hm⟩
  rw [Finset.card_erase_of_mem hmem, Nat.card_Icc]; omega

/-- For rows $p \ge \lfloor K / m \rfloor m$ in the last $K \bmod m$ rows, the distinct positive
symbols in $\mathbf{G}^{(p)}$ are all of $\{1, \dots, m\}$. -/
theorem submatrixSymbols_sectionVPrecodingMatrix_of_ge {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K)
    {p : Fin K} (hp : (K / m) * m ≤ p.1) :
    submatrixSymbols (cyclicBandMatrix K m) (sectionVPrecodingMatrix K m) p = Finset.Icc 1 m := by
  have hm_div : m ≤ (K / m) * m := le_div_mul_of_le hm hmK
  have hK_eq : (K / m) * m + K % m = K := Nat.div_add_mod' K m
  have hmod_lt : K % m < m := Nat.mod_lt K hm; have hpK : p.1 < K := p.2
  ext g; rw [mem_submatrixSymbols_iff, Finset.mem_Icc]
  refine ⟨fun ⟨hg0, p', _, q, _, hGpq⟩ ↦ ⟨hg0, hGpq ▸ sectionVPrecodingMatrix_le_m hm p' q⟩, ?_⟩
  rintro ⟨hg1, hgm⟩; refine ⟨by omega, ?_⟩
  by_cases hle : g - 1 ≤ p.1 - (K / m) * m
  · let p' : Fin K := ⟨g - 1, by omega⟩
    have hp'_lt : p'.1 < (K / m) * m := by dsimp [p']; omega
    have hp'ne : p' ≠ p := fun h ↦ by
      have hval : p'.1 = p.1 := congrArg Fin.val h; dsimp [p'] at hval; omega
    refine ⟨p', hp'ne, p, by rw [cyclicBandMatrix_eq_one_iff]; simp [hm], ?_⟩
    have hband : cyclicBandMatrix K m p' p = 1 := by
      rw [cyclicBandMatrix_eq_one_iff, cyclicDiff_eq]; dsimp [p']; split_ifs <;> omega
    dsimp [sectionVPrecodingMatrix]
    rw [ite_eq_left hp'_lt, ite_eq_left hband, modOne_succ_eq p'.1 m hm]
    dsimp [p']; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · let p' : Fin K := ⟨(K / m) * m - m + (g - 1), by omega⟩
    have hp'_lt : p'.1 < (K / m) * m := by dsimp [p']; omega
    have hp'ne : p' ≠ p := fun h ↦ by
      have hval : p'.1 = p.1 := congrArg Fin.val h; dsimp [p'] at hval; omega
    refine ⟨p', hp'ne, p', ?_, ?_⟩
    · rw [cyclicBandMatrix_eq_one_iff, cyclicDiff_eq]; dsimp [p']; split_ifs <;> omega
    · have hdiag : cyclicBandMatrix K m p' p' = 1 := by rw [cyclicBandMatrix_eq_one_iff]; simp [hm]
      dsimp [sectionVPrecodingMatrix]
      rw [ite_eq_left hp'_lt, ite_eq_left hdiag, modOne_succ_eq p'.1 m hm]
      have hmul : (K / m) * m - m + (g - 1) = (K / m - 1) * m + (g - 1) := by rw [Nat.sub_one_mul]
      dsimp [p']; rw [hmul, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega

/-- For rows $p \ge \lfloor K / m \rfloor m$ in the last $K \bmod m$ rows, $g^{(p)} = m$. -/
theorem gCount_sectionVPrecodingMatrix_of_ge {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K)
    {p : Fin K} (hp : (K / m) * m ≤ p.1) :
    gCount (cyclicBandMatrix K m) (sectionVPrecodingMatrix K m) p = m := by
  rw [gCount_def, submatrixSymbols_sectionVPrecodingMatrix_of_ge hm hmK hp, Nat.card_Icc]; omega

/-- **Section V (`\label{eqn:T_GN}`, line 493)**: Every receiver $p \in [K]$ has constant row load
$\|\mathbf{G}[p, :]\|_0 + g^{(p)} = 2 m - 1$ under `sectionVPrecodingMatrix K m`. -/
theorem rowLoad_sectionVPrecodingMatrix {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K) (p : Fin K) :
    rowLoad (cyclicBandMatrix K m) (sectionVPrecodingMatrix K m) p = 2 * m - 1 := by
  rw [rowLoad_def]
  by_cases hp : p.1 < (K / m) * m
  · rw [rowL0Norm_sectionVPrecodingMatrix_of_lt hm hmK hp,
      gCount_sectionVPrecodingMatrix_of_lt hm hmK hp]; omega
  · rw [rowL0Norm_sectionVPrecodingMatrix_of_ge hm hmK (not_lt.mp hp),
      gCount_sectionVPrecodingMatrix_of_ge hm hmK (not_lt.mp hp)]; omega

/-- The maximum row load of `sectionVPrecodingMatrix K m` under `cyclicBandMatrix K m` is
$2 m - 1$. -/
theorem maxRowLoad_sectionVPrecodingMatrix {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K) :
    maxRowLoad (cyclicBandMatrix K m) (sectionVPrecodingMatrix K m) = 2 * m - 1 :=
  maxRowLoad_eq_of_forall_eq (lt_of_lt_of_le hm hmK) (rowLoad_sectionVPrecodingMatrix hm hmK)

/-- The puzzle score of `sectionVPrecodingMatrix K m` under `cyclicBandMatrix K m` is
$\frac{K m - (K \bmod m)}{2 m - 1}$. -/
theorem puzzleScore_sectionVPrecodingMatrix {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K) :
    puzzleScore (cyclicBandMatrix K m) (sectionVPrecodingMatrix K m) =
      ((K * m - K % m : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ) := by
  rw [puzzleScore_def, matrixL0Norm_sectionVPrecodingMatrix hm hmK,
    maxRowLoad_sectionVPrecodingMatrix hm hmK]

/-- **Corollary 1 (`\label{cor:dof_lower_bounds}`)**: For the symmetric cyclic-band network
`cyclicBandMatrix K m` with $0 < m \le K$,
$\mathrm{Sum\text{-}DoF}_{\mathrm{Lb}} \ge \frac{K m - (K \bmod m)}{2 m - 1}$. -/
theorem corollary1_sumDoFLb_ge {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K) :
    ((K * m - K % m : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ) ≤
      sumDoFLb (cyclicBandMatrix K m) (cyclicBandMatrix K m) :=
  puzzleScore_sectionVPrecodingMatrix hm hmK ▸
    puzzleScore_le_sumDoFLb (sectionVPrecodingMatrix_isValid hm hmK)

private lemma isValidPrecodingMatrix_reindex {K : ℕ} (e : Fin K ≃ Fin K)
    (M G : Matrix (Fin K) (Fin K) ℕ) (hG : IsValidPrecodingMatrix M G) :
    IsValidPrecodingMatrix (Matrix.of fun p q ↦ M (e p) (e q))
      (Matrix.of fun p q ↦ G (e p) (e q)) :=
  ⟨fun p q h0 ↦ hG.1 (e p) (e q) h0,
   fun p p' q hne heq ↦ hG.2 (e p) (e p') (e q) (fun h ↦ hne (e.injective h)) heq⟩

private lemma rowL0Norm_reindex {K : ℕ} (e : Fin K ≃ Fin K)
    (G : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) :
    rowL0Norm (Matrix.of fun p q ↦ G (e p) (e q)) p = rowL0Norm G (e p) := by
  rw [rowL0Norm_def, rowL0Norm_def]
  refine Finset.card_bij (fun q _ ↦ e q) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro q hq; rw [Finset.mem_filter] at hq ⊢; exact ⟨Finset.mem_univ (e q), hq.2⟩
  · intro q hq; rw [Finset.mem_filter] at hq
    refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
    rw [Finset.mem_filter]; simpa [e.apply_symm_apply] using hq.2

private lemma matrixL0Norm_reindex {K : ℕ} (e : Fin K ≃ Fin K) (G : Matrix (Fin K) (Fin K) ℕ) :
    matrixL0Norm (Matrix.of fun p q ↦ G (e p) (e q)) = matrixL0Norm G := by
  rw [matrixL0Norm_eq_sum_rowL0Norm, matrixL0Norm_eq_sum_rowL0Norm]
  simp_rw [rowL0Norm_reindex]; exact Equiv.sum_comp e (fun p ↦ rowL0Norm G p)

private lemma submatrixSymbols_reindex {K : ℕ} (e : Fin K ≃ Fin K)
    (N G : Matrix (Fin K) (Fin K) ℕ) (p : Fin K) :
    submatrixSymbols (Matrix.of fun p q ↦ N (e p) (e q))
      (Matrix.of fun p q ↦ G (e p) (e q)) p = submatrixSymbols N G (e p) := by
  ext g; simp only [mem_submatrixSymbols_iff, Matrix.of_apply]
  refine and_congr_right fun _ ↦
    ⟨fun ⟨p', hp', q, hNq, hG⟩ ↦ ⟨e p', fun h ↦ hp' (e.injective h), e q, hNq, hG⟩,
     fun ⟨p', hp', q, hNq, hG⟩ ↦ ⟨e.symm p', fun h ↦ hp' (by simpa using congrArg e h),
       e.symm q, by simpa using hNq, by simpa using hG⟩⟩

private lemma maxRowLoad_reindex {K : ℕ} (e : Fin K ≃ Fin K) (N G : Matrix (Fin K) (Fin K) ℕ) :
    maxRowLoad (Matrix.of fun p q ↦ N (e p) (e q))
      (Matrix.of fun p q ↦ G (e p) (e q)) = maxRowLoad N G := by
  have hload : ∀ p : Fin K, rowLoad (Matrix.of fun p q ↦ N (e p) (e q))
      (Matrix.of fun p q ↦ G (e p) (e q)) p = rowLoad N G (e p) := fun p ↦ by
    simp [rowLoad_def, rowL0Norm_reindex, gCount_def, submatrixSymbols_reindex]
  rw [maxRowLoad_def, maxRowLoad_def]
  refine le_antisymm (Finset.sup_le fun p _ ↦ ?_) (Finset.sup_le fun p _ ↦ ?_)
  · rw [hload p]; exact Finset.le_sup (f := fun r ↦ rowLoad N G r) (Finset.mem_univ (e p))
  · have h := Finset.le_sup (f := fun r ↦ rowLoad (Matrix.of fun p q ↦ N (e p) (e q))
      (Matrix.of fun p q ↦ G (e p) (e q)) r) (Finset.mem_univ (e.symm p))
    rwa [hload (e.symm p), e.apply_symm_apply] at h

/-- **Corollary 1 for `cyclicBandMatrixForward` (`\label{cor:dof_lower_bounds}`)**: By index
reversal `revPerm K`, the forward cyclic-band matrix `cyclicBandMatrixForward K m` of
`\label{eqn:special_case}` (lines 299–304) also satisfies
$\mathrm{Sum\text{-}DoF}_{\mathrm{Lb}} \ge \frac{K m - (K \bmod m)}{2 m - 1}$. -/
theorem corollary1_sumDoFLb_forward_ge {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K) :
    ((K * m - K % m : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ) ≤
      sumDoFLb (cyclicBandMatrixForward K m) (cyclicBandMatrixForward K m) := by
  let e := revPerm K
  have hM : cyclicBandMatrixForward K m =
      Matrix.of (fun p q ↦ cyclicBandMatrix K m (e p) (e q)) := by
    ext p q; exact cyclicBandMatrixForward_eq_revPerm K m p q
  let G' : Matrix (Fin K) (Fin K) ℕ := Matrix.of fun p q ↦ sectionVPrecodingMatrix K m (e p) (e q)
  have hvalid' : IsValidPrecodingMatrix (cyclicBandMatrixForward K m) G' := by
    rw [hM]; exact isValidPrecodingMatrix_reindex e (cyclicBandMatrix K m)
      (sectionVPrecodingMatrix K m) (sectionVPrecodingMatrix_isValid hm hmK)
  have hscore' : puzzleScore (cyclicBandMatrixForward K m) G' =
      puzzleScore (cyclicBandMatrix K m) (sectionVPrecodingMatrix K m) := by
    rw [hM, puzzleScore_def, puzzleScore_def, matrixL0Norm_reindex, maxRowLoad_reindex]
  rw [← puzzleScore_sectionVPrecodingMatrix hm hmK, ← hscore']
  exact puzzleScore_le_sumDoFLb hvalid'

/-- **Special case $m = K$ (Section III-A, line 326)**: When $m = K$ (full X-channel),
`sectionVPrecodingMatrix K K` achieves $\mathsf{S} = \frac{K^2}{2 K - 1}$. -/
theorem puzzleScore_sectionVPrecodingMatrix_self {K : ℕ} (hK : 0 < K) :
    puzzleScore (cyclicBandMatrix K K) (sectionVPrecodingMatrix K K) =
      ((K * K : ℕ) : ℝ) / ((2 * K - 1 : ℕ) : ℝ) := by
  rw [puzzleScore_sectionVPrecodingMatrix hK le_rfl, Nat.mod_self, Nat.sub_zero]

/-- **Special case $m = K - 1$ (Section III-A, line 328)**: When $m = K - 1$ ($K \ge 3$, partially
connected X-channel), `sectionVPrecodingMatrix K (K - 1)` achieves
$\mathsf{S} = \frac{K (K - 1) - 1}{2 K - 3}$. -/
theorem puzzleScore_sectionVPrecodingMatrix_sub_one {K : ℕ} (hK : 3 ≤ K) :
    puzzleScore (cyclicBandMatrix K (K - 1)) (sectionVPrecodingMatrix K (K - 1)) =
      ((K * (K - 1) - 1 : ℕ) : ℝ) / ((2 * K - 3 : ℕ) : ℝ) := by
  rw [puzzleScore_sectionVPrecodingMatrix (by omega) (by omega),
    Nat.mod_eq_sub_mod (by omega), show K - (K - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega),
    show 2 * (K - 1) - 1 = 2 * K - 3 by omega]

end SectionVConstruction

/-! ### 3. Worked Examples: Section IV ($K = 5, m = 2$) and Section V ($K = 6, m = 4$) -/

section WorkedExamples

/-- **Section IV Example ($K = 5, m = 2$, lines 330–375)**:
`sectionVPrecodingMatrix 5 2` is valid for `cyclicBandMatrix 5 2` with $\|\mathbf{G}\|_0 = 9$,
constant row load $3$, and score $\mathsf{S} = 3 \le \mathrm{Sum\text{-}DoF}_{\mathrm{Lb}}$. -/
theorem sectionIV_example_K5_m2 :
    IsValidPrecodingMatrix (cyclicBandMatrix 5 2) (sectionVPrecodingMatrix 5 2) ∧
      matrixL0Norm (sectionVPrecodingMatrix 5 2) = 9 ∧
      (∀ p : Fin 5, rowLoad (cyclicBandMatrix 5 2) (sectionVPrecodingMatrix 5 2) p = 3) ∧
      maxRowLoad (cyclicBandMatrix 5 2) (sectionVPrecodingMatrix 5 2) = 3 ∧
      puzzleScore (cyclicBandMatrix 5 2) (sectionVPrecodingMatrix 5 2) = 3 ∧
      (3 : ℝ) ≤ sumDoFLb (cyclicBandMatrix 5 2) (cyclicBandMatrix 5 2) := by
  have hsc : puzzleScore (cyclicBandMatrix 5 2) (sectionVPrecodingMatrix 5 2) = 3 := by
    rw [puzzleScore_sectionVPrecodingMatrix (by decide) (by decide)]; norm_num
  exact ⟨by decide, by decide, by decide, by decide, hsc, hsc ▸ puzzleScore_le_sumDoFLb (by decide)⟩

/-- **Section V Example ($K = 6, m = 4$, `\label{eqn:example_M64}`, `\label{eqn:example_M64_G}`,
lines 435–489)**:
`sectionVPrecodingMatrix 6 4` is valid for `cyclicBandMatrix 6 4` with $\|\mathbf{G}\|_0 = 22$,
constant row load $7$, and score $\mathsf{S} = 22 / 7 \le \mathrm{Sum\text{-}DoF}_{\mathrm{Lb}}$. -/
theorem sectionV_example_K6_m4 :
    IsValidPrecodingMatrix (cyclicBandMatrix 6 4) (sectionVPrecodingMatrix 6 4) ∧
      matrixL0Norm (sectionVPrecodingMatrix 6 4) = 22 ∧
      (∀ p : Fin 6, rowLoad (cyclicBandMatrix 6 4) (sectionVPrecodingMatrix 6 4) p = 7) ∧
      maxRowLoad (cyclicBandMatrix 6 4) (sectionVPrecodingMatrix 6 4) = 7 ∧
      puzzleScore (cyclicBandMatrix 6 4) (sectionVPrecodingMatrix 6 4) = 22 / 7 ∧
      (22 / 7 : ℝ) ≤ sumDoFLb (cyclicBandMatrix 6 4) (cyclicBandMatrix 6 4) := by
  have hsc : puzzleScore (cyclicBandMatrix 6 4) (sectionVPrecodingMatrix 6 4) = 22 / 7 := by
    rw [puzzleScore_sectionVPrecodingMatrix (by decide) (by decide)]; norm_num
  exact ⟨by decide, by decide, by decide, by decide, hsc, hsc ▸ puzzleScore_le_sumDoFLb (by decide)⟩

end WorkedExamples

/-! ### 4. Appendix A: Basic IA Scheme Calculation and Comparison -/

section AppendixAComparison

/-- **Appendix A (lines 641–648)**: The precoding index matrix of the basic IA scheme, assigning
$p + 1$ to every active entry $\mathbf{M}[p, q] = 1$ and $0$ otherwise. -/
def classicPrecodingMatrix {K : ℕ} (M : Matrix (Fin K) (Fin K) ℕ) : Matrix (Fin K) (Fin K) ℕ :=
  Matrix.of fun p q ↦ if M p q = 1 then p.1 + 1 else 0

/-- `classicPrecodingMatrix M` is a valid precoding index matrix for any message matrix `M`. -/
theorem classicPrecodingMatrix_isValid {K : ℕ} (M : Matrix (Fin K) (Fin K) ℕ) :
    IsValidPrecodingMatrix M (classicPrecodingMatrix M) := by
  refine ⟨fun p q h0 ↦ ?_, fun p p' q hne heq ↦ ?_⟩
  · dsimp [classicPrecodingMatrix]; rw [ite_eq_right (by omega)]
  · dsimp [classicPrecodingMatrix] at heq ⊢
    have hval : p.1 ≠ p'.1 := fun h ↦ hne (Fin.ext h)
    split_ifs at heq ⊢ <;> omega

/-- For any `{0, 1}`-matrix `M`, `classicPrecodingMatrix M` has the same row $\ell_0$-norms as
`M`. -/
theorem rowL0Norm_classicPrecodingMatrix {K : ℕ} {M : Matrix (Fin K) (Fin K) ℕ}
    (hM : IsZeroOneMatrix M) (p : Fin K) :
    rowL0Norm (classicPrecodingMatrix M) p = rowL0Norm M p := by
  rw [rowL0Norm_def, rowL0Norm_def]; congr 1; ext q; rw [Finset.mem_filter, Finset.mem_filter]
  rcases hM p q with h0 | h1 <;> [simp [classicPrecodingMatrix, h0];
    simp [classicPrecodingMatrix, h1]]

/-- For any `{0, 1}`-matrix `M`, `classicPrecodingMatrix M` has the same matrix $\ell_0$-norm as
`M`. -/
theorem matrixL0Norm_classicPrecodingMatrix {K : ℕ} {M : Matrix (Fin K) (Fin K) ℕ}
    (hM : IsZeroOneMatrix M) : matrixL0Norm (classicPrecodingMatrix M) = matrixL0Norm M := by
  rw [matrixL0Norm_eq_sum_rowL0Norm, matrixL0Norm_eq_sum_rowL0Norm]
  simp_rw [rowL0Norm_classicPrecodingMatrix hM]

private lemma cyclicDiff_sub_eq {K : ℕ} (p p' q : Fin K) :
    (p'.1 + K - q.1) % K = ((p.1 + K - q.1) % K + K - (p.1 + K - p'.1) % K) % K := by
  have hp : p.1 < K := p.2; have hp' : p'.1 < K := p'.2; have hq : q.1 < K := q.2
  rw [cyclicDiff_eq_nat p'.2 q.2,
    cyclicDiff_eq_nat (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
    cyclicDiff_eq_nat p.2 q.2, cyclicDiff_eq_nat p.2 p'.2]; split_ifs <;> omega

private lemma exists_shared_col_iff {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K)
    {p p' : Fin K} (hne : p' ≠ p) :
    (∃ q : Fin K, cyclicBandMatrix K m p q = 1 ∧ cyclicBandMatrix K m p' q = 1) ↔
      ((p.1 + K - p'.1) % K < m ∨ K < (p.1 + K - p'.1) % K + m) := by
  have hK : 0 < K := Nat.zero_lt_of_lt p.2; set Δ := (p.1 + K - p'.1) % K
  have hΔ_lt : Δ < K := Nat.mod_lt _ hK
  have hΔ_pos : 0 < Δ := by
    have hdiff := cyclicDiff_eq p p'; have hval : p'.1 ≠ p.1 := fun h ↦ hne (Fin.ext h)
    have hp : p.1 < K := p.2; have hp' : p'.1 < K := p'.2
    change 0 < (p.1 + K - p'.1) % K; rw [hdiff]; split_ifs <;> omega
  constructor
  · rintro ⟨q, hq, hq'⟩; rw [cyclicBandMatrix_eq_one_iff] at hq hq'
    rw [cyclicDiff_sub_eq p p' q, cyclicDiff_eq_nat (lt_of_lt_of_le hq hmK) hΔ_lt] at hq'
    split_ifs at hq' <;> omega
  · rintro (h1 | h2)
    · let q : Fin K := ⟨(p.1 + K - Δ) % K, Nat.mod_lt _ hK⟩
      have hinv : (p.1 + K - q.1) % K = Δ := cyclicDiff_involutive p ⟨Δ, hΔ_lt⟩
      refine ⟨q, (cyclicBandMatrix_eq_one_iff p q).mpr (hinv ▸ h1), ?_⟩
      rw [cyclicBandMatrix_eq_one_iff, cyclicDiff_sub_eq p p' q, hinv]
      change (Δ + K - Δ) % K < m; simp [hm]
    · refine ⟨p, by rw [cyclicBandMatrix_eq_one_iff]; simp [hm], ?_⟩
      rw [cyclicBandMatrix_eq_one_iff, cyclicDiff_sub_eq p p' p]
      have h0 : (p.1 + K - p.1) % K = 0 := by simp
      rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega

/-- **Appendix A (line 685)**: Under `classicPrecodingMatrix (cyclicBandMatrix K m)`, every
receiver $p \in [K]$ sees $g^{(p)} = \min(K - 1, 2 m - 2)$ distinct interference symbols. -/
theorem gCount_classicPrecodingMatrix {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K) (p : Fin K) :
    gCount (cyclicBandMatrix K m) (classicPrecodingMatrix (cyclicBandMatrix K m)) p =
      min (K - 1) (2 * m - 2) := by
  have hK : 0 < K := Nat.zero_lt_of_lt p.2; rw [gCount_def]
  let S : Finset ℕ := (Finset.Icc 1 (K - 1)).filter fun Δ ↦ Δ < m ∨ K < Δ + m
  have hcard_eq : (submatrixSymbols (cyclicBandMatrix K m)
      (classicPrecodingMatrix (cyclicBandMatrix K m)) p).card = S.card := by
    refine Finset.card_bij (fun g _ ↦ (p.1 + K - (g - 1)) % K) ?_ ?_ ?_
    · intro g hg; rw [mem_submatrixSymbols_iff] at hg
      rcases hg with ⟨hg0, p', hp', q, hNq, hG⟩; dsimp [classicPrecodingMatrix] at hG
      split_ifs at hG with hNp'q; swap; · omega
      subst hG
      have hcond := (exists_shared_col_iff hm hmK hp').mp ⟨q, hNq, hNp'q⟩
      have hΔ_lt : (p.1 + K - p'.1) % K < K := Nat.mod_lt _ hK
      have hΔ_pos : 0 < (p.1 + K - p'.1) % K := by
        rw [cyclicDiff_eq]; have hval : p'.1 ≠ p.1 := fun h ↦ hp' (Fin.ext h)
        have hp_lt : p.1 < K := p.2; have hp'_lt : p'.1 < K := p'.2; split_ifs <;> omega
      dsimp [S]; rw [Finset.mem_filter, Finset.mem_Icc]
      simpa using ⟨⟨by omega, by omega⟩, hcond⟩
    · intro g₁ hg₁ g₂ hg₂ heq; rw [mem_submatrixSymbols_iff] at hg₁ hg₂
      rcases hg₁ with ⟨hg₁0, p₁, _, q₁, _, hG₁⟩; rcases hg₂ with ⟨hg₂0, p₂, _, q₂, _, hG₂⟩
      dsimp [classicPrecodingMatrix] at hG₁ hG₂
      split_ifs at hG₁ with h1; swap; · omega
      split_ifs at hG₂ with h2; swap; · omega
      have hg₁_eq : g₁ - 1 = p₁.1 := by omega
      have hg₂_eq : g₂ - 1 = p₂.1 := by omega
      rw [hg₁_eq, hg₂_eq] at heq
      have hinv₁ := cyclicDiff_involutive p p₁; have hinv₂ := cyclicDiff_involutive p p₂
      rw [heq] at hinv₁; omega
    · intro Δ hΔ; dsimp [S] at hΔ; rw [Finset.mem_filter, Finset.mem_Icc] at hΔ
      rcases hΔ with ⟨⟨hΔ1, hΔ2⟩, hcond⟩
      let p' : Fin K := ⟨(p.1 + K - Δ) % K, Nat.mod_lt _ hK⟩
      have hinv : (p.1 + K - p'.1) % K = Δ := cyclicDiff_involutive p ⟨Δ, by omega⟩
      have hp'ne : p' ≠ p := fun h ↦ by have h0 : (p.1 + K - p'.1) % K = 0 := by simp [h]
                                        omega
      obtain ⟨q, hNq, hNp'q⟩ := (exists_shared_col_iff hm hmK hp'ne).mpr (hinv ▸ hcond)
      refine ⟨p'.1 + 1, ?_, by simpa using hinv⟩
      rw [mem_submatrixSymbols_iff]; refine ⟨by omega, p', hp'ne, q, hNq, ?_⟩
      dsimp [classicPrecodingMatrix]; rw [ite_eq_left hNp'q]
  rw [hcard_eq]
  by_cases h2m : K ≤ 2 * m - 1
  · have hS : S = Finset.Icc 1 (K - 1) := by
      dsimp [S]; rw [Finset.filter_true_of_mem]; intro Δ hΔ; rw [Finset.mem_Icc] at hΔ; omega
    rw [hS, Nat.card_Icc]; omega
  · have hS : S = Finset.Icc 1 (m - 1) ∪ Finset.Icc (K - m + 1) (K - 1) := by
      ext Δ; simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc (K - m + 1) (K - 1)) := by
      rw [Finset.disjoint_left]; intro Δ h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    rw [hS, Finset.card_union_of_disjoint hdisj, Nat.card_Icc, Nat.card_Icc]; omega

/-- **Appendix A (`\label{eqn:naive_SDoF}`, line 686)**: The score achieved by
`classicPrecodingMatrix (cyclicBandMatrix K m)` is
$\mathrm{Sum\text{-}DoF}_{\mathrm{classic}} = \frac{K m}{m + \min(K - 1, 2 m - 2)}$. -/
theorem puzzleScore_classicPrecodingMatrix {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K) :
    puzzleScore (cyclicBandMatrix K m) (classicPrecodingMatrix (cyclicBandMatrix K m)) =
      ((K * m : ℕ) : ℝ) / ((m + min (K - 1) (2 * m - 2) : ℕ) : ℝ) := by
  have h01 := isZeroOneMatrix_cyclicBandMatrix K m
  have hload : ∀ p : Fin K,
      rowLoad (cyclicBandMatrix K m) (classicPrecodingMatrix (cyclicBandMatrix K m)) p =
        m + min (K - 1) (2 * m - 2) := fun p ↦ by
    rw [rowLoad_def, rowL0Norm_classicPrecodingMatrix h01,
      rowL0Norm_cyclicBandMatrix hmK, gCount_classicPrecodingMatrix hm hmK]
  rw [puzzleScore_def, matrixL0Norm_classicPrecodingMatrix h01,
    matrixL0Norm_cyclicBandMatrix hmK,
    maxRowLoad_eq_of_forall_eq (lt_of_lt_of_le hm hmK) hload]

/-- **Appendix A (lines 691–702)**: The Section V puzzle score is always at least
the basic IA puzzle score:
$\frac{K m}{m + \min(K - 1, 2 m - 2)} \le \frac{K m - (K \bmod m)}{2 m - 1}$. -/
theorem classic_score_le_sectionV_score {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K) :
    puzzleScore (cyclicBandMatrix K m) (classicPrecodingMatrix (cyclicBandMatrix K m)) ≤
      puzzleScore (cyclicBandMatrix K m) (sectionVPrecodingMatrix K m) := by
  rw [puzzleScore_classicPrecodingMatrix hm hmK, puzzleScore_sectionVPrecodingMatrix hm hmK]
  have hden1 : (0 : ℝ) < ((m + min (K - 1) (2 * m - 2) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < m + min (K - 1) (2 * m - 2))
  have hden2 : (0 : ℝ) < ((2 * m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m - 1)
  rw [div_le_div_iff₀ hden1 hden2]
  exact_mod_cast (show (K * m) * (2 * m - 1) ≤
      (K * m - K % m) * (m + min (K - 1) (2 * m - 2)) by
    have h2m1 : 1 ≤ 2 * m := by omega
    by_cases h2m : 2 * m ≤ K
    · rw [show m + min (K - 1) (2 * m - 2) = 3 * m - 2 by omega]
      have hmod : K % m ≤ m - 1 := by have hlt := Nat.mod_lt K hm; omega
      refine le_trans ?_ (Nat.mul_le_mul_right (3 * m - 2) (Nat.sub_le_sub_left hmod (K * m)))
      have hm_le : m - 1 ≤ K * m := by
        have h1 : m ≤ K * m := le_mul_of_one_le_left (Nat.zero_le m) (by omega); omega
      zify [hm, hm_le, h2m1, (by omega : 2 ≤ 3 * m)]
      have hident :
          ((K : ℤ) * m - (m - 1)) * (3 * (m : ℤ) - 2) - ((K : ℤ) * m) * (2 * (m : ℤ) - 1) =
            (((K : ℤ) - 2 * m) * m + (2 * (m : ℤ) - 1) * (m - 1) + 1) * ((m : ℤ) - 1) := by ring
      have h12 : (0 : ℤ) ≤ ((K : ℤ) - 2 * m) * m := mul_nonneg (by omega) (by omega)
      have h34 : (0 : ℤ) ≤ (2 * (m : ℤ) - 1) * (m - 1) := mul_nonneg (by omega) (by omega)
      have h5 : (0 : ℤ) ≤ ((K : ℤ) - 2 * m) * m + (2 * (m : ℤ) - 1) * (m - 1) + 1 := by linarith
      nlinarith [mul_nonneg h5 (by omega : (0 : ℤ) ≤ (m : ℤ) - 1)]
    · rw [show m + min (K - 1) (2 * m - 2) = m + K - 1 by omega]
      have hmod_eq : K % m = K - m := by
        rcases eq_or_lt_of_le hmK with rfl | hgt
        · simp
        · rw [Nat.mod_eq_sub_mod hmK, Nat.mod_eq_of_lt (by omega)]
      rw [hmod_eq]
      have hsub_le : K - m ≤ K * m := by
        have h1 : K ≤ K * m := le_mul_of_one_le_right (Nat.zero_le K) hm; omega
      zify [hm, hmK, hsub_le, h2m1, (by omega : 1 ≤ m + K)]
      have hident :
          ((K : ℤ) * m - (K - m)) * ((m : ℤ) + K - 1) - ((K : ℤ) * m) * (2 * (m : ℤ) - 1) =
            ((K : ℤ) - m) * ((K : ℤ) - 1) * ((m : ℤ) - 1) := by ring
      have h12 : (0 : ℤ) ≤ ((K : ℤ) - m) * ((K : ℤ) - 1) := mul_nonneg (by omega) (by omega)
      nlinarith [mul_nonneg h12 (by omega : (0 : ℤ) ≤ (m : ℤ) - 1)])

end AppendixAComparison

/-! ### 5. Source Discrepancy Counterexamples (`README.md`, `## Formalization Notes`) -/

section SourceDiscrepancyCounterexamples

/-- **Source Discrepancy 1 (`arXiv:2402.02189v1`, Section III-A `\label{eqn:special_case}` vs.
Section V `\label{eqn:G_step3}`)**:
When `\label{eqn:special_case}` (lines 298–304) is read literally with
$(q - p) \bmod \mathsf{K} < m$ (`cyclicBandMatrixForward 5 2`), the unreversed Section V Step 3
rule (`sectionVPrecodingMatrix 5 2`) places $\mathbf{G}[5, 4] = 1$ where $\mathbf{M}[5, 4] = 0$,
violating Condition 1 of Definition 1. -/
theorem cyclicBandForward_sectionV_not_valid :
    ¬ IsValidPrecodingMatrix (cyclicBandMatrixForward 5 2) (sectionVPrecodingMatrix 5 2) := by
  decide

/-- **Source Discrepancy 2 (`arXiv:2402.02189v1`, Section III-A Corollary 1,
`\label{cor:dof_lower_bounds}`, lines 306–311)**:
For $\mathsf{K} = 3$ and $m = 2$, the non-row-constant valid precoding index matrix
$\mathbf{G} = \begin{bmatrix} 1 & 0 & 3 \\ 2 & 3 & 0 \\ 0 & 1 & 2 \end{bmatrix}$
(and its transpose for `cyclicBandMatrixForward 3 2`) achieves puzzle score
$\mathsf{S} = 6 / 3 = 2$, strictly exceeding the Corollary 1 formula
$\frac{\mathsf{K} m - (\mathsf{K} \bmod m)}{2 m - 1} = \frac{5}{3}$. -/
theorem sumDoFLb_strict_gt_cor1_K3_m2 :
    ((3 * 2 - 3 % 2 : ℕ) : ℝ) / ((2 * 2 - 1 : ℕ) : ℝ) <
        sumDoFLb (cyclicBandMatrix 3 2) (cyclicBandMatrix 3 2) ∧
      ((3 * 2 - 3 % 2 : ℕ) : ℝ) / ((2 * 2 - 1 : ℕ) : ℝ) <
        sumDoFLb (cyclicBandMatrixForward 3 2) (cyclicBandMatrixForward 3 2) := by
  let G1 : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of ![![1, 0, 3], ![2, 3, 0], ![0, 1, 2]]
  let G2 : Matrix (Fin 3) (Fin 3) ℕ := Matrix.of ![![1, 2, 0], ![0, 3, 1], ![3, 0, 2]]
  have h1le := puzzleScore_le_sumDoFLb (N := cyclicBandMatrix 3 2)
    (by decide : IsValidPrecodingMatrix (cyclicBandMatrix 3 2) G1)
  have h2le := puzzleScore_le_sumDoFLb (N := cyclicBandMatrixForward 3 2)
    (by decide : IsValidPrecodingMatrix (cyclicBandMatrixForward 3 2) G2)
  rw [puzzleScore_def, (by decide : matrixL0Norm G1 = 6),
    (by decide : maxRowLoad (cyclicBandMatrix 3 2) G1 = 3)] at h1le
  rw [puzzleScore_def, (by decide : matrixL0Norm G2 = 6),
    (by decide : maxRowLoad (cyclicBandMatrixForward 3 2) G2 = 3)] at h2le
  constructor <;> linarith

end SourceDiscrepancyCounterexamples

end Papers.arxiv_2402_02189
