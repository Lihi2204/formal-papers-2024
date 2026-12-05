module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjing Shan, Junling Zhou, "$d$-Degree
   Erd\H{o}s-Ko-Rado theorem for finite vector spaces", arXiv:2411.17985 (v1),
   https://arxiv.org/abs/2411.17985v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17985.QBinomialIdentities
public import Mathlib.LinearAlgebra.Matrix.ToLin

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.Projectivization.FlagKneser

/-!
# Grassmann Incidence Matrices, Spectral Decomposition, and Quadratic Form Identities

This module formalizes the normalized $q$-Kneser operator, the eigenspace and multiplicity
decomposition on the $k$-th Grassmann slice, the concrete incidence and disjointness matrices
$W_{i, j}$ and $\overline{W}_{i, j}$, their $q$-Möbius and $q$-Vandermonde product identities,
the unrestricted Gram eigenvalue action of $W_{i, k}^{\top} W_{i, k}$ on harmonic subspaces, and
the degree-$d$ disjointness quadratic form identity from Section 2 of Shan–Zhou, *"$d$-Degree
Erdős–Ko–Rado theorem for finite vector spaces"* (`arXiv:2411.17985v1`), proved unconditionally
under standard Lean axioms.

## Main declarations

- **Normalized $q$-Kneser operator and harmonic decomposition**:
  `qKneserNormOp`, `qKneserNormOp_def`, `qKneserNormOp_apply`, `qKneserEigenval`,
  `qKneserEigenval_def`, `qKneserEigenval_apply`, `qKneserEigenval_zero`,
  `qKneserEigenval_eq_qBinomReal`, `shanA_eq_shanC_add_qKneserEigenval`,
  `qKneserNormOp_apply_of_mem_harmonicSubspace`, `inner_qKneserNormOp_eq_sum_harmonicProj`,
  `inclOp_injective`, `finrank_inclSubspace_eq`, `finrank_harmonicSubspace_eq`,
  `finrank_harmonicSubspace_cast_eq`, `harmonicSubspace_zero_eq_span_unitAllOnes`,
  `norm_unitAllOnes_slice`, `sliceIndicator_eq_sum_harmonicProj`,
  `qKneserNormOp_harmonicProj_sliceIndicator`, `inner_harmonicProj_sliceIndicator_eq_zero`.
- **Concrete incidence and disjointness matrices**:
  `incMatrix`, `incMatrix_def`, `incMatrix_apply`, `disjMatrix`, `disjMatrix_def`,
  `disjMatrix_apply`, `mulVec_incMatrix`, `mulVec_transpose_incMatrix`, `mulVec_disjMatrix`,
  `incMatrix_self`.
- **$q$-Möbius, composition, and row-space identities**:
  `disjOp_eq_sum_range_left`, `disjMatrix_eq_sum`, `inclOpAdj_eq_sum_zpow`, `incMatrix_eq_sum`,
  `incMatrix_mul_incMatrix`, `inclSubspace_eq_sup_harmonicSubspace`,
  `rowSpace_incMatrix_eq_inclSubspace`, `rowSpace_incMatrix_eq_sup_harmonic`.
- **Generalized real-top $q$-Vandermonde incidence product**:
  `incMatrix_mul_transpose_incMatrix`, `inclOpAdj_comp_inclOp_eq_sum`.
- **High-index harmonic vanishing and unrestricted Gram eigenvalues**:
  `harmonicSubspace_eq_bot_of_gt`, `inclOp_comp_inclOpAdj_of_mem_harmonic`,
  `incMatrix_transpose_mul_incMatrix_mulVec`.
- **Degree-$d$ disjointness quadratic form**:
  `incMatrix_transpose_mul_disjMatrix_mul_incMatrix`, `quadForm_disjOp_inclOpAdj`,
  `quadForm_disjOp_inclOpAdj_explicit`, `quadForm_disjMatrix_incMatrix`,
  `quadForm_disjMatrix_incMatrix_explicit`.

## Source correspondence

From `main.tex` (`arXiv:2411.17985v1`, Section 2):
- `\eqref{e2}` and surrounding $q$-Kneser spectral decomposition (`main.tex:179–189`):
  `qKneserNormOp`, `qKneserEigenval`, `qKneserEigenval_eq_qBinomReal`,
  `qKneserNormOp_apply_of_mem_harmonicSubspace`, `finrank_harmonicSubspace_eq`,
  `finrank_harmonicSubspace_cast_eq`, `harmonicSubspace_zero_eq_span_unitAllOnes`,
  `norm_unitAllOnes_slice`.
- `\eqref{e1}` and indicator projections (`main.tex:193–200`):
  `sliceIndicator_eq_sum_harmonicProj`, `qKneserNormOp_harmonicProj_sliceIndicator`,
  `inner_harmonicProj_sliceIndicator_eq_zero`.
- Matrices $W_{i, j}$ and $\overline{W}_{i, j}$ (`main.tex:218–233`, `319`):
  `incMatrix`, `disjMatrix`, `mulVec_incMatrix`, `mulVec_transpose_incMatrix`,
  `mulVec_disjMatrix`, `incMatrix_self`.
- `\ref{l3}` (i)–(iv) (`main.tex:235–245`):
  `disjMatrix_eq_sum`, `disjOp_eq_sum_range_left`, `incMatrix_eq_sum`, `inclOpAdj_eq_sum_zpow`,
  `incMatrix_mul_incMatrix`, `inclSubspace_eq_sup_harmonicSubspace`,
  `rowSpace_incMatrix_eq_sup_harmonic`.
- `\ref{l6}`, `\eqref{e7}` (`main.tex:248–252`, generalized from $k < n$ to $k \le n$):
  `incMatrix_mul_transpose_incMatrix`, `inclOpAdj_comp_inclOp_eq_sum`.
- `\ref{l4}`, `\eqref{e9}` (`main.tex:257–266`, proved for all $0 \le i, j \le k$ and all $n$
  via `harmonicSubspace_eq_bot_of_gt`): `inclOp_comp_inclOpAdj_of_mem_harmonic`,
  `incMatrix_transpose_mul_incMatrix_mulVec`.
- `\ref{l8}`, `\eqref{e10}`, `\eqref{e101}` (`main.tex:324–396`, generalized from $d < k$ to
  $d \le k$): `incMatrix_transpose_mul_disjMatrix_mul_incMatrix`, `quadForm_disjOp_inclOpAdj`,
  `quadForm_disjOp_inclOpAdj_explicit`, `quadForm_disjMatrix_incMatrix`,
  `quadForm_disjMatrix_incMatrix_explicit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_17985

open Finset Matrix
open scoped RealInnerProductSpace

private lemma two_le_card_ring (F : Type*) [DivisionRing F] [Finite F] : 2 ≤ Nat.card F := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

private lemma card_pos_real (F : Type*) [DivisionRing F] [Finite F] :
    (0 : ℝ) < (Nat.card F : ℝ) := by
  have h := two_le_card_ring F; exact_mod_cast (by omega : 0 < Nat.card F)

private lemma one_lt_card_real (F : Type*) [DivisionRing F] [Finite F] :
    (1 : ℝ) < (Nat.card F : ℝ) := by
  have h := two_le_card_ring F; exact_mod_cast (by omega : 1 < Nat.card F)

/-! ### 1. Normalized $q$-Kneser operator and harmonic eigenspace decomposition -/

/-- Eigenvalue $\lambda_i = (-1)^i q^{\binom{i}{2} - k i} \binom{n - k - i}{k - i}_q$ of the
normalized $q$-Kneser operator on the $i$-th harmonic subspace. -/
noncomputable def qKneserEigenval (q n k i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) *
    (qBinom q (n - k - i) (k - i) : ℝ)

/-- Unapplied definitional equality for `qKneserEigenval`. -/
theorem qKneserEigenval_def :
    qKneserEigenval = fun (q n k i : ℕ) ↦
      (-1 : ℝ) ^ i * (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) *
        (qBinom q (n - k - i) (k - i) : ℝ) := by rfl

/-- Evaluation formula for `qKneserEigenval`. -/
@[simp, grind =]
theorem qKneserEigenval_apply (q n k i : ℕ) :
    qKneserEigenval q n k i =
      (-1 : ℝ) ^ i * (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) *
        (qBinom q (n - k - i) (k - i) : ℝ) := by rfl

/-- Degree-zero eigenvalue $\lambda_0 = \binom{n - k}{k}_q$. -/
theorem qKneserEigenval_zero (q n k : ℕ) :
    qKneserEigenval q n k 0 = (qBinom q (n - k) k : ℝ) := by simp [qKneserEigenval_apply]

/-- Bridge expressing `qKneserEigenval` in terms of `qBinomReal` when $q \ge 2$, $i \le k$, and
$k + i \le n$. -/
theorem qKneserEigenval_eq_qBinomReal {q n k i : ℕ} (hq : 2 ≤ q) (hik : i ≤ k)
    (hkin : k + i ≤ n) :
    qKneserEigenval q n k i =
      (-1 : ℝ) ^ i * (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) *
        qBinomReal (q : ℝ) ((n : ℝ) - k - i) ((k : ℤ) - i) := by
  rw [qKneserEigenval_apply, show (n : ℝ) - k - i = ((n - k - i : ℕ) : ℝ) by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)],
    show (k : ℤ) - i = ((k - i : ℕ) : ℤ) by omega, qBinomReal_nat hq]

/-- Relation `shanA q n k d i = shanC q n k d + qKneserEigenval q n k i`. -/
theorem shanA_eq_shanC_add_qKneserEigenval (q n k d i : ℕ) :
    shanA q n k d i = shanC q n k d + qKneserEigenval q n k i := by
  rw [shanA_def, shanC_def, qKneserEigenval_apply]

section KneserSpectralOp

variable (F V : Type*) [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Normalized $q$-Kneser operator $A = q^{-k^2} \overline{W}_{k, k}$ on the real Grassmann
slice space `Grassmann.Space F V k`. -/
noncomputable def qKneserNormOp (k : ℕ) :
    Grassmann.Space F V k →ₗ[ℝ] Grassmann.Space F V k :=
  ((Nat.card F : ℝ) ^ (-((k ^ 2 : ℕ) : ℤ))) • Grassmann.kneserOp F V k

/-- Definitional unfolding of `qKneserNormOp`. -/
theorem qKneserNormOp_def (k : ℕ) :
    qKneserNormOp F V k =
      ((Nat.card F : ℝ) ^ (-((k ^ 2 : ℕ) : ℤ))) • Grassmann.kneserOp F V k := by rfl

/-- Evaluation of `qKneserNormOp` on a vector in `Grassmann.Space F V k`. -/
@[simp, grind =]
theorem qKneserNormOp_apply (k : ℕ) (v : Grassmann.Space F V k) :
    qKneserNormOp F V k v =
      ((Nat.card F : ℝ) ^ (-((k ^ 2 : ℕ) : ℤ))) • Grassmann.kneserOp F V k v := by rfl

end KneserSpectralOp

section KneserSpectralDecomp

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Spectral action of `qKneserNormOp` on the $i$-th harmonic subspace for $i \le k$. -/
theorem qKneserNormOp_apply_of_mem_harmonicSubspace {k i : ℕ} (hik : i ≤ k)
    {v : Grassmann.Space F V k} (hv : v ∈ Grassmann.harmonicSubspace F V k i) :
    qKneserNormOp F V k v = qKneserEigenval (Nat.card F) (Module.finrank F V) k i • v := by
  have hexp : (Nat.card F : ℝ) ^ (-((k ^ 2 : ℕ) : ℤ)) *
      (Nat.card F : ℝ) ^ (k * (k - i) + i.choose 2) =
      (Nat.card F : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) := by
    rw [← zpow_natCast (Nat.card F : ℝ), ← zpow_add₀ (card_pos_real F).ne']
    congr 1; zify [hik]; ring
  rw [qKneserNormOp_apply, Grassmann.kneserOp_apply_of_mem_harmonicSubspace hv, smul_smul,
    qKneserEigenval_apply]
  congr 1; linear_combination (-1 : ℝ) ^ i *
    (qBinom (Nat.card F) (Module.finrank F V - k - i) (k - i) : ℝ) * hexp

/-- Spectral expansion of the quadratic form `⟪v, qKneserNormOp F V k v⟫` along harmonic
projections. -/
theorem inner_qKneserNormOp_eq_sum_harmonicProj (k : ℕ) (v : Grassmann.Space F V k) :
    ⟪v, qKneserNormOp F V k v⟫ =
      ∑ i ∈ Finset.range (k + 1),
        qKneserEigenval (Nat.card F) (Module.finrank F V) k i *
          ‖Grassmann.harmonicProj k i v‖ ^ 2 := by
  rw [qKneserNormOp_apply, real_inner_smul_right,
    Grassmann.inner_kneserOp_eq_sum_harmonicProj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hexp : (Nat.card F : ℝ) ^ (-((k ^ 2 : ℕ) : ℤ)) *
      (Nat.card F : ℝ) ^ (k * (k - i) + i.choose 2) =
      (Nat.card F : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) := by
    rw [← zpow_natCast (Nat.card F : ℝ), ← zpow_add₀ (card_pos_real F).ne']
    congr 1; zify [hik]; ring
  rw [qKneserEigenval_apply]
  linear_combination (-1 : ℝ) ^ i *
    (qBinom (Nat.card F) (Module.finrank F V - k - i) (k - i) : ℝ) *
    ‖Grassmann.harmonicProj k i v‖ ^ 2 * hexp

private lemma inner_self_harmonicProj {k r : ℕ} (hrk : r ≤ k) (f : Grassmann.Space F V k) :
    ⟪f, Grassmann.harmonicProj k r f⟫ = ‖Grassmann.harmonicProj k r f‖ ^ 2 := by
  have h := congr_arg (fun x ↦ ⟪x, Grassmann.harmonicProj k r f⟫)
    (Grassmann.sum_harmonicProj_eq k f).symm
  rw [h, sum_inner, Finset.sum_eq_single r]
  · exact real_inner_self_eq_norm_sq (Grassmann.harmonicProj k r f)
  · intro j hj hjr
    exact Grassmann.harmonicSubspace_orthogonal
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hrk hjr
      (Grassmann.harmonicProj_mem k j f) (Grassmann.harmonicProj_mem k r f)
  · intro hr; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hrk)) hr

/-- Injectivity of the Grassmann inclusion lift `Grassmann.inclOp F V i k` whenever $i \le k$ and
$i + k \le \dim_F V$. -/
theorem inclOp_injective {i k : ℕ} (hik : i ≤ k) (hikn : i + k ≤ Module.finrank F V) :
    Function.Injective (Grassmann.inclOp F V i k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf; rw [LinearMap.mem_ker] at hf
  set q := Nat.card F; set n := Module.finrank F V; set a := n - k
  have hqpos : (0 : ℝ) < (q : ℝ) := card_pos_real F
  have hdisj : Grassmann.disjOp F V a i f = 0 := by
    have h1 := Grassmann.disjOp_comp_inclOp_eq_smul_disjOp (a := a) hik f
    rw [hf, map_zero, show n - a - i = k - i by omega, qBinom_self, mul_one] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left (pow_pos hqpos _).ne'
  rw [← Grassmann.sum_harmonicProj_eq i f]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have h0 : ⟪Grassmann.disjOp F V a i f,
      Grassmann.disjOp F V a i (Grassmann.harmonicProj i r f)⟫ = 0 := by
    rw [hdisj, inner_zero_left]
  rw [Grassmann.inner_disjOp_eq,
    Grassmann.disjOp_comp_disjOp_apply_of_mem_harmonicSubspace (by omega : r ≤ a)
      (Grassmann.harmonicProj_mem i r f),
    real_inner_smul_right, inner_self_harmonicProj hri f] at h0
  have hc_pos : (0 : ℝ) < (q : ℝ) ^ (a * (i - r) + i * (a - r) + 2 * r.choose 2) *
      (qBinom q (n - a - r) (i - r) : ℝ) * (qBinom q (n - i - r) (a - r) : ℝ) :=
    mul_pos (mul_pos (pow_pos hqpos _) (qBinom_pos hqpos.le (by omega)))
      (qBinom_pos hqpos.le (by omega))
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hc_pos.ne'))

/-- Dimension of `Grassmann.inclSubspace F V k i` for $i \le k$ and $i + k \le \dim_F V$:
$\dim_{\mathbb{R}} \mathrm{rowsp}(W_{i, k}) = \binom{n}{i}_q$. -/
theorem finrank_inclSubspace_eq {i k : ℕ} (hik : i ≤ k) (hikn : i + k ≤ Module.finrank F V) :
    Module.finrank ℝ (Grassmann.inclSubspace F V k i) =
      qBinom (Nat.card F) (Module.finrank F V) i := by
  rw [Grassmann.inclSubspace_def, LinearMap.finrank_range_of_inj (inclOp_injective hik hikn),
    finrank_euclideanSpace, Grassmann.card_slice]

/-- Multiplicity $m_i = \dim_{\mathbb{R}} U_i$ of the $i$-th harmonic eigenspace for $i \le k$ and
$i + k \le \dim_F V$: $1$ when $i = 0$ and $\binom{n}{i}_q - \binom{n}{i - 1}_q$ when $i \ge 1$. -/
theorem finrank_harmonicSubspace_eq {i k : ℕ} (hik : i ≤ k) (hikn : i + k ≤ Module.finrank F V) :
    Module.finrank ℝ (Grassmann.harmonicSubspace F V k i) =
      if i = 0 then 1
      else qBinom (Nat.card F) (Module.finrank F V) i -
        qBinom (Nat.card F) (Module.finrank F V) (i - 1) := by
  cases i with
  | zero =>
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Grassmann.harmonicSubspace_zero,
      finrank_inclSubspace_eq hik hikn, qBinom_zero_right]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    set A := Grassmann.inclSubspace F V k m
    set B := Grassmann.inclSubspace F V k (m + 1)
    have hAB : A ≤ B := Grassmann.inclSubspace_mono (Nat.le_succ m) hik
    have hsup : A ⊔ Grassmann.harmonicSubspace F V k (m + 1) = B := by
      refine le_antisymm (sup_le hAB (Grassmann.harmonicSubspace_le_inclSubspace k (m + 1))) ?_
      intro b hb
      obtain ⟨h, hh, rfl⟩ := Grassmann.exists_decomp_inclSubspace hik hb
      rw [Fin.sum_univ_castSucc]
      refine Submodule.add_mem_sup (Submodule.sum_mem _ fun j _ ↦ ?_) (hh (Fin.last (m + 1)))
      exact ((Grassmann.harmonicSubspace_le_inclSubspace k j.1).trans
        (Grassmann.inclSubspace_mono (Nat.lt_succ_iff.mp j.isLt) (by omega : m ≤ k)))
        (hh j.castSucc)
    have hinf : A ⊓ Grassmann.harmonicSubspace F V k (m + 1) = ⊥ := by
      rw [Grassmann.harmonicSubspace_succ, eq_bot_iff]
      intro x hx
      have horth : x ∈ A ⊓ Aᗮ := ⟨hx.1, hx.2.2⟩
      rwa [Submodule.inf_orthogonal_eq_bot] at horth
    have hfr := Submodule.finrank_sup_add_finrank_inf_eq A
        (Grassmann.harmonicSubspace F V k (m + 1))
    rw [hsup, hinf, finrank_bot, add_zero, finrank_inclSubspace_eq (by omega : m ≤ k) (by omega),
      finrank_inclSubspace_eq hik hikn] at hfr
    omega

/-- Real-valued multiplicity formula $\dim_{\mathbb{R}} U_i = \binom{n}{i}_q - \binom{n}{i - 1}_q$
using `qBinomReal`, valid uniformly for all $0 \le i \le k$ with $i + k \le \dim_F V$. -/
theorem finrank_harmonicSubspace_cast_eq {i k : ℕ} (hik : i ≤ k)
    (hikn : i + k ≤ Module.finrank F V) :
    (Module.finrank ℝ (Grassmann.harmonicSubspace F V k i) : ℝ) =
      qBinomReal (Nat.card F : ℝ) (Module.finrank F V : ℝ) i -
        qBinomReal (Nat.card F : ℝ) (Module.finrank F V : ℝ) ((i : ℤ) - 1) := by
  have hq := two_le_card_ring F
  rw [finrank_harmonicSubspace_eq hik hikn]
  cases i with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hle : qBinom (Nat.card F) (Module.finrank F V) m ≤
        qBinom (Nat.card F) (Module.finrank F V) (m + 1) := by
      rw [← finrank_inclSubspace_eq (F := F) (V := V) (by omega : m ≤ k) (by omega),
        ← finrank_inclSubspace_eq (F := F) (V := V) hik hikn]
      exact Submodule.finrank_mono (Grassmann.inclSubspace_mono (Nat.le_succ m) hik)
    rw [Nat.cast_sub hle, show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by omega,
      qBinomReal_nat hq, qBinomReal_nat hq, qBinom_natCast, qBinom_natCast]

end KneserSpectralDecomp

section KneserUnitAllOnes

variable (F V : Type*) [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- The normalized all-ones vector $\binom{n}{k}_q^{-1/2} \mathbf{1}$ in `Grassmann.Space F V k`
has Euclidean norm $1$ whenever $k \le \dim_F V$. -/
theorem norm_unitAllOnes_slice {k : ℕ} (hk : k ≤ Module.finrank F V) :
    ‖(Real.sqrt (qBinom (Nat.card F) (Module.finrank F V) k : ℝ))⁻¹ •
      WithLp.toLp 2 (fun _ : Grassmann.Slice F V k ↦ (1 : ℝ))‖ = 1 := by
  set N : ℝ := (qBinom (Nat.card F) (Module.finrank F V) k : ℝ)
  have hNpos : 0 < N := qBinom_pos (card_pos_real F).le hk
  set ones : Grassmann.Space F V k := WithLp.toLp 2 (fun _ : Grassmann.Slice F V k ↦ (1 : ℝ))
  have hones_sq : ‖ones‖ ^ 2 = N := by
    rw [← real_inner_self_eq_norm_sq, Grassmann.inner_space_eq]
    simp [ones, N, Grassmann.card_slice, qBinom_natCast]
  have hones : ‖ones‖ = Real.sqrt N := by rw [← hones_sq, Real.sqrt_sq (norm_nonneg ones)]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hNpos)), hones,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hNpos).ne']

/-- The degree-zero harmonic eigenspace $U_0$ is spanned by the unit vector
$\binom{n}{k}_q^{-1/2} \mathbf{1}$ whenever $k \le \dim_F V$. -/
theorem harmonicSubspace_zero_eq_span_unitAllOnes {k : ℕ} (hk : k ≤ Module.finrank F V) :
    Grassmann.harmonicSubspace F V k 0 =
      ℝ ∙ ((Real.sqrt (qBinom (Nat.card F) (Module.finrank F V) k : ℝ))⁻¹ •
        WithLp.toLp 2 (fun _ : Grassmann.Slice F V k ↦ (1 : ℝ))) := by
  set c : ℝ := (Real.sqrt (qBinom (Nat.card F) (Module.finrank F V) k : ℝ))⁻¹
  have hc0 : c ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (qBinom_pos (card_pos_real F).le hk)).ne'
  set ones : Grassmann.Space F V k := WithLp.toLp 2 (fun _ : Grassmann.Slice F V k ↦ (1 : ℝ))
  ext g
  rw [Grassmann.harmonicSubspace_zero, Grassmann.mem_inclSubspace_zero_iff,
    Submodule.mem_span_singleton]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a / c, by ext A; simp [ones, ha A, div_mul_cancel₀ a hc0]⟩,
    fun ⟨a, h⟩ ↦ ⟨a * c, fun A ↦ by subst h; simp [ones, mul_comm]⟩⟩

end KneserUnitAllOnes

section KneserSliceIndicator

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Orthogonal decomposition $\vec{h} = \sum_{i=0}^k \vec{h}_i$ of the slice indicator vector of a
subspace family $\mathcal{F}$. -/
theorem sliceIndicator_eq_sum_harmonicProj (k : ℕ) (ℱ : Set (Submodule F V)) :
    Grassmann.sliceIndicator k ℱ =
      ∑ i ∈ Finset.range (k + 1), Grassmann.harmonicProj k i (Grassmann.sliceIndicator k ℱ) :=
  (Grassmann.sum_harmonicProj_eq k (Grassmann.sliceIndicator k ℱ)).symm

/-- Eigenvalue action $A \vec{h}_i = \lambda_i \vec{h}_i$ of `qKneserNormOp` on the $i$-th harmonic
projection of `Grassmann.sliceIndicator k ℱ` for $i \le k$. -/
theorem qKneserNormOp_harmonicProj_sliceIndicator {k i : ℕ} (hik : i ≤ k)
    (ℱ : Set (Submodule F V)) :
    qKneserNormOp F V k (Grassmann.harmonicProj k i (Grassmann.sliceIndicator k ℱ)) =
      qKneserEigenval (Nat.card F) (Module.finrank F V) k i •
        Grassmann.harmonicProj k i (Grassmann.sliceIndicator k ℱ) :=
  qKneserNormOp_apply_of_mem_harmonicSubspace hik
    (Grassmann.harmonicProj_mem k i (Grassmann.sliceIndicator k ℱ))

/-- Pairwise Euclidean orthogonality $\langle \vec{h}_i, \vec{h}_j \rangle = 0$ of distinct
harmonic components ($i \ne j$, $i, j \le k$) of `Grassmann.sliceIndicator k ℱ`. -/
theorem inner_harmonicProj_sliceIndicator_eq_zero {k i j : ℕ}
    (hik : i ≤ k) (hjk : j ≤ k) (hij : i ≠ j) (ℱ : Set (Submodule F V)) :
    ⟪Grassmann.harmonicProj k i (Grassmann.sliceIndicator k ℱ),
      Grassmann.harmonicProj k j (Grassmann.sliceIndicator k ℱ)⟫ = 0 :=
  Grassmann.harmonicSubspace_orthogonal hik hjk hij
    (Grassmann.harmonicProj_mem k i (Grassmann.sliceIndicator k ℱ))
    (Grassmann.harmonicProj_mem k j (Grassmann.sliceIndicator k ℱ))

end KneserSliceIndicator

/-! ### 2. Concrete Grassmann incidence and disjointness matrices -/

section Matrices

variable (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V]

/-- The Grassmann subspace-inclusion matrix $W_{i, j}$ with rows indexed by `Grassmann.Slice F V i`
and columns indexed by `Grassmann.Slice F V j`, having entry $1$ if $S \le T$ and $0$ otherwise. -/
noncomputable def incMatrix (i j : ℕ) : Matrix (Grassmann.Slice F V i) (Grassmann.Slice F V j) ℝ :=
  Matrix.of fun S T ↦ @ite ℝ (S.1 ≤ T.1) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `incMatrix`. -/
theorem incMatrix_def (i j : ℕ) :
    incMatrix F V i j =
      Matrix.of fun S T ↦ @ite ℝ (S.1 ≤ T.1) (Classical.propDecidable _) 1 0 := by rfl

/-- Entrywise evaluation of `incMatrix`. -/
@[simp, grind =]
theorem incMatrix_apply (i j : ℕ) (S : Grassmann.Slice F V i) (T : Grassmann.Slice F V j) :
    incMatrix F V i j S T = @ite ℝ (S.1 ≤ T.1) (Classical.propDecidable _) 1 0 := by rfl

/-- The Grassmann subspace-disjointness matrix $\overline{W}_{i, j}$ with rows indexed by
`Grassmann.Slice F V i` and columns indexed by `Grassmann.Slice F V j`, having entry $1$ if
$S \cap T = \{0\}$ and $0$ otherwise. -/
noncomputable def disjMatrix (i j : ℕ) :
    Matrix (Grassmann.Slice F V i) (Grassmann.Slice F V j) ℝ :=
  Matrix.of fun S T ↦ @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `disjMatrix`. -/
theorem disjMatrix_def (i j : ℕ) :
    disjMatrix F V i j =
      Matrix.of fun S T ↦ @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) 1 0 := by rfl

/-- Entrywise evaluation of `disjMatrix`. -/
@[simp, grind =]
theorem disjMatrix_apply (i j : ℕ) (S : Grassmann.Slice F V i) (T : Grassmann.Slice F V j) :
    disjMatrix F V i j S T = @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) 1 0 := by rfl

/-- On a finite-dimensional vector space, $W_{j, j}$ is the identity matrix. -/
theorem incMatrix_self [FiniteDimensional F V] (j : ℕ) [DecidableEq (Grassmann.Slice F V j)] :
    incMatrix F V j j = 1 := by
  ext S T; rw [incMatrix_apply, Matrix.one_apply]
  have hiff : S.1 ≤ T.1 ↔ S = T :=
    ⟨fun h ↦ Subtype.ext (Submodule.eq_of_le_of_finrank_eq h (S.2.trans T.2.symm)),
      fun h ↦ h ▸ le_rfl⟩
  by_cases h : S = T
  · simp [h]
  · simp [h, mt hiff.mp h]

end Matrices

section MatrixMulVec

variable (F V : Type*) [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Operator-matrix bridge: `mulVec` by `incMatrix F V i j` implements `Grassmann.inclOpAdj`. -/
theorem mulVec_incMatrix (i j : ℕ) (g : Grassmann.Space F V j) :
    (incMatrix F V i j).mulVec (WithLp.ofLp g) = WithLp.ofLp (Grassmann.inclOpAdj F V i j g) := by
  ext S; simp only [mulVec, dotProduct, incMatrix_apply, Grassmann.inclOpAdj_apply]
  exact Finset.sum_congr rfl fun T _ ↦ by by_cases hST : S.1 ≤ T.1 <;> simp [hST]

/-- Operator-matrix bridge: `mulVec` by `(incMatrix F V i j)ᵀ` implements `Grassmann.inclOp`. -/
theorem mulVec_transpose_incMatrix (i j : ℕ) (f : Grassmann.Space F V i) :
    (incMatrix F V i j)ᵀ.mulVec (WithLp.ofLp f) = WithLp.ofLp (Grassmann.inclOp F V i j f) := by
  ext T
  simp only [mulVec, dotProduct, transpose_apply, incMatrix_apply, Grassmann.inclOp_apply]
  exact Finset.sum_congr rfl fun S _ ↦ by by_cases hST : S.1 ≤ T.1 <;> simp [hST]

/-- Operator-matrix bridge: `mulVec` by `disjMatrix F V i j` implements `Grassmann.disjOp`. -/
theorem mulVec_disjMatrix (i j : ℕ) (g : Grassmann.Space F V j) :
    (disjMatrix F V i j).mulVec (WithLp.ofLp g) = WithLp.ofLp (Grassmann.disjOp F V i j g) := by
  ext S; simp only [mulVec, dotProduct, disjMatrix_apply, Grassmann.disjOp_apply]
  exact Finset.sum_congr rfl fun T _ ↦ by by_cases hST : Disjoint S.1 T.1 <;> simp [hST]

end MatrixMulVec

private lemma matrix_eq_of_mulVec_ofLp {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {a b : ℕ}
    {M₁ M₂ : Matrix (Grassmann.Slice F V a) (Grassmann.Slice F V b) ℝ}
    (h : ∀ g : Grassmann.Space F V b, M₁.mulVec (WithLp.ofLp g) = M₂.mulVec (WithLp.ofLp g)) :
    M₁ = M₂ := by
  classical
  ext S T
  have hT := congr_fun (h (WithLp.toLp 2 (Pi.single T 1))) S
  simpa only [WithLp.ofLp_toLp, mulVec_single, MulOpposite.op_one, one_smul, col_apply] using hT

private lemma sum_mulVec {α β γ : Type*} [Fintype β] (s : Finset γ)
    (M : γ → Matrix α β ℝ) (v : β → ℝ) :
    (∑ c ∈ s, M c).mulVec v = ∑ c ∈ s, (M c).mulVec v := by
  ext a; simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
  exact Finset.sum_comm

/-! ### 3. $q$-Möbius decompositions, incidence multiplication, and row spaces -/

section MatrixMoebius

variable (F V : Type*) [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Left-indexed $q$-Möbius expansion of `Grassmann.disjOp`:
$\overline{W}_{i, j} = \sum_{m=0}^i (-1)^m q^{\binom{m}{2}} W_{m, i}^{\top} W_{m, j}$. -/
theorem disjOp_eq_sum_range_left (i j : ℕ) (g : Grassmann.Space F V j) :
    Grassmann.disjOp F V i j g =
      ∑ m ∈ Finset.range (i + 1),
        ((-1 : ℝ) ^ m * (Nat.card F : ℝ) ^ (m.choose 2)) •
          Grassmann.inclOp F V m i (Grassmann.inclOpAdj F V m j g) := by
  refine ext_inner_left ℝ fun f ↦ ?_
  rw [real_inner_comm, Grassmann.inner_disjOp_eq,
    Grassmann.disjOp_eq_sum_inclOp_comp_inclOpAdj, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [real_inner_smul_right, real_inner_smul_right]
  congr 1
  rw [real_inner_comm _ g, Grassmann.inner_inclOp_eq_inner_inclOpAdj, real_inner_comm _ f,
    Grassmann.inner_inclOp_eq_inner_inclOpAdj, real_inner_comm]

/-- Matrix $q$-Möbius expansion of `disjMatrix` into transpose-product `incMatrix` terms:
$\overline{W}_{i, j} = \sum_{m=0}^i (-1)^m q^{\binom{m}{2}} W_{m, i}^{\top} W_{m, j}$. -/
theorem disjMatrix_eq_sum (i j : ℕ) :
    disjMatrix F V i j =
      ∑ m ∈ Finset.range (i + 1),
        ((-1 : ℝ) ^ m * (Nat.card F : ℝ) ^ (m.choose 2)) •
          ((incMatrix F V m i)ᵀ * incMatrix F V m j) := by
  refine matrix_eq_of_mulVec_ofLp fun g ↦ ?_
  rw [mulVec_disjMatrix, disjOp_eq_sum_range_left, sum_mulVec, WithLp.ofLp_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_mulVec, ← mulVec_mulVec, mulVec_incMatrix, mulVec_transpose_incMatrix, WithLp.ofLp_smul]

/-- Operator $q$-Möbius inversion of `Grassmann.inclOpAdj` with integer-exponent $q$-powers:
$W_{i, j} = \sum_{m=0}^i (-1)^m q^{\binom{m+1}{2} - m i} W_{m, i}^{\top} \overline{W}_{m, j}$. -/
theorem inclOpAdj_eq_sum_zpow (i j : ℕ) (g : Grassmann.Space F V j) :
    Grassmann.inclOpAdj F V i j g =
      ∑ m ∈ Finset.range (i + 1),
        ((-1 : ℝ) ^ m * (Nat.card F : ℝ) ^ (((m + 1).choose 2 : ℤ) - (m : ℤ) * i)) •
          Grassmann.inclOp F V m i (Grassmann.disjOp F V m j g) := by
  rw [Grassmann.inclOpAdj_eq_sum_inclOp_comp_disjOp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [zpow_sub₀ (card_pos_real F).ne', zpow_natCast,
    show ((m : ℤ) * i) = ((m * i : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, mul_div_assoc]

/-- Matrix $q$-Möbius inversion of `incMatrix` into `incMatrix` and `disjMatrix` terms:
$W_{i, j} = \sum_{m=0}^i (-1)^m q^{\binom{m+1}{2} - m i} W_{m, i}^{\top} \overline{W}_{m, j}$. -/
theorem incMatrix_eq_sum (i j : ℕ) :
    incMatrix F V i j =
      ∑ m ∈ Finset.range (i + 1),
        ((-1 : ℝ) ^ m * (Nat.card F : ℝ) ^ (((m + 1).choose 2 : ℤ) - (m : ℤ) * i)) •
          ((incMatrix F V m i)ᵀ * disjMatrix F V m j) := by
  refine matrix_eq_of_mulVec_ofLp fun g ↦ ?_
  rw [mulVec_incMatrix, inclOpAdj_eq_sum_zpow, sum_mulVec, WithLp.ofLp_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_mulVec, ← mulVec_mulVec, mulVec_disjMatrix, mulVec_transpose_incMatrix, WithLp.ofLp_smul]

end MatrixMoebius

section MatrixRowSpaceImplicit

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Transitive product identity for Grassmann incidence matrices: for $i \le j$,
$W_{i, j} W_{j, r} = \binom{r - i}{j - i}_q W_{i, r}$. -/
theorem incMatrix_mul_incMatrix {i j : ℕ} (hij : i ≤ j) (r : ℕ) :
    incMatrix F V i j * incMatrix F V j r =
      (qBinom (Nat.card F) (r - i) (j - i) : ℝ) • incMatrix F V i r := by
  refine matrix_eq_of_mulVec_ofLp fun g ↦ ?_
  rw [← mulVec_mulVec, mulVec_incMatrix, mulVec_incMatrix,
    Grassmann.inclOpAdj_comp_inclOpAdj F V hij g, smul_mulVec, mulVec_incMatrix, WithLp.ofLp_smul]

/-- Decomposition of `Grassmann.inclSubspace F V k i` as the supremum of the orthogonal harmonic
subspaces $U_0, U_1, \dots, U_i$ for $i \le k$. -/
theorem inclSubspace_eq_sup_harmonicSubspace {i k : ℕ} (hik : i ≤ k) :
    Grassmann.inclSubspace F V k i =
      ⨆ m ∈ Finset.range (i + 1), Grassmann.harmonicSubspace F V k m := by
  refine le_antisymm (fun g hg ↦ ?_) (iSup₂_le fun m hm ↦ ?_)
  · obtain ⟨h, hh, rfl⟩ := Grassmann.exists_decomp_inclSubspace hik hg
    exact Submodule.sum_mem _ fun m _ ↦
      Submodule.mem_iSup_of_mem m.1
        (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr m.isLt) (hh m))
  · exact (Grassmann.harmonicSubspace_le_inclSubspace k m).trans
      (Grassmann.inclSubspace_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hik)

end MatrixRowSpaceImplicit

/-- Identification of the real row space of `incMatrix F V i k` in `Grassmann.Space F V k` with
`Grassmann.inclSubspace F V k i`. -/
theorem rowSpace_incMatrix_eq_inclSubspace (F V : Type*) [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (i k : ℕ) :
    Submodule.span ℝ
        (Set.range fun S : Grassmann.Slice F V i ↦ WithLp.toLp 2 (incMatrix F V i k S)) =
      Grassmann.inclSubspace F V k i := by
  classical
  have hrow : ∀ S : Grassmann.Slice F V i, WithLp.toLp 2 (incMatrix F V i k S) =
      Grassmann.inclOp F V i k (WithLp.toLp 2 (Pi.single S 1)) := fun S ↦ by
    ext A; simp only [incMatrix_apply, Grassmann.inclOp_apply, Pi.single_apply]
    have hsum : (∑ I : Grassmann.Slice F V i,
        @ite ℝ (I.1 ≤ A.1) (Classical.propDecidable _) (if I = S then (1 : ℝ) else 0) 0) =
        ∑ I : Grassmann.Slice F V i,
          if I = S then @ite ℝ (S.1 ≤ A.1) (Classical.propDecidable _) (1 : ℝ) 0 else 0 :=
      Finset.sum_congr rfl fun I _ ↦ by by_cases hIS : I = S <;> simp [hIS]
    rw [hsum, Finset.sum_ite_eq' Finset.univ S]; simp
  rw [Grassmann.inclSubspace_def]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨S, rfl⟩; exact ⟨WithLp.toLp 2 (Pi.single S 1), (hrow S).symm⟩
  · rintro _ ⟨f, rfl⟩
    have hf : f = ∑ S : Grassmann.Slice F V i, f S • WithLp.toLp 2 (Pi.single S 1) := by
      ext T; simp [Finset.sum_apply, Pi.single_apply]
    rw [hf, map_sum]
    refine Submodule.sum_mem _ fun S _ ↦ ?_
    rw [map_smul, ← hrow S]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩)

/-- Row-space decomposition of $W_{i, k}$ into orthogonal harmonic subspaces: for $i \le k$,
$\mathrm{rowsp}(W_{i, k}) = U_0 \oplus U_1 \oplus \cdots \oplus U_i$. -/
theorem rowSpace_incMatrix_eq_sup_harmonic {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {i k : ℕ} (hik : i ≤ k) :
    Submodule.span ℝ
        (Set.range fun S : Grassmann.Slice F V i ↦ WithLp.toLp 2 (incMatrix F V i k S)) =
      ⨆ m ∈ Finset.range (i + 1), Grassmann.harmonicSubspace F V k m := by
  rw [rowSpace_incMatrix_eq_inclSubspace, inclSubspace_eq_sup_harmonicSubspace hik]

/-! ### 4. Generalized real-top $q$-Vandermonde incidence product -/

private lemma natCard_slice_sup_le_real {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {i j k : ℕ}
    (hkn : k ≤ Module.finrank F V) (S : Grassmann.Slice F V i) (T : Grassmann.Slice F V j) :
    (Nat.card {A : Grassmann.Slice F V k // S.1 ⊔ T.1 ≤ A.1} : ℝ) =
      qBinomReal (Nat.card F : ℝ)
        (((Module.finrank F V : ℝ) - i - j) + (Module.finrank F ↥(S.1 ⊓ T.1) : ℝ))
        ((Module.finrank F V : ℤ) - k) := by
  set n := Module.finrank F V; set u := Module.finrank F ↥(S.1 ⊓ T.1)
  have hu_le_j : u ≤ j := T.2 ▸ Submodule.finrank_mono inf_le_right
  have hsup : Module.finrank F ↥(S.1 ⊔ T.1) = i + j - u := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S.1 T.1
    rw [S.2, T.2] at hgrass; omega
  have hsup_le_n : i + j - u ≤ n := hsup ▸ Submodule.finrank_le (S.1 ⊔ T.1)
  set w := n - (i + j - u)
  have hcard_nat : Nat.card {A : Grassmann.Slice F V k // S.1 ⊔ T.1 ≤ A.1} =
      qBinom (Nat.card F) w (n - k) := by
    rcases le_or_gt (i + j - u) k with hle | hgt
    · have hbij : Nat.card {A : Grassmann.Slice F V k // S.1 ⊔ T.1 ≤ A.1} =
          Nat.card {A : Submodule F V // S.1 ⊔ T.1 ≤ A ∧ A ≤ ⊤ ∧
            Module.finrank F A = Module.finrank F ↥(S.1 ⊔ T.1) + (k - (i + j - u))} :=
        Nat.card_congr
          { toFun := fun A ↦ ⟨A.1.1, A.2, le_top, by rw [A.1.2, hsup, Nat.add_sub_of_le hle]⟩
            invFun := fun A ↦ ⟨⟨A.1, by rw [A.2.2.2, hsup, Nat.add_sub_of_le hle]⟩, A.2.1⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [hbij,
        Submodule.natCard_le_and_le_and_finrank_eq (le_top : S.1 ⊔ T.1 ≤ ⊤) (k - (i + j - u)),
        finrank_top, hsup, ← qBinom_symm (Nat.card F) (by omega : k - (i + j - u) ≤ w)]
      congr 1; omega
    · have hempty : IsEmpty {A : Grassmann.Slice F V k // S.1 ⊔ T.1 ≤ A.1} := ⟨fun A ↦ by
        have hle := Submodule.finrank_mono A.2; rw [A.1.2, hsup] at hle; omega⟩
      rw [Nat.card_eq_zero.mpr (Or.inl hempty), qBinom_eq_zero_of_lt _ (by omega : w < n - k)]
  have hw_cast : (w : ℝ) = ((n : ℝ) - i - j) + (u : ℝ) := by
    have h1 : (w : ℝ) = (n : ℝ) - ((i + j - u : ℕ) : ℝ) := Nat.cast_sub hsup_le_n
    have h2 : ((i + j - u : ℕ) : ℝ) = (i : ℝ) + j - u := by
      rw [Nat.cast_sub (by omega : u ≤ i + j), Nat.cast_add]
    linarith
  rw [hcard_nat, qBinom_natCast, ← qBinomReal_nat (two_le_card_ring F) w (n - k), hw_cast,
    show ((n - k : ℕ) : ℤ) = (n : ℤ) - k by omega]

section MatrixVandermonde

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Generalized real-top $q$-Vandermonde incidence product identity: for $j \le i \le k \le n$,
$W_{i, k} W_{j, k}^{\top} = \sum_{m=0}^j q^{m(k + m - i - j)} \binom{n - i - j}{n - k - m}_q
W_{m, i}^{\top} W_{m, j}$. -/
theorem incMatrix_mul_transpose_incMatrix {i j k : ℕ}
    (_hji : j ≤ i) (_hik : i ≤ k) (hkn : k ≤ Module.finrank F V) :
    incMatrix F V i k * (incMatrix F V j k)ᵀ =
      ∑ m ∈ Finset.range (j + 1),
        ((Nat.card F : ℝ) ^ ((m : ℤ) * ((k : ℤ) + m - i - j)) *
          qBinomReal (Nat.card F : ℝ) ((Module.finrank F V : ℝ) - i - j)
            ((Module.finrank F V : ℤ) - k - m)) •
          ((incMatrix F V m i)ᵀ * incMatrix F V m j) := by
  classical
  ext S T
  set q : ℝ := (Nat.card F : ℝ); set n := Module.finrank F V
  set u := Module.finrank F ↥(S.1 ⊓ T.1)
  have hu_le_j : u ≤ j := T.2 ▸ Submodule.finrank_mono inf_le_right
  have hlhs : (incMatrix F V i k * (incMatrix F V j k)ᵀ) S T =
      (Nat.card {A : Grassmann.Slice F V k // S.1 ⊔ T.1 ≤ A.1} : ℝ) := by
    rw [Matrix.mul_apply]
    have hterm : ∀ A : Grassmann.Slice F V k,
        incMatrix F V i k S A * (incMatrix F V j k)ᵀ A T =
          if S.1 ⊔ T.1 ≤ A.1 then (1 : ℝ) else 0 := fun A ↦ by
      rw [transpose_apply, incMatrix_apply, incMatrix_apply]
      by_cases hSA : S.1 ≤ A.1 <;> by_cases hTA : T.1 ≤ A.1 <;> simp [hSA, hTA, sup_le_iff]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hrhs_entry : ∀ m : ℕ, ((incMatrix F V m i)ᵀ * incMatrix F V m j) S T = qBinom q u m := by
    intro m; rw [Matrix.mul_apply]
    have hterm : ∀ M : Grassmann.Slice F V m,
        (incMatrix F V m i)ᵀ S M * incMatrix F V m j M T =
          if M.1 ≤ S.1 ∧ M.1 ≤ T.1 then (1 : ℝ) else 0 := fun M ↦ by
      rw [transpose_apply, incMatrix_apply, incMatrix_apply]
      by_cases hMS : M.1 ≤ S.1 <;> by_cases hMT : M.1 ≤ T.1 <;> simp [hMS, hMT]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    have hbij : Nat.card {M : Grassmann.Slice F V m // M.1 ≤ S.1 ∧ M.1 ≤ T.1} =
        Nat.card {M : Submodule F V // M ≤ S.1 ⊓ T.1 ∧ Module.finrank F M = m} :=
      Nat.card_congr
        { toFun := fun M ↦ ⟨M.1.1, le_inf M.2.1 M.2.2, M.1.2⟩
          invFun := fun M ↦ ⟨⟨M.1, M.2.2⟩, le_inf_iff.mp M.2.1⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [hbij, Submodule.natCard_le_and_finrank_eq (S.1 ⊓ T.1) m, qBinom_natCast]
  rw [hlhs, natCard_slice_sup_le_real hkn S T,
    qBinomReal_add_nat_eq_sum (one_lt_card_real F) ((n : ℝ) - i - j) u ((n : ℤ) - k),
    Matrix.sum_apply]
  rw [Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hu_le_j 1)) fun m _ hmu ↦ by
    rw [qBinom_eq_zero_of_lt _ (by rw [Finset.mem_range] at hmu; omega), mul_zero]]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, hrhs_entry m,
    show (((n : ℤ) - k) - (m : ℤ)) = (n : ℤ) - k - m by ring]
  congr 2
  rw [← Real.rpow_intCast q ((m : ℤ) * ((k : ℤ) + m - i - j))]
  congr 1; push_cast; ring

/-- Operator form of the generalized real-top $q$-Vandermonde incidence product for
$j \le i \le k \le \dim_F V$. -/
theorem inclOpAdj_comp_inclOp_eq_sum {i j k : ℕ}
    (hji : j ≤ i) (hik : i ≤ k) (hkn : k ≤ Module.finrank F V) (f : Grassmann.Space F V j) :
    Grassmann.inclOpAdj F V i k (Grassmann.inclOp F V j k f) =
      ∑ m ∈ Finset.range (j + 1),
        ((Nat.card F : ℝ) ^ ((m : ℤ) * ((k : ℤ) + m - i - j)) *
          qBinomReal (Nat.card F : ℝ) ((Module.finrank F V : ℝ) - i - j)
            ((Module.finrank F V : ℤ) - k - m)) •
          Grassmann.inclOp F V m i (Grassmann.inclOpAdj F V m j f) := by
  ext S
  have hmat := congr_fun (congr_arg (fun M ↦ M.mulVec (WithLp.ofLp f))
    (incMatrix_mul_transpose_incMatrix (F := F) (V := V) hji hik hkn)) S
  rw [← mulVec_mulVec, mulVec_transpose_incMatrix, mulVec_incMatrix, sum_mulVec] at hmat
  rw [hmat, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_mulVec, ← mulVec_mulVec, mulVec_incMatrix, mulVec_transpose_incMatrix]; rfl

end MatrixVandermonde

/-! ### 5. High-index harmonic vanishing and unrestricted Gram eigenvalues -/

/-- Whenever $\dim_F V < k + j$, the harmonic subspace `Grassmann.harmonicSubspace F V k j`
is trivial (`⊥`). -/
theorem harmonicSubspace_eq_bot_of_gt (F V : Type*) [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {k j : ℕ}
    (hgt : Module.finrank F V < k + j) :
    Grassmann.harmonicSubspace F V k j = ⊥ := by
  set n := Module.finrank F V
  rcases lt_or_ge n k with hnk | hkn
  · have hempty : IsEmpty (Grassmann.Slice F V k) :=
      ⟨fun A ↦ by have hle := Submodule.finrank_le A.1; rw [A.2] at hle; omega⟩
    rw [eq_bot_iff]; intro v _; ext A; exact hempty.elim A
  · rcases lt_or_ge k j with hkj | hjk
    · rw [eq_bot_iff]; intro v hv
      obtain ⟨f, rfl⟩ := Grassmann.harmonicSubspace_le_inclSubspace k j hv
      exact Grassmann.inclOp_eq_zero_of_lt F V hkj f
    · cases j with
      | zero => omega
      | succ m =>
        have htop : Grassmann.inclSubspace F V k (n - k) = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          rw [finrank_inclSubspace_eq (by omega : n - k ≤ k) (by omega),
            finrank_euclideanSpace, Grassmann.card_slice, qBinom_symm _ hkn]
        have hm_top : Grassmann.inclSubspace F V k m = ⊤ :=
          eq_top_iff.mpr (htop ▸ Grassmann.inclSubspace_mono (by omega : n - k ≤ m) (by omega))
        rw [Grassmann.harmonicSubspace_succ, hm_top, Submodule.top_orthogonal_eq_bot, inf_bot_eq]

section MatrixGramAndQuadForm

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Unrestricted Gram eigenvalue action of $W_{i, k}^{\top} W_{i, k}$ on
`Grassmann.harmonicSubspace F V k j` for all $i, j \le k$ and arbitrary ambient dimension
$\dim_F V$ (requiring no $2k \le \dim_F V$ restriction). -/
theorem inclOp_comp_inclOpAdj_of_mem_harmonic {k i j : ℕ}
    (hik : i ≤ k) (hjk : j ≤ k) {v : Grassmann.Space F V k}
    (hv : v ∈ Grassmann.harmonicSubspace F V k j) :
    Grassmann.inclOp F V i k (Grassmann.inclOpAdj F V i k v) =
      if j ≤ i then
        ((Nat.card F : ℝ) ^ (j * (k - i)) *
          (qBinom (Nat.card F) (k - j) (k - i) : ℝ) *
          (qBinom (Nat.card F) (Module.finrank F V - i - j) (k - i) : ℝ)) • v
      else 0 := by
  split_ifs with hji
  · set n := Module.finrank F V
    rcases lt_or_ge n (k + j) with hgt | hle
    · have hv0 : v = 0 := by rwa [harmonicSubspace_eq_bot_of_gt F V hgt, Submodule.mem_bot] at hv
      rw [hv0, map_zero, map_zero, smul_zero]
    · have hy_exists : ∃ y : Grassmann.Space F V j,
          (∀ m < j, Grassmann.inclOpAdj F V m j y = 0) ∧ v = Grassmann.inclOp F V j k y := by
        cases j with
        | zero => rcases hv with ⟨y, rfl⟩; exact ⟨y, fun m hm ↦ by omega, rfl⟩
        | succ j' =>
          obtain ⟨y, hyker, rfl⟩ :=
            Grassmann.mem_harmonicSubspace_succ_exists_ker (Nat.succ_pos j') hv
          exact ⟨y, fun m hm ↦ Grassmann.ker_inclOpAdj_mono (by omega) (by omega) hyker, rfl⟩
      obtain ⟨y, hyker, rfl⟩ := hy_exists
      rw [inclOpAdj_comp_inclOp_eq_sum hji hik (by omega : k ≤ n) y, Finset.sum_eq_single j]
      · rw [Grassmann.inclOpAdj_self_eq_id, map_smul, Grassmann.inclOp_comp_inclOp F V hji,
          smul_smul]
        have hpow : (Nat.card F : ℝ) ^ ((j : ℤ) * ((k : ℤ) + j - i - j)) =
            (Nat.card F : ℝ) ^ (j * (k - i)) := by
          rw [← zpow_natCast (Nat.card F : ℝ) (j * (k - i))]; congr 1; zify [hik]; ring
        have hqb1 : qBinomReal (Nat.card F : ℝ) ((n : ℝ) - i - j) ((n : ℤ) - k - j) =
            (qBinom (Nat.card F) (n - i - j) (k - i) : ℝ) := by
          rw [show (n : ℝ) - i - j = ((n - i - j : ℕ) : ℝ) by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)],
            show (n : ℤ) - k - j = ((n - k - j : ℕ) : ℤ) by omega,
            qBinomReal_nat (two_le_card_ring F),
            show n - k - j = n - i - j - (k - i) by omega,
            qBinom_symm (Nat.card F : ℝ) (by omega : k - i ≤ n - i - j)]
        have hqb2 : (qBinom (Nat.card F) (k - j) (i - j) : ℝ) =
            (qBinom (Nat.card F) (k - j) (k - i) : ℝ) := by
          rw [show i - j = k - j - (k - i) by omega,
            qBinom_symm (Nat.card F : ℝ) (by omega : k - i ≤ k - j)]
        rw [hpow, hqb1, hqb2]; congr 1; ring
      · intro m hm hmj
        rw [hyker m (by have := Finset.mem_range.mp hm; omega), map_zero, smul_zero]
      · intro hj; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hj
  · exact Grassmann.inclOp_comp_inclOpAdj_eq_zero_of_lt hjk (not_le.mp hji) hv

/-- Matrix `mulVec` form of the unrestricted Gram eigenvalue action of $W_{i, k}^{\top} W_{i, k}$
on `Grassmann.harmonicSubspace F V k j` for all $i, j \le k$. -/
theorem incMatrix_transpose_mul_incMatrix_mulVec {k i j : ℕ}
    (hik : i ≤ k) (hjk : j ≤ k) {v : Grassmann.Space F V k}
    (hv : v ∈ Grassmann.harmonicSubspace F V k j) :
    ((incMatrix F V i k)ᵀ * incMatrix F V i k).mulVec (WithLp.ofLp v) =
      if j ≤ i then
        ((Nat.card F : ℝ) ^ (j * (k - i)) *
          (qBinom (Nat.card F) (k - j) (k - i) : ℝ) *
          (qBinom (Nat.card F) (Module.finrank F V - i - j) (k - i) : ℝ)) • WithLp.ofLp v
      else 0 := by
  rw [← mulVec_mulVec, mulVec_incMatrix, mulVec_transpose_incMatrix,
    inclOp_comp_inclOpAdj_of_mem_harmonic hik hjk hv]
  split_ifs <;> rfl

/-! ### 6. Degree-$d$ disjointness quadratic form identity -/

/-- Matrix decomposition $W_{d, k}^{\top} \overline{W}_{d, d} W_{d, k} =
\sum_{i=0}^d (-1)^i q^{\binom{i}{2}} \binom{k - i}{d - i}_q^2 W_{i, k}^{\top} W_{i, k}$ for
$d \le k$. -/
theorem incMatrix_transpose_mul_disjMatrix_mul_incMatrix {d k : ℕ} (_hdk : d ≤ k) :
    (incMatrix F V d k)ᵀ * disjMatrix F V d d * incMatrix F V d k =
      ∑ i ∈ Finset.range (d + 1),
        ((-1 : ℝ) ^ i * (Nat.card F : ℝ) ^ (i.choose 2) *
          (qBinom (Nat.card F) (k - i) (d - i) : ℝ) ^ 2) •
          ((incMatrix F V i k)ᵀ * incMatrix F V i k) := by
  rw [disjMatrix_eq_sum F V d d, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hmul := incMatrix_mul_incMatrix (F := F) (V := V) hid k
  have htr : (incMatrix F V d k)ᵀ * (incMatrix F V i d)ᵀ =
      (qBinom (Nat.card F) (k - i) (d - i) : ℝ) • (incMatrix F V i k)ᵀ := by
    rw [← Matrix.transpose_mul, hmul, Matrix.transpose_smul]
  rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, htr, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_assoc, hmul, Matrix.mul_smul, smul_smul, smul_smul]
  congr 1; ring

private lemma qBinom_quadForm_factor {q n k d r i : ℕ} (hq : 2 ≤ q) (hri : r ≤ i)
    (hid : i ≤ d) (hdk : d ≤ k) (h2k : 2 * k ≤ n) :
    (qBinom q (k - i) (d - i) : ℝ) ^ 2 * (qBinom q (k - r) (k - i) : ℝ) *
        (qBinom q (n - i - r) (k - i) : ℝ) =
      (qBinom q (k - r) (d - r) : ℝ) * (qBinom q (n - d - r) (k - d) : ℝ) *
        ((qBinom q (d - r) (i - r) : ℝ) * (qBinom q (n - i - r) (d - i) : ℝ)) := by
  have hp1 : qBinom q (k - r) (k - i) * qBinom q (k - i) (d - i) =
      qBinom q (k - r) (d - r) * qBinom q (d - r) (i - r) := by
    have h := qBinom_mul_qBinom_sub hq (m := k - r) (r := i - r) (s := k - d) (by omega)
    have s1 : qBinom q (k - r) (i - r) = qBinom q (k - r) (k - i) := by
      rw [← qBinom_symm q (by omega : i - r ≤ k - r), show k - r - (i - r) = k - i by omega]
    have s2 : qBinom q (k - i) (k - d) = qBinom q (k - i) (d - i) := by
      rw [← qBinom_symm q (by omega : d - i ≤ k - i), show k - i - (d - i) = k - d by omega]
    have s3 : qBinom q (k - r) (k - d) = qBinom q (k - r) (d - r) := by
      rw [← qBinom_symm q (by omega : d - r ≤ k - r), show k - r - (d - r) = k - d by omega]
    rw [show k - r - (i - r) = k - i by omega, show k - r - (k - d) = d - r by omega,
      s1, s2, s3] at h
    exact h
  have hp2 : qBinom q (n - i - r) (k - i) * qBinom q (k - i) (d - i) =
      qBinom q (n - i - r) (d - i) * qBinom q (n - d - r) (k - d) := by
    have h := qBinom_mul_qBinom_sub hq (m := n - i - r) (r := d - i) (s := n - k - r) (by omega)
    have s1 : qBinom q (n - d - r) (n - k - r) = qBinom q (n - d - r) (k - d) := by
      rw [← qBinom_symm q (by omega : k - d ≤ n - d - r),
        show n - d - r - (k - d) = n - k - r by omega]
    have s2 : qBinom q (n - i - r) (n - k - r) = qBinom q (n - i - r) (k - i) := by
      rw [← qBinom_symm q (by omega : k - i ≤ n - i - r),
        show n - i - r - (k - i) = n - k - r by omega]
    rw [show n - i - r - (d - i) = n - d - r by omega,
      show n - i - r - (n - k - r) = k - i by omega, s1, s2] at h
    exact h.symm
  have hprod : (qBinom q (k - i) (d - i) ^ 2 * qBinom q (k - r) (k - i) *
        qBinom q (n - i - r) (k - i) : ℕ) =
      qBinom q (k - r) (d - r) * qBinom q (n - d - r) (k - d) *
        (qBinom q (d - r) (i - r) * qBinom q (n - i - r) (d - i)) := by
    calc
      qBinom q (k - i) (d - i) ^ 2 * qBinom q (k - r) (k - i) * qBinom q (n - i - r) (k - i) =
        (qBinom q (k - r) (k - i) * qBinom q (k - i) (d - i)) *
          (qBinom q (n - i - r) (k - i) * qBinom q (k - i) (d - i)) := by ring
      _ = _ := by rw [hp1, hp2]; ring
  simp only [← qBinom_natCast]
  exact_mod_cast hprod

private lemma quadForm_coeff_eq_shanB {q n k d r : ℕ} (hq : 2 ≤ q) (hrd : r ≤ d)
    (hdk : d ≤ k) (h2k : 2 * k ≤ n) :
    (∑ i ∈ Finset.Icc r d,
      (-1 : ℝ) ^ i * (q : ℝ) ^ (i.choose 2) * (qBinom q (k - i) (d - i) : ℝ) ^ 2 *
        ((q : ℝ) ^ (r * (k - i)) * (qBinom q (k - r) (k - i) : ℝ) *
          (qBinom q (n - i - r) (k - i) : ℝ))) =
      shanB q n k d r := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hchoose : ∀ m : ℕ, 2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := fun m ↦ by
    cases m with
    | zero => simp
    | succ m' =>
      have hnat : 2 * (m' + 1).choose 2 = (m' + 1) * m' := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel,
          Nat.mul_div_cancel' (mul_comm m' (m' + 1) ▸ (Nat.even_mul_succ_self m').two_dvd)]
      have hint : (2 * (m' + 1).choose 2 : ℤ) = ((m' + 1 : ℕ) : ℤ) * (m' : ℤ) := by
        exact_mod_cast hnat
      push_cast at hint ⊢; linarith
  have hterm : ∀ i ∈ Finset.Icc r d,
      (-1 : ℝ) ^ i * (q : ℝ) ^ (i.choose 2) * (qBinom q (k - i) (d - i) : ℝ) ^ 2 *
        ((q : ℝ) ^ (r * (k - i)) * (qBinom q (k - r) (k - i) : ℝ) *
          (qBinom q (n - i - r) (k - i) : ℝ)) =
      ((-1 : ℝ) ^ r * (q : ℝ) ^ ((k : ℤ) * r - ((r + 1).choose 2 : ℤ)) *
        (qBinom q (k - r) (d - r) : ℝ) * (qBinom q (n - d - r) (k - d) : ℝ)) *
        ((-1 : ℝ) ^ (i - r) * (q : ℝ) ^ ((i - r).choose 2) *
          (qBinom q (d - r) (i - r) : ℝ) * (qBinom q (n - i - r) (d - i) : ℝ)) := by
    intro i hi
    obtain ⟨hri, hid⟩ := Finset.mem_Icc.mp hi
    have hsign : (-1 : ℝ) ^ i = (-1 : ℝ) ^ r * (-1 : ℝ) ^ (i - r) := by
      rw [← pow_add, Nat.add_sub_of_le hri]
    have hexp_eq : (i.choose 2 : ℤ) + (r * (k - i) : ℕ) =
        ((k : ℤ) * r - ((r + 1).choose 2 : ℤ)) + ((i - r).choose 2 : ℤ) := by
      have h1 := hchoose i
      have h2 := hchoose (r + 1); push_cast at h2
      have h3 := hchoose (i - r); rw [Int.ofNat_sub hri] at h3
      rw [Nat.cast_mul, Int.ofNat_sub (hid.trans hdk)]
      have h2eq : 2 * ((i.choose 2 : ℤ) + (r : ℤ) * ((k : ℤ) - i)) =
          2 * (((k : ℤ) * r - ((r + 1).choose 2 : ℤ)) + ((i - r).choose 2 : ℤ)) := by
        linear_combination h1 + h2 - h3
      omega
    have hpow : (q : ℝ) ^ (i.choose 2) * (q : ℝ) ^ (r * (k - i)) =
        (q : ℝ) ^ ((k : ℤ) * r - ((r + 1).choose 2 : ℤ)) * (q : ℝ) ^ ((i - r).choose 2) := by
      rw [← pow_add, ← zpow_natCast (q : ℝ) (i.choose 2 + r * (k - i)),
        ← zpow_natCast (q : ℝ) ((i - r).choose 2), ← zpow_add₀ hq0]
      rw [Nat.cast_add, hexp_eq]
    have hqb := qBinom_quadForm_factor hq hri hid hdk h2k
    calc
      (-1 : ℝ) ^ i * (q : ℝ) ^ (i.choose 2) * (qBinom q (k - i) (d - i) : ℝ) ^ 2 *
          ((q : ℝ) ^ (r * (k - i)) * (qBinom q (k - r) (k - i) : ℝ) *
            (qBinom q (n - i - r) (k - i) : ℝ)) =
        (-1 : ℝ) ^ i * ((q : ℝ) ^ (i.choose 2) * (q : ℝ) ^ (r * (k - i))) *
          ((qBinom q (k - i) (d - i) : ℝ) ^ 2 * (qBinom q (k - r) (k - i) : ℝ) *
            (qBinom q (n - i - r) (k - i) : ℝ)) := by ring
      _ = _ := by rw [hsign, hpow, hqb]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    sum_qBinom_e11 hq hrd (by omega : 2 * d ≤ n + 1), shanB_def]
  have hpow_merge : (q : ℝ) ^ ((k : ℤ) * r - ((r + 1).choose 2 : ℤ)) * (q : ℝ) ^ ((d - r) ^ 2) =
      (q : ℝ) ^ ((k : ℤ) * r + ((d : ℤ) - r) ^ 2 - ((r + 1).choose 2 : ℤ)) := by
    rw [← zpow_natCast (q : ℝ) ((d - r) ^ 2), ← zpow_add₀ hq0]
    congr 1; rw [Nat.cast_pow, Int.ofNat_sub hrd]; ring
  linear_combination (-1 : ℝ) ^ r * (qBinom q (k - r) (d - r) : ℝ) *
    (qBinom q (n - d - r) (d - r) : ℝ) * (qBinom q (n - d - r) (k - d) : ℝ) * hpow_merge

/-- Spectral expansion of the degree-$d$ disjointness quadratic form
`⟪inclOpAdj F V d k h, disjOp F V d d (inclOpAdj F V d k h)⟫` in terms of `shanB` and harmonic
projection norms for $d \le k$ and $2k \le \dim_F V$. -/
theorem quadForm_disjOp_inclOpAdj {d k : ℕ}
    (hdk : d ≤ k) (h2k : 2 * k ≤ Module.finrank F V) (h : Grassmann.Space F V k) :
    ⟪Grassmann.inclOpAdj F V d k h,
        Grassmann.disjOp F V d d (Grassmann.inclOpAdj F V d k h)⟫ =
      ∑ r ∈ Finset.range (d + 1),
        shanB (Nat.card F) (Module.finrank F V) k d r * ‖Grassmann.harmonicProj k r h‖ ^ 2 := by
  set q := Nat.card F; set n := Module.finrank F V
  rw [Grassmann.inner_disjOp_self_eq_sum_norm_sq_inclOpAdj]
  have hexpand : ∀ i ∈ Finset.range (d + 1),
      (-1 : ℝ) ^ i * (q : ℝ) ^ (i.choose 2) *
        ‖Grassmann.inclOpAdj F V i d (Grassmann.inclOpAdj F V d k h)‖ ^ 2 =
      ∑ r ∈ Finset.range (d + 1),
        if r ≤ i then
          (-1 : ℝ) ^ i * (q : ℝ) ^ (i.choose 2) * (qBinom q (k - i) (d - i) : ℝ) ^ 2 *
            ((q : ℝ) ^ (r * (k - i)) * (qBinom q (k - r) (k - i) : ℝ) *
              (qBinom q (n - i - r) (k - i) : ℝ)) * ‖Grassmann.harmonicProj k r h‖ ^ 2
        else 0 := by
    intro i hi
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Grassmann.inclOpAdj_comp_inclOpAdj F V hid h, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, Grassmann.norm_sq_inclOpAdj_eq_sum_harmonicProj h2k (hid.trans hdk) h,
      Finset.mul_sum, Finset.mul_sum]
    have hsub : (∑ r ∈ Finset.range (i + 1), (-1 : ℝ) ^ i * (q : ℝ) ^ (i.choose 2) *
          ((qBinom q (k - i) (d - i) : ℝ) ^ 2 *
            ((q : ℝ) ^ (r * (k - i)) * (qBinom q (k - r) (k - i) : ℝ) *
              (qBinom q (n - i - r) (k - i) : ℝ) * ‖Grassmann.harmonicProj k r h‖ ^ 2))) =
        ∑ r ∈ Finset.range (i + 1),
          if r ≤ i then
            (-1 : ℝ) ^ i * (q : ℝ) ^ (i.choose 2) * (qBinom q (k - i) (d - i) : ℝ) ^ 2 *
              ((q : ℝ) ^ (r * (k - i)) * (qBinom q (k - r) (k - i) : ℝ) *
                (qBinom q (n - i - r) (k - i) : ℝ)) * ‖Grassmann.harmonicProj k r h‖ ^ 2
          else 0 :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) h]
        ring
    rw [hsub]
    exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hid)) fun r _ hri ↦ by
      simp [show ¬ r ≤ i by rw [Finset.mem_range] at hri; omega]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hfilter : (Finset.range (d + 1)).filter (fun i ↦ r ≤ i) = Finset.Icc r d := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  rw [← Finset.sum_filter, hfilter, ← Finset.sum_mul,
    quadForm_coeff_eq_shanB (two_le_card_ring F) hrd hdk h2k]

/-- Explicit $q$-binomial form of the degree-$d$ disjointness quadratic form on operators for
$d \le k$ and $2k \le \dim_F V$. -/
theorem quadForm_disjOp_inclOpAdj_explicit {d k : ℕ}
    (hdk : d ≤ k) (h2k : 2 * k ≤ Module.finrank F V) (h : Grassmann.Space F V k) :
    ⟪Grassmann.inclOpAdj F V d k h,
        Grassmann.disjOp F V d d (Grassmann.inclOpAdj F V d k h)⟫ =
      ∑ r ∈ Finset.range (d + 1),
        (-1 : ℝ) ^ r *
          (Nat.card F : ℝ) ^ ((k : ℤ) * r + ((d : ℤ) - r) ^ 2 - ((r + 1).choose 2 : ℤ)) *
          (qBinom (Nat.card F) (k - r) (d - r) : ℝ) *
          (qBinom (Nat.card F) (Module.finrank F V - d - r) (d - r) : ℝ) *
          (qBinom (Nat.card F) (Module.finrank F V - d - r) (k - d) : ℝ) *
          ‖Grassmann.harmonicProj k r h‖ ^ 2 := by
  rw [quadForm_disjOp_inclOpAdj hdk h2k h]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [shanB_def]

/-- Matrix `dotProduct` / `mulVec` form of the degree-$d$ disjointness quadratic form
$(W_{d, k} \vec{h})^{\top} \overline{W}_{d, d} (W_{d, k} \vec{h})$ in terms of `shanB` for
$d \le k$ and $2k \le \dim_F V$. -/
theorem quadForm_disjMatrix_incMatrix {d k : ℕ}
    (hdk : d ≤ k) (h2k : 2 * k ≤ Module.finrank F V) (h : Grassmann.Space F V k) :
    dotProduct ((incMatrix F V d k).mulVec (WithLp.ofLp h))
        ((disjMatrix F V d d).mulVec ((incMatrix F V d k).mulVec (WithLp.ofLp h))) =
      ∑ r ∈ Finset.range (d + 1),
        shanB (Nat.card F) (Module.finrank F V) k d r * ‖Grassmann.harmonicProj k r h‖ ^ 2 := by
  rw [mulVec_incMatrix, mulVec_disjMatrix, ← quadForm_disjOp_inclOpAdj hdk h2k h,
    Grassmann.inner_space_eq]; rfl

/-- Explicit $q$-binomial form of the matrix quadratic form
$(W_{d, k} \vec{h})^{\top} \overline{W}_{d, d} (W_{d, k} \vec{h})$ for $d \le k$ and
$2k \le \dim_F V$. -/
theorem quadForm_disjMatrix_incMatrix_explicit {d k : ℕ}
    (hdk : d ≤ k) (h2k : 2 * k ≤ Module.finrank F V) (h : Grassmann.Space F V k) :
    dotProduct ((incMatrix F V d k).mulVec (WithLp.ofLp h))
        ((disjMatrix F V d d).mulVec ((incMatrix F V d k).mulVec (WithLp.ofLp h))) =
      ∑ r ∈ Finset.range (d + 1),
        (-1 : ℝ) ^ r *
          (Nat.card F : ℝ) ^ ((k : ℤ) * r + ((d : ℤ) - r) ^ 2 - ((r + 1).choose 2 : ℤ)) *
          (qBinom (Nat.card F) (k - r) (d - r) : ℝ) *
          (qBinom (Nat.card F) (Module.finrank F V - d - r) (d - r) : ℝ) *
          (qBinom (Nat.card F) (Module.finrank F V - d - r) (k - d) : ℝ) *
          ‖Grassmann.harmonicProj k r h‖ ^ 2 := by
  rw [quadForm_disjMatrix_incMatrix hdk h2k h]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [shanB_def]

end MatrixGramAndQuadForm

end Papers.arxiv_2411_17985
