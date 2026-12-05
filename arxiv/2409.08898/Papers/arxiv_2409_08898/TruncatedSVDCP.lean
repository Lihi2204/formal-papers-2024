module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Appelo, Yingda Cheng, "Kraus is
   King: High-order Completely Positive and Trace Preserving (CPTP) Low Rank Method for the
   Lindblad Master Equation", arXiv:2409.08898, https://arxiv.org/abs/2409.08898. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08898.LindbladIF
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Truncated SVD Kraus Representation and Complete Positivity

Formalizes the spectral / singular value truncation operator $\mathcal{T}_{\epsilon, r_{\max}}[A]$
for Hermitian positive semidefinite (SPSD) matrices, proves that it admits a single-Kraus-operator
conjugation representation $A \mapsto (U D U^\dagger) A (U D U^\dagger)^\dagger$ and is therefore
completely positive (Theorem 1 of `arXiv:2409.08898`), establishes rank, trace, Frobenius tail
error, and exact-recovery properties, and constructs the truncated Cholesky factor
$V_1 V_1^\dagger = \mathcal{T}_{\epsilon, r_{\max}}[W W^\dagger]$ together with block column
concatenation identities for sums of low-rank factors.

## Main declarations

- `Papers.arxiv_2409_08898.tailSingularSq`, `Papers.arxiv_2409_08898.exists_tailSingularSq_le`,
  `Papers.arxiv_2409_08898.epsTruncRank`, `Papers.arxiv_2409_08898.svdTruncRank`:
  tail squared singular value energy $\sum_{j \ge r} \sigma_j^2$, energy-threshold rank
  $r_\epsilon$, and combined truncation rank $r = \min(r_\epsilon, r_{\max})$.
- `Papers.arxiv_2409_08898.truncProjDiag`, `Papers.arxiv_2409_08898.spsdTruncKrausOp`,
  `Papers.arxiv_2409_08898.spsdTruncatedSVD`: spectral truncation projection $D$, Kraus
  operator $U D U^\dagger$, and truncated SVD operator
  $\mathcal{T}_{\epsilon, r_{\max}}[A] = U D \Lambda D^\dagger U^\dagger$.
- `Papers.arxiv_2409_08898.spsdTruncatedSVD_eq_kraus`,
  `Papers.arxiv_2409_08898.spsdTruncatedSVD_krausMap_isCompletelyPositive`: Kraus representation
  and complete positivity of $\mathcal{T}_{\epsilon, r_{\max}}$ (Theorem 1).
- `Papers.arxiv_2409_08898.spsdTruncatedSVD_posSemidef`,
  `Papers.arxiv_2409_08898.spsdTruncatedSVD_isHermitian`,
  `Papers.arxiv_2409_08898.rank_spsdTruncatedSVD_le`,
  `Papers.arxiv_2409_08898.trace_re_spsdTruncatedSVD_le`,
  `Papers.arxiv_2409_08898.frobenius_norm_sub_spsdTruncatedSVD_sq`,
  `Papers.arxiv_2409_08898.spsdTruncatedSVD_eq_self_of_zero_tol`: structural properties of
  SPSD spectral truncation.
- `Papers.arxiv_2409_08898.spsdLowRankFactor`,
  `Papers.arxiv_2409_08898.spsdLowRankFactor_mul_conjTranspose`,
  `Papers.arxiv_2409_08898.appendCols`, `Papers.arxiv_2409_08898.appendCols_mul_conjTranspose`,
  `Papers.arxiv_2409_08898.blockCols`, `Papers.arxiv_2409_08898.blockCols_mul_conjTranspose`:
  truncated Cholesky factor reconstruction and horizontal column concatenation identities.

## Source correspondence

Compiled source `main.tex` (`arXiv:2409.08898`):
- Subsection *Truncated SVD is a CP Map* (lines 172–174): `tailSingularSq`, `epsTruncRank`,
  `svdTruncRank`, `appendCols`, `blockCols`, and `blockCols_mul_conjTranspose`
  ($\mathbf{R} = W W^\dagger = \sum_j R_j R_j^\dagger$).
- Theorem 1 (lines 176–189): `spsdTruncatedSVD_eq_kraus` and
  `spsdTruncatedSVD_krausMap_isCompletelyPositive`.
- Subsection *CPTP Low Rank IF Scheme* (lines 202–204): `spsdLowRankFactor`,
  `spsdLowRankFactor_mul_conjTranspose`
  ($V_1 V_1^\dagger = \mathcal{T}_{\epsilon, r_{\max}}[W W^\dagger]$),
  and `spsdTruncatedSVD_eq_self_of_zero_tol` ($\epsilon = 0$ exact truncation).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2409_08898

section TruncationRank

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Tail squared singular value energy $\sum_{j = r}^{N - 1} \sigma_j^2$ of an SPSD matrix $A$,
ordered non-increasingly via `hA.1.eigenvalues₀`. -/
def tailSingularSq {A : Matrix n n ℂ} (hA : A.PosSemidef) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ r ≤ j.1),
    (hA.1.eigenvalues₀ j) ^ 2

/-- The tail squared singular value energy is always non-negative. -/
theorem tailSingularSq_nonneg {A : Matrix n n ℂ} (hA : A.PosSemidef) (r : ℕ) :
    0 ≤ tailSingularSq hA r := by
  rw [tailSingularSq]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- Truncating at rank $r \ge \mathrm{card}(n)$ leaves zero tail singular value energy. -/
theorem tailSingularSq_eq_zero_of_card_le {A : Matrix n n ℂ} (hA : A.PosSemidef)
    {r : ℕ} (hr : Fintype.card n ≤ r) :
    tailSingularSq hA r = 0 := by
  rw [tailSingularSq]
  have hempty : Finset.univ.filter (fun j : Fin (Fintype.card n) ↦ r ≤ j.1) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_le]
    exact lt_of_lt_of_le j.2 hr
  rw [hempty, Finset.sum_empty]

/-- Tail squared singular value energy is antitone in the truncation rank $r$. -/
theorem tailSingularSq_anti {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    Antitone (tailSingularSq hA) := by
  intro r₁ r₂ hr
  rw [tailSingularSq, tailSingularSq]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact le_trans hr hj

/-- There always exists a rank $r \le \mathrm{card}(n)$ whose tail squared singular value energy is
at most $\epsilon^2$. -/
theorem exists_tailSingularSq_le {A : Matrix n n ℂ} (hA : A.PosSemidef) (ε : ℝ) :
    ∃ r ≤ Fintype.card n, tailSingularSq hA r ≤ ε ^ 2 :=
  ⟨Fintype.card n, le_rfl, by
    rw [tailSingularSq_eq_zero_of_card_le hA le_rfl]
    exact sq_nonneg ε⟩

/-- Energy-threshold rank $r_\epsilon$: the smallest integer $r$ such that
$\sum_{j \ge r} \sigma_j^2 \le \epsilon^2$. -/
def epsTruncRank {A : Matrix n n ℂ} (hA : A.PosSemidef) (ε : ℝ) : ℕ :=
  Nat.find (exists_tailSingularSq_le hA ε)

theorem epsTruncRank_le_card {A : Matrix n n ℂ} (hA : A.PosSemidef) (ε : ℝ) :
    epsTruncRank hA ε ≤ Fintype.card n :=
  (Nat.find_spec (exists_tailSingularSq_le hA ε)).1

theorem tailSingularSq_epsTruncRank_le {A : Matrix n n ℂ} (hA : A.PosSemidef) (ε : ℝ) :
    tailSingularSq hA (epsTruncRank hA ε) ≤ ε ^ 2 :=
  (Nat.find_spec (exists_tailSingularSq_le hA ε)).2

theorem epsTruncRank_le_of_tailSingularSq_le {A : Matrix n n ℂ} (hA : A.PosSemidef)
    {ε : ℝ} {r : ℕ} (hr : tailSingularSq hA r ≤ ε ^ 2) :
    epsTruncRank hA ε ≤ r := by
  by_cases hrc : r ≤ Fintype.card n
  · exact Nat.find_min' (exists_tailSingularSq_le hA ε) ⟨hrc, hr⟩
  · exact (epsTruncRank_le_card hA ε).trans (le_of_not_ge hrc)

/-- Combined SVD truncation rank $r = \min(r_\epsilon, r_{\max})$. -/
def svdTruncRank {A : Matrix n n ℂ} (hA : A.PosSemidef) (ε : ℝ) (rmax : ℕ) : ℕ :=
  min (epsTruncRank hA ε) rmax

@[simp, grind =]
theorem svdTruncRank_eq {A : Matrix n n ℂ} (hA : A.PosSemidef) (ε : ℝ) (rmax : ℕ) :
    svdTruncRank hA ε rmax = min (epsTruncRank hA ε) rmax := by
  simp [svdTruncRank]

theorem svdTruncRank_le_epsTruncRank {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (ε : ℝ) (rmax : ℕ) :
    svdTruncRank hA ε rmax ≤ epsTruncRank hA ε :=
  min_le_left _ _

theorem svdTruncRank_le_rmax {A : Matrix n n ℂ} (hA : A.PosSemidef) (ε : ℝ) (rmax : ℕ) :
    svdTruncRank hA ε rmax ≤ rmax :=
  min_le_right _ _

theorem svdTruncRank_le_card {A : Matrix n n ℂ} (hA : A.PosSemidef) (ε : ℝ) (rmax : ℕ) :
    svdTruncRank hA ε rmax ≤ Fintype.card n :=
  (svdTruncRank_le_epsTruncRank hA ε rmax).trans (epsTruncRank_le_card hA ε)

theorem tailSingularSq_svdTruncRank_le_of_le {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (ε : ℝ) {rmax : ℕ} (hrmax : epsTruncRank hA ε ≤ rmax) :
    tailSingularSq hA (svdTruncRank hA ε rmax) ≤ ε ^ 2 := by
  have heq : svdTruncRank hA ε rmax = epsTruncRank hA ε := min_eq_left hrmax
  rw [heq]
  exact tailSingularSq_epsTruncRank_le hA ε

end TruncationRank

section TruncatedSVDAndKraus

/-- Diagonal spectral truncation projector $D = \mathrm{diag}(1, \ldots, 1, 0, \ldots, 0)$ keeping
the top $r$ spectral indices in the non-increasing eigenvalue ordering. -/
def truncProjDiag (n : Type*) [Fintype n] [DecidableEq n] (r : ℕ) : Matrix n n ℂ :=
  Matrix.diagonal fun i ↦
    if ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i).1 < r then 1 else 0

variable {n : Type*} [Fintype n] [DecidableEq n]

@[simp, grind =]
theorem truncProjDiag_apply (r : ℕ) (i j : n) :
    truncProjDiag n r i j =
      if i = j then
        (if ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i).1 < r
         then 1 else 0)
      else 0 := by
  rw [truncProjDiag, Matrix.diagonal_apply]

/-- The diagonal truncation projector is self-adjoint: $D^\dagger = D$. -/
theorem truncProjDiag_conjTranspose (r : ℕ) :
    (truncProjDiag n r)ᴴ = truncProjDiag n r := by
  ext i j
  rw [Matrix.conjTranspose_apply, truncProjDiag_apply, truncProjDiag_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    split_ifs <;> simp
  · simp [hij, Ne.symm hij]

/-- The diagonal truncation projector is Hermitian. -/
theorem truncProjDiag_isHermitian (r : ℕ) :
    (truncProjDiag n r).IsHermitian :=
  truncProjDiag_conjTranspose r

/-- The diagonal truncation projector is idempotent: $D^2 = D$. -/
theorem truncProjDiag_mul_self (r : ℕ) :
    truncProjDiag n r * truncProjDiag n r = truncProjDiag n r := by
  rw [truncProjDiag, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  split_ifs <;> simp

/-- The rank of the diagonal truncation projector $D$ is at most $r$. -/
theorem rank_truncProjDiag_le (r : ℕ) :
    (truncProjDiag n r).rank ≤ r := by
  rw [truncProjDiag, Matrix.rank_diagonal]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hcard :
      Fintype.card {i : n // (if (e.symm i).1 < r then (1 : ℂ) else 0) ≠ 0} =
        Fintype.card {j : Fin (Fintype.card n) // j.1 < r} := by
    refine Fintype.card_congr ?_
    refine
      { toFun := fun x ↦ ⟨e.symm x.1, by
          have hx := x.2
          split_ifs at hx with hlt
          · exact hlt
          · exact absurd rfl hx⟩
        invFun := fun y ↦ ⟨e y.1, by
          simp only [Equiv.symm_apply_apply, y.2, ↓reduceIte, ne_eq, one_ne_zero,
            not_false_eq_true]⟩
        left_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1) }
  rw [hcard]
  have hsub :
      Fintype.card {j : Fin (Fintype.card n) // j.1 < r} ≤
        Fintype.card (Fin r) := by
    refine Fintype.card_le_of_injective
      (fun y : {j : Fin (Fintype.card n) // j.1 < r} ↦ (⟨y.1.1, y.2⟩ : Fin r)) ?_
    intro y₁ y₂ h
    have h' : (⟨y₁.1.1, y₁.2⟩ : Fin r) = ⟨y₂.1.1, y₂.2⟩ := h
    exact Subtype.ext (Fin.ext (Fin.mk.inj_iff.mp h'))
  simpa using hsub

/-- Kraus operator $K_{\epsilon, r_{\max}} = U D U^\dagger$ realizing the truncated SVD of an
SPSD matrix $A = U \Lambda U^\dagger$. -/
def spsdTruncKrausOp {A : Matrix n n ℂ} (hA : A.PosSemidef) (ε : ℝ) (rmax : ℕ) :
    Matrix n n ℂ :=
  (hA.1.eigenvectorUnitary : Matrix n n ℂ) * truncProjDiag n (svdTruncRank hA ε rmax) *
    (hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ

/-- Truncated SVD operator $\mathcal{T}_{\epsilon, r_{\max}}[A] = U D \Lambda D^\dagger U^\dagger$
for an SPSD matrix $A = U \Lambda U^\dagger$. -/
def spsdTruncatedSVD {A : Matrix n n ℂ} (hA : A.PosSemidef) (ε : ℝ) (rmax : ℕ) :
    Matrix n n ℂ :=
  (hA.1.eigenvectorUnitary : Matrix n n ℂ) * truncProjDiag n (svdTruncRank hA ε rmax) *
    Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i : ℂ)) *
    (truncProjDiag n (svdTruncRank hA ε rmax))ᴴ *
    (hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ

private theorem spectral_eq_mul_diagonal {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
    hA.spectral_theorem

private theorem diag_sandwich_eq (r : ℕ) (v : n → ℂ) :
    truncProjDiag n r * Matrix.diagonal v * (truncProjDiag n r)ᴴ =
      Matrix.diagonal fun i ↦
        if ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i).1 < r
        then v i else 0 := by
  rw [truncProjDiag_conjTranspose, truncProjDiag, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  split_ifs <;> simp

/-- **Theorem 1** (`arXiv:2409.08898`): For an SPSD matrix $A$, the truncated SVD operator
$\mathcal{T}_{\epsilon, r_{\max}}[A]$ has the single-term Kraus form
$(U D U^\dagger) A (U D U^\dagger)^\dagger$. -/
theorem spsdTruncatedSVD_eq_kraus {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (ε : ℝ) (rmax : ℕ) :
    spsdTruncatedSVD hA ε rmax =
      spsdTruncKrausOp hA ε rmax * A * (spsdTruncKrausOp hA ε rmax)ᴴ := by
  set U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ)
  set D : Matrix n n ℂ := truncProjDiag n (svdTruncRank hA ε rmax)
  set Λ : Matrix n n ℂ := Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i : ℂ))
  have hspec : A = U * Λ * Uᴴ := spectral_eq_mul_diagonal hA.1
  have hUstarU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  have hKstar : (spsdTruncKrausOp hA ε rmax)ᴴ = U * Dᴴ * Uᴴ := by
    rw [spsdTruncKrausOp]
    simp only [U, D, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [spsdTruncatedSVD, hKstar, spsdTruncKrausOp]
  calc
    U * D * Λ * Dᴴ * Uᴴ
        = U * D * (1 * Λ * 1) * Dᴴ * Uᴴ := by simp only [one_mul, mul_one]
    _ = U * D * ((Uᴴ * U) * Λ * (Uᴴ * U)) * Dᴴ * Uᴴ := by rw [hUstarU]
    _ = U * D * Uᴴ * (U * Λ * Uᴴ) * (U * Dᴴ * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = U * D * Uᴴ * A * (U * Dᴴ * Uᴴ) := by rw [← hspec]

/-- The single-Kraus-operator superoperator $\rho \mapsto K_{\epsilon, r_{\max}} \rho
K_{\epsilon, r_{\max}}^\dagger$ induced by the truncated SVD is completely positive. -/
theorem spsdTruncatedSVD_krausMap_isCompletelyPositive {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (ε : ℝ) (rmax : ℕ) :
    Matrix.IsCompletelyPositive (conjMap (spsdTruncKrausOp hA ε rmax)) :=
  conjMap_isCompletelyPositive (spsdTruncKrausOp hA ε rmax)

/-- The truncated SVD $\mathcal{T}_{\epsilon, r_{\max}}[A]$ of an SPSD matrix is SPSD. -/
theorem spsdTruncatedSVD_posSemidef {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (ε : ℝ) (rmax : ℕ) :
    (spsdTruncatedSVD hA ε rmax).PosSemidef := by
  rw [spsdTruncatedSVD_eq_kraus]
  have hcp := (spsdTruncatedSVD_krausMap_isCompletelyPositive hA ε rmax).posSemidef hA
  simpa [conjMap_apply] using hcp

/-- The truncated SVD $\mathcal{T}_{\epsilon, r_{\max}}[A]$ of an SPSD matrix is Hermitian. -/
theorem spsdTruncatedSVD_isHermitian {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (ε : ℝ) (rmax : ℕ) :
    (spsdTruncatedSVD hA ε rmax).IsHermitian :=
  (spsdTruncatedSVD_posSemidef hA ε rmax).isHermitian

/-- The rank of $\mathcal{T}_{\epsilon, r_{\max}}[A]$ is at most
$r = \min(r_\epsilon, r_{\max})$. -/
theorem rank_spsdTruncatedSVD_le {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (ε : ℝ) (rmax : ℕ) :
    (spsdTruncatedSVD hA ε rmax).rank ≤ svdTruncRank hA ε rmax := by
  rw [spsdTruncatedSVD]
  exact (Matrix.rank_mul_le_left _ _).trans <|
    (Matrix.rank_mul_le_left _ _).trans <|
    (Matrix.rank_mul_le_left _ _).trans <|
    (Matrix.rank_mul_le_right _ _).trans (rank_truncProjDiag_le _)

/-- The rank of $\mathcal{T}_{\epsilon, r_{\max}}[A]$ never exceeds the rank cap $r_{\max}$. -/
theorem rank_spsdTruncatedSVD_le_rmax {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (ε : ℝ) (rmax : ℕ) :
    (spsdTruncatedSVD hA ε rmax).rank ≤ rmax :=
  (rank_spsdTruncatedSVD_le hA ε rmax).trans (svdTruncRank_le_rmax hA ε rmax)

/-- Truncating an SPSD matrix cannot increase its real trace:
$\mathrm{Re}\,\mathrm{Tr}(\mathcal{T}_{\epsilon, r_{\max}}[A]) \le \mathrm{Re}\,\mathrm{Tr}(A)$. -/
theorem trace_re_spsdTruncatedSVD_le {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (ε : ℝ) (rmax : ℕ) :
    (spsdTruncatedSVD hA ε rmax).trace.re ≤ A.trace.re := by
  set U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ)
  set D : Matrix n n ℂ := truncProjDiag n (svdTruncRank hA ε rmax)
  set Λ : Matrix n n ℂ := Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i : ℂ))
  have hUstarU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  have htrA : A.trace = ∑ i : n, (hA.1.eigenvalues i : ℂ) := by
    calc
      A.trace = (U * Λ * Uᴴ).trace := congrArg Matrix.trace (spectral_eq_mul_diagonal hA.1)
      _ = (Uᴴ * U * Λ).trace := by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = Λ.trace := by rw [hUstarU, one_mul]
      _ = ∑ i : n, (hA.1.eigenvalues i : ℂ) := Matrix.trace_diagonal _
  have htrT :
      (spsdTruncatedSVD hA ε rmax).trace =
        ∑ i : n,
          (if ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm i).1 <
              svdTruncRank hA ε rmax
           then (hA.1.eigenvalues i : ℂ) else 0) := by
    rw [spsdTruncatedSVD, Matrix.trace_mul_cycle, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hUstarU, one_mul, diag_sandwich_eq, Matrix.trace_diagonal]
  rw [htrT, htrA, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hlt
  · exact le_rfl
  · simp only [Complex.zero_re]
    exact hA.eigenvalues_nonneg i

/-- Exact squared Frobenius truncation error:
$\|A - \mathcal{T}_{\epsilon, r_{\max}}[A]\|_F^2 = \sum_{j \ge r} \sigma_j^2$. -/
theorem frobenius_norm_sub_spsdTruncatedSVD_sq {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (ε : ℝ) (rmax : ℕ) :
    open scoped Matrix.Norms.Frobenius in
    ‖A - spsdTruncatedSVD hA ε rmax‖ ^ 2 = tailSingularSq hA (svdTruncRank hA ε rmax) := by
  open scoped Matrix.Norms.Frobenius in
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let r := svdTruncRank hA ε rmax
  set U : Matrix n n ℂ := (hA.1.eigenvectorUnitary : Matrix n n ℂ)
  set Λ : Matrix n n ℂ := Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i : ℂ))
  let M : Matrix n n ℂ :=
    Matrix.diagonal fun i ↦ if (e.symm i).1 < r then 0 else (hA.1.eigenvalues i : ℂ)
  have hdiff : A - spsdTruncatedSVD hA ε rmax = (star hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ *
      M * (star hA.1.eigenvectorUnitary : Matrix n n ℂ) := by
    have hdiag : Λ - truncProjDiag n r * Λ * (truncProjDiag n r)ᴴ = M := by
      rw [diag_sandwich_eq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, M, Λ]
      split_ifs with hij hlt <;> simp
    have hUconj : (star hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * M *
        (star hA.1.eigenvectorUnitary : Matrix n n ℂ) = U * M * Uᴴ := by
      simp [U, Matrix.star_eq_conjTranspose]
    calc
      A - spsdTruncatedSVD hA ε rmax
          = U * Λ * Uᴴ - spsdTruncatedSVD hA ε rmax :=
              congrArg (· - spsdTruncatedSVD hA ε rmax) (spectral_eq_mul_diagonal hA.1)
      _ = U * Λ * Uᴴ - U * (truncProjDiag n r * Λ * (truncProjDiag n r)ᴴ) * Uᴴ := by
              rw [spsdTruncatedSVD]
              simp only [U, r, Λ, Matrix.mul_assoc]
      _ = U * (Λ - truncProjDiag n r * Λ * (truncProjDiag n r)ᴴ) * Uᴴ := by
              simp only [mul_sub, sub_mul, Matrix.mul_assoc]
      _ = U * M * Uᴴ := by rw [hdiag]
      _ = (star hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ * M *
            (star hA.1.eigenvectorUnitary : Matrix n n ℂ) := hUconj.symm
  rw [hdiff]
  have hfrob := Matrix.frobenius_norm_sq_conj_unitary
    (star hA.1.eigenvectorUnitary : Matrix n n ℂ) M (star hA.1.eigenvectorUnitary).2
  rw [hfrob, Matrix.frobenius_norm_sq_eq_sum_normSq]
  have hsum_diag :
      (∑ i : n, ∑ j : n, Complex.normSq (M i j)) =
        ∑ i : n, Complex.normSq (if (e.symm i).1 < r then 0 else (hA.1.eigenvalues i : ℂ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [M]
    · intro j _ hji
      simp [M, hji.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum_diag]
  have hreindex :
      (∑ i : n, Complex.normSq (if (e.symm i).1 < r then 0 else (hA.1.eigenvalues i : ℂ))) =
        ∑ j : Fin (Fintype.card n),
          Complex.normSq (if j.1 < r then 0 else (hA.1.eigenvalues₀ j : ℂ)) := by
    have h1 :
        (∑ i : n, Complex.normSq (if (e.symm i).1 < r then 0 else (hA.1.eigenvalues i : ℂ))) =
          ∑ i : n,
            Complex.normSq
              (if (e.symm i).1 < r then 0 else (hA.1.eigenvalues₀ (e.symm i) : ℂ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.IsHermitian.eigenvalues, e]
    rw [h1]
    exact Equiv.sum_comp e.symm
      (fun j : Fin (Fintype.card n) ↦
        Complex.normSq (if j.1 < r then 0 else (hA.1.eigenvalues₀ j : ℂ)))
  rw [hreindex, tailSingularSq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hlt : j.1 < r
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt)), Complex.normSq_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
      ite_eq_left_iff.mpr (fun h ↦ absurd (le_of_not_gt hlt) h), Complex.normSq_ofReal, sq]

/-- When $r_\epsilon \le r_{\max}$, the squared Frobenius truncation error is bounded by
$\epsilon^2$. -/
theorem frobenius_norm_sub_spsdTruncatedSVD_sq_le {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (ε : ℝ) {rmax : ℕ} (hrmax : epsTruncRank hA ε ≤ rmax) :
    open scoped Matrix.Norms.Frobenius in
    ‖A - spsdTruncatedSVD hA ε rmax‖ ^ 2 ≤ ε ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobenius_norm_sub_spsdTruncatedSVD_sq]
  exact tailSingularSq_svdTruncRank_le_of_le hA ε hrmax

/-- Exact recovery at zero tolerance ($\epsilon = 0$) whenever $r_{\max} \ge \mathrm{card}(n)$:
$\mathcal{T}_{0, r_{\max}}[A] = A$. -/
theorem spsdTruncatedSVD_eq_self_of_zero_tol {A : Matrix n n ℂ} (hA : A.PosSemidef)
    {rmax : ℕ} (hrmax : Fintype.card n ≤ rmax) :
    spsdTruncatedSVD hA 0 rmax = A := by
  open scoped Matrix.Norms.Frobenius in
  have hle : epsTruncRank hA 0 ≤ rmax := (epsTruncRank_le_card hA 0).trans hrmax
  have hsq : ‖A - spsdTruncatedSVD hA 0 rmax‖ ^ 2 ≤ 0 := by
    have h := frobenius_norm_sub_spsdTruncatedSVD_sq_le hA 0 hle
    simpa using h
  have hnorm : ‖A - spsdTruncatedSVD hA 0 rmax‖ = 0 := by
    nlinarith [norm_nonneg (A - spsdTruncatedSVD hA 0 rmax)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

end TruncatedSVDAndKraus

section LowRankFactors

/-- Truncated low-rank Cholesky factor $\hat{W} \in \mathbb{C}^{n \times r}$ with columns
$\sqrt{\sigma_k} u_k$ for $0 \le k < r = \min(r_\epsilon, r_{\max})$. -/
def spsdLowRankFactor {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (ε : ℝ) (rmax : ℕ) :
    Matrix n (Fin (svdTruncRank hA ε rmax)) ℂ :=
  fun i k ↦
    let j : Fin (Fintype.card n) :=
      ⟨k.1, lt_of_lt_of_le k.2 (svdTruncRank_le_card hA ε rmax)⟩
    let idx : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) j
    (Real.sqrt (hA.1.eigenvalues₀ j) : ℂ) *
      (hA.1.eigenvectorUnitary : Matrix n n ℂ) i idx

@[simp, grind =]
theorem spsdLowRankFactor_apply {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (ε : ℝ) (rmax : ℕ)
    (i : n) (k : Fin (svdTruncRank hA ε rmax)) :
    spsdLowRankFactor hA ε rmax i k =
      let j : Fin (Fintype.card n) :=
        ⟨k.1, lt_of_lt_of_le k.2 (svdTruncRank_le_card hA ε rmax)⟩
      let idx : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) j
      (Real.sqrt (hA.1.eigenvalues₀ j) : ℂ) *
        (hA.1.eigenvectorUnitary : Matrix n n ℂ) i idx := by
  rfl

/-- Reconstruction identity $\hat{W} \hat{W}^\dagger = \mathcal{T}_{\epsilon, r_{\max}}[A]$ for
the truncated low-rank Cholesky factor. -/
theorem spsdLowRankFactor_mul_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (ε : ℝ) (rmax : ℕ) :
    spsdLowRankFactor hA ε rmax * (spsdLowRankFactor hA ε rmax)ᴴ =
      spsdTruncatedSVD hA ε rmax := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let r := svdTruncRank hA ε rmax
  have hrc : r ≤ Fintype.card n := svdTruncRank_le_card hA ε rmax
  ext i₁ i₂
  have hT :
      spsdTruncatedSVD hA ε rmax =
        ((hA.1.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal fun idx' ↦
            if (e.symm idx').1 < r then (hA.1.eigenvalues idx' : ℂ) else 0) *
        (hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    rw [spsdTruncatedSVD]
    calc
      (hA.1.eigenvectorUnitary : Matrix n n ℂ) * truncProjDiag n r *
          Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i : ℂ)) *
          (truncProjDiag n r)ᴴ * (hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ
          = ((hA.1.eigenvectorUnitary : Matrix n n ℂ) *
              (truncProjDiag n r * Matrix.diagonal (fun i ↦ (hA.1.eigenvalues i : ℂ)) *
                (truncProjDiag n r)ᴴ)) *
            (hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
              simp only [Matrix.mul_assoc]
      _ = ((hA.1.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal fun idx' ↦
              if (e.symm idx').1 < r then (hA.1.eigenvalues idx' : ℂ) else 0) *
          (hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
              rw [diag_sandwich_eq]
  rw [hT, Matrix.mul_apply, Matrix.mul_apply]
  have hR :
      (∑ idx : n,
        ((hA.1.eigenvectorUnitary : Matrix n n ℂ) *
          Matrix.diagonal fun idx' ↦
            if (e.symm idx').1 < r then (hA.1.eigenvalues idx' : ℂ) else 0) i₁ idx *
        (hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ idx i₂) =
      ∑ j : Fin (Fintype.card n),
        if j.1 < r then
          (hA.1.eigenvalues₀ j : ℂ) *
            (hA.1.eigenvectorUnitary : Matrix n n ℂ) i₁ (e j) *
            star ((hA.1.eigenvectorUnitary : Matrix n n ℂ) i₂ (e j))
        else 0 := by
    let g : Fin (Fintype.card n) → ℂ := fun j ↦
      if j.1 < r then
        (hA.1.eigenvalues₀ j : ℂ) *
          (hA.1.eigenvectorUnitary : Matrix n n ℂ) i₁ (e j) *
          star ((hA.1.eigenvectorUnitary : Matrix n n ℂ) i₂ (e j))
      else 0
    have h1 :
        (∑ idx : n,
          ((hA.1.eigenvectorUnitary : Matrix n n ℂ) *
            Matrix.diagonal fun idx' ↦
              if (e.symm idx').1 < r then (hA.1.eigenvalues idx' : ℂ) else 0) i₁ idx *
          (hA.1.eigenvectorUnitary : Matrix n n ℂ)ᴴ idx i₂) =
        ∑ idx : n, g (e.symm idx) := by
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      simp only [g, Matrix.IsHermitian.eigenvalues, e]
      split_ifs <;> simp [mul_comm]
    rw [h1]
    exact Equiv.sum_comp e.symm g
  rw [hR]
  have hL :
      (∑ k : Fin r,
        spsdLowRankFactor hA ε rmax i₁ k * (spsdLowRankFactor hA ε rmax)ᴴ k i₂) =
      ∑ k : Fin r,
        let j : Fin (Fintype.card n) := ⟨k.1, lt_of_lt_of_le k.2 hrc⟩
        (hA.1.eigenvalues₀ j : ℂ) *
          (hA.1.eigenvectorUnitary : Matrix n n ℂ) i₁ (e j) *
          star ((hA.1.eigenvectorUnitary : Matrix n n ℂ) i₂ (e j)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let j : Fin (Fintype.card n) := ⟨k.1, lt_of_lt_of_le k.2 hrc⟩
    have heig_nonneg : 0 ≤ hA.1.eigenvalues₀ j := by
      simpa [Matrix.IsHermitian.eigenvalues, e] using hA.eigenvalues_nonneg (e j)
    have hsqrt :
        (Real.sqrt (hA.1.eigenvalues₀ j) : ℂ) *
          star (Real.sqrt (hA.1.eigenvalues₀ j) : ℂ) =
        (hA.1.eigenvalues₀ j : ℂ) := by
      simp [← Complex.ofReal_mul, Real.mul_self_sqrt heig_nonneg]
    rw [Matrix.conjTranspose_apply, spsdLowRankFactor_apply, spsdLowRankFactor_apply, star_mul]
    calc
      ((Real.sqrt (hA.1.eigenvalues₀ j) : ℂ) *
          (hA.1.eigenvectorUnitary : Matrix n n ℂ) i₁ (e j)) *
        (star ((hA.1.eigenvectorUnitary : Matrix n n ℂ) i₂ (e j)) *
          star (Real.sqrt (hA.1.eigenvalues₀ j) : ℂ))
          = ((Real.sqrt (hA.1.eigenvalues₀ j) : ℂ) *
              star (Real.sqrt (hA.1.eigenvalues₀ j) : ℂ)) *
            (hA.1.eigenvectorUnitary : Matrix n n ℂ) i₁ (e j) *
            star ((hA.1.eigenvectorUnitary : Matrix n n ℂ) i₂ (e j)) := by ring
      _ = (hA.1.eigenvalues₀ j : ℂ) *
            (hA.1.eigenvectorUnitary : Matrix n n ℂ) i₁ (e j) *
            star ((hA.1.eigenvectorUnitary : Matrix n n ℂ) i₂ (e j)) := by rw [hsqrt]
  rw [hL]
  have hfin :
      (∑ j : Fin (Fintype.card n),
        if j.1 < r then
          (hA.1.eigenvalues₀ j : ℂ) *
            (hA.1.eigenvectorUnitary : Matrix n n ℂ) i₁ (e j) *
            star ((hA.1.eigenvectorUnitary : Matrix n n ℂ) i₂ (e j))
        else 0) =
      ∑ k : Fin r,
        let j : Fin (Fintype.card n) := ⟨k.1, lt_of_lt_of_le k.2 hrc⟩
        (hA.1.eigenvalues₀ j : ℂ) *
          (hA.1.eigenvectorUnitary : Matrix n n ℂ) i₁ (e j) *
          star ((hA.1.eigenvectorUnitary : Matrix n n ℂ) i₂ (e j)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (j : Fin (Fintype.card n)) hj ↦
      (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin r)) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h
      exact Fin.ext (Fin.mk.inj_iff.mp h)
    · intro k _
      refine ⟨⟨k.1, lt_of_lt_of_le k.2 hrc⟩, ?_, rfl⟩
      simp [k.2]
    · intro j _
      rfl
  exact hfin.symm

/-- Horizontal concatenation $W = [A, B] \in \mathbb{C}^{n \times (r_1 + r_2)}$ of two low-rank
factors $A \in \mathbb{C}^{n \times r_1}$ and $B \in \mathbb{C}^{n \times r_2}$. -/
def appendCols {n : Type*} {r₁ r₂ : ℕ}
    (A : Matrix n (Fin r₁) ℂ) (B : Matrix n (Fin r₂) ℂ) :
    Matrix n (Fin (r₁ + r₂)) ℂ :=
  fun i k ↦ Fin.addCases (fun k₁ ↦ A i k₁) (fun k₂ ↦ B i k₂) k

@[simp, grind =]
theorem appendCols_apply_castAdd {n : Type*} {r₁ r₂ : ℕ}
    (A : Matrix n (Fin r₁) ℂ) (B : Matrix n (Fin r₂) ℂ) (i : n) (k₁ : Fin r₁) :
    appendCols A B i (Fin.castAdd r₂ k₁) = A i k₁ := by
  simp [appendCols]

@[simp, grind =]
theorem appendCols_apply_natAdd {n : Type*} {r₁ r₂ : ℕ}
    (A : Matrix n (Fin r₁) ℂ) (B : Matrix n (Fin r₂) ℂ) (i : n) (k₂ : Fin r₂) :
    appendCols A B i (Fin.natAdd r₁ k₂) = B i k₂ := by
  simp [appendCols]

/-- Outer-product additivity $[A, B][A, B]^\dagger = A A^\dagger + B B^\dagger$ for concatenated
low-rank factors. -/
theorem appendCols_mul_conjTranspose {n : Type*} {r₁ r₂ : ℕ}
    (A : Matrix n (Fin r₁) ℂ) (B : Matrix n (Fin r₂) ℂ) :
    appendCols A B * (appendCols A B)ᴴ = A * Aᴴ + B * Bᴴ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply]
  rw [Fin.sum_univ_add]
  simp

/-- Horizontal block concatenation $W = [R_0, \ldots, R_{m-1}]$ of a family of low-rank factors
$R_l \in \mathbb{C}^{n \times r_l}$ indexed by $l \in \mathrm{Fin}\,m$. -/
def blockCols {n : Type*} {m : ℕ} {r : Fin m → ℕ}
    (B : ∀ l : Fin m, Matrix n (Fin (r l)) ℂ) :
    Matrix n (Fin (∑ l : Fin m, r l)) ℂ :=
  fun i k ↦
    let p := finSigmaFinEquiv.symm k
    B p.1 i p.2

@[simp, grind =]
theorem blockCols_apply_finSigmaFinEquiv {n : Type*} {m : ℕ} {r : Fin m → ℕ}
    (B : ∀ l : Fin m, Matrix n (Fin (r l)) ℂ) (i : n) (l : Fin m) (a : Fin (r l)) :
    blockCols B i (finSigmaFinEquiv ⟨l, a⟩) = B l i a := by
  rw [blockCols, Equiv.symm_apply_apply]

/-- Block outer-product identity $W W^\dagger = \sum_{l=0}^{m-1} R_l R_l^\dagger$ for
$W = [R_0, \ldots, R_{m-1}]$. -/
theorem blockCols_mul_conjTranspose {n : Type*} {m : ℕ} {r : Fin m → ℕ}
    (B : ∀ l : Fin m, Matrix n (Fin (r l)) ℂ) :
    blockCols B * (blockCols B)ᴴ = ∑ l : Fin m, B l * (B l)ᴴ := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply]
  rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp

end LowRankFactors

end Papers.arxiv_2409_08898
