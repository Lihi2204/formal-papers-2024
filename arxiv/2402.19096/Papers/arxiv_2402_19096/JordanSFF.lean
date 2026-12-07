module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathon Riddell, Curt von Keyserlingk,
   Tomaž Prosen, Bruno Bertini, "Structural Stability Hypothesis of Dual Unitary Quantum Chaos",
   arXiv:2402.19096 (v2), https://arxiv.org/abs/2402.19096, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19096.Defs
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
public import PaperLib.RingTheory.Nilpotent.UpperTriangular
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Jordan Normal Form Spectral Representation of the SFF

Formalizes the Jordan normal form decomposition `T = R (D + K) R^{-1}` (`eq:Jordandec`), the
strictly upper triangular trace-vanishing identity `tr(T^L) = tr(D^L)` (`eq:sff_eigen`), and
the asymptotic spectral form factor approximation `K(t, L) ≈ ∑_ν λ_{0,(ν,ν)}^L` (`eq:K_approx`)
from Sections 2–3 (`sec:setting` and `sec:independentnumerics`, lines 695–710, 858–868) of
`arXiv:2402.19096v2`.

## Main declarations
- `trace_add_strictlyUpperTriangular_pow`: `tr((D + K)^L) = tr(D^L)` when `D` is upper
  triangular (in particular diagonal) and `K` is strictly upper triangular (Eq. `eq:sff_eigen`).
- `exists_jordan_decomp_trace_pow`: for any finite complex matrix `T`, existence of an
  invertible matrix `R`, diagonal `D = diagonal d`, strictly upper triangular `K`, and Jordan
  blocks `(r_j, μ_j)` with `T = R (D + K) R^{-1}` (in the finite-dimensional coordinate basis),
  degeneracy formula `d_λ = ∑ dim(J_{j,λ})`, and `tr(T^L) = ∑ i, d i ^ L`
  (`eq:Jordandec`–`eq:sff_eigen`).
- `trace_pow_sub_leading_norm_le`: explicit `O(r^L)` remainder bound separating the leading
  eigenvalue sum from subleading eigenvalues in a disk of radius `r` (`eq:K_approx`, `eq:CUEform`).

## Source correspondence
- `arxiv_draft_1.tex` (`arXiv:2402.19096v2`), Sec. 2–3
  (Eqs. `eq:CUEform`, `eq:Jordandec`, 703, `eq:sff_eigen`, `eq:K_approx`, lines 695–710, 858–868).
-/

public section

open Matrix Complex

namespace Papers.arxiv_2402_19096

private lemma blockTriangular_diagonal {n : Type*} [Preorder n] [DecidableEq n] (d : n → ℂ) :
    (Matrix.diagonal d).BlockTriangular id := by
  intro i j hij
  exact Matrix.diagonal_apply_ne d (ne_of_gt hij)

/-- Adding a strictly upper triangular matrix `K` to an upper triangular (in particular diagonal)
matrix `D` leaves `tr((D + K)^L) = tr(D^L)` invariant for every `L : ℕ` (Eq. `eq:sff_eigen`). -/
theorem trace_add_strictlyUpperTriangular_pow {n : ℕ}
    (D K : Matrix (Fin n) (Fin n) ℂ)
    (hD : D.BlockTriangular id) (hK : K.IsStrictlyUpperTriangular) (L : ℕ) :
    ((D + K) ^ L).trace = (D ^ L).trace := by
  have hpow : ∀ m : ℕ, ∃ U : Matrix (Fin n) (Fin n) ℂ,
      U.IsStrictlyUpperTriangular ∧ (D + K) ^ m = D ^ m + U := by
    intro m
    induction m with
    | zero =>
      exact ⟨0, Matrix.isStrictlyUpperTriangular_zero, by simp⟩
    | succ m ih =>
      rcases ih with ⟨U, hU, hm⟩
      have hDm : (D ^ m).BlockTriangular id := hD.pow m
      refine ⟨D ^ m * K + U * D + U * K, ?_, ?_⟩
      · exact ((hK.mul_left hDm).add (hU.mul_right hD)).add (hU.mul hK)
      · rw [pow_succ, hm, pow_succ]
        simp only [add_mul, mul_add]
        abel
  rcases hpow L with ⟨U, hU, hEq⟩
  rw [hEq, Matrix.trace_add]
  have htr : U.trace = 0 := by
    rw [Matrix.trace]
    exact Finset.sum_eq_zero fun i _ ↦ hU.diag_eq_zero i
  rw [htr, add_zero]

private lemma reindex_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A B : Matrix ι ι ℂ) :
    (A * B).reindex e e = A.reindex e e * B.reindex e e := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  exact Fintype.sum_equiv e (fun k ↦ A (e.symm i) k * B k (e.symm j))
    (fun k ↦ A (e.symm i) (e.symm k) * B (e.symm k) (e.symm j)) fun x ↦ by simp

private lemma reindex_pow {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι ℂ) (L : ℕ) :
    (M.reindex e e) ^ L = (M ^ L).reindex e e := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ, pow_succ, ih, ← reindex_mul]

private lemma trace_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    (M.reindex e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

private lemma hasEigenvalue_reindex_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℂ) (μ : ℂ) :
    Module.End.HasEigenvalue (M.reindex e e).mulVecLin μ ↔
      Module.End.HasEigenvalue M.mulVecLin μ := by
  have hmul : ∀ (v : κ → ℂ) (i : ι), (M *ᵥ (v ∘ e)) i = ((M.reindex e e) *ᵥ v) (e i) := by
    intro v i
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    exact Fintype.sum_equiv e (fun j ↦ M i j * v (e j))
      (fun k ↦ M (e.symm (e i)) (e.symm k) * v k) fun j ↦ by simp
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have hv_ne : v ≠ 0 := hv.right
    have hv_eig : (M.reindex e e) *ᵥ v = μ • v := by
      simpa [Module.End.HasEigenvector] using hv.1
    have hw_ne : v ∘ e ≠ 0 := by
      intro hw
      apply hv_ne
      ext k
      simpa using congrFun hw (e.symm k)
    have hw_eig : M *ᵥ (v ∘ e) = μ • (v ∘ e) := by
      ext i
      rw [hmul v i, hv_eig]
      rfl
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by simpa [Module.End.mem_eigenspace_iff] using hw_eig, hw_ne⟩
  · intro h
    obtain ⟨w, hw⟩ := h.exists_hasEigenvector
    have hw_ne : w ≠ 0 := hw.right
    have hw_eig : M *ᵥ w = μ • w := by
      simpa [Module.End.HasEigenvector] using hw.1
    let v : κ → ℂ := w ∘ e.symm
    have hv_ne : v ≠ 0 := by
      intro hv
      apply hw_ne
      ext i
      simpa [v] using congrFun hv (e i)
    have hv_eig : (M.reindex e e) *ᵥ v = μ • v := by
      ext k
      have hk := hmul v (e.symm k)
      have hvw : v ∘ e = w := by ext i; simp [v]
      rw [hvw, hw_eig] at hk
      simpa [v] using hk.symm
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by simpa [Module.End.mem_eigenspace_iff] using hv_eig, hv_ne⟩

/-- Jordan normal form decomposition (`eq:Jordandec`, Eq. 703, and Eq. `eq:sff_eigen`):
for any square complex matrix `T` on a finite index type `ι`, reindexing into `Fin n`
(`n = Fintype.card ι`) admits an invertible change of basis `R`, diagonal matrix `D = diagonal d`,
strictly upper triangular matrix `K`, and Jordan blocks `(r_j, μ_j)` such that:
1. `T_{reidx} = R * (D + K) * R⁻¹`,
2. `d_i` ranges over the exact eigenvalues of `T`, with algebraic multiplicity
   `#{i | d i = λ} = ∑_{μ_j = λ} r_j`, and
3. `(T ^ L).trace = (D ^ L).trace = ∑ i, d i ^ L` for all `L : ℕ`. -/
theorem exists_jordan_decomp_trace_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) :
    let e := Fintype.equivFin ι
    let n := Fintype.card ι
    ∃ (R : (Matrix (Fin n) (Fin n) ℂ)ˣ) (d : Fin n → ℂ)
      (K : Matrix (Fin n) (Fin n) ℂ) (p : ℕ) (r : Fin p → ℕ) (μ : Fin p → ℂ)
      (_hsum : ∑ j, r j = n),
      (∀ j, 0 < r j) ∧
      K.IsStrictlyUpperTriangular ∧
      T.reindex e e = R.val * (Matrix.diagonal d + K) * R.inv ∧
      (∀ lam : ℂ, Module.End.HasEigenvalue T.mulVecLin lam ↔ ∃ i, d i = lam) ∧
      (∀ lam : ℂ,
        (Finset.univ.filter fun i ↦ d i = lam).card =
          ∑ j : Fin p, if μ j = lam then r j else 0) ∧
      (∀ L : ℕ, (T ^ L).trace = ((Matrix.diagonal d) ^ L).trace ∧
        (T ^ L).trace = ∑ i : Fin n, d i ^ L) := by
  intro e n
  obtain ⟨p, r, μ, hsum, hr, hsim⟩ := Matrix.exists_isSimilar_jordanNormalMatrix (T.reindex e e)
  rcases Matrix.isSimilar_iff.mp hsim with ⟨P, hP⟩
  let J := Matrix.jordanNormalMatrix r μ hsum
  let d : Fin n → ℂ := J.diag
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal d
  let K : Matrix (Fin n) (Fin n) ℂ := J - D
  have hJtri : J.IsUpperTriangular := Matrix.isUpperTriangular_jordanNormalMatrix r μ hsum
  have hK : K.IsStrictlyUpperTriangular := by
    rw [Matrix.isStrictlyUpperTriangular_iff_isUpperTriangular_and_diag]
    refine ⟨?_, fun i ↦ ?_⟩
    · intro i j hij
      change J i j - D i j = 0
      rw [show D i j = 0 from Matrix.diagonal_apply_ne d (ne_of_gt hij), sub_zero]
      exact hJtri hij
    · simp [K, D, d]
  let R : (Matrix (Fin n) (Fin n) ℂ)ˣ := P⁻¹
  have hTeq : T.reindex e e = R.val * (D + K) * R.inv := by
    have hJK : D + K = J := by simp [K]
    rw [hJK, show J = P.val * (T.reindex e e) * P.inv from hP.symm]
    simp [R, Matrix.mul_assoc]
  have hd_diag : ∀ k : Fin p, ∀ m : Fin (r k),
      d (Fin.cast hsum (finSigmaFinEquiv ⟨k, m⟩)) = μ k := fun k m ↦ by
    simp only [d, J, Matrix.diag_apply, Matrix.jordanNormalMatrix_apply_same,
      Matrix.upperJordanBlock_apply_diag]
  have heig : ∀ lam : ℂ, Module.End.HasEigenvalue T.mulVecLin lam ↔ ∃ i, d i = lam := by
    intro lam
    rw [← hasEigenvalue_reindex_iff e T lam, hsim.hasEigenvalue_iff lam,
      Matrix.hasEigenvalue_jordanNormalMatrix_iff r μ hsum hr lam]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨Fin.cast hsum (finSigmaFinEquiv ⟨k, ⟨0, hr k⟩⟩), hd_diag k ⟨0, hr k⟩⟩
    · rintro ⟨i, rfl⟩
      set s := finSigmaFinEquiv.symm (Fin.cast hsum.symm i)
      have hs : Fin.cast hsum (finSigmaFinEquiv s) = i := by
        simp [s]
      refine ⟨s.1, ?_⟩
      simpa [hs] using (hd_diag s.1 s.2).symm
  have hdeg : ∀ lam : ℂ,
      (Finset.univ.filter fun i ↦ d i = lam).card =
        ∑ j : Fin p, if μ j = lam then r j else 0 := by
    intro lam
    let equivFin : (Σ k : Fin p, Fin (r k)) ≃ Fin n :=
      finSigmaFinEquiv.trans (finCongr hsum)
    have hcard :
        (Finset.univ.filter fun i ↦ d i = lam).card =
          (Finset.univ.filter fun q : Σ k : Fin p, Fin (r k) ↦
            d (equivFin q) = lam).card := by
      refine Finset.card_bij (fun i _ ↦ equivFin.symm i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [equivFin] using hi
      · intro i₁ _ i₂ _ h
        exact equivFin.symm.injective h
      · intro q hq
        refine ⟨equivFin q, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq
    rw [hcard]
    have hpred : (Finset.univ.filter fun q : Σ k : Fin p, Fin (r k) ↦ d (equivFin q) = lam) =
        Finset.univ.filter fun q : Σ k : Fin p, Fin (r k) ↦ μ q.1 = lam := by
      ext ⟨k, m⟩
      have hdk : d (equivFin ⟨k, m⟩) = μ k := by
        simpa [equivFin] using hd_diag k m
      simp [hdk]
    rw [hpred, Finset.card_filter, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : μ k = lam <;> simp [hk]
  refine ⟨R, d, K, p, r, μ, hsum, hr, hK, hTeq, heig, hdeg, fun L ↦ ?_⟩
  have hsimL : Matrix.IsSimilar (T.reindex e e ^ L) ((D + K) ^ L) := by
    rw [hTeq]
    refine Matrix.isSimilar_iff.mpr ⟨R⁻¹, ?_⟩
    have hpowR : (R.val * (D + K) * R.inv) ^ L = R.val * (D + K) ^ L * R.inv := by
      induction L with
      | zero => simp
      | succ L ih =>
        rw [pow_succ, pow_succ, ih]
        calc R.val * (D + K) ^ L * R.inv * (R.val * (D + K) * R.inv)
            = R.val * (D + K) ^ L * (R.inv * R.val) * (D + K) * R.inv := by
              simp only [Matrix.mul_assoc]
          _ = R.val * (D + K) ^ L * (D + K) * R.inv := by
              have hinv : R.inv * R.val = 1 := R.inv_mul
              rw [hinv, Matrix.mul_one]
          _ = R.val * ((D + K) ^ L * (D + K)) * R.inv := by
              simp only [Matrix.mul_assoc]
    rw [hpowR]
    calc R⁻¹.val * (R.val * (D + K) ^ L * R.inv) * R⁻¹.inv
        = (R.inv * R.val) * (D + K) ^ L * (R.inv * R.val) := by
          simp [Matrix.mul_assoc]
      _ = (D + K) ^ L := by
          have hinv : R.inv * R.val = 1 := R.inv_mul
          rw [hinv, Matrix.one_mul, Matrix.mul_one]
  have htr : (T ^ L).trace = (D ^ L).trace := by
    calc (T ^ L).trace = ((T ^ L).reindex e e).trace := (trace_reindex e _).symm
      _ = ((T.reindex e e) ^ L).trace := by rw [reindex_pow]
      _ = ((D + K) ^ L).trace := hsimL.trace_eq
      _ = (D ^ L).trace :=
        trace_add_strictlyUpperTriangular_pow D K (blockTriangular_diagonal d) hK L
  refine ⟨htr, ?_⟩
  rw [htr, show D ^ L = Matrix.diagonal (fun i ↦ d i ^ L) from Matrix.diagonal_pow d L,
    Matrix.trace_diagonal]

/-- Quantitative leading-eigenvalue SFF approximation (`eq:K_approx`, lines 858–868):
if the eigenvalues `{d_i}_{i ∈ Fin n}` split into a set `S` of dominant eigenvalues and a
remainder where every `i ∉ S` satisfies `‖d i‖ ≤ r`, then for all `L : ℕ`,
`‖(∑ i, d i ^ L) - ∑ i ∈ S, d i ^ L‖ ≤ n * r ^ L`. -/
theorem trace_pow_sub_leading_norm_le {n : ℕ} (d : Fin n → ℂ)
    (S : Finset (Fin n)) {r : ℝ} (hr : 0 ≤ r) (hsub : ∀ i ∉ S, ‖d i‖ ≤ r) (L : ℕ) :
    ‖(∑ i : Fin n, d i ^ L) - ∑ i ∈ S, d i ^ L‖ ≤ (n : ℝ) * r ^ L := by
  have hdiff : (∑ i : Fin n, d i ^ L) - ∑ i ∈ S, d i ^ L =
      ∑ i ∈ Finset.univ \ S, d i ^ L := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    ring
  rw [hdiff]
  calc ‖∑ i ∈ Finset.univ \ S, d i ^ L‖
      ≤ ∑ i ∈ Finset.univ \ S, ‖d i ^ L‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.univ \ S, ‖d i‖ ^ L := by
        refine Finset.sum_congr rfl fun i _ ↦ norm_pow _ _
    _ ≤ ∑ _i ∈ Finset.univ \ S, r ^ L := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hnot : i ∉ S := (Finset.mem_sdiff.mp hi).2
        exact pow_le_pow_left₀ (norm_nonneg _) (hsub i hnot) L
    _ = ((Finset.univ \ S).card : ℝ) * r ^ L := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * r ^ L := by
        have hcard : (Finset.univ \ S).card ≤ n := by
          calc (Finset.univ \ S).card ≤ (Finset.univ : Finset (Fin n)).card :=
                Finset.card_le_card Finset.sdiff_subset
            _ = n := Finset.card_fin n
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg hr L)

/-- Spectral form factor CUE ramp convergence (`eq:CUEform`, `eq:K_approx`): if a `Fin n`
transfer spectrum has exactly `t` leading eigenvalues equal to `1` and all remaining eigenvalues
inside a disk of radius `r < 1`, then `‖(∑ i, d i ^ L) - t‖ ≤ n * r ^ L` and the trace
converges exponentially to `t` as `L → ∞`. -/
theorem trace_pow_tendsto_of_unit_dominant {n t : ℕ} (d : Fin n → ℂ)
    (S : Finset (Fin n)) (hcard : S.card = t) (hdom : ∀ i ∈ S, d i = 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hsub : ∀ i ∉ S, ‖d i‖ ≤ r) :
    (∀ L : ℕ, ‖(∑ i : Fin n, d i ^ L) - (t : ℂ)‖ ≤ (n : ℝ) * r ^ L) ∧
      Filter.Tendsto (fun L : ℕ ↦ ∑ i : Fin n, d i ^ L) Filter.atTop (nhds (t : ℂ)) := by
  have hsumS : ∀ L : ℕ, ∑ i ∈ S, d i ^ L = (t : ℂ) := fun L ↦ by
    calc ∑ i ∈ S, d i ^ L = ∑ _i ∈ S, (1 : ℂ) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hdom i hi, one_pow]
      _ = (S.card : ℂ) := by simp
      _ = (t : ℂ) := by rw [hcard]
  have hbd : ∀ L : ℕ, ‖(∑ i : Fin n, d i ^ L) - (t : ℂ)‖ ≤ (n : ℝ) * r ^ L := fun L ↦ by
    rw [← hsumS L]
    exact trace_pow_sub_leading_norm_le d S hr0 hsub L
  refine ⟨hbd, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Filter.Tendsto (fun L : ℕ ↦ (n : ℝ) * r ^ L) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (n : ℝ)
  exact squeeze_zero (fun L ↦ norm_nonneg _) hbd h0

end Papers.arxiv_2402_19096
