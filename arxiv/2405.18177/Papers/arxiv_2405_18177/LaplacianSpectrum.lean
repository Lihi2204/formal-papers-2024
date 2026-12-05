module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haritha T, Chithra A, "On the resistance
   regular graphs", arXiv:2405.18177, https://arxiv.org/abs/2405.18177. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18177.Defs

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Laplacian Pseudoinverse, Spectral Expansion & Block Spectrum

Formalizes Lemmas `lldagger` and `BS`, Theorems `evectorformX` and `distinct`, and
Proposition `resreg` from Section 2 (*Preliminaries*) of Haritha T and Chithra A,
"On the resistance regular graphs" (`arXiv:2405.18177`).

## Main declarations

- **Laplacian pseudoinverse & spectral expansion**: `lapMatrix_mul_hermitianPseudoInverse`,
  `hermitianPseudoInverse_mul_lapMatrix`, `OrderedLaplacianEigenbasis`,
  `exists_orderedLaplacianEigenbasis`, `shiftedLaplacianInv_mulVec_basis_of_lt`,
  `shiftedLaplacianInv_mulVec_basis_last`, `roots_charpoly_shiftedLaplacianInv`,
  `shiftedLaplacianInv_entry_eq_sum`, `hermitianPseudoInverse_lapMatrix_entry_eq_sum`,
  `resDegree_eq_card_mul_pinv_diag_add_trace`, `isResRegular_iff_pinv_diag_eq`,
  `isResRegular_iff_shiftedLaplacianInv_diag_eq`.
- **Complete-graph rigidity & symmetric block spectrum**: `charpoly_eq_prod_of_orthonormalBasis`,
  `resMatrix_eigenvalues_eq`, `mulVec_eq_smul_of_eigenvectorBasis`,
  `eq_top_of_card_resSpectrum_le_two`, `eq_top_of_card_resSpectrum_eq_two`,
  `charpoly_fromBlocks_symm_block`, `roots_charpoly_fromBlocks_symm_block`,
  `roots_charpoly_smul_one_add_smul_allOnes`.

## Source correspondence

- `resreg.tex:179-181` (`\label{lldagger}`): `lapMatrix_mul_hermitianPseudoInverse`,
  `hermitianPseudoInverse_mul_lapMatrix`.
- `resreg.tex:182-191` (`\label{evectorformX}`): `exists_orderedLaplacianEigenbasis`,
  `shiftedLaplacianInv_mulVec_basis_of_lt`, `shiftedLaplacianInv_mulVec_basis_last`,
  `roots_charpoly_shiftedLaplacianInv`, `shiftedLaplacianInv_entry_eq_sum`.
- `resreg.tex:192-194` (`\label{resreg}`): `isResRegular_iff_pinv_diag_eq`.
- `resreg.tex:195-197` (`\label{distinct}`): `eq_top_of_card_resSpectrum_le_two`,
  `eq_top_of_card_resSpectrum_eq_two`.
- `resreg.tex:198-200` (`\label{BS}`): `charpoly_fromBlocks_symm_block`,
  `roots_charpoly_fromBlocks_symm_block`.
-/

public section

namespace Papers.arxiv_2405_18177

open ElectricalNetwork SimpleGraph
open scoped InnerProductSpace Matrix Polynomial

section LaplacianPseudoinverseAndSpectrum

/-- Characteristic polynomial of any real matrix diagonalized by an orthonormal eigenbasis. -/
theorem charpoly_eq_prod_of_orthonormalBasis {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] (e : ι ≃ V) {X : Matrix V V ℝ}
    (B : OrthonormalBasis ι ℝ (EuclideanSpace ℝ V)) (μ : ι → ℝ)
    (hX : ∀ k : ι, X *ᵥ ⇑(B k) = μ k • ⇑(B k)) :
    X.charpoly = ∏ k : ι, (Polynomial.X - Polynomial.C (μ k)) := by
  classical
  let B' : OrthonormalBasis V ℝ (EuclideanSpace ℝ V) := B.reindex e
  let μ' : V → ℝ := μ ∘ e.symm
  have hX' : ∀ j : V, X *ᵥ ⇑(B' j) = μ' j • ⇑(B' j) := fun j ↦ by
    simpa [B', μ'] using hX (e.symm j)
  have hdot : ∀ u v : V, ∑ i : V, B' u i * B' v i = if u = v then 1 else 0 := fun u v ↦ by
    have horth := orthonormal_iff_ite.mp B'.orthonormal u v
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at horth
    exact horth
  let U : Matrix V V ℝ := Matrix.of fun i j ↦ B' j i
  have hUTU : Uᵀ * U = 1 := by
    ext a b
    simpa [U, Matrix.mul_apply, Matrix.one_apply] using hdot a b
  have hUUT : U * Uᵀ = 1 := mul_eq_one_comm.mp hUTU
  have hdiag : Uᵀ * X * U = Matrix.diagonal μ' := by
    ext a b
    have hXU : ∀ i : V, (X * U) i b = μ' b * B' b i := fun i ↦ by
      have hi := congrFun (hX' b) i
      simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hi
    calc (Uᵀ * X * U) a b
        = (Uᵀ * (X * U)) a b := by rw [Matrix.mul_assoc]
      _ = ∑ i : V, B' a i * (X * U) i b := by simp [Matrix.mul_apply, U]
      _ = ∑ i : V, B' a i * (μ' b * B' b i) := Finset.sum_congr rfl fun i _ ↦ by rw [hXU i]
      _ = μ' b * ∑ i : V, B' a i * B' b i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = μ' b * (if a = b then 1 else 0) := congrArg (μ' b * ·) (hdot a b)
      _ = Matrix.diagonal μ' a b := by
          by_cases hab : a = b <;> simp [hab]
  have hX_eq : X = U * (Matrix.diagonal μ' * Uᵀ) := by
    calc X = (U * Uᵀ) * X * (U * Uᵀ) := by rw [hUUT, Matrix.one_mul, Matrix.mul_one]
      _ = U * ((Uᵀ * X * U) * Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal μ' * Uᵀ) := by rw [hdiag]
  conv_lhs => rw [hX_eq]
  rw [Matrix.charpoly_mul_comm, Matrix.mul_assoc, hUTU, Matrix.mul_one,
    Matrix.charpoly_diagonal]
  exact (Fintype.prod_equiv e (fun k ↦ Polynomial.X - Polynomial.C (μ k))
    (fun j ↦ Polynomial.X - Polynomial.C (μ' j)) fun k ↦ by simp [μ']).symm

/-- **Lemma `lldagger` (`resreg.tex:180`, left form)**: for connected `G` on `V`,
`L * L† = I - |V|⁻¹ • J`. -/
theorem lapMatrix_mul_hermitianPseudoInverse {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.lapMatrix ℝ * (G.lapMatrix ℝ).hermitianPseudoInverse =
      1 - (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V := by
  have h := ResistorNetwork.hermitianRangeProj_laplacianMatrix_add_allOnes
    ((G.resistorNetwork_connected_iff_of_pos one_pos).mpr hG)
  rw [Matrix.hermitianRangeProj_def, resistorNetwork_one_laplacianMatrix] at h
  exact eq_sub_of_add_eq h

/-- **Lemma `lldagger` (`resreg.tex:180`, right form)**: for connected `G` on `V`,
`L† * L = I - |V|⁻¹ • J`. -/
theorem hermitianPseudoInverse_mul_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (G.lapMatrix ℝ).hermitianPseudoInverse * G.lapMatrix ℝ =
      1 - (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V := by
  rw [← (Matrix.commute_hermitianPseudoInverse (G.lapMatrix ℝ)).eq]
  exact lapMatrix_mul_hermitianPseudoInverse hG

/-- An orthonormal eigenbasis of `G.lapMatrix ℝ` on `EuclideanSpace ℝ V` with eigenvalues
`γ 0 ≥ ⋯ ≥ γ (n - 2) > 0 = γ (n - 1)` and last eigenvector equal to `|V|^{-1/2} • 1`. -/
@[ext]
structure OrderedLaplacianEigenbasis {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- Orthonormal basis of Laplacian eigenvectors indexed by `Fin (Fintype.card V)`. -/
  S : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V)
  /-- Nonincreasing Laplacian eigenvalues `γ₀ ≥ γ₁ ≥ ⋯ ≥ γ_{n-1} = 0`. -/
  γ : Fin (Fintype.card V) → ℝ
  /-- Eigenvalues are ordered nonincreasingly (`Antitone`). -/
  antitone_γ : Antitone γ
  /-- Each `S k` is an eigenvector of `G.lapMatrix ℝ` with eigenvalue `γ k`. -/
  mulVec_S : ∀ k, G.lapMatrix ℝ *ᵥ ⇑(S k) = γ k • ⇑(S k)
  /-- The last eigenvalue vanishes. -/
  γ_last : γ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 0
  /-- All preceding `n - 1` eigenvalues are strictly positive. -/
  γ_pos : ∀ k : Fin (Fintype.card V), k.val < Fintype.card V - 1 → 0 < γ k
  /-- The last eigenvector is the normalized all-ones vector `|V|^{-1/2} • 1`. -/
  S_last : ∀ i : V,
    S ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ i =
      (Real.sqrt (Fintype.card V : ℝ))⁻¹

/-- **Theorem `evectorformX` (eigenbasis existence)**: every connected graph admits an
`OrderedLaplacianEigenbasis`. -/
theorem exists_orderedLaplacianEigenbasis {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    Nonempty (OrderedLaplacianEigenbasis G) := by
  classical
  set n := Fintype.card V; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  let L := Matrix.toEuclideanLin (G.lapMatrix ℝ)
  have hL_symm : L.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)
  have hL_ones : L ones = 0 := PiLp.ext fun x ↦ by
    simpa [L, Matrix.toLpLin_apply, ones, Pi.one_def] using
      congr_fun (G.lapMatrix_mulVec_one_eq_zero ℝ) x
  have hW_inv : ∀ v ∈ W, L v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  let LW := L.restrict hW_inv; have hLW_symm := hL_symm.restrict_invariant hW_inv
  have hones_ne : ones ≠ 0 := fun h0 ↦ by
    obtain ⟨v₀⟩ := ‹Nonempty V›; simpa [ones] using congr_fun (congrArg WithLp.ofLp h0) v₀
  have hm : Module.finrank ℝ W = n - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ones)
    rw [finrank_span_singleton hones_ne, finrank_euclideanSpace] at hadd
    change 1 + Module.finrank ℝ W = n at hadd; omega
  let bW := hLW_symm.eigenvectorBasis hm; let lamW := hLW_symm.eigenvalues hm
  let c : ℝ := (Real.sqrt n)⁻¹
  let Bvec : Fin n → EuclideanSpace ℝ V := fun k ↦
    if hk : k.val < n - 1 then (bW ⟨k.val, hk⟩ : EuclideanSpace ℝ V) else c • ones
  let lam : Fin n → ℝ := fun k ↦ if hk : k.val < n - 1 then lamW ⟨k.val, hk⟩ else 0
  have hones_sq : ⟪ones, ones⟫_ℝ = n := by rw [PiLp.inner_apply]; simp [ones, n]
  have horth : ∀ j : Fin (n - 1), ⟪(bW j : EuclideanSpace ℝ V), ones⟫_ℝ = 0 := fun j ↦
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW j).2
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · simpa [Bvec, hi, hj, Fin.ext_iff] using
        orthonormal_iff_ite.mp bW.orthonormal ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · simp [Bvec, hi, hj, show i ≠ j from fun h ↦ hj (h ▸ hi), inner_smul_right, horth]
    · dsimp only [Bvec]; rw [dite_eq_right hi, dite_eq_left hj,
        ite_eq_right (show i ≠ j from fun h ↦ hi (h ▸ hj)), inner_smul_left,
        starRingEnd_apply, star_trivial, real_inner_comm, horth, mul_zero]
    · dsimp only [Bvec, c]; rw [dite_eq_right hi, dite_eq_right hj,
        ite_eq_left (Fin.ext (by omega) : i = j), inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, hones_sq, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hn_pos.le, inv_mul_cancel₀ hn_pos.ne']
  let S := OrthonormalBasis.mk hB_orth
    (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [n])).ge
  have hSk : ∀ k : Fin n, S k = Bvec k := fun k ↦ by dsimp [S]; rw [OrthonormalBasis.coe_mk]
  have hlamW_pos : ∀ j : Fin (n - 1), 0 < lamW j := fun j ↦ by
    let u : V → ℝ := ⇑(bW j : EuclideanSpace ℝ V)
    have heig : G.lapMatrix ℝ *ᵥ u = lamW j • u :=
      congrArg WithLp.ofLp (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis hm j))
    have hu1 : u ⬝ᵥ u = 1 := by
      have hn : ‖(bW j : EuclideanSpace ℝ V)‖ ^ 2 = 1 := by
        change ‖(bW j : W)‖ ^ 2 = 1; rw [bW.orthonormal.1 j, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn
      simpa [dotProduct, sq, u, Real.norm_eq_abs, sq_abs] using hn
    have hnn : 0 ≤ lamW j := by
      simpa only [star_trivial, heig, dotProduct_smul, smul_eq_mul, hu1, mul_one] using
        (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg u
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    rw [← h0, zero_smul, ← resistorNetwork_one_laplacianMatrix G] at heig
    obtain ⟨α, hα⟩ := (ResistorNetwork.laplacianMatrix_mulVec_eq_zero_iff_const_of_connected
      ((G.resistorNetwork_connected_iff_of_pos one_pos).mpr hG) _).mp heig
    have hmem : (bW j : EuclideanSpace ℝ V) = α • ones :=
      PiLp.ext fun x ↦ by change u x = α * ones x; simp [ones, hα x]
    have h0' := horth j
    rw [hmem, inner_smul_left, starRingEnd_apply, star_trivial, hones_sq] at h0'
    have hz : (bW j : W) = 0 := Subtype.ext (by
      simp [hmem, (mul_eq_zero.mp h0').resolve_right hn_pos.ne'])
    have h1 := bW.orthonormal.1 j; simp [hz] at h1
  refine ⟨⟨S, lam, fun {i j} hij ↦ ?_, fun k ↦ ?_, ?_, fun k hk ↦ ?_, fun i ↦ ?_⟩⟩
  · by_cases hj : j.val < n - 1
    · have hi := lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hij) hj; dsimp only [lam]
      rw [dite_eq_left hi, dite_eq_left hj]; exact hLW_symm.eigenvalues_antitone hm hij
    · by_cases hi : i.val < n - 1
      · dsimp only [lam]; rw [dite_eq_left hi, dite_eq_right hj]; exact (hlamW_pos ⟨i.val, hi⟩).le
      · dsimp only [lam]; rw [dite_eq_right hi, dite_eq_right hj]
  · rw [hSk k]; by_cases hk : k.val < n - 1
    · dsimp only [Bvec, lam]; rw [dite_eq_left hk, dite_eq_left hk]
      exact congrArg WithLp.ofLp (congrArg Subtype.val
        (hLW_symm.apply_eigenvectorBasis hm ⟨k.val, hk⟩))
    · dsimp only [Bvec, lam]; rw [dite_eq_right hk, dite_eq_right hk, zero_smul]
      exact congrArg WithLp.ofLp (show L (c • ones) = 0 by rw [map_smul, hL_ones, smul_zero])
  · dsimp only [lam]; rw [dite_eq_right (lt_irrefl _)]
  · dsimp only [lam]; rw [dite_eq_left hk]; exact hlamW_pos ⟨k.val, hk⟩
  · rw [hSk]; dsimp only [Bvec]; rw [dite_eq_right (lt_irrefl _)]; simp [c, ones, n]

/-- **Theorem `evectorformX` (parts (ii)–(iii))**: for `k < |V| - 1`, `B.S k` is an eigenvector of
`shiftedLaplacianInv G` with eigenvalue `(B.γ k)⁻¹`. -/
theorem shiftedLaplacianInv_mulVec_basis_of_lt {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (B : OrderedLaplacianEigenbasis G) {k : Fin (Fintype.card V)}
    (hk : k.val < Fintype.card V - 1) :
    shiftedLaplacianInv G *ᵥ ⇑(B.S k) = (B.γ k)⁻¹ • ⇑(B.S k) := by
  have horth : ⟪B.S ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩, B.S k⟫_ℝ = 0 :=
    B.S.orthonormal.2 fun h ↦ hk.ne' (congrArg Fin.val h)
  have hsum : ∑ i : V, B.S k i = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
    simp only [dotProduct, show ∀ i : V, (B.S ⟨Fintype.card V - 1,
      Nat.sub_lt Fintype.card_pos Nat.one_pos⟩).ofLp i = (Real.sqrt (Fintype.card V : ℝ))⁻¹
      from B.S_last, ← Finset.sum_mul, mul_eq_zero] at horth
    exact horth.resolve_right
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos)))
  have hL_shift :
      (G.lapMatrix ℝ + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V) *ᵥ ⇑(B.S k) =
        B.γ k • ⇑(B.S k) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec,
      show allOnesMatrix V *ᵥ ⇑(B.S k) = 0 by ext i; simp [Matrix.mulVec, dotProduct, hsum],
      smul_zero, add_zero, B.mulVec_S]
  have hmul := congrArg (shiftedLaplacianInv G *ᵥ ·) hL_shift
  rw [Matrix.mulVec_mulVec, shiftedLaplacianInv_mul_eq_one G hG, Matrix.one_mulVec,
    Matrix.mulVec_smul] at hmul
  rw [← inv_smul_smul₀ (B.γ_pos k hk).ne' (shiftedLaplacianInv G *ᵥ ⇑(B.S k)), ← hmul]

/-- **Theorem `evectorformX` (parts (ii)–(iii))**: the last Laplacian eigenvector `|V|^{-1/2} • 1`
is an eigenvector of `shiftedLaplacianInv G` with eigenvalue `1`. -/
theorem shiftedLaplacianInv_mulVec_basis_last {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (B : OrderedLaplacianEigenbasis G) :
    shiftedLaplacianInv G *ᵥ
        ⇑(B.S ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) =
      ⇑(B.S ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  let lastIdx : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hJ : ((Fintype.card V : ℝ)⁻¹ • allOnesMatrix V) *ᵥ ⇑(B.S lastIdx) = ⇑(B.S lastIdx) := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, allOnesMatrix_apply,
      smul_eq_mul, mul_one]
    simp_rw [show ∀ x : V, (B.S lastIdx).ofLp x = (Real.sqrt (Fintype.card V : ℝ))⁻¹
      from B.S_last, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hn_ne, one_mul]
  have hmul := congrArg (shiftedLaplacianInv G *ᵥ ·)
    (show (G.lapMatrix ℝ + (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V) *ᵥ ⇑(B.S lastIdx) =
        ⇑(B.S lastIdx) by rw [Matrix.add_mulVec, B.mulVec_S, B.γ_last, zero_smul, zero_add, hJ])
  rwa [Matrix.mulVec_mulVec, shiftedLaplacianInv_mul_eq_one G hG, Matrix.one_mulVec,
    eq_comm] at hmul

/-- **Theorem `evectorformX` (part (ii))**: the eigenvalue multiset of `shiftedLaplacianInv G`
consists of `1` together with `(B.γ k)⁻¹` for `k < |V| - 1`. -/
theorem roots_charpoly_shiftedLaplacianInv {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (B : OrderedLaplacianEigenbasis G) :
    (shiftedLaplacianInv G).charpoly.roots =
      1 ::ₘ Finset.univ.val.map fun k : Fin (Fintype.card V - 1) ↦
        (B.γ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)⟩)⁻¹ := by
  set n := Fintype.card V; have hn1 : 1 ≤ n := Fintype.card_pos
  let μ : Fin n → ℝ := fun k ↦ if hk : k.val < n - 1 then (B.γ k)⁻¹ else 1
  have hμ : ∀ k : Fin n, shiftedLaplacianInv G *ᵥ ⇑(B.S k) = μ k • ⇑(B.S k) := fun k ↦ by
    by_cases hk : k.val < n - 1
    · dsimp only [μ]; rw [dite_eq_left hk]; exact shiftedLaplacianInv_mulVec_basis_of_lt hG B hk
    · have hk_lt : k.val < n := k.isLt
      obtain rfl : k = ⟨n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
        Fin.ext (by change k.val = n - 1; omega)
      dsimp only [μ]; rw [dite_eq_right (lt_irrefl _), one_smul]
      exact shiftedLaplacianInv_mulVec_basis_last hG B
  let e : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin n)
  have hcp := charpoly_eq_prod_of_orthonormalBasis e B.S μ hμ
  have hbind : ∀ s : Multiset (Fin n),
      (s.bind fun k ↦ ({μ k} : Multiset ℝ)) = s.map μ := fun s ↦
    Multiset.induction_on s (by simp) fun a s ih ↦ by simp
  rw [hcp, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦
    Polynomial.X_sub_C_ne_zero (μ k))]
  simp only [Polynomial.roots_X_sub_C]
  rw [hbind]
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hsplit : (Finset.univ : Finset (Fin n)).val =
      lastIdx ::ₘ (Finset.univ.erase lastIdx).val := by
    rw [← Finset.insert_val_of_notMem (Finset.notMem_erase lastIdx _),
      Finset.insert_erase (Finset.mem_univ lastIdx)]
  have hlast_val : μ lastIdx = 1 := by
    dsimp only [μ, lastIdx]; rw [dite_eq_right (lt_irrefl _)]
  let emb : Fin (n - 1) ↪ Fin n := Fin.castLEEmb (Nat.sub_le n 1)
  have herase : Finset.univ.erase lastIdx = Finset.univ.map emb := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, and_true, Finset.mem_map,
      emb, Fin.castLEEmb_apply, Fin.ext_iff, lastIdx]
    constructor
    · intro hne; have hx := x.isLt; exact ⟨⟨x.val, by omega⟩, trivial, rfl⟩
    · rintro ⟨k, -, hkx⟩; have hk := k.isLt; dsimp at hkx; omega
  rw [hsplit, Multiset.map_cons, hlast_val, herase, Finset.map_val, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun k _ ↦ ?_
  have hlt : (emb k).val < n - 1 := k.isLt
  dsimp only [Function.comp_apply, μ]
  rw [dite_eq_left hlt]
  rfl

/-- **Theorem `evectorformX` (part (iv))**: entrywise spectral expansion of
`shiftedLaplacianInv G` along any `OrderedLaplacianEigenbasis`. -/
theorem shiftedLaplacianInv_entry_eq_sum {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (B : OrderedLaplacianEigenbasis G) (i j : V) :
    shiftedLaplacianInv G i j =
      (Fintype.card V : ℝ)⁻¹ +
        ∑ k : Fin (Fintype.card V - 1),
          (B.γ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)⟩)⁻¹ *
            B.S ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)⟩ i *
              B.S ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)⟩ j := by
  set n := Fintype.card V; have hn1 : 1 ≤ n := Fintype.card_pos
  let μ : Fin n → ℝ := fun k ↦ if hk : k.val < n - 1 then (B.γ k)⁻¹ else 1
  have hμ : ∀ k : Fin n, shiftedLaplacianInv G *ᵥ ⇑(B.S k) = μ k • ⇑(B.S k) := fun k ↦ by
    by_cases hk : k.val < n - 1
    · dsimp only [μ]; rw [dite_eq_left hk]; exact shiftedLaplacianInv_mulVec_basis_of_lt hG B hk
    · have hk_lt : k.val < n := k.isLt
      obtain rfl : k = ⟨n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
        Fin.ext (by change k.val = n - 1; omega)
      dsimp only [μ]; rw [dite_eq_right (lt_irrefl _), one_smul]
      exact shiftedLaplacianInv_mulVec_basis_last hG B
  let ej : EuclideanSpace ℝ V := EuclideanSpace.single j (1 : ℝ)
  have hvec : Pi.single j (1 : ℝ) = ∑ k : Fin n, B.S k j • ⇑(B.S k) := by
    have h1 := congrArg WithLp.ofLp (B.S.sum_repr' ej).symm
    have hej : ⇑ej = Pi.single j (1 : ℝ) := by ext v; simp [ej, Pi.single_apply]
    simp only [show ∀ k : Fin n, ⟪B.S k, ej⟫_ℝ = B.S k j from fun k ↦ by
      simp [EuclideanSpace.inner_eq_star_dotProduct, ej], WithLp.ofLp_sum, WithLp.ofLp_smul] at h1
    simpa [hej] using h1
  have hX : shiftedLaplacianInv G i j = ∑ k : Fin n, μ k * B.S k i * B.S k j := by
    calc shiftedLaplacianInv G i j = (shiftedLaplacianInv G *ᵥ Pi.single j (1 : ℝ)) i := by simp
      _ = ∑ k : Fin n, B.S k j * (shiftedLaplacianInv G *ᵥ ⇑(B.S k)) i := by
          rw [hvec, Matrix.mulVec_sum]; simp [Matrix.mulVec_smul]
      _ = ∑ k : Fin n, μ k * B.S k i * B.S k j := Finset.sum_congr rfl fun k _ ↦ by
          rw [hμ k]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  let eFin : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
  rw [hX, ← Equiv.sum_comp eFin, Fin.sum_univ_castSucc, add_comm]; congr 1
  · rw [show eFin (Fin.last (n - 1)) = ⟨n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from
      Fin.ext rfl]
    dsimp only [μ]; rw [dite_eq_right (lt_irrefl _), one_mul, B.S_last, B.S_last, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg n)]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_lt : (eFin k.castSucc).val < n - 1 := k.isLt
    dsimp only [μ]; rw [dite_eq_left hk_lt,
      show eFin k.castSucc = ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)⟩ from Fin.ext rfl]

/-- Spectral sum representation of `(G.lapMatrix ℝ).hermitianPseudoInverse` entries along any
`OrderedLaplacianEigenbasis`. -/
theorem hermitianPseudoInverse_lapMatrix_entry_eq_sum {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (B : OrderedLaplacianEigenbasis G) (i j : V) :
    (G.lapMatrix ℝ).hermitianPseudoInverse i j =
      ∑ k : Fin (Fintype.card V - 1),
        (B.γ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)⟩)⁻¹ *
          B.S ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)⟩ i *
            B.S ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)⟩ j := by
  have h := shiftedLaplacianInv_entry_eq_sum hG B i j
  rw [shiftedLaplacianInv_eq_pinv_add G hG, Matrix.add_apply, Matrix.smul_apply,
    allOnesMatrix_apply, smul_eq_mul, mul_one] at h; linarith

private lemma sum_hermitianPseudoInverse_lapMatrix_row {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    ∑ j : V, (G.lapMatrix ℝ).hermitianPseudoInverse i j = 0 := by
  obtain h | h := isEmpty_or_nonempty V
  · simp
  · have hmul := (G.resistorNetwork 1).hermitianPseudoInverse_laplacianMatrix_mul_allOnes
    rw [resistorNetwork_one_laplacianMatrix] at hmul
    simpa [Matrix.mul_apply, allOnesMatrix_apply] using congrFun (congrFun hmul i) i

/-- Formula relating vertex resistance degree to the diagonal of `L†` and `tr(L†)`:
`R_i = |V| * (L†)_{ii} + tr(L†)`. -/
theorem resDegree_eq_card_mul_pinv_diag_add_trace {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (i : V) :
    resDegree G i =
      (Fintype.card V : ℝ) * (G.lapMatrix ℝ).hermitianPseudoInverse i i +
        (G.lapMatrix ℝ).hermitianPseudoInverse.trace := by
  rw [resDegree_def]
  simp_rw [resDist_eq_pinv_entry hG i, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.sum_neg_distrib, ← Finset.mul_sum,
    sum_hermitianPseudoInverse_lapMatrix_row G i, mul_zero, neg_zero, add_zero]; rfl

/-- **Proposition `resreg` (`resreg.tex:192-194`)**: a connected graph is resistance regular iff
all diagonal entries of `(G.lapMatrix ℝ).hermitianPseudoInverse` are equal. -/
theorem isResRegular_iff_pinv_diag_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    IsResRegular G ↔
      ∀ i j : V,
        (G.lapMatrix ℝ).hermitianPseudoInverse i i =
          (G.lapMatrix ℝ).hermitianPseudoInverse j j := by
  have : Nonempty V := hG.nonempty
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [isResRegular_iff_all_eq]; refine forall₂_congr fun i j ↦ ?_
  rw [resDegree_eq_card_mul_pinv_diag_add_trace hG i,
    resDegree_eq_card_mul_pinv_diag_add_trace hG j, add_right_cancel_iff, mul_right_inj' hn_ne]

/-- Resistance regularity characterization via diagonal entries of `shiftedLaplacianInv G`
(`resreg.tex:226`). -/
theorem isResRegular_iff_shiftedLaplacianInv_diag_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    IsResRegular G ↔ ∀ i j : V, shiftedLaplacianInv G i i = shiftedLaplacianInv G j j := by
  rw [isResRegular_iff_pinv_diag_eq hG]
  exact forall₂_congr fun i j ↦ by simp [shiftedLaplacianInv_eq_pinv_add G hG]

end LaplacianPseudoinverseAndSpectrum

section CompleteGraphAndBlockSpectrum

/-- Correspondence between the unordered `IsHermitian.eigenvalues` and sorted `resEigenvalues`. -/
theorem resMatrix_eigenvalues_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    (isHermitian_resMatrix G).eigenvalues v =
      resEigenvalues G ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm v) := by
  simp [resEigenvalues_def, Matrix.IsHermitian.eigenvalues]

/-- If every eigenvector `q v` of a real Hermitian matrix `A` either is orthogonal to `y` or is a
`c`-eigenvector of `B`, then `B *ᵥ y = c • y`. -/
theorem mulVec_eq_smul_of_eigenvectorBasis {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hH : A.IsHermitian) {y : V → ℝ} {c : ℝ}
    (h : ∀ v : V,
      y ⬝ᵥ ⇑(hH.eigenvectorBasis v) = 0 ∨
        B *ᵥ ⇑(hH.eigenvectorBasis v) = c • ⇑(hH.eigenvectorBasis v)) :
    B *ᵥ y = c • y := by
  let q := hH.eigenvectorBasis; let yE : EuclideanSpace ℝ V := WithLp.toLp 2 y
  suffices Matrix.toEuclideanLin B yE = c • yE from congrArg WithLp.ofLp this
  have hterm : ∀ v : V, ⟪q v, yE⟫_ℝ • Matrix.toEuclideanLin B (q v) = ⟪q v, yE⟫_ℝ • (c • q v) :=
    fun v ↦ (h v).elim (fun h0 ↦ by
      have hi : ⟪q v, yE⟫_ℝ = 0 := by rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp [hi]) (fun hB ↦ by
      congr 1; exact PiLp.ext fun i ↦ by simpa [Matrix.toLpLin_apply] using congrFun hB i)
  conv_lhs => rw [← q.sum_repr' yE]
  simp_rw [map_sum, map_smul, hterm, smul_comm _ c, ← Finset.smul_sum, q.sum_repr' yE]

/-- **Theorem `distinct` (`resreg.tex:195-197`)**: a connected graph with at most two distinct
`R`-eigenvalues is complete. -/
theorem eq_top_of_card_resSpectrum_le_two {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : (resSpectrum G).toFinset.card ≤ 2) :
    G = ⊤ := by
  classical
  set n := Fintype.card V; have hn2 : 2 ≤ n := Fintype.one_lt_card
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  set R := resMatrix G; set ρ₁ := resSpectralRadius G
  have hirr := isIrreducible_resMatrix hG
  obtain ⟨r, -, v, hv_pos, hRv⟩ := hirr.exists_mulVec_eq_smul
  obtain rfl : r = ρ₁ := (resSpectralRadius_eq_of_mulVec_eq_smul hv_pos hRv).symm
  have hcount : (resSpectrum G).count ρ₁ = 1 := by
    rw [resSpectrum_eq_roots, Polynomial.count_roots,
      hirr.rootMultiplicity_charpoly_eq_one hv_pos hRv]
  let k0 : Fin n := ⟨0, Fintype.card_pos⟩; let k1 : Fin n := ⟨1, hn2⟩
  let ρ₂ := resEigenvalues G k1
  have hk0_eig : resEigenvalues G k0 = ρ₁ := (resSpectralRadius_eq_resEigenvalues_zero G).symm
  have hne_rho1 : ∀ k : Fin n, k ≠ k0 → resEigenvalues G k ≠ ρ₁ := fun k hk hkeq ↦ by
    have hsplit : (Finset.univ : Finset (Fin n)).val = k0 ::ₘ (Finset.univ.erase k0).val := by
      rw [← Finset.insert_val_of_notMem (Finset.notMem_erase k0 _),
        Finset.insert_erase (Finset.mem_univ k0)]
    have hc2 : 2 ≤ (resSpectrum G).count ρ₁ := by
      rw [resSpectrum_def, hsplit, Multiset.map_cons, hk0_eig, Multiset.count_cons_self]
      exact Nat.succ_le_succ (Multiset.count_pos.mpr (Multiset.mem_map.mpr
        ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, hkeq⟩))
    omega
  have hk_eq : ∀ k : Fin n, k ≠ k0 → resEigenvalues G k = ρ₂ := fun k hk ↦ by
    by_contra hne
    have hsub : {ρ₁, ρ₂, resEigenvalues G k} ⊆ (resSpectrum G).toFinset := fun x hx ↦ by
      rw [Multiset.mem_toFinset, resSpectrum_def, Multiset.mem_map]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨k0, Finset.mem_univ k0, hk0_eig⟩
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact ⟨k1, Finset.mem_univ k1, rfl⟩
        · exact ⟨k, Finset.mem_univ k, (Finset.mem_singleton.mp hx'').symm⟩
    have h3 : ({ρ₁, ρ₂, resEigenvalues G k} : Finset ℝ).card = 3 := by
      have hk10 : k1 ≠ k0 := by simp [k0, k1, Fin.ext_iff]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · exact Finset.notMem_singleton.mpr (Ne.symm hne)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(hne_rho1 k1 hk10).symm, (hne_rho1 k hk).symm⟩
    exact absurd ((Finset.card_le_card hsub).trans hcard) (by omega)
  have hρ₂_lt : ρ₂ < ρ₁ := lt_of_le_of_ne (hk0_eig ▸ resEigenvalues_antitone G (Fin.zero_le k1))
    (hne_rho1 k1 (by simp [k0, k1, Fin.ext_iff]))
  have hvv_pos : 0 < v ⬝ᵥ v := by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    exact lt_of_lt_of_le (mul_self_pos.mpr (hv_pos v₀).ne')
      (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ v₀))
  let z : V → ℝ := (Real.sqrt (v ⬝ᵥ v))⁻¹ • v
  have hz_pos : ∀ i, 0 < z i := fun i ↦ mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hvv_pos)) (hv_pos i)
  have hz_dot : z ⬝ᵥ z = 1 := by
    simp only [z, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← mul_assoc]
    rw [← mul_inv, Real.mul_self_sqrt hvv_pos.le, inv_mul_cancel₀ hvv_pos.ne']
  have hRz : R *ᵥ z = ρ₁ • z := by rw [Matrix.mulVec_smul, hRv, smul_comm]
  let hH := isHermitian_resMatrix G; let e := Fintype.equivOfCardEq (Fintype.card_fin n)
  let B : Matrix V V ℝ := ρ₂ • 1 + (ρ₁ - ρ₂) • Matrix.of (fun i j ↦ z i * z j)
  have hRB : R = B := by
    suffices hmul : ∀ x : V → ℝ, R *ᵥ x = B *ᵥ x by
      ext i j; simpa [Matrix.mulVec_single_one] using congrFun (hmul (Pi.single j 1)) i
    intro x; let c := x ⬝ᵥ z; let y := x - c • z
    have hyz : y ⬝ᵥ z = 0 := by simp [y, c, sub_dotProduct, smul_dotProduct, hz_dot]
    have hRy : R *ᵥ y = ρ₂ • y := mulVec_eq_smul_of_eigenvectorBasis hH fun u ↦ by
      by_cases hu : u = e k0
      · subst hu; left
        have hq : R *ᵥ ⇑(hH.eigenvectorBasis (e k0)) = ρ₁ • ⇑(hH.eigenvectorBasis (e k0)) := by
          have he0 : hH.eigenvalues (e k0) = ρ₁ := by
            rw [resMatrix_eigenvalues_eq, Equiv.symm_apply_apply]; exact hk0_eig
          exact he0 ▸ hH.mulVec_eigenvectorBasis (e k0)
        obtain ⟨α, hα⟩ := hirr.exists_eq_smul_of_mulVec_eq_smul hz_pos hRz hq
        rw [hα, dotProduct_smul, hyz, smul_zero]
      · right; have hne : e.symm u ≠ k0 := fun h ↦
          hu (e.symm.injective (h.trans (Equiv.symm_apply_apply e k0).symm))
        rw [← (resMatrix_eigenvalues_eq G u).trans (hk_eq _ hne)]
        exact hH.mulVec_eigenvectorBasis u
    have hB_mul : ∀ w : V → ℝ, B *ᵥ w = ρ₂ • w + ((ρ₁ - ρ₂) * (w ⬝ᵥ z)) • z := fun w ↦ by
      have hM : (Matrix.of fun a b ↦ z a * z b) *ᵥ w = (w ⬝ᵥ z) • z := by
        ext i; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      change (ρ₂ • (1 : Matrix V V ℝ) + (ρ₁ - ρ₂) • Matrix.of (fun a b ↦ z a * z b)) *ᵥ w = _
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hM,
        smul_smul]
    have hBy : B *ᵥ y = ρ₂ • y := by rw [hB_mul, hyz, mul_zero, zero_smul, add_zero]
    have hBz : B *ᵥ z = ρ₁ • z := by rw [hB_mul, hz_dot, mul_one]; ext i; simp; ring
    have hRx : R *ᵥ x = c • (R *ᵥ z) + R *ᵥ y := by
      conv_lhs => rw [show x = c • z + y by simp [y]]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    have hBx : B *ᵥ x = c • (B *ᵥ z) + B *ᵥ y := by
      conv_lhs => rw [show x = c • z + y by simp [y]]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hRx, hBx, hRz, hBz, hRy, hBy]
  have hz_sq : ∀ i : V, z i ^ 2 = -ρ₂ / (ρ₁ - ρ₂) := fun i ↦ by
    have hii := congrFun (congrFun hRB i) i
    simp only [R, resMatrix_diag, B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, Matrix.of_apply, smul_eq_mul, mul_one, ← sq] at hii
    field_simp [(sub_pos.mpr hρ₂_lt).ne']; linarith
  have hz_const : ∀ i j : V, z i = z j := fun i j ↦ by
    nlinarith [(hz_sq i).trans (hz_sq j).symm, hz_pos i, hz_pos j]
  set d := -ρ₂
  have hdist_const : ∀ i j : V, i ≠ j → resDist G i j = d := fun i j hij ↦ by
    have hRij := congrFun (congrFun hRB i) j
    simp only [R, resMatrix_apply, B, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hij,
      ↓reduceIte, Matrix.of_apply, smul_eq_mul, mul_zero, zero_add] at hRij
    rw [hz_const i j] at hRij; rw [hRij, ← hz_const i j, ← sq, hz_sq i]
    dsimp [d]; field_simp [(sub_pos.mpr hρ₂_lt).ne']
  have hdeg_const : ∀ i : V, resDegree G i = ((n : ℝ) - 1) * d := fun i ↦ by
    rw [resDegree_def, ← Finset.add_sum_erase Finset.univ (fun j ↦ resDist G i j)
        (Finset.mem_univ i), resDist_self, zero_add,
      Finset.sum_congr rfl fun j hj ↦ hdist_const i j (Finset.ne_of_mem_erase hj).symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  set L := G.lapMatrix ℝ; set Lpinv := L.hermitianPseudoInverse
  have htr : Lpinv.trace = ((n : ℝ) - 1) * d / 2 := by
    have hsum := Finset.sum_congr rfl fun i (_ : i ∈ (Finset.univ : Finset V)) ↦
      (resDegree_eq_card_mul_pinv_diag_add_trace hG i).symm.trans (hdeg_const i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum
    change (n : ℝ) * Lpinv.trace + n * Lpinv.trace = ((n : ℝ) - 1) * (n * d) at hsum
    nlinarith [hn_pos]
  have hpinv_diag : ∀ i : V, Lpinv i i = ((n : ℝ) - 1) * d / (2 * n) := fun i ↦ by
    have h := (resDegree_eq_card_mul_pinv_diag_add_trace hG i).symm.trans (hdeg_const i)
    change (n : ℝ) * Lpinv i i + Lpinv.trace = ((n : ℝ) - 1) * d at h
    rw [htr] at h; field_simp [hn_pos.ne'] at h ⊢; linarith
  have hpinv_eq : Lpinv = (d / 2) • (1 - (n : ℝ)⁻¹ • allOnesMatrix V) := by
    ext i j; by_cases hij : i = j
    · subst hij; rw [hpinv_diag i]; simp [allOnesMatrix_apply]; field_simp [hn_pos.ne']
    · have hd := hdist_const i j hij; rw [resDist_eq_pinv_entry hG i j] at hd
      change Lpinv i i + Lpinv j j - 2 * Lpinv i j = d at hd
      rw [hpinv_diag i, hpinv_diag j] at hd
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, hij, ↓reduceIte,
        allOnesMatrix_apply, smul_eq_mul, mul_one, zero_sub]
      field_simp [hn_pos.ne'] at hd ⊢; linarith
  have hL_eq : (d / 2) • L = 1 - (n : ℝ)⁻¹ • allOnesMatrix V := by
    have hl := lapMatrix_mul_hermitianPseudoInverse hG
    have hLJ : L * allOnesMatrix V = 0 := by
      have h0 := (G.resistorNetwork 1).laplacianMatrix_mul_allOnes
      rwa [resistorNetwork_one_laplacianMatrix] at h0
    rwa [show (G.lapMatrix ℝ).hermitianPseudoInverse = Lpinv from rfl, hpinv_eq, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hLJ, smul_zero, sub_zero] at hl
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  have hd_pos : 0 < d := hdist_const a b hab ▸ resDist_pos_of_ne hG hab
  ext i j; simp only [SimpleGraph.top_adj]; refine ⟨fun h ↦ h.ne, fun hij ↦ ?_⟩
  have hLij := congrFun (congrFun hL_eq i) j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, hij, ↓reduceIte,
    allOnesMatrix_apply, smul_eq_mul, mul_one, zero_sub] at hLij
  have hneg : L i j < 0 := by nlinarith [inv_pos.mpr hn_pos]
  by_contra hnadj
  have h0 : L i j = 0 := by
    simp [L, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hij, hnadj]
  linarith

/-- Corollary of Theorem `distinct`: a connected graph with exactly two distinct `R`-eigenvalues
is complete. -/
theorem eq_top_of_card_resSpectrum_eq_two {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : (resSpectrum G).toFinset.card = 2) :
    G = ⊤ :=
  eq_top_of_card_resSpectrum_le_two hG hcard.le

/-- **Lemma `BS` (`resreg.tex:198-200`)**: characteristic polynomial of a symmetric `2 × 2`
block matrix `fromBlocks B₀ B₁ B₁ B₀`. -/
theorem charpoly_fromBlocks_symm_block {n : Type*} [Fintype n] [DecidableEq n]
    (B₀ B₁ : Matrix n n ℝ) :
    (Matrix.fromBlocks B₀ B₁ B₁ B₀).charpoly = (B₀ + B₁).charpoly * (B₀ - B₁).charpoly := by
  let P : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 1 1 1 (-1)
  let Q : Matrix (n ⊕ n) (n ⊕ n) ℝ := (1 / 2 : ℝ) • P
  have hQP : Q * P = 1 := by
    have hPP : P * P = (2 : ℝ) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
      simp only [P, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_neg, neg_neg,
        add_neg_cancel, ← two_smul ℝ (1 : Matrix n n ℝ), ← Matrix.fromBlocks_one,
        Matrix.fromBlocks_smul, smul_zero]
    rw [Matrix.smul_mul, hPP, smul_smul]; norm_num
  have hP_comm : P * Matrix.fromBlocks (B₀ + B₁) 0 0 (B₀ - B₁) =
      Matrix.fromBlocks B₀ B₁ B₁ B₀ * P := by
    simp only [P, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero,
      add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, sub_eq_add_neg]
    rw [neg_add_rev, neg_neg, add_comm B₁ B₀]
  have hconj : P * (Matrix.fromBlocks (B₀ + B₁) 0 0 (B₀ - B₁) * Q) =
      Matrix.fromBlocks B₀ B₁ B₁ B₀ := by
    rw [← Matrix.mul_assoc, hP_comm, Matrix.mul_assoc,
      show P * Q = 1 by have := hQP; rw [Matrix.smul_mul] at this; rwa [Matrix.mul_smul],
      Matrix.mul_one]
  rw [← hconj, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hQP, Matrix.mul_one,
    Matrix.charpoly_fromBlocks_zero₁₂]

/-- **Lemma `BS` (`resreg.tex:198-200`, multiset roots)**: eigenvalue multiset of a symmetric
`2 × 2` block matrix `fromBlocks B₀ B₁ B₁ B₀`. -/
theorem roots_charpoly_fromBlocks_symm_block {n : Type*} [Fintype n] [DecidableEq n]
    (B₀ B₁ : Matrix n n ℝ) :
    (Matrix.fromBlocks B₀ B₁ B₁ B₀).charpoly.roots =
      (B₀ + B₁).charpoly.roots + (B₀ - B₁).charpoly.roots := by
  rw [charpoly_fromBlocks_symm_block]
  exact Polynomial.roots_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
    (Matrix.charpoly_monic _).ne_zero)

/-- Eigenvalue multiset of `a • 1 + b • allOnesMatrix V` on a nonempty finite type. -/
theorem roots_charpoly_smul_one_add_smul_allOnes {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (a b : ℝ) :
    (a • (1 : Matrix V V ℝ) + b • allOnesMatrix V).charpoly.roots =
      (a + (Fintype.card V : ℝ) * b) ::ₘ Multiset.replicate (Fintype.card V - 1) a := by
  set n := Fintype.card V
  obtain ⟨B⟩ :=
    exists_orderedLaplacianEigenbasis (SimpleGraph.connected_top : (⊤ : SimpleGraph V).Connected)
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  let μ : Fin n → ℝ := fun k ↦ if k = lastIdx then a + (n : ℝ) * b else a
  have hmul : ∀ k : Fin n,
      (a • (1 : Matrix V V ℝ) + b • allOnesMatrix V) *ᵥ ⇑(B.S k) = μ k • ⇑(B.S k) := by
    intro k
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    by_cases hk : k = lastIdx
    · subst hk
      have hJ : allOnesMatrix V *ᵥ ⇑(B.S lastIdx) = (n : ℝ) • ⇑(B.S lastIdx) := by
        ext i
        simp only [Matrix.mulVec, dotProduct, allOnesMatrix_apply, one_mul, Pi.smul_apply,
          smul_eq_mul]
        simp_rw [show ∀ x : V, (B.S lastIdx).ofLp x = (Real.sqrt n)⁻¹ from B.S_last,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rfl
      rw [hJ, smul_smul, ← add_smul]
      simp [μ, mul_comm]
    · have horth : ⟪B.S lastIdx, B.S k⟫_ℝ = 0 := B.S.orthonormal.2 (Ne.symm hk)
      have hsum : ∑ i : V, B.S k i = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
        simp only [dotProduct,
          show ∀ i : V, (B.S lastIdx).ofLp i = (Real.sqrt n)⁻¹ from B.S_last,
          ← Finset.sum_mul, mul_eq_zero] at horth
        exact horth.resolve_right (inv_ne_zero (Real.sqrt_ne_zero'.mpr hn_pos))
      have hJ : allOnesMatrix V *ᵥ ⇑(B.S k) = 0 := by
        ext i; simp [Matrix.mulVec, dotProduct, allOnesMatrix_apply, hsum]
      rw [hJ, smul_zero, add_zero]
      simp [μ, hk]
  let e : Fin n ≃ V := Fintype.equivOfCardEq (Fintype.card_fin n)
  have hcp := charpoly_eq_prod_of_orthonormalBasis e B.S μ hmul
  rw [hcp, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦
    Polynomial.X_sub_C_ne_zero (μ k))]
  simp only [Polynomial.roots_X_sub_C]
  have hbind : (Finset.univ.val.bind fun k ↦ ({μ k} : Multiset ℝ)) = Finset.univ.val.map μ :=
    Multiset.induction_on Finset.univ.val (by simp) fun _ _ _ ↦ by simp
  rw [hbind]
  have hsplit : (Finset.univ : Finset (Fin n)).val =
      lastIdx ::ₘ (Finset.univ.erase lastIdx).val := by
    rw [← Finset.insert_val_of_notMem (Finset.notMem_erase lastIdx _),
      Finset.insert_erase (Finset.mem_univ lastIdx)]
  rw [hsplit, Multiset.map_cons, show μ lastIdx = a + (n : ℝ) * b by simp [μ]]
  congr 1
  have hmap : Multiset.map μ (Finset.univ.erase lastIdx).val =
      Multiset.map (fun _ ↦ a) (Finset.univ.erase lastIdx).val := by
    refine Multiset.map_congr rfl fun k hk ↦ ?_
    have hne : k ≠ lastIdx := (Finset.mem_erase.mp (Finset.mem_val.mp hk)).1
    simp [μ, hne]
  rw [hmap, Multiset.map_const']
  change Multiset.replicate (Finset.univ.erase lastIdx).card a = Multiset.replicate (n - 1) a
  rw [Finset.card_erase_of_mem (Finset.mem_univ lastIdx), Finset.card_univ, Fintype.card_fin]

end CompleteGraphAndBlockSpectrum

end Papers.arxiv_2405_18177
