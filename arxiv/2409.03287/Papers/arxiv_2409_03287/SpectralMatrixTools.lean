module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi Shetty, B. R. Rakshith, Sayinath
   Udupa N. V., "On the $\mathcal{ABS}$ spectrum and energy of graphs", arXiv:2409.03287v1,
   https://arxiv.org/abs/2409.03287v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.JordanWielandtSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
public import PaperLib.Combinatorics.SpectralGraph.ThreeEigenvalues
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted

import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Matrix and Spectral Graph Prerequisites for $\mathcal{ABS}$ Spectrum and Energy

Reusable matrix-theoretic and spectral graph prerequisites required across the formalization of
"On the $\mathcal{ABS}$ spectrum and energy of graphs" (`arXiv:2409.03287`), proved unconditionally
under standard Lean axioms on top of `Mathlib`, `TauCeti`, and `PaperLib`.

## Main declarations

- **Cauchy interlacing**: `cauchy_interlacing_submatrix`.
- **Perron–Frobenius monotonicity, irreducibility, and row-sum bounds**:
  `realSpectralRadius_mono_of_nonneg`, `eigenvalues₀_zero_eq_realSpectralRadius_of_nonneg`,
  `maxEigenvalue_mono_of_nonneg`, `isIrreducible_of_le`, `realSpectralRadius_lt_of_isIrreducible`,
  `maxEigenvalue_lt_of_isIrreducible`, `isIrreducible_weightedAdjMatrix_of_connected`,
  `weightedSpectralRadius_eq_realSpectralRadius_of_nonneg`,
  `weightedSpectralRadius_pos_of_isIrreducible`,
  `rootMultiplicity_weightedSpectralRadius_eq_one_of_isIrreducible`,
  `weightedAdjEigenvalues_lt_of_isIrreducible`, `rowSum_le_maxEigenvalue`,
  `maxEigenvalue_le_rowSum`, `rowSums_const_of_sum_eq_card_mul_maxEigenvalue`.
- **Jordan–Wielandt block dilation spectrum**: `blockDilation_eigenvalues_symm`,
  `blockDilation_eigenvalues_eq_singularValues`.
- **Collatz–Wielandt subinvariance upper bound**: `eigenvalue_le_of_mulVec_le_of_isIrreducible`.
- **Strongly regular graphs and three distinct eigenvalues**:
  `connected_regular_isSRG_iff_hasThreeEigenvalues`, `isSRGWith_eq_params_eigenvalues`.
- **Merikoski–Kumar spread lower bound**: `spread_ge_two_mul_sqrt_row_sq_sum`.

## Source correspondence

Corresponds to the external prerequisites cited in `abse.tex`:
- Lemma 2.1 (`\label{cit}`): `cauchy_interlacing_submatrix`.
- Lemma 2.2 (`\label{b_1b_2}`), Perron–Frobenius irreducibility, and row-sum bounds
  (Horn–Johnson, Theorem 8.1.22): `realSpectralRadius_mono_of_nonneg`,
  `maxEigenvalue_mono_of_nonneg`, `realSpectralRadius_lt_of_isIrreducible`,
  `maxEigenvalue_lt_of_isIrreducible`, `isIrreducible_weightedAdjMatrix_of_connected`,
  `weightedSpectralRadius_pos_of_isIrreducible`,
  `rootMultiplicity_weightedSpectralRadius_eq_one_of_isIrreducible`,
  `weightedAdjEigenvalues_lt_of_isIrreducible`, `rowSum_le_maxEigenvalue`,
  `maxEigenvalue_le_rowSum`, `rowSums_const_of_sum_eq_card_mul_maxEigenvalue`.
- Lemma 2.3 (`\label{origin}`): `blockDilation_eigenvalues_symm`,
  `blockDilation_eigenvalues_eq_singularValues`.
- Lemma 3.2 (`\label{PBT}`): `eigenvalue_le_of_mulVec_le_of_isIrreducible`.
- Lemma 4.1 (`\label{strongly}`) and non-complete SRG eigenvalue evaluation:
  `connected_regular_isSRG_iff_hasThreeEigenvalues`, `isSRGWith_eq_params_eigenvalues`.
- Lemma 4.2 (`\label{spread}`): `spread_ge_two_mul_sqrt_row_sq_sum`.
-/

@[expose] public section

namespace Papers.arxiv_2409_03287

open SimpleGraph Matrix
open scoped Matrix

/-! ### 1. Cauchy Interlacing for Principal Submatrices -/

section CauchyInterlacing

/-- **Cauchy interlacing theorem** for principal submatrices of real symmetric matrices: for any
embedding `f : m ↪ n`, every sorted eigenvalue `(hA.submatrix f).eigenvalues₀ i` is sandwiched
between `hA.eigenvalues₀ (i + (|n| - |m|))` and `hA.eigenvalues₀ i`. -/
theorem cauchy_interlacing_submatrix {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : m ↪ n)
    (i : Fin (Fintype.card m)) :
    hA.eigenvalues₀ ⟨i.1 + (Fintype.card n - Fintype.card m),
        by have := i.2; have := Fintype.card_le_of_embedding f; omega⟩ ≤
      (hA.submatrix f).eigenvalues₀ i ∧
    (hA.submatrix f).eigenvalues₀ i ≤
      hA.eigenvalues₀ (Fin.castLE (Fintype.card_le_of_embedding f) i) := by
  refine ⟨?_, hA.eigenvalues₀_submatrix_le f i⟩
  have hlo := hA.eigenvalues₀_le_eigenvalues₀_submatrix f i
  exact (le_of_eq (congrArg hA.eigenvalues₀ (Fin.ext rfl))).trans hlo

end CauchyInterlacing

/-! ### 2. Perron–Frobenius Monotonicity, Irreducibility, and Row-Sum Bounds -/

section PerronFrobeniusAndRowSums

private lemma exists_quiverPath_length_eq_of_le {n : Type*} {B₁ B₂ : Matrix n n ℝ}
    (hle : ∀ i j, B₁ i j ≤ B₂ i j) {i j : n} (p : @Quiver.Path n B₁.toQuiver i j) :
    ∃ q : @Quiver.Path n B₂.toQuiver i j,
      @Quiver.Path.length n B₂.toQuiver _ _ q = @Quiver.Path.length n B₁.toQuiver _ _ p := by
  let _ : Quiver n := B₁.toQuiver
  induction p with
  | nil => exact ⟨@Quiver.Path.nil n B₂.toQuiver i, rfl⟩
  | cons _ e ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨@Quiver.Path.cons n B₂.toQuiver _ _ _ q
      (PLift.up (lt_of_lt_of_le e.down (hle _ _))), ?_⟩
    exact congrArg (· + 1) hq

/-- Entrywise comparison `B₁ ≤ B₂` preserves matrix irreducibility. -/
theorem isIrreducible_of_le {n : Type*} {B₁ B₂ : Matrix n n ℝ}
    (hB₁ : B₁.IsIrreducible) (hle : ∀ i j, B₁ i j ≤ B₂ i j) : B₂.IsIrreducible :=
  ⟨fun i j ↦ (hB₁.nonneg i j).trans (hle i j), fun i j ↦
    let ⟨p, hp⟩ := hB₁.connected i j
    let ⟨q, hq⟩ := exists_quiverPath_length_eq_of_le hle p
    ⟨q, hq ▸ hp⟩⟩

/-- Entrywise monotonicity of `Matrix.realSpectralRadius` for nonnegative real matrices. -/
theorem realSpectralRadius_mono_of_nonneg {n : Type*} [Fintype n] {B₁ B₂ : Matrix n n ℝ}
    (hB₁ : ∀ i j, 0 ≤ B₁ i j) (hle : ∀ i j, B₁ i j ≤ B₂ i j) :
    B₁.realSpectralRadius ≤ B₂.realSpectralRadius := by
  rcases isEmpty_or_nonempty n with _ | _
  · rw [Matrix.realSpectralRadius_isEmpty, Matrix.realSpectralRadius_isEmpty]
  · obtain ⟨r, -, hρ, v, hv_nn, hv_ne, hBv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hB₁
    have hB₂_nn : ∀ i j, 0 ≤ B₂ i j := fun i j ↦ (hB₁ i j).trans (hle i j)
    have hsmul : r • v ≤ B₂ *ᵥ v := fun i ↦ by
      have hi : (r • v) i = (B₁ *ᵥ v) i := (congrFun hBv i).symm
      rw [hi]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle i j) (hv_nn j)
    have hle_spec := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hB₂_nn hv_nn hv_ne hsmul
    change _ ≤ _root_.spectralRadius ℂ (B₂.map Complex.ofRealHom : Matrix n n ℂ) at hle_spec
    change _root_.spectralRadius ℂ (B₁.map Complex.ofRealHom : Matrix n n ℂ) =
      ENNReal.ofReal r at hρ
    rw [← B₂.ofReal_realSpectralRadius_eq, ← hρ, ← B₁.ofReal_realSpectralRadius_eq] at hle_spec
    exact (ENNReal.ofReal_le_ofReal_iff B₂.realSpectralRadius_nonneg).mp hle_spec

/-- For a nonnegative real symmetric matrix on a nonempty index type, the largest sorted
eigenvalue `hM.eigenvalues₀ 0` equals `M.realSpectralRadius`. -/
theorem eigenvalues₀_zero_eq_realSpectralRadius_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {M : Matrix n n ℝ} (hM : M.IsHermitian) (hnn : ∀ i j, 0 ≤ M i j) :
    hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = M.realSpectralRadius := by
  have hMs : M.IsSymm := isHermitian_iff_isSymm.mp hM
  rw [hMs.realSpectralRadius_eq_maxEigenvalue_of_nonneg hnn, hMs.maxEigenvalue_eq_eigenvalues₀_zero]

/-- Entrywise monotonicity of the largest eigenvalue for nonnegative real symmetric matrices. -/
theorem maxEigenvalue_mono_of_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {B₁ B₂ : Matrix n n ℝ} (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian)
    (hnn : ∀ i j, 0 ≤ B₁ i j) (hle : ∀ i j, B₁ i j ≤ B₂ i j) :
    hB₁.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ hB₂.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hB₂_nn : ∀ i j, 0 ≤ B₂ i j := fun i j ↦ (hnn i j).trans (hle i j)
  rw [eigenvalues₀_zero_eq_realSpectralRadius_of_nonneg hB₁ hnn,
    eigenvalues₀_zero_eq_realSpectralRadius_of_nonneg hB₂ hB₂_nn]
  exact realSpectralRadius_mono_of_nonneg hnn hle

/-- Strict entrywise monotonicity of `Matrix.realSpectralRadius` when the smaller matrix is
irreducible and `B₁ ≠ B₂`. -/
theorem realSpectralRadius_lt_of_isIrreducible {n : Type*} [Fintype n] {B₁ B₂ : Matrix n n ℝ}
    (hB₁_irr : B₁.IsIrreducible) (hle : ∀ i j, B₁ i j ≤ B₂ i j) (hne : B₁ ≠ B₂) :
    B₁.realSpectralRadius < B₂.realSpectralRadius := by
  have hex : ∃ i₀ j₀ : n, B₁ i₀ j₀ ≠ B₂ i₀ j₀ := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext h)
  obtain ⟨i₀, j₀, hne_ij⟩ := hex
  have hlt_ij : B₁ i₀ j₀ < B₂ i₀ j₀ := lt_of_le_of_ne (hle i₀ j₀) hne_ij
  have : Nonempty n := ⟨i₀⟩
  have hB₂_irr : B₂.IsIrreducible := isIrreducible_of_le hB₁_irr hle
  obtain ⟨r₁, -, v₁, hv₁_pos, hB₁v₁⟩ := hB₁_irr.exists_mulVec_eq_smul
  obtain ⟨r₂, -, u, hu_pos, hB₂u⟩ := hB₂_irr.transpose.exists_mulVec_eq_smul
  have hr₁_eq : B₁.realSpectralRadius = r₁ :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hB₁_irr.nonneg hv₁_pos hB₁v₁
  have hr₂_eq : B₂.realSpectralRadius = r₂ := by
    rw [← Matrix.realSpectralRadius_transpose B₂]
    exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hB₂_irr.transpose.nonneg hu_pos hB₂u
  have huv_pos : 0 < u ⬝ᵥ v₁ :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hu_pos i) (hv₁_pos i)) Finset.univ_nonempty
  have hdiff : (r₂ - r₁) * (u ⬝ᵥ v₁) = ∑ i : n, u i * ∑ j : n, (B₂ i j - B₁ i j) * v₁ j := by
    have h1 : r₁ * (u ⬝ᵥ v₁) = u ⬝ᵥ (B₁ *ᵥ v₁) := by
      rw [hB₁v₁, dotProduct_smul, smul_eq_mul]
    have h2 : r₂ * (u ⬝ᵥ v₁) = u ⬝ᵥ (B₂ *ᵥ v₁) := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hB₂u, smul_dotProduct, smul_eq_mul]
    rw [sub_mul, h2, h1]
    simp only [dotProduct, Matrix.mulVec, ← Finset.sum_sub_distrib, ← mul_sub, sub_mul]
  have hterm_nn : ∀ i j : n, 0 ≤ u i * ((B₂ i j - B₁ i j) * v₁ j) := fun i j ↦
    mul_nonneg (hu_pos i).le (mul_nonneg (sub_nonneg.mpr (hle i j)) (hv₁_pos j).le)
  have hsum_pos : 0 < ∑ i : n, u i * ∑ j : n, (B₂ i j - B₁ i j) * v₁ j := by
    simp_rw [Finset.mul_sum]
    have hpos0 : 0 < u i₀ * ((B₂ i₀ j₀ - B₁ i₀ j₀) * v₁ j₀) :=
      mul_pos (hu_pos i₀) (mul_pos (sub_pos.mpr hlt_ij) (hv₁_pos j₀))
    have hin : u i₀ * ((B₂ i₀ j₀ - B₁ i₀ j₀) * v₁ j₀) ≤
        ∑ j : n, u i₀ * ((B₂ i₀ j - B₁ i₀ j) * v₁ j) :=
      Finset.single_le_sum (fun j _ ↦ hterm_nn i₀ j) (Finset.mem_univ j₀)
    have hout : ∑ j : n, u i₀ * ((B₂ i₀ j - B₁ i₀ j) * v₁ j) ≤
        ∑ i : n, ∑ j : n, u i * ((B₂ i j - B₁ i j) * v₁ j) :=
      Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j)
        (Finset.mem_univ i₀)
    exact lt_of_lt_of_le hpos0 (hin.trans hout)
  have hr_lt : r₁ < r₂ := by
    have hmul_pos : 0 < (r₂ - r₁) * (u ⬝ᵥ v₁) := hdiff ▸ hsum_pos
    linarith [pos_of_mul_pos_left hmul_pos huv_pos.le]
  rwa [hr₁_eq, hr₂_eq]

/-- Strict entrywise monotonicity of the largest eigenvalue for real symmetric nonnegative matrices
when `B₁` is irreducible and `B₁ ≠ B₂`. -/
theorem maxEigenvalue_lt_of_isIrreducible {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {B₁ B₂ : Matrix n n ℝ} (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian)
    (hB₁_irr : B₁.IsIrreducible) (hle : ∀ i j, B₁ i j ≤ B₂ i j) (hne : B₁ ≠ B₂) :
    hB₁.eigenvalues₀ ⟨0, Fintype.card_pos⟩ < hB₂.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hB₂_nn : ∀ i j, 0 ≤ B₂ i j := fun i j ↦ (hB₁_irr.nonneg i j).trans (hle i j)
  rw [eigenvalues₀_zero_eq_realSpectralRadius_of_nonneg hB₁ hB₁_irr.nonneg,
    eigenvalues₀_zero_eq_realSpectralRadius_of_nonneg hB₂ hB₂_nn]
  exact realSpectralRadius_lt_of_isIrreducible hB₁_irr hle hne

private noncomputable def walkToWeightedQuiverPath {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {φ : ℝ → ℝ → ℝ}
    (hφ_pos : ∀ u v, G.Adj u v → 0 < φ (G.degree u) (G.degree v)) :
    ∀ {u v : V}, G.Walk u v → @Quiver.Path V (G.weightedAdjMatrix φ).toQuiver u v
  | _, _, .nil => @Quiver.Path.nil V (G.weightedAdjMatrix φ).toQuiver _
  | _, _, .cons hadj w =>
    let _ : Quiver V := (G.weightedAdjMatrix φ).toQuiver
    have hpos : (0 : ℝ) < G.weightedAdjMatrix φ _ _ := by
      simp only [SimpleGraph.weightedAdjMatrix_apply, hadj, ↓reduceIte]
      exact hφ_pos _ _ hadj
    (Quiver.Hom.toPath (PLift.up hpos)).comp (walkToWeightedQuiverPath G hφ_pos w)

private lemma walkToWeightedQuiverPath_length {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {φ : ℝ → ℝ → ℝ}
    (hφ_pos : ∀ u v, G.Adj u v → 0 < φ (G.degree u) (G.degree v)) :
    ∀ {u v : V} (w : G.Walk u v),
      @Quiver.Path.length V (G.weightedAdjMatrix φ).toQuiver _ _
        (walkToWeightedQuiverPath G hφ_pos w) = w.length
  | _, _, .nil => rfl
  | _, _, .cons _ w => by
    let _ : Quiver V := (G.weightedAdjMatrix φ).toQuiver
    dsimp only [walkToWeightedQuiverPath]
    rw [@Quiver.Path.length_comp V (G.weightedAdjMatrix φ).toQuiver,
      @Quiver.Path.length_toPath V (G.weightedAdjMatrix φ).toQuiver,
      walkToWeightedQuiverPath_length G hφ_pos w, SimpleGraph.Walk.length_cons, Nat.add_comm]

/-- For a connected nontrivial finite simple graph `G` and nonnegative degree weight `φ` that is
strictly positive on every edge, `G.weightedAdjMatrix φ` is irreducible. -/
theorem isIrreducible_weightedAdjMatrix_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {φ : ℝ → ℝ → ℝ}
    (hφ_nn : ∀ x y, 0 ≤ φ x y)
    (hφ_pos : ∀ u v, G.Adj u v → 0 < φ (G.degree u) (G.degree v)) :
    (G.weightedAdjMatrix φ).IsIrreducible := by
  refine ⟨fun u v ↦ ?_, fun i j ↦ ?_⟩
  · simp only [SimpleGraph.weightedAdjMatrix_apply]
    split_ifs
    · exact hφ_nn _ _
    · exact le_rfl
  · obtain ⟨k, hki⟩ := exists_ne i
    obtain ⟨w₁⟩ := hG i k
    obtain ⟨w₂⟩ := hG k j
    have hw₁_pos : 0 < w₁.length := by
      rw [Nat.pos_iff_ne_zero]
      intro hlen
      exact hki.symm (SimpleGraph.Walk.eq_of_length_eq_zero hlen)
    let w : G.Walk i j := w₁.append w₂
    refine ⟨walkToWeightedQuiverPath G hφ_pos w, ?_⟩
    rw [walkToWeightedQuiverPath_length G hφ_pos w, SimpleGraph.Walk.length_append]
    exact lt_of_lt_of_le hw₁_pos (Nat.le_add_right _ _)

/-- When `G.weightedAdjMatrix φ` is entrywise nonnegative and `φ` is symmetric,
`G.weightedSpectralRadius φ hφ` coincides with `(G.weightedAdjMatrix φ).realSpectralRadius`. -/
theorem weightedSpectralRadius_eq_realSpectralRadius_of_nonneg {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {φ : ℝ → ℝ → ℝ}
    (hφ : ∀ x y, φ x y = φ y x) (hnn : ∀ i j, 0 ≤ G.weightedAdjMatrix φ i j) :
    G.weightedSpectralRadius φ hφ = (G.weightedAdjMatrix φ).realSpectralRadius := by
  rw [G.weightedSpectralRadius_def, G.weightedAdjEigenvalues_def]
  exact eigenvalues₀_zero_eq_realSpectralRadius_of_nonneg (G.isHermitian_weightedAdjMatrix φ hφ) hnn

private lemma weightedSpectralRadius_perron_of_isIrreducible {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {φ : ℝ → ℝ → ℝ}
    (hφ : ∀ x y, φ x y = φ y x) (hirr : (G.weightedAdjMatrix φ).IsIrreducible) :
    ∃ v : V → ℝ, (∀ x, 0 < v x) ∧
      G.weightedAdjMatrix φ *ᵥ v = G.weightedSpectralRadius φ hφ • v ∧
      0 < G.weightedSpectralRadius φ hφ := by
  obtain ⟨r, hr_pos, v, hv_pos, hmul⟩ := hirr.exists_mulVec_eq_smul
  have hρ : (G.weightedAdjMatrix φ).realSpectralRadius = r :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hirr.nonneg hv_pos hmul
  have hspec : G.weightedSpectralRadius φ hφ = r := by
    rw [weightedSpectralRadius_eq_realSpectralRadius_of_nonneg hφ hirr.nonneg, hρ]
  exact ⟨v, hv_pos, hspec.symm ▸ hmul, hspec ▸ hr_pos⟩

/-- When `G.weightedAdjMatrix φ` is irreducible, `G.weightedSpectralRadius φ hφ` is strictly
positive. -/
theorem weightedSpectralRadius_pos_of_isIrreducible {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {φ : ℝ → ℝ → ℝ}
    (hφ : ∀ x y, φ x y = φ y x) (hirr : (G.weightedAdjMatrix φ).IsIrreducible) :
    0 < G.weightedSpectralRadius φ hφ := by
  obtain ⟨_, _, _, hpos⟩ := weightedSpectralRadius_perron_of_isIrreducible hφ hirr
  exact hpos

/-- When `G.weightedAdjMatrix φ` is irreducible, `G.weightedSpectralRadius φ hφ` is a simple root
of `(G.weightedAdjMatrix φ).charpoly`. -/
theorem rootMultiplicity_weightedSpectralRadius_eq_one_of_isIrreducible {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {φ : ℝ → ℝ → ℝ} (hφ : ∀ x y, φ x y = φ y x)
    (hirr : (G.weightedAdjMatrix φ).IsIrreducible) :
    (G.weightedAdjMatrix φ).charpoly.rootMultiplicity (G.weightedSpectralRadius φ hφ) = 1 := by
  obtain ⟨v, hv_pos, hmul, _⟩ := weightedSpectralRadius_perron_of_isIrreducible hφ hirr
  exact hirr.rootMultiplicity_charpoly_eq_one hv_pos hmul

/-- When `G.weightedAdjMatrix φ` is irreducible, every non-principal weighted eigenvalue satisfies
`G.weightedAdjEigenvalues φ hφ i < G.weightedSpectralRadius φ hφ`. -/
theorem weightedAdjEigenvalues_lt_of_isIrreducible {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {φ : ℝ → ℝ → ℝ}
    (hφ : ∀ x y, φ x y = φ y x) (hirr : (G.weightedAdjMatrix φ).IsIrreducible)
    {i : Fin (Fintype.card V)} (hi : 0 < i.1) :
    G.weightedAdjEigenvalues φ hφ i < G.weightedSpectralRadius φ hφ := by
  refine lt_of_le_of_ne (G.weightedAdjEigenvalues_le_weightedSpectralRadius φ hφ i) fun heq ↦ ?_
  set r := G.weightedSpectralRadius φ hφ
  have hmult : (G.weightedAdjMatrix φ).charpoly.rootMultiplicity r = 1 :=
    rootMultiplicity_weightedSpectralRadius_eq_one_of_isIrreducible hφ hirr
  have hcnt : (G.weightedAdjMatrix φ).charpoly.roots.count r = 1 := by
    rwa [Polynomial.count_roots]
  rw [G.roots_charpoly_weightedAdjMatrix φ hφ] at hcnt
  let S : Finset (Fin (Fintype.card V)) :=
    Finset.univ.filter fun j ↦ G.weightedAdjEigenvalues φ hφ j = r
  have hcard_eq : (Multiset.map (G.weightedAdjEigenvalues φ hφ) Finset.univ.val).count r =
      S.card := by
    rw [Multiset.count_map]
    refine congrArg Multiset.card ?_
    change Multiset.filter (fun j ↦ r = G.weightedAdjEigenvalues φ hφ j) Finset.univ.val =
      (Finset.univ.filter fun j ↦ G.weightedAdjEigenvalues φ hφ j = r).val
    rw [Finset.filter_val]
    exact Multiset.filter_congr fun j _ ↦ eq_comm
  have h1lt : 1 < S.card := by
    refine Finset.one_lt_card.mpr ⟨⟨0, Fintype.card_pos⟩, ?_, i, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (G.weightedSpectralRadius_def φ hφ).symm
    · simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using heq
    · exact Fin.ne_of_val_ne (Nat.ne_of_lt hi)
  omega

/-- The minimum row sum of a real symmetric matrix is at most its largest eigenvalue. -/
theorem rowSum_le_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, M i j) ≤
      hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hMs : M.IsSymm := isHermitian_iff_isSymm.mp hM
  let ones : n → ℝ := Function.const n 1
  have hray := hMs.dotProduct_mulVec_le_maxEigenvalue_mul ones
  rw [hMs.maxEigenvalue_eq_eigenvalues₀_zero] at hray
  have hdot : ones ⬝ᵥ ones = (Fintype.card n : ℝ) := by simp [ones, dotProduct]
  have hquad : ones ⬝ᵥ (M *ᵥ ones) = ∑ i, ∑ j, M i j := by
    simp [ones, dotProduct, Matrix.mulVec]
  have hinf : (Fintype.card n : ℝ) *
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, M i j) ≤ ∑ i, ∑ j, M i j := by
    calc (Fintype.card n : ℝ) * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ j, M i j)
        = ∑ _i : n, Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ∑ j, M k j) := by
          simp [nsmul_eq_mul]
      _ ≤ ∑ i : n, ∑ j, M i j :=
          Finset.sum_le_sum fun i _ ↦ Finset.inf'_le _ (Finset.mem_univ i)
  rw [hdot, hquad] at hray
  exact le_of_mul_le_mul_left (hinf.trans (by linarith)) (Nat.cast_pos.mpr Fintype.card_pos)

/-- For an entrywise nonnegative real symmetric matrix, the largest eigenvalue is at most the
maximum row sum. -/
theorem maxEigenvalue_le_rowSum {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (hnn : ∀ i j, 0 ≤ M i j) :
    hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, M i j) := by
  have hMs : M.IsSymm := isHermitian_iff_isSymm.mp hM
  obtain ⟨v, hv1, heig⟩ := hMs.exists_unit_eigenvector_maxEigenvalue
  rw [hMs.maxEigenvalue_eq_eigenvalues₀_zero] at heig
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ |v i|) Finset.univ_nonempty
  have hvi₀_pos : 0 < |v i₀| := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
    exact (abs_pos.mpr hj).trans_le (hi₀ j (Finset.mem_univ j))
  set μ : ℝ := hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  have hbound : μ * |v i₀| ≤ (∑ j, M i₀ j) * |v i₀| := by
    calc μ * |v i₀|
        ≤ |μ| * |v i₀| := mul_le_mul_of_nonneg_right (le_abs_self μ) hvi₀_pos.le
      _ = |(M *ᵥ v) i₀| := by
          rw [← abs_mul, ← smul_eq_mul, ← Pi.smul_apply, ← heig]
      _ = |∑ j, M i₀ j * v j| := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j, |M i₀ j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, M i₀ j * |v j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hnn i₀ j)]
      _ ≤ ∑ j, M i₀ j * |v i₀| :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (hnn i₀ j)
      _ = (∑ j, M i₀ j) * |v i₀| := (Finset.sum_mul _ _ _).symm
  exact (le_of_mul_le_mul_right hbound hvi₀_pos).trans
    (Finset.le_sup' (fun i ↦ ∑ j, M i j) (Finset.mem_univ i₀))

/-- If the total entry sum of a real symmetric matrix `M` equals `|n| * λ_max(M)`, then every row
sum of `M` equals `λ_max(M)`. -/
theorem rowSums_const_of_sum_eq_card_mul_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {M : Matrix n n ℝ} (hM : M.IsHermitian)
    (hsum : ∑ i, ∑ j, M i j = (Fintype.card n : ℝ) * hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩)
    (i : n) :
    ∑ j, M i j = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hMs : M.IsSymm := isHermitian_iff_isSymm.mp hM
  let ones : n → ℝ := Function.const n 1
  have hray : ones ⬝ᵥ (M *ᵥ ones) = hMs.maxEigenvalue * (ones ⬝ᵥ ones) := by
    rw [hMs.maxEigenvalue_eq_eigenvalues₀_zero]
    have h1 : ones ⬝ᵥ (M *ᵥ ones) = ∑ i, ∑ j, M i j := by simp [ones, dotProduct, Matrix.mulVec]
    have h2 : ones ⬝ᵥ ones = (Fintype.card n : ℝ) := by simp [ones, dotProduct]
    rw [h1, h2, hsum, mul_comm]
  have heig := congrFun (hMs.mulVec_eq_maxEigenvalue_smul_of_dotProduct hray) i
  rw [hMs.maxEigenvalue_eq_eigenvalues₀_zero] at heig
  simpa [ones, Matrix.mulVec, dotProduct] using heig

end PerronFrobeniusAndRowSums

/-! ### 3. Block Dilation Spectrum and Singular Values -/

section BlockDilationSymmetry

/-- The sorted eigenvalues of the Hermitian Jordan–Wielandt block dilation
`Matrix.blockDilation C` are symmetric about zero: reversing the index negates the eigenvalue. -/
theorem blockDilation_eigenvalues_symm {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (C : Matrix m n ℝ) (i : Fin (Fintype.card (m ⊕ n))) :
    (Matrix.isHermitian_blockDilation C).eigenvalues₀ (Fin.rev i) =
      -(Matrix.isHermitian_blockDilation C).eigenvalues₀ i :=
  Matrix.eigenvalues₀_blockDilation_rev C i

/-- **Jordan–Wielandt theorem (Lemma 2.3, `\label{origin}`)**: for `C : Matrix m n ℝ` with
$q = \min\{|m|, |n|\}$, the top $q$ sorted eigenvalues of `Matrix.blockDilation C` equal the
singular values $\sigma_1 \ge \dots \ge \sigma_q$ of `C`, the middle $| |m| - |n| |$ eigenvalues
vanish, and the remaining $q$ eigenvalues satisfy symmetry under `Fin.rev`
($-\sigma_q \ge \dots \ge -\sigma_1$). -/
theorem blockDilation_eigenvalues_eq_singularValues {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (C : Matrix m n ℝ) :
    (∀ k : Fin (Fintype.card (m ⊕ n)),
      (k : ℕ) < min (Fintype.card m) (Fintype.card n) →
        (Matrix.isHermitian_blockDilation C).eigenvalues₀ k =
          (Matrix.toEuclideanLin C).singularValues k) ∧
    (∀ k : Fin (Fintype.card (m ⊕ n)),
      min (Fintype.card m) (Fintype.card n) ≤ (k : ℕ) →
      (k : ℕ) + min (Fintype.card m) (Fintype.card n) < Fintype.card (m ⊕ n) →
        (Matrix.isHermitian_blockDilation C).eigenvalues₀ k = 0) ∧
    (∀ k : Fin (Fintype.card (m ⊕ n)),
      (Matrix.isHermitian_blockDilation C).eigenvalues₀ (Fin.rev k) =
        -(Matrix.isHermitian_blockDilation C).eigenvalues₀ k) :=
  ⟨fun _ hk ↦ Matrix.eigenvalues₀_blockDilation_of_lt_min C hk,
   fun _ hlo hhi ↦ Matrix.eigenvalues₀_blockDilation_eq_zero_of_between C hlo hhi,
   fun k ↦ Matrix.eigenvalues₀_blockDilation_rev C k⟩

end BlockDilationSymmetry

/-! ### 4. Collatz–Wielandt Subinvariance Upper Bound -/

section SubinvarianceBound

/-- **Collatz–Wielandt subinvariance upper bound**: if `P` is a real irreducible matrix and
`Y ≥ 0` (`Y ≠ 0`) satisfies `P *ᵥ Y ≤ t • Y`, then every real eigenvalue `θ` of `P` satisfies
`θ ≤ t`. -/
theorem eigenvalue_le_of_mulVec_le_of_isIrreducible {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.IsIrreducible) {Y : n → ℝ} (hY_nn : ∀ i, 0 ≤ Y i)
    (hY_ne : Y ≠ 0) {t : ℝ} (hPY : ∀ i, (P *ᵥ Y) i ≤ t * Y i) {θ : ℝ}
    (hθ : ∃ v : n → ℝ, v ≠ 0 ∧ P *ᵥ v = θ • v) :
    θ ≤ t := by
  classical
  have hY_pos : ∀ i : n, 0 < Y i := by
    by_contra h
    push Not at h
    obtain ⟨a, ha⟩ := h
    have ha0 : Y a = 0 := le_antisymm ha (hY_nn a)
    have hstep : ∀ {x y : n}, 0 < P x y → Y x = 0 → Y y = 0 := fun {x y} hPxy hx0 ↦ by
      have hsum0 : ∑ j, P x j * Y j = 0 := by
        refine le_antisymm ?_ (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP.nonneg x j) (hY_nn j))
        calc ∑ j, P x j * Y j = (P *ᵥ Y) x := rfl
          _ ≤ t * Y x := hPY x
          _ = 0 := by rw [hx0, mul_zero]
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hP.nonneg x j) (hY_nn j)).mp hsum0 y (Finset.mem_univ y)
      exact (mul_eq_zero.mp hterm).resolve_left hPxy.ne'
    have hpath : ∀ {x y : n} (p : @Quiver.Path n P.toQuiver x y), Y x = 0 → Y y = 0 := by
      intro x y p
      let _ : Quiver n := P.toQuiver
      induction p with
      | nil => exact fun hx ↦ hx
      | cons _ e ih => exact fun hx ↦ hstep e.down (ih hx)
    have hall : ∀ b : n, Y b = 0 := fun b ↦
      let ⟨p, _⟩ := hP.connected a b
      hpath p ha0
    exact hY_ne (funext hall)
  obtain ⟨v, hv_ne, hPv⟩ := hθ
  let y : n → ℝ := fun i ↦ |v i|
  have hy_nn : 0 ≤ y := fun i ↦ abs_nonneg (v i)
  have hy_ne : y ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    exact Function.ne_iff.mpr ⟨i₀, abs_ne_zero.mpr hi₀⟩
  have hle_abs : |θ| • y ≤ P *ᵥ y := fun i ↦ by
    calc (|θ| • y) i = |θ * v i| := by simp [y, abs_mul]
      _ = |(P *ᵥ v) i| := by rw [← smul_eq_mul, ← Pi.smul_apply, ← hPv]
      _ = |∑ j, P i j * v j| := rfl
      _ ≤ ∑ j, |P i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = (P *ᵥ y) i := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hP.nonneg i j)]
  have hle_t : |θ| ≤ t :=
    Matrix.le_of_smul_le_mulVec hP.nonneg hY_pos hPY hy_nn hy_ne hle_abs
  exact (le_abs_self θ).trans hle_t

end SubinvarianceBound

/-! ### 5. Strongly Regular Graphs and Three Distinct Eigenvalues -/

section StronglyRegularCharacterization

private lemma exists_nonadj_of_ne_top {V : Type*} {G : SimpleGraph V} (hG : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra h
  push Not at h
  exact hG (by ext u v; exact ⟨fun hadj ↦ hadj.ne, h u v⟩)

private lemma exists_induced_path_three_of_walk {V : Type*} {G : SimpleGraph V} :
    ∀ {n : ℕ} {a b : V} (p : G.Walk a b), p.length = n → a ≠ b → ¬ G.Adj a b →
      ∃ u v w : V, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧ ¬ G.Adj u w := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b p hlen hab hnab
    cases p with
    | nil => exact absurd rfl hab
    | cons h1 q =>
      rename_i v
      cases q with
      | nil => exact absurd h1 hnab
      | cons h2 r =>
        rename_i c
        by_cases hac : a = c
        · subst hac
          exact ih r.length (by simp [← hlen]) r rfl hab hnab
        · by_cases hadj : G.Adj a c
          · exact ih (r.length + 1) (by simp [← hlen]) (.cons hadj r) rfl hab hnab
          · exact ⟨a, v, c, h1.ne, h2.ne, hac, h1, h2, hadj⟩

private lemma not_hasThreeEigenvalues_top {V : Type*} [Fintype V] [DecidableEq V]
    {θ₀ θ₁ θ₂ : ℝ} [DecidableRel (⊤ : SimpleGraph V).Adj] :
    ¬ (⊤ : SimpleGraph V).HasThreeEigenvalues θ₀ θ₁ θ₂ := by
  intro h
  have hne : ∀ θ ∈ (⊤ : SimpleGraph V).spectrumMultiset,
      θ = (Fintype.card V : ℝ) - 1 ∨ θ = -1 := by
    intro θ hθ
    obtain ⟨v, hv_ne, hv_mem⟩ :=
      ((⊤ : SimpleGraph V).mem_spectrumMultiset_iff_exists_eigenvector θ).mp hθ
    have hrow : ∀ x : V, (∑ y : V, v y) - v x = θ * v x := fun x ↦ by
      have hx := congrFun (((⊤ : SimpleGraph V).mem_eigenspace_iff θ v).mp hv_mem) x
      have hsum : ((⊤ : SimpleGraph V).adjMatrix ℝ *ᵥ v) x = (∑ y : V, v y) - v x := by
        simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, top_adj]
        have hite : ∀ y : V, (if x ≠ y then (1 : ℝ) else 0) * v y =
            if y ∈ Finset.univ.erase x then v y else 0 := fun y ↦ by
          by_cases hxy : x = y <;> simp [hxy, ne_comm]
        simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        ring
      rwa [hsum] at hx
    by_cases hsum : ∑ y : V, v y = 0
    · obtain ⟨x, hx⟩ := Function.ne_iff.mp hv_ne
      exact Or.inr (mul_right_cancel₀ hx (by linarith [hrow x]))
    · have htot := Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦ hrow x
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum] at htot
      exact Or.inl (mul_right_cancel₀ hsum (by linarith))
  rcases hne θ₀ h.mem_θ₀ with h0 | h0 <;> rcases hne θ₁ h.mem_θ₁ with h1 | h1 <;>
    rcases hne θ₂ h.mem_θ₂ with h2 | h2 <;> linarith [h.lt_left, h.lt_right]

private lemma adjMatrix_sq_apply_eq_card_commonNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    ((G.adjMatrix ℝ) ^ 2) u v = (Fintype.card (G.commonNeighbors u v) : ℝ) := by
  rw [sq, Matrix.mul_apply]
  have hterm : ∀ w : V, G.adjMatrix ℝ u w * G.adjMatrix ℝ w v =
      if w ∈ G.commonNeighbors u v then (1 : ℝ) else 0 := fun w ↦ by
    by_cases huw : G.Adj u w <;> by_cases hvw : G.Adj v w <;>
      simp [SimpleGraph.adjMatrix_apply, SimpleGraph.mem_commonNeighbors, huw, hvw,
        G.adj_comm w v]
  simp_rw [hterm, Finset.sum_boole, Nat.cast_inj]
  rw [Fintype.card_subtype]

/-- **Strongly regular characterization**: a connected regular finite simple graph `G` is a
non-complete strongly regular graph if and only if it has three distinct adjacency eigenvalues. -/
theorem connected_regular_isSRG_iff_hasThreeEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hreg : G.IsRegular) :
    (G ≠ ⊤ ∧ ∃ k ℓ μ, G.IsSRGWith (Fintype.card V) k ℓ μ) ↔
      ∃ θ₀ θ₁ θ₂, G.HasThreeEigenvalues θ₀ θ₁ θ₂ := by
  constructor
  · rintro ⟨hntop, k, ℓ, μ, hG⟩
    obtain ⟨u₀, v₀, huv₀, hnuv₀⟩ := exists_nonadj_of_ne_top hntop
    obtain ⟨p⟩ := hconn u₀ v₀
    obtain ⟨u, v, w, _, _, huw, huv, hvw, hnuw⟩ :=
      exists_induced_path_three_of_walk p rfl huv₀ hnuv₀
    have hμ : 0 < μ := by
      rw [← hG.of_not_adj huw hnuw, Fintype.card_pos_iff]
      exact ⟨v, huv, hvw.symm⟩
    have hkn : k + 1 < Fintype.card V := by
      have hsub : G.neighborFinset u₀ ⊆ (Finset.univ.erase u₀).erase v₀ := fun x hx ↦ by
        rw [Finset.mem_erase, Finset.mem_erase]
        rw [SimpleGraph.mem_neighborFinset] at hx
        exact ⟨fun hxv ↦ hnuv₀ (hxv ▸ hx), hx.ne', Finset.mem_univ x⟩
      have hcard_le := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree, hG.regular u₀,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv₀.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard_le
      have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u₀, v₀, huv₀⟩
      omega
    exact ⟨k, srgEigPos k ℓ μ, srgEigNeg k ℓ μ, hG.hasThreeEigenvalues hμ hkn⟩
  · rintro ⟨θ₀, θ₁, θ₂, hthree⟩
    have hntop : G ≠ ⊤ := fun htop ↦ by subst htop; exact not_hasThreeEigenvalues_top hthree
    refine ⟨hntop, ?_⟩
    obtain ⟨k, hk⟩ := hreg
    obtain ⟨⟨α, hα_pos, _, hrank, hα_deg⟩, _, _⟩ := hthree.exists_perron_rank_one
    obtain ⟨x₀⟩ := hconn.nonempty
    have hα_const : ∀ x : V, α x = α x₀ := fun x ↦ by
      have hsq : (α x) ^ 2 = (α x₀) ^ 2 := by rw [hα_deg x, hα_deg x₀, hk x, hk x₀]
      exact (sq_eq_sq₀ (hα_pos x).le (hα_pos x₀).le).mp hsq
    set c : ℝ := (α x₀) ^ 2
    have hvec : Matrix.vecMulVec α α = c • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
      ext u v
      simp [Matrix.vecMulVec_apply, hα_const u, hα_const v, c, sq]
    rw [hvec] at hrank
    obtain ⟨u₀, v₀, huv₀, hnuv₀⟩ := exists_nonadj_of_ne_top hntop
    obtain ⟨p⟩ := hconn u₀ v₀
    obtain ⟨u₁, v₁, _, _, _, _, hu₁v₁, _, _⟩ :=
      exists_induced_path_three_of_walk p rfl huv₀ hnuv₀
    let μ : ℕ := Fintype.card (G.commonNeighbors u₀ v₀)
    let ℓ : ℕ := Fintype.card (G.commonNeighbors u₁ v₁)
    have hnonadj_eq : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
        (Fintype.card (G.commonNeighbors u v) : ℝ) = c := fun u v huv hnuv ↦ by
      have huv_ent := congrArg (fun M : Matrix V V ℝ ↦ M u v) hrank
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, mul_one, adjMatrix_sq_apply_eq_card_commonNeighbors,
        SimpleGraph.adjMatrix_apply, hnuv, ↓reduceIte, Matrix.one_apply_ne huv, mul_zero,
        sub_zero, add_zero] at huv_ent
      exact huv_ent
    have hc_eq : c = (μ : ℝ) := (hnonadj_eq u₀ v₀ huv₀ hnuv₀).symm
    have hadj_eq : ∀ u v : V, G.Adj u v →
        (Fintype.card (G.commonNeighbors u v) : ℝ) = (μ : ℝ) + (θ₁ + θ₂) := fun u v huv ↦ by
      have huv_ent := congrArg (fun M : Matrix V V ℝ ↦ M u v) hrank
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, mul_one, adjMatrix_sq_apply_eq_card_commonNeighbors,
        SimpleGraph.adjMatrix_apply, huv, ↓reduceIte, Matrix.one_apply_ne huv.ne, mul_zero,
        add_zero] at huv_ent
      linarith
    have hℓ_eq : (ℓ : ℝ) = (μ : ℝ) + (θ₁ + θ₂) := hadj_eq u₁ v₁ hu₁v₁
    refine ⟨k, ℓ, μ, ⟨rfl, hk, ?_, ?_⟩⟩
    · intro u v huv
      exact Nat.cast_injective ((hadj_eq u v huv).trans hℓ_eq.symm)
    · intro u v huv hnuv
      exact Nat.cast_injective ((hnonadj_eq u v huv hnuv).trans hc_eq)

/-- For a strongly regular graph with `ℓ = μ`, `0 < μ`, and `k + 1 < |V|`, the two non-principal
eigenvalues satisfy `s = -r` and `r ^ 2 = k * (|V| - k) / (|V| - 1)`. -/
theorem isSRGWith_eq_params_eigenvalues {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k μ : ℕ} (hG : G.IsSRGWith (Fintype.card V) k μ μ)
    (hμ : 0 < μ) (hkn : k + 1 < Fintype.card V) :
    srgEigNeg k μ μ = -srgEigPos k μ μ ∧
      srgEigPos k μ μ ^ 2 =
        (k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ)) / ((Fintype.card V : ℝ) - 1) := by
  refine ⟨by rw [srgEigNeg_def, srgEigPos_def]; ring, ?_⟩
  have hΔ_pos : 0 < srgDiscriminant k μ μ := hG.srgDiscriminant_pos hμ hkn
  have hsq : srgEigPos k μ μ ^ 2 = (k : ℝ) - (μ : ℝ) := by
    rw [srgEigPos_def, sub_self, zero_add, div_pow, Real.sq_sqrt hΔ_pos.le, srgDiscriminant_def]
    ring
  have hk_pos : 0 < k := hG.k_pos hμ hkn
  have hn_ne : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card V)
    linarith
  have hpar := hG.param_eq_real hμ hkn
  rw [hsq, eq_div_iff hn_ne]
  linear_combination hpar

end StronglyRegularCharacterization

/-! ### 6. Merikoski–Kumar Spread Lower Bound -/

section MerikoskiKumarSpread

/-- **Merikoski–Kumar spread lower bound**: for any real symmetric matrix `M : Matrix n n ℝ`
on a nonempty finite index type and any index `j : n`, twice the Euclidean norm of the `j`-th
off-diagonal row is at most the spectral spread `λ₁(M) - λₙ(M)`. -/
theorem spread_ge_two_mul_sqrt_row_sq_sum {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (j : n) :
    2 * Real.sqrt (∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j), (M j k) ^ 2) ≤
      hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ -
        hM.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  have hMs : M.IsSymm := isHermitian_iff_isSymm.mp hM
  set lam1 : ℝ := hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set lamn : ℝ := hM.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlam_le : lamn ≤ lam1 :=
    hM.eigenvalues₀_antitone (Fin.zero_le _)
  set c : ℝ := (lam1 + lamn) / 2
  set r : ℝ := (lam1 - lamn) / 2
  have hr_nn : 0 ≤ r := by dsimp [r]; linarith
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have heig_sq : ∀ i : n, (hM.eigenvalues i - c) ^ 2 ≤ r ^ 2 := fun i ↦ by
    have hi_eq : hM.eigenvalues i = hM.eigenvalues₀ (e.symm i) := rfl
    have hlo : lamn ≤ hM.eigenvalues i := by
      rw [hi_eq]
      exact hM.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (e.symm i).isLt)
    have hhi : hM.eigenvalues i ≤ lam1 := by
      rw [hi_eq]
      exact hM.eigenvalues₀_antitone (Fin.zero_le _)
    have hprod : (hM.eigenvalues i - c) ^ 2 - r ^ 2 =
        (hM.eigenvalues i - lam1) * (hM.eigenvalues i - lamn) := by
      dsimp [c, r]; ring
    nlinarith
  let u : n → ℝ := Pi.single j 1
  let v : n → ℝ := (M - c • 1) *ᵥ u
  have hv_apply : ∀ k : n, k ≠ j → v k = M j k := fun k hkj ↦ by
    have hsym : M k j = M j k := by simpa using hM.apply j k
    simp [v, u, hkj, hsym]
  have hS_le : ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j), (M j k) ^ 2 ≤ v ⬝ᵥ v := by
    have hcongr : ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j), (M j k) ^ 2 =
        ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j), (v k) ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hv_apply k (Finset.mem_filter.mp hk).2]
    rw [hcongr]
    simpa [dotProduct, sq] using
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦ sq_nonneg (v k)
  let b := hM.eigenvectorBasis
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 u
  let y : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hx_norm : ∑ i : n, (b.repr x i) ^ 2 = 1 := by
    have hnorm : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [x, u, Real.norm_eq_abs, sq_abs]
      rw [Fintype.sum_eq_single j fun k hkj ↦ by simp [hkj]]
      simp
    calc ∑ i : n, (b.repr x i) ^ 2 = ‖b.repr x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
      _ = ‖x‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = 1 := hnorm
  have hy_repr : ∀ i : n, b.repr y i = (hM.eigenvalues i - c) * b.repr x i := fun i ↦ by
    have hy_eq : y = WithLp.toLp 2 (M *ᵥ u) - c • x := by
      ext k
      simp [y, x, v, Matrix.sub_mulVec, Matrix.smul_mulVec]
    have hMu : b.repr (WithLp.toLp 2 (M *ᵥ u)) i = hM.eigenvalues i * b.repr x i := by
      rw [b.repr_apply_apply, b.repr_apply_apply]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
      rw [dotProduct_comm, ← hMs.dotProduct_mulVec_comm, hM.mulVec_eigenvectorBasis,
        dotProduct_smul, smul_eq_mul]
    rw [hy_eq, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hMu]
    ring
  have hv_le : v ⬝ᵥ v ≤ r ^ 2 := by
    calc v ⬝ᵥ v = ∑ k : n, (v k) ^ 2 := by simp [dotProduct, sq]
      _ = ‖y‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq y).symm
      _ = ‖b.repr y‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ i : n, (b.repr y i) ^ 2 := EuclideanSpace.real_norm_sq_eq (b.repr y)
      _ = ∑ i : n, (hM.eigenvalues i - c) ^ 2 * (b.repr x i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hy_repr i, mul_pow]
      _ ≤ ∑ i : n, r ^ 2 * (b.repr x i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig_sq i) (sq_nonneg _)
      _ = r ^ 2 * ∑ i : n, (b.repr x i) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = r ^ 2 := by rw [hx_norm, mul_one]
  have hsqrt := (Real.sqrt_le_sqrt (hS_le.trans hv_le)).trans_eq (Real.sqrt_sq hr_nn)
  dsimp [r] at hsqrt
  linarith

end MerikoskiKumarSpread

end Papers.arxiv_2409_03287
