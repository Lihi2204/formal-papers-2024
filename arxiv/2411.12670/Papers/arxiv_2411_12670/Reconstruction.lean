module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Aldroubi, Victor Bailey, Ilya
   Krishtal, Brendan Miller, Armenak Petrosyan, "Reconstructing Graph Signals from Noisy
   Dynamical Samples", arXiv:2411.12670 (v1), https://arxiv.org/abs/2411.12670v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12670.KrylovFrame

/-!
# Reconstruction of Graph Signals in Paley-Wiener Spaces from Dynamical Samples

This module formalizes the Paley-Wiener dynamical sampling reconstruction theorem from Section 2 of
Aldroubi, Bailey, Krishtal, Miller, and Petrosyan, *Reconstructing Graph Signals from Noisy
Dynamical Samples* (`arXiv:2411.12670v1`), on canonical `SimpleGraph`, `Matrix.unitaryGroup V ℂ`,
`Module.End.krylovAnnihilator`, `FiniteFrame.IsFrame ℂ`, and `EuclideanSpace ℂ V` ($\ell^2(V)$).

## Main declarations

* `Papers.arxiv_2411_12670.pwCol`, `Papers.arxiv_2411_12670.pwKrylovHorizon`,
  `Papers.arxiv_2411_12670.RecoverableFromKrylovSamples`: Spectral columns $b_{1i}$, horizon
  $\max_{i \in \Omega} r_{1i}$, and unique recovery from truncated Krylov vertex samples.
* `Papers.arxiv_2411_12670.paleyWienerReconstructionConditions`,
  `Papers.arxiv_2411_12670.paleyWiener_reconstruction_tfae`,
  `Papers.arxiv_2411_12670.paleyWiener_reconstruction_tfae_of_le`,
  `Papers.arxiv_2411_12670.IsGraphOperatorWithBasis.paleyWiener_reconstruction_tfae`,
  `Papers.arxiv_2411_12670.IsGraphOperatorWithBasis.paleyWiener_reconstruction_tfae_of_le`:
  Five-way equivalence characterizing dynamical sampling reconstruction in $PW_k$.
* `Papers.arxiv_2411_12670.isSubspaceFrame_pwProj_krylov_iff_isOuterFrame_single`,
  `Papers.arxiv_2411_12670.recoverableFromKrylovSamples_single_iff_pwCol`,
  `Papers.arxiv_2411_12670.exists_leftInverse_submoduleDynamicalSamplingMap_iff_matrix`:
  Full-$r_i$ outer-frame, full-$r_i$ sample recovery, and matrix left-inverse bridges.
* `Papers.arxiv_2411_12670.k2_lapMatrix_reconstruction_from_single_vertex`,
  `Papers.arxiv_2411_12670.k3_lowPass_reconstruction_from_single_vertex`:
  Concrete non-degenerate graph operator verifications on $K_2$ and $K_3$.

## Source correspondence

* Section 2 (`main.tex` lines 249–254 & 268–275): `pwCol`, `pwCol_eq_coordPWProj_col`,
  `pwCol_mem_range_coordPWProj`, `coordBlockProj_pwCol_of_lt`, `coordBlockProj_pwCol_of_ge`,
  `annihilatorDeg_pwCol_eq_submatrix`, `annihilatorDeg_pwCol_le_annihilatorDeg_single`,
  `pwKrylovHorizon`, `annihilatorDeg_pwCol_le_pwKrylovHorizon`, `RecoverableFromKrylovSamples`,
  `recoverableFromKrylovSamples_iff_eq_zero`.
* Section 2, Theorem 2 (`\label{mainthm}`, `main.tex` lines 276–404):
  `starProjection_paleyWienerSpace`, `isSubspaceFrame_pwProj_krylov_iff_isOuterFrame_pwCol`,
  `isSubspaceFrame_pwProj_krylov_iff_isOuterFrame_single`,
  `recoverableFromKrylovSamples_single_iff_pwCol`,
  `exists_leftInverse_submoduleDynamicalSamplingMap_iff_matrix`,
  `paleyWienerReconstructionConditions`, `paleyWiener_reconstruction_tfae_of_le`,
  `paleyWiener_reconstruction_tfae`,
  `IsGraphOperatorWithBasis.paleyWiener_reconstruction_tfae_of_le`,
  `IsGraphOperatorWithBasis.paleyWiener_reconstruction_tfae`, `k2UnitaryBasis`,
  `k2UnitaryBasis_mem_unitaryGroup`, `isGraphOperatorWithBasis_completeGraph_fin2`,
  `k2_lapMatrix_reconstruction_from_single_vertex`, `k3UnitaryBasis`,
  `k3UnitaryBasis_mem_unitaryGroup`, `k3_lowPass_reconstruction_from_single_vertex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_12670

open Finset Matrix Polynomial SimpleGraph
open scoped ComplexOrder InnerProductSpace

private lemma ofReal_eig_injective {n : ℕ} {eig : Fin n → ℝ} (heig : Function.Injective eig) :
    Function.Injective (fun j : Fin n ↦ (eig j : ℂ)) :=
  fun _ _ h ↦ heig (Complex.ofReal_injective h)

section Reconstruction

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

/-! ## Paley-Wiener Columns $b_{1i}$, Annihilator Degrees $r_{1i}$, and Sampling Horizon -/

/-- The $i$-th Paley-Wiener spectral column $b_{1i} = (\sum_{j < k} P_j) B e_i \in \ell^2(V)$. -/
noncomputable def pwCol (B : Matrix V V ℂ) (block : V → Fin n) (k : ℕ) (i : V) :
    EuclideanSpace ℂ V :=
  (coordPWProj block k * B).toEuclideanLin (EuclideanSpace.single i 1)

theorem pwCol_def (B : Matrix V V ℂ) (block : V → Fin n) (k : ℕ) (i : V) :
    pwCol B block k i = (coordPWProj block k * B).toEuclideanLin (EuclideanSpace.single i 1) := by
  rfl

/-- `pwCol B block k i` equals the coordinate Paley-Wiener projection applied to $B e_i$. -/
theorem pwCol_eq_coordPWProj_col (B : Matrix V V ℂ) (block : V → Fin n) (k : ℕ) (i : V) :
    pwCol B block k i =
      (coordPWProj block k).toEuclideanLin (B.toEuclideanLin (EuclideanSpace.single i 1)) := by
  rw [pwCol_def, Matrix.toLpLin_mul_same 2, LinearMap.comp_apply]

/-- Every `pwCol B block k i` belongs to `LinearMap.range (coordPWProj block k).toEuclideanLin`. -/
theorem pwCol_mem_range_coordPWProj (B : Matrix V V ℂ) (block : V → Fin n) (k : ℕ) (i : V) :
    pwCol B block k i ∈ LinearMap.range (coordPWProj block k).toEuclideanLin :=
  ⟨B.toEuclideanLin (EuclideanSpace.single i 1), (pwCol_eq_coordPWProj_col B block k i).symm⟩

/-- On any spectral block $j < k$, $P_j b_{1i} = P_j B e_i$. -/
theorem coordBlockProj_pwCol_of_lt (B : Matrix V V ℂ) (block : V → Fin n)
    {j : Fin n} {k : ℕ} (hjk : j.val < k) (i : V) :
    (coordBlockProj block j).toEuclideanLin (pwCol B block k i) =
      (coordBlockProj block j).toEuclideanLin (B.toEuclideanLin (EuclideanSpace.single i 1)) := by
  rw [pwCol_eq_coordPWProj_col]
  change ((coordBlockProj block j).toEuclideanLin ∘ₗ (coordPWProj block k).toEuclideanLin) _ = _
  rw [← Matrix.toLpLin_mul_same 2, coordBlockProj_mul_coordPWProj block hjk]

/-- On any spectral block $j \ge k$, $P_j b_{1i} = 0$. -/
theorem coordBlockProj_pwCol_of_ge (B : Matrix V V ℂ) (block : V → Fin n)
    {j : Fin n} {k : ℕ} (hjk : k ≤ j.val) (i : V) :
    (coordBlockProj block j).toEuclideanLin (pwCol B block k i) = 0 := by
  rw [pwCol_eq_coordPWProj_col]
  change ((coordBlockProj block j).toEuclideanLin ∘ₗ (coordPWProj block k).toEuclideanLin) _ = 0
  have hmul : coordBlockProj block j * coordPWProj block k = 0 := by
    rw [coordBlockProj_def, coordPWProj_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1; ext v; by_cases hv : block v = j
    · subst hv; simp [Nat.not_lt.mpr hjk]
    · simp [hv]
  rw [← Matrix.toLpLin_mul_same 2, hmul, map_zero, LinearMap.zero_apply]

/-- Equality between `annihilatorDeg` of `pwCol B block k i` under $D$ and the $D_k$-annihilator
degree of the restricted $B_1$-column on $\{v : V \mid (\mathrm{block}\,v).\mathrm{val} < k\}$. -/
theorem annihilatorDeg_pwCol_eq_submatrix {eig : Fin n → ℝ} (heig : Function.Injective eig)
    (B : Matrix V V ℂ) (block : V → Fin n) (k : ℕ) (i : V) :
    annihilatorDeg (Matrix.diagonal (fun v ↦ (eig (block v) : ℂ))) (pwCol B block k i) =
      annihilatorDeg
        (Matrix.diagonal (fun v : {v : V // (block v).val < k} ↦ (eig (block v.1) : ℂ)))
        (WithLp.toLp 2 fun v : {v : V // (block v).val < k} ↦ B v.1 i) := by
  have hBe : ∀ v, (B.toEuclideanLin (EuclideanSpace.single i 1)).ofLp v = B v i := fun v ↦ by
    change (B *ᵥ Pi.single i 1) v = B v i; rw [mulVec_single_one, Matrix.col_apply]
  rw [annihilatorDeg_diagonal_block (ofReal_eig_injective heig) block,
    annihilatorDeg_diagonal_block (ofReal_eig_injective heig)
      (fun v : {v : V // (block v).val < k} ↦ block v.1)]
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hjk : j.val < k
  · rw [coordBlockProj_pwCol_of_lt B block hjk i]
    refine ⟨fun hjne h0 ↦ hjne ?_, fun hjne h0 ↦ hjne ?_⟩
    · ext v; by_cases hv : block v = j
      · simpa [Matrix.toLpLin_apply, coordBlockProj_mulVec, hBe, hv] using
          congr_fun (congr_arg WithLp.ofLp h0) ⟨v, hv ▸ hjk⟩
      · simp [Matrix.toLpLin_apply, coordBlockProj_mulVec, hv]
    · ext ⟨v, hvk⟩
      simpa [Matrix.toLpLin_apply, coordBlockProj_mulVec, hBe] using
        congr_fun (congr_arg WithLp.ofLp h0) v
  · have hrhs : (coordBlockProj (fun v : {v : V // (block v).val < k} ↦ block v.1) j).toEuclideanLin
        (WithLp.toLp 2 fun v : {v : V // (block v).val < k} ↦ B v.1 i) = 0 := by
      ext ⟨v, hvk⟩
      have hne : block v ≠ j := fun h ↦ hjk (h ▸ hvk)
      simp [Matrix.toLpLin_apply, coordBlockProj_mulVec, hne]
    simp [coordBlockProj_pwCol_of_ge B block (Nat.le_of_not_lt hjk) i, hrhs]

/-- For $A = B^* D B$ with $B \in \mathrm{U}(V, \mathbb{C})$ and distinct block eigenvalues, the
$D$-annihilator degree $r_{1i}$ of $b_{1i}$ is at most the $A$-annihilator degree $r_i$ of $e_i$. -/
theorem annihilatorDeg_pwCol_le_annihilatorDeg_single {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) {eig : Fin n → ℝ} (heig : Function.Injective eig)
    (block : V → Fin n) (k : ℕ) (i : V) :
    annihilatorDeg (Matrix.diagonal (fun v ↦ (eig (block v) : ℂ))) (pwCol B block k i) ≤
      annihilatorDeg (spectralMatrix B (fun v ↦ eig (block v))) (EuclideanSpace.single i 1) := by
  rw [annihilatorDeg_spectralMatrix hB,
    annihilatorDeg_diagonal_block (ofReal_eig_injective heig),
    annihilatorDeg_diagonal_block (ofReal_eig_injective heig)]
  refine Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
  have hjne := (Finset.mem_filter.mp hj).2
  by_cases hjk : j.val < k
  · rwa [coordBlockProj_pwCol_of_lt B block hjk i] at hjne
  · exact absurd (coordBlockProj_pwCol_of_ge B block (Nat.le_of_not_lt hjk) i) hjne

/-- Canonical time-sampling horizon $L = \max_{i \in \Omega} r_{1i}$ for $PW_k$ on $\Omega$. -/
noncomputable def pwKrylovHorizon (D B : Matrix V V ℂ) (block : V → Fin n) (k : ℕ)
    (Ω : Finset V) : ℕ :=
  Ω.sup (fun i ↦ annihilatorDeg D (pwCol B block k i))

theorem pwKrylovHorizon_def (D B : Matrix V V ℂ) (block : V → Fin n) (k : ℕ) (Ω : Finset V) :
    pwKrylovHorizon D B block k Ω = Ω.sup (fun i ↦ annihilatorDeg D (pwCol B block k i)) := by rfl

/-- Every sampled vertex $i \in \Omega$ has $r_{1i} \le \mathrm{pwKrylovHorizon}$. -/
theorem annihilatorDeg_pwCol_le_pwKrylovHorizon (D B : Matrix V V ℂ) (block : V → Fin n)
    (k : ℕ) {Ω : Finset V} {i : V} (hi : i ∈ Ω) :
    annihilatorDeg D (pwCol B block k i) ≤ pwKrylovHorizon D B block k Ω :=
  Finset.le_sup (f := fun v ↦ annihilatorDeg D (pwCol B block k v)) hi

/-- Unique signal recovery in $W \le \ell^2(V)$ from Krylov samples $\{(A^l f)(i)\}_{l < r(i)}$. -/
def RecoverableFromKrylovSamples (A : Matrix V V ℂ) (W : Submodule ℂ (EuclideanSpace ℂ V))
    (Ω : Finset V) (r : V → ℕ) : Prop :=
  ∀ f g : EuclideanSpace ℂ V, f ∈ W → g ∈ W →
    (∀ i ∈ Ω, ∀ l : ℕ, l < r i →
      ((A ^ l).toEuclideanLin f).ofLp i = ((A ^ l).toEuclideanLin g).ofLp i) → f = g

theorem recoverableFromKrylovSamples_def (A : Matrix V V ℂ)
    (W : Submodule ℂ (EuclideanSpace ℂ V)) (Ω : Finset V) (r : V → ℕ) :
    RecoverableFromKrylovSamples A W Ω r = (∀ f g : EuclideanSpace ℂ V, f ∈ W → g ∈ W →
      (∀ i ∈ Ω, ∀ l : ℕ, l < r i →
        ((A ^ l).toEuclideanLin f).ofLp i = ((A ^ l).toEuclideanLin g).ofLp i) → f = g) := by rfl

/-- Unique Krylov sample recovery on $W$ is equivalent to triviality of the sample kernel on $W$. -/
theorem recoverableFromKrylovSamples_iff_eq_zero (A : Matrix V V ℂ)
    (W : Submodule ℂ (EuclideanSpace ℂ V)) (Ω : Finset V) (r : V → ℕ) :
    RecoverableFromKrylovSamples A W Ω r ↔
      ∀ f ∈ W, (∀ i ∈ Ω, ∀ l : ℕ, l < r i → ((A ^ l).toEuclideanLin f).ofLp i = 0) → f = 0 := by
  refine ⟨fun hrec f hf hz ↦ hrec f 0 hf (zero_mem W) fun i hi l hl ↦ ?_,
    fun hker f g hf hg heq ↦ sub_eq_zero.mp (hker (f - g) (W.sub_mem hf hg) fun i hi l hl ↦ ?_)⟩
  · rw [map_zero, WithLp.ofLp_zero, Pi.zero_apply]; exact hz i hi l hl
  · rw [map_sub, WithLp.ofLp_sub, Pi.sub_apply, sub_eq_zero]; exact heq i hi l hl

/-! ## Spectral Intertwining and Five-Way Reconstruction Equivalence -/

private lemma inner_toEuclideanLin_hermitian {M : Matrix V V ℂ} (hM : M.IsHermitian)
    (x y : EuclideanSpace ℂ V) : ⟪M.toEuclideanLin x, y⟫_ℂ = ⟪x, M.toEuclideanLin y⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]

/-- When $B$ is unitary, `starProjection` onto `paleyWienerSpace B block k` equals `pwProj`. -/
theorem starProjection_paleyWienerSpace {B : Matrix V V ℂ} (hB : B ∈ Matrix.unitaryGroup V ℂ)
    (block : V → Fin n) (k : ℕ) (u : EuclideanSpace ℂ V) :
    (paleyWienerSpace B block k).starProjection u = (pwProj B block k).toEuclideanLin u := by
  have hmem : (pwProj B block k).toEuclideanLin u ∈ paleyWienerSpace B block k := by
    rw [paleyWienerSpace_def]; exact ⟨u, rfl⟩
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
  rw [inner_sub_left, inner_toEuclideanLin_hermitian (isHermitian_pwProj B block k),
    (mem_paleyWienerSpace_iff_pwProj hB block k w).mp hw, sub_self]

private lemma pwProj_mul_spectralMatrix_pow_single {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) (d : V → ℝ) (block : V → Fin n) (k m : ℕ) (i : V) :
    (pwProj B block k * (spectralMatrix B d) ^ m).toEuclideanLin (EuclideanSpace.single i 1) =
      Bᴴ.toEuclideanLin
        (((Matrix.diagonal (fun v ↦ (d v : ℂ))) ^ m).toEuclideanLin (pwCol B block k i)) := by
  have hBB : B * Bᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hB
  set D : Matrix V V ℂ := Matrix.diagonal (fun v ↦ (d v : ℂ))
  have hcomm : coordPWProj block k * D ^ m = D ^ m * coordPWProj block k := by
    rw [coordPWProj_def, Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]; congr 1; ext v; exact mul_comm _ _
  have hdm : Matrix.diagonal (fun v ↦ ((d ^ m) v : ℂ)) = D ^ m := by
    rw [Matrix.diagonal_pow]; congr 1; ext v; simp
  have hmat : pwProj B block k * (spectralMatrix B d) ^ m =
      Bᴴ * D ^ m * (coordPWProj block k * B) := by
    rw [pwProj_def, spectralMatrix_pow hB, spectralMatrix_def, hdm]
    calc (Bᴴ * coordPWProj block k * B) * (Bᴴ * D ^ m * B)
        = Bᴴ * (coordPWProj block k * ((B * Bᴴ) * D ^ m)) * B := by simp only [Matrix.mul_assoc]
      _ = Bᴴ * D ^ m * (coordPWProj block k * B) := by
          rw [hBB, Matrix.one_mul, hcomm]; simp only [Matrix.mul_assoc]
  rw [hmat, pwCol_def]; simp only [Matrix.toLpLin_mul_same 2, LinearMap.comp_apply]

private lemma paleyWienerSpace_eq_map_coordPWProj {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) (block : V → Fin n) (k : ℕ) :
    paleyWienerSpace B block k =
      (LinearMap.range (coordPWProj block k).toEuclideanLin).map Bᴴ.toEuclideanLin := by
  ext f; rw [mem_paleyWienerSpace_iff_exists_coordPWProj hB, Submodule.mem_map]
  refine ⟨fun ⟨x, hx, hf⟩ ↦ ⟨x, ⟨x, hx⟩, hf.symm⟩, fun ⟨_, ⟨u, hu⟩, hf⟩ ↦ ?_⟩
  subst hu hf; refine ⟨(coordPWProj block k).toEuclideanLin u, ?_, rfl⟩
  change ((coordPWProj block k).toEuclideanLin ∘ₗ (coordPWProj block k).toEuclideanLin) u = _
  rw [← Matrix.toLpLin_mul_same 2, coordPWProj_mul_self]

private lemma range_eigenspaceProj_eq_map_coordBlockProj {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) (block : V → Fin n) (j : Fin n) :
    LinearMap.range (eigenspaceProj B block j).toEuclideanLin =
      (LinearMap.range (coordBlockProj block j).toEuclideanLin).map Bᴴ.toEuclideanLin := by
  have hBB : B * Bᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hB
  ext f; rw [LinearMap.mem_range, Submodule.mem_map]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨(coordBlockProj block j).toEuclideanLin (B.toEuclideanLin u), ⟨_, rfl⟩, ?_⟩
    rw [eigenspaceProj_def]; simp only [Matrix.toLpLin_mul_same 2, LinearMap.comp_apply]
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨Bᴴ.toEuclideanLin u, ?_⟩
    calc (eigenspaceProj B block j).toEuclideanLin (Bᴴ.toEuclideanLin u)
        = (Bᴴ * coordBlockProj block j * (B * Bᴴ)).toEuclideanLin u := by
          rw [eigenspaceProj_def, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2]
          simp only [Matrix.mul_assoc]
      _ = Bᴴ.toEuclideanLin ((coordBlockProj block j).toEuclideanLin u) := by
          rw [hBB, Matrix.mul_one, Matrix.toLpLin_mul_same 2, LinearMap.comp_apply]

private lemma eigenspaceProj_single_eq_of_lt (B : Matrix V V ℂ) (block : V → Fin n)
    {j : Fin n} {k : ℕ} (hjk : j.val < k) (i : V) :
    (eigenspaceProj B block j).toEuclideanLin (EuclideanSpace.single i 1) =
      Bᴴ.toEuclideanLin ((coordBlockProj block j).toEuclideanLin (pwCol B block k i)) := by
  rw [coordBlockProj_pwCol_of_lt B block hjk i, eigenspaceProj_def]
  simp only [Matrix.toLpLin_mul_same 2, LinearMap.comp_apply]

private lemma inner_pow_single_eq_apply {M : Matrix V V ℂ} (hM : M.IsHermitian)
    (l : ℕ) (i : V) (f : EuclideanSpace ℂ V) :
    ⟪(M ^ l).toEuclideanLin (EuclideanSpace.single i 1), f⟫_ℂ =
      ((M ^ l).toEuclideanLin f).ofLp i := by
  rw [inner_toEuclideanLin_hermitian (hM.pow l), EuclideanSpace.inner_single_left, map_one, one_mul]

private lemma pow_spectralMatrix_apply_eq_inner_pwProj {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) (d : V → ℝ) (block : V → Fin n) (k m : ℕ)
    {f : EuclideanSpace ℂ V} (hf : f ∈ paleyWienerSpace B block k) (i : V) :
    (((spectralMatrix B d) ^ m).toEuclideanLin f).ofLp i =
      ⟪(pwProj B block k * (spectralMatrix B d) ^ m).toEuclideanLin
          (EuclideanSpace.single i 1), f⟫_ℂ := by
  rw [← inner_pow_single_eq_apply (isHermitian_spectralMatrix B d) m i f]
  conv_lhs => rw [← (mem_paleyWienerSpace_iff_pwProj hB block k f).mp hf]
  rw [← inner_toEuclideanLin_hermitian (isHermitian_pwProj B block k), ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same 2]

private lemma vanish_all_powers_iff_lt_annihilatorDeg_pwCol {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) (d : V → ℝ) (block : V → Fin n) (k : ℕ)
    {f : EuclideanSpace ℂ V} (hf : f ∈ paleyWienerSpace B block k) (i : V) :
    (∀ m : ℕ, (((spectralMatrix B d) ^ m).toEuclideanLin f).ofLp i = 0) ↔
      (∀ l : ℕ, l < annihilatorDeg (Matrix.diagonal (fun v ↦ (d v : ℂ))) (pwCol B block k i) →
        (((spectralMatrix B d) ^ l).toEuclideanLin f).ofLp i = 0) := by
  set D : Matrix V V ℂ := Matrix.diagonal (fun v ↦ (d v : ℂ))
  refine ⟨fun hall l _ ↦ hall l, fun hlt m ↦ ?_⟩
  rw [pow_spectralMatrix_apply_eq_inner_pwProj hB d block k m hf i,
    pwProj_mul_spectralMatrix_pow_single hB d block k m i]
  refine Submodule.span_induction (p := fun z _ ↦ ⟪Bᴴ.toEuclideanLin z, f⟫_ℂ = 0) ?_ (by simp)
    (fun _ _ _ _ hx₁ hx₂ ↦ by rw [map_add, inner_add_left, hx₁, hx₂, add_zero])
    (fun c _ _ hx₁ ↦ by rw [map_smul, inner_smul_left, hx₁, mul_zero])
    (pow_toEuclideanLin_mem_span_fin_annihilatorDeg D (pwCol B block k i) m)
  rintro z ⟨l, rfl⟩; dsimp only
  rw [← pwProj_mul_spectralMatrix_pow_single hB d block k (l : ℕ) i,
    ← pow_spectralMatrix_apply_eq_inner_pwProj hB d block k (l : ℕ) hf i]
  exact hlt l l.isLt

/-- Equivalence between `RecoverableFromKrylovSamples` on $PW_k$ up to $r_i$ and up to $r_{1i}$. -/
theorem recoverableFromKrylovSamples_single_iff_pwCol {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) {eig : Fin n → ℝ} (heig : Function.Injective eig)
    (block : V → Fin n) (k : ℕ) (Ω : Finset V) :
    RecoverableFromKrylovSamples (spectralMatrix B (fun v ↦ eig (block v)))
        (paleyWienerSpace B block k) Ω
        (fun i ↦ annihilatorDeg (spectralMatrix B (fun v ↦ eig (block v)))
          (EuclideanSpace.single i 1)) ↔
      RecoverableFromKrylovSamples (spectralMatrix B (fun v ↦ eig (block v)))
        (paleyWienerSpace B block k) Ω
        (fun i ↦ annihilatorDeg (Matrix.diagonal (fun v ↦ (eig (block v) : ℂ)))
          (pwCol B block k i)) := by
  rw [recoverableFromKrylovSamples_iff_eq_zero, recoverableFromKrylovSamples_iff_eq_zero]
  refine forall₂_congr fun f hf ↦ imp_congr_left (forall₂_congr fun i _ ↦ ?_)
  exact ⟨fun h l hl ↦
      h l (hl.trans_le (annihilatorDeg_pwCol_le_annihilatorDeg_single hB heig block k i)),
    fun h l _ ↦ (vanish_all_powers_iff_lt_annihilatorDeg_pwCol hB _ block k hf i).mpr h l⟩

/-- Projected Krylov subspace frame condition on $PW_k$ at degrees $r_{1i}$ is equivalent to
$\{A^l e_i \mid i \in \Omega,\, 0 \le l < r_{1i}\}$ forming an outer frame for $PW_k$. -/
theorem isSubspaceFrame_pwProj_krylov_iff_isOuterFrame_pwCol {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) (d : V → ℝ) (block : V → Fin n) (k : ℕ) (Ω : Finset V) :
    IsSubspaceFrame (paleyWienerSpace B block k)
        (fun p : (Σ i : Ω, Fin (annihilatorDeg
            (Matrix.diagonal (fun v ↦ (d v : ℂ))) (pwCol B block k i.1))) ↦
          (pwProj B block k * (spectralMatrix B d) ^ (p.2 : ℕ)).toEuclideanLin
            (EuclideanSpace.single p.1.1 1)) ↔
      IsOuterFrame (paleyWienerSpace B block k)
        (fun p : (Σ i : Ω, Fin (annihilatorDeg
            (Matrix.diagonal (fun v ↦ (d v : ℂ))) (pwCol B block k i.1))) ↦
          ((spectralMatrix B d) ^ (p.2 : ℕ)).toEuclideanLin (EuclideanSpace.single p.1.1 1)) := by
  rw [isSubspaceFrame_iff_span_eq, isOuterFrame_iff_span_starProjection]
  have hfun : (fun p : (Σ i : Ω, Fin (annihilatorDeg
      (Matrix.diagonal (fun v ↦ (d v : ℂ))) (pwCol B block k i.1))) ↦
        (paleyWienerSpace B block k).starProjection
          (((spectralMatrix B d) ^ (p.2 : ℕ)).toEuclideanLin (EuclideanSpace.single p.1.1 1))) =
      (fun p ↦ (pwProj B block k * (spectralMatrix B d) ^ (p.2 : ℕ)).toEuclideanLin
        (EuclideanSpace.single p.1.1 1)) := funext fun p ↦ by
    rw [starProjection_paleyWienerSpace hB, Matrix.toLpLin_mul_same 2, LinearMap.comp_apply]
  rw [hfun]

/-- Projected Krylov subspace frame condition on $PW_k$ at degrees $r_{1i}$ is equivalent to the
full-degree family $\{A^l e_i \mid i \in \Omega,\, 0 \le l < r_i\}$ being an outer frame. -/
theorem isSubspaceFrame_pwProj_krylov_iff_isOuterFrame_single {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) {eig : Fin n → ℝ} (heig : Function.Injective eig)
    (block : V → Fin n) (k : ℕ) (Ω : Finset V) :
    IsSubspaceFrame (paleyWienerSpace B block k)
        (fun p : (Σ i : Ω, Fin (annihilatorDeg
            (Matrix.diagonal (fun v ↦ (eig (block v) : ℂ))) (pwCol B block k i.1))) ↦
          (pwProj B block k *
              (spectralMatrix B (fun v ↦ eig (block v))) ^ (p.2 : ℕ)).toEuclideanLin
            (EuclideanSpace.single p.1.1 1)) ↔
      IsOuterFrame (paleyWienerSpace B block k)
        (fun p : (Σ i : Ω, Fin (annihilatorDeg
            (spectralMatrix B (fun v ↦ eig (block v))) (EuclideanSpace.single i.1 1))) ↦
          ((spectralMatrix B (fun v ↦ eig (block v))) ^ (p.2 : ℕ)).toEuclideanLin
            (EuclideanSpace.single p.1.1 1)) := by
  rw [isSubspaceFrame_pwProj_krylov_iff_isOuterFrame_pwCol hB,
    isOuterFrame_iff_forall_orth_eq_zero, isOuterFrame_iff_forall_orth_eq_zero]
  refine forall₂_congr fun f hf ↦ imp_congr_left ?_
  simp only [Sigma.forall, Subtype.forall,
    inner_pow_single_eq_apply (isHermitian_spectralMatrix B (fun v ↦ eig (block v)))]
  exact forall₂_congr fun i _ ↦
    ⟨fun h l ↦ (vanish_all_powers_iff_lt_annihilatorDeg_pwCol hB _ block k hf i).mpr
      (fun m hm ↦ h ⟨m, hm⟩) l.1,
     fun h l ↦
      h ⟨l.1, l.2.trans_le (annihilatorDeg_pwCol_le_annihilatorDeg_single hB heig block k i)⟩⟩

/-- Matrix left-inverse bridge: for injective $\iota_W \in \mathbb{C}^{V \times m}$ with Euclidean
range $W$, `submoduleDynamicalSamplingMap A W Ω L` admits a linear left inverse iff
`subspaceDynamicalSamplingMatrix A ιW Ω L` admits a matrix left inverse. -/
theorem exists_leftInverse_submoduleDynamicalSamplingMap_iff_matrix {m : Type*}
    [Fintype m] [DecidableEq m] (A : Matrix V V ℂ) {W : Submodule ℂ (EuclideanSpace ℂ V)}
    {ιW : Matrix V m ℂ} (hι_inj : Function.Injective ιW.toEuclideanLin)
    (hι_range : LinearMap.range ιW.toEuclideanLin = W) (Ω : Finset V) (L : ℕ) :
    (∃ L_inv : EuclideanSpace ℂ (Fin L × V) →ₗ[ℂ] W,
        L_inv.comp (submoduleDynamicalSamplingMap A W Ω L) = LinearMap.id) ↔
      ∃ M : Matrix m (Fin L × V) ℂ, M * subspaceDynamicalSamplingMatrix A ιW Ω L = 1 := by
  let e : EuclideanSpace ℂ m ≃ₗ[ℂ] W :=
    (LinearEquiv.ofInjective ιW.toEuclideanLin hι_inj).trans (LinearEquiv.ofEq _ W hι_range)
  have he_coe : ∀ x : EuclideanSpace ℂ m, (e x : EuclideanSpace ℂ V) = ιW.toEuclideanLin x :=
    fun _ ↦ rfl
  have hcomp : (subspaceDynamicalSamplingMatrix A ιW Ω L).toEuclideanLin =
      (submoduleDynamicalSamplingMap A W Ω L).comp e.toLinearMap := by
    ext x p; rw [subspaceDynamicalSamplingMatrix_def, Matrix.toLpLin_mul_same 2,
      LinearMap.comp_apply, LinearMap.comp_apply, submoduleDynamicalSamplingMap_apply,
      LinearEquiv.coe_coe, he_coe]
  constructor
  · rintro ⟨L_inv, hL_inv⟩
    let φ : EuclideanSpace ℂ (Fin L × V) →ₗ[ℂ] EuclideanSpace ℂ m := e.symm.toLinearMap.comp L_inv
    let M : Matrix m (Fin L × V) ℂ := Matrix.of fun r p ↦ (φ (EuclideanSpace.single p 1)).ofLp r
    have hM_lin : M.toEuclideanLin = φ := by
      ext y r
      have hy : y = ∑ p : Fin L × V, y.ofLp p • EuclideanSpace.single p (1 : ℂ) := by
        ext q; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, EuclideanSpace.single, Pi.single_apply]
      conv_rhs => rw [hy, map_sum]
      simp only [Matrix.toLpLin_apply, mulVec, dotProduct, M, Matrix.of_apply, WithLp.ofLp_sum,
        Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
    refine ⟨M, Matrix.ext fun r c ↦ ?_⟩
    have hL := LinearMap.congr_fun hL_inv (e (EuclideanSpace.single c 1))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hL
    have hrc : ((M * subspaceDynamicalSamplingMatrix A ιW Ω L).toEuclideanLin
        (EuclideanSpace.single c 1)).ofLp r =
          ((1 : Matrix m m ℂ).toEuclideanLin (EuclideanSpace.single c 1)).ofLp r := by
      rw [Matrix.toLpLin_mul_same 2, LinearMap.comp_apply, hM_lin, hcomp, LinearMap.comp_apply,
        LinearEquiv.coe_coe]
      change (e.symm (L_inv (submoduleDynamicalSamplingMap A W Ω L
        (e (EuclideanSpace.single c 1))))).ofLp r = _
      rw [hL, LinearEquiv.symm_apply_apply]; simp
    simpa only [Matrix.toLpLin_apply, show (EuclideanSpace.single c (1 : ℂ)).ofLp = Pi.single c 1
      from rfl, mulVec_single_one, Matrix.col_apply] using hrc
  · rintro ⟨M, hM⟩
    refine ⟨e.toLinearMap.comp M.toEuclideanLin, LinearMap.ext fun w ↦ ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective w
    have h1 : (M.toEuclideanLin.comp (subspaceDynamicalSamplingMatrix A ιW Ω L).toEuclideanLin) x =
        x := by rw [← Matrix.toLpLin_mul_same 2, hM]; simp
    rw [hcomp] at h1
    exact congr_arg e (by simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe] using h1)

/-- The five equivalent reconstruction conditions of Theorem 2 for an operator
$A$, unitary basis $B$, diagonal eigenvalue matrix $D$, block assignment `block`, cutoff $k$,
sampling set $\Omega$, and horizon $L$. -/
abbrev paleyWienerReconstructionConditions (A D B : Matrix V V ℂ) (block : V → Fin n)
    (k : ℕ) (Ω : Finset V) (L : ℕ) : List Prop :=
  [ RecoverableFromKrylovSamples A (paleyWienerSpace B block k) Ω
      (fun i ↦ annihilatorDeg D (pwCol B block k i)),
    ∀ j : Fin n, j.val < k →
      IsSubspaceFrame (LinearMap.range (coordBlockProj block j).toEuclideanLin)
        (fun i : Ω ↦ (coordBlockProj block j).toEuclideanLin (pwCol B block k i.1)),
    IsSubspaceFrame (paleyWienerSpace B block k)
      (fun p : (Σ i : Ω, Fin (annihilatorDeg D (pwCol B block k i.1))) ↦
        (pwProj B block k * (A ^ (p.2 : ℕ))).toEuclideanLin (EuclideanSpace.single p.1.1 1)),
    ∀ j : Fin n, j.val < k →
      IsSubspaceFrame (LinearMap.range (eigenspaceProj B block j).toEuclideanLin)
        (fun i : Ω ↦ (eigenspaceProj B block j).toEuclideanLin (EuclideanSpace.single i.1 1)),
    ∃ L_inv : EuclideanSpace ℂ (Fin L × V) →ₗ[ℂ] paleyWienerSpace B block k,
      L_inv.comp (submoduleDynamicalSamplingMap A (paleyWienerSpace B block k) Ω L) =
        LinearMap.id ]

/-- Five-way equivalence for reconstructing Paley-Wiener signals in $PW_k$ from dynamical samples
at any time horizon $L \ge \max_{i \in \Omega} r_{1i}$. -/
theorem paleyWiener_reconstruction_tfae_of_le {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) {eig : Fin n → ℝ} (heig : Function.Injective eig)
    (block : V → Fin n) (k : ℕ) (Ω : Finset V) {L : ℕ}
    (hL : pwKrylovHorizon (Matrix.diagonal (fun v ↦ (eig (block v) : ℂ))) B block k Ω ≤ L) :
    (paleyWienerReconstructionConditions (spectralMatrix B (fun v ↦ eig (block v)))
      (Matrix.diagonal (fun v ↦ (eig (block v) : ℂ))) B block k Ω L).TFAE := by
  set A := spectralMatrix B (fun v ↦ eig (block v))
  set D := Matrix.diagonal (fun v ↦ (eig (block v) : ℂ))
  have hB' : Bᴴ ∈ Matrix.unitaryGroup V ℂ := conjTranspose_mem_unitaryGroup hB
  tfae_have 2 ↔ 3 := by
    refine (krylov_frame_coordPWProj_iff_block_proj_frame (ofReal_eig_injective heig)
      block k (b := pwCol B block k)
      (Ω := Ω) (fun i _ ↦ pwCol_mem_range_coordPWProj B block k i)).symm.trans ?_
    rw [← isSubspaceFrame_map_toEuclideanLin_iff hB', ← paleyWienerSpace_eq_map_coordPWProj hB]
    have hfam : (fun p : (Σ i : Ω, Fin (annihilatorDeg D (pwCol B block k i.1))) ↦
        Bᴴ.toEuclideanLin ((D ^ (p.2 : ℕ)).toEuclideanLin (pwCol B block k p.1.1))) =
      (fun p ↦
        (pwProj B block k * (A ^ (p.2 : ℕ))).toEuclideanLin (EuclideanSpace.single p.1.1 1)) :=
      funext fun p ↦ (pwProj_mul_spectralMatrix_pow_single hB _ block k (p.2 : ℕ) p.1.1).symm
    rw [hfam]
  tfae_have 1 ↔ 3 := by
    rw [isSubspaceFrame_pwProj_krylov_iff_isOuterFrame_pwCol hB,
      isOuterFrame_iff_forall_orth_eq_zero, recoverableFromKrylovSamples_iff_eq_zero]
    refine forall₂_congr fun f hf ↦ imp_congr_left ?_
    simp only [Sigma.forall, Subtype.forall,
      inner_pow_single_eq_apply (isHermitian_spectralMatrix B (fun v ↦ eig (block v)))]
    exact forall₂_congr fun i _ ↦ ⟨fun h l ↦ h l.1 l.2, fun h l hl ↦ h ⟨l, hl⟩⟩
  tfae_have 2 ↔ 4 := by
    refine forall₂_congr fun j hjk ↦ ?_
    rw [range_eigenspaceProj_eq_map_coordBlockProj hB]
    have hfam :
        (fun i : Ω ↦ (eigenspaceProj B block j).toEuclideanLin (EuclideanSpace.single i.1 1)) =
          (fun i : Ω ↦
            Bᴴ.toEuclideanLin ((coordBlockProj block j).toEuclideanLin (pwCol B block k i.1))) :=
      funext fun i ↦ eigenspaceProj_single_eq_of_lt B block hjk i.1
    rw [hfam, isSubspaceFrame_map_toEuclideanLin_iff hB']
  tfae_have 1 ↔ 5 := by
    set T := submoduleDynamicalSamplingMap A (paleyWienerSpace B block k) Ω L
    have hleft_iff : (∃ L_inv : EuclideanSpace ℂ (Fin L × V) →ₗ[ℂ] paleyWienerSpace B block k,
        L_inv.comp T = LinearMap.id) ↔ LinearMap.ker T = ⊥ := by
      refine ⟨?_, LinearMap.exists_leftInverse_of_injective T⟩
      rintro ⟨L_inv, hL_inv⟩; rw [Submodule.eq_bot_iff]; intro w hw
      simpa [LinearMap.mem_ker.mp hw] using (LinearMap.congr_fun hL_inv w).symm
    rw [hleft_iff, recoverableFromKrylovSamples_iff_eq_zero, Submodule.eq_bot_iff]
    constructor
    · intro hrec ⟨f, hf⟩ hker
      rw [LinearMap.mem_ker] at hker; ext1
      refine hrec f hf fun i hi l hl ↦ ?_
      have hlL : l < L :=
        hl.trans_le ((annihilatorDeg_pwCol_le_pwKrylovHorizon D B block k hi).trans hL)
      rw [Matrix.toLpLin_apply]
      simpa [T, submoduleDynamicalSamplingMap_apply, Matrix.toLpLin_apply,
        dynamicalSamplingMatrix_mulVec, subSamplingMatrix_mulVec, hi] using
        congr_fun (congr_arg WithLp.ofLp hker) (⟨l, hlL⟩, i)
    · intro hker f hf hsamples
      have hf_ker : (⟨f, hf⟩ : paleyWienerSpace B block k) ∈ LinearMap.ker T := by
        rw [LinearMap.mem_ker]; ext ⟨t, v⟩
        simp only [T, submoduleDynamicalSamplingMap_apply, Matrix.toLpLin_apply,
          dynamicalSamplingMatrix_mulVec, subSamplingMatrix_mulVec, WithLp.ofLp_zero, Pi.zero_apply]
        split_ifs with hv
        · exact (vanish_all_powers_iff_lt_annihilatorDeg_pwCol hB _ block k hf v).mpr
            (hsamples v hv) t.val
        · rfl
      exact congr_arg Subtype.val (hker ⟨f, hf⟩ hf_ker)
  tfae_finish

/-- Necessary and sufficient five-way characterization of signal reconstruction in the Paley-Wiener
space $PW_k$ from space-time dynamical samples on $\Omega \subseteq V$. -/
theorem paleyWiener_reconstruction_tfae {B : Matrix V V ℂ}
    (hB : B ∈ Matrix.unitaryGroup V ℂ) {eig : Fin n → ℝ} (heig : Function.Injective eig)
    (block : V → Fin n) (k : ℕ) (Ω : Finset V) :
    let D := Matrix.diagonal (fun v ↦ (eig (block v) : ℂ))
    (paleyWienerReconstructionConditions (spectralMatrix B (fun v ↦ eig (block v)))
      D B block k Ω (pwKrylovHorizon D B block k Ω)).TFAE :=
  paleyWiener_reconstruction_tfae_of_le hB heig block k Ω le_rfl

/-- Direct graph-operator specialization of Theorem 2: for a graph operator $A$
on $G$ (`IsGraphOperatorWithBasis`) with strictly increasing block eigenvalues `eig`, the five
reconstruction conditions for $PW_k$ are equivalent at any horizon
$L \ge \max_{i \in \Omega} r_{1i}$. -/
theorem IsGraphOperatorWithBasis.paleyWiener_reconstruction_tfae_of_le {G : SimpleGraph V}
    [DecidableRel G.Adj] {B : Matrix V V ℂ} {dΔ : V → ℝ} {eig : Fin n → ℝ} {block : V → Fin n}
    {A : Matrix V V ℂ} (hA : IsGraphOperatorWithBasis G B dΔ (fun v ↦ eig (block v)) A)
    (heig : StrictMono eig) (k : ℕ) (Ω : Finset V) {L : ℕ}
    (hL : pwKrylovHorizon (Matrix.diagonal (fun v ↦ (eig (block v) : ℂ))) B block k Ω ≤ L) :
    (paleyWienerReconstructionConditions A
      (Matrix.diagonal (fun v ↦ (eig (block v) : ℂ))) B block k Ω L).TFAE := by
  rw [hA.eq_spectralMatrix]
  exact Papers.arxiv_2411_12670.paleyWiener_reconstruction_tfae_of_le
    hA.mem_unitaryGroup heig.injective block k Ω hL

/-- Graph-operator specialization of Theorem 2 at the canonical horizon
$L = \max_{i \in \Omega} r_{1i}$. -/
theorem IsGraphOperatorWithBasis.paleyWiener_reconstruction_tfae {G : SimpleGraph V}
    [DecidableRel G.Adj] {B : Matrix V V ℂ} {dΔ : V → ℝ} {eig : Fin n → ℝ} {block : V → Fin n}
    {A : Matrix V V ℂ} (hA : IsGraphOperatorWithBasis G B dΔ (fun v ↦ eig (block v)) A)
    (heig : StrictMono eig) (k : ℕ) (Ω : Finset V) :
    let D := Matrix.diagonal (fun v ↦ (eig (block v) : ℂ))
    (paleyWienerReconstructionConditions A D B block k Ω (pwKrylovHorizon D B block k Ω)).TFAE :=
  hA.paleyWiener_reconstruction_tfae_of_le heig k Ω le_rfl

end Reconstruction

/-! ## Concrete Graph Verifications on $K_2$ and $K_3$ -/

section ConcreteGraphVerifications

private lemma inv_sqrt_sq_complex {r : ℝ} (hr : 0 ≤ r) :
    ((Real.sqrt r : ℂ))⁻¹ ^ 2 = (r : ℂ)⁻¹ := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hr]

private lemma inv_sqrt_two_sq : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = (2 : ℂ)⁻¹ :=
  inv_sqrt_sq_complex (r := 2) (by norm_num)
private lemma inv_sqrt_three_sq : ((Real.sqrt 3 : ℂ))⁻¹ ^ 2 = (3 : ℂ)⁻¹ :=
  inv_sqrt_sq_complex (r := 3) (by norm_num)
private lemma inv_sqrt_six_sq : ((Real.sqrt 6 : ℂ))⁻¹ ^ 2 = (6 : ℂ)⁻¹ :=
  inv_sqrt_sq_complex (r := 6) (by norm_num)

private lemma isSubspaceFrame_coordBlockProj_of_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} {block : V → Fin n} {j : Fin n} {v₀ i₀ : V} {b : V → EuclideanSpace ℂ V}
    {Ω : Finset V} (hv_uniq : ∀ a : V, block a = j ↔ a = v₀) (hi₀ : i₀ ∈ Ω)
    (hne : (coordBlockProj block j).toEuclideanLin (b i₀) ≠ 0) :
    IsSubspaceFrame (LinearMap.range (coordBlockProj block j).toEuclideanLin)
      (fun i : Ω ↦ (coordBlockProj block j).toEuclideanLin (b i.1)) := by
  rw [isSubspaceFrame_iff_span_eq]
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, h⟩ ↦ h ▸ ⟨_, rfl⟩) fun y ⟨u, hy⟩ ↦ ?_
  subst hy; let w₀ := (coordBlockProj block j).toEuclideanLin (b i₀)
  have hw₀_ne : w₀.ofLp v₀ ≠ 0 := fun h0 ↦ hne (by
    ext a; by_cases ha : a = v₀
    · subst ha; exact h0
    · simp [Matrix.toLpLin_apply, coordBlockProj_mulVec, mt (hv_uniq a).mp ha])
  have hy_eq : (coordBlockProj block j).toEuclideanLin u = (u.ofLp v₀ / w₀.ofLp v₀) • w₀ := by
    ext a; by_cases ha : a = v₀
    · subst ha
      simp only [Matrix.toLpLin_apply, coordBlockProj_mulVec, (hv_uniq a).mpr rfl, ↓reduceIte,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      exact (div_mul_cancel₀ _ hw₀_ne).symm
    · simp [w₀, Matrix.toLpLin_apply, coordBlockProj_mulVec, mt (hv_uniq a).mp ha]
  exact hy_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i₀, hi₀⟩, rfl⟩)

/-- Unitary Hadamard eigenbasis of the complete graph $K_2$ on `Fin 2`. -/
noncomputable def k2UnitaryBasis : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -((Real.sqrt 2 : ℂ))⁻¹ else ((Real.sqrt 2 : ℂ))⁻¹

theorem k2UnitaryBasis_def : k2UnitaryBasis = Matrix.of fun i j : Fin 2 ↦
    if i = 1 ∧ j = 1 then -((Real.sqrt 2 : ℂ))⁻¹ else ((Real.sqrt 2 : ℂ))⁻¹ := by rfl

/-- `k2UnitaryBasis` belongs to `Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem k2UnitaryBasis_mem_unitaryGroup : k2UnitaryBasis ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [k2UnitaryBasis_def, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [inv_sqrt_two_sq] <;> norm_num

/-- The complex Laplacian of $K_2$ is diagonalized by `k2UnitaryBasis` with eigenvalues $(0, 2)$. -/
theorem isGraphOperatorWithBasis_completeGraph_fin2 :
    IsGraphOperatorWithBasis (SimpleGraph.completeGraph (Fin 2)) k2UnitaryBasis
      ![0, 2] ![0, 2] ((SimpleGraph.completeGraph (Fin 2)).lapMatrix ℂ) := by
  have hlap : (SimpleGraph.completeGraph (Fin 2)).lapMatrix ℂ =
      spectralMatrix k2UnitaryBasis ![0, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, k2UnitaryBasis_def,
        spectralMatrix_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp only [inv_sqrt_two_sq] <;> norm_num
  rw [isGraphOperatorWithBasis_def]
  exact ⟨k2UnitaryBasis_mem_unitaryGroup, hlap, hlap, fun i ↦ by fin_cases i <;> simp⟩

/-- On $K_2$, sampling at the single vertex $\Omega = \{0\}$ over horizon $L = 2$ recovers every
signal in $\ell^2(\mathrm{Fin}\,2)$ (`paleyWienerSpace k2UnitaryBasis id 2 = ⊤`). -/
theorem k2_lapMatrix_reconstruction_from_single_vertex :
    let Δ := (SimpleGraph.completeGraph (Fin 2)).lapMatrix ℂ
    let D := Matrix.diagonal (fun v : Fin 2 ↦ ((![0, 2] (id v) : ℝ) : ℂ))
    paleyWienerSpace k2UnitaryBasis id 2 = ⊤ ∧
      pwKrylovHorizon D k2UnitaryBasis id 2 ({0} : Finset (Fin 2)) = 2 ∧
      RecoverableFromKrylovSamples Δ ⊤ ({0} : Finset (Fin 2)) (fun _ ↦ 2) ∧
      ∃ L_inv : EuclideanSpace ℂ (Fin 2 × Fin 2) →ₗ[ℂ] paleyWienerSpace k2UnitaryBasis id 2,
        L_inv.comp (submoduleDynamicalSamplingMap Δ
          (paleyWienerSpace k2UnitaryBasis id 2) ({0} : Finset (Fin 2)) 2) = LinearMap.id := by
  intro Δ D
  have hlap : Δ = spectralMatrix k2UnitaryBasis (fun v ↦ (![0, 2] : Fin 2 → ℝ) (id v)) :=
    isGraphOperatorWithBasis_completeGraph_fin2.eq_spectralMatrix
  have heig : Function.Injective (![0, 2] : Fin 2 → ℝ) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hPW_top : paleyWienerSpace k2UnitaryBasis id 2 = ⊤ := by
    have hc : coordPWProj (id : Fin 2 → Fin 2) 2 = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp
    have hproj : pwProj k2UnitaryBasis id 2 = 1 := by
      rw [pwProj_def, hc, Matrix.mul_one, ← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff'.mp k2UnitaryBasis_mem_unitaryGroup]
    rw [paleyWienerSpace_def, hproj]; ext x; simp
  have hPne : ∀ j : Fin 2, (coordBlockProj (id : Fin 2 → Fin 2) j).toEuclideanLin
      (pwCol k2UnitaryBasis id 2 0) ≠ 0 := fun j hzero ↦ by
    have hj := congr_fun (congr_arg WithLp.ofLp hzero) j; rw [pwCol_def] at hj
    fin_cases j <;> simp [k2UnitaryBasis_def, Matrix.toLpLin_apply, mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_two] at hj
  have hdeg0 : annihilatorDeg D (pwCol k2UnitaryBasis id 2 0) = 2 := by
    rw [annihilatorDeg_diagonal_block (ofReal_eig_injective heig) id,
      Finset.filter_true_of_mem fun j _ ↦ hPne j, Finset.card_fin]
  have hhor : pwKrylovHorizon D k2UnitaryBasis id 2 ({0} : Finset (Fin 2)) = 2 := by
    rw [pwKrylovHorizon_def, Finset.sup_singleton, hdeg0]
  have hcond2 : ∀ j : Fin 2, j.val < 2 →
      IsSubspaceFrame (LinearMap.range (coordBlockProj id j).toEuclideanLin)
        (fun i : ({0} : Finset (Fin 2)) ↦
          (coordBlockProj id j).toEuclideanLin (pwCol k2UnitaryBasis id 2 i.1)) := fun j _ ↦
    isSubspaceFrame_coordBlockProj_of_singleton (fun _ ↦ Iff.rfl)
      (Finset.mem_singleton_self 0) (hPne j)
  have htfae := paleyWiener_reconstruction_tfae k2UnitaryBasis_mem_unitaryGroup heig id 2 {0}
  dsimp only at htfae
  have hrec := (htfae.out 2 1).mp hcond2
  have hlinv := (htfae.out 2 5).mp hcond2
  rw [← hlap] at hrec hlinv; rw [hhor] at hlinv
  refine ⟨hPW_top, hhor, ?_, hlinv⟩
  rw [← hPW_top, recoverableFromKrylovSamples_iff_eq_zero]
  rw [recoverableFromKrylovSamples_iff_eq_zero] at hrec
  refine fun f hf h0 ↦ hrec f hf fun i hi l hl ↦ ?_
  rcases Finset.mem_singleton.mp hi with rfl
  exact h0 0 (Finset.mem_singleton_self 0) l (hdeg0 ▸ hl)

/-- Orthonormal Helmert basis diagonalizing the complete graph $K_3$ on `Fin 3`. -/
noncomputable def k3UnitaryBasis : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
  if i = 0 then ((Real.sqrt 3 : ℂ))⁻¹
  else if i = 1 then
    if j = 0 then ((Real.sqrt 2 : ℂ))⁻¹ else if j = 1 then -((Real.sqrt 2 : ℂ))⁻¹ else 0
  else if j = 2 then -2 * ((Real.sqrt 6 : ℂ))⁻¹ else ((Real.sqrt 6 : ℂ))⁻¹

theorem k3UnitaryBasis_def : k3UnitaryBasis = Matrix.of fun i j : Fin 3 ↦
    if i = 0 then ((Real.sqrt 3 : ℂ))⁻¹
    else if i = 1 then
      if j = 0 then ((Real.sqrt 2 : ℂ))⁻¹ else if j = 1 then -((Real.sqrt 2 : ℂ))⁻¹ else 0
    else if j = 2 then -2 * ((Real.sqrt 6 : ℂ))⁻¹ else ((Real.sqrt 6 : ℂ))⁻¹ := by rfl

/-- `k3UnitaryBasis` belongs to `Matrix.unitaryGroup (Fin 3) ℂ`. -/
theorem k3UnitaryBasis_mem_unitaryGroup : k3UnitaryBasis ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [k3UnitaryBasis_def, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Fin.sum_univ_three, map_ofNat] <;>
    ring_nf <;> simp only [inv_sqrt_two_sq, inv_sqrt_three_sq, inv_sqrt_six_sq] <;> norm_num

/-- On $K_3$ with blocks `![0, 1, 1]` and eigenvalues `![0, 3]`, $\bot < PW_1 < \top$,
$r_{1,0} = 1 < 2 = r_0$, and $PW_1$ is recovered from a single sample at $\Omega = \{0\}$. -/
theorem k3_lowPass_reconstruction_from_single_vertex :
    let Δ := (SimpleGraph.completeGraph (Fin 3)).lapMatrix ℂ
    let block : Fin 3 → Fin 2 := ![0, 1, 1]
    let D := Matrix.diagonal (fun v : Fin 3 ↦ ((![0, 3] (block v) : ℝ) : ℂ))
    IsGraphOperatorWithBasis (SimpleGraph.completeGraph (Fin 3)) k3UnitaryBasis
        (fun v ↦ (![0, 3] : Fin 2 → ℝ) (block v)) (fun v ↦ (![0, 3] : Fin 2 → ℝ) (block v)) Δ ∧
      paleyWienerSpace k3UnitaryBasis block 1 ≠ ⊥ ∧
      paleyWienerSpace k3UnitaryBasis block 1 ≠ ⊤ ∧
      annihilatorDeg D (pwCol k3UnitaryBasis block 1 0) = 1 ∧
      annihilatorDeg Δ (EuclideanSpace.single 0 1) = 2 ∧
      RecoverableFromKrylovSamples Δ (paleyWienerSpace k3UnitaryBasis block 1)
        ({0} : Finset (Fin 3)) (fun _ ↦ 1) := by
  intro Δ block D
  have hlap : Δ = spectralMatrix k3UnitaryBasis (fun v ↦ (![0, 3] : Fin 2 → ℝ) (block v)) := by
    change (SimpleGraph.completeGraph (Fin 3)).lapMatrix ℂ = _
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [block, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, k3UnitaryBasis_def,
        spectralMatrix_apply, Fin.sum_univ_three, map_ofNat] <;>
      ring_nf <;> simp only [inv_sqrt_two_sq, inv_sqrt_six_sq] <;> norm_num
  have hgraph : IsGraphOperatorWithBasis (SimpleGraph.completeGraph (Fin 3)) k3UnitaryBasis
      (fun v ↦ (![0, 3] : Fin 2 → ℝ) (block v)) (fun v ↦ (![0, 3] : Fin 2 → ℝ) (block v)) Δ := by
    rw [isGraphOperatorWithBasis_def]
    exact ⟨k3UnitaryBasis_mem_unitaryGroup, hlap, hlap, fun v ↦ by fin_cases v <;> simp [block]⟩
  have heig : Function.Injective (![0, 3] : Fin 2 → ℝ) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hPW_ne_bot : paleyWienerSpace k3UnitaryBasis block 1 ≠ ⊥ := fun hbot ↦ by
    have hmem : (pwProj k3UnitaryBasis block 1).toEuclideanLin (EuclideanSpace.single 0 1) ∈
        (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 3))) := by
      rw [← hbot, paleyWienerSpace_def]; exact ⟨_, rfl⟩
    rw [Submodule.mem_bot] at hmem
    have h0 := congr_fun (congr_arg WithLp.ofLp hmem) 0; rw [pwProj_def] at h0
    simp [block, k3UnitaryBasis_def, Matrix.toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_three] at h0
  have hPW_ne_top : paleyWienerSpace k3UnitaryBasis block 1 ≠ ⊤ := fun htop ↦ by
    have hmem : (EuclideanSpace.single 0 (1 : ℂ) - EuclideanSpace.single 1 1) ∈
        paleyWienerSpace k3UnitaryBasis block 1 := by rw [htop]; trivial
    rw [mem_paleyWienerSpace_iff_pwProj k3UnitaryBasis_mem_unitaryGroup] at hmem
    have h0 := congr_fun (congr_arg WithLp.ofLp hmem) 0; rw [pwProj_def] at h0
    simp [block, k3UnitaryBasis_def, Matrix.toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_three] at h0
  have hP0_ne : (coordBlockProj block 0).toEuclideanLin (pwCol k3UnitaryBasis block 1 0) ≠ 0 :=
    fun h0 ↦ by
      have hc := congr_fun (congr_arg WithLp.ofLp h0) 0; rw [pwCol_def] at hc
      simp [block, k3UnitaryBasis_def, Matrix.toLpLin_apply, mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_three] at hc
  have hdeg_pw : annihilatorDeg D (pwCol k3UnitaryBasis block 1 0) = 1 := by
    have hfilt : Finset.univ.filter (fun j : Fin 2 ↦
        (coordBlockProj block j).toEuclideanLin (pwCol k3UnitaryBasis block 1 0) ≠ 0) = {0} := by
      ext j; fin_cases j
      · simp [hP0_ne]
      · simp [coordBlockProj_pwCol_of_ge k3UnitaryBasis block (j := 1) (k := 1) le_rfl 0]
    rw [annihilatorDeg_diagonal_block (ofReal_eig_injective heig) block, hfilt,
      Finset.card_singleton]
  have hdeg_full : annihilatorDeg Δ (EuclideanSpace.single 0 1) = 2 := by
    rw [hlap, annihilatorDeg_spectralMatrix k3UnitaryBasis_mem_unitaryGroup,
      annihilatorDeg_diagonal_block (ofReal_eig_injective heig) block]
    have hall : Finset.univ.filter (fun j : Fin 2 ↦ (coordBlockProj block j).toEuclideanLin
        (k3UnitaryBasis.toEuclideanLin (EuclideanSpace.single 0 1)) ≠ 0) = Finset.univ := by
      refine Finset.filter_true_of_mem fun j _ hzero ↦ ?_
      fin_cases j
      · have hc := congr_fun (congr_arg WithLp.ofLp hzero) 0
        simp [block, k3UnitaryBasis_def, Matrix.toLpLin_apply, mulVec, dotProduct,
          Fin.sum_univ_three] at hc
      · have hc := congr_fun (congr_arg WithLp.ofLp hzero) 1
        simp [block, k3UnitaryBasis_def, Matrix.toLpLin_apply, mulVec, dotProduct,
          Fin.sum_univ_three] at hc
    rw [hall, Finset.card_fin]
  have hcond2 : ∀ j : Fin 2, j.val < 1 →
      IsSubspaceFrame (LinearMap.range (coordBlockProj block j).toEuclideanLin)
        (fun i : ({0} : Finset (Fin 3)) ↦
          (coordBlockProj block j).toEuclideanLin (pwCol k3UnitaryBasis block 1 i.1)) := by
    intro j hj; obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
    exact isSubspaceFrame_coordBlockProj_of_singleton (v₀ := 0)
      (fun a ↦ by fin_cases a <;> simp [block]) (Finset.mem_singleton_self 0) hP0_ne
  have htfae := paleyWiener_reconstruction_tfae k3UnitaryBasis_mem_unitaryGroup heig block 1 {0}
  dsimp only at htfae
  have hrec := (htfae.out 2 1).mp hcond2; rw [← hlap] at hrec
  refine ⟨hgraph, hPW_ne_bot, hPW_ne_top, hdeg_pw, hdeg_full, ?_⟩
  rw [recoverableFromKrylovSamples_iff_eq_zero] at hrec ⊢
  refine fun f hf h0 ↦ hrec f hf fun i hi l hl ↦ ?_
  rcases Finset.mem_singleton.mp hi with rfl
  exact h0 0 (Finset.mem_singleton_self 0) l (hdeg_pw ▸ hl)

end ConcreteGraphVerifications

end Papers.arxiv_2411_12670
