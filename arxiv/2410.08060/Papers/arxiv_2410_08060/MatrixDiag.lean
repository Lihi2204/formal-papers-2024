module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Sadr, Peyman Mohajerin Esfahani,
   Hossein Gorji, "Optimal Transportation by Orthogonal Coupling Dynamics", arXiv:2410.08060,
   https://arxiv.org/abs/2410.08060, DOI: https://doi.org/10.1137/25m1734555. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2410_08060.Defs
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Matrix Diagonalization, Spectral Norms, and Brenier Map Identities

This module develops the real symmetric matrix spectral machinery used in the Gaussian
convergence analysis of Section 4 of Mohsen Sadr, Peyman Mohajerin Esfahani, and Hossein Gorji,
*Optimal Transportation by Orthogonal Coupling Dynamics* (`arXiv:2410.08060`), using only
standard Lean axioms:

* Simultaneous orthogonal diagonalization of commuting real symmetric matrices
  (`exists_simultaneous_orthogonal_diag`) and eigenvalue positivity for positive definite
  matrices (`pos_of_posDef_eq_conj_diagonal`).
* Closed-form inverse (`inv_conj_diagonal`), principal square root (`sqrt_conj_diagonal`),
  Gaussian optimal transport cross-correlation (`gaussianJOT_eq_conj_diagonal`), and spectral
  operator norm bound (`l2OpNorm_conj_diagonal_le`) in an orthogonal eigenbasis.
* A 1D counterexample (`gaussian_JOT_literal_formula_false`) refuting the literal misprinted
  formula for `J_OT` in Proposition 4.1 and Theorem 4.2.
* Verification of the Gaussian Brenier map (`brenierMatrix`,
  `brenierMap_posDef_pushforward_and_crossCorr`) for general positive definite covariances.
-/

public section

namespace Papers.arxiv_2410_08060

open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

private lemma orth_mul_transpose {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Q.2

private lemma orth_transpose_mul {n : ℕ} (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.2

/-! ### Simultaneous orthogonal diagonalization -/

private lemma exists_simultaneous_orthonormal_eigenvectors :
    ∀ (m : ℕ) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = m →
      ∀ {T₁ T₂ : V →ₗ[ℝ] V},
        T₁.IsSymmetric → T₂.IsSymmetric → T₁ ∘ₗ T₂ = T₂ ∘ₗ T₁ →
        ∃ (b : OrthonormalBasis (Fin m) ℝ V) (d₁ d₂ : Fin m → ℝ),
          ∀ i, T₁ (b i) = d₁ i • b i ∧ T₂ (b i) = d₂ i • b i := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ _ _ hm T₁ T₂ hT₁ hT₂ hcomm
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact ⟨hT₁.eigenvectorBasis hm, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i⟩
    · let b₁ := hT₁.eigenvectorBasis hm
      let μ : ℝ := hT₁.eigenvalues hm ⟨0, hm_pos⟩
      let W : Submodule ℝ V := Module.End.eigenspace T₁ μ
      have hW_mem : b₁ ⟨0, hm_pos⟩ ∈ W := by
        rw [Module.End.mem_eigenspace_iff]
        exact hT₁.apply_eigenvectorBasis hm ⟨0, hm_pos⟩
      have hW_nontriv : Nontrivial W := by
        refine ⟨⟨⟨b₁ ⟨0, hm_pos⟩, hW_mem⟩, 0, ?_⟩⟩
        intro h0
        exact b₁.orthonormal.ne_zero ⟨0, hm_pos⟩ (congrArg Subtype.val h0)
      have hW_pos : 0 < Module.finrank ℝ W := Module.finrank_pos
      have hT₁_W : ∀ x ∈ W, T₁ x ∈ W := by
        intro x hx
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        rw [hx, map_smul, hx]
      have hT₂_W : ∀ x ∈ W, T₂ x ∈ W := by
        intro x hx
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        have h1 : T₁ (T₂ x) = T₂ (T₁ x) := LinearMap.congr_fun hcomm x
        rw [h1, hx, map_smul]
      have hT₁_Wp : ∀ x ∈ Wᗮ, T₁ x ∈ Wᗮ := by
        intro x hx y hy
        rw [← hT₁ y x]
        exact hx (T₁ y) (hT₁_W y hy)
      have hT₂_Wp : ∀ x ∈ Wᗮ, T₂ x ∈ Wᗮ := by
        intro x hx y hy
        rw [← hT₂ y x]
        exact hx (T₂ y) (hT₂_W y hy)
      let T₂W : W →ₗ[ℝ] W := T₂.restrict hT₂_W
      have hT₂W_symm : T₂W.IsSymmetric := by
        intro x y
        exact hT₂ x.1 y.1
      let k : ℕ := Module.finrank ℝ W
      let bW : OrthonormalBasis (Fin k) ℝ W := hT₂W_symm.eigenvectorBasis rfl
      let l : ℕ := Module.finrank ℝ Wᗮ
      have hkl : k + l = m := by
        have hsum := Submodule.finrank_add_finrank_orthogonal W
        omega
      have hl_lt : l < m := by omega
      let T₁Wp : Wᗮ →ₗ[ℝ] Wᗮ := T₁.restrict hT₁_Wp
      let T₂Wp : Wᗮ →ₗ[ℝ] Wᗮ := T₂.restrict hT₂_Wp
      have hT₁Wp_symm : T₁Wp.IsSymmetric := fun x y => hT₁ x.1 y.1
      have hT₂Wp_symm : T₂Wp.IsSymmetric := fun x y => hT₂ x.1 y.1
      have hcommWp : T₁Wp ∘ₗ T₂Wp = T₂Wp ∘ₗ T₁Wp := by
        ext ⟨x, hx⟩
        exact congrArg Subtype.val (Subtype.ext (LinearMap.congr_fun hcomm x))
      obtain ⟨bP, d₁P, d₂P, hP⟩ := ih l hl_lt rfl hT₁Wp_symm hT₂Wp_symm hcommWp
      let e : Fin m ≃ Fin k ⊕ Fin l := (finCongr hkl.symm).trans finSumFinEquiv.symm
      let v : Fin m → V := fun i =>
        match e i with
        | Sum.inl j => (bW j : V)
        | Sum.inr j => (bP j : V)
      let d₁ : Fin m → ℝ := fun i =>
        match e i with
        | Sum.inl _ => μ
        | Sum.inr j => d₁P j
      let d₂ : Fin m → ℝ := fun i =>
        match e i with
        | Sum.inl j => hT₂W_symm.eigenvalues rfl j
        | Sum.inr j => d₂P j
      have hv_ortho : Orthonormal ℝ v := by
        rw [orthonormal_iff_ite]
        intro i₁ i₂
        have heq : (i₁ = i₂) ↔ (e i₁ = e i₂) := e.injective.eq_iff.symm
        simp only [v]
        rcases h₁ : e i₁ with j₁ | j₁ <;> rcases h₂ : e i₂ with j₂ | j₂
        · have hne : (i₁ = i₂) ↔ (j₁ = j₂) := by
            rw [heq, h₁, h₂, Sum.inl.injEq]
          simp only [hne]
          simpa using (orthonormal_iff_ite.mp bW.orthonormal j₁ j₂)
        · have hne : i₁ ≠ i₂ := by
            intro h
            rw [h, h₂] at h₁
            cases h₁
          simp only [hne, ↓reduceIte]
          exact Submodule.inner_right_of_mem_orthogonal (bW j₁).2 (bP j₂).2
        · have hne : i₁ ≠ i₂ := by
            intro h
            rw [h, h₂] at h₁
            cases h₁
          simp only [hne, ↓reduceIte]
          exact Submodule.inner_left_of_mem_orthogonal (bW j₂).2 (bP j₁).2
        · have hne : (i₁ = i₂) ↔ (j₁ = j₂) := by
            rw [heq, h₁, h₂, Sum.inr.injEq]
          simp only [hne]
          simpa using (orthonormal_iff_ite.mp bP.orthonormal j₁ j₂)
      have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
      let b0 : Module.Basis (Fin m) ℝ V :=
        basisOfOrthonormalOfCardEqFinrank hv_ortho (by simp [hm])
      have hb0_coe : (b0 : Fin m → V) = v := coe_basisOfOrthonormalOfCardEqFinrank hv_ortho _
      let b : OrthonormalBasis (Fin m) ℝ V :=
        b0.toOrthonormalBasis (by rw [hb0_coe]; exact hv_ortho)
      refine ⟨b, d₁, d₂, ?_⟩
      intro i
      have hbi : b i = v i := by
        have h1 := congrFun (b0.coe_toOrthonormalBasis (by rw [hb0_coe]; exact hv_ortho)) i
        have h2 := congrFun hb0_coe i
        exact h1.trans h2
      rw [hbi]
      simp only [v, d₁, d₂]
      rcases h : e i with j | j
      · constructor
        · exact (Module.End.mem_eigenspace_iff.mp (bW j).2)
        · have h2 := hT₂W_symm.apply_eigenvectorBasis rfl j
          exact congrArg Subtype.val h2
      · obtain ⟨hP1, hP2⟩ := hP j
        exact ⟨congrArg Subtype.val hP1, congrArg Subtype.val hP2⟩

/-- Simultaneous orthogonal diagonalization of commuting real symmetric matrices. -/
theorem exists_simultaneous_orthogonal_diag {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hcomm : A * B = B * A) :
    ∃ (Q : Matrix.orthogonalGroup (Fin n) ℝ) (dA dB : Fin n → ℝ),
      A = (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal dA *
          (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ ∧
      B = (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal dB *
          (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  let TA : E n →ₗ[ℝ] E n := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A).toLinearMap
  let TB : E n →ₗ[ℝ] E n := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) B).toLinearMap
  have hTA_symm : TA.IsSymmetric := by
    intro x y
    change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A x, y⟫_ℝ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A y⟫_ℝ
    rw [real_inner_comm y (Matrix.toEuclideanCLM (𝕜 := ℝ) A x)]
    rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hAT : Aᵀ = A := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
    rw [hAT, dotProduct_comm]
  have hTB_symm : TB.IsSymmetric := by
    intro x y
    change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B x, y⟫_ℝ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) B y⟫_ℝ
    rw [real_inner_comm y (Matrix.toEuclideanCLM (𝕜 := ℝ) B x)]
    rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hBT : Bᵀ = B := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB
    rw [hBT, dotProduct_comm]
  have hTcomm : TA ∘ₗ TB = TB ∘ₗ TA := by
    ext x i
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) A (Matrix.toEuclideanCLM (𝕜 := ℝ) B x)) i =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) B (Matrix.toEuclideanCLM (𝕜 := ℝ) A x)) i
    have hmul : ∀ M N : Matrix (Fin n) (Fin n) ℝ,
        Matrix.toEuclideanCLM (𝕜 := ℝ) M (Matrix.toEuclideanCLM (𝕜 := ℝ) N x) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (M * N) x := fun M N => by
      rw [map_mul]
      rfl
    rw [hmul, hmul, hcomm]
  have hdim : Module.finrank ℝ (E n) = n := by
    simp
  obtain ⟨b, dA, dB, hb⟩ :=
    exists_simultaneous_orthonormal_eigenvectors n hdim hTA_symm hTB_symm hTcomm
  let Qmat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => b j i
  have hQtQ : Qmatᵀ * Qmat = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    have hortho := orthonormal_iff_ite.mp b.orthonormal i j
    have hinner : ⟪b i, b j⟫_ℝ = ∑ k : Fin n, b i k * b j k := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner] at hortho
    simpa [Qmat, Matrix.one_apply] using hortho
  have hQmem : Qmat ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr hQtQ
  let Q : Matrix.orthogonalGroup (Fin n) ℝ := ⟨Qmat, hQmem⟩
  have hQQt : Qmat * Qmatᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQmem
  have hAQ : A * Qmat = Qmat * Matrix.diagonal dA := by
    ext i j
    have h1 := congrArg (fun v : E n => v i) (hb j).1
    have hlhs : (TA (b j)) i = (A *ᵥ (b j : Fin n → ℝ)) i := by
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) A (b j)) i = _
      have := congrArg (fun f : Fin n → ℝ => f i)
        (Matrix.ofLp_toEuclideanCLM (𝕜 := ℝ) A (b j))
      exact this
    rw [hlhs] at h1
    change ∑ k : Fin n, A i k * b j k = _
    rw [Matrix.mul_diagonal]
    have h1' : ∑ k : Fin n, A i k * b j k = dA j * b j i := by
      simpa [Matrix.mulVec, dotProduct] using h1
    rw [h1', mul_comm]
    rfl
  have hBQ : B * Qmat = Qmat * Matrix.diagonal dB := by
    ext i j
    have h1 := congrArg (fun v : E n => v i) (hb j).2
    have hlhs : (TB (b j)) i = (B *ᵥ (b j : Fin n → ℝ)) i := by
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) B (b j)) i = _
      have := congrArg (fun f : Fin n → ℝ => f i)
        (Matrix.ofLp_toEuclideanCLM (𝕜 := ℝ) B (b j))
      exact this
    rw [hlhs] at h1
    change ∑ k : Fin n, B i k * b j k = _
    rw [Matrix.mul_diagonal]
    have h1' : ∑ k : Fin n, B i k * b j k = dB j * b j i := by
      simpa [Matrix.mulVec, dotProduct] using h1
    rw [h1', mul_comm]
    rfl
  refine ⟨Q, dA, dB, ?_, ?_⟩
  · calc
      A = A * 1 := (Matrix.mul_one A).symm
      _ = A * (Qmat * Qmatᵀ) := by rw [hQQt]
      _ = (A * Qmat) * Qmatᵀ := by rw [Matrix.mul_assoc]
      _ = (Qmat * Matrix.diagonal dA) * Qmatᵀ := by rw [hAQ]
  · calc
      B = B * 1 := (Matrix.mul_one B).symm
      _ = B * (Qmat * Qmatᵀ) := by rw [hQQt]
      _ = (B * Qmat) * Qmatᵀ := by rw [Matrix.mul_assoc]
      _ = (Qmat * Matrix.diagonal dB) * Qmatᵀ := by rw [hBQ]

/-- Every diagonal entry of an orthogonally diagonalized positive definite matrix is positive. -/
theorem pos_of_posDef_eq_conj_diagonal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {Q : Matrix.orthogonalGroup (Fin n) ℝ} {d : Fin n → ℝ}
    (hEq : A = (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d *
      (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    ∀ i, 0 < d i := by
  intro i
  let e : Fin n → ℝ := Pi.single i 1
  let v : Fin n → ℝ := (Q : Matrix (Fin n) (Fin n) ℝ) *ᵥ e
  have hQtQ : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    orth_transpose_mul Q
  have hQtv : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ v = e := by
    simp [v, Matrix.mulVec_mulVec, hQtQ]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have he0 : e = 0 := by
      rw [← hQtv, hv0, Matrix.mulVec_zero]
    have h1 : (1 : ℝ) = 0 := by
      have := congrArg (fun f : Fin n → ℝ => f i) he0
      simp [e] at this
    exact one_ne_zero h1
  have hpos : 0 < star v ⬝ᵥ (A *ᵥ v) := hA.dotProduct_mulVec_pos hv_ne
  have hAv : A *ᵥ v = (Q : Matrix (Fin n) (Fin n) ℝ) *ᵥ (Matrix.diagonal d *ᵥ e) := by
    rw [hEq]
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc, hQtQ, v]
  have hval : star v ⬝ᵥ (A *ᵥ v) = d i := by
    rw [hAv]
    simp only [star_trivial, v]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hQtQ, Matrix.vecMul_one]
    simp [e, dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
  linarith

/-! ### Inverse and principal square root in an orthogonal eigenbasis -/

/-- Inverse of an orthogonally diagonalized invertible matrix. -/
theorem inv_conj_diagonal {n : ℕ}
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    ((Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)⁻¹ =
      (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i => (d i)⁻¹) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  have hQQt : (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    orth_mul_transpose Q
  have hQtQ : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    orth_transpose_mul Q
  apply Matrix.inv_eq_right_inv
  have hdiag : Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have : (fun i => d i * (d i)⁻¹) = fun _ => (1 : ℝ) := by
      ext i
      exact mul_inv_cancel₀ (hd i)
    rw [this, Matrix.diagonal_one]
  calc
    ((Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
        ((Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i => (d i)⁻¹) *
          (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)
      = (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d *
          ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ)) *
          Matrix.diagonal (fun i => (d i)⁻¹) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = (Q : Matrix (Fin n) (Fin n) ℝ) *
          (Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹)) *
          (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
          rw [hQtQ, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
          rw [hdiag, Matrix.mul_one]
    _ = 1 := hQQt

/-- Principal square root of an orthogonally diagonalized positive semidefinite matrix. -/
theorem sqrt_conj_diagonal {n : ℕ}
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt ((Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i => Real.sqrt (d i)) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  let A := (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d *
    (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ
  let B := (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i => Real.sqrt (d i)) *
    (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ
  have hQ_conjT : (Q : Matrix (Fin n) (Fin n) ℝ)ᴴ = (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ :=
    Matrix.conjTranspose_eq_transpose_of_trivial _
  have hA_nonneg : 0 ≤ A := by
    rw [Matrix.nonneg_iff_posSemidef]
    have hdiag : (Matrix.diagonal d).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hd
    simpa [A, hQ_conjT] using hdiag.mul_mul_conjTranspose_same (Q : Matrix (Fin n) (Fin n) ℝ)
  have hB_nonneg : 0 ≤ B := by
    rw [Matrix.nonneg_iff_posSemidef]
    have hdiag : (Matrix.diagonal (fun i => Real.sqrt (d i))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr (fun i => Real.sqrt_nonneg (d i))
    simpa [B, hQ_conjT] using hdiag.mul_mul_conjTranspose_same (Q : Matrix (Fin n) (Fin n) ℝ)
  have hQtQ : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    orth_transpose_mul Q
  have hsq : B * B = A := by
    have hdiag : Matrix.diagonal (fun i => Real.sqrt (d i)) *
        Matrix.diagonal (fun i => Real.sqrt (d i)) = Matrix.diagonal d := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      exact Real.mul_self_sqrt (hd i)
    calc
      B * B = (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i => Real.sqrt (d i)) *
          ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ)) *
          Matrix.diagonal (fun i => Real.sqrt (d i)) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            simp only [B, Matrix.mul_assoc]
      _ = (Q : Matrix (Fin n) (Fin n) ℝ) *
          (Matrix.diagonal (fun i => Real.sqrt (d i)) *
            Matrix.diagonal (fun i => Real.sqrt (d i))) *
          (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            rw [hQtQ, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = A := by rw [hdiag]
  exact (CFC.sqrt_eq_iff A B hA_nonneg hB_nonneg).mpr hsq

/-! ### Gaussian optimal transport cross-correlation in a common eigenbasis -/

/-- Closed-form diagonalization of `gaussianJOT` for simultaneously diagonalizable positive
definite covariances. -/
theorem gaussianJOT_eq_conj_diagonal {n : ℕ}
    {Sμ Sν : Matrix (Fin n) (Fin n) ℝ} (hμPos : Sμ.PosDef) (hνPos : Sν.PosDef)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) {σμ σν : Fin n → ℝ}
    (hμ : Sμ = (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal σμ *
      (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (hν : Sν = (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal σν *
      (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    gaussianJOT Sμ Sν =
      (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i => Real.sqrt (σμ i * σν i)) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  have hσμ_pos : ∀ i, 0 < σμ i := pos_of_posDef_eq_conj_diagonal hμPos hμ
  have hσν_pos : ∀ i, 0 < σν i := pos_of_posDef_eq_conj_diagonal hνPos hν
  have hσμ_nn : ∀ i, 0 ≤ σμ i := fun i => le_of_lt (hσμ_pos i)
  have hsqrt_ne : ∀ i, Real.sqrt (σμ i) ≠ 0 :=
    fun i => ne_of_gt (Real.sqrt_pos.mpr (hσμ_pos i))
  have hQtQ : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    orth_transpose_mul Q
  have hsqrt_μ : CFC.sqrt Sμ = (Q : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i => Real.sqrt (σμ i)) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [hμ]
    exact sqrt_conj_diagonal Q hσμ_nn
  have hinv_sqrt_μ : (CFC.sqrt Sμ)⁻¹ = (Q : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i => (Real.sqrt (σμ i))⁻¹) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [hsqrt_μ]
    exact inv_conj_diagonal Q hsqrt_ne
  have hmid : CFC.sqrt Sμ * Sν * CFC.sqrt Sμ =
      (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i => σμ i * σν i) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [hsqrt_μ, hν]
    have hdiag : Matrix.diagonal (fun i => Real.sqrt (σμ i)) * Matrix.diagonal σν *
        Matrix.diagonal (fun i => Real.sqrt (σμ i)) = Matrix.diagonal (fun i => σμ i * σν i) := by
      simp only [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      calc
        Real.sqrt (σμ i) * σν i * Real.sqrt (σμ i)
          = (Real.sqrt (σμ i) * Real.sqrt (σμ i)) * σν i := by ring
        _ = σμ i * σν i := by rw [Real.mul_self_sqrt (hσμ_nn i)]
    calc
      ((Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i => Real.sqrt (σμ i)) *
          (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
        ((Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal σν * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
        ((Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i => Real.sqrt (σμ i)) *
          (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)
        = (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i => Real.sqrt (σμ i)) *
            ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ)) *
            Matrix.diagonal σν *
            ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ)) *
            Matrix.diagonal (fun i => Real.sqrt (σμ i)) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = (Q : Matrix (Fin n) (Fin n) ℝ) *
            (Matrix.diagonal (fun i => Real.sqrt (σμ i)) * Matrix.diagonal σν *
              Matrix.diagonal (fun i => Real.sqrt (σμ i))) *
            (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            rw [hQtQ, Matrix.mul_one, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i => σμ i * σν i) *
            (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by rw [hdiag]
  have hsqrt_mid : CFC.sqrt (CFC.sqrt Sμ * Sν * CFC.sqrt Sμ) =
      (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i => Real.sqrt (σμ i * σν i)) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [hmid]
    exact sqrt_conj_diagonal Q (fun i => mul_nonneg (hσμ_nn i) (le_of_lt (hσν_pos i)))
  rw [gaussianJOT_def, hsqrt_mid, hinv_sqrt_μ, hsqrt_μ]
  have hdiag : Matrix.diagonal (fun i => Real.sqrt (σμ i)) *
      Matrix.diagonal (fun i => Real.sqrt (σμ i * σν i)) *
      Matrix.diagonal (fun i => (Real.sqrt (σμ i))⁻¹) =
      Matrix.diagonal (fun i => Real.sqrt (σμ i * σν i)) := by
    simp only [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    rw [mul_comm (Real.sqrt (σμ i)) (Real.sqrt (σμ i * σν i)), mul_assoc,
      mul_inv_cancel₀ (hsqrt_ne i), mul_one]
  calc
    ((Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i => Real.sqrt (σμ i)) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
      ((Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i => Real.sqrt (σμ i * σν i)) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
      ((Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i => (Real.sqrt (σμ i))⁻¹) *
        (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)
      = (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i => Real.sqrt (σμ i)) *
          ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ)) *
          Matrix.diagonal (fun i => Real.sqrt (σμ i * σν i)) *
          ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ)) *
          Matrix.diagonal (fun i => (Real.sqrt (σμ i))⁻¹) *
          (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = (Q : Matrix (Fin n) (Fin n) ℝ) *
          (Matrix.diagonal (fun i => Real.sqrt (σμ i)) *
            Matrix.diagonal (fun i => Real.sqrt (σμ i * σν i)) *
            Matrix.diagonal (fun i => (Real.sqrt (σμ i))⁻¹)) *
          (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
          rw [hQtQ, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun i => Real.sqrt (σμ i * σν i)) *
          (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by rw [hdiag]

/-! ### Spectral norm of orthogonally diagonalized matrices -/

/-- Spectral (`L²`-operator) norm bound for an orthogonally diagonalized matrix. -/
theorem l2OpNorm_conj_diagonal_le {n : ℕ}
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (d : Fin n → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hd : ∀ i, |d i| ≤ M) :
    ‖(Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d *
      (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ‖ ≤ M := by
  have hQ_conjT : (Q : Matrix (Fin n) (Fin n) ℝ)ᴴ = (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ :=
    Matrix.conjTranspose_eq_transpose_of_trivial _
  have hQtQ : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Q : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    orth_transpose_mul Q
  have h1_le : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp
  have hQ_norm_le : ‖(Q : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    have hsq : ‖(Q : Matrix (Fin n) (Fin n) ℝ)‖ * ‖(Q : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hQ_conjT, hQtQ]
      exact h1_le
    have hnn : 0 ≤ ‖(Q : Matrix (Fin n) (Fin n) ℝ)‖ := norm_nonneg _
    nlinarith
  have hQt_norm_le : ‖(Q : Matrix (Fin n) (Fin n) ℝ)ᵀ‖ ≤ 1 := by
    rw [← hQ_conjT, Matrix.l2_opNorm_conjTranspose]
    exact hQ_norm_le
  have hd_norm_le : ‖(Matrix.diagonal d : Matrix (Fin n) (Fin n) ℝ)‖ ≤ M := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hM]
    intro i
    simpa [Real.norm_eq_abs] using hd i
  calc
    ‖(Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ‖
      ≤ ‖(Q : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d‖ *
          ‖(Q : Matrix (Fin n) (Fin n) ℝ)ᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(Q : Matrix (Fin n) (Fin n) ℝ)‖ * ‖(Matrix.diagonal d : Matrix (Fin n) (Fin n) ℝ)‖) *
          ‖(Q : Matrix (Fin n) (Fin n) ℝ)ᵀ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * M) * 1 := by
          gcongr
    _ = M := by ring

/-! ### Counterexample to the literal misprinted `J_OT` formula -/

/-- A 1D Gaussian counterexample showing that the literal misprinted formula `gaussianJOTLiteral`
disagrees with the true optimal transport cross-correlation `gaussianJOT`. -/
theorem gaussian_JOT_literal_formula_false :
    let Sμ : Matrix (Fin 1) (Fin 1) ℝ := (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
    let Sν : Matrix (Fin 1) (Fin 1) ℝ := (1 : Matrix (Fin 1) (Fin 1) ℝ)
    Sμ.PosDef ∧ Sν.PosDef ∧ Sμ * Sν = Sν * Sμ ∧
      gaussianJOT Sμ Sν 0 0 = 2 ∧ gaussianJOTLiteral Sμ Sν 0 0 = 8 ∧
      gaussianJOTLiteral Sμ Sν ≠ gaussianJOT Sμ Sν := by
  intro Sμ Sν
  have hSμ_diag : Sμ = (1 : Matrix.orthogonalGroup (Fin 1) ℝ) *
      Matrix.diagonal (fun _ : Fin 1 => (4 : ℝ)) *
      ((1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ)ᵀ := by
    ext i j
    fin_cases i; fin_cases j
    simp [Sμ]
  have hSν_diag : Sν = (1 : Matrix.orthogonalGroup (Fin 1) ℝ) *
      Matrix.diagonal (fun _ : Fin 1 => (1 : ℝ)) *
      ((1 : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ)ᵀ := by
    ext i j
    fin_cases i; fin_cases j
    simp [Sν]
  have hSμ_pd : Sμ.PosDef := by
    simp [hSμ_diag]
  have hSν_pd : Sν.PosDef := Matrix.PosDef.one
  have hcomm : Sμ * Sν = Sν * Sμ := by simp [Sν]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hJOT : gaussianJOT Sμ Sν = Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ)) := by
    have h := gaussianJOT_eq_conj_diagonal hSμ_pd hSν_pd
      (1 : Matrix.orthogonalGroup (Fin 1) ℝ) hSμ_diag hSν_diag
    simpa [hsqrt4] using h
  have hJOT_00 : gaussianJOT Sμ Sν 0 0 = 2 := by
    rw [hJOT]
    simp
  have hsqrtSμ : CFC.sqrt Sμ = Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ)) := by
    have h := sqrt_conj_diagonal (1 : Matrix.orthogonalGroup (Fin 1) ℝ)
      (d := fun _ : Fin 1 => (4 : ℝ)) (fun _ => by norm_num)
    rw [← hSμ_diag] at h
    simpa [hsqrt4] using h
  have hmid : CFC.sqrt Sμ * Sν * CFC.sqrt Sμ = Sμ := by
    rw [hsqrtSμ]
    ext i j
    fin_cases i; fin_cases j
    simp [Sμ, Sν]
    norm_num
  have hLit_00 : gaussianJOTLiteral Sμ Sν 0 0 = 8 := by
    rw [gaussianJOTLiteral_def, hmid, hsqrtSμ]
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
    norm_num
  have hne : gaussianJOTLiteral Sμ Sν ≠ gaussianJOT Sμ Sν := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) heq
    rw [hLit_00, hJOT_00] at h00
    norm_num at h00
  exact ⟨hSμ_pd, hSν_pd, hcomm, hJOT_00, hLit_00, hne⟩

/-! ### Gaussian Brenier map verification -/

/-- The Gaussian Brenier optimal transport matrix
`T = Σ_μ^{-1/2} (Σ_μ^{1/2} Σ_ν Σ_μ^{1/2})^{1/2} Σ_μ^{-1/2}`. -/
noncomputable def brenierMatrix {n : ℕ} (Sμ Sν : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (CFC.sqrt Sμ)⁻¹ * CFC.sqrt (CFC.sqrt Sμ * Sν * CFC.sqrt Sμ) * (CFC.sqrt Sμ)⁻¹

/-- Definitional unfolding lemma for `brenierMatrix`. -/
lemma brenierMatrix_def {n : ℕ} (Sμ Sν : Matrix (Fin n) (Fin n) ℝ) :
    brenierMatrix Sμ Sν =
      (CFC.sqrt Sμ)⁻¹ * CFC.sqrt (CFC.sqrt Sμ * Sν * CFC.sqrt Sμ) * (CFC.sqrt Sμ)⁻¹ := by
  rfl

private lemma posDef_sqrt_properties {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M).PosDef ∧
      ((CFC.sqrt M)⁻¹).PosDef ∧
      CFC.sqrt M * CFC.sqrt M = M ∧
      CFC.sqrt M * (CFC.sqrt M)⁻¹ = 1 ∧
      (CFC.sqrt M)⁻¹ * CFC.sqrt M = 1 := by
  obtain ⟨Q, d, _, hEq, _⟩ :=
    exists_simultaneous_orthogonal_diag hM.isHermitian hM.isHermitian rfl
  have hd_pos : ∀ i, 0 < d i := pos_of_posDef_eq_conj_diagonal hM hEq
  have hd_nn : ∀ i, 0 ≤ d i := fun i => le_of_lt (hd_pos i)
  have hsqrt_pos : ∀ i, 0 < Real.sqrt (d i) := fun i => Real.sqrt_pos.mpr (hd_pos i)
  have hsqrt_ne : ∀ i, Real.sqrt (d i) ≠ 0 := fun i => ne_of_gt (hsqrt_pos i)
  have hQQt : (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    orth_mul_transpose Q
  have hQ_conjT : (Q : Matrix (Fin n) (Fin n) ℝ)ᴴ = (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ :=
    Matrix.conjTranspose_eq_transpose_of_trivial _
  have hQ_vecMul_inj : Function.Injective (Q : Matrix (Fin n) (Fin n) ℝ).vecMul := by
    intro x y hxy
    have h1 := congrArg (fun v => v ᵥ* (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) hxy
    simpa [Matrix.vecMul_vecMul, hQQt] using h1
  have hsqrt : CFC.sqrt M = (Q : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i => Real.sqrt (d i)) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [hEq]
    exact sqrt_conj_diagonal Q hd_nn
  have hinv : (CFC.sqrt M)⁻¹ = (Q : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i => (Real.sqrt (d i))⁻¹) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [hsqrt]
    exact inv_conj_diagonal Q hsqrt_ne
  have hsqrt_pd : (CFC.sqrt M).PosDef := by
    rw [hsqrt, ← hQ_conjT]
    exact (Matrix.posDef_diagonal_iff.mpr hsqrt_pos).mul_mul_conjTranspose_same hQ_vecMul_inj
  have hinv_pd : ((CFC.sqrt M)⁻¹).PosDef := by
    rw [hinv, ← hQ_conjT]
    exact (Matrix.posDef_diagonal_iff.mpr
      (fun i => inv_pos.mpr (hsqrt_pos i))).mul_mul_conjTranspose_same hQ_vecMul_inj
  have hsq : CFC.sqrt M * CFC.sqrt M = M := by
    have hM_nn : 0 ≤ M := Matrix.nonneg_iff_posSemidef.mpr hM.posSemidef
    exact CFC.sqrt_mul_sqrt_self M hM_nn
  have hdet_unit : IsUnit (CFC.sqrt M).det :=
    IsUnit.mk0 _ (ne_of_gt hsqrt_pd.det_pos)
  have hmul_inv : CFC.sqrt M * (CFC.sqrt M)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet_unit
  have hinv_mul : (CFC.sqrt M)⁻¹ * CFC.sqrt M = 1 :=
    Matrix.nonsing_inv_mul _ hdet_unit
  exact ⟨hsqrt_pd, hinv_pd, hsq, hmul_inv, hinv_mul⟩

/-- The Gaussian Brenier map matrix `brenierMatrix Sμ Sν` is positive definite, pushes forward
`Sμ` to `Sν`, and achieves cross-correlation `gaussianJOT Sμ Sν`. -/
theorem brenierMap_posDef_pushforward_and_crossCorr {n : ℕ}
    {Sμ Sν : Matrix (Fin n) (Fin n) ℝ} (hμ : Sμ.PosDef) (hν : Sν.PosDef) :
    (brenierMatrix Sμ Sν).PosDef ∧
      brenierMatrix Sμ Sν * Sμ * (brenierMatrix Sμ Sν)ᵀ = Sν ∧
      Sμ * (brenierMatrix Sμ Sν)ᵀ = gaussianJOT Sμ Sν := by
  let A := CFC.sqrt Sμ
  obtain ⟨hA_pd, hAinv_pd, hAA, hAAinv, hAinvA⟩ := posDef_sqrt_properties hμ
  have hA_conjT : Aᴴ = A := hA_pd.isHermitian
  have hAinv_conjT : (A⁻¹)ᴴ = A⁻¹ := hAinv_pd.isHermitian
  have hW_pd : (A * Sν * A).PosDef := by
    have h := hν.conjTranspose_mul_mul_same hA_pd.mulVec_injective
    rwa [hA_conjT] at h
  let B := CFC.sqrt (A * Sν * A)
  obtain ⟨hB_pd, _, hBB, _, _⟩ := posDef_sqrt_properties hW_pd
  have hT_eq : brenierMatrix Sμ Sν = A⁻¹ * B * A⁻¹ := brenierMatrix_def Sμ Sν
  have hT_pd : (brenierMatrix Sμ Sν).PosDef := by
    rw [hT_eq]
    have h := hB_pd.conjTranspose_mul_mul_same hAinv_pd.mulVec_injective
    rwa [hAinv_conjT] at h
  have hT_symm : (brenierMatrix Sμ Sν)ᵀ = brenierMatrix Sμ Sν := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hT_pd.isHermitian
  have hpush : brenierMatrix Sμ Sν * Sμ * (brenierMatrix Sμ Sν)ᵀ = Sν := by
    rw [hT_symm, hT_eq]
    calc
      (A⁻¹ * B * A⁻¹) * Sμ * (A⁻¹ * B * A⁻¹)
        = (A⁻¹ * B * A⁻¹) * (A * A) * (A⁻¹ * B * A⁻¹) := by rw [hAA]
      _ = A⁻¹ * B * (A⁻¹ * A) * (A * A⁻¹) * B * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (B * B) * A⁻¹ := by
          rw [hAinvA, hAAinv, Matrix.mul_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (A * Sν * A) * A⁻¹ := by rw [hBB]
      _ = (A⁻¹ * A) * Sν * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Sν := by rw [hAinvA, hAAinv, Matrix.one_mul, Matrix.mul_one]
  have hcross : Sμ * (brenierMatrix Sμ Sν)ᵀ = gaussianJOT Sμ Sν := by
    rw [hT_symm, hT_eq, gaussianJOT_def]
    calc
      Sμ * (A⁻¹ * B * A⁻¹)
        = (A * A) * (A⁻¹ * B * A⁻¹) := by rw [hAA]
      _ = A * (A * A⁻¹) * B * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A * B * A⁻¹ := by rw [hAAinv, Matrix.mul_one]
  exact ⟨hT_pd, hpush, hcross⟩

end Papers.arxiv_2410_08060
