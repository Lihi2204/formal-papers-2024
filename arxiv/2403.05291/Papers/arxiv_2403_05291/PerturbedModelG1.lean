module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Shiozaki, "A discrete formulation for
   three-dimensional winding number", arXiv:2403.05291v3, https://arxiv.org/abs/2403.05291, DOI:
   https://doi.org/10.21468/SciPostPhysCore.9.2.026. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05291.GLProjection
public import Papers.arxiv_2403_05291.WilsonDiracPhase
public import Mathlib.Data.Matrix.Block
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Block-Perturbed Six-Band Winding Number Model $g_1$

Formalization of the $6 \times 6$ block-perturbed chiral topological insulator model from
Section III (`arXiv:2403.05291v3`, "Model calculation", `main_v3.tex`):
1. Block-diagonal $6 \times 6$ constructor `blockDiag3` and the perturbed model
   $g_1(k_x, k_y, k_z) = (g_0(k_x, k_y, k_z) \oplus e^{\pi i/2} g_0(k_x, k_y, k_z) \oplus U) + V$
   (`modelG1`).
2. Unitarity of the unperturbed block sum (`modelG1_zero_mem_unitaryGroup`) when $|d(k)|^2 = 1$
   and $U \in U(2)$.
3. Existence of lattice eigenframes (`exists_vertexEigenframe_modelG1`), exact discrete
   integer quantization $W_3^{\mathrm{dis}}[g_1] \in \mathbb{Z}$
   (`exists_int_discreteWindingNumber_modelG1`), and unconditional $20 \times 20 \times 20$
   non-vacuity witnesses for both $g_0$ and $g_1$
   (`nonvacuity_discreteWindingNumber_modelG0`, `nonvacuity_discreteWindingNumber_modelG1`).

All results are proven under standard Lean axioms inside `namespace Papers.arxiv_2403_05291`.
-/

public section

namespace Papers.arxiv_2403_05291

open Complex Matrix
open scoped Real MatrixOrder ComplexOrder

/-- Canonical equivalence `(Fin 2 ⊕ Fin 2) ⊕ Fin 2 ≃ Fin 6` used for $6 \times 6$ block matrices. -/
def equivFin6 : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 ≃ Fin 6 :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 2))).trans finSumFinEquiv

/-- Block-diagonal $6 \times 6$ complex matrix $A \oplus B \oplus C$ built from three
$2 \times 2$ blocks via `Matrix.fromBlocks` (Section III). -/
def blockDiag3 (A B C : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.reindex equivFin6 equivFin6 (Matrix.fromBlocks (Matrix.fromBlocks A 0 0 B) 0 0 C)

theorem blockDiag3_def (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiag3 A B C =
      Matrix.reindex equivFin6 equivFin6
        (Matrix.fromBlocks (Matrix.fromBlocks A 0 0 B) 0 0 C) := by rfl

private lemma blockDiag3_conjTranspose (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    (blockDiag3 A B C)ᴴ = blockDiag3 Aᴴ Bᴴ Cᴴ := by
  simp only [blockDiag3_def, Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero]

private lemma blockDiag3_mul (A₁ B₁ C₁ A₂ B₂ C₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiag3 A₁ B₁ C₁ * blockDiag3 A₂ B₂ C₂ =
      blockDiag3 (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) := by
  ext i j
  simp only [blockDiag3_def, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← equivFin6.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  rcases equivFin6.symm i with (i1 | i2) | i3 <;>
    rcases equivFin6.symm j with (j1 | j2) | j3 <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.mul_apply, Fin.sum_univ_two,
      mul_zero, zero_mul, add_zero, zero_add]

private lemma blockDiag3_one :
    blockDiag3 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
  ext i j
  simp only [blockDiag3_def, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_one,
    Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

/-- Block-perturbed $6 \times 6$ model
$g_1(k_x, k_y, k_z) = (g_0(k_x, k_y, k_z) \oplus e^{\pi i/2} g_0(k_x, k_y, k_z) \oplus U) + V$
with constant $U \in U(2)$ and constant perturbation $V \in M_6(\mathbb{C})$ (Section III). -/
noncomputable def modelG1 (t m kx ky kz : ℝ) (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (V : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  blockDiag3 (modelG0 t m kx ky kz) (Complex.I • modelG0 t m kx ky kz)
    (U : Matrix (Fin 2) (Fin 2) ℂ) + V

theorem modelG1_def (t m kx ky kz : ℝ) (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (V : Matrix (Fin 6) (Fin 6) ℂ) :
    modelG1 t m kx ky kz U V =
      blockDiag3 (modelG0 t m kx ky kz) (Complex.I • modelG0 t m kx ky kz)
        (U : Matrix (Fin 2) (Fin 2) ℂ) + V := by rfl

/-- For any $t, m, k$ with $|d(k)|^2 > 0$ and any $U \in U(2)$, the unperturbed block sum
$g_1(k)\big|_{V=0} = g_0(k) \oplus e^{\pi i / 2} g_0(k) \oplus U$ is invertible in
$GL_6(\mathbb{C})$ (Section III). -/
theorem isUnit_modelG1_zero {t m kx ky kz : ℝ}
    (hpos : 0 < modelG0NormSq t m kx ky kz) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    IsUnit (modelG1 t m kx ky kz U 0) := by
  set r := modelG0NormSq t m kx ky kz
  set g0 := modelG0 t m kx ky kz
  set g0inv : Matrix (Fin 2) (Fin 2) ℂ := ((r⁻¹ : ℝ) : ℂ) • g0ᴴ
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hg0L : g0inv * g0 = 1 := by
    rw [Matrix.smul_mul, conjTranspose_modelG0_mul_self, smul_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ hr, one_smul]
  have hg0R : g0 * g0inv = 1 := mul_eq_one_comm.mp hg0L
  have hIg0L : (-Complex.I • g0inv) * (Complex.I • g0) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hg0L, smul_smul]
    simp
  have hIg0R : (Complex.I • g0) * (-Complex.I • g0inv) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hg0R, smul_smul]
    simp
  have hUL : star (U : Matrix (Fin 2) (Fin 2) ℂ) * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.UnitaryGroup.star_mul_self U
  have hUR : (U : Matrix (Fin 2) (Fin 2) ℂ) * star (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have hL : blockDiag3 g0inv (-Complex.I • g0inv) (star (U : Matrix (Fin 2) (Fin 2) ℂ)) *
      modelG1 t m kx ky kz U 0 = 1 := by
    rw [modelG1_def, add_zero, blockDiag3_mul, hg0L, hIg0L, hUL, blockDiag3_one]
  have hR : modelG1 t m kx ky kz U 0 *
      blockDiag3 g0inv (-Complex.I • g0inv) (star (U : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
    rw [modelG1_def, add_zero, blockDiag3_mul, hg0R, hIg0R, hUR, blockDiag3_one]
  exact ⟨⟨modelG1 t m kx ky kz U 0,
    blockDiag3 g0inv (-Complex.I • g0inv) (star (U : Matrix (Fin 2) (Fin 2) ℂ)), hR, hL⟩, rfl⟩

/-- When the constant perturbation $V = 0$ and $|d(k)|^2 = 1$ (so $g_0(k) \in U(2)$), the block
sum $g_1(k) = g_0(k) \oplus e^{\pi i/2} g_0(k) \oplus U$ belongs to $U(6)$ (Section III). -/
theorem modelG1_zero_mem_unitaryGroup {t m kx ky kz : ℝ}
    (hnorm : modelG0NormSq t m kx ky kz = 1) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    modelG1 t m kx ky kz U 0 ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', modelG1_def, add_zero, Matrix.star_eq_conjTranspose,
    blockDiag3_conjTranspose, blockDiag3_mul]
  have hg0 : (modelG0 t m kx ky kz)ᴴ * modelG0 t m kx ky kz = 1 := by
    rw [conjTranspose_modelG0_mul_self, hnorm, Complex.ofReal_one, one_smul]
  have hIg0 : (Complex.I • modelG0 t m kx ky kz)ᴴ * (Complex.I • modelG0 t m kx ky kz) = 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hg0, smul_smul]
    simp [Complex.conj_I]
  have hU : (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (U : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.UnitaryGroup.star_mul_self U
  rw [hg0, hIg0, hU, blockDiag3_one]

/-- Existence of a lattice eigenframe field realizing the polar unitary projection of $g_1$
whenever $g_1$ is invertible at lattice vertices (Section III). -/
theorem exists_vertexEigenframe_modelG1 (L : PeriodicCubicLattice3) (t m : ℝ)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (V : Matrix (Fin 6) (Fin 6) ℂ)
    (hunit : ∀ v : LatticeVertex L.Lx L.Ly L.Lz,
      let k := latticeMomentum L.Lx L.Ly L.Lz v
      IsUnit (modelG1 t m k.1 k.2.1 k.2.2 U V)) :
    ∃ E : LatticeVertex L.Lx L.Ly L.Lz → VertexEigenframe 6,
      ∀ v : LatticeVertex L.Lx L.Ly L.Lz,
        let k := latticeMomentum L.Lx L.Ly L.Lz v
        (E v).toMatrix = (polarUnitaryProj (modelG1 t m k.1 k.2.1 k.2.2 U V)
          (hunit v) : Matrix (Fin 6) (Fin 6) ℂ) := by
  choose E hE using fun v : LatticeVertex L.Lx L.Ly L.Lz ↦
    let k := latticeMomentum L.Lx L.Ly L.Lz v
    exists_vertexEigenframe_of_unitary
      (polarUnitaryProj (modelG1 t m k.1 k.2.1 k.2.2 U V) (hunit v))
  exact ⟨E, hE⟩

/-- Existence of a lattice eigenframe field and smeared cube $\theta$-gaps $\theta_c \in [0, 2\pi)
\setminus I_c$ for the perturbed $6 \times 6$ model $g_1$ whenever $g_1$ is invertible at lattice
vertices (Section III). -/
theorem exists_eigenframe_thetaGap_modelG1 (L : PeriodicCubicLattice3) (t m : ℝ)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (V : Matrix (Fin 6) (Fin 6) ℂ)
    (hunit : ∀ v : LatticeVertex L.Lx L.Ly L.Lz,
      let k := latticeMomentum L.Lx L.Ly L.Lz v
      IsUnit (modelG1 t m k.1 k.2.1 k.2.2 U V))
    {β : ℝ} (hβ₀ : 0 < β) (hβπ : β < Real.pi / 4) :
    ∃ (E : LatticeVertex L.Lx L.Ly L.Lz → VertexEigenframe 6)
      (θ : LatticeVertex L.Lx L.Ly L.Lz → ℝ),
      (∀ v : LatticeVertex L.Lx L.Ly L.Lz,
        let k := latticeMomentum L.Lx L.Ly L.Lz v
        (E v).toMatrix = (polarUnitaryProj (modelG1 t m k.1 k.2.1 k.2.2 U V)
          (hunit v) : Matrix (Fin 6) (Fin 6) ℂ)) ∧
      (∀ c : LatticeVertex L.Lx L.Ly L.Lz,
        θ c ∈ Set.Ico 0 (2 * Real.pi) \ smearedEigenvalueSet E β c) ∧
      (∀ (c : LatticeVertex L.Lx L.Ly L.Lz) (d : Fin 2 × Fin 2 × Fin 2),
        HasThetaGap (E (cubeCorner c d)).toMatrix (θ c)) := by
  obtain ⟨E, hE⟩ := exists_vertexEigenframe_modelG1 L t m U V hunit
  choose θ hθ_mem hθ_gap using fun c : LatticeVertex L.Lx L.Ly L.Lz ↦
    exists_thetaGap_notMem_smearedEigenvalueSet E hβ₀ hβπ (by norm_num) c
  exact ⟨E, θ, hE, hθ_mem, hθ_gap⟩

/-- **Discrete Integer Quantization for the Perturbed $6 \times 6$ Model $g_1$**: for any
periodic cubic mesh $L$, polar eigenframe field `E` of $g_1$, and smeared cube $\theta$-gap
choice `θ` avoiding $I_c$, every corner of cube $c$ exhibits a $\theta_c$-gap and the modified
discrete winding number $W_3^{\mathrm{dis}}[g_1]$ computed from `modifiedPlaquetteFlux`
$\tilde{\Phi}_p$ is an exact integer (Section III). -/
theorem exists_int_discreteWindingNumber_modelG1 (L : PeriodicCubicLattice3) (t m : ℝ)
    (U : Matrix.unitaryGroup (Fin 2) ℂ) (V : Matrix (Fin 6) (Fin 6) ℂ)
    (hunit : ∀ v : LatticeVertex L.Lx L.Ly L.Lz,
      let k := latticeMomentum L.Lx L.Ly L.Lz v
      IsUnit (modelG1 t m k.1 k.2.1 k.2.2 U V))
    (E : LatticeVertex L.Lx L.Ly L.Lz → VertexEigenframe 6)
    (hE : ∀ v : LatticeVertex L.Lx L.Ly L.Lz,
      let k := latticeMomentum L.Lx L.Ly L.Lz v
      (E v).toMatrix = (polarUnitaryProj (modelG1 t m k.1 k.2.1 k.2.2 U V)
        (hunit v) : Matrix (Fin 6) (Fin 6) ℂ))
    {β : ℝ} (hβ₀ : 0 < β) (θ : LatticeVertex L.Lx L.Ly L.Lz → ℝ)
    (hθ : ∀ c : LatticeVertex L.Lx L.Ly L.Lz,
      θ c ∈ Set.Ico 0 (2 * Real.pi) \ smearedEigenvalueSet E β c)
    (hcount : EdgeSortedCountCompatible E θ)
    (hne : ∀ (e : LatticeEdge L.Lx L.Ly L.Lz) (j : Fin 3),
      sortedSubintervalLink (E e.2) (E (stepPos e.1 e.2))
        (θ (edgeCube e 0)) (θ (edgeCube e 1)) (θ (edgeCube e 2)) (θ (edgeCube e 3))
        j (hcount e j) ≠ 0) :
    (∀ (c : LatticeVertex L.Lx L.Ly L.Lz) (d : Fin 2 × Fin 2 × Fin 2),
      let k := latticeMomentum L.Lx L.Ly L.Lz (cubeCorner c d)
      HasThetaGap (polarUnitaryProj (modelG1 t m k.1 k.2.1 k.2.2 U V)
        (hunit (cubeCorner c d)) : Matrix (Fin 6) (Fin 6) ℂ) (θ c)) ∧
    ∃ n : ℤ, discreteWindingNumber E θ hcount = (n : ℝ) := by
  refine ⟨fun c d ↦ ?_, exists_int_discreteWindingNumber E θ hcount hne⟩
  dsimp only
  have hEcd := hE (cubeCorner c d)
  dsimp only at hEcd
  rw [← hEcd,
    (E (cubeCorner c d)).hasThetaGap_toMatrix_iff_branchArg (hθ c).1.1 (hθ c).1.2]
  intro n heq
  apply (hθ c).2
  rw [mem_smearedEigenvalueSet_iff]
  refine ⟨d, n, (hθ c).1, 0, ?_⟩
  rw [heq]
  simpa using div_pos hβ₀ (by positivity : (0 : ℝ) < 2 * (6 : ℝ))

/-! ### 4. Unconditional Non-Vacuity Witnesses on the $20 \times 20 \times 20$ Mesh -/

private lemma modelG0_one_four_normSq_lower (kx ky kz : ℝ) :
    let a := 4 + Real.cos kx + Real.cos ky + Real.cos kz
    1 ≤ a ∧ Real.sin kx ^ 2 + Real.sin ky ^ 2 + Real.sin kz ^ 2 + 1 ≤ a ^ 2 := by
  intro a
  have hca : 1 ≤ a := by
    dsimp only [a]
    linarith [Real.neg_one_le_cos kx, Real.neg_one_le_cos ky, Real.neg_one_le_cos kz]
  refine ⟨hca, ?_⟩
  have hx := Real.sin_sq_add_cos_sq kx
  have hy := Real.sin_sq_add_cos_sq ky
  have hz := Real.sin_sq_add_cos_sq kz
  set c1 := Real.cos kx
  set c2 := Real.cos ky
  set c3 := Real.cos kz
  have hsos :
      3 * (a ^ 2 - (Real.sin kx ^ 2 + Real.sin ky ^ 2 + Real.sin kz ^ 2 + 1)) =
        (2 * (c1 + c2 + c3) + 6) ^ 2 + (c1 - c2) ^ 2 + (c2 - c3) ^ 2 + (c3 - c1) ^ 2 := by
    have hs : Real.sin kx ^ 2 + Real.sin ky ^ 2 + Real.sin kz ^ 2 =
        3 - (c1 ^ 2 + c2 ^ 2 + c3 ^ 2) := by linarith
    rw [hs]; dsimp only [a]; ring
  nlinarith [sq_nonneg (2 * (c1 + c2 + c3) + 6), sq_nonneg (c1 - c2),
    sq_nonneg (c2 - c3), sq_nonneg (c3 - c1)]

private lemma modelG0_one_four_eigvec_im_lt (kx ky kz : ℝ) {u : Fin 2 → ℂ}
    (hu : ∑ i : Fin 2, star (u i) * u i = 1) {lam : ℂ}
    (heig :
      (polarUnitaryProj (modelG0 1 4 kx ky kz)
        (isUnit_modelG0 (modelG0NormSq_pos (t := 1) (m := 4) one_ne_zero (by norm_num) kx ky kz)) :
          Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u = lam • u) :
    lam.im < -(Real.sqrt 2 / 2) := by
  have hpos := modelG0NormSq_pos (t := 1) (m := 4) one_ne_zero (by norm_num) kx ky kz
  set r := modelG0NormSq 1 4 kx ky kz
  set s := Real.sqrt r
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  let a : ℝ := 4 + Real.cos kx + Real.cos ky + Real.cos kz
  let D : Matrix (Fin 2) (Fin 2) ℂ :=
    (Real.sin kx : ℂ) • pauliX + (Real.sin ky : ℂ) • pauliY + (Real.sin kz : ℂ) • pauliZ
  have hD_herm : ∀ i j : Fin 2, star (D i j) = D j i := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [D, -Complex.ofReal_sin, pauliX_zero_zero, pauliX_zero_one, pauliX_one_zero,
        pauliX_one_one, pauliY_zero_zero, pauliY_zero_one, pauliY_one_zero, pauliY_one_one,
        pauliZ_zero_zero, pauliZ_zero_one, pauliZ_one_zero, pauliZ_one_one, Complex.conj_I]
  let sD : ℂ := ∑ i : Fin 2, star (u i) * (D *ᵥ u) i
  have hsD_star : star sD = sD := by
    dsimp only [sD, Matrix.mulVec, dotProduct]
    simp only [star_sum, star_mul, star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hD_herm i j]; ring
  have hsD_im : sD.im = 0 := by
    have him := congr_arg Complex.im hsD_star
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hU_eq :
      (polarUnitaryProj (modelG0 1 4 kx ky kz) (isUnit_modelG0 hpos) :
        Matrix (Fin 2) (Fin 2) ℂ) =
      ((s⁻¹ : ℝ) : ℂ) • (D - (Complex.I * (a : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [polarUnitaryProj_modelG0 hpos]
    simp only [modelG0_def, D, a, Complex.ofReal_one, one_smul, Complex.ofReal_add,
      Complex.ofReal_ofNat, Complex.ofReal_inv]
    rfl
  have hlam_eq : lam = ((s⁻¹ : ℝ) : ℂ) * sD - Complex.I * ((a * s⁻¹ : ℝ) : ℂ) := by
    have h1 : ∑ i : Fin 2, star (u i) * (lam • u) i = lam := by
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ∑ i : Fin 2, star (u i) * (lam * u i)
          = lam * ∑ i : Fin 2, star (u i) * u i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = lam := by rw [hu, mul_one]
    have h2 :
        ∑ i : Fin 2, star (u i) *
          (((polarUnitaryProj (modelG0 1 4 kx ky kz) (isUnit_modelG0 hpos) :
            Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) i) =
          ((s⁻¹ : ℝ) : ℂ) * sD - Complex.I * ((a * s⁻¹ : ℝ) : ℂ) := by
      rw [hU_eq]
      simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      have hterm1 :
          ∑ i : Fin 2, star (u i) * (((s⁻¹ : ℝ) : ℂ) * (D *ᵥ u) i) = ((s⁻¹ : ℝ) : ℂ) * sD := by
        dsimp only [sD]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hterm2 :
          ∑ i : Fin 2, star (u i) * (((s⁻¹ : ℝ) : ℂ) * (Complex.I * (a : ℂ) * u i)) =
            Complex.I * ((a * s⁻¹ : ℝ) : ℂ) := by
        calc ∑ i : Fin 2, star (u i) * (((s⁻¹ : ℝ) : ℂ) * (Complex.I * (a : ℂ) * u i))
            = (Complex.I * ((a * s⁻¹ : ℝ) : ℂ)) * ∑ i : Fin 2, star (u i) * u i := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
          _ = Complex.I * ((a * s⁻¹ : ℝ) : ℂ) := by rw [hu, mul_one]
      rw [hterm1, hterm2]
    rw [← h1, ← heig, h2]
  have him_eq : lam.im = -(a * s⁻¹) := by
    rw [hlam_eq]
    simp [hsD_im]
  obtain ⟨ha1, hlow⟩ := modelG0_one_four_normSq_lower kx ky kz
  have hr_lt : r < 2 * a ^ 2 := by
    have hr_eq : r = a ^ 2 + (Real.sin kx ^ 2 + Real.sin ky ^ 2 + Real.sin kz ^ 2) := by
      simp only [r, modelG0NormSq_def, a, one_pow, one_mul]
    linarith
  have hs2 : s ^ 2 = r := Real.sq_sqrt hpos.le
  have hgt_sq : (Real.sqrt 2 / 2) ^ 2 < (a * s⁻¹) ^ 2 := by
    have hs_sq_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
    have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
    rw [h2, mul_pow, inv_pow, ← div_eq_mul_inv, lt_div_iff₀ hs_sq_pos, hs2]
    linarith
  have has_pos : 0 < a * s⁻¹ := mul_pos (by linarith) (inv_pos.mpr hs_pos)
  have hsq_pos : 0 < Real.sqrt 2 / 2 := by positivity
  have hlt : Real.sqrt 2 / 2 < a * s⁻¹ := by
    by_contra hle
    have h1 := not_lt.mp hle
    nlinarith
  linarith

private lemma branchArg_zero_mem_Ioo_of_im_lt {z : ℂ} (hz : ‖z‖ = 1)
    (him : z.im < -(Real.sqrt 2 / 2)) :
    5 * Real.pi / 4 < branchArg 0 z ∧ branchArg 0 z < 7 * Real.pi / 4 := by
  set φ := branchArg 0 z
  have hIco := branchArg_zero_mem_Ico z
  have hpol := norm_mul_exp_I_mul_branchArg z 0
  rw [hz, Complex.ofReal_one, one_mul] at hpol
  have hsin : Real.sin φ = z.im := by
    have h := congr_arg Complex.im hpol
    simpa [φ, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im] using h
  have hsin_lt : Real.sin φ < -(Real.sqrt 2 / 2) := hsin.trans_lt him
  have hneg : z.im < 0 := lt_trans him (neg_lt_zero.mpr (by positivity))
  have hpi4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  constructor
  · by_contra hle
    have hle' := not_lt.mp hle
    by_cases hpi : φ ≤ Real.pi
    · have h0 := Real.sin_nonneg_of_nonneg_of_le_pi hIco.1 hpi
      linarith
    · have hpi' := lt_of_not_ge hpi
      have hψ1 : -(Real.pi / 2) ≤ φ - Real.pi := by linarith
      have hψ2 : φ - Real.pi ≤ Real.pi / 2 := by linarith
      have hle_sin : Real.sin (φ - Real.pi) ≤ Real.sin (Real.pi / 4) :=
        Real.strictMonoOn_sin.monotoneOn ⟨hψ1, hψ2⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
      have hsin_sub : Real.sin φ = -Real.sin (φ - Real.pi) := by
        have h := Real.sin_add_pi (φ - Real.pi)
        rw [sub_add_cancel] at h
        exact h
      linarith
  · by_contra hle
    have hle' := not_lt.mp hle
    have hψ1 : -(Real.pi / 2) ≤ 2 * Real.pi - φ := by linarith [hIco.2]
    have hψ2 : 2 * Real.pi - φ ≤ Real.pi / 2 := by linarith
    have hle_sin : Real.sin (2 * Real.pi - φ) ≤ Real.sin (Real.pi / 4) :=
      Real.strictMonoOn_sin.monotoneOn ⟨hψ1, hψ2⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    have hsin_sub : Real.sin φ = -Real.sin (2 * Real.pi - φ) := by
      have h := Real.sin_two_pi_sub φ
      linarith
    linarith

private lemma branchArg_zero_mem_of_re_gt {z : ℂ} (hz : ‖z‖ = 1)
    (hre : Real.sqrt 2 / 2 < z.re) :
    branchArg 0 z < Real.pi / 4 ∨ 7 * Real.pi / 4 < branchArg 0 z := by
  set φ := branchArg 0 z
  have hIco := branchArg_zero_mem_Ico z
  have hpol := norm_mul_exp_I_mul_branchArg z 0
  rw [hz, Complex.ofReal_one, one_mul] at hpol
  have hcos : Real.cos φ = z.re := by
    have h := congr_arg Complex.re hpol
    simpa [φ, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re] using h
  have hcos_gt : Real.sqrt 2 / 2 < Real.cos φ := hre.trans_eq hcos.symm
  by_contra hnot
  push Not at hnot
  by_cases hpi : φ ≤ Real.pi
  · have hle : Real.cos φ ≤ Real.cos (Real.pi / 4) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨hIco.1, hpi⟩ hnot.1
    linarith [Real.cos_pi_div_four]
  · have hpi' := lt_of_not_ge hpi
    have hle : Real.cos (2 * Real.pi - φ) ≤ Real.cos (Real.pi / 4) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [hIco.2], by linarith [hpi']⟩ (by linarith [hnot.2])
    have hcos_eq : Real.cos (2 * Real.pi - φ) = Real.cos φ := Real.cos_two_pi_sub φ
    linarith [Real.cos_pi_div_four]

private lemma vertexEigenframe_col_eig {N : ℕ} (E : VertexEigenframe N) (n : Fin N) :
    (∑ i : Fin N, star ((E.eigvec : Matrix (Fin N) (Fin N) ℂ) i n) *
        (E.eigvec : Matrix (Fin N) (Fin N) ℂ) i n) = 1 ∧
      E.toMatrix *ᵥ (fun i ↦ (E.eigvec : Matrix (Fin N) (Fin N) ℂ) i n) =
        E.eigval n • (fun i ↦ (E.eigvec : Matrix (Fin N) (Fin N) ℂ) i n) := by
  have hstar : star (E.eigvec : Matrix (Fin N) (Fin N) ℂ) *
      (E.eigvec : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.UnitaryGroup.star_mul_self E.eigvec
  constructor
  · have hnn := congrFun (congrFun hstar n) n
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hnn
  · ext i
    have hmul : E.toMatrix * (E.eigvec : Matrix (Fin N) (Fin N) ℂ) =
        (E.eigvec : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal E.eigval := by
      rw [E.toMatrix_def, Matrix.mul_assoc, hstar, Matrix.mul_one]
    have hin := congrFun (congrFun hmul i) n
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm (E.eigval n)]
    simpa [Matrix.mul_apply, Matrix.diagonal_apply] using hin

private lemma subEigenframeOf_conjTranspose_mul_self_eq_one {N : ℕ} (E : VertexEigenframe N)
    {θ₁ θ₂ : ℝ} (hN : subCount E θ₁ θ₂ = N) :
    (subEigenframeOf E θ₁ θ₂ hN)ᴴ * subEigenframeOf E θ₁ θ₂ hN = 1 := by
  have hsub := conjTranspose_subEigenframe_mul_self E θ₁ θ₂
  ext i j
  have hij := congrFun (congrFun hsub (finCongr hN.symm i)) (finCongr hN.symm j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
    finCongr_apply, Fin.ext_iff, Fin.val_cast] at hij ⊢
  rw [← hij]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hi : subEigenframeOf E θ₁ θ₂ hN k i = subEigenframe E θ₁ θ₂ k (Fin.cast hN.symm i) := by
    simp only [subEigenframeOf_apply, subEigenframe_apply]
    congr 1
  have hj : subEigenframeOf E θ₁ θ₂ hN k j = subEigenframe E θ₁ θ₂ k (Fin.cast hN.symm j) := by
    simp only [subEigenframeOf_apply, subEigenframe_apply]
    congr 1
  rw [hi, hj]

private lemma det_overlapMatrix_ne_zero_of_eq_dim {N : ℕ} (Eva Evb : VertexEigenframe N)
    {θ₁ θ₂ : ℝ} (ha : subCount Eva θ₁ θ₂ = N) (hb : subCount Evb θ₁ θ₂ = N) :
    (overlapMatrix Eva Evb θ₁ θ₂ ha hb).det ≠ 0 := by
  let Ma := subEigenframeOf Eva θ₁ θ₂ ha
  let Mb := subEigenframeOf Evb θ₁ θ₂ hb
  have haU : Ma ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr (subEigenframeOf_conjTranspose_mul_self_eq_one Eva ha)
  have hbU : Mb ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr (subEigenframeOf_conjTranspose_mul_self_eq_one Evb hb)
  have hprodU : Mbᴴ * Ma ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact ((star (⟨Mb, hbU⟩ : Matrix.unitaryGroup (Fin N) ℂ) *
      (⟨Ma, haU⟩ : Matrix.unitaryGroup (Fin N) ℂ)).2)
  have hdet : (Mbᴴ * Ma).det ≠ 0 := by
    intro h0
    have hmul : (Mbᴴ * Ma)ᴴ * (Mbᴴ * Ma) = 1 := Matrix.mem_unitaryGroup_iff'.mp hprodU
    have h1 : ((Mbᴴ * Ma)ᴴ * (Mbᴴ * Ma)).det = (1 : ℂ) := by rw [hmul, Matrix.det_one]
    rw [Matrix.det_mul, h0, mul_zero] at h1
    exact zero_ne_one h1
  have heq : overlapMatrix Eva Evb θ₁ θ₂ ha hb = Mbᴴ * Ma := by
    ext i j; simp [overlapMatrix_apply, Mb, Ma, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [heq]
  exact hdet

private lemma overlapMatrix_det_congr {N : ℕ} (Eva Evb : VertexEigenframe N) (θ₁ θ₂ : ℝ)
    {m₁ m₂ : ℕ} (ha₁ : subCount Eva θ₁ θ₂ = m₁) (hb₁ : subCount Evb θ₁ θ₂ = m₁)
    (ha₂ : subCount Eva θ₁ θ₂ = m₂) (hb₂ : subCount Evb θ₁ θ₂ = m₂) :
    (overlapMatrix Eva Evb θ₁ θ₂ ha₁ hb₁).det =
      (overlapMatrix Eva Evb θ₁ θ₂ ha₂ hb₂).det := by
  have hm : m₁ = m₂ := ha₁.symm.trans ha₂
  subst hm
  rfl

/-- Unconditional $20 \times 20 \times 20$ non-vacuity witness for
`exists_int_discreteWindingNumber_modelG0` with $t = 1$, $m = 4$, $\beta = 1/2$, three distinct
gap angles $\{0, \pi, 2\pi - 1/4\}$, and nontrivial sub-interval counts $\{0, 2\}$. -/
theorem nonvacuity_discreteWindingNumber_modelG0 :
    let L : PeriodicCubicLattice3 := ⟨20, 20, 20, by decide, by decide, by decide⟩
    let ht : (1 : ℝ) ≠ 0 := one_ne_zero
    let hm : (4 : ℝ) ∉ ({-3, -1, 1, 3} : Set ℝ) := by norm_num
    ∃ (E : LatticeVertex L.Lx L.Ly L.Lz → VertexEigenframe 2)
      (θ : LatticeVertex L.Lx L.Ly L.Lz → ℝ),
      (∀ v : LatticeVertex L.Lx L.Ly L.Lz,
        let k := latticeMomentum L.Lx L.Ly L.Lz v
        (E v).toMatrix = (polarUnitaryProj (modelG0 1 4 k.1 k.2.1 k.2.2)
          (isUnit_modelG0 (modelG0NormSq_pos ht hm k.1 k.2.1 k.2.2)) :
            Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ c : LatticeVertex L.Lx L.Ly L.Lz,
        θ c ∈ Set.Ico 0 (2 * Real.pi) \ smearedEigenvalueSet E (1 / 2) c) ∧
      (∃ c₁ c₂ c₃ : LatticeVertex L.Lx L.Ly L.Lz,
        θ c₁ ≠ θ c₂ ∧ θ c₂ ≠ θ c₃ ∧ θ c₁ ≠ θ c₃) ∧
      ∃ (hcount : EdgeSortedCountCompatible E θ),
        (∀ (e : LatticeEdge L.Lx L.Ly L.Lz) (j : Fin 3),
          sortedSubintervalLink (E e.2) (E (stepPos e.1 e.2))
            (θ (edgeCube e 0)) (θ (edgeCube e 1)) (θ (edgeCube e 2)) (θ (edgeCube e 3))
            j (hcount e j) ≠ 0) ∧
        (∀ (c : LatticeVertex L.Lx L.Ly L.Lz) (d : Fin 2 × Fin 2 × Fin 2),
          let k := latticeMomentum L.Lx L.Ly L.Lz (cubeCorner c d)
          HasThetaGap (polarUnitaryProj (modelG0 1 4 k.1 k.2.1 k.2.2)
            (isUnit_modelG0 (modelG0NormSq_pos ht hm k.1 k.2.1 k.2.2)) :
              Matrix (Fin 2) (Fin 2) ℂ) (θ c)) ∧
        ∃ n : ℤ, discreteWindingNumber E θ hcount = (n : ℝ) := by
  let L : PeriodicCubicLattice3 := ⟨20, 20, 20, by decide, by decide, by decide⟩
  have ht : (1 : ℝ) ≠ 0 := one_ne_zero
  have hm : (4 : ℝ) ∉ ({-3, -1, 1, 3} : Set ℝ) := by norm_num
  obtain ⟨E, hE⟩ := exists_vertexEigenframe_modelG0 L ht hm
  let θ : LatticeVertex L.Lx L.Ly L.Lz → ℝ := fun c ↦
    if c = (0, 0, 0) then Real.pi
    else if c = (1, 0, 0) then 2 * Real.pi - 1 / 4
    else 0
  have heig_arg (v : LatticeVertex L.Lx L.Ly L.Lz) (n : Fin 2) :
      5 * Real.pi / 4 < branchArg 0 ((E v).eigval n) ∧
        branchArg 0 ((E v).eigval n) < 7 * Real.pi / 4 := by
    obtain ⟨hu, heig⟩ := vertexEigenframe_col_eig (E v) n
    have hEv := hE v
    dsimp only at hEv
    rw [hEv] at heig
    have him := modelG0_one_four_eigvec_im_lt _ _ _ hu heig
    exact branchArg_zero_mem_Ioo_of_im_lt ((E v).eigval_norm_one n) him
  have hθ_val (c : LatticeVertex L.Lx L.Ly L.Lz) :
      θ c = 0 ∨ θ c = Real.pi ∨ θ c = 2 * Real.pi - 1 / 4 := by
    dsimp [θ]; split_ifs <;> tauto
  have hθ_mem (c : LatticeVertex L.Lx L.Ly L.Lz) :
      θ c ∈ Set.Ico 0 (2 * Real.pi) \ smearedEigenvalueSet E (1 / 2) c := by
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
    have hIco : θ c ∈ Set.Ico 0 (2 * Real.pi) := by
      rcases hθ_val c with h | h | h <;> rw [h] <;> constructor <;> linarith
    refine ⟨hIco, ?_⟩
    rw [mem_smearedEigenvalueSet_iff]
    rintro ⟨d, n, _, k, hk⟩
    have h18 : (1 / 2 : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 1 / 8 := by norm_num
    rw [h18] at hk
    obtain ⟨alo, ahi⟩ := heig_arg (cubeCorner c d) n
    set a := branchArg 0 ((E (cubeCorner c d)).eigval n)
    have hdist : 1 / 8 ≤ |θ c - a - 2 * Real.pi * k| := by
      rcases le_or_gt k (-1) with hk_neg | hk_gt
      · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast hk_neg
        rcases hθ_val c with h | h | h <;> rw [h]
        · have hge : 1 / 8 ≤ 0 - a - 2 * Real.pi * k := by nlinarith
          exact le_trans hge (le_abs_self _)
        · have hge : 1 / 8 ≤ Real.pi - a - 2 * Real.pi * k := by nlinarith
          exact le_trans hge (le_abs_self _)
        · have hge : 1 / 8 ≤ 2 * Real.pi - 1 / 4 - a - 2 * Real.pi * k := by nlinarith
          exact le_trans hge (le_abs_self _)
      · rcases le_or_gt 1 k with hk_pos | hk_lt
        · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
          rcases hθ_val c with h | h | h <;> rw [h]
          · have hle : 0 - a - 2 * Real.pi * k ≤ -(1 / 8) := by nlinarith
            exact le_trans (by linarith) (neg_le_abs _)
          · have hle : Real.pi - a - 2 * Real.pi * k ≤ -(1 / 8) := by nlinarith
            exact le_trans (by linarith) (neg_le_abs _)
          · have hle : 2 * Real.pi - 1 / 4 - a - 2 * Real.pi * k ≤ -(1 / 8) := by nlinarith
            exact le_trans (by linarith) (neg_le_abs _)
        · have hk0 : k = 0 := by omega
          subst hk0; simp only [Int.cast_zero, mul_zero, sub_zero]
          rcases hθ_val c with h | h | h <;> rw [h]
          · have hle : 0 - a ≤ -(1 / 8) := by linarith
            exact le_trans (by linarith) (neg_le_abs _)
          · have hle : Real.pi - a ≤ -(1 / 8) := by linarith
            exact le_trans (by linarith) (neg_le_abs _)
          · have hge : 1 / 8 ≤ 2 * Real.pi - 1 / 4 - a := by linarith
            exact le_trans hge (le_abs_self _)
    linarith
  have hsubCount_val (v : LatticeVertex L.Lx L.Ly L.Lz) {a b : ℝ} (hab : a ≤ b)
      (ha : a = 0 ∨ a = Real.pi ∨ a = 2 * Real.pi - 1 / 4)
      (hb : b = 0 ∨ b = Real.pi ∨ b = 2 * Real.pi - 1 / 4) :
      subCount (E v) a b = if a < 2 * Real.pi - 1 / 4 ∧ b = 2 * Real.pi - 1 / 4 then 2 else 0 := by
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    rw [← subCount_eq_card]
    by_cases hfull : a < 2 * Real.pi - 1 / 4 ∧ b = 2 * Real.pi - 1 / 4
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hfull)]
      have huniv : subIndices (E v) a b = Finset.univ := by
        ext n; simp only [mem_subIndices, Finset.mem_univ, iff_true,
          min_eq_left hab, max_eq_right hab]
        obtain ⟨alo, ahi⟩ := heig_arg v n
        rcases ha with rfl | rfl | ha'
        · exact ⟨by linarith, by rw [hfull.2]; linarith⟩
        · exact ⟨by linarith, by rw [hfull.2]; linarith⟩
        · exfalso; linarith [hfull.1]
      rw [huniv, Finset.card_fin]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hfull)]
      have hempty : subIndices (E v) a b = ∅ := by
        ext n; simp only [mem_subIndices, Finset.notMem_empty, iff_false,
          min_eq_left hab, max_eq_right hab, not_and, not_lt]
        intro hgt
        obtain ⟨alo, ahi⟩ := heig_arg v n
        rcases hb with rfl | rfl | rfl
        · linarith
        · linarith
        · have ha' : a = 2 * Real.pi - 1 / 4 := by
            rcases ha with rfl | rfl | rfl <;> exact absurd ⟨by linarith, rfl⟩ hfull
          linarith
      rw [hempty, Finset.card_empty]
  have hcount : EdgeSortedCountCompatible E θ := by
    intro e j
    set s := sortFourAngles (θ (edgeCube e 0)) (θ (edgeCube e 1))
      (θ (edgeCube e 2)) (θ (edgeCube e 3))
    have hmono := sortFourAngles_mono (θ (edgeCube e 0)) (θ (edgeCube e 1))
      (θ (edgeCube e 2)) (θ (edgeCube e 3)) (Fin.castSucc_le_succ j)
    obtain ⟨m0, hm0⟩ := sortFourAngles_mem_range (θ (edgeCube e 0)) (θ (edgeCube e 1))
      (θ (edgeCube e 2)) (θ (edgeCube e 3)) j.castSucc
    obtain ⟨m1, hm1⟩ := sortFourAngles_mem_range (θ (edgeCube e 0)) (θ (edgeCube e 1))
      (θ (edgeCube e 2)) (θ (edgeCube e 3)) j.succ
    have h0 : s j.castSucc = 0 ∨ s j.castSucc = Real.pi ∨
        s j.castSucc = 2 * Real.pi - 1 / 4 := by
      rw [show s j.castSucc = _ from hm0]; fin_cases m0 <;> exact hθ_val _
    have h1 : s j.succ = 0 ∨ s j.succ = Real.pi ∨ s j.succ = 2 * Real.pi - 1 / 4 := by
      rw [show s j.succ = _ from hm1]; fin_cases m1 <;> exact hθ_val _
    change subCount (E e.2) (s j.castSucc) (s j.succ) =
      subCount (E (stepPos e.1 e.2)) (s j.castSucc) (s j.succ)
    rw [hsubCount_val e.2 hmono h0 h1, hsubCount_val (stepPos e.1 e.2) hmono h0 h1]
  have hne : ∀ (e : LatticeEdge L.Lx L.Ly L.Lz) (j : Fin 3),
      sortedSubintervalLink (E e.2) (E (stepPos e.1 e.2))
        (θ (edgeCube e 0)) (θ (edgeCube e 1)) (θ (edgeCube e 2)) (θ (edgeCube e 3))
        j (hcount e j) ≠ 0 := by
    intro e j
    set s := sortFourAngles (θ (edgeCube e 0)) (θ (edgeCube e 1))
      (θ (edgeCube e 2)) (θ (edgeCube e 3))
    have hmono := sortFourAngles_mono (θ (edgeCube e 0)) (θ (edgeCube e 1))
      (θ (edgeCube e 2)) (θ (edgeCube e 3)) (Fin.castSucc_le_succ j)
    obtain ⟨m0, hm0⟩ := sortFourAngles_mem_range (θ (edgeCube e 0)) (θ (edgeCube e 1))
      (θ (edgeCube e 2)) (θ (edgeCube e 3)) j.castSucc
    obtain ⟨m1, hm1⟩ := sortFourAngles_mem_range (θ (edgeCube e 0)) (θ (edgeCube e 1))
      (θ (edgeCube e 2)) (θ (edgeCube e 3)) j.succ
    have h0 : s j.castSucc = 0 ∨ s j.castSucc = Real.pi ∨
        s j.castSucc = 2 * Real.pi - 1 / 4 := by
      rw [show s j.castSucc = _ from hm0]; fin_cases m0 <;> exact hθ_val _
    have h1 : s j.succ = 0 ∨ s j.succ = Real.pi ∨ s j.succ = 2 * Real.pi - 1 / 4 := by
      rw [show s j.succ = _ from hm1]; fin_cases m1 <;> exact hθ_val _
    rw [sortedSubintervalLink_def]
    by_cases hfull : s j.castSucc < 2 * Real.pi - 1 / 4 ∧ s j.succ = 2 * Real.pi - 1 / 4
    · have ha2 : subCount (E e.2) (s j.castSucc) (s j.succ) = 2 :=
        (hsubCount_val e.2 hmono h0 h1).trans (ite_eq_left_of_eq_true _ _ (eq_true hfull))
      have hb2 : subCount (E (stepPos e.1 e.2)) (s j.castSucc) (s j.succ) = 2 :=
        (hsubCount_val (stepPos e.1 e.2) hmono h0 h1).trans
          (ite_eq_left_of_eq_true _ _ (eq_true hfull))
      rw [overlapMatrix_det_congr _ _ _ _ rfl (hcount e j).symm ha2 hb2]
      exact det_overlapMatrix_ne_zero_of_eq_dim (E e.2) (E (stepPos e.1 e.2)) ha2 hb2
    · have ha0 : subCount (E e.2) (s j.castSucc) (s j.succ) = 0 :=
        (hsubCount_val e.2 hmono h0 h1).trans (ite_eq_right_of_eq_false _ _ (eq_false hfull))
      have hb0 : subCount (E (stepPos e.1 e.2)) (s j.castSucc) (s j.succ) = 0 :=
        (hsubCount_val (stepPos e.1 e.2) hmono h0 h1).trans
          (ite_eq_right_of_eq_false _ _ (eq_false hfull))
      rw [overlapMatrix_det_congr _ _ _ _ rfl (hcount e j).symm ha0 hb0, Matrix.det_isEmpty]
      exact one_ne_zero
  have h3θ : ∃ c₁ c₂ c₃ : LatticeVertex L.Lx L.Ly L.Lz,
      θ c₁ ≠ θ c₂ ∧ θ c₂ ≠ θ c₃ ∧ θ c₁ ≠ θ c₃ := by
    have h01 : ((0, 0, 0) : LatticeVertex L.Lx L.Ly L.Lz) ≠ (1, 0, 0) := by
      intro h
      have h1 : (0 : ℕ) = 1 := congrArg (fun p : LatticeVertex L.Lx L.Ly L.Lz ↦ p.1.val) h
      omega
    have h02 : ((0, 0, 0) : LatticeVertex L.Lx L.Ly L.Lz) ≠ (0, 1, 0) := by
      intro h
      have h1 : (0 : ℕ) = 1 := congrArg (fun p : LatticeVertex L.Lx L.Ly L.Lz ↦ p.2.1.val) h
      omega
    have h12 : ((1, 0, 0) : LatticeVertex L.Lx L.Ly L.Lz) ≠ (0, 1, 0) := by
      intro h
      have h1 : (1 : ℕ) = 0 := congrArg (fun p : LatticeVertex L.Lx L.Ly L.Lz ↦ p.1.val) h
      omega
    have hθ00 : θ (0, 0, 0) = Real.pi := by simp [θ]
    have hθ10 : θ (1, 0, 0) = 2 * Real.pi - 1 / 4 := by simp only [θ, h01.symm, ↓reduceIte]
    have hθ01 : θ (0, 1, 0) = 0 := by simp only [θ, h02.symm, h12.symm, ↓reduceIte]
    refine ⟨(0, 0, 0), (1, 0, 0), (0, 1, 0), ?_, ?_, ?_⟩
    · rw [hθ00, hθ10]; have hpi := Real.pi_gt_three; intro h; linarith
    · rw [hθ10, hθ01]; have hpi := Real.pi_gt_three; intro h; linarith
    · rw [hθ00, hθ01]; exact Real.pi_ne_zero
  obtain ⟨hgap, hquant⟩ := exists_int_discreteWindingNumber_modelG0 L ht hm E hE
    (by norm_num : (0 : ℝ) < 1 / 2) θ hθ_mem hcount hne
  exact ⟨E, θ, hE, hθ_mem, h3θ, hcount, hne, hgap, hquant⟩

private noncomputable def witnessU2Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.I, -Complex.I]

private lemma witnessU2Mat_mem_unitaryGroup : witnessU2Mat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessU2Mat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Complex.conj_I]

private noncomputable def witnessU2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨witnessU2Mat, witnessU2Mat_mem_unitaryGroup⟩

private noncomputable def witnessV6 : Matrix (Fin 6) (Fin 6) ℂ :=
  blockDiag3 0 0 witnessU2Mat

private lemma witnessV6_ne_zero : witnessV6 ≠ 0 := by
  intro h0
  have h44 := congrFun (congrFun h0 (equivFin6 (Sum.inr 0))) (equivFin6 (Sum.inr 0))
  simp [witnessV6, blockDiag3_def, witnessU2Mat] at h44

private lemma isUnit_witnessModelG1 (kx ky kz : ℝ) :
    IsUnit (modelG1 1 4 kx ky kz witnessU2 witnessV6) := by
  have hpos := modelG0NormSq_pos (t := 1) (m := 4) one_ne_zero (by norm_num) kx ky kz
  set r := modelG0NormSq 1 4 kx ky kz
  set g0 := modelG0 1 4 kx ky kz
  set g0inv : Matrix (Fin 2) (Fin 2) ℂ := ((r⁻¹ : ℝ) : ℂ) • g0ᴴ
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hg0L : g0inv * g0 = 1 := by
    rw [Matrix.smul_mul, conjTranspose_modelG0_mul_self, smul_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ hr, one_smul]
  have hg0R : g0 * g0inv = 1 := mul_eq_one_comm.mp hg0L
  have hIg0L : (-Complex.I • g0inv) * (Complex.I • g0) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hg0L, smul_smul]; simp
  have hIg0R : (Complex.I • g0) * (-Complex.I • g0inv) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hg0R, smul_smul]; simp
  have hUL : ((1 / 2 : ℝ) : ℂ) • star witnessU2Mat * ((2 : ℂ) • witnessU2Mat) = 1 := by
    have hU := Matrix.UnitaryGroup.star_mul_self witnessU2
    change star witnessU2Mat * witnessU2Mat = 1 at hU
    rw [Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul]; norm_num
  have hUR : ((2 : ℂ) • witnessU2Mat) * (((1 / 2 : ℝ) : ℂ) • star witnessU2Mat) = 1 := by
    have hU := Matrix.mem_unitaryGroup_iff.mp witnessU2.2
    change witnessU2Mat * star witnessU2Mat = 1 at hU
    rw [Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul]; norm_num
  have hG1 : modelG1 1 4 kx ky kz witnessU2 witnessV6 =
      blockDiag3 g0 (Complex.I • g0) ((2 : ℂ) • witnessU2Mat) := by
    ext i j
    simp only [modelG1_def, witnessV6, witnessU2, blockDiag3_def, Matrix.add_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases equivFin6.symm i with (i1 | i2) | i3 <;>
      rcases equivFin6.symm j with (j1 | j2) | j3 <;>
      simp [g0, two_smul]
  let invM := blockDiag3 g0inv (-Complex.I • g0inv) (((1 / 2 : ℝ) : ℂ) • star witnessU2Mat)
  have hL : invM * modelG1 1 4 kx ky kz witnessU2 witnessV6 = 1 := by
    rw [hG1, blockDiag3_mul, hg0L, hIg0L, hUL, blockDiag3_one]
  have hR : modelG1 1 4 kx ky kz witnessU2 witnessV6 * invM = 1 := by
    rw [hG1, blockDiag3_mul, hg0R, hIg0R, hUR, blockDiag3_one]
  exact ⟨⟨modelG1 1 4 kx ky kz witnessU2 witnessV6, invM, hR, hL⟩, rfl⟩

private lemma polarUnitaryProj_witnessModelG1 (kx ky kz : ℝ)
    (hunit : IsUnit (modelG1 1 4 kx ky kz witnessU2 witnessV6)) :
    (polarUnitaryProj (modelG1 1 4 kx ky kz witnessU2 witnessV6) hunit :
        Matrix (Fin 6) (Fin 6) ℂ) =
      blockDiag3
        (polarUnitaryProj (modelG0 1 4 kx ky kz)
          (isUnit_modelG0 (modelG0NormSq_pos (t := 1) (m := 4)
            one_ne_zero (by norm_num) kx ky kz)) :
            Matrix (Fin 2) (Fin 2) ℂ)
        (Complex.I • (polarUnitaryProj (modelG0 1 4 kx ky kz)
          (isUnit_modelG0 (modelG0NormSq_pos (t := 1) (m := 4)
            one_ne_zero (by norm_num) kx ky kz)) :
            Matrix (Fin 2) (Fin 2) ℂ))
        witnessU2Mat := by
  have hpos := modelG0NormSq_pos (t := 1) (m := 4) one_ne_zero (by norm_num) kx ky kz
  set r := modelG0NormSq 1 4 kx ky kz
  set s := Real.sqrt r
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hG1 : modelG1 1 4 kx ky kz witnessU2 witnessV6 =
      blockDiag3 (modelG0 1 4 kx ky kz) (Complex.I • modelG0 1 4 kx ky kz)
        ((2 : ℂ) • witnessU2Mat) := by
    ext i j
    simp only [modelG1_def, witnessV6, witnessU2, blockDiag3_def, Matrix.add_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases equivFin6.symm i with (i1 | i2) | i3 <;>
      rcases equivFin6.symm j with (j1 | j2) | j3 <;>
      simp [two_smul]
  set B := blockDiag3 ((s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ((s : ℂ) • 1) ((2 : ℂ) • 1)
  have hB_diag : B = Matrix.diagonal (fun i : Fin 6 ↦
      if (equivFin6.symm i).isLeft then (s : ℂ) else (2 : ℂ)) := by
    ext i j
    simp only [B, blockDiag3_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.diagonal_apply]
    rcases hi : equivFin6.symm i with (i1 | i2) | i3 <;>
      rcases hj : equivFin6.symm j with (j1 | j2) | j3 <;>
      simp only [Sum.isLeft_inl, Sum.isLeft_inr, ↓reduceIte, Bool.false_eq_true,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero,
        show i = j ↔ equivFin6.symm i = equivFin6.symm j from equivFin6.symm.injective.eq_iff.symm,
        hi, hj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
  have hB_nonneg : 0 ≤ B := by
    rw [hB_diag]
    refine (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_).nonneg
    split_ifs
    · exact_mod_cast hs_pos.le
    · norm_num
  have hB_sq : B * B =
      (modelG1 1 4 kx ky kz witnessU2 witnessV6)ᴴ * modelG1 1 4 kx ky kz witnessU2 witnessV6 := by
    rw [hG1, blockDiag3_conjTranspose, blockDiag3_mul, blockDiag3_mul]
    have h0 : (modelG0 1 4 kx ky kz)ᴴ * modelG0 1 4 kx ky kz =
        ((s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((s : ℂ) • 1) := by
      rw [conjTranspose_modelG0_mul_self, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
    have hI : (Complex.I • modelG0 1 4 kx ky kz)ᴴ * (Complex.I • modelG0 1 4 kx ky kz) =
        ((s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((s : ℂ) • 1) := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, h0, smul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      simp [Complex.conj_I]
    have hU : ((2 : ℂ) • witnessU2Mat)ᴴ * ((2 : ℂ) • witnessU2Mat) =
        ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((2 : ℂ) • 1) := by
      have hUu : witnessU2Matᴴ * witnessU2Mat = 1 := by
        rw [← Matrix.star_eq_conjTranspose]
        exact Matrix.UnitaryGroup.star_mul_self witnessU2
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hUu,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, smul_smul]
      norm_num
    rw [h0, hI, hU]
  have hP_eq : polarPositivePart (modelG1 1 4 kx ky kz witnessU2 witnessV6) hunit = B := by
    rw [polarPositivePart_def]
    exact CFC.sqrt_unique hB_sq hB_nonneg
  let Binv := blockDiag3 (((s⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (((s⁻¹ : ℝ) : ℂ) • 1) (((1 / 2 : ℝ) : ℂ) • 1)
  have hB_inv : B⁻¹ = Binv := by
    apply Matrix.inv_eq_right_inv
    rw [show B * Binv = blockDiag3 (((s : ℂ) • 1) * (((s⁻¹ : ℝ) : ℂ) • 1))
        (((s : ℂ) • 1) * (((s⁻¹ : ℝ) : ℂ) • 1)) (((2 : ℂ) • 1) * (((1 / 2 : ℝ) : ℂ) • 1))
      from blockDiag3_mul _ _ _ _ _ _]
    have hs1 : ((s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (((s⁻¹ : ℝ) : ℂ) • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Complex.ofReal_inv,
        mul_inv_cancel₀ hs_ne, one_smul]
    have h21 : ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (((1 / 2 : ℝ) : ℂ) • 1) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
    rw [hs1, h21, blockDiag3_one]
  rw [polarUnitaryProj_coe, hP_eq, hB_inv, hG1, blockDiag3_mul, polarUnitaryProj_modelG0 hpos]
  congr 1
  · rw [Matrix.mul_smul, Matrix.mul_one, Complex.ofReal_inv]
  · rw [Matrix.mul_smul, Matrix.mul_one, Complex.ofReal_inv, smul_comm]
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]; norm_num

private lemma witnessModelG1_eigvec_classify (kx ky kz : ℝ) {u : Fin 6 → ℂ}
    (hu : ∑ i : Fin 6, star (u i) * u i = 1) {lam : ℂ}
    (hnorm : ‖lam‖ = 1)
    (heig :
      (polarUnitaryProj (modelG1 1 4 kx ky kz witnessU2 witnessV6)
        (isUnit_witnessModelG1 kx ky kz) : Matrix (Fin 6) (Fin 6) ℂ) *ᵥ u = lam • u) :
    (branchArg 0 lam ∈ Set.Ioo (5 * Real.pi / 4) (7 * Real.pi / 4) ∨
      branchArg 0 lam < Real.pi / 4 ∨ 7 * Real.pi / 4 < branchArg 0 lam ∨
      branchArg 0 lam = Real.pi / 2 ∨ branchArg 0 lam = 3 * Real.pi / 2) ∧
    (3 * Real.pi / 8 < branchArg 0 lam ∧ branchArg 0 lam < 9 * Real.pi / 8 →
      lam = Complex.I ∧ (∀ i : Fin 6, i ≠ equivFin6 (Sum.inr 0) → u i = 0)) := by
  have hU := polarUnitaryProj_witnessModelG1 kx ky kz (isUnit_witnessModelG1 kx ky kz)
  rw [hU] at heig
  set U₀ := (polarUnitaryProj (modelG0 1 4 kx ky kz)
    (isUnit_modelG0 (modelG0NormSq_pos one_ne_zero (by norm_num) kx ky kz)) :
      Matrix (Fin 2) (Fin 2) ℂ)
  let x : Fin 2 → ℂ := fun i ↦ u (equivFin6 (Sum.inl (Sum.inl i)))
  let y : Fin 2 → ℂ := fun i ↦ u (equivFin6 (Sum.inl (Sum.inr i)))
  let z : Fin 2 → ℂ := fun i ↦ u (equivFin6 (Sum.inr i))
  have hx_eig : U₀ *ᵥ x = lam • x := by
    ext i
    have hrow := congrFun heig (equivFin6 (Sum.inl (Sum.inl i)))
    simp only [blockDiag3_def, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, Pi.smul_apply, smul_eq_mul] at hrow ⊢
    rw [← equivFin6.sum_comp] at hrow
    simpa [x, Fintype.sum_sum_type, Equiv.symm_apply_apply] using hrow
  have hy_eig : U₀ *ᵥ y = (-Complex.I * lam) • y := by
    ext i
    have hrow := congrFun heig (equivFin6 (Sum.inl (Sum.inr i)))
    simp only [blockDiag3_def, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, Pi.smul_apply, smul_eq_mul] at hrow ⊢
    rw [← equivFin6.sum_comp] at hrow
    have hrow' : Complex.I * ∑ k : Fin 2, U₀ i k * y k = lam * y i := by
      rw [Finset.mul_sum]
      simpa [y, Fintype.sum_sum_type, Equiv.symm_apply_apply, mul_assoc] using hrow
    have hmul := congr_arg (fun c : ℂ ↦ -Complex.I * c) hrow'
    simp only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at hmul
    simpa [mul_assoc] using hmul
  have hz0_eig : Complex.I * z 0 = lam * z 0 := by
    have hrow := congrFun heig (equivFin6 (Sum.inr 0))
    simp only [blockDiag3_def, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, Pi.smul_apply, smul_eq_mul] at hrow
    rw [← equivFin6.sum_comp] at hrow
    simpa [z, witnessU2Mat, Fintype.sum_sum_type, Fin.sum_univ_two, Equiv.symm_apply_apply]
      using hrow
  have hz1_eig : -Complex.I * z 1 = lam * z 1 := by
    have hrow := congrFun heig (equivFin6 (Sum.inr 1))
    simp only [blockDiag3_def, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
      Matrix.submatrix_apply, Pi.smul_apply, smul_eq_mul] at hrow
    rw [← equivFin6.sum_comp] at hrow
    simpa [z, witnessU2Mat, Fintype.sum_sum_type, Fin.sum_univ_two, Equiv.symm_apply_apply]
      using hrow
  have hx_im : x ≠ 0 → 5 * Real.pi / 4 < branchArg 0 lam ∧ branchArg 0 lam < 7 * Real.pi / 4 := by
    intro hx0
    set sx : ℝ := ∑ i : Fin 2, (star (x i) * x i).re
    have hsx_pos : 0 < sx := by
      have hne : ∃ i, x i ≠ 0 := by
        by_contra h; apply hx0; funext i; push Not at h; exact h i
      obtain ⟨i₀, hi₀⟩ := hne
      have hterm : ∀ i : Fin 2, 0 ≤ (star (x i) * x i).re := fun i ↦ by
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          neg_mul, sub_neg_eq_add]
        exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      have hi₀_pos : 0 < (star (x i₀) * x i₀).re := by
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          neg_mul, sub_neg_eq_add]
        have := Complex.normSq_pos.mpr hi₀
        simpa [Complex.normSq_apply, sq] using this
      exact Finset.sum_pos' (fun i _ ↦ hterm i) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
    have hsum_x : ∑ i : Fin 2, star (x i) * x i = (sx : ℂ) := by
      have him : (∑ i : Fin 2, star (x i) * x i).im = 0 := by
        simp [Complex.mul_im]; ring
      exact Complex.ext (by simp [sx]) him
    let r := Real.sqrt sx
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsx_pos
    let x' : Fin 2 → ℂ := ((r⁻¹ : ℝ) : ℂ) • x
    have hx'_unit : ∑ i : Fin 2, star (x' i) * x' i = 1 := by
      calc ∑ i : Fin 2, star (x' i) * x' i
          = (((r⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) * ∑ i : Fin 2, star (x i) * x i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [x']; ring
        _ = (((r⁻¹ ^ 2 * sx : ℝ) : ℂ)) := by rw [hsum_x]; push_cast; ring
        _ = 1 := by
            rw [inv_pow, inv_mul_eq_div, Real.sq_sqrt hsx_pos.le, div_self hsx_pos.ne',
              Complex.ofReal_one]
    have hx'_eig : U₀ *ᵥ x' = lam • x' := by
      rw [Matrix.mulVec_smul, hx_eig, smul_comm]
    exact branchArg_zero_mem_Ioo_of_im_lt hnorm
      (modelG0_one_four_eigvec_im_lt kx ky kz hx'_unit hx'_eig)
  have hy_re : y ≠ 0 → branchArg 0 lam < Real.pi / 4 ∨ 7 * Real.pi / 4 < branchArg 0 lam := by
    intro hy0
    set sy : ℝ := ∑ i : Fin 2, (star (y i) * y i).re
    have hsy_pos : 0 < sy := by
      have hne : ∃ i, y i ≠ 0 := by
        by_contra h; apply hy0; funext i; push Not at h; exact h i
      obtain ⟨i₀, hi₀⟩ := hne
      have hterm : ∀ i : Fin 2, 0 ≤ (star (y i) * y i).re := fun i ↦ by
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          neg_mul, sub_neg_eq_add]
        exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      have hi₀_pos : 0 < (star (y i₀) * y i₀).re := by
        simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          neg_mul, sub_neg_eq_add]
        have := Complex.normSq_pos.mpr hi₀
        simpa [Complex.normSq_apply, sq] using this
      exact Finset.sum_pos' (fun i _ ↦ hterm i) ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
    have hsum_y : ∑ i : Fin 2, star (y i) * y i = (sy : ℂ) := by
      have him : (∑ i : Fin 2, star (y i) * y i).im = 0 := by
        simp [Complex.mul_im]; ring
      exact Complex.ext (by simp [sy]) him
    let r := Real.sqrt sy
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsy_pos
    let y' : Fin 2 → ℂ := ((r⁻¹ : ℝ) : ℂ) • y
    have hy'_unit : ∑ i : Fin 2, star (y' i) * y' i = 1 := by
      calc ∑ i : Fin 2, star (y' i) * y' i
          = (((r⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) * ∑ i : Fin 2, star (y i) * y i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [y']; ring
        _ = (((r⁻¹ ^ 2 * sy : ℝ) : ℂ)) := by rw [hsum_y]; push_cast; ring
        _ = 1 := by
            rw [inv_pow, inv_mul_eq_div, Real.sq_sqrt hsy_pos.le, div_self hsy_pos.ne',
              Complex.ofReal_one]
    have hy'_eig : U₀ *ᵥ y' = (-Complex.I * lam) • y' := by
      rw [Matrix.mulVec_smul, hy_eig, smul_comm]
    have him := modelG0_one_four_eigvec_im_lt kx ky kz hy'_unit hy'_eig
    have hre : Real.sqrt 2 / 2 < lam.re := by
      have him_eq : (-Complex.I * lam).im = -lam.re := by simp
      linarith
    exact branchArg_zero_mem_of_re_gt hnorm hre
  have hpi2 : branchArg 0 Complex.I = Real.pi / 2 := by
    have h : Complex.I = Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
      rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_pi_div_two_mul_I]
    rw [h]
    exact branchArg_zero_eq_exp_I_mul (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h3pi2 : branchArg 0 (-Complex.I) = 3 * Real.pi / 2 := by
    have h : -Complex.I = Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) := by
      have hs : Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ) =
          (Real.pi : ℂ) * Complex.I + (Real.pi / 2 : ℂ) * Complex.I := by push_cast; ring
      rw [hs, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
    rw [h]
    exact branchArg_zero_eq_exp_I_mul (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hne_all : x ≠ 0 ∨ y ≠ 0 ∨ z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨hx0, hy0, hz0, hz1⟩
    have hsum0 : ∑ i : Fin 6, star (u i) * u i = 0 := by
      rw [← equivFin6.sum_comp]
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two]
      have hx' : ∀ i : Fin 2, x i = 0 := congrFun hx0
      have hy' : ∀ i : Fin 2, y i = 0 := congrFun hy0
      simp only [x, y, z] at hx' hy' hz0 hz1
      simp [hx' 0, hx' 1, hy' 0, hy' 1, hz0, hz1]
    rw [hu] at hsum0
    exact one_ne_zero hsum0
  constructor
  · rcases hne_all with hx0 | hy0 | hz0 | hz1
    · exact Or.inl (hx_im hx0)
    · exact Or.inr (by rcases hy_re hy0 with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)])
    · have hlam : lam = Complex.I := mul_right_cancel₀ hz0 hz0_eig.symm
      rw [hlam, hpi2]; tauto
    · have hlam : lam = -Complex.I := mul_right_cancel₀ hz1 hz1_eig.symm
      rw [hlam, h3pi2]; tauto
  · intro hband
    have hx0 : x = 0 := by
      by_contra hne
      obtain ⟨hlo, _⟩ := hx_im hne
      linarith [hband.2]
    have hy0 : y = 0 := by
      by_contra hne
      rcases hy_re hne with hlt | hgt <;> linarith [hband.1, hband.2, Real.pi_pos]
    have hz1 : z 1 = 0 := by
      by_contra hne
      have hlam : lam = -Complex.I := mul_right_cancel₀ hne hz1_eig.symm
      rw [hlam, h3pi2] at hband
      linarith [hband.2, Real.pi_pos]
    have hz0 : z 0 ≠ 0 := by
      intro hz0_eq
      rcases hne_all with h | h | h | h <;> contradiction
    have hlam : lam = Complex.I := mul_right_cancel₀ hz0 hz0_eig.symm
    refine ⟨hlam, fun i hi ↦ ?_⟩
    rcases hk : equivFin6.symm i with (i1 | i2) | i3
    · have := congrFun hx0 i1
      simpa [x, ← hk] using this
    · have := congrFun hy0 i2
      simpa [y, ← hk] using this
    · fin_cases i3
      · exfalso; exact hi (equivFin6.symm_apply_eq.mp hk)
      · have hi1 : i = equivFin6 (Sum.inr 1) := equivFin6.symm_apply_eq.mp hk
        rw [hi1]; exact hz1

private lemma witnessModelG1_gap_dist {θ a : ℝ} (k : ℤ)
    (hθ : θ = 3 * Real.pi / 8 ∨ θ = 3 * Real.pi / 4 ∨ θ = 9 * Real.pi / 8)
    (haI : a ∈ Set.Ico 0 (2 * Real.pi))
    (hca : a ∈ Set.Ioo (5 * Real.pi / 4) (7 * Real.pi / 4) ∨
      a < Real.pi / 4 ∨ 7 * Real.pi / 4 < a ∨ a = Real.pi / 2 ∨ a = 3 * Real.pi / 2) :
    1 / 24 ≤ |θ - a - 2 * Real.pi * k| := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  rcases le_or_gt k (-1) with hk_neg | hk_gt
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast hk_neg
    have hge : 1 / 24 ≤ θ - a - 2 * Real.pi * k := by
      rcases hθ with rfl | rfl | rfl <;> nlinarith [haI.2]
    exact le_trans hge (le_abs_self _)
  · rcases le_or_gt 1 k with hk_pos | hk_lt
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
      have hle : θ - a - 2 * Real.pi * k ≤ -(1 / 24) := by
        rcases hθ with rfl | rfl | rfl <;> nlinarith [haI.1]
      exact le_trans (by linarith) (neg_le_abs _)
    · have hk0 : k = 0 := by omega
      subst hk0; simp only [Int.cast_zero, mul_zero, sub_zero]
      rcases hca with ⟨hlo, hhi⟩ | hlt | hgt | heq1 | heq2
      · have hle : θ - a ≤ -(1 / 24) := by rcases hθ with rfl | rfl | rfl <;> linarith
        exact le_trans (by linarith) (neg_le_abs _)
      · have hge : 1 / 24 ≤ θ - a := by rcases hθ with rfl | rfl | rfl <;> linarith
        exact le_trans hge (le_abs_self _)
      · have hle : θ - a ≤ -(1 / 24) := by rcases hθ with rfl | rfl | rfl <;> linarith
        exact le_trans (by linarith) (neg_le_abs _)
      · rcases hθ with rfl | rfl | rfl
        · exact le_trans (by linarith) (neg_le_abs _)
        · exact le_trans (by linarith) (le_abs_self _)
        · exact le_trans (by linarith) (le_abs_self _)
      · have hle : θ - a ≤ -(1 / 24) := by rcases hθ with rfl | rfl | rfl <;> linarith
        exact le_trans (by linarith) (neg_le_abs _)

/-- Unconditional $20 \times 20 \times 20$ non-vacuity witness for
`exists_int_discreteWindingNumber_modelG1` with $t = 1$, $m = 4$, $U = \mathrm{diag}(i, -i)$,
nontrivial perturbation $V = 0 \oplus 0 \oplus U \ne 0$, $\beta = 1/2$, three distinct gap angles
$\{3\pi/8, 3\pi/4, 9\pi/8\}$, and nontrivial sub-interval counts $\{0, 1\}$. -/
theorem nonvacuity_discreteWindingNumber_modelG1 :
    let L : PeriodicCubicLattice3 := ⟨20, 20, 20, by decide, by decide, by decide⟩
    ∃ (U : Matrix.unitaryGroup (Fin 2) ℂ) (V : Matrix (Fin 6) (Fin 6) ℂ)
      (hunit : ∀ v : LatticeVertex L.Lx L.Ly L.Lz,
        let k := latticeMomentum L.Lx L.Ly L.Lz v
        IsUnit (modelG1 1 4 k.1 k.2.1 k.2.2 U V))
      (E : LatticeVertex L.Lx L.Ly L.Lz → VertexEigenframe 6)
      (θ : LatticeVertex L.Lx L.Ly L.Lz → ℝ),
      V ≠ 0 ∧
      (∀ v : LatticeVertex L.Lx L.Ly L.Lz,
        let k := latticeMomentum L.Lx L.Ly L.Lz v
        (E v).toMatrix = (polarUnitaryProj (modelG1 1 4 k.1 k.2.1 k.2.2 U V)
          (hunit v) : Matrix (Fin 6) (Fin 6) ℂ)) ∧
      (∀ c : LatticeVertex L.Lx L.Ly L.Lz,
        θ c ∈ Set.Ico 0 (2 * Real.pi) \ smearedEigenvalueSet E (1 / 2) c) ∧
      (∃ c₁ c₂ c₃ : LatticeVertex L.Lx L.Ly L.Lz,
        θ c₁ ≠ θ c₂ ∧ θ c₂ ≠ θ c₃ ∧ θ c₁ ≠ θ c₃) ∧
      ∃ (hcount : EdgeSortedCountCompatible E θ),
        (∀ (e : LatticeEdge L.Lx L.Ly L.Lz) (j : Fin 3),
          sortedSubintervalLink (E e.2) (E (stepPos e.1 e.2))
            (θ (edgeCube e 0)) (θ (edgeCube e 1)) (θ (edgeCube e 2)) (θ (edgeCube e 3))
            j (hcount e j) ≠ 0) ∧
        (∀ (c : LatticeVertex L.Lx L.Ly L.Lz) (d : Fin 2 × Fin 2 × Fin 2),
          let k := latticeMomentum L.Lx L.Ly L.Lz (cubeCorner c d)
          HasThetaGap (polarUnitaryProj (modelG1 1 4 k.1 k.2.1 k.2.2 U V)
            (hunit (cubeCorner c d)) : Matrix (Fin 6) (Fin 6) ℂ) (θ c)) ∧
        ∃ n : ℤ, discreteWindingNumber E θ hcount = (n : ℝ) := by
  let L : PeriodicCubicLattice3 := ⟨20, 20, 20, by decide, by decide, by decide⟩
  let hunit : ∀ v : LatticeVertex L.Lx L.Ly L.Lz,
      let k := latticeMomentum L.Lx L.Ly L.Lz v
      IsUnit (modelG1 1 4 k.1 k.2.1 k.2.2 witnessU2 witnessV6) :=
    fun v ↦ isUnit_witnessModelG1 _ _ _
  obtain ⟨E, hE⟩ := exists_vertexEigenframe_modelG1 L 1 4 witnessU2 witnessV6 hunit
  let θ : LatticeVertex L.Lx L.Ly L.Lz → ℝ := fun c ↦
    if c = (0, 0, 0) then 3 * Real.pi / 4
    else if c = (1, 0, 0) then 9 * Real.pi / 8
    else 3 * Real.pi / 8
  have hθ_val (c : LatticeVertex L.Lx L.Ly L.Lz) :
      θ c = 3 * Real.pi / 8 ∨ θ c = 3 * Real.pi / 4 ∨ θ c = 9 * Real.pi / 8 := by
    dsimp [θ]; split_ifs <;> tauto
  have hclass (v : LatticeVertex L.Lx L.Ly L.Lz) (n : Fin 6) :
      (branchArg 0 ((E v).eigval n) ∈ Set.Ioo (5 * Real.pi / 4) (7 * Real.pi / 4) ∨
        branchArg 0 ((E v).eigval n) < Real.pi / 4 ∨
        7 * Real.pi / 4 < branchArg 0 ((E v).eigval n) ∨
        branchArg 0 ((E v).eigval n) = Real.pi / 2 ∨
        branchArg 0 ((E v).eigval n) = 3 * Real.pi / 2) ∧
      (3 * Real.pi / 8 < branchArg 0 ((E v).eigval n) ∧
        branchArg 0 ((E v).eigval n) < 9 * Real.pi / 8 →
        (E v).eigval n = Complex.I ∧
          (∀ i : Fin 6, i ≠ equivFin6 (Sum.inr 0) →
            ((E v).eigvec : Matrix (Fin 6) (Fin 6) ℂ) i n = 0)) := by
    obtain ⟨hu, heig⟩ := vertexEigenframe_col_eig (E v) n
    have hEv := hE v
    dsimp only at hEv
    rw [hEv] at heig
    exact witnessModelG1_eigvec_classify _ _ _ hu ((E v).eigval_norm_one n) heig
  have hθ_mem (c : LatticeVertex L.Lx L.Ly L.Lz) :
      θ c ∈ Set.Ico 0 (2 * Real.pi) \ smearedEigenvalueSet E (1 / 2) c := by
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hIco : θ c ∈ Set.Ico 0 (2 * Real.pi) := by
      rcases hθ_val c with h | h | h <;> rw [h] <;> constructor <;> linarith
    refine ⟨hIco, ?_⟩
    rw [mem_smearedEigenvalueSet_iff]
    rintro ⟨d, n, _, k, hk⟩
    have h112 : (1 / 2 : ℝ) / (2 * ((6 : ℕ) : ℝ)) = 1 / 24 := by norm_num
    rw [h112] at hk
    set a := branchArg 0 ((E (cubeCorner c d)).eigval n)
    have haI := branchArg_zero_mem_Ico ((E (cubeCorner c d)).eigval n)
    have hca := (hclass (cubeCorner c d) n).1
    have hdist : 1 / 24 ≤ |θ c - a - 2 * Real.pi * k| :=
      witnessModelG1_gap_dist k (hθ_val c) haI hca
    linarith
  have hexists_eigI (v : LatticeVertex L.Lx L.Ly L.Lz) :
      ∃! n : Fin 6, 3 * Real.pi / 8 < branchArg 0 ((E v).eigval n) ∧
        branchArg 0 ((E v).eigval n) < 9 * Real.pi / 8 := by
    let idx4 : Fin 6 := equivFin6 (Sum.inr 0)
    have hnorm1 :
        ∑ n : Fin 6, star (((E v).eigvec : Matrix (Fin 6) (Fin 6) ℂ) idx4 n) *
          ((E v).eigvec : Matrix (Fin 6) (Fin 6) ℂ) idx4 n = 1 := by
      have hU := Matrix.mem_unitaryGroup_iff.mp (E v).eigvec.2
      have hrow := congrFun (congrFun hU idx4) idx4
      simpa [Matrix.mul_apply, Matrix.star_apply, mul_comm] using hrow
    have hex : ∃ n : Fin 6, ((E v).eigvec : Matrix (Fin 6) (Fin 6) ℂ) idx4 n ≠ 0 := by
      by_contra hnot
      push Not at hnot
      have h0 : ∑ n : Fin 6, star (((E v).eigvec : Matrix (Fin 6) (Fin 6) ℂ) idx4 n) *
          ((E v).eigvec : Matrix (Fin 6) (Fin 6) ℂ) idx4 n = 0 := by
        simp [hnot]
      rw [hnorm1] at h0; exact one_ne_zero h0
    obtain ⟨n₀, hn₀⟩ := hex
    have hn₀_eig : (E v).eigval n₀ = Complex.I := by
      let k := latticeMomentum L.Lx L.Ly L.Lz v
      have hM : (E v).toMatrix =
          blockDiag3 (polarUnitaryProj (modelG0 1 4 k.1 k.2.1 k.2.2)
            (isUnit_modelG0 (modelG0NormSq_pos (t := 1) (m := 4)
              one_ne_zero (by norm_num) k.1 k.2.1 k.2.2)) :
              Matrix (Fin 2) (Fin 2) ℂ)
            (Complex.I • (polarUnitaryProj (modelG0 1 4 k.1 k.2.1 k.2.2)
              (isUnit_modelG0 (modelG0NormSq_pos (t := 1) (m := 4)
                one_ne_zero (by norm_num) k.1 k.2.1 k.2.2)) :
                Matrix (Fin 2) (Fin 2) ℂ))
            witnessU2Mat := by
        have h1 := hE v; dsimp only at h1
        rw [h1]
        exact polarUnitaryProj_witnessModelG1 k.1 k.2.1 k.2.2 (hunit v)
      have hrow_E :
          ((E v).toMatrix * (E v).eigvec) idx4 n₀ =
            (E v).eigval n₀ * ((E v).eigvec : Matrix (Fin 6) (Fin 6) ℂ) idx4 n₀ := by
        have hmul : (E v).toMatrix * ((E v).eigvec : Matrix (Fin 6) (Fin 6) ℂ) =
            ((E v).eigvec : Matrix (Fin 6) (Fin 6) ℂ) * Matrix.diagonal (E v).eigval := by
          rw [VertexEigenframe.toMatrix_def, Matrix.mul_assoc,
            Matrix.UnitaryGroup.star_mul_self (E v).eigvec, Matrix.mul_one]
        simpa [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm] using
          congrFun (congrFun hmul idx4) n₀
      have hrow_M :
          ((E v).toMatrix * (E v).eigvec) idx4 n₀ =
            Complex.I * ((E v).eigvec : Matrix (Fin 6) (Fin 6) ℂ) idx4 n₀ := by
        rw [hM, Matrix.mul_apply, ← equivFin6.sum_comp]
        simp [idx4, blockDiag3_def, witnessU2Mat, Fintype.sum_sum_type, Fin.sum_univ_two]
      exact mul_right_cancel₀ hn₀ (hrow_E.symm.trans hrow_M)
    have hpi2 : branchArg 0 Complex.I = Real.pi / 2 := by
      have h : Complex.I = Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
        rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_pi_div_two_mul_I]
      rw [h]
      exact branchArg_zero_eq_exp_I_mul (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    refine ⟨n₀, ⟨by rw [hn₀_eig, hpi2]; linarith [Real.pi_pos],
        by rw [hn₀_eig, hpi2]; linarith [Real.pi_pos]⟩, fun n hn ↦ ?_⟩
    by_contra hne
    have h0 := (hclass v n).2 hn
    have h0' := (hclass v n₀).2 ⟨by rw [hn₀_eig, hpi2]; linarith [Real.pi_pos],
      by rw [hn₀_eig, hpi2]; linarith [Real.pi_pos]⟩
    have hstar := Matrix.UnitaryGroup.star_mul_self (E v).eigvec
    have hdot := congrFun (congrFun hstar n) n₀
    have hzero : ((star ((E v).eigvec : Matrix (Fin 6) (Fin 6) ℂ) *
        ((E v).eigvec : Matrix (Fin 6) (Fin 6) ℂ)) n n₀) = 0 := by
      rw [hdot]; simp [hne]
    rw [Matrix.mul_apply, Finset.sum_eq_single idx4] at hzero
    · have hu1 := (vertexEigenframe_col_eig (E v) n).1
      rw [Finset.sum_eq_single idx4] at hu1
      · have hn_ne : ((E v).eigvec : Matrix (Fin 6) (Fin 6) ℂ) idx4 n ≠ 0 := by
          intro heq; simp [heq] at hu1
        simp only [Matrix.star_apply] at hzero
        exact absurd (mul_eq_zero.mp hzero) (by push Not; exact ⟨star_ne_zero.mpr hn_ne, hn₀⟩)
      · intro j _ hj; simp [h0.2 j hj]
      · intro h; exact absurd (Finset.mem_univ idx4) h
    · intro j _ hj; simp [Matrix.star_apply, h0.2 j hj]
    · intro h; exact absurd (Finset.mem_univ idx4) h
  have hsubCount_val (v : LatticeVertex L.Lx L.Ly L.Lz) {a b : ℝ} (hab : a ≤ b)
      (ha : a = 3 * Real.pi / 8 ∨ a = 3 * Real.pi / 4 ∨ a = 9 * Real.pi / 8)
      (hb : b = 3 * Real.pi / 8 ∨ b = 3 * Real.pi / 4 ∨ b = 9 * Real.pi / 8) :
      subCount (E v) a b = if a = 3 * Real.pi / 8 ∧ 3 * Real.pi / 4 ≤ b then 1 else 0 := by
    rw [← subCount_eq_card]
    obtain ⟨n₀, hn₀, huniq⟩ := hexists_eigI v
    have hn₀_eq := (hclass v n₀).2 hn₀
    have hpi2 : branchArg 0 ((E v).eigval n₀) = Real.pi / 2 := by
      have h : Complex.I = Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
        rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_pi_div_two_mul_I]
      rw [hn₀_eq.1, h]
      exact branchArg_zero_eq_exp_I_mul (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    by_cases hhit : a = 3 * Real.pi / 8 ∧ 3 * Real.pi / 4 ≤ b
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hhit)]
      have hsing : subIndices (E v) a b = {n₀} := by
        ext n; simp only [mem_subIndices, min_eq_left hab, max_eq_right hab, Finset.mem_singleton]
        constructor
        · intro hmem
          have hband : 3 * Real.pi / 8 < branchArg 0 ((E v).eigval n) ∧
              branchArg 0 ((E v).eigval n) < 9 * Real.pi / 8 := by
            rcases hb with rfl | rfl | rfl <;>
              exact ⟨by linarith [hmem.1, hhit.1], by linarith [hmem.2, Real.pi_pos]⟩
          exact huniq n hband
        · rintro rfl
          rw [hpi2, hhit.1]
          exact ⟨by linarith [Real.pi_pos], by linarith [hhit.2, Real.pi_pos]⟩
      rw [hsing, Finset.card_singleton]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hhit)]
      have hempty : subIndices (E v) a b = ∅ := by
        ext n; simp only [mem_subIndices, min_eq_left hab, max_eq_right hab, Finset.notMem_empty,
          iff_false, not_and, not_lt]
        intro hgt
        have hband : 3 * Real.pi / 8 < branchArg 0 ((E v).eigval n) := by
          rcases ha with rfl | rfl | rfl <;> linarith [Real.pi_pos]
        have hca := (hclass v n).1
        rcases hca with ⟨hlo, hhi⟩ | hlt | hgt' | heq1 | heq2
        · rcases hb with rfl | rfl | rfl <;> linarith [Real.pi_pos]
        · exfalso; linarith [Real.pi_pos]
        · rcases hb with rfl | rfl | rfl <;> linarith [Real.pi_pos]
        · rw [heq1]
          rcases hb with rfl | rfl | rfl
          · linarith [Real.pi_pos]
          · exfalso; apply hhit
            rcases ha with rfl | rfl | rfl
            · exact ⟨rfl, le_rfl⟩
            · linarith [Real.pi_pos]
            · linarith [Real.pi_pos]
          · exfalso; apply hhit
            rcases ha with rfl | rfl | rfl
            · exact ⟨rfl, by linarith [Real.pi_pos]⟩
            · linarith [Real.pi_pos]
            · linarith [Real.pi_pos]
        · rcases hb with rfl | rfl | rfl <;> linarith [Real.pi_pos]
      rw [hempty, Finset.card_empty]
  have hcount : EdgeSortedCountCompatible E θ := by
    intro e j
    set s := sortFourAngles (θ (edgeCube e 0)) (θ (edgeCube e 1))
      (θ (edgeCube e 2)) (θ (edgeCube e 3))
    have hmono := sortFourAngles_mono (θ (edgeCube e 0)) (θ (edgeCube e 1))
      (θ (edgeCube e 2)) (θ (edgeCube e 3)) (Fin.castSucc_le_succ j)
    obtain ⟨m0, hm0⟩ := sortFourAngles_mem_range (θ (edgeCube e 0)) (θ (edgeCube e 1))
      (θ (edgeCube e 2)) (θ (edgeCube e 3)) j.castSucc
    obtain ⟨m1, hm1⟩ := sortFourAngles_mem_range (θ (edgeCube e 0)) (θ (edgeCube e 1))
      (θ (edgeCube e 2)) (θ (edgeCube e 3)) j.succ
    have h0 : s j.castSucc = 3 * Real.pi / 8 ∨ s j.castSucc = 3 * Real.pi / 4 ∨
        s j.castSucc = 9 * Real.pi / 8 := by
      rw [show s j.castSucc = _ from hm0]; fin_cases m0 <;> exact hθ_val _
    have h1 : s j.succ = 3 * Real.pi / 8 ∨ s j.succ = 3 * Real.pi / 4 ∨
        s j.succ = 9 * Real.pi / 8 := by
      rw [show s j.succ = _ from hm1]; fin_cases m1 <;> exact hθ_val _
    change subCount (E e.2) (s j.castSucc) (s j.succ) =
      subCount (E (stepPos e.1 e.2)) (s j.castSucc) (s j.succ)
    rw [hsubCount_val e.2 hmono h0 h1, hsubCount_val (stepPos e.1 e.2) hmono h0 h1]
  have hne : ∀ (e : LatticeEdge L.Lx L.Ly L.Lz) (j : Fin 3),
      sortedSubintervalLink (E e.2) (E (stepPos e.1 e.2))
        (θ (edgeCube e 0)) (θ (edgeCube e 1)) (θ (edgeCube e 2)) (θ (edgeCube e 3))
        j (hcount e j) ≠ 0 := by
    intro e j
    set s := sortFourAngles (θ (edgeCube e 0)) (θ (edgeCube e 1))
      (θ (edgeCube e 2)) (θ (edgeCube e 3))
    have hmono := sortFourAngles_mono (θ (edgeCube e 0)) (θ (edgeCube e 1))
      (θ (edgeCube e 2)) (θ (edgeCube e 3)) (Fin.castSucc_le_succ j)
    obtain ⟨m0, hm0⟩ := sortFourAngles_mem_range (θ (edgeCube e 0)) (θ (edgeCube e 1))
      (θ (edgeCube e 2)) (θ (edgeCube e 3)) j.castSucc
    obtain ⟨m1, hm1⟩ := sortFourAngles_mem_range (θ (edgeCube e 0)) (θ (edgeCube e 1))
      (θ (edgeCube e 2)) (θ (edgeCube e 3)) j.succ
    have h0 : s j.castSucc = 3 * Real.pi / 8 ∨ s j.castSucc = 3 * Real.pi / 4 ∨
        s j.castSucc = 9 * Real.pi / 8 := by
      rw [show s j.castSucc = _ from hm0]; fin_cases m0 <;> exact hθ_val _
    have h1 : s j.succ = 3 * Real.pi / 8 ∨ s j.succ = 3 * Real.pi / 4 ∨
        s j.succ = 9 * Real.pi / 8 := by
      rw [show s j.succ = _ from hm1]; fin_cases m1 <;> exact hθ_val _
    rw [sortedSubintervalLink_def]
    by_cases hhit : s j.castSucc = 3 * Real.pi / 8 ∧ 3 * Real.pi / 4 ≤ s j.succ
    · have ha1 : subCount (E e.2) (s j.castSucc) (s j.succ) = 1 :=
        (hsubCount_val e.2 hmono h0 h1).trans (ite_eq_left_of_eq_true _ _ (eq_true hhit))
      have hb1 : subCount (E (stepPos e.1 e.2)) (s j.castSucc) (s j.succ) = 1 :=
        (hsubCount_val (stepPos e.1 e.2) hmono h0 h1).trans
          (ite_eq_left_of_eq_true _ _ (eq_true hhit))
      rw [overlapMatrix_det_congr _ _ _ _ rfl (hcount e j).symm ha1 hb1,
        Matrix.det_fin_one, overlapMatrix_apply]
      let idx4 : Fin 6 := equivFin6 (Sum.inr 0)
      let na := (subIndices (E e.2) (s j.castSucc) (s j.succ)).orderEmbOfFin
        ((subCount_eq_card _ _ _).trans ha1) 0
      let nb := (subIndices (E (stepPos e.1 e.2)) (s j.castSucc) (s j.succ)).orderEmbOfFin
        ((subCount_eq_card _ _ _).trans hb1) 0
      have hna_mem := Finset.orderEmbOfFin_mem (subIndices (E e.2) (s j.castSucc) (s j.succ))
        ((subCount_eq_card _ _ _).trans ha1) 0
      have hnb_mem := Finset.orderEmbOfFin_mem
        (subIndices (E (stepPos e.1 e.2)) (s j.castSucc) (s j.succ))
        ((subCount_eq_card _ _ _).trans hb1) 0
      rw [mem_subIndices, min_eq_left hmono, max_eq_right hmono] at hna_mem hnb_mem
      have hs1_le : s j.succ ≤ 9 * Real.pi / 8 := by
        rcases h1 with h | h | h <;> rw [h] <;> linarith [Real.pi_pos]
      have hna_band : 3 * Real.pi / 8 < branchArg 0 ((E e.2).eigval na) ∧
          branchArg 0 ((E e.2).eigval na) < 9 * Real.pi / 8 :=
        ⟨by linarith [hna_mem.1, hhit.1], by linarith [hna_mem.2, hs1_le]⟩
      have hnb_band : 3 * Real.pi / 8 < branchArg 0 ((E (stepPos e.1 e.2)).eigval nb) ∧
          branchArg 0 ((E (stepPos e.1 e.2)).eigval nb) < 9 * Real.pi / 8 :=
        ⟨by linarith [hnb_mem.1, hhit.1], by linarith [hnb_mem.2, hs1_le]⟩
      have ha_zero := ((hclass e.2 na).2 hna_band).2
      have hb_zero := ((hclass (stepPos e.1 e.2) nb).2 hnb_band).2
      have hua_unit :
          star (((E e.2).eigvec : Matrix (Fin 6) (Fin 6) ℂ) idx4 na) *
            ((E e.2).eigvec : Matrix (Fin 6) (Fin 6) ℂ) idx4 na = 1 := by
        have h := (vertexEigenframe_col_eig (E e.2) na).1
        rw [Finset.sum_eq_single idx4] at h
        · exact h
        · intro r _ hr; simp [ha_zero r hr]
        · intro hmem; exact absurd (Finset.mem_univ idx4) hmem
      have hub_unit :
          star (((E (stepPos e.1 e.2)).eigvec : Matrix (Fin 6) (Fin 6) ℂ) idx4 nb) *
            ((E (stepPos e.1 e.2)).eigvec : Matrix (Fin 6) (Fin 6) ℂ) idx4 nb = 1 := by
        have h := (vertexEigenframe_col_eig (E (stepPos e.1 e.2)) nb).1
        rw [Finset.sum_eq_single idx4] at h
        · exact h
        · intro r _ hr; simp [hb_zero r hr]
        · intro hmem; exact absurd (Finset.mem_univ idx4) hmem
      have hca_ne : ((E e.2).eigvec : Matrix (Fin 6) (Fin 6) ℂ) idx4 na ≠ 0 := by
        intro h0; simp [h0] at hua_unit
      have hcb_ne : ((E (stepPos e.1 e.2)).eigvec : Matrix (Fin 6) (Fin 6) ℂ) idx4 nb ≠ 0 := by
        intro h0; simp [h0] at hub_unit
      have hsum_eq :
          (∑ r : Fin 6,
            star (subEigenframeOf (E (stepPos e.1 e.2)) (s j.castSucc) (s j.succ) hb1 r 0) *
            subEigenframeOf (E e.2) (s j.castSucc) (s j.succ) ha1 r 0) =
          star (((E (stepPos e.1 e.2)).eigvec : Matrix (Fin 6) (Fin 6) ℂ) idx4 nb) *
            ((E e.2).eigvec : Matrix (Fin 6) (Fin 6) ℂ) idx4 na := by
        rw [Finset.sum_eq_single idx4]
        · simp [subEigenframeOf_apply, na, nb]
        · intro r _ hr; simp [subEigenframeOf_apply, nb, hb_zero r hr]
        · intro h; exact absurd (Finset.mem_univ idx4) h
      rw [hsum_eq]
      exact mul_ne_zero (star_ne_zero.mpr hcb_ne) hca_ne
    · have ha0 : subCount (E e.2) (s j.castSucc) (s j.succ) = 0 :=
        (hsubCount_val e.2 hmono h0 h1).trans (ite_eq_right_of_eq_false _ _ (eq_false hhit))
      have hb0 : subCount (E (stepPos e.1 e.2)) (s j.castSucc) (s j.succ) = 0 :=
        (hsubCount_val (stepPos e.1 e.2) hmono h0 h1).trans
          (ite_eq_right_of_eq_false _ _ (eq_false hhit))
      rw [overlapMatrix_det_congr _ _ _ _ rfl (hcount e j).symm ha0 hb0, Matrix.det_isEmpty]
      exact one_ne_zero
  have h3θ : ∃ c₁ c₂ c₃ : LatticeVertex L.Lx L.Ly L.Lz,
      θ c₁ ≠ θ c₂ ∧ θ c₂ ≠ θ c₃ ∧ θ c₁ ≠ θ c₃ := by
    have h01 : ((0, 0, 0) : LatticeVertex L.Lx L.Ly L.Lz) ≠ (1, 0, 0) := by
      intro h
      have h1 : (0 : ℕ) = 1 := congrArg (fun p : LatticeVertex L.Lx L.Ly L.Lz ↦ p.1.val) h
      omega
    have h02 : ((0, 0, 0) : LatticeVertex L.Lx L.Ly L.Lz) ≠ (0, 1, 0) := by
      intro h
      have h1 : (0 : ℕ) = 1 := congrArg (fun p : LatticeVertex L.Lx L.Ly L.Lz ↦ p.2.1.val) h
      omega
    have h12 : ((1, 0, 0) : LatticeVertex L.Lx L.Ly L.Lz) ≠ (0, 1, 0) := by
      intro h
      have h1 : (1 : ℕ) = 0 := congrArg (fun p : LatticeVertex L.Lx L.Ly L.Lz ↦ p.1.val) h
      omega
    have hθ00 : θ (0, 0, 0) = 3 * Real.pi / 4 := by simp [θ]
    have hθ10 : θ (1, 0, 0) = 9 * Real.pi / 8 := by simp only [θ, h01.symm, ↓reduceIte]
    have hθ01 : θ (0, 1, 0) = 3 * Real.pi / 8 := by
      simp only [θ, h02.symm, h12.symm, ↓reduceIte]
    refine ⟨(0, 0, 0), (1, 0, 0), (0, 1, 0), ?_, ?_, ?_⟩
    · rw [hθ00, hθ10]; have hpi := Real.pi_pos; intro h; linarith
    · rw [hθ10, hθ01]; have hpi := Real.pi_pos; intro h; linarith
    · rw [hθ00, hθ01]; have hpi := Real.pi_pos; intro h; linarith
  obtain ⟨hgap, hquant⟩ := exists_int_discreteWindingNumber_modelG1 L 1 4 witnessU2 witnessV6 hunit
    E hE (by norm_num : (0 : ℝ) < 1 / 2) θ hθ_mem hcount hne
  exact ⟨witnessU2, witnessV6, hunit, E, θ, witnessV6_ne_zero, hE, hθ_mem, h3θ, hcount, hne,
    hgap, hquant⟩

end Papers.arxiv_2403_05291
