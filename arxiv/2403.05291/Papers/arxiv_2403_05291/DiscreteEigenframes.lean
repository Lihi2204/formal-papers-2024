module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Shiozaki, "A discrete formulation for
   three-dimensional winding number", arXiv:2403.05291 (v3), https://arxiv.org/abs/2403.05291,
   DOI: https://doi.org/10.21468/SciPostPhysCore.9.2.026. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05291.BranchLogAndGap
public import Papers.arxiv_2403_05291.CubicLatticeStokes
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import TauCeti.Analysis.Matrix.Normal
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic

/-!
# Discrete Eigenframes, Smeared Gap Selection, and Unmodified Plaquette Fluxes

Formalization of Section II.B (`arXiv:2403.05291v3`, Eqs. (15)–(23), Fig. 2(c)):
1. Ascending-angle vertex eigenframes `VertexEigenframe N` (Eq. (15)) and unitary spectral
   decomposition `exists_vertexEigenframe_of_unitary`.
2. Smeared eigenvalue set `smearedEigenvalueSet` over the 8 corners of a cube (Eq. (17)),
   its Lebesgue measure bound `volume_smearedEigenvalueSet_le`, and existence of a valid
   $\theta$-gap `exists_thetaGap_notMem_smearedEigenvalueSet`.
3. Subspace eigenframes `subEigenframe` between two gap angles $\theta_1, \theta_2$ (Eq. (16))
   and column orthonormality `conjTranspose_subEigenframe_mul_self`.
4. Unmodified discrete $U(1)$ link variables `unmodifiedLink` (Eq. (19)), plaquette fluxes
   `unmodifiedPlaquetteFlux` (Eq. (20)), and edge regrouping modulo $2\pi$
   `exp_I_mul_sum_unmodifiedPlaquetteFlux` (Eqs. (21)–(22)).
5. Off-diagonal block-determinant ratio `unmodifiedEdgeProduct_block_ratio` (Eq. (23)) and an
   explicit $3 \times 3$ unitary counterexample `exists_unmodifiedEdgeProduct_not_real` showing
   that the unmodified edge product need not be real.

All results are proven under standard Lean axioms inside `namespace Papers.arxiv_2403_05291`.
-/

public section

namespace Papers.arxiv_2403_05291

open Complex Matrix MeasureTheory Set
open scoped Real

/-! ### 1. Ascending-Angle Vertex Eigenframes (Eq. (15)) -/

/-- Ascending-angle eigenframe of a unitary matrix $g(v) \in U(N)$ at a lattice vertex $v$:
unitary eigenvector matrix $\gamma(v) \in U(N)$ and eigenvalues $\lambda_1(v), \dots, \lambda_N(v)$
on the unit circle ordered so that
$0 \le \arg_0(\lambda_1(v)) \le \cdots \le \arg_0(\lambda_N(v)) < 2\pi$ (Eq. (15)). -/
@[ext]
structure VertexEigenframe (N : ℕ) where
  /-- Unitary matrix whose columns form an orthonormal eigenbasis. -/
  eigvec : Matrix.unitaryGroup (Fin N) ℂ
  /-- Unit-modulus eigenvalues ordered by nondecreasing principal branch angle. -/
  eigval : Fin N → ℂ
  eigval_norm_one : ∀ n : Fin N, ‖eigval n‖ = 1
  eigval_angle_mono : Monotone (fun n : Fin N ↦ branchArg 0 (eigval n))

/-- Reconstruct $g(v) = \gamma(v) \mathrm{diag}(\lambda_1(v), \dots, \lambda_N(v))
\gamma(v)^\dagger$ from a vertex eigenframe. -/
noncomputable def VertexEigenframe.toMatrix {N : ℕ} (E : VertexEigenframe N) :
    Matrix (Fin N) (Fin N) ℂ :=
  (E.eigvec : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal E.eigval *
    star (E.eigvec : Matrix (Fin N) (Fin N) ℂ)

theorem VertexEigenframe.toMatrix_def {N : ℕ} (E : VertexEigenframe N) :
    E.toMatrix = (E.eigvec : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal E.eigval *
      star (E.eigvec : Matrix (Fin N) (Fin N) ℂ) := by rfl

@[simp] theorem VertexEigenframe.toMatrix_apply {N : ℕ} (E : VertexEigenframe N) (i j : Fin N) :
    E.toMatrix i j = ∑ k : Fin N,
      (E.eigvec : Matrix (Fin N) (Fin N) ℂ) i k * E.eigval k *
        star ((E.eigvec : Matrix (Fin N) (Fin N) ℂ) j k) := by
  simp [VertexEigenframe.toMatrix_def, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]

/-- The reconstructed matrix of a `VertexEigenframe` belongs to $U(N)$. -/
theorem VertexEigenframe.toMatrix_mem_unitaryGroup {N : ℕ} (E : VertexEigenframe N) :
    E.toMatrix ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, VertexEigenframe.toMatrix_def]
  have hdiag : Matrix.diagonal E.eigval * star (Matrix.diagonal E.eigval) = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      have hnorm : E.eigval i * starRingEnd ℂ (E.eigval i) = 1 := by
        rw [RCLike.mul_conj, E.eigval_norm_one i]; simp
      simp [hnorm]
    · simp [hij, Ne.symm hij]
  have hu1 : (E.eigvec : Matrix (Fin N) (Fin N) ℂ) *
      star (E.eigvec : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp E.eigvec.2
  have hu2 : star (E.eigvec : Matrix (Fin N) (Fin N) ℂ) *
      (E.eigvec : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    Matrix.UnitaryGroup.star_mul_self E.eigvec
  set U : Matrix (Fin N) (Fin N) ℂ := (E.eigvec : Matrix (Fin N) (Fin N) ℂ)
  set D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal E.eigval
  calc
    (U * D * star U) * star (U * D * star U)
      = U * D * (star U * U) * star D * star U := by simp [star_mul, mul_assoc]
    _ = U * (D * star D) * star U := by rw [hu2, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [hdiag, mul_one, hu1]

/-- `E.toMatrix` exhibits a $\theta$-gap iff every eigenvalue avoids $e^{i\theta}$. -/
theorem VertexEigenframe.hasThetaGap_toMatrix_iff {N : ℕ} (E : VertexEigenframe N) (θ : ℝ) :
    HasThetaGap E.toMatrix θ ↔ ∀ n : Fin N, E.eigval n ≠ Complex.exp (Complex.I * θ) := by
  rw [VertexEigenframe.toMatrix_def, hasThetaGap_conj_unitary_iff]

/-- For $\theta \in [0, 2\pi)$, `E.toMatrix` exhibits a $\theta$-gap iff every eigenvalue angle
$\arg_0(\lambda_n)$ differs from $\theta$. -/
theorem VertexEigenframe.hasThetaGap_toMatrix_iff_branchArg {N : ℕ} (E : VertexEigenframe N)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₂ : θ < 2 * Real.pi) :
    HasThetaGap E.toMatrix θ ↔ ∀ n : Fin N, branchArg 0 (E.eigval n) ≠ θ := by
  rw [E.hasThetaGap_toMatrix_iff]
  refine forall_congr' fun n ↦ ?_
  have hpol : Complex.exp (Complex.I * branchArg 0 (E.eigval n)) = E.eigval n := by
    have h := norm_mul_exp_I_mul_branchArg (E.eigval n) 0
    rwa [E.eigval_norm_one n, Complex.ofReal_one, one_mul] at h
  constructor
  · intro hne heq; apply hne; rw [← hpol, heq]
  · intro hne heq; apply hne
    have harg := congr_arg (branchArg 0) heq
    rwa [branchArg_zero_eq_exp_I_mul hθ₀ hθ₂] at harg

/-- Every unitary matrix $g \in U(N)$ admits an ascending-angle vertex eigenframe
`E : VertexEigenframe N` with `E.toMatrix = g` (Eq. (15)). -/
theorem exists_vertexEigenframe_of_unitary {N : ℕ} (g : Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ E : VertexEigenframe N, E.toMatrix = (g : Matrix (Fin N) (Fin N) ℂ) := by
  have hnorm_g : IsStarNormal (g : Matrix (Fin N) (Fin N) ℂ) := inferInstance
  obtain ⟨M₀, hM₀_mem, Λ₀, hdiag₀⟩ :=
    Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal (g : Matrix (Fin N) (Fin N) ℂ)
  let V₀ : Matrix.unitaryGroup (Fin N) ℂ := ⟨M₀, hM₀_mem⟩
  have hg : (g : Matrix (Fin N) (Fin N) ℂ) = M₀ * Matrix.diagonal Λ₀ * star M₀ := by
    have hm1 : M₀ * star M₀ = 1 := Matrix.mem_unitaryGroup_iff.mp hM₀_mem
    calc
      (g : Matrix (Fin N) (Fin N) ℂ)
        = (M₀ * star M₀) * (g : Matrix (Fin N) (Fin N) ℂ) * (M₀ * star M₀) := by
            rw [hm1, one_mul, mul_one]
      _ = M₀ * (star M₀ * (g : Matrix (Fin N) (Fin N) ℂ) * M₀) * star M₀ := by
            simp only [mul_assoc]
      _ = M₀ * Matrix.diagonal Λ₀ * star M₀ := by rw [hdiag₀]
  let σ : Equiv.Perm (Fin N) := Tuple.sort (fun n ↦ branchArg 0 (Λ₀ n))
  let P : Matrix.unitaryGroup (Fin N) ℂ := Matrix.permutationUnitary σ
  let V : Matrix.unitaryGroup (Fin N) ℂ := V₀ * P
  let Λ : Fin N → ℂ := Λ₀ ∘ σ
  set MP : Matrix (Fin N) (Fin N) ℂ := (P : Matrix (Fin N) (Fin N) ℂ)
  set MV : Matrix (Fin N) (Fin N) ℂ := (V : Matrix (Fin N) (Fin N) ℂ)
  have hP_conj : MP * Matrix.diagonal Λ * star MP = Matrix.diagonal Λ₀ := by
    have hP_entry (x y : Fin N) : MP x y = if σ.symm x = y then 1 else 0 := by
      simp [MP, P, Matrix.coe_permutationUnitary, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        Equiv.Perm.inv_def]
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.star_apply, hP_entry, Λ, Function.comp_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : σ.symm j ≠ σ.symm i := fun h ↦ hij (σ.symm.injective h).symm
        simp [hij, hne]
    · intro k _ hk
      have hk' : σ.symm i ≠ k := hk.symm
      simp [hk']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hV_mem : MV * Matrix.diagonal Λ * star MV = (g : Matrix (Fin N) (Fin N) ℂ) := by
    have hV_coe : MV = M₀ * MP := rfl
    rw [hV_coe, star_mul, hg]
    calc
      (M₀ * MP) * Matrix.diagonal Λ * (star MP * star M₀)
        = M₀ * (MP * Matrix.diagonal Λ * star MP) * star M₀ := by simp only [mul_assoc]
      _ = M₀ * Matrix.diagonal Λ₀ * star M₀ := by rw [hP_conj]
  have hdiag_mem : Matrix.diagonal Λ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    have hstarV : star MV * MV = 1 := Matrix.UnitaryGroup.star_mul_self V
    have hV1 : MV * star MV = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
    have hg1 : (g : Matrix (Fin N) (Fin N) ℂ) *
        star (g : Matrix (Fin N) (Fin N) ℂ) = 1 := Matrix.mem_unitaryGroup_iff.mp g.2
    have heq : Matrix.diagonal Λ = star MV * (g : Matrix (Fin N) (Fin N) ℂ) * MV := by
      calc
        Matrix.diagonal Λ = (star MV * MV) * Matrix.diagonal Λ * (star MV * MV) := by
          rw [hstarV, one_mul, mul_one]
        _ = star MV * (MV * Matrix.diagonal Λ * star MV) * MV := by simp only [mul_assoc]
        _ = star MV * (g : Matrix (Fin N) (Fin N) ℂ) * MV := by rw [hV_mem]
    rw [heq, Matrix.mem_unitaryGroup_iff]
    set G : Matrix (Fin N) (Fin N) ℂ := (g : Matrix (Fin N) (Fin N) ℂ)
    calc
      (star MV * G * MV) * star (star MV * G * MV)
        = star MV * G * (MV * star MV) * star G * MV := by simp [star_mul, mul_assoc]
      _ = star MV * (G * star G) * MV := by rw [hV1, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hg1, mul_one, hstarV]
  have hnorm : ∀ n : Fin N, ‖Λ n‖ = 1 := by
    intro n
    have h1 := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp hdiag_mem) n) n
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply,
      ↓reduceIte] at h1
    rw [Finset.sum_eq_single n] at h1
    · simp only [↓reduceIte] at h1
      change Λ n * starRingEnd ℂ (Λ n) = 1 at h1
      rw [RCLike.mul_conj] at h1
      have hsq : (‖Λ n‖ ^ 2 : ℂ) = 1 := by simpa [sq] using h1
      have hsqR : ‖Λ n‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hsq)
      nlinarith [norm_nonneg (Λ n)]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ n) h
  exact ⟨⟨V, Λ, hnorm, Tuple.monotone_sort (fun n ↦ branchArg 0 (Λ₀ n))⟩, hV_mem⟩

/-! ### 2. Smeared Eigenvalue Interval $I_c$ and Gap Existence (Eq. (17), `fig:gap` (c)) -/

/-- Smeared eigenvalue angle interval $I_c \subseteq [0, 2\pi)$ for a cube $c$ with smearing
parameter $\beta$ (Eq. (17)). -/
def smearedEigenvalueSet {Lx Ly Lz N : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (β : ℝ)
    (c : LatticeVertex Lx Ly Lz) : Set ℝ :=
  ⋃ (d : Fin 2 × Fin 2 × Fin 2) (n : Fin N),
    {φ ∈ Set.Ico 0 (2 * Real.pi) | ∃ k : ℤ,
      |φ - branchArg 0 ((E (cubeCorner c d)).eigval n) - 2 * Real.pi * k| <
        β / (2 * (N : ℝ))}

theorem mem_smearedEigenvalueSet_iff {Lx Ly Lz N : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (β : ℝ)
    (c : LatticeVertex Lx Ly Lz) (φ : ℝ) :
    φ ∈ smearedEigenvalueSet E β c ↔
      ∃ (d : Fin 2 × Fin 2 × Fin 2) (n : Fin N),
        φ ∈ Set.Ico 0 (2 * Real.pi) ∧ ∃ k : ℤ,
          |φ - branchArg 0 ((E (cubeCorner c d)).eigval n) - 2 * Real.pi * k| <
            β / (2 * (N : ℝ)) := by
  simp [smearedEigenvalueSet]

private lemma volume_circleArc_le {a r : ℝ} (ha₀ : 0 ≤ a) (ha₂ : a < 2 * Real.pi)
    (hr₀ : 0 < r) (hrπ : r ≤ Real.pi) :
    volume {φ ∈ Set.Ico 0 (2 * Real.pi) | ∃ k : ℤ, |φ - a - 2 * Real.pi * k| < r} ≤
      ENNReal.ofReal (2 * r) := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hsub :
      {φ ∈ Set.Ico 0 (2 * Real.pi) | ∃ k : ℤ, |φ - a - 2 * Real.pi * k| < r} ⊆
        (Set.Ico 0 (2 * Real.pi) ∩ Set.Ioo (a - r) (a + r)) ∪
        ((Set.Ico 0 (2 * Real.pi) ∩ Set.Ioo (a + 2 * Real.pi - r) (a + 2 * Real.pi + r)) ∪
         (Set.Ico 0 (2 * Real.pi) ∩ Set.Ioo (a - 2 * Real.pi - r) (a - 2 * Real.pi + r))) := by
    intro φ ⟨hφ, k, hk⟩
    rw [abs_lt] at hk
    have hk_gt : -2 < k := by
      exact_mod_cast (show (-2 : ℝ) < (k : ℝ) by nlinarith [hφ.1, hφ.2])
    have hk_lt : k < 2 := by
      exact_mod_cast (show (k : ℝ) < 2 by nlinarith [hφ.1, hφ.2])
    have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · right; right; exact ⟨hφ, ⟨by push_cast at hk; linarith, by push_cast at hk; linarith⟩⟩
    · left; exact ⟨hφ, ⟨by push_cast at hk; linarith, by push_cast at hk; linarith⟩⟩
    · right; left; exact ⟨hφ, ⟨by push_cast at hk; linarith, by push_cast at hk; linarith⟩⟩
  by_cases har₁ : r ≤ a
  · by_cases har₂ : a + r ≤ 2 * Real.pi
    · have hsub0 : {φ ∈ Set.Ico 0 (2 * Real.pi) | ∃ k : ℤ, |φ - a - 2 * Real.pi * k| < r} ⊆
          Set.Ioo (a - r) (a + r) := by
        intro φ hφ
        rcases hsub hφ with h0 | h1 | h2
        · exact h0.2
        · exfalso; linarith [h1.1.2, h1.2.1]
        · exfalso; linarith [h2.1.1, h2.2.2]
      calc
        volume {φ ∈ Set.Ico 0 (2 * Real.pi) | ∃ k : ℤ, |φ - a - 2 * Real.pi * k| < r}
          ≤ volume (Set.Ioo (a - r) (a + r)) := measure_mono hsub0
        _ = ENNReal.ofReal ((a + r) - (a - r)) := Real.volume_Ioo
        _ = ENNReal.ofReal (2 * r) := by ring_nf
    · push Not at har₂
      have hsub2 : {φ ∈ Set.Ico 0 (2 * Real.pi) | ∃ k : ℤ, |φ - a - 2 * Real.pi * k| < r} ⊆
          Set.Ioo (a - r) (2 * Real.pi) ∪ Set.Ico 0 (a - 2 * Real.pi + r) := by
        intro φ hφ
        rcases hsub hφ with h0 | h1 | h2
        · left; exact ⟨h0.2.1, h0.1.2⟩
        · exfalso; linarith [h1.1.2, h1.2.1]
        · right; exact ⟨h2.1.1, h2.2.2⟩
      calc
        volume {φ ∈ Set.Ico 0 (2 * Real.pi) | ∃ k : ℤ, |φ - a - 2 * Real.pi * k| < r}
          ≤ volume (Set.Ioo (a - r) (2 * Real.pi) ∪ Set.Ico 0 (a - 2 * Real.pi + r)) :=
            measure_mono hsub2
        _ ≤ volume (Set.Ioo (a - r) (2 * Real.pi)) + volume (Set.Ico 0 (a - 2 * Real.pi + r)) :=
            measure_union_le _ _
        _ = ENNReal.ofReal (2 * Real.pi - (a - r)) +
              ENNReal.ofReal (a - 2 * Real.pi + r - 0) := by
            rw [Real.volume_Ioo, Real.volume_Ico]
        _ = ENNReal.ofReal ((2 * Real.pi - (a - r)) + (a - 2 * Real.pi + r - 0)) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        _ = ENNReal.ofReal (2 * r) := by ring_nf
  · push Not at har₁
    have hsub1 : {φ ∈ Set.Ico 0 (2 * Real.pi) | ∃ k : ℤ, |φ - a - 2 * Real.pi * k| < r} ⊆
        Set.Ico 0 (a + r) ∪ Set.Ioo (a + 2 * Real.pi - r) (2 * Real.pi) := by
      intro φ hφ
      rcases hsub hφ with h0 | h1 | h2
      · left; exact ⟨h0.1.1, h0.2.2⟩
      · right; exact ⟨h1.2.1, h1.1.2⟩
      · exfalso; linarith [h2.1.1, h2.2.2]
    calc
      volume {φ ∈ Set.Ico 0 (2 * Real.pi) | ∃ k : ℤ, |φ - a - 2 * Real.pi * k| < r}
        ≤ volume (Set.Ico 0 (a + r) ∪ Set.Ioo (a + 2 * Real.pi - r) (2 * Real.pi)) :=
          measure_mono hsub1
      _ ≤ volume (Set.Ico 0 (a + r)) + volume (Set.Ioo (a + 2 * Real.pi - r) (2 * Real.pi)) :=
          measure_union_le _ _
      _ = ENNReal.ofReal (a + r - 0) + ENNReal.ofReal (2 * Real.pi - (a + 2 * Real.pi - r)) := by
          rw [Real.volume_Ico, Real.volume_Ioo]
      _ = ENNReal.ofReal ((a + r - 0) + (2 * Real.pi - (a + 2 * Real.pi - r))) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
      _ = ENNReal.ofReal (2 * r) := by ring_nf

/-- The smeared eigenvalue set $I_c$ of a cube $c$ has Lebesgue measure at most $8\beta$. -/
theorem volume_smearedEigenvalueSet_le {Lx Ly Lz N : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hN : 1 ≤ N) (c : LatticeVertex Lx Ly Lz) :
    volume (smearedEigenvalueSet E β c) ≤ ENNReal.ofReal (8 * β) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr₀ : 0 < β / (2 * (N : ℝ)) := div_pos hβ₀ (by linarith)
  have hrπ : β / (2 * (N : ℝ)) ≤ Real.pi := by
    have h1 : β / (2 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [Real.two_le_pi]
  calc
    volume (smearedEigenvalueSet E β c)
      ≤ ∑ d : Fin 2 × Fin 2 × Fin 2, volume (⋃ n : Fin N,
          {φ ∈ Set.Ico 0 (2 * Real.pi) | ∃ k : ℤ,
            |φ - branchArg 0 ((E (cubeCorner c d)).eigval n) - 2 * Real.pi * k| <
              β / (2 * (N : ℝ))}) := measure_iUnion_fintype_le volume _
    _ ≤ ∑ d : Fin 2 × Fin 2 × Fin 2, ∑ n : Fin N,
          volume {φ ∈ Set.Ico 0 (2 * Real.pi) | ∃ k : ℤ,
            |φ - branchArg 0 ((E (cubeCorner c d)).eigval n) - 2 * Real.pi * k| <
              β / (2 * (N : ℝ))} :=
        Finset.sum_le_sum fun d _ ↦ measure_iUnion_fintype_le volume _
    _ ≤ ∑ _d : Fin 2 × Fin 2 × Fin 2, ∑ _n : Fin N,
          ENNReal.ofReal (2 * (β / (2 * (N : ℝ)))) := by
        refine Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
        have ha := branchArg_zero_mem_Ico ((E (cubeCorner c d)).eigval n)
        exact volume_circleArc_le ha.1 ha.2 hr₀ hrπ
    _ = ENNReal.ofReal (8 * β) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; field_simp [hNpos.ne']

/-- When $0 < \beta < \pi / 4$ (for example $\beta = 1/2$) and $N \ge 1$, the complement
$[0, 2\pi) \setminus I_c$ is nonempty, and every $\theta \in [0, 2\pi) \setminus I_c$ provides a
simultaneous $\theta$-gap for all 8 corner matrices of cube $c$ (`fig:gap` (c)). -/
theorem exists_thetaGap_notMem_smearedEigenvalueSet {Lx Ly Lz N : ℕ}
    [NeZero Lx] [NeZero Ly] [NeZero Lz]
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) {β : ℝ} (hβ₀ : 0 < β)
    (hβπ : β < Real.pi / 4) (hN : 1 ≤ N) (c : LatticeVertex Lx Ly Lz) :
    ∃ θ ∈ Set.Ico 0 (2 * Real.pi) \ smearedEigenvalueSet E β c,
      ∀ d : Fin 2 × Fin 2 × Fin 2, HasThetaGap (E (cubeCorner c d)).toMatrix θ := by
  have hβ₁ : β ≤ 1 := by linarith [Real.pi_le_four]
  have hne : (Set.Ico 0 (2 * Real.pi) \ smearedEigenvalueSet E β c).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Set.Ico 0 (2 * Real.pi) ⊆ smearedEigenvalueSet E β c :=
      Set.sdiff_eq_empty.mp hemp
    have hle : volume (Set.Ico 0 (2 * Real.pi)) ≤ ENNReal.ofReal (8 * β) :=
      (measure_mono hsub).trans (volume_smearedEigenvalueSet_le E hβ₀ hβ₁ hN c)
    rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hle
    linarith
  obtain ⟨θ, hθ⟩ := hne
  refine ⟨θ, hθ, fun d ↦ ?_⟩
  rw [(E (cubeCorner c d)).hasThetaGap_toMatrix_iff_branchArg hθ.1.1 hθ.1.2]
  intro n heq
  apply hθ.2
  rw [mem_smearedEigenvalueSet_iff]
  refine ⟨d, n, hθ.1, 0, ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpos : 0 < β / (2 * (N : ℝ)) := div_pos hβ₀ (by linarith)
  rw [heq]
  simpa using hpos

/-! ### 3. Subspace Eigenframes $\gamma_{\theta_1, \theta_2}(v)$ (Eq. (16)) -/

/-- Indices $n \in \{0, \dots, N-1\}$ whose eigenvalue angle lies strictly between
$\min(\theta_1, \theta_2)$ and $\max(\theta_1, \theta_2)$. -/
noncomputable def subIndices {N : ℕ} (E : VertexEigenframe N) (θ₁ θ₂ : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun n ↦
    min θ₁ θ₂ < branchArg 0 (E.eigval n) ∧ branchArg 0 (E.eigval n) < max θ₁ θ₂

@[simp] theorem mem_subIndices {N : ℕ} {E : VertexEigenframe N} {θ₁ θ₂ : ℝ} {n : Fin N} :
    n ∈ subIndices E θ₁ θ₂ ↔
      min θ₁ θ₂ < branchArg 0 (E.eigval n) ∧ branchArg 0 (E.eigval n) < max θ₁ θ₂ := by
  simp [subIndices]

theorem subIndices_symm {N : ℕ} (E : VertexEigenframe N) (θ₁ θ₂ : ℝ) :
    subIndices E θ₂ θ₁ = subIndices E θ₁ θ₂ := by
  ext n; simp [min_comm, max_comm]

@[simp] theorem subIndices_self {N : ℕ} (E : VertexEigenframe N) (θ : ℝ) :
    subIndices E θ θ = ∅ := by
  ext n; simp only [mem_subIndices, min_self, max_self, Finset.notMem_empty, iff_false, not_and,
    not_lt]
  intro h; exact h.le

/-- Count of eigenvalues strictly between $\theta_1$ and $\theta_2$. -/
noncomputable def subCount {N : ℕ} (E : VertexEigenframe N) (θ₁ θ₂ : ℝ) : ℕ :=
  (subIndices E θ₁ θ₂).card

theorem subCount_eq_card {N : ℕ} (E : VertexEigenframe N) (θ₁ θ₂ : ℝ) :
    (subIndices E θ₁ θ₂).card = subCount E θ₁ θ₂ := by rfl

theorem subCount_symm {N : ℕ} (E : VertexEigenframe N) (θ₁ θ₂ : ℝ) :
    subCount E θ₂ θ₁ = subCount E θ₁ θ₂ := by
  simp [← subCount_eq_card, subIndices_symm]

@[simp] theorem subCount_self {N : ℕ} (E : VertexEigenframe N) (θ : ℝ) :
    subCount E θ θ = 0 := by
  simp [← subCount_eq_card]

/-- Subspace eigenframe $\gamma_{\theta_1, \theta_2}(v) \in \mathbb{C}^{N \times m}$ formed by the
columns of $\gamma(v)$ whose eigenvalues lie strictly between $\theta_1$ and $\theta_2$
(Eq. (16)). -/
noncomputable def subEigenframe {N : ℕ} (E : VertexEigenframe N) (θ₁ θ₂ : ℝ) :
    Matrix (Fin N) (Fin (subCount E θ₁ θ₂)) ℂ :=
  Matrix.of fun i j ↦
    (E.eigvec : Matrix (Fin N) (Fin N) ℂ) i
      ((subIndices E θ₁ θ₂).orderEmbOfFin (subCount_eq_card E θ₁ θ₂) j)

@[simp] theorem subEigenframe_apply {N : ℕ} (E : VertexEigenframe N) (θ₁ θ₂ : ℝ)
    (i : Fin N) (j : Fin (subCount E θ₁ θ₂)) :
    subEigenframe E θ₁ θ₂ i j =
      (E.eigvec : Matrix (Fin N) (Fin N) ℂ) i
        ((subIndices E θ₁ θ₂).orderEmbOfFin (subCount_eq_card E θ₁ θ₂) j) := by rfl

/-- Reindexed subspace eigenframe with explicit column dimension `m`
(`hm : subCount E θ₁ θ₂ = m`). -/
noncomputable def subEigenframeOf {N : ℕ} (E : VertexEigenframe N) (θ₁ θ₂ : ℝ) {m : ℕ}
    (hm : subCount E θ₁ θ₂ = m) : Matrix (Fin N) (Fin m) ℂ :=
  (subEigenframe E θ₁ θ₂).submatrix id (finCongr hm.symm)

@[simp] theorem subEigenframeOf_apply {N : ℕ} (E : VertexEigenframe N) (θ₁ θ₂ : ℝ) {m : ℕ}
    (hm : subCount E θ₁ θ₂ = m) (i : Fin N) (j : Fin m) :
    subEigenframeOf E θ₁ θ₂ hm i j =
      (E.eigvec : Matrix (Fin N) (Fin N) ℂ) i
        ((subIndices E θ₁ θ₂).orderEmbOfFin ((subCount_eq_card E θ₁ θ₂).trans hm) j) := by
  simp only [subEigenframeOf, Matrix.submatrix_apply, id_eq, subEigenframe_apply]
  have huniq := Finset.orderEmbOfFin_unique ((subCount_eq_card E θ₁ θ₂).trans hm)
    (f := fun k ↦ (subIndices E θ₁ θ₂).orderEmbOfFin
      (subCount_eq_card E θ₁ θ₂) (finCongr hm.symm k))
    (fun k ↦ Finset.orderEmbOfFin_mem _ _ _)
    (fun k₁ k₂ hk ↦
      ((subIndices E θ₁ θ₂).orderEmbOfFin (subCount_eq_card E θ₁ θ₂)).strictMono
        (by simpa using hk))
  rw [← congr_fun huniq j]

/-- Symmetry $\gamma_{\theta_2, \theta_1}(v) = \gamma_{\theta_1, \theta_2}(v)$ up to column count
identification. -/
theorem subEigenframe_symm {N : ℕ} (E : VertexEigenframe N) (θ₁ θ₂ : ℝ) :
    subEigenframe E θ₂ θ₁ =
      (subEigenframe E θ₁ θ₂).submatrix id (finCongr (subCount_symm E θ₁ θ₂)) := by
  ext i j
  simp only [subEigenframe_apply, Matrix.submatrix_apply, id_eq]
  have huniq := Finset.orderEmbOfFin_unique (subCount_eq_card E θ₂ θ₁)
    (f := fun k ↦ (subIndices E θ₁ θ₂).orderEmbOfFin
      (subCount_eq_card E θ₁ θ₂) (finCongr (subCount_symm E θ₁ θ₂) k))
    (fun k ↦ by rw [subIndices_symm]; exact Finset.orderEmbOfFin_mem _ _ _)
    (fun k₁ k₂ hk ↦
      ((subIndices E θ₁ θ₂).orderEmbOfFin (subCount_eq_card E θ₁ θ₂)).strictMono
        (by simpa using hk))
  rw [← congr_fun huniq j]

/-- Orthonormality of columns:
$\gamma_{\theta_1, \theta_2}(v)^\dagger \gamma_{\theta_1, \theta_2}(v) = I$. -/
theorem conjTranspose_subEigenframe_mul_self {N : ℕ} (E : VertexEigenframe N) (θ₁ θ₂ : ℝ) :
    (subEigenframe E θ₁ θ₂)ᴴ * subEigenframe E θ₁ θ₂ = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, subEigenframe_apply, Matrix.one_apply]
  have hunit := congr_fun (congr_fun (Matrix.UnitaryGroup.star_mul_self E.eigvec)
    ((subIndices E θ₁ θ₂).orderEmbOfFin (subCount_eq_card E θ₁ θ₂) j₁))
    ((subIndices E θ₁ θ₂).orderEmbOfFin (subCount_eq_card E θ₁ θ₂) j₂)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hunit
  rw [hunit]
  by_cases hj : j₁ = j₂
  · subst hj; simp
  · have hne : (subIndices E θ₁ θ₂).orderEmbOfFin (subCount_eq_card E θ₁ θ₂) j₁ ≠
        (subIndices E θ₁ θ₂).orderEmbOfFin (subCount_eq_card E θ₁ θ₂) j₂ :=
      fun heq ↦ hj (((subIndices E θ₁ θ₂).orderEmbOfFin (subCount_eq_card E θ₁ θ₂)).injective heq)
    simp [hj, hne]

/-- When $\theta_1 = \theta_2$, the subspace eigenframe has $0$ columns (`subCount E θ θ = 0`). -/
theorem subEigenframe_empty {N : ℕ} (E : VertexEigenframe N) (θ : ℝ) :
    subCount E θ θ = 0 := subCount_self E θ

/-! ### 4. Unmodified Discrete $U(1)$ Link Variable and Plaquette Flux (Eqs. (18)–(22)) -/

/-- Oriented unit-circle power $z^{\mathrm{sgn}(s)}$: $z$ for $s > 0$, $z^{-1}$ for $s < 0$, and $1$
for $s = 0$. -/
noncomputable def complexUnitPow (z : ℂ) (s : ℝ) : ℂ :=
  if 0 < s then z else if s < 0 then z⁻¹ else 1

theorem complexUnitPow_def (z : ℂ) (s : ℝ) :
    complexUnitPow z s = if 0 < s then z else if s < 0 then z⁻¹ else 1 := by rfl

@[simp] theorem complexUnitPow_of_pos {z : ℂ} {s : ℝ} (hs : 0 < s) :
    complexUnitPow z s = z := by
  simp [complexUnitPow_def, hs]

@[simp] theorem complexUnitPow_of_neg {z : ℂ} {s : ℝ} (hs : s < 0) :
    complexUnitPow z s = z⁻¹ := by
  simp [complexUnitPow_def, hs, not_lt.mpr hs.le]

@[simp] theorem complexUnitPow_zero (z : ℂ) : complexUnitPow z 0 = 1 := by
  simp [complexUnitPow_def]

theorem complexUnitPow_one (z : ℂ) : complexUnitPow z 1 = z :=
  complexUnitPow_of_pos zero_lt_one

theorem complexUnitPow_neg_one (z : ℂ) : complexUnitPow z (-1) = z⁻¹ :=
  complexUnitPow_of_neg (by norm_num)

theorem complexUnitPow_neg (z : ℂ) (s : ℝ) :
    complexUnitPow z (-s) = (complexUnitPow z s)⁻¹ := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · simp [hs, neg_pos.mpr hs]
  · simp
  · simp [hs, neg_lt_zero.mpr hs]

theorem complexUnitPow_inv (z : ℂ) (s : ℝ) :
    complexUnitPow z⁻¹ s = (complexUnitPow z s)⁻¹ := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · simp [hs]
  · simp
  · simp [hs]

theorem complexUnitPow_mul (z w : ℂ) (s : ℝ) :
    complexUnitPow (z * w) s = complexUnitPow z s * complexUnitPow w s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · simp [hs]; ring
  · simp
  · simp [hs]

/-- Overlap matrix $\gamma_{\theta_1, \theta_2}(v_b)^\dagger \gamma_{\theta_1, \theta_2}(v_a)$
between adjacent vertices $v_a, v_b$. -/
noncomputable def overlapMatrix {N m : ℕ} (Eva Evb : VertexEigenframe N) (θ₁ θ₂ : ℝ)
    (ha : subCount Eva θ₁ θ₂ = m) (hb : subCount Evb θ₁ θ₂ = m) :
    Matrix (Fin m) (Fin m) ℂ :=
  (subEigenframeOf Evb θ₁ θ₂ hb)ᴴ * subEigenframeOf Eva θ₁ θ₂ ha

@[simp] theorem overlapMatrix_apply {N m : ℕ} (Eva Evb : VertexEigenframe N) (θ₁ θ₂ : ℝ)
    (ha : subCount Eva θ₁ θ₂ = m) (hb : subCount Evb θ₁ θ₂ = m) (i j : Fin m) :
    overlapMatrix Eva Evb θ₁ θ₂ ha hb i j =
      ∑ r : Fin N,
        star (subEigenframeOf Evb θ₁ θ₂ hb r i) * subEigenframeOf Eva θ₁ θ₂ ha r j := by
  simp [overlapMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Unmodified discrete $U(1)$ link variable
$e^{i A_{v_a v_b \to p}} = \det[\gamma_{\theta_p^+, \theta_p^-}(v_b)^\dagger
\gamma_{\theta_p^+, \theta_p^-}(v_a)]^{\mathrm{sgn}(\theta_p^+ - \theta_p^-)}$ (Eq. (19)). -/
noncomputable def unmodifiedLink {N m : ℕ} (Eva Evb : VertexEigenframe N)
    (θp_pos θp_neg : ℝ) (ha : subCount Eva θp_pos θp_neg = m)
    (hb : subCount Evb θp_pos θp_neg = m) : ℂ :=
  complexUnitPow (overlapMatrix Eva Evb θp_pos θp_neg ha hb).det (Real.sign (θp_pos - θp_neg))

theorem unmodifiedLink_def {N m : ℕ} (Eva Evb : VertexEigenframe N) (θp_pos θp_neg : ℝ)
    (ha : subCount Eva θp_pos θp_neg = m) (hb : subCount Evb θp_pos θp_neg = m) :
    unmodifiedLink Eva Evb θp_pos θp_neg ha hb =
      complexUnitPow (overlapMatrix Eva Evb θp_pos θp_neg ha hb).det
        (Real.sign (θp_pos - θp_neg)) := by rfl

section LatticeUnmodified

variable {Lx Ly Lz N : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]

/-- Unmodified link contribution along boundary side `a : Fin 4` (`v_a → v_{a+1}`) of
plaquette `p`. -/
noncomputable def unmodifiedPlaquetteSideLink
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (m : LatticePlaquette Lx Ly Lz → ℕ)
    (hm : ∀ (p : LatticePlaquette Lx Ly Lz) (a : Fin 4),
      subCount (E (plaquetteVertex p a)) (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) = m p)
    (p : LatticePlaquette Lx Ly Lz) (a : Fin 4) : ℂ :=
  unmodifiedLink (E (plaquetteVertex p a)) (E (plaquetteVertex p (a + 1)))
    (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) (hm p a) (hm p (a + 1))

/-- Product $e^{i A_{v_3 v_0 \to p}} e^{i A_{v_2 v_3 \to p}} e^{i A_{v_1 v_2 \to p}}
e^{i A_{v_0 v_1 \to p}}$ around the boundary of plaquette `p` (Eq. (20)). -/
noncomputable def unmodifiedPlaquetteHolonomy
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (m : LatticePlaquette Lx Ly Lz → ℕ)
    (hm : ∀ (p : LatticePlaquette Lx Ly Lz) (a : Fin 4),
      subCount (E (plaquetteVertex p a)) (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) = m p)
    (p : LatticePlaquette Lx Ly Lz) : ℂ :=
  unmodifiedPlaquetteSideLink E θ m hm p 3 * unmodifiedPlaquetteSideLink E θ m hm p 2 *
    unmodifiedPlaquetteSideLink E θ m hm p 1 * unmodifiedPlaquetteSideLink E θ m hm p 0

/-- Unmodified discrete plaquette flux $\Phi_p = \mathrm{Arg}[e^{i A_{v_3 v_0 \to p}}
e^{i A_{v_2 v_3 \to p}} e^{i A_{v_1 v_2 \to p}} e^{i A_{v_0 v_1 \to p}}]$ (Eq. (20)). -/
noncomputable def unmodifiedPlaquetteFlux
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (m : LatticePlaquette Lx Ly Lz → ℕ)
    (hm : ∀ (p : LatticePlaquette Lx Ly Lz) (a : Fin 4),
      subCount (E (plaquetteVertex p a)) (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) = m p)
    (p : LatticePlaquette Lx Ly Lz) : ℝ :=
  Complex.arg (unmodifiedPlaquetteHolonomy E θ m hm p)

/-- Four-cube edge product around an abstract edge `v_a → v_b` with adjacent cube gap angles
$\theta_0, \theta_1, \theta_2, \theta_3$ (Eqs. (21)–(22)). -/
noncomputable def unmodifiedFourCubeEdgeProduct
    (Eva Evb : VertexEigenframe N) (θ₀ θ₁ θ₂ θ₃ : ℝ)
    {m₀₁ m₁₂ m₂₃ m₃₀ : ℕ}
    (ha₀₁ : subCount Eva θ₀ θ₁ = m₀₁) (hb₀₁ : subCount Evb θ₀ θ₁ = m₀₁)
    (ha₁₂ : subCount Eva θ₁ θ₂ = m₁₂) (hb₁₂ : subCount Evb θ₁ θ₂ = m₁₂)
    (ha₂₃ : subCount Eva θ₂ θ₃ = m₂₃) (hb₂₃ : subCount Evb θ₂ θ₃ = m₂₃)
    (ha₃₀ : subCount Eva θ₃ θ₀ = m₃₀) (hb₃₀ : subCount Evb θ₃ θ₀ = m₃₀) : ℂ :=
  unmodifiedLink Eva Evb θ₀ θ₁ ha₀₁ hb₀₁ * unmodifiedLink Eva Evb θ₁ θ₂ ha₁₂ hb₁₂ *
    unmodifiedLink Eva Evb θ₂ θ₃ ha₂₃ hb₂₃ * unmodifiedLink Eva Evb θ₃ θ₀ ha₃₀ hb₃₀

theorem unmodifiedFourCubeEdgeProduct_def
    (Eva Evb : VertexEigenframe N) (θ₀ θ₁ θ₂ θ₃ : ℝ)
    {m₀₁ m₁₂ m₂₃ m₃₀ : ℕ}
    (ha₀₁ : subCount Eva θ₀ θ₁ = m₀₁) (hb₀₁ : subCount Evb θ₀ θ₁ = m₀₁)
    (ha₁₂ : subCount Eva θ₁ θ₂ = m₁₂) (hb₁₂ : subCount Evb θ₁ θ₂ = m₁₂)
    (ha₂₃ : subCount Eva θ₂ θ₃ = m₂₃) (hb₂₃ : subCount Evb θ₂ θ₃ = m₂₃)
    (ha₃₀ : subCount Eva θ₃ θ₀ = m₃₀) (hb₃₀ : subCount Evb θ₃ θ₀ = m₃₀) :
    unmodifiedFourCubeEdgeProduct Eva Evb θ₀ θ₁ θ₂ θ₃
        ha₀₁ hb₀₁ ha₁₂ hb₁₂ ha₂₃ hb₂₃ ha₃₀ hb₃₀ =
      unmodifiedLink Eva Evb θ₀ θ₁ ha₀₁ hb₀₁ * unmodifiedLink Eva Evb θ₁ θ₂ ha₁₂ hb₁₂ *
        unmodifiedLink Eva Evb θ₂ θ₃ ha₂₃ hb₂₃ * unmodifiedLink Eva Evb θ₃ θ₀ ha₃₀ hb₃₀ := by rfl

private lemma subCount_symm_eq {E : VertexEigenframe N} {θ₁ θ₂ : ℝ} {m : ℕ}
    (h : subCount E θ₁ θ₂ = m) : subCount E θ₂ θ₁ = m :=
  (subCount_symm E θ₁ θ₂).trans h

private lemma edge_vertices_eq (e : LatticeEdge Lx Ly Lz) :
    plaquetteVertex (edgePlaquette e 0) 3 = stepPos e.1 e.2 ∧
    plaquetteVertex (edgePlaquette e 0) 0 = e.2 ∧
    plaquetteVertex (edgePlaquette e 1) 0 = e.2 ∧
    plaquetteVertex (edgePlaquette e 1) 1 = stepPos e.1 e.2 ∧
    plaquetteVertex (edgePlaquette e 2) 1 = e.2 ∧
    plaquetteVertex (edgePlaquette e 2) 2 = stepPos e.1 e.2 ∧
    plaquetteVertex (edgePlaquette e 3) 2 = stepPos e.1 e.2 ∧
    plaquetteVertex (edgePlaquette e 3) 3 = e.2 := by
  rcases e with ⟨d, v⟩
  fin_cases d <;> simp

/-- Four-plaquette edge product $e^{i A_{v_a v_b \to p_{01}}} e^{i A_{v_a v_b \to p_{12}}}
e^{i A_{v_a v_b \to p_{23}}} e^{i A_{v_a v_b \to p_{30}}}$ along a canonical lattice edge `e`
(Eqs. (21)–(22)). -/
noncomputable def unmodifiedEdgeProduct
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (m : LatticePlaquette Lx Ly Lz → ℕ)
    (hm : ∀ (p : LatticePlaquette Lx Ly Lz) (a : Fin 4),
      subCount (E (plaquetteVertex p a)) (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) = m p)
    (e : LatticeEdge Lx Ly Lz) : ℂ :=
  have hv := edge_vertices_eq e
  have hc0 := edgePlaquette_cubes_zero e
  have hc1 := edgePlaquette_cubes_one e
  have hc2 := edgePlaquette_cubes_two e
  have hc3 := edgePlaquette_cubes_three e
  unmodifiedFourCubeEdgeProduct (E e.2) (E (stepPos e.1 e.2))
    (θ (edgeCube e 0)) (θ (edgeCube e 1)) (θ (edgeCube e 2)) (θ (edgeCube e 3))
    (subCount_symm_eq (hc0.1 ▸ hc0.2 ▸ hv.2.1 ▸ hm (edgePlaquette e 0) 0))
    (subCount_symm_eq (hc0.1 ▸ hc0.2 ▸ hv.1 ▸ hm (edgePlaquette e 0) 3))
    (hc1.1 ▸ hc1.2 ▸ hv.2.2.1 ▸ hm (edgePlaquette e 1) 0)
    (hc1.1 ▸ hc1.2 ▸ hv.2.2.2.1 ▸ hm (edgePlaquette e 1) 1)
    (hc2.1 ▸ hc2.2 ▸ hv.2.2.2.2.1 ▸ hm (edgePlaquette e 2) 1)
    (hc2.1 ▸ hc2.2 ▸ hv.2.2.2.2.2.1 ▸ hm (edgePlaquette e 2) 2)
    (subCount_symm_eq (hc3.1 ▸ hc3.2 ▸ hv.2.2.2.2.2.2.2 ▸ hm (edgePlaquette e 3) 3))
    (subCount_symm_eq (hc3.1 ▸ hc3.2 ▸ hv.2.2.2.2.2.2.1 ▸ hm (edgePlaquette e 3) 2))

theorem unmodifiedEdgeProduct_def
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (m : LatticePlaquette Lx Ly Lz → ℕ)
    (hm : ∀ (p : LatticePlaquette Lx Ly Lz) (a : Fin 4),
      subCount (E (plaquetteVertex p a)) (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) = m p)
    (e : LatticeEdge Lx Ly Lz) :
    unmodifiedEdgeProduct E θ m hm e =
      unmodifiedFourCubeEdgeProduct (E e.2) (E (stepPos e.1 e.2))
        (θ (edgeCube e 0)) (θ (edgeCube e 1)) (θ (edgeCube e 2)) (θ (edgeCube e 3))
        (m₀₁ := m (edgePlaquette e 0)) (m₁₂ := m (edgePlaquette e 1))
        (m₂₃ := m (edgePlaquette e 2)) (m₃₀ := m (edgePlaquette e 3))
        (by
          have h := hm (edgePlaquette e 0) 0
          rw [subCount_symm]; rcases e with ⟨d, v⟩; fin_cases d <;> simpa using h)
        (by
          have h := hm (edgePlaquette e 0) 3
          rw [subCount_symm]; rcases e with ⟨d, v⟩; fin_cases d <;> simpa using h)
        (by have h := hm (edgePlaquette e 1) 0; rcases e with ⟨d, v⟩; fin_cases d <;> simpa using h)
        (by have h := hm (edgePlaquette e 1) 1; rcases e with ⟨d, v⟩; fin_cases d <;> simpa using h)
        (by have h := hm (edgePlaquette e 2) 1; rcases e with ⟨d, v⟩; fin_cases d <;> simpa using h)
        (by have h := hm (edgePlaquette e 2) 2; rcases e with ⟨d, v⟩; fin_cases d <;> simpa using h)
        (by
          have h := hm (edgePlaquette e 3) 3
          rw [subCount_symm]; rcases e with ⟨d, v⟩; fin_cases d <;> simpa using h)
        (by
          have h := hm (edgePlaquette e 3) 2
          rw [subCount_symm]; rcases e with ⟨d, v⟩; fin_cases d <;> simpa using h) := by rfl

private lemma unmodifiedLink_congr {m : ℕ} {Eva Evb Eva' Evb' : VertexEigenframe N}
    {θ₁ θ₂ θ₁' θ₂' : ℝ} (hEa : Eva = Eva') (hEb : Evb = Evb')
    (hθ₁ : θ₁ = θ₁') (hθ₂ : θ₂ = θ₂')
    {ha : subCount Eva θ₁ θ₂ = m} {hb : subCount Evb θ₁ θ₂ = m}
    {ha' : subCount Eva' θ₁' θ₂' = m} {hb' : subCount Evb' θ₁' θ₂' = m} :
    unmodifiedLink Eva Evb θ₁ θ₂ ha hb = unmodifiedLink Eva' Evb' θ₁' θ₂' ha' hb' := by
  subst hEa hEb hθ₁ hθ₂; rfl

private lemma det_overlapMatrix_ne_zero_of_eq {m : ℕ} {Eva Evb Eva' Evb' : VertexEigenframe N}
    {θ₁ θ₂ θ₁' θ₂' : ℝ} (hEa : Eva = Eva') (hEb : Evb = Evb')
    (hθ₁ : θ₁ = θ₁') (hθ₂ : θ₂ = θ₂')
    {ha : subCount Eva θ₁ θ₂ = m} {hb : subCount Evb θ₁ θ₂ = m}
    {ha' : subCount Eva' θ₁' θ₂' = m} {hb' : subCount Evb' θ₁' θ₂' = m}
    (h : (overlapMatrix Eva Evb θ₁ θ₂ ha hb).det ≠ 0) :
    (overlapMatrix Eva' Evb' θ₁' θ₂' ha' hb').det ≠ 0 := by
  subst hEa hEb hθ₁ hθ₂; exact h

private lemma overlapMatrix_swap_angles {m : ℕ} (Eva Evb : VertexEigenframe N) (θ₁ θ₂ : ℝ)
    (ha : subCount Eva θ₁ θ₂ = m) (hb : subCount Evb θ₁ θ₂ = m)
    (ha' : subCount Eva θ₂ θ₁ = m) (hb' : subCount Evb θ₂ θ₁ = m) :
    overlapMatrix Eva Evb θ₂ θ₁ ha' hb' = overlapMatrix Eva Evb θ₁ θ₂ ha hb := by
  ext i j
  simp only [overlapMatrix_apply, subEigenframeOf_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : (subIndices Eva θ₂ θ₁).orderEmbOfFin ((subCount_eq_card Eva θ₂ θ₁).trans ha') j =
      (subIndices Eva θ₁ θ₂).orderEmbOfFin ((subCount_eq_card Eva θ₁ θ₂).trans ha) j := by
    have huniq := Finset.orderEmbOfFin_unique ((subCount_eq_card Eva θ₂ θ₁).trans ha')
      (f := (subIndices Eva θ₁ θ₂).orderEmbOfFin ((subCount_eq_card Eva θ₁ θ₂).trans ha))
      (fun k ↦ by rw [subIndices_symm]; exact Finset.orderEmbOfFin_mem _ _ k)
      ((subIndices Eva θ₁ θ₂).orderEmbOfFin ((subCount_eq_card Eva θ₁ θ₂).trans ha)).strictMono
    exact congr_fun huniq.symm j
  have h2 : (subIndices Evb θ₂ θ₁).orderEmbOfFin ((subCount_eq_card Evb θ₂ θ₁).trans hb') i =
      (subIndices Evb θ₁ θ₂).orderEmbOfFin ((subCount_eq_card Evb θ₁ θ₂).trans hb) i := by
    have huniq := Finset.orderEmbOfFin_unique ((subCount_eq_card Evb θ₂ θ₁).trans hb')
      (f := (subIndices Evb θ₁ θ₂).orderEmbOfFin ((subCount_eq_card Evb θ₁ θ₂).trans hb))
      (fun k ↦ by rw [subIndices_symm]; exact Finset.orderEmbOfFin_mem _ _ k)
      ((subIndices Evb θ₁ θ₂).orderEmbOfFin ((subCount_eq_card Evb θ₁ θ₂).trans hb)).strictMono
    exact congr_fun huniq.symm i
  rw [h1, h2]

private lemma det_overlapMatrix_swap_vertices {m : ℕ} (Eva Evb : VertexEigenframe N) (θ₁ θ₂ : ℝ)
    (ha : subCount Eva θ₁ θ₂ = m) (hb : subCount Evb θ₁ θ₂ = m) :
    (overlapMatrix Evb Eva θ₁ θ₂ hb ha).det =
      star (overlapMatrix Eva Evb θ₁ θ₂ ha hb).det := by
  have hstar : overlapMatrix Evb Eva θ₁ θ₂ hb ha =
      (overlapMatrix Eva Evb θ₁ θ₂ ha hb)ᴴ := by
    ext i j
    simp only [overlapMatrix_apply, Matrix.conjTranspose_apply, star_sum, star_mul', star_star,
      mul_comm]
  rw [hstar, Matrix.det_conjTranspose]

private lemma unmodifiedLink_reverse_proportional {m : ℕ} (Eva Evb : VertexEigenframe N)
    (θ₁ θ₂ : ℝ) (ha : subCount Eva θ₁ θ₂ = m) (hb : subCount Evb θ₁ θ₂ = m)
    (ha' : subCount Eva θ₂ θ₁ = m) (hb' : subCount Evb θ₂ θ₁ = m)
    (hdet : (overlapMatrix Eva Evb θ₁ θ₂ ha hb).det ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      unmodifiedLink Evb Eva θ₂ θ₁ hb' ha' =
        (r : ℂ) * unmodifiedLink Eva Evb θ₁ θ₂ ha hb := by
  set z : ℂ := (overlapMatrix Eva Evb θ₁ θ₂ ha hb).det
  have hz : z ≠ 0 := hdet
  have hdet' : (overlapMatrix Evb Eva θ₂ θ₁ hb' ha').det = star z := by
    rw [overlapMatrix_swap_angles Evb Eva θ₁ θ₂ hb ha hb' ha',
      det_overlapMatrix_swap_vertices Eva Evb θ₁ θ₂ ha hb]
  have hsign : Real.sign (θ₂ - θ₁) = -Real.sign (θ₁ - θ₂) := by
    rw [← neg_sub θ₁ θ₂, Real.sign_neg]
  have hstar_eq : star z = ((‖z‖ ^ 2 : ℝ) : ℂ) * z⁻¹ := by
    have hmul : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      change starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ)
      rw [RCLike.conj_mul]; simp [sq]
    exact (eq_mul_inv_iff_mul_eq₀ hz).mpr hmul
  have hnorm_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  simp only [unmodifiedLink_def, hdet', hsign, complexUnitPow_neg, hstar_eq,
    complexUnitPow_mul, complexUnitPow_inv]
  rcases lt_trichotomy (Real.sign (θ₁ - θ₂)) 0 with hs | hs | hs
  · refine ⟨‖z‖ ^ 2, hnorm_pos, ?_⟩
    rw [complexUnitPow_of_neg hs, complexUnitPow_of_neg hs]
    simp [z, mul_comm]
  · refine ⟨1, zero_lt_one, ?_⟩
    simp [hs]
  · refine ⟨(‖z‖ ^ 2)⁻¹, inv_pos.mpr hnorm_pos, ?_⟩
    rw [complexUnitPow_of_pos hs, complexUnitPow_of_pos hs]
    simp [z, mul_comm]

/-- Edge regrouping identity modulo $2\pi$ (Eqs. (21)–(22)): the product of unmodified plaquette
holonomies equals the product over edges of the 4-plaquette edge products up to a strictly positive
real scalar factor. -/
theorem prod_unmodifiedPlaquetteHolonomy_eq_real_mul_prod_edgeProduct
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (m : LatticePlaquette Lx Ly Lz → ℕ)
    (hm : ∀ (p : LatticePlaquette Lx Ly Lz) (a : Fin 4),
      subCount (E (plaquetteVertex p a)) (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) = m p)
    (hdet : ∀ (p : LatticePlaquette Lx Ly Lz) (a : Fin 4),
      (overlapMatrix (E (plaquetteVertex p a)) (E (plaquetteVertex p (a + 1)))
        (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) (hm p a) (hm p (a + 1))).det ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      (∏ p : LatticePlaquette Lx Ly Lz, unmodifiedPlaquetteHolonomy E θ m hm p) =
        (r : ℂ) * (∏ e : LatticeEdge Lx Ly Lz, unmodifiedEdgeProduct E θ m hm e) := by
  let edgeSideTerm (y : LatticeEdge Lx Ly Lz × Fin 4) : ℂ :=
    have hv := edge_vertices_eq y.1
    have hc0 := edgePlaquette_cubes_zero y.1
    have hc1 := edgePlaquette_cubes_one y.1
    have hc2 := edgePlaquette_cubes_two y.1
    have hc3 := edgePlaquette_cubes_three y.1
    match y.2 with
    | 0 => unmodifiedLink (E y.1.2) (E (stepPos y.1.1 y.1.2))
        (θ (edgeCube y.1 0)) (θ (edgeCube y.1 1))
        (subCount_symm_eq (hc0.1 ▸ hc0.2 ▸ hv.2.1 ▸ hm (edgePlaquette y.1 0) 0))
        (subCount_symm_eq (hc0.1 ▸ hc0.2 ▸ hv.1 ▸ hm (edgePlaquette y.1 0) 3))
    | 1 => unmodifiedLink (E y.1.2) (E (stepPos y.1.1 y.1.2))
        (θ (edgeCube y.1 1)) (θ (edgeCube y.1 2))
        (hc1.1 ▸ hc1.2 ▸ hv.2.2.1 ▸ hm (edgePlaquette y.1 1) 0)
        (hc1.1 ▸ hc1.2 ▸ hv.2.2.2.1 ▸ hm (edgePlaquette y.1 1) 1)
    | 2 => unmodifiedLink (E y.1.2) (E (stepPos y.1.1 y.1.2))
        (θ (edgeCube y.1 2)) (θ (edgeCube y.1 3))
        (hc2.1 ▸ hc2.2 ▸ hv.2.2.2.2.1 ▸ hm (edgePlaquette y.1 2) 1)
        (hc2.1 ▸ hc2.2 ▸ hv.2.2.2.2.2.1 ▸ hm (edgePlaquette y.1 2) 2)
    | 3 => unmodifiedLink (E y.1.2) (E (stepPos y.1.1 y.1.2))
        (θ (edgeCube y.1 3)) (θ (edgeCube y.1 0))
        (subCount_symm_eq (hc3.1 ▸ hc3.2 ▸ hv.2.2.2.2.2.2.2 ▸ hm (edgePlaquette y.1 3) 3))
        (subCount_symm_eq (hc3.1 ▸ hc3.2 ▸ hv.2.2.2.2.2.2.1 ▸ hm (edgePlaquette y.1 3) 2))
  have hpair : ∀ x : LatticePlaquette Lx Ly Lz × Fin 4,
      ∃ r : ℝ, 0 < r ∧
        unmodifiedPlaquetteSideLink E θ m hm x.1 x.2 =
          (r : ℂ) * edgeSideTerm (plaquetteSideEquivEdgeIncidence x) := by
    rintro ⟨p, a⟩
    fin_cases a
    · rcases hy : plaquetteSideEquivEdgeIncidence (p, 0) with ⟨e, k⟩
      have hk : k = 1 :=
        congr_arg Prod.snd (hy.symm.trans (plaquetteSideEquivEdgeIncidence_apply_zero p))
      subst hk
      have hp : p = edgePlaquette e 1 := by
        have hsy := congr_arg plaquetteSideEquivEdgeIncidence.symm hy
        rw [Equiv.symm_apply_apply, plaquetteSideEquivEdgeIncidence_symm_apply_one] at hsy
        exact congr_arg Prod.fst hsy
      subst hp
      rw [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, hy]
      have hv := edge_vertices_eq e
      have hc1 := edgePlaquette_cubes_one e
      refine ⟨1, zero_lt_one, ?_⟩
      rw [Complex.ofReal_one, one_mul]
      exact unmodifiedLink_congr (congr_arg E hv.2.2.1) (congr_arg E hv.2.2.2.1)
        (congr_arg θ hc1.1) (congr_arg θ hc1.2)
    · rcases hy : plaquetteSideEquivEdgeIncidence (p, 1) with ⟨e, k⟩
      have hk : k = 2 :=
        congr_arg Prod.snd (hy.symm.trans (plaquetteSideEquivEdgeIncidence_apply_one p))
      subst hk
      have hp : p = edgePlaquette e 2 := by
        have hsy := congr_arg plaquetteSideEquivEdgeIncidence.symm hy
        rw [Equiv.symm_apply_apply, plaquetteSideEquivEdgeIncidence_symm_apply_two] at hsy
        exact congr_arg Prod.fst hsy
      subst hp
      rw [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, hy]
      have hv := edge_vertices_eq e
      have hc2 := edgePlaquette_cubes_two e
      refine ⟨1, zero_lt_one, ?_⟩
      rw [Complex.ofReal_one, one_mul]
      exact unmodifiedLink_congr (congr_arg E hv.2.2.2.2.1) (congr_arg E hv.2.2.2.2.2.1)
        (congr_arg θ hc2.1) (congr_arg θ hc2.2)
    · rcases hy : plaquetteSideEquivEdgeIncidence (p, 2) with ⟨e, k⟩
      have hk : k = 3 :=
        congr_arg Prod.snd (hy.symm.trans (plaquetteSideEquivEdgeIncidence_apply_two p))
      subst hk
      have hp : p = edgePlaquette e 3 := by
        have hsy := congr_arg plaquetteSideEquivEdgeIncidence.symm hy
        rw [Equiv.symm_apply_apply, plaquetteSideEquivEdgeIncidence_symm_apply_three] at hsy
        exact congr_arg Prod.fst hsy
      subst hp
      rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, hy]
      have hv := edge_vertices_eq e
      have hc3 := edgePlaquette_cubes_three e
      have ha_eq := subCount_symm_eq
        (hc3.1 ▸ hc3.2 ▸ hv.2.2.2.2.2.2.2 ▸ hm (edgePlaquette e 3) 3)
      have hb_eq := subCount_symm_eq
        (hc3.1 ▸ hc3.2 ▸ hv.2.2.2.2.2.2.1 ▸ hm (edgePlaquette e 3) 2)
      have hside_eq : unmodifiedPlaquetteSideLink E θ m hm (edgePlaquette e 3) 2 =
          unmodifiedLink (E (stepPos e.1 e.2)) (E e.2)
            (θ (edgeCube e 0)) (θ (edgeCube e 3))
            (hc3.1 ▸ hc3.2 ▸ hv.2.2.2.2.2.2.1 ▸ hm (edgePlaquette e 3) 2)
            (hc3.1 ▸ hc3.2 ▸ hv.2.2.2.2.2.2.2 ▸ hm (edgePlaquette e 3) 3) :=
        unmodifiedLink_congr (congr_arg E hv.2.2.2.2.2.2.1) (congr_arg E hv.2.2.2.2.2.2.2)
          (congr_arg θ hc3.1) (congr_arg θ hc3.2)
      have hdet3 : (overlapMatrix (E e.2) (E (stepPos e.1 e.2))
          (θ (edgeCube e 3)) (θ (edgeCube e 0)) ha_eq hb_eq).det ≠ 0 := by
        have hd := det_overlapMatrix_ne_zero_of_eq
          (ha' := hc3.1 ▸ hc3.2 ▸ hv.2.2.2.2.2.2.1 ▸ hm (edgePlaquette e 3) 2)
          (hb' := hc3.1 ▸ hc3.2 ▸ hv.2.2.2.2.2.2.2 ▸ hm (edgePlaquette e 3) 3)
          (congr_arg E hv.2.2.2.2.2.2.1) (congr_arg E hv.2.2.2.2.2.2.2)
          (congr_arg θ hc3.1) (congr_arg θ hc3.2) (hdet (edgePlaquette e 3) 2)
        rw [overlapMatrix_swap_angles (E (stepPos e.1 e.2)) (E e.2)
          (θ (edgeCube e 3)) (θ (edgeCube e 0)) hb_eq ha_eq _ _,
          det_overlapMatrix_swap_vertices] at hd
        exact fun h0 ↦ hd (by simp [h0])
      obtain ⟨r, hr, hrev⟩ := unmodifiedLink_reverse_proportional (E e.2) (E (stepPos e.1 e.2))
        (θ (edgeCube e 3)) (θ (edgeCube e 0)) ha_eq hb_eq _ _ hdet3
      exact ⟨r, hr, hside_eq.trans hrev⟩
    · rcases hy : plaquetteSideEquivEdgeIncidence (p, 3) with ⟨e, k⟩
      have hk : k = 0 :=
        congr_arg Prod.snd (hy.symm.trans (plaquetteSideEquivEdgeIncidence_apply_three p))
      subst hk
      have hp : p = edgePlaquette e 0 := by
        have hsy := congr_arg plaquetteSideEquivEdgeIncidence.symm hy
        rw [Equiv.symm_apply_apply, plaquetteSideEquivEdgeIncidence_symm_apply_zero] at hsy
        exact congr_arg Prod.fst hsy
      subst hp
      rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, hy]
      have hv := edge_vertices_eq e
      have hc0 := edgePlaquette_cubes_zero e
      have ha_eq := subCount_symm_eq (hc0.1 ▸ hc0.2 ▸ hv.2.1 ▸ hm (edgePlaquette e 0) 0)
      have hb_eq := subCount_symm_eq (hc0.1 ▸ hc0.2 ▸ hv.1 ▸ hm (edgePlaquette e 0) 3)
      have hside_eq : unmodifiedPlaquetteSideLink E θ m hm (edgePlaquette e 0) 3 =
          unmodifiedLink (E (stepPos e.1 e.2)) (E e.2)
            (θ (edgeCube e 1)) (θ (edgeCube e 0))
            (hc0.1 ▸ hc0.2 ▸ hv.1 ▸ hm (edgePlaquette e 0) 3)
            (hc0.1 ▸ hc0.2 ▸ hv.2.1 ▸ hm (edgePlaquette e 0) 0) :=
        unmodifiedLink_congr (congr_arg E hv.1) (congr_arg E hv.2.1)
          (congr_arg θ hc0.1) (congr_arg θ hc0.2)
      have hdet0 : (overlapMatrix (E e.2) (E (stepPos e.1 e.2))
          (θ (edgeCube e 0)) (θ (edgeCube e 1)) ha_eq hb_eq).det ≠ 0 := by
        have hd := det_overlapMatrix_ne_zero_of_eq
          (ha' := hc0.1 ▸ hc0.2 ▸ hv.1 ▸ hm (edgePlaquette e 0) 3)
          (hb' := hc0.1 ▸ hc0.2 ▸ hv.2.1 ▸ hm (edgePlaquette e 0) 0)
          (congr_arg E hv.1) (congr_arg E hv.2.1)
          (congr_arg θ hc0.1) (congr_arg θ hc0.2) (hdet (edgePlaquette e 0) 3)
        rw [overlapMatrix_swap_angles (E (stepPos e.1 e.2)) (E e.2)
          (θ (edgeCube e 0)) (θ (edgeCube e 1)) hb_eq ha_eq _ _,
          det_overlapMatrix_swap_vertices] at hd
        exact fun h0 ↦ hd (by simp [h0])
      obtain ⟨r, hr, hrev⟩ := unmodifiedLink_reverse_proportional (E e.2) (E (stepPos e.1 e.2))
        (θ (edgeCube e 0)) (θ (edgeCube e 1)) ha_eq hb_eq _ _ hdet0
      exact ⟨r, hr, hside_eq.trans hrev⟩
  choose r_side hr_pos hr_eq using hpair
  refine ⟨∏ x : LatticePlaquette Lx Ly Lz × Fin 4, r_side x,
    Finset.prod_pos fun x _ ↦ hr_pos x, ?_⟩
  have hprod_p : (∏ p : LatticePlaquette Lx Ly Lz, unmodifiedPlaquetteHolonomy E θ m hm p) =
      ∏ x : LatticePlaquette Lx Ly Lz × Fin 4, unmodifiedPlaquetteSideLink E θ m hm x.1 x.2 := by
    conv_rhs => rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [unmodifiedPlaquetteHolonomy, Fin.prod_univ_four]
    ring
  rw [hprod_p]
  simp_rw [hr_eq, Finset.prod_mul_distrib, Complex.ofReal_prod]
  congr 1
  calc
    (∏ x : LatticePlaquette Lx Ly Lz × Fin 4, edgeSideTerm (plaquetteSideEquivEdgeIncidence x))
      = ∏ y : LatticeEdge Lx Ly Lz × Fin 4, edgeSideTerm y :=
          Fintype.prod_equiv plaquetteSideEquivEdgeIncidence
            (fun x ↦ edgeSideTerm (plaquetteSideEquivEdgeIncidence x)) edgeSideTerm (fun _ ↦ rfl)
    _ = ∏ e : LatticeEdge Lx Ly Lz, unmodifiedEdgeProduct E θ m hm e := by
          rw [Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun e _ ↦ ?_
          simp only [unmodifiedEdgeProduct, unmodifiedFourCubeEdgeProduct, edgeSideTerm,
            Fin.prod_univ_four]

/-- Exponential identity $\exp(i \sum_p \Phi_p) = \prod_e \frac{E_{\mathrm{unmod}}(e)}
{\|E_{\mathrm{unmod}}(e)\|}$ (Eqs. (21)–(22) modulo $2\pi$). -/
theorem exp_I_mul_sum_unmodifiedPlaquetteFlux
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (m : LatticePlaquette Lx Ly Lz → ℕ)
    (hm : ∀ (p : LatticePlaquette Lx Ly Lz) (a : Fin 4),
      subCount (E (plaquetteVertex p a)) (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) = m p)
    (hdet : ∀ (p : LatticePlaquette Lx Ly Lz) (a : Fin 4),
      (overlapMatrix (E (plaquetteVertex p a)) (E (plaquetteVertex p (a + 1)))
        (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) (hm p a) (hm p (a + 1))).det ≠ 0) :
    Complex.exp (Complex.I * ∑ p : LatticePlaquette Lx Ly Lz,
        (unmodifiedPlaquetteFlux E θ m hm p : ℂ)) =
      ∏ e : LatticeEdge Lx Ly Lz,
        unmodifiedEdgeProduct E θ m hm e / ‖unmodifiedEdgeProduct E θ m hm e‖ := by
  have hhol_ne : ∀ p : LatticePlaquette Lx Ly Lz,
      unmodifiedPlaquetteHolonomy E θ m hm p ≠ 0 := by
    intro p
    simp only [unmodifiedPlaquetteHolonomy, unmodifiedPlaquetteSideLink, unmodifiedLink_def]
    have hside (a : Fin 4) : complexUnitPow
        (overlapMatrix (E (plaquetteVertex p a)) (E (plaquetteVertex p (a + 1)))
          (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) (hm p a) (hm p (a + 1))).det
        (Real.sign (θ (plaquettePosCube p) - θ (plaquetteNegCube p))) ≠ 0 := by
      rcases lt_trichotomy
          (Real.sign (θ (plaquettePosCube p) - θ (plaquetteNegCube p))) 0 with hs | hs | hs
      · rw [complexUnitPow_of_neg hs]; exact inv_ne_zero (hdet p a)
      · rw [hs, complexUnitPow_zero]; exact one_ne_zero
      · rw [complexUnitPow_of_pos hs]; exact hdet p a
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hside 3) (hside 2)) (hside 1)) (hside 0)
  have hexp_p : Complex.exp (Complex.I * ∑ p : LatticePlaquette Lx Ly Lz,
      (unmodifiedPlaquetteFlux E θ m hm p : ℂ)) =
      ∏ p : LatticePlaquette Lx Ly Lz,
        unmodifiedPlaquetteHolonomy E θ m hm p / ‖unmodifiedPlaquetteHolonomy E θ m hm p‖ := by
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hnorm_ne : (‖unmodifiedPlaquetteHolonomy E θ m hm p‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hhol_ne p))
    apply eq_div_of_mul_eq hnorm_ne
    rw [mul_comm (Complex.exp _), mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I (unmodifiedPlaquetteHolonomy E θ m hm p)
  rw [hexp_p, Finset.prod_div_distrib, ← Complex.ofReal_prod]
  obtain ⟨r, hr, hprod⟩ :=
    prod_unmodifiedPlaquetteHolonomy_eq_real_mul_prod_edgeProduct E θ m hm hdet
  have hnorm_prod : (∏ p : LatticePlaquette Lx Ly Lz, ‖unmodifiedPlaquetteHolonomy E θ m hm p‖) =
      r * ‖∏ e : LatticeEdge Lx Ly Lz, unmodifiedEdgeProduct E θ m hm e‖ := by
    rw [← norm_prod, hprod, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  rw [hprod, hnorm_prod, Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr.ne'), Finset.prod_div_distrib,
    ← Complex.ofReal_prod, norm_prod]

end LatticeUnmodified

/-! ### 5. Off-Diagonal Block-Determinant Obstruction to Quantization (Eq. (23)) -/

private lemma subIndices_split_of_lt {N : ℕ} (E : VertexEigenframe N) {θ₀ θ₁ θ₂ : ℝ}
    (h₀₁ : θ₀ < θ₁) (h₁₂ : θ₁ < θ₂) (hgap₁ : ∀ n : Fin N, branchArg 0 (E.eigval n) ≠ θ₁) :
    subIndices E θ₀ θ₂ = subIndices E θ₀ θ₁ ∪ subIndices E θ₁ θ₂ ∧
      Disjoint (subIndices E θ₀ θ₁) (subIndices E θ₁ θ₂) ∧
      ∀ n₁ ∈ subIndices E θ₀ θ₁, ∀ n₂ ∈ subIndices E θ₁ θ₂, n₁ < n₂ := by
  have h₀₂ : θ₀ < θ₂ := h₀₁.trans h₁₂
  refine ⟨?_, ?_, ?_⟩
  · ext n
    simp only [mem_subIndices, min_eq_left h₀₂.le, max_eq_right h₀₂.le,
      min_eq_left h₀₁.le, max_eq_right h₀₁.le, min_eq_left h₁₂.le, max_eq_right h₁₂.le,
      Finset.mem_union]
    constructor
    · rintro ⟨hlo, hhi⟩
      rcases lt_or_gt_of_ne (hgap₁ n) with hlt | hgt
      · exact Or.inl ⟨hlo, hlt⟩
      · exact Or.inr ⟨hgt, hhi⟩
    · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
      · exact ⟨hlo, hhi.trans h₁₂⟩
      · exact ⟨h₀₁.trans hlo, hhi⟩
  · rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [mem_subIndices, min_eq_left h₀₁.le, max_eq_right h₀₁.le,
      min_eq_left h₁₂.le, max_eq_right h₁₂.le] at hn₁ hn₂
    linarith [hn₁.2, hn₂.1]
  · intro n₁ hn₁ n₂ hn₂
    simp only [mem_subIndices, min_eq_left h₀₁.le, max_eq_right h₀₁.le,
      min_eq_left h₁₂.le, max_eq_right h₁₂.le] at hn₁ hn₂
    by_contra hle
    push Not at hle
    have hmono := E.eigval_angle_mono hle
    linarith [hn₁.2, hn₂.1]

/-- Additivity of eigenvalue counts across an intermediate $\theta_1$-gap:
`subCount E θ₀ θ₂ = subCount E θ₀ θ₁ + subCount E θ₁ θ₂`. -/
theorem subCount_split_of_lt {N : ℕ} (E : VertexEigenframe N) {θ₀ θ₁ θ₂ : ℝ}
    (h₀₁ : θ₀ < θ₁) (h₁₂ : θ₁ < θ₂) (hgap₁ : ∀ n : Fin N, branchArg 0 (E.eigval n) ≠ θ₁) :
    subCount E θ₀ θ₂ = subCount E θ₀ θ₁ + subCount E θ₁ θ₂ := by
  obtain ⟨hu, hdisj, _⟩ := subIndices_split_of_lt E h₀₁ h₁₂ hgap₁
  simp only [← subCount_eq_card, hu, Finset.card_union_of_disjoint hdisj]

private lemma finSumFinEquiv_lt_of_inl_inr {m₁ m₂ : ℕ} (k : Fin m₁) (l : Fin m₂) :
    finSumFinEquiv (Sum.inl k) < finSumFinEquiv (Sum.inr l) := by
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def, Fin.val_castAdd,
    Fin.val_natAdd]
  omega

private lemma subEigenframe_split_of_lt {N m₁ m₂ : ℕ} (E : VertexEigenframe N) {θ₀ θ₁ θ₂ : ℝ}
    (h₀₁ : θ₀ < θ₁) (h₁₂ : θ₁ < θ₂) (hgap₁ : ∀ n : Fin N, branchArg 0 (E.eigval n) ≠ θ₁)
    (hm₁ : subCount E θ₀ θ₁ = m₁) (hm₂ : subCount E θ₁ θ₂ = m₂)
    (hm₀₂ : subCount E θ₀ θ₂ = m₁ + m₂) :
    subEigenframeOf E θ₀ θ₂ hm₀₂ =
      Matrix.of fun (i : Fin N) (j : Fin (m₁ + m₂)) ↦
        Sum.elim (subEigenframeOf E θ₀ θ₁ hm₁ i) (subEigenframeOf E θ₁ θ₂ hm₂ i)
          (finSumFinEquiv.symm j) := by
  obtain ⟨hu, _, hlt_ord⟩ := subIndices_split_of_lt E h₀₁ h₁₂ hgap₁
  let f : Fin (m₁ + m₂) → Fin N := fun j ↦
    Sum.elim ((subIndices E θ₀ θ₁).orderEmbOfFin ((subCount_eq_card E θ₀ θ₁).trans hm₁))
      ((subIndices E θ₁ θ₂).orderEmbOfFin ((subCount_eq_card E θ₁ θ₂).trans hm₂))
      (finSumFinEquiv.symm j)
  have hf_mem : ∀ j, f j ∈ subIndices E θ₀ θ₂ := by
    intro j
    rw [hu, Finset.mem_union]
    rcases hx : finSumFinEquiv.symm j with k₁ | k₂
    · left; simp only [f, hx, Sum.elim_inl]; exact Finset.orderEmbOfFin_mem _ _ k₁
    · right; simp only [f, hx, Sum.elim_inr]; exact Finset.orderEmbOfFin_mem _ _ k₂
  have hf_mono : StrictMono f := by
    intro j₁ j₂ hj
    rcases hx₁ : finSumFinEquiv.symm j₁ with k₁ | k₂ <;>
      rcases hx₂ : finSumFinEquiv.symm j₂ with l₁ | l₂
    · have hj₁ : j₁ = finSumFinEquiv (Sum.inl k₁) := (Equiv.symm_apply_eq _).mp hx₁
      have hj₂ : j₂ = finSumFinEquiv (Sum.inl l₁) := (Equiv.symm_apply_eq _).mp hx₂
      rw [hj₁, hj₂] at hj
      have hk : k₁ < l₁ := by
        rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left, Fin.lt_def,
          Fin.val_castAdd, Fin.val_castAdd] at hj
        exact Fin.lt_def.mpr hj
      simp only [f, hx₁, hx₂, Sum.elim_inl]
      exact ((subIndices E θ₀ θ₁).orderEmbOfFin ((subCount_eq_card E θ₀ θ₁).trans hm₁)).strictMono
        hk
    · simp only [f, hx₁, hx₂, Sum.elim_inl, Sum.elim_inr]
      exact hlt_ord _ (Finset.orderEmbOfFin_mem _ _ k₁) _ (Finset.orderEmbOfFin_mem _ _ l₂)
    · have hj₁ : j₁ = finSumFinEquiv (Sum.inr k₂) := (Equiv.symm_apply_eq _).mp hx₁
      have hj₂ : j₂ = finSumFinEquiv (Sum.inl l₁) := (Equiv.symm_apply_eq _).mp hx₂
      rw [hj₁, hj₂] at hj
      exact absurd (hj.trans (finSumFinEquiv_lt_of_inl_inr l₁ k₂)) (lt_irrefl _)
    · have hj₁ : j₁ = finSumFinEquiv (Sum.inr k₂) := (Equiv.symm_apply_eq _).mp hx₁
      have hj₂ : j₂ = finSumFinEquiv (Sum.inr l₂) := (Equiv.symm_apply_eq _).mp hx₂
      rw [hj₁, hj₂] at hj
      have hk : k₂ < l₂ := by
        rw [finSumFinEquiv_apply_right, finSumFinEquiv_apply_right, Fin.lt_def,
          Fin.val_natAdd, Fin.val_natAdd] at hj
        exact Fin.lt_def.mpr (by omega)
      simp only [f, hx₁, hx₂, Sum.elim_inr]
      exact ((subIndices E θ₁ θ₂).orderEmbOfFin ((subCount_eq_card E θ₁ θ₂).trans hm₂)).strictMono
        hk
  have huniq := Finset.orderEmbOfFin_unique ((subCount_eq_card E θ₀ θ₂).trans hm₀₂)
    hf_mem hf_mono
  ext i j
  simp only [subEigenframeOf_apply, Matrix.of_apply]
  rw [← congr_fun huniq j]
  rcases hx : finSumFinEquiv.symm j with k₁ | k₂ <;> simp [f, hx]

/-- Off-diagonal block-determinant obstruction (Eq. (23)): when $\theta_0 < \theta_1 < \theta_2 =
\theta_3$ with a $\theta_1$-gap at $v_a, v_b$, $\gamma_{\theta_0, \theta_2}$ splits into
$(\gamma_{\theta_0, \theta_1} \mid \gamma_{\theta_1, \theta_2})$ and the 4-plaquette edge product
equals the block-determinant ratio
$\det \begin{pmatrix} A & B \\ C & D \end{pmatrix} / (\det A \det D)$. -/
theorem unmodifiedEdgeProduct_block_ratio {N m₁ m₂ : ℕ} (Eva Evb : VertexEigenframe N)
    {θ₀ θ₁ θ₂ : ℝ} (h₀₁ : θ₀ < θ₁) (h₁₂ : θ₁ < θ₂)
    (hgap_a : ∀ n : Fin N, branchArg 0 (Eva.eigval n) ≠ θ₁)
    (hgap_b : ∀ n : Fin N, branchArg 0 (Evb.eigval n) ≠ θ₁)
    (ha₁ : subCount Eva θ₀ θ₁ = m₁) (hb₁ : subCount Evb θ₀ θ₁ = m₁)
    (ha₂ : subCount Eva θ₁ θ₂ = m₂) (hb₂ : subCount Evb θ₁ θ₂ = m₂) :
    let ha₀₂ : subCount Eva θ₂ θ₀ = m₁ + m₂ :=
      (subCount_symm Eva θ₀ θ₂).trans
        ((subCount_split_of_lt Eva h₀₁ h₁₂ hgap_a).trans (congr_arg₂ (· + ·) ha₁ ha₂))
    let hb₀₂ : subCount Evb θ₂ θ₀ = m₁ + m₂ :=
      (subCount_symm Evb θ₀ θ₂).trans
        ((subCount_split_of_lt Evb h₀₁ h₁₂ hgap_b).trans (congr_arg₂ (· + ·) hb₁ hb₂))
    let A : Matrix (Fin m₁) (Fin m₁) ℂ := overlapMatrix Eva Evb θ₀ θ₁ ha₁ hb₁
    let B : Matrix (Fin m₁) (Fin m₂) ℂ :=
      (subEigenframeOf Evb θ₀ θ₁ hb₁)ᴴ * subEigenframeOf Eva θ₁ θ₂ ha₂
    let C : Matrix (Fin m₂) (Fin m₁) ℂ :=
      (subEigenframeOf Evb θ₁ θ₂ hb₂)ᴴ * subEigenframeOf Eva θ₀ θ₁ ha₁
    let D : Matrix (Fin m₂) (Fin m₂) ℂ := overlapMatrix Eva Evb θ₁ θ₂ ha₂ hb₂
    unmodifiedFourCubeEdgeProduct Eva Evb θ₀ θ₁ θ₂ θ₂
      ha₁ hb₁ ha₂ hb₂ (subCount_self Eva θ₂) (subCount_self Evb θ₂) ha₀₂ hb₀₂ =
      (Matrix.fromBlocks A B C D).det / (A.det * D.det) := by
  intro ha₀₂ hb₀₂ A B C D
  have h₀₂ : θ₀ < θ₂ := h₀₁.trans h₁₂
  have ha₀₂' : subCount Eva θ₀ θ₂ = m₁ + m₂ := (subCount_symm Eva θ₀ θ₂).symm.trans ha₀₂
  have hb₀₂' : subCount Evb θ₀ θ₂ = m₁ + m₂ := (subCount_symm Evb θ₀ θ₂).symm.trans hb₀₂
  have hmat_eq : (overlapMatrix Eva Evb θ₂ θ₀ ha₀₂ hb₀₂).submatrix
      finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks A B C D := by
    rw [overlapMatrix_swap_angles Eva Evb θ₀ θ₂ ha₀₂' hb₀₂' ha₀₂ hb₀₂]
    have hsp_a := subEigenframe_split_of_lt Eva h₀₁ h₁₂ hgap_a ha₁ ha₂ ha₀₂'
    have hsp_b := subEigenframe_split_of_lt Evb h₀₁ h₁₂ hgap_b hb₁ hb₂ hb₀₂'
    ext (i₁ | i₂) (j₁ | j₂) <;>
      simp only [Matrix.submatrix_apply, overlapMatrix_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, hsp_a, hsp_b, Matrix.of_apply, Equiv.symm_apply_apply,
        Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, A, B, C, D]
  have hdet_eq : (overlapMatrix Eva Evb θ₂ θ₀ ha₀₂ hb₀₂).det =
      (Matrix.fromBlocks A B C D).det := by
    rw [← hmat_eq, Matrix.det_submatrix_equiv_self]
  simp only [unmodifiedFourCubeEdgeProduct, unmodifiedLink_def,
    Real.sign_of_neg (sub_neg.mpr h₀₁), Real.sign_of_neg (sub_neg.mpr h₁₂),
    sub_self, Real.sign_zero, Real.sign_of_pos (sub_pos.mpr h₀₂),
    complexUnitPow_neg_one, complexUnitPow_zero, complexUnitPow_one, mul_one, hdet_eq]
  change A.det⁻¹ * D.det⁻¹ * (Matrix.fromBlocks A B C D).det =
    (Matrix.fromBlocks A B C D).det / (A.det * D.det)
  rw [div_eq_mul_inv, mul_inv, mul_comm (A.det⁻¹ * D.det⁻¹)]

private noncomputable def counterQ₁ : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (3 : ℂ) / 5
    | 0, 1 => (4 : ℂ) / 5
    | 1, 0 => -(4 : ℂ) / 5
    | 1, 1 => (3 : ℂ) / 5
    | 2, 2 => 1
    | _, _ => 0

private noncomputable def counterQ₂ : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 1, 1 => (3 : ℂ) / 5
    | 1, 2 => ((4 : ℂ) / 5) * Complex.I
    | 2, 1 => ((4 : ℂ) / 5) * Complex.I
    | 2, 2 => (3 : ℂ) / 5
    | _, _ => 0

private noncomputable def counterQ₃ : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (3 : ℂ) / 5
    | 0, 2 => (4 : ℂ) / 5
    | 1, 1 => 1
    | 2, 0 => -(4 : ℂ) / 5
    | 2, 2 => (3 : ℂ) / 5
    | _, _ => 0

private noncomputable def counterexampleUnitary3 : Matrix.unitaryGroup (Fin 3) ℂ :=
  have hQ₁ : counterQ₁ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [counterQ₁, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three, map_ofNat] <;>
      norm_num
  have hQ₂ : counterQ₂ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [counterQ₂, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three, map_ofNat,
        Complex.conj_I] <;> ring_nf <;> norm_num [Complex.I_sq]
  have hQ₃ : counterQ₃ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [counterQ₃, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three, map_ofNat] <;>
      norm_num
  star (⟨counterQ₃, hQ₃⟩ * ⟨counterQ₂, hQ₂⟩ * ⟨counterQ₁, hQ₁⟩)

private noncomputable def counterexampleFrameA : VertexEigenframe 3 where
  eigvec := 1
  eigval := ![Complex.exp (Complex.I * (Real.pi / 2 : ℝ)),
    Complex.exp (Complex.I * (5 * Real.pi / 4 : ℝ)),
    Complex.exp (Complex.I * (7 * Real.pi / 4 : ℝ))]
  eigval_norm_one := by
    intro n
    have hexp (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    fin_cases n
    · simpa using hexp (Real.pi / 2)
    · simpa using hexp (5 * Real.pi / 4)
    · simpa using hexp (7 * Real.pi / 4)
  eigval_angle_mono := by
    have ha0 := branchArg_zero_eq_exp_I_mul (φ := Real.pi / 2)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have ha1 := branchArg_zero_eq_exp_I_mul (φ := 5 * Real.pi / 4)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have ha2 := branchArg_zero_eq_exp_I_mul (φ := 7 * Real.pi / 4)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    intro i j hij; fin_cases i <;> fin_cases j <;>
      simp_all [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
      linarith [Real.pi_pos]

private noncomputable def counterexampleFrameB : VertexEigenframe 3 where
  eigvec := counterexampleUnitary3
  eigval := counterexampleFrameA.eigval
  eigval_norm_one := counterexampleFrameA.eigval_norm_one
  eigval_angle_mono := counterexampleFrameA.eigval_angle_mono

/-- Explicit $3 \times 3$ unitary counterexample demonstrating that the unmodified 4-plaquette edge
product can have nonzero imaginary part (and nonzero principal argument), explaining why
$\frac{1}{2\pi} \sum_p \Phi_p$ is not generally quantized (Eq. (23)). -/
theorem exists_unmodifiedEdgeProduct_not_real :
    ∃ (N m₁ m₂ : ℕ) (Eva Evb : VertexEigenframe N) (θ₀ θ₁ θ₂ : ℝ)
      (ha₁ : subCount Eva θ₀ θ₁ = m₁) (hb₁ : subCount Evb θ₀ θ₁ = m₁)
      (ha₂ : subCount Eva θ₁ θ₂ = m₂) (hb₂ : subCount Evb θ₁ θ₂ = m₂)
      (ha₀₂ : subCount Eva θ₂ θ₀ = m₁ + m₂) (hb₀₂ : subCount Evb θ₂ θ₀ = m₁ + m₂),
      (unmodifiedFourCubeEdgeProduct Eva Evb θ₀ θ₁ θ₂ θ₂
        ha₁ hb₁ ha₂ hb₂ (subCount_self Eva θ₂) (subCount_self Evb θ₂) ha₀₂ hb₀₂).im ≠ 0 ∧
      Complex.arg (unmodifiedFourCubeEdgeProduct Eva Evb θ₀ θ₁ θ₂ θ₂
        ha₁ hb₁ ha₂ hb₂ (subCount_self Eva θ₂) (subCount_self Evb θ₂) ha₀₂ hb₀₂) ≠ 0 := by
  have ha0 : branchArg 0 (counterexampleFrameA.eigval 0) = Real.pi / 2 :=
    branchArg_zero_eq_exp_I_mul (φ := Real.pi / 2)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have ha1 : branchArg 0 (counterexampleFrameA.eigval 1) = 5 * Real.pi / 4 :=
    branchArg_zero_eq_exp_I_mul (φ := 5 * Real.pi / 4)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have ha2 : branchArg 0 (counterexampleFrameA.eigval 2) = 7 * Real.pi / 4 :=
    branchArg_zero_eq_exp_I_mul (φ := 7 * Real.pi / 4)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsub1_eq : subIndices counterexampleFrameA 0 Real.pi = {0} := by
    have hlt0 : (0 : ℝ) < Real.pi := Real.pi_pos
    ext n; simp only [mem_subIndices, min_eq_left hlt0.le, max_eq_right hlt0.le,
      Finset.mem_singleton]
    fin_cases n
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩; change 0 < branchArg 0 (counterexampleFrameA.eigval 0) ∧
        branchArg 0 (counterexampleFrameA.eigval 0) < Real.pi; rw [ha0]; constructor <;> linarith
    · refine ⟨fun h ↦ ?_, fun h ↦ by cases h⟩
      change 0 < branchArg 0 (counterexampleFrameA.eigval 1) ∧
        branchArg 0 (counterexampleFrameA.eigval 1) < Real.pi at h; rw [ha1] at h; linarith
    · refine ⟨fun h ↦ ?_, fun h ↦ by cases h⟩
      change 0 < branchArg 0 (counterexampleFrameA.eigval 2) ∧
        branchArg 0 (counterexampleFrameA.eigval 2) < Real.pi at h; rw [ha2] at h; linarith
  have hsub2_eq : subIndices counterexampleFrameA Real.pi (3 * Real.pi / 2) = {1} := by
    have hlt : Real.pi < 3 * Real.pi / 2 := by linarith [Real.pi_pos]
    ext n; simp only [mem_subIndices, min_eq_left hlt.le, max_eq_right hlt.le,
      Finset.mem_singleton]
    fin_cases n
    · refine ⟨fun h ↦ ?_, fun h ↦ by cases h⟩
      change Real.pi < branchArg 0 (counterexampleFrameA.eigval 0) ∧
        branchArg 0 (counterexampleFrameA.eigval 0) < 3 * Real.pi / 2 at h
      rw [ha0] at h; linarith
    · refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
      change Real.pi < branchArg 0 (counterexampleFrameA.eigval 1) ∧
        branchArg 0 (counterexampleFrameA.eigval 1) < 3 * Real.pi / 2
      rw [ha1]; constructor <;> linarith
    · refine ⟨fun h ↦ ?_, fun h ↦ by cases h⟩
      change Real.pi < branchArg 0 (counterexampleFrameA.eigval 2) ∧
        branchArg 0 (counterexampleFrameA.eigval 2) < 3 * Real.pi / 2 at h
      rw [ha2] at h; linarith
  have hsub12_eq : subIndices counterexampleFrameA (3 * Real.pi / 2) 0 = {0, 1} := by
    have hlt0 : (0 : ℝ) < 3 * Real.pi / 2 := by linarith [Real.pi_pos]
    ext n; simp only [mem_subIndices, min_eq_right hlt0.le, max_eq_left hlt0.le,
      Finset.mem_insert, Finset.mem_singleton]
    fin_cases n
    · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ?_⟩
      change 0 < branchArg 0 (counterexampleFrameA.eigval 0) ∧
        branchArg 0 (counterexampleFrameA.eigval 0) < 3 * Real.pi / 2
      rw [ha0]; constructor <;> linarith
    · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ?_⟩
      change 0 < branchArg 0 (counterexampleFrameA.eigval 1) ∧
        branchArg 0 (counterexampleFrameA.eigval 1) < 3 * Real.pi / 2
      rw [ha1]; constructor <;> linarith
    · refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> cases h⟩
      change 0 < branchArg 0 (counterexampleFrameA.eigval 2) ∧
        branchArg 0 (counterexampleFrameA.eigval 2) < 3 * Real.pi / 2 at h
      rw [ha2] at h; linarith
  have hcA1 : subCount counterexampleFrameA 0 Real.pi = 1 := by
    rw [← subCount_eq_card, hsub1_eq, Finset.card_singleton]
  have hcB1 : subCount counterexampleFrameB 0 Real.pi = 1 := hcA1
  have hcA2 : subCount counterexampleFrameA Real.pi (3 * Real.pi / 2) = 1 := by
    rw [← subCount_eq_card, hsub2_eq, Finset.card_singleton]
  have hcB2 : subCount counterexampleFrameB Real.pi (3 * Real.pi / 2) = 1 := hcA2
  have hcA02 : subCount counterexampleFrameA (3 * Real.pi / 2) 0 = 1 + 1 := by
    rw [← subCount_eq_card, hsub12_eq]; decide
  have hcB02 : subCount counterexampleFrameB (3 * Real.pi / 2) 0 = 1 + 1 := hcA02
  refine ⟨3, 1, 1, counterexampleFrameA, counterexampleFrameB, 0, Real.pi, 3 * Real.pi / 2,
    hcA1, hcB1, hcA2, hcB2, hcA02, hcB02, ?_⟩
  have h₀₁ : (0 : ℝ) < Real.pi := Real.pi_pos
  have h₁₂ : Real.pi < 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  have hgap : ∀ n : Fin 3, branchArg 0 (counterexampleFrameA.eigval n) ≠ Real.pi := by
    intro n; fin_cases n
    · change branchArg 0 (counterexampleFrameA.eigval 0) ≠ Real.pi; rw [ha0]; linarith
    · change branchArg 0 (counterexampleFrameA.eigval 1) ≠ Real.pi; rw [ha1]; linarith
    · change branchArg 0 (counterexampleFrameA.eigval 2) ≠ Real.pi; rw [ha2]; linarith
  have hratio := unmodifiedEdgeProduct_block_ratio counterexampleFrameA counterexampleFrameB
    h₀₁ h₁₂ hgap hgap hcA1 hcB1 hcA2 hcB2
  have hidx1 : (subIndices counterexampleFrameA 0 Real.pi).orderEmbOfFin
      ((subCount_eq_card _ _ _).trans hcA1) 0 = 0 :=
    Finset.mem_singleton.mp (hsub1_eq ▸ Finset.orderEmbOfFin_mem _ _ 0)
  have hidx2 : (subIndices counterexampleFrameA Real.pi (3 * Real.pi / 2)).orderEmbOfFin
      ((subCount_eq_card _ _ _).trans hcA2) 0 = 1 :=
    Finset.mem_singleton.mp (hsub2_eq ▸ Finset.orderEmbOfFin_mem _ _ 0)
  have hidx1B : (subIndices counterexampleFrameB 0 Real.pi).orderEmbOfFin
      ((subCount_eq_card _ _ _).trans hcB1) 0 = 0 := hidx1
  have hidx2B : (subIndices counterexampleFrameB Real.pi (3 * Real.pi / 2)).orderEmbOfFin
      ((subCount_eq_card _ _ _).trans hcB2) 0 = 1 := hidx2
  have hBstar : star (counterexampleFrameB.eigvec : Matrix (Fin 3) (Fin 3) ℂ) =
      counterQ₃ * counterQ₂ * counterQ₁ := by
    change star (star (counterQ₃ * counterQ₂ * counterQ₁)) = _
    simp
  have hA1 : (counterexampleFrameA.eigvec : Matrix (Fin 3) (Fin 3) ℂ) = 1 := rfl
  have hdot (cB cA : Fin 3) :
      (∑ r : Fin 3, star ((counterexampleFrameB.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r cB) *
        (counterexampleFrameA.eigvec : Matrix (Fin 3) (Fin 3) ℂ) r cA) =
        (counterQ₃ * counterQ₂ * counterQ₁) cB cA := by
    simp only [hA1, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    change (star (counterexampleFrameB.eigvec : Matrix (Fin 3) (Fin 3) ℂ)) cB cA = _
    rw [hBstar]
  have hM00 : (overlapMatrix counterexampleFrameA counterexampleFrameB 0 Real.pi hcA1 hcB1) 0 0 =
      (45 - 64 * Complex.I) / 125 := by
    simp only [overlapMatrix_apply, subEigenframeOf_apply, hidx1B, hidx1]
    rw [hdot 0 0]
    simp [counterQ₁, counterQ₂, counterQ₃, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hM01 : ((subEigenframeOf counterexampleFrameB 0 Real.pi hcB1)ᴴ *
      subEigenframeOf counterexampleFrameA Real.pi (3 * Real.pi / 2) hcA2) 0 0 =
      (60 + 48 * Complex.I) / 125 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, subEigenframeOf_apply, hidx1B, hidx2]
    rw [hdot 0 1]
    simp [counterQ₁, counterQ₂, counterQ₃, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hM10 : ((subEigenframeOf counterexampleFrameB Real.pi (3 * Real.pi / 2) hcB2)ᴴ *
      subEigenframeOf counterexampleFrameA 0 Real.pi hcA1) 0 0 = -12 / 25 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, subEigenframeOf_apply, hidx2B, hidx1]
    rw [hdot 1 0]
    simp [counterQ₁, counterQ₂, counterQ₃, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hM11 : (overlapMatrix counterexampleFrameA counterexampleFrameB
      Real.pi (3 * Real.pi / 2) hcA2 hcB2) 0 0 = 9 / 25 := by
    simp only [overlapMatrix_apply, subEigenframeOf_apply, hidx2B, hidx2]
    rw [hdot 1 1]
    simp [counterQ₁, counterQ₂, counterQ₃, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  set Z : ℂ := unmodifiedFourCubeEdgeProduct counterexampleFrameA counterexampleFrameB
    0 Real.pi (3 * Real.pi / 2) (3 * Real.pi / 2)
    hcA1 hcB1 hcA2 hcB2 (subCount_self _ _) (subCount_self _ _) hcA02 hcB02
  have hZ_val : Z = (9 / 25 : ℂ) / ((405 - 576 * Complex.I) / 3125) := by
    dsimp only [Z]
    rw [hratio]
    have hdet2 : ∀ (M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ),
        M.det = M (Sum.inl 0) (Sum.inl 0) * M (Sum.inr 0) (Sum.inr 0) -
          M (Sum.inl 0) (Sum.inr 0) * M (Sum.inr 0) (Sum.inl 0) := by
      intro M
      have hre := Matrix.det_submatrix_equiv_self finSumFinEquiv.symm M
      rw [← hre, Matrix.det_fin_two]
      have h0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 := rfl
      have h1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 := rfl
      simp [h0, h1]
    rw [hdet2, Matrix.det_fin_one, Matrix.det_fin_one]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, hM00, hM01, hM10, hM11]
    ring
  have hden_ne : ((405 - 576 * Complex.I) / 3125 : ℂ) ≠ 0 := by
    intro h0
    have him := congr_arg Complex.im h0
    simp at him
  have him_ne : Z.im ≠ 0 := by
    intro him0
    have hreal : Z = (Z.re : ℂ) := Complex.ext rfl him0
    rw [hZ_val, div_eq_iff hden_ne] at hreal
    have hre := congr_arg Complex.re hreal
    have him := congr_arg Complex.im hreal
    simp at hre him
    linarith
  refine ⟨him_ne, fun harg0 ↦ him_ne ?_⟩
  have hpol := Complex.norm_mul_exp_arg_mul_I Z
  rw [harg0, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hpol
  rw [← hpol]
  simp

/-- For $N = 1$, $L = 2 \times 2 \times 2$, and $\beta = 4/5 \in (0, 1)$, placing the 8 cube
corner eigenvalues at $\exp(2\pi i k / 8)$ ($k = 0, \dots, 7$) makes the smeared eigenvalue set
cover all of $[0, 2\pi)$ (`[0, 2π) \ I_c = ∅`), showing that $\beta < \pi / 4$ in
`exists_thetaGap_notMem_smearedEigenvalueSet` is sharp relative to $0 < \beta < 1$. -/
theorem exists_counterexample_smearedEigenvalueSet_full :
    ∃ E : LatticeVertex 2 2 2 → VertexEigenframe 1,
      (∀ d : Fin 2 × Fin 2 × Fin 2,
        (E (cubeCorner (0, 0, 0) d)).eigval 0 =
          Complex.exp (Complex.I *
            ((2 * Real.pi * ((4 * d.1.val + 2 * d.2.1.val + d.2.2.val : ℕ) : ℝ) / 8 : ℝ) :
              ℂ))) ∧
      smearedEigenvalueSet E (4 / 5) (0, 0, 0) = Set.Ico 0 (2 * Real.pi) ∧
      Set.Ico 0 (2 * Real.pi) \ smearedEigenvalueSet E (4 / 5) (0, 0, 0) = ∅ := by
  let ang : LatticeVertex 2 2 2 → ℝ := fun v ↦
    2 * Real.pi * ((4 * v.1.val + 2 * v.2.1.val + v.2.2.val : ℕ) : ℝ) / 8
  let E : LatticeVertex 2 2 2 → VertexEigenframe 1 := fun v ↦
    { eigvec := 1
      eigval := fun _ ↦ Complex.exp (Complex.I * (ang v : ℂ))
      eigval_norm_one := fun _ ↦ by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      eigval_angle_mono := fun i j hij ↦ by
        fin_cases i; fin_cases j; exact le_rfl }
  have hcorner (d : Fin 2 × Fin 2 × Fin 2) : cubeCorner (0, 0, 0) d = d := by
    rcases d with ⟨dx, dy, dz⟩
    fin_cases dx <;> fin_cases dy <;> fin_cases dz <;> simp [Fin.ofNat]
  have hsmeared : smearedEigenvalueSet E (4 / 5) (0, 0, 0) = Set.Ico 0 (2 * Real.pi) := by
    refine Set.Subset.antisymm (fun φ hφ ↦ by
      rcases (mem_smearedEigenvalueSet_iff E _ _ φ).mp hφ with ⟨_, _, hIco, _⟩; exact hIco) ?_
    intro φ hφ
    rw [mem_smearedEigenvalueSet_iff]
    let m : ℕ := Nat.floor (4 * φ / Real.pi + 1 / 2)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hmlo : (m : ℝ) ≤ 4 * φ / Real.pi + 1 / 2 :=
      Nat.floor_le (by have := hφ.1; positivity)
    have hmhi : 4 * φ / Real.pi + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_le8 : m ≤ 8 := by
      have hm_lt9 : (m : ℝ) < 9 := by
        have : 4 * φ / Real.pi < 8 := by rw [div_lt_iff₀ hpi]; linarith [hφ.2]
        linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast hm_lt9)
    have hdist : |φ - (m : ℝ) * (Real.pi / 4)| < (4 / 5 : ℝ) / (2 * ((1 : ℕ) : ℝ)) := by
      have h1 : 4 * φ < 4 * ((m : ℝ) * (Real.pi / 4)) + Real.pi / 2 := by
        calc
          4 * φ < ((m : ℝ) + 1 / 2) * Real.pi := (div_lt_iff₀ hpi).mp (by linarith)
          _ = 4 * ((m : ℝ) * (Real.pi / 4)) + Real.pi / 2 := by ring
      have h2 : 4 * ((m : ℝ) * (Real.pi / 4)) - Real.pi / 2 ≤ 4 * φ := by
        calc
          4 * ((m : ℝ) * (Real.pi / 4)) - Real.pi / 2 = ((m : ℝ) - 1 / 2) * Real.pi := by ring
          _ ≤ 4 * φ := (le_div_iff₀ hpi).mp (by linarith)
      rw [abs_lt]
      norm_num
      constructor <;> linarith
    rcases eq_or_lt_of_le hm_le8 with hm8 | hm8
    · refine ⟨(0, 0, 0), 0, hφ, 1, ?_⟩
      have hang0 : ang (0, 0, 0) = 0 := by simp [ang]
      have harg0 : branchArg 0 ((E (cubeCorner (0, 0, 0) (0, 0, 0))).eigval 0) = 0 := by
        rw [hcorner]
        change branchArg 0 (Complex.exp (Complex.I * (ang (0, 0, 0) : ℂ))) = 0
        rw [hang0]
        exact branchArg_zero_eq_exp_I_mul le_rfl Real.two_pi_pos
      have heq : φ - branchArg 0 ((E (cubeCorner (0, 0, 0) (0, 0, 0))).eigval 0) -
          2 * Real.pi * ((1 : ℤ) : ℝ) = φ - (m : ℝ) * (Real.pi / 4) := by
        rw [harg0, hm8]; push_cast; ring
      rw [heq]
      exact hdist
    · let d : Fin 2 × Fin 2 × Fin 2 :=
        (⟨m / 4, Nat.div_lt_of_lt_mul (by omega)⟩,
         ⟨(m / 2) % 2, Nat.mod_lt _ (by omega)⟩,
         ⟨m % 2, Nat.mod_lt _ (by omega)⟩)
      have hd_eq : 4 * d.1.val + 2 * d.2.1.val + d.2.2.val = m := by dsimp [d]; omega
      refine ⟨d, 0, hφ, 0, ?_⟩
      have hangd : ang d = (m : ℝ) * (Real.pi / 4) := by
        dsimp [ang]; rw [hd_eq]; ring
      have hm_lt2pi : (m : ℝ) * (Real.pi / 4) < 2 * Real.pi := by
        have : (m : ℝ) < 8 := by exact_mod_cast hm8
        nlinarith
      have hm_nonneg : 0 ≤ (m : ℝ) * (Real.pi / 4) := by positivity
      have hargd : branchArg 0 ((E (cubeCorner (0, 0, 0) d)).eigval 0) =
          (m : ℝ) * (Real.pi / 4) := by
        rw [hcorner]
        change branchArg 0 (Complex.exp (Complex.I * (ang d : ℂ))) = _
        rw [hangd, branchArg_zero_eq_exp_I_mul hm_nonneg hm_lt2pi]
      rw [hargd]
      simpa using hdist
  exact ⟨E, fun d ↦ by rw [hcorner], hsmeared, by rw [hsmeared, Set.sdiff_self]⟩

end Papers.arxiv_2403_05291
