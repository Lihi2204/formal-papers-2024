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

public import Papers.arxiv_2403_05291.FormsAndPrimitive
public import Papers.arxiv_2403_05291.GLProjection
public import Papers.arxiv_2403_05291.QuantizedDiscreteWinding
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Three-Dimensional Wilson–Dirac Matrix Model and Maurer–Cartan Winding Density

Formalization of the pointwise model definition and winding density for the Wilson–Dirac / chiral
topological insulator model $g_0(k_x, k_y, k_z)$ from Section III (`arXiv:2403.05291v3`,
"Model calculation"):
1. Pauli matrices (`pauliX`, `pauliY`, `pauliZ`) bridged to `TauCeti.pauli`, Hamiltonian-like matrix
   model $g_0(k)$ (`modelG0`), norm-squared gap criterion (`modelG0NormSq_pos`, `isUnit_modelG0`),
   and explicit polar unitary projection (`polarUnitaryProj_modelG0`).
2. Pointwise Maurer–Cartan 3-form winding density (`maurerCartanCubeTrace`,
   `trace_maurerCartanCube_modelG0_eq`, `trace_maurerCartanCube_polarUnitaryProj_modelG0_eq`).

All results are proven under standard Lean axioms inside `namespace Papers.arxiv_2403_05291`.
-/

public section

namespace Papers.arxiv_2403_05291

open Complex Matrix MeasureTheory Set
open scoped Bundle ComplexOrder MatrixOrder Real

/-- First Pauli matrix $\sigma_x = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]

/-- Second Pauli matrix $\sigma_y = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]

/-- Third Pauli matrix $\sigma_z = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

theorem pauliX_def : pauliX = TauCeti.pauli ![1, 0, 0] := by rfl
theorem pauliY_def : pauliY = TauCeti.pauli ![0, 1, 0] := by rfl
theorem pauliZ_def : pauliZ = TauCeti.pauli ![0, 0, 1] := by rfl

@[simp] theorem pauliX_zero_zero : pauliX 0 0 = 0 := by
  simp [pauliX_def, TauCeti.pauli_apply]
@[simp] theorem pauliX_zero_one : pauliX 0 1 = 1 := by
  simp [pauliX_def, TauCeti.pauli_apply]
@[simp] theorem pauliX_one_zero : pauliX 1 0 = 1 := by
  simp [pauliX_def, TauCeti.pauli_apply]
@[simp] theorem pauliX_one_one : pauliX 1 1 = 0 := by
  simp [pauliX_def, TauCeti.pauli_apply]

@[simp] theorem pauliY_zero_zero : pauliY 0 0 = 0 := by
  simp [pauliY_def, TauCeti.pauli_apply]
@[simp] theorem pauliY_zero_one : pauliY 0 1 = -Complex.I := by
  simp [pauliY_def, TauCeti.pauli_apply]
@[simp] theorem pauliY_one_zero : pauliY 1 0 = Complex.I := by
  simp [pauliY_def, TauCeti.pauli_apply]
@[simp] theorem pauliY_one_one : pauliY 1 1 = 0 := by
  simp [pauliY_def, TauCeti.pauli_apply]

@[simp] theorem pauliZ_zero_zero : pauliZ 0 0 = 1 := by
  simp [pauliZ_def, TauCeti.pauli_apply]
@[simp] theorem pauliZ_zero_one : pauliZ 0 1 = 0 := by
  simp [pauliZ_def, TauCeti.pauli_apply]
@[simp] theorem pauliZ_one_zero : pauliZ 1 0 = 0 := by
  simp [pauliZ_def, TauCeti.pauli_apply]
@[simp] theorem pauliZ_one_one : pauliZ 1 1 = -1 := by
  simp [pauliZ_def, TauCeti.pauli_apply]

/-- Three-dimensional Wilson–Dirac / chiral topological insulator model
$g_0(k_x, k_y, k_z) = t(\sin k_x\,\sigma_x + \sin k_y\,\sigma_y + \sin k_z\,\sigma_z) -
i (m + \cos k_x + \cos k_y + \cos k_z)\mathbf{1}_2$ (Section III). -/
noncomputable def modelG0 (t m kx ky kz : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (t : ℂ) • ((Real.sin kx : ℂ) • pauliX + (Real.sin ky : ℂ) • pauliY +
    (Real.sin kz : ℂ) • pauliZ) -
  (Complex.I * ((m + Real.cos kx + Real.cos ky + Real.cos kz : ℝ) : ℂ)) •
    (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem modelG0_def (t m kx ky kz : ℝ) :
    modelG0 t m kx ky kz =
      (t : ℂ) • ((Real.sin kx : ℂ) • pauliX + (Real.sin ky : ℂ) • pauliY +
        (Real.sin kz : ℂ) • pauliZ) -
      (Complex.I * ((m + Real.cos kx + Real.cos ky + Real.cos kz : ℝ) : ℂ)) •
        (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- Squared Euclidean radius $|d(k)|^2 = (m + \cos k_x + \cos k_y + \cos k_z)^2 +
t^2(\sin^2 k_x + \sin^2 k_y + \sin^2 k_z)$ governing the gap of $g_0$. -/
noncomputable def modelG0NormSq (t m kx ky kz : ℝ) : ℝ :=
  (m + Real.cos kx + Real.cos ky + Real.cos kz) ^ 2 +
    t ^ 2 * (Real.sin kx ^ 2 + Real.sin ky ^ 2 + Real.sin kz ^ 2)

theorem modelG0NormSq_def (t m kx ky kz : ℝ) :
    modelG0NormSq t m kx ky kz =
      (m + Real.cos kx + Real.cos ky + Real.cos kz) ^ 2 +
        t ^ 2 * (Real.sin kx ^ 2 + Real.sin ky ^ 2 + Real.sin kz ^ 2) := by rfl

/-- Quaternion / Clifford norm identity $g_0(k)^\dagger g_0(k) = |d(k)|^2 \mathbf{1}_2$. -/
theorem conjTranspose_modelG0_mul_self (t m kx ky kz : ℝ) :
    (modelG0 t m kx ky kz)ᴴ * modelG0 t m kx ky kz =
      (modelG0NormSq t m kx ky kz : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [modelG0_def, modelG0NormSq_def,
      pauliX_zero_zero, pauliX_zero_one, pauliX_one_zero, pauliX_one_one,
      pauliY_zero_zero, pauliY_zero_one, pauliY_one_zero, pauliY_one_one,
      pauliZ_zero_zero, pauliZ_zero_one, pauliZ_one_zero, pauliZ_one_one,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      star_sub, star_add, star_mul, Complex.star_def,
      map_zero, map_one, map_neg, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, mul_zero,
      add_zero, zero_add, sub_zero] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- Away from the gap-closing masses $m \in \{-3, -1, 1, 3\}$ and for $t \ne 0$, the norm-squared
$|d(k)|^2$ is strictly positive for all momenta $(k_x, k_y, k_z) \in \mathbb{R}^3$. -/
theorem modelG0NormSq_pos {t m : ℝ} (ht : t ≠ 0) (hm : m ∉ ({-3, -1, 1, 3} : Set ℝ))
    (kx ky kz : ℝ) : 0 < modelG0NormSq t m kx ky kz := by
  rw [modelG0NormSq_def]
  have h1 : 0 ≤ (m + Real.cos kx + Real.cos ky + Real.cos kz) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ t ^ 2 * (Real.sin kx ^ 2 + Real.sin ky ^ 2 + Real.sin kz ^ 2) := by positivity
  refine lt_of_le_of_ne (add_nonneg h1 h2) fun heq ↦ hm ?_
  have hd0 : m + Real.cos kx + Real.cos ky + Real.cos kz = 0 := by nlinarith
  have hs : Real.sin kx ^ 2 + Real.sin ky ^ 2 + Real.sin kz ^ 2 = 0 := by
    have hts : t ^ 2 * (Real.sin kx ^ 2 + Real.sin ky ^ 2 + Real.sin kz ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp hts).resolve_left (pow_ne_zero 2 ht)
  have hsx : Real.sin kx = 0 := by
    nlinarith [sq_nonneg (Real.sin kx), sq_nonneg (Real.sin ky), sq_nonneg (Real.sin kz)]
  have hsy : Real.sin ky = 0 := by
    nlinarith [sq_nonneg (Real.sin kx), sq_nonneg (Real.sin ky), sq_nonneg (Real.sin kz)]
  have hsz : Real.sin kz = 0 := by
    nlinarith [sq_nonneg (Real.sin kx), sq_nonneg (Real.sin ky), sq_nonneg (Real.sin kz)]
  have hcx : Real.cos kx = 1 ∨ Real.cos kx = -1 := by
    have hsc := Real.sin_sq_add_cos_sq kx; rw [hsx] at hsc
    exact sq_eq_one_iff.mp (by linarith)
  have hcy : Real.cos ky = 1 ∨ Real.cos ky = -1 := by
    have hsc := Real.sin_sq_add_cos_sq ky; rw [hsy] at hsc
    exact sq_eq_one_iff.mp (by linarith)
  have hcz : Real.cos kz = 1 ∨ Real.cos kz = -1 := by
    have hsc := Real.sin_sq_add_cos_sq kz; rw [hsz] at hsc
    exact sq_eq_one_iff.mp (by linarith)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hcx with hx | hx <;> rcases hcy with hy | hy <;> rcases hcz with hz | hz
  · left; linarith
  · right; left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; left; linarith
  · right; right; right; linarith

/-- Whenever $|d(k)|^2 > 0$, $g_0(k_x, k_y, k_z)$ is invertible in $GL_2(\mathbb{C})$. -/
theorem isUnit_modelG0 {t m kx ky kz : ℝ} (hpos : 0 < modelG0NormSq t m kx ky kz) :
    IsUnit (modelG0 t m kx ky kz) := by
  set r := modelG0NormSq t m kx ky kz
  set g := modelG0 t m kx ky kz
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hleft : ((r⁻¹ : ℝ) : ℂ) • gᴴ * g = 1 := by
    rw [Matrix.smul_mul, conjTranspose_modelG0_mul_self, smul_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ hr, one_smul]
  exact ⟨⟨g, ((r⁻¹ : ℝ) : ℂ) • gᴴ, mul_eq_one_comm.mp hleft, hleft⟩, rfl⟩

/-- Explicit polar unitary projection $u_0(k) = |d(k)|^{-1} g_0(k) \in U(2)$ (Section III). -/
theorem polarUnitaryProj_modelG0 {t m kx ky kz : ℝ} (hpos : 0 < modelG0NormSq t m kx ky kz)
    (hunit : IsUnit (modelG0 t m kx ky kz)) :
    (polarUnitaryProj (modelG0 t m kx ky kz) hunit : Matrix (Fin 2) (Fin 2) ℂ) =
      ((Real.sqrt (modelG0NormSq t m kx ky kz))⁻¹ : ℂ) • modelG0 t m kx ky kz := by
  set r := modelG0NormSq t m kx ky kz
  set s := Real.sqrt r
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  set B : Matrix (Fin 2) (Fin 2) ℂ := (s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hB_nonneg : 0 ≤ B := (Matrix.PosDef.one.posSemidef.smul hs_pos.le).nonneg
  have hB_sq : B * B = (modelG0 t m kx ky kz)ᴴ * modelG0 t m kx ky kz := by
    rw [conjTranspose_modelG0_mul_self]
    simp only [B, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
  have hP_eq : polarPositivePart (modelG0 t m kx ky kz) hunit = B := by
    rw [polarPositivePart_def]
    exact CFC.sqrt_unique hB_sq hB_nonneg
  have hB_inv : B⁻¹ = ((s⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Complex.ofReal_inv,
      mul_inv_cancel₀ hs_ne, one_smul]
  rw [polarUnitaryProj_coe, hP_eq, hB_inv, Matrix.mul_smul, Matrix.mul_one, Complex.ofReal_inv]

/-- Closed-form integrand of the continuum three-dimensional winding number $W_3[g_0]$ on
$[-\pi, \pi]^3$ (Section III). -/
noncomputable def modelG0WindingIntegrand (t m kx ky kz : ℝ) : ℝ :=
  (t ^ 3 / (2 * Real.pi ^ 2)) *
    (m * Real.cos kx * Real.cos ky * Real.cos kz +
      Real.cos ky * Real.cos kz + Real.cos kx * Real.cos kz + Real.cos kx * Real.cos ky) /
    (modelG0NormSq t m kx ky kz) ^ 2

theorem modelG0WindingIntegrand_def (t m kx ky kz : ℝ) :
    modelG0WindingIntegrand t m kx ky kz =
      (t ^ 3 / (2 * Real.pi ^ 2)) *
        (m * Real.cos kx * Real.cos ky * Real.cos kz +
          Real.cos ky * Real.cos kz + Real.cos kx * Real.cos kz + Real.cos kx * Real.cos ky) /
        (modelG0NormSq t m kx ky kz) ^ 2 := by rfl

/-- Entrywise directional derivative $\partial_v g(k)$ of a matrix-valued map on $\mathbb{R}^3$. -/
noncomputable def matFDeriv {N : ℕ}
    (g : (ℝ × ℝ × ℝ) → Matrix (Fin N) (Fin N) ℂ) (k v : ℝ × ℝ × ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun p ↦ g p i j) k v

theorem matFDeriv_def {N : ℕ}
    (g : (ℝ × ℝ × ℝ) → Matrix (Fin N) (Fin N) ℂ) (k v : ℝ × ℝ × ℝ) :
    matFDeriv g k v = Matrix.of fun i j ↦ fderiv ℝ (fun p ↦ g p i j) k v := by rfl

/-- Pointwise Maurer–Cartan 3-form winding density
$\frac{1}{24\pi^2} \mathrm{Tr}[(g^{-1}\partial_x g)(g^{-1}\partial_y g)(g^{-1}\partial_z g) +
\mathrm{alt}]$ on $\mathbb{R}^3$ (Section I & Section III). -/
noncomputable def maurerCartanCubeTrace {N : ℕ}
    (g : (ℝ × ℝ × ℝ) → Matrix (Fin N) (Fin N) ℂ) (k : ℝ × ℝ × ℝ) : ℂ :=
  let A : Fin 3 → Matrix (Fin N) (Fin N) ℂ :=
    ![(g k)⁻¹ * matFDeriv g k stdBasis3X,
      (g k)⁻¹ * matFDeriv g k stdBasis3Y,
      (g k)⁻¹ * matFDeriv g k stdBasis3Z]
  (1 / (24 * Real.pi ^ 2) : ℂ) *
    Matrix.trace (∑ σ : Equiv.Perm (Fin 3),
      Equiv.Perm.sign σ • (A (σ 0) * A (σ 1) * A (σ 2)))

theorem maurerCartanCubeTrace_def {N : ℕ}
    (g : (ℝ × ℝ × ℝ) → Matrix (Fin N) (Fin N) ℂ) (k : ℝ × ℝ × ℝ) :
    maurerCartanCubeTrace g k =
      let A : Fin 3 → Matrix (Fin N) (Fin N) ℂ :=
        ![(g k)⁻¹ * matFDeriv g k stdBasis3X,
          (g k)⁻¹ * matFDeriv g k stdBasis3Y,
          (g k)⁻¹ * matFDeriv g k stdBasis3Z]
      (1 / (24 * Real.pi ^ 2) : ℂ) *
        Matrix.trace (∑ σ : Equiv.Perm (Fin 3),
          Equiv.Perm.sign σ • (A (σ 0) * A (σ 1) * A (σ 2))) := by rfl

private lemma fderiv_modelG0_basis (t m : ℝ) (k : ℝ × ℝ × ℝ) :
    matFDeriv (fun p : ℝ × ℝ × ℝ ↦ modelG0 t m p.1 p.2.1 p.2.2) k stdBasis3X =
      ((t * Real.cos k.1 : ℝ) : ℂ) • pauliX +
        (Complex.I * (Real.sin k.1 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    matFDeriv (fun p : ℝ × ℝ × ℝ ↦ modelG0 t m p.1 p.2.1 p.2.2) k stdBasis3Y =
      ((t * Real.cos k.2.1 : ℝ) : ℂ) • pauliY +
        (Complex.I * (Real.sin k.2.1 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    matFDeriv (fun p : ℝ × ℝ × ℝ ↦ modelG0 t m p.1 p.2.1 p.2.2) k stdBasis3Z =
      ((t * Real.cos k.2.2 : ℝ) : ℂ) • pauliZ +
        (Complex.I * (Real.sin k.2.2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let g : (ℝ × ℝ × ℝ) → Matrix (Fin 2) (Fin 2) ℂ := fun p ↦ modelG0 t m p.1 p.2.1 p.2.2
  have hg_diff (i j : Fin 2) : DifferentiableAt ℝ (fun p ↦ g p i j) k := by
    have hof {f : (ℝ × ℝ × ℝ) → ℝ} (hf : DifferentiableAt ℝ f k) :
        DifferentiableAt ℝ (fun p ↦ (f p : ℂ)) k :=
      Complex.ofRealCLM.differentiableAt.comp k hf
    unfold g modelG0
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (((((hof (by fun_prop)).mul_const (pauliX i j)).add
      ((hof (by fun_prop)).mul_const (pauliY i j))).add
      ((hof (by fun_prop)).mul_const (pauliZ i j))).const_mul (t : ℂ)).sub
      (((hof (by fun_prop)).const_mul Complex.I).mul_const _)
  have hentry (v : ℝ × ℝ × ℝ) (i j : Fin 2) :
      HasDerivAt (fun s : ℝ ↦ g (k + s • v) i j) (matFDeriv g k v i j) 0 := by
    have h1 : HasFDerivAt (fun p ↦ g p i j) (fderiv ℝ (fun p ↦ g p i j) k) (k + (0 : ℝ) • v) := by
      simpa using (hg_diff i j).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ ↦ k + s • v) ((1 : ℝ) • v) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add k
    have h3 := h1.comp_hasDerivAt (0 : ℝ) h2
    simpa only [zero_smul, one_smul, add_zero, Function.comp_def, matFDeriv_def,
      Matrix.of_apply] using h3
  have hofReal {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) :
      HasDerivAt (fun s : ℝ ↦ ((f s : ℝ) : ℂ)) ((f' : ℝ) : ℂ) 0 := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using h
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    have hd1 := hofReal ((Real.hasDerivAt_sin (k.1 + 0)).comp (0 : ℝ)
      ((hasDerivAt_id 0).const_add k.1))
    have hd0 := hofReal ((((Real.hasDerivAt_cos (k.1 + 0)).comp (0 : ℝ)
      ((hasDerivAt_id 0).const_add k.1)).const_add m).add_const (Real.cos k.2.1) |>.add_const
      (Real.cos k.2.2))
    have hx : HasDerivAt (fun s : ℝ ↦ g (k + s • stdBasis3X) i j)
        ((((t * Real.cos k.1 : ℝ) : ℂ) • pauliX +
          (Complex.I * (Real.sin k.1 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j) 0 := by
      have hfn : (fun s : ℝ ↦ g (k + s • stdBasis3X) i j) =
          fun s : ℝ ↦ modelG0 t m (k.1 + s) k.2.1 k.2.2 i j := by
        ext s; simp [g, stdBasis3X_eq]
      rw [hfn]
      unfold modelG0
      refine ((((hd1.mul_const (pauliX i j)).add_const _ |>.add_const _ |>.const_mul (t : ℂ)).sub
        ((hd0.const_mul Complex.I).mul_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)))).congr_deriv ?_
      simp [Complex.ofReal_mul, sub_eq_add_neg]; ring
    exact (hentry stdBasis3X i j).unique hx
  · ext i j
    have hd2 := hofReal ((Real.hasDerivAt_sin (k.2.1 + 0)).comp (0 : ℝ)
      ((hasDerivAt_id 0).const_add k.2.1))
    have hd0 := hofReal ((((Real.hasDerivAt_cos (k.2.1 + 0)).comp (0 : ℝ)
      ((hasDerivAt_id 0).const_add k.2.1)).const_add (m + Real.cos k.1)).add_const
      (Real.cos k.2.2))
    have hy : HasDerivAt (fun s : ℝ ↦ g (k + s • stdBasis3Y) i j)
        ((((t * Real.cos k.2.1 : ℝ) : ℂ) • pauliY +
          (Complex.I * (Real.sin k.2.1 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j) 0 := by
      have hfn : (fun s : ℝ ↦ g (k + s • stdBasis3Y) i j) =
          fun s : ℝ ↦ modelG0 t m k.1 (k.2.1 + s) k.2.2 i j := by
        ext s; simp [g, stdBasis3Y_eq]
      rw [hfn]
      unfold modelG0
      refine (((((hd2.mul_const (pauliY i j)).const_add _ |>.add_const _ |>.const_mul (t : ℂ))).sub
        ((hd0.const_mul Complex.I).mul_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)))).congr_deriv ?_
      simp [Complex.ofReal_mul, sub_eq_add_neg]; ring
    exact (hentry stdBasis3Y i j).unique hy
  · ext i j
    have hd3 := hofReal ((Real.hasDerivAt_sin (k.2.2 + 0)).comp (0 : ℝ)
      ((hasDerivAt_id 0).const_add k.2.2))
    have hd0 := hofReal (((Real.hasDerivAt_cos (k.2.2 + 0)).comp (0 : ℝ)
      ((hasDerivAt_id 0).const_add k.2.2)).const_add (m + Real.cos k.1 + Real.cos k.2.1))
    have hz : HasDerivAt (fun s : ℝ ↦ g (k + s • stdBasis3Z) i j)
        ((((t * Real.cos k.2.2 : ℝ) : ℂ) • pauliZ +
          (Complex.I * (Real.sin k.2.2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j) 0 := by
      have hfn : (fun s : ℝ ↦ g (k + s • stdBasis3Z) i j) =
          fun s : ℝ ↦ modelG0 t m k.1 k.2.1 (k.2.2 + s) i j := by
        ext s; simp [g, stdBasis3Z_eq]
      rw [hfn]
      unfold modelG0
      refine (((((hd3.mul_const (pauliZ i j)).const_add _ |>.const_mul (t : ℂ))).sub
        ((hd0.const_mul Complex.I).mul_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)))).congr_deriv ?_
      simp [Complex.ofReal_mul, sub_eq_add_neg]; ring
    exact (hentry stdBasis3Z i j).unique hz

private lemma sum_perm_fin_three_mat {N : ℕ} (A₀ A₁ A₂ : Matrix (Fin N) (Fin N) ℂ) :
    (∑ σ : Equiv.Perm (Fin 3),
      Equiv.Perm.sign σ • (![A₀, A₁, A₂] (σ 0) * ![A₀, A₁, A₂] (σ 1) * ![A₀, A₁, A₂] (σ 2))) =
      A₀ * A₁ * A₂ - A₁ * A₀ * A₂ - A₀ * A₂ * A₁ - A₂ * A₁ * A₀ +
        A₁ * A₂ * A₀ + A₂ * A₀ * A₁ := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2, finRotate 3, (finRotate 3)⁻¹} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact Equiv.Perm.fin_three_cases σ
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hs01 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := Equiv.Perm.sign_swap (by decide)
  have hs12 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := Equiv.Perm.sign_swap (by decide)
  have hs02 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := Equiv.Perm.sign_swap (by decide)
  have hsrot : Equiv.Perm.sign (finRotate 3) = 1 := by decide
  have hsrot' : Equiv.Perm.sign ((finRotate 3)⁻¹) = 1 := by decide
  have e0 : ![A₀, A₁, A₂] 0 = A₀ := rfl
  have e1 : ![A₀, A₁, A₂] 1 = A₁ := rfl
  have e2 : ![A₀, A₁, A₂] 2 = A₂ := rfl
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  have i0 : (finRotate 3)⁻¹ 0 = 2 := by decide
  have i1 : (finRotate 3)⁻¹ 1 = 0 := by decide
  have i2 : (finRotate 3)⁻¹ 2 = 1 := by decide
  simp only [Equiv.Perm.sign_one, hs01, hs12, hs02, hsrot, hsrot', Units.neg_smul, one_smul,
    Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne, r0, r1, r2, i0, i1, i2, e0, e1, e2,
    ne_eq, zero_ne_one, not_false_eq_true, Fin.reduceEq]
  abel

private lemma trace_alt_cube_fin_two (A₀ A₁ A₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (A₀ * A₁ * A₂ - A₁ * A₀ * A₂ - A₀ * A₂ * A₁ - A₂ * A₁ * A₀ +
      A₁ * A₂ * A₀ + A₂ * A₀ * A₁) =
      3 * ((A₀ 0 0 - A₀ 1 1) * (A₁ 0 1 * A₂ 1 0 - A₁ 1 0 * A₂ 0 1) +
           (A₁ 0 0 - A₁ 1 1) * (A₂ 0 1 * A₀ 1 0 - A₂ 1 0 * A₀ 0 1) +
           (A₂ 0 0 - A₂ 1 1) * (A₀ 0 1 * A₁ 1 0 - A₀ 1 0 * A₁ 0 1)) := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.add_apply, Matrix.sub_apply,
    Matrix.mul_apply]
  ring

private lemma inv_g0_mul_linear_entries (t m kx ky kz r : ℝ) (a b c d : ℂ) :
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      (((r⁻¹ : ℝ) : ℂ) • (modelG0 t m kx ky kz)ᴴ) *
        (a • pauliX + b • pauliY + c • pauliZ + d • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    let d0 : ℂ := ((m + Real.cos kx + Real.cos ky + Real.cos kz : ℝ) : ℂ)
    let dx : ℂ := ((t * Real.sin kx : ℝ) : ℂ)
    let dy : ℂ := ((t * Real.sin ky : ℝ) : ℂ)
    let dz : ℂ := ((t * Real.sin kz : ℝ) : ℂ)
    M 0 0 = ((r⁻¹ : ℝ) : ℂ) *
      ((dz + Complex.I * d0) * (c + d) + (dx - Complex.I * dy) * (a + Complex.I * b)) ∧
    M 0 1 = ((r⁻¹ : ℝ) : ℂ) *
      ((dz + Complex.I * d0) * (a - Complex.I * b) + (dx - Complex.I * dy) * (-c + d)) ∧
    M 1 0 = ((r⁻¹ : ℝ) : ℂ) *
      ((dx + Complex.I * dy) * (c + d) + (-dz + Complex.I * d0) * (a + Complex.I * b)) ∧
    M 1 1 = ((r⁻¹ : ℝ) : ℂ) *
      ((dx + Complex.I * dy) * (a - Complex.I * b) + (-dz + Complex.I * d0) * (-c + d)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.conjTranspose_apply, modelG0_def,
      pauliX_zero_zero, pauliX_zero_one, pauliX_one_zero, pauliX_one_one,
      pauliY_zero_zero, pauliY_zero_one, pauliY_one_zero, pauliY_one_one,
      pauliZ_zero_zero, pauliZ_zero_one, pauliZ_one_zero, pauliZ_one_one,
      Matrix.one_apply, smul_eq_mul, star_sub, star_add, star_mul, Complex.star_def,
      map_zero, map_one, map_neg, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_add, Complex.ofReal_mul, ↓reduceIte, zero_ne_one, one_ne_zero]
    ring

/-- Pointwise identity between the Maurer–Cartan winding 3-form density of $g_0$ and
`modelG0WindingIntegrand` (Section III). -/
theorem trace_maurerCartanCube_modelG0_eq {t m : ℝ} {k : ℝ × ℝ × ℝ}
    (hpos : 0 < modelG0NormSq t m k.1 k.2.1 k.2.2) :
    maurerCartanCubeTrace (fun p : ℝ × ℝ × ℝ ↦ modelG0 t m p.1 p.2.1 p.2.2) k =
      (modelG0WindingIntegrand t m k.1 k.2.1 k.2.2 : ℂ) := by
  set r := modelG0NormSq t m k.1 k.2.1 k.2.2
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hinv : (modelG0 t m k.1 k.2.1 k.2.2)⁻¹ =
      ((r⁻¹ : ℝ) : ℂ) • (modelG0 t m k.1 k.2.1 k.2.2)ᴴ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, conjTranspose_modelG0_mul_self, smul_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ hr, one_smul]
  obtain ⟨hdx, hdy, hdz⟩ := fderiv_modelG0_basis t m k
  have hdx' : ((t * Real.cos k.1 : ℝ) : ℂ) • pauliX +
      (Complex.I * (Real.sin k.1 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      ((t * Real.cos k.1 : ℝ) : ℂ) • pauliX + (0 : ℂ) • pauliY + (0 : ℂ) • pauliZ +
        (Complex.I * (Real.sin k.1 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp
  have hdy' : ((t * Real.cos k.2.1 : ℝ) : ℂ) • pauliY +
      (Complex.I * (Real.sin k.2.1 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (0 : ℂ) • pauliX + ((t * Real.cos k.2.1 : ℝ) : ℂ) • pauliY + (0 : ℂ) • pauliZ +
        (Complex.I * (Real.sin k.2.1 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp
  have hdz' : ((t * Real.cos k.2.2 : ℝ) : ℂ) • pauliZ +
      (Complex.I * (Real.sin k.2.2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (0 : ℂ) • pauliX + (0 : ℂ) • pauliY + ((t * Real.cos k.2.2 : ℝ) : ℂ) • pauliZ +
        (Complex.I * (Real.sin k.2.2 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp
  obtain ⟨hx00, hx01, hx10, hx11⟩ :=
    inv_g0_mul_linear_entries t m k.1 k.2.1 k.2.2 r
      ((t * Real.cos k.1 : ℝ) : ℂ) 0 0 (Complex.I * (Real.sin k.1 : ℂ))
  obtain ⟨hy00, hy01, hy10, hy11⟩ :=
    inv_g0_mul_linear_entries t m k.1 k.2.1 k.2.2 r
      0 ((t * Real.cos k.2.1 : ℝ) : ℂ) 0 (Complex.I * (Real.sin k.2.1 : ℂ))
  obtain ⟨hz00, hz01, hz10, hz11⟩ :=
    inv_g0_mul_linear_entries t m k.1 k.2.1 k.2.2 r
      0 0 ((t * Real.cos k.2.2 : ℝ) : ℂ) (Complex.I * (Real.sin k.2.2 : ℂ))
  rw [maurerCartanCubeTrace_def]
  dsimp only
  rw [hinv, hdx, hdy, hdz, hdx', hdy', hdz', sum_perm_fin_three_mat, trace_alt_cube_fin_two,
    hx00, hx01, hx10, hx11, hy00, hy01, hy10, hy11, hz00, hz01, hz10, hz11]
  have hsc1 : (Real.sin k.1 : ℂ) ^ 2 = 1 - (Real.cos k.1 : ℂ) ^ 2 := by
    have h : (Real.sin k.1 : ℂ) ^ 2 + (Real.cos k.1 : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq k.1
    exact eq_sub_of_add_eq h
  have hsc2 : (Real.sin k.2.1 : ℂ) ^ 2 = 1 - (Real.cos k.2.1 : ℂ) ^ 2 := by
    have h : (Real.sin k.2.1 : ℂ) ^ 2 + (Real.cos k.2.1 : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq k.2.1
    exact eq_sub_of_add_eq h
  have hsc3 : (Real.sin k.2.2 : ℂ) ^ 2 = 1 - (Real.cos k.2.2 : ℂ) ^ 2 := by
    have h : (Real.sin k.2.2 : ℂ) ^ 2 + (Real.cos k.2.2 : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq k.2.2
    exact eq_sub_of_add_eq h
  have hr_eq : (r : ℂ) =
      ((m : ℂ) + (Real.cos k.1 : ℂ) + (Real.cos k.2.1 : ℂ) + (Real.cos k.2.2 : ℂ)) ^ 2 +
        (t : ℂ) ^ 2 * ((Real.sin k.1 : ℂ) ^ 2 + (Real.sin k.2.1 : ℂ) ^ 2 +
          (Real.sin k.2.2 : ℂ) ^ 2) := by
    simp only [r, modelG0NormSq_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
  simp only [modelG0WindingIntegrand_def, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat]
  change _ = ((t : ℂ) ^ 3 / (2 * (Real.pi : ℂ) ^ 2)) *
    ((m : ℂ) * (Real.cos k.1 : ℂ) * (Real.cos k.2.1 : ℂ) * (Real.cos k.2.2 : ℂ) +
      (Real.cos k.2.1 : ℂ) * (Real.cos k.2.2 : ℂ) +
      (Real.cos k.1 : ℂ) * (Real.cos k.2.2 : ℂ) +
      (Real.cos k.1 : ℂ) * (Real.cos k.2.1 : ℂ)) / (r : ℂ) ^ 2
  have hpow4 : ∀ x : ℂ, x ^ 4 = (x ^ 2) ^ 2 := fun x ↦ by ring
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hr, hpi]
  rw [hr_eq]
  ring_nf
  simp only [hpow4, Complex.I_sq, hsc1, hsc2, hsc3]
  ring

private lemma trace_sum_perm_fin_three_add_smul_one {N : ℕ} (α₀ α₁ α₂ : ℂ)
    (B₀ B₁ B₂ : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (∑ σ : Equiv.Perm (Fin 3),
      Equiv.Perm.sign σ •
        (![α₀ • 1 + B₀, α₁ • 1 + B₁, α₂ • 1 + B₂] (σ 0) *
         ![α₀ • 1 + B₀, α₁ • 1 + B₁, α₂ • 1 + B₂] (σ 1) *
         ![α₀ • 1 + B₀, α₁ • 1 + B₁, α₂ • 1 + B₂] (σ 2))) =
      Matrix.trace (∑ σ : Equiv.Perm (Fin 3),
        Equiv.Perm.sign σ • (![B₀, B₁, B₂] (σ 0) * ![B₀, B₁, B₂] (σ 1) * ![B₀, B₁, B₂] (σ 2))) := by
  rw [sum_perm_fin_three_mat, sum_perm_fin_three_mat]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    smul_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm B₁ B₀, Matrix.trace_mul_comm B₂ B₀, Matrix.trace_mul_comm B₂ B₁]
  ring

/-- Scale invariance of the Maurer–Cartan winding 3-form density under multiplication by a
nonvanishing real scalar field $c(k) \ne 0$. -/
theorem maurerCartanCubeTrace_smul {N : ℕ} (c : (ℝ × ℝ × ℝ) → ℝ)
    (g : (ℝ × ℝ × ℝ) → Matrix (Fin N) (Fin N) ℂ) (k : ℝ × ℝ × ℝ)
    (hc_diff : DifferentiableAt ℝ c k) (hc_ne : c k ≠ 0)
    (hg_diff : ∀ i j : Fin N, DifferentiableAt ℝ (fun p ↦ g p i j) k)
    (hg_unit : IsUnit (g k)) :
    maurerCartanCubeTrace (fun p ↦ ((c p : ℝ) : ℂ) • g p) k = maurerCartanCubeTrace g k := by
  have hdet_unit : IsUnit (g k).det := (Matrix.isUnit_iff_isUnit_det _).mp hg_unit
  have hinv : (((c k : ℝ) : ℂ) • g k)⁻¹ = (((c k)⁻¹ : ℝ) : ℂ) • (g k)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hdet_unit, smul_smul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hc_ne, Complex.ofReal_one, one_smul]
  have hfderiv (v : ℝ × ℝ × ℝ) :
      (((c k : ℝ) : ℂ) • g k)⁻¹ * matFDeriv (fun p ↦ ((c p : ℝ) : ℂ) • g p) k v =
        (((c k)⁻¹ * fderiv ℝ c k v : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
          (g k)⁻¹ * matFDeriv g k v := by
    rw [hinv, Matrix.smul_mul]
    have hd : matFDeriv (fun p ↦ ((c p : ℝ) : ℂ) • g p) k v =
        ((fderiv ℝ c k v : ℝ) : ℂ) • g k + ((c k : ℝ) : ℂ) • matFDeriv g k v := by
      ext i j
      have hcC : HasFDerivAt (fun p ↦ ((c p : ℝ) : ℂ))
          (Complex.ofRealCLM.comp (fderiv ℝ c k)) k :=
        Complex.ofRealCLM.hasFDerivAt.comp k hc_diff.hasFDerivAt
      have hprod := hcC.mul (hg_diff i j).hasFDerivAt
      have hfd : fderiv ℝ (fun p ↦ ((c p : ℝ) : ℂ) * g p i j) k =
          ((c k : ℝ) : ℂ) • fderiv ℝ (fun p ↦ g p i j) k +
            g k i j • (Complex.ofRealCLM.comp (fderiv ℝ c k)) := hprod.fderiv
      simp only [matFDeriv_def, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      rw [hfd]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, smul_eq_mul]
      ring
    rw [hd, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.nonsing_inv_mul _ hdet_unit, smul_add, smul_smul, smul_smul,
      Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc_ne), one_smul,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  rw [maurerCartanCubeTrace_def, maurerCartanCubeTrace_def]
  dsimp only
  rw [hfderiv stdBasis3X, hfderiv stdBasis3Y, hfderiv stdBasis3Z,
    trace_sum_perm_fin_three_add_smul_one]

/-- The polar unitary projection $u_0(k)$ has the exact same Maurer–Cartan winding 3-form
density as $g_0(k)$ (Section III). -/
theorem trace_maurerCartanCube_polarUnitaryProj_modelG0_eq {t m : ℝ} {k : ℝ × ℝ × ℝ}
    (ht : t ≠ 0) (hm : m ∉ ({-3, -1, 1, 3} : Set ℝ)) :
    maurerCartanCubeTrace (fun p : ℝ × ℝ × ℝ ↦
      (polarUnitaryProj (modelG0 t m p.1 p.2.1 p.2.2)
        (isUnit_modelG0 (modelG0NormSq_pos ht hm p.1 p.2.1 p.2.2)) :
          Matrix (Fin 2) (Fin 2) ℂ)) k =
      (modelG0WindingIntegrand t m k.1 k.2.1 k.2.2 : ℂ) := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦
      (polarUnitaryProj (modelG0 t m p.1 p.2.1 p.2.2)
        (isUnit_modelG0 (modelG0NormSq_pos ht hm p.1 p.2.1 p.2.2)) :
          Matrix (Fin 2) (Fin 2) ℂ)) =
      fun p : ℝ × ℝ × ℝ ↦
        (((Real.sqrt (modelG0NormSq t m p.1 p.2.1 p.2.2))⁻¹ : ℝ) : ℂ) •
          modelG0 t m p.1 p.2.1 p.2.2 := by
    ext p i j
    rw [polarUnitaryProj_modelG0 (modelG0NormSq_pos ht hm p.1 p.2.1 p.2.2)]
    simp
  rw [heq, maurerCartanCubeTrace_smul]
  · exact trace_maurerCartanCube_modelG0_eq (modelG0NormSq_pos ht hm k.1 k.2.1 k.2.2)
  · have hpos := modelG0NormSq_pos ht hm k.1 k.2.1 k.2.2
    have hdiff_norm :
        DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ modelG0NormSq t m p.1 p.2.1 p.2.2) k := by
      unfold modelG0NormSq; fun_prop
    exact (hdiff_norm.sqrt hpos.ne').inv (Real.sqrt_ne_zero'.mpr hpos)
  · exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (modelG0NormSq_pos ht hm k.1 k.2.1 k.2.2))
  · intro i j
    have hof {f : (ℝ × ℝ × ℝ) → ℝ} (hf : DifferentiableAt ℝ f k) :
        DifferentiableAt ℝ (fun p ↦ (f p : ℂ)) k :=
      Complex.ofRealCLM.differentiableAt.comp k hf
    unfold modelG0
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (((((hof (by fun_prop)).mul_const (pauliX i j)).add
      ((hof (by fun_prop)).mul_const (pauliY i j))).add
      ((hof (by fun_prop)).mul_const (pauliZ i j))).const_mul (t : ℂ)).sub
      (((hof (by fun_prop)).const_mul Complex.I).mul_const _)
  · exact isUnit_modelG0 (modelG0NormSq_pos ht hm k.1 k.2.1 k.2.2)

section FormComparison

open scoped Manifold Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Agreement of the normalized differential 3-form `(2π)⁻¹ H` evaluated on the standard frame
$(e_1, e_2, e_3)$ of $\mathbb{R}^3$ with `maurerCartanCubeTrace` (Section I & Section III). -/
theorem windingThreeForm_eq_maurerCartanCubeTrace {N : ℕ}
    (g : (ℝ × ℝ × ℝ) → Matrix (Fin N) (Fin N) ℂ) (k : ℝ × ℝ × ℝ)
    (hg_diff : ∀ i j : Fin N, DifferentiableAt ℝ (fun p ↦ g p i j) k) :
    ((1 / (2 * Real.pi) : ℝ) • windingThreeForm 𝓘(ℝ, ℝ × ℝ × ℝ) g) k
        ![stdBasis3X, stdBasis3Y, stdBasis3Z] =
      maurerCartanCubeTrace g k := by
  let ofMatCLM : (Fin N → Fin N → ℂ) →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hpi : HasFDerivAt (fun p (i j : Fin N) ↦ g p i j)
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
        fderiv ℝ (fun p ↦ g p i j) k) k :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ (hg_diff i j).hasFDerivAt
  have hg_fderiv : HasFDerivAt g
      (ofMatCLM.comp (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
        fderiv ℝ (fun p ↦ g p i j) k)) k :=
    ofMatCLM.hasFDerivAt.comp k hpi
  let vx : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) k := stdBasis3X
  let vy : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) k := stdBasis3Y
  let vz : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) k := stdBasis3Z
  have hmcx : maurerCartanForm 𝓘(ℝ, ℝ × ℝ × ℝ) g k ![vx] =
      (g k)⁻¹ * matFDeriv g k stdBasis3X := by
    rw [maurerCartanForm_apply_single, mvfderiv_apply_eq_mfderiv_apply,
      hg_fderiv.hasMFDerivAt.mfderiv]
    ext i j; rfl
  have hmcy : maurerCartanForm 𝓘(ℝ, ℝ × ℝ × ℝ) g k ![vy] =
      (g k)⁻¹ * matFDeriv g k stdBasis3Y := by
    rw [maurerCartanForm_apply_single, mvfderiv_apply_eq_mfderiv_apply,
      hg_fderiv.hasMFDerivAt.mfderiv]
    ext i j; rfl
  have hmcz : maurerCartanForm 𝓘(ℝ, ℝ × ℝ × ℝ) g k ![vz] =
      (g k)⁻¹ * matFDeriv g k stdBasis3Z := by
    rw [maurerCartanForm_apply_single, mvfderiv_apply_eq_mfderiv_apply,
      hg_fderiv.hasMFDerivAt.mfderiv]
    ext i j; rfl
  change ((1 / (2 * Real.pi) : ℝ) • windingThreeForm 𝓘(ℝ, ℝ × ℝ × ℝ) g) k ![vx, vy, vz] =
    maurerCartanCubeTrace g k
  rw [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, windingThreeForm_apply,
    matWedge_apply_two_one, matWedge_apply_one_one, matWedge_apply_one_one, matWedge_apply_one_one,
    hmcx, hmcy, hmcz, maurerCartanCubeTrace_def]
  dsimp only
  rw [sum_perm_fin_three_mat]
  simp only [Complex.real_smul, sub_mul, Matrix.trace_add, Matrix.trace_sub]
  push_cast
  ring

end FormComparison

end Papers.arxiv_2403_05291
