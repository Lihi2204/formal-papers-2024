module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Llorenç Escolà-Farràs, Léo Colisson Palais,
   Florian Speelman, "A quantum cloning game with applications to quantum position
   verification", arXiv:2410.22157, https://arxiv.org/abs/2410.22157, DOI:
   https://doi.org/10.4230/LIPIcs.TQC.2025.2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Core Quantum Channels, Operator Norms, and Stinespring Dilations

Foundational finite-dimensional quantum information primitives for the formalization of
arXiv:2410.22157 (*A quantum cloning game with applications to quantum position verification*):

- `KrausChannel`: completely positive trace-preserving (CPTP) maps in Kraus form on finite matrix
  algebras `Matrix ι ι ℂ → Matrix κ κ ℂ`, preserving `Cslib.Quantum.IsDensityMatrix`.
- `IsOrthProj`: orthogonal projectors (`P.IsHermitian ∧ P * P = P`) and their order/norm properties.
- Spectral / Schatten `∞`-norm (`Matrix.Norms.L2Operator`) characterizations: variational trace
  bounds `re (Tr[M ρ]) ≤ ‖M‖`, attainment by a pure state, unitary invariance, reindexing
  invariance, and Kronecker-with-identity norm preservation.
- `KrausChannel.exists_unitary_dilation`: Stinespring unitary dilation of an arbitrary Kraus
  channel on `P × E → P` to a unitary matrix on `P × E × J`.
-/

public section

namespace Papers.arxiv_2410_22157

open Matrix Finset Cslib.Quantum
open scoped Matrix.Norms.L2Operator MatrixOrder Kronecker ComplexOrder

/-! ### Kraus CPTP channels -/

/-- A completely positive trace-preserving (CPTP) quantum channel `Matrix ι ι ℂ → Matrix κ κ ℂ`
presented by a finite Kraus family `{Kₐ}_{a : α}` satisfying `∑ a, Kₐᴴ * Kₐ = 1`. -/
@[ext]
structure KrausChannel (ι κ α : Type*) [Fintype ι] [Fintype κ] [Fintype α] [DecidableEq ι] where
  /-- The family of Kraus operators `Kₐ : Matrix κ ι ℂ`. -/
  kraus : α → Matrix κ ι ℂ
  /-- Trace-preservation (completeness) condition `∑ a, Kₐᴴ * Kₐ = 1`. -/
  sum_conjTranspose_mul : ∑ a : α, (kraus a)ᴴ * kraus a = 1

namespace KrausChannel

variable {ι κ μ α β : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype α] [Fintype β]

/-- Apply a Kraus channel `E` to an operator `ρ`: `E(ρ) = ∑ a, Kₐ ρ Kₐᴴ`. -/
def apply {_ : DecidableEq ι} (E : KrausChannel ι κ α) (ρ : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  ∑ a : α, E.kraus a * ρ * (E.kraus a)ᴴ

/-- Unfolding equation for `KrausChannel.apply`. -/
theorem apply_eq {_ : DecidableEq ι} (E : KrausChannel ι κ α) (ρ : Matrix ι ι ℂ) :
    E.apply ρ = ∑ a : α, E.kraus a * ρ * (E.kraus a)ᴴ := by
  rfl

theorem apply_add {_ : DecidableEq ι} (E : KrausChannel ι κ α) (ρ σ : Matrix ι ι ℂ) :
    E.apply (ρ + σ) = E.apply ρ + E.apply σ := by
  simp only [apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem apply_smul {_ : DecidableEq ι} (E : KrausChannel ι κ α) (c : ℂ) (ρ : Matrix ι ι ℂ) :
    E.apply (c • ρ) = c • E.apply ρ := by
  simp only [apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem apply_sum {_ : DecidableEq ι} {γ : Type*} (E : KrausChannel ι κ α)
    (s : Finset γ) (f : γ → Matrix ι ι ℂ) :
    E.apply (∑ g ∈ s, f g) = ∑ g ∈ s, E.apply (f g) := by
  simp only [apply, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

/-- A Kraus channel preserves positive semidefiniteness. -/
theorem apply_posSemidef {_ : DecidableEq ι} (E : KrausChannel ι κ α) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) : (E.apply ρ).PosSemidef :=
  Matrix.posSemidef_sum _ fun a _ => hρ.mul_mul_conjTranspose_same (E.kraus a)

/-- A Kraus channel preserves the trace. -/
theorem trace_apply {dι : DecidableEq ι} (E : KrausChannel ι κ α) (ρ : Matrix ι ι ℂ) :
    (E.apply ρ).trace = ρ.trace := by
  let _ := dι
  calc
    (E.apply ρ).trace = ∑ a : α, (E.kraus a * ρ * (E.kraus a)ᴴ).trace := by
      rw [apply, Matrix.trace_sum]
    _ = ∑ a : α, ((E.kraus a)ᴴ * E.kraus a * ρ).trace := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ a : α, (E.kraus a)ᴴ * E.kraus a) * ρ).trace := by
      rw [← Matrix.trace_sum, Matrix.sum_mul]
    _ = ρ.trace := by rw [E.sum_conjTranspose_mul, Matrix.one_mul]

/-- A Kraus channel maps density matrices to density matrices. -/
theorem apply_isDensityMatrix {_ : DecidableEq ι} (E : KrausChannel ι κ α) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (E.apply ρ) :=
  ⟨E.apply_posSemidef hρ.posSemidef, by rw [E.trace_apply, hρ.trace_eq_one]⟩

/-- The identity channel on `Matrix I I ℂ` with Kraus index type `Unit`. -/
def id (I : Type*) [Fintype I] [DecidableEq I] : KrausChannel I I Unit where
  kraus _ := 1
  sum_conjTranspose_mul := by simp

@[simp]
theorem id_kraus [DecidableEq ι] (j : Unit) : (KrausChannel.id ι).kraus j = 1 := by rfl

@[simp]
theorem id_apply [DecidableEq ι] (ρ : Matrix ι ι ℂ) : (KrausChannel.id ι).apply ρ = ρ := by
  simp [KrausChannel.id, apply]

/-- A channel generated by a single isometry `V : Matrix κ ι ℂ` (`Vᴴ * V = 1`). -/
def ofIsometry [DecidableEq ι] (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) : KrausChannel ι κ Unit where
  kraus _ := V
  sum_conjTranspose_mul := by simpa using hV

@[simp]
theorem ofIsometry_kraus [DecidableEq ι] (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1) (j : Unit) :
    (ofIsometry V hV).kraus j = V := by rfl

@[simp]
theorem ofIsometry_apply [DecidableEq ι] (V : Matrix κ ι ℂ) (hV : Vᴴ * V = 1)
    (ρ : Matrix ι ι ℂ) : (ofIsometry V hV).apply ρ = V * ρ * Vᴴ := by
  simp [ofIsometry, apply]

/-- A unitary channel `ρ ↦ U ρ Uᴴ` for `U ∈ unitaryGroup ι ℂ`. -/
def ofUnitary [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) :
    KrausChannel ι ι Unit :=
  ofIsometry U (by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU)

@[simp]
theorem ofUnitary_kraus [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) (j : Unit) :
    (ofUnitary U hU).kraus j = U := by rfl

@[simp]
theorem ofUnitary_apply [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ)
    (ρ : Matrix ι ι ℂ) : (ofUnitary U hU).apply ρ = U * ρ * Uᴴ := by
  simp [ofUnitary, ofIsometry_apply]

/-- Composition of Kraus channels: `(F.comp E)(ρ) = F(E(ρ))`. -/
def comp {dι : DecidableEq ι} {dκ : DecidableEq κ}
    (F : KrausChannel κ μ β) (E : KrausChannel ι κ α) :
    @KrausChannel ι μ (β × α) _ _ _ dι where
  kraus p := F.kraus p.1 * E.kraus p.2
  sum_conjTranspose_mul := by
    let _ := dι
    let _ := dκ
    rw [Fintype.sum_prod_type]
    calc
      ∑ b : β, ∑ a : α, (F.kraus b * E.kraus a)ᴴ * (F.kraus b * E.kraus a)
          = ∑ a : α, (E.kraus a)ᴴ * (∑ b : β, (F.kraus b)ᴴ * F.kraus b) * E.kraus a := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp only [conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = ∑ a : α, (E.kraus a)ᴴ * E.kraus a := by
            simp only [F.sum_conjTranspose_mul, Matrix.mul_one]
      _ = 1 := E.sum_conjTranspose_mul

@[simp]
theorem comp_kraus {_ : DecidableEq ι} {_ : DecidableEq κ}
    (F : KrausChannel κ μ β) (E : KrausChannel ι κ α) (p : β × α) :
    (F.comp E).kraus p = F.kraus p.1 * E.kraus p.2 := by rfl

theorem comp_apply {_ : DecidableEq ι} {_ : DecidableEq κ}
    (F : KrausChannel κ μ β) (E : KrausChannel ι κ α) (ρ : Matrix ι ι ℂ) :
    (F.comp E).apply ρ = F.apply (E.apply ρ) := by
  simp only [comp, apply, Fintype.sum_prod_type, conjTranspose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_assoc]

/-- Tensor product of two Kraus channels `E₁ ⊗ E₂` on `Matrix (ι × κ) (ι × κ) ℂ`. -/
def tensor {dι : DecidableEq ι} {dκ : DecidableEq κ} {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (E₁ : KrausChannel ι ι' α) (E₂ : KrausChannel κ κ' β) :
    @KrausChannel (ι × κ) (ι' × κ') (α × β) _ _ _ (@instDecidableEqProd ι κ dι dκ) where
  kraus p := E₁.kraus p.1 ⊗ₖ E₂.kraus p.2
  sum_conjTranspose_mul := by
    let _ := dι
    let _ := dκ
    rw [Fintype.sum_prod_type]
    have hmul : ∀ a b, (E₁.kraus a ⊗ₖ E₂.kraus b)ᴴ * (E₁.kraus a ⊗ₖ E₂.kraus b) =
        ((E₁.kraus a)ᴴ * E₁.kraus a) ⊗ₖ ((E₂.kraus b)ᴴ * E₂.kraus b) := fun a b => by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul]
    simp_rw [hmul]
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [show (∑ a : α, ((E₁.kraus a)ᴴ * E₁.kraus a) i₁ i₂) = (1 : Matrix ι ι ℂ) i₁ i₂ by
        rw [← Matrix.sum_apply, E₁.sum_conjTranspose_mul],
      show (∑ b : β, ((E₂.kraus b)ᴴ * E₂.kraus b) k₁ k₂) = (1 : Matrix κ κ ℂ) k₁ k₂ by
        rw [← Matrix.sum_apply, E₂.sum_conjTranspose_mul]]
    by_cases h1 : i₁ = i₂ <;> by_cases h2 : k₁ = k₂ <;> simp [Matrix.one_apply, h1, h2]

@[simp]
theorem tensor_kraus {_ : DecidableEq ι} {_ : DecidableEq κ}
    {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (E₁ : KrausChannel ι ι' α) (E₂ : KrausChannel κ κ' β) (p : α × β) :
    (E₁.tensor E₂).kraus p = E₁.kraus p.1 ⊗ₖ E₂.kraus p.2 := by rfl

/-- The partial trace channel `ρ ↦ Tr_K ρ` from `I × K` to `I`. -/
def traceRightChannel (I K : Type*) [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] :
    KrausChannel (I × K) I K where
  kraus k := Matrix.of fun i p => if p = (i, k) then 1 else 0
  sum_conjTranspose_mul := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.ext_iff]
    by_cases h : i₁ = i₂ ∧ k₁ = k₂
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [Finset.sum_eq_single k₁]
      · rw [Finset.sum_eq_single i₁]
        · simp
        · intro i _ hi; simp [hi.symm]
        · simp
      · intro k _ hk
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hk.symm]
      · simp
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
      by_cases h1 : i₁ = i ∧ k₁ = k
      · rcases h1 with ⟨rfl, rfl⟩
        have h2 : ¬(i₂ = i₁ ∧ k₂ = k₁) := fun ⟨a, b⟩ => h ⟨a.symm, b.symm⟩
        simp [h2]
      · simp [h1]

theorem traceRightChannel_apply [DecidableEq ι] [DecidableEq κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    (traceRightChannel ι κ).apply ρ = partialTraceRight ρ := by
  ext i j
  simp only [apply, traceRightChannel, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
    Matrix.of_apply, partialTraceRight_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    ∑ x : ι × κ, (∑ y : ι × κ, (if y = (i, k) then (1 : ℂ) else 0) * ρ y x) *
        star (if x = (j, k) then (1 : ℂ) else 0)
        = ∑ x : ι × κ, ρ (i, k) x * star (if x = (j, k) then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 1
          rw [Finset.sum_eq_single (i, k)]
          · simp
          · intro y _ hy; simp [hy]
          · simp
    _ = ρ (i, k) (j, k) := by
          rw [Finset.sum_eq_single (j, k)]
          · simp
          · intro x _ hx; simp [hx]
          · simp

end KrausChannel

/-! ### Operator norm invariance and variational characterization -/

section OpNorm

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Left multiplication by a unitary preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_unitary_mul [DecidableEq ι] [DecidableEq κ]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (A : Matrix ι κ ℂ) : ‖U * A‖ = ‖A‖ := by
  have hsq : ‖U * A‖ * ‖U * A‖ = ‖A‖ * ‖A‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.l2_opNorm_conjTranspose_mul_self]
    have hUU : Uᴴ * U = 1 := by
      simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hUU, Matrix.one_mul]
  nlinarith [norm_nonneg (U * A), norm_nonneg A]

/-- Right multiplication by a unitary preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_mul_unitary [DecidableEq κ] (A : Matrix ι κ ℂ) {V : Matrix κ κ ℂ}
    (hV : V ∈ unitaryGroup κ ℂ) : ‖A * V‖ = ‖A‖ := by
  classical
  have hVh : Vᴴ ∈ unitaryGroup κ ℂ := by
    simpa only [star_eq_conjTranspose] using Unitary.star_mem hV
  rw [← Matrix.l2_opNorm_conjTranspose (A * V), conjTranspose_mul,
    l2_opNorm_unitary_mul hVh, Matrix.l2_opNorm_conjTranspose]

/-- Unitary conjugation preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_conj_unitary [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (A : Matrix ι ι ℂ) : ‖U * A * Uᴴ‖ = ‖A‖ := by
  have hUh : Uᴴ ∈ unitaryGroup ι ℂ := by
    simpa only [star_eq_conjTranspose] using Unitary.star_mem hU
  rw [l2_opNorm_mul_unitary _ hUh, l2_opNorm_unitary_mul hU]

private theorem l2_opNorm_reindex_le {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (e₁ : ι ≃ ι') (e₂ : κ ≃ κ') (A : Matrix ι κ ℂ) :
    ‖Matrix.reindex e₁ e₂ A‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def (Matrix.reindex e₁ e₂ A)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
  let u : EuclideanSpace ℂ κ := WithLp.toLp 2 fun k => v.ofLp (e₂ k)
  have hu : ‖u‖ = ‖v‖ := by
    have hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv e₂ (fun k => ‖u.ofLp k‖ ^ 2) (fun k' => ‖v.ofLp k'‖ ^ 2)
        fun _ => rfl
    nlinarith [norm_nonneg u, norm_nonneg v]
  have hmap : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := ι') (n := κ')).trans
      LinearMap.toContinuousLinearMap) (Matrix.reindex e₁ e₂ A) v‖ =
      ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := ι) (n := κ)).trans
      LinearMap.toContinuousLinearMap) A u‖ := by
    have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := ι') (n := κ')).trans
        LinearMap.toContinuousLinearMap) (Matrix.reindex e₁ e₂ A) v‖ ^ 2 =
        ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := ι) (n := κ)).trans
        LinearMap.toContinuousLinearMap) A u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Fintype.sum_equiv e₁.symm _ _ fun i' => ?_
      congr 2
      change ((Matrix.reindex e₁ e₂ A) *ᵥ v.ofLp) i' = (A *ᵥ u.ofLp) (e₁.symm i')
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv e₂.symm _ _ fun k' => by simp [u]
    nlinarith [norm_nonneg (((Matrix.toEuclideanLin (𝕜 := ℂ) (m := ι') (n := κ')).trans
        LinearMap.toContinuousLinearMap) (Matrix.reindex e₁ e₂ A) v),
      norm_nonneg (((Matrix.toEuclideanLin (𝕜 := ℂ) (m := ι) (n := κ)).trans
        LinearMap.toContinuousLinearMap) A u)]
  rw [hmap, ← hu]
  have hle := (((Matrix.toEuclideanLin (𝕜 := ℂ) (m := ι) (n := κ)).trans
    LinearMap.toContinuousLinearMap) A).le_opNorm u
  rwa [← Matrix.l2_opNorm_def] at hle

/-- Reindexing rows and columns by equivalences preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_reindex {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (e₁ : ι ≃ ι') (e₂ : κ ≃ κ') (A : Matrix ι κ ℂ) :
    ‖Matrix.reindex e₁ e₂ A‖ = ‖A‖ := by
  apply le_antisymm (l2_opNorm_reindex_le e₁ e₂ A)
  have hback : Matrix.reindex e₁.symm e₂.symm (Matrix.reindex e₁ e₂ A) = A := by
    ext i k; simp [Matrix.reindex_apply]
  simpa only [hback] using l2_opNorm_reindex_le e₁.symm e₂.symm (Matrix.reindex e₁ e₂ A)

omit [Fintype ι] in
/-- Coordinate evaluation of `Matrix.toEuclideanLin M ψ`. -/
private theorem ofLp_toEuclideanLin [DecidableEq κ] (M : Matrix ι κ ℂ) (ψ : EuclideanSpace ℂ κ) :
    (M.toEuclideanLin ψ).ofLp = M *ᵥ ψ.ofLp :=
  rfl

omit [Fintype ι] in
/-- Multiplicativity of `Matrix.toEuclideanLin` on matrix products. -/
theorem toEuclideanLin_mul {μ : Type*} [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) (v : EuclideanSpace ℂ μ) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  simp [Matrix.mulVec_mulVec]

omit [Fintype ι] in
/-- A finite sum of Hermitian matrices is Hermitian. -/
theorem isHermitian_sum {α : Type*} (s : Finset α) (f : α → Matrix ι ι ℂ)
    (hf : ∀ a ∈ s, (f a).IsHermitian) : (∑ a ∈ s, f a).IsHermitian := by
  change (∑ a ∈ s, f a)ᴴ = ∑ a ∈ s, f a
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun a ha => (hf a ha).eq

/-- The trace pairing `Tr[M |ψ⟩⟨ψ|]` equals the quadratic form `⟨ψ, M ψ⟩`. -/
theorem trace_mul_pureState [DecidableEq ι] (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (M * pureState ψ).trace = inner ℂ ψ (M.toEuclideanLin ψ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
    PiLp.inner_apply, RCLike.inner_apply, ofLp_toEuclideanLin, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [starRingEnd_apply]
  ring

/-- The quadratic form `⟨ψ, M ψ⟩` has magnitude at most `‖M‖ * ‖ψ‖ ^ 2`. -/
theorem norm_inner_toEuclideanLin_le [DecidableEq ι] (M : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    ‖inner ℂ ψ (M.toEuclideanLin ψ)‖ ≤ ‖M‖ * ‖ψ‖ ^ 2 := by
  calc
    ‖inner ℂ ψ (M.toEuclideanLin ψ)‖
        ≤ ‖ψ‖ * ‖M.toEuclideanLin ψ‖ := norm_inner_le_norm ψ (M.toEuclideanLin ψ)
    _ = ‖ψ‖ * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M ψ‖ := rfl
    _ ≤ ‖ψ‖ * (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M‖ * ‖ψ‖) := by
          gcongr
          exact (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M).le_opNorm ψ
    _ = ‖M‖ * ‖ψ‖ ^ 2 := by
          rw [Matrix.l2_opNorm_toEuclideanCLM]; ring

/-- For positive semidefinite `M`, if `Re ⟨ψ, M ψ⟩ ≤ c ‖ψ‖²` for all `ψ`, then `‖M‖ ≤ c`. -/
theorem l2_opNorm_le_of_forall_re_inner_le [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ψ : EuclideanSpace ℂ ι, (inner ℂ ψ (M.toEuclideanLin ψ)).re ≤ c * ‖ψ‖ ^ 2) :
    ‖M‖ ≤ c := by
  by_cases hne : Nonempty ι
  · rw [hM.l2_opNorm_eq_eigenvalues₀_zero]
    let e := hM.isHermitian.eigenvectorBasis
    have hmem : ((hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ : ℝ) : ℂ) ∈
        M.charpoly.roots := by
      rw [hM.isHermitian.roots_charpoly_eq_eigenvalues₀]
      exact Multiset.mem_map.mpr
        ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    rw [hM.isHermitian.roots_charpoly_eq_eigenvalues, Multiset.mem_map] at hmem
    rcases hmem with ⟨i, _, hi⟩
    have hi' : hM.isHermitian.eigenvalues i = hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      Complex.ofReal_injective hi
    rw [← hi']
    have hev := hM.isHermitian.mulVec_eigenvectorBasis i
    have hnorm : ‖e i‖ = 1 := e.orthonormal.1 i
    have hinner : inner ℂ (e i) (M.toEuclideanLin (e i)) = (hM.isHermitian.eigenvalues i : ℂ) := by
      have hto : M.toEuclideanLin (e i) = (hM.isHermitian.eigenvalues i : ℂ) • (e i) := by
        ext j
        simpa [ofLp_toEuclideanLin] using congrFun hev j
      rw [hto, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm]
      simp
    have hle := h (e i)
    rw [hinner, Complex.ofReal_re, hnorm, one_pow, mul_one] at hle
    exact hle
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hzero : M = 0 := Subsingleton.elim M 0
    simpa [hzero] using hc

/-- For any matrix `M` and density matrix `ρ`, `Re Tr[M ρ] ≤ ‖M‖`. -/
theorem re_trace_mul_le_l2_opNorm [DecidableEq ι] (M : Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : (M * ρ).trace.re ≤ ‖M‖ := by
  have hspec := hρ.posSemidef.isHermitian.spectral_theorem
  let U := hρ.posSemidef.isHermitian.eigenvectorUnitary
  let lam := hρ.posSemidef.isHermitian.eigenvalues
  let e := hρ.posSemidef.isHermitian.eigenvectorBasis
  have hlam_nonneg : ∀ i, 0 ≤ lam i := hρ.posSemidef.eigenvalues_nonneg
  have hsum_lam : ∑ i : ι, lam i = 1 := by
    have ht := hρ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one] at ht
    have hre := congrArg Complex.re ht
    simpa using hre.symm
  have hρ_sum : ρ = ∑ i : ι, (lam i : ℂ) • pureState (e i) := by
    ext a b
    have h1 := congrFun (congrFun hspec a) b
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_apply, Matrix.sum_apply, Matrix.smul_apply, pureState_apply, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Function.comp_apply] at h1 ⊢
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hU : ∀ x, (U : Matrix ι ι ℂ) x i = (e i).ofLp x := fun x =>
      hρ.posSemidef.isHermitian.eigenvectorUnitary_apply x i
    rw [hU a, hU b]
    change (e i).ofLp a * (lam i : ℂ) * star ((e i).ofLp b) =
      (lam i : ℂ) * ((e i).ofLp a * star ((e i).ofLp b))
    ring
  rw [hρ_sum, Matrix.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    ∑ i : ι, lam i * (M * pureState (e i)).trace.re
        ≤ ∑ i : ι, lam i * ‖M‖ := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hlam_nonneg i)
          rw [trace_mul_pureState]
          have hle := (Complex.re_le_norm _).trans (norm_inner_toEuclideanLin_le M (e i))
          simpa [e.orthonormal.1 i] using hle
    _ = (∑ i : ι, lam i) * ‖M‖ := (Finset.sum_mul ..).symm
    _ = ‖M‖ := by rw [hsum_lam, one_mul]

/-- For positive semidefinite `M` on a nonempty finite space, some pure state achieves
`Re Tr[M |ψ⟩⟨ψ|] = ‖M‖`. -/
theorem exists_unit_re_trace_mul_pureState_eq_l2_opNorm [Nonempty ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    ∃ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 ∧ (M * pureState ψ).trace.re = ‖M‖ := by
  have hnorm : ‖M‖ = hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    hM.l2_opNorm_eq_eigenvalues₀_zero
  have hmem : ((hM.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ : ℝ) : ℂ) ∈
      M.charpoly.roots := by
    rw [hM.isHermitian.roots_charpoly_eq_eigenvalues₀]
    exact Multiset.mem_map.mpr
      ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  rw [hM.isHermitian.roots_charpoly_eq_eigenvalues, Multiset.mem_map] at hmem
  rcases hmem with ⟨i, _, hi⟩
  have heq : hM.isHermitian.eigenvalues i = ‖M‖ := (Complex.ofReal_injective hi).trans hnorm.symm
  let ψ := hM.isHermitian.eigenvectorBasis i
  refine ⟨ψ, hM.isHermitian.eigenvectorBasis.orthonormal.1 i, ?_⟩
  rw [trace_mul_pureState]
  have hto : M.toEuclideanLin ψ = (hM.isHermitian.eigenvalues i : ℂ) • ψ := by
    ext j
    simpa [ofLp_toEuclideanLin] using
      congrFun (hM.isHermitian.mulVec_eigenvectorBasis i) j
  rw [hto, inner_smul_right, inner_self_eq_norm_sq_to_K,
    hM.isHermitian.eigenvectorBasis.orthonormal.1 i]
  simp [heq]

/-- Tensoring with the identity matrix on a nonempty space preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_kronecker_one [DecidableEq ι] [DecidableEq κ] [Nonempty κ]
    (A : Matrix ι ι ℂ) :
    ‖A ⊗ₖ (1 : Matrix κ κ ℂ)‖ = ‖A‖ := by
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
    have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℂ) (m := ι × κ) (n := ι × κ)).trans
        LinearMap.toContinuousLinearMap) (A ⊗ₖ (1 : Matrix κ κ ℂ)) v‖ ^ 2 ≤
        (‖A‖ * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
      calc
        ∑ k : κ, ∑ i : ι, ‖(((A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ v.ofLp) (i, k))‖ ^ 2
            = ∑ k : κ, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
                (WithLp.toLp 2 fun i => v.ofLp (i, k))‖ ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun i _ => ?_
              congr 2
              simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
                Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
                mul_zero, ite_mul, zero_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_eq_single k]
              · simp
              · intro k' _ hk'; simp [Ne.symm hk']
              · simp
        _ ≤ ∑ k : κ, (‖A‖ *
              ‖(WithLp.toLp 2 fun i => v.ofLp (i, k) : EuclideanSpace ℂ ι)‖) ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hle := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm
                (WithLp.toLp 2 fun i => v.ofLp (i, k))
              rw [Matrix.l2_opNorm_toEuclideanCLM] at hle
              exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = ‖A‖ ^ 2 * ∑ k : κ, ∑ i : ι, ‖v.ofLp (i, k)‖ ^ 2 := by
              simp_rw [mul_pow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
        _ = (‖A‖ * ‖v‖) ^ 2 := by
              rw [mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg v))).mp hsq
  · obtain ⟨k₀⟩ := ‹Nonempty κ›
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (A ⊗ₖ (1 : Matrix κ κ ℂ))) fun u => ?_
    let v : EuclideanSpace ℂ (ι × κ) :=
      WithLp.toLp 2 fun p => if p.2 = k₀ then u.ofLp p.1 else 0
    have hv : ‖v‖ = ‖u‖ := by
      have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, v, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro k _ hk; simp [hk]
        · simp
      nlinarith [norm_nonneg v, norm_nonneg u]
    have hmap : ‖Matrix.toEuclideanCLM (n := ι × κ) (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix κ κ ℂ)) v‖ =
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A u‖ := by
      have hsq : ‖Matrix.toEuclideanCLM (n := ι × κ) (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix κ κ ℂ)) v‖ ^ 2 =
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A u‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hval : ∀ k : κ, ((A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ v.ofLp) (i, k) =
            if k = k₀ then (A *ᵥ u.ofLp) i else 0 := by
          intro k
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
            Matrix.one_apply, v]
          by_cases hk : k = k₀
          · subst hk
            simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single k]
            · simp
            · intro k' _ hk'; simp [hk']
            · simp
          · simp only [hk, ↓reduceIte]
            refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k' _ => ?_
            by_cases hkk' : k = k'
            · subst hkk'; simp [hk]
            · simp [hkk']
        simp_rw [hval]
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro k _ hk; simp [hk]
        · simp
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := ι × κ) (𝕜 := ℂ)
        (A ⊗ₖ (1 : Matrix κ κ ℂ)) v), norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A u)]
    have hle := (Matrix.toEuclideanCLM (n := ι × κ) (𝕜 := ℂ)
      (A ⊗ₖ (1 : Matrix κ κ ℂ))).le_opNorm v
    rw [Matrix.l2_opNorm_toEuclideanCLM, hv, hmap] at hle
    exact hle

/-- Left-tensoring with the identity matrix preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_one_kronecker [DecidableEq ι] [DecidableEq κ] [Nonempty κ]
    (A : Matrix ι ι ℂ) :
    ‖(1 : Matrix κ κ ℂ) ⊗ₖ A‖ = ‖A‖ := by
  have hre : Matrix.reindex (Equiv.prodComm κ ι) (Equiv.prodComm κ ι) ((1 : Matrix κ κ ℂ) ⊗ₖ A) =
      A ⊗ₖ (1 : Matrix κ κ ℂ) := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp [Matrix.reindex_apply, kroneckerMap_apply, mul_comm]
  rw [← l2_opNorm_reindex (Equiv.prodComm κ ι) (Equiv.prodComm κ ι), hre, l2_opNorm_kronecker_one]

end OpNorm

/-! ### Orthogonal projectors -/

/-- An orthogonal projector on a finite-dimensional Hilbert space: Hermitian and idempotent. -/
structure IsOrthProj {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) : Prop where
  /-- An orthogonal projector is Hermitian (`Pᴴ = P`). -/
  isHermitian : P.IsHermitian
  /-- An orthogonal projector is idempotent (`P * P = P`). -/
  mul_self : P * P = P

namespace IsOrthProj

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Every orthogonal projector is positive semidefinite. -/
theorem posSemidef {P : Matrix ι ι ℂ} (hP : IsOrthProj P) : P.PosSemidef := by
  have h : P = Pᴴ * P := by rw [hP.isHermitian.eq, hP.mul_self]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self P

/-- Every orthogonal projector satisfies `P ≤ 1` in the Loewner order. -/
theorem le_one {P : Matrix ι ι ℂ} (hP : IsOrthProj P) : P ≤ 1 := by
  rw [Matrix.le_iff]
  have hQ : IsOrthProj (1 - P) :=
    ⟨Matrix.isHermitian_one.sub hP.isHermitian, by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP.mul_self]
      abel⟩
  exact hQ.posSemidef

/-- Every orthogonal projector has `ℓ²` operator norm at most `1`. -/
theorem l2_opNorm_le_one {P : Matrix ι ι ℂ} (hP : IsOrthProj P) : ‖P‖ ≤ 1 := by
  have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hP.isHermitian.eq, hP.mul_self]
  nlinarith [norm_nonneg P]

/-- A nonzero orthogonal projector has `ℓ²` operator norm equal to `1`. -/
theorem l2_opNorm_eq_one {P : Matrix ι ι ℂ} (hP : IsOrthProj P) (hne : P ≠ 0) : ‖P‖ = 1 := by
  have hpos : 0 < ‖P‖ := norm_pos_iff.mpr hne
  have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hP.isHermitian.eq, hP.mul_self]
  nlinarith

/-- Conjugating an orthogonal projector by a unitary yields an orthogonal projector. -/
theorem conj_unitary {P : Matrix ι ι ℂ} (hP : IsOrthProj P) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) : IsOrthProj (Uᴴ * P * U) := by
  have hUU : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  refine ⟨?_, ?_⟩
  · change (Uᴴ * P * U)ᴴ = Uᴴ * P * U
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hP.isHermitian.eq,
      Matrix.mul_assoc]
  · calc
      Uᴴ * P * U * (Uᴴ * P * U) = Uᴴ * P * (U * Uᴴ) * P * U := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (P * P) * U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * P * U := by rw [hP.mul_self]

/-- The Kronecker product of two orthogonal projectors is an orthogonal projector. -/
theorem kronecker {P : Matrix ι ι ℂ} {Q : Matrix κ κ ℂ} (hP : IsOrthProj P) (hQ : IsOrthProj Q) :
    IsOrthProj (P ⊗ₖ Q) := by
  refine ⟨?_, ?_⟩
  · change (P ⊗ₖ Q)ᴴ = P ⊗ₖ Q
    rw [conjTranspose_kronecker, hP.isHermitian.eq, hQ.isHermitian.eq]
  · rw [← mul_kronecker_mul, hP.mul_self, hQ.mul_self]

/-- The identity matrix is an orthogonal projector. -/
theorem one : IsOrthProj (1 : Matrix ι ι ℂ) :=
  ⟨Matrix.isHermitian_one, Matrix.mul_one 1⟩

/-- A pure state `|ψ⟩⟨ψ|` of a unit vector `ψ` is an orthogonal projector. -/
theorem pureState_of_norm_eq_one {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    IsOrthProj (pureState ψ) := by
  refine ⟨(posSemidef_pureState ψ).isHermitian, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, pureState_apply]
  calc
    ∑ k : ι, ψ.ofLp i * star (ψ.ofLp k) * (ψ.ofLp k * star (ψ.ofLp j))
        = ψ.ofLp i * star (ψ.ofLp j) * ∑ k : ι, star (ψ.ofLp k) * ψ.ofLp k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ψ.ofLp i * star (ψ.ofLp j) * ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
          congr 1
          rw [EuclideanSpace.norm_sq_eq]
          push_cast
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          push_cast; rfl
    _ = ψ.ofLp i * star (ψ.ofLp j) := by rw [hψ]; norm_num

/-- Reindexing an orthogonal projector by an equivalence yields an orthogonal projector. -/
theorem reindex {P : Matrix ι ι ℂ} (hP : IsOrthProj P) (e : ι ≃ κ) :
    IsOrthProj (Matrix.reindex e e P) := by
  refine ⟨?_, ?_⟩
  · change (Matrix.reindex e e P)ᴴ = Matrix.reindex e e P
    ext i j
    simpa [Matrix.reindex_apply] using congrFun (congrFun hP.isHermitian.eq (e.symm i)) (e.symm j)
  · ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hmul := congrFun (congrFun hP.mul_self (e.symm i)) (e.symm j)
    rw [Matrix.mul_apply] at hmul
    exact (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans hmul

/-- The order inequality `P ⊗ₖ Q ≤ P ⊗ₖ 1` for orthogonal projectors. -/
theorem kronecker_le_kronecker_one {P : Matrix ι ι ℂ} {Q : Matrix κ κ ℂ}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q) : P ⊗ₖ Q ≤ P ⊗ₖ (1 : Matrix κ κ ℂ) := by
  rw [Matrix.le_iff]
  have hsub : P ⊗ₖ (1 : Matrix κ κ ℂ) - P ⊗ₖ Q = P ⊗ₖ (1 - Q) := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp [kroneckerMap_apply, mul_sub]
  rw [hsub]
  exact hP.posSemidef.kronecker (Matrix.le_iff.mp hQ.le_one)

end IsOrthProj

/-! ### Stinespring unitary dilation for Kraus channels -/

/-- **Stinespring unitary dilation** on a finite-dimensional register `P × E` with Kraus index `J`:
given a Kraus channel `E : KrausChannel (P × E_in) P J`, fixed base states `e₀ : E_in` and
`j₀ : J`, there exists a unitary matrix `U ∈ unitaryGroup (P × E_in × J) ℂ` whose action on the
embedded subspace `P × E_in × {j₀}` implements the Stinespring isometry
`|p, e, j₀⟩ ↦ ∑ j', (K_{j'} |p, e⟩) ⊗ |e₀, j'⟩`. -/
theorem KrausChannel.exists_unitary_dilation {P E_in J : Type*}
    [Fintype P] [Fintype E_in] [Fintype J]
    [DecidableEq P] [DecidableEq E_in] [DecidableEq J]
    (E : KrausChannel (P × E_in) P J) (e₀ : E_in) (j₀ : J) :
    ∃ U ∈ Matrix.unitaryGroup (P × E_in × J) ℂ,
      ∀ (p' : P) (e' : E_in) (j' : J) (p : P) (e : E_in),
        U (p', e', j') (p, e, j₀) = if e' = e₀ then E.kraus j' p' (p, e) else 0 := by
  classical
  let ι := P × E_in × J
  let v : P × E_in → EuclideanSpace ℂ (P × E_in × J) := fun x =>
    WithLp.toLp 2 fun q : P × E_in × J => if q.2.1 = e₀ then E.kraus q.2.2 q.1 x else 0
  have hv_ortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro x y
    have hinner : inner ℂ (v x) (v y) =
        ∑ p' : P, ∑ e' : E_in, ∑ j' : J,
          (if e' = e₀ then E.kraus j' p' y else 0) *
            star (if e' = e₀ then E.kraus j' p' x else 0) := by
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun j' _ => ?_
      simp only [RCLike.inner_apply, starRingEnd_apply, v]
    have hsum : ∑ p' : P, ∑ e' : E_in, ∑ j' : J,
        (if e' = e₀ then E.kraus j' p' y else 0) *
          star (if e' = e₀ then E.kraus j' p' x else 0) =
        (∑ j' : J, (E.kraus j')ᴴ * E.kraus j') x y := by
      calc
        ∑ p' : P, ∑ e' : E_in, ∑ j' : J,
            (if e' = e₀ then E.kraus j' p' y else 0) *
              star (if e' = e₀ then E.kraus j' p' x else 0)
            = ∑ p' : P, ∑ j' : J, E.kraus j' p' y * star (E.kraus j' p' x) := by
              refine Finset.sum_congr rfl fun p' _ => ?_
              rw [Finset.sum_eq_single e₀]
              · simp
              · intro e' _ he'; simp [he']
              · simp
        _ = ∑ j' : J, ∑ p' : P, star (E.kraus j' p' x) * E.kraus j' p' y := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun p' _ => mul_comm _ _
        _ = (∑ j' : J, (E.kraus j')ᴴ * E.kraus j') x y := by
              simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply]
    rw [hinner, hsum, E.sum_conjTranspose_mul, Matrix.one_apply]
  let H := EuclideanSpace ℂ ι
  let S : Submodule ℂ H := Submodule.span ℂ (Set.range v)
  have hS_dim : Module.finrank ℂ S = Fintype.card (P × E_in) := by
    rw [finrank_span_eq_card hv_ortho.linearIndependent]
  have hcard_eq : Module.finrank ℂ Sᗮ = Fintype.card { q : ι // q.2.2 ≠ j₀ } := by
    have h1 := Submodule.finrank_add_finrank_orthogonal S
    have h2 : Module.finrank ℂ H = Fintype.card ι := finrank_euclideanSpace
    have h3 : Fintype.card (P × E_in) + Fintype.card { q : ι // q.2.2 ≠ j₀ } = Fintype.card ι := by
      have heq : (P × E_in) ⊕ { q : ι // q.2.2 ≠ j₀ } ≃ ι :=
        { toFun := fun s => match s with
            | Sum.inl x => (x.1, x.2, j₀)
            | Sum.inr q => q.1
          invFun := fun q => if hq : q.2.2 = j₀ then Sum.inl (q.1, q.2.1) else Sum.inr ⟨q, hq⟩
          left_inv := fun s => by
            cases s with
            | inl x => simp
            | inr q => simp [q.2]
          right_inv := fun q => by
            by_cases hq : q.2.2 = j₀
            · rcases q with ⟨p, e, j⟩; dsimp at hq; subst hq; simp
            · simp [hq] }
      rw [← Fintype.card_sum, Fintype.card_congr heq]
    omega
  let bPerp : OrthonormalBasis (Fin (Module.finrank ℂ Sᗮ)) ℂ Sᗮ := stdOrthonormalBasis ℂ Sᗮ
  let eRem : { q : ι // q.2.2 ≠ j₀ } ≃ Fin (Module.finrank ℂ Sᗮ) :=
    (Fintype.equivFin _).trans (finCongr hcard_eq.symm)
  let cols : ι → H := fun q =>
    if hq : q.2.2 = j₀ then v (q.1, q.2.1)
    else (bPerp (eRem ⟨q, hq⟩) : H)
  have hcols_ortho : Orthonormal ℂ cols := by
    rw [orthonormal_iff_ite]
    intro q₁ q₂
    by_cases h1 : q₁.2.2 = j₀ <;> by_cases h2 : q₂.2.2 = j₀
    · simp only [cols, h1, h2, ↓reduceDIte]
      rw [orthonormal_iff_ite.mp hv_ortho]
      rcases q₁ with ⟨p₁, e₁, j₁⟩; rcases q₂ with ⟨p₂, e₂, j₂⟩
      dsimp at h1 h2; subst h1; subst h2
      by_cases hp : (p₁, e₁) = (p₂, e₂)
      · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; simp
      · have hne : (p₁, e₁, j₂) ≠ (p₂, e₂, j₂) := fun h =>
          hp (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
        simp [hp, hne]
    · simp only [cols, h1, h2, ↓reduceDIte]
      have hne : q₁ ≠ q₂ := fun heq => h2 (heq ▸ h1)
      simp only [hne, ↓reduceIte]
      have hmem1 : v (q₁.1, q₁.2.1) ∈ S := Submodule.subset_span ⟨(q₁.1, q₁.2.1), rfl⟩
      have hmem2 : (bPerp (eRem ⟨q₂, h2⟩) : H) ∈ Sᗮ := (bPerp (eRem ⟨q₂, h2⟩)).2
      exact Submodule.inner_right_of_mem_orthogonal hmem1 hmem2
    · simp only [cols, h1, h2, ↓reduceDIte]
      have hne : q₁ ≠ q₂ := fun heq => h1 (heq ▸ h2)
      simp only [hne, ↓reduceIte]
      have hmem1 : (bPerp (eRem ⟨q₁, h1⟩) : H) ∈ Sᗮ := (bPerp (eRem ⟨q₁, h1⟩)).2
      have hmem2 : v (q₂.1, q₂.2.1) ∈ S := Submodule.subset_span ⟨(q₂.1, q₂.2.1), rfl⟩
      exact Submodule.inner_left_of_mem_orthogonal hmem2 hmem1
    · simp only [cols, h1, h2, ↓reduceDIte]
      have hsub : inner ℂ (bPerp (eRem ⟨q₁, h1⟩) : H) (bPerp (eRem ⟨q₂, h2⟩) : H) =
          inner ℂ (bPerp (eRem ⟨q₁, h1⟩)) (bPerp (eRem ⟨q₂, h2⟩)) := rfl
      rw [hsub, orthonormal_iff_ite.mp bPerp.orthonormal]
      by_cases hq : q₁ = q₂
      · subst hq; simp
      · have hne : eRem ⟨q₁, h1⟩ ≠ eRem ⟨q₂, h2⟩ := fun h =>
          hq (congrArg Subtype.val (eRem.injective h))
        simp [hq, hne]
  let U : Matrix ι ι ℂ := Matrix.of fun row col => (cols col).ofLp row
  refine ⟨U, (Matrix.mem_unitaryGroup_iff_orthonormal_cols U).mpr ?_, ?_⟩
  · have heq : (fun j : ι => WithLp.toLp 2 fun i : ι => U i j) = cols := by
      funext j; ext i; rfl
    rw [heq]
    exact hcols_ortho
  · intro p' e' j' p e
    simp [U, cols, v]

end Papers.arxiv_2410_22157
