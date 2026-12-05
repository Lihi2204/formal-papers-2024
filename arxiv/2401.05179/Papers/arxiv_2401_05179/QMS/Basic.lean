module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florentin Münch, Melchior Wirth, Haonan Zhang, "Intertwining Curvature Bounds for Graphs and
Quantum Markov Semigroups", arXiv:2401.05179 (v1), https://arxiv.org/abs/2401.05179v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Matrix Normalized Trace, Adjoints, and Complete Positivity

Foundational finite-dimensional matrix-algebra infrastructure for quantum Markov semigroups:
normalized trace $\tau(A) = \frac{1}{|ι|} \mathrm{Tr}(A)$, faithful density states, GNS inner
products, star-preserving maps, trace and GNS adjoints ($T^\dagger$ and $T^{\dagger,\sigma}$), and
completely positive maps with Kadison–Schwarz and trace-adjoint closure properties.

## Main declarations

- `QuantumMarkovSemigroup.normTrace`, `QuantumMarkovSemigroup.IsDensityState`,
  `QuantumMarkovSemigroup.gnsInner`: normalized trace, faithful density states, and GNS inner
  product.
- `QuantumMarkovSemigroup.IsStarPreserving`, `QuantumMarkovSemigroup.traceAdjoint`,
  `QuantumMarkovSemigroup.gnsAdjoint`, `QuantumMarkovSemigroup.IsCompletelyPositive`: adjoints,
  star-preservation, complete positivity, and closure under composition, pointwise limits, and
  `traceAdjoint`.

## Source correspondence

Formalizes `Draft_2024_01_09_f.tex`, Section 3 introductory setup
(lines 893–923).

## Formalization notes

None.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Matrix

namespace Papers.arxiv_2401_05179

namespace QuantumMarkovSemigroup

section NormalizedTrace

variable {ι : Type*} [Fintype ι]

/-- Normalized matrix trace $\tau(A) = \frac{1}{|ι|} \mathrm{Tr}(A)$ on `Matrix ι ι ℂ`. -/
noncomputable def normTrace (A : Matrix ι ι ℂ) : ℂ := ((Fintype.card ι : ℝ) : ℂ)⁻¹ * A.trace

lemma normTrace_def (A : Matrix ι ι ℂ) :
    normTrace A = ((Fintype.card ι : ℝ) : ℂ)⁻¹ * A.trace := rfl
@[simp, grind =] lemma normTrace_zero : normTrace (0 : Matrix ι ι ℂ) = 0 := by
  simp [normTrace_def]
@[simp, grind =] lemma normTrace_add (A B : Matrix ι ι ℂ) :
    normTrace (A + B) = normTrace A + normTrace B := by
  simp [normTrace_def, Matrix.trace_add, mul_add]
@[simp, grind =] lemma normTrace_sub (A B : Matrix ι ι ℂ) :
    normTrace (A - B) = normTrace A - normTrace B := by
  simp [normTrace_def, Matrix.trace_sub, mul_sub]
@[simp, grind =] lemma normTrace_neg (A : Matrix ι ι ℂ) : normTrace (-A) = -normTrace A := by
  simp [normTrace_def, Matrix.trace_neg]
@[simp, grind =] lemma normTrace_smul (c : ℂ) (A : Matrix ι ι ℂ) :
    normTrace (c • A) = c * normTrace A := by
  simp [normTrace_def, Matrix.trace_smul, smul_eq_mul]; ring
@[simp] lemma normTrace_sum {κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ) :
    normTrace (∑ k ∈ s, f k) = ∑ k ∈ s, normTrace (f k) := by
  simp [normTrace_def, Matrix.trace_sum, Finset.mul_sum]
lemma normTrace_mul_comm (A B : Matrix ι ι ℂ) : normTrace (A * B) = normTrace (B * A) := by
  rw [normTrace_def, normTrace_def, Matrix.trace_mul_comm]
lemma normTrace_mul_cycle (A B C : Matrix ι ι ℂ) :
    normTrace (A * B * C) = normTrace (C * A * B) := by
  rw [normTrace_def, normTrace_def, Matrix.trace_mul_cycle]
lemma normTrace_conjTranspose (A : Matrix ι ι ℂ) : normTrace Aᴴ = star (normTrace A) := by
  simp [normTrace_def, Matrix.trace_conjTranspose, mul_comm]
@[simp, grind =] lemma normTrace_one [DecidableEq ι] [Nonempty ι] :
    normTrace (1 : Matrix ι ι ℂ) = 1 := by
  have hcard : ((Fintype.card ι : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [normTrace_def, Matrix.trace_one]

/-- Normalized matrix trace as a `ℂ`-linear functional. -/
noncomputable def normTraceLinearMap : Matrix ι ι ℂ →ₗ[ℂ] ℂ where
  toFun := normTrace; map_add' := normTrace_add; map_smul' := fun _ _ ↦ by simp

@[simp, grind =] lemma normTraceLinearMap_apply (A : Matrix ι ι ℂ) :
    normTraceLinearMap A = normTrace A := rfl
lemma normTrace_posSemidef_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : 0 ≤ normTrace A :=
  mul_nonneg (by exact_mod_cast inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card ι))) hA.trace_nonneg
lemma normTrace_posSemidef_re_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    0 ≤ (normTrace A).re := (Complex.nonneg_iff.mp (normTrace_posSemidef_nonneg hA)).1
lemma normTrace_hermitian_im_eq_zero {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (normTrace A).im = 0 :=
  Complex.conj_eq_iff_im.mp (by rw [← RCLike.star_def, ← normTrace_conjTranspose, hA.eq])

lemma normTrace_posSemidef_eq_zero_iff [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    normTrace A = 0 ↔ A = 0 := by
  have hcard : ((Fintype.card ι : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
  rw [normTrace_def, mul_eq_zero, or_iff_right hcard, hA.trace_eq_zero_iff]

lemma normTrace_posDef_pos [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.PosDef) : 0 < normTrace A :=
  mul_pos (by exact_mod_cast inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) hA.trace_pos
lemma normTrace_posDef_re_pos [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    0 < (normTrace A).re := (Complex.pos_iff.mp (normTrace_posDef_pos hA)).1

lemma normTrace_conjTranspose_mul_self_eq_zero_iff [Nonempty ι] {A : Matrix ι ι ℂ} :
    normTrace (Aᴴ * A) = 0 ↔ A = 0 := by
  rw [normTrace_posSemidef_eq_zero_iff (Matrix.posSemidef_conjTranspose_mul_self A),
    ← (Matrix.posSemidef_conjTranspose_mul_self A).trace_eq_zero_iff,
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff]

lemma normTrace_posSemidef_mul_posSemidef_nonneg {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ normTrace (A * B) := by
  classical
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have hX' : B = Xᴴ * X := hX.trans (by simp [Matrix.star_eq_conjTranspose])
  rw [hX', ← Matrix.mul_assoc, normTrace_mul_comm (A * Xᴴ) X, ← Matrix.mul_assoc]
  exact normTrace_posSemidef_nonneg (hA.mul_mul_conjTranspose_same X)

lemma normTrace_posSemidef_mul_posDef_eq_zero_iff [Nonempty ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosDef) : normTrace (A * B) = 0 ↔ A = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨Y, hYu, hY⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    (Matrix.PosDef.isStrictlyPositive hB)
  have hY' : B = Yᴴ * Y := hY.trans (by simp [Matrix.star_eq_conjTranspose])
  have h0 : normTrace (Y * A * Yᴴ) = 0 := by
    rw [Matrix.mul_assoc, normTrace_mul_comm Y (A * Yᴴ), Matrix.mul_assoc, ← hY']; exact h
  rw [normTrace_posSemidef_eq_zero_iff (hA.mul_mul_conjTranspose_same Y)] at h0
  lift Y to (Matrix ι ι ℂ)ˣ using hYu
  have hright : (Y : Matrix ι ι ℂ)ᴴ * ((Y⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one]
  calc A = 1 * A * 1 := by simp
    _ = (((Y⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) * (Y : Matrix ι ι ℂ)) * A *
          ((Y : Matrix ι ι ℂ)ᴴ * ((Y⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ)ᴴ) := by
        rw [Units.inv_mul Y, hright]
    _ = (Y⁻¹ : (Matrix ι ι ℂ)ˣ) * ((Y : Matrix ι ι ℂ) * A * (Y : Matrix ι ι ℂ)ᴴ) *
          ((Y⁻¹ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

lemma eq_zero_of_forall_normTrace_mul_eq_zero [Nonempty ι] {B : Matrix ι ι ℂ}
    (h : ∀ A : Matrix ι ι ℂ, normTrace (A * B) = 0) : B = 0 :=
  normTrace_conjTranspose_mul_self_eq_zero_iff.mp (h Bᴴ)

/-- A faithful density state $\sigma \in M_n(\mathbb{C})$: positive definite with
$\tau(\sigma) = 1$. -/
def IsDensityState (σ : Matrix ι ι ℂ) : Prop := σ.PosDef ∧ normTrace σ = 1

lemma isDensityState_def (σ : Matrix ι ι ℂ) :
    IsDensityState σ = (σ.PosDef ∧ normTrace σ = 1) := rfl
@[simp, grind =] lemma isDensityState_iff (σ : Matrix ι ι ℂ) :
    IsDensityState σ ↔ σ.PosDef ∧ normTrace σ = 1 := Iff.rfl
lemma IsDensityState.posDef {σ : Matrix ι ι ℂ} (hσ : IsDensityState σ) : σ.PosDef := hσ.1
lemma IsDensityState.normTrace_eq_one {σ : Matrix ι ι ℂ} (hσ : IsDensityState σ) :
    normTrace σ = 1 := hσ.2
lemma IsDensityState.isHermitian {σ : Matrix ι ι ℂ} (hσ : IsDensityState σ) :
    σ.IsHermitian := hσ.1.isHermitian
lemma IsDensityState.isUnit [DecidableEq ι] {σ : Matrix ι ι ℂ} (hσ : IsDensityState σ) :
    IsUnit σ := hσ.1.isUnit
lemma isDensityState_one [DecidableEq ι] [Nonempty ι] : IsDensityState (1 : Matrix ι ι ℂ) :=
  ⟨Matrix.PosDef.one, normTrace_one⟩

/-- The GNS inner product $\langle A, B \rangle_\sigma = \tau(A^\ast B \sigma)$ induced by $\sigma$
(conjugate-linear in $A$, linear in $B$). -/
noncomputable def gnsInner (σ A B : Matrix ι ι ℂ) : ℂ := normTrace (Aᴴ * B * σ)

lemma gnsInner_def (σ A B : Matrix ι ι ℂ) : gnsInner σ A B = normTrace (Aᴴ * B * σ) := rfl
@[simp] lemma gnsInner_add_left (σ A₁ A₂ B : Matrix ι ι ℂ) :
    gnsInner σ (A₁ + A₂) B = gnsInner σ A₁ B + gnsInner σ A₂ B := by simp [gnsInner_def, add_mul]
@[simp] lemma gnsInner_add_right (σ A B₁ B₂ : Matrix ι ι ℂ) :
    gnsInner σ A (B₁ + B₂) = gnsInner σ A B₁ + gnsInner σ A B₂ := by
  simp [gnsInner_def, mul_add, add_mul]
@[simp] lemma gnsInner_smul_left (σ : Matrix ι ι ℂ) (c : ℂ) (A B : Matrix ι ι ℂ) :
    gnsInner σ (c • A) B = star c * gnsInner σ A B := by
  simp [gnsInner_def, Matrix.conjTranspose_smul]
@[simp] lemma gnsInner_smul_right (σ : Matrix ι ι ℂ) (c : ℂ) (A B : Matrix ι ι ℂ) :
    gnsInner σ A (c • B) = c * gnsInner σ A B := by simp [gnsInner_def, Matrix.mul_smul]

lemma gnsInner_conj_symm {σ : Matrix ι ι ℂ} (hσ : σ.IsHermitian) (A B : Matrix ι ι ℂ) :
    star (gnsInner σ A B) = gnsInner σ B A := by
  rw [gnsInner_def, ← normTrace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hσ.eq, normTrace_mul_comm σ _]; rfl

lemma gnsInner_self_nonneg {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) (A : Matrix ι ι ℂ) :
    0 ≤ gnsInner σ A A := by
  rw [gnsInner_def, normTrace_mul_comm (Aᴴ * A) σ]
  exact normTrace_posSemidef_mul_posSemidef_nonneg hσ (Matrix.posSemidef_conjTranspose_mul_self A)

lemma gnsInner_self_re_nonneg {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) (A : Matrix ι ι ℂ) :
    0 ≤ (gnsInner σ A A).re := (Complex.nonneg_iff.mp (gnsInner_self_nonneg hσ A)).1

lemma gnsInner_self_eq_zero_iff [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    (A : Matrix ι ι ℂ) : gnsInner σ A A = 0 ↔ A = 0 := by
  rw [gnsInner_def, normTrace_posSemidef_mul_posDef_eq_zero_iff
    (Matrix.posSemidef_conjTranspose_mul_self A) hσ,
    ← normTrace_posSemidef_eq_zero_iff (Matrix.posSemidef_conjTranspose_mul_self A),
    normTrace_conjTranspose_mul_self_eq_zero_iff]

lemma eq_zero_of_forall_gnsInner_eq_zero [Nonempty ι] {σ B : Matrix ι ι ℂ} (hσ : σ.PosDef)
    (h : ∀ A : Matrix ι ι ℂ, gnsInner σ A B = 0) : B = 0 :=
  (gnsInner_self_eq_zero_iff hσ B).mp (h B)

lemma eq_zero_of_forall_normTrace_mul_right_eq_zero [Nonempty ι] {σ B : Matrix ι ι ℂ}
    (hσ : σ.PosDef) (h : ∀ A : Matrix ι ι ℂ, normTrace (A * B * σ) = 0) : B = 0 :=
  eq_zero_of_forall_gnsInner_eq_zero hσ fun A ↦ h Aᴴ

end NormalizedTrace

section AdjointsAndCP

section StarPreserving

variable {ι : Type*}

/-- A linear map $T : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ is star-preserving if
$T(A^\ast) = T(A)^\ast$ for all $A$. -/
def IsStarPreserving (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Prop :=
  ∀ A : Matrix ι ι ℂ, T Aᴴ = (T A)ᴴ

lemma isStarPreserving_def (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    IsStarPreserving T = ∀ A : Matrix ι ι ℂ, T Aᴴ = (T A)ᴴ := rfl
@[simp, grind =] lemma isStarPreserving_iff (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    IsStarPreserving T ↔ ∀ A : Matrix ι ι ℂ, T Aᴴ = (T A)ᴴ := Iff.rfl
lemma IsStarPreserving.map_conjTranspose {T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hT : IsStarPreserving T) (A : Matrix ι ι ℂ) : T Aᴴ = (T A)ᴴ := hT A
lemma IsStarPreserving.isHermitian {T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hT : IsStarPreserving T) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (T A).IsHermitian := by rw [Matrix.IsHermitian, ← hT A, hA.eq]

end StarPreserving

section TraceAdjoint

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The adjoint $T^\dagger$ of $T : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ with respect to the
bilinear trace pairing $\tau(T(A) B) = \tau(A T^\dagger(B))$. -/
noncomputable def traceAdjoint (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun B := Matrix.of fun i j ↦ (T (Matrix.single j i 1) * B).trace
  map_add' _ _ := by ext i j; simp [mul_add, Matrix.trace_add]
  map_smul' _ _ := by ext i j; simp [Matrix.trace_smul]

lemma traceAdjoint_def (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (B : Matrix ι ι ℂ) :
    traceAdjoint T B = Matrix.of fun i j ↦ (T (Matrix.single j i 1) * B).trace := rfl

lemma matrix_eq_sum_single (A : Matrix ι ι ℂ) :
    A = ∑ i : ι, ∑ j : ι, A i j • Matrix.single i j 1 := by
  ext r s; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

lemma normTrace_mul_traceAdjoint (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (A B : Matrix ι ι ℂ) :
    normTrace (A * traceAdjoint T B) = normTrace (T A * B) := by
  rw [normTrace_def, normTrace_def]; congr 1
  have hLHS : (A * traceAdjoint T B).trace =
      ∑ i : ι, ∑ j : ι, A i j * (T (Matrix.single i j 1) * B).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, traceAdjoint_def, Matrix.of_apply]
  have hRHS : (T A * B).trace =
      ∑ i : ι, ∑ j : ι, A i j * (T (Matrix.single i j 1) * B).trace := by
    conv_lhs => rw [matrix_eq_sum_single A]
    simp only [map_sum, map_smul, Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
      Matrix.trace_smul, smul_eq_mul]
  rw [hLHS, hRHS]

lemma normTrace_traceAdjoint_mul (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (A B : Matrix ι ι ℂ) :
    normTrace (traceAdjoint T B * A) = normTrace (B * T A) := by
  rw [normTrace_mul_comm (traceAdjoint T B) A, normTrace_mul_traceAdjoint, normTrace_mul_comm]

lemma eq_traceAdjoint_iff [Nonempty ι] (S T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    S = traceAdjoint T ↔ ∀ A B : Matrix ι ι ℂ, normTrace (T A * B) = normTrace (A * S B) := by
  refine ⟨fun h A B ↦ by rw [h, normTrace_mul_traceAdjoint], fun h ↦ LinearMap.ext fun B ↦ ?_⟩
  rw [← sub_eq_zero]
  exact eq_zero_of_forall_normTrace_mul_eq_zero fun A ↦ by
    rw [mul_sub, normTrace_sub, ← h A B, normTrace_mul_traceAdjoint, sub_self]

@[simp] lemma traceAdjoint_id [Nonempty ι] :
    traceAdjoint (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = LinearMap.id := by
  rw [eq_comm, eq_traceAdjoint_iff]; exact fun _ _ ↦ rfl
@[simp] lemma traceAdjoint_comp [Nonempty ι] (S T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    traceAdjoint (S.comp T) = (traceAdjoint T).comp (traceAdjoint S) := by
  rw [eq_comm, eq_traceAdjoint_iff]; intro A B; simp [normTrace_mul_traceAdjoint]
@[simp] lemma traceAdjoint_traceAdjoint [Nonempty ι] (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    traceAdjoint (traceAdjoint T) = T := by
  rw [eq_comm, eq_traceAdjoint_iff]; intro A B; rw [normTrace_traceAdjoint_mul, normTrace_mul_comm]
lemma traceAdjoint_add [Nonempty ι] (S T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    traceAdjoint (S + T) = traceAdjoint S + traceAdjoint T := by
  rw [eq_comm, eq_traceAdjoint_iff]; intro A B; simp [add_mul, mul_add, normTrace_mul_traceAdjoint]
lemma traceAdjoint_smul [Nonempty ι] (c : ℂ) (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    traceAdjoint (c • T) = c • traceAdjoint T := by
  rw [eq_comm, eq_traceAdjoint_iff]; intro A B; simp [normTrace_mul_traceAdjoint]

lemma IsStarPreserving.toTraceAdjoint [Nonempty ι] {T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hT : IsStarPreserving T) : IsStarPreserving (traceAdjoint T) := by
  intro B; rw [← sub_eq_zero]
  refine eq_zero_of_forall_normTrace_mul_eq_zero fun A ↦ ?_
  rw [mul_sub, normTrace_sub, normTrace_mul_traceAdjoint, sub_eq_zero]
  calc normTrace (T A * Bᴴ) = normTrace ((B * (T A)ᴴ)ᴴ) := by simp [Matrix.conjTranspose_mul]
    _ = star (normTrace (T Aᴴ * B)) := by rw [normTrace_conjTranspose, hT A, normTrace_mul_comm]
    _ = star (normTrace (Aᴴ * traceAdjoint T B)) := by rw [normTrace_mul_traceAdjoint]
    _ = normTrace (A * (traceAdjoint T B)ᴴ) := by
      rw [← normTrace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        normTrace_mul_comm]

/-- The GNS adjoint $T^{\dagger,\sigma}$ defined by
$\tau(T(A) B \sigma) = \tau(A T^{\dagger,\sigma}(B) \sigma)$, explicitly
$T^\dagger(B\sigma)\sigma^{-1}$. -/
noncomputable def gnsAdjoint (σ : Matrix ι ι ℂ) (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun B := traceAdjoint T (B * σ) * σ⁻¹
  map_add' _ _ := by simp [add_mul, map_add]
  map_smul' _ _ := by simp

lemma gnsAdjoint_def (σ : Matrix ι ι ℂ) (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (B : Matrix ι ι ℂ) : gnsAdjoint σ T B = traceAdjoint T (B * σ) * σ⁻¹ := rfl

lemma normTrace_mul_gnsAdjoint_mul {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (A B : Matrix ι ι ℂ) :
    normTrace (A * gnsAdjoint σ T B * σ) = normTrace (T A * B * σ) := by
  have hdet : IsUnit σ.det := (Matrix.isUnit_iff_isUnit_det σ).mp hσ.isUnit
  rw [gnsAdjoint_def, Matrix.mul_assoc A _ σ, Matrix.mul_assoc (traceAdjoint T (B * σ)) σ⁻¹ σ,
    Matrix.nonsing_inv_mul σ hdet, Matrix.mul_one, normTrace_mul_traceAdjoint, Matrix.mul_assoc]

lemma gnsInner_gnsAdjoint_right {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hT : IsStarPreserving T) (A B : Matrix ι ι ℂ) :
    gnsInner σ A (gnsAdjoint σ T B) = gnsInner σ (T A) B := by
  rw [gnsInner_def, gnsInner_def, normTrace_mul_gnsAdjoint_mul hσ, hT A]

lemma eq_gnsAdjoint_iff [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    (S T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    S = gnsAdjoint σ T ↔
      ∀ A B : Matrix ι ι ℂ, normTrace (T A * B * σ) = normTrace (A * S B * σ) := by
  refine ⟨fun h A B ↦ by rw [h, normTrace_mul_gnsAdjoint_mul hσ], fun h ↦ LinearMap.ext fun B ↦ ?_⟩
  rw [← sub_eq_zero]
  exact eq_zero_of_forall_normTrace_mul_right_eq_zero hσ fun A ↦ by
    rw [mul_sub, sub_mul, normTrace_sub, ← h A B, normTrace_mul_gnsAdjoint_mul hσ, sub_self]

@[simp] lemma gnsAdjoint_id [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) :
    gnsAdjoint σ (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = LinearMap.id := by
  rw [eq_comm, eq_gnsAdjoint_iff hσ]; exact fun _ _ ↦ rfl
@[simp] lemma gnsAdjoint_comp [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    (S T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    gnsAdjoint σ (S.comp T) = (gnsAdjoint σ T).comp (gnsAdjoint σ S) := by
  rw [eq_comm, eq_gnsAdjoint_iff hσ]; intro A B; simp [normTrace_mul_gnsAdjoint_mul hσ]
lemma gnsAdjoint_gnsAdjoint_apply [Nonempty ι] (σ : Matrix ι ι ℂ)
    (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (B : Matrix ι ι ℂ) :
    gnsAdjoint σ (gnsAdjoint σ T) B = σ * T (σ⁻¹ * B * σ) * σ⁻¹ := by
  have hC : traceAdjoint (gnsAdjoint σ T) (B * σ) = σ * T (σ⁻¹ * B * σ) := by
    rw [← sub_eq_zero]; refine eq_zero_of_forall_normTrace_mul_eq_zero fun A ↦ ?_
    rw [mul_sub, normTrace_sub, sub_eq_zero, normTrace_mul_traceAdjoint, gnsAdjoint_def,
      Matrix.mul_assoc _ σ⁻¹ (B * σ), ← Matrix.mul_assoc σ⁻¹ B σ, normTrace_traceAdjoint_mul,
      Matrix.mul_assoc A σ _]
  rw [gnsAdjoint_def, hC]
@[simp] lemma gnsAdjoint_one : gnsAdjoint (1 : Matrix ι ι ℂ) = traceAdjoint := by
  ext T B i j; simp [gnsAdjoint_def]
lemma gnsAdjoint_add [Nonempty ι] (σ : Matrix ι ι ℂ) (S T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    gnsAdjoint σ (S + T) = gnsAdjoint σ S + gnsAdjoint σ T := by
  ext B i j; simp [gnsAdjoint_def, traceAdjoint_add, add_mul]
lemma gnsAdjoint_smul [Nonempty ι] (σ : Matrix ι ι ℂ) (c : ℂ)
    (T : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : gnsAdjoint σ (c • T) = c • gnsAdjoint σ T := by
  ext B i j; simp [gnsAdjoint_def, traceAdjoint_smul]

end TraceAdjoint

section CompletelyPositive

variable {ι : Type*} [Fintype ι]

/-- Complete positivity of $\Phi : M_n(\mathbb{C}) \to M_n(\mathbb{C})$:
$\sum_{j,k=1}^m B_j^\ast \Phi(A_j^\ast A_k) B_k \geq 0$ for all $m \ge 0$ and families $A, B$. -/
def IsCompletelyPositive (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : Prop :=
  ∀ (m : ℕ) (A B : Fin m → Matrix ι ι ℂ),
    (∑ j : Fin m, ∑ k : Fin m, (B j)ᴴ * Φ ((A j)ᴴ * A k) * B k).PosSemidef

lemma isCompletelyPositive_def (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    IsCompletelyPositive Φ = ∀ (m : ℕ) (A B : Fin m → Matrix ι ι ℂ),
      (∑ j : Fin m, ∑ k : Fin m, (B j)ᴴ * Φ ((A j)ᴴ * A k) * B k).PosSemidef := rfl
@[simp, grind =] lemma isCompletelyPositive_iff (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    IsCompletelyPositive Φ ↔ ∀ (m : ℕ) (A B : Fin m → Matrix ι ι ℂ),
      (∑ j : Fin m, ∑ k : Fin m, (B j)ᴴ * Φ ((A j)ᴴ * A k) * B k).PosSemidef := Iff.rfl

lemma IsCompletelyPositive.posSemidef {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hΦ : IsCompletelyPositive Φ) {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : (Φ A).PosSemidef := by
  classical
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  simpa [hX, Matrix.star_eq_conjTranspose] using hΦ 1 (fun _ ↦ X) (fun _ ↦ 1)

lemma IsCompletelyPositive.isStarPreserving {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hΦ : IsCompletelyPositive Φ) : IsStarPreserving Φ := by
  classical
  have hHerm : ∀ H : Matrix ι ι ℂ, H.IsHermitian → (Φ H).IsHermitian := fun H hH ↦ by
    have hdiff : (1 + H)ᴴ * (1 + H) - (1 - H)ᴴ * (1 - H) = (4 : ℂ) • H := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH.eq,
        add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub]
      simp only [Matrix.one_mul, Matrix.mul_one]; abel_nf; ext i j; simp [smul_eq_mul]
    have h4H : ((4 : ℂ) • Φ H).IsHermitian := by
      rw [← map_smul, ← hdiff, map_sub]
      exact (hΦ.posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)).isHermitian.sub
        (hΦ.posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)).isHermitian
    rw [← (show (4 : ℂ)⁻¹ • ((4 : ℂ) • Φ H) = Φ H by simp)]
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_smul] using congrArg ((4 : ℂ)⁻¹ • ·) h4H.eq
  intro A
  let H₁ : Matrix ι ι ℂ := (1 / 2 : ℂ) • (A + Aᴴ)
  let H₂ : Matrix ι ι ℂ := (-Complex.I / 2 : ℂ) • (A - Aᴴ)
  have hH₁ : H₁.IsHermitian := by
    simp only [H₁, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose]
    rw [show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by norm_num, add_comm]
  have hH₂ : H₂.IsHermitian := by
    simp only [H₂, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    rw [show star (-Complex.I / 2 : ℂ) = -(-Complex.I / 2 : ℂ) by simp [div_eq_mul_inv],
      neg_smul, ← smul_neg, neg_sub]
  have hAeq : A = H₁ + Complex.I • H₂ := by
    simp only [H₁, H₂, smul_smul]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      smul_eq_mul]; ring_nf; simp [Complex.I_sq]; ring
  have hAstar : Aᴴ = H₁ - Complex.I • H₂ := by
    calc Aᴴ = (H₁ + Complex.I • H₂)ᴴ := by rw [← hAeq]
      _ = H₁ - Complex.I • H₂ := by
        simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hH₁.eq, hH₂.eq, sub_eq_add_neg]
  calc Φ Aᴴ = Φ H₁ - Complex.I • Φ H₂ := by rw [hAstar, map_sub, map_smul Φ Complex.I H₂]
    _ = (Φ H₁ + Complex.I • Φ H₂)ᴴ := by
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, (hHerm H₁ hH₁).eq,
          (hHerm H₂ hH₂).eq]
        simp [sub_eq_add_neg]
    _ = (Φ A)ᴴ := by rw [← map_smul, ← map_add, ← hAeq]

/-- Extract the `(j, k)`-th `Matrix ι ι ℂ` block of a block matrix on `Fin m × ι`. -/
def blockEntry {m : ℕ} (M : Matrix (Fin m × ι) (Fin m × ι) ℂ) (j k : Fin m) : Matrix ι ι ℂ :=
  Matrix.of fun a b ↦ M (j, a) (k, b)

/-- Assemble a block matrix on `Fin m × ι` from an `m × m` family of `Matrix ι ι ℂ` blocks. -/
def fromBlocksFin {m : ℕ} (B : Fin m → Fin m → Matrix ι ι ℂ) :
    Matrix (Fin m × ι) (Fin m × ι) ℂ :=
  Matrix.of fun p q ↦ B p.1 q.1 p.2 q.2

/-- Blockwise amplification $\mathrm{id}_m \otimes \Phi$ on `Matrix (Fin m × ι) (Fin m × ι) ℂ`. -/
def blockMap (m : ℕ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (M : Matrix (Fin m × ι) (Fin m × ι) ℂ) : Matrix (Fin m × ι) (Fin m × ι) ℂ :=
  fromBlocksFin (fun j k ↦ Φ (blockEntry M j k))

lemma quadForm_conjTranspose_mul_mul (B₁ B₂ M : Matrix ι ι ℂ) (w : ι → ℂ) :
    star w ⬝ᵥ (B₁ᴴ * M * B₂) *ᵥ w = star (B₁ *ᵥ w) ⬝ᵥ M *ᵥ (B₂ *ᵥ w) := by
  symm
  calc star (B₁ *ᵥ w) ⬝ᵥ M *ᵥ (B₂ *ᵥ w)
      = (star w ᵥ* B₁ᴴ) ⬝ᵥ (M *ᵥ (B₂ *ᵥ w)) := by rw [Matrix.star_mulVec]
    _ = star w ⬝ᵥ (B₁ᴴ *ᵥ (M *ᵥ (B₂ *ᵥ w))) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = star w ⬝ᵥ (B₁ᴴ * M * B₂) *ᵥ w := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma IsCompletelyPositive.blockMap_posSemidef [Nonempty ι]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hΦ : IsCompletelyPositive Φ)
    {m : ℕ} {M : Matrix (Fin m × ι) (Fin m × ι) ℂ} (hM : M.PosSemidef) :
    (blockMap m Φ M).PosSemidef := by
  classical
  have hHerm : (blockMap m Φ M).IsHermitian := by
    ext ⟨j, a⟩ ⟨k, b⟩
    simp only [blockMap, fromBlocksFin, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hMjk : (blockEntry M k j)ᴴ = blockEntry M j k := by
      ext c d; simpa [blockEntry, Matrix.conjTranspose_apply] using
        congrFun (congrFun hM.1.eq (j, c)) (k, d)
    exact congrFun (congrFun (by rw [← hΦ.isStarPreserving, hMjk] :
      (Φ (blockEntry M k j))ᴴ = Φ _) a) b
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  obtain ⟨N, hN⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  have hN' : M = Nᴴ * N := hN.trans (by simp [Matrix.star_eq_conjTranspose])
  have hNblock : ∀ j k : Fin m,
      blockEntry M j k = ∑ r : Fin m, (blockEntry N r j)ᴴ * blockEntry N r k := fun j k ↦ by
    ext a b
    simp [hN', blockEntry, Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
  let i₀ : ι := Classical.arbitrary ι
  let B : Fin m → Matrix ι ι ℂ := fun j ↦ Matrix.of fun a c ↦ if c = i₀ then v (j, a) else 0
  have hterm : ∀ j k : Fin m, ∀ X : Matrix ι ι ℂ, ((B j)ᴴ * X * B k) i₀ i₀ =
      ∑ a : ι, star (v (j, a)) * ∑ b : ι, X a b * v (k, b) := fun j k X ↦ by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, B, Matrix.of_apply, ↓reduceIte,
      RCLike.star_def, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hdot : star v ⬝ᵥ (blockMap m Φ M) *ᵥ v =
      (∑ r : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        (B j)ᴴ * Φ ((blockEntry N r j)ᴴ * blockEntry N r k) * B k) i₀ i₀ := by
    have hquad : star v ⬝ᵥ (blockMap m Φ M) *ᵥ v =
        ∑ j : Fin m, ∑ k : Fin m, ((B j)ᴴ * Φ (blockEntry M j k) * B k) i₀ i₀ := by
      simp_rw [hterm]
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, blockMap, fromBlocksFin,
        Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hquad]; simp_rw [hNblock, map_sum, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    calc ∑ j, ∑ k, ∑ r, ((B j)ᴴ * Φ ((blockEntry N r j)ᴴ * blockEntry N r k) * B k) i₀ i₀
        = ∑ j, ∑ r, ∑ k, ((B j)ᴴ * Φ ((blockEntry N r j)ᴴ * blockEntry N r k) * B k) i₀ i₀ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r, ∑ j, ∑ k, ((B j)ᴴ * Φ ((blockEntry N r j)ᴴ * blockEntry N r k) * B k) i₀ i₀ :=
          Finset.sum_comm
  rw [hdot]; exact (Matrix.posSemidef_sum Finset.univ fun r _ ↦ hΦ m (blockEntry N r) B).diag_nonneg

lemma isCompletelyPositive_id :
    IsCompletelyPositive (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) := fun m A B ↦ by
  have hsum : ∑ j : Fin m, ∑ k : Fin m, (B j)ᴴ * ((A j)ᴴ * A k) * B k =
      (∑ j : Fin m, A j * B j)ᴴ * (∑ k : Fin m, A k * B k) := by
    simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Finset.sum_mul, Finset.mul_sum,
      Matrix.mul_assoc]
  simp only [LinearMap.id_coe, id_eq]; rw [hsum]; exact Matrix.posSemidef_conjTranspose_mul_self _

lemma IsCompletelyPositive.comp [Nonempty ι] {Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hΨ : IsCompletelyPositive Ψ) (hΦ : IsCompletelyPositive Φ) :
    IsCompletelyPositive (Ψ.comp Φ) := by
  classical
  intro m A B; rcases eq_or_ne m 0 with rfl | hm; · simp [Matrix.PosSemidef.zero]
  let m₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  let R : Matrix (Fin m × ι) (Fin m × ι) ℂ :=
    Matrix.of fun p q ↦ if p.1 = m₀ then A q.1 p.2 q.2 else 0
  have hRblock : ∀ j k : Fin m, blockEntry (Rᴴ * R) j k = (A j)ᴴ * A k := fun j k ↦ by
    ext a b; simp only [blockEntry, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, R]
    rw [Finset.sum_eq_single m₀] <;> simp +contextual
  obtain ⟨N, hN⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (hΦ.blockMap_posSemidef (Matrix.posSemidef_conjTranspose_mul_self R)).nonneg
  have hN' : blockMap m Φ (Rᴴ * R) = Nᴴ * N := hN.trans (by simp [Matrix.star_eq_conjTranspose])
  have hΦeq : ∀ j k : Fin m, Φ ((A j)ᴴ * A k) =
      ∑ r : Fin m, (blockEntry N r j)ᴴ * blockEntry N r k := fun j k ↦ by
    have h0 := congrArg (fun M ↦ blockEntry M j k) hN'
    have hL : blockEntry (blockMap m Φ (Rᴴ * R)) j k = Φ ((A j)ᴴ * A k) := by
      rw [← hRblock j k]; rfl
    rw [hL] at h0; rw [h0]; ext a b
    simp [blockEntry, Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
  simp only [LinearMap.comp_apply]; simp_rw [hΦeq, map_sum, Finset.mul_sum, Finset.sum_mul]
  have hswap : (∑ j : Fin m, ∑ k : Fin m, ∑ r : Fin m,
        (B j)ᴴ * Ψ ((blockEntry N r j)ᴴ * blockEntry N r k) * B k) =
      ∑ r : Fin m, ∑ j : Fin m, ∑ k : Fin m,
        (B j)ᴴ * Ψ ((blockEntry N r j)ᴴ * blockEntry N r k) * B k := by
    calc ∑ j, ∑ k, ∑ r, (B j)ᴴ * Ψ ((blockEntry N r j)ᴴ * blockEntry N r k) * B k
        = ∑ j, ∑ r, ∑ k, (B j)ᴴ * Ψ ((blockEntry N r j)ᴴ * blockEntry N r k) * B k :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r, ∑ j, ∑ k, (B j)ᴴ * Ψ ((blockEntry N r j)ᴴ * blockEntry N r k) * B k :=
          Finset.sum_comm
  rw [hswap]; exact Matrix.posSemidef_sum Finset.univ fun r _ ↦ hΨ m (blockEntry N r) B

lemma IsCompletelyPositive.add {Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hΦ : IsCompletelyPositive Φ) (hΨ : IsCompletelyPositive Ψ) :
    IsCompletelyPositive (Φ + Ψ) := fun m A B ↦ by
  have hsum : (∑ j : Fin m, ∑ k : Fin m, (B j)ᴴ * (Φ + Ψ) ((A j)ᴴ * A k) * B k) =
      (∑ j : Fin m, ∑ k : Fin m, (B j)ᴴ * Φ ((A j)ᴴ * A k) * B k) +
      (∑ j : Fin m, ∑ k : Fin m, (B j)ᴴ * Ψ ((A j)ᴴ * A k) * B k) := by
    simp only [LinearMap.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  rw [hsum]; exact (hΦ m A B).add (hΨ m A B)

lemma IsCompletelyPositive.smul {c : ℝ} (hc : 0 ≤ c) {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hΦ : IsCompletelyPositive Φ) : IsCompletelyPositive ((c : ℂ) • Φ) := fun m A B ↦ by
  have hsm : (∑ j : Fin m, ∑ k : Fin m, (B j)ᴴ * ((c : ℂ) • Φ) ((A j)ᴴ * A k) * B k) =
      c • (∑ j : Fin m, ∑ k : Fin m, (B j)ᴴ * Φ ((A j)ᴴ * A k) * B k) := by
    simp only [LinearMap.smul_apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]; rfl
  rw [hsm]; exact (hΦ m A B).smul hc

/-- The conjugation map $X \mapsto A^\ast X A$ as a `ℂ`-linear map. -/
def sandwichLinearMap (A : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X := Aᴴ * X * A; map_add' _ _ := by simp [mul_add, add_mul]
  map_smul' _ _ := by simp [Matrix.mul_smul]

@[simp, grind =] lemma sandwichLinearMap_apply (A X : Matrix ι ι ℂ) :
    sandwichLinearMap A X = Aᴴ * X * A := rfl

lemma isCompletelyPositive_sandwich (A : Matrix ι ι ℂ) :
    IsCompletelyPositive (sandwichLinearMap A) := fun m C B ↦ by
  have hsum : ∑ j : Fin m, ∑ k : Fin m, (B j)ᴴ * (Aᴴ * ((C j)ᴴ * C k) * A) * B k =
      (∑ j : Fin m, C j * A * B j)ᴴ * (∑ k : Fin m, C k * A * B k) := by
    simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Finset.sum_mul, Finset.mul_sum,
      Matrix.mul_assoc]
  simpa [sandwichLinearMap_apply] using hsum ▸ Matrix.posSemidef_conjTranspose_mul_self _

lemma isCompletelyPositive_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {Φs : α → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)} {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (hlim : ∀ X : Matrix ι ι ℂ, Filter.Tendsto (fun n ↦ Φs n X) l (nhds (Φ X)))
    (hcp : ∀ᶠ n in l, IsCompletelyPositive (Φs n)) : IsCompletelyPositive Φ := fun m A B ↦ by
  have hT : Filter.Tendsto
      (fun n ↦ ∑ j : Fin m, ∑ k : Fin m, (B j)ᴴ * Φs n ((A j)ᴴ * A k) * B k) l
      (nhds (∑ j : Fin m, ∑ k : Fin m, (B j)ᴴ * Φ ((A j)ᴴ * A k) * B k)) :=
    tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_finsetSum Finset.univ fun k _ ↦
      ((continuous_const.matrix_mul continuous_id).matrix_mul
        continuous_const).continuousAt.tendsto.comp (hlim ((A j)ᴴ * A k))
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto hT (hcp.mono fun n hn ↦ hn m A B)

private lemma dotProduct_mulVec_eq_trace_outer [DecidableEq ι] (i₀ : ι) (M : Matrix ι ι ℂ)
    (u v : ι → ℂ) :
    star u ⬝ᵥ M *ᵥ v =
      (M * ((Matrix.of fun a b ↦ if a = i₀ then star (v b) else 0)ᴴ *
        (Matrix.of fun a b ↦ if a = i₀ then star (u b) else 0))).trace := by
  have hPQ : ∀ b a : ι,
      ((Matrix.of fun c d ↦ if c = i₀ then star (v d) else 0)ᴴ *
        (Matrix.of fun c d ↦ if c = i₀ then star (u d) else 0)) b a = v b * star (u a) := by
    intro b a; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply, hPQ,
    Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma IsCompletelyPositive.toTraceAdjoint [DecidableEq ι] [Nonempty ι]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hΦ : IsCompletelyPositive Φ) :
    IsCompletelyPositive (traceAdjoint Φ) := by
  intro m A B
  have hstar : IsStarPreserving (traceAdjoint Φ) := hΦ.isStarPreserving.toTraceAdjoint
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ← hstar.map_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      (Matrix.mul_assoc _ _ _).symm
  · let i₀ : ι := Classical.arbitrary ι
    let X : Fin m → Matrix ι ι ℂ := fun j ↦
      Matrix.of fun a b ↦ if a = i₀ then star ((B j *ᵥ w) b) else 0
    have hquad : star w ⬝ᵥ (∑ j : Fin m, ∑ k : Fin m,
          (B j)ᴴ * traceAdjoint Φ ((A j)ᴴ * A k) * B k) *ᵥ w =
        (∑ k : Fin m, ∑ j : Fin m, ((A k)ᴴ)ᴴ * Φ ((X k)ᴴ * X j) * (A j)ᴴ).trace := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
      simp_rw [Matrix.sum_mulVec, dotProduct_sum, quadForm_conjTranspose_mul_mul]
      calc ∑ j : Fin m, ∑ k : Fin m,
            star (B j *ᵥ w) ⬝ᵥ traceAdjoint Φ ((A j)ᴴ * A k) *ᵥ (B k *ᵥ w)
          = ∑ j : Fin m, ∑ k : Fin m,
              (traceAdjoint Φ ((A j)ᴴ * A k) * ((X k)ᴴ * X j)).trace :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
              dotProduct_mulVec_eq_trace_outer i₀ _ _ _
        _ = ∑ j : Fin m, ∑ k : Fin m, ((A j)ᴴ * A k * Φ ((X k)ᴴ * X j)).trace := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            have hcard : ((Fintype.card ι : ℝ) : ℂ)⁻¹ ≠ 0 :=
              inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
            simpa [normTrace_def, hcard] using
              normTrace_traceAdjoint_mul Φ ((X k)ᴴ * X j) ((A j)ᴴ * A k)
        _ = (∑ k : Fin m, ∑ j : Fin m, ((A k)ᴴ)ᴴ * Φ ((X k)ᴴ * X j) * (A j)ᴴ).trace := by
            rw [Finset.sum_comm]; simp only [Matrix.trace_sum]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm,
              Matrix.mul_assoc]
    rw [hquad]; exact (hΦ m X (fun j ↦ (A j)ᴴ)).trace_nonneg

lemma IsCompletelyPositive.kadison_schwarz_sum [DecidableEq ι]
    {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} (hΦ : IsCompletelyPositive Φ) (h1 : Φ 1 = 1)
    (m : ℕ) (A B : Fin m → Matrix ι ι ℂ) :
    (∑ j : Fin m, ∑ k : Fin m, (B j)ᴴ * Φ ((A j)ᴴ * A k) * B k -
      (∑ j : Fin m, Φ (A j) * B j)ᴴ * (∑ k : Fin m, Φ (A k) * B k)).PosSemidef := by
  let U : Matrix ι ι ℂ := ∑ j : Fin m, Φ (A j) * B j
  let C : Fin (m + 1) → Matrix ι ι ℂ := Fin.snoc A 1
  let D : Fin (m + 1) → Matrix ι ι ℂ := Fin.snoc B (-U)
  have hstar : IsStarPreserving Φ := hΦ.isStarPreserving
  have hsum : (∑ p : Fin (m + 1), ∑ q : Fin (m + 1), (D p)ᴴ * Φ ((C p)ᴴ * C q) * D q) =
      (∑ j : Fin m, ∑ k : Fin m, (B j)ᴴ * Φ ((A j)ᴴ * A k) * B k) - Uᴴ * U := by
    simp only [Fin.sum_univ_castSucc, C, D, Fin.snoc_castSucc, Fin.snoc_last,
      Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul, Matrix.conjTranspose_neg,
      Matrix.neg_mul, Matrix.mul_neg, Finset.sum_add_distrib]
    have hL : ∑ j : Fin m, -((B j)ᴴ * Φ (A j)ᴴ * U) = -(Uᴴ * U) := by
      simp_rw [hstar _, Finset.sum_neg_distrib, Matrix.mul_assoc]
      simp [U, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Finset.sum_mul, Matrix.mul_assoc]
    have hR : ∑ k : Fin m, -(Uᴴ * Φ (A k) * B k) = -(Uᴴ * U) := by
      simp_rw [Finset.sum_neg_distrib, Matrix.mul_assoc, ← Finset.mul_sum]; simp [U]
    rw [h1, hL, hR]; simp only [Matrix.mul_one, neg_neg, sub_eq_add_neg]; abel_nf
  simpa [U, hsum] using hΦ (m + 1) C D

end CompletelyPositive
end AdjointsAndCP

end QuantumMarkovSemigroup

end Papers.arxiv_2401_05179
