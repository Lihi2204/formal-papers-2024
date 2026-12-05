module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Lijun Ding, Yang Zheng,
   "Inexact Augmented Lagrangian Methods for Conic Programs: Quadratic Growth and Linear
   Convergence", arXiv:2410.22683v1, https://arxiv.org/abs/2410.22683v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.DualityGap
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import TauCeti.Analysis.Convex.Intrinsic
public import TauCeti.Analysis.Matrix.Spectrum

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Problem Setup, Strong Duality, and Strict Complementarity for Semidefinite Programs

This module formalizes the primal and dual semidefinite programming problem setup from Sections 1
and 2.1 and Appendix A.1 of Liao–Ding–Zheng (`arXiv:2410.22683v1`), stated directly on the
canonical Frobenius symmetric matrix space `Matrix.SymmFrobenius n` and positive semidefinite cone
`ProperCone.psdCone n`:

1. **Primal `(P)` and dual `(D)`**: optimal solution sets `primalSolSet` ($\Omega_{\mathrm{P}}$)
   and `dualSolSet` ($\Omega_{\mathrm{D}}$), coordinate operator `symmCoordOp`, strong duality
   `sdpStrongDuality`, surjectivity–injectivity duality `surjective_iff_injective_adjoint`, and
   nonemptiness and compactness under primal and dual Slater conditions.
2. **Normal cone and spectral compression**: exact description of the polar normal cone
   `VariationalAnalysis.convexNormalCone (psdCone n).polar (-Z)`, solution set factorizations as
   affine slices of normal-cone preimages, and the isometric spectral compression
   `eigCompressionMap` onto the zero-eigenvalue subspace of `Z`.
3. **Strict complementarity**: equivalence between dual strict complementarity
   `IsDualStrictComplementarity`, primal strict complementarity `IsPrimalStrictComplementarity`,
   algebraic strict complementarity `(X + Z).toMatrix.PosDef` and
   `X.toMatrix.rank + Z.toMatrix.rank = Fintype.card n`, simultaneous orthonormal diagonalization,
   Rockafellar's Theorem 6.6 `intrinsicInterior_linear_image`, and Drusvyatskiy–Lewis Remark 3.
-/

@[expose] public section

open Filter Matrix Metric Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2410_22683

/-! ### Coordinate SDP Map and Primal–Dual Solution Sets -/

section ProblemDefinitions

variable {n F m : Type*} [Fintype n]

/-- The linear constraint map `A(X)_i = ⟪A_i, X⟫` mapping `SymmFrobenius n` into
`EuclideanSpace ℝ m` for a finite family `A : m → Matrix.SymmFrobenius n`. -/
noncomputable def symmCoordOp [Fintype m] (A : m → Matrix.SymmFrobenius n) :
    Matrix.SymmFrobenius n →L[ℝ] EuclideanSpace ℝ m :=
  LinearMap.toContinuousLinearMap
    { toFun X := WithLp.toLp 2 fun i ↦ inner ℝ (A i) X
      map_add' X Y := by
        ext i; simp only [inner_add_right, WithLp.ofLp_add, Pi.add_apply]
      map_smul' r X := by
        ext i
        simp only [inner_smul_right, RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul] }

/-- Coordinate evaluation of `symmCoordOp A`. -/
@[simp] theorem symmCoordOp_apply [Fintype m] (A : m → Matrix.SymmFrobenius n)
    (X : Matrix.SymmFrobenius n) (i : m) :
    (symmCoordOp A X).ofLp i = inner ℝ (A i) X := rfl

/-- Adjoint formula `A*(y) = ∑ i, y_i • A_i` for the coordinate operator `symmCoordOp A`. -/
@[simp] theorem adjoint_symmCoordOp_apply [Fintype m] (A : m → Matrix.SymmFrobenius n)
    (y : EuclideanSpace ℝ m) :
    (symmCoordOp A).adjoint y = ∑ i : m, y.ofLp i • A i := by
  apply ext_inner_left ℝ; intro X
  rw [ContinuousLinearMap.adjoint_inner_right, inner_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [symmCoordOp_apply, RCLike.inner_apply, conj_trivial, real_inner_smul_right,
    real_inner_comm X (A i)]

section PrimalPart

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The primal optimal solution set `Ω_P` of `(P)`. -/
def primalSolSet (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) : Set (Matrix.SymmFrobenius n) :=
  {X | (ProperCone.psdCone n).IsPrimalOptimal A b C X}

/-- Membership in `primalSolSet A b C`. -/
@[simp] lemma mem_primalSolSet_iff {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C X : Matrix.SymmFrobenius n} :
    X ∈ primalSolSet A b C ↔ (ProperCone.psdCone n).IsPrimalOptimal A b C X := .rfl

/-- Explicit feasible–optimal characterization of `primalSolSet A b C`. -/
theorem mem_primalSolSet_iff_val {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C X : Matrix.SymmFrobenius n} :
    X ∈ primalSolSet A b C ↔
      X ∈ ProperCone.psdCone n ∧ A X = b ∧
        (ProperCone.psdCone n).primalOptVal A b C = (inner ℝ C X : EReal) := by
  rw [mem_primalSolSet_iff, ProperCone.isPrimalOptimal_iff_primalOptVal_eq,
    ProperCone.mem_primalFeasible_iff, and_assoc]

/-- `primalSolSet A b C` is closed. -/
theorem isClosed_primalSolSet (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) : IsClosed (primalSolSet A b C) := by
  have h1 : IsClosed ((ProperCone.psdCone n).primalFeasible A b) :=
    (ProperCone.psdCone n).isClosed_primalFeasible A b
  have h2 : IsClosed {X : Matrix.SymmFrobenius n |
      (ProperCone.psdCone n).primalOptVal A b C = (inner ℝ C X : EReal)} := by
    rcases eq_top_or_lt_top ((ProperCone.psdCone n).primalOptVal A b C) with htop | hlt
    · simp only [htop, EReal.top_ne_coe, Set.ofPred_false, isClosed_empty]
    · rcases eq_bot_or_bot_lt ((ProperCone.psdCone n).primalOptVal A b C) with hbot | hbot
      · simp only [hbot, EReal.bot_ne_coe, Set.ofPred_false, isClosed_empty]
      · let p : ℝ := ((ProperCone.psdCone n).primalOptVal A b C).toReal
        have hp : (ProperCone.psdCone n).primalOptVal A b C = (p : EReal) :=
          (EReal.coe_toReal hlt.ne hbot.ne').symm
        have heq : {X : Matrix.SymmFrobenius n |
            (ProperCone.psdCone n).primalOptVal A b C = (inner ℝ C X : EReal)} =
            {X : Matrix.SymmFrobenius n | inner ℝ C X = p} := by
          ext X; simp [hp, eq_comm]
        rw [heq]
        exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  convert h1.inter h2 using 1
  ext X
  simp only [mem_primalSolSet_iff, ProperCone.isPrimalOptimal_iff_primalOptVal_eq,
    Set.mem_inter_iff, Set.mem_ofPred_eq]

/-- `primalSolSet A b C` is convex. -/
theorem convex_primalSolSet (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) : Convex ℝ (primalSolSet A b C) := by
  rintro X₁ hX₁ X₂ hX₂ u v hu hv huv
  rw [mem_primalSolSet_iff, ProperCone.isPrimalOptimal_iff] at hX₁ hX₂ ⊢
  refine ⟨(ProperCone.psdCone n).convex_primalFeasible A b hX₁.1 hX₂.1 hu hv huv,
    fun X' hX' ↦ ?_⟩
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left (hX₁.2 X' hX') hu
  have h2 := mul_le_mul_of_nonneg_left (hX₂.2 X' hX') hv
  calc u * inner ℝ C X₁ + v * inner ℝ C X₂
      ≤ u * inner ℝ C X' + v * inner ℝ C X' := add_le_add h1 h2
    _ = inner ℝ C X' := by rw [← add_mul, huv, one_mul]

end PrimalPart

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Strong duality (`p⋆ = d⋆`) for the standard semidefinite program `(A, b, C)`. -/
def sdpStrongDuality (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) : Prop :=
  (ProperCone.psdCone n).primalOptVal A b C = (ProperCone.psdCone n).dualOptVal A b C

/-- Characterization of `sdpStrongDuality`. -/
@[simp] lemma sdpStrongDuality_iff {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} :
    sdpStrongDuality A b C ↔
      (ProperCone.psdCone n).primalOptVal A b C = (ProperCone.psdCone n).dualOptVal A b C := .rfl

/-- The dual optimal solution set `Ω_D ⊆ WithLp 2 (F × SymmFrobenius n)` of `(D)`. -/
def dualSolSet (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) : Set (WithLp 2 (F × Matrix.SymmFrobenius n)) :=
  {w | (ProperCone.psdCone n).IsDualOptimal A b C w.fst ∧ A.adjoint w.fst + w.snd = C}

/-- Membership in `dualSolSet A b C`. -/
@[simp] lemma mem_dualSolSet_iff {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} {w : WithLp 2 (F × Matrix.SymmFrobenius n)} :
    w ∈ dualSolSet A b C ↔
      (ProperCone.psdCone n).IsDualOptimal A b C w.fst ∧ A.adjoint w.fst + w.snd = C := .rfl

/-- Explicit feasible–optimal characterization of `dualSolSet A b C`. -/
theorem mem_dualSolSet_iff_val {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} {w : WithLp 2 (F × Matrix.SymmFrobenius n)} :
    w ∈ dualSolSet A b C ↔
      w.snd ∈ ProperCone.psdCone n ∧ A.adjoint w.fst + w.snd = C ∧
        (ProperCone.psdCone n).dualOptVal A b C = (inner ℝ b w.fst : EReal) := by
  rw [mem_dualSolSet_iff, ProperCone.isDualOptimal_iff_dualOptVal_eq,
    ProperCone.mem_dualFeasible_psdCone_iff]
  refine ⟨fun ⟨⟨hfeas, hval⟩, heq⟩ ↦ ⟨?_, heq, hval⟩, fun ⟨hZ, heq, hval⟩ ↦ ⟨⟨?_, hval⟩, heq⟩⟩
  · have hsub : C - A.adjoint w.fst = w.snd := sub_eq_of_eq_add' heq.symm
    rwa [hsub] at hfeas
  · have hsub : C - A.adjoint w.fst = w.snd := sub_eq_of_eq_add' heq.symm
    rwa [hsub]

/-- `dualSolSet A b C` is closed. -/
theorem isClosed_dualSolSet (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) : IsClosed (dualSolSet A b C) := by
  let fst : WithLp 2 (F × Matrix.SymmFrobenius n) →L[ℝ] F := WithLp.fstL 2 ℝ F _
  let snd : WithLp 2 (F × Matrix.SymmFrobenius n) →L[ℝ] Matrix.SymmFrobenius n :=
    WithLp.sndL 2 ℝ F _
  have h1 : IsClosed {w : WithLp 2 (F × Matrix.SymmFrobenius n) | w.snd ∈ ProperCone.psdCone n} :=
    (ProperCone.psdCone n).isClosed.preimage snd.continuous
  have h2 : IsClosed {w : WithLp 2 (F × Matrix.SymmFrobenius n) |
      A.adjoint w.fst + w.snd = C} :=
    isClosed_eq ((A.adjoint.continuous.comp fst.continuous).add snd.continuous) continuous_const
  have h3 : IsClosed {w : WithLp 2 (F × Matrix.SymmFrobenius n) |
      (ProperCone.psdCone n).dualOptVal A b C = (inner ℝ b w.fst : EReal)} := by
    rcases eq_top_or_lt_top ((ProperCone.psdCone n).dualOptVal A b C) with htop | hlt
    · simp only [htop, EReal.top_ne_coe, Set.ofPred_false, isClosed_empty]
    · rcases eq_bot_or_bot_lt ((ProperCone.psdCone n).dualOptVal A b C) with hbot | hbot
      · simp only [hbot, EReal.bot_ne_coe, Set.ofPred_false, isClosed_empty]
      · let d : ℝ := ((ProperCone.psdCone n).dualOptVal A b C).toReal
        have hd : (ProperCone.psdCone n).dualOptVal A b C = (d : EReal) :=
          (EReal.coe_toReal hlt.ne hbot.ne').symm
        have heq : {w : WithLp 2 (F × Matrix.SymmFrobenius n) |
            (ProperCone.psdCone n).dualOptVal A b C = (inner ℝ b w.fst : EReal)} =
            {w : WithLp 2 (F × Matrix.SymmFrobenius n) | inner ℝ b w.fst = d} := by
          ext w; simp [hd, eq_comm]
        rw [heq]
        exact isClosed_eq (continuous_const.inner fst.continuous) continuous_const
  convert (h1.inter h2).inter h3 using 1
  ext w
  simp only [mem_dualSolSet_iff_val, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]

/-- `dualSolSet A b C` is convex. -/
theorem convex_dualSolSet (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) : Convex ℝ (dualSolSet A b C) := by
  rintro w₁ hw₁ w₂ hw₂ u v hu hv huv
  rw [mem_dualSolSet_iff, ProperCone.isDualOptimal_iff] at hw₁ hw₂ ⊢
  refine ⟨⟨(ProperCone.psdCone n).convex_dualFeasible A C hw₁.1.1 hw₂.1.1 hu hv huv,
    fun y' hy' ↦ ?_⟩, ?_⟩
  · change inner ℝ b y' ≤ inner ℝ b (u • w₁.fst + v • w₂.fst)
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hw₁.1.2 y' hy') hu
    have h2 := mul_le_mul_of_nonneg_left (hw₂.1.2 y' hy') hv
    calc inner ℝ b y' = u * inner ℝ b y' + v * inner ℝ b y' := by rw [← add_mul, huv, one_mul]
      _ ≤ u * inner ℝ b w₁.fst + v * inner ℝ b w₂.fst := add_le_add h1 h2
  · change A.adjoint (u • w₁.fst + v • w₂.fst) + (u • w₁.snd + v • w₂.snd) = C
    rw [map_add, map_smul, map_smul]
    calc u • A.adjoint w₁.fst + v • A.adjoint w₂.fst + (u • w₁.snd + v • w₂.snd)
        = u • (A.adjoint w₁.fst + w₁.snd) + v • (A.adjoint w₂.fst + w₂.snd) := by
            rw [smul_add, smul_add]; abel
      _ = u • C + v • C := by rw [hw₁.2, hw₂.2]
      _ = C := by rw [← add_smul, huv, one_smul]

/-- Surjectivity of `A` is equivalent to injectivity of its adjoint `A.adjoint`. -/
theorem surjective_iff_injective_adjoint
    (A : Matrix.SymmFrobenius n →L[ℝ] F) :
    Function.Surjective A ↔ Function.Injective A.adjoint := by
  have hsurj : Function.Surjective A ↔ Function.Surjective A.toLinearMap := .rfl
  have hinj : Function.Injective A.adjoint ↔ Function.Injective A.adjoint.toLinearMap := .rfl
  rw [hsurj, hinj, ← LinearMap.range_eq_top, ← LinearMap.ker_eq_bot]
  have hker : LinearMap.ker A.adjoint.toLinearMap = (LinearMap.range A.toLinearMap)ᗮ := by
    ext y
    rw [LinearMap.mem_ker, Submodule.mem_orthogonal']
    refine ⟨fun hy _ ⟨X, hX⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rw [← hX]
      change inner ℝ y (A X) = 0
      rw [real_inner_comm (A X) y, ← A.adjoint_inner_right]
      change inner ℝ X (A.adjoint.toLinearMap y) = 0
      rw [hy, inner_zero_right]
    · apply ext_inner_left ℝ; intro X
      rw [show inner ℝ X (A.adjoint.toLinearMap y) = inner ℝ y (A.toLinearMap X) from
        (A.adjoint_inner_right X y).trans (real_inner_comm _ _)]
      rw [hy (A.toLinearMap X) ⟨X, rfl⟩, inner_zero_right]
  rw [hker]
  exact ⟨fun h ↦ by rw [h, Submodule.top_orthogonal_eq_bot],
    fun h ↦ Submodule.orthogonal_eq_bot_iff.mp h⟩

/-- Under dual Slater's condition, `primalSolSet A b C` is compact. -/
theorem isCompact_primalSolSet_of_hasDualSlater {A : Matrix.SymmFrobenius n →L[ℝ] F}
    {b : F} {C : Matrix.SymmFrobenius n} (hD : (ProperCone.psdCone n).HasDualSlater A C) :
    IsCompact (primalSolSet A b C) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_primalSolSet A b C) ?_
  rw [isBounded_iff_forall_norm_le]
  rcases (primalSolSet A b C).eq_empty_or_nonempty with hempty | ⟨X₀, hX₀⟩
  · exact ⟨0, fun X hX ↦ by rw [hempty] at hX; exact False.elim hX⟩
  · obtain ⟨ybar, hybar⟩ := hD
    rw [ProperCone.innerDual_psdCone] at hybar
    have hpos : ∀ X ∈ ProperCone.innerDual (ProperCone.psdCone n : Set _),
        X ≠ 0 → 0 < inner ℝ (C - A.adjoint ybar) X :=
      fun _ hX hX0 ↦ ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hybar hX hX0
    obtain ⟨δ, hδ, hbound⟩ :=
      ProperCone.exists_pos_mul_norm_le_inner_of_forall_innerDual_pos hpos
    rw [ProperCone.innerDual_psdCone] at hbound
    obtain ⟨hX₀K, hAX₀, hval₀⟩ := mem_primalSolSet_iff_val.mp hX₀
    refine ⟨δ⁻¹ * (inner ℝ C X₀ - inner ℝ b ybar), fun X hX ↦ ?_⟩
    obtain ⟨hXK, hAX, hval⟩ := mem_primalSolSet_iff_val.mp hX
    have hc_eq : inner ℝ C X = inner ℝ C X₀ := EReal.coe_injective (hval.symm.trans hval₀)
    have hinner : inner ℝ (C - A.adjoint ybar) X = inner ℝ C X₀ - inner ℝ b ybar := by
      rw [inner_sub_left, A.adjoint_inner_left, hAX, real_inner_comm ybar b, hc_eq]
    exact (le_inv_mul_iff₀' hδ).mpr (by rw [mul_comm, ← hinner]; exact hbound X hXK)

/-- Complementary slackness: under strong duality, every optimal pair `X ∈ Ω_P`, `(y, Z) ∈ Ω_D`
satisfies `inner ℝ X Z = 0`. -/
theorem inner_eq_zero_of_mem_primalSolSet_of_mem_dualSolSet
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C X : Matrix.SymmFrobenius n}
    {w : WithLp 2 (F × Matrix.SymmFrobenius n)} (hsd : sdpStrongDuality A b C)
    (hX : X ∈ primalSolSet A b C) (hw : w ∈ dualSolSet A b C) :
    inner ℝ X w.snd = 0 := by
  have hkkt := (ProperCone.isPrimalOptimal_and_isDualOptimal_and_eq_iff (K := ProperCone.psdCone n)
    (A := A) (b := b) (c := C) (x := X) (y := w.fst)).mp ⟨hX, hw.1, hsd⟩
  have hcs := hkkt.2.2
  rwa [show C - A.adjoint w.fst = w.snd from sub_eq_of_eq_add' hw.2.symm] at hcs

/-- Matrix-product complementary slackness: `X.toMatrix * Z.toMatrix = 0`. -/
theorem toMatrix_mul_eq_zero_of_mem_primalSolSet_of_mem_dualSolSet
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C X : Matrix.SymmFrobenius n}
    {w : WithLp 2 (F × Matrix.SymmFrobenius n)} (hsd : sdpStrongDuality A b C)
    (hX : X ∈ primalSolSet A b C) (hw : w ∈ dualSolSet A b C) :
    X.toMatrix * w.snd.toMatrix = 0 := by
  have hZ : w.snd ∈ ProperCone.psdCone n := (mem_dualSolSet_iff_val.mp hw).1
  exact (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX.1.1 hZ).mp
    (inner_eq_zero_of_mem_primalSolSet_of_mem_dualSolSet hsd hX hw)

end ProblemDefinitions

section ProblemDefinitionsFiniteDim

variable {n F : Type*} [Fintype n] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- An injective continuous linear map on a finite-dimensional real normed space has a positive
coercivity constant. -/
theorem exists_pos_mul_norm_le_norm_adjoint_of_surjective
    {A : Matrix.SymmFrobenius n →L[ℝ] F} (hA : Function.Surjective A) :
    ∃ δ > 0, ∀ y : F, δ * ‖y‖ ≤ ‖A.adjoint y‖ := by
  have hinj : Function.Injective A.adjoint := (surjective_iff_injective_adjoint A).mp hA
  by_cases hF : Nontrivial F
  · obtain ⟨y₁, hy₁⟩ := exists_ne (0 : F)
    have hunit : (Metric.sphere (0 : F) 1).Nonempty :=
      ⟨‖y₁‖⁻¹ • y₁, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy₁)]⟩
    obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere (0 : F) 1).exists_isMinOn hunit
      (continuous_norm.comp A.adjoint.continuous).continuousOn
    have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ by simp [h0] at hy₀
    have hδ : 0 < ‖A.adjoint y₀‖ := norm_pos_iff.mpr fun h0 ↦
      hy₀_ne (hinj (h0.trans (map_zero A.adjoint).symm))
    refine ⟨‖A.adjoint y₀‖, hδ, fun y ↦ ?_⟩
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hmem : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : F) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hyn.ne']
      have hle : ‖A.adjoint y₀‖ ≤ ‖y‖⁻¹ * ‖A.adjoint y‖ := by
        simpa [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hyn.le)] using hmin hmem
      exact (le_inv_mul_iff₀' hyn).mp hle
  · rw [not_nontrivial_iff_subsingleton] at hF
    refine ⟨1, zero_lt_one, fun y ↦ ?_⟩
    rw [Subsingleton.elim y 0]; simp

/-- Under primal Slater's condition and surjectivity of `A`, `dualSolSet A b C` is compact. -/
theorem isCompact_dualSolSet_of_hasPrimalSlater_of_surjective
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n}
    (hP : (ProperCone.psdCone n).HasPrimalSlater A b) (hA : Function.Surjective A) :
    IsCompact (dualSolSet A b C) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_dualSolSet A b C) ?_
  rw [isBounded_iff_forall_norm_le]
  rcases (dualSolSet A b C).eq_empty_or_nonempty with hempty | ⟨w₀, hw₀⟩
  · exact ⟨0, fun w hw ↦ by rw [hempty] at hw; exact False.elim hw⟩
  · obtain ⟨Xbar, hXbar_int, hAXbar⟩ := hP
    have hpos : ∀ Z ∈ ProperCone.innerDual (ProperCone.psdCone n : Set _),
        Z ≠ 0 → 0 < inner ℝ Xbar Z :=
      fun _ hZ hZ0 ↦ ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hXbar_int hZ hZ0
    obtain ⟨δ₁, hδ₁, hboundZ⟩ :=
      ProperCone.exists_pos_mul_norm_le_inner_of_forall_innerDual_pos hpos
    rw [ProperCone.innerDual_psdCone] at hboundZ
    obtain ⟨δ₂, hδ₂, hboundy⟩ := exists_pos_mul_norm_le_norm_adjoint_of_surjective hA
    obtain ⟨_, _, hval₀⟩ := mem_dualSolSet_iff_val.mp hw₀
    let RZ : ℝ := δ₁⁻¹ * (inner ℝ Xbar C - inner ℝ b w₀.fst)
    let Ry : ℝ := δ₂⁻¹ * (‖C‖ + max RZ 0)
    refine ⟨Real.sqrt (Ry ^ 2 + max RZ 0 ^ 2), fun w hw ↦ ?_⟩
    obtain ⟨hZ, heq, hval⟩ := mem_dualSolSet_iff_val.mp hw
    have hb_eq : inner ℝ b w.fst = inner ℝ b w₀.fst :=
      EReal.coe_injective (hval.symm.trans hval₀)
    have hinner : inner ℝ Xbar w.snd = inner ℝ Xbar C - inner ℝ b w₀.fst := by
      have hw_snd : w.snd = C - A.adjoint w.fst := eq_sub_of_add_eq' heq
      rw [hw_snd, inner_sub_right, A.adjoint_inner_right, hAXbar, hb_eq]
    have hZ_le : ‖w.snd‖ ≤ max RZ 0 :=
      le_trans ((le_inv_mul_iff₀' hδ₁).mpr (by rw [mul_comm, ← hinner]; exact hboundZ w.snd hZ))
        (le_max_left _ _)
    have hadj_le : ‖A.adjoint w.fst‖ ≤ ‖C‖ + max RZ 0 := by
      have hadj : A.adjoint w.fst = C - w.snd := eq_sub_of_add_eq heq
      rw [hadj]
      exact (norm_sub_le C w.snd).trans (add_le_add_right hZ_le ‖C‖)
    have hy_le : ‖w.fst‖ ≤ Ry :=
      (le_inv_mul_iff₀' hδ₂).mpr (by rw [mul_comm]; exact (hboundy w.fst).trans hadj_le)
    have hsq : ‖w‖ ^ 2 ≤ Ry ^ 2 + max RZ 0 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hy_le 2)
        (pow_le_pow_left₀ (norm_nonneg _) hZ_le 2)
    exact (Real.le_sqrt_of_sq_le hsq)

/-- Combined primal and dual Slater conditions imply nonemptiness of `primalSolSet A b C`. -/
theorem nonempty_primalSolSet_of_hasDualSlater_of_hasPrimalSlater
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n}
    (hP : (ProperCone.psdCone n).HasPrimalSlater A b)
    (hD : (ProperCone.psdCone n).HasDualSlater A C) :
    (primalSolSet A b C).Nonempty :=
  let ⟨X, _, hX, _, _⟩ :=
    (ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater hP hD).2.2.2
  ⟨X, hX⟩

/-- Combined primal and dual Slater conditions imply nonemptiness of `dualSolSet A b C`. -/
theorem nonempty_dualSolSet_of_hasPrimalSlater_of_hasDualSlater
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n}
    (hP : (ProperCone.psdCone n).HasPrimalSlater A b)
    (hD : (ProperCone.psdCone n).HasDualSlater A C) :
    (dualSolSet A b C).Nonempty :=
  let ⟨_, y, _, hy, _⟩ :=
    (ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater hP hD).2.2.2
  ⟨WithLp.toLp 2 (y, C - A.adjoint y), hy, by simp [add_sub_cancel]⟩

end ProblemDefinitionsFiniteDim

/-! ### Polar Normal Cones and Isometric Spectral Compression -/

section NormalConeAndSpectralCompression

variable {n F : Type*} [Fintype n]

/-- Exact characterization of the normal cone `N_{(S^n_+)°}(-Z)` for `Z ∈ S^n_+`. -/
theorem convexNormalCone_polar_psdCone_eq {Z : Matrix.SymmFrobenius n}
    (hZ : Z ∈ ProperCone.psdCone n) :
    VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-Z) =
      {X : Matrix.SymmFrobenius n | X ∈ ProperCone.psdCone n ∧ inner ℝ X Z = 0} := by
  ext X
  have hnZ : -Z ∈ (ProperCone.psdCone n).polar :=
    ProperCone.mem_polar_psdCone_iff.mpr (by rwa [neg_neg])
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨?_, ?_⟩, fun ⟨hX, hXZ⟩ ↦ ⟨hnZ, fun Y hY ↦ ?_⟩⟩
  · rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
    intro B hB
    have hle := h (-B) (ProperCone.mem_polar_psdCone_iff.mpr (by rwa [neg_neg]))
    have h0 := h 0 ((ProperCone.psdCone n).polar).zero_mem
    have h2 := h ((2 : ℝ) • (-Z)) (((ProperCone.psdCone n).polar).smul_mem hnZ zero_le_two)
    rw [sub_neg_eq_add, inner_add_right] at hle h0 h2
    rw [inner_zero_right, zero_add] at h0
    rw [inner_smul_right, inner_neg_right] at h2
    have hXZ0 : inner ℝ X Z = 0 := by linarith
    rw [hXZ0, add_zero, inner_neg_right, neg_nonpos] at hle
    exact hle
  · have h0 := h 0 ((ProperCone.psdCone n).polar).zero_mem
    have h2 := h ((2 : ℝ) • (-Z)) (((ProperCone.psdCone n).polar).smul_mem hnZ zero_le_two)
    rw [sub_neg_eq_add, zero_add] at h0
    rw [sub_neg_eq_add, show (2 : ℝ) • (-Z) + Z = -Z by module, inner_neg_right] at h2
    linarith
  · rw [sub_neg_eq_add, inner_add_right, hXZ, add_zero]
    have hY' := ProperCone.mem_polar_psdCone_iff.mp hY
    have hnonneg : 0 ≤ inner ℝ X (-Y) := ProperCone.inner_nonneg_of_mem_psdCone hX hY'
    rwa [inner_neg_right, neg_nonneg] at hnonneg

/-- For `Z ∈ S^n_+`, `-Z ∈ N_{S^n_+}(X)` iff `X ∈ S^n_+` and `inner ℝ X Z = 0`. -/
theorem neg_mem_convexNormalCone_psdCone_iff {X Z : Matrix.SymmFrobenius n}
    (hZ : Z ∈ ProperCone.psdCone n) :
    -Z ∈ VariationalAnalysis.convexNormalCone (ProperCone.psdCone n : Set _) X ↔
      X ∈ ProperCone.psdCone n ∧ inner ℝ X Z = 0 := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  refine ⟨fun ⟨hX, h⟩ ↦ ⟨hX, ?_⟩, fun ⟨hX, hXZ⟩ ↦ ⟨hX, fun Y hY ↦ ?_⟩⟩
  · have h0 := h 0 (ProperCone.psdCone n).zero_mem
    have h2 := h ((2 : ℝ) • X) ((ProperCone.psdCone n).smul_mem hX zero_le_two)
    rw [zero_sub, inner_neg_left, inner_neg_right, neg_neg, real_inner_comm X Z] at h0
    rw [show (2 : ℝ) • X - X = X by module, inner_neg_left, neg_nonpos,
      real_inner_comm X Z] at h2
    exact le_antisymm h0 h2
  · rw [inner_neg_left, inner_sub_right, neg_sub, real_inner_comm X Z, hXZ, zero_sub,
      neg_nonpos, real_inner_comm Y Z]
    exact ProperCone.inner_nonneg_of_mem_psdCone hY hZ

/-- Normal cone `N_{S^n_+}(Z)` for `Z ∈ S^n_+`. -/
theorem convexNormalCone_psdCone_eq {Z : Matrix.SymmFrobenius n}
    (hZ : Z ∈ ProperCone.psdCone n) :
    VariationalAnalysis.convexNormalCone (ProperCone.psdCone n : Set _) Z =
      {S : Matrix.SymmFrobenius n | -S ∈ ProperCone.psdCone n ∧ inner ℝ (-S) Z = 0} := by
  ext S
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨?_, ?_⟩, fun ⟨hS, hSZ⟩ ↦ ⟨hZ, fun Y hY ↦ ?_⟩⟩
  · rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
    intro B hB
    have hB' := h (Z + B) ((ProperCone.psdCone n).add_mem hZ hB)
    rw [add_sub_cancel_left, ← neg_neg S, inner_neg_left, neg_nonpos] at hB'
    exact hB'
  · have h0 := h 0 (ProperCone.psdCone n).zero_mem
    have h2 := h ((2 : ℝ) • Z) ((ProperCone.psdCone n).smul_mem hZ zero_le_two)
    have hS_pos : 0 ≤ ⟪S, Z⟫_ℝ := by rwa [zero_sub, inner_neg_right, neg_nonpos] at h0
    have hS_neg : ⟪S, Z⟫_ℝ ≤ 0 := by rwa [show (2 : ℝ) • Z - Z = Z by module] at h2
    rw [inner_neg_left, le_antisymm hS_neg hS_pos, neg_zero]
  · calc ⟪S, Y - Z⟫_ℝ = -⟪-S, Y - Z⟫_ℝ := by rw [inner_neg_left, neg_neg]
      _ = -(⟪-S, Y⟫_ℝ - ⟪-S, Z⟫_ℝ) := by rw [inner_sub_right]
      _ = -⟪-S, Y⟫_ℝ := by rw [hSZ, sub_zero]
      _ ≤ 0 := neg_nonpos.mpr (ProperCone.inner_nonneg_of_mem_psdCone hS hY)

section SolSetNormalChar

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Under strong duality, for any dual optimal `(y★, Z★) ∈ Ω_D`,
`Ω_P = {X | A X = b} ∩ N_{(S^n_+)°}(-Z★)`. -/
theorem primalSolSet_eq_affine_inter_normalCone {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} {w : WithLp 2 (F × Matrix.SymmFrobenius n)}
    (hsd : sdpStrongDuality A b C) (hw : w ∈ dualSolSet A b C) :
    primalSolSet A b C =
      {X : Matrix.SymmFrobenius n | A X = b} ∩
        VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-w.snd) := by
  have hZ : w.snd ∈ ProperCone.psdCone n := (mem_dualSolSet_iff_val.mp hw).1
  rw [convexNormalCone_polar_psdCone_eq hZ]
  ext X
  simp only [mem_primalSolSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun hX ↦ ⟨hX.1.2, hX.1.1,
      inner_eq_zero_of_mem_primalSolSet_of_mem_dualSolSet hsd hX hw⟩,
    fun ⟨hAX, hXK, hXZ⟩ ↦ ?_⟩
  have hinner : inner ℝ X (C - A.adjoint w.fst) = 0 := by
    rwa [sub_eq_of_eq_add' hw.2.symm]
  exact ((ProperCone.psdCone n).isPrimalOptimal_and_isDualOptimal_and_eq_iff.mpr
    ⟨⟨hXK, hAX⟩, hw.1.1, hinner⟩).1

/-- Under strong duality, for any primal optimal `X★ ∈ Ω_P`,
`Ω_D = {(y, Z) | A* y + Z = C} ∩ {(y, Z) | Z ∈ N_{(S^n_+)°}(-X★)}`. -/
theorem dualSolSet_eq_affine_inter_normalCone {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C X : Matrix.SymmFrobenius n} (hsd : sdpStrongDuality A b C)
    (hX : X ∈ primalSolSet A b C) :
    dualSolSet A b C =
      {w : WithLp 2 (F × Matrix.SymmFrobenius n) | A.adjoint w.fst + w.snd = C} ∩
        {w : WithLp 2 (F × Matrix.SymmFrobenius n) |
          w.snd ∈ VariationalAnalysis.convexNormalCone
            ((ProperCone.psdCone n).polar : Set _) (-X)} := by
  have hXK : X ∈ ProperCone.psdCone n := hX.1.1
  rw [convexNormalCone_polar_psdCone_eq hXK]
  ext w
  simp only [mem_dualSolSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun hw ↦ ⟨hw.2, (mem_dualSolSet_iff_val.mp hw).1, by
      rw [real_inner_comm]; exact inner_eq_zero_of_mem_primalSolSet_of_mem_dualSolSet hsd hX hw⟩,
    fun ⟨heq, hZ, hZX⟩ ↦ ?_⟩
  have hsub : C - A.adjoint w.fst = w.snd := sub_eq_of_eq_add' heq.symm
  have hinner : inner ℝ X (C - A.adjoint w.fst) = 0 := by
    rw [hsub, real_inner_comm]; exact hZX
  have hdualFeas : w.fst ∈ (ProperCone.psdCone n).dualFeasible A C :=
    ProperCone.mem_dualFeasible_psdCone_iff.mpr (by rw [hsub]; exact hZ)
  exact ⟨((ProperCone.psdCone n).isPrimalOptimal_and_isDualOptimal_and_eq_iff.mpr
    ⟨hX.1, hdualFeas, hinner⟩).2.1, heq⟩

end SolSetNormalChar

section SpectralCompression

variable [DecidableEq n]

/-- Zero-eigenvalue index subtype of a symmetric matrix `Z`. -/
abbrev ZeroEigIdx (Z : Matrix.SymmFrobenius n) : Type _ :=
  {i : n // Z.isHermitian_toMatrix.eigenvalues i = 0}

/-- Nonzero-eigenvalue index subtype of a symmetric matrix `Z`. -/
abbrev PosEigIdx (Z : Matrix.SymmFrobenius n) : Type _ :=
  {i : n // Z.isHermitian_toMatrix.eigenvalues i ≠ 0}

/-- Matrix `P₂` whose columns are the orthonormal eigenvectors of `Z` corresponding to `λ_i = 0`. -/
noncomputable def zeroEigBasisMat (Z : Matrix.SymmFrobenius n) : Matrix n (ZeroEigIdx Z) ℝ :=
  Matrix.of fun i p ↦ (Z.isHermitian_toMatrix.eigenvectorBasis p.1).ofLp i

/-- Matrix `P₁` whose columns are the orthonormal eigenvectors of `Z` corresponding to `λ_i ≠ 0`. -/
noncomputable def posEigBasisMat (Z : Matrix.SymmFrobenius n) : Matrix n (PosEigIdx Z) ℝ :=
  Matrix.of fun i p ↦ (Z.isHermitian_toMatrix.eigenvectorBasis p.1).ofLp i

lemma transpose_zeroEigBasisMat_mul (Z : Matrix.SymmFrobenius n) :
    (zeroEigBasisMat Z)ᵀ * zeroEigBasisMat Z = 1 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  have horth : inner ℝ (Z.isHermitian_toMatrix.eigenvectorBasis p.1)
      (Z.isHermitian_toMatrix.eigenvectorBasis q.1) = if p = q then (1 : ℝ) else 0 := by
    rw [(orthonormal_iff_ite.mp Z.isHermitian_toMatrix.eigenvectorBasis.orthonormal) p.1 q.1]
    simp only [Subtype.ext_iff]
  rw [PiLp.inner_apply] at horth
  simpa only [zeroEigBasisMat, Matrix.transpose_apply, Matrix.of_apply, RCLike.inner_apply,
    conj_trivial, mul_comm] using horth

lemma transpose_posEigBasisMat_mul (Z : Matrix.SymmFrobenius n) :
    (posEigBasisMat Z)ᵀ * posEigBasisMat Z = 1 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  have horth : inner ℝ (Z.isHermitian_toMatrix.eigenvectorBasis p.1)
      (Z.isHermitian_toMatrix.eigenvectorBasis q.1) = if p = q then (1 : ℝ) else 0 := by
    rw [(orthonormal_iff_ite.mp Z.isHermitian_toMatrix.eigenvectorBasis.orthonormal) p.1 q.1]
    simp only [Subtype.ext_iff]
  rw [PiLp.inner_apply] at horth
  simpa only [posEigBasisMat, Matrix.transpose_apply, Matrix.of_apply, RCLike.inner_apply,
    conj_trivial, mul_comm] using horth

lemma transpose_posEigBasisMat_mul_zero (Z : Matrix.SymmFrobenius n) :
    (posEigBasisMat Z)ᵀ * zeroEigBasisMat Z = 0 := by
  ext p q
  have hne : p.1 ≠ q.1 := fun h ↦ p.2 (h ▸ q.2)
  have horth : inner ℝ (Z.isHermitian_toMatrix.eigenvectorBasis p.1)
      (Z.isHermitian_toMatrix.eigenvectorBasis q.1) = 0 :=
    Z.isHermitian_toMatrix.eigenvectorBasis.orthonormal.2 hne
  rw [PiLp.inner_apply] at horth
  simpa only [Matrix.mul_apply, Matrix.zero_apply, posEigBasisMat, zeroEigBasisMat,
    Matrix.transpose_apply, Matrix.of_apply, RCLike.inner_apply, conj_trivial, mul_comm] using horth

lemma mulVec_zeroEigBasisMat (Z : Matrix.SymmFrobenius n) (p : ZeroEigIdx Z) :
    Z.toMatrix *ᵥ (fun i ↦ zeroEigBasisMat Z i p) = 0 := by
  have hv := Z.isHermitian_toMatrix.mulVec_eigenvectorBasis p.1
  rw [p.2, zero_smul] at hv
  exact hv

lemma mulVec_posEigBasisMat (Z : Matrix.SymmFrobenius n) (p : PosEigIdx Z) :
    Z.toMatrix *ᵥ (fun i ↦ posEigBasisMat Z i p) =
      Z.isHermitian_toMatrix.eigenvalues p.1 • (fun i ↦ posEigBasisMat Z i p) :=
  Z.isHermitian_toMatrix.mulVec_eigenvectorBasis p.1

/-- Isometric spectral embedding `B ↦ P₂ B P₂ᵀ` of symmetric matrices on the zero-eigenspace
`ZeroEigIdx Z` into `Matrix.SymmFrobenius n`. -/
noncomputable def eigCompressionMap (Z : Matrix.SymmFrobenius n) :
    Matrix.SymmFrobenius (ZeroEigIdx Z) →ₗᵢ[ℝ] Matrix.SymmFrobenius n where
  toFun B := Matrix.SymmFrobenius.ofIsSymm
    (zeroEigBasisMat Z * B.toMatrix * (zeroEigBasisMat Z)ᵀ)
    (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        B.transpose_toMatrix, Matrix.mul_assoc])
  map_add' B₁ B₂ := by
    ext i j
    simp only [Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_add, Matrix.mul_add, Matrix.add_mul,
      Matrix.add_apply]
  map_smul' r B := by
    ext i j
    simp only [RingHom.id_apply, Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  norm_map' B := by
    have hsq : ‖Matrix.SymmFrobenius.ofIsSymm
        (zeroEigBasisMat Z * B.toMatrix * (zeroEigBasisMat Z)ᵀ)
        (by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, B.transpose_toMatrix, Matrix.mul_assoc])‖ ^ 2 = ‖B‖ ^ 2 := by
      rw [Matrix.SymmFrobenius.norm_sq_eq_trace_sq, Matrix.SymmFrobenius.norm_sq_eq_trace_sq,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      set P := zeroEigBasisMat Z
      have hPtP : Pᵀ * P = 1 := transpose_zeroEigBasisMat_mul Z
      calc ((P * B.toMatrix * Pᵀ) * (P * B.toMatrix * Pᵀ)).trace
          = (P * (B.toMatrix * ((Pᵀ * P) * (B.toMatrix * Pᵀ)))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (P * (B.toMatrix * B.toMatrix * Pᵀ)).trace := by
              rw [hPtP, Matrix.one_mul, Matrix.mul_assoc]
        _ = ((B.toMatrix * B.toMatrix * Pᵀ) * P).trace := Matrix.trace_mul_comm _ _
        _ = (B.toMatrix * B.toMatrix * (Pᵀ * P)).trace := by simp only [Matrix.mul_assoc]
        _ = (B.toMatrix * B.toMatrix).trace := by rw [hPtP, Matrix.mul_one]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Adjoint spectral compression `X ↦ P₂ᵀ X P₂` from `SymmFrobenius n` onto
`SymmFrobenius (ZeroEigIdx Z)`. -/
noncomputable def eigCompressionAdjoint (Z : Matrix.SymmFrobenius n) :
    Matrix.SymmFrobenius n →L[ℝ] Matrix.SymmFrobenius (ZeroEigIdx Z) :=
  LinearMap.toContinuousLinearMap
    { toFun X := Matrix.SymmFrobenius.ofIsSymm
        ((zeroEigBasisMat Z)ᵀ * X.toMatrix * zeroEigBasisMat Z)
        (by
          rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            X.transpose_toMatrix, Matrix.mul_assoc])
      map_add' X₁ X₂ := by
        ext p q
        simp only [Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_add, Matrix.mul_add, Matrix.add_mul,
          Matrix.add_apply]
      map_smul' r X := by
        ext p q
        simp only [RingHom.id_apply, Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_smul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] }

@[simp] lemma toMatrix_eigCompressionMap (Z : Matrix.SymmFrobenius n)
    (B : Matrix.SymmFrobenius (ZeroEigIdx Z)) :
    (eigCompressionMap Z B).toMatrix = zeroEigBasisMat Z * B.toMatrix * (zeroEigBasisMat Z)ᵀ :=
  rfl

@[simp] lemma toMatrix_eigCompressionAdjoint (Z X : Matrix.SymmFrobenius n) :
    (eigCompressionAdjoint Z X).toMatrix =
      (zeroEigBasisMat Z)ᵀ * X.toMatrix * zeroEigBasisMat Z := rfl

@[simp] lemma eigCompressionAdjoint_comp_eigCompressionMap (Z : Matrix.SymmFrobenius n)
    (B : Matrix.SymmFrobenius (ZeroEigIdx Z)) :
    eigCompressionAdjoint Z (eigCompressionMap Z B) = B := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  rw [toMatrix_eigCompressionAdjoint, toMatrix_eigCompressionMap]
  set P := zeroEigBasisMat Z
  calc Pᵀ * (P * B.toMatrix * Pᵀ) * P
      = (Pᵀ * P) * B.toMatrix * (Pᵀ * P) := by simp only [Matrix.mul_assoc]
    _ = B.toMatrix := by rw [transpose_zeroEigBasisMat_mul, Matrix.one_mul, Matrix.mul_one]

/-- Exact trace orthogonality `⟪Φ(B), Z⟫ = 0`. -/
@[simp] theorem inner_eigCompressionMap_self (Z : Matrix.SymmFrobenius n)
    (B : Matrix.SymmFrobenius (ZeroEigIdx Z)) :
    inner ℝ (eigCompressionMap Z B) Z = 0 := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, toMatrix_eigCompressionMap, Matrix.mul_assoc,
    Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
  have hPZ : Z.toMatrix * zeroEigBasisMat Z = 0 := by
    ext i p
    exact congrFun (mulVec_zeroEigBasisMat Z p) i
  have hPtZ : (zeroEigBasisMat Z)ᵀ * Z.toMatrix = 0 := by
    have ht := congrArg Matrix.transpose hPZ
    rwa [Matrix.transpose_mul, Matrix.transpose_zero, Z.transpose_toMatrix] at ht
  rw [← Matrix.mul_assoc B.toMatrix, hPtZ, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]

/-- Spectral compression preserves positive semidefiniteness. -/
theorem eigCompressionMap_mem_psdCone_iff (Z : Matrix.SymmFrobenius n)
    (B : Matrix.SymmFrobenius (ZeroEigIdx Z)) :
    eigCompressionMap Z B ∈ ProperCone.psdCone n ↔ B ∈ ProperCone.psdCone (ZeroEigIdx Z) := by
  rw [ProperCone.mem_psdCone_iff, ProperCone.mem_psdCone_iff, toMatrix_eigCompressionMap]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul := h.mul_mul_conjTranspose_same (zeroEigBasisMat Z)ᵀ
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at hmul
    have h_id : (zeroEigBasisMat Z)ᵀ *
        (zeroEigBasisMat Z * B.toMatrix * (zeroEigBasisMat Z)ᵀ) * zeroEigBasisMat Z =
        B.toMatrix := by
      set P := zeroEigBasisMat Z
      calc Pᵀ * (P * B.toMatrix * Pᵀ) * P
          = (Pᵀ * P) * B.toMatrix * (Pᵀ * P) := by simp only [Matrix.mul_assoc]
        _ = B.toMatrix := by
            rw [transpose_zeroEigBasisMat_mul, Matrix.one_mul, Matrix.mul_one]
    rwa [h_id] at hmul
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h.mul_mul_conjTranspose_same (zeroEigBasisMat Z)

private lemma mulVec_eigenvectorBasis_eq_zero_of_mul_eq_zero {X Z : Matrix.SymmFrobenius n}
    (hX : X ∈ ProperCone.psdCone n) (hZ : Z ∈ ProperCone.psdCone n)
    (hXZ : inner ℝ X Z = 0) {i : n} (hi : Z.isHermitian_toMatrix.eigenvalues i ≠ 0) :
    X.toMatrix *ᵥ (Z.isHermitian_toMatrix.eigenvectorBasis i).ofLp = 0 := by
  have hmul : X.toMatrix * Z.toMatrix = 0 :=
    (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX hZ).mp hXZ
  have hv := Z.isHermitian_toMatrix.mulVec_eigenvectorBasis i
  have h1 : X.toMatrix *ᵥ (Z.toMatrix *ᵥ (Z.isHermitian_toMatrix.eigenvectorBasis i).ofLp) = 0 := by
    rw [Matrix.mulVec_mulVec, hmul, Matrix.zero_mulVec]
  rw [hv, Matrix.mulVec_smul, smul_eq_zero] at h1
  exact h1.resolve_left hi

/-- For `Z ∈ S^n_+`, every `X ∈ S^n_+` with `⟪X, Z⟫ = 0` equals `Φ(P₂ᵀ X P₂)`. -/
theorem eigCompressionMap_eigCompressionAdjoint_eq {X Z : Matrix.SymmFrobenius n}
    (hZ : Z ∈ ProperCone.psdCone n) (hX : X ∈ ProperCone.psdCone n) (hXZ : inner ℝ X Z = 0) :
    eigCompressionMap Z (eigCompressionAdjoint Z X) = X := by
  let b := Z.isHermitian_toMatrix.eigenvectorBasis
  apply Matrix.SymmFrobenius.toMatrix_injective
  rw [toMatrix_eigCompressionMap, toMatrix_eigCompressionAdjoint]
  suffices hvec : ∀ v : EuclideanSpace ℝ n,
      ((zeroEigBasisMat Z * ((zeroEigBasisMat Z)ᵀ * X.toMatrix * zeroEigBasisMat Z) *
        (zeroEigBasisMat Z)ᵀ) *ᵥ v.ofLp) = X.toMatrix *ᵥ v.ofLp by
    ext i j
    have hv := congrFun (hvec (EuclideanSpace.single j (1 : ℝ))) i
    simpa [EuclideanSpace.single, Matrix.mulVec_single, mul_one] using hv
  intro v
  have hv_exp : v = ∑ k : n, inner ℝ (b k) v • b k := (b.sum_repr' v).symm
  have hlin (M : Matrix n n ℝ) :
      M *ᵥ v.ofLp = ∑ k : n, inner ℝ (b k) v • (M *ᵥ (b k).ofLp) := by
    conv_lhs => rw [hv_exp]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
  rw [hlin, hlin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  by_cases hk : Z.isHermitian_toMatrix.eigenvalues k = 0
  · let p : ZeroEigIdx Z := ⟨k, hk⟩
    have hPtk : (zeroEigBasisMat Z)ᵀ *ᵥ (b k).ofLp = Pi.single p (1 : ℝ) := by
      ext q
      have horth : inner ℝ (b q.1) (b k) = if q.1 = k then (1 : ℝ) else 0 :=
        (orthonormal_iff_ite.mp b.orthonormal) q.1 k
      rw [PiLp.inner_apply] at horth
      have hrow : ((zeroEigBasisMat Z)ᵀ *ᵥ (b k).ofLp) q =
          ∑ j, (b k).ofLp j * (b q.1).ofLp j := by
        simp only [Matrix.mulVec, Matrix.transpose_apply, zeroEigBasisMat, Matrix.of_apply,
          dotProduct, b]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hrow]
      have hval : ∑ j, (b k).ofLp j * (b q.1).ofLp j = if q.1 = k then (1 : ℝ) else 0 := by
        simpa only [RCLike.inner_apply, conj_trivial] using horth
      rw [hval, Pi.single_apply]
      by_cases hqk : q.1 = k
      · have hqp : q = p := Subtype.ext hqk
        conv_lhs => simp only [hqk, ↓reduceIte]
        conv_rhs => simp only [hqp, ↓reduceIte]
      · have hqp : q ≠ p := fun h ↦ hqk (congrArg Subtype.val h)
        conv_lhs => simp only [hqk, ↓reduceIte]
        conv_rhs => simp only [hqp, ↓reduceIte]
    have hPmul : zeroEigBasisMat Z *ᵥ (Pi.single p (1 : ℝ)) = (b k).ofLp := by
      ext i; simp [zeroEigBasisMat, p, b]
    have hproj : zeroEigBasisMat Z *ᵥ ((zeroEigBasisMat Z)ᵀ *ᵥ (X.toMatrix *ᵥ (b k).ofLp)) =
        X.toMatrix *ᵥ (b k).ofLp := by
      let xvec : EuclideanSpace ℝ n := WithLp.toLp 2 (X.toMatrix *ᵥ (b k).ofLp)
      have hxb_exp : xvec = ∑ r : n, inner ℝ (b r) xvec • b r := (b.sum_repr' xvec).symm
      have hcoeff_zero : ∀ r : n, Z.isHermitian_toMatrix.eigenvalues r ≠ 0 →
          inner ℝ (b r) xvec = 0 := by
        intro r hr
        have hXr := mulVec_eigenvectorBasis_eq_zero_of_mul_eq_zero hX hZ hXZ hr
        have hsym : inner ℝ (b r) xvec =
            inner ℝ (WithLp.toLp 2 (X.toMatrix *ᵥ (b r).ofLp)) (b k) := by
          simp only [xvec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec,
            dotProduct, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          rw [X.toMatrix_apply_comm c a]; ring
        rw [hsym, hXr, PiLp.inner_apply]; simp
      calc zeroEigBasisMat Z *ᵥ ((zeroEigBasisMat Z)ᵀ *ᵥ (X.toMatrix *ᵥ (b k).ofLp))
          = ∑ r : n, inner ℝ (b r) xvec •
              (zeroEigBasisMat Z *ᵥ ((zeroEigBasisMat Z)ᵀ *ᵥ (b r).ofLp)) := by
              conv_lhs =>
                rw [show X.toMatrix *ᵥ (b k).ofLp = xvec.ofLp from rfl, hxb_exp]
              simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
        _ = ∑ r : n, inner ℝ (b r) xvec • (b r).ofLp := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              by_cases hrz : Z.isHermitian_toMatrix.eigenvalues r = 0
              · let q : ZeroEigIdx Z := ⟨r, hrz⟩
                have hPtr : (zeroEigBasisMat Z)ᵀ *ᵥ (b r).ofLp = Pi.single q (1 : ℝ) := by
                  ext s
                  have horth : inner ℝ (b s.1) (b r) = if s.1 = r then (1 : ℝ) else 0 :=
                    (orthonormal_iff_ite.mp b.orthonormal) s.1 r
                  rw [PiLp.inner_apply] at horth
                  have hrow : ((zeroEigBasisMat Z)ᵀ *ᵥ (b r).ofLp) s =
                      ∑ j, (b r).ofLp j * (b s.1).ofLp j := by
                    simp only [Matrix.mulVec, Matrix.transpose_apply, zeroEigBasisMat,
                      Matrix.of_apply, dotProduct, b]
                    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
                  rw [hrow]
                  have hval : ∑ j, (b r).ofLp j * (b s.1).ofLp j =
                      if s.1 = r then (1 : ℝ) else 0 := by
                    simpa only [RCLike.inner_apply, conj_trivial] using horth
                  rw [hval, Pi.single_apply]
                  by_cases hsr : s.1 = r
                  · have hsq : s = q := Subtype.ext hsr
                    conv_lhs => simp only [hsr, ↓reduceIte]
                    conv_rhs => simp only [hsq, ↓reduceIte]
                  · have hsq : s ≠ q := fun h ↦ hsr (congrArg Subtype.val h)
                    conv_lhs => simp only [hsr, ↓reduceIte]
                    conv_rhs => simp only [hsq, ↓reduceIte]
                rw [hPtr]
                have hPq : zeroEigBasisMat Z *ᵥ (Pi.single q (1 : ℝ)) = (b r).ofLp := by
                  ext i; simp [zeroEigBasisMat, q, b]
                rw [hPq]
              · rw [hcoeff_zero r hrz, zero_smul, zero_smul]
        _ = (∑ r : n, inner ℝ (b r) xvec • b r).ofLp := by
              simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
        _ = X.toMatrix *ᵥ (b k).ofLp := by rw [← hxb_exp]
    simp only [← Matrix.mulVec_mulVec]
    rw [hPtk, hPmul, hproj]
  · have hPtk : (zeroEigBasisMat Z)ᵀ *ᵥ (b k).ofLp = 0 := by
      ext q
      have hne : q.1 ≠ k := fun h ↦ hk (h ▸ q.2)
      have horth : inner ℝ (b q.1) (b k) = 0 := b.orthonormal.2 hne
      rw [PiLp.inner_apply] at horth
      simpa only [Matrix.mulVec, Matrix.transpose_apply, zeroEigBasisMat, Matrix.of_apply,
        dotProduct, Pi.zero_apply, RCLike.inner_apply, conj_trivial, mul_comm] using horth
    have hXk : X.toMatrix *ᵥ (b k).ofLp = 0 :=
      mulVec_eigenvectorBasis_eq_zero_of_mul_eq_zero hX hZ hXZ hk
    simp only [← Matrix.mulVec_mulVec]
    rw [hPtk]
    simp only [Matrix.mulVec_zero]
    exact hXk.symm

/-- Image of `psdCone (ZeroEigIdx Z)` under `eigCompressionMap Z` equals
`N_{(S^n_+)°}(-Z)`. -/
theorem image_eigCompressionMap_psdCone_eq {Z : Matrix.SymmFrobenius n}
    (hZ : Z ∈ ProperCone.psdCone n) :
    eigCompressionMap Z '' (ProperCone.psdCone (ZeroEigIdx Z) : Set _) =
      VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-Z) := by
  rw [convexNormalCone_polar_psdCone_eq hZ]
  ext X
  simp only [Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨hX, hXZ⟩ ↦ ?_⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨(eigCompressionMap_mem_psdCone_iff Z B).mpr hB, inner_eigCompressionMap_self Z B⟩
  · refine ⟨eigCompressionAdjoint Z X, ?_, eigCompressionMap_eigCompressionAdjoint_eq hZ hX hXZ⟩
    rw [← eigCompressionMap_eigCompressionAdjoint_eq hZ hX hXZ] at hX
    exact (eigCompressionMap_mem_psdCone_iff Z _).mp hX

/-- For `Z ∈ S^n_+` and `B : SymmFrobenius (ZeroEigIdx Z)`,
`(Φ(B) + Z).toMatrix.PosDef ↔ B.PosDef`. -/
theorem posDef_add_eigCompressionMap_iff {Z : Matrix.SymmFrobenius n}
    (hZ : Z ∈ ProperCone.psdCone n) (B : Matrix.SymmFrobenius (ZeroEigIdx Z)) :
    (eigCompressionMap Z B + Z).toMatrix.PosDef ↔ B.toMatrix.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨B.isHermitian_toMatrix, fun {u} hu ↦ ?_⟩,
    fun ⟨_, h⟩ ↦ ⟨(eigCompressionMap Z B + Z).isHermitian_toMatrix, fun {v} hv ↦ ?_⟩⟩
  · let x : n → ℝ := zeroEigBasisMat Z *ᵥ u
    have hPtPu : (zeroEigBasisMat Z)ᵀ *ᵥ (zeroEigBasisMat Z *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, transpose_zeroEigBasisMat_mul, Matrix.one_mulVec]
    have hx : x ≠ 0 := fun hx0 ↦ by
      have h1 : (zeroEigBasisMat Z)ᵀ *ᵥ x = 0 := by rw [hx0, Matrix.mulVec_zero]
      rw [show x = zeroEigBasisMat Z *ᵥ u from rfl, hPtPu] at h1
      exact hu h1
    have hpos := h hx
    have hZx : Z.toMatrix *ᵥ x = 0 := by
      have hPZ : Z.toMatrix * zeroEigBasisMat Z = 0 := by
        ext i p; exact congrFun (mulVec_zeroEigBasisMat Z p) i
      rw [show x = zeroEigBasisMat Z *ᵥ u from rfl, Matrix.mulVec_mulVec, hPZ, Matrix.zero_mulVec]
    have hBx : (eigCompressionMap Z B).toMatrix *ᵥ x = zeroEigBasisMat Z *ᵥ (B.toMatrix *ᵥ u) := by
      simp only [toMatrix_eigCompressionMap, show x = zeroEigBasisMat Z *ᵥ u from rfl,
        ← Matrix.mulVec_mulVec, hPtPu]
    rw [map_add, Matrix.add_mulVec, hZx, add_zero, hBx, star_trivial,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      show x = zeroEigBasisMat Z *ᵥ u from rfl, hPtPu] at hpos
    simpa [star_trivial] using hpos
  · let b := Z.isHermitian_toMatrix.eigenvectorBasis
    let c : n → ℝ := fun k ↦ inner ℝ (b k) (WithLp.toLp 2 v)
    have hc_ne : ∃ k : n, c k ≠ 0 := by
      by_contra! hc0
      have hv0 : (WithLp.toLp 2 v : EuclideanSpace ℝ n) = 0 := by
        rw [← b.sum_repr' (WithLp.toLp 2 v)]
        exact Finset.sum_eq_zero fun k _ ↦ by dsimp [c] at hc0; rw [hc0 k, zero_smul]
      exact hv (congrArg WithLp.ofLp hv0)
    let u : ZeroEigIdx Z → ℝ := fun p ↦ c p.1
    have hZ_quad : star v ⬝ᵥ (Z.toMatrix *ᵥ v) =
        ∑ k : n, Z.isHermitian_toMatrix.eigenvalues k * c k ^ 2 := by
      have hsum : ∑ k : n, c k • b k = WithLp.toLp 2 v := b.sum_repr' (WithLp.toLp 2 v)
      have hto : Z.toMatrix.toEuclideanLin (WithLp.toLp 2 v) =
          WithLp.toLp 2 (Z.toMatrix *ᵥ v) := by
        ext i; simp [Matrix.toLpLin_apply]
      have h1' := Z.isHermitian_toMatrix.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
      rw [hsum, hto, PiLp.inner_apply] at h1'
      simpa only [dotProduct, star_trivial, RCLike.inner_apply, conj_trivial,
        RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs, mul_comm] using h1'
    have hPt_v : (zeroEigBasisMat Z)ᵀ *ᵥ v = u := by
      ext p
      have horth : inner ℝ (b p.1) (WithLp.toLp 2 v) = c p.1 := rfl
      rw [PiLp.inner_apply] at horth
      simpa only [Matrix.mulVec, Matrix.transpose_apply, zeroEigBasisMat, Matrix.of_apply,
        dotProduct, RCLike.inner_apply, conj_trivial, mul_comm, u] using horth
    have hB_quad : star v ⬝ᵥ ((eigCompressionMap Z B).toMatrix *ᵥ v) =
        star u ⬝ᵥ (B.toMatrix *ᵥ u) := by
      simp only [toMatrix_eigCompressionMap, ← Matrix.mulVec_mulVec, hPt_v]
      rw [star_trivial, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hPt_v, star_trivial]
    rw [map_add, Matrix.add_mulVec, dotProduct_add, hB_quad, hZ_quad]
    have hZ_nn : 0 ≤ ∑ k : n, Z.isHermitian_toMatrix.eigenvalues k * c k ^ 2 :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (Z.isHermitian_toMatrix.posSemidef_iff_eigenvalues_nonneg.mp hZ k) (sq_nonneg _)
    have hB_nn : 0 ≤ star u ⬝ᵥ (B.toMatrix *ᵥ u) := by
      rcases eq_or_ne u 0 with hu0 | hu0
      · rw [hu0]; simp
      · exact (h hu0).le
    rcases hc_ne with ⟨k₀, hk₀⟩
    by_cases hk₀z : Z.isHermitian_toMatrix.eigenvalues k₀ = 0
    · have hu0 : u ≠ 0 := fun hu0 ↦ hk₀ (congrFun hu0 ⟨k₀, hk₀z⟩)
      linarith [h hu0]
    · have hk₀_pos : 0 < Z.isHermitian_toMatrix.eigenvalues k₀ :=
        lt_of_le_of_ne (Z.isHermitian_toMatrix.posSemidef_iff_eigenvalues_nonneg.mp hZ k₀)
          (Ne.symm hk₀z)
      have hZ_pos : 0 < ∑ k : n, Z.isHermitian_toMatrix.eigenvalues k * c k ^ 2 :=
        Finset.sum_pos' (fun k _ ↦ mul_nonneg
          (Z.isHermitian_toMatrix.posSemidef_iff_eigenvalues_nonneg.mp hZ k) (sq_nonneg _))
          ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀_pos (sq_pos_of_ne_zero hk₀)⟩
      linarith

end SpectralCompression

/-- Characterization of the relative interior `intrinsicInterior ℝ (N_{(S^n_+)°}(-Z))`:
`X ∈ relint(N_{(S^n_+)°}(-Z))` iff `X ∈ S^n_+`, `⟪X, Z⟫ = 0`, and `X + Z ∈ S^n_{++}`. -/
theorem mem_intrinsicInterior_convexNormalCone_polar_psdCone_iff
    {X Z : Matrix.SymmFrobenius n} (hZ : Z ∈ ProperCone.psdCone n) :
    X ∈ intrinsicInterior ℝ
        (VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-Z)) ↔
      X ∈ ProperCone.psdCone n ∧ inner ℝ X Z = 0 ∧ (X + Z).toMatrix.PosDef := by
  classical
  rw [← image_eigCompressionMap_psdCone_eq hZ]
  have himg : intrinsicInterior ℝ
      (eigCompressionMap Z '' (ProperCone.psdCone (ZeroEigIdx Z) : Set
        (Matrix.SymmFrobenius (ZeroEigIdx Z)))) =
      eigCompressionMap Z '' intrinsicInterior ℝ
        (ProperCone.psdCone (ZeroEigIdx Z) : Set (Matrix.SymmFrobenius (ZeroEigIdx Z))) :=
    AffineIsometry.intrinsicInterior_image (eigCompressionMap Z).toAffineIsometry
      (ProperCone.psdCone (ZeroEigIdx Z) : Set (Matrix.SymmFrobenius (ZeroEigIdx Z)))
  rw [himg]
  have hint_eq : intrinsicInterior ℝ
      (ProperCone.psdCone (ZeroEigIdx Z) : Set (Matrix.SymmFrobenius (ZeroEigIdx Z))) =
      interior
        (ProperCone.psdCone (ZeroEigIdx Z) : Set (Matrix.SymmFrobenius (ZeroEigIdx Z))) := by
    have hspan := (ProperCone.isSolid_psdCone (ZeroEigIdx Z)).span_eq_top
    have h0 : (0 : Matrix.SymmFrobenius (ZeroEigIdx Z)) ∈
        affineSpan ℝ (ProperCone.psdCone (ZeroEigIdx Z) : Set
          (Matrix.SymmFrobenius (ZeroEigIdx Z))) :=
      subset_affineSpan ℝ _ (ProperCone.psdCone _).zero_mem
    have haff : affineSpan ℝ (ProperCone.psdCone (ZeroEigIdx Z) : Set
        (Matrix.SymmFrobenius (ZeroEigIdx Z))) = ⊤ := by
      rw [affineSpan_eq_span_of_zero_mem h0, hspan]; rfl
    ext B
    rw [TauCeti.mem_intrinsicInterior_iff_eventually, mem_interior_iff_mem_nhds, haff]
    simp only [AffineSubspace.mem_top, true_and, true_imp_iff]
    rfl
  rw [hint_eq]
  refine ⟨?_, fun ⟨hX, hXZ, hPD⟩ ↦ ?_⟩
  · rintro ⟨B, hB, rfl⟩
    rw [ProperCone.mem_interior_psdCone_iff] at hB
    exact ⟨(eigCompressionMap_mem_psdCone_iff Z B).mpr hB.posSemidef,
      inner_eigCompressionMap_self Z B,
      (posDef_add_eigCompressionMap_iff hZ B).mpr hB⟩
  · refine ⟨eigCompressionAdjoint Z X, ?_, eigCompressionMap_eigCompressionAdjoint_eq hZ hX hXZ⟩
    rw [ProperCone.mem_interior_psdCone_iff, ← posDef_add_eigCompressionMap_iff hZ,
      eigCompressionMap_eigCompressionAdjoint_eq hZ hX hXZ]
    exact hPD

end NormalConeAndSpectralCompression

/-! ### Strict Complementarity, Simultaneous Diagonalization, and Rockafellar 6.6 -/

section StrictComplementarity

variable {n F : Type*} [Fintype n] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F]

/-- Tuple version of **dual strict complementarity** (`def:dual-sc-conic`):
`X★ ∈ Ω_P`, `(y★, Z★) ∈ Ω_D`, and `X★ ∈ relint(N_{(S^n_+)°}(-Z★))`. -/
def IsDualStrictComplementarityTuple (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C X : Matrix.SymmFrobenius n) (w : WithLp 2 (F × Matrix.SymmFrobenius n)) : Prop :=
  X ∈ primalSolSet A b C ∧ w ∈ dualSolSet A b C ∧
    X ∈ intrinsicInterior ℝ
      (VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-w.snd))

/-- **Dual strict complementarity** for `(P)` and `(D)` (`def:dual-sc-conic`). -/
def IsDualStrictComplementarity (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) : Prop :=
  ∃ X w, IsDualStrictComplementarityTuple A b C X w

/-- Tuple version of **primal strict complementarity**:
`X★ ∈ Ω_P`, `(y★, Z★) ∈ Ω_D`, and `Z★ ∈ relint(N_{(S^n_+)°}(-X★))`. -/
def IsPrimalStrictComplementarityTuple (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C X : Matrix.SymmFrobenius n) (w : WithLp 2 (F × Matrix.SymmFrobenius n)) : Prop :=
  X ∈ primalSolSet A b C ∧ w ∈ dualSolSet A b C ∧
    w.snd ∈ intrinsicInterior ℝ
      (VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-X))

/-- **Primal strict complementarity** for `(P)` and `(D)`. -/
def IsPrimalStrictComplementarity (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) : Prop :=
  ∃ X w, IsPrimalStrictComplementarityTuple A b C X w

/-- Tuple version of **standard strict complementarity for SDPs** (`def:SC-sdp`):
`X★ ∈ Ω_P`, `(y★, Z★) ∈ Ω_D`, and `(X★ + Z★).toMatrix.PosDef`. -/
def IsStrictComplementarityTuple (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C X : Matrix.SymmFrobenius n) (w : WithLp 2 (F × Matrix.SymmFrobenius n)) : Prop :=
  X ∈ primalSolSet A b C ∧ w ∈ dualSolSet A b C ∧ (X + w.snd).toMatrix.PosDef

/-- **Standard strict complementarity for SDPs** (`def:SC-sdp`). -/
def IsStrictComplementarity (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) : Prop :=
  ∃ X w, IsStrictComplementarityTuple A b C X w

/-- Equivalence between dual strict complementarity and algebraic strict complementarity
`(X + Z).toMatrix.PosDef` under strong duality. -/
theorem isDualStrictComplementarityTuple_iff_isStrictComplementarityTuple
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C X : Matrix.SymmFrobenius n}
    {w : WithLp 2 (F × Matrix.SymmFrobenius n)} (hsd : sdpStrongDuality A b C) :
    IsDualStrictComplementarityTuple A b C X w ↔ IsStrictComplementarityTuple A b C X w := by
  classical
  refine ⟨fun ⟨hX, hw, hint⟩ ↦ ⟨hX, hw, ?_⟩, fun ⟨hX, hw, hpd⟩ ↦ ⟨hX, hw, ?_⟩⟩
  · have hZ := (mem_dualSolSet_iff_val.mp hw).1
    exact ((mem_intrinsicInterior_convexNormalCone_polar_psdCone_iff hZ).mp hint).2.2
  · have hZ := (mem_dualSolSet_iff_val.mp hw).1
    exact (mem_intrinsicInterior_convexNormalCone_polar_psdCone_iff hZ).mpr
      ⟨hX.1.1, inner_eq_zero_of_mem_primalSolSet_of_mem_dualSolSet hsd hX hw, hpd⟩

/-- Equivalence between primal strict complementarity and algebraic strict complementarity
`(X + Z).toMatrix.PosDef` under strong duality. -/
theorem isPrimalStrictComplementarityTuple_iff_isStrictComplementarityTuple
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C X : Matrix.SymmFrobenius n}
    {w : WithLp 2 (F × Matrix.SymmFrobenius n)} (hsd : sdpStrongDuality A b C) :
    IsPrimalStrictComplementarityTuple A b C X w ↔ IsStrictComplementarityTuple A b C X w := by
  classical
  refine ⟨fun ⟨hX, hw, hint⟩ ↦ ⟨hX, hw, ?_⟩, fun ⟨hX, hw, hpd⟩ ↦ ⟨hX, hw, ?_⟩⟩
  · have hXK := hX.1.1
    rw [add_comm X w.snd]
    exact ((mem_intrinsicInterior_convexNormalCone_polar_psdCone_iff hXK).mp hint).2.2
  · have hXK := hX.1.1
    have hZ := (mem_dualSolSet_iff_val.mp hw).1
    refine (mem_intrinsicInterior_convexNormalCone_polar_psdCone_iff hXK).mpr ⟨hZ, ?_, ?_⟩
    · rw [real_inner_comm]
      exact inner_eq_zero_of_mem_primalSolSet_of_mem_dualSolSet hsd hX hw
    · rw [add_comm]; exact hpd

/-- Equivalence between dual, primal, and standard SDP strict complementarity under strong
duality. -/
theorem isDualStrictComplementarity_iff_isStrictComplementarity
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n}
    (hsd : sdpStrongDuality A b C) :
    IsDualStrictComplementarity A b C ↔ IsStrictComplementarity A b C :=
  exists₂_congr fun _ _ ↦ isDualStrictComplementarityTuple_iff_isStrictComplementarityTuple hsd

/-- Equivalence between dual and primal strict complementarity for self-dual `S^n_+`. -/
theorem isDualStrictComplementarity_iff_isPrimalStrictComplementarity
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n}
    (hsd : sdpStrongDuality A b C) :
    IsDualStrictComplementarity A b C ↔ IsPrimalStrictComplementarity A b C :=
  (isDualStrictComplementarity_iff_isStrictComplementarity hsd).trans
    (exists₂_congr fun _ _ ↦
      (isPrimalStrictComplementarityTuple_iff_isStrictComplementarityTuple hsd).symm)

/-- Under strong duality and dual strict complementarity, both `Ω_P` and `Ω_D` are nonempty. -/
theorem nonempty_solSets_of_isDualStrictComplementarity
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n}
    (h : IsDualStrictComplementarity A b C) :
    (primalSolSet A b C).Nonempty ∧ (dualSolSet A b C).Nonempty :=
  let ⟨X, w, hX, hw, _⟩ := h; ⟨⟨X, hX⟩, ⟨w, hw⟩⟩

/-- Equivalence `X + Z ∈ S^n_{++} ↔ rank(X) + rank(Z) = n` for complementary `X, Z ∈ S^n_+`
(`eq:sc-sdp`). -/
theorem posDef_add_iff_rank_add_rank_eq {X Z : Matrix.SymmFrobenius n}
    (hX : X ∈ ProperCone.psdCone n) (hZ : Z ∈ ProperCone.psdCone n) (hXZ : inner ℝ X Z = 0) :
    (X + Z).toMatrix.PosDef ↔ X.toMatrix.rank + Z.toMatrix.rank = Fintype.card n := by
  classical
  let B : Matrix.SymmFrobenius (ZeroEigIdx Z) := eigCompressionAdjoint Z X
  have hXB : eigCompressionMap Z B = X := eigCompressionMap_eigCompressionAdjoint_eq hZ hX hXZ
  have hB_psd : B ∈ ProperCone.psdCone (ZeroEigIdx Z) :=
    (eigCompressionMap_mem_psdCone_iff Z B).mp (hXB ▸ hX)
  have hrankX : X.toMatrix.rank = B.toMatrix.rank := by
    refine le_antisymm ?_ ?_
    · rw [← hXB, toMatrix_eigCompressionMap, Matrix.mul_assoc]
      exact (Matrix.rank_mul_le_right (zeroEigBasisMat Z) _).trans
        (Matrix.rank_mul_le_left B.toMatrix _)
    · rw [toMatrix_eigCompressionAdjoint, Matrix.mul_assoc]
      exact (Matrix.rank_mul_le_right (zeroEigBasisMat Z)ᵀ _).trans
        (Matrix.rank_mul_le_left X.toMatrix _)
  have hrankZ : Z.toMatrix.rank = Fintype.card (PosEigIdx Z) :=
    Z.isHermitian_toMatrix.rank_eq_card_non_zero_eigs
  have hcard : Fintype.card (ZeroEigIdx Z) + Fintype.card (PosEigIdx Z) = Fintype.card n := by
    have hcompl :=
      Fintype.card_subtype_compl (fun i : n ↦ Z.isHermitian_toMatrix.eigenvalues i = 0)
    have hle := Fintype.card_subtype_le (fun i : n ↦ Z.isHermitian_toMatrix.eigenvalues i = 0)
    change Fintype.card (PosEigIdx Z) = Fintype.card n - Fintype.card (ZeroEigIdx Z) at hcompl
    change Fintype.card (ZeroEigIdx Z) ≤ Fintype.card n at hle
    omega
  rw [hrankX, hrankZ, ← hXB, posDef_add_eigCompressionMap_iff hZ B]
  have hBrank : B.toMatrix.rank = Fintype.card {j : ZeroEigIdx Z //
      B.isHermitian_toMatrix.eigenvalues j ≠ 0} :=
    B.isHermitian_toMatrix.rank_eq_card_non_zero_eigs
  rw [hBrank]
  refine ⟨fun hpd ↦ ?_, fun heq ↦ ?_⟩
  · have huniv : Fintype.card {j : ZeroEigIdx Z // B.isHermitian_toMatrix.eigenvalues j ≠ 0} =
        Fintype.card (ZeroEigIdx Z) := by
      rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun j ↦
        (hpd.eigenvalues_pos j).ne')]
    linarith [huniv, hcard]
  · have hle : Fintype.card {j : ZeroEigIdx Z // B.isHermitian_toMatrix.eigenvalues j ≠ 0} ≤
        Fintype.card (ZeroEigIdx Z) := Fintype.card_subtype_le _
    have hcard_eq : Fintype.card {j : ZeroEigIdx Z // B.isHermitian_toMatrix.eigenvalues j ≠ 0} =
        Fintype.card (ZeroEigIdx Z) := by omega
    rw [B.isHermitian_toMatrix.posDef_iff_eigenvalues_pos]
    intro j
    have hne : B.isHermitian_toMatrix.eigenvalues j ≠ 0 := by
      intro hj0
      have hss : Finset.univ.filter (fun i : ZeroEigIdx Z ↦
          B.isHermitian_toMatrix.eigenvalues i ≠ 0) ⊂ Finset.univ := by
        refine ⟨Finset.filter_subset _ _, fun hsup ↦ ?_⟩
        have hjmem := Finset.mem_filter.mp (hsup (Finset.mem_univ j))
        exact hjmem.2 hj0
      have hlt : Fintype.card {i : ZeroEigIdx Z // B.isHermitian_toMatrix.eigenvalues i ≠ 0} <
          Fintype.card (ZeroEigIdx Z) := by
        rw [Fintype.card_subtype]
        exact Finset.card_lt_card hss
      exact hlt.ne hcard_eq
    exact lt_of_le_of_ne (B.isHermitian_toMatrix.posSemidef_iff_eigenvalues_nonneg.mp hB_psd j)
      (Ne.symm hne)

/-- Simultaneous orthonormal diagonalization (`eq:complementarity`) for complementary PSD
matrices `X, Z ∈ S^n_+` (`⟪X, Z⟫ = 0`), with strictly complementary sparsity when
`(X + Z).toMatrix.PosDef`. -/
theorem exists_orthonormal_simultaneous_diagonalization [DecidableEq n]
    {X Z : Matrix.SymmFrobenius n} (hX : X ∈ ProperCone.psdCone n)
    (hZ : Z ∈ ProperCone.psdCone n) (hXZ : inner ℝ X Z = 0) :
    ∃ (q : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (lam w : n → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, lam i * w i = 0) ∧
      ((X + Z).toMatrix.PosDef → ∀ i, (lam i = 0 ∧ 0 < w i) ∨ (0 < lam i ∧ w i = 0)) ∧
      (let Q : Matrix n n ℝ := Matrix.of fun i j ↦ (q j).ofLp i
       Qᵀ * Q = 1 ∧ X.toMatrix = Q * diagonal lam * Qᵀ ∧
         Z.toMatrix = Q * diagonal w * Qᵀ) := by
  classical
  let B : Matrix.SymmFrobenius (ZeroEigIdx Z) := eigCompressionAdjoint Z X
  have hXB : eigCompressionMap Z B = X := eigCompressionMap_eigCompressionAdjoint_eq hZ hX hXZ
  have hB_psd : B ∈ ProperCone.psdCone (ZeroEigIdx Z) :=
    (eigCompressionMap_mem_psdCone_iff Z B).mp (hXB ▸ hX)
  let eZ := Z.isHermitian_toMatrix.eigenvectorBasis
  let eB := B.isHermitian_toMatrix.eigenvectorBasis
  let vecs : n → EuclideanSpace ℝ n := fun j ↦
    if hj : Z.isHermitian_toMatrix.eigenvalues j = 0 then
      ∑ p : ZeroEigIdx Z, (eB ⟨j, hj⟩).ofLp p • eZ p.1
    else eZ j
  have hvecs_orth : Orthonormal ℝ vecs := by
    rw [orthonormal_iff_ite]
    intro j k
    by_cases hj : Z.isHermitian_toMatrix.eigenvalues j = 0 <;>
      by_cases hk : Z.isHermitian_toMatrix.eigenvalues k = 0
    · simp only [vecs, hj, hk, dite_true]
      have heZ_sub : Orthonormal ℝ (fun p : ZeroEigIdx Z ↦ eZ p.1) :=
        eZ.orthonormal.comp (Subtype.val : ZeroEigIdx Z → n) Subtype.coe_injective
      rw [heZ_sub.inner_sum (fun p ↦ (eB ⟨j, hj⟩).ofLp p) (fun p ↦ (eB ⟨k, hk⟩).ofLp p)]
      have hB_orth : inner ℝ (eB ⟨j, hj⟩) (eB ⟨k, hk⟩) = if j = k then (1 : ℝ) else 0 := by
        rw [(orthonormal_iff_ite.mp eB.orthonormal) ⟨j, hj⟩ ⟨k, hk⟩]
        simp only [Subtype.mk.injEq]
      rw [PiLp.inner_apply] at hB_orth
      simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using hB_orth
    · simp only [vecs, hj, hk, dite_true, dite_false, sum_inner, real_inner_smul_left]
      have hj_ne : j ≠ k := fun h ↦ hk (h ▸ hj)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne]
      exact Finset.sum_eq_zero fun p _ ↦ by
        have hpk : p.1 ≠ k := fun h ↦ hk (h ▸ p.2)
        rw [eZ.orthonormal.2 hpk, mul_zero]
    · simp only [vecs, hj, hk, dite_true, dite_false, inner_sum, real_inner_smul_right]
      have hj_ne : j ≠ k := fun h ↦ hj (h.symm ▸ hk)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj_ne]
      exact Finset.sum_eq_zero fun p _ ↦ by
        have hjp : j ≠ p.1 := fun h ↦ hj (h ▸ p.2)
        rw [eZ.orthonormal.2 hjp, mul_zero]
    · simp only [vecs, hj, hk, dite_false]
      exact (orthonormal_iff_ite.mp eZ.orthonormal) j k
  have hvecs_span : ⊤ ≤ Submodule.span ℝ (Set.range vecs) := by
    intro v _
    have hv_exp : v = ∑ r : n, inner ℝ (eZ r) v • eZ r := (eZ.sum_repr' v).symm
    rw [hv_exp]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
    by_cases hr : Z.isHermitian_toMatrix.eigenvalues r = 0
    · let p₀ : ZeroEigIdx Z := ⟨r, hr⟩
      let u : EuclideanSpace ℝ (ZeroEigIdx Z) := WithLp.toLp 2 (Pi.single p₀ (1 : ℝ))
      have hu_exp : u = ∑ j : ZeroEigIdx Z, inner ℝ (eB j) u • eB j := (eB.sum_repr' u).symm
      have heZ_eq : eZ r = ∑ j : ZeroEigIdx Z, inner ℝ (eB j) u • vecs j.1 := by
        have h1 : ∀ j : ZeroEigIdx Z, vecs j.1 =
            ∑ p : ZeroEigIdx Z, (eB j).ofLp p • eZ p.1 := fun j ↦ by
          simp only [vecs, j.2, dite_true]
        simp_rw [h1, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have hsum_coeff (p : ZeroEigIdx Z) :
            (∑ j : ZeroEigIdx Z, (inner ℝ (eB j) u * (eB j).ofLp p) • eZ p.1) =
              (∑ j : ZeroEigIdx Z, inner ℝ (eB j) u * (eB j).ofLp p) • eZ p.1 := by
          rw [← Finset.sum_smul]
        simp_rw [hsum_coeff]
        have hcoord (p : ZeroEigIdx Z) :
            (∑ j : ZeroEigIdx Z, inner ℝ (eB j) u * (eB j).ofLp p) = u.ofLp p := by
          have hcomp := congrFun (congrArg WithLp.ofLp hu_exp.symm) p
          simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
            smul_eq_mul] using hcomp
        simp_rw [hcoord]
        rw [Finset.sum_eq_single p₀]
        · simp [u, p₀]
        · intro p _ hp
          simp [u, hp]
        · intro hp0; exact absurd (Finset.mem_univ p₀) hp0
      rw [heZ_eq]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, rfl⟩)
    · have heZ_eq : eZ r = vecs r := by simp only [vecs, hr, dite_false]
      rw [heZ_eq]
      exact Submodule.subset_span ⟨r, rfl⟩
  let q : OrthonormalBasis n ℝ (EuclideanSpace ℝ n) := OrthonormalBasis.mk hvecs_orth hvecs_span
  have hq_apply (j : n) : q j = vecs j := by rw [OrthonormalBasis.coe_mk]
  let lam : n → ℝ := fun j ↦
    if hj : Z.isHermitian_toMatrix.eigenvalues j = 0 then
      B.isHermitian_toMatrix.eigenvalues ⟨j, hj⟩
    else 0
  let w : n → ℝ := fun j ↦ Z.isHermitian_toMatrix.eigenvalues j
  have hlam_nn (j : n) : 0 ≤ lam j := by
    dsimp only [lam]
    split_ifs with hj
    · exact B.isHermitian_toMatrix.posSemidef_iff_eigenvalues_nonneg.mp hB_psd ⟨j, hj⟩
    · exact le_rfl
  have hw_nn (j : n) : 0 ≤ w j := Z.isHermitian_toMatrix.posSemidef_iff_eigenvalues_nonneg.mp hZ j
  have hcomp (j : n) : lam j * w j = 0 := by
    dsimp only [lam, w]
    split_ifs with hj
    · rw [hj, mul_zero]
    · rw [zero_mul]
  have hsc : (X + Z).toMatrix.PosDef →
      ∀ i, (lam i = 0 ∧ 0 < w i) ∨ (0 < lam i ∧ w i = 0) := by
    intro hPD i
    have hB_pd : B.toMatrix.PosDef := (posDef_add_eigCompressionMap_iff hZ B).mp (hXB ▸ hPD)
    by_cases hi : Z.isHermitian_toMatrix.eigenvalues i = 0
    · right
      refine ⟨?_, hi⟩
      simp only [lam, hi, dite_true]
      exact hB_pd.eigenvalues_pos ⟨i, hi⟩
    · left
      refine ⟨?_, lt_of_le_of_ne (hw_nn i) (Ne.symm hi)⟩
      simp only [lam, hi, dite_false]
  let Q : Matrix n n ℝ := Matrix.of fun i j ↦ (q j).ofLp i
  have hQtQ : Qᵀ * Q = 1 := by
    ext i j
    have horth : inner ℝ (q i) (q j) = if i = j then (1 : ℝ) else 0 :=
      (orthonormal_iff_ite.mp q.orthonormal) i j
    rw [PiLp.inner_apply] at horth
    simpa only [Q, Matrix.mul_apply, Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply,
      RCLike.inner_apply, conj_trivial, mul_comm] using horth
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  have hmulVec_X (j : n) : X.toMatrix *ᵥ (q j).ofLp = lam j • (q j).ofLp := by
    rw [hq_apply]
    by_cases hj : Z.isHermitian_toMatrix.eigenvalues j = 0
    · simp only [vecs, lam, hj, dite_true]
      have hX_mat : X.toMatrix = zeroEigBasisMat Z * B.toMatrix * (zeroEigBasisMat Z)ᵀ := by
        rw [← hXB, toMatrix_eigCompressionMap]
      let u_j : ZeroEigIdx Z → ℝ := (eB ⟨j, hj⟩).ofLp
      have hsum_eq : (∑ p : ZeroEigIdx Z, u_j p • eZ p.1).ofLp = zeroEigBasisMat Z *ᵥ u_j := by
        ext i
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, Matrix.mulVec, zeroEigBasisMat, Matrix.of_apply, dotProduct, u_j, eZ]
        exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
      rw [hsum_eq, hX_mat]
      simp only [← Matrix.mulVec_mulVec]
      have hPtPu : (zeroEigBasisMat Z)ᵀ *ᵥ (zeroEigBasisMat Z *ᵥ u_j) = u_j := by
        rw [Matrix.mulVec_mulVec, transpose_zeroEigBasisMat_mul, Matrix.one_mulVec]
      rw [hPtPu, B.isHermitian_toMatrix.mulVec_eigenvectorBasis ⟨j, hj⟩, Matrix.mulVec_smul]
    · simp only [vecs, lam, hj, dite_false, zero_smul]
      exact mulVec_eigenvectorBasis_eq_zero_of_mul_eq_zero hX hZ hXZ hj
  have hmulVec_Z (j : n) : Z.toMatrix *ᵥ (q j).ofLp = w j • (q j).ofLp := by
    rw [hq_apply]
    by_cases hj : Z.isHermitian_toMatrix.eigenvalues j = 0
    · simp only [vecs, w, hj, dite_true, zero_smul]
      have hvec_eq : (∑ p : ZeroEigIdx Z, (eB ⟨j, hj⟩).ofLp p • eZ p.1).ofLp =
          ∑ p : ZeroEigIdx Z, (eB ⟨j, hj⟩).ofLp p • (eZ p.1).ofLp := by
        ext i; simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
      rw [hvec_eq, Matrix.mulVec_sum]
      exact Finset.sum_eq_zero fun p _ ↦ by
        rw [Matrix.mulVec_smul, Z.isHermitian_toMatrix.mulVec_eigenvectorBasis p.1, p.2,
          zero_smul, smul_zero]
    · simp only [vecs, w, hj, dite_false]
      exact Z.isHermitian_toMatrix.mulVec_eigenvectorBasis j
  have hdiag (M : Matrix n n ℝ) (d : n → ℝ)
      (hmul : ∀ j, M *ᵥ (q j).ofLp = d j • (q j).ofLp) :
      M = Q * diagonal d * Qᵀ := by
    have hMQ : M * Q = Q * diagonal d := by
      ext i j
      have hij : (M * Q) i j = (M *ᵥ (q j).ofLp) i := rfl
      rw [hij, hmul j, Pi.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
      change d j * Q i j = Q i j * d j
      ring
    calc M = M * 1 := (Matrix.mul_one M).symm
      _ = M * (Q * Qᵀ) := by rw [hQQt]
      _ = (M * Q) * Qᵀ := (Matrix.mul_assoc M Q Qᵀ).symm
      _ = Q * diagonal d * Qᵀ := by rw [hMQ]
  exact ⟨q, lam, w, hlam_nn, hw_nn, hcomp, hsc, hQtQ, hdiag X.toMatrix lam hmulVec_X,
    hdiag Z.toMatrix w hmulVec_Z⟩

section Rockafellar66AndRemark3

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- Translation preserves `intrinsicInterior ℝ`. -/
theorem intrinsicInterior_vadd (a : E₁) (s : Set E₁) :
    intrinsicInterior ℝ (a +ᵥ s) = a +ᵥ intrinsicInterior ℝ s := by
  have h : a +ᵥ s = AffineEquiv.constVAdd ℝ E₁ a '' s := by
    ext x
    rw [Set.mem_vadd_set, Set.mem_image]
    simp only [AffineEquiv.constVAdd_apply]
  rw [h, AffineEquiv.intrinsicInterior_image]
  ext x
  rw [Set.mem_vadd_set, Set.mem_image]
  simp only [AffineEquiv.constVAdd_apply]

private lemma intrinsicInterior_neg (s : Set E₁) :
    intrinsicInterior ℝ (-s) = -intrinsicInterior ℝ s := by
  have h (t : Set E₁) : (ContinuousLinearEquiv.neg ℝ).toAffineEquiv '' t = -t := by
    ext x
    simp only [Set.mem_image, Set.mem_neg]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
      have hyx' : -y = x := hyx
      simpa [← hyx'] using hy, fun hx ↦ ⟨-x, hx, neg_neg x⟩⟩
  rw [← h s, AffineEquiv.intrinsicInterior_image, h]

/-- **Rockafellar, Convex Analysis, Theorem 6.6**: a linear transformation in finite dimensions
commutes with `intrinsicInterior ℝ` on convex sets. -/
theorem intrinsicInterior_linear_image (T : E₁ →ₗ[ℝ] E₂) {S : Set E₁} (hS : Convex ℝ S) :
    T '' intrinsicInterior ℝ S = intrinsicInterior ℝ (T '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  obtain ⟨c, hc⟩ := hSne.intrinsicInterior hS
  have himg_sub : (T '' S) -ᵥ (T '' S) = T '' (S -ᵥ S) := by
    ext v
    simp only [Set.mem_vsub, Set.mem_image, vsub_eq_sub]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, T.map_sub x y⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨T x, ⟨x, hx, rfl⟩, T y, ⟨y, hy, rfl⟩, (T.map_sub x y).symm⟩
  have haff_dir : (affineSpan ℝ (T '' S)).direction = (affineSpan ℝ S).direction.map T := by
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_def, vectorSpan_def, himg_sub,
      Submodule.map_span]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    let U : Submodule ℝ E₁ := (affineSpan ℝ S).direction
    let V : Submodule ℝ E₂ := (affineSpan ℝ (T '' S)).direction
    let T_UV : U →ₗ[ℝ] V :=
      { toFun u := ⟨T u.1, by dsimp only [V]; rw [haff_dir]; exact Submodule.mem_map_of_mem u.2⟩
        map_add' _ _ := Subtype.ext (T.map_add _ _)
        map_smul' _ _ := Subtype.ext (T.map_smul _ _) }
    have hT_surj : Function.Surjective T_UV := by
      rintro ⟨v, hv⟩
      dsimp only [V] at hv
      rw [haff_dir] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      exact ⟨⟨u, hu⟩, rfl⟩
    obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective T_UV
      (LinearMap.range_eq_top.mpr hT_surj)
    obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
    let π : E₂ →ₗ[ℝ] V := V.projectionOnto W hVW
    let g : E₂ →L[ℝ] E₁ :=
      (U.subtype.comp (R.comp π)).toContinuousLinearMap
    have hg_mem (v : E₂) : g v ∈ (affineSpan ℝ S).direction := (R (π v)).2
    have hTg {v : E₂} (hv : v ∈ V) : T (g v) = v := by
      have hπ : π v = ⟨v, hv⟩ := V.projectionOnto_apply_of_mem_left hVW hv
      have hTR := congrArg Subtype.val (LinearMap.congr_fun hR ⟨v, hv⟩)
      simpa [g, π, hπ, T_UV] using hTR
    have hx_mem : x ∈ S := intrinsicInterior_subset hx
    have hx_ev := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hx).2
    have htend : Tendsto (fun y : E₂ ↦ x + g (y - T x)) (𝓝 (T x)) (𝓝 x) := by
      have hcont : Continuous (fun y : E₂ ↦ x + g (y - T x)) :=
        continuous_const.add (g.continuous.comp (continuous_id.sub continuous_const))
      have h0 : x + g (T x - T x) = x := by simp
      simpa [h0] using hcont.tendsto (T x)
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ _ ⟨x, hx_mem, rfl⟩, ?_⟩
    filter_upwards [htend.eventually hx_ev] with y hy_S hy_aff
    have hyV : y - T x ∈ V := by
      dsimp only [V]
      rw [← vsub_eq_sub]
      exact AffineSubspace.vsub_mem_direction hy_aff (subset_affineSpan ℝ _ ⟨x, hx_mem, rfl⟩)
    have hmem_span : x + g (y - T x) ∈ affineSpan ℝ S := by
      simpa only [vadd_eq_add, add_comm x] using
        AffineSubspace.vadd_mem_of_mem_direction (hg_mem (y - T x))
          (subset_affineSpan ℝ S hx_mem)
    refine ⟨x + g (y - T x), hy_S hmem_span, ?_⟩
    rw [T.map_add, hTg hyV, add_sub_cancel]
  · intro z hz
    by_cases hzc : z = T c
    · exact ⟨c, hc, hzc.symm⟩
    have hv : z - T c ∈ (affineSpan ℝ (T '' S)).direction := by
      rw [direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hz)
        ⟨c, intrinsicInterior_subset hc, rfl⟩
    obtain ⟨ε, hε_mem, hε_pos⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hz hv).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
    replace hε_pos : 0 < ε := mem_Ioi.mp hε_pos
    obtain ⟨y, hyS, hy_eq⟩ := hε_mem
    have h1ε : 0 < 1 + ε := by positivity
    let x : E₁ := (ε / (1 + ε)) • c + (1 / (1 + ε)) • y
    refine ⟨x, ?_, ?_⟩
    · exact hS.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hc
        (subset_intrinsicClosure hyS) ⟨ε / (1 + ε), 1 / (1 + ε), by positivity, by positivity,
          by field_simp; ring, rfl⟩
    · have h1 : ε / (1 + ε) - (1 / (1 + ε)) * ε = 0 := by field_simp; ring
      have h2 : 1 / (1 + ε) + (1 / (1 + ε)) * ε = 1 := by field_simp
      rw [T.map_add, T.map_smul, T.map_smul, hy_eq]
      calc (ε / (1 + ε)) • T c + (1 / (1 + ε)) • (z + ε • (z - T c))
          = (ε / (1 + ε) - (1 / (1 + ε)) * ε) • T c +
              (1 / (1 + ε) + (1 / (1 + ε)) * ε) • z := by module
        _ = z := by rw [h1, h2, zero_smul, one_smul, zero_add]

end Rockafellar66AndRemark3

end StrictComplementarity

/-- **Drusvyatskiy–Lewis Remark A.1** (`eq:general-dual-sc`): for any dual optimal `(y★, Z★) ∈ Ω_D`,
the general dual strict complementarity condition `0 ∈ relint(b + A(N_{S^n_+}(Z★)))` holds if
and only if there exists `X★ ∈ Ω_P` satisfying `IsDualStrictComplementarityTuple A b C X★ w`. -/
theorem zero_mem_intrinsicInterior_dualSubdiff_iff_isDualStrictComplementarity
    {n F : Type*} [Fintype n] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C : Matrix.SymmFrobenius n}
    {w : WithLp 2 (F × Matrix.SymmFrobenius n)} (hsd : sdpStrongDuality A b C)
    (hw : w ∈ dualSolSet A b C) :
    (0 : F) ∈ intrinsicInterior ℝ
        (b +ᵥ ((A : Matrix.SymmFrobenius n →ₗ[ℝ] F) ''
          VariationalAnalysis.convexNormalCone (ProperCone.psdCone n : Set _) w.snd)) ↔
      ∃ X, IsDualStrictComplementarityTuple A b C X w := by
  have hZ : w.snd ∈ ProperCone.psdCone n := (mem_dualSolSet_iff_val.mp hw).1
  have hN_eq : VariationalAnalysis.convexNormalCone (ProperCone.psdCone n : Set _) w.snd =
      -(VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-w.snd)) := by
    rw [convexNormalCone_psdCone_eq hZ, convexNormalCone_polar_psdCone_eq hZ]
    ext S
    simp
  rw [intrinsicInterior_vadd,
    ← intrinsicInterior_linear_image (A : Matrix.SymmFrobenius n →ₗ[ℝ] F)
      (VariationalAnalysis.convex_convexNormalCone _ _),
    hN_eq, intrinsicInterior_neg, Set.mem_vadd_set]
  simp_rw [vadd_eq_add, Set.mem_image]
  refine ⟨?_, fun ⟨X, hX, _, hX_int⟩ ↦ ?_⟩
  · rintro ⟨y, ⟨Y, hY, rfl⟩, hb⟩
    rw [Set.mem_neg] at hY
    have hAX : A (-Y) = b := by
      have hb' : b + A Y = 0 := hb
      calc A (-Y) = -A Y := map_neg A Y
        _ = b := by rw [eq_neg_of_add_eq_zero_right hb', neg_neg]
    have hX_mem : -Y ∈ primalSolSet A b C := by
      rw [primalSolSet_eq_affine_inter_normalCone hsd hw]
      exact ⟨hAX, intrinsicInterior_subset hY⟩
    exact ⟨-Y, hX_mem, hw, hY⟩
  · refine ⟨-b, ⟨-X, ?_, ?_⟩, add_neg_cancel b⟩
    · simpa [Set.mem_neg] using hX_int
    · change (A : Matrix.SymmFrobenius n →ₗ[ℝ] F) (-X) = -b
      rw [map_neg]
      exact congrArg Neg.neg hX.1.2

end Papers.arxiv_2410_22683
