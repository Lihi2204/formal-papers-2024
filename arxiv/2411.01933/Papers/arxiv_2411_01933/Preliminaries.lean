/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Bracci, Eva A. Gallardo-Gutiérrez,
   "Invariant subspaces for finite index shifts in Hardy spaces", arXiv:2411.01933,
   https://arxiv.org/abs/2411.01933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization
public import PaperLib.Analysis.Complex.HardySpace.ModelSpace
public import PaperLib.Analysis.DeBrangesRovnyak.ExtremeSymbol
public import Mathlib.Analysis.Normed.Lp.PiLp

import PaperLib.Analysis.Complex.HardySpace.BlaschkeSubspace
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# Preliminaries on Finite Direct Sums of Hardy Spaces and Inner Functions

Ambient spaces, shift and multiplication operators, inner divisibility and greatest common
divisors, inner–outer factorization, and the preliminary lemmas (Lemmas 2.1 and 2.3) for
Bracci and Gallardo-Gutiérrez, *Invariant subspaces for finite index shifts in Hardy spaces*,
`arXiv:2411.01933` (Section 2).

## Main declarations

- `Papers.arxiv_2411_01933.HInfty`, `Papers.arxiv_2411_01933.HardySum`: canonical
  carriers $H^\infty(\mathbb{D})$ and $\mathbb{H} = \bigoplus_{j=1}^d H^2(\mathbb{D})$.
- `Papers.arxiv_2411_01933.shiftOp`, `Papers.arxiv_2411_01933.mulOp`,
  `Papers.arxiv_2411_01933.singleHardy`, `Papers.arxiv_2411_01933.eBasis`,
  `Papers.arxiv_2411_01933.IsShiftInvariant`, `Papers.arxiv_2411_01933.hInftySubmodule`.
- `Papers.arxiv_2411_01933.IsInvertibleInner`, `Papers.arxiv_2411_01933.InnerDivides`,
  `Papers.arxiv_2411_01933.IsInnerGcd`, `Papers.arxiv_2411_01933.innerGcd`,
  `Papers.arxiv_2411_01933.AreCoprimeInner`.
- `Papers.arxiv_2411_01933.IsInnerOuterFactorization`, `Papers.arxiv_2411_01933.innerPart`,
  `Papers.arxiv_2411_01933.outerPart`, `Papers.arxiv_2411_01933.outerPartHInfty`.
- `Papers.arxiv_2411_01933.exists_proper_inner_divisor` (Lemma 2.1).
- `Papers.arxiv_2411_01933.exists_seq_sum_mul_tendsto_gcd` (Lemma 2.3).
-/

public section
noncomputable section

namespace Papers.arxiv_2411_01933

open Complex DeBrangesRovnyak Filter MeasureTheory Metric Set Submodule TauCeti Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Ambient Hardy spaces and shift / multiplication operators -/

/-- The Banach algebra $H^\infty(\mathbb{D})$ of bounded holomorphic functions on the unit disc. -/
abbrev HInfty : Type := Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)

/-- The finite orthogonal direct sum $\mathbb{H} = \bigoplus_{j=1}^d H^2(\mathbb{D})$. -/
abbrev HardySum (d : ℕ) : Type := PiLp 2 (fun _ : Fin d ↦ TauCeti.HardySpace)

/-- Canonical embedding of $H^\infty(\mathbb{D})$ into $H^2(\mathbb{D})$ via $g \mapsto g \cdot 1$.
-/
def hInftyToHardy (g : HInfty) : TauCeti.HardySpace :=
  DeBrangesRovnyak.analyticToeplitz g (TauCeti.hardyBasis 0)

/-- Explicit definition of `hInftyToHardy`. -/
theorem hInftyToHardy_def (g : HInfty) :
    hInftyToHardy g = DeBrangesRovnyak.analyticToeplitz g (TauCeti.hardyBasis 0) := by rfl

@[simp] theorem hInftyToHardy_zero : hInftyToHardy 0 = 0 := by
  simp [hInftyToHardy_def]

@[simp] theorem hInftyToHardy_one : hInftyToHardy 1 = TauCeti.hardyBasis 0 := by
  simp [hInftyToHardy_def]

@[simp] theorem hInftyToHardy_add (a b : HInfty) :
    hInftyToHardy (a + b) = hInftyToHardy a + hInftyToHardy b := by
  simp [hInftyToHardy_def, analyticToeplitz_add]

@[simp] theorem hInftyToHardy_sub (a b : HInfty) :
    hInftyToHardy (a - b) = hInftyToHardy a - hInftyToHardy b := by
  simp [hInftyToHardy_def, analyticToeplitz_sub]

@[simp] theorem hInftyToHardy_smul (c : ℂ) (g : HInfty) :
    hInftyToHardy (c • g) = c • hInftyToHardy g := by
  simp [hInftyToHardy_def, analyticToeplitz_smul]

@[simp] theorem hInftyToHardy_mul (a b : HInfty) :
    hInftyToHardy (a * b) = DeBrangesRovnyak.analyticToeplitz a (hInftyToHardy b) := by
  simp [hInftyToHardy_def, analyticToeplitz_mul]

/-- Analytic Toeplitz operators commute with the Hardy shift $S_1$. -/
theorem analyticToeplitz_comm_hardyShift (g : HInfty) :
    DeBrangesRovnyak.analyticToeplitz g ∘L TauCeti.hardyShift =
      TauCeti.hardyShift ∘L DeBrangesRovnyak.analyticToeplitz g := by
  rw [← analyticToeplitz_hInftyCoord, ← analyticToeplitz_mul, ← analyticToeplitz_mul, mul_comm]

/-- The disk function of `hInftyToHardy g` agrees with `evalHInftyDisc g` on the unit disc. -/
@[simp] theorem diskFunction_hInftyToHardy (g : HInfty) {w : ℂ} (hw : ‖w‖ < 1) :
    (hInftyToHardy g).diskFunction w = Complex.evalHInftyDisc g w := by
  rw [hInftyToHardy_def, diskFunction_analyticToeplitz g _ hw,
    HardySpace.diskFunction_hardyBasis, pow_zero, mul_one]

/-- The embedding `hInftyToHardy : HInfty → HardySpace` is injective. -/
theorem hInftyToHardy_injective : Function.Injective hInftyToHardy := by
  intro a b hab
  have heq : Complex.hInftyBoundaryEquiv a = Complex.hInftyBoundaryEquiv b := by
    apply Subtype.ext
    exact eq_of_eqOn_diskFunction_toeplitz (Complex.hInftyBoundaryEquiv a).2
      (Complex.hInftyBoundaryEquiv b).2 fun w hw ↦ by
        have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        rw [Complex.diskFunction_toeplitz_hInftyBoundaryEquiv_zero a hw,
          Complex.diskFunction_toeplitz_hInftyBoundaryEquiv_zero b hw]
        have h1 : (hInftyToHardy a).diskFunction w = (hInftyToHardy b).diskFunction w := by rw [hab]
        rwa [diskFunction_hInftyToHardy a hw', diskFunction_hInftyToHardy b hw'] at h1
  exact Complex.hInftyBoundaryEquiv.injective heq

@[simp] theorem hInftyToHardy_eq_zero_iff {g : HInfty} : hInftyToHardy g = 0 ↔ g = 0 :=
  ⟨fun h ↦ hInftyToHardy_injective (h.trans hInftyToHardy_zero.symm), fun h ↦ by simp [h]⟩

/-- The $H^2$-norm of `hInftyToHardy g` is at most its $H^\infty$-norm. -/
theorem norm_hInftyToHardy_le (g : HInfty) : ‖hInftyToHardy g‖ ≤ ‖g‖ := by
  rw [hInftyToHardy_def]
  calc ‖DeBrangesRovnyak.analyticToeplitz g (TauCeti.hardyBasis 0)‖
      ≤ ‖DeBrangesRovnyak.analyticToeplitz g‖ * ‖TauCeti.hardyBasis 0‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖g‖ * 1 := by rw [norm_analyticToeplitz, TauCeti.hardyBasis.orthonormal.1 0]
    _ = ‖g‖ := mul_one _

/-- If $a \in H^\infty(\mathbb{D})$ is inner, then `analyticToeplitz a` is an isometry. -/
theorem isometry_analyticToeplitz_of_isInner {φ : HInfty} (hφ : Complex.IsInnerElement φ) :
    Isometry (DeBrangesRovnyak.analyticToeplitz φ) := by
  rw [analyticToeplitz_def]
  exact isometry_toeplitz_of_isInnerMultiplier
    (Complex.isInnerMultiplier_hInftyBoundaryEquiv_iff.mpr hφ)

/-- Norm preservation of `analyticToeplitz φ` for inner `φ`. -/
theorem norm_analyticToeplitz_apply_of_isInner {φ : HInfty} (hφ : Complex.IsInnerElement φ)
    (f : TauCeti.HardySpace) :
    ‖DeBrangesRovnyak.analyticToeplitz φ f‖ = ‖f‖ := by
  simpa using (isometry_analyticToeplitz_of_isInner hφ).norm_map_of_map_zero (map_zero _) f

/-- The shift operator $S : \mathbb{H} \to \mathbb{H}$, $(S F)_j = S_1(F_j)$. -/
def shiftOp (d : ℕ) : HardySum d →L[ℂ] HardySum d :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ WithLp.toLp 2 (fun j ↦ TauCeti.hardyShift (F.ofLp j))
      map_add' := fun F G ↦ by ext j; simp
      map_smul' := fun c F ↦ by ext j; simp }
    1 (fun F ↦ by
      rw [one_mul, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      refine le_of_eq (congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_))
      exact congrArg (· ^ 2) (norm_hardyShift_apply (F.ofLp j)))

/-- Explicit formula for `shiftOp`. -/
theorem shiftOp_def (d : ℕ) (F : HardySum d) :
    shiftOp d F = WithLp.toLp 2 (fun j ↦ TauCeti.hardyShift (F.ofLp j)) := by rfl

@[simp] theorem shiftOp_apply (d : ℕ) (F : HardySum d) (j : Fin d) :
    (shiftOp d F).ofLp j = TauCeti.hardyShift (F.ofLp j) := by rfl

@[simp] theorem shiftOp_pow_apply (d : ℕ) (n : ℕ) (F : HardySum d) (j : Fin d) :
    ((shiftOp d ^ n) F).ofLp j = (TauCeti.hardyShift ^ n) (F.ofLp j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, shiftOp_apply, ih, pow_succ', mul_apply_eq_comp]

/-- `shiftOp d` preserves norms on `HardySum d`. -/
theorem norm_shiftOp_apply (d : ℕ) (F : HardySum d) : ‖shiftOp d F‖ = ‖F‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦
    congrArg (· ^ 2) (norm_hardyShift_apply (F.ofLp j)))

/-- `shiftOp d` is an isometry on `HardySum d`. -/
theorem isometry_shiftOp (d : ℕ) : Isometry (shiftOp d) :=
  AddMonoidHomClass.isometry_of_norm (shiftOp d) (norm_shiftOp_apply d)

/-- The adjoint of `shiftOp d` acts coordinatewise as `TauCeti.hardyBackwardShift`. -/
@[simp] theorem adjoint_shiftOp_apply (d : ℕ) (F : HardySum d) (j : Fin d) :
    (ContinuousLinearMap.adjoint (shiftOp d) F).ofLp j = TauCeti.hardyBackwardShift (F.ofLp j) := by
  have h : ContinuousLinearMap.adjoint (shiftOp d) F =
      WithLp.toLp 2 (fun k ↦ TauCeti.hardyBackwardShift (F.ofLp k)) := by
    refine ext_inner_left ℂ fun G ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [shiftOp_apply, TauCeti.hardyBackwardShift_def, ContinuousLinearMap.adjoint_inner_right]
  rw [h]

/-- Coordinatewise multiplication $F \mapsto g F$ by $g \in H^\infty(\mathbb{D})$ on `HardySum d`.
-/
def mulOp (d : ℕ) (g : HInfty) : HardySum d →L[ℂ] HardySum d :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ WithLp.toLp 2 (fun j ↦ DeBrangesRovnyak.analyticToeplitz g (F.ofLp j))
      map_add' := fun F G ↦ by ext j; simp
      map_smul' := fun c F ↦ by ext j; simp }
    ‖g‖ (fun F ↦ by
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      calc √(∑ j : Fin d, ‖DeBrangesRovnyak.analyticToeplitz g (F.ofLp j)‖ ^ 2)
          ≤ √(∑ j : Fin d, (‖g‖ * ‖F.ofLp j‖) ^ 2) := by
            refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
            have hle : ‖DeBrangesRovnyak.analyticToeplitz g (F.ofLp j)‖ ≤ ‖g‖ * ‖F.ofLp j‖ := by
              rw [← norm_analyticToeplitz g]
              exact ContinuousLinearMap.le_opNorm _ _
            exact pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = √(‖g‖ ^ 2 * ∑ j : Fin d, ‖F.ofLp j‖ ^ 2) := by
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ‖g‖ * √(∑ j : Fin d, ‖F.ofLp j‖ ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)])

/-- Explicit formula for `mulOp`. -/
theorem mulOp_def (d : ℕ) (g : HInfty) (F : HardySum d) :
    mulOp d g F = WithLp.toLp 2 (fun j ↦ DeBrangesRovnyak.analyticToeplitz g (F.ofLp j)) := by rfl

@[simp] theorem mulOp_apply (d : ℕ) (g : HInfty) (F : HardySum d) (j : Fin d) :
    (mulOp d g F).ofLp j = DeBrangesRovnyak.analyticToeplitz g (F.ofLp j) := by rfl

@[simp] theorem mulOp_zero (d : ℕ) : mulOp d 0 = 0 := by
  ext F j; simp

@[simp] theorem mulOp_one (d : ℕ) : mulOp d 1 = 1 := by
  ext F j; simp

@[simp] theorem mulOp_add (d : ℕ) (a b : HInfty) : mulOp d (a + b) = mulOp d a + mulOp d b := by
  ext F j; simp [analyticToeplitz_add]

@[simp] theorem mulOp_sub (d : ℕ) (a b : HInfty) : mulOp d (a - b) = mulOp d a - mulOp d b := by
  ext F j; simp [analyticToeplitz_sub]

@[simp] theorem mulOp_smul (d : ℕ) (c : ℂ) (g : HInfty) :
    mulOp d (c • g) = c • mulOp d g := by
  ext F j; simp [analyticToeplitz_smul]

@[simp] theorem mulOp_mul (d : ℕ) (a b : HInfty) :
    mulOp d (a * b) = mulOp d a ∘L mulOp d b := by
  ext F j; simp [analyticToeplitz_mul]

/-- Multiplication by $g \in H^\infty(\mathbb{D})$ commutes with `shiftOp d`. -/
theorem mulOp_comp_shiftOp (d : ℕ) (g : HInfty) :
    mulOp d g ∘L shiftOp d = shiftOp d ∘L mulOp d g := by
  refine ContinuousLinearMap.ext fun F ↦ WithLp.ofLp_injective 2 (funext fun j ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, mulOp_apply, shiftOp_apply]
  exact congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T (F.ofLp j))
    (analyticToeplitz_comm_hardyShift g)

/-- Operator norm bound `‖mulOp d g‖ ≤ ‖g‖`. -/
theorem norm_mulOp_le (d : ℕ) (g : HInfty) : ‖mulOp d g‖ ≤ ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun F ↦ ?_
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  calc √(∑ j : Fin d, ‖DeBrangesRovnyak.analyticToeplitz g (F.ofLp j)‖ ^ 2)
      ≤ √(∑ j : Fin d, (‖g‖ * ‖F.ofLp j‖) ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
        have hle : ‖DeBrangesRovnyak.analyticToeplitz g (F.ofLp j)‖ ≤ ‖g‖ * ‖F.ofLp j‖ := by
          rw [← norm_analyticToeplitz g]; exact ContinuousLinearMap.le_opNorm _ _
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = √(‖g‖ ^ 2 * ∑ j : Fin d, ‖F.ofLp j‖ ^ 2) := by
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ‖g‖ * √(∑ j : Fin d, ‖F.ofLp j‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- For inner $\phi$, `mulOp d φ` is an isometry on `HardySum d`. -/
theorem isometry_mulOp_of_isInner (d : ℕ) {φ : HInfty} (hφ : Complex.IsInnerElement φ) :
    Isometry (mulOp d φ) := by
  refine AddMonoidHomClass.isometry_of_norm (mulOp d φ) fun F ↦ ?_
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by
    simp [norm_analyticToeplitz_apply_of_isInner hφ])

/-- If $\phi$ is inner and $V \subseteq \mathbb{H}$ is closed, then $\phi V$ is closed. -/
theorem isClosed_map_mulOp_of_isInner {d : ℕ} {φ : HInfty} (hφ : Complex.IsInnerElement φ)
    {V : Submodule ℂ (HardySum d)} (hV : IsClosed (V : Set (HardySum d))) :
    IsClosed ((V.map (mulOp d φ).toLinearMap : Submodule ℂ (HardySum d)) : Set (HardySum d)) :=
  (isometry_mulOp_of_isInner d hφ).isClosedEmbedding.isClosedMap _ hV

/-- Inclusion of the $j$-th copy of $H^2(\mathbb{D})$ into $\mathbb{H}$, i.e.,
$f \mapsto f \e_j$. -/
def singleHardy (d : ℕ) (j : Fin d) : TauCeti.HardySpace →L[ℂ] HardySum d :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ WithLp.toLp 2 (fun k ↦ if k = j then f else 0)
      map_add' := fun f g ↦ by ext k; by_cases hk : k = j <;> simp [hk]
      map_smul' := fun c f ↦ by ext k; by_cases hk : k = j <;> simp [hk] }
    1 (fun f ↦ by
      rw [one_mul, PiLp.norm_eq_of_L2]
      have hsum : (∑ k : Fin d, ‖(if k = j then f else (0 : HardySpace))‖ ^ 2) = ‖f‖ ^ 2 := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      change √(∑ k : Fin d, ‖(if k = j then f else (0 : HardySpace))‖ ^ 2) ≤ ‖f‖
      rw [hsum, Real.sqrt_sq (norm_nonneg f)])

/-- Explicit formula for `singleHardy`. -/
theorem singleHardy_def (d : ℕ) (j : Fin d) (f : TauCeti.HardySpace) :
    singleHardy d j f = WithLp.toLp 2 (fun k ↦ if k = j then f else 0) := by rfl

@[simp] theorem singleHardy_apply (d : ℕ) (j k : Fin d) (f : TauCeti.HardySpace) :
    (singleHardy d j f).ofLp k = if k = j then f else 0 := by rfl

/-- `singleHardy d j` is an isometry. -/
theorem isometry_singleHardy (d : ℕ) (j : Fin d) : Isometry (singleHardy d j) := by
  refine AddMonoidHomClass.isometry_of_norm (singleHardy d j) fun f ↦ ?_
  rw [PiLp.norm_eq_of_L2]
  have hsum : (∑ k : Fin d, ‖(singleHardy d j f).ofLp k‖ ^ 2) = ‖f‖ ^ 2 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hsum, Real.sqrt_sq (norm_nonneg f)]

/-- Every $F \in \mathbb{H}$ decomposes as $\sum_{j=1}^d F_j \e_j$. -/
theorem sum_singleHardy {d : ℕ} (F : HardySum d) :
    ∑ j : Fin d, singleHardy d j (F.ofLp j) = F := by
  ext k
  simp [WithLp.ofLp_sum]

@[simp] theorem mulOp_singleHardy (d : ℕ) (g : HInfty) (j : Fin d) (f : TauCeti.HardySpace) :
    mulOp d g (singleHardy d j f) = singleHardy d j (DeBrangesRovnyak.analyticToeplitz g f) := by
  ext k; by_cases hk : k = j <;> simp [hk]

@[simp] theorem shiftOp_singleHardy (d : ℕ) (j : Fin d) (f : TauCeti.HardySpace) :
    shiftOp d (singleHardy d j f) = singleHardy d j (TauCeti.hardyShift f) := by
  ext k; by_cases hk : k = j <;> simp [hk]

/-- The $j$-th standard unit vector $\e_j = (0, \dots, 1, \dots, 0) \in \mathbb{H}$. -/
def eBasis (d : ℕ) (j : Fin d) : HardySum d :=
  singleHardy d j (TauCeti.hardyBasis 0)

/-- Explicit formula for `eBasis`. -/
theorem eBasis_def (d : ℕ) (j : Fin d) :
    eBasis d j = singleHardy d j (TauCeti.hardyBasis 0) := by rfl

@[simp] theorem eBasis_apply (d : ℕ) (j k : Fin d) :
    (eBasis d j).ofLp k = if k = j then TauCeti.hardyBasis 0 else 0 := by
  simp [eBasis_def]

@[simp] theorem mulOp_eBasis (d : ℕ) (g : HInfty) (j : Fin d) :
    mulOp d g (eBasis d j) = singleHardy d j (hInftyToHardy g) := by
  simp [eBasis_def, hInftyToHardy_def]

/-- A closed subspace $M \subseteq \mathbb{H}$ is $S$-invariant if $S(M) \subseteq M$. -/
def IsShiftInvariant {d : ℕ} (M : Submodule ℂ (HardySum d)) : Prop :=
  IsClosed (M : Set (HardySum d)) ∧ ∀ F ∈ M, shiftOp d F ∈ M

/-- Explicit propositional formula for `IsShiftInvariant`. -/
theorem isShiftInvariant_def {d : ℕ} (M : Submodule ℂ (HardySum d)) :
    IsShiftInvariant M = (IsClosed (M : Set (HardySum d)) ∧ ∀ F ∈ M, shiftOp d F ∈ M) := by rfl

@[simp] theorem isShiftInvariant_iff {d : ℕ} {M : Submodule ℂ (HardySum d)} :
    IsShiftInvariant M ↔ IsClosed (M : Set (HardySum d)) ∧ ∀ F ∈ M, shiftOp d F ∈ M := by rfl

/-- If $M$ is closed and $S$-invariant and $\phi$ is inner, then $\phi M$ is closed and
$S$-invariant. -/
theorem IsShiftInvariant.map_mulOp_of_isInner {d : ℕ} {M : Submodule ℂ (HardySum d)}
    (hM : IsShiftInvariant M) {φ : HInfty} (hφ : Complex.IsInnerElement φ) :
    IsShiftInvariant (M.map (mulOp d φ).toLinearMap) := by
  refine ⟨isClosed_map_mulOp_of_isInner hφ hM.1, ?_⟩
  rintro _ ⟨F, hFM, rfl⟩
  refine ⟨shiftOp d F, hM.2 F hFM, ?_⟩
  exact congrArg (fun T : HardySum d →L[ℂ] HardySum d ↦ T F) (mulOp_comp_shiftOp d φ)

/-- The subspace $\mathbb{H}_\infty \subseteq \mathbb{H}$ of tuples with $H^\infty(\mathbb{D})$
entries. -/
def hInftySubmodule (d : ℕ) : Submodule ℂ (HardySum d) where
  carrier := {F : HardySum d | ∀ j : Fin d, ∃ g : HInfty, F.ofLp j = hInftyToHardy g}
  add_mem' := by
    rintro F G hF hG j
    obtain ⟨a, ha⟩ := hF j
    obtain ⟨b, hb⟩ := hG j
    exact ⟨a + b, by simp [ha, hb]⟩
  zero_mem' := fun _ ↦ ⟨0, by simp⟩
  smul_mem' := by
    rintro c F hF j
    obtain ⟨a, ha⟩ := hF j
    exact ⟨c • a, by simp [ha]⟩

/-- Membership characterization of `hInftySubmodule`. -/
@[simp] theorem mem_hInftySubmodule_iff {d : ℕ} {F : HardySum d} :
    F ∈ hInftySubmodule d ↔ ∀ j : Fin d, ∃ g : HInfty, F.ofLp j = hInftyToHardy g := by rfl

/-! ### 2. Inner functions, divisibility, greatest common divisors, and Beurling's theorem -/

/-- The subspace $\varphi H^2(\mathbb{D}) = \mathrm{ran}(T_\varphi) \subseteq H^2(\mathbb{D})$. -/
def innerRange (φ : HInfty) : Submodule ℂ TauCeti.HardySpace :=
  LinearMap.range (DeBrangesRovnyak.analyticToeplitz φ).toLinearMap

/-- Explicit formula for `innerRange`. -/
theorem innerRange_def (φ : HInfty) :
    innerRange φ = LinearMap.range (DeBrangesRovnyak.analyticToeplitz φ).toLinearMap := by rfl

@[simp] theorem mem_innerRange_iff {φ : HInfty} {f : TauCeti.HardySpace} :
    f ∈ innerRange φ ↔ ∃ h : TauCeti.HardySpace, DeBrangesRovnyak.analyticToeplitz φ h = f := by
  rfl

/-- For inner $\varphi$, $\varphi H^2(\mathbb{D})$ is closed in $H^2(\mathbb{D})$. -/
theorem isClosed_innerRange {φ : HInfty} (hφ : Complex.IsInnerElement φ) :
    IsClosed (innerRange φ : Set TauCeti.HardySpace) := by
  rw [innerRange_def, analyticToeplitz_def]
  exact isClosed_range_toeplitz_of_isInnerMultiplier
    (Complex.isInnerMultiplier_hInftyBoundaryEquiv_iff.mpr hφ)

/-- For every $\varphi \in H^\infty(\mathbb{D})$, $\varphi H^2(\mathbb{D})$ is $S_1$-invariant. -/
theorem hardyShift_mem_innerRange (φ : HInfty) {f : TauCeti.HardySpace} (hf : f ∈ innerRange φ) :
    TauCeti.hardyShift f ∈ innerRange φ := by
  rw [mem_innerRange_iff] at hf ⊢
  rcases hf with ⟨h, rfl⟩
  refine ⟨TauCeti.hardyShift h, ?_⟩
  exact congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T h) (analyticToeplitz_comm_hardyShift φ)

/-- Beurling's theorem stated on `HInfty`: every nonzero closed $S_1$-invariant subspace of
$H^2(\mathbb{D})$ has the form $\varphi H^2(\mathbb{D})$ for an inner function $\varphi$. -/
theorem exists_isInner_innerRange_eq (M : Submodule ℂ TauCeti.HardySpace) (hM_ne : M ≠ ⊥)
    (hM_closed : IsClosed (M : Set TauCeti.HardySpace))
    (hM_inv : ∀ f ∈ M, TauCeti.hardyShift f ∈ M) :
    ∃ φ : HInfty, Complex.IsInnerElement φ ∧ innerRange φ = M := by
  obtain ⟨θ, hθ_in, hθ_eq⟩ := exists_isInnerMultiplier_range_eq_of_hardyShift_invariant
    M hM_ne hM_closed hM_inv
  let φ : HInfty := Complex.hInftyBoundaryEquiv.symm ⟨θ, hθ_in.mem_hardyMultiplierAlgebra⟩
  have hφ_eq : (Complex.hInftyBoundaryEquiv φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) = θ := by
    simp [φ]
  refine ⟨φ, Complex.isInnerMultiplier_hInftyBoundaryEquiv_iff.mp (hφ_eq.symm ▸ hθ_in), ?_⟩
  rw [innerRange_def, analyticToeplitz_def, hφ_eq]
  exact hθ_eq

/-- An inner function is *invertible* (or *constant*) if it equals a unimodular constant. -/
def IsInvertibleInner (φ : HInfty) : Prop :=
  ∃ u : Circle, φ = (u : ℂ) • 1

/-- Explicit formula for `IsInvertibleInner`. -/
theorem isInvertibleInner_def (φ : HInfty) :
    IsInvertibleInner φ = ∃ u : Circle, φ = (u : ℂ) • 1 := by rfl

@[simp] theorem isInvertibleInner_iff {φ : HInfty} :
    IsInvertibleInner φ ↔ ∃ u : Circle, φ = (u : ℂ) • 1 := by rfl

/-- Every unimodular constant is an inner function. -/
theorem IsInvertibleInner.isInnerElement {φ : HInfty} (hφ : IsInvertibleInner φ) :
    Complex.IsInnerElement φ := by
  rcases hφ with ⟨u, rfl⟩
  rw [← Complex.isInnerMultiplier_hInftyBoundaryEquiv_iff, map_smul, map_one]
  exact isInnerMultiplier_one.smul_circle u

/-- `1 : HInfty` is an invertible inner function. -/
theorem isInvertibleInner_one : IsInvertibleInner (1 : HInfty) :=
  ⟨1, by simp⟩

/-- `1 : HInfty` is an inner function. -/
theorem isInnerElement_one : Complex.IsInnerElement (1 : HInfty) :=
  isInvertibleInner_one.isInnerElement

/-- Product of two inner functions is inner. -/
theorem isInnerElement_mul {φ ψ : HInfty} (hφ : Complex.IsInnerElement φ)
    (hψ : Complex.IsInnerElement ψ) : Complex.IsInnerElement (φ * ψ) := by
  rw [← Complex.isInnerMultiplier_hInftyBoundaryEquiv_iff, map_mul]
  exact (Complex.isInnerMultiplier_hInftyBoundaryEquiv_iff.mpr hφ).mul
    (Complex.isInnerMultiplier_hInftyBoundaryEquiv_iff.mpr hψ)

/-- Inner divisibility: $\varphi$ divides $\psi$ if both are inner and $\psi = \varphi u$ for an
inner function $u$. -/
def InnerDivides (φ ψ : HInfty) : Prop :=
  Complex.IsInnerElement φ ∧ Complex.IsInnerElement ψ ∧
    ∃ u : HInfty, Complex.IsInnerElement u ∧ ψ = φ * u

/-- Explicit formula for `InnerDivides`. -/
theorem innerDivides_def (φ ψ : HInfty) :
    InnerDivides φ ψ = (Complex.IsInnerElement φ ∧ Complex.IsInnerElement ψ ∧
      ∃ u : HInfty, Complex.IsInnerElement u ∧ ψ = φ * u) := by rfl

@[simp] theorem innerDivides_iff {φ ψ : HInfty} :
    InnerDivides φ ψ ↔ Complex.IsInnerElement φ ∧ Complex.IsInnerElement ψ ∧
      ∃ u : HInfty, Complex.IsInnerElement u ∧ ψ = φ * u := by rfl

theorem InnerDivides.refl {φ : HInfty} (hφ : Complex.IsInnerElement φ) : InnerDivides φ φ :=
  ⟨hφ, hφ, 1, isInnerElement_one, (mul_one φ).symm⟩

theorem InnerDivides.trans {φ ψ θ : HInfty} (h₁ : InnerDivides φ ψ) (h₂ : InnerDivides ψ θ) :
    InnerDivides φ θ := by
  rcases h₁ with ⟨hφ, _, u, hu, rfl⟩
  rcases h₂ with ⟨_, hθ, v, hv, rfl⟩
  exact ⟨hφ, hθ, u * v, isInnerElement_mul hu hv, mul_assoc φ u v⟩

theorem InnerDivides.one_left {φ : HInfty} (hφ : Complex.IsInnerElement φ) :
    InnerDivides 1 φ :=
  ⟨isInnerElement_one, hφ, φ, hφ, (one_mul φ).symm⟩

private lemma exists_hInfty_eq_mul_of_mem_innerRange_inner {φ ψ : HInfty}
    (hφ : Complex.IsInnerElement φ) (hψ : Complex.IsInnerElement ψ)
    (hmem : hInftyToHardy ψ ∈ innerRange φ) :
    ∃ u : HInfty, Complex.IsInnerElement u ∧ ψ = φ * u := by
  rw [mem_innerRange_iff] at hmem
  rcases hmem with ⟨h, hh⟩
  have hφm := Complex.isInnerMultiplier_hInftyBoundaryEquiv_iff.mpr hφ
  have hψm := Complex.isInnerMultiplier_hInftyBoundaryEquiv_iff.mpr hψ
  let μT := AddCircle.haarAddCircle (T := 1)
  have hae_eq : (fun t ↦ (Complex.hInftyBoundaryEquiv φ : Lp ℂ ∞ μT) t *
      (h : Lp ℂ 2 μT) t) =ᵐ[μT] (Complex.hInftyBoundaryEquiv ψ : Lp ℂ ∞ μT) := by
    have h1 : ((DeBrangesRovnyak.analyticToeplitz φ h : HardySpace) : Lp ℂ 2 μT) =ᵐ[μT]
        ((hInftyToHardy ψ : HardySpace) : Lp ℂ 2 μT) := by rw [hh]
    have h2 : ((DeBrangesRovnyak.analyticToeplitz φ h : HardySpace) : Lp ℂ 2 μT) =ᵐ[μT]
        fun t ↦ (Complex.hInftyBoundaryEquiv φ : Lp ℂ ∞ μT) t * (h : Lp ℂ 2 μT) t := by
      rw [analyticToeplitz_def,
        coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hφm.mem_hardyMultiplierAlgebra]
      exact Lp.multiplicationOperator_ae _ _
    have h3 : ((hInftyToHardy ψ : HardySpace) : Lp ℂ 2 μT) =ᵐ[μT]
        (Complex.hInftyBoundaryEquiv ψ : Lp ℂ ∞ μT) := by
      rw [hInftyToHardy_def, analyticToeplitz_def,
        coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hψm.mem_hardyMultiplierAlgebra]
      filter_upwards [Lp.multiplicationOperator_ae _
          ((TauCeti.hardyBasis 0 : HardySpace) : Lp ℂ 2 μT),
        coeFn_fourierLp (T := 1) 2 0] with t ht h0
      rw [ht, coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero,
        smul_eq_mul, mul_one]
    exact h2.symm.trans (h1.trans h3)
  have hae_norm : ∀ᵐ t ∂μT, ‖(h : Lp ℂ 2 μT) t‖ = 1 := by
    filter_upwards [hae_eq, hφm.ae_norm_eq_one, hψm.ae_norm_eq_one] with t ht hφt hψt
    have := congrArg norm ht
    simp only [norm_mul, hφt, one_mul, hψt] at this
    exact this
  have hmemLp : MemLp (h : Lp ℂ 2 μT) ∞ μT :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 (hae_norm.mono fun _ ht ↦ ht.le)
  let uLinf : Lp ℂ ∞ μT := hmemLp.toLp (h : Lp ℂ 2 μT)
  have hu_ae : (uLinf : UnitAddCircle → ℂ) =ᵐ[μT] (h : Lp ℂ 2 μT) := hmemLp.coeFn_toLp
  have hu_alg : uLinf ∈ TauCeti.hardyMultiplierAlgebra := by
    rw [mem_hardyMultiplierAlgebra_iff]
    intro k hk
    have hfc : fourierCoeff (uLinf : UnitAddCircle → ℂ) k =
        fourierCoeff ((h : Lp ℂ 2 μT) : UnitAddCircle → ℂ) k :=
      congrFun (fourierCoeff_congr_ae hu_ae) k
    rw [hfc]
    exact HardySpace.fourierCoeff_eq_zero h hk
  have hu_inner : TauCeti.IsInnerMultiplier uLinf :=
    isInnerMultiplier_iff.mpr ⟨hu_alg, by
      filter_upwards [hu_ae, hae_norm] with t ht h1; rw [ht, h1]⟩
  let u : HInfty := Complex.hInftyBoundaryEquiv.symm ⟨uLinf, hu_alg⟩
  have hu_eq : (Complex.hInftyBoundaryEquiv u : Lp ℂ ∞ μT) = uLinf := by simp [u]
  refine ⟨u, Complex.isInnerMultiplier_hInftyBoundaryEquiv_iff.mp (hu_eq.symm ▸ hu_inner), ?_⟩
  apply Complex.hInftyBoundaryEquiv.injective
  apply Subtype.ext
  rw [map_mul]
  change (Complex.hInftyBoundaryEquiv ψ : Lp ℂ ∞ μT) =
    (Complex.hInftyBoundaryEquiv φ : Lp ℂ ∞ μT) * (Complex.hInftyBoundaryEquiv u : Lp ℂ ∞ μT)
  rw [hu_eq]
  apply Lp.ext
  filter_upwards [hae_eq, hu_ae, Lp.coeFn_mul (Complex.hInftyBoundaryEquiv φ : Lp ℂ ∞ μT) uLinf]
    with t ht hu hmul
  rw [hmul, Pi.mul_apply, hu, ht]

/-- For inner $\varphi, \psi$, $\varphi$ divides $\psi$ iff $\psi H^2(\mathbb{D}) \subseteq
\varphi H^2(\mathbb{D})$. -/
theorem innerDivides_iff_innerRange_le {φ ψ : HInfty} (hφ : Complex.IsInnerElement φ)
    (hψ : Complex.IsInnerElement ψ) :
    InnerDivides φ ψ ↔ innerRange ψ ≤ innerRange φ := by
  constructor
  · rintro ⟨_, _, u, _, rfl⟩ g hg
    rw [mem_innerRange_iff] at hg ⊢
    rcases hg with ⟨f, rfl⟩
    exact ⟨DeBrangesRovnyak.analyticToeplitz u f, by
      rw [analyticToeplitz_mul, ContinuousLinearMap.comp_apply]⟩
  · intro hle
    have hmem : hInftyToHardy ψ ∈ innerRange φ := hle ⟨TauCeti.hardyBasis 0, rfl⟩
    exact ⟨hφ, hψ, exists_hInfty_eq_mul_of_mem_innerRange_inner hφ hψ hmem⟩

/-- For inner $\varphi, \psi$, $\varphi$ divides $\psi$ iff $\psi \cdot 1 \in \varphi H^2$. -/
theorem innerDivides_iff_mem_innerRange {φ ψ : HInfty} (hφ : Complex.IsInnerElement φ)
    (hψ : Complex.IsInnerElement ψ) :
    InnerDivides φ ψ ↔ hInftyToHardy ψ ∈ innerRange φ := by
  constructor
  · intro h; exact (innerDivides_iff_innerRange_le hφ hψ).mp h ⟨TauCeti.hardyBasis 0, rfl⟩
  · intro hmem; exact ⟨hφ, hψ, exists_hInfty_eq_mul_of_mem_innerRange_inner hφ hψ hmem⟩

/-- An inner function $\varphi$ is invertible iff $\varphi H^2(\mathbb{D}) = H^2(\mathbb{D})$. -/
theorem isInvertibleInner_iff_innerRange_eq_top {φ : HInfty} (hφ : Complex.IsInnerElement φ) :
    IsInvertibleInner φ ↔ innerRange φ = ⊤ := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [eq_top_iff]
    intro f _
    rw [mem_innerRange_iff]
    refine ⟨((u⁻¹ : Circle) : ℂ) • f, ?_⟩
    rw [analyticToeplitz_smul, analyticToeplitz_one]
    simp [smul_smul, Circle.coe_inv]
  · intro htop
    have hdvd : InnerDivides φ 1 :=
      (innerDivides_iff_innerRange_le hφ isInnerElement_one).mpr (htop ▸ le_top)
    rcases hdvd with ⟨_, _, u, hu, h1⟩
    have hnorm0 : ‖(hInftyToHardy φ).diskFunction 0‖ = 1 := by
      have hmul0 : Complex.evalHInftyDisc φ 0 * Complex.evalHInftyDisc u 0 = 1 := by
        rw [← Complex.evalHInftyDisc_mul_of_mem φ u (mem_ball_self zero_lt_one), ← h1,
          Complex.evalHInftyDisc_one_of_mem (mem_ball_self zero_lt_one)]
      have hφ_le : ‖Complex.evalHInftyDisc φ 0‖ ≤ 1 :=
        (Complex.norm_evalHInftyDisc_le φ 0).trans hφ.1
      have hu_le : ‖Complex.evalHInftyDisc u 0‖ ≤ 1 :=
        (Complex.norm_evalHInftyDisc_le u 0).trans hu.1
      have hprod : ‖Complex.evalHInftyDisc φ 0‖ * ‖Complex.evalHInftyDisc u 0‖ = 1 := by
        rw [← norm_mul, hmul0, norm_one]
      rw [diskFunction_hInftyToHardy φ (by simp)]
      nlinarith [norm_nonneg (Complex.evalHInftyDisc φ 0), norm_nonneg (Complex.evalHInftyDisc u 0)]
    let c : ℂ := (hInftyToHardy φ).diskFunction 0
    have hc_norm : ‖c‖ = 1 := hnorm0
    let uc : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hc_norm⟩
    refine ⟨uc, hInftyToHardy_injective ?_⟩
    rw [hInftyToHardy_smul, hInftyToHardy_one]
    have hnorm_eq : ‖hInftyToHardy φ‖ = 1 := by
      rw [hInftyToHardy_def, norm_analyticToeplitz_apply_of_isInner hφ,
        TauCeti.hardyBasis.orthonormal.1 0]
    have hinner : ⟪TauCeti.hardyBasis 0, hInftyToHardy φ⟫_ℂ = c := by
      have hr : TauCeti.hardyBasis.repr (hInftyToHardy φ) 0 = c := by
        rw [TauCeti.hardyBasis_repr, Nat.cast_zero, ← HardySpace.diskFunction_apply_zero]
      simpa [TauCeti.hardyBasis.repr_apply_apply] using hr
    have hinner' : ⟪hInftyToHardy φ, TauCeti.hardyBasis 0⟫_ℂ = starRingEnd ℂ c := by
      rw [← inner_conj_symm, hinner]
    have hsm : ⟪hInftyToHardy φ, c • TauCeti.hardyBasis 0⟫_ℂ = c * starRingEnd ℂ c := by
      rw [inner_smul_right, hinner']
    have hsub : ‖hInftyToHardy φ - c • TauCeti.hardyBasis 0‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), hnorm_eq, norm_smul, hc_norm,
        TauCeti.hardyBasis.orthonormal.1 0, mul_one, one_pow, hsm]
      have hre : RCLike.re (c * starRingEnd ℂ c) = 1 := by
        rw [Complex.mul_conj', hc_norm]; simp
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))

/-- Mutual inner divisibility means equality up to a unimodular constant. -/
theorem innerDivides_antisymm_iff {φ ψ : HInfty} (hφ : Complex.IsInnerElement φ)
    (hψ : Complex.IsInnerElement ψ) :
    (InnerDivides φ ψ ∧ InnerDivides ψ φ) ↔ ∃ u : Circle, ψ = (u : ℂ) • φ := by
  constructor
  · rintro ⟨⟨_, _, u, hu, hψu⟩, ⟨_, _, v, hv, hφv⟩⟩
    have huv : u * v = 1 := by
      have h1 : DeBrangesRovnyak.analyticToeplitz φ (hInftyToHardy (u * v)) =
          DeBrangesRovnyak.analyticToeplitz φ (hInftyToHardy 1) := by
        rw [← hInftyToHardy_mul, ← hInftyToHardy_mul, ← mul_assoc, ← hψu, ← hφv, mul_one]
      exact hInftyToHardy_injective ((isometry_analyticToeplitz_of_isInner hφ).injective h1)
    have h1_top : innerRange (1 : HInfty) = ⊤ :=
      (isInvertibleInner_iff_innerRange_eq_top isInnerElement_one).mp isInvertibleInner_one
    have hu_le : innerRange (1 : HInfty) ≤ innerRange u :=
      (innerDivides_iff_innerRange_le hu isInnerElement_one).mp
        ⟨hu, isInnerElement_one, v, hv, huv.symm⟩
    have hu_inv : IsInvertibleInner u :=
      (isInvertibleInner_iff_innerRange_eq_top hu).mpr (top_le_iff.mp (h1_top ▸ hu_le))
    rcases hu_inv with ⟨c, rfl⟩
    exact ⟨c, by rw [hψu, mul_smul_comm, mul_one]⟩
  · rintro ⟨u, rfl⟩
    refine ⟨⟨hφ, hψ, (u : ℂ) • 1, ⟨u, rfl⟩ |> IsInvertibleInner.isInnerElement, by simp⟩,
      ⟨hψ, hφ, ((u⁻¹ : Circle) : ℂ) • 1, ⟨u⁻¹, rfl⟩ |> IsInvertibleInner.isInnerElement, ?_⟩⟩
    rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, Circle.coe_inv,
      mul_inv_cancel₀ (Circle.coe_ne_zero u), one_smul]

/-- An inner function $\varphi$ is a *greatest common divisor* of a family $\{\varphi_i\}$ if
$\varphi$ divides every $\varphi_i$ and every common inner divisor divides $\varphi$. -/
def IsInnerGcd {ι : Type*} (φs : ι → HInfty) (φ : HInfty) : Prop :=
  Complex.IsInnerElement φ ∧ (∀ i, InnerDivides φ (φs i)) ∧
    ∀ ψ : HInfty, (∀ i, InnerDivides ψ (φs i)) → InnerDivides ψ φ

/-- Explicit formula for `IsInnerGcd`. -/
theorem isInnerGcd_def {ι : Type*} (φs : ι → HInfty) (φ : HInfty) :
    IsInnerGcd φs φ = (Complex.IsInnerElement φ ∧ (∀ i, InnerDivides φ (φs i)) ∧
      ∀ ψ : HInfty, (∀ i, InnerDivides ψ (φs i)) → InnerDivides ψ φ) := by rfl

@[simp] theorem isInnerGcd_iff {ι : Type*} {φs : ι → HInfty} {φ : HInfty} :
    IsInnerGcd φs φ ↔ Complex.IsInnerElement φ ∧ (∀ i, InnerDivides φ (φs i)) ∧
      ∀ ψ : HInfty, (∀ i, InnerDivides ψ (φs i)) → InnerDivides ψ φ := by rfl

/-- Every nonempty family of inner functions admits an inner greatest common divisor (unique up to
a unimodular constant), constructed via Beurling's theorem. -/
theorem exists_isInnerGcd {ι : Type*} [Nonempty ι] {φs : ι → HInfty}
    (hφs : ∀ i, Complex.IsInnerElement (φs i)) :
    ∃ φ : HInfty, IsInnerGcd φs φ := by
  let M : Submodule ℂ TauCeti.HardySpace := (⨆ i : ι, innerRange (φs i)).topologicalClosure
  have hM_ne : M ≠ ⊥ := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    intro hbot
    have hmem : hInftyToHardy (φs i₀) ∈ M :=
      Submodule.le_topologicalClosure _ (le_iSup (fun i ↦ innerRange (φs i)) i₀
        ⟨TauCeti.hardyBasis 0, rfl⟩)
    rw [hbot, Submodule.mem_bot] at hmem
    have hnorm := norm_analyticToeplitz_apply_of_isInner (hφs i₀) (TauCeti.hardyBasis 0)
    rw [← hInftyToHardy_def, hmem, norm_zero, TauCeti.hardyBasis.orthonormal.1 0] at hnorm
    exact zero_ne_one hnorm
  have hM_inv : ∀ f ∈ M, TauCeti.hardyShift f ∈ M := by
    have hle : M ≤ M.comap TauCeti.hardyShift.toLinearMap :=
      Submodule.topologicalClosure_minimal _
        (iSup_le fun i ↦ fun f hf ↦ Submodule.le_topologicalClosure _
          (le_iSup (fun j ↦ innerRange (φs j)) i (hardyShift_mem_innerRange (φs i) hf)))
        ((Submodule.isClosed_topologicalClosure _).preimage TauCeti.hardyShift.continuous)
    exact fun f hf ↦ hle hf
  obtain ⟨φ, hφ_in, hφ_eq⟩ := exists_isInner_innerRange_eq M hM_ne
    (Submodule.isClosed_topologicalClosure _) hM_inv
  refine ⟨φ, hφ_in, fun i ↦ ?_, fun ψ hψ ↦ ?_⟩
  · rw [innerDivides_iff_innerRange_le hφ_in (hφs i), hφ_eq]
    exact (le_iSup (fun j ↦ innerRange (φs j)) i).trans (Submodule.le_topologicalClosure _)
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hψ_in : Complex.IsInnerElement ψ := (hψ i₀).1
    rw [innerDivides_iff_innerRange_le hψ_in hφ_in, hφ_eq]
    exact Submodule.topologicalClosure_minimal _
      (iSup_le fun i ↦ (innerDivides_iff_innerRange_le hψ_in (hφs i)).mp (hψ i))
      (isClosed_innerRange hψ_in)

/-- Chosen inner greatest common divisor of a family of inner functions (defaulting to `1` if the
family is empty or contains a non-inner element). -/
def innerGcd {ι : Type*} (φs : ι → HInfty) : HInfty :=
  by
    classical
    exact if h : Nonempty ι ∧ ∀ i, Complex.IsInnerElement (φs i) then
      (@exists_isInnerGcd ι h.1 φs h.2).choose
    else 1

/-- Specification of `innerGcd` on nonempty families of inner functions. -/
theorem isInnerGcd_innerGcd {ι : Type*} [Nonempty ι] {φs : ι → HInfty}
    (hφs : ∀ i, Complex.IsInnerElement (φs i)) :
    IsInnerGcd φs (innerGcd φs) := by
  have h : Nonempty ι ∧ ∀ i, Complex.IsInnerElement (φs i) := ⟨‹_›, hφs⟩
  dsimp only [innerGcd]
  split_ifs
  exact (@exists_isInnerGcd ι h.1 φs h.2).choose_spec

/-- Two inner functions are *coprime* if their greatest common divisor is `1`. -/
def AreCoprimeInner (φ ψ : HInfty) : Prop :=
  Complex.IsInnerElement φ ∧ Complex.IsInnerElement ψ ∧ IsInnerGcd ![φ, ψ] 1

/-- Explicit formula for `AreCoprimeInner`. -/
theorem areCoprimeInner_def (φ ψ : HInfty) :
    AreCoprimeInner φ ψ =
      (Complex.IsInnerElement φ ∧ Complex.IsInnerElement ψ ∧ IsInnerGcd ![φ, ψ] 1) := by rfl

@[simp] theorem areCoprimeInner_iff {φ ψ : HInfty} :
    AreCoprimeInner φ ψ ↔
      Complex.IsInnerElement φ ∧ Complex.IsInnerElement ψ ∧ IsInnerGcd ![φ, ψ] 1 := by rfl

private lemma mem_iSup_fin_iff {E : Type*} [AddCommGroup E] [Module ℂ E] {m : ℕ}
    (S : Fin m → Submodule ℂ E) (v : E) :
    v ∈ ⨆ j : Fin m, S j ↔ ∃ c : Fin m → E, (∀ j, c j ∈ S j) ∧ ∑ j : Fin m, c j = v := by
  constructor
  · intro hv
    have hsup : ⨆ j : Fin m, S j = Finset.univ.sup S := by rw [Finset.sup_eq_iSup]; simp
    rw [hsup] at hv
    have : ∀ s : Finset (Fin m), ∀ x ∈ s.sup S,
        ∃ c : Fin m → E, (∀ j, c j ∈ S j) ∧ ∑ j ∈ s, c j = x := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        intro x hx
        simp only [Finset.sup_empty, Submodule.mem_bot] at hx
        exact ⟨fun _ ↦ 0, fun _ ↦ Submodule.zero_mem _, by simp [hx]⟩
      | cons a s ha ih =>
        intro x hx
        rw [Finset.sup_cons, Submodule.mem_sup] at hx
        rcases hx with ⟨y, hy, z, hz, rfl⟩
        obtain ⟨c, hc, rfl⟩ := ih z hz
        classical
        refine ⟨Function.update c a y, fun j ↦ ?_, ?_⟩
        · by_cases hja : j = a
          · subst hja; simp [hy]
          · simp [hja, hc j]
        · rw [Finset.sum_cons, Function.update_self]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
          simp [hja]
    exact this Finset.univ v hv
  · rintro ⟨c, hc, rfl⟩
    exact Submodule.sum_mem _ fun j _ ↦ le_iSup S j (hc j)

/-- **Lemma 2.3** (`Lem:coprime-corona`, `arXiv:2411.01933`): if $\phi_1, \dots, \phi_m$ are inner
functions with greatest common divisor $\phi$, then there exist sequences $\{h_n^j\} \subset H^2$
such that $\sum_{j=1}^m \phi_j h_n^j \to \phi$ in $H^2(\mathbb{D})$. -/
theorem exists_seq_sum_mul_tendsto_gcd {m : ℕ} [NeZero m] {φs : Fin m → HInfty}
    (hφs : ∀ j, Complex.IsInnerElement (φs j)) {φ : HInfty} (hφ : IsInnerGcd φs φ) :
    ∃ h : ℕ → Fin m → TauCeti.HardySpace,
      Tendsto (fun n ↦ ∑ j : Fin m, DeBrangesRovnyak.analyticToeplitz (φs j) (h n j))
        atTop (𝓝 (hInftyToHardy φ)) := by
  let V : Submodule ℂ TauCeti.HardySpace := ⨆ j : Fin m, innerRange (φs j)
  have hV_ne : V.topologicalClosure ≠ ⊥ := by
    intro hbot
    have h0 : hInftyToHardy (φs 0) ∈ V.topologicalClosure :=
      Submodule.le_topologicalClosure _
        (le_iSup (fun j ↦ innerRange (φs j)) 0 ⟨TauCeti.hardyBasis 0, rfl⟩)
    rw [hbot, Submodule.mem_bot] at h0
    have hn := norm_analyticToeplitz_apply_of_isInner (hφs 0) (TauCeti.hardyBasis 0)
    rw [← hInftyToHardy_def, h0, norm_zero, TauCeti.hardyBasis.orthonormal.1 0] at hn
    exact zero_ne_one hn
  have hV_inv : ∀ f ∈ V.topologicalClosure, TauCeti.hardyShift f ∈ V.topologicalClosure := by
    have hle : V.topologicalClosure ≤ V.topologicalClosure.comap TauCeti.hardyShift.toLinearMap :=
      Submodule.topologicalClosure_minimal _
        (iSup_le fun j ↦ fun f hf ↦ Submodule.le_topologicalClosure _
          (le_iSup (fun i ↦ innerRange (φs i)) j (hardyShift_mem_innerRange (φs j) hf)))
        ((Submodule.isClosed_topologicalClosure _).preimage TauCeti.hardyShift.continuous)
    exact fun f hf ↦ hle hf
  obtain ⟨ψ, hψ_in, hψ_eq⟩ := exists_isInner_innerRange_eq V.topologicalClosure hV_ne
    (Submodule.isClosed_topologicalClosure _) hV_inv
  have hψ_dvd : InnerDivides ψ φ :=
    hφ.2.2 ψ fun j ↦ (innerDivides_iff_innerRange_le hψ_in (hφs j)).mpr <| by
      rw [hψ_eq]
      exact (le_iSup (fun i ↦ innerRange (φs i)) j).trans
        (Submodule.le_topologicalClosure _)
  have hmem_cl : hInftyToHardy φ ∈ closure (V : Set TauCeti.HardySpace) := by
    have h1 : innerRange φ ≤ V.topologicalClosure := by
      rw [← hψ_eq]; exact (innerDivides_iff_innerRange_le hψ_in hφ.1).mp hψ_dvd
    exact h1 ⟨TauCeti.hardyBasis 0, rfl⟩
  rw [Metric.mem_closure_iff] at hmem_cl
  have hex : ∀ n : ℕ, ∃ g : Fin m → TauCeti.HardySpace,
      dist (hInftyToHardy φ) (∑ j : Fin m, DeBrangesRovnyak.analyticToeplitz (φs j) (g j)) <
        (1 : ℝ) / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨v, hvV, hdist⟩ := hmem_cl ((1 : ℝ) / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨c, hc, rfl⟩ := (mem_iSup_fin_iff (fun j ↦ innerRange (φs j)) v).mp hvV
    choose g hg using fun j ↦ (mem_innerRange_iff.mp (hc j))
    refine ⟨g, ?_⟩
    simpa only [hg] using hdist
  choose h hh using hex
  refine ⟨h, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm]
  have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((N : ℝ) + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    linarith [Nat.cast_le (α := ℝ).mpr hn]
  exact (hh n).trans_le (hle.trans hN.le)

/-- Euclid's lemma for inner functions: if $\theta$ and $\psi$ are coprime inner functions and
$\theta$ divides $\varphi \psi$, then $\theta$ divides $\varphi$. -/
theorem innerDivides_of_coprime_mul {θ φ ψ : HInfty} (hcop : AreCoprimeInner θ ψ)
    (hφ : Complex.IsInnerElement φ) (hdvd : InnerDivides θ (φ * ψ)) :
    InnerDivides θ φ := by
  have hθ := hcop.1
  have hψ := hcop.2.1
  obtain ⟨h, hh⟩ := exists_seq_sum_mul_tendsto_gcd (m := 2) (φs := ![θ, ψ])
    (fun j ↦ by fin_cases j <;> assumption) hcop.2.2
  have hmul : Tendsto
      (fun n ↦ DeBrangesRovnyak.analyticToeplitz φ
        (∑ j : Fin 2, DeBrangesRovnyak.analyticToeplitz (![θ, ψ] j) (h n j)))
      atTop (𝓝 (hInftyToHardy φ)) := by
    have h0 := ((DeBrangesRovnyak.analyticToeplitz φ).continuous.tendsto (hInftyToHardy 1)).comp hh
    rw [hInftyToHardy_one] at h0
    exact h0
  have hmem : ∀ n, DeBrangesRovnyak.analyticToeplitz φ
      (∑ j : Fin 2, DeBrangesRovnyak.analyticToeplitz (![θ, ψ] j) (h n j)) ∈ innerRange θ := by
    intro n
    rw [Fin.sum_univ_two, map_add]
    refine Submodule.add_mem _ ?_ ?_
    · rw [mem_innerRange_iff]
      refine ⟨DeBrangesRovnyak.analyticToeplitz φ (h n 0), ?_⟩
      simp only [Matrix.cons_val_zero]
      rw [← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul, mul_comm θ φ,
        analyticToeplitz_mul, ContinuousLinearMap.comp_apply]
    · rcases hdvd with ⟨_, _, u, _, hu⟩
      rw [mem_innerRange_iff]
      refine ⟨DeBrangesRovnyak.analyticToeplitz u (h n 1), ?_⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul, ← hu,
        analyticToeplitz_mul, ContinuousLinearMap.comp_apply]
  rw [innerDivides_iff_mem_innerRange hθ hφ]
  exact (isClosed_innerRange hθ).mem_of_tendsto hmul (Eventually.of_forall hmem)

/-! ### 3. Inner–outer factorization (Definition 2.2) -/

/-- Inner–outer factorization $f = \varphi O$ of $f \in H^2(\mathbb{D})$ with $\varphi$ inner
and $O \in H^2(\mathbb{D})$ outer. -/
def IsInnerOuterFactorization (f : TauCeti.HardySpace) (φ : HInfty)
    (O : TauCeti.HardySpace) : Prop :=
  Complex.IsInnerElement φ ∧ TauCeti.IsOuterHardy O ∧
    f = DeBrangesRovnyak.analyticToeplitz φ O

/-- Explicit formula for `IsInnerOuterFactorization`. -/
theorem isInnerOuterFactorization_def (f : TauCeti.HardySpace) (φ : HInfty)
    (O : TauCeti.HardySpace) :
    IsInnerOuterFactorization f φ O =
      (Complex.IsInnerElement φ ∧ TauCeti.IsOuterHardy O ∧
        f = DeBrangesRovnyak.analyticToeplitz φ O) := by rfl

@[simp] theorem isInnerOuterFactorization_iff {f : TauCeti.HardySpace} {φ : HInfty}
    {O : TauCeti.HardySpace} :
    IsInnerOuterFactorization f φ O ↔
      Complex.IsInnerElement φ ∧ TauCeti.IsOuterHardy O ∧
        f = DeBrangesRovnyak.analyticToeplitz φ O := by rfl

/-- Every nonzero $f \in H^2(\mathbb{D})$ admits an inner–outer factorization $f = \varphi O$. -/
theorem exists_innerOuter_factorization {f : TauCeti.HardySpace} (hf : f ≠ 0) :
    ∃ (φ : HInfty) (O : TauCeti.HardySpace), IsInnerOuterFactorization f φ O := by
  obtain ⟨b, s, g, hb, hs, hg, hfac⟩ := TauCeti.exists_canonical_factorization hf
  have hbs_in : TauCeti.IsInnerMultiplier (b * s) :=
    hb.isInnerMultiplier.mul hs.isInnerMultiplier
  let φ : HInfty := Complex.hInftyBoundaryEquiv.symm ⟨b * s, hbs_in.mem_hardyMultiplierAlgebra⟩
  have hφ_eq : (Complex.hInftyBoundaryEquiv φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) =
      b * s := by simp [φ]
  refine ⟨φ, g, Complex.isInnerMultiplier_hInftyBoundaryEquiv_iff.mp (hφ_eq.symm ▸ hbs_in), hg, ?_⟩
  rw [hfac, analyticToeplitz_def, hφ_eq, ← ContinuousLinearMap.comp_apply,
    toeplitz_comp_of_analytic b s
      ((mem_hardyMultiplierAlgebra_iff s).mp hs.isInnerMultiplier.mem_hardyMultiplierAlgebra)]

/-- The inner factor $I(f) \in H^\infty(\mathbb{D})$ of $f \in H^2(\mathbb{D})$ (defaulting to `1`
when $f = 0$). -/
def innerPart (f : TauCeti.HardySpace) : HInfty :=
  by
    classical
    exact if hf : f ≠ 0 then (exists_innerOuter_factorization hf).choose else 1

/-- The outer factor $O(f) \in H^2(\mathbb{D})$ of $f \in H^2(\mathbb{D})$ (defaulting to `0`
when $f = 0$). -/
def outerPart (f : TauCeti.HardySpace) : TauCeti.HardySpace :=
  by
    classical
    exact if hf : f ≠ 0 then (exists_innerOuter_factorization hf).choose_spec.choose else 0

/-- Specification of `innerPart` and `outerPart` for nonzero $f \in H^2(\mathbb{D})$. -/
theorem isInnerOuterFactorization_innerPart_outerPart {f : TauCeti.HardySpace} (hf : f ≠ 0) :
    IsInnerOuterFactorization f (innerPart f) (outerPart f) := by
  dsimp only [innerPart, outerPart]
  split_ifs with h'
  · exact (exists_innerOuter_factorization h').choose_spec.choose_spec
  · exact absurd hf h'

theorem isInnerElement_innerPart {f : TauCeti.HardySpace} (hf : f ≠ 0) :
    Complex.IsInnerElement (innerPart f) :=
  (isInnerOuterFactorization_innerPart_outerPart hf).1

theorem isOuterHardy_outerPart {f : TauCeti.HardySpace} (hf : f ≠ 0) :
    TauCeti.IsOuterHardy (outerPart f) :=
  (isInnerOuterFactorization_innerPart_outerPart hf).2.1

theorem eq_mul_innerPart_outerPart {f : TauCeti.HardySpace} (hf : f ≠ 0) :
    f = DeBrangesRovnyak.analyticToeplitz (innerPart f) (outerPart f) :=
  (isInnerOuterFactorization_innerPart_outerPart hf).2.2

/-- The closed $S_1$-invariant subspace generated by $f \neq 0$ equals $I(f) H^2(\mathbb{D})$. -/
theorem closure_span_shift_eq_innerRange {f : TauCeti.HardySpace} (hf : f ≠ 0) :
    (Submodule.span ℂ (Set.range fun n : ℕ ↦ (TauCeti.hardyShift ^ n) f)).topologicalClosure =
      innerRange (innerPart f) := by
  set φ := innerPart f
  set O := outerPart f
  have hφ := isInnerElement_innerPart hf
  have hO := isOuterHardy_outerPart hf
  have hfac := eq_mul_innerPart_outerPart hf
  have hcomm : ∀ n : ℕ, (TauCeti.hardyShift ^ n) f =
      DeBrangesRovnyak.analyticToeplitz φ ((TauCeti.hardyShift ^ n) O) := by
    intro n
    induction n with
    | zero => simpa using hfac
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp]
      exact (congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T ((TauCeti.hardyShift ^ n) O))
        (analyticToeplitz_comm_hardyShift φ)).symm
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_innerRange hφ)
    rintro _ ⟨n, rfl⟩
    exact ⟨(TauCeti.hardyShift ^ n) O, (hcomm n).symm⟩
  · intro x hx
    rw [mem_innerRange_iff] at hx
    rcases hx with ⟨h, rfl⟩
    have hO_top : (Submodule.span ℂ (Set.range fun n : ℕ ↦
        (TauCeti.hardyShift ^ n) O)).topologicalClosure = ⊤ := (TauCeti.isOuterHardy_iff.mp hO).2
    have hmem : h ∈ (Submodule.span ℂ (Set.range fun n : ℕ ↦
        (TauCeti.hardyShift ^ n) O)).topologicalClosure := hO_top ▸ Submodule.mem_top
    have hmap : ((Submodule.span ℂ (Set.range fun n : ℕ ↦
        (TauCeti.hardyShift ^ n) O)).topologicalClosure).map
        (DeBrangesRovnyak.analyticToeplitz φ).toLinearMap ≤
      (Submodule.span ℂ (Set.range fun n : ℕ ↦ (TauCeti.hardyShift ^ n) f)).topologicalClosure := by
      rw [Submodule.map_le_iff_le_comap]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        ((Submodule.isClosed_topologicalClosure _).preimage
          (DeBrangesRovnyak.analyticToeplitz φ).continuous)
      rintro _ ⟨n, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      change DeBrangesRovnyak.analyticToeplitz φ ((TauCeti.hardyShift ^ n) O) ∈ _
      rw [← hcomm n]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
    exact hmap ⟨h, hmem, rfl⟩

/-- For nonzero $f \in H^2(\mathbb{D})$ and inner $\varphi$, $\varphi \mid I(f)$ iff
$f \in \varphi H^2(\mathbb{D})$. -/
theorem innerDivides_innerPart_iff {f : TauCeti.HardySpace} (hf : f ≠ 0) {φ : HInfty}
    (hφ : Complex.IsInnerElement φ) :
    InnerDivides φ (innerPart f) ↔ f ∈ innerRange φ := by
  rw [innerDivides_iff_innerRange_le hφ (isInnerElement_innerPart hf),
    ← closure_span_shift_eq_innerRange hf]
  constructor
  · intro hle
    exact hle (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, by simp⟩))
  · intro hfφ
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_innerRange hφ)
    rintro _ ⟨n, rfl⟩
    induction n with
    | zero => simpa using hfφ
    | succ n ih =>
      dsimp only
      rw [SetLike.mem_coe, pow_succ', mul_apply_eq_comp]
      exact hardyShift_mem_innerRange φ ih

/-- For any $g \in H^\infty(\mathbb{D})$ and inner $\varphi$ such that $g \cdot 1 \in \varphi H^2$,
there exists a unique $q \in H^\infty(\mathbb{D})$ with $g = \varphi q$. -/
theorem exists_hInfty_eq_mul_of_mem_innerRange {g φ : HInfty} (hφ : Complex.IsInnerElement φ)
    (hmem : hInftyToHardy g ∈ innerRange φ) :
    ∃ q : HInfty, g = φ * q := by
  rw [mem_innerRange_iff] at hmem
  rcases hmem with ⟨h, hh⟩
  have hφm := Complex.isInnerMultiplier_hInftyBoundaryEquiv_iff.mpr hφ
  let μT := AddCircle.haarAddCircle (T := 1)
  have hae_eq : (fun t ↦ (Complex.hInftyBoundaryEquiv φ : Lp ℂ ∞ μT) t *
      (h : Lp ℂ 2 μT) t) =ᵐ[μT] (Complex.hInftyBoundaryEquiv g : Lp ℂ ∞ μT) := by
    have h1 : ((DeBrangesRovnyak.analyticToeplitz φ h : HardySpace) : Lp ℂ 2 μT) =ᵐ[μT]
        ((hInftyToHardy g : HardySpace) : Lp ℂ 2 μT) := by rw [hh]
    have h2 : ((DeBrangesRovnyak.analyticToeplitz φ h : HardySpace) : Lp ℂ 2 μT) =ᵐ[μT]
        fun t ↦ (Complex.hInftyBoundaryEquiv φ : Lp ℂ ∞ μT) t * (h : Lp ℂ 2 μT) t := by
      rw [analyticToeplitz_def,
        coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hφm.mem_hardyMultiplierAlgebra]
      exact Lp.multiplicationOperator_ae _ _
    have h3 : ((hInftyToHardy g : HardySpace) : Lp ℂ 2 μT) =ᵐ[μT]
        (Complex.hInftyBoundaryEquiv g : Lp ℂ ∞ μT) := by
      rw [hInftyToHardy_def, analyticToeplitz_def,
        coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra (Complex.hInftyBoundaryEquiv g).2]
      filter_upwards [Lp.multiplicationOperator_ae _
          ((TauCeti.hardyBasis 0 : HardySpace) : Lp ℂ 2 μT),
        coeFn_fourierLp (T := 1) 2 0] with t ht h0
      rw [ht, coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero,
        smul_eq_mul, mul_one]
    exact h2.symm.trans (h1.trans h3)
  have hae_le : ∀ᵐ t ∂μT, ‖(h : Lp ℂ 2 μT) t‖ ≤ ‖g‖ := by
    have hg_ess : ∀ᵐ t ∂μT, ‖(Complex.hInftyBoundaryEquiv g : Lp ℂ ∞ μT) t‖ ≤
        ‖(Complex.hInftyBoundaryEquiv g : Lp ℂ ∞ μT)‖ := by
      filter_upwards [MeasureTheory.ae_le_eLpNormEssSup
        (f := (Complex.hInftyBoundaryEquiv g : Lp ℂ ∞ μT)) (μ := μT)] with t ht
      have hne : eLpNormEssSup (Complex.hInftyBoundaryEquiv g : Lp ℂ ∞ μT) μT ≠ ⊤ := by
        rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
        exact (Lp.memLp _).eLpNorm_ne_top
      rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), ofReal_norm,
        Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _), ENNReal.ofReal_toReal hne]
      exact ht
    filter_upwards [hae_eq, hφm.ae_norm_eq_one, hg_ess] with t ht hφt hgt
    have := congrArg norm ht
    simp only [norm_mul, hφt, one_mul] at this
    rw [this, ← Complex.norm_hInftyBoundaryEquiv g]
    exact hgt
  have hmemLp : MemLp (h : Lp ℂ 2 μT) ∞ μT :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) ‖g‖ hae_le
  let qLinf : Lp ℂ ∞ μT := hmemLp.toLp (h : Lp ℂ 2 μT)
  have hq_ae : (qLinf : UnitAddCircle → ℂ) =ᵐ[μT] (h : Lp ℂ 2 μT) := hmemLp.coeFn_toLp
  have hq_alg : qLinf ∈ TauCeti.hardyMultiplierAlgebra := by
    rw [mem_hardyMultiplierAlgebra_iff]
    intro k hk
    rw [congrFun (fourierCoeff_congr_ae hq_ae) k]
    exact HardySpace.fourierCoeff_eq_zero h hk
  let q : HInfty := Complex.hInftyBoundaryEquiv.symm ⟨qLinf, hq_alg⟩
  have hq_eq : (Complex.hInftyBoundaryEquiv q : Lp ℂ ∞ μT) = qLinf := by simp [q]
  refine ⟨q, Complex.hInftyBoundaryEquiv.injective (Subtype.ext ?_)⟩
  rw [map_mul]
  change (Complex.hInftyBoundaryEquiv g : Lp ℂ ∞ μT) =
    (Complex.hInftyBoundaryEquiv φ : Lp ℂ ∞ μT) * (Complex.hInftyBoundaryEquiv q : Lp ℂ ∞ μT)
  rw [hq_eq]
  apply Lp.ext
  filter_upwards [hae_eq, hq_ae, Lp.coeFn_mul (Complex.hInftyBoundaryEquiv φ : Lp ℂ ∞ μT) qLinf]
    with t ht hq hmul
  rw [hmul, Pi.mul_apply, hq, ht]

/-- For nonzero $g \in H^\infty(\mathbb{D})$, its outer factor $O(g)$ lies in
$H^\infty(\mathbb{D})$. -/
theorem exists_outerPartHInfty {g : HInfty} (hg : g ≠ 0) :
    ∃ O : HInfty, TauCeti.IsOuterHardy (hInftyToHardy O) ∧
      g = innerPart (hInftyToHardy g) * O := by
  have hg2 : hInftyToHardy g ≠ 0 := mt hInftyToHardy_eq_zero_iff.mp hg
  have hφ := isInnerElement_innerPart hg2
  have hmem : hInftyToHardy g ∈ innerRange (innerPart (hInftyToHardy g)) :=
    ⟨outerPart (hInftyToHardy g), (eq_mul_innerPart_outerPart hg2).symm⟩
  obtain ⟨O, hO_eq⟩ := exists_hInfty_eq_mul_of_mem_innerRange hφ hmem
  have hO_hardy : hInftyToHardy O = outerPart (hInftyToHardy g) := by
    apply (isometry_analyticToeplitz_of_isInner hφ).injective
    rw [← hInftyToHardy_mul, ← hO_eq]
    exact eq_mul_innerPart_outerPart hg2
  exact ⟨O, hO_hardy ▸ isOuterHardy_outerPart hg2, hO_eq⟩

/-- The outer factor of $g \in H^\infty(\mathbb{D})$ viewed in $H^\infty(\mathbb{D})$ (defaulting
to `0` if $g = 0$). -/
def outerPartHInfty (g : HInfty) : HInfty :=
  by
    classical
    exact if hg : g ≠ 0 then (exists_outerPartHInfty hg).choose else 0

theorem isOuterHardy_outerPartHInfty {g : HInfty} (hg : g ≠ 0) :
    TauCeti.IsOuterHardy (hInftyToHardy (outerPartHInfty g)) := by
  dsimp only [outerPartHInfty]
  split_ifs with h'
  · exact (exists_outerPartHInfty h').choose_spec.1
  · exact absurd hg h'

theorem eq_innerPart_mul_outerPartHInfty {g : HInfty} (hg : g ≠ 0) :
    g = innerPart (hInftyToHardy g) * outerPartHInfty g := by
  dsimp only [outerPartHInfty]
  split_ifs with h'
  · exact (exists_outerPartHInfty h').choose_spec.2
  · exact absurd hg h'

/-- Inner multiplication cancels on the left in $H^\infty(\mathbb{D})$. -/
theorem mul_left_cancel_of_isInner {φ a b : HInfty} (hφ : Complex.IsInnerElement φ)
    (hab : φ * a = φ * b) : a = b := by
  apply hInftyToHardy_injective
  apply (isometry_analyticToeplitz_of_isInner hφ).injective
  rw [← hInftyToHardy_mul, ← hInftyToHardy_mul, hab]

/-- If $\varphi$ is inner and $f \in H^2(\mathbb{D})$ is nonzero, then $I(\varphi f) = \varphi I(f)$
up to a unimodular constant (equivalently, mutual divisibility). -/
theorem innerPart_mul_inner_antisymm {φ : HInfty} (hφ : Complex.IsInnerElement φ)
    {f : TauCeti.HardySpace} (hf : f ≠ 0) :
    InnerDivides (φ * innerPart f) (innerPart (DeBrangesRovnyak.analyticToeplitz φ f)) ∧
      InnerDivides (innerPart (DeBrangesRovnyak.analyticToeplitz φ f)) (φ * innerPart f) := by
  have hφf_ne : DeBrangesRovnyak.analyticToeplitz φ f ≠ 0 := by
    intro h0
    exact hf ((isometry_analyticToeplitz_of_isInner hφ).injective (h0.trans (map_zero _).symm))
  have h1 : Complex.IsInnerElement (φ * innerPart f) :=
    isInnerElement_mul hφ (isInnerElement_innerPart hf)
  have h2 : Complex.IsInnerElement (innerPart (DeBrangesRovnyak.analyticToeplitz φ f)) :=
    isInnerElement_innerPart hφf_ne
  have hmem1 : DeBrangesRovnyak.analyticToeplitz φ f ∈ innerRange (φ * innerPart f) := by
    rw [mem_innerRange_iff]
    refine ⟨outerPart f, ?_⟩
    rw [analyticToeplitz_mul, ContinuousLinearMap.comp_apply, ← eq_mul_innerPart_outerPart hf]
  have hdvd1 : InnerDivides (φ * innerPart f) (innerPart (DeBrangesRovnyak.analyticToeplitz φ f)) :=
    (innerDivides_innerPart_iff hφf_ne h1).mpr hmem1
  have hdvdφ : InnerDivides φ (innerPart (DeBrangesRovnyak.analyticToeplitz φ f)) :=
    ((InnerDivides.refl hφ).trans ⟨hφ, h1, innerPart f, isInnerElement_innerPart hf, rfl⟩).trans
      hdvd1
  rcases hdvdφ with ⟨_, _, u, hu, hu_eq⟩
  have hmem2 : f ∈ innerRange u := by
    rw [mem_innerRange_iff]
    refine ⟨outerPart (DeBrangesRovnyak.analyticToeplitz φ f), ?_⟩
    apply (isometry_analyticToeplitz_of_isInner hφ).injective
    rw [← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul, ← hu_eq,
      ← eq_mul_innerPart_outerPart hφf_ne]
  have hdvd_u : InnerDivides u (innerPart f) := (innerDivides_innerPart_iff hf hu).mpr hmem2
  rcases hdvd_u with ⟨_, _, v, hv, hv_eq⟩
  refine ⟨hdvd1, h2, h1, v, hv, ?_⟩
  rw [hv_eq, ← mul_assoc, ← hu_eq]

/-! ### 4. Lemma 2.1: Proper inner divisors when $\dim (\varphi H^2)^\perp \ge 2$ -/

private lemma single_blaschke_innerRange_orthogonal_rank_eq_one {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Module.rank ℂ (↥(innerRange (Complex.hInftyBoundaryEquiv.symm
      ⟨TauCeti.blaschkeBoundaryMultiplier (fun _ : Fin 1 ↦ w) (fun _ ↦ hw),
        TauCeti.blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra _ _⟩))ᗮ) = 1 := by
  let b : HInfty := Complex.hInftyBoundaryEquiv.symm
    ⟨TauCeti.blaschkeBoundaryMultiplier (fun _ : Fin 1 ↦ w) (fun _ ↦ hw),
      TauCeti.blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra _ _⟩
  have hb_eq : (Complex.hInftyBoundaryEquiv b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) =
      TauCeti.blaschkeBoundaryMultiplier (fun _ : Fin 1 ↦ w) (fun _ ↦ hw) := by simp [b]
  have horth : (innerRange b)ᗮ = TauCeti.modelSpace (fun _ : Fin 1 ↦ w) (fun _ ↦ hw) := by
    rw [innerRange_def, analyticToeplitz_def, hb_eq, TauCeti.modelSpace_def]
  rw [horth]
  have hrep : TauCeti.repeatTuple (fun _ : Fin 1 ↦ w) 1 = (fun _ : Fin 1 ↦ w) := by
    ext i; rw [TauCeti.repeatTuple_def]
  have hmod_eq : TauCeti.modelSpace (TauCeti.repeatTuple (fun _ : Fin 1 ↦ w) 1)
      (TauCeti.repeatTuple_mem_ball (fun _ ↦ hw) 1) =
      TauCeti.modelSpace (fun _ : Fin 1 ↦ w) (fun _ ↦ hw) := by
    congr 1
  have hbas := TauCeti.modelSpaceRepeatTupleBasis (m := 1) (n := 1) (μ := fun _ : Fin 1 ↦ w)
    (fun _ ↦ hw) (fun i j _ ↦ Subsingleton.elim i j)
  have hfin := TauCeti.finrank_modelSpace_repeatTuple (m := 1) (n := 1) (μ := fun _ : Fin 1 ↦ w)
    (fun _ ↦ hw) (fun i j _ ↦ Subsingleton.elim i j)
  have hfd : FiniteDimensional ℂ ↥(TauCeti.modelSpace (TauCeti.repeatTuple (fun _ : Fin 1 ↦ w) 1)
      (TauCeti.repeatTuple_mem_ball (fun _ ↦ hw) 1)) := Module.Finite.of_basis hbas
  rw [← hmod_eq, ← Module.finrank_eq_rank, hfin]
  norm_num

private lemma exists_sqrt_of_isInner_nonvanishing {φ : HInfty} (hφ : Complex.IsInnerElement φ)
    (hnz : ∀ w ∈ Metric.ball (0 : ℂ) 1, Complex.evalHInftyDisc φ w ≠ 0) :
    ∃ ψ : HInfty, Complex.IsInnerElement ψ ∧ ψ * ψ = φ := by
  have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).isSimplyConnected (Metric.nonempty_ball.mpr zero_lt_one)
  have h0_not : (0 : ℂ) ∉ Complex.evalHInftyDisc φ '' Metric.ball (0 : ℂ) 1 := by
    rintro ⟨w, hw, h0⟩; exact hnz w hw h0
  obtain ⟨f, hf_diff, hf_sq⟩ := TauCeti.exists_differentiableOn_pow_eq hsc isOpen_ball
    (Complex.differentiableOn_evalHInftyDisc φ) h0_not (n := 2) (by norm_num)
  have hf_bdd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖f w‖ ≤ 1 := by
    intro w hw
    have hsq : ‖f w‖ ^ 2 ≤ 1 := by
      have hfw : f w ^ 2 = Complex.evalHInftyDisc φ w := hf_sq hw
      rw [← norm_pow, hfw]
      exact (Complex.norm_evalHInftyDisc_le φ w).trans hφ.1
    nlinarith [norm_nonneg (f w)]
  let ψ : HInfty := Complex.toHInftyBanachAlg ⟨hf_diff, 1, zero_le_one, hf_bdd⟩
  have hψ_eval : ∀ w ∈ Metric.ball (0 : ℂ) 1, Complex.evalHInftyDisc ψ w = f w := by
    intro w hw
    rw [Complex.evalHInftyDisc_def, Complex.bcfZeroExtend_of_mem _ hw]
    rfl
  have hψ_sq : ψ * ψ = φ := by
    apply hInftyToHardy_injective
    apply sub_eq_zero.mp
    rw [← HardySpace.eqOn_diskFunction_zero_iff]
    intro w hw
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hfw : f w ^ 2 = Complex.evalHInftyDisc φ w := hf_sq hw
    rw [HardySpace.diskFunction_sub _ _ hw', diskFunction_hInftyToHardy _ hw',
      diskFunction_hInftyToHardy _ hw', Complex.evalHInftyDisc_mul_of_mem _ _ hw,
      hψ_eval w hw, ← sq, hfw, sub_self]
    rfl
  have hψ_in : Complex.IsInnerElement ψ := by
    refine ⟨(BoundedContinuousFunction.norm_le zero_le_one).mpr fun w ↦ hf_bdd w.1 w.2, ?_⟩
    filter_upwards [Complex.fatouRadialLimitProperty ψ, hφ.2] with t ⟨L, hL⟩ ⟨M, hM, hM1⟩
    refine ⟨L, hL, ?_⟩
    have hLsq : Complex.HasRadialBoundaryLimitAt (ψ * ψ) t (L * L) := by
      rw [Complex.hasRadialBoundaryLimitAt_iff] at hL ⊢
      refine (hL.mul hL).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hmem : (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one,
          Complex.norm_of_nonneg hr.1.le]
        exact hr.2
      exact (Complex.bcfZeroExtend_mul_of_mem ψ ψ hmem).symm
    rw [hψ_sq] at hLsq
    have hEq : L * L = M := tendsto_nhds_unique
      (Complex.hasRadialBoundaryLimitAt_iff.mp hLsq) (Complex.hasRadialBoundaryLimitAt_iff.mp hM)
    have hnsq : ‖L‖ ^ 2 = 1 := by rw [sq, ← norm_mul, hEq, hM1]
    nlinarith [norm_nonneg L]
  exact ⟨ψ, hψ_in, hψ_sq⟩

/-- **Lemma 2.1** (`Lem:dim-one`, `arXiv:2411.01933`): if $\varphi$ is an inner function with
$\dim (\varphi H^2(\mathbb{D}))^\perp \ge 2$, then there exists a non-constant inner function
$\tilde\varphi$ such that $\tilde\varphi$ divides $\varphi$ and $\varphi$ does not divide
$\tilde\varphi$; in particular $\varphi H^2(\mathbb{D}) \subsetneq \tilde\varphi H^2(\mathbb{D})
\subsetneq H^2(\mathbb{D})$. -/
theorem exists_proper_inner_divisor {φ : HInfty} (hφ : Complex.IsInnerElement φ)
    (hdim : 2 ≤ Module.rank ℂ ↥(innerRange φ)ᗮ) :
    ∃ φ' : HInfty, Complex.IsInnerElement φ' ∧ ¬ IsInvertibleInner φ' ∧
      InnerDivides φ' φ ∧ ¬ InnerDivides φ φ' ∧
      innerRange φ < innerRange φ' ∧ innerRange φ' < ⊤ := by
  have hφ_not_inv : ¬ IsInvertibleInner φ := by
    intro hinv
    have htop : innerRange φ = ⊤ := (isInvertibleInner_iff_innerRange_eq_top hφ).mp hinv
    have hbot : (innerRange φ)ᗮ = ⊥ := by rw [htop, Submodule.top_orthogonal_eq_bot]
    have h0 : Module.rank ℂ ↥(innerRange φ)ᗮ = 0 := by rw [hbot]; exact rank_subsingleton' ℂ _
    rw [h0] at hdim
    exact absurd hdim (by norm_num)
  by_cases hzero : ∃ w ∈ Metric.ball (0 : ℂ) 1, Complex.evalHInftyDisc φ w = 0
  · rcases hzero with ⟨w, hw, hφw⟩
    let b : HInfty := Complex.hInftyBoundaryEquiv.symm
      ⟨TauCeti.blaschkeBoundaryMultiplier (fun _ : Fin 1 ↦ w) (fun _ ↦ hw),
        TauCeti.blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra _ _⟩
    have hb_eq : (Complex.hInftyBoundaryEquiv b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) =
        TauCeti.blaschkeBoundaryMultiplier (fun _ : Fin 1 ↦ w) (fun _ ↦ hw) := by simp [b]
    have hb_in : Complex.IsInnerElement b :=
      Complex.isInnerMultiplier_hInftyBoundaryEquiv_iff.mp
        (hb_eq.symm ▸ TauCeti.isInnerMultiplier_blaschkeBoundaryMultiplier _ _)
    have hb_rank : Module.rank ℂ ↥(innerRange b)ᗮ = 1 :=
      single_blaschke_innerRange_orthogonal_rank_eq_one hw
    have hb_not_inv : ¬ IsInvertibleInner b := by
      intro hinv
      have htop : innerRange b = ⊤ := (isInvertibleInner_iff_innerRange_eq_top hb_in).mp hinv
      have hbot : (innerRange b)ᗮ = ⊥ := by rw [htop, Submodule.top_orthogonal_eq_bot]
      have h0 : Module.rank ℂ ↥(innerRange b)ᗮ = 0 := by rw [hbot]; exact rank_subsingleton' ℂ _
      rw [h0] at hb_rank
      exact zero_ne_one hb_rank
    have hmem : hInftyToHardy φ ∈ innerRange b := by
      rw [innerRange_def, analyticToeplitz_def, hb_eq,
        TauCeti.mem_range_toeplitz_blaschkeBoundaryMultiplier_iff]
      intro z _ k hk
      have hcard_le : (Finset.univ.filter fun _ : Fin 1 ↦ w = z).card ≤ 1 := by
        simpa using Finset.card_le_univ (Finset.univ.filter fun _ : Fin 1 ↦ w = z)
      have hk0 : k = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_le hk hcard_le)
      have hne : (Finset.univ.filter fun _ : Fin 1 ↦ w = z).Nonempty :=
        Finset.card_pos.mp ((Nat.zero_le k).trans_lt hk)
      rcases hne with ⟨_, hi⟩
      have hwz : w = z := (Finset.mem_filter.mp hi).2
      subst hwz; subst hk0
      rw [iteratedDeriv_zero, diskFunction_hInftyToHardy φ (mem_ball_zero_iff.mp hw)]
      exact hφw
    have hdvd : InnerDivides b φ := (innerDivides_iff_mem_innerRange hb_in hφ).mpr hmem
    have hndvd : ¬ InnerDivides φ b := by
      intro hdvd'
      have heq : innerRange φ = innerRange b :=
        le_antisymm ((innerDivides_iff_innerRange_le hb_in hφ).mp hdvd)
          ((innerDivides_iff_innerRange_le hφ hb_in).mp hdvd')
      rw [heq, hb_rank] at hdim
      exact absurd hdim (by norm_num)
    refine ⟨b, hb_in, hb_not_inv, hdvd, hndvd, ?_, ?_⟩
    · exact lt_of_le_of_ne ((innerDivides_iff_innerRange_le hb_in hφ).mp hdvd) fun heq ↦
        hndvd ((innerDivides_iff_innerRange_le hφ hb_in).mpr heq.ge)
    · exact lt_top_iff_ne_top.mpr fun htop ↦
        hb_not_inv ((isInvertibleInner_iff_innerRange_eq_top hb_in).mpr htop)
  · push Not at hzero
    obtain ⟨ψ, hψ_in, hψ_sq⟩ := exists_sqrt_of_isInner_nonvanishing hφ hzero
    have hψ_not_inv : ¬ IsInvertibleInner ψ := by
      rintro ⟨u, rfl⟩
      apply hφ_not_inv
      refine ⟨u * u, ?_⟩
      rw [← hψ_sq, smul_mul_smul_comm, mul_one, Circle.coe_mul]
    have hdvd : InnerDivides ψ φ := ⟨hψ_in, hφ, ψ, hψ_in, hψ_sq.symm⟩
    have hndvd : ¬ InnerDivides φ ψ := by
      rintro ⟨_, _, u, hu, hu_eq⟩
      have h1 : ψ * (ψ * u) = ψ * 1 := by rw [← mul_assoc, hψ_sq, ← hu_eq, mul_one]
      have hψu : ψ * u = 1 := mul_left_cancel_of_isInner hψ_in h1
      have h1_top : innerRange (1 : HInfty) = ⊤ :=
        (isInvertibleInner_iff_innerRange_eq_top isInnerElement_one).mp isInvertibleInner_one
      have hψ_le : innerRange (1 : HInfty) ≤ innerRange ψ :=
        (innerDivides_iff_innerRange_le hψ_in isInnerElement_one).mp
          ⟨hψ_in, isInnerElement_one, u, hu, hψu.symm⟩
      exact hψ_not_inv ((isInvertibleInner_iff_innerRange_eq_top hψ_in).mpr
        (top_le_iff.mp (h1_top ▸ hψ_le)))
    refine ⟨ψ, hψ_in, hψ_not_inv, hdvd, hndvd, ?_, ?_⟩
    · exact lt_of_le_of_ne ((innerDivides_iff_innerRange_le hψ_in hφ).mp hdvd) fun heq ↦
        hndvd ((innerDivides_iff_innerRange_le hφ hψ_in).mpr heq.ge)
    · exact lt_top_iff_ne_top.mpr fun htop ↦
        hψ_not_inv ((isInvertibleInner_iff_innerRange_eq_top hψ_in).mpr htop)

end Papers.arxiv_2411_01933

end
end
