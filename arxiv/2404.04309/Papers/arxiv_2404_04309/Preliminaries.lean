module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Berinde, "An inertial self-adaptive
   algorithm for solving split feasibility problems and fixed point problems in the class of
   demicontractive mappings", arXiv:2404.04309v1, https://arxiv.org/abs/2404.04309. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2404_04309.Defs

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Preliminary Identities, Projection Bounds, and Convergence Lemmas

This module proves the preliminary propositions and lemmas used in the convergence analysis of
Algorithm 1 in real Hilbert spaces:

- **Mapping class inclusions and Krasnoselskii averaging**: inclusions between nonexpansive,
  quasi-nonexpansive, $k$-strictly pseudocontractive, and $k$-demicontractive mappings;
  quasi-nonexpansiveness of the averaged operator $T_\lambda = (1 - \lambda)I + \lambda T$ for
  $\lambda \in (0, 1 - k)$; equivalence of demiclosedness at $0$ for $I - S$ and $I - S_\lambda$;
  and closedness and convexity of $C \cap \mathrm{Fix}(S)$ when $S$ is $k$-demicontractive and
  $I - S$ is demiclosed at $0$.
- **Hilbert-space norm identities**: sub-quadratic inner-product bound
  $\|x + y\|^2 \le \|x\|^2 + 2\langle y, x + y\rangle$ and convex-combination norm-square
  identity $\|t x + (1 - t) y\|^2 = t\|x\|^2 + (1 - t)\|y\|^2 - t(1 - t)\|x - y\|^2$.
- **Metric projection inequalities**: obtuse-angle variational characterization of $P_C$,
  nearest-point squared-norm inequality, $1$-inverse strong monotonicity, firm nonexpansiveness,
  and $1$-Lipschitz continuity of $I - P_Q$.
- **Split-feasibility gradient and descent bounds**: Fréchet differentiability of the proximity
  objective $f(x) = \frac{1}{2}\|(I - P_Q) A x\|^2$ with gradient $\nabla f(x) = A^*(I - P_Q) A x$,
  $\|A\|^2$-Lipschitz continuity of $\nabla f$, and the descent inner-product inequality
  $\langle \nabla f(u), u - x^*\rangle \ge 2 f(u)$ for $A x^* \in Q$.
- **Real-sequence convergence lemma**: the two-inequality sequence convergence criterion of He
  and Yang.

## Main declarations

- `IsNonexpansiveMap.isQuasiNonexpansiveMap`,
  `IsQuasiNonexpansiveMap.isDemicontractiveMap_zero`,
  `IsQuasiNonexpansiveMap.isDemicontractiveMap`,
  `IsStrictlyPseudocontractiveMap.isDemicontractiveMap`
- `IsDemicontractiveMap.isQuasiNonexpansiveMap_krasnoselskiiAvg`,
  `isDemiclosedAtZero_sub_krasnoselskiiAvg_iff`,
  `isClosed_fixedPointsOn_of_isDemiclosedAtZero`,
  `convex_fixedPointsOn_of_isDemicontractiveMap`
- `norm_add_sq_le_add_two_inner`, `norm_combo_sq_mem_Icc`
- `eq_hilbertProjection_iff_inner_le_zero`, `norm_sub_hilbertProjection_sq_le_sub_norm_sq`,
  `norm_hilbertProjection_sub_sq_le_inner_sub`, `norm_hilbertProjection_sub_sq_le_sub_sq`,
  `norm_hilbertProjection_sub_sq_le_sub_fixed_sq`, `lipschitzWith_one_sub_hilbertProjection`
- `lipschitzWith_sfpGrad`, `norm_sfpGrad_sub_le`, `hasFDerivAt_sfpObjective`,
  `inner_sfpGrad_sub_ge_two_mul_sfpObjective`, `sfpObjective_eq_zero_of_sfpGrad_eq_zero`
- `tendsto_zero_of_two_ineq`

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.04309v1`):
- Definition 1, Lemma 5: `IsNonexpansiveMap.isQuasiNonexpansiveMap`,
  `IsQuasiNonexpansiveMap.isDemicontractiveMap`,
  `IsStrictlyPseudocontractiveMap.isDemicontractiveMap`,
  `IsDemicontractiveMap.isQuasiNonexpansiveMap_krasnoselskiiAvg`
- Lemma 1: `norm_add_sq_le_add_two_inner`, `norm_combo_sq_mem_Icc`
- Lemma 2, Remark 2.1: `eq_hilbertProjection_iff_inner_le_zero`,
  `norm_sub_hilbertProjection_sq_le_sub_norm_sq`, `norm_hilbertProjection_sub_sq_le_inner_sub`,
  `norm_hilbertProjection_sub_sq_le_sub_sq`
- Lemma 3, Eq. (21): `lipschitzWith_sfpGrad`, `norm_sfpGrad_sub_le`,
  `hasFDerivAt_sfpObjective`, `inner_sfpGrad_sub_ge_two_mul_sfpObjective`
- Lemma 4: `tendsto_zero_of_two_ineq`
-/

public section

namespace Papers.arxiv_2404_04309

open Filter Set
open scoped Topology

section MappingHierarchy

variable {H : Type*} [NormedAddCommGroup H]

/-- Every nonexpansive self-map on $C$ with at least one fixed point in $C$ is
quasi-nonexpansive on $C$. -/
theorem IsNonexpansiveMap.isQuasiNonexpansiveMap {C : Set H} {T : H → H}
    (hT : IsNonexpansiveMap C T) (hfix : (fixedPointsOn C T).Nonempty) :
    IsQuasiNonexpansiveMap C T :=
  IsNonexpansiveOn.isQuasiNonexpansiveOn hT hfix

/-- Every quasi-nonexpansive self-map on $C$ is $0$-demicontractive on $C$. -/
theorem IsQuasiNonexpansiveMap.isDemicontractiveMap_zero {C : Set H} {T : H → H}
    (hT : IsQuasiNonexpansiveMap C T) : IsDemicontractiveMap C 0 T :=
  IsQuasiNonexpansiveOn.isDemicontractiveOn_zero hT

/-- Every quasi-nonexpansive self-map on $C$ is $k$-demicontractive on $C$ for any
$0 \le k < 1$. -/
theorem IsQuasiNonexpansiveMap.isDemicontractiveMap {C : Set H} {k : ℝ} {T : H → H}
    (hT : IsQuasiNonexpansiveMap C T) (hk₀ : 0 ≤ k) (hk₁ : k < 1) :
    IsDemicontractiveMap C k T :=
  IsQuasiNonexpansiveOn.isDemicontractiveOn_of_nonneg hT hk₀ hk₁

/-- Every $k$-strictly pseudocontractive self-map on $C$ with a fixed point in $C$ is
$k$-demicontractive on $C$. -/
theorem IsStrictlyPseudocontractiveMap.isDemicontractiveMap {C : Set H} {k : ℝ} {T : H → H}
    (hT : IsStrictlyPseudocontractiveMap C k T) (hfix : (fixedPointsOn C T).Nonempty) :
    IsDemicontractiveMap C k T :=
  IsStrictlyPseudocontractiveOn.isDemicontractiveOn hT hfix

variable [InnerProductSpace ℝ H]

/-- **Lemma 5**: If $T : H \to H$ is $k$-demicontractive on $C$ and $\lambda \in (0, 1 - k)$,
then the Krasnoselskii averaged operator $T_\lambda = (1 - \lambda)I + \lambda T$ is
quasi-nonexpansive on $C$. -/
theorem IsDemicontractiveMap.isQuasiNonexpansiveMap_krasnoselskiiAvg {C : Set H} {k : ℝ}
    {T : H → H} (hT : IsDemicontractiveMap C k T) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 (1 - k)) :
    IsQuasiNonexpansiveMap C (krasnoselskiiAvg lam T) :=
  IsDemicontractiveOn.isQuasiNonexpansiveOn_krasnoselskiiAvg hT (Set.Ioo_subset_Ioc_self hlam)

/-- For $\lambda \ne 0$, $I - S_\lambda$ is demiclosed at $0$ on $C$ if and only if $I - S$ is
demiclosed at $0$ on $C$. -/
theorem isDemiclosedAtZero_sub_krasnoselskiiAvg_iff {C : Set H} {S : H → H} {lam : ℝ}
    (hlam : lam ≠ 0) :
    IsDemiclosedAtZero C (fun x ↦ x - krasnoselskiiAvg lam S x) ↔
      IsDemiclosedAtZero C (fun x ↦ x - S x) := by
  have hfn : (fun x ↦ x - krasnoselskiiAvg lam S x) = fun x ↦ lam • (x - S x) := by
    ext x
    rw [krasnoselskiiAvg_apply, sub_smul, one_smul, smul_sub]
    abel
  have hzero : (0 : H) = lam • (0 : H) := (smul_zero lam).symm
  have h1 : IsDemiclosedAtZero C (fun x ↦ x - krasnoselskiiAvg lam S x) ↔
      IsDemiclosedAtOn C (fun x ↦ lam • (x - S x)) (lam • 0) := by
    rw [hfn, ← hzero]
  rw [h1]
  exact isDemiclosedAtOn_smul_iff hlam

/-- If $I - S$ is demiclosed at $0$ on $C$, then $C \cap \mathrm{Fix}(S)$ is closed. -/
theorem isClosed_fixedPointsOn_of_isDemiclosedAtZero {C : Set H}
    {S : H → H} (hdemi : IsDemiclosedAtZero C (fun x ↦ x - S x)) :
    IsClosed (fixedPointsOn C S) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hux
  have huC : ∀ n, u n ∈ C := fun n ↦ (mem_fixedPointsOn_iff.mp (hu n)).1
  have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H x)) :=
    (map_continuous (toWeakSpaceCLM ℝ H)).tendsto x |>.comp hux
  have hu_sub : Tendsto (fun n ↦ u n - S (u n)) atTop (𝓝 0) := by
    have hzero : (fun n ↦ u n - S (u n)) = fun _ ↦ (0 : H) := by
      ext n
      exact sub_eq_zero.mpr (mem_fixedPointsOn_iff.mp (hu n)).2.eq.symm
    rw [hzero]
    exact tendsto_const_nhds
  exact hdemi.mem_fixedPointsOn huC hu_weak hu_sub

/-- In a real Hilbert space, if $C$ is convex and $S$ is $k$-demicontractive on $C$, then
$C \cap \mathrm{Fix}(S)$ is convex. -/
theorem convex_fixedPointsOn_of_isDemicontractiveMap {C : Set H} (hconvC : Convex ℝ C)
    {k : ℝ} {S : H → H} (hS : IsDemicontractiveMap C k S) :
    Convex ℝ (fixedPointsOn C S) := by
  have hk : k < 1 := hS.2.1
  set lam : ℝ := (1 - k) / 2
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  have hlam_lt : lam < 1 - k := by dsimp [lam]; linarith
  have hqne := hS.isQuasiNonexpansiveMap_krasnoselskiiAvg ⟨hlam_pos, hlam_lt⟩
  rw [← fixedPointsOn_krasnoselskiiAvg hlam_pos.ne' C S]
  exact hqne.convex_fixedPointsOn hconvC

end MappingHierarchy

section HilbertIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Lemma 1 (1)**: For all $x, y \in H$, $\|x + y\|^2 \le \|x\|^2 + 2\langle y, x + y\rangle$. -/
theorem norm_add_sq_le_add_two_inner (x y : H) :
    ‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * inner ℝ y (x + y) := by
  have h := norm_sub_sq_real (x + y) y
  rw [add_sub_cancel_right] at h
  have hcomm : inner ℝ (x + y) y = inner ℝ y (x + y) := real_inner_comm y (x + y)
  nlinarith [sq_nonneg ‖y‖]

/-- **Lemma 1 (2)**: For all $x, y \in H$ and $t \in \mathbb{R}$,
$\|t x + (1 - t) y\|^2 = t\|x\|^2 + (1 - t)\|y\|^2 - t(1 - t)\|x - y\|^2$. -/
theorem norm_combo_sq_mem_Icc (t : ℝ) (x y : H) :
    ‖t • x + (1 - t) • y‖ ^ 2 =
      t * ‖x‖ ^ 2 + (1 - t) * ‖y‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2 := by
  have h := norm_combo_sq (1 - t) x y
  have h1 : 1 - (1 - t) = t := by ring
  rw [h1] at h
  linarith

end HilbertIdentities

section ProjectionProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Lemma 2 (i)**: $z = P_C x$ if and only if $z \in C$ and
$\langle x - z, y - z\rangle \le 0$ for all $y \in C$. -/
theorem eq_hilbertProjection_iff_inner_le_zero {C : Set H} (hneC : C.Nonempty)
    (hclC : IsClosed C) (hconvC : Convex ℝ C) {x z : H} :
    z = GameTheory.hilbertProjection C hneC hclC.isComplete hconvC x ↔
      z ∈ C ∧ ∀ y ∈ C, inner ℝ (x - z) (y - z) ≤ 0 :=
  GameTheory.eq_hilbertProjection_iff hneC hclC.isComplete hconvC

/-- **Lemma 2 (ii)**: For all $x \in H$ and $y \in C$,
$\|x - P_C x\|^2 \le \|x - y\|^2 - \|y - P_C y\|^2$. -/
theorem norm_sub_hilbertProjection_sq_le_sub_norm_sq {C : Set H} (hneC : C.Nonempty)
    (hclC : IsClosed C) (hconvC : Convex ℝ C) (x : H) {y : H} (hy : y ∈ C) :
    ‖x - GameTheory.hilbertProjection C hneC hclC.isComplete hconvC x‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - ‖y - GameTheory.hilbertProjection C hneC hclC.isComplete hconvC y‖ ^ 2 := by
  simp only [GameTheory.hilbertProjection_eq_self hneC hclC.isComplete hconvC hy, sub_self,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  set p := GameTheory.hilbertProjection C hneC hclC.isComplete hconvC x
  have hinner : inner ℝ (x - p) (y - p) ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hneC hclC.isComplete hconvC x hy
  have hsplit : x - y = (x - p) - (y - p) := by abel
  have hsq := norm_sub_sq_real (x - p) (y - p)
  rw [← hsplit] at hsq
  nlinarith [sq_nonneg ‖y - p‖]

/-- **Remark 1 (1-inverse strong monotonicity)**: For all $x, y \in H$,
$\|P_C x - P_C y\|^2 \le \langle x - y, P_C x - P_C y\rangle$. -/
theorem norm_hilbertProjection_sub_sq_le_inner_sub {C : Set H} (hneC : C.Nonempty)
    (hclC : IsClosed C) (hconvC : Convex ℝ C) (x y : H) :
    ‖GameTheory.hilbertProjection C hneC hclC.isComplete hconvC x -
        GameTheory.hilbertProjection C hneC hclC.isComplete hconvC y‖ ^ 2 ≤
      inner ℝ (x - y)
        (GameTheory.hilbertProjection C hneC hclC.isComplete hconvC x -
          GameTheory.hilbertProjection C hneC hclC.isComplete hconvC y) :=
  GameTheory.norm_hilbertProjection_sub_sq_le_inner hneC hclC.isComplete hconvC x y

/-- **Remark 1 (firm nonexpansiveness)**: For all $x, y \in H$,
$\|P_C x - P_C y\|^2 \le \|x - y\|^2 - \|(x - P_C x) - (y - P_C y)\|^2$. -/
theorem norm_hilbertProjection_sub_sq_le_sub_sq {C : Set H} (hneC : C.Nonempty)
    (hclC : IsClosed C) (hconvC : Convex ℝ C) (x y : H) :
    ‖GameTheory.hilbertProjection C hneC hclC.isComplete hconvC x -
        GameTheory.hilbertProjection C hneC hclC.isComplete hconvC y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 -
        ‖(x - GameTheory.hilbertProjection C hneC hclC.isComplete hconvC x) -
          (y - GameTheory.hilbertProjection C hneC hclC.isComplete hconvC y)‖ ^ 2 := by
  set px := GameTheory.hilbertProjection C hneC hclC.isComplete hconvC x
  set py := GameTheory.hilbertProjection C hneC hclC.isComplete hconvC y
  have hmono := norm_hilbertProjection_sub_sq_le_inner_sub hneC hclC hconvC x y
  have hexp : ‖(x - px) - (y - py)‖ ^ 2 =
      ‖x - y‖ ^ 2 - 2 * inner ℝ (x - y) (px - py) + ‖px - py‖ ^ 2 := by
    rw [show (x - px) - (y - py) = (x - y) - (px - py) by abel, norm_sub_sq_real]
  linarith

/-- Specialization of firm nonexpansiveness at $y = p \in C$:
$\|P_C z - p\|^2 \le \|z - p\|^2 - \|z - P_C z\|^2$. -/
theorem norm_hilbertProjection_sub_sq_le_sub_fixed_sq {C : Set H} (hneC : C.Nonempty)
    (hclC : IsClosed C) (hconvC : Convex ℝ C) (z : H) {p : H} (hp : p ∈ C) :
    ‖GameTheory.hilbertProjection C hneC hclC.isComplete hconvC z - p‖ ^ 2 ≤
      ‖z - p‖ ^ 2 -
        ‖z - GameTheory.hilbertProjection C hneC hclC.isComplete hconvC z‖ ^ 2 := by
  have h := norm_hilbertProjection_sub_sq_le_sub_sq hneC hclC hconvC z p
  rwa [GameTheory.hilbertProjection_eq_self hneC hclC.isComplete hconvC hp,
    sub_self, sub_zero] at h

/-- The complement projection $I - P_Q$ is $1$-Lipschitz on $H$. -/
theorem lipschitzWith_one_sub_hilbertProjection {Q : Set H} (hneQ : Q.Nonempty)
    (hclQ : IsClosed Q) (hconvQ : Convex ℝ Q) :
    LipschitzWith 1 (fun z ↦ z - GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ z) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z₁ z₂
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hfirm := norm_hilbertProjection_sub_sq_le_sub_sq hneQ hclQ hconvQ z₁ z₂
  have hsq :
      ‖(z₁ - GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ z₁) -
          (z₂ - GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ z₂)‖ ^ 2 ≤
        ‖z₁ - z₂‖ ^ 2 := by
    linarith [sq_nonneg
      ‖GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ z₁ -
        GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ z₂‖]
  nlinarith [norm_nonneg
    ((z₁ - GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ z₁) -
      (z₂ - GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ z₂)),
    norm_nonneg (z₁ - z₂)]

end ProjectionProperties

section ObjectiveGradient

variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **Lemma 3**: The proximity gradient $\nabla f(x) = A^*(I - P_Q) A x$ is
$\|A\|^2$-Lipschitz continuous. -/
theorem lipschitzWith_sfpGrad (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) :
    LipschitzWith (‖A‖₊ ^ 2) (sfpGrad Q hneQ hclQ hconvQ A) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_pow, coe_nnNorm, dist_eq_norm]
  rw [sfpGrad_def, sfpGrad_def, ← map_sub]
  have hadj : ‖A.adjoint‖ = ‖A‖ := LinearIsometryEquiv.norm_map _ A
  have hcomp := (lipschitzWith_one_sub_hilbertProjection hneQ hclQ hconvQ).dist_le_mul (A x) (A y)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hcomp
  calc ‖A.adjoint ((A x - GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ (A x)) -
          (A y - GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ (A y)))‖
      ≤ ‖A.adjoint‖ *
          ‖(A x - GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ (A x)) -
            (A y - GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ (A y))‖ :=
        A.adjoint.le_opNorm _
    _ ≤ ‖A‖ * ‖A x - A y‖ := by
        rw [hadj]
        exact mul_le_mul_of_nonneg_left hcomp (norm_nonneg _)
    _ ≤ ‖A‖ * (‖A‖ * ‖x - y‖) := by
        rw [← map_sub]
        exact mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
    _ = ‖A‖ ^ 2 * ‖x - y‖ := by ring

/-- Pointwise $\|A\|^2$-Lipschitz bound for `sfpGrad`. -/
theorem norm_sfpGrad_sub_le (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (x y : H₁) :
    ‖sfpGrad Q hneQ hclQ hconvQ A x - sfpGrad Q hneQ hclQ hconvQ A y‖ ≤
      ‖A‖ ^ 2 * ‖x - y‖ := by
  have h := (lipschitzWith_sfpGrad Q hneQ hclQ hconvQ A).dist_le_mul x y
  simpa only [NNReal.coe_pow, coe_nnNorm, dist_eq_norm] using h

private theorem hasFDerivAt_half_norm_sub_hilbertProjection (Q : Set H₂) (hneQ : Q.Nonempty)
    (hclQ : IsClosed Q) (hconvQ : Convex ℝ Q) (z : H₂) :
    HasFDerivAt
      (fun w : H₂ ↦
        (1 / 2 : ℝ) * ‖w - GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ w‖ ^ 2)
      (innerSL ℝ (z - GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ z)) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : H₂) hε] with h hh
  rw [mem_ball_zero_iff] at hh
  set p := GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ z
  set ph := GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ (z + h)
  have hp_mem : p ∈ Q := GameTheory.hilbertProjection_mem Q hneQ hclQ.isComplete hconvQ z
  have hph_mem : ph ∈ Q := GameTheory.hilbertProjection_mem Q hneQ hclQ.isComplete hconvQ (z + h)
  have hupper : ‖z + h - ph‖ ^ 2 ≤ ‖z - p‖ ^ 2 + 2 * inner ℝ (z - p) h + ‖h‖ ^ 2 := by
    have hmin : ‖z + h - ph‖ ^ 2 ≤ ‖z + h - p‖ ^ 2 := by
      simpa [GameTheory.hilbertProjection_eq_self hneQ hclQ.isComplete hconvQ hp_mem] using
        norm_sub_hilbertProjection_sq_le_sub_norm_sq hneQ hclQ hconvQ (z + h) hp_mem
    have hexp : ‖z + h - p‖ ^ 2 = ‖z - p‖ ^ 2 + 2 * inner ℝ (z - p) h + ‖h‖ ^ 2 := by
      rw [show z + h - p = (z - p) + h by abel, norm_add_sq_real]
    linarith
  have hlower : ‖z - p‖ ^ 2 + 2 * inner ℝ (z - p) h - ‖h‖ ^ 2 ≤ ‖z + h - ph‖ ^ 2 := by
    have hmin : ‖z - p‖ ^ 2 ≤ ‖z - ph‖ ^ 2 := by
      simpa [GameTheory.hilbertProjection_eq_self hneQ hclQ.isComplete hconvQ hph_mem] using
        norm_sub_hilbertProjection_sq_le_sub_norm_sq hneQ hclQ hconvQ z hph_mem
    have hexp : ‖z - ph‖ ^ 2 = ‖z + h - ph‖ ^ 2 - 2 * inner ℝ (z + h - ph) h + ‖h‖ ^ 2 := by
      rw [show z - ph = (z + h - ph) - h by abel, norm_sub_sq_real]
    have hlip_p : ‖ph - p‖ ≤ ‖h‖ := by
      have h1 := (GameTheory.lipschitzWith_one_hilbertProjection Q hneQ hclQ.isComplete
        hconvQ).dist_le_mul (z + h) z
      simpa only [NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left] using h1
    have hcs : inner ℝ h (ph - p) ≤ ‖h‖ ^ 2 := by
      calc inner ℝ h (ph - p) ≤ ‖h‖ * ‖ph - p‖ := real_inner_le_norm _ _
        _ ≤ ‖h‖ * ‖h‖ := mul_le_mul_of_nonneg_left hlip_p (norm_nonneg _)
        _ = ‖h‖ ^ 2 := (sq ‖h‖).symm
    have hsplit : inner ℝ (z + h - ph) h = inner ℝ (z - p) h + ‖h‖ ^ 2 - inner ℝ h (ph - p) := by
      have heq : z + h - ph = (z - p) + h - (ph - p) := by abel
      rw [heq, inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq,
        real_inner_comm (ph - p) h]
    linarith
  have habs :
      |(1 / 2 : ℝ) * ‖z + h - ph‖ ^ 2 - (1 / 2 : ℝ) * ‖z - p‖ ^ 2 - inner ℝ (z - p) h| ≤
        (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    rw [abs_le]
    constructor <;> linarith
  simp only [Real.norm_eq_abs, innerSL_apply_apply]
  calc |(1 / 2 : ℝ) * ‖z + h - ph‖ ^ 2 - (1 / 2 : ℝ) * ‖z - p‖ ^ 2 - inner ℝ (z - p) h|
      ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 := habs
    _ ≤ ‖h‖ * ‖h‖ := by
        rw [sq]
        nlinarith [norm_nonneg h]
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

/-- The split-feasibility proximity objective $f(x) = \frac{1}{2}\|(I - P_Q) A x\|^2$ is
Fréchet differentiable everywhere on $H_1$ with gradient $\nabla f(x) = A^*(I - P_Q) A x$. -/
theorem hasFDerivAt_sfpObjective (Q : Set H₂) (hneQ : Q.Nonempty) (hclQ : IsClosed Q)
    (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) (x : H₁) :
    HasFDerivAt (sfpObjective Q hneQ hclQ hconvQ A)
      (innerSL ℝ (sfpGrad Q hneQ hclQ hconvQ A x)) x := by
  have hcomp := (hasFDerivAt_half_norm_sub_hilbertProjection Q hneQ hclQ hconvQ (A x)).comp
    x A.hasFDerivAt
  have hfun :
      (fun w : H₂ ↦
          (1 / 2 : ℝ) *
            ‖w - GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ w‖ ^ 2) ∘ A =
        sfpObjective Q hneQ hclQ hconvQ A := by
    ext w
    exact (sfpObjective_def Q hneQ hclQ hconvQ A w).symm
  rw [hfun] at hcomp
  convert hcomp using 1
  ext v
  simp [sfpGrad_def, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left]

/-- **Descent inequality (Eq. (21))**: For any $x^* \in H_1$ with $A x^* \in Q$ and any
$u \in H_1$, $\langle \nabla f(u), u - x^*\rangle \ge 2 f(u)$. -/
theorem inner_sfpGrad_sub_ge_two_mul_sfpObjective {Q : Set H₂} (hneQ : Q.Nonempty)
    (hclQ : IsClosed Q) (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂) {xStar : H₁}
    (hxQ : A xStar ∈ Q) (u : H₁) :
    2 * sfpObjective Q hneQ hclQ hconvQ A u ≤
      inner ℝ (sfpGrad Q hneQ hclQ hconvQ A u) (u - xStar) := by
  rw [sfpObjective_def, sfpGrad_def, ContinuousLinearMap.adjoint_inner_left, map_sub]
  set p := GameTheory.hilbertProjection Q hneQ hclQ.isComplete hconvQ (A u)
  have hle : inner ℝ (A u - p) (A xStar - p) ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hneQ hclQ.isComplete hconvQ (A u) hxQ
  have hsplit : A u - A xStar = (A u - p) - (A xStar - p) := by abel
  rw [hsplit, inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

/-- If $A x^* \in Q$ for some $x^* \in H_1$ and $\nabla f(u) = 0$, then $f(u) = 0$. -/
theorem sfpObjective_eq_zero_of_sfpGrad_eq_zero {Q : Set H₂} (hneQ : Q.Nonempty)
    (hclQ : IsClosed Q) (hconvQ : Convex ℝ Q) (A : H₁ →L[ℝ] H₂)
    (hex : ∃ xStar : H₁, A xStar ∈ Q) {u : H₁}
    (hgrad : sfpGrad Q hneQ hclQ hconvQ A u = 0) :
    sfpObjective Q hneQ hclQ hconvQ A u = 0 := by
  obtain ⟨xStar, hxQ⟩ := hex
  have hle := inner_sfpGrad_sub_ge_two_mul_sfpObjective hneQ hclQ hconvQ A hxQ u
  rw [hgrad, inner_zero_left] at hle
  have hge := sfpObjective_nonneg Q hneQ hclQ hconvQ A u
  linarith

end ObjectiveGradient

section RealSequenceLemma

private lemma tendsto_zero_of_eventually_antitone {x Γ Ψ Λ Φ : ℕ → ℝ} {N₀ N₁ : ℕ}
    (hN₁ : N₀ ≤ N₁) (hx : ∀ n ≥ N₀, 0 ≤ x n) (hΓ_pos : ∀ n ≥ N₀, 0 < Γ n)
    (hΓ_lt : ∀ n ≥ N₀, Γ n < 1) (hΨ : ∀ n ≥ N₀, 0 ≤ Ψ n)
    (hineq1 : ∀ n ≥ N₀, x (n + 1) ≤ (1 - Γ n) * x n + Γ n * Λ n)
    (hineq2 : ∀ n ≥ N₀, x (n + 1) ≤ x n - Ψ n + Φ n)
    (hΓ_sum : ¬ Summable Γ) (hΦ : Tendsto Φ atTop (𝓝 0))
    (hsubseq : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (Ψ ∘ φ) atTop (𝓝 0) →
      Filter.limsup (fun k ↦ (Λ (φ k) : EReal)) atTop ≤ 0)
    (hant : ∀ n ≥ N₁, x (n + 1) ≤ x n) :
    Tendsto x atTop (𝓝 0) := by
  let y : ℕ → ℝ := fun k ↦ x (k + N₁)
  have hy_ant : Antitone y := antitone_nat_of_succ_le fun k ↦ by
    simpa only [y, Nat.succ_add] using hant (k + N₁) (Nat.le_add_left N₁ k)
  have hy_bdd : BddBelow (Set.range y) := ⟨0, by
    rintro _ ⟨k, rfl⟩
    exact hx (k + N₁) (hN₁.trans (Nat.le_add_left N₁ k))⟩
  have hxL : Tendsto x atTop (𝓝 (⨅ k, y k)) :=
    (tendsto_add_atTop_iff_nat N₁).mp (tendsto_atTop_ciInf hy_ant hy_bdd)
  set L : ℝ := ⨅ k, y k
  have hL_nonneg : 0 ≤ L :=
    ge_of_tendsto hxL (eventually_atTop.mpr ⟨N₀, fun n hn ↦ hx n hn⟩)
  have hΨ_zero : Tendsto Ψ atTop (𝓝 0) := by
    have hupper : Tendsto (fun n ↦ x n - x (n + 1) + Φ n) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n ↦ x n - x (n + 1)) atTop (𝓝 (L - L)) :=
        hxL.sub ((tendsto_add_atTop_iff_nat 1).mpr hxL)
      simpa using hsub.add hΦ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (eventually_atTop.mpr ⟨N₁, fun n hn ↦ hΨ n (hN₁.trans hn)⟩)
      (eventually_atTop.mpr ⟨N₁, fun n hn ↦ by linarith [hineq2 n (hN₁.trans hn)]⟩)
  have hlimsup_Λ : Filter.limsup (fun n ↦ (Λ n : EReal)) atTop ≤ 0 := by
    simpa using hsubseq id strictMono_id (by simpa using hΨ_zero)
  have hL_le : L ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hev_ereal : ∀ᶠ n in atTop, (Λ n : EReal) < (ε : EReal) :=
      (Filter.limsup_le_iff).mp hlimsup_Λ (ε : EReal) (EReal.coe_pos.mpr hε)
    have hev : ∀ᶠ n in atTop, Λ n < ε :=
      hev_ereal.mono fun _ hn ↦ EReal.coe_lt_coe_iff.mp hn
    obtain ⟨N₂', hN₂'⟩ := eventually_atTop.mp hev
    set N₂ : ℕ := max N₁ N₂'
    have hN₂_N₀ : N₀ ≤ N₂ := hN₁.trans (le_max_left N₁ N₂')
    set C₀ : ℝ := max 0 (x N₂ - ε)
    have hC₀ : 0 ≤ C₀ := le_max_left 0 _
    have hind : ∀ k : ℕ,
        x (N₂ + k) - ε ≤ C₀ * Real.exp (- ∑ i ∈ Finset.range k, Γ (N₂ + i)) := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.add_zero, Finset.range_zero, Finset.sum_empty, neg_zero, Real.exp_zero,
          mul_one]
        exact le_max_right 0 _
      | succ k ih =>
        have hn : N₀ ≤ N₂ + k := hN₂_N₀.trans (Nat.le_add_right N₂ k)
        have hn2 : N₂' ≤ N₂ + k := (le_max_right N₁ N₂').trans (Nat.le_add_right N₂ k)
        have hΓ0 : 0 < Γ (N₂ + k) := hΓ_pos (N₂ + k) hn
        have hΓ1 : Γ (N₂ + k) < 1 := hΓ_lt (N₂ + k) hn
        have h1Γ : 0 < 1 - Γ (N₂ + k) := sub_pos.mpr hΓ1
        have hexp_le : 1 - Γ (N₂ + k) ≤ Real.exp (-Γ (N₂ + k)) := by
          linarith [Real.add_one_le_exp (-Γ (N₂ + k))]
        have hstep : x (N₂ + (k + 1)) - ε ≤ (1 - Γ (N₂ + k)) * (x (N₂ + k) - ε) := by
          have h1 := hineq1 (N₂ + k) hn
          have hΛ : Λ (N₂ + k) < ε := hN₂' (N₂ + k) hn2
          rw [← Nat.add_assoc]
          nlinarith
        calc x (N₂ + (k + 1)) - ε
            ≤ (1 - Γ (N₂ + k)) * (x (N₂ + k) - ε) := hstep
          _ ≤ (1 - Γ (N₂ + k)) * (C₀ * Real.exp (- ∑ i ∈ Finset.range k, Γ (N₂ + i))) :=
              mul_le_mul_of_nonneg_left ih h1Γ.le
          _ ≤ Real.exp (-Γ (N₂ + k)) * (C₀ * Real.exp (- ∑ i ∈ Finset.range k, Γ (N₂ + i))) :=
              mul_le_mul_of_nonneg_right hexp_le (mul_nonneg hC₀ (Real.exp_nonneg _))
          _ = C₀ * Real.exp (- ∑ i ∈ Finset.range (k + 1), Γ (N₂ + i)) := by
              rw [Finset.sum_range_succ, neg_add, Real.exp_add]
              ring
    have hnot_sum : ¬ Summable (fun i ↦ Γ (N₂ + i)) := by
      have h := (summable_nat_add_iff N₂).not.mpr hΓ_sum
      simpa only [Nat.add_comm] using h
    have hsum_top : Tendsto (fun k ↦ ∑ i ∈ Finset.range k, Γ (N₂ + i)) atTop atTop :=
      not_summable_iff_tendsto_nat_atTop_of_nonneg
        (fun i ↦ (hΓ_pos (N₂ + i) (hN₂_N₀.trans (Nat.le_add_right N₂ i))).le) |>.mp hnot_sum
    have hrhs : Tendsto (fun k ↦ C₀ * Real.exp (- ∑ i ∈ Finset.range k, Γ (N₂ + i)))
        atTop (𝓝 0) := by
      have hexp := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_top)
      simpa using hexp.const_mul C₀
    have hlhs : Tendsto (fun k ↦ x (N₂ + k) - ε) atTop (𝓝 (L - ε)) := by
      have hshift : Tendsto (fun k ↦ x (k + N₂)) atTop (𝓝 L) :=
        (tendsto_add_atTop_iff_nat N₂).mpr hxL
      simpa only [Nat.add_comm] using hshift.sub_const ε
    have hlim : L - ε ≤ 0 := le_of_tendsto_of_tendsto' hlhs hrhs hind
    linarith
  have hLeq : L = 0 := le_antisymm hL_le hL_nonneg
  rwa [hLeq] at hxL

private lemma tendsto_zero_of_frequently_lt {x Γ Ψ Λ Φ : ℕ → ℝ} {N₀ : ℕ}
    (hx : ∀ n ≥ N₀, 0 ≤ x n) (hΓ_pos : ∀ n ≥ N₀, 0 < Γ n)
    (hΓ_lt : ∀ n ≥ N₀, Γ n < 1) (hΨ : ∀ n ≥ N₀, 0 ≤ Ψ n)
    (hineq1 : ∀ n ≥ N₀, x (n + 1) ≤ (1 - Γ n) * x n + Γ n * Λ n)
    (hineq2 : ∀ n ≥ N₀, x (n + 1) ≤ x n - Ψ n + Φ n)
    (hΦ : Tendsto Φ atTop (𝓝 0))
    (hsubseq : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (Ψ ∘ φ) atTop (𝓝 0) →
      Filter.limsup (fun k ↦ (Λ (φ k) : EReal)) atTop ≤ 0)
    (hfreq : ∀ m ≥ N₀, ∃ n ≥ m, x n < x (n + 1)) :
    Tendsto x atTop (𝓝 0) := by
  classical
  obtain ⟨N₁, hN₁, hxN₁⟩ := hfreq N₀ le_rfl
  let τ : ℕ → ℕ := fun n ↦ Nat.findGreatest (fun k ↦ x k < x (k + 1)) n
  have hτ_ge : ∀ n ≥ N₁, N₁ ≤ τ n := fun n hn ↦
    Nat.le_findGreatest (P := fun k ↦ x k < x (k + 1)) hn hxN₁
  have hτ_le : ∀ n, τ n ≤ n := fun n ↦ Nat.findGreatest_le n
  have hτ_lt : ∀ n ≥ N₁, x (τ n) < x (τ n + 1) := fun n hn ↦
    Nat.findGreatest_spec (P := fun k ↦ x k < x (k + 1)) hn hxN₁
  have hτ_max : ∀ n ≥ N₁, ∀ k, τ n < k → k ≤ n → x (k + 1) ≤ x k := by
    intro n _ k hk1 hk2
    by_contra hnot
    push Not at hnot
    exact Nat.findGreatest_is_greatest (P := fun k ↦ x k < x (k + 1)) hk1 hk2 hnot
  have hx_le_succ : ∀ n ≥ N₁, x n ≤ x (τ n + 1) := by
    intro n hn
    have hstep : ∀ d : ℕ, τ n + 1 + d ≤ n → x (τ n + 1 + d) ≤ x (τ n + 1) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hd' : τ n + 1 + d ≤ n := by omega
        have hk_gt : τ n < τ n + 1 + d := by omega
        calc x (τ n + 1 + (d + 1))
            = x ((τ n + 1 + d) + 1) := by ring_nf
          _ ≤ x (τ n + 1 + d) := hτ_max n hn (τ n + 1 + d) hk_gt hd'
          _ ≤ x (τ n + 1) := ih hd'
    rcases eq_or_lt_of_le (hτ_le n) with heq | hlt
    · have h1 := hτ_lt n hn
      rw [heq] at h1 ⊢
      exact h1.le
    · have hdecomp : τ n + 1 + (n - (τ n + 1)) = n := by omega
      have hres := hstep (n - (τ n + 1)) (by omega)
      rwa [hdecomp] at hres
  have hτ_top : Tendsto τ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨m, hm1, hm2⟩ := hfreq (max B N₁) (hN₁.trans (le_max_right B N₁))
    refine ⟨m, fun n hn ↦ (le_max_left B N₁).trans ?_⟩
    exact hm1.trans (Nat.le_findGreatest (P := fun k ↦ x k < x (k + 1)) hn hm2)
  have hΨτ : Tendsto (fun n ↦ Ψ (τ n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hΦ.comp hτ_top)
      (eventually_atTop.mpr ⟨N₁, fun n hn ↦ hΨ (τ n) (hN₁.trans (hτ_ge n hn))⟩)
      (eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩)
    have h2 := hineq2 (τ n) (hN₁.trans (hτ_ge n hn))
    have hlt := hτ_lt n hn
    dsimp only [Function.comp_def]
    linarith
  have hxτ_lt_Λτ : ∀ n ≥ N₁, x (τ n) < Λ (τ n) := by
    intro n hn
    have hτN₀ : N₀ ≤ τ n := hN₁.trans (hτ_ge n hn)
    have h1 := hineq1 (τ n) hτN₀
    have hlt := hτ_lt n hn
    have hΓp := hΓ_pos (τ n) hτN₀
    have hmul : Γ (τ n) * x (τ n) < Γ (τ n) * Λ (τ n) := by linarith
    exact (mul_lt_mul_iff_right₀ hΓp).mp hmul
  have hev_lt : ∀ ε > 0, ∀ᶠ n in atTop, Λ (τ n) < ε := by
    intro ε hε
    by_contra hnot
    rw [Filter.not_eventually] at hnot
    have hfreq_eps : ∃ᶠ n in atTop, ε ≤ Λ (τ n) := hnot.mono fun _ hn ↦ not_lt.mp hn
    have hex_step : ∀ B : ℕ, ∃ n ≥ B, τ B < τ n ∧ ε ≤ Λ (τ n) := by
      intro B
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hτ_top.eventually_gt_atTop (τ B))
      obtain ⟨n, hn1, hn2⟩ := frequently_atTop.mp hfreq_eps (max B K)
      exact ⟨n, (le_max_left B K).trans hn1, hK n ((le_max_right B K).trans hn1), hn2⟩
    let ψ : ℕ → ℕ := Nat.rec (frequently_atTop.mp hfreq_eps N₁).choose
      (fun _ prev ↦ (hex_step prev).choose)
    have hψ_val : ∀ k, ε ≤ Λ (τ (ψ k)) := by
      intro k
      induction k with
      | zero => exact (frequently_atTop.mp hfreq_eps N₁).choose_spec.2
      | succ k _ => exact (hex_step (ψ k)).choose_spec.2.2
    have hφ_strict : StrictMono (τ ∘ ψ) := strictMono_nat_of_lt_succ fun k ↦
      (hex_step (ψ k)).choose_spec.2.1
    have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ by
      have h1 := (hex_step (ψ k)).choose_spec.1
      have h2 := (hex_step (ψ k)).choose_spec.2.1
      rcases eq_or_lt_of_le h1 with heq | hlt
      · nth_rw 1 [heq] at h2
        exact absurd h2 (lt_irrefl _)
      · exact hlt
    have hφ_Ψ : Tendsto (Ψ ∘ (τ ∘ ψ)) atTop (𝓝 0) :=
      hΨτ.comp hψ_strict.tendsto_atTop
    have hφ_limsup := hsubseq (τ ∘ ψ) hφ_strict hφ_Ψ
    have hev_k : ∀ᶠ k in atTop, (Λ (τ (ψ k)) : EReal) < (ε : EReal) :=
      (Filter.limsup_le_iff).mp hφ_limsup (ε : EReal) (EReal.coe_pos.mpr hε)
    obtain ⟨K, hK⟩ := eventually_atTop.mp hev_k
    exact not_lt.mpr (hψ_val K) (EReal.coe_lt_coe_iff.mp (hK K le_rfl))
  have hxτ_zero : Tendsto (fun n ↦ x (τ n)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hev_lt ε hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
    have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
    have hx0 : 0 ≤ x (τ n) := hx (τ n) (hN₁.trans (hτ_ge n hn1))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
    exact (hxτ_lt_Λτ n hn1).trans (hN₂ n hn2)
  have hmax_zero : Tendsto (fun n ↦ max 0 (Λ (τ n))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hev_lt ε hε)
    refine ⟨N₂, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left 0 _)]
    exact max_lt hε (hN₂ n hn)
  have hsum_zero : Tendsto (fun n ↦ x (τ n) + max 0 (Λ (τ n))) atTop (𝓝 0) := by
    simpa using hxτ_zero.add hmax_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    (eventually_atTop.mpr ⟨N₁, fun n hn ↦ hx n (hN₁.trans hn)⟩)
    (eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩)
  have hτN₀ : N₀ ≤ τ n := hN₁.trans (hτ_ge n hn)
  have hx0 : 0 ≤ x (τ n) := hx (τ n) hτN₀
  have hΓ0 : 0 ≤ Γ (τ n) := (hΓ_pos (τ n) hτN₀).le
  have hΓ1 : Γ (τ n) ≤ 1 := (hΓ_lt (τ n) hτN₀).le
  have h1Γ0 : 0 ≤ 1 - Γ (τ n) := sub_nonneg.mpr hΓ1
  have h1Γ1 : 1 - Γ (τ n) ≤ 1 := sub_le_self 1 hΓ0
  calc x n ≤ x (τ n + 1) := hx_le_succ n hn
    _ ≤ (1 - Γ (τ n)) * x (τ n) + Γ (τ n) * Λ (τ n) := hineq1 (τ n) hτN₀
    _ ≤ 1 * x (τ n) + Γ (τ n) * max (0 : ℝ) (Λ (τ n)) :=
        add_le_add (mul_le_mul_of_nonneg_right h1Γ1 hx0)
          (mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) _) hΓ0)
    _ ≤ 1 * x (τ n) + 1 * max (0 : ℝ) (Λ (τ n)) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hΓ1 (le_max_left (0 : ℝ) _)) _
    _ = x (τ n) + max (0 : ℝ) (Λ (τ n)) := by ring

/-- **Lemma 4 (He–Yang sequence convergence lemma)**: Let $\{x_n\}$ be a sequence of nonnegative
real numbers satisfying
$$x_{n+1} \le (1 - \Gamma_n) x_n + \Gamma_n \Lambda_n \quad\text{and}\quad
x_{n+1} \le x_n - \Psi_n + \Phi_n$$
for $n \ge N_0$, where $\Gamma_n \in (0, 1)$, $\Psi_n \ge 0$, $\sum_n \Gamma_n = \infty$,
$\Phi_n \to 0$, and $\lim_{k \to \infty} \Psi_{n_k} = 0$ implies
$\limsup_{k \to \infty} \Lambda_{n_k} \le 0$ for every subsequence $\{n_k\}$. Then
$\lim_{n \to \infty} x_n = 0$. -/
theorem tendsto_zero_of_two_ineq {x Γ Ψ Λ Φ : ℕ → ℝ} {N₀ : ℕ}
    (hx : ∀ n ≥ N₀, 0 ≤ x n) (hΓ_pos : ∀ n ≥ N₀, 0 < Γ n)
    (hΓ_lt : ∀ n ≥ N₀, Γ n < 1) (hΨ : ∀ n ≥ N₀, 0 ≤ Ψ n)
    (hineq1 : ∀ n ≥ N₀, x (n + 1) ≤ (1 - Γ n) * x n + Γ n * Λ n)
    (hineq2 : ∀ n ≥ N₀, x (n + 1) ≤ x n - Ψ n + Φ n)
    (hΓ_sum : ¬ Summable Γ) (hΦ : Tendsto Φ atTop (𝓝 0))
    (hsubseq : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (Ψ ∘ φ) atTop (𝓝 0) →
      Filter.limsup (fun k ↦ (Λ (φ k) : EReal)) atTop ≤ 0) :
    Tendsto x atTop (𝓝 0) := by
  by_cases hant : ∃ N₁ ≥ N₀, ∀ n ≥ N₁, x (n + 1) ≤ x n
  · obtain ⟨N₁, hN₁, hant⟩ := hant
    exact tendsto_zero_of_eventually_antitone hN₁ hx hΓ_pos hΓ_lt hΨ hineq1 hineq2
      hΓ_sum hΦ hsubseq hant
  · push Not at hant
    exact tendsto_zero_of_frequently_lt hx hΓ_pos hΓ_lt hΨ hineq1 hineq2
      hΦ hsubseq hant

end RealSequenceLemma

end Papers.arxiv_2404_04309
