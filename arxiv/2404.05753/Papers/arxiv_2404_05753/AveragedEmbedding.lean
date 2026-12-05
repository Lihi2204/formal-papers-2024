module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasile Berinde, "On a useful lemma that
   relates quasi-nonexpansive and demicontractive mappings in Hilbert spaces", arXiv:2404.05753
   (v1), https://arxiv.org/abs/2404.05753. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2404_05753.MappingClasses

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Krasnoselskii Averaged Embedding of Demicontractive Mappings in Hilbert Spaces

This module formalizes the Hilbert-space averaged perturbation theory of Sections 3 and 4 of
`arXiv:2404.05753v1` under standard Lean axioms:

- Inner-product characterizations of $k$-demicontractive mappings and the intermediate quadratic
  displacement bounds for the Krasnoselskii averaged operator $T_\lambda = (1 - \lambda) I +
  \lambda T$.
- Embedding of $k$-demicontractive self-mappings into the quasi-nonexpansive class $\mathcal{QNE}$
  via $T_\lambda$ for $\lambda \in (0, 1 - k)$ and Moudafi's closed endpoint $\lambda \in
  (0, 1 - k]$, together with sharpness of the threshold $1 - k$ witnessed on $[0, 1]$ by
  `piecewiseConstMap` ($k = 2 / 3$, $1 - k = 1 / 3$).
- Mărușter's condition (A), Moore's Hilbert-space identity, the exact parameter correspondence
  $\lambda = (1 - k) / 2$ identifying $\mathcal{DC}$ with `marusterConditionAClass`, and
  Mărușter's $0 < t < 2 \lambda$ averaging theorem.
- Krasnoselskii–Mann iteration `mannIter`, its exact rescaling reduction $x_{n + 1} = (1 -
  \alpha_n) x_n + \alpha_n T x_n = (1 - \alpha_n / \lambda) x_n + (\alpha_n / \lambda) T_\lambda
  x_n$ to quasi-nonexpansive Mann iteration, fixed-point distance antitonicity, and the
  Browder–Petryshyn counterpart embedding $\mathcal{SPC}$ into $\mathcal{NE}$.
- A non-degenerate infinite-dimensional real Hilbert space benchmark on the unit closed ball of
  $\ell^2(\mathbb{N}, \mathbb{R})$ belonging to $\mathcal{DC} \setminus (\mathcal{QNE} \cup
  \mathcal{SPC} \cup \mathcal{NE})$ whose Krasnoselskii averages for $\lambda \in (0, 1 / 3)$ lie in
  $\mathcal{QNE}$.

## Main declarations

- `norm_sub_sq_le_iff_inner_sub_le`, `isDemicontractiveOn_iff_inner`,
  `isKDemicontractiveOn_iff_inner`, `norm_krasnoselskiiAvg_sub_sq_eq_inner`,
  `norm_krasnoselskiiAvg_sub_sq_le_of_isDemicontractiveOn`,
  `norm_krasnoselskiiAvg_sub_sq_le_avg_residual`
- `IsKDemicontractiveOn.isQuasiNonexpansiveOn_krasnoselskiiAvg`,
  `krasnoselskiiAvg_mem_quasiNonexpansiveClass`, `norm_krasnoselskiiAvg_sub_sq_le_moudafi`,
  `krasnoselskiiAvg_mem_quasiNonexpansiveClass_Ioc`,
  `exists_krasnoselskiiAvg_mem_quasiNonexpansiveClass_of_mem_demicontractiveClass`,
  `not_isQuasiNonexpansiveOn_krasnoselskiiAvg_piecewiseConstMap_of_gt`,
  `krasnoselskiiAvg_piecewiseConstMap_notMem_quasiNonexpansiveClass_of_gt`
- `IsMarusterConditionAOn`, `isMarusterConditionAOn_def`, `isMarusterConditionAOn_iff`,
  `IsMarusterConditionAOn.mono_const`, `marusterConditionAClass`, `marusterConditionAClass_def`,
  `mem_marusterConditionAClass_iff`, `moore_hilbert_identity`,
  `isDemicontractiveOn_iff_isMarusterConditionAOn`,
  `isMarusterConditionAOn_iff_isDemicontractiveOn`,
  `isKDemicontractiveOn_iff_isMarusterConditionAOn`,
  `exists_isKDemicontractiveOn_iff_exists_isMarusterConditionAOn`,
  `demicontractiveClass_eq_marusterConditionAClass`,
  `norm_krasnoselskiiAvg_sub_sq_le_of_isMarusterConditionAOn`,
  `IsMarusterConditionAOn.isQuasiNonexpansiveOn_krasnoselskiiAvg`,
  `IsMarusterConditionAOn.isQuasiNonexpansiveOn_krasnoselskiiAvg_Ioc`,
  `krasnoselskiiAvg_mem_quasiNonexpansiveClass_of_isMarusterConditionAOn`
- `mannIter`, `mannIter_def`, `mannIter_zero`, `mannIter_succ`, `mannIter_mem`,
  `mannIter_eq_mannIter_krasnoselskiiAvg`,
  `antitone_norm_mannIter_sub_of_mem_quasiNonexpansiveClass`,
  `antitone_norm_mannIter_sub_of_isKDemicontractiveOn`,
  `krasnoselskiiAvg_mem_nonexpansiveClass`,
  `exists_krasnoselskiiAvg_mem_nonexpansiveClass_of_mem_strictlyPseudocontractiveClass`
- `l2BasisZero`, `l2UnitBallMap`, `not_finiteDimensional_l2`, `fixedPointsOn_l2UnitBallMap`,
  `isKDemicontractiveOn_l2UnitBallMap`, `isMarusterConditionAOn_l2UnitBallMap`,
  `l2UnitBallMap_mem_demicontractiveClass`, `l2UnitBallMap_notMem_quasiNonexpansiveClass`,
  `l2UnitBallMap_notMem_strictlyPseudocontractiveClass`, `l2UnitBallMap_notMem_nonexpansiveClass`,
  `krasnoselskiiAvg_l2UnitBallMap_mem_quasiNonexpansiveClass`

## Source correspondence

Anchored to `CMI_2024_1_Lemma.tex` (`arXiv:2404.05753v1`):
- `\label{lem2}` (`CMI_2024_1_Lemma.tex:328-366`): `norm_sub_sq_le_iff_inner_sub_le`,
  `isDemicontractiveOn_iff_inner`, `isKDemicontractiveOn_iff_inner`,
  `norm_krasnoselskiiAvg_sub_sq_eq_inner`,
  `norm_krasnoselskiiAvg_sub_sq_le_of_isDemicontractiveOn`,
  `norm_krasnoselskiiAvg_sub_sq_le_avg_residual`,
  `IsKDemicontractiveOn.isQuasiNonexpansiveOn_krasnoselskiiAvg`,
  `krasnoselskiiAvg_mem_quasiNonexpansiveClass`,
  `not_isQuasiNonexpansiveOn_krasnoselskiiAvg_piecewiseConstMap_of_gt`,
  `krasnoselskiiAvg_piecewiseConstMap_notMem_quasiNonexpansiveClass_of_gt`
- `\label{def2}` and `\label{eq1}` (`CMI_2024_1_Lemma.tex:145, 377-392`):
  `IsMarusterConditionAOn`, `marusterConditionAClass`, `moore_hilbert_identity`,
  `isDemicontractiveOn_iff_isMarusterConditionAOn`,
  `isMarusterConditionAOn_iff_isDemicontractiveOn`,
  `isKDemicontractiveOn_iff_isMarusterConditionAOn`,
  `exists_isKDemicontractiveOn_iff_exists_isMarusterConditionAOn`,
  `demicontractiveClass_eq_marusterConditionAClass`
- Mărușter's averaging derivation (`CMI_2024_1_Lemma.tex:401-416`):
  `norm_krasnoselskiiAvg_sub_sq_le_of_isMarusterConditionAOn`,
  `IsMarusterConditionAOn.isQuasiNonexpansiveOn_krasnoselskiiAvg`,
  `IsMarusterConditionAOn.isQuasiNonexpansiveOn_krasnoselskiiAvg_Ioc`,
  `krasnoselskiiAvg_mem_quasiNonexpansiveClass_of_isMarusterConditionAOn`
- Moudafi's closed-endpoint derivation (`CMI_2024_1_Lemma.tex:433-446`):
  `norm_krasnoselskiiAvg_sub_sq_le_moudafi`, `krasnoselskiiAvg_mem_quasiNonexpansiveClass_Ioc`,
  `exists_krasnoselskiiAvg_mem_quasiNonexpansiveClass_of_mem_demicontractiveClass`
- Krasnoselskii–Mann reduction & Browder–Petryshyn counterpart
  (`CMI_2024_1_Lemma.tex:101, 324, 394, 460-470, 477, 487`):
  `mannIter`, `mannIter_eq_mannIter_krasnoselskiiAvg`,
  `antitone_norm_mannIter_sub_of_mem_quasiNonexpansiveClass`,
  `antitone_norm_mannIter_sub_of_isKDemicontractiveOn`, `krasnoselskiiAvg_mem_nonexpansiveClass`,
  `exists_krasnoselskiiAvg_mem_nonexpansiveClass_of_mem_strictlyPseudocontractiveClass`
-/

@[expose] public section

namespace Papers.arxiv_2404_05753

/-! ### Inner-Product Characterization and Proof-Step Quadratic Bounds -/

section InnerProductQuadraticBounds

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a real inner product space, the quadratic inequality
$\|T(x) - y\|^2 \le \|x - y\|^2 + k \|x - T(x)\|^2$ is equivalent to the inner-product bound
$\langle T(x) - x, x - y \rangle \le \frac{k - 1}{2} \|x - T(x)\|^2$. -/
theorem norm_sub_sq_le_iff_inner_sub_le (k : ℝ) (T : H → H) (x y : H) :
    ‖T x - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 + k * ‖x - T x‖ ^ 2 ↔
      ⟪T x - x, x - y⟫_ℝ ≤ ((k - 1) / 2) * ‖x - T x‖ ^ 2 := by
  have hadd : ‖T x - y‖ ^ 2 = ‖x - T x‖ ^ 2 + 2 * ⟪T x - x, x - y⟫_ℝ + ‖x - y‖ ^ 2 := by
    rw [show T x - y = (T x - x) + (x - y) by abel, norm_add_sq_real, norm_sub_rev (T x) x]
  rw [hadd]
  constructor <;> intro h <;> linarith

/-- Inner-product characterization of `IsDemicontractiveOn C k T` in a real inner product space:
$C \cap \mathrm{Fix}(T)$ is nonempty, $k < 1$, and
$\langle T(x) - x, x - y \rangle \le \frac{k - 1}{2} \|x - T(x)\|^2$ for all $x \in C$ and
$y \in C \cap \mathrm{Fix}(T)$. -/
theorem isDemicontractiveOn_iff_inner {C : Set H} {k : ℝ} {T : H → H} :
    IsDemicontractiveOn C k T ↔ (fixedPointsOn C T).Nonempty ∧ k < 1 ∧
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ fixedPointsOn C T →
        ⟪T x - x, x - y⟫_ℝ ≤ ((k - 1) / 2) * ‖x - T x‖ ^ 2 := by
  rw [isDemicontractiveOn_iff]
  simp only [norm_sub_sq_le_iff_inner_sub_le]

/-- Inner-product characterization of `IsKDemicontractiveOn C k T` in a real inner product space:
$C \cap \mathrm{Fix}(T)$ is nonempty, $0 < k < 1$, and
$\langle T(x) - x, x - y \rangle \le \frac{k - 1}{2} \|x - T(x)\|^2$ for all $x \in C$ and
$y \in C \cap \mathrm{Fix}(T)$. -/
theorem isKDemicontractiveOn_iff_inner {C : Set H} {k : ℝ} {T : H → H} :
    IsKDemicontractiveOn C k T ↔ (fixedPointsOn C T).Nonempty ∧ 0 < k ∧ k < 1 ∧
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ fixedPointsOn C T →
        ⟪T x - x, x - y⟫_ℝ ≤ ((k - 1) / 2) * ‖x - T x‖ ^ 2 := by
  rw [isKDemicontractiveOn_iff_isDemicontractiveOn, isDemicontractiveOn_iff_inner]
  tauto

/-- Norm-square expansion for the Krasnoselskii averaged operator $T_\lambda$:
$\|T_\lambda(x) - y\|^2 = \|x - y\|^2 + 2\lambda \langle T(x) - x, x - y \rangle +
\lambda^2 \|T(x) - x\|^2$. -/
theorem norm_krasnoselskiiAvg_sub_sq_eq_inner (lam : ℝ) (T : H → H) (x y : H) :
    ‖krasnoselskiiAvg lam T x - y‖ ^ 2 =
      ‖x - y‖ ^ 2 + 2 * lam * ⟪T x - x, x - y⟫_ℝ + lam ^ 2 * ‖T x - x‖ ^ 2 := by
  have hsub : krasnoselskiiAvg lam T x - y = lam • (T x - x) + (x - y) := by
    rw [← krasnoselskiiAvg_sub_self]; abel
  rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
  ring

/-- Quadratic displacement bound for $T_\lambda$ when $T$ is $k$-demicontractive on $C$ and
$\lambda \ge 0$: for all $x \in C$ and $y \in C \cap \mathrm{Fix}(T)$,
$\|T_\lambda(x) - y\|^2 \le \|x - y\|^2 + (\lambda^2 + \lambda k - \lambda) \|T(x) - x\|^2$. -/
theorem norm_krasnoselskiiAvg_sub_sq_le_of_isDemicontractiveOn {C : Set H} {k : ℝ} {T : H → H}
    (hT : IsDemicontractiveOn C k T) {lam : ℝ} (hlam : 0 ≤ lam) {x : H} (hx : x ∈ C) {y : H}
    (hy : y ∈ fixedPointsOn C T) :
    ‖krasnoselskiiAvg lam T x - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 + (lam ^ 2 + lam * k - lam) * ‖T x - x‖ ^ 2 := by
  have hinner := (isDemicontractiveOn_iff_inner.mp hT).2.2 hx hy
  rw [norm_sub_rev x (T x)] at hinner
  have hmul : 2 * lam * ⟪T x - x, x - y⟫_ℝ ≤ 2 * lam * (((k - 1) / 2) * ‖T x - x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hinner (mul_nonneg zero_le_two hlam)
  rw [norm_krasnoselskiiAvg_sub_sq_eq_inner]
  linarith

/-- Residual-rescaled quadratic bound for $T_\lambda$ when $T$ is $k$-demicontractive on $C$ and
$\lambda > 0$: for all $x \in C$ and $y \in C \cap \mathrm{Fix}(T)$,
$\|T_\lambda(x) - y\|^2 \le \|x - y\|^2 +
\frac{\lambda^2 + \lambda k - \lambda}{\lambda^2} \|T_\lambda(x) - x\|^2$. -/
theorem norm_krasnoselskiiAvg_sub_sq_le_avg_residual {C : Set H} {k : ℝ} {T : H → H}
    (hT : IsDemicontractiveOn C k T) {lam : ℝ} (hlam : 0 < lam) {x : H} (hx : x ∈ C) {y : H}
    (hy : y ∈ fixedPointsOn C T) :
    ‖krasnoselskiiAvg lam T x - y‖ ^ 2 ≤
      ‖x - y‖ ^ 2 +
        ((lam ^ 2 + lam * k - lam) / lam ^ 2) * ‖krasnoselskiiAvg lam T x - x‖ ^ 2 := by
  have hres : ‖krasnoselskiiAvg lam T x - x‖ ^ 2 = lam ^ 2 * ‖T x - x‖ ^ 2 := by
    rw [krasnoselskiiAvg_sub_self, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
  rw [hres, ← mul_assoc, div_mul_cancel₀ _ hlam2]
  exact norm_krasnoselskiiAvg_sub_sq_le_of_isDemicontractiveOn hT hlam.le hx hy

end InnerProductQuadraticBounds

/-! ### Averaged Embedding into Quasi-Nonexpansive Mappings, Moudafi Endpoint, and Sharpness -/

section AveragedEmbedding

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If $T$ is $k$-demicontractive on $C \subseteq H$ ($0 < k < 1$), then for every
$\lambda \in (0, 1 - k)$ the Krasnoselskii averaged operator $T_\lambda$ is quasi-nonexpansive on
$C$. -/
theorem IsKDemicontractiveOn.isQuasiNonexpansiveOn_krasnoselskiiAvg {C : Set H} {k : ℝ}
    {T : H → H} (hT : IsKDemicontractiveOn C k T) {lam : ℝ} (hlam : lam ∈ Set.Ioo 0 (1 - k)) :
    IsQuasiNonexpansiveOn C (_root_.krasnoselskiiAvg lam T) :=
  (isKDemicontractiveOn_iff_isDemicontractiveOn.mp hT).2.isQuasiNonexpansiveOn_krasnoselskiiAvg
    ⟨hlam.1, hlam.2.le⟩

/-- Averaged embedding of $k$-demicontractive self-mappings into $\mathcal{QNE}$: on any convex
subset $C \subseteq H$, if $T : C \to C$ satisfies `IsKDemicontractiveOn C k T` and
$\lambda \in (0, 1 - k)$, then $T_\lambda \in \mathcal{QNE}(C)$. -/
theorem krasnoselskiiAvg_mem_quasiNonexpansiveClass {C : Set H} (hC : Convex ℝ C) {T : H → H}
    (hMaps : Set.MapsTo T C C) {k : ℝ} (hT : IsKDemicontractiveOn C k T) {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 (1 - k)) :
    krasnoselskiiAvg lam T ∈ quasiNonexpansiveClass C := by
  have hk0 : 0 < k := (isKDemicontractiveOn_iff.mp hT).2.1
  have hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 1 := ⟨hlam.1.le, by linarith [hlam.2]⟩
  exact mem_quasiNonexpansiveClass_iff.mpr
    ⟨mapsTo_krasnoselskiiAvg hC hMaps hlam_Icc, hT.isQuasiNonexpansiveOn_krasnoselskiiAvg hlam⟩

/-- Moudafi's factored quadratic inequality for $k$-demicontractive mappings: for $w \ge 0$,
$x \in C$, and $q \in C \cap \mathrm{Fix}(T)$,
$\|T_w(x) - q\|^2 \le \|x - q\|^2 - w (1 - k - w) \|T(x) - x\|^2$. -/
theorem norm_krasnoselskiiAvg_sub_sq_le_moudafi {C : Set H} {k : ℝ} {T : H → H}
    (hT : IsDemicontractiveOn C k T) {w : ℝ} (hw : 0 ≤ w) {x : H} (hx : x ∈ C) {q : H}
    (hq : q ∈ fixedPointsOn C T) :
    ‖krasnoselskiiAvg w T x - q‖ ^ 2 ≤ ‖x - q‖ ^ 2 - w * (1 - k - w) * ‖T x - x‖ ^ 2 :=
  (norm_krasnoselskiiAvg_sub_sq_le_of_isDemicontractiveOn hT hw hx hq).trans_eq (by ring)

/-- Moudafi's closed-endpoint averaged embedding: on a convex subset $C \subseteq H$, if
$T(C) \subseteq C$, $0 \le k$, $T$ is $k$-demicontractive on $C$, and $w \in (0, 1 - k]$, then
$T_w \in \mathcal{QNE}(C)$ and $C \cap \mathrm{Fix}(T_w) = C \cap \mathrm{Fix}(T)$. -/
theorem krasnoselskiiAvg_mem_quasiNonexpansiveClass_Ioc {C : Set H} (hC : Convex ℝ C) {T : H → H}
    (hMaps : Set.MapsTo T C C) {k : ℝ} (hk₀ : 0 ≤ k) (hT : IsDemicontractiveOn C k T) {w : ℝ}
    (hw : w ∈ Set.Ioc 0 (1 - k)) :
    krasnoselskiiAvg w T ∈ quasiNonexpansiveClass C ∧
      fixedPointsOn C (krasnoselskiiAvg w T) = fixedPointsOn C T :=
  ⟨mem_quasiNonexpansiveClass_iff.mpr
    ⟨mapsTo_krasnoselskiiAvg hC hMaps ⟨hw.1.le, by linarith [hw.2, hk₀]⟩,
      hT.isQuasiNonexpansiveOn_krasnoselskiiAvg hw⟩,
    fixedPointsOn_krasnoselskiiAvg hw.1.ne' C T⟩

/-- Class-level embedding of $\mathcal{DC}(C)$ into $\mathcal{QNE}(C)$ on any convex subset
$C \subseteq H$: every $T \in \mathcal{DC}(C)$ admits $k \in (0, 1)$ such that for all
$\lambda \in (0, 1 - k]$, $T_\lambda \in \mathcal{QNE}(C)$ and
$C \cap \mathrm{Fix}(T_\lambda) = C \cap \mathrm{Fix}(T)$. -/
theorem exists_krasnoselskiiAvg_mem_quasiNonexpansiveClass_of_mem_demicontractiveClass {C : Set H}
    (hC : Convex ℝ C) {T : H → H} (hT : T ∈ demicontractiveClass C) :
    ∃ k ∈ Set.Ioo (0 : ℝ) 1, ∀ lam ∈ Set.Ioc 0 (1 - k),
      krasnoselskiiAvg lam T ∈ quasiNonexpansiveClass C ∧
        fixedPointsOn C (krasnoselskiiAvg lam T) = fixedPointsOn C T := by
  obtain ⟨hMaps, k, hk⟩ := mem_demicontractiveClass_iff.mp hT
  obtain ⟨hk0, hdemi⟩ := isKDemicontractiveOn_iff_isDemicontractiveOn.mp hk
  have hk1 : k < 1 := (isDemicontractiveOn_iff.mp hdemi).2.1
  exact ⟨k, ⟨hk0, hk1⟩, fun _ hlam ↦
    krasnoselskiiAvg_mem_quasiNonexpansiveClass_Ioc hC hMaps hk0.le hdemi hlam⟩

/-- Sharpness of the threshold $1 - k = 1 / 3$ for the $(2 / 3)$-demicontractive map
`piecewiseConstMap` on $[0, 1]$: for every $\lambda > 1 / 3$, $T_\lambda$ is not quasi-nonexpansive
on $[0, 1]$ (at $x = 1$ and fixed point $7 / 8$, $|T_\lambda(1) - 7 / 8| = 3\lambda / 4 - 1 / 8 >
1 / 8 = |1 - 7 / 8|$). -/
theorem not_isQuasiNonexpansiveOn_krasnoselskiiAvg_piecewiseConstMap_of_gt {lam : ℝ}
    (hlam : 1 / 3 < lam) :
    ¬ IsQuasiNonexpansiveOn (Set.Icc (0 : ℝ) 1) (krasnoselskiiAvg lam piecewiseConstMap) := by
  intro hqne
  have hlam0 : lam ≠ 0 := by linarith
  obtain ⟨_, hbound⟩ := isQuasiNonexpansiveOn_iff.mp hqne
  have hfp : (7 / 8 : ℝ) ∈ fixedPointsOn (Set.Icc (0 : ℝ) 1)
      (krasnoselskiiAvg lam piecewiseConstMap) := by
    rw [fixedPointsOn_krasnoselskiiAvg hlam0, fixedPointsOn_piecewiseConstMap_Icc]
    exact Set.mem_singleton (7 / 8)
  have h1 := hbound (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) hfp
  simp only [krasnoselskiiAvg_apply, piecewiseConstMap_apply, reduceIte, smul_eq_mul,
    Real.norm_eq_abs] at h1
  have hneg : (1 - lam) * 1 + lam * (1 / 4) - 7 / 8 < 0 := by linarith
  rw [abs_of_neg hneg] at h1
  norm_num at h1
  linarith

/-- For every $\lambda > 1 / 3$, `krasnoselskiiAvg lam piecewiseConstMap` does not belong to
$\mathcal{QNE}([0, 1])$. -/
theorem krasnoselskiiAvg_piecewiseConstMap_notMem_quasiNonexpansiveClass_of_gt {lam : ℝ}
    (hlam : 1 / 3 < lam) :
    krasnoselskiiAvg lam piecewiseConstMap ∉ quasiNonexpansiveClass (Set.Icc (0 : ℝ) 1) :=
  fun h ↦ not_isQuasiNonexpansiveOn_krasnoselskiiAvg_piecewiseConstMap_of_gt hlam
    (mem_quasiNonexpansiveClass_iff.mp h).2

end AveragedEmbedding

/-! ### Mărușter's Condition (A), Moore's Identity, and Equivalence with $\mathcal{DC}$ -/

section MarusterConditionA

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Mărușter's condition (A) on $C \subseteq H$ with parameter $\lambda > 0$:
$C \cap \mathrm{Fix}(T)$ is nonempty, $0 < \lambda$, and
$\lambda \|T(x) - x\|^2 \le \langle x - T(x), x - x^* \rangle$ for all $x \in C$ and
$x^* \in C \cap \mathrm{Fix}(T)$. -/
def IsMarusterConditionAOn (C : Set H) (lam : ℝ) (T : H → H) : Prop :=
  (fixedPointsOn C T).Nonempty ∧ 0 < lam ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃xStar⦄, xStar ∈ fixedPointsOn C T →
      lam * ‖T x - x‖ ^ 2 ≤ ⟪x - T x, x - xStar⟫_ℝ

theorem isMarusterConditionAOn_def (C : Set H) (lam : ℝ) (T : H → H) :
    IsMarusterConditionAOn C lam T = ((fixedPointsOn C T).Nonempty ∧ 0 < lam ∧
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃xStar⦄, xStar ∈ fixedPointsOn C T →
        lam * ‖T x - x‖ ^ 2 ≤ ⟪x - T x, x - xStar⟫_ℝ) := rfl

@[simp, grind =]
theorem isMarusterConditionAOn_iff {C : Set H} {lam : ℝ} {T : H → H} :
    IsMarusterConditionAOn C lam T ↔ (fixedPointsOn C T).Nonempty ∧ 0 < lam ∧
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃xStar⦄, xStar ∈ fixedPointsOn C T →
        lam * ‖T x - x‖ ^ 2 ≤ ⟪x - T x, x - xStar⟫_ℝ := Iff.rfl

/-- Downward monotonicity of Mărușter's condition (A) in the parameter $0 < \lambda_1 \le
\lambda_2$. -/
theorem IsMarusterConditionAOn.mono_const {C : Set H} {lam₁ lam₂ : ℝ} {T : H → H}
    (hlam₁ : 0 < lam₁) (hlam₁₂ : lam₁ ≤ lam₂) (hT : IsMarusterConditionAOn C lam₂ T) :
    IsMarusterConditionAOn C lam₁ T :=
  ⟨hT.1, hlam₁, fun _ hx _ hxStar ↦
    (mul_le_mul_of_nonneg_right hlam₁₂ (sq_nonneg _)).trans (hT.2.2 hx hxStar)⟩

/-- The class of self-mappings $T : C \to C$ satisfying Mărușter's condition (A) on $C$ for some
$\lambda > 0$. -/
def marusterConditionAClass (C : Set H) : Set (H → H) :=
  {T | Set.MapsTo T C C ∧ ∃ lam, IsMarusterConditionAOn C lam T}

theorem marusterConditionAClass_def (C : Set H) :
    marusterConditionAClass C = {T | Set.MapsTo T C C ∧ ∃ lam, IsMarusterConditionAOn C lam T} :=
  rfl

@[simp, grind =]
theorem mem_marusterConditionAClass_iff {C : Set H} {T : H → H} :
    T ∈ marusterConditionAClass C ↔
      Set.MapsTo T C C ∧ ∃ lam, IsMarusterConditionAOn C lam T := Iff.rfl

/-- Moore's Hilbert-space identity relating demicontractivity and Mărușter's condition (A):
$\|x - x^*\|^2 + k \|x - T(x)\|^2 - \|T(x) - x^*\|^2 =
2 \langle x - x^*, x - T(x) \rangle - (1 - k) \|x - T(x)\|^2$. -/
theorem moore_hilbert_identity (k : ℝ) (T : H → H) (x xStar : H) :
    ‖x - xStar‖ ^ 2 + k * ‖x - T x‖ ^ 2 - ‖T x - xStar‖ ^ 2 =
      2 * ⟪x - xStar, x - T x⟫_ℝ - (1 - k) * ‖x - T x‖ ^ 2 := by
  have hsub : ‖T x - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * ⟪x - xStar, x - T x⟫_ℝ + ‖x - T x‖ ^ 2 := by
    rw [show T x - xStar = (x - xStar) - (x - T x) by abel, norm_sub_sq_real]
  rw [hsub]
  ring

/-- Equivalence between `IsDemicontractiveOn C k T` and Mărușter's condition (A) with parameter
$\lambda = (1 - k) / 2$, proved via Moore's Hilbert-space identity. -/
theorem isDemicontractiveOn_iff_isMarusterConditionAOn {C : Set H} {k : ℝ} {T : H → H} :
    IsDemicontractiveOn C k T ↔ IsMarusterConditionAOn C ((1 - k) / 2) T := by
  rw [isDemicontractiveOn_iff, isMarusterConditionAOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hk, hdemi⟩ ↦ ⟨by linarith, fun x hx xStar hxStar ↦ ?_⟩,
    fun ⟨hlam, hmar⟩ ↦ ⟨by linarith, fun x hx xStar hxStar ↦ ?_⟩⟩
  · have hm := moore_hilbert_identity k T x xStar
    rw [real_inner_comm (x - T x) (x - xStar), norm_sub_rev x (T x)] at hm
    have hd := hdemi hx hxStar
    rw [norm_sub_rev x (T x)] at hd
    linarith
  · have hm := moore_hilbert_identity k T x xStar
    rw [real_inner_comm (x - T x) (x - xStar), norm_sub_rev x (T x)] at hm
    have hmar' := hmar hx hxStar
    have hd : ‖T x - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 + k * ‖T x - x‖ ^ 2 := by linarith
    rwa [norm_sub_rev (T x) x] at hd

/-- Inverse parameter correspondence: Mărușter's condition (A) with parameter $\lambda$ is
equivalent to $(1 - 2\lambda)$-demicontractivity on $C$. -/
theorem isMarusterConditionAOn_iff_isDemicontractiveOn {C : Set H} {lam : ℝ} {T : H → H} :
    IsMarusterConditionAOn C lam T ↔ IsDemicontractiveOn C (1 - 2 * lam) T := by
  rw [isDemicontractiveOn_iff_isMarusterConditionAOn, show (1 - (1 - 2 * lam)) / 2 = lam by ring]

/-- Equivalence between paper-literal $k$-demicontractivity (`0 < k < 1`) and `0 < k` together with
Mărușter's condition (A) at parameter $(1 - k) / 2$. -/
theorem isKDemicontractiveOn_iff_isMarusterConditionAOn {C : Set H} {k : ℝ} {T : H → H} :
    IsKDemicontractiveOn C k T ↔ 0 < k ∧ IsMarusterConditionAOn C ((1 - k) / 2) T := by
  rw [isKDemicontractiveOn_iff_isDemicontractiveOn, isDemicontractiveOn_iff_isMarusterConditionAOn]

/-- Existential equivalence between $k$-demicontractivity (`0 < k < 1`) and Mărușter's condition
(A) (`0 < lam`) on $C \subseteq H$. -/
theorem exists_isKDemicontractiveOn_iff_exists_isMarusterConditionAOn {C : Set H} {T : H → H} :
    (∃ k, IsKDemicontractiveOn C k T) ↔ ∃ lam, IsMarusterConditionAOn C lam T := by
  rw [exists_isKDemicontractiveOn_iff_isDemicontractiveOn]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨(1 - k) / 2, isDemicontractiveOn_iff_isMarusterConditionAOn.mp hk⟩,
    fun ⟨lam, hlam⟩ ↦ ⟨1 - 2 * lam, isMarusterConditionAOn_iff_isDemicontractiveOn.mp hlam⟩⟩

/-- In any real Hilbert space, the class $\mathcal{DC}(C)$ of $k$-demicontractive self-mappings
coincides with the class of self-mappings satisfying Mărușter's condition (A) on $C$. -/
theorem demicontractiveClass_eq_marusterConditionAClass (C : Set H) :
    demicontractiveClass C = marusterConditionAClass C := by
  ext T
  simp only [mem_demicontractiveClass_iff, mem_marusterConditionAClass_iff,
    exists_isKDemicontractiveOn_iff_exists_isMarusterConditionAOn]

/-- Mărușter's quadratic inequality for $T_t$ under condition (A) with parameter $\lambda$: for
$t \ge 0$, $x \in C$, and $x^* \in C \cap \mathrm{Fix}(T)$,
$\|T_t(x) - x^*\|^2 \le \|x - x^*\|^2 - t (2\lambda - t) \|x - T(x)\|^2$. -/
theorem norm_krasnoselskiiAvg_sub_sq_le_of_isMarusterConditionAOn {C : Set H} {lam : ℝ}
    {T : H → H} (hT : IsMarusterConditionAOn C lam T) {t : ℝ} (ht : 0 ≤ t) {x : H} (hx : x ∈ C)
    {xStar : H} (hxStar : xStar ∈ fixedPointsOn C T) :
    ‖krasnoselskiiAvg t T x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - t * (2 * lam - t) * ‖x - T x‖ ^ 2 := by
  have hmar := (isMarusterConditionAOn_iff.mp hT).2.2 hx hxStar
  rw [norm_sub_rev (T x) x] at hmar
  have hmul : 2 * t * (lam * ‖x - T x‖ ^ 2) ≤ 2 * t * ⟪x - T x, x - xStar⟫_ℝ :=
    mul_le_mul_of_nonneg_left hmar (mul_nonneg zero_le_two ht)
  have hneg : ⟪T x - x, x - xStar⟫_ℝ = -⟪x - T x, x - xStar⟫_ℝ := by
    rw [show T x - x = -(x - T x) by abel, inner_neg_left]
  rw [norm_krasnoselskiiAvg_sub_sq_eq_inner, hneg, mul_neg, norm_sub_rev (T x) x]
  linarith

/-- Under Mărușter's condition (A) with parameter $\lambda > 0$, $T_t$ is quasi-nonexpansive on
$C$ for every $t \in (0, 2\lambda]$. -/
theorem IsMarusterConditionAOn.isQuasiNonexpansiveOn_krasnoselskiiAvg_Ioc {C : Set H} {lam : ℝ}
    {T : H → H} (hT : IsMarusterConditionAOn C lam T) {t : ℝ} (ht : t ∈ Set.Ioc 0 (2 * lam)) :
    IsQuasiNonexpansiveOn C (_root_.krasnoselskiiAvg t T) := by
  have hdemi := isMarusterConditionAOn_iff_isDemicontractiveOn.mp hT
  exact hdemi.isQuasiNonexpansiveOn_krasnoselskiiAvg ⟨ht.1, by linarith [ht.2]⟩

/-- Mărușter's averaging theorem: under condition (A) with parameter $\lambda > 0$, $T_t$ is
quasi-nonexpansive on $C$ for every $t \in (0, 2\lambda)$. -/
theorem IsMarusterConditionAOn.isQuasiNonexpansiveOn_krasnoselskiiAvg {C : Set H} {lam : ℝ}
    {T : H → H} (hT : IsMarusterConditionAOn C lam T) {t : ℝ} (ht : t ∈ Set.Ioo 0 (2 * lam)) :
    IsQuasiNonexpansiveOn C (_root_.krasnoselskiiAvg t T) :=
  hT.isQuasiNonexpansiveOn_krasnoselskiiAvg_Ioc ⟨ht.1, ht.2.le⟩

/-- Self-mapping form of Mărușter's averaging theorem: if $C \subseteq H$ is convex,
$T(C) \subseteq C$, $T$ satisfies condition (A) with parameter $\lambda > 0$,
$t \in (0, 2\lambda]$, and $t \le 1$, then $T_t \in \mathcal{QNE}(C)$. -/
theorem krasnoselskiiAvg_mem_quasiNonexpansiveClass_of_isMarusterConditionAOn {C : Set H}
    (hC : Convex ℝ C) {T : H → H} (hMaps : Set.MapsTo T C C) {lam : ℝ}
    (hT : IsMarusterConditionAOn C lam T) {t : ℝ} (ht : t ∈ Set.Ioc 0 (2 * lam)) (ht1 : t ≤ 1) :
    krasnoselskiiAvg t T ∈ quasiNonexpansiveClass C :=
  mem_quasiNonexpansiveClass_iff.mpr
    ⟨mapsTo_krasnoselskiiAvg hC hMaps ⟨ht.1.le, ht1⟩,
      hT.isQuasiNonexpansiveOn_krasnoselskiiAvg_Ioc ht⟩

end MarusterConditionA

/-! ### Krasnoselskii–Mann Iteration Reduction and Browder–Petryshyn Counterpart -/

section MannIterAlgebraic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Krasnoselskii–Mann iteration starting at $x_0 \in E$ with step-size sequence
$\alpha : \mathbb{N} \to \mathbb{R}$, defined recursively by $x_0$ at $0$ and
$x_{n + 1} = T_{\alpha_n}(x_n) = (1 - \alpha_n) x_n + \alpha_n T(x_n)$. -/
def mannIter (T : E → E) (alpha : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | n + 1 => krasnoselskiiAvg (alpha n) T (mannIter T alpha x₀ n)

theorem mannIter_def (T : E → E) (alpha : ℕ → ℝ) (x₀ : E) :
    mannIter T alpha x₀ = Nat.rec x₀ (fun n x ↦ krasnoselskiiAvg (alpha n) T x) := by
  ext n; induction n with
  | zero => rfl
  | succ _ ih => exact congr_arg _ ih

@[simp]
theorem mannIter_zero (T : E → E) (alpha : ℕ → ℝ) (x₀ : E) :
    mannIter T alpha x₀ 0 = x₀ := rfl

@[simp]
theorem mannIter_succ (T : E → E) (alpha : ℕ → ℝ) (x₀ : E) (n : ℕ) :
    mannIter T alpha x₀ (n + 1) = krasnoselskiiAvg (alpha n) T (mannIter T alpha x₀ n) := rfl

/-- If $C \subseteq E$ is convex, $T(C) \subseteq C$, $\alpha_n \in [0, 1]$ for all $n$, and
$x_0 \in C$, then every Krasnoselskii–Mann iterate $x_n$ remains in $C$. -/
theorem mannIter_mem {C : Set E} (hC : Convex ℝ C) {T : E → E} (hMaps : Set.MapsTo T C C)
    {alpha : ℕ → ℝ} (halpha : ∀ n, alpha n ∈ Set.Icc (0 : ℝ) 1) {x₀ : E} (hx₀ : x₀ ∈ C)
    (n : ℕ) : mannIter T alpha x₀ n ∈ C := by
  induction n with
  | zero => exact hx₀
  | succ n ih => exact mapsTo_krasnoselskiiAvg hC hMaps (halpha n) ih

/-- Exact Krasnoselskii–Mann rescaling identity: for any $\lambda \ne 0$, the Mann iteration of
$T$ with step sizes $\alpha_n$ coincides identically with the Mann iteration of the averaged
operator $T_\lambda$ with rescaled step sizes $\alpha_n / \lambda$. -/
theorem mannIter_eq_mannIter_krasnoselskiiAvg {lam : ℝ} (hlam : lam ≠ 0) (T : E → E)
    (alpha : ℕ → ℝ) (x₀ : E) :
    mannIter T alpha x₀ = mannIter (krasnoselskiiAvg lam T) (fun n ↦ alpha n / lam) x₀ := by
  ext n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [mannIter_succ, ih, krasnoselskiiAvg_krasnoselskiiAvg, div_mul_cancel₀ _ hlam]

end MannIterAlgebraic

section MannIterNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quasi-nonexpansive Mann iteration Fejér monotonicity: if $C \subseteq E$ is convex,
$T \in \mathcal{QNE}(C)$, $\alpha_n \in [0, 1]$ for all $n$, $x_0 \in C$, and
$y \in C \cap \mathrm{Fix}(T)$, then $n \mapsto \|x_n - y\|$ is antitone. -/
theorem antitone_norm_mannIter_sub_of_mem_quasiNonexpansiveClass {C : Set E} (hC : Convex ℝ C)
    {T : E → E} (hT : T ∈ quasiNonexpansiveClass C) {alpha : ℕ → ℝ}
    (halpha : ∀ n, alpha n ∈ Set.Icc (0 : ℝ) 1) {x₀ : E} (hx₀ : x₀ ∈ C) {y : E}
    (hy : y ∈ fixedPointsOn C T) : Antitone (fun n ↦ ‖mannIter T alpha x₀ n - y‖) := by
  obtain ⟨hMaps, hQNE⟩ := mem_quasiNonexpansiveClass_iff.mp hT
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [mannIter_succ]
  have hxn : mannIter T alpha x₀ n ∈ C := mannIter_mem hC hMaps halpha hx₀ n
  rcases eq_or_lt_of_le (halpha n).1 with h0 | hpos
  · rw [← h0, krasnoselskiiAvg_zero, id_eq]
  · have havg := hQNE.krasnoselskiiAvg ⟨hpos, (halpha n).2⟩
    have hy_avg : y ∈ fixedPointsOn C (krasnoselskiiAvg (alpha n) T) := by
      rwa [fixedPointsOn_krasnoselskiiAvg hpos.ne']
    exact (isQuasiNonexpansiveOn_iff.mp havg).2 hxn hy_avg

end MannIterNormed

section MannIterAndBrowderPetryshyn

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Fejér monotonicity of Krasnoselskii–Mann iterates for $k$-demicontractive self-mappings in a
real Hilbert space, derived directly from the quasi-nonexpansive counterpart via the rescaling
identity `mannIter T alpha x₀ = mannIter (krasnoselskiiAvg (1 - k) T) (alpha / (1 - k)) x₀` for the
quasi-nonexpansive averaged self-mapping $T_{1 - k} \in \mathcal{QNE}(C)$. -/
theorem antitone_norm_mannIter_sub_of_isKDemicontractiveOn {C : Set H} (hC : Convex ℝ C)
    {T : H → H} (hMaps : Set.MapsTo T C C) {k : ℝ} (hT : IsKDemicontractiveOn C k T)
    {alpha : ℕ → ℝ} (halpha : ∀ n, alpha n ∈ Set.Icc 0 (1 - k)) {x₀ : H} (hx₀ : x₀ ∈ C) {y : H}
    (hy : y ∈ fixedPointsOn C T) : Antitone (fun n ↦ ‖mannIter T alpha x₀ n - y‖) := by
  obtain ⟨hk0, hdemi⟩ := isKDemicontractiveOn_iff_isDemicontractiveOn.mp hT
  have hk1 : k < 1 := (isDemicontractiveOn_iff.mp hdemi).2.1
  have h1k_pos : 0 < 1 - k := sub_pos.mpr hk1
  obtain ⟨hTavg_QNE, hfp_eq⟩ := krasnoselskiiAvg_mem_quasiNonexpansiveClass_Ioc hC hMaps hk0.le
    hdemi ⟨h1k_pos, le_rfl⟩
  rw [mannIter_eq_mannIter_krasnoselskiiAvg h1k_pos.ne' T alpha x₀]
  refine antitone_norm_mannIter_sub_of_mem_quasiNonexpansiveClass hC hTavg_QNE (fun n ↦ ?_) hx₀
    (hfp_eq.symm ▸ hy)
  exact ⟨div_nonneg (halpha n).1 h1k_pos.le, (div_le_one h1k_pos).mpr (halpha n).2⟩

/-- Browder–Petryshyn averaged embedding of $k$-strictly pseudocontractive self-mappings into
$\mathcal{NE}$: on a convex subset $C \subseteq H$, if $T(C) \subseteq C$, $0 \le k$, $T$ is
$k$-strictly pseudocontractive on $C$, and $\lambda \in (0, 1 - k]$, then
$T_\lambda \in \mathcal{NE}(C)$ and $C \cap \mathrm{Fix}(T_\lambda) = C \cap \mathrm{Fix}(T)$. -/
theorem krasnoselskiiAvg_mem_nonexpansiveClass {C : Set H} (hC : Convex ℝ C) {T : H → H}
    (hMaps : Set.MapsTo T C C) {k : ℝ} (hk₀ : 0 ≤ k) (hT : IsStrictlyPseudocontractiveOn C k T)
    {lam : ℝ} (hlam : lam ∈ Set.Ioc 0 (1 - k)) :
    krasnoselskiiAvg lam T ∈ nonexpansiveClass C ∧
      fixedPointsOn C (krasnoselskiiAvg lam T) = fixedPointsOn C T :=
  ⟨mem_nonexpansiveClass_iff.mpr
    ⟨mapsTo_krasnoselskiiAvg hC hMaps ⟨hlam.1.le, by linarith [hlam.2, hk₀]⟩,
      hT.isNonexpansiveOn_krasnoselskiiAvg hlam⟩,
    fixedPointsOn_krasnoselskiiAvg hlam.1.ne' C T⟩

/-- Class-level Browder–Petryshyn embedding of $\mathcal{SPC}(C)$ into $\mathcal{NE}(C)$ on any
convex subset $C \subseteq H$: every $T \in \mathcal{SPC}(C)$ admits $k \in (0, 1)$ such that for
all $\lambda \in (0, 1 - k]$, $T_\lambda \in \mathcal{NE}(C)$ and
$C \cap \mathrm{Fix}(T_\lambda) = C \cap \mathrm{Fix}(T)$. -/
theorem exists_krasnoselskiiAvg_mem_nonexpansiveClass_of_mem_strictlyPseudocontractiveClass
    {C : Set H} (hC : Convex ℝ C) {T : H → H} (hT : T ∈ strictlyPseudocontractiveClass C) :
    ∃ k ∈ Set.Ioo (0 : ℝ) 1, ∀ lam ∈ Set.Ioc 0 (1 - k),
      krasnoselskiiAvg lam T ∈ nonexpansiveClass C ∧
        fixedPointsOn C (krasnoselskiiAvg lam T) = fixedPointsOn C T := by
  obtain ⟨hMaps, hex⟩ := mem_strictlyPseudocontractiveClass_iff.mp hT
  obtain ⟨k, hkIoo, hk⟩ := exists_isStrictlyPseudocontractiveOn_iff_Ioo.mp hex
  exact ⟨k, hkIoo, fun _ hlam ↦
    krasnoselskiiAvg_mem_nonexpansiveClass hC hMaps hkIoo.1.le hk hlam⟩

end MannIterAndBrowderPetryshyn

/-! ### Non-Degenerate Infinite-Dimensional Real Hilbert Space Benchmark on $\ell^2(\mathbb{N})$ -/

section L2InfiniteDimensionalBenchmark

/-- First canonical unit basis vector $e_0 = (1, 0, 0, \dots)$ in the infinite-dimensional real
Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def l2BasisZero : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (0 : ℕ) (1 : ℝ)

theorem l2BasisZero_def : l2BasisZero = lp.single 2 (0 : ℕ) (1 : ℝ) := rfl

private lemma norm_l2BasisZero : ‖l2BasisZero‖ = 1 := by
  rw [l2BasisZero_def]
  simp

private lemma norm_smul_l2BasisZero (c : ℝ) : ‖c • l2BasisZero‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, norm_l2BasisZero, mul_one]

/-- Piecewise-constant self-mapping on the closed unit ball of $\ell^2(\mathbb{N}, \mathbb{R})$
sending $e_0$ to $(1 / 4) e_0$ and every $x \ne e_0$ to $(7 / 8) e_0$. -/
noncomputable def l2UnitBallMap (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  @ite _ (x = l2BasisZero) (Classical.propDecidable _)
    ((1 / 4 : ℝ) • l2BasisZero) ((7 / 8 : ℝ) • l2BasisZero)

theorem l2UnitBallMap_def :
    l2UnitBallMap = fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦
      @ite _ (x = l2BasisZero) (Classical.propDecidable _)
        ((1 / 4 : ℝ) • l2BasisZero) ((7 / 8 : ℝ) • l2BasisZero) := rfl

@[simp, grind =]
theorem l2UnitBallMap_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    l2UnitBallMap x =
      @ite _ (x = l2BasisZero) (Classical.propDecidable _)
        ((1 / 4 : ℝ) • l2BasisZero) ((7 / 8 : ℝ) • l2BasisZero) := rfl

private lemma l2UnitBallMap_apply_self :
    l2UnitBallMap l2BasisZero = (1 / 4 : ℝ) • l2BasisZero := by
  rw [l2UnitBallMap_apply]; split_ifs with h
  · rfl
  · exact absurd rfl h

private lemma l2UnitBallMap_apply_of_ne {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x ≠ l2BasisZero) :
    l2UnitBallMap x = (7 / 8 : ℝ) • l2BasisZero := by
  rw [l2UnitBallMap_apply]; split_ifs with h
  · exact absurd h hx
  · rfl

/-- The real sequence Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ is infinite-dimensional. -/
theorem not_finiteDimensional_l2 : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun hfin ↦
  let _ : FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := hfin
  Module.Finite.not_linearIndependent_of_infinite
    (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (default : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).orthonormal.linearIndependent

private lemma mapsTo_l2UnitBallMap :
    Set.MapsTo l2UnitBallMap (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
      (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := fun x _ ↦ by
  rw [mem_closedBall_zero_iff, l2UnitBallMap_apply]
  split_ifs <;> rw [norm_smul_l2BasisZero] <;> norm_num

/-- On the closed unit ball of $\ell^2(\mathbb{N}, \mathbb{R})$, the fixed-point locus of
`l2UnitBallMap` is $\{(7 / 8) e_0\}$. -/
theorem fixedPointsOn_l2UnitBallMap :
    fixedPointsOn (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) l2UnitBallMap =
      {(7 / 8 : ℝ) • l2BasisZero} := by
  have h14_ne : (1 / 4 : ℝ) • l2BasisZero ≠ l2BasisZero := fun h ↦ by
    have hnorm := congr_arg norm h
    rw [norm_smul_l2BasisZero, norm_l2BasisZero] at hnorm
    norm_num at hnorm
  have h78_ne : (7 / 8 : ℝ) • l2BasisZero ≠ l2BasisZero := fun h ↦ by
    have hnorm := congr_arg norm h
    rw [norm_smul_l2BasisZero, norm_l2BasisZero] at hnorm
    norm_num at hnorm
  ext x
  simp only [mem_fixedPointsOn_iff, mem_closedBall_zero_iff, Function.IsFixedPt,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hfp⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [l2UnitBallMap_apply] at hfp
    split_ifs at hfp with hx1
    · subst hx1; exact absurd hfp h14_ne
    · exact hfp.symm
  · subst hx
    exact ⟨by rw [norm_smul_l2BasisZero]; norm_num, l2UnitBallMap_apply_of_ne h78_ne⟩

/-- `l2UnitBallMap` is $(2 / 3)$-demicontractive on the closed unit ball of
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem isKDemicontractiveOn_l2UnitBallMap :
    IsKDemicontractiveOn (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) (2 / 3)
      l2UnitBallMap := by
  rw [isKDemicontractiveOn_iff, fixedPointsOn_l2UnitBallMap]
  refine ⟨Set.singleton_nonempty _, by norm_num, by norm_num, fun x _ y hy ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hy, l2UnitBallMap_apply]
  split_ifs with hx1
  · subst hx1
    have h1 : (1 / 4 : ℝ) • l2BasisZero - (7 / 8 : ℝ) • l2BasisZero =
        (-5 / 8 : ℝ) • l2BasisZero := by module
    have h2 : l2BasisZero - (7 / 8 : ℝ) • l2BasisZero = (1 / 8 : ℝ) • l2BasisZero := by module
    have h3 : l2BasisZero - (1 / 4 : ℝ) • l2BasisZero = (3 / 4 : ℝ) • l2BasisZero := by module
    rw [h1, h2, h3, norm_smul_l2BasisZero, norm_smul_l2BasisZero, norm_smul_l2BasisZero]
    norm_num
  · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity

/-- `l2UnitBallMap` satisfies Mărușter's condition (A) with parameter $\lambda = 1 / 6$ on the
closed unit ball of $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem isMarusterConditionAOn_l2UnitBallMap :
    IsMarusterConditionAOn (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) (1 / 6)
      l2UnitBallMap := by
  have h := (isKDemicontractiveOn_iff_isMarusterConditionAOn.mp
    isKDemicontractiveOn_l2UnitBallMap).2
  rwa [show ((1 - (2 / 3 : ℝ)) / 2) = 1 / 6 by norm_num] at h

/-- `l2UnitBallMap` belongs to $\mathcal{DC}$ on the closed unit ball of
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem l2UnitBallMap_mem_demicontractiveClass :
    l2UnitBallMap ∈ demicontractiveClass (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :=
  mem_demicontractiveClass_iff.mpr
    ⟨mapsTo_l2UnitBallMap, 2 / 3, isKDemicontractiveOn_l2UnitBallMap⟩

/-- `l2UnitBallMap` does not belong to $\mathcal{QNE}$ on the closed unit ball of
$\ell^2(\mathbb{N}, \mathbb{R})$ (witnessed at $x = e_0$ and fixed point $(7 / 8) e_0$, where
$5 / 8 > 1 / 8$). -/
theorem l2UnitBallMap_notMem_quasiNonexpansiveClass :
    l2UnitBallMap ∉ quasiNonexpansiveClass (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := by
  rw [mem_quasiNonexpansiveClass_iff, isQuasiNonexpansiveOn_iff, fixedPointsOn_l2UnitBallMap]
  rintro ⟨_, _, hqne⟩
  have he0 : l2BasisZero ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    rw [mem_closedBall_zero_iff, norm_l2BasisZero]
  have h := hqne he0 (Set.mem_singleton _)
  rw [l2UnitBallMap_apply_self] at h
  have h1 : (1 / 4 : ℝ) • l2BasisZero - (7 / 8 : ℝ) • l2BasisZero =
      (-5 / 8 : ℝ) • l2BasisZero := by module
  have h2 : l2BasisZero - (7 / 8 : ℝ) • l2BasisZero = (1 / 8 : ℝ) • l2BasisZero := by module
  rw [h1, h2, norm_smul_l2BasisZero, norm_smul_l2BasisZero] at h
  norm_num at h

/-- `l2UnitBallMap` does not belong to $\mathcal{SPC}$ on the closed unit ball of
$\ell^2(\mathbb{N}, \mathbb{R})$ (as it is discontinuous along $(1 - d) e_0 \to e_0$). -/
theorem l2UnitBallMap_notMem_strictlyPseudocontractiveClass :
    l2UnitBallMap ∉
      strictlyPseudocontractiveClass (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := by
  rw [mem_strictlyPseudocontractiveClass_iff]
  rintro ⟨_, _, hk⟩
  have hcont := IsStrictlyPseudocontractiveOn.continuousOn hk
  rw [Metric.continuousOn_iff] at hcont
  have he0 : l2BasisZero ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    rw [mem_closedBall_zero_iff, norm_l2BasisZero]
  obtain ⟨δ, hδ, hball⟩ := hcont l2BasisZero he0 (5 / 8) (by norm_num)
  set d : ℝ := min (1 / 2) (δ / 2)
  have hd0 : 0 < d := lt_min (by norm_num) (by linarith)
  have hd1 : d ≤ 1 / 2 := min_le_left _ _
  have hd2 : d ≤ δ / 2 := min_le_right _ _
  set x : lp (fun _ : ℕ ↦ ℝ) 2 := (1 - d) • l2BasisZero
  have hx_mem : x ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul_l2BasisZero, abs_of_nonneg (by linarith)]
    linarith
  have hx_dist : dist x l2BasisZero < δ := by
    rw [dist_eq_norm, show x - l2BasisZero = (-d) • l2BasisZero by dsimp [x]; module,
      norm_smul_l2BasisZero, abs_neg, abs_of_pos hd0]
    linarith
  have hx_ne : x ≠ l2BasisZero := fun h ↦ by
    have hnorm := congr_arg norm h
    rw [norm_smul_l2BasisZero, norm_l2BasisZero, abs_of_nonneg (by linarith)] at hnorm
    linarith
  have hlt := hball x hx_mem hx_dist
  rw [dist_eq_norm, l2UnitBallMap_apply_of_ne hx_ne, l2UnitBallMap_apply_self,
    show (7 / 8 : ℝ) • l2BasisZero - (1 / 4 : ℝ) • l2BasisZero = (5 / 8 : ℝ) • l2BasisZero by
      module,
    norm_smul_l2BasisZero] at hlt
  norm_num at hlt

/-- `l2UnitBallMap` does not belong to $\mathcal{NE}$ on the closed unit ball of
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem l2UnitBallMap_notMem_nonexpansiveClass :
    l2UnitBallMap ∉ nonexpansiveClass (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) :=
  fun hNE ↦ l2UnitBallMap_notMem_quasiNonexpansiveClass
    (nonexpansiveClass_inter_demicontractiveClass_subset_quasiNonexpansiveClass _
      ⟨hNE, l2UnitBallMap_mem_demicontractiveClass⟩)

/-- For every $\lambda \in (0, 1 / 3)$, the Krasnoselskii averaged operator
`krasnoselskiiAvg lam l2UnitBallMap` belongs to $\mathcal{QNE}$ on the closed unit ball of
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem krasnoselskiiAvg_l2UnitBallMap_mem_quasiNonexpansiveClass {lam : ℝ}
    (hlam : lam ∈ Set.Ioo 0 (1 / 3)) :
    krasnoselskiiAvg lam l2UnitBallMap ∈
      quasiNonexpansiveClass (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) := by
  have hlam' : lam ∈ Set.Ioo 0 (1 - (2 / 3 : ℝ)) := by
    rwa [show (1 - (2 / 3 : ℝ)) = 1 / 3 by norm_num]
  exact krasnoselskiiAvg_mem_quasiNonexpansiveClass (convex_closedBall 0 1) mapsTo_l2UnitBallMap
    isKDemicontractiveOn_l2UnitBallMap hlam'

end L2InfiniteDimensionalBenchmark

end Papers.arxiv_2404_05753
