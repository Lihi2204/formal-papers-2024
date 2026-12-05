module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maede Ramazannejad, "Douglas-Rachford
   splitting algorithm for projected solution of quasi variational inequality with non-self
   constraint map", arXiv:2407.13367, https://arxiv.org/abs/2407.13367. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13367.Preliminaries

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Douglas–Rachford Splitting Algorithm and Convergence for Non-Self Constraint QVIs

This module formalizes under standard Lean axioms the fixed-point splitting characterization,
weighted product-space contraction analysis, Douglas–Rachford splitting iteration, stopping
soundness, and linear convergence rate from Section 3 of Maede Ramazannejad, *Douglas-Rachford
splitting algorithm for projected solution of quasi variational inequality with non-self
constraint map*, `arXiv:2407.13367v1`.

1. **Fixed-point splitting characterization**:
   `IsSplittingTriplex` for the coupled resolvent/reflected-resolvent/projection system
   $z^* = J_{\xi N_{\Phi(x^*)}}(y^*)$, $y^* = R_{\xi T}(2 z^* - y^*)$, $x^* = P_C(z^*)$, algebraic
   step equivalences $y = R_{\xi T}(2 z - y) \iff z - y = \xi T(z)$ and
   $z = J_{\xi N_{\Phi(x)}}(y) \iff y - z \in \xi N_{\Phi(x)}(z)$, and equivalence with
   `IsProjectedQVISolWith C T Φ x^* z^*` together with $y^* = z^* - \xi T(z^*)$.
2. **Weighted triplex contraction and unique existence**:
   the product-space operator `splittingMap` ($\rho$) and weighted norm `triplexNorm`
   ($\|w\|_1 = \alpha \|z\| + \|y\| + \beta \|x\|$), automatic positivity and condition-number
   deductions from $2 l \le \beta \le \alpha L_{\xi T}$ and $\alpha + 2 L_{\xi T} < 1$, contraction
   of `splittingMap` on $H \times H \times C$ (and on $H \times H \times H$ when regularity holds
   globally), unique existence of the fixed-point triplex and projected QVI solution, and explicit
   parameter feasibility when $L < \frac{5}{4} \mu$ and $l < \frac{1}{2} L_{\xi T}^2$.
3. **Douglas–Rachford and projected-gradient iterations and linear convergence**:
   state recurrences `alg1State`, `alg1X`, `alg1Y`, `alg1Z`, feasibility invariants, exact stopping
   characterizations for both algorithms (`alg1_stop_iff_isSplittingTriplex` and
   `alg2_stop_iff_isProjectedQVISolWith`), Gauss–Seidel one-step contraction of the weighted error,
   and strong linear convergence to the unique splitting triplex and projected QVI solution.

## Main declarations

- `Papers.arxiv_2407_13367.IsSplittingTriplex`,
  `Papers.arxiv_2407_13367.isSplittingTriplex_iff_proj`,
  `Papers.arxiv_2407_13367.eq_reflectedOp_resolvent_two_smul_sub_iff`,
  `Papers.arxiv_2407_13367.eq_resolvent_convexNormalCone_iff`,
  `Papers.arxiv_2407_13367.isSplittingTriplex_iff_isProjectedQVISolWith_and_eq`,
  `Papers.arxiv_2407_13367.isProjectedQVISol_of_isSplittingTriplex`:
  fixed-point splitting system and equivalence with projected QVI solutions.
- `Papers.arxiv_2407_13367.splittingMap`,
  `Papers.arxiv_2407_13367.triplexNorm`,
  `Papers.arxiv_2407_13367.parametersAssums_bounds`,
  `Papers.arxiv_2407_13367.triplexNorm_splittingMap_sub_le`,
  `Papers.arxiv_2407_13367.triplexNorm_splittingMap_sub_le_univ`,
  `Papers.arxiv_2407_13367.existsUnique_isSplittingTriplex`,
  `Papers.arxiv_2407_13367.existsUnique_isProjectedQVISol`,
  `Papers.arxiv_2407_13367.optimalReflectedModulus_lt_one_third_of_lt_five_fourths`,
  `Papers.arxiv_2407_13367.parametersAssums_of_remark1`:
  weighted triplex contraction, unique existence, and concrete parameter selection.
- `Papers.arxiv_2407_13367.alg1State`,
  `Papers.arxiv_2407_13367.alg1X`,
  `Papers.arxiv_2407_13367.alg1Y`,
  `Papers.arxiv_2407_13367.alg1Z`,
  `Papers.arxiv_2407_13367.alg1_stop_iff_isSplittingTriplex`,
  `Papers.arxiv_2407_13367.alg2InnerStep`,
  `Papers.arxiv_2407_13367.alg2_stop_iff_isProjectedQVISolWith`,
  `Papers.arxiv_2407_13367.alg1_triplexNorm_succ_le`,
  `Papers.arxiv_2407_13367.alg1_triplexNorm_le_pow`,
  `Papers.arxiv_2407_13367.theorem1_unique_and_convergence`:
  iterative schemes, stopping characterizations, and linear convergence theorem.

## Source correspondence

Anchored to `main.tex` (`arXiv:2407.13367` (`v1`)):

- Section 3, Proposition 4 (`lines 394–418`):
  `IsSplittingTriplex`, `IsSplittingTriplex.mem`, `isSplittingTriplex_iff_proj`,
  `eq_reflectedOp_resolvent_two_smul_sub_iff`, `eq_resolvent_convexNormalCone_iff`,
  `isSplittingTriplex_iff_isProjectedQVISolWith_and_eq`,
  `isProjectedQVISolWith_of_isSplittingTriplex`, `isProjectedQVISol_of_isSplittingTriplex`,
  `isSplittingTriplex_of_isProjectedQVISolWith`.
- Section 3, Proposition 5 and Remark 1 (`lines 420–488`):
  `splittingMap`, `isFixedPt_splittingMap_iff_isSplittingTriplex`, `splittingMap_snd_snd_mem`,
  `triplexNorm`, `parametersAssums_bounds`, `triplexNorm_splittingMap_sub_le_of_le`,
  `triplexNorm_splittingMap_sub_le`, `triplexNorm_splittingMap_sub_le_univ`,
  `existsUnique_isSplittingTriplex`, `existsUnique_isProjectedQVISol`,
  `optimalReflectedModulus_lt_one_third_of_lt_five_fourths`, `parametersAssums_of_remark1`.
- Section 3.1, Algorithms 1–2 and Theorem 1 (`lines 491–575`):
  `alg1State`, `alg1X`, `alg1Y`, `alg1Z`, `alg1X_mem`, `alg1Z_succ_mem`,
  `alg1_stop_iff_isSplittingTriplex`, `alg2InnerStep`, `alg2_stop_iff_isProjectedQVISolWith`,
  `alg1_triplexNorm_succ_le`, `alg1_triplexNorm_le_pow`, `theorem1_unique_and_convergence`.

## Formalization Notes

1. In Proposition 5 (`main.tex` lines 429–479, `arXiv:2407.13367v1`), assumptions `(A2)` and `(A4)`
   are stated for $x, y \in C$ (`main.tex` lines 265, 268–270), so the contraction estimate
   `(15)` holds on the closed forward-invariant subset $H \times H \times C$
   (`w₁.2.2 ∈ C`, `w₂.2.2 ∈ C`) rather than unrestricted $H \times H \times H$ unless `(A2)` and
   `(A4)` hold on `Set.univ` (`triplexNorm_splittingMap_sub_le_univ`). Because the third component
   of $\rho(w)$ is $P_C(w_1) \in C$, every fixed point of $\rho$ in $H \times H \times H$
   automatically belongs to $H \times H \times C$, so unique existence of the fixed-point triplex
   in $H \times H \times H$ (`existsUnique_isSplittingTriplex`) and unique existence of the
   projected QVI solution (`existsUnique_isProjectedQVISol`) hold unconditionally under
   `(A1)`–`(A4)` on $C$.
2. In Theorem 1 (`main.tex` lines 557–574, `arXiv:2407.13367v1`), the proof (`line 573`) invokes
   `(15)` (`\eqref{DifRho}`), which requires the Proposition 5 weight bounds
   $2 l \le \beta \le \alpha L_{\xi T}$ (`(14)`) in addition to $\alpha < 1 - 2 L_{\xi T}$ and the
   Algorithm 1 initialization $x_0 \in C$ (`line 502`). Both conditions are included explicitly in
   `theorem1_unique_and_convergence`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2407_13367

/-! ### Fixed-Point Splitting System and Equivalence with Projected QVI Solutions -/

section SplittingSystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A triplex $w = (z^*, y^*, x^*) \in H \times H \times H$ satisfies the Douglas–Rachford
fixed-point splitting system with step size $\xi$ for $(C, T, \Phi)$ if
$z^* = J_{\xi N_{\Phi(x^*)}}(y^*)$, $y^* = R_{\xi T}(2 z^* - y^*)$, and $x^* = P_C(z^*)$. -/
def IsSplittingTriplex (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ) (w : H × H × H) : Prop :=
  w.1 = MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone (Φ w.2.2)) ξ w.2.1 ∧
    w.2.1 = MonotoneOperator.reflectedOp
      (MonotoneOperator.resolvent (MonotoneOperator.ofFun T) ξ) ((2 : ℝ) • w.1 - w.2.1) ∧
    w.2.2 = Metric.nearestPointProj C w.1

/-- Definitional equality for `IsSplittingTriplex`. -/
theorem isSplittingTriplex_def (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ)
    (w : H × H × H) :
    IsSplittingTriplex C T Φ ξ w =
      (w.1 = MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone (Φ w.2.2)) ξ w.2.1 ∧
        w.2.1 = MonotoneOperator.reflectedOp
          (MonotoneOperator.resolvent (MonotoneOperator.ofFun T) ξ) ((2 : ℝ) • w.1 - w.2.1) ∧
        w.2.2 = Metric.nearestPointProj C w.1) :=
  rfl

/-- Logical equivalence unfolding `IsSplittingTriplex`. -/
@[simp, grind =]
theorem isSplittingTriplex_iff {C : Set H} {T : H → H} {Φ : H → Set H} {ξ : ℝ}
    {w : H × H × H} :
    IsSplittingTriplex C T Φ ξ w ↔
      w.1 = MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone (Φ w.2.2)) ξ w.2.1 ∧
        w.2.1 = MonotoneOperator.reflectedOp
          (MonotoneOperator.resolvent (MonotoneOperator.ofFun T) ξ) ((2 : ℝ) • w.1 - w.2.1) ∧
        w.2.2 = Metric.nearestPointProj C w.1 :=
  Iff.rfl

private lemma nearestPointProj_mem_of_closed_convex [CompleteSpace H] {K : Set H}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (z : H) :
    Metric.nearestPointProj K z ∈ K := by
  have hunp : z ∈ Metric.unpSet K := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hK_ne hK_closed hK_conv]; trivial
  exact Metric.nearestPointProj_mem_of_mem_unpSet hunp

/-- For any nonempty closed convex subset $C \subseteq H$ of a real Hilbert space, every splitting
triplex $w = (z^*, y^*, x^*)$ satisfies $x^* \in C$. -/
theorem IsSplittingTriplex.mem [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {T : H → H} {Φ : H → Set H} {ξ : ℝ}
    {w : H × H × H} (hw : IsSplittingTriplex C T Φ ξ w) :
    w.2.2 ∈ C := by
  rw [hw.2.2]
  exact nearestPointProj_mem_of_closed_convex hC_ne hC_closed hC_conv w.1

/-- Metric-projection reformulation of `IsSplittingTriplex` when $C$ and every $\Phi(x)$ ($x \in C$)
are nonempty, closed, and convex in a real Hilbert space and $\xi > 0$: the normal-cone resolvent
equation $z^* = J_{\xi N_{\Phi(x^*)}}(y^*)$ is replaced by $z^* = P_{\Phi(x^*)}(y^*)$. -/
theorem isSplittingTriplex_iff_proj [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {T : H → H} {Φ : H → Set H}
    (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    {ξ : ℝ} (hξ : 0 < ξ) {w : H × H × H} :
    IsSplittingTriplex C T Φ ξ w ↔
      w.1 = Metric.nearestPointProj (Φ w.2.2) w.2.1 ∧
        w.2.1 = MonotoneOperator.reflectedOp
          (MonotoneOperator.resolvent (MonotoneOperator.ofFun T) ξ) ((2 : ℝ) • w.1 - w.2.1) ∧
        w.2.2 = Metric.nearestPointProj C w.1 := by
  rw [isSplittingTriplex_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hx : w.2.2 ∈ C := h3 ▸ nearestPointProj_mem_of_closed_convex hC_ne hC_closed hC_conv w.1
    obtain ⟨hne, hcl, hcvx⟩ := hΦ w.2.2 hx
    rw [MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj hne hcl hcvx hξ] at h1
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have hx : w.2.2 ∈ C := h3 ▸ nearestPointProj_mem_of_closed_convex hC_ne hC_closed hC_conv w.1
    obtain ⟨hne, hcl, hcvx⟩ := hΦ w.2.2 hx
    rw [← MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj hne hcl hcvx hξ] at h1
    exact ⟨h1, h2, h3⟩

/-- Reflected-resolvent step characterization: for a maximally monotone single-valued operator $T$
on a real Hilbert space and $\xi > 0$, $y = R_{\xi T}(2 z - y)$ holds if and only if
$z - y = \xi T(z)$. -/
theorem eq_reflectedOp_resolvent_two_smul_sub_iff [CompleteSpace H] {T : H → H}
    (hT : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun T))
    {ξ : ℝ} (hξ : 0 < ξ) {y z : H} :
    y = MonotoneOperator.reflectedOp
        (MonotoneOperator.resolvent (MonotoneOperator.ofFun T) ξ) ((2 : ℝ) • z - y) ↔
      z - y = ξ • T z := by
  let J := MonotoneOperator.resolvent (MonotoneOperator.ofFun T) ξ
  have h1 : y = MonotoneOperator.reflectedOp J ((2 : ℝ) • z - y) ↔ z = J ((2 : ℝ) • z - y) := by
    rw [MonotoneOperator.reflectedOp_apply]
    constructor
    · intro hy
      have htwo : (2 : ℝ) • z = (2 : ℝ) • J ((2 : ℝ) • z - y) := by
        calc (2 : ℝ) • z = y + ((2 : ℝ) • z - y) := by abel
          _ = ((2 : ℝ) • J ((2 : ℝ) • z - y) - ((2 : ℝ) • z - y)) + ((2 : ℝ) • z - y) := by
              rw [← hy]
          _ = (2 : ℝ) • J ((2 : ℝ) • z - y) := sub_add_cancel _ _
      exact smul_right_injective H (by norm_num : (2 : ℝ) ≠ 0) htwo
    · intro hz
      rw [← hz]; abel
  rw [h1, hT.eq_resolvent_iff hξ]
  simp only [MonotoneOperator.mem_ofFun_iff, exists_eq_left]
  constructor
  · intro h
    calc z - y = ((2 : ℝ) • z - y) - z := by rw [two_smul]; abel
      _ = (z + ξ • T z) - z := by rw [← h]
      _ = ξ • T z := add_sub_cancel_left _ _
  · intro h
    calc z + ξ • T z = z + (z - y) := by rw [← h]
      _ = (2 : ℝ) • z - y := by rw [two_smul]; abel

/-- Normal-cone resolvent characterization: for a nonempty closed convex subset
$\Phi(x) \subseteq H$ in a real Hilbert space and $\xi > 0$, $z = J_{\xi N_{\Phi(x)}}(y)$ holds if
and only if $y - z \in (\xi N_{\Phi(x)})(z)$. -/
theorem eq_resolvent_convexNormalCone_iff [CompleteSpace H] {Φ : H → Set H} {x : H}
    (hΦ_ne : (Φ x).Nonempty) (hΦ_closed : IsClosed (Φ x)) (hΦ_conv : Convex ℝ (Φ x))
    {ξ : ℝ} (hξ : 0 < ξ) {y z : H} :
    z = MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone (Φ x)) ξ y ↔
      y - z ∈ MonotoneOperator.opSmul ξ (VariationalAnalysis.convexNormalCone (Φ x)) z := by
  have hmax := MonotoneOperator.isMaximalMonotone_convexNormalCone hΦ_ne hΦ_closed hΦ_conv
  rw [hmax.eq_resolvent_iff_mem hξ, MonotoneOperator.mem_opSmul_iff]
  exact ⟨fun h ↦ ⟨ξ⁻¹ • (y - z), h, smul_inv_smul₀ hξ.ne' (y - z)⟩,
    fun ⟨u, hu, heq⟩ ↦ by rw [← heq, inv_smul_smul₀ hξ.ne']; exact hu⟩

/-- Full equivalence between `IsSplittingTriplex` and `IsProjectedQVISolWith`: under `(A1)` and
`(A2)` on $C$, maximal monotonicity of $T$, and $\xi > 0$, $w = (z^*, y^*, x^*)$ satisfies the
splitting system if and only if $(x^*, z^*)$ solves the projected QVI and
$y^* = z^* - \xi T(z^*)$. -/
theorem isSplittingTriplex_iff_isProjectedQVISolWith_and_eq [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {T : H → H} {Φ : H → Set H}
    (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    (hT : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun T))
    {ξ : ℝ} (hξ : 0 < ξ) {w : H × H × H} :
    IsSplittingTriplex C T Φ ξ w ↔
      IsProjectedQVISolWith C T Φ w.2.2 w.1 ∧ w.2.1 = w.1 - ξ • T w.1 := by
  rcases w with ⟨z, y, x⟩
  rw [isSplittingTriplex_iff, isProjectedQVISolWith_iff_zero_mem_opAdd]
  dsimp only
  rw [mem_metricProjSet_iff_eq_nearestPointProj hC_ne hC_closed hC_conv,
    eq_reflectedOp_resolvent_two_smul_sub_iff hT hξ]
  constructor
  · rintro ⟨hz, hyz, hx⟩
    have hx_mem : x ∈ C := hx ▸ nearestPointProj_mem_of_closed_convex hC_ne hC_closed hC_conv z
    obtain ⟨hne, hcl, hcvx⟩ := hΦ x hx_mem
    rw [eq_resolvent_convexNormalCone_iff hne hcl hcvx hξ,
      MonotoneOperator.mem_opSmul_iff] at hz
    obtain ⟨u, hu, hξu⟩ := hz
    have hy_eq : y = z - ξ • T z := by
      calc y = z - (z - y) := by abel
        _ = z - ξ • T z := by rw [hyz]
    have hu_eq : u = -T z := by
      apply smul_right_injective H hξ.ne'
      calc ξ • u = y - z := hξu
        _ = -(z - y) := by abel
        _ = -(ξ • T z) := by rw [hyz]
        _ = ξ • (-T z) := (smul_neg ξ (T z)).symm
    subst hu_eq
    refine ⟨⟨hx, ?_⟩, hy_eq⟩
    rw [MonotoneOperator.mem_opAdd_iff]
    exact ⟨T z, rfl, -T z, hu, add_neg_cancel (T z)⟩
  · rintro ⟨⟨hx, h0⟩, rfl⟩
    have hx_mem : x ∈ C := hx ▸ nearestPointProj_mem_of_closed_convex hC_ne hC_closed hC_conv z
    obtain ⟨hne, hcl, hcvx⟩ := hΦ x hx_mem
    rw [eq_resolvent_convexNormalCone_iff hne hcl hcvx hξ, MonotoneOperator.mem_opSmul_iff]
    rw [MonotoneOperator.mem_opAdd_iff] at h0
    obtain ⟨_, rfl, v, hv, hsum⟩ := h0
    have hv_eq : v = -T z := eq_neg_of_add_eq_zero_right hsum
    subst hv_eq
    refine ⟨⟨-T z, hv, ?_⟩, ?_, hx⟩
    · rw [smul_neg]; abel
    · abel

/-- If $w = (z^*, y^*, x^*)$ satisfies `IsSplittingTriplex C T Φ ξ w` with $\xi > 0$ under `(A1)`
and `(A2)` on $C$ and maximal monotonicity of $T$, then $(x^*, z^*)$ satisfies
`IsProjectedQVISolWith C T Φ x^* z^*`. -/
theorem isProjectedQVISolWith_of_isSplittingTriplex [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {T : H → H} {Φ : H → Set H}
    (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    (hT : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun T))
    {ξ : ℝ} (hξ : 0 < ξ) {w : H × H × H} (hw : IsSplittingTriplex C T Φ ξ w) :
    IsProjectedQVISolWith C T Φ w.2.2 w.1 :=
  ((isSplittingTriplex_iff_isProjectedQVISolWith_and_eq hC_ne hC_closed hC_conv hΦ hT hξ).mp hw).1

/-- If $w = (z^*, y^*, x^*)$ satisfies `IsSplittingTriplex C T Φ ξ w` with $\xi > 0$ under `(A1)`
and `(A2)` on $C$ and maximal monotonicity of $T$, then $x^*$ is a projected solution of the QVI
`IsProjectedQVISol C T Φ x^*`. -/
theorem isProjectedQVISol_of_isSplittingTriplex [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {T : H → H} {Φ : H → Set H}
    (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    (hT : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun T))
    {ξ : ℝ} (hξ : 0 < ξ) {w : H × H × H} (hw : IsSplittingTriplex C T Φ ξ w) :
    IsProjectedQVISol C T Φ w.2.2 :=
  ⟨w.1, isProjectedQVISolWith_of_isSplittingTriplex hC_ne hC_closed hC_conv hΦ hT hξ hw⟩

/-- Strongly monotone Lipschitz specialization: if $T$ is $\mu$-strongly monotone ($\mu > 0$) and
$L$-Lipschitz ($L \ge 0$), any splitting triplex $w$ ($\xi > 0$) yields
`IsProjectedQVISolWith C T Φ w.2.2 w.1`. -/
theorem isProjectedQVISolWith_of_isSplittingTriplex_stronglyMonotone [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {T : H → H} {Φ : H → Set H}
    (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L) (hT_mono : IsStronglyMonotoneOperator μ T)
    (hT_lip : ∀ x y : H, ‖T x - T y‖ ≤ L * ‖x - y‖)
    {ξ : ℝ} (hξ : 0 < ξ) {w : H × H × H} (hw : IsSplittingTriplex C T Φ ξ w) :
    IsProjectedQVISolWith C T Φ w.2.2 w.1 :=
  isProjectedQVISolWith_of_isSplittingTriplex hC_ne hC_closed hC_conv hΦ
    (isMaximalMonotone_ofFun_of_stronglyMonotone_lipschitz hμ hL hT_mono hT_lip) hξ hw

/-- Strongly monotone Lipschitz specialization: if $T$ is $\mu$-strongly monotone ($\mu > 0$) and
$L$-Lipschitz ($L \ge 0$), any splitting triplex $w$ ($\xi > 0$) yields a projected QVI solution
`IsProjectedQVISol C T Φ w.2.2`. -/
theorem isProjectedQVISol_of_isSplittingTriplex_stronglyMonotone [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {T : H → H} {Φ : H → Set H}
    (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L) (hT_mono : IsStronglyMonotoneOperator μ T)
    (hT_lip : ∀ x y : H, ‖T x - T y‖ ≤ L * ‖x - y‖)
    {ξ : ℝ} (hξ : 0 < ξ) {w : H × H × H} (hw : IsSplittingTriplex C T Φ ξ w) :
    IsProjectedQVISol C T Φ w.2.2 :=
  ⟨w.1, isProjectedQVISolWith_of_isSplittingTriplex_stronglyMonotone
    hC_ne hC_closed hC_conv hΦ hμ hL hT_mono hT_lip hξ hw⟩

/-- Converse construction: from any projected QVI solution pair $(x, z)$ satisfying
`IsProjectedQVISolWith C T Φ x z` ($\xi > 0$), the triplex $(z, z - \xi T(z), x)$ satisfies
`IsSplittingTriplex C T Φ ξ`. -/
theorem isSplittingTriplex_of_isProjectedQVISolWith [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {T : H → H} {Φ : H → Set H}
    (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    (hT : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun T))
    {ξ : ℝ} (hξ : 0 < ξ) {x z : H} (hsol : IsProjectedQVISolWith C T Φ x z) :
    IsSplittingTriplex C T Φ ξ (z, z - ξ • T z, x) :=
  (isSplittingTriplex_iff_isProjectedQVISolWith_and_eq hC_ne hC_closed hC_conv hΦ hT hξ).mpr
    ⟨hsol, rfl⟩

end SplittingSystem

/-! ### Splitting Operator, Weighted Triplex Norm, and Contraction Analysis -/

section ContractionAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Douglas–Rachford product-space splitting operator
$\rho(z, y, x) = (J_{\xi N_{\Phi(x)}}(y), R_{\xi T}(2 J_{\xi N_{\Phi(x)}}(y) - y), P_C(z))$ on
$H \times H \times H$. -/
noncomputable def splittingMap (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ)
    (w : H × H × H) : H × H × H :=
  (MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone (Φ w.2.2)) ξ w.2.1,
   MonotoneOperator.reflectedOp (MonotoneOperator.resolvent (MonotoneOperator.ofFun T) ξ)
     ((2 : ℝ) • MonotoneOperator.resolvent
       (VariationalAnalysis.convexNormalCone (Φ w.2.2)) ξ w.2.1 - w.2.1),
   Metric.nearestPointProj C w.1)

/-- Definitional equality for `splittingMap`. -/
theorem splittingMap_def (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ) (w : H × H × H) :
    splittingMap C T Φ ξ w =
      (MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone (Φ w.2.2)) ξ w.2.1,
       MonotoneOperator.reflectedOp (MonotoneOperator.resolvent (MonotoneOperator.ofFun T) ξ)
         ((2 : ℝ) • MonotoneOperator.resolvent
           (VariationalAnalysis.convexNormalCone (Φ w.2.2)) ξ w.2.1 - w.2.1),
       Metric.nearestPointProj C w.1) :=
  rfl

/-- First component of `splittingMap`. -/
@[simp]
theorem splittingMap_fst (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ) (w : H × H × H) :
    (splittingMap C T Φ ξ w).1 =
      MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone (Φ w.2.2)) ξ w.2.1 :=
  rfl

/-- Second component of `splittingMap`. -/
@[simp]
theorem splittingMap_snd_fst (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ) (w : H × H × H) :
    (splittingMap C T Φ ξ w).2.1 =
      MonotoneOperator.reflectedOp (MonotoneOperator.resolvent (MonotoneOperator.ofFun T) ξ)
        ((2 : ℝ) • MonotoneOperator.resolvent
          (VariationalAnalysis.convexNormalCone (Φ w.2.2)) ξ w.2.1 - w.2.1) :=
  rfl

/-- Third component of `splittingMap`. -/
@[simp]
theorem splittingMap_snd_snd (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ) (w : H × H × H) :
    (splittingMap C T Φ ξ w).2.2 = Metric.nearestPointProj C w.1 :=
  rfl

/-- Fixed points of `splittingMap C T Φ ξ` coincide with solutions of `IsSplittingTriplex C T Φ ξ`.
-/
theorem isFixedPt_splittingMap_iff_isSplittingTriplex {C : Set H} {T : H → H} {Φ : H → Set H}
    {ξ : ℝ} {w : H × H × H} :
    Function.IsFixedPt (splittingMap C T Φ ξ) w ↔ IsSplittingTriplex C T Φ ξ w := by
  rcases w with ⟨z, y, x⟩
  simp only [Function.IsFixedPt, splittingMap_def, Prod.mk.injEq, isSplittingTriplex_iff]
  constructor
  · rintro ⟨hz, hy, hx⟩
    rw [hz] at hy
    exact ⟨hz.symm, hy.symm, hx.symm⟩
  · rintro ⟨hz, hy, hx⟩
    exact ⟨hz.symm, by rw [← hz]; exact hy.symm, hx.symm⟩

/-- Forward invariance of $H \times H \times C$ under `splittingMap`: for nonempty closed convex
$C \subseteq H$ in a real Hilbert space, the third component of `splittingMap C T Φ ξ w` belongs
to $C$. -/
theorem splittingMap_snd_snd_mem [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (T : H → H) (Φ : H → Set H) (ξ : ℝ)
    (w : H × H × H) :
    (splittingMap C T Φ ξ w).2.2 ∈ C :=
  nearestPointProj_mem_of_closed_convex hC_ne hC_closed hC_conv w.1

end ContractionAnalysis

section NormedTriplex

variable {H : Type*} [NormedAddCommGroup H]

/-- Weighted $\ell_1$-type product norm $\|w\|_1 = \alpha \|z\| + \|y\| + \beta \|x\|$ on
$H \times H \times H$. -/
def triplexNorm (α β : ℝ) (w : H × H × H) : ℝ :=
  α * ‖w.1‖ + ‖w.2.1‖ + β * ‖w.2.2‖

/-- Definitional equality for `triplexNorm`. -/
theorem triplexNorm_def (α β : ℝ) (w : H × H × H) :
    triplexNorm α β w = α * ‖w.1‖ + ‖w.2.1‖ + β * ‖w.2.2‖ :=
  rfl

/-- `triplexNorm` vanishes at `0`. -/
@[simp]
theorem triplexNorm_zero (α β : ℝ) : triplexNorm α β (0 : H × H × H) = 0 := by
  simp [triplexNorm_def]

/-- Nonnegativity of `triplexNorm α β w` when $\alpha \ge 0$ and $\beta \ge 0$. -/
theorem triplexNorm_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (w : H × H × H) :
    0 ≤ triplexNorm α β w := by
  rw [triplexNorm_def]
  positivity

/-- Definite vanishing of `triplexNorm α β w` when $\alpha > 0$ and $\beta > 0$. -/
theorem triplexNorm_eq_zero_iff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {w : H × H × H} :
    triplexNorm α β w = 0 ↔ w = 0 := by
  constructor
  · rcases w with ⟨z, y, x⟩
    rw [triplexNorm_def]
    intro h0
    have hz_nn : 0 ≤ α * ‖z‖ := mul_nonneg hα.le (norm_nonneg z)
    have hy_nn : 0 ≤ ‖y‖ := norm_nonneg y
    have hx_nn : 0 ≤ β * ‖x‖ := mul_nonneg hβ.le (norm_nonneg x)
    have hz0 : ‖z‖ = 0 := by nlinarith
    have hy0 : ‖y‖ = 0 := by linarith
    have hx0 : ‖x‖ = 0 := by nlinarith
    exact Prod.ext (norm_eq_zero.mp hz0)
      (Prod.ext (norm_eq_zero.mp hy0) (norm_eq_zero.mp hx0))
  · rintro rfl
    simp

/-- Symmetry of `triplexNorm` on differences:
`triplexNorm α β (w₁ - w₂) = triplexNorm α β (w₂ - w₁)`. -/
theorem triplexNorm_sub_comm (α β : ℝ) (w₁ w₂ : H × H × H) :
    triplexNorm α β (w₁ - w₂) = triplexNorm α β (w₂ - w₁) := by
  simp only [triplexNorm_def, Prod.fst_sub, Prod.snd_sub, norm_sub_rev]

/-- Triangle inequality for `triplexNorm` when $\alpha \ge 0$ and $\beta \ge 0$. -/
theorem triplexNorm_add_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (w₁ w₂ : H × H × H) :
    triplexNorm α β (w₁ + w₂) ≤ triplexNorm α β w₁ + triplexNorm α β w₂ := by
  simp only [triplexNorm_def, Prod.fst_add, Prod.snd_add]
  have h1 : α * ‖w₁.1 + w₂.1‖ ≤ α * ‖w₁.1‖ + α * ‖w₂.1‖ := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hα
  have h3 : β * ‖w₁.2.2 + w₂.2.2‖ ≤ β * ‖w₁.2.2‖ + β * ‖w₂.2.2‖ := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hβ
  linarith [norm_add_le w₁.2.1 w₂.2.1]

private lemma coord_le_triplexNorm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (w : H × H × H) :
    ‖w.1‖ ≤ triplexNorm α β w / α ∧ ‖w.2.1‖ ≤ triplexNorm α β w ∧
      ‖w.2.2‖ ≤ triplexNorm α β w / β := by
  have hz_nn : 0 ≤ α * ‖w.1‖ := mul_nonneg hα.le (norm_nonneg w.1)
  have hy_nn : 0 ≤ ‖w.2.1‖ := norm_nonneg w.2.1
  have hx_nn : 0 ≤ β * ‖w.2.2‖ := mul_nonneg hβ.le (norm_nonneg w.2.2)
  refine ⟨(le_div_iff₀ hα).mpr ?_, ?_, (le_div_iff₀ hβ).mpr ?_⟩
  · rw [mul_comm, triplexNorm_def]; linarith
  · rw [triplexNorm_def]; linarith
  · rw [mul_comm, triplexNorm_def]; linarith

end NormedTriplex

section ScalarParameters

/-- Positivity and condition-number bounds implied by the splitting weight inequalities
$2 l \le \beta \le \alpha L_{\xi T}$ and $\alpha + 2 L_{\xi T} < 1$ when $\mu, L, l > 0$:
automatically $\beta > 0$, $\alpha > 0$, $L_{\xi T} > 0$, $\mu < L$, $1 < L / \mu < 5 / 3$, and
$0 < \alpha + 2 L_{\xi T}$. -/
theorem parametersAssums_bounds {μ L l α β : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hl : 0 < l)
    (hlβ : 2 * l ≤ β) (hβα : β ≤ α * optimalReflectedModulus (L / μ))
    (hδ_lt : α + 2 * optimalReflectedModulus (L / μ) < 1) :
    0 < β ∧ 0 < α ∧ 0 < optimalReflectedModulus (L / μ) ∧ μ < L ∧
      1 < L / μ ∧ L / μ < 5 / 3 ∧ 0 < α + 2 * optimalReflectedModulus (L / μ) := by
  have hβ_pos : 0 < β := by linarith
  set κ : ℝ := optimalReflectedModulus (L / μ)
  have hκ_nn : 0 ≤ κ := Real.sqrt_nonneg _
  have hακ_pos : 0 < α * κ := lt_of_lt_of_le hβ_pos hβα
  have hκ_ne : κ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hακ_pos
    exact lt_irrefl 0 hακ_pos
  have hκ_pos : 0 < κ := lt_of_le_of_ne hκ_nn hκ_ne.symm
  have hα_pos : 0 < α := pos_of_mul_pos_left hακ_pos hκ_nn
  have hrad_pos : 0 < (L / μ - 1) / (L / μ + 1) := by
    by_contra hle
    push Not at hle
    exact hκ_ne (Real.sqrt_eq_zero_of_nonpos hle)
  have hγ_pos : 0 < L / μ := div_pos hL hμ
  have hden_pos : 0 < L / μ + 1 := by linarith
  have hnum_pos : 0 < L / μ - 1 := by
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hle hden_pos.le) hrad_pos
  have h1γ : 1 < L / μ := by linarith
  have hμL : μ < L := by
    have h := (lt_div_iff₀ hμ).mp h1γ
    linarith
  have hκ_half : κ < 1 / 2 := by linarith
  have hsq_lt : (L / μ - 1) / (L / μ + 1) < 1 / 4 := by
    have hsq : κ ^ 2 < (1 / 2 : ℝ) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hκ_pos]; norm_num; exact hκ_half)
    dsimp only [κ] at hsq
    rw [optimalReflectedModulus_def, Real.sq_sqrt hrad_pos.le] at hsq
    linarith
  have hγ_53 : L / μ < 5 / 3 := by
    rw [div_lt_iff₀ hden_pos] at hsq_lt
    linarith
  exact ⟨hβ_pos, hα_pos, hκ_pos, hμL, h1γ, hγ_53, by linarith⟩

/-- When $0 < \mu \le L < \frac{5}{4} \mu$, the optimal reflected-resolvent contraction modulus
satisfies `optimalReflectedModulus (L / μ) < 1 / 3`. -/
theorem optimalReflectedModulus_lt_one_third_of_lt_five_fourths {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hL : L < (5 / 4) * μ) :
    optimalReflectedModulus (L / μ) < 1 / 3 := by
  rw [optimalReflectedModulus_def]
  have hγ_ge_one : 1 ≤ L / μ := (one_le_div hμ).mpr hμL
  have hγ_lt : L / μ < 5 / 4 := (div_lt_iff₀ hμ).mpr hL
  have hden_pos : 0 < L / μ + 1 := by linarith
  have hrad_nn : 0 ≤ (L / μ - 1) / (L / μ + 1) :=
    div_nonneg (sub_nonneg.mpr hγ_ge_one) hden_pos.le
  have hrad_lt : (L / μ - 1) / (L / μ + 1) < (1 / 3 : ℝ) ^ 2 := by
    rw [div_lt_iff₀ hden_pos]
    linarith
  calc Real.sqrt ((L / μ - 1) / (L / μ + 1))
      < Real.sqrt ((1 / 3 : ℝ) ^ 2) := Real.sqrt_lt_sqrt hrad_nn hrad_lt
    _ = 1 / 3 := Real.sqrt_sq (by positivity)

/-- Concrete positive parameter choice $\beta = 2 l$ and $\alpha = L_{\xi T}$ satisfying
$0 < \beta$, $0 < \alpha$, $2 l \le \beta \le \alpha L_{\xi T}$, and $\alpha + 2 L_{\xi T} < 1$
whenever $0 < \mu < L < \frac{5}{4} \mu$ and $0 < l < \frac{1}{2} L_{\xi T}^2$. -/
theorem parametersAssums_of_remark1 {μ L l : ℝ}
    (hμ : 0 < μ) (hμL : μ < L) (hL : L < (5 / 4) * μ) (hl_pos : 0 < l)
    (hl_lt : l < (1 / 2) * optimalReflectedModulus (L / μ) ^ 2) :
    0 < 2 * l ∧ 0 < optimalReflectedModulus (L / μ) ∧
      2 * l ≤ 2 * l ∧
      2 * l ≤ optimalReflectedModulus (L / μ) * optimalReflectedModulus (L / μ) ∧
      optimalReflectedModulus (L / μ) + 2 * optimalReflectedModulus (L / μ) < 1 := by
  have h13 := optimalReflectedModulus_lt_one_third_of_lt_five_fourths hμ hμL.le hL
  have hγ_gt : 1 < L / μ := (one_lt_div hμ).mpr hμL
  have hκ_pos : 0 < optimalReflectedModulus (L / μ) := by
    rw [optimalReflectedModulus_def]
    exact Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  refine ⟨by linarith, hκ_pos, le_rfl, ?_, by linarith⟩
  nlinarith

end ScalarParameters

section HilbertContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- General weighted Lipschitz estimate for `splittingMap C T Φ (1 / L)` on $H \times H \times S$
without requiring $\alpha + 2 L_{\xi T} < 1$: whenever $0 < \mu \le L$, $0 \le \alpha$, and
$2 l \le \beta \le \alpha L_{\xi T}$, every $w_1, w_2 \in H \times H \times H$ with
$w_{1,3}, w_{2,3} \in S$ satisfies
$\|\rho(w_1) - \rho(w_2)\|_1 \le (\alpha + 2 L_{\xi T}) \|w_1 - w_2\|_1$. -/
theorem triplexNorm_splittingMap_sub_le_of_le [CompleteSpace H] {C S : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {Φ : H → Set H} (hΦ : ∀ x ∈ S, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    {μ L l α β : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hl : 0 ≤ l) (hα : 0 ≤ α)
    {T : H → H} (hT_mono : IsStronglyMonotoneOperator μ T)
    (hT_lip : ∀ x y : H, ‖T x - T y‖ ≤ L * ‖x - y‖)
    (hproj_lip : IsProjLipschitzOn l S Φ)
    (hlβ : 2 * l ≤ β) (hβα : β ≤ α * optimalReflectedModulus (L / μ))
    {w₁ w₂ : H × H × H} (hw₁ : w₁.2.2 ∈ S) (hw₂ : w₂.2.2 ∈ S) :
    triplexNorm α β (splittingMap C T Φ (1 / L) w₁ - splittingMap C T Φ (1 / L) w₂) ≤
      (α + 2 * optimalReflectedModulus (L / μ)) * triplexNorm α β (w₁ - w₂) := by
  rcases w₁ with ⟨z₁, y₁, x₁⟩
  rcases w₂ with ⟨z₂, y₂, x₂⟩
  dsimp only at hw₁ hw₂
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hξ : 0 < (1 / L : ℝ) := one_div_pos.mpr hL
  have hβ_nn : 0 ≤ β := by linarith
  obtain ⟨hne₁, hcl₁, hcvx₁⟩ := hΦ x₁ hw₁
  obtain ⟨hne₂, hcl₂, hcvx₂⟩ := hΦ x₂ hw₂
  have hJ₁ : ∀ u : H,
      MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone (Φ x₁)) (1 / L) u =
        Metric.nearestPointProj (Φ x₁) u :=
    MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj hne₁ hcl₁ hcvx₁ hξ
  have hJ₂ : ∀ u : H,
      MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone (Φ x₂)) (1 / L) u =
        Metric.nearestPointProj (Φ x₂) u :=
    MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj hne₂ hcl₂ hcvx₂ hξ
  set p₁ : H := Metric.nearestPointProj (Φ x₁) y₁
  set p₂ : H := Metric.nearestPointProj (Φ x₂) y₂
  have hp_diff : ‖p₁ - p₂‖ ≤ triplexNorm α β ((z₁, y₁, x₁) - (z₂, y₂, x₂)) := by
    have h1 : ‖p₁ - p₂‖ ≤
        ‖Metric.nearestPointProj (Φ x₁) y₁ - Metric.nearestPointProj (Φ x₂) y₁‖ +
          ‖Metric.nearestPointProj (Φ x₂) y₁ - Metric.nearestPointProj (Φ x₂) y₂‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h2 : ‖Metric.nearestPointProj (Φ x₁) y₁ - Metric.nearestPointProj (Φ x₂) y₁‖ ≤
        l * ‖x₁ - x₂‖ := hproj_lip x₁ hw₁ x₂ hw₂ y₁
    have h3 : ‖Metric.nearestPointProj (Φ x₂) y₁ - Metric.nearestPointProj (Φ x₂) y₂‖ ≤
        ‖y₁ - y₂‖ := norm_nearestPointProj_sub_le hne₂ hcl₂ hcvx₂ y₁ y₂
    have hl_le_β : l * ‖x₁ - x₂‖ ≤ β * ‖x₁ - x₂‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hαz_nn : 0 ≤ α * ‖z₁ - z₂‖ := mul_nonneg hα (norm_nonneg _)
    rw [triplexNorm_def]
    dsimp only [Prod.fst_sub, Prod.snd_sub]
    linarith
  have hrefl_arg : ‖((2 : ℝ) • p₁ - y₁) - ((2 : ℝ) • p₂ - y₂)‖ ≤
      triplexNorm α β ((z₁, y₁, x₁) - (z₂, y₂, x₂)) := by
    set q₁₂ : H := Metric.nearestPointProj (Φ x₁) y₂
    have hdecomp : ((2 : ℝ) • p₁ - y₁) - ((2 : ℝ) • p₂ - y₂) =
        (MonotoneOperator.reflectedOp (Metric.nearestPointProj (Φ x₁)) y₁ -
          MonotoneOperator.reflectedOp (Metric.nearestPointProj (Φ x₁)) y₂) +
        (2 : ℝ) • (q₁₂ - p₂) := by
      simp only [MonotoneOperator.reflectedOp_apply, p₁, q₁₂, smul_sub]
      abel
    have hr_lip : LipschitzWith 1
        (MonotoneOperator.reflectedOp (Metric.nearestPointProj (Φ x₁))) :=
      MonotoneOperator.isFirmlyNonexpansive_iff_lipschitzWith_one_reflectedOp.mp
        (isFirmlyNonexpansive_nearestPointProj hne₁ hcl₁ hcvx₁)
    have hr_le : ‖MonotoneOperator.reflectedOp (Metric.nearestPointProj (Φ x₁)) y₁ -
        MonotoneOperator.reflectedOp (Metric.nearestPointProj (Φ x₁)) y₂‖ ≤ ‖y₁ - y₂‖ := by
      simpa [dist_eq_norm] using hr_lip.dist_le_mul y₁ y₂
    have h2proj : ‖(2 : ℝ) • (q₁₂ - p₂)‖ ≤ 2 * l * ‖x₁ - x₂‖ := by
      rw [norm_smul, Real.norm_ofNat, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hproj_lip x₁ hw₁ x₂ hw₂ y₂) zero_le_two
    have h2β : 2 * l * ‖x₁ - x₂‖ ≤ β * ‖x₁ - x₂‖ :=
      mul_le_mul_of_nonneg_right hlβ (norm_nonneg _)
    have htri := (norm_add_le _ _).trans (add_le_add hr_le (h2proj.trans h2β))
    rw [← hdecomp] at htri
    have hαz_nn : 0 ≤ α * ‖z₁ - z₂‖ := mul_nonneg hα (norm_nonneg _)
    rw [triplexNorm_def]
    dsimp only [Prod.fst_sub, Prod.snd_sub]
    linarith
  set κ : ℝ := optimalReflectedModulus (L / μ)
  have hκ_nn : 0 ≤ κ := Real.sqrt_nonneg _
  have hRT_le :
      ‖MonotoneOperator.reflectedOp
          (MonotoneOperator.resolvent (MonotoneOperator.ofFun T) (1 / L)) ((2 : ℝ) • p₁ - y₁) -
        MonotoneOperator.reflectedOp
          (MonotoneOperator.resolvent (MonotoneOperator.ofFun T) (1 / L)) ((2 : ℝ) • p₂ - y₂)‖ ≤
      κ * triplexNorm α β ((z₁, y₁, x₁) - (z₂, y₂, x₂)) := by
    have hgis := norm_reflectedOp_resolvent_sub_le hμ hμL hξ hT_mono hT_lip
      ((2 : ℝ) • p₁ - y₁) ((2 : ℝ) • p₂ - y₂)
    rw [reflectedResolventModulus_inv_eq hμ hL] at hgis
    exact hgis.trans (mul_le_mul_of_nonneg_left hrefl_arg hκ_nn)
  have hPC_le : β * ‖Metric.nearestPointProj C z₁ - Metric.nearestPointProj C z₂‖ ≤
      κ * triplexNorm α β ((z₁, y₁, x₁) - (z₂, y₂, x₂)) := by
    have h1 : β * ‖Metric.nearestPointProj C z₁ - Metric.nearestPointProj C z₂‖ ≤
        β * ‖z₁ - z₂‖ :=
      mul_le_mul_of_nonneg_left (norm_nearestPointProj_sub_le hC_ne hC_closed hC_conv z₁ z₂) hβ_nn
    have h2 : β * ‖z₁ - z₂‖ ≤ (α * κ) * ‖z₁ - z₂‖ :=
      mul_le_mul_of_nonneg_right hβα (norm_nonneg _)
    have h3 : α * ‖z₁ - z₂‖ ≤ triplexNorm α β ((z₁, y₁, x₁) - (z₂, y₂, x₂)) := by
      rw [triplexNorm_def]
      dsimp only [Prod.fst_sub, Prod.snd_sub]
      linarith [norm_nonneg (y₁ - y₂), mul_nonneg hβ_nn (norm_nonneg (x₁ - x₂))]
    calc β * ‖Metric.nearestPointProj C z₁ - Metric.nearestPointProj C z₂‖
        ≤ (α * κ) * ‖z₁ - z₂‖ := h1.trans h2
      _ = κ * (α * ‖z₁ - z₂‖) := by ring
      _ ≤ κ * triplexNorm α β ((z₁, y₁, x₁) - (z₂, y₂, x₂)) :=
          mul_le_mul_of_nonneg_left h3 hκ_nn
  have hαp_le : α * ‖p₁ - p₂‖ ≤ α * triplexNorm α β ((z₁, y₁, x₁) - (z₂, y₂, x₂)) :=
    mul_le_mul_of_nonneg_left hp_diff hα
  simp only [triplexNorm_def, splittingMap_def, Prod.fst_sub, Prod.snd_sub, hJ₁, hJ₂]
  change α * ‖p₁ - p₂‖ +
      ‖MonotoneOperator.reflectedOp
          (MonotoneOperator.resolvent (MonotoneOperator.ofFun T) (1 / L)) ((2 : ℝ) • p₁ - y₁) -
        MonotoneOperator.reflectedOp
          (MonotoneOperator.resolvent (MonotoneOperator.ofFun T) (1 / L)) ((2 : ℝ) • p₂ - y₂)‖ +
      β * ‖Metric.nearestPointProj C z₁ - Metric.nearestPointProj C z₂‖ ≤
    (α + 2 * κ) * (α * ‖z₁ - z₂‖ + ‖y₁ - y₂‖ + β * ‖x₁ - x₂‖)
  rw [show α * ‖z₁ - z₂‖ + ‖y₁ - y₂‖ + β * ‖x₁ - x₂‖ =
      triplexNorm α β ((z₁, y₁, x₁) - (z₂, y₂, x₂)) from rfl]
  linarith

/-- Strict contraction of `splittingMap C T Φ (1 / L)` in `triplexNorm α β` on $H \times H \times C$
with factor $\delta = \alpha + 2 L_{\xi T} < 1$ under `(A1)`–`(A4)` on $C$ and
$2 l \le \beta \le \alpha L_{\xi T}$, $\alpha + 2 L_{\xi T} < 1$. -/
theorem triplexNorm_splittingMap_sub_le [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {Φ : H → Set H} (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    {μ L l α β : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hl : 0 < l)
    {T : H → H} (hT_mono : IsStronglyMonotoneOperator μ T)
    (hT_lip : ∀ x y : H, ‖T x - T y‖ ≤ L * ‖x - y‖)
    (hproj_lip : IsProjLipschitzOn l C Φ)
    (hlβ : 2 * l ≤ β) (hβα : β ≤ α * optimalReflectedModulus (L / μ))
    (hδ_lt : α + 2 * optimalReflectedModulus (L / μ) < 1)
    {w₁ w₂ : H × H × H} (hw₁ : w₁.2.2 ∈ C) (hw₂ : w₂.2.2 ∈ C) :
    triplexNorm α β (splittingMap C T Φ (1 / L) w₁ - splittingMap C T Φ (1 / L) w₂) ≤
      (α + 2 * optimalReflectedModulus (L / μ)) * triplexNorm α β (w₁ - w₂) := by
  obtain ⟨-, hα_pos, -, hμL, -⟩ := parametersAssums_bounds hμ hL hl hlβ hβα hδ_lt
  exact triplexNorm_splittingMap_sub_le_of_le hC_ne hC_closed hC_conv hΦ hμ hμL.le hl.le
    hα_pos.le hT_mono hT_lip hproj_lip hlβ hβα hw₁ hw₂

/-- Global contraction of `splittingMap C T Φ (1 / L)` on all of $H \times H \times H$ when
nonempty-closed-convexity and projection Lipschitz continuity of $\Phi$ hold on `Set.univ`. -/
theorem triplexNorm_splittingMap_sub_le_univ [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {Φ : H → Set H} (hΦ : ∀ x : H, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    {μ L l α β : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hl : 0 < l)
    {T : H → H} (hT_mono : IsStronglyMonotoneOperator μ T)
    (hT_lip : ∀ x y : H, ‖T x - T y‖ ≤ L * ‖x - y‖)
    (hproj_lip : IsProjLipschitzOn l Set.univ Φ)
    (hlβ : 2 * l ≤ β) (hβα : β ≤ α * optimalReflectedModulus (L / μ))
    (hδ_lt : α + 2 * optimalReflectedModulus (L / μ) < 1)
    (w₁ w₂ : H × H × H) :
    triplexNorm α β (splittingMap C T Φ (1 / L) w₁ - splittingMap C T Φ (1 / L) w₂) ≤
      (α + 2 * optimalReflectedModulus (L / μ)) * triplexNorm α β (w₁ - w₂) := by
  obtain ⟨-, hα_pos, -, hμL, -⟩ := parametersAssums_bounds hμ hL hl hlβ hβα hδ_lt
  exact triplexNorm_splittingMap_sub_le_of_le (S := Set.univ) hC_ne hC_closed hC_conv
    (fun x _ ↦ hΦ x) hμ hμL.le hl.le hα_pos.le hT_mono hT_lip hproj_lip hlβ hβα trivial trivial

/-- Unique existence of the fixed-point splitting triplex in $H \times H \times H$ at step size
$\xi = 1 / L$ under `(A1)`–`(A4)` on $C$ and $2 l \le \beta \le \alpha L_{\xi T}$,
$\alpha + 2 L_{\xi T} < 1$. -/
theorem existsUnique_isSplittingTriplex [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {Φ : H → Set H} (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    {μ L l α β : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hl : 0 < l)
    {T : H → H} (hT_mono : IsStronglyMonotoneOperator μ T)
    (hT_lip : ∀ x y : H, ‖T x - T y‖ ≤ L * ‖x - y‖)
    (hproj_lip : IsProjLipschitzOn l C Φ)
    (hlβ : 2 * l ≤ β) (hβα : β ≤ α * optimalReflectedModulus (L / μ))
    (hδ_lt : α + 2 * optimalReflectedModulus (L / μ) < 1) :
    ∃! w : H × H × H, IsSplittingTriplex C T Φ (1 / L) w := by
  obtain ⟨hβ_pos, hα_pos, -, -, -, -, hδ_pos⟩ :=
    parametersAssums_bounds hμ hL hl hlβ hβα hδ_lt
  set δ : ℝ := α + 2 * optimalReflectedModulus (L / μ)
  set ρ := splittingMap C T Φ (1 / L)
  have ⟨c₀, hc₀⟩ := hC_ne
  let u : ℕ → H × H × H := fun n ↦ ρ^[n] (0, 0, c₀)
  have hu_succ : ∀ n : ℕ, u (n + 1) = ρ (u n) := fun n ↦ Function.iterate_succ_apply' ρ n _
  have hu_mem : ∀ n : ℕ, (u n).2.2 ∈ C := by
    intro n
    induction n with
    | zero => exact hc₀
    | succ n _ =>
      rw [hu_succ]
      exact splittingMap_snd_snd_mem hC_ne hC_closed hC_conv T Φ (1 / L) (u n)
  set M : ℝ := triplexNorm α β (u 1 - u 0)
  have hstep : ∀ n : ℕ, triplexNorm α β (u (n + 1) - u n) ≤ M * δ ^ n := by
    intro n
    induction n with
    | zero => simp [M]
    | succ n ih =>
      calc triplexNorm α β (u (n + 2) - u (n + 1))
          = triplexNorm α β (ρ (u (n + 1)) - ρ (u n)) := by rw [hu_succ (n + 1), hu_succ n]
        _ ≤ δ * triplexNorm α β (u (n + 1) - u n) :=
            triplexNorm_splittingMap_sub_le hC_ne hC_closed hC_conv hΦ hμ hL hl hT_mono hT_lip
              hproj_lip hlβ hβα hδ_lt (hu_mem (n + 1)) (hu_mem n)
        _ ≤ δ * (M * δ ^ n) := mul_le_mul_of_nonneg_left ih hδ_pos.le
        _ = M * δ ^ (n + 1) := by rw [pow_succ]; ring
  have hcauchy_z : CauchySeq (fun n ↦ (u n).1) := by
    refine cauchySeq_of_le_geometric δ (M / α) hδ_lt fun n ↦ ?_
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖(u (n + 1)).1 - (u n).1‖
        ≤ triplexNorm α β (u (n + 1) - u n) / α :=
          (coord_le_triplexNorm hα_pos hβ_pos (u (n + 1) - u n)).1
      _ ≤ (M * δ ^ n) / α := div_le_div_of_nonneg_right (hstep n) hα_pos.le
      _ = (M / α) * δ ^ n := by ring
  have hcauchy_y : CauchySeq (fun n ↦ (u n).2.1) := by
    refine cauchySeq_of_le_geometric δ M hδ_lt fun n ↦ ?_
    rw [dist_eq_norm, norm_sub_rev]
    exact (coord_le_triplexNorm hα_pos hβ_pos (u (n + 1) - u n)).2.1.trans (hstep n)
  have hcauchy_x : CauchySeq (fun n ↦ (u n).2.2) := by
    refine cauchySeq_of_le_geometric δ (M / β) hδ_lt fun n ↦ ?_
    rw [dist_eq_norm, norm_sub_rev]
    calc ‖(u (n + 1)).2.2 - (u n).2.2‖
        ≤ triplexNorm α β (u (n + 1) - u n) / β :=
          (coord_le_triplexNorm hα_pos hβ_pos (u (n + 1) - u n)).2.2
      _ ≤ (M * δ ^ n) / β := div_le_div_of_nonneg_right (hstep n) hβ_pos.le
      _ = (M / β) * δ ^ n := by ring
  obtain ⟨zStar, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_z
  obtain ⟨yStar, hy_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_y
  obtain ⟨xStar, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_x
  set wStar : H × H × H := (zStar, yStar, xStar)
  have hxStar_mem : wStar.2.2 ∈ C :=
    hC_closed.mem_of_tendsto hx_lim (Eventually.of_forall hu_mem)
  have hnorm_lim : Tendsto (fun n ↦ triplexNorm α β (u n - wStar)) atTop (𝓝 0) := by
    have hz0 : Tendsto (fun n ↦ ‖(u n).1 - zStar‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hz_lim
    have hy0 : Tendsto (fun n ↦ ‖(u n).2.1 - yStar‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hy_lim
    have hx0 : Tendsto (fun n ↦ ‖(u n).2.2 - xStar‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hx_lim
    have hsum := ((hz0.const_mul α).add hy0).add (hx0.const_mul β)
    simpa [triplexNorm_def, wStar] using hsum
  have hρ_lim : Tendsto (fun n ↦ triplexNorm α β (u (n + 1) - ρ wStar)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ triplexNorm_nonneg hα_pos.le hβ_pos.le _) (fun n ↦ ?_)
      (by simpa using hnorm_lim.const_mul δ)
    rw [hu_succ]
    exact triplexNorm_splittingMap_sub_le hC_ne hC_closed hC_conv hΦ hμ hL hl hT_mono hT_lip
      hproj_lip hlβ hβα hδ_lt (hu_mem n) hxStar_mem
  have hfix : ρ wStar = wStar := by
    have hz_ρ : Tendsto (fun n ↦ (u (n + 1)).1) atTop (𝓝 (ρ wStar).1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (coord_le_triplexNorm hα_pos hβ_pos (u (n + 1) - ρ wStar)).1)
        (by simpa using hρ_lim.div_const α)
    have hy_ρ : Tendsto (fun n ↦ (u (n + 1)).2.1) atTop (𝓝 (ρ wStar).2.1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (coord_le_triplexNorm hα_pos hβ_pos (u (n + 1) - ρ wStar)).2.1) hρ_lim
    have hx_ρ : Tendsto (fun n ↦ (u (n + 1)).2.2) atTop (𝓝 (ρ wStar).2.2) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (coord_le_triplexNorm hα_pos hβ_pos (u (n + 1) - ρ wStar)).2.2)
        (by simpa using hρ_lim.div_const β)
    have hz_eq := tendsto_nhds_unique hz_ρ ((tendsto_add_atTop_iff_nat 1).mpr hz_lim)
    have hy_eq := tendsto_nhds_unique hy_ρ ((tendsto_add_atTop_iff_nat 1).mpr hy_lim)
    have hx_eq := tendsto_nhds_unique hx_ρ ((tendsto_add_atTop_iff_nat 1).mpr hx_lim)
    exact Prod.ext hz_eq (Prod.ext hy_eq hx_eq)
  have hwStar_sol : IsSplittingTriplex C T Φ (1 / L) wStar :=
    isFixedPt_splittingMap_iff_isSplittingTriplex.mp hfix
  refine ⟨wStar, hwStar_sol, fun w hw ↦ ?_⟩
  have hw_fix : ρ w = w := isFixedPt_splittingMap_iff_isSplittingTriplex.mpr hw
  have hw_mem : w.2.2 ∈ C := hw.mem hC_ne hC_closed hC_conv
  have hcon : triplexNorm α β (w - wStar) ≤ δ * triplexNorm α β (w - wStar) := by
    calc triplexNorm α β (w - wStar)
        = triplexNorm α β (ρ w - ρ wStar) := by rw [hw_fix, hfix]
      _ ≤ δ * triplexNorm α β (w - wStar) :=
          triplexNorm_splittingMap_sub_le hC_ne hC_closed hC_conv hΦ hμ hL hl hT_mono hT_lip
            hproj_lip hlβ hβα hδ_lt hw_mem hxStar_mem
  have hnn : 0 ≤ triplexNorm α β (w - wStar) := triplexNorm_nonneg hα_pos.le hβ_pos.le _
  have h0 : triplexNorm α β (w - wStar) = 0 := by nlinarith
  exact sub_eq_zero.mp ((triplexNorm_eq_zero_iff hα_pos hβ_pos).mp h0)

/-- Unique existence of the projected QVI solution `IsProjectedQVISol C T Φ x` under `(A1)`–`(A4)`
on $C$ and $2 l \le \beta \le \alpha L_{\xi T}$, $\alpha + 2 L_{\xi T} < 1$. -/
theorem existsUnique_isProjectedQVISol [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {Φ : H → Set H} (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    {μ L l α β : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hl : 0 < l)
    {T : H → H} (hT_mono : IsStronglyMonotoneOperator μ T)
    (hT_lip : ∀ x y : H, ‖T x - T y‖ ≤ L * ‖x - y‖)
    (hproj_lip : IsProjLipschitzOn l C Φ)
    (hlβ : 2 * l ≤ β) (hβα : β ≤ α * optimalReflectedModulus (L / μ))
    (hδ_lt : α + 2 * optimalReflectedModulus (L / μ) < 1) :
    ∃! x : H, IsProjectedQVISol C T Φ x := by
  have hξ : 0 < (1 / L : ℝ) := one_div_pos.mpr hL
  have hT_max := isMaximalMonotone_ofFun_of_stronglyMonotone_lipschitz hμ hL.le hT_mono hT_lip
  obtain ⟨wStar, hwStar, hwStar_uniq⟩ :=
    existsUnique_isSplittingTriplex hC_ne hC_closed hC_conv hΦ hμ hL hl hT_mono hT_lip
      hproj_lip hlβ hβα hδ_lt
  refine ⟨wStar.2.2,
    isProjectedQVISol_of_isSplittingTriplex hC_ne hC_closed hC_conv hΦ hT_max hξ hwStar, ?_⟩
  rintro x ⟨z, hxz⟩
  have htrip :=
    isSplittingTriplex_of_isProjectedQVISolWith hC_ne hC_closed hC_conv hΦ hT_max hξ hxz
  have heq := hwStar_uniq (z, z - (1 / L) • T z, x) htrip
  exact congrArg (fun w : H × H × H ↦ w.2.2) heq

end HilbertContraction

/-! ### Douglas–Rachford and Projected-Gradient Iterations and Linear Convergence -/

section AlgorithmsAndConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coupled state sequence $(x_k, y_k) \in H \times H$ generated by the Douglas–Rachford splitting
iteration with initial points $(x_0, y_0)$ and step size $\xi$: given $(x_k, y_k)$, one sets
$z_{k+1} = P_{\Phi(x_k)}(y_k)$, $x_{k+1} = P_C(z_{k+1})$, and
$y_{k+1} = R_{\xi T}(2 z_{k+1} - y_k)$. -/
noncomputable def alg1State (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ) (x₀ y₀ : H) :
    ℕ → H × H
  | 0 => (x₀, y₀)
  | k + 1 =>
      let s := alg1State C T Φ ξ x₀ y₀ k
      let z := Metric.nearestPointProj (Φ s.1) s.2
      (Metric.nearestPointProj C z,
       MonotoneOperator.reflectedOp
         (MonotoneOperator.resolvent (MonotoneOperator.ofFun T) ξ) ((2 : ℝ) • z - s.2))

/-- Definitional unfolding of `alg1State`. -/
theorem alg1State_def (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ) (x₀ y₀ : H) :
    ∀ k : ℕ, alg1State C T Φ ξ x₀ y₀ k =
      match k with
      | 0 => (x₀, y₀)
      | m + 1 =>
          let s := alg1State C T Φ ξ x₀ y₀ m
          let z := Metric.nearestPointProj (Φ s.1) s.2
          (Metric.nearestPointProj C z,
           MonotoneOperator.reflectedOp
             (MonotoneOperator.resolvent (MonotoneOperator.ofFun T) ξ) ((2 : ℝ) • z - s.2))
  | 0 => rfl
  | _ + 1 => rfl

/-- Projected sequence $x_k \in H$ generated by the Douglas–Rachford splitting iteration. -/
noncomputable def alg1X (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ) (x₀ y₀ : H)
    (k : ℕ) : H :=
  (alg1State C T Φ ξ x₀ y₀ k).1

/-- Definitional equality for `alg1X`. -/
theorem alg1X_def (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ) (x₀ y₀ : H) (k : ℕ) :
    alg1X C T Φ ξ x₀ y₀ k = (alg1State C T Φ ξ x₀ y₀ k).1 :=
  rfl

/-- Auxiliary dual/splitting sequence $y_k \in H$ generated by the Douglas–Rachford splitting
iteration. -/
noncomputable def alg1Y (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ) (x₀ y₀ : H)
    (k : ℕ) : H :=
  (alg1State C T Φ ξ x₀ y₀ k).2

/-- Definitional equality for `alg1Y`. -/
theorem alg1Y_def (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ) (x₀ y₀ : H) (k : ℕ) :
    alg1Y C T Φ ξ x₀ y₀ k = (alg1State C T Φ ξ x₀ y₀ k).2 :=
  rfl

/-- Auxiliary constraint-projection sequence $z_k \in H$ of the Douglas–Rachford splitting
iteration, satisfying $z_0 = P_{\Phi(x_0)}(y_0)$ and $z_{k+1} = P_{\Phi(x_k)}(y_k)$ for all
$k \in \mathbb{N}$. -/
noncomputable def alg1Z (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ) (x₀ y₀ : H) : ℕ → H
  | 0 => Metric.nearestPointProj (Φ x₀) y₀
  | k + 1 => Metric.nearestPointProj (Φ (alg1X C T Φ ξ x₀ y₀ k)) (alg1Y C T Φ ξ x₀ y₀ k)

/-- Definitional unfolding of `alg1Z`. -/
theorem alg1Z_def (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ) (x₀ y₀ : H) :
    ∀ k : ℕ, alg1Z C T Φ ξ x₀ y₀ k =
      match k with
      | 0 => Metric.nearestPointProj (Φ x₀) y₀
      | m + 1 => Metric.nearestPointProj (Φ (alg1X C T Φ ξ x₀ y₀ m)) (alg1Y C T Φ ξ x₀ y₀ m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value $x_0$ of `alg1X`. -/
@[simp, grind =]
theorem alg1X_zero (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ) (x₀ y₀ : H) :
    alg1X C T Φ ξ x₀ y₀ 0 = x₀ :=
  rfl

/-- Initial value $y_0$ of `alg1Y`. -/
@[simp, grind =]
theorem alg1Y_zero (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ) (x₀ y₀ : H) :
    alg1Y C T Φ ξ x₀ y₀ 0 = y₀ :=
  rfl

/-- Initial value $P_{\Phi(x_0)}(y_0)$ of `alg1Z`. -/
@[simp, grind =]
theorem alg1Z_zero (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ) (x₀ y₀ : H) :
    alg1Z C T Φ ξ x₀ y₀ 0 = Metric.nearestPointProj (Φ x₀) y₀ :=
  rfl

/-- Step recurrence $z_{k+1} = P_{\Phi(x_k)}(y_k)$ for `alg1Z`. -/
@[simp, grind =]
theorem alg1Z_succ (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ) (x₀ y₀ : H) (k : ℕ) :
    alg1Z C T Φ ξ x₀ y₀ (k + 1) =
      Metric.nearestPointProj (Φ (alg1X C T Φ ξ x₀ y₀ k)) (alg1Y C T Φ ξ x₀ y₀ k) :=
  rfl

/-- Step recurrence $y_{k+1} = R_{\xi T}(2 z_{k+1} - y_k)$ for `alg1Y`. -/
@[simp, grind =]
theorem alg1Y_succ (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ) (x₀ y₀ : H) (k : ℕ) :
    alg1Y C T Φ ξ x₀ y₀ (k + 1) =
      MonotoneOperator.reflectedOp
        (MonotoneOperator.resolvent (MonotoneOperator.ofFun T) ξ)
        ((2 : ℝ) • alg1Z C T Φ ξ x₀ y₀ (k + 1) - alg1Y C T Φ ξ x₀ y₀ k) :=
  rfl

/-- Step recurrence $x_{k+1} = P_C(z_{k+1})$ for `alg1X`. -/
@[simp, grind =]
theorem alg1X_succ (C : Set H) (T : H → H) (Φ : H → Set H) (ξ : ℝ) (x₀ y₀ : H) (k : ℕ) :
    alg1X C T Φ ξ x₀ y₀ (k + 1) = Metric.nearestPointProj C (alg1Z C T Φ ξ x₀ y₀ (k + 1)) :=
  rfl

/-- Feasibility of `alg1X`: when $C \subseteq H$ is nonempty, closed, and convex in a real Hilbert
space and $x_0 \in C$, every iterate $x_k$ belongs to $C$. -/
theorem alg1X_mem [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (T : H → H) (Φ : H → Set H) (ξ : ℝ) {x₀ : H} (hx₀ : x₀ ∈ C)
    (y₀ : H) (k : ℕ) :
    alg1X C T Φ ξ x₀ y₀ k ∈ C := by
  induction k with
  | zero => exact hx₀
  | succ k _ =>
    rw [alg1X_succ]
    exact nearestPointProj_mem_of_closed_convex hC_ne hC_closed hC_conv _

/-- Feasibility of `alg1Z`: under `(A1)` and `(A2)` on $C$ with $x_0 \in C$, every iterate
$z_{k+1}$ belongs to $\Phi(x_k)$. -/
theorem alg1Z_succ_mem [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {Φ : H → Set H}
    (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    (T : H → H) (ξ : ℝ) {x₀ : H} (hx₀ : x₀ ∈ C) (y₀ : H) (k : ℕ) :
    alg1Z C T Φ ξ x₀ y₀ (k + 1) ∈ Φ (alg1X C T Φ ξ x₀ y₀ k) := by
  obtain ⟨hne, hcl, hcvx⟩ := hΦ _ (alg1X_mem hC_ne hC_closed hC_conv T Φ ξ hx₀ y₀ k)
  rw [alg1Z_succ]
  exact nearestPointProj_mem_of_closed_convex hne hcl hcvx _

/-- Stopping-criterion characterization for the Douglas–Rachford splitting iteration: under `(A1)`
and `(A2)` on $C$, $x_0 \in C$, and $\xi > 0$, the stationarity condition
$y_{k+1} = y_k \land x_{k+1} = x_k$ holds if and only if $(z_{k+1}, y_k, x_k)$ solves
`IsSplittingTriplex C T Φ ξ`. -/
theorem alg1_stop_iff_isSplittingTriplex [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {T : H → H} {Φ : H → Set H}
    (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    {x₀ : H} (hx₀ : x₀ ∈ C) (y₀ : H) {ξ : ℝ} (hξ : 0 < ξ) (k : ℕ) :
    alg1Y C T Φ ξ x₀ y₀ (k + 1) = alg1Y C T Φ ξ x₀ y₀ k ∧
        alg1X C T Φ ξ x₀ y₀ (k + 1) = alg1X C T Φ ξ x₀ y₀ k ↔
      IsSplittingTriplex C T Φ ξ
        (alg1Z C T Φ ξ x₀ y₀ (k + 1), alg1Y C T Φ ξ x₀ y₀ k, alg1X C T Φ ξ x₀ y₀ k) := by
  obtain ⟨hne, hcl, hcvx⟩ := hΦ _ (alg1X_mem hC_ne hC_closed hC_conv T Φ ξ hx₀ y₀ k)
  rw [isSplittingTriplex_iff, alg1Y_succ, alg1X_succ]
  dsimp only
  rw [MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj hne hcl hcvx hξ]
  constructor
  · rintro ⟨hy, hx⟩
    exact ⟨alg1Z_succ C T Φ ξ x₀ y₀ k, hy.symm, hx.symm⟩
  · rintro ⟨_, hy, hx⟩
    exact ⟨hy.symm, hx.symm⟩

/-- Inner projected-gradient step $y \mapsto P_{\Phi(x)}(y - \gamma T(y))$ of the definition-based
algorithm for non-self constraint QVIs. -/
noncomputable def alg2InnerStep (T : H → H) (Φ : H → Set H) (γ : ℝ) (x y : H) : H :=
  Metric.nearestPointProj (Φ x) (y - γ • T y)

/-- Definitional equality for `alg2InnerStep`. -/
theorem alg2InnerStep_def (T : H → H) (Φ : H → Set H) (γ : ℝ) (x y : H) :
    alg2InnerStep T Φ γ x y = Metric.nearestPointProj (Φ x) (y - γ • T y) :=
  rfl

/-- Evaluation unfolding lemma for `alg2InnerStep`. -/
@[simp, grind =]
theorem alg2InnerStep_apply (T : H → H) (Φ : H → Set H) (γ : ℝ) (x y : H) :
    alg2InnerStep T Φ γ x y = Metric.nearestPointProj (Φ x) (y - γ • T y) :=
  rfl

/-- Stopping-criterion characterization for the definition-based projected-gradient algorithm:
under `(A1)` and `(A2)` on $C$, $x \in C$, and $\gamma > 0$, the joint fixed-point condition
`alg2InnerStep T Φ γ x y = y ∧ P_C(alg2InnerStep T Φ γ x y) = x` holds if and only if $(x, y)$
satisfies `IsProjectedQVISolWith C T Φ x y`. -/
theorem alg2_stop_iff_isProjectedQVISolWith [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {T : H → H} {Φ : H → Set H}
    (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    {x y : H} (hx : x ∈ C) {γ : ℝ} (hγ : 0 < γ) :
    alg2InnerStep T Φ γ x y = y ∧ Metric.nearestPointProj C (alg2InnerStep T Φ γ x y) = x ↔
      IsProjectedQVISolWith C T Φ x y := by
  obtain ⟨hne, hcl, hcvx⟩ := hΦ x hx
  rw [isProjectedQVISolWith_iff_proj_eq_of_pos hne hcl hcvx hγ,
    mem_metricProjSet_iff_eq_nearestPointProj hC_ne hC_closed hC_conv, alg2InnerStep_apply]
  constructor
  · rintro ⟨hy, hx_eq⟩
    rw [hy] at hx_eq
    exact ⟨hx_eq.symm, hy.symm⟩
  · rintro ⟨hx_eq, hy⟩
    refine ⟨hy.symm, ?_⟩
    rw [← hy]
    exact hx_eq.symm

/-- Gauss–Seidel one-step contraction of the Douglas–Rachford weighted triplex error
$(z_{k+1} - z^*, y_k - y^*, x_k - x^*)$ with factor $\delta = \alpha + 2 L_{\xi T}$ at step size
$\xi = 1 / L$. -/
theorem alg1_triplexNorm_succ_le [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {Φ : H → Set H} (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    {μ L l α β : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hl : 0 < l)
    {T : H → H} (hT_mono : IsStronglyMonotoneOperator μ T)
    (hT_lip : ∀ x y : H, ‖T x - T y‖ ≤ L * ‖x - y‖)
    (hproj_lip : IsProjLipschitzOn l C Φ)
    (hlβ : 2 * l ≤ β) (hβα : β ≤ α * optimalReflectedModulus (L / μ))
    (hδ_lt : α + 2 * optimalReflectedModulus (L / μ) < 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) (y₀ : H) {wStar : H × H × H}
    (hw : IsSplittingTriplex C T Φ (1 / L) wStar) (k : ℕ) :
    triplexNorm α β
        (alg1Z C T Φ (1 / L) x₀ y₀ (k + 2) - wStar.1,
         alg1Y C T Φ (1 / L) x₀ y₀ (k + 1) - wStar.2.1,
         alg1X C T Φ (1 / L) x₀ y₀ (k + 1) - wStar.2.2) ≤
      (α + 2 * optimalReflectedModulus (L / μ)) *
        triplexNorm α β
          (alg1Z C T Φ (1 / L) x₀ y₀ (k + 1) - wStar.1,
           alg1Y C T Φ (1 / L) x₀ y₀ k - wStar.2.1,
           alg1X C T Φ (1 / L) x₀ y₀ k - wStar.2.2) := by
  obtain ⟨hβ_pos, hα_pos, hκ_pos, hμL, -⟩ :=
    parametersAssums_bounds hμ hL hl hlβ hβα hδ_lt
  have hξ : 0 < (1 / L : ℝ) := one_div_pos.mpr hL
  set xk := alg1X C T Φ (1 / L) x₀ y₀ k
  set yk := alg1Y C T Φ (1 / L) x₀ y₀ k
  set zk1 := alg1Z C T Φ (1 / L) x₀ y₀ (k + 1)
  set xk1 := alg1X C T Φ (1 / L) x₀ y₀ (k + 1)
  set yk1 := alg1Y C T Φ (1 / L) x₀ y₀ (k + 1)
  set zk2 := alg1Z C T Φ (1 / L) x₀ y₀ (k + 2)
  have hxk_mem : xk ∈ C := alg1X_mem hC_ne hC_closed hC_conv T Φ (1 / L) hx₀ y₀ k
  have hxk1_mem : xk1 ∈ C := alg1X_mem hC_ne hC_closed hC_conv T Φ (1 / L) hx₀ y₀ (k + 1)
  have hxStar_mem : wStar.2.2 ∈ C := hw.mem hC_ne hC_closed hC_conv
  obtain ⟨hne_k, hcl_k, hcvx_k⟩ := hΦ xk hxk_mem
  obtain ⟨hne_s, hcl_s, hcvx_s⟩ := hΦ wStar.2.2 hxStar_mem
  have hw_proj :=
    (isSplittingTriplex_iff_proj hC_ne hC_closed hC_conv hΦ hξ).mp hw
  set κ : ℝ := optimalReflectedModulus (L / μ)
  have hκ_le_one : κ ≤ 1 := by linarith
  set Ek : ℝ := triplexNorm α β (zk1 - wStar.1, yk - wStar.2.1, xk - wStar.2.2)
  have hEk_nn : 0 ≤ Ek := triplexNorm_nonneg hα_pos.le hβ_pos.le _
  have hrefl_arg : ‖((2 : ℝ) • zk1 - yk) - ((2 : ℝ) • wStar.1 - wStar.2.1)‖ ≤
      ‖yk - wStar.2.1‖ + β * ‖xk - wStar.2.2‖ := by
    have hzk1 : zk1 = Metric.nearestPointProj (Φ xk) yk := rfl
    have hzs : wStar.1 = Metric.nearestPointProj (Φ wStar.2.2) wStar.2.1 := hw_proj.1
    set q : H := Metric.nearestPointProj (Φ xk) wStar.2.1
    have hdecomp : ((2 : ℝ) • zk1 - yk) - ((2 : ℝ) • wStar.1 - wStar.2.1) =
        (MonotoneOperator.reflectedOp (Metric.nearestPointProj (Φ xk)) yk -
          MonotoneOperator.reflectedOp (Metric.nearestPointProj (Φ xk)) wStar.2.1) +
        (2 : ℝ) • (q - wStar.1) := by
      rw [hzk1, MonotoneOperator.reflectedOp_apply, MonotoneOperator.reflectedOp_apply, smul_sub]
      dsimp only [q]
      abel
    have hr_lip : LipschitzWith 1
        (MonotoneOperator.reflectedOp (Metric.nearestPointProj (Φ xk))) :=
      MonotoneOperator.isFirmlyNonexpansive_iff_lipschitzWith_one_reflectedOp.mp
        (isFirmlyNonexpansive_nearestPointProj hne_k hcl_k hcvx_k)
    have hr_le : ‖MonotoneOperator.reflectedOp (Metric.nearestPointProj (Φ xk)) yk -
        MonotoneOperator.reflectedOp (Metric.nearestPointProj (Φ xk)) wStar.2.1‖ ≤
          ‖yk - wStar.2.1‖ := by
      simpa [dist_eq_norm] using hr_lip.dist_le_mul yk wStar.2.1
    have h2proj : ‖(2 : ℝ) • (q - wStar.1)‖ ≤ 2 * l * ‖xk - wStar.2.2‖ := by
      rw [hzs, norm_smul, Real.norm_ofNat, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hproj_lip xk hxk_mem wStar.2.2 hxStar_mem wStar.2.1)
        zero_le_two
    have h2β : 2 * l * ‖xk - wStar.2.2‖ ≤ β * ‖xk - wStar.2.2‖ :=
      mul_le_mul_of_nonneg_right hlβ (norm_nonneg _)
    have htri := (norm_add_le _ _).trans (add_le_add hr_le (h2proj.trans h2β))
    rwa [← hdecomp] at htri
  have hy_next : ‖yk1 - wStar.2.1‖ ≤ κ * (‖yk - wStar.2.1‖ + β * ‖xk - wStar.2.2‖) := by
    have hyk1 : yk1 = MonotoneOperator.reflectedOp
        (MonotoneOperator.resolvent (MonotoneOperator.ofFun T) (1 / L)) ((2 : ℝ) • zk1 - yk) := rfl
    conv_lhs => rw [hyk1, hw_proj.2.1]
    have hgis := norm_reflectedOp_resolvent_sub_le hμ hμL.le hξ hT_mono hT_lip
      ((2 : ℝ) • zk1 - yk) ((2 : ℝ) • wStar.1 - wStar.2.1)
    rw [reflectedResolventModulus_inv_eq hμ hL] at hgis
    exact hgis.trans (mul_le_mul_of_nonneg_left hrefl_arg hκ_pos.le)
  have hx_next : β * ‖xk1 - wStar.2.2‖ ≤ κ * (α * ‖zk1 - wStar.1‖) := by
    have hxk1_eq : xk1 = Metric.nearestPointProj C zk1 := rfl
    conv_lhs => rw [hxk1_eq, hw_proj.2.2]
    calc β * ‖Metric.nearestPointProj C zk1 - Metric.nearestPointProj C wStar.1‖
        ≤ β * ‖zk1 - wStar.1‖ :=
          mul_le_mul_of_nonneg_left
            (norm_nearestPointProj_sub_le hC_ne hC_closed hC_conv zk1 wStar.1) hβ_pos.le
      _ ≤ (α * κ) * ‖zk1 - wStar.1‖ := mul_le_mul_of_nonneg_right hβα (norm_nonneg _)
      _ = κ * (α * ‖zk1 - wStar.1‖) := by ring
  have hyx_sum : ‖yk1 - wStar.2.1‖ + β * ‖xk1 - wStar.2.2‖ ≤ κ * Ek := by
    have hEk_mul : κ * Ek =
        κ * (‖yk - wStar.2.1‖ + β * ‖xk - wStar.2.2‖) + κ * (α * ‖zk1 - wStar.1‖) := by
      change κ * (α * ‖zk1 - wStar.1‖ + ‖yk - wStar.2.1‖ + β * ‖xk - wStar.2.2‖) = _
      ring
    linarith
  have hz_next : ‖zk2 - wStar.1‖ ≤ κ * Ek := by
    have hzk2_eq : zk2 = Metric.nearestPointProj (Φ xk1) yk1 := rfl
    conv_lhs => rw [hzk2_eq, hw_proj.1]
    have h1 := norm_sub_le_norm_sub_add_norm_sub
      (Metric.nearestPointProj (Φ xk1) yk1)
      (Metric.nearestPointProj (Φ wStar.2.2) yk1)
      (Metric.nearestPointProj (Φ wStar.2.2) wStar.2.1)
    have h2 := hproj_lip xk1 hxk1_mem wStar.2.2 hxStar_mem yk1
    have h3 := norm_nearestPointProj_sub_le hne_s hcl_s hcvx_s yk1 wStar.2.1
    have hl_le : l * ‖xk1 - wStar.2.2‖ ≤ β * ‖xk1 - wStar.2.2‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  have hαz_next : α * ‖zk2 - wStar.1‖ ≤ α * Ek := by
    calc α * ‖zk2 - wStar.1‖
        ≤ α * (κ * Ek) := mul_le_mul_of_nonneg_left hz_next hα_pos.le
      _ ≤ α * (1 * Ek) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ_le_one hEk_nn) hα_pos.le
      _ = α * Ek := by ring
  have hκ_two : κ * Ek ≤ 2 * κ * Ek := by nlinarith
  change α * ‖zk2 - wStar.1‖ + ‖yk1 - wStar.2.1‖ + β * ‖xk1 - wStar.2.2‖ ≤ (α + 2 * κ) * Ek
  linarith

/-- Geometric contraction bound for the Douglas–Rachford weighted triplex error after $k$ steps:
$\|e_k\|_1 \le \delta^k \|e_0\|_1$ where $\delta = \alpha + 2 L_{\xi T}$. -/
theorem alg1_triplexNorm_le_pow [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {Φ : H → Set H} (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    {μ L l α β : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hl : 0 < l)
    {T : H → H} (hT_mono : IsStronglyMonotoneOperator μ T)
    (hT_lip : ∀ x y : H, ‖T x - T y‖ ≤ L * ‖x - y‖)
    (hproj_lip : IsProjLipschitzOn l C Φ)
    (hlβ : 2 * l ≤ β) (hβα : β ≤ α * optimalReflectedModulus (L / μ))
    (hδ_lt : α + 2 * optimalReflectedModulus (L / μ) < 1)
    {x₀ : H} (hx₀ : x₀ ∈ C) (y₀ : H) {wStar : H × H × H}
    (hw : IsSplittingTriplex C T Φ (1 / L) wStar) (k : ℕ) :
    triplexNorm α β
        (alg1Z C T Φ (1 / L) x₀ y₀ (k + 1) - wStar.1,
         alg1Y C T Φ (1 / L) x₀ y₀ k - wStar.2.1,
         alg1X C T Φ (1 / L) x₀ y₀ k - wStar.2.2) ≤
      (α + 2 * optimalReflectedModulus (L / μ)) ^ k *
        triplexNorm α β
          (alg1Z C T Φ (1 / L) x₀ y₀ 1 - wStar.1, y₀ - wStar.2.1, x₀ - wStar.2.2) := by
  obtain ⟨-, -, -, -, -, -, hδ_pos⟩ :=
    parametersAssums_bounds hμ hL hl hlβ hβα hδ_lt
  set δ : ℝ := α + 2 * optimalReflectedModulus (L / μ)
  induction k with
  | zero => simp
  | succ k ih =>
    calc triplexNorm α β
          (alg1Z C T Φ (1 / L) x₀ y₀ (k + 2) - wStar.1,
           alg1Y C T Φ (1 / L) x₀ y₀ (k + 1) - wStar.2.1,
           alg1X C T Φ (1 / L) x₀ y₀ (k + 1) - wStar.2.2)
        ≤ δ * triplexNorm α β
            (alg1Z C T Φ (1 / L) x₀ y₀ (k + 1) - wStar.1,
             alg1Y C T Φ (1 / L) x₀ y₀ k - wStar.2.1,
             alg1X C T Φ (1 / L) x₀ y₀ k - wStar.2.2) :=
          alg1_triplexNorm_succ_le hC_ne hC_closed hC_conv hΦ hμ hL hl hT_mono hT_lip
            hproj_lip hlβ hβα hδ_lt hx₀ y₀ hw k
      _ ≤ δ * (δ ^ k * triplexNorm α β
            (alg1Z C T Φ (1 / L) x₀ y₀ 1 - wStar.1, y₀ - wStar.2.1, x₀ - wStar.2.2)) :=
          mul_le_mul_of_nonneg_left ih hδ_pos.le
      _ = δ ^ (k + 1) * triplexNorm α β
            (alg1Z C T Φ (1 / L) x₀ y₀ 1 - wStar.1, y₀ - wStar.2.1, x₀ - wStar.2.2) := by
          rw [pow_succ]; ring

/-- Unique existence of the projected QVI solution and strong linear convergence of the
Douglas–Rachford splitting iterates $(z_{k+1}, y_k, x_k)$ to the unique splitting triplex
$(z^*, y^*, x^*)$ with explicit geometric rate $\delta = \alpha + 2 L_{\xi T} < 1$ under
`(A1)`–`(A4)` on $C$, $2 l \le \beta \le \alpha L_{\xi T}$, $\alpha < 1 - 2 L_{\xi T}$, and
$x_0 \in C$. -/
theorem theorem1_unique_and_convergence [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {Φ : H → Set H} (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    {μ L l α β : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hl : 0 < l)
    {T : H → H} (hT_mono : IsStronglyMonotoneOperator μ T)
    (hT_lip : ∀ x y : H, ‖T x - T y‖ ≤ L * ‖x - y‖)
    (hproj_lip : IsProjLipschitzOn l C Φ)
    (hlβ : 2 * l ≤ β) (hβα : β ≤ α * optimalReflectedModulus (L / μ))
    (hα_lt : α < 1 - 2 * optimalReflectedModulus (L / μ))
    {x₀ : H} (hx₀ : x₀ ∈ C) (y₀ : H) :
    (∃! x : H, IsProjectedQVISol C T Φ x) ∧
      ∃! wStar : H × H × H,
        IsSplittingTriplex C T Φ (1 / L) wStar ∧
        IsProjectedQVISolWith C T Φ wStar.2.2 wStar.1 ∧
        Filter.Tendsto (fun k ↦ alg1Z C T Φ (1 / L) x₀ y₀ (k + 1)) Filter.atTop (nhds wStar.1) ∧
        Filter.Tendsto (alg1Y C T Φ (1 / L) x₀ y₀) Filter.atTop (nhds wStar.2.1) ∧
        Filter.Tendsto (alg1X C T Φ (1 / L) x₀ y₀) Filter.atTop (nhds wStar.2.2) ∧
        ∀ k : ℕ,
          α * ‖alg1Z C T Φ (1 / L) x₀ y₀ (k + 1) - wStar.1‖ +
              ‖alg1Y C T Φ (1 / L) x₀ y₀ k - wStar.2.1‖ +
              β * ‖alg1X C T Φ (1 / L) x₀ y₀ k - wStar.2.2‖ ≤
            (α + 2 * optimalReflectedModulus (L / μ)) ^ k *
              (α * ‖alg1Z C T Φ (1 / L) x₀ y₀ 1 - wStar.1‖ +
                ‖y₀ - wStar.2.1‖ + β * ‖x₀ - wStar.2.2‖) := by
  have hδ_lt : α + 2 * optimalReflectedModulus (L / μ) < 1 := by linarith
  obtain ⟨hβ_pos, hα_pos, -, -, -, -, hδ_pos⟩ :=
    parametersAssums_bounds hμ hL hl hlβ hβα hδ_lt
  have hξ : 0 < (1 / L : ℝ) := one_div_pos.mpr hL
  refine ⟨existsUnique_isProjectedQVISol hC_ne hC_closed hC_conv hΦ hμ hL hl hT_mono hT_lip
    hproj_lip hlβ hβα hδ_lt, ?_⟩
  obtain ⟨wStar, hwStar, hwStar_uniq⟩ :=
    existsUnique_isSplittingTriplex hC_ne hC_closed hC_conv hΦ hμ hL hl hT_mono hT_lip
      hproj_lip hlβ hβα hδ_lt
  have hqvi : IsProjectedQVISolWith C T Φ wStar.2.2 wStar.1 :=
    isProjectedQVISolWith_of_isSplittingTriplex_stronglyMonotone
      hC_ne hC_closed hC_conv hΦ hμ hL.le hT_mono hT_lip hξ hwStar
  set δ : ℝ := α + 2 * optimalReflectedModulus (L / μ)
  let err : ℕ → H × H × H := fun k ↦
    (alg1Z C T Φ (1 / L) x₀ y₀ (k + 1) - wStar.1,
     alg1Y C T Φ (1 / L) x₀ y₀ k - wStar.2.1,
     alg1X C T Φ (1 / L) x₀ y₀ k - wStar.2.2)
  set E₀ : ℝ := triplexNorm α β
    (alg1Z C T Φ (1 / L) x₀ y₀ 1 - wStar.1, y₀ - wStar.2.1, x₀ - wStar.2.2)
  have hpow : ∀ k : ℕ, triplexNorm α β (err k) ≤ δ ^ k * E₀ := fun k ↦
    alg1_triplexNorm_le_pow hC_ne hC_closed hC_conv hΦ hμ hL hl hT_mono hT_lip
      hproj_lip hlβ hβα hδ_lt hx₀ y₀ hwStar k
  have herr_lim : Tendsto (fun k ↦ triplexNorm α β (err k)) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ triplexNorm_nonneg hα_pos.le hβ_pos.le (err k)) hpow
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ_pos.le hδ_lt).mul_const E₀)
  have hz_lim : Tendsto (fun k ↦ alg1Z C T Φ (1 / L) x₀ y₀ (k + 1)) atTop (𝓝 wStar.1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (coord_le_triplexNorm hα_pos hβ_pos (err k)).1)
      (by simpa using herr_lim.div_const α)
  have hy_lim : Tendsto (alg1Y C T Φ (1 / L) x₀ y₀) atTop (𝓝 wStar.2.1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (coord_le_triplexNorm hα_pos hβ_pos (err k)).2.1) herr_lim
  have hx_lim : Tendsto (alg1X C T Φ (1 / L) x₀ y₀) atTop (𝓝 wStar.2.2) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (coord_le_triplexNorm hα_pos hβ_pos (err k)).2.2)
      (by simpa using herr_lim.div_const β)
  refine ⟨wStar, ⟨hwStar, hqvi, hz_lim, hy_lim, hx_lim, fun k ↦ hpow k⟩, ?_⟩
  rintro w ⟨hw, -⟩
  exact hwStar_uniq w hw

end AlgorithmsAndConvergence

end Papers.arxiv_2407_13367
