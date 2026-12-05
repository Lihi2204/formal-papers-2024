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

public import PaperLib.Optimization.MonotoneOperator.Halpern

/-!
# Preliminaries and Operator Regularity for Non-Self Constraint QVIs

This module formalizes under standard Lean axioms the foundational definitions, equivalent
formulations, variational-analytic identities, Hausdorff-metric regularity characterizations, and
operator contraction estimates from Sections 1, 2, and 3 (through the reflected-resolvent
contraction modulus) of Maede Ramazannejad, *Douglas-Rachford splitting algorithm for projected
solution of quasi variational inequality with non-self constraint map*, `arXiv:2407.13367v1`.

1. **Projected solutions of non-self constraint QVIs and equivalent formulations**:
   `IsProjectedQVISolWith` and `IsProjectedQVISol` on a real inner product or Hilbert space `H`,
   reformulation via the normal-cone monotone inclusion $0 \in (T + N_{\Phi(x_0)})(z_0)$,
   projected-gradient fixed-point reformulation $z_0 = P_{\Phi(x_0)}(z_0 - \xi T(z_0))$, reduction
   to self-constraint QVIs (`IsSelfQVISol`) when $\Phi : C \rightrightarrows C$, reduction to
   Stampacchia variational inequalities (`GameTheory.IsVariationalInequalitySol`) when $\Phi$ is
   constant, and unique existence under strong monotonicity and Lipschitz continuity.
2. **Proximal, normal-cone, projection, and Hausdorff-metric identities**:
   agreement of the proximal operator of the characteristic indicator with metric projection,
   identification of $\partial I_C(x)$ with the convex normal cone $N_C(x)$ and its support-supremum
   characterization, firm nonexpansiveness and $1$-Lipschitz continuity of $P_C$, equivalence of
   Hausdorff Lipschitz continuity (`IsHausdorffLipschitzOn`) with Minkowski closed-ball inclusion,
   and the infimal-distance difference supremum formula for the Hausdorff metric.
3. **Projection Lipschitz regularity, Attouch–Wets estimation, and Giselsson contraction**:
   projection Lipschitz continuity (`IsProjLipschitzOn`) and its implication of Hausdorff Lipschitz
   continuity, the Attouch–Wets truncated Hausdorff projection estimate (`boundedHausdorffDist`,
   `norm_nearestPointProj_sub_le_sqrt_boundedHausdorffDist`) with its projection-Lipschitz
   sufficient condition, and Giselsson's sharp contraction factor (`reflectedResolventModulus`,
   `optimalReflectedModulus`) for the reflected resolvent $R_{\xi T}$ together with unique
   optimality of $\xi^* = 1 / L$.

## Main declarations

- `Papers.arxiv_2407_13367.IsProjectedQVISolWith`,
  `Papers.arxiv_2407_13367.IsProjectedQVISol`,
  `Papers.arxiv_2407_13367.isProjectedQVISolWith_iff_zero_mem_opAdd`,
  `Papers.arxiv_2407_13367.isProjectedQVISolWith_iff_forall_nonneg_proj_eq`,
  `Papers.arxiv_2407_13367.IsSelfQVISol`,
  `Papers.arxiv_2407_13367.isProjectedQVISol_self_iff`,
  `Papers.arxiv_2407_13367.isProjectedQVISol_const_self_iff`,
  `Papers.arxiv_2407_13367.existsUnique_isProjectedQVISol_const`:
  projected QVI formulations, special cases, and unique existence for constant constraint maps.
- `Papers.arxiv_2407_13367.proximalOp_charIndicator_eq_nearestPointProj`,
  `Papers.arxiv_2407_13367.subdifferential_charIndicator_eq_convexNormalCone`,
  `Papers.arxiv_2407_13367.mem_convexNormalCone_iff_isLUB_inner`,
  `Papers.arxiv_2407_13367.lipschitzWith_one_nearestPointProj`,
  `Papers.arxiv_2407_13367.IsHausdorffLipschitzOn`,
  `Papers.arxiv_2407_13367.isHausdorffLipschitzOn_iff_subset_add_closedBall`,
  `Papers.arxiv_2407_13367.hausdorffEDist_eq_iSup_abs_infDist_sub`,
  `Papers.arxiv_2407_13367.hausdorffDist_eq_sSup_abs_infDist_sub`:
  preliminaries on proximal operators, normal cones, metric projections, and Hausdorff distance.
- `Papers.arxiv_2407_13367.IsProjLipschitzOn`,
  `Papers.arxiv_2407_13367.isHausdorffLipschitzOn_of_isProjLipschitzOn`,
  `Papers.arxiv_2407_13367.boundedHausdorffDist`,
  `Papers.arxiv_2407_13367.norm_nearestPointProj_sub_le_sqrt_boundedHausdorffDist`,
  `Papers.arxiv_2407_13367.isProjLipschitzOn_of_sqrt_boundedHausdorffDist_le`,
  `Papers.arxiv_2407_13367.reflectedResolventModulus`,
  `Papers.arxiv_2407_13367.optimalReflectedModulus`,
  `Papers.arxiv_2407_13367.norm_reflectedOp_resolvent_sub_le`,
  `Papers.arxiv_2407_13367.lipschitzWith_reflectedOp_resolvent`,
  `Papers.arxiv_2407_13367.reflectedResolventModulus_inv_eq`,
  `Papers.arxiv_2407_13367.optimalReflectedModulus_le_reflectedResolventModulus`:
  regularity characterizations, Attouch–Wets bound, and Giselsson reflected-resolvent contraction.

## Source correspondence

Anchored to `main.tex` (`arXiv:2407.13367` (`v1`)):

- Section 1 (`lines 135–166`, and `line 274`):
  `IsProjectedQVISolWith`, `IsProjectedQVISol`, `mem_metricProjSet_iff_eq_nearestPointProj`,
  `isProjectedQVISolWith_iff_eq_nearestPointProj`, `isProjectedQVISolWith_iff_zero_mem_opAdd`,
  `isProjectedQVISol_iff_exists_zero_mem_opAdd`, `isProjectedQVISolWith_iff_proj_eq_of_pos`,
  `isProjectedQVISolWith_iff_forall_nonneg_proj_eq`,
  `isProjectedQVISol_iff_exists_forall_nonneg_proj_eq`, `IsSelfQVISol`,
  `isProjectedQVISolWith_self_iff`, `isProjectedQVISol_self_iff`,
  `isProjectedQVISol_const_self_iff`,
  `existsUnique_isVariationalInequalitySol_of_stronglyMonotone_lipschitz`,
  `existsUnique_isSelfQVISol_const`, `existsUnique_isProjectedQVISol_const`,
  `existsUnique_isProjectedQVISol_const_self`.
- Section 2 (`lines 171–255`,
  and `line 281`):
  `subdifferential_charIndicator_eq_convexNormalCone`, `mem_convexNormalCone_iff_isLUB_inner`,
  `proximalOp_charIndicator_eq_nearestPointProj`,
  `proximalOp_charIndicator_one_eq_nearestPointProj`, `isFirmlyNonexpansive_nearestPointProj`,
  `lipschitzWith_one_nearestPointProj`, `norm_nearestPointProj_sub_le`, `IsHausdorffLipschitzOn`,
  `isHausdorffLipschitzOn_iff_subset_add_closedBall`, `hausdorffEDist_eq_iSup_abs_infDist_sub`,
  `hausdorffDist_eq_sSup_abs_infDist_sub`.
- Section 3, Part 1 (`lines 262–389`, Proposition 1 `\label{RelLipA4}`,
  Proposition 2 `\label{relIneqLip}`, `line 353`, and Proposition 3 `lines 379–389`):
  `IsProjLipschitzOn`, `isProjLipschitzOn_zero_const`,
  `isHausdorffLipschitzOn_of_isProjLipschitzOn`, `hausdorffDist_le_of_isProjLipschitzOn`,
  `boundedHausdorffDist`, `norm_nearestPointProj_sub_le_sqrt_boundedHausdorffDist`,
  `isProjLipschitzOn_of_sqrt_boundedHausdorffDist_le`, `reflectedResolventModulus`,
  `optimalReflectedModulus`, `isMaximalMonotone_ofFun_of_stronglyMonotone_lipschitz`,
  `norm_reflectedOp_resolvent_sub_le`, `lipschitzWith_reflectedOp_resolvent`,
  `reflectedResolventModulus_inv_eq`, `optimalReflectedModulus_le_reflectedResolventModulus`,
  `optimalReflectedModulus_lt_reflectedResolventModulus_of_ne`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2407_13367

/-! ### Section 1: Non-Self Constraint QVI Formulations and Special Cases -/

section QVIFormulations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A pair $(x_0, z_0) \in H \times H$ solves the quasi-variational inequality with non-self
constraint map $(C, T, \Phi)$ if $x_0 \in P_C(z_0)$, $z_0 \in \Phi(x_0)$, and
$\langle T(z_0), y - z_0 \rangle \ge 0$ for every $y \in \Phi(x_0)$. -/
def IsProjectedQVISolWith (C : Set H) (T : H → H) (Φ : H → Set H) (x₀ z₀ : H) : Prop :=
  x₀ ∈ Metric.metricProjSet C z₀ ∧ z₀ ∈ Φ x₀ ∧ ∀ y ∈ Φ x₀, 0 ≤ ⟪T z₀, y - z₀⟫_ℝ

/-- Definitional equality for `IsProjectedQVISolWith`. -/
theorem isProjectedQVISolWith_def (C : Set H) (T : H → H) (Φ : H → Set H) (x₀ z₀ : H) :
    IsProjectedQVISolWith C T Φ x₀ z₀ =
      (x₀ ∈ Metric.metricProjSet C z₀ ∧ z₀ ∈ Φ x₀ ∧ ∀ y ∈ Φ x₀, 0 ≤ ⟪T z₀, y - z₀⟫_ℝ) :=
  rfl

/-- Logical equivalence unfolding `IsProjectedQVISolWith`. -/
@[simp, grind =]
theorem isProjectedQVISolWith_iff {C : Set H} {T : H → H} {Φ : H → Set H} {x₀ z₀ : H} :
    IsProjectedQVISolWith C T Φ x₀ z₀ ↔
      x₀ ∈ Metric.metricProjSet C z₀ ∧ z₀ ∈ Φ x₀ ∧ ∀ y ∈ Φ x₀, 0 ≤ ⟪T z₀, y - z₀⟫_ℝ :=
  Iff.rfl

/-- Characterization of `IsProjectedQVISolWith` via `GameTheory.IsVariationalInequalitySol` on
$\Phi(x_0)$ together with $x_0 \in P_C(z_0)$. -/
theorem isProjectedQVISolWith_iff_isVariationalInequalitySol {C : Set H} {T : H → H}
    {Φ : H → Set H} {x₀ z₀ : H} :
    IsProjectedQVISolWith C T Φ x₀ z₀ ↔
      x₀ ∈ Metric.metricProjSet C z₀ ∧ GameTheory.IsVariationalInequalitySol (Φ x₀) T z₀ :=
  Iff.rfl

/-- Any projected-solution pair $(x_0, z_0)$ satisfies $x_0 \in C$. -/
theorem IsProjectedQVISolWith.mem {C : Set H} {T : H → H} {Φ : H → Set H} {x₀ z₀ : H}
    (h : IsProjectedQVISolWith C T Φ x₀ z₀) : x₀ ∈ C :=
  Metric.metricProjSet_subset C z₀ h.1

/-- A point $x_0 \in H$ is a projected solution of the quasi-variational inequality with non-self
constraint map $(C, T, \Phi)$ if there exists $z_0 \in H$ satisfying `IsProjectedQVISolWith`. -/
def IsProjectedQVISol (C : Set H) (T : H → H) (Φ : H → Set H) (x₀ : H) : Prop :=
  ∃ z₀ : H, IsProjectedQVISolWith C T Φ x₀ z₀

/-- Definitional equality for `IsProjectedQVISol`. -/
theorem isProjectedQVISol_def (C : Set H) (T : H → H) (Φ : H → Set H) (x₀ : H) :
    IsProjectedQVISol C T Φ x₀ = ∃ z₀ : H, IsProjectedQVISolWith C T Φ x₀ z₀ :=
  rfl

/-- Logical equivalence unfolding `IsProjectedQVISol`. -/
@[simp, grind =]
theorem isProjectedQVISol_iff {C : Set H} {T : H → H} {Φ : H → Set H} {x₀ : H} :
    IsProjectedQVISol C T Φ x₀ ↔ ∃ z₀ : H, IsProjectedQVISolWith C T Φ x₀ z₀ :=
  Iff.rfl

/-- Every projected solution $x_0$ of $(C, T, \Phi)$ belongs to $C$. -/
theorem IsProjectedQVISol.mem {C : Set H} {T : H → H} {Φ : H → Set H} {x₀ : H}
    (h : IsProjectedQVISol C T Φ x₀) : x₀ ∈ C :=
  let ⟨_, hz₀⟩ := h; hz₀.mem

/-- On a nonempty closed convex subset $C$ of a real Hilbert space $H$, membership in the metric
projection set $\Pi_C(z_0)$ is equivalent to equality with `Metric.nearestPointProj C z₀`. -/
theorem mem_metricProjSet_iff_eq_nearestPointProj [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {x₀ z₀ : H} :
    x₀ ∈ Metric.metricProjSet C z₀ ↔ x₀ = Metric.nearestPointProj C z₀ := by
  have hunp : z₀ ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]; trivial
  rw [Metric.metricProjSet_eq_singleton_of_mem_unpSet hunp, Set.mem_singleton_iff]

/-- Single-valued projection characterization of `IsProjectedQVISolWith` when $C \subseteq H$ is
nonempty, closed, and convex in a real Hilbert space. -/
theorem isProjectedQVISolWith_iff_eq_nearestPointProj [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {T : H → H}
    {Φ : H → Set H} {x₀ z₀ : H} :
    IsProjectedQVISolWith C T Φ x₀ z₀ ↔
      x₀ = Metric.nearestPointProj C z₀ ∧ z₀ ∈ Φ x₀ ∧ ∀ y ∈ Φ x₀, 0 ≤ ⟪T z₀, y - z₀⟫_ℝ := by
  rw [isProjectedQVISolWith_iff, mem_metricProjSet_iff_eq_nearestPointProj hC_ne hC_closed hC_conv]

/-- Monotone-inclusion reformulation of `IsProjectedQVISolWith`: $(x_0, z_0)$ solves the non-self
constraint QVI if and only if $x_0 \in P_C(z_0)$ and $0 \in (T + N_{\Phi(x_0)})(z_0)$. -/
theorem isProjectedQVISolWith_iff_zero_mem_opAdd {C : Set H} {T : H → H} {Φ : H → Set H}
    {x₀ z₀ : H} :
    IsProjectedQVISolWith C T Φ x₀ z₀ ↔
      x₀ ∈ Metric.metricProjSet C z₀ ∧
        (0 : H) ∈ MonotoneOperator.opAdd (MonotoneOperator.ofFun T)
          (VariationalAnalysis.convexNormalCone (Φ x₀)) z₀ := by
  rw [isProjectedQVISolWith_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [MonotoneOperator.mem_opAdd_iff, MonotoneOperator.mem_ofFun_iff,
    VariationalAnalysis.mem_convexNormalCone_iff]
  constructor
  · rintro ⟨hz₀, hvi⟩
    refine ⟨T z₀, rfl, -T z₀, ⟨hz₀, fun y hy ↦ ?_⟩, add_neg_cancel (T z₀)⟩
    rw [inner_neg_left, neg_nonpos]
    exact hvi y hy
  · rintro ⟨_, rfl, v, ⟨hz₀, hv⟩, hsum⟩
    have hv_eq : v = -T z₀ := eq_neg_of_add_eq_zero_right hsum
    subst hv_eq
    refine ⟨hz₀, fun y hy ↦ ?_⟩
    have hle := hv y hy
    rwa [inner_neg_left, neg_nonpos] at hle

/-- Existential monotone-inclusion characterization of `IsProjectedQVISol` via
$0 \in (T + N_{\Phi(x_0)})(z_0)$. -/
theorem isProjectedQVISol_iff_exists_zero_mem_opAdd {C : Set H} {T : H → H} {Φ : H → Set H}
    {x₀ : H} :
    IsProjectedQVISol C T Φ x₀ ↔
      ∃ z₀ : H, x₀ ∈ Metric.metricProjSet C z₀ ∧
        (0 : H) ∈ MonotoneOperator.opAdd (MonotoneOperator.ofFun T)
          (VariationalAnalysis.convexNormalCone (Φ x₀)) z₀ := by
  simp_rw [isProjectedQVISol_iff, isProjectedQVISolWith_iff_zero_mem_opAdd]

/-- Single-step projected-gradient characterization of `IsProjectedQVISolWith`: for any $\xi > 0$
and nonempty closed convex $\Phi(x_0)$ in a real Hilbert space, $(x_0, z_0)$ solves the QVI if and
only if $x_0 \in P_C(z_0)$ and $z_0 = P_{\Phi(x_0)}(z_0 - \xi T(z_0))$. -/
theorem isProjectedQVISolWith_iff_proj_eq_of_pos [CompleteSpace H] {C : Set H} {T : H → H}
    {Φ : H → Set H} {x₀ z₀ : H} (hΦ_ne : (Φ x₀).Nonempty) (hΦ_closed : IsClosed (Φ x₀))
    (hΦ_conv : Convex ℝ (Φ x₀)) {ξ : ℝ} (hξ : 0 < ξ) :
    IsProjectedQVISolWith C T Φ x₀ z₀ ↔
      x₀ ∈ Metric.metricProjSet C z₀ ∧
        z₀ = Metric.nearestPointProj (Φ x₀) (z₀ - ξ • T z₀) := by
  rw [isProjectedQVISolWith_iff,
    ← mem_metricProjSet_iff_eq_nearestPointProj hΦ_ne hΦ_closed hΦ_conv,
    Metric.mem_metricProjSet_iff_inner_le_zero hΦ_conv]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, neg_nonpos]
  exact (mul_nonneg_iff_of_pos_left hξ).symm

/-- All-step projected-gradient characterization of `IsProjectedQVISolWith`: when $\Phi(x_0)$ is
nonempty, closed, and convex in a real Hilbert space, $(x_0, z_0)$ solves the QVI if and only if
$x_0 \in P_C(z_0)$ and $z_0 = P_{\Phi(x_0)}(z_0 - \xi T(z_0))$ for all $\xi \ge 0$. -/
theorem isProjectedQVISolWith_iff_forall_nonneg_proj_eq [CompleteSpace H] {C : Set H} {T : H → H}
    {Φ : H → Set H} {x₀ z₀ : H} (hΦ_ne : (Φ x₀).Nonempty) (hΦ_closed : IsClosed (Φ x₀))
    (hΦ_conv : Convex ℝ (Φ x₀)) :
    IsProjectedQVISolWith C T Φ x₀ z₀ ↔
      x₀ ∈ Metric.metricProjSet C z₀ ∧
        ∀ ξ : ℝ, 0 ≤ ξ → z₀ = Metric.nearestPointProj (Φ x₀) (z₀ - ξ • T z₀) := by
  constructor
  · intro h
    refine ⟨h.1, fun ξ hξ ↦ ?_⟩
    rcases eq_or_lt_of_le hξ with rfl | hξ_pos
    · simpa using (Metric.nearestPointProj_of_mem h.2.1).symm
    · exact ((isProjectedQVISolWith_iff_proj_eq_of_pos hΦ_ne hΦ_closed hΦ_conv hξ_pos).mp h).2
  · rintro ⟨hx₀, hall⟩
    exact (isProjectedQVISolWith_iff_proj_eq_of_pos hΦ_ne hΦ_closed hΦ_conv zero_lt_one).mpr
      ⟨hx₀, hall 1 zero_le_one⟩

/-- Existential projected-gradient characterization of `IsProjectedQVISol` when $\Phi(x)$ is
nonempty, closed, and convex for every $x \in C$. -/
theorem isProjectedQVISol_iff_exists_forall_nonneg_proj_eq [CompleteSpace H] {C : Set H}
    {T : H → H} {Φ : H → Set H}
    (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x)) {x₀ : H} :
    IsProjectedQVISol C T Φ x₀ ↔
      ∃ z₀ : H, x₀ ∈ Metric.metricProjSet C z₀ ∧
        ∀ ξ : ℝ, 0 ≤ ξ → z₀ = Metric.nearestPointProj (Φ x₀) (z₀ - ξ • T z₀) := by
  rw [isProjectedQVISol_iff]
  refine exists_congr fun z₀ ↦ ?_
  by_cases hx₀ : x₀ ∈ C
  · obtain ⟨hne, hcl, hcvx⟩ := hΦ x₀ hx₀
    exact isProjectedQVISolWith_iff_forall_nonneg_proj_eq hne hcl hcvx
  · exact ⟨fun h ↦ False.elim (hx₀ h.mem),
      fun ⟨hproj, _⟩ ↦ False.elim (hx₀ (Metric.metricProjSet_subset C z₀ hproj))⟩

/-- A point $x_0 \in H$ solves the classical self-constraint quasi-variational inequality for
$(T, \Phi)$ if $x_0 \in \Phi(x_0)$ and $\langle T(x_0), y - x_0 \rangle \ge 0$ for all
$y \in \Phi(x_0)$. -/
def IsSelfQVISol (T : H → H) (Φ : H → Set H) (x₀ : H) : Prop :=
  x₀ ∈ Φ x₀ ∧ ∀ y ∈ Φ x₀, 0 ≤ ⟪T x₀, y - x₀⟫_ℝ

/-- Definitional equality for `IsSelfQVISol`. -/
theorem isSelfQVISol_def (T : H → H) (Φ : H → Set H) (x₀ : H) :
    IsSelfQVISol T Φ x₀ = (x₀ ∈ Φ x₀ ∧ ∀ y ∈ Φ x₀, 0 ≤ ⟪T x₀, y - x₀⟫_ℝ) :=
  rfl

/-- Logical equivalence unfolding `IsSelfQVISol`. -/
@[simp, grind =]
theorem isSelfQVISol_iff {T : H → H} {Φ : H → Set H} {x₀ : H} :
    IsSelfQVISol T Φ x₀ ↔ x₀ ∈ Φ x₀ ∧ ∀ y ∈ Φ x₀, 0 ≤ ⟪T x₀, y - x₀⟫_ℝ :=
  Iff.rfl

/-- Self-map reduction for `IsProjectedQVISolWith`: when $\Phi(x) \subseteq C$ for all $x \in C$,
$(x_0, z_0)$ solves the projected QVI if and only if $x_0 \in C$, $z_0 = x_0$, and $x_0$ solves
the self-constraint QVI `IsSelfQVISol T Φ x₀`. -/
theorem isProjectedQVISolWith_self_iff {C : Set H} {T : H → H} {Φ : H → Set H}
    (hself : ∀ x ∈ C, Φ x ⊆ C) {x₀ z₀ : H} :
    IsProjectedQVISolWith C T Φ x₀ z₀ ↔ x₀ ∈ C ∧ z₀ = x₀ ∧ IsSelfQVISol T Φ x₀ := by
  constructor
  · rintro ⟨hproj, hz₀, hvi⟩
    have hx₀ : x₀ ∈ C := Metric.metricProjSet_subset C z₀ hproj
    have hz₀_C : z₀ ∈ C := hself x₀ hx₀ hz₀
    have hzx : z₀ = x₀ := by
      rw [Metric.metricProjSet_eq_singleton_of_mem hz₀_C, Set.mem_singleton_iff] at hproj
      exact hproj.symm
    subst hzx
    exact ⟨hx₀, rfl, hz₀, hvi⟩
  · rintro ⟨hx₀, rfl, hz₀, hvi⟩
    exact ⟨Metric.self_mem_metricProjSet hx₀, hz₀, hvi⟩

/-- Self-map reduction for `IsProjectedQVISol`: when $\Phi(x) \subseteq C$ for all $x \in C$,
$x_0$ is a projected QVI solution if and only if $x_0 \in C$ and `IsSelfQVISol T Φ x₀`. -/
theorem isProjectedQVISol_self_iff {C : Set H} {T : H → H} {Φ : H → Set H}
    (hself : ∀ x ∈ C, Φ x ⊆ C) {x₀ : H} :
    IsProjectedQVISol C T Φ x₀ ↔ x₀ ∈ C ∧ IsSelfQVISol T Φ x₀ := by
  simp_rw [isProjectedQVISol_iff, isProjectedQVISolWith_self_iff hself]
  exact ⟨fun ⟨_, hx, _, hsol⟩ ↦ ⟨hx, hsol⟩, fun ⟨hx, hsol⟩ ↦ ⟨x₀, hx, rfl, hsol⟩⟩

/-- Constant-map reduction to the Stampacchia variational inequality: when $\Phi(x) = C$ for all
$x$, `IsProjectedQVISol C T (fun _ ↦ C) x₀` coincides with
`GameTheory.IsVariationalInequalitySol C T x₀`. -/
theorem isProjectedQVISol_const_self_iff {C : Set H} {T : H → H} {x₀ : H} :
    IsProjectedQVISol C T (fun _ ↦ C) x₀ ↔ GameTheory.IsVariationalInequalitySol C T x₀ := by
  rw [isProjectedQVISol_self_iff (fun _ _ ↦ Subset.rfl), isSelfQVISol_iff,
    GameTheory.isVariationalInequalitySol_iff]
  exact ⟨fun ⟨hx, _, hvi⟩ ↦ ⟨hx, hvi⟩, fun ⟨hx, hvi⟩ ↦ ⟨hx, hx, hvi⟩⟩

/-- On any nontrivial real inner product space $H$, if $T : H \to H$ is $\mu$-strongly monotone and
$L$-Lipschitz continuous, then $\mu \le L$. -/
theorem le_of_isStronglyMonotoneOperator_of_lipschitz [Nontrivial H] {μ L : ℝ} {T : H → H}
    (hT_mono : IsStronglyMonotoneOperator μ T) (hT_lip : ∀ x y : H, ‖T x - T y‖ ≤ L * ‖x - y‖) :
    μ ≤ L := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne H
  have hpos : 0 < ‖a - b‖ := norm_sub_pos_iff.mpr hab
  exact le_of_mul_le_mul_right ((hT_mono.mul_norm_sub_le a b).trans (hT_lip a b)) hpos

/-- Unique existence of solutions to the Stampacchia variational inequality `VI(K, T)` on any
nonempty closed convex subset $K \subseteq H$ of a real Hilbert space $H$ when $T$ is
$\mu$-strongly monotone ($\mu > 0$) and $L$-Lipschitz continuous (handling both nontrivial and
subsingleton spaces). -/
theorem existsUnique_isVariationalInequalitySol_of_stronglyMonotone_lipschitz [CompleteSpace H]
    {K : Set H} (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {μ L : ℝ} (hμ : 0 < μ) {T : H → H} (hT_mono : IsStronglyMonotoneOperator μ T)
    (hT_lip : ∀ x y : H, ‖T x - T y‖ ≤ L * ‖x - y‖) :
    ∃! z₀ : H, GameTheory.IsVariationalInequalitySol K T z₀ := by
  by_cases hnt : Nontrivial H
  · exact GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone hK_ne
      hK_closed.isComplete hK_conv hμ
      (le_of_isStronglyMonotoneOperator_of_lipschitz hT_mono hT_lip)
      (fun x _ y _ ↦ hT_mono x y) (fun x _ y _ ↦ hT_lip x y)
  · have hsub : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
    obtain ⟨z₀, hz₀⟩ := hK_ne
    refine ⟨z₀, ⟨hz₀, fun y _ ↦ ?_⟩, fun y _ ↦ hsub.elim y z₀⟩
    rw [hsub.elim y z₀, sub_self, inner_zero_right]

/-- Unique existence of solutions to `IsSelfQVISol T (fun _ ↦ K)` for a constant nonempty closed
convex constraint set $K \subseteq H$ under $\mu$-strong monotonicity ($\mu > 0$) and
$L$-Lipschitz continuity of $T$. -/
theorem existsUnique_isSelfQVISol_const [CompleteSpace H] {K : Set H}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {μ L : ℝ} (hμ : 0 < μ) {T : H → H} (hT_mono : IsStronglyMonotoneOperator μ T)
    (hT_lip : ∀ x y : H, ‖T x - T y‖ ≤ L * ‖x - y‖) :
    ∃! x₀ : H, IsSelfQVISol T (fun _ ↦ K) x₀ :=
  existsUnique_isVariationalInequalitySol_of_stronglyMonotone_lipschitz hK_ne hK_closed hK_conv
    hμ hT_mono hT_lip

/-- Unique existence of projected solutions to `IsProjectedQVISol C T (fun _ ↦ K)` for nonempty
closed convex subsets $C, K \subseteq H$ of a real Hilbert space when $T$ is $\mu$-strongly
monotone ($\mu > 0$) and $L$-Lipschitz continuous. -/
theorem existsUnique_isProjectedQVISol_const [CompleteSpace H] {C K : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {μ L : ℝ} (hμ : 0 < μ) {T : H → H} (hT_mono : IsStronglyMonotoneOperator μ T)
    (hT_lip : ∀ x y : H, ‖T x - T y‖ ≤ L * ‖x - y‖) :
    ∃! x₀ : H, IsProjectedQVISol C T (fun _ ↦ K) x₀ := by
  obtain ⟨z₀, hz₀, hz₀_uniq⟩ :=
    existsUnique_isVariationalInequalitySol_of_stronglyMonotone_lipschitz hK_ne hK_closed hK_conv
      hμ hT_mono hT_lip
  refine ⟨Metric.nearestPointProj C z₀, ⟨z₀, ?_⟩, ?_⟩
  · rw [isProjectedQVISolWith_iff_eq_nearestPointProj hC_ne hC_closed hC_conv]
    exact ⟨rfl, hz₀.1, hz₀.2⟩
  · rintro x ⟨z, hx⟩
    rw [isProjectedQVISolWith_iff_eq_nearestPointProj hC_ne hC_closed hC_conv] at hx
    rw [hx.1, hz₀_uniq z ⟨hx.2.1, hx.2.2⟩]

/-- Unique existence of projected solutions to `IsProjectedQVISol C T (fun _ ↦ C)` on a nonempty
closed convex subset $C \subseteq H$ of a real Hilbert space under $\mu$-strong monotonicity
($\mu > 0$) and $L$-Lipschitz continuity of $T$. -/
theorem existsUnique_isProjectedQVISol_const_self [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {μ L : ℝ} (hμ : 0 < μ) {T : H → H} (hT_mono : IsStronglyMonotoneOperator μ T)
    (hT_lip : ∀ x y : H, ‖T x - T y‖ ≤ L * ‖x - y‖) :
    ∃! x₀ : H, IsProjectedQVISol C T (fun _ ↦ C) x₀ :=
  existsUnique_isProjectedQVISol_const hC_ne hC_closed hC_conv hC_ne hC_closed hC_conv
    hμ hT_mono hT_lip

end QVIFormulations

/-! ### Section 2: Proximal, Normal-Cone, Projection, and Hausdorff Identities -/

section PreliminariesIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The convex subdifferential $\partial I_C(x)$ of the characteristic indicator of any subset
$C \subseteq H$ coincides with the convex normal cone $N_C(x)$. -/
theorem subdifferential_charIndicator_eq_convexNormalCone (C : Set H) (x : H) :
    TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator C) x =
      VariationalAnalysis.convexNormalCone C x := by
  ext p
  rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff (innerₗ H),
    VariationalAnalysis.mem_convexNormalCone_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm]

/-- Support-supremum characterization of the convex normal cone at $x \in C$: a vector $p \in H$
belongs to $N_C(x)$ if and only if $\langle p, x \rangle$ is the least upper bound of
$\{\langle p, y \rangle \mid y \in C\}$. -/
theorem mem_convexNormalCone_iff_isLUB_inner {C : Set H} {x p : H} (hx : x ∈ C) :
    p ∈ VariationalAnalysis.convexNormalCone C x ↔
      IsLUB ((fun y ↦ ⟪p, y⟫_ℝ) '' C) ⟪p, x⟫_ℝ := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  constructor
  · rintro ⟨-, hle⟩
    refine IsGreatest.isLUB ⟨mem_image_of_mem _ hx, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hyx := hle y hy
    rw [inner_sub_right] at hyx
    linarith
  · intro hlub
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hyx : ⟪p, y⟫_ℝ ≤ ⟪p, x⟫_ℝ := hlub.1 (mem_image_of_mem _ hy)
    rw [inner_sub_right]
    linarith

/-- For any nonempty closed convex subset $C \subseteq H$ of a real Hilbert space and $\lambda > 0$,
the proximal operator $\mathrm{prox}_{\lambda I_C}$ equals `Metric.nearestPointProj C`. -/
theorem proximalOp_charIndicator_eq_nearestPointProj [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {lam : ℝ} (hlam : 0 < lam) (x : H) :
    VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator C) ⟨lam, hlam.le⟩ x =
      Metric.nearestPointProj C x := by
  have hprop : VariationalAnalysis.IsProperPotential (VariationalAnalysis.charIndicator C) :=
    ⟨VariationalAnalysis.charIndicator_ne_bot C,
      let ⟨z₀, hz₀⟩ := hC_ne; ⟨z₀, by simp [hz₀]⟩⟩
  have hepi : Convex ℝ {q : H × ℝ | VariationalAnalysis.charIndicator C q.1 ≤ q.2} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hC_conv
  have hlsc : LowerSemicontinuous (VariationalAnalysis.charIndicator C) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hC_closed
  rw [← MonotoneOperator.resolvent_subdifferential_eq_proximalOp_of_pos hprop hepi hlsc hlam x,
    funext (subdifferential_charIndicator_eq_convexNormalCone C),
    MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj hC_ne hC_closed hC_conv hlam x]

/-- Unit-step specialization: $\mathrm{prox}_{I_C}(x) = P_C(x)$ for nonempty closed convex
$C \subseteq H$ in a real Hilbert space. -/
theorem proximalOp_charIndicator_one_eq_nearestPointProj [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) :
    VariationalAnalysis.proximalOp (VariationalAnalysis.charIndicator C) 1 x =
      Metric.nearestPointProj C x :=
  proximalOp_charIndicator_eq_nearestPointProj hC_ne hC_closed hC_conv zero_lt_one x

/-- On any nonempty closed convex subset $C \subseteq H$ of a real Hilbert space, the metric
projection `Metric.nearestPointProj C` is firmly nonexpansive. -/
theorem isFirmlyNonexpansive_nearestPointProj [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    IsFirmlyNonexpansive (Metric.nearestPointProj C) := by
  have heq : Metric.nearestPointProj C =
      MonotoneOperator.resolvent (VariationalAnalysis.convexNormalCone C) 1 :=
    (funext (MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj
      hC_ne hC_closed hC_conv zero_lt_one)).symm
  rw [heq]
  exact (MonotoneOperator.isMaximalMonotone_convexNormalCone
    hC_ne hC_closed hC_conv).isFirmlyNonexpansive_resolvent zero_lt_one

/-- On any nonempty closed convex subset $C \subseteq H$ of a real Hilbert space, the metric
projection `Metric.nearestPointProj C` is $1$-Lipschitz (nonexpansive). -/
theorem lipschitzWith_one_nearestPointProj [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    LipschitzWith 1 (Metric.nearestPointProj C) :=
  (isFirmlyNonexpansive_nearestPointProj hC_ne hC_closed hC_conv).lipschitzWith_one

/-- Norm form of nonexpansiveness of `Metric.nearestPointProj C` for nonempty closed convex
$C \subseteq H$ in a real Hilbert space: $\|P_C(x) - P_C(y)\| \le \|x - y\|$. -/
theorem norm_nearestPointProj_sub_le [CompleteSpace H] {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x y : H) :
    ‖Metric.nearestPointProj C x - Metric.nearestPointProj C y‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using
    (lipschitzWith_one_nearestPointProj hC_ne hC_closed hC_conv).dist_le_mul x y

end PreliminariesIdentities

section HausdorffIdentities

section NormedHausdorff

variable {H : Type*} [NormedAddCommGroup H]

/-- A set-valued map $\Phi : H \to \mathcal{P}(H)$ is Hausdorff $L$-Lipschitz continuous on
$C \subseteq H$ if $d_{\mathrm{H,e}}(\Phi(x), \Phi(y)) \le \mathrm{ofReal}(L \|x - y\|)$ for all
$x, y \in C$. -/
def IsHausdorffLipschitzOn (L : ℝ) (C : Set H) (Φ : H → Set H) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, Metric.hausdorffEDist (Φ x) (Φ y) ≤ ENNReal.ofReal (L * ‖x - y‖)

/-- Definitional equality for `IsHausdorffLipschitzOn`. -/
theorem isHausdorffLipschitzOn_def (L : ℝ) (C : Set H) (Φ : H → Set H) :
    IsHausdorffLipschitzOn L C Φ =
      (∀ x ∈ C, ∀ y ∈ C, Metric.hausdorffEDist (Φ x) (Φ y) ≤ ENNReal.ofReal (L * ‖x - y‖)) :=
  rfl

/-- Logical equivalence unfolding `IsHausdorffLipschitzOn`. -/
@[simp, grind =]
theorem isHausdorffLipschitzOn_iff {L : ℝ} {C : Set H} {Φ : H → Set H} :
    IsHausdorffLipschitzOn L C Φ ↔
      ∀ x ∈ C, ∀ y ∈ C, Metric.hausdorffEDist (Φ x) (Φ y) ≤ ENNReal.ofReal (L * ‖x - y‖) :=
  Iff.rfl

/-- Under `IsHausdorffLipschitzOn L C Φ`, $\Phi(x)$ and $\Phi(y)$ lie at finite extended Hausdorff
distance for all $x, y \in C$. -/
theorem IsHausdorffLipschitzOn.hausdorffEDist_ne_top {L : ℝ} {C : Set H} {Φ : H → Set H}
    (h : IsHausdorffLipschitzOn L C Φ) {x y : H} (hx : x ∈ C) (hy : y ∈ C) :
    Metric.hausdorffEDist (Φ x) (Φ y) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h x hx y hy)

/-- Real Hausdorff-metric Lipschitz bound $d_{\mathrm{H}}(\Phi(x), \Phi(y)) \le L \|x - y\|$ for
$x, y \in C$ when `IsHausdorffLipschitzOn L C Φ` holds with $L \ge 0$. -/
theorem IsHausdorffLipschitzOn.hausdorffDist_le {L : ℝ} {C : Set H} {Φ : H → Set H}
    (h : IsHausdorffLipschitzOn L C Φ) (hL : 0 ≤ L) {x y : H} (hx : x ∈ C) (hy : y ∈ C) :
    Metric.hausdorffDist (Φ x) (Φ y) ≤ L * ‖x - y‖ :=
  ENNReal.toReal_le_of_le_ofReal (mul_nonneg hL (norm_nonneg _)) (h x hx y hy)

private lemma abs_infDist_sub_le_hausdorffDist {A B : Set H} (hA : A.Nonempty) (hB : B.Nonempty)
    (hfin : Metric.hausdorffEDist A B ≠ ⊤) (z : H) :
    |Metric.infDist z A - Metric.infDist z B| ≤ Metric.hausdorffDist A B := by
  have hAB : Metric.infDist z B ≤ Metric.infDist z A + Metric.hausdorffDist A B := by
    rw [Metric.infDist, Metric.infDist, Metric.hausdorffDist,
      ← ENNReal.toReal_add (Metric.infEDist_ne_top hA) hfin]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨Metric.infEDist_ne_top hA, hfin⟩)
      Metric.infEDist_le_infEDist_add_hausdorffEDist
  have hfin' : Metric.hausdorffEDist B A ≠ ⊤ := by rwa [Metric.hausdorffEDist_comm]
  have hBA : Metric.infDist z A ≤ Metric.infDist z B + Metric.hausdorffDist A B := by
    rw [Metric.hausdorffDist_comm, Metric.infDist, Metric.infDist, Metric.hausdorffDist,
      ← ENNReal.toReal_add (Metric.infEDist_ne_top hB) hfin']
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨Metric.infEDist_ne_top hB, hfin'⟩)
      Metric.infEDist_le_infEDist_add_hausdorffEDist
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Extended Hausdorff distance between nonempty sets $A, B \subseteq H$ equals the supremum over
$z \in H$ of $|d(z, A) - d(z, B)|$. -/
theorem hausdorffEDist_eq_iSup_abs_infDist_sub {A B : Set H} (hA : A.Nonempty) (hB : B.Nonempty) :
    Metric.hausdorffEDist A B =
      ⨆ z : H, ENNReal.ofReal |Metric.infDist z A - Metric.infDist z B| := by
  refine le_antisymm ?_ (iSup_le fun z ↦ ?_)
  · refine Metric.hausdorffEDist_le_of_infEDist (fun u hu ↦ ?_) (fun v hv ↦ ?_)
    · have heq : Metric.infEDist u B =
          ENNReal.ofReal |Metric.infDist u A - Metric.infDist u B| := by
        rw [Metric.infDist_zero_of_mem hu, zero_sub, abs_neg, abs_of_nonneg Metric.infDist_nonneg,
          Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hB)]
      exact heq.trans_le
        (le_iSup (fun z : H ↦ ENNReal.ofReal |Metric.infDist z A - Metric.infDist z B|) u)
    · have heq : Metric.infEDist v A =
          ENNReal.ofReal |Metric.infDist v A - Metric.infDist v B| := by
        rw [Metric.infDist_zero_of_mem hv, sub_zero, abs_of_nonneg Metric.infDist_nonneg,
          Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hA)]
      exact heq.trans_le
        (le_iSup (fun z : H ↦ ENNReal.ofReal |Metric.infDist z A - Metric.infDist z B|) v)
  · by_cases hfin : Metric.hausdorffEDist A B = ⊤
    · rw [hfin]; exact le_top
    · calc ENNReal.ofReal |Metric.infDist z A - Metric.infDist z B|
          ≤ ENNReal.ofReal (Metric.hausdorffDist A B) :=
            ENNReal.ofReal_le_ofReal (abs_infDist_sub_le_hausdorffDist hA hB hfin z)
        _ = Metric.hausdorffEDist A B := ENNReal.ofReal_toReal hfin

/-- Real Hausdorff distance between nonempty sets $A, B \subseteq H$ at finite extended Hausdorff
distance equals $\sup_{z \in H} |d(z, A) - d(z, B)|$. -/
theorem hausdorffDist_eq_sSup_abs_infDist_sub {A B : Set H} (hA : A.Nonempty) (hB : B.Nonempty)
    (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    Metric.hausdorffDist A B =
      sSup ((fun z : H ↦ |Metric.infDist z A - Metric.infDist z B|) '' Set.univ) := by
  set S : Set ℝ := (fun z : H ↦ |Metric.infDist z A - Metric.infDist z B|) '' Set.univ
  have hS_ne : S.Nonempty := ⟨_, mem_image_of_mem _ (mem_univ (0 : H))⟩
  have hS_bdd : BddAbove S := ⟨Metric.hausdorffDist A B, by
    rintro _ ⟨z, -, rfl⟩
    exact abs_infDist_sub_le_hausdorffDist hA hB hfin z⟩
  refine le_antisymm ?_ (csSup_le hS_ne fun _ ⟨z, _, hz⟩ ↦
    hz ▸ abs_infDist_sub_le_hausdorffDist hA hB hfin z)
  have hS_nonneg : 0 ≤ sSup S :=
    le_trans (abs_nonneg _) (le_csSup hS_bdd (mem_image_of_mem _ (mem_univ (0 : H))))
  refine Metric.hausdorffDist_le_of_infDist hS_nonneg (fun u hu ↦ ?_) (fun v hv ↦ ?_)
  · have hmem : Metric.infDist u B ∈ S := ⟨u, mem_univ u, by
      dsimp only
      rw [Metric.infDist_zero_of_mem hu, zero_sub, abs_neg, abs_of_nonneg Metric.infDist_nonneg]⟩
    exact le_csSup hS_bdd hmem
  · have hmem : Metric.infDist v A ∈ S := ⟨v, mem_univ v, by
      dsimp only
      rw [Metric.infDist_zero_of_mem hv, sub_zero, abs_of_nonneg Metric.infDist_nonneg]⟩
    exact le_csSup hS_bdd hmem

end NormedHausdorff

section HilbertHausdorff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma mem_smul_closedBall_zero_one_iff {r : ℝ} (hr : 0 ≤ r) {w : H} :
    w ∈ r • Metric.closedBall (0 : H) 1 ↔ ‖w‖ ≤ r := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hb_norm : ‖b‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
    rw [norm_smul, Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr hb_norm
  · intro hw
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · have hw0 : w = 0 := norm_le_zero_iff.mp hw
      exact ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [hw0]⟩
    · refine ⟨r⁻¹ • w, ?_, smul_inv_smul₀ hr_pos.ne' w⟩
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      exact (inv_mul_le_one₀ hr_pos).mpr hw

/-- Equivalence between Hausdorff $L$-Lipschitz continuity and Minkowski closed-unit-ball inclusion
$\Phi(x) \subseteq \Phi(y) + L \|x - y\| \mathbb{B}$ on $C$ when $L \ge 0$ and $\Phi(x)$ is
nonempty, closed, and convex for every $x \in C$ in a real Hilbert space. -/
theorem isHausdorffLipschitzOn_iff_subset_add_closedBall [CompleteSpace H] {L : ℝ} (hL : 0 ≤ L)
    {C : Set H} {Φ : H → Set H}
    (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x)) :
    IsHausdorffLipschitzOn L C Φ ↔
      ∀ x ∈ C, ∀ y ∈ C, Φ x ⊆ Φ y + (L * ‖x - y‖) • Metric.closedBall (0 : H) 1 := by
  constructor
  · intro h x hx y hy u hu
    obtain ⟨hy_ne, hy_cl, hy_cvx⟩ := hΦ y hy
    have hunp : u ∈ Metric.unpSet (Φ y) := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex hy_ne hy_cl hy_cvx]; trivial
    let v : H := Metric.nearestPointProj (Φ y) u
    have hv_mem : v ∈ Φ y := Metric.nearestPointProj_mem_of_mem_unpSet hunp
    have huv_norm : ‖u - v‖ ≤ L * ‖x - y‖ := by
      calc ‖u - v‖ = dist u v := (dist_eq_norm u v).symm
        _ = Metric.infDist u (Φ y) := Metric.dist_nearestPointProj_of_mem_unpSet hunp
        _ ≤ Metric.hausdorffDist (Φ x) (Φ y) :=
            Metric.infDist_le_hausdorffDist_of_mem hu (h.hausdorffEDist_ne_top hx hy)
        _ ≤ L * ‖x - y‖ := h.hausdorffDist_le hL hx hy
    exact Set.mem_add.mpr ⟨v, hv_mem, u - v,
      (mem_smul_closedBall_zero_one_iff (mul_nonneg hL (norm_nonneg _))).mpr huv_norm,
      add_sub_cancel v u⟩
  · intro hsub x hx y hy
    refine Metric.hausdorffEDist_le_of_mem_edist (fun u hu ↦ ?_) (fun v hv ↦ ?_)
    · obtain ⟨v, hv, w, hw, rfl⟩ := Set.mem_add.mp (hsub x hx y hy hu)
      have hw_norm : ‖w‖ ≤ L * ‖x - y‖ :=
        (mem_smul_closedBall_zero_one_iff (mul_nonneg hL (norm_nonneg _))).mp hw
      refine ⟨v, hv, ?_⟩
      rw [edist_dist, dist_eq_norm, add_sub_cancel_left]
      exact ENNReal.ofReal_le_ofReal hw_norm
    · obtain ⟨u, hu, w, hw, rfl⟩ := Set.mem_add.mp (hsub y hy x hx hv)
      have hw_norm : ‖w‖ ≤ L * ‖x - y‖ := by
        rw [norm_sub_rev x y]
        exact (mem_smul_closedBall_zero_one_iff (mul_nonneg hL (norm_nonneg _))).mp hw
      refine ⟨u, hu, ?_⟩
      rw [edist_dist, dist_eq_norm, add_sub_cancel_left]
      exact ENNReal.ofReal_le_ofReal hw_norm

end HilbertHausdorff

end HausdorffIdentities

/-! ### Section 3 (Part 1): Projection Lipschitz Continuity, Attouch–Wets, and Giselsson -/

section ProjectionLipschitzAndContraction

section NormedProjDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- A set-valued map $\Phi : H \to \mathcal{P}(H)$ satisfies projection $l$-Lipschitz continuity on
$C \subseteq H$ if $\|P_{\Phi(x)}(z) - P_{\Phi(y)}(z)\| \le l \|x - y\|$ for all $x, y \in C$ and
$z \in H$. -/
def IsProjLipschitzOn (l : ℝ) (C : Set H) (Φ : H → Set H) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z : H,
    ‖Metric.nearestPointProj (Φ x) z - Metric.nearestPointProj (Φ y) z‖ ≤ l * ‖x - y‖

/-- Definitional equality for `IsProjLipschitzOn`. -/
theorem isProjLipschitzOn_def (l : ℝ) (C : Set H) (Φ : H → Set H) :
    IsProjLipschitzOn l C Φ =
      (∀ x ∈ C, ∀ y ∈ C, ∀ z : H,
        ‖Metric.nearestPointProj (Φ x) z - Metric.nearestPointProj (Φ y) z‖ ≤ l * ‖x - y‖) :=
  rfl

/-- Logical equivalence unfolding `IsProjLipschitzOn`. -/
@[simp, grind =]
theorem isProjLipschitzOn_iff {l : ℝ} {C : Set H} {Φ : H → Set H} :
    IsProjLipschitzOn l C Φ ↔
      ∀ x ∈ C, ∀ y ∈ C, ∀ z : H,
        ‖Metric.nearestPointProj (Φ x) z - Metric.nearestPointProj (Φ y) z‖ ≤ l * ‖x - y‖ :=
  Iff.rfl

/-- Any constant set-valued map $\Phi(x) = K$ satisfies `IsProjLipschitzOn 0 C (fun _ ↦ K)`. -/
theorem isProjLipschitzOn_zero_const (C K : Set H) :
    IsProjLipschitzOn 0 C (fun _ ↦ K) := by
  intro _ _ _ _ _; simp

/-- The Attouch–Wets $\rho$-truncated Hausdorff distance $d_{\mathrm{H}, \rho}(C, D)$ between
subsets $C, D \subseteq H$, defined as the maximum of $\sup_{u \in C \cap \rho B} d(u, D)$ and
$\sup_{v \in D \cap \rho B} d(v, C)$. -/
noncomputable def boundedHausdorffDist (ρ : ℝ) (C D : Set H) : ℝ :=
  max (sSup ((fun u ↦ Metric.infDist u D) '' (C ∩ Metric.closedBall 0 ρ)))
    (sSup ((fun v ↦ Metric.infDist v C) '' (D ∩ Metric.closedBall 0 ρ)))

/-- Definitional unfolding of `boundedHausdorffDist`. -/
theorem boundedHausdorffDist_def (ρ : ℝ) (C D : Set H) :
    boundedHausdorffDist ρ C D =
      max (sSup ((fun u ↦ Metric.infDist u D) '' (C ∩ Metric.closedBall 0 ρ)))
        (sSup ((fun v ↦ Metric.infDist v C) '' (D ∩ Metric.closedBall 0 ρ))) :=
  rfl

end NormedProjDefs

section HilbertProjAndContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Projection $L$-Lipschitz continuity of $\Phi$ on $C$ implies Hausdorff $L$-Lipschitz
continuity `IsHausdorffLipschitzOn L C Φ` whenever $\Phi(x)$ is nonempty, closed, and convex for
every $x \in C$ in a real Hilbert space. -/
theorem isHausdorffLipschitzOn_of_isProjLipschitzOn [CompleteSpace H] {L : ℝ} {C : Set H}
    {Φ : H → Set H} (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    (hproj : IsProjLipschitzOn L C Φ) :
    IsHausdorffLipschitzOn L C Φ := by
  intro x hx y hy
  obtain ⟨hx_ne, hx_cl, hx_cvx⟩ := hΦ x hx
  obtain ⟨hy_ne, hy_cl, hy_cvx⟩ := hΦ y hy
  rw [hausdorffEDist_eq_iSup_abs_infDist_sub hx_ne hy_ne]
  refine iSup_le fun z ↦ ENNReal.ofReal_le_ofReal ?_
  have hunp_x : z ∈ Metric.unpSet (Φ x) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hx_ne hx_cl hx_cvx]; trivial
  have hunp_y : z ∈ Metric.unpSet (Φ y) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hy_ne hy_cl hy_cvx]; trivial
  rw [← Metric.dist_nearestPointProj_of_mem_unpSet hunp_x,
    ← Metric.dist_nearestPointProj_of_mem_unpSet hunp_y]
  calc |dist z (Metric.nearestPointProj (Φ x) z) - dist z (Metric.nearestPointProj (Φ y) z)|
      = |dist (Metric.nearestPointProj (Φ x) z) z - dist (Metric.nearestPointProj (Φ y) z) z| := by
        rw [dist_comm z (Metric.nearestPointProj (Φ x) z),
          dist_comm z (Metric.nearestPointProj (Φ y) z)]
    _ ≤ dist (Metric.nearestPointProj (Φ x) z) (Metric.nearestPointProj (Φ y) z) :=
        abs_dist_sub_le _ _ z
    _ = ‖Metric.nearestPointProj (Φ x) z - Metric.nearestPointProj (Φ y) z‖ :=
        dist_eq_norm _ _
    _ ≤ L * ‖x - y‖ := hproj x hx y hy z

/-- Real Hausdorff-distance bound $d_{\mathrm{H}}(\Phi(x), \Phi(y)) \le L \|x - y\|$ deduced from
`IsProjLipschitzOn L C Φ` on a real Hilbert space. -/
theorem hausdorffDist_le_of_isProjLipschitzOn [CompleteSpace H] {L : ℝ} {C : Set H}
    {Φ : H → Set H} (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    (hproj : IsProjLipschitzOn L C Φ) {x y : H} (hx : x ∈ C) (hy : y ∈ C) :
    Metric.hausdorffDist (Φ x) (Φ y) ≤ L * ‖x - y‖ := by
  have hr_nonneg : 0 ≤ L * ‖x - y‖ := (norm_nonneg _).trans (hproj x hx y hy 0)
  exact ENNReal.toReal_le_of_le_ofReal hr_nonneg
    (isHausdorffLipschitzOn_of_isProjLipschitzOn hΦ hproj x hx y hy)

/-! #### Attouch–Wets Truncated Hausdorff Projection Estimate -/

/-- Attouch–Wets projection stability estimate: for nonempty closed convex subsets
$C, D \subseteq H$ of a real Hilbert space and $x_0 \in H$ with
$\rho = \|x_0\| + d(x_0, C) + d(x_0, D)$,
$\|P_C(x_0) - P_D(x_0)\| \le \sqrt{\rho \, d_{\mathrm{H}, \rho}(C, D)}$. -/
theorem norm_nearestPointProj_sub_le_sqrt_boundedHausdorffDist [CompleteSpace H] {C D : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hD_ne : D.Nonempty) (hD_closed : IsClosed D) (hD_conv : Convex ℝ D) (x₀ : H) :
    let ρ := ‖x₀‖ + Metric.infDist x₀ C + Metric.infDist x₀ D
    ‖Metric.nearestPointProj C x₀ - Metric.nearestPointProj D x₀‖ ≤
      Real.sqrt (ρ * boundedHausdorffDist ρ C D) := by
  intro ρ
  have hunpC : ∀ w : H, w ∈ Metric.unpSet C := fun w ↦ by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]; trivial
  have hunpD : ∀ w : H, w ∈ Metric.unpSet D := fun w ↦ by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hD_ne hD_closed hD_conv]; trivial
  let p : H := Metric.nearestPointProj C x₀
  let q : H := Metric.nearestPointProj D x₀
  have hp_mem : p ∈ C := Metric.nearestPointProj_mem_of_mem_unpSet (hunpC x₀)
  have hq_mem : q ∈ D := Metric.nearestPointProj_mem_of_mem_unpSet (hunpD x₀)
  have hxp : ‖x₀ - p‖ = Metric.infDist x₀ C := by
    rw [← dist_eq_norm]; exact Metric.dist_nearestPointProj_of_mem_unpSet (hunpC x₀)
  have hxq : ‖x₀ - q‖ = Metric.infDist x₀ D := by
    rw [← dist_eq_norm]; exact Metric.dist_nearestPointProj_of_mem_unpSet (hunpD x₀)
  have hp_norm : ‖p‖ ≤ ρ := by
    have h1 : ‖p‖ ≤ ‖p - x₀‖ + ‖x₀‖ := norm_le_norm_sub_add p x₀
    rw [norm_sub_rev] at h1
    linarith [hxp, Metric.infDist_nonneg (x := x₀) (s := D)]
  have hq_norm : ‖q‖ ≤ ρ := by
    have h1 : ‖q‖ ≤ ‖q - x₀‖ + ‖x₀‖ := norm_le_norm_sub_add q x₀
    rw [norm_sub_rev] at h1
    linarith [hxq, Metric.infDist_nonneg (x := x₀) (s := C)]
  have hp_ball : p ∈ C ∩ Metric.closedBall 0 ρ :=
    ⟨hp_mem, by simpa [Metric.mem_closedBall, dist_zero_right] using hp_norm⟩
  have hq_ball : q ∈ D ∩ Metric.closedBall 0 ρ :=
    ⟨hq_mem, by simpa [Metric.mem_closedBall, dist_zero_right] using hq_norm⟩
  have hbddC : BddAbove ((fun u ↦ Metric.infDist u D) '' (C ∩ Metric.closedBall 0 ρ)) := by
    refine ⟨2 * ρ, ?_⟩
    rintro _ ⟨u, ⟨-, hu_ball⟩, rfl⟩
    have hu_norm : ‖u‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_ball
    calc Metric.infDist u D ≤ dist u q := Metric.infDist_le_dist_of_mem hq_mem
      _ = ‖u - q‖ := dist_eq_norm u q
      _ ≤ ‖u‖ + ‖q‖ := norm_sub_le u q
      _ ≤ 2 * ρ := by linarith
  have hbddD : BddAbove ((fun v ↦ Metric.infDist v C) '' (D ∩ Metric.closedBall 0 ρ)) := by
    refine ⟨2 * ρ, ?_⟩
    rintro _ ⟨v, ⟨-, hv_ball⟩, rfl⟩
    have hv_norm : ‖v‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hv_ball
    calc Metric.infDist v C ≤ dist v p := Metric.infDist_le_dist_of_mem hp_mem
      _ = ‖v - p‖ := dist_eq_norm v p
      _ ≤ ‖v‖ + ‖p‖ := norm_sub_le v p
      _ ≤ 2 * ρ := by linarith
  have hpD_le : Metric.infDist p D ≤ boundedHausdorffDist ρ C D :=
    (le_csSup hbddC (mem_image_of_mem _ hp_ball)).trans (le_max_left _ _)
  have hqC_le : Metric.infDist q C ≤ boundedHausdorffDist ρ C D :=
    (le_csSup hbddD (mem_image_of_mem _ hq_ball)).trans (le_max_right _ _)
  let p' : H := Metric.nearestPointProj D p
  let q' : H := Metric.nearestPointProj C q
  have hp'_mem : p' ∈ D := Metric.nearestPointProj_mem_of_mem_unpSet (hunpD p)
  have hq'_mem : q' ∈ C := Metric.nearestPointProj_mem_of_mem_unpSet (hunpC q)
  have hpp' : ‖p - p'‖ = Metric.infDist p D := by
    rw [← dist_eq_norm]; exact Metric.dist_nearestPointProj_of_mem_unpSet (hunpD p)
  have hqq' : ‖q - q'‖ = Metric.infDist q C := by
    rw [← dist_eq_norm]; exact Metric.dist_nearestPointProj_of_mem_unpSet (hunpC q)
  have hob_C : ⟪x₀ - p, q' - p⟫_ℝ ≤ 0 :=
    (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
      hC_ne hC_closed hC_conv x₀).2 q' hq'_mem
  have hob_D : ⟪x₀ - q, p' - q⟫_ℝ ≤ 0 :=
    (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
      hD_ne hD_closed hD_conv x₀).2 p' hp'_mem
  have hterm1 : ⟪x₀ - q, p - q⟫_ℝ ≤ ‖x₀ - q‖ * ‖p - p'‖ := by
    calc ⟪x₀ - q, p - q⟫_ℝ
        = ⟪x₀ - q, (p - p') + (p' - q)⟫_ℝ := by rw [sub_add_sub_cancel]
      _ = ⟪x₀ - q, p - p'⟫_ℝ + ⟪x₀ - q, p' - q⟫_ℝ := inner_add_right _ _ _
      _ ≤ ‖x₀ - q‖ * ‖p - p'‖ + 0 := add_le_add (real_inner_le_norm _ _) hob_D
      _ = ‖x₀ - q‖ * ‖p - p'‖ := add_zero _
  have hterm2 : ⟪x₀ - p, q - p⟫_ℝ ≤ ‖x₀ - p‖ * ‖q - q'‖ := by
    calc ⟪x₀ - p, q - p⟫_ℝ
        = ⟪x₀ - p, (q - q') + (q' - p)⟫_ℝ := by rw [sub_add_sub_cancel]
      _ = ⟪x₀ - p, q - q'⟫_ℝ + ⟪x₀ - p, q' - p⟫_ℝ := inner_add_right _ _ _
      _ ≤ ‖x₀ - p‖ * ‖q - q'‖ + 0 := add_le_add (real_inner_le_norm _ _) hob_C
      _ = ‖x₀ - p‖ * ‖q - q'‖ := add_zero _
  have hd_nonneg : 0 ≤ boundedHausdorffDist ρ C D := Metric.infDist_nonneg.trans hpD_le
  have hsq : ‖p - q‖ ^ 2 ≤ ρ * boundedHausdorffDist ρ C D := by
    have hexp : ‖p - q‖ ^ 2 = ⟪x₀ - q, p - q⟫_ℝ + ⟪x₀ - p, q - p⟫_ℝ := by
      calc ‖p - q‖ ^ 2 = ⟪p - q, p - q⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪(x₀ - q) - (x₀ - p), p - q⟫_ℝ := by
            congr 1; abel
        _ = ⟪x₀ - q, p - q⟫_ℝ - ⟪x₀ - p, p - q⟫_ℝ := inner_sub_left _ _ _
        _ = ⟪x₀ - q, p - q⟫_ℝ + ⟪x₀ - p, q - p⟫_ℝ := by
            rw [show q - p = -(p - q) by abel, inner_neg_right, sub_eq_add_neg]
    have hmul1 : ‖x₀ - q‖ * ‖p - p'‖ ≤ Metric.infDist x₀ D * boundedHausdorffDist ρ C D := by
      rw [hxq, hpp']
      exact mul_le_mul_of_nonneg_left hpD_le Metric.infDist_nonneg
    have hmul2 : ‖x₀ - p‖ * ‖q - q'‖ ≤ Metric.infDist x₀ C * boundedHausdorffDist ρ C D := by
      rw [hxp, hqq']
      exact mul_le_mul_of_nonneg_left hqC_le Metric.infDist_nonneg
    have hnonneg_x0 : 0 ≤ ‖x₀‖ * boundedHausdorffDist ρ C D :=
      mul_nonneg (norm_nonneg x₀) hd_nonneg
    have hlin : ρ * boundedHausdorffDist ρ C D =
        ‖x₀‖ * boundedHausdorffDist ρ C D +
          Metric.infDist x₀ C * boundedHausdorffDist ρ C D +
          Metric.infDist x₀ D * boundedHausdorffDist ρ C D := by
      dsimp only [ρ]; ring
    linarith
  rw [← Real.sqrt_sq (norm_nonneg (p - q))]
  exact Real.sqrt_le_sqrt hsq

/-- Sufficient condition for `IsProjLipschitzOn L C Φ` deduced from the Attouch–Wets estimate when
$\sqrt{\rho \, d_{\mathrm{H}, \rho}(\Phi(x), \Phi(y))} \le d_{\mathrm{H}}(\Phi(x), \Phi(y))$ and
$\Phi$ is Hausdorff $L$-Lipschitz continuous on $C$ ($L \ge 0$). -/
theorem isProjLipschitzOn_of_sqrt_boundedHausdorffDist_le [CompleteSpace H] {L : ℝ} (hL : 0 ≤ L)
    {C : Set H} {Φ : H → Set H}
    (hΦ : ∀ x ∈ C, (Φ x).Nonempty ∧ IsClosed (Φ x) ∧ Convex ℝ (Φ x))
    (hbd : ∀ x ∈ C, ∀ y ∈ C, ∀ z : H,
      let ρ := ‖z‖ + Metric.infDist z (Φ x) + Metric.infDist z (Φ y)
      Real.sqrt (ρ * boundedHausdorffDist ρ (Φ x) (Φ y)) ≤ Metric.hausdorffDist (Φ x) (Φ y))
    (hlip : IsHausdorffLipschitzOn L C Φ) :
    IsProjLipschitzOn L C Φ := by
  intro x hx y hy z
  obtain ⟨hx_ne, hx_cl, hx_cvx⟩ := hΦ x hx
  obtain ⟨hy_ne, hy_cl, hy_cvx⟩ := hΦ y hy
  exact (norm_nearestPointProj_sub_le_sqrt_boundedHausdorffDist
    hx_ne hx_cl hx_cvx hy_ne hy_cl hy_cvx z).trans
      ((hbd x hx y hy z).trans (hlip.hausdorffDist_le hL hx hy))

/-! #### Giselsson Contraction Modulus of the Reflected Resolvent -/

/-- Giselsson's Lipschitz contraction modulus
$L_{\xi T} = \sqrt{1 - \frac{4 \xi \mu}{1 + 2 \xi \mu + \xi^2 L^2}}$ for the reflected resolvent
$R_{\xi T}$ of a $\mu$-strongly monotone $L$-Lipschitz operator $T$. -/
noncomputable def reflectedResolventModulus (μ L ξ : ℝ) : ℝ :=
  Real.sqrt (1 - 4 * ξ * μ / (1 + 2 * ξ * μ + ξ ^ 2 * L ^ 2))

/-- Definitional unfolding of `reflectedResolventModulus`. -/
theorem reflectedResolventModulus_def (μ L ξ : ℝ) :
    reflectedResolventModulus μ L ξ =
      Real.sqrt (1 - 4 * ξ * μ / (1 + 2 * ξ * μ + ξ ^ 2 * L ^ 2)) :=
  rfl

/-- Nonnegativity of `reflectedResolventModulus`. -/
theorem reflectedResolventModulus_nonneg (μ L ξ : ℝ) :
    0 ≤ reflectedResolventModulus μ L ξ := by
  rw [reflectedResolventModulus_def]
  exact Real.sqrt_nonneg _

/-- Optimal reflected-resolvent contraction modulus $\sqrt{\frac{\gamma - 1}{\gamma + 1}}$ in
terms of the condition number $\gamma = L / \mu \ge 1$. -/
noncomputable def optimalReflectedModulus (γ : ℝ) : ℝ :=
  Real.sqrt ((γ - 1) / (γ + 1))

/-- Definitional unfolding of `optimalReflectedModulus`. -/
theorem optimalReflectedModulus_def (γ : ℝ) :
    optimalReflectedModulus γ = Real.sqrt ((γ - 1) / (γ + 1)) :=
  rfl

/-- Every $\mu$-strongly monotone ($\mu > 0$) and $L$-Lipschitz ($L \ge 0$) single-valued operator
$T : H \to H$ on a real inner product space is maximally monotone when lifted via
`MonotoneOperator.ofFun`. -/
theorem isMaximalMonotone_ofFun_of_stronglyMonotone_lipschitz {μ L : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L)
    {T : H → H} (hT_mono : IsStronglyMonotoneOperator μ T)
    (hT_lip : ∀ x y : H, ‖T x - T y‖ ≤ L * ‖x - y‖) :
    MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun T) := by
  have hlip : LipschitzWith ⟨L, hL⟩ T :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hT_lip x y
  exact MonotoneOperator.isMaximalMonotone_ofFun_of_continuous
    (hT_mono.isMonotoneOperator hμ.le) hlip.continuous

private lemma reflectedResolvent_radicand_sub_eq {μ L ξ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hξ : 0 < ξ) :
    (1 - 4 * ξ * μ / (1 + 2 * ξ * μ + ξ ^ 2 * L ^ 2)) - (L - μ) / (L + μ) =
      2 * μ * (1 - ξ * L) ^ 2 / ((1 + 2 * ξ * μ + ξ ^ 2 * L ^ 2) * (L + μ)) := by
  have hD : 0 < 1 + 2 * ξ * μ + ξ ^ 2 * L ^ 2 := by positivity
  have hLμ : 0 < L + μ := by linarith
  field_simp [hD.ne', hLμ.ne']
  ring

private lemma reflectedResolvent_radicand_nonneg {μ L ξ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hξ : 0 < ξ) :
    0 ≤ 1 - 4 * ξ * μ / (1 + 2 * ξ * μ + ξ ^ 2 * L ^ 2) := by
  have hD : 0 < 1 + 2 * ξ * μ + ξ ^ 2 * L ^ 2 := by positivity
  have hLμ : 0 < L + μ := by linarith
  have hdiff := reflectedResolvent_radicand_sub_eq hμ hμL hξ
  have hbase : 0 ≤ (L - μ) / (L + μ) := div_nonneg (sub_nonneg.mpr hμL) hLμ.le
  have hrhs : 0 ≤ 2 * μ * (1 - ξ * L) ^ 2 / ((1 + 2 * ξ * μ + ξ ^ 2 * L ^ 2) * (L + μ)) := by
    positivity
  linarith

/-- Giselsson's contraction estimate for the reflected resolvent $R_{\xi T} = 2 J_{\xi T} - I$: if
$T : H \to H$ on a real Hilbert space is $\mu$-strongly monotone ($\mu > 0$) and $L$-Lipschitz
($\mu \le L$), then for every $\xi > 0$ and all $u, v \in H$,
$\|R_{\xi T}(u) - R_{\xi T}(v)\| \le L_{\xi T} \|u - v\|$. -/
theorem norm_reflectedOp_resolvent_sub_le [CompleteSpace H] {μ L ξ : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hξ : 0 < ξ) {T : H → H} (hT_mono : IsStronglyMonotoneOperator μ T)
    (hT_lip : ∀ x y : H, ‖T x - T y‖ ≤ L * ‖x - y‖) (u v : H) :
    ‖MonotoneOperator.reflectedOp (MonotoneOperator.resolvent (MonotoneOperator.ofFun T) ξ) u -
        MonotoneOperator.reflectedOp (MonotoneOperator.resolvent (MonotoneOperator.ofFun T) ξ) v‖ ≤
      reflectedResolventModulus μ L ξ * ‖u - v‖ := by
  have hmax : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun T) :=
    isMaximalMonotone_ofFun_of_stronglyMonotone_lipschitz hμ (hμ.le.trans hμL) hT_mono hT_lip
  let J := MonotoneOperator.resolvent (MonotoneOperator.ofFun T) ξ
  let a := J u
  let b := J v
  have hu_eq : a + ξ • T a = u := by
    obtain ⟨_, rfl, heq⟩ := hmax.resolvent_spec hξ u
    exact heq
  have hv_eq : b + ξ • T b = v := by
    obtain ⟨_, rfl, heq⟩ := hmax.resolvent_spec hξ v
    exact heq
  have hRu : MonotoneOperator.reflectedOp J u = a - ξ • T a := by
    change (2 : ℝ) • a - u = a - ξ • T a
    rw [← hu_eq, two_smul]
    abel
  have hRv : MonotoneOperator.reflectedOp J v = b - ξ • T b := by
    change (2 : ℝ) • b - v = b - ξ • T b
    rw [← hv_eq, two_smul]
    abel
  have huv_sub : u - v = (a - b) + ξ • (T a - T b) := by
    rw [← hu_eq, ← hv_eq, smul_sub]; abel
  have hR_sub : MonotoneOperator.reflectedOp J u - MonotoneOperator.reflectedOp J v =
      (a - b) - ξ • (T a - T b) := by
    rw [hRu, hRv, smul_sub]; abel
  have huv_sq : ‖u - v‖ ^ 2 =
      ‖a - b‖ ^ 2 + 2 * ξ * ⟪T a - T b, a - b⟫_ℝ + ξ ^ 2 * ‖T a - T b‖ ^ 2 := by
    rw [huv_sub, norm_add_sq_real, real_inner_smul_right, real_inner_comm (T a - T b) (a - b),
      norm_smul, Real.norm_of_nonneg hξ.le, mul_pow]
    ring
  have hR_sq : ‖MonotoneOperator.reflectedOp J u - MonotoneOperator.reflectedOp J v‖ ^ 2 =
      ‖u - v‖ ^ 2 - 4 * ξ * ⟪T a - T b, a - b⟫_ℝ := by
    rw [hR_sub, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (T a - T b) (a - b),
      norm_smul, Real.norm_of_nonneg hξ.le, mul_pow, huv_sq]
    ring
  have hmono_ab : μ * ‖a - b‖ ^ 2 ≤ ⟪T a - T b, a - b⟫_ℝ := hT_mono a b
  have hlip_sq : ‖T a - T b‖ ^ 2 ≤ L ^ 2 * ‖a - b‖ ^ 2 := by
    have h1 := hT_lip a b
    calc ‖T a - T b‖ ^ 2 ≤ (L * ‖a - b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = L ^ 2 * ‖a - b‖ ^ 2 := mul_pow L ‖a - b‖ 2
  set D : ℝ := 1 + 2 * ξ * μ + ξ ^ 2 * L ^ 2
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hμ_uv : μ * ‖u - v‖ ^ 2 ≤ D * ⟪T a - T b, a - b⟫_ℝ := by
    have hterm3 : μ * (ξ ^ 2 * ‖T a - T b‖ ^ 2) ≤ ξ ^ 2 * L ^ 2 * ⟪T a - T b, a - b⟫_ℝ := by
      calc μ * (ξ ^ 2 * ‖T a - T b‖ ^ 2)
          ≤ μ * (ξ ^ 2 * (L ^ 2 * ‖a - b‖ ^ 2)) := by gcongr
        _ = ξ ^ 2 * L ^ 2 * (μ * ‖a - b‖ ^ 2) := by ring
        _ ≤ ξ ^ 2 * L ^ 2 * ⟪T a - T b, a - b⟫_ℝ := by gcongr
    calc μ * ‖u - v‖ ^ 2
        = μ * ‖a - b‖ ^ 2 + 2 * ξ * μ * ⟪T a - T b, a - b⟫_ℝ +
            μ * (ξ ^ 2 * ‖T a - T b‖ ^ 2) := by rw [huv_sq]; ring
      _ ≤ ⟪T a - T b, a - b⟫_ℝ + 2 * ξ * μ * ⟪T a - T b, a - b⟫_ℝ +
            ξ ^ 2 * L ^ 2 * ⟪T a - T b, a - b⟫_ℝ := by linarith
      _ = D * ⟪T a - T b, a - b⟫_ℝ := by dsimp only [D]; ring
  have hinner_lb : (4 * ξ * μ / D) * ‖u - v‖ ^ 2 ≤ 4 * ξ * ⟪T a - T b, a - b⟫_ℝ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hD_pos]
    have hmul := mul_le_mul_of_nonneg_left hμ_uv (by positivity : 0 ≤ 4 * ξ)
    linarith
  have hrad_nonneg : 0 ≤ 1 - 4 * ξ * μ / D :=
    reflectedResolvent_radicand_nonneg hμ hμL hξ
  have hsq_bound : ‖MonotoneOperator.reflectedOp J u - MonotoneOperator.reflectedOp J v‖ ^ 2 ≤
      (reflectedResolventModulus μ L ξ * ‖u - v‖) ^ 2 := by
    rw [mul_pow, reflectedResolventModulus_def, Real.sq_sqrt hrad_nonneg]
    dsimp only [D] at hinner_lb ⊢
    linarith [hR_sq]
  have hrhs_nn : 0 ≤ reflectedResolventModulus μ L ξ * ‖u - v‖ :=
    mul_nonneg (reflectedResolventModulus_nonneg μ L ξ) (norm_nonneg _)
  calc ‖MonotoneOperator.reflectedOp J u - MonotoneOperator.reflectedOp J v‖
      = Real.sqrt (‖MonotoneOperator.reflectedOp J u - MonotoneOperator.reflectedOp J v‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((reflectedResolventModulus μ L ξ * ‖u - v‖) ^ 2) :=
        Real.sqrt_le_sqrt hsq_bound
    _ = reflectedResolventModulus μ L ξ * ‖u - v‖ := Real.sqrt_sq hrhs_nn

/-- `LipschitzWith` formulation of Giselsson's contraction theorem for the reflected resolvent
$R_{\xi T}$. -/
theorem lipschitzWith_reflectedOp_resolvent [CompleteSpace H] {μ L ξ : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hξ : 0 < ξ) {T : H → H} (hT_mono : IsStronglyMonotoneOperator μ T)
    (hT_lip : ∀ x y : H, ‖T x - T y‖ ≤ L * ‖x - y‖) :
    LipschitzWith ⟨reflectedResolventModulus μ L ξ, reflectedResolventModulus_nonneg μ L ξ⟩
      (MonotoneOperator.reflectedOp (MonotoneOperator.resolvent (MonotoneOperator.ofFun T) ξ)) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_reflectedOp_resolvent_sub_le hμ hμL hξ hT_mono hT_lip u v

/-- Evaluating `reflectedResolventModulus μ L` at the optimal step size $\xi^* = 1 / L$ ($L > 0$,
$\mu > 0$) yields `optimalReflectedModulus (L / μ)`. -/
theorem reflectedResolventModulus_inv_eq {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    reflectedResolventModulus μ L (1 / L) = optimalReflectedModulus (L / μ) := by
  rw [reflectedResolventModulus_def, optimalReflectedModulus_def]
  congr 1
  have hD : 1 + 2 * (1 / L) * μ + (1 / L) ^ 2 * L ^ 2 ≠ 0 := by positivity
  have hLμ : L + μ ≠ 0 := by positivity
  have hγ1 : L / μ + 1 ≠ 0 := by positivity
  field_simp [hμ.ne', hL.ne', hD, hLμ, hγ1]
  ring

/-- Global optimality of $\xi^* = 1 / L$: for $0 < \mu \le L$ and every $\xi > 0$,
`optimalReflectedModulus (L / μ) ≤ reflectedResolventModulus μ L ξ`. -/
theorem optimalReflectedModulus_le_reflectedResolventModulus {μ L ξ : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hξ : 0 < ξ) :
    optimalReflectedModulus (L / μ) ≤ reflectedResolventModulus μ L ξ := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hLμ : 0 < L + μ := by linarith
  have hγ_eq : (L / μ - 1) / (L / μ + 1) = (L - μ) / (L + μ) := by
    have hγ1 : L / μ + 1 ≠ 0 := by positivity
    field_simp [hμ.ne', hLμ.ne', hγ1]
  rw [optimalReflectedModulus_def, reflectedResolventModulus_def, hγ_eq]
  refine Real.sqrt_le_sqrt ?_
  have hdiff := reflectedResolvent_radicand_sub_eq hμ hμL hξ
  have hD : 0 < 1 + 2 * ξ * μ + ξ ^ 2 * L ^ 2 := by positivity
  have hrhs : 0 ≤ 2 * μ * (1 - ξ * L) ^ 2 / ((1 + 2 * ξ * μ + ξ ^ 2 * L ^ 2) * (L + μ)) := by
    positivity
  linarith

/-- Strict optimality of $\xi^* = 1 / L$: for $0 < \mu \le L$ and every $\xi > 0$ with
$\xi \ne 1 / L$, `optimalReflectedModulus (L / μ) < reflectedResolventModulus μ L ξ`. -/
theorem optimalReflectedModulus_lt_reflectedResolventModulus_of_ne {μ L ξ : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (hξ : 0 < ξ) (hne : ξ ≠ 1 / L) :
    optimalReflectedModulus (L / μ) < reflectedResolventModulus μ L ξ := by
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have hLμ : 0 < L + μ := by linarith
  have hγ_eq : (L / μ - 1) / (L / μ + 1) = (L - μ) / (L + μ) := by
    have hγ1 : L / μ + 1 ≠ 0 := by positivity
    field_simp [hμ.ne', hLμ.ne', hγ1]
  rw [optimalReflectedModulus_def, reflectedResolventModulus_def, hγ_eq]
  have hbase_nn : 0 ≤ (L - μ) / (L + μ) := div_nonneg (sub_nonneg.mpr hμL) hLμ.le
  refine Real.sqrt_lt_sqrt hbase_nn ?_
  have h1ξL : 1 - ξ * L ≠ 0 := by
    intro h0
    apply hne
    have hξL : ξ * L = 1 := by linarith
    exact (eq_one_div_of_mul_eq_one_left hξL)
  have hsq_pos : 0 < (1 - ξ * L) ^ 2 := sq_pos_of_ne_zero h1ξL
  have hD : 0 < 1 + 2 * ξ * μ + ξ ^ 2 * L ^ 2 := by positivity
  have hrhs_pos : 0 < 2 * μ * (1 - ξ * L) ^ 2 / ((1 + 2 * ξ * μ + ξ ^ 2 * L ^ 2) * (L + μ)) :=
    div_pos (mul_pos (by positivity) hsq_pos) (mul_pos hD hLμ)
  linarith [reflectedResolvent_radicand_sub_eq hμ hμL hξ]

end HilbertProjAndContraction

end ProjectionLipschitzAndContraction

end Papers.arxiv_2407_13367
