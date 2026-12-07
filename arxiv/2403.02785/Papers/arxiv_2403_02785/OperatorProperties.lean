module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo Gomes, "A
   Fully-discrete Semi-Lagrangian scheme for a price formation MFG model", arXiv:2403.02785 (v2),
   https://arxiv.org/abs/2403.02785. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02785.Discretization
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Semi-Lagrangian Operator Properties, Consistency, and Quartic Counterexample

This module proves the attainment, monotonicity, constant-translation invariance, and $C^2$
consistency properties of the discrete Semi-Lagrangian dynamic programming operator `slStepOp` from
Section 5 (`\label{sec:prop_est}`, Lemma 5.1 `\label{lem:disc_prop}`) of `arXiv:2403.02785v2`,
together with an explicit counterexample showing the necessity of a spatial Lipschitz/growth bound
for Lemma 5.1(iii) and an explicit non-degenerate witness of `IsDiscreteMFGSolution`, all proved
in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2403_02785.slStepOp_bddBelow_and_nonempty_of_bddBelow`,
  `Papers.arxiv_2403_02785.bddBelow_slMinimizerSet_of_bddBelow`,
  `Papers.arxiv_2403_02785.isLeast_slMinSelector_of_bddBelow`: existence and selection under
  bounded-below continuation grids.
* `Papers.arxiv_2403_02785.slStepOp_bddBelow_and_nonempty_of_gridLipschitz`,
  `Papers.arxiv_2403_02785.bddBelow_slMinimizerSet_of_gridLipschitz`,
  `Papers.arxiv_2403_02785.isLeast_slMinSelector_of_gridLipschitz`: existence and selection under
  spatial grid Lipschitz continuation grids.
* `Papers.arxiv_2403_02785.slStepOp_mono`, `Papers.arxiv_2403_02785.slStepOp_mono_of_bddBelow`,
  `Papers.arxiv_2403_02785.slStepOp_add_const`,
  `Papers.arxiv_2403_02785.slStepOp_add_const_of_bddBelow`,
  `Papers.arxiv_2403_02785.slStepOp_add_const_of_gridLipschitz`: monotonicity and translation
  invariance.
* `Papers.arxiv_2403_02785.tendsto_slStepOp_consistency`,
  `Papers.arxiv_2403_02785.tendsto_slStepOp_consistency_of_lipschitzConvex`: consistency of the
  discrete HJB operator under a uniform spatial derivative bound $|\partial_x f(y, s)| \le M$.
* `Papers.arxiv_2403_02785.not_bddBelow_slObjective_quartic_neg`,
  `Papers.arxiv_2403_02785.slStepOp_quartic_neg_consistency_counterexample`: counterexample to
  unbounded-growth consistency on $f(x, t) = -x^4$.
* `Papers.arxiv_2403_02785.exists_isDiscreteMFGSolution_witness`: non-degenerate witness of
  `IsDiscreteMFGSolution`.

## Source correspondence

* Section `\label{sec:prop_est}`, Lemma `\label{lem:disc_prop}`:
  `slStepOp_bddBelow_and_nonempty_of_bddBelow`, `slStepOp_bddBelow_and_nonempty_of_gridLipschitz`,
  `slStepOp_mono`, `tendsto_slStepOp_consistency`, `slStepOp_add_const`.

## Formalization Notes

* In `arXiv:2403.02785v2`, Lemma 5.1(iii) (`\label{lem:disc_prop}`, lines 552–556) states
  consistency of $S_{\rho_n, h_n}(f, i, k)$ for every $f \in C^2(\mathbb{R} \times [0, T])$ without
  a growth or spatial Lipschitz bound on $x \mapsto f(x, t)$. For
  $l_0(\alpha) = \frac{1}{2}\alpha^2$, $V = 0$, $\bar{u} = 0$, $\varpi = 0$, and $f(x, t) = -x^4$,
  the spatial infimum defining $S_{\rho, h}(f, i, k)$ is $-\infty$ for every $\rho, h > 0$
  (`not_bddBelow_slObjective_quartic_neg`, `slStepOp_quartic_neg_consistency_counterexample`).
  Imposing $|\partial_x f(x, s)| \le M$ confines minimizers uniformly and yields the repaired
  theorem (`tendsto_slStepOp_consistency`).
-/

@[expose] public section

namespace Papers.arxiv_2403_02785

private lemma slObjective_coercive_of_linear_lower {l₀ V : ℝ → ℝ} {κ ρ h ϖk A B : ℝ}
    {uNext : ℤ → ℝ} {i : ℤ} (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h)
    (hB : 0 ≤ B)
    (hlin : ∀ α : ℝ, A - B * |h * α| ≤ p1Interp ρ uNext (charFoot ρ h i α)) :
    BddBelow (Set.range (slObjective l₀ V ρ h ϖk uNext i)) ∧
      (slMinimizerSet l₀ V ρ h ϖk uNext i).Nonempty ∧
      ∃ R₀ > 0, slMinimizerSet l₀ V ρ h ϖk uNext i ⊆ Set.Icc (-R₀) R₀ := by
  have hκ : 0 < κ := hl₀.2.1
  set M : ℝ := B + |deriv l₀ 0| + |ϖk|
  have hM0 : 0 ≤ M := by positivity
  set D : ℝ := max ((uNext i - A) / h) 0
  have hD0 : 0 ≤ D := le_max_right _ _
  set R₀ : ℝ := (2 * M + 2) / κ + D
  have hR₀_pos : 0 < R₀ := add_pos_of_pos_of_nonneg (div_pos (by positivity) hκ) hD0
  have hstrict : ∀ α : ℝ, R₀ < |α| →
      slObjective l₀ V ρ h ϖk uNext i 0 < slObjective l₀ V ρ h ϖk uNext i α := fun α hα ↦ by
    have hq := hl₀.quadratic_lower_bound α
    have hd0 : -(|deriv l₀ 0| * |α|) ≤ deriv l₀ 0 * α := by
      simpa only [abs_mul] using neg_abs_le (deriv l₀ 0 * α)
    have hw0 : -(|ϖk| * |α|) ≤ ϖk * α := by
      simpa only [abs_mul] using neg_abs_le (ϖk * α)
    have hlin' : A - B * (h * |α|) ≤ p1Interp ρ uNext (charFoot ρ h i α) := by
      simpa only [abs_mul, abs_of_pos hh] using hlin α
    have hl_lb : l₀ 0 + (κ / 2) * |α| ^ 2 - (|deriv l₀ 0| + |ϖk|) * |α| ≤ l₀ α + ϖk * α := by
      rw [sq_abs]; linarith
    have hmul_h := mul_le_mul_of_nonneg_left
      (add_le_add_right hl_lb (V (gridX ρ i))) hh.le
    have hobj_lb : A + h * (l₀ 0 + V (gridX ρ i)) + h * ((κ / 2) * |α| ^ 2 - M * |α|) ≤
        slObjective l₀ V ρ h ϖk uNext i α := by
      rw [slObjective_apply]; dsimp only [M]; linarith
    have h1 : (2 * M + 2) / κ < |α| := lt_of_le_of_lt (le_add_of_nonneg_right hD0) hα
    have h2 : 2 * M + 2 < κ * |α| := by linarith [(div_lt_iff₀ hκ).mp h1]
    have h3 : |α| < (κ / 2) * |α| ^ 2 - M * |α| := by
      have habs_pos : 0 < |α| := hR₀_pos.trans hα
      nlinarith
    have h4 : (uNext i - A) / h < (κ / 2) * |α| ^ 2 - M * |α| :=
      (le_max_left _ _).trans_lt ((lt_add_of_pos_left D (div_pos (by positivity) hκ)).trans
        (hα.trans h3))
    have h5 : uNext i - A < h * ((κ / 2) * |α| ^ 2 - M * |α|) := by
      linarith [(div_lt_iff₀ hh).mp h4]
    rw [slObjective_zero hρ]; linarith
  obtain ⟨α₀, _, hα₀_min⟩ := isCompact_Icc.exists_isMinOn
    (s := Set.Icc (-R₀) R₀) ⟨0, by linarith, by linarith⟩
    (continuous_slObjective hl₀.continuous hρ V h ϖk uNext i).continuousOn
  have hα₀_le_zero : slObjective l₀ V ρ h ϖk uNext i α₀ ≤ slObjective l₀ V ρ h ϖk uNext i 0 :=
    hα₀_min (show (0 : ℝ) ∈ Set.Icc (-R₀) R₀ by constructor <;> linarith)
  have hα₀_global : α₀ ∈ slMinimizerSet l₀ V ρ h ϖk uNext i := by
    rw [mem_slMinimizerSet_iff]
    intro β
    rcases le_or_gt |β| R₀ with hle | hgt
    · exact hα₀_min (abs_le.mp hle)
    · exact hα₀_le_zero.trans (hstrict β hgt).le
  refine ⟨(mem_slMinimizerSet_iff_eq_slStepOp.mp hα₀_global).1, ⟨α₀, hα₀_global⟩, R₀, hR₀_pos,
    fun β hβ ↦ ?_⟩
  rw [mem_slMinimizerSet_iff] at hβ
  refine abs_le.mp ?_
  by_contra hnot
  linarith [hβ 0, hstrict β (not_le.mp hnot)]

/-- Well-definedness and attainment of `slStepOp` under `IsUniformlyConvexCost l₀ κ` and
`BddBelow (Set.range uNext)` for `0 < ρ` and `0 < h`. -/
theorem slStepOp_bddBelow_and_nonempty_of_bddBelow {l₀ V : ℝ → ℝ} {κ ρ h ϖk : ℝ}
    {uNext : ℤ → ℝ} (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h)
    (hu : BddBelow (Set.range uNext)) (i : ℤ) :
    BddBelow (Set.range (slObjective l₀ V ρ h ϖk uNext i)) ∧
      (slMinimizerSet l₀ V ρ h ϖk uNext i).Nonempty := by
  have hc := slObjective_coercive_of_linear_lower (V := V) (ϖk := ϖk) (i := i) hl₀ hρ hh le_rfl
    (A := sInf (Set.range uNext)) fun α ↦ by
      simpa using csInf_range_le_p1Interp hρ hu (charFoot ρ h i α)
  exact ⟨hc.1, hc.2.1⟩

/-- `BddBelow` of `slMinimizerSet` under `IsUniformlyConvexCost l₀ κ` and
`BddBelow (Set.range uNext)`. -/
theorem bddBelow_slMinimizerSet_of_bddBelow {l₀ V : ℝ → ℝ} {κ ρ h ϖk : ℝ}
    {uNext : ℤ → ℝ} (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h)
    (hu : BddBelow (Set.range uNext)) (i : ℤ) :
    BddBelow (slMinimizerSet l₀ V ρ h ϖk uNext i) := by
  obtain ⟨_, _, R₀, _, hsub⟩ := slObjective_coercive_of_linear_lower (V := V) (ϖk := ϖk) (i := i)
    hl₀ hρ hh le_rfl (A := sInf (Set.range uNext)) fun α ↦ by
      simpa using csInf_range_le_p1Interp hρ hu (charFoot ρ h i α)
  exact bddBelow_Icc.mono hsub

/-- `slMinSelector` is the least element of `slMinimizerSet` under `IsUniformlyConvexCost l₀ κ` and
`BddBelow (Set.range uNext)`. -/
theorem isLeast_slMinSelector_of_bddBelow {l₀ V : ℝ → ℝ} {κ ρ h ϖk : ℝ}
    {uNext : ℤ → ℝ} (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h)
    (hu : BddBelow (Set.range uNext)) (i : ℤ) :
    IsLeast (slMinimizerSet l₀ V ρ h ϖk uNext i) (slMinSelector l₀ V ρ h ϖk uNext i) :=
  isLeast_slMinSelector hl₀.continuous hρ
    (bddBelow_slMinimizerSet_of_bddBelow hl₀ hρ hh hu i)
    (slStepOp_bddBelow_and_nonempty_of_bddBelow hl₀ hρ hh hu i).2

/-- Well-definedness and attainment of `slStepOp` under `IsUniformlyConvexCost l₀ κ` and spatial
grid Lipschitz continuity of `uNext` for `0 < ρ` and `0 < h`. -/
theorem slStepOp_bddBelow_and_nonempty_of_gridLipschitz {l₀ V : ℝ → ℝ} {κ ρ h ϖk L : ℝ}
    {uNext : ℤ → ℝ} (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h)
    (hu : ∀ i₁ i₂ : ℤ, |uNext i₁ - uNext i₂| ≤ L * |gridX ρ i₁ - gridX ρ i₂|) (i : ℤ) :
    BddBelow (Set.range (slObjective l₀ V ρ h ϖk uNext i)) ∧
      (slMinimizerSet l₀ V ρ h ϖk uNext i).Nonempty := by
  have hL0 : 0 ≤ L := by
    have h10 := hu 1 0
    rw [abs_gridX_sub_of_nonneg hρ.le, sub_zero, Int.cast_one, abs_one, one_mul] at h10
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h10) hρ
  have hlin : ∀ α : ℝ, uNext i - L * |h * α| ≤ p1Interp ρ uNext (charFoot ρ h i α) := fun α ↦ by
    have hdiff := abs_p1Interp_sub_le_of_gridLipschitz hρ hu (charFoot ρ h i α) (gridX ρ i)
    rw [p1Interp_gridX hρ, charFoot_apply, add_sub_cancel_left] at hdiff
    rw [charFoot_apply]; linarith [(abs_le.mp hdiff).1]
  have hc := slObjective_coercive_of_linear_lower (V := V) (ϖk := ϖk) (i := i) hl₀ hρ hh hL0 hlin
  exact ⟨hc.1, hc.2.1⟩

/-- `BddBelow` of `slMinimizerSet` under `IsUniformlyConvexCost l₀ κ` and spatial grid Lipschitz
continuity of `uNext`. -/
theorem bddBelow_slMinimizerSet_of_gridLipschitz {l₀ V : ℝ → ℝ} {κ ρ h ϖk L : ℝ}
    {uNext : ℤ → ℝ} (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h)
    (hu : ∀ i₁ i₂ : ℤ, |uNext i₁ - uNext i₂| ≤ L * |gridX ρ i₁ - gridX ρ i₂|) (i : ℤ) :
    BddBelow (slMinimizerSet l₀ V ρ h ϖk uNext i) := by
  have hL0 : 0 ≤ L := by
    have h10 := hu 1 0
    rw [abs_gridX_sub_of_nonneg hρ.le, sub_zero, Int.cast_one, abs_one, one_mul] at h10
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h10) hρ
  have hlin : ∀ α : ℝ, uNext i - L * |h * α| ≤ p1Interp ρ uNext (charFoot ρ h i α) := fun α ↦ by
    have hdiff := abs_p1Interp_sub_le_of_gridLipschitz hρ hu (charFoot ρ h i α) (gridX ρ i)
    rw [p1Interp_gridX hρ, charFoot_apply, add_sub_cancel_left] at hdiff
    rw [charFoot_apply]; linarith [(abs_le.mp hdiff).1]
  obtain ⟨_, _, R₀, _, hsub⟩ := slObjective_coercive_of_linear_lower (V := V) (ϖk := ϖk) (i := i)
    hl₀ hρ hh hL0 hlin
  exact bddBelow_Icc.mono hsub

/-- `slMinSelector` is the least element of `slMinimizerSet` under `IsUniformlyConvexCost l₀ κ` and
spatial grid Lipschitz continuity of `uNext`. -/
theorem isLeast_slMinSelector_of_gridLipschitz {l₀ V : ℝ → ℝ} {κ ρ h ϖk L : ℝ}
    {uNext : ℤ → ℝ} (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h)
    (hu : ∀ i₁ i₂ : ℤ, |uNext i₁ - uNext i₂| ≤ L * |gridX ρ i₁ - gridX ρ i₂|) (i : ℤ) :
    IsLeast (slMinimizerSet l₀ V ρ h ϖk uNext i) (slMinSelector l₀ V ρ h ϖk uNext i) :=
  isLeast_slMinSelector hl₀.continuous hρ
    (bddBelow_slMinimizerSet_of_gridLipschitz hl₀ hρ hh hu i)
    (slStepOp_bddBelow_and_nonempty_of_gridLipschitz hl₀ hρ hh hu i).2

/-- Monotonicity of `slStepOp`: if `0 < ρ`, `u ≤ v`, and `slObjective ... u i` is bounded below,
then `slStepOp l₀ V ρ h ϖk u i ≤ slStepOp l₀ V ρ h ϖk v i`. -/
theorem slStepOp_mono {l₀ V : ℝ → ℝ} {ρ h ϖk : ℝ} {u v : ℤ → ℝ} {i : ℤ}
    (hρ : 0 < ρ) (huv : u ≤ v)
    (hbdd : BddBelow (Set.range (slObjective l₀ V ρ h ϖk u i))) :
    slStepOp l₀ V ρ h ϖk u i ≤ slStepOp l₀ V ρ h ϖk v i := by
  rw [slStepOp_apply, slStepOp_apply]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨α, rfl⟩
  refine (csInf_le hbdd ⟨α, rfl⟩).trans ?_
  rw [slObjective_apply, slObjective_apply]
  linarith [p1Interp_mono hρ huv (charFoot ρ h i α)]

/-- Unconditional monotonicity of `slStepOp` under `IsUniformlyConvexCost l₀ κ` and
`BddBelow (Set.range u)`. -/
theorem slStepOp_mono_of_bddBelow {l₀ V : ℝ → ℝ} {κ ρ h ϖk : ℝ} {u v : ℤ → ℝ}
    (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h)
    (hu : BddBelow (Set.range u)) (huv : u ≤ v) (i : ℤ) :
    slStepOp l₀ V ρ h ϖk u i ≤ slStepOp l₀ V ρ h ϖk v i :=
  slStepOp_mono hρ huv (slStepOp_bddBelow_and_nonempty_of_bddBelow hl₀ hρ hh hu i).1

/-- Constant translation invariance of `slStepOp` when `0 < ρ` and `slObjective` is bounded
below: $S_{\rho, h}(u + K, i, k) = S_{\rho, h}(u, i, k) + K$. -/
theorem slStepOp_add_const {l₀ V : ℝ → ℝ} {ρ h ϖk : ℝ} {uNext : ℤ → ℝ} {i : ℤ}
    (hρ : 0 < ρ) (K : ℝ)
    (hbdd : BddBelow (Set.range (slObjective l₀ V ρ h ϖk uNext i))) :
    slStepOp l₀ V ρ h ϖk (fun j ↦ uNext j + K) i = slStepOp l₀ V ρ h ϖk uNext i + K := by
  rw [slStepOp_apply, slStepOp_apply, funext (slObjective_add_const hρ l₀ V h ϖk K uNext i)]
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt (Set.range_nonempty _) ?_ ?_
  · rintro _ ⟨α, rfl⟩; exact add_le_add_left (csInf_le hbdd ⟨α, rfl⟩) K
  · intro w hw
    obtain ⟨_, ⟨α, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
      (by linarith : sInf (Set.range (slObjective l₀ V ρ h ϖk uNext i)) < w - K)
    exact ⟨_, ⟨α, rfl⟩, by linarith⟩

/-- Unconditional constant translation invariance of `slStepOp` under `IsUniformlyConvexCost l₀ κ`
and `BddBelow (Set.range uNext)`. -/
theorem slStepOp_add_const_of_bddBelow {l₀ V : ℝ → ℝ} {κ ρ h ϖk : ℝ} {uNext : ℤ → ℝ}
    (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h)
    (hu : BddBelow (Set.range uNext)) (K : ℝ) (i : ℤ) :
    slStepOp l₀ V ρ h ϖk (fun j ↦ uNext j + K) i = slStepOp l₀ V ρ h ϖk uNext i + K :=
  slStepOp_add_const hρ K (slStepOp_bddBelow_and_nonempty_of_bddBelow hl₀ hρ hh hu i).1

/-- Unconditional constant translation invariance of `slStepOp` under `IsUniformlyConvexCost l₀ κ`
and spatial grid Lipschitz continuity of `uNext`. -/
theorem slStepOp_add_const_of_gridLipschitz {l₀ V : ℝ → ℝ} {κ ρ h ϖk L : ℝ} {uNext : ℤ → ℝ}
    (hl₀ : IsUniformlyConvexCost l₀ κ) (hρ : 0 < ρ) (hh : 0 < h)
    (hu : ∀ i₁ i₂ : ℤ, |uNext i₁ - uNext i₂| ≤ L * |gridX ρ i₁ - gridX ρ i₂|) (K : ℝ) (i : ℤ) :
    slStepOp l₀ V ρ h ϖk (fun j ↦ uNext j + K) i = slStepOp l₀ V ρ h ϖk uNext i + K :=
  slStepOp_add_const hρ K (slStepOp_bddBelow_and_nonempty_of_gridLipschitz hl₀ hρ hh hu i).1

private lemma exists_nonneg_bound_of_tendsto {u : ℕ → ℝ} {L : ℝ}
    (hu : Filter.Tendsto u Filter.atTop (nhds L)) : ∃ B ≥ 0, ∀ n : ℕ, |u n| ≤ B := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu 1 zero_lt_one
  refine ⟨max (|L| + 1) (∑ k ∈ Finset.range N, |u k|), by positivity, fun n ↦ ?_⟩
  rcases lt_or_ge n N with hlt | hge
  · exact (Finset.single_le_sum (fun k _ ↦ abs_nonneg (u k)) (Finset.mem_range.mpr hlt)).trans
      (le_max_right _ _)
  · have hd := hN n hge
    rw [Real.dist_eq] at hd
    exact (by linarith [abs_sub_abs_le_abs_sub (u n) L] : |u n| ≤ |L| + 1).trans (le_max_left _ _)

private lemma tendsto_csInf_Icc_of_uniform {a b : ℝ} (hab : a ≤ b) {Φ : ℕ → ℝ → ℝ} {Φ₀ : ℝ → ℝ}
    (hcont : ∀ n, ContinuousOn (Φ n) (Set.Icc a b)) (hcont₀ : ContinuousOn Φ₀ (Set.Icc a b))
    (hunif : ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ α ∈ Set.Icc a b, |Φ n α - Φ₀ α| < ε) :
    Filter.Tendsto (fun n ↦ sInf (Φ n '' Set.Icc a b)) Filter.atTop
      (nhds (sInf (Φ₀ '' Set.Icc a b))) := by
  have hKne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  have hbdd₀ : BddBelow (Φ₀ '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hcont₀).bddBelow
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif (ε / 2) (half_pos hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbddn : BddBelow (Φ n '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn (hcont n)).bddBelow
  have hle1 : sInf (Φ₀ '' Set.Icc a b) - ε / 2 ≤ sInf (Φ n '' Set.Icc a b) := by
    refine le_csInf (hKne.image _) ?_
    rintro _ ⟨α, hα, rfl⟩
    linarith [csInf_le hbdd₀ ⟨α, hα, rfl⟩, (abs_lt.mp (hN n hn α hα)).1]
  have hle2 : sInf (Φ n '' Set.Icc a b) - ε / 2 ≤ sInf (Φ₀ '' Set.Icc a b) := by
    refine le_csInf (hKne.image _) ?_
    rintro _ ⟨α, hα, rfl⟩
    linarith [csInf_le hbddn ⟨α, hα, rfl⟩, (abs_lt.mp (hN n hn α hα)).2]
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Consistency of the discrete Semi-Lagrangian HJB operator `slStepOp`: under
`IsLegendreMFGHamiltonian l₀ V H κ`, continuous `V` and `ϖ`, and `f ∈ C^2(ℝ × ℝ)` with uniformly
bounded spatial derivative `|∂_x f(y, s)| ≤ M`, as `(ρ_n, h_n) → (0, 0)`, `ρ_n^2 / h_n → 0`, and
`(x^n_i, t^n_k) → (x, t)`, the discrete difference quotient converges to the continuous HJB
residual `-∂_t f(x, t) + H(x, ϖ(t) + ∂_x f(x, t))`. -/
theorem tendsto_slStepOp_consistency {l₀ V ϖ : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ x t : ℝ}
    {f : ℝ × ℝ → ℝ} {ρ h : ℕ → ℝ} {iSeq : ℕ → ℤ} {kSeq : ℕ → ℕ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) (hV : Continuous V) (hϖ : Continuous ϖ)
    (hf : ContDiff ℝ 2 f)
    (hf_lip : ∃ M ≥ 0, ∀ y s : ℝ, |deriv (fun z ↦ f (z, s)) y| ≤ M)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0))
    (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0))
    (hx : Filter.Tendsto (fun n ↦ gridX (ρ n) (iSeq n)) Filter.atTop (nhds x))
    (ht : Filter.Tendsto (fun n ↦ gridT (h n) (kSeq n)) Filter.atTop (nhds t)) :
    Filter.Tendsto
      (fun n ↦ (f (gridX (ρ n) (iSeq n), gridT (h n) (kSeq n)) -
        slStepOp l₀ V (ρ n) (h n) (ϖ (gridT (h n) (kSeq n)))
          (fun j ↦ f (gridX (ρ n) j, gridT (h n) (kSeq n + 1))) (iSeq n)) / h n)
      Filter.atTop
      (nhds (-deriv (fun s ↦ f (x, s)) t + H x (ϖ t + deriv (fun y ↦ f (y, t)) x))) := by
  have hf_step := (contDiff_succ_iff_fderiv (n := 1)).mp hf
  have hf_diff : Differentiable ℝ f := hf_step.1
  let ev₁ : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  let ev₂ : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  let fx : ℝ × ℝ → ℝ := fun p ↦ (fderiv ℝ f p) (1, 0)
  let ft : ℝ × ℝ → ℝ := fun p ↦ (fderiv ℝ f p) (0, 1)
  have hfx_c1 : ContDiff ℝ 1 fx := ev₁.contDiff.comp hf_step.2.2
  have hft_cont : Continuous ft := (ev₂.contDiff.comp hf_step.2.2).continuous
  have hfx_cont : Continuous fx := hfx_c1.continuous
  have hfx_step := contDiff_one_iff_fderiv.mp hfx_c1
  let fxx : ℝ × ℝ → ℝ := fun p ↦ (fderiv ℝ fx p) (1, 0)
  have hfxx_cont : Continuous fxx := ev₁.continuous.comp hfx_step.2
  have h_dx : ∀ y s : ℝ, HasDerivAt (fun z ↦ f (z, s)) (fx (y, s)) y := fun y s ↦
    (hf_diff (y, s)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_id' y).prodMk (hasDerivAt_const y s))
  have h_dt : ∀ y s : ℝ, HasDerivAt (fun r ↦ f (y, r)) (ft (y, s)) s := fun y s ↦
    (hf_diff (y, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s y).prodMk (hasDerivAt_id' s))
  have h_dxx : ∀ y s : ℝ, deriv (deriv (fun z ↦ f (z, s))) y = fxx (y, s) := fun y s ↦ by
    rw [funext fun z ↦ (h_dx z s).deriv]
    exact ((hfx_step.1 (y, s)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_id' y).prodMk (hasDerivAt_const y s))).deriv
  obtain ⟨Mx, hMx0, hMx⟩ := hf_lip
  have hslice_lip : ∀ y₁ y₂ s : ℝ, |f (y₁, s) - f (y₂, s)| ≤ Mx * |y₁ - y₂| := fun y₁ y₂ s ↦ by
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_deriv_le (f := fun z ↦ f (z, s))
        (fun z _ ↦ (h_dx z s).differentiableAt)
        (fun z _ ↦ by simpa only [Real.norm_eq_abs] using hMx z s) trivial trivial
  set xn : ℕ → ℝ := fun n ↦ gridX (ρ n) (iSeq n)
  set tn : ℕ → ℝ := fun n ↦ gridT (h n) (kSeq n)
  set tn' : ℕ → ℝ := fun n ↦ gridT (h n) (kSeq n + 1)
  have htn'_eq : ∀ n, tn' n = tn n + h n := fun n ↦ gridT_succ (h n) (kSeq n)
  have htn' : Filter.Tendsto tn' Filter.atTop (nhds t) := by
    simpa only [funext htn'_eq, add_zero] using ht.add hh0
  have hϖn : Filter.Tendsto (fun n ↦ ϖ (tn n)) Filter.atTop (nhds (ϖ t)) :=
    hϖ.continuousAt.tendsto.comp ht
  have hVn : Filter.Tendsto (fun n ↦ V (xn n)) Filter.atTop (nhds (V x)) :=
    hV.continuousAt.tendsto.comp hx
  obtain ⟨Cϖ, hCϖ0, hCϖ⟩ := exists_nonneg_bound_of_tendsto hϖn
  obtain ⟨Bx, hBx0, hBx⟩ := exists_nonneg_bound_of_tendsto hx
  obtain ⟨Bρ, hBρ0, hBρ⟩ := exists_nonneg_bound_of_tendsto hρ0
  obtain ⟨Bh, hBh0, hBh⟩ := exists_nonneg_bound_of_tendsto hh0
  obtain ⟨Bt', hBt'0, hBt'⟩ := exists_nonneg_bound_of_tendsto htn'
  have hκ : 0 < κ := hLeg.1.2.1
  set Blin : ℝ := Mx + |deriv l₀ 0| + Cϖ
  have hBlin0 : 0 ≤ Blin := by positivity
  set αStar : ℝ := marginalCostInv l₀ (-(ϖ t + fx (x, t)))
  set R₀ : ℝ := max ((2 * Blin + 2) / κ) (|αStar| + 1)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let un : ℕ → ℤ → ℝ := fun n j ↦ f (gridX (ρ n) j, tn' n)
  have hun_lip : ∀ n i₁ i₂, |un n i₁ - un n i₂| ≤ Mx * |gridX (ρ n) i₁ - gridX (ρ n) i₂| :=
    fun n i₁ i₂ ↦ hslice_lip _ _ (tn' n)
  let Φ : ℕ → ℝ → ℝ := fun n α ↦
    (slObjective l₀ V (ρ n) (h n) (ϖ (tn n)) (un n) (iSeq n) α - f (xn n, tn n)) / h n
  let Φ₀ : ℝ → ℝ := fun α ↦ ft (x, t) + fx (x, t) * α + (l₀ α + V x + ϖ t * α)
  have hdisc_eq : ∀ n, (f (xn n, tn n) -
        slStepOp l₀ V (ρ n) (h n) (ϖ (tn n)) (un n) (iSeq n)) / h n =
      -sInf (Φ n '' Set.Icc (-R₀) R₀) := fun n ↦ by
    have hcoerc : ∀ α : ℝ, R₀ < |α| →
        slObjective l₀ V (ρ n) (h n) (ϖ (tn n)) (un n) (iSeq n) 0 <
          slObjective l₀ V (ρ n) (h n) (ϖ (tn n)) (un n) (iSeq n) α := fun α hα ↦ by
      have hp_diff := abs_p1Interp_sub_le_of_gridLipschitz (hρ n) (hun_lip n)
        (charFoot (ρ n) (h n) (iSeq n) α) (xn n)
      rw [p1Interp_gridX (hρ n), charFoot_apply, add_sub_cancel_left, abs_mul,
        abs_of_pos (hh n)] at hp_diff
      have hq := hLeg.1.quadratic_lower_bound α
      have hd0 : -(|deriv l₀ 0| * |α|) ≤ deriv l₀ 0 * α := by
        simpa only [abs_mul] using neg_abs_le (deriv l₀ 0 * α)
      have hw0 : -(Cϖ * |α|) ≤ ϖ (tn n) * α := by
        have h1 : -(|ϖ (tn n)| * |α|) ≤ ϖ (tn n) * α := by
          simpa only [abs_mul] using neg_abs_le (ϖ (tn n) * α)
        nlinarith [hCϖ n, abs_nonneg α]
      have hl_lb : l₀ 0 + (κ / 2) * |α| ^ 2 - (|deriv l₀ 0| + Cϖ) * |α| ≤
          l₀ α + ϖ (tn n) * α := by rw [sq_abs]; linarith
      have h1 : (2 * Blin + 2) / κ < |α| := lt_of_le_of_lt (le_max_left _ _) hα
      have h2 : 2 * Blin + 2 < κ * |α| := by linarith [(div_lt_iff₀ hκ).mp h1]
      have hpos_quad : 0 < (κ / 2) * |α| ^ 2 - Blin * |α| := by
        have habs_pos : 0 < |α| := hR₀_pos.trans hα
        nlinarith
      have hpos_h : 0 < h n * ((κ / 2) * |α| ^ 2 - Blin * |α|) := mul_pos (hh n) hpos_quad
      have hp_lo := (abs_le.mp hp_diff).1
      have hmul := mul_le_mul_of_nonneg_left (add_le_add_right hl_lb (V (xn n))) (hh n).le
      rw [slObjective_zero (hρ n), slObjective_apply, charFoot_apply]
      dsimp only [un, xn, Blin] at hp_lo hpos_h ⊢
      linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-R₀) R₀ := ⟨by linarith, by linarith⟩
    have hbdd_all := (slStepOp_bddBelow_and_nonempty_of_gridLipschitz (V := V) (ϖk := ϖ (tn n))
      hLeg.1 (hρ n) (hh n) (hun_lip n) (iSeq n)).1
    have hbdd_K : BddBelow (slObjective l₀ V (ρ n) (h n) (ϖ (tn n)) (un n) (iSeq n) ''
        Set.Icc (-R₀) R₀) := hbdd_all.mono (Set.image_subset_range _ _)
    have hstep_eq : slStepOp l₀ V (ρ n) (h n) (ϖ (tn n)) (un n) (iSeq n) =
        sInf (slObjective l₀ V (ρ n) (h n) (ϖ (tn n)) (un n) (iSeq n) '' Set.Icc (-R₀) R₀) := by
      rw [slStepOp_apply]
      refine le_antisymm (le_csInf ((Set.nonempty_Icc.mpr (by linarith)).image _)
        fun _ ⟨α, _, hα⟩ ↦ hα ▸ csInf_le hbdd_all ⟨α, rfl⟩) ?_
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨α, rfl⟩
      rcases le_or_gt |α| R₀ with hle | hgt
      · exact csInf_le hbdd_K ⟨α, abs_le.mp hle, rfl⟩
      · exact (csInf_le hbdd_K ⟨0, h0_mem, rfl⟩).trans (hcoerc α hgt).le
    have hΦ_inf : sInf (Φ n '' Set.Icc (-R₀) R₀) =
        (slStepOp l₀ V (ρ n) (h n) (ϖ (tn n)) (un n) (iSeq n) - f (xn n, tn n)) / h n := by
      rw [hstep_eq]
      refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt
        ((Set.nonempty_Icc.mpr (by linarith)).image _) ?_ ?_
      · rintro _ ⟨α, hα, rfl⟩
        exact div_le_div_of_nonneg_right
          (sub_le_sub_right (csInf_le hbdd_K ⟨α, hα, rfl⟩) _) (hh n).le
      · intro w hw
        have hlt' : sInf (slObjective l₀ V (ρ n) (h n) (ϖ (tn n)) (un n) (iSeq n) ''
            Set.Icc (-R₀) R₀) < f (xn n, tn n) + w * h n := by
          have := (div_lt_iff₀ (hh n)).mp hw; linarith
        obtain ⟨_, ⟨α, hα, rfl⟩, hα_lt⟩ := exists_lt_of_csInf_lt
          ((Set.nonempty_Icc.mpr (by linarith)).image _) hlt'
        exact ⟨_, ⟨α, hα, rfl⟩, (div_lt_iff₀ (hh n)).mpr (by linarith)⟩
    rw [hΦ_inf]; ring
  have hcont_lim : -sInf (Φ₀ '' Set.Icc (-R₀) R₀) =
      -deriv (fun s ↦ f (x, s)) t + H x (ϖ t + deriv (fun y ↦ f (y, t)) x) := by
    rw [(h_dt x t).deriv, (h_dx x t).deriv]
    have hα_mem : αStar ∈ Set.Icc (-R₀) R₀ :=
      abs_le.mp ((lt_add_one |αStar|).le.trans (le_max_right _ _))
    have hΦ₀_eq : sInf (Φ₀ '' Set.Icc (-R₀) R₀) = ft (x, t) - H x (ϖ t + fx (x, t)) := by
      refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨Φ₀ αStar, αStar, hα_mem, rfl⟩ ?_ ?_
      · rintro _ ⟨α, _, rfl⟩
        have hfy := hLeg.fenchel_young_le x (ϖ t + fx (x, t)) α
        dsimp only [Φ₀]; linarith
      · intro w hw
        refine ⟨Φ₀ αStar, ⟨αStar, hα_mem, rfl⟩, ?_⟩
        have happ := hLeg.apply_eq x (ϖ t + fx (x, t))
        dsimp only [Φ₀, αStar] at happ ⊢; linarith
    rw [hΦ₀_eq]; ring
  set Rbox : ℝ := Bx + Bh * R₀ + Bρ + 1
  obtain ⟨M2, hM2_raw⟩ := (isCompact_Icc (a := -Rbox) (b := Rbox) |>.prod
    (isCompact_Icc (a := -Bt') (b := Bt'))).exists_bound_of_continuousOn hfxx_cont.continuousOn
  set M2' : ℝ := max M2 0
  have hM2'0 : 0 ≤ M2' := le_max_right _ _
  have hM2_bound : ∀ y ∈ Set.Icc (-Rbox) Rbox, ∀ s ∈ Set.Icc (-Bt') Bt',
      |deriv (deriv (fun z ↦ f (z, s))) y| ≤ M2' := fun y hy s hs ↦ by
    rw [h_dxx y s]
    exact le_trans (by simpa only [Real.norm_eq_abs] using hM2_raw (y, s) ⟨hy, hs⟩)
      (le_max_left _ _)
  have hunif : ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ α ∈ Set.Icc (-R₀) R₀, |Φ n α - Φ₀ α| < ε := by
    intro ε hε
    have hε3 : 0 < ε / 3 := by linarith
    have hε6 : 0 < ε / 6 := by linarith
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hft_cont.continuousAt (x := (x, t)))
      (ε / 6) hε6
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hfx_cont.continuousAt (x := (x, t)))
      (ε / (6 * R₀)) (div_pos hε (mul_pos (by norm_num) hR₀_pos))
    set δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    have hev_x : ∀ᶠ n in Filter.atTop, |xn n - x| < δ / 2 := by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hx (δ / 2) (half_pos hδ_pos)
    have hev_hx : ∀ᶠ n in Filter.atTop, h n * R₀ < δ / 2 := by
      simpa only [zero_mul, Real.dist_eq, sub_zero, abs_of_pos (mul_pos (hh _) hR₀_pos)] using
        Metric.tendsto_nhds.mp (hh0.mul_const R₀) (δ / 2) (half_pos hδ_pos)
    have hev_t : ∀ᶠ n in Filter.atTop, |tn n - t| < δ / 2 := by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp ht (δ / 2) (half_pos hδ_pos)
    have hev_ht : ∀ᶠ n in Filter.atTop, h n < δ / 2 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos (hh _)] using
        Metric.tendsto_nhds.mp hh0 (δ / 2) (half_pos hδ_pos)
    have hev_lag : ∀ᶠ n in Filter.atTop,
        |V (xn n) - V x| + |ϖ (tn n) - ϖ t| * R₀ < ε / 3 := by
      have hlim : Filter.Tendsto (fun n ↦ |V (xn n) - V x| + |ϖ (tn n) - ϖ t| * R₀)
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun n ↦ |V (xn n) - V x|) Filter.atTop (nhds 0) := by
          simpa using (hVn.sub_const (V x)).abs
        have h2 : Filter.Tendsto (fun n ↦ |ϖ (tn n) - ϖ t| * R₀) Filter.atTop (nhds 0) := by
          simpa using ((hϖn.sub_const (ϖ t)).abs).mul_const R₀
        simpa using h1.add h2
      exact (tendsto_order.mp hlim).2 (ε / 3) hε3
    have hev_interp : ∀ᶠ n in Filter.atTop,
        (1 / 4 : ℝ) * M2' * ((ρ n) ^ 2 / h n) < ε / 3 := by
      have hlim : Filter.Tendsto (fun n ↦ (1 / 4 : ℝ) * M2' * ((ρ n) ^ 2 / h n))
          Filter.atTop (nhds 0) := by
        simpa using hratio.const_mul ((1 / 4 : ℝ) * M2')
      exact (tendsto_order.mp hlim).2 (ε / 3) hε3
    filter_upwards [hev_x, hev_hx, hev_t, hev_ht, hev_lag, hev_interp] with
      n hnx hnhx hnt hnht hnlag hnint α hα
    have hα_abs : |α| ≤ R₀ := abs_le.mpr hα
    set y : ℝ := charFoot (ρ n) (h n) (iSeq n) α
    have hy_abs : |y| ≤ Bx + Bh * R₀ := by
      rw [show y = xn n + h n * α from rfl]
      calc |xn n + h n * α| ≤ |xn n| + |h n| * |α| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ Bx + Bh * R₀ := add_le_add (hBx n) (mul_le_mul (hBh n) hα_abs (abs_nonneg _) hBh0)
    have hρn_le : ρ n ≤ Bρ := (le_abs_self _).trans (hBρ n)
    have hcell_sub : Set.Icc (gridX (ρ n) ⌊y / ρ n⌋) (gridX (ρ n) (⌊y / ρ n⌋ + 1)) ⊆
        Set.Icc (-Rbox) Rbox := fun z hz ↦ by
      have hlo_y : gridX (ρ n) ⌊y / ρ n⌋ ≤ y := (le_div_iff₀ (hρ n)).mp (Int.floor_le _)
      have hhi_y : y < gridX (ρ n) ⌊y / ρ n⌋ + ρ n := by
        simpa only [gridX_apply, add_mul, one_mul] using
          (div_lt_iff₀ (hρ n)).mp (Int.lt_floor_add_one _)
      have hstep : gridX (ρ n) (⌊y / ρ n⌋ + 1) = gridX (ρ n) ⌊y / ρ n⌋ + ρ n := by
        simp only [gridX_apply, Int.cast_add, Int.cast_one]; ring
      rw [hstep] at hz
      have hy_lu := abs_le.mp hy_abs
      dsimp only [Rbox]; constructor <;> linarith [hz.1, hz.2]
    have hf1_slice : Differentiable ℝ (fun z ↦ f (z, tn' n)) := fun z ↦ (h_dx z _).differentiableAt
    have hf2_slice : Differentiable ℝ (deriv fun z ↦ f (z, tn' n)) := by
      rw [show deriv (fun z ↦ f (z, tn' n)) = fun z ↦ fx (z, tn' n) from
        funext fun z ↦ (h_dx z _).deriv]
      exact hfx_step.1.comp (differentiable_id.prodMk (differentiable_const (tn' n)))
    have hint_err : |(p1Interp (ρ n) (un n) y - f (y, tn' n)) / h n| < ε / 3 := by
      rw [abs_div, abs_of_pos (hh n)]
      have hc2 := abs_p1Interp_sub_le_c2_cell (hρ n) hM2'0 hf1_slice hf2_slice y fun z hz ↦
        hM2_bound z (hcell_sub hz) (tn' n) (abs_le.mp (hBt' n))
      calc |p1Interp (ρ n) (un n) y - f (y, tn' n)| / h n
          ≤ ((1 / 4 : ℝ) * M2' * (ρ n) ^ 2) / h n :=
            div_le_div_of_nonneg_right hc2 (hh n).le
        _ = (1 / 4 : ℝ) * M2' * ((ρ n) ^ 2 / h n) := by ring
        _ < ε / 3 := hnint
    let γ : ℝ → ℝ := fun θ ↦ f (xn n + θ * (h n * α), tn n + θ * h n)
    have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ
        (h n * (ft (xn n + θ * (h n * α), tn n + θ * h n) +
          fx (xn n + θ * (h n * α), tn n + θ * h n) * α)) θ := fun θ ↦ by
      set pθ : ℝ × ℝ := (xn n + θ * (h n * α), tn n + θ * h n)
      have hc1 : HasDerivAt (fun s : ℝ ↦ xn n + s * (h n * α)) (h n * α) θ :=
        (((hasDerivAt_id' θ).mul_const (h n * α)).const_add (xn n)).congr_deriv (by ring)
      have hc2 : HasDerivAt (fun s : ℝ ↦ tn n + s * h n) (h n) θ :=
        (((hasDerivAt_id' θ).mul_const (h n)).const_add (tn n)).congr_deriv (by ring)
      have hcomp := (hf_diff pθ).hasFDerivAt.comp_hasDerivAt θ (hc1.prodMk hc2)
      have hlin_eq : (fderiv ℝ f pθ) (h n * α, h n) =
          h n * (ft pθ + fx pθ * α) := by
        have hv : ((h n * α, h n) : ℝ × ℝ) = (h n * α) • (1, 0) + (h n) • (0, 1) := by ext <;> simp
        rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        dsimp only [fx, ft]; ring
      exact hcomp.congr_deriv hlin_eq
    obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope γ _ zero_lt_one
      (fun s _ ↦ (hγ_deriv s).continuousAt.continuousWithinAt) fun s _ ↦ hγ_deriv s
    have hquot_eq : (f (y, tn' n) - f (xn n, tn n)) / h n =
        ft (xn n + θ * (h n * α), tn n + θ * h n) +
          fx (xn n + θ * (h n * α), tn n + θ * h n) * α := by
      have hγ1 : γ 1 = f (y, tn' n) := by
        dsimp only [γ, y, charFoot_apply, xn]
        rw [one_mul, one_mul, ← htn'_eq]
      have hγ0 : γ 0 = f (xn n, tn n) := by simp [γ]
      rw [hγ1, hγ0, sub_zero, div_one] at hslope
      have hne := (hh n).ne'; rw [← hslope]; field_simp
    set pθ : ℝ × ℝ := (xn n + θ * (h n * α), tn n + θ * h n)
    have hpθ_dist : dist pθ (x, t) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      have hdx_θ : |θ * (h n * α)| ≤ h n * R₀ := by
        rw [abs_mul, abs_mul, abs_of_pos hθ.1, abs_of_pos (hh n)]
        have hmul1 : θ * (h n * |α|) ≤ 1 * (h n * R₀) :=
          mul_le_mul hθ.2.le (mul_le_mul_of_nonneg_left hα_abs (hh n).le)
            (mul_nonneg (hh n).le (abs_nonneg _)) zero_le_one
        linarith
      have hdt_θ : |θ * h n| ≤ h n := by
        rw [abs_mul, abs_of_pos hθ.1, abs_of_pos (hh n)]
        exact mul_le_of_le_one_left (hh n).le hθ.2.le
      constructor
      · have htri := abs_add_le (xn n - x) (θ * (h n * α))
        rw [show xn n + θ * (h n * α) - x = (xn n - x) + θ * (h n * α) by ring]
        linarith
      · have htri := abs_add_le (tn n - t) (θ * h n)
        rw [show tn n + θ * h n - t = (tn n - t) + θ * h n by ring]
        linarith
    have hft_err : |ft pθ - ft (x, t)| < ε / 6 := by
      simpa only [Real.dist_eq] using hδ₁ (hpθ_dist.trans_le (min_le_left _ _))
    have hfx_err : |fx pθ - fx (x, t)| * |α| < ε / 6 := by
      have h1 : |fx pθ - fx (x, t)| < ε / (6 * R₀) := by
        simpa only [Real.dist_eq] using hδ₂ (hpθ_dist.trans_le (min_le_right _ _))
      calc |fx pθ - fx (x, t)| * |α|
          ≤ |fx pθ - fx (x, t)| * R₀ := mul_le_mul_of_nonneg_left hα_abs (abs_nonneg _)
        _ < (ε / (6 * R₀)) * R₀ := mul_lt_mul_of_pos_right h1 hR₀_pos
        _ = ε / 6 := by have hne := hR₀_pos.ne'; field_simp
    have hdiff_split : Φ n α - Φ₀ α =
        (p1Interp (ρ n) (un n) y - f (y, tn' n)) / h n +
          ((ft pθ - ft (x, t)) + (fx pθ - fx (x, t)) * α) +
          ((V (xn n) - V x) + (ϖ (tn n) - ϖ t) * α) := by
      dsimp only [Φ, Φ₀]
      rw [slObjective_apply, show charFoot (ρ n) (h n) (iSeq n) α = y from rfl]
      have hne := (hh n).ne'
      have hq := hquot_eq; dsimp only [pθ] at hq
      calc (p1Interp (ρ n) (un n) y + h n * (l₀ α + V (xn n) + ϖ (tn n) * α) - f (xn n, tn n)) /
              h n - (ft (x, t) + fx (x, t) * α + (l₀ α + V x + ϖ t * α))
          = (p1Interp (ρ n) (un n) y - f (y, tn' n)) / h n +
              (f (y, tn' n) - f (xn n, tn n)) / h n +
              (l₀ α + V (xn n) + ϖ (tn n) * α) -
              (ft (x, t) + fx (x, t) * α + (l₀ α + V x + ϖ t * α)) := by field_simp; ring
        _ = (p1Interp (ρ n) (un n) y - f (y, tn' n)) / h n +
              ((ft pθ - ft (x, t)) + (fx pθ - fx (x, t)) * α) +
              ((V (xn n) - V x) + (ϖ (tn n) - ϖ t) * α) := by rw [hq]; dsimp only [pθ]; ring
    have hlag_α : |(V (xn n) - V x) + (ϖ (tn n) - ϖ t) * α| < ε / 3 := by
      have htri := abs_add_le (V (xn n) - V x) ((ϖ (tn n) - ϖ t) * α)
      rw [abs_mul] at htri
      have hm := mul_le_mul_of_nonneg_left hα_abs (abs_nonneg (ϖ (tn n) - ϖ t))
      linarith
    have hderiv_α : |(ft pθ - ft (x, t)) + (fx pθ - fx (x, t)) * α| < ε / 3 := by
      have htri := abs_add_le (ft pθ - ft (x, t)) ((fx pθ - fx (x, t)) * α)
      rw [abs_mul] at htri
      linarith
    have htri1 := abs_add_le ((p1Interp (ρ n) (un n) y - f (y, tn' n)) / h n +
      ((ft pθ - ft (x, t)) + (fx pθ - fx (x, t)) * α))
      ((V (xn n) - V x) + (ϖ (tn n) - ϖ t) * α)
    have htri2 := abs_add_le ((p1Interp (ρ n) (un n) y - f (y, tn' n)) / h n)
      ((ft pθ - ft (x, t)) + (fx pθ - fx (x, t)) * α)
    rw [hdiff_split]
    linarith
  have hΦ_cont : ∀ n, ContinuousOn (Φ n) (Set.Icc (-R₀) R₀) := fun n ↦
    (((continuous_slObjective hLeg.1.continuous (hρ n) V (h n) (ϖ (tn n)) (un n) (iSeq n)).sub
      continuous_const).div_const (h n)).continuousOn
  have hΦ₀_cont : ContinuousOn Φ₀ (Set.Icc (-R₀) R₀) := by
    have hc : Continuous Φ₀ :=
      (continuous_const.add (continuous_const.mul continuous_id)).add
        ((hLeg.1.continuous.add continuous_const).add (continuous_const.mul continuous_id))
    exact hc.continuousOn
  rw [funext hdisc_eq, ← hcont_lim]
  exact (tendsto_csInf_Icc_of_uniform (by linarith) hΦ_cont hΦ₀_cont hunif).neg

/-- Corollary of `tendsto_slStepOp_consistency` directly under `HasLipschitzConvexData`
`V uBar Lv Lu`. -/
theorem tendsto_slStepOp_consistency_of_lipschitzConvex {l₀ V uBar ϖ : ℝ → ℝ}
    {H : ℝ → ℝ → ℝ} {κ x t : ℝ} {Lv Lu : NNReal} {f : ℝ × ℝ → ℝ}
    {ρ h : ℕ → ℝ} {iSeq : ℕ → ℤ} {kSeq : ℕ → ℕ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hData : HasLipschitzConvexData V uBar Lv Lu) (hϖ : Continuous ϖ)
    (hf : ContDiff ℝ 2 f)
    (hf_lip : ∃ M ≥ 0, ∀ y s : ℝ, |deriv (fun z ↦ f (z, s)) y| ≤ M)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0))
    (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0))
    (hx : Filter.Tendsto (fun n ↦ gridX (ρ n) (iSeq n)) Filter.atTop (nhds x))
    (ht : Filter.Tendsto (fun n ↦ gridT (h n) (kSeq n)) Filter.atTop (nhds t)) :
    Filter.Tendsto
      (fun n ↦ (f (gridX (ρ n) (iSeq n), gridT (h n) (kSeq n)) -
        slStepOp l₀ V (ρ n) (h n) (ϖ (gridT (h n) (kSeq n)))
          (fun j ↦ f (gridX (ρ n) j, gridT (h n) (kSeq n + 1))) (iSeq n)) / h n)
      Filter.atTop
      (nhds (-deriv (fun s ↦ f (x, s)) t + H x (ϖ t + deriv (fun y ↦ f (y, t)) x))) :=
  tendsto_slStepOp_consistency hLeg hData.1.continuous hϖ hf hf_lip hρ hh hρ0 hh0 hratio hx ht

/-- Superlinear negative test-function counterexample: for quadratic trading cost `quadCost`,
`V = 0`, `ϖ = 0`, and smooth test function $f(x, t) = -x^4$, for every `0 < ρ`, `0 < h`, and
`i : ℤ`, the discrete Semi-Lagrangian objective is unbounded below (`¬ BddBelow`). -/
theorem not_bddBelow_slObjective_quartic_neg {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (i : ℤ) :
    (∀ M : ℝ, ∃ α : ℝ,
      slObjective quadCost (fun _ ↦ 0) ρ h 0 (fun j ↦ -(gridX ρ j) ^ 4) i α < M) ∧
      ¬ BddBelow
        (Set.range (slObjective quadCost (fun _ ↦ 0) ρ h 0 (fun j ↦ -(gridX ρ j) ^ 4) i)) := by
  have hunb : ∀ M : ℝ, ∃ α : ℝ,
      slObjective quadCost (fun _ ↦ 0) ρ h 0 (fun j ↦ -(gridX ρ j) ^ 4) i α < M := fun M ↦ by
    set R : ℝ := max 1 (max (1 / h + 1) (|M| + (gridX ρ i) ^ 2 / h + 1))
    set k : ℤ := ⌊R / ρ⌋ + 1
    set X : ℝ := gridX ρ k
    have hX_gt_R : R < X := by
      simpa only [X, k, gridX_apply, Int.cast_add, Int.cast_one] using
        (div_lt_iff₀ hρ).mp (Int.lt_floor_add_one (R / ρ))
    have hR_ge1 : 1 ≤ R := le_max_left _ _
    have hX_gt1 : 1 < X := lt_of_le_of_lt hR_ge1 hX_gt_R
    have hX_pos : 0 < X := zero_lt_one.trans hX_gt1
    set α : ℝ := (X - gridX ρ i) / h
    have hfoot : charFoot ρ h i α = gridX ρ k := by
      rw [charFoot_apply, mul_div_cancel₀ _ hh.ne']; simp [X]
    refine ⟨α, ?_⟩
    rw [slObjective_apply, hfoot, p1Interp_gridX hρ (fun j ↦ -(gridX ρ j) ^ 4) k, quadCost_apply]
    have hquad_le : h * ((1 / 2 : ℝ) * α ^ 2) ≤ X ^ 2 / h + (gridX ρ i) ^ 2 / h := by
      dsimp only [α]
      have hne := hh.ne'
      have hpos : 0 < 2 * h := by positivity
      rw [show h * ((1 / 2 : ℝ) * ((X - gridX ρ i) / h) ^ 2) =
        (X - gridX ρ i) ^ 2 / (2 * h) by field_simp,
        show X ^ 2 / h + (gridX ρ i) ^ 2 / h =
          (2 * X ^ 2 + 2 * (gridX ρ i) ^ 2) / (2 * h) by field_simp]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (X + gridX ρ i)]) hpos.le
    have hR_ge2 : 1 / h + 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have hR_ge3 : |M| + (gridX ρ i) ^ 2 / h + 1 ≤ R :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hX2_ge_X : X ≤ X ^ 2 := by nlinarith
    have h1 : 1 / h + 1 < X ^ 2 := lt_of_le_of_lt hR_ge2 (lt_of_lt_of_le hX_gt_R hX2_ge_X)
    have h2' : X ^ 2 * (1 / h + 1) < X ^ 2 * X ^ 2 :=
      mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hX_pos)
    have h2 : -X ^ 4 + X ^ 2 / h < -X ^ 2 := by rw [mul_add, mul_one_div] at h2'; linarith
    have hM_le : -|M| ≤ M := neg_abs_le M
    change -(X ^ 4) + h * ((1 / 2 : ℝ) * α ^ 2 + 0 + 0 * α) < M
    have hsimp : h * ((1 / 2 : ℝ) * α ^ 2 + 0 + 0 * α) = h * ((1 / 2 : ℝ) * α ^ 2) := by ring
    linarith
  refine ⟨hunb, ?_⟩
  rintro ⟨B, hB⟩
  obtain ⟨α, hα⟩ := hunb B
  linarith [hB ⟨α, rfl⟩]

/-- Complete consistency counterexample on genuine model carriers: `(quadCost, 0, 0)` satisfies
all standing convexity, Hamiltonian, second-derivative, and Lipschitz-convex assumptions, and
$f(x, t) = -x^4$ belongs to $C^2(\mathbb{R} \times \mathbb{R})$, yet along the valid refinement
$\rho_n = h_n = \frac{1}{n + 1} \to 0$ ($\rho_n^2 / h_n \to 0$, $x^n_{i_n} = 1$, $t^n_0 = 0$),
the continuous HJB residual at `(1, 0)` equals `8` whereas the discrete difference quotient equals
$-(n + 1) \to -\infty$ and fails to converge to `8`. -/
theorem slStepOp_quartic_neg_consistency_counterexample :
    let V0 : ℝ → ℝ := fun _ ↦ 0
    let H0 : ℝ → ℝ → ℝ := legendreHamiltonian quadCost V0
    let f : ℝ × ℝ → ℝ := fun p ↦ -p.1 ^ 4
    let ρ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let iSeq : ℕ → ℤ := fun n ↦ (n : ℤ) + 1
    IsLegendreMFGHamiltonian quadCost V0 H0 1 ∧
      HasHamiltonianDerivBounds H0 (1 / 2) 1 ∧
      HasBoundedSecondDerivatives V0 V0 bumpDensity (105 / 8) ∧
      HasLipschitzConvexData V0 V0 0 0 ∧
      ContDiff ℝ 2 f ∧
      Filter.Tendsto ρ Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / ρ n) Filter.atTop (nhds 0) ∧
      (∀ n : ℕ, gridX (ρ n) (iSeq n) = 1) ∧
      (-deriv (fun s ↦ f (1, s)) 0 + H0 1 (0 + deriv (fun y ↦ f (y, 0)) 1) = 8) ∧
      (∀ n : ℕ,
        (f (gridX (ρ n) (iSeq n), gridT (ρ n) 0) -
          slStepOp quadCost V0 (ρ n) (ρ n) 0
            (fun j ↦ f (gridX (ρ n) j, gridT (ρ n) 1)) (iSeq n)) / ρ n = -((n : ℝ) + 1)) ∧
      ¬ Filter.Tendsto
        (fun n ↦ (f (gridX (ρ n) (iSeq n), gridT (ρ n) 0) -
          slStepOp quadCost V0 (ρ n) (ρ n) 0
            (fun j ↦ f (gridX (ρ n) j, gridT (ρ n) 1)) (iSeq n)) / ρ n)
        Filter.atTop
        (nhds (-deriv (fun s ↦ f (1, s)) 0 + H0 1 (0 + deriv (fun y ↦ f (y, 0)) 1))) := by
  intro V0 H0 f ρ iSeq
  have hLeg : IsLegendreMFGHamiltonian quadCost V0 H0 1 :=
    ⟨isUniformlyConvexCost_quadCost, ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩, fun _ _ ↦ rfl⟩
  have hH0_eq : ∀ x : ℝ, H0 x = fun p : ℝ ↦ (1 / 2 : ℝ) * p ^ 2 := fun x ↦ by
    ext p
    rw [hLeg.apply_eq x p]
    have hd_quad : deriv quadCost (-p) = -p := by
      have hd : HasDerivAt quadCost ((1 / 2 : ℝ) * (2 * (-p) ^ 1)) (-p) := by
        rw [quadCost_def]; exact (hasDerivAt_pow 2 (-p)).const_mul (1 / 2 : ℝ)
      rw [hd.deriv]; ring
    have hinv : marginalCostInv quadCost (-p) = -p := by
      simpa [hd_quad] using isUniformlyConvexCost_quadCost.marginalCostInv_deriv (-p)
    rw [hinv, quadCost_apply]; dsimp only [V0]; ring
  have hHbounds : HasHamiltonianDerivBounds H0 (1 / 2) 1 := by
    refine ⟨by norm_num, zero_lt_one, fun x ↦ by rw [hH0_eq x]; fun_prop, fun x p ↦ ?_⟩
    rw [hH0_eq x]
    have hd1 : deriv (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2) = fun q : ℝ ↦ q := by
      ext q; rw [(((hasDerivAt_pow 2 q).const_mul (1 / 2 : ℝ))).deriv]; ring
    have hd2 : iteratedDeriv 2 (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2) = fun _ : ℝ ↦ (1 : ℝ) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
      ext q; exact deriv_id q
    have hd3 : iteratedDeriv 3 (fun q : ℝ ↦ (1 / 2 : ℝ) * q ^ 2) p = 0 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2, deriv_const]
    rw [hd2, hd3]; norm_num
  have hBdd2 : HasBoundedSecondDerivatives V0 V0 bumpDensity (105 / 8) := by
    refine ⟨contDiff_const, contDiff_const, contDiff_two_bumpDensity, by norm_num, fun x ↦ ?_⟩
    have hd0 : deriv V0 x = 0 := deriv_const x (0 : ℝ)
    have hd02 : iteratedDeriv 2 V0 x = 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      have hfn : deriv V0 = fun _ : ℝ ↦ (0 : ℝ) := funext fun y ↦ deriv_const y (0 : ℝ)
      rw [hfn, deriv_const]
    rw [hd0, hd02, abs_zero]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      abs_iteratedDeriv_two_bumpDensity_le x⟩
  have hLipConv : HasLipschitzConvexData V0 V0 0 0 :=
    ⟨LipschitzWith.const 0, convexOn_const 0 convex_univ,
      LipschitzWith.const 0, convexOn_const 0 convex_univ⟩
  have hf_c2 : ContDiff ℝ 2 f := (contDiff_fst.pow 4).neg
  have hρ_pos : ∀ n : ℕ, 0 < ρ n := fun n ↦ div_pos zero_lt_one (by positivity)
  have hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / ρ n) Filter.atTop (nhds 0) := by
    have heq : (fun n ↦ (ρ n) ^ 2 / ρ n) = ρ := funext fun n ↦ by
      rw [sq, mul_div_cancel_right₀ _ (hρ_pos n).ne']
    rwa [heq]
  have hxn : ∀ n : ℕ, gridX (ρ n) (iSeq n) = 1 := fun n ↦ by
    simp only [gridX_apply, iSeq, ρ, Int.cast_add, Int.cast_natCast, Int.cast_one]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hpde : -deriv (fun s ↦ f (1, s)) 0 + H0 1 (0 + deriv (fun y ↦ f (y, 0)) 1) = 8 := by
    have hdt0 : deriv (fun _ : ℝ ↦ f (1, 0)) 0 = 0 := deriv_const 0 _
    have hdx1 : deriv (fun y : ℝ ↦ -y ^ 4) 1 = -4 := by
      have hd : HasDerivAt (fun y : ℝ ↦ -y ^ 4) (-(4 * (1 : ℝ) ^ 3)) 1 :=
        (hasDerivAt_pow 4 (1 : ℝ)).neg
      rw [hd.deriv]; norm_num
    change -deriv (fun _ : ℝ ↦ f (1, 0)) 0 + H0 1 (0 + deriv (fun y ↦ -y ^ 4) 1) = 8
    rw [hdt0, hdx1, hH0_eq 1]; norm_num
  have hquot : ∀ n : ℕ,
      (f (gridX (ρ n) (iSeq n), gridT (ρ n) 0) -
        slStepOp quadCost V0 (ρ n) (ρ n) 0
          (fun j ↦ f (gridX (ρ n) j, gridT (ρ n) 1)) (iSeq n)) / ρ n = -((n : ℝ) + 1) := fun n ↦ by
    have hnot_bdd := (not_bddBelow_slObjective_quartic_neg (hρ_pos n) (hρ_pos n) (iSeq n)).2
    have hstep0 : slStepOp quadCost V0 (ρ n) (ρ n) 0
        (fun j ↦ f (gridX (ρ n) j, gridT (ρ n) 1)) (iSeq n) = 0 := by
      rw [slStepOp_apply]; exact Real.sInf_of_not_bddBelow hnot_bdd
    rw [hxn n, hstep0]
    dsimp only [f, ρ]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp; ring
  refine ⟨hLeg, hHbounds, hBdd2, hLipConv, hf_c2, hρ0, hratio, hxn, hpde, hquot, ?_⟩
  rw [hpde, funext hquot]
  intro hconv
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv 1 zero_lt_one
  have h0 := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at h0
  linarith [Nat.cast_nonneg (α := ℝ) N]

/-- Explicit non-degenerate witness inhabiting `IsDiscreteMFGSolution` on genuine carriers
(`quadCost`, `V = 0`, `uBar = 0`, `mBar = p1Basis 1 0`, `Q = 0`, `T = 1`, `ρ = 1`, `h = 1`,
`N = 1`). -/
theorem exists_isDiscreteMFGSolution_witness :
    ∃ (H : ℝ → ℝ → ℝ) (l₀ V uBar mBar Q : ℝ → ℝ) (m u α : ℕ → ℤ → ℝ) (ϖ : ℕ → ℝ),
      m 0 0 ≠ m 0 1 ∧
      IsDiscreteMFGSolution H l₀ V uBar mBar Q 1 1 1 1 m u α ϖ := by
  let V0 : ℝ → ℝ := fun _ ↦ 0
  let H0 : ℝ → ℝ → ℝ := legendreHamiltonian quadCost V0
  let mBar : ℝ → ℝ := p1Basis 1 0
  let m : ℕ → ℤ → ℝ := fun _ i ↦ if i = 0 then 1 else 0
  let u : ℕ → ℤ → ℝ := fun _ _ ↦ 0
  let α : ℕ → ℤ → ℝ := fun _ _ ↦ 0
  let ϖ : ℕ → ℝ := fun _ ↦ 0
  have hLeg : IsLegendreMFGHamiltonian quadCost V0 H0 1 :=
    ⟨isUniformlyConvexCost_quadCost, ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩, fun _ _ ↦ rfl⟩
  have hobj : ∀ i : ℤ, ∀ β : ℝ,
      slObjective quadCost V0 1 1 0 (fun _ ↦ 0) i β = (1 / 2 : ℝ) * β ^ 2 := fun i β ↦ by
    rw [slObjective_apply, show (fun _ : ℤ ↦ (0 : ℝ)) = 0 from rfl, p1Interp_zero, quadCost_apply]
    dsimp only [V0]; ring
  have hmin0 : ∀ i : ℤ, (0 : ℝ) ∈ slMinimizerSet quadCost V0 1 1 0 (fun _ ↦ 0) i := fun i ↦ by
    rw [mem_slMinimizerSet_iff]
    intro β; rw [hobj i 0, hobj i β]; norm_num; positivity
  have hstep0 : ∀ i : ℤ, slStepOp quadCost V0 1 1 0 (fun _ ↦ 0) i = 0 := fun i ↦ by
    have heq := (mem_slMinimizerSet_iff_eq_slStepOp.mp (hmin0 i)).2
    rw [hobj i 0] at heq; simpa using heq.symm
  refine ⟨H0, quadCost, V0, V0, mBar, V0, m, u, α, ϖ, by simp [m],
    zero_lt_one, zero_lt_one, Nat.zero_lt_one, by norm_num, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk i; interval_cases k; exact (hstep0 i).symm
  · intro k hk i; interval_cases k; exact hmin0 i
  · intro i; dsimp only [m, mBar]; rw [p1Basis_gridX zero_lt_one 0 i]; simp [eq_comm]
  · intro k hk i
    interval_cases k
    have hfun : (fun j : ℤ ↦ p1Basis 1 i (charFoot 1 1 j (α 0 j)) * m 0 j) =
        fun j : ℤ ↦ if j = 0 then p1Basis 1 i (gridX 1 0) else 0 := by
      ext j; dsimp only [α, m]; split_ifs with hj
      · subst hj; simp
      · simp
    rw [slTransportStep_apply, hfun]
    refine ⟨hasSum_ite_eq (0 : ℤ) (p1Basis 1 i (gridX 1 0)) |>.summable, ?_⟩
    rw [tsum_ite_eq, p1Basis_gridX zero_lt_one i 0]
  · intro k hk
    interval_cases k
    rw [isPriceUpdateStep_self_iff hLeg]
    dsimp only [α, V0]
    simp

end Papers.arxiv_2403_02785
