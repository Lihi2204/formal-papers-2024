module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Christos H. Papadimitriou, Georgios Piliouras, Bary S. R. Pradelski, "No-regret learning in
   harmonic games: Extrapolation in the face of conflicting interests", arXiv:2412.20203 (v1),
   https://arxiv.org/abs/2412.20203. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20203.Defs
public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.Analysis.Convex.DirectionalDerivative
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Analysis.Convex.Conjugate
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Strong

/-!
# Strongly Convex Regularizers, Mirror Maps, and Fenchel Couplings (`arXiv:2412.20203v1`)

This module formalizes Appendix A (`Appendix/App-Mirror.tex`) of Legacci, Mertikopoulos,
Papadimitriou, Piliouras, and Pradelski (2024), *"No-regret learning in harmonic games:
Extrapolation in the face of conflicting interests"* (`arXiv:2412.20203v1`), on an arbitrary
finite-dimensional real inner product space `E` and closed convex nonempty subset `X : Set E`.

## Main declarations

- **Finite-dimensional dual-norm coercivity**: `exists_dualNorm_bound_finiteDim`,
  `exists_primalNorm_coercive`.
- **Regularizer primitives**: `regExt`, `regSubdiff`, `regSubdiffDom`, `IsRegularizer`,
  `conjReg`, `mirrorMap`, `fenchCoupling`, `polarCone`.
- **Mirror map properties** (`prop:mirror`, `eq:hinv`, `eq:Danskin`, `eq:QLips`, `eq:hdir`,
  `eq:pcone`, `eq:subsel-var`, `eq:subsel-cone`):
  `mirrorMap_eq_iff_mem_regSubdiff`, `range_mirrorMap_eq_dom_regSubdiff`,
  `intrinsicInterior_subset_range_mirrorMap`, `hasGradientAt_conjReg`, `mirrorMap_inner_ge`,
  `mirrorMap_lipschitz`, `rightDirDerivOn_ge_of_eq_mirrorMap`,
  `inner_subsel_ge_of_eq_mirrorMap`, `regSubdiff_eq_add_polarCone`.
- **Fenchel coupling properties** (`prop:Fench`, `eq:Fenchi-max`):
  `fenchCoupling_nonneg`, `fenchCoupling_eq_zero_iff`, `fenchCoupling_ge_sq`,
  `fenchCoupling_eq_sSup`.
- **Three-point, one-step, two-step, and selection lemmas**:
  `fenchCoupling_three_point` (`lem:3point`), `fenchCoupling_update_eq` (`eq:onestep1`),
  `fenchCoupling_update_le` (repaired `eq:onestep2`), `lem_onestep_literal_false`,
  `lem_onestep_coeff_false`, `fenchCoupling_twostep_eq_one`, `fenchCoupling_twostep_eq_two`,
  `fenchCoupling_twostep_le` (`lem:twostep`), `inner_sub_le_subsel_sub` (`lem:subsel-var-new`).

## Source correspondence

- `Appendix/App-Mirror.tex:24-102` (`eq:domfun`–`eq:Fench`), `Body/Dynamics.tex:61` (`eq:mirrori`),
  `Body/Algorithms.tex:307` (`eq:Fenchi-max`): `regExt`, `regSubdiff`, `regSubdiffDom`,
  `IsRegularizer`, `conjReg`, `mirrorMap`, `fenchCoupling`, `fenchCoupling_eq_sSup`.
- `Appendix/App-Mirror.tex:113-262` (`prop:mirror` (a)–(e), `eq:hinv`, `eq:Danskin`, `eq:QLips`,
  `eq:hdir`, `eq:pcone`, `eq:subsel-var`, `eq:subsel-cone`): `mirrorMap_eq_iff_mem_regSubdiff`,
  `range_mirrorMap_eq_dom_regSubdiff`, `intrinsicInterior_subset_range_mirrorMap`,
  `hasGradientAt_conjReg`, `mirrorMap_lipschitz`, `rightDirDerivOn_ge_of_eq_mirrorMap`,
  `polarCone`, `inner_subsel_ge_of_eq_mirrorMap`, `regSubdiff_eq_add_polarCone`.
- `Appendix/App-Mirror.tex:266-345` (`prop:Fench` (a)–(b)): `fenchCoupling_nonneg`,
  `fenchCoupling_eq_zero_iff`, `fenchCoupling_ge_sq`.
- `Appendix/App-Mirror.tex:372-420` (`lem:3point`, `eq:3point`): `fenchCoupling_three_point`.
- `Appendix/App-Mirror.tex:425-473` (`lem:onestep`, `eq:onestep1`–`eq:onestep2`):
  `fenchCoupling_update_eq`, `fenchCoupling_update_le`, `lem_onestep_literal_false`,
  `lem_onestep_coeff_false`.
- `Appendix/App-Mirror.tex:476-534` (`lem:twostep`, `eq:twostep1`–`eq:twostep3`):
  `fenchCoupling_twostep_eq_one`, `fenchCoupling_twostep_eq_two`, `fenchCoupling_twostep_le`.
- `Appendix/App-Mirror.tex:541-561` (`lem:subsel-var-new`, `eq:subsel-var-new`):
  `inner_sub_le_subsel_sub`.

## Formalization Notes

- `Appendix/App-Mirror.tex:438-440` (`eq:onestep2` in `lem:onestep`): the printed bound
  `F(p, x) + ⟪w, x - p⟫ + (1/2) K ‖w‖_*^2` has two typographical errors relative to the proof
  at lines 458-471 (`F(p, x)` instead of `F(p, y)`, and `K` in the numerator instead of `1/K`).
  Both the literal printed inequality (`lem_onestep_literal_false`) and the partially corrected
  version keeping `(1/2) K ‖w‖_*^2` (`lem_onestep_coeff_false`) fail on 1D quadratic
  regularizers; `fenchCoupling_update_le` proves the repaired bound
  `F(p, y) + ⟪w, x - p⟫ + (1 / (2 * K)) * ‖w‖_*^2`.
- `Appendix/App-Mirror.tex:173` (`eq:subsel-var`): the domain text reads `for all x ∈ dom ∂h and
  all x ∈ C`, meaning `x = Q(y) ∈ dom ∂h` and `x' ∈ C`; `inner_subsel_ge_of_eq_mirrorMap`
  formalizes the intended statement and fills a boundary gap in the paper's segment proof via
  interior approximation from `intrinsicInterior ℝ X`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace RealInnerProductSpace Gradient

namespace Papers.arxiv_2412_20203

section DualNormCoercivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma isDualNormPair_subadditive_right {p q : E → ℝ} (hd : TauCeti.IsDualNormPair p q)
    (u w : E) : q (u + w) ≤ q u + q w := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  have hpos : 0 < c - (q u + q w) := by linarith
  obtain ⟨x, hx, hlin⟩ := hd.exists_dual_right (u + w) hpos
  have hxu : ⟪x, u⟫_ℝ ≤ q u :=
    (hd.inner_le x u).trans (by simpa using mul_le_mul_of_nonneg_right hx (hd.nonneg_right u))
  have hxw : ⟪x, w⟫_ℝ ≤ q w :=
    (hd.inner_le x w).trans (by simpa using mul_le_mul_of_nonneg_right hx (hd.nonneg_right w))
  rw [inner_add_right] at hlin
  linarith

/-- In a finite-dimensional real inner product space `E`, `dualNorm` of any
`TauCeti.IsDualNormPair primalNorm dualNorm` is bounded above by `D * ‖·‖` with `D > 0`. -/
theorem exists_dualNorm_bound_finiteDim [FiniteDimensional ℝ E] {primalNorm dualNorm : E → ℝ}
    (hd : TauCeti.IsDualNormPair primalNorm dualNorm) :
    ∃ D : ℝ, 0 < D ∧ ∀ v : E, dualNorm v ≤ D * ‖v‖ := by
  let b := stdOrthonormalBasis ℝ E
  let D : ℝ := (∑ i : Fin (Module.finrank ℝ E), dualNorm (b i)) + 1
  have hDpos : 0 < D := by
    have hs : 0 ≤ ∑ i : Fin (Module.finrank ℝ E), dualNorm (b i) :=
      Finset.sum_nonneg fun i _ ↦ hd.nonneg_right (b i)
    linarith
  refine ⟨D, hDpos, fun v ↦ ?_⟩
  have hsubadd : ∀ s : Finset (Fin (Module.finrank ℝ E)),
      dualNorm (∑ i ∈ s, ⟪b i, v⟫_ℝ • b i) ≤ ∑ i ∈ s, dualNorm (⟪b i, v⟫_ℝ • b i) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp [hd.map_zero_right]
    | @insert i s his ih =>
      rw [Finset.sum_insert his, Finset.sum_insert his]
      exact (isDualNormPair_subadditive_right hd _ _).trans (add_le_add_right ih _)
  have hcoord : ∀ i, |⟪b i, v⟫_ℝ| ≤ ‖v‖ := fun i ↦ by
    have hle := abs_real_inner_le_norm (b i) v
    rwa [b.orthonormal.1 i, one_mul] at hle
  calc
    dualNorm v
      = dualNorm (∑ i : Fin (Module.finrank ℝ E), ⟪b i, v⟫_ℝ • b i) := by rw [b.sum_repr' v]
    _ ≤ ∑ i : Fin (Module.finrank ℝ E), dualNorm (⟪b i, v⟫_ℝ • b i) := hsubadd Finset.univ
    _ = ∑ i : Fin (Module.finrank ℝ E), |⟪b i, v⟫_ℝ| * dualNorm (b i) :=
        Finset.sum_congr rfl fun i _ ↦ hd.smul_right _ _
    _ ≤ ∑ i : Fin (Module.finrank ℝ E), ‖v‖ * dualNorm (b i) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hcoord i) (hd.nonneg_right (b i))
    _ = (∑ i : Fin (Module.finrank ℝ E), dualNorm (b i)) * ‖v‖ := by
        rw [← Finset.mul_sum, mul_comm]
    _ ≤ D * ‖v‖ := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (norm_nonneg v)

/-- In a finite-dimensional real inner product space `E`, `primalNorm` of any
`TauCeti.IsDualNormPair primalNorm dualNorm` is coercive relative to `‖·‖`:
there exists `c > 0` such that `c * ‖v‖ ≤ primalNorm v` for all `v : E`. -/
theorem exists_primalNorm_coercive [FiniteDimensional ℝ E] {primalNorm dualNorm : E → ℝ}
    (hd : TauCeti.IsDualNormPair primalNorm dualNorm) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : E, c * ‖v‖ ≤ primalNorm v := by
  obtain ⟨D, hDpos, hD⟩ := exists_dualNorm_bound_finiteDim hd
  refine ⟨1 / D, div_pos one_pos hDpos, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx, hd.map_zero_left]
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let v : E := (D * ‖x‖)⁻¹ • x
    have hv : dualNorm v ≤ 1 := by
      calc
        dualNorm v ≤ D * ‖v‖ := hD v
        _ = D * ((D * ‖x‖)⁻¹ * ‖x‖) := by
            rw [norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (inv_nonneg.mpr (mul_nonneg hDpos.le hnx.le))]
        _ = 1 := by field_simp [hDpos.ne', hnx.ne']
    have hin : (1 / D) * ‖x‖ = ⟪x, v⟫_ℝ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hDpos.ne', hnx.ne']
    calc
      (1 / D) * ‖x‖ = ⟪x, v⟫_ℝ := hin
      _ ≤ primalNorm x * dualNorm v := hd.inner_le x v
      _ ≤ primalNorm x * 1 := mul_le_mul_of_nonneg_left hv (hd.nonneg_left x)
      _ = primalNorm x := mul_one _

end DualNormCoercivity

section Definitions

variable {E : Type*}

/-- Extended-real extension $\bar{h} : E \to \mathbb{R} \cup \{\infty\}$ of `h : E → ℝ` on
`X : Set E`, equal to `h x` on `X` and `⊤` off `X` (`Appendix/App-Mirror.tex:43`). -/
@[expose] def regExt (h : E → ℝ) (X : Set E) : E → EReal :=
  fun x ↦ @ite _ (x ∈ X) (Classical.propDecidable _) (h x : EReal) ⊤

/-- Unfolding formula for `regExt`. -/
theorem regExt_def (h : E → ℝ) (X : Set E) :
    regExt h X = fun x ↦ @ite _ (x ∈ X) (Classical.propDecidable _) (h x : EReal) ⊤ :=
  rfl

/-- Evaluation of `regExt h X` on `X`. -/
@[simp]
theorem regExt_apply_mem (h : E → ℝ) {X : Set E} {x : E} (hx : x ∈ X) :
    regExt h X x = (h x : EReal) := by
  simp [regExt, hx]

/-- Evaluation of `regExt h X` off `X`. -/
@[simp]
theorem regExt_apply_notMem (h : E → ℝ) {X : Set E} {x : E} (hx : x ∉ X) :
    regExt h X x = ⊤ := by
  simp [regExt, hx]

/-- `regExt h X` never takes the value `⊥`. -/
theorem regExt_ne_bot (h : E → ℝ) (X : Set E) (x : E) : regExt h X x ≠ ⊥ := by
  by_cases hx : x ∈ X <;> simp [hx]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subdifferential $\partial h(x)$ of `regExt h X` at `x` with respect to `innerₗ E`
(`eq:subdiff`, `Appendix/App-Mirror.tex:33`). -/
@[expose] def regSubdiff (h : E → ℝ) (X : Set E) (x : E) : Set E :=
  TauCeti.subdifferential (innerₗ E) (regExt h X) x

/-- Unfolding formula for `regSubdiff`. -/
theorem regSubdiff_def (h : E → ℝ) (X : Set E) (x : E) :
    regSubdiff h X x = TauCeti.subdifferential (innerₗ E) (regExt h X) x :=
  rfl

/-- Subgradient membership at `x ∈ X`: `y ∈ regSubdiff h X x` iff
`h x + ⟪y, x' - x⟫_ℝ ≤ h x'` for all `x' ∈ X`. -/
theorem mem_regSubdiff_iff (h : E → ℝ) {X : Set E} {x y : E} (hx : x ∈ X) :
    y ∈ regSubdiff h X x ↔ ∀ x' ∈ X, h x + ⟪y, x' - x⟫_ℝ ≤ h x' := by
  classical
  have hite : regExt h X = fun z ↦ if z ∈ X then (h z : EReal) else ⊤ := by
    ext z; by_cases hz : z ∈ X <;> simp [hz]
  rw [regSubdiff_def, hite, TauCeti.mem_subdifferential_ite_iff (innerₗ E) hx]
  exact forall₂_congr fun x' _ ↦ by rw [innerₗ_apply_apply, real_inner_comm]

/-- If `y ∈ regSubdiff h X x`, then `x ∈ X`. -/
theorem mem_of_mem_regSubdiff {h : E → ℝ} {X : Set E} {x y : E} (hy : y ∈ regSubdiff h X x) :
    x ∈ X := by
  by_contra hx
  exact TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hy (regExt_apply_notMem h hx)

/-- Domain of subdifferentiability
$\mathrm{dom}\,\partial h = \{x \mid \partial h(x) \neq \emptyset\}$
(`eq:domdiff`, `Appendix/App-Mirror.tex:39`). -/
@[expose] def regSubdiffDom (h : E → ℝ) (X : Set E) : Set E :=
  {x | (regSubdiff h X x).Nonempty}

/-- Unfolding formula for `regSubdiffDom`. -/
theorem regSubdiffDom_def (h : E → ℝ) (X : Set E) :
    regSubdiffDom h X = {x | (regSubdiff h X x).Nonempty} :=
  rfl

/-- Membership characterization for `regSubdiffDom`. -/
@[simp, grind =]
theorem mem_regSubdiffDom_iff (h : E → ℝ) (X : Set E) (x : E) :
    x ∈ regSubdiffDom h X ↔ (regSubdiff h X x).Nonempty :=
  Iff.rfl

/-- `regSubdiffDom h X ⊆ X`. -/
theorem regSubdiffDom_subset (h : E → ℝ) (X : Set E) : regSubdiffDom h X ⊆ X :=
  fun _ ⟨_, hy⟩ ↦ mem_of_mem_regSubdiff hy

/-- A function `h : E → ℝ` is a `K`-strongly convex **regularizer** on `X : Set E` with respect
to `primalNorm` (`Appendix/App-Mirror.tex:45-53`) if `X` is nonempty, closed, and convex, `h` is
continuous on `X`, `0 < K`, and `TauCeti.IsStronglyConvexWrt X primalNorm K h`. -/
@[expose] def IsRegularizer (X : Set E) (primalNorm : E → ℝ) (K : ℝ) (h : E → ℝ) : Prop :=
  X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧ ContinuousOn h X ∧ 0 < K ∧
    TauCeti.IsStronglyConvexWrt X primalNorm K h

/-- Unfolding formula for `IsRegularizer`. -/
theorem isRegularizer_def (X : Set E) (primalNorm : E → ℝ) (K : ℝ) (h : E → ℝ) :
    IsRegularizer X primalNorm K h ↔
      X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧ ContinuousOn h X ∧ 0 < K ∧
        TauCeti.IsStronglyConvexWrt X primalNorm K h :=
  Iff.rfl

/-- `simp`-normal unfolding of `IsRegularizer`. -/
@[simp, grind =]
theorem isRegularizer_iff {X : Set E} {primalNorm : E → ℝ} {K : ℝ} {h : E → ℝ} :
    IsRegularizer X primalNorm K h ↔
      X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧ ContinuousOn h X ∧ 0 < K ∧
        TauCeti.IsStronglyConvexWrt X primalNorm K h :=
  Iff.rfl

namespace IsRegularizer

variable {X : Set E} {primalNorm : E → ℝ} {K : ℝ} {h : E → ℝ}

/-- Domain nonemptiness from `IsRegularizer`. -/
theorem nonempty (hr : IsRegularizer X primalNorm K h) : X.Nonempty := hr.1
/-- Closedness of the domain from `IsRegularizer`. -/
theorem isClosed (hr : IsRegularizer X primalNorm K h) : IsClosed X := hr.2.1
/-- Convexity of the domain from `IsRegularizer`. -/
theorem convex (hr : IsRegularizer X primalNorm K h) : Convex ℝ X := hr.2.2.1
/-- Continuity on `X` from `IsRegularizer`. -/
theorem continuousOn (hr : IsRegularizer X primalNorm K h) : ContinuousOn h X := hr.2.2.2.1
/-- Positivity of the strong-convexity modulus from `IsRegularizer`. -/
theorem pos (hr : IsRegularizer X primalNorm K h) : 0 < K := hr.2.2.2.2.1
/-- General-norm strong convexity from `IsRegularizer`. -/
theorem stronglyConvex (hr : IsRegularizer X primalNorm K h) :
    TauCeti.IsStronglyConvexWrt X primalNorm K h := hr.2.2.2.2.2
/-- Convexity of `h` on `X` from `IsRegularizer`. -/
theorem convexOn (hr : IsRegularizer X primalNorm K h) : ConvexOn ℝ X h :=
  hr.stronglyConvex.convexOn hr.pos.le

end IsRegularizer

/-- Convex conjugate $h^*(y) = \sup_{x \in X} (\langle y, x \rangle - h(x))$ realized via the
real representative of `TauCeti.fenchelConjugate (innerₗ E) (regExt h X) y` (`eq:conj`,
`Appendix/App-Mirror.tex:76`). -/
@[expose] def conjReg (h : E → ℝ) (X : Set E) (y : E) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ E) (regExt h X) y).toReal

/-- Characterization of `conjReg` as
`(TauCeti.fenchelConjugate (innerₗ E) (regExt h X) y).toReal`. -/
theorem conjReg_eq_toReal_fenchelConjugate (h : E → ℝ) (X : Set E) (y : E) :
    conjReg h X y = (TauCeti.fenchelConjugate (innerₗ E) (regExt h X) y).toReal :=
  rfl

/-- Unconditional supremum formula `conjReg h X y = sSup ((fun x ↦ ⟪y, x⟫_ℝ - h x) '' X)`. -/
theorem conjReg_eq_sSup (h : E → ℝ) (X : Set E) (y : E) :
    conjReg h X y = sSup ((fun x ↦ ⟪y, x⟫_ℝ - h x) '' X) := by
  classical
  let S : Set ℝ := (fun x ↦ ⟪y, x⟫_ℝ - h x) '' X
  let F := TauCeti.fenchelConjugate (innerₗ E) (regExt h X) y
  have hterm : ∀ x : E, ((innerₗ E x y : EReal) - regExt h X x) =
      if x ∈ X then ((⟪y, x⟫_ℝ - h x : ℝ) : EReal) else ⊥ := fun x ↦ by
    by_cases hx : x ∈ X <;> simp [hx, innerₗ_apply_apply, real_inner_comm]
  by_cases hX : X.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hX
    have hF_ne_bot : F ≠ ⊥ := fun hbot ↦ by
      have hle := TauCeti.sub_le_fenchelConjugate (innerₗ E) (regExt h X) x₀ y
      change _ ≤ F at hle
      simp only [hterm x₀, hx₀, ite_true, hbot, le_bot_iff] at hle
      exact EReal.coe_ne_bot _ hle
    by_cases hbdd : BddAbove S
    · have hF_le : F ≤ ((sSup S : ℝ) : EReal) := by
        refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
        rw [hterm x]
        split_ifs with hx
        · exact EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨x, hx, rfl⟩)
        · exact bot_le
      have hF_ne_top : F ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hF_le
      have hS_le : sSup S ≤ F.toReal := by
        refine csSup_le ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
        rintro _ ⟨x, hx, rfl⟩
        have hle := TauCeti.sub_le_fenchelConjugate (innerₗ E) (regExt h X) x y
        change _ ≤ F at hle
        simp only [hterm x, hx, ite_true] at hle
        rwa [← EReal.coe_toReal hF_ne_top hF_ne_bot, EReal.coe_le_coe_iff] at hle
      have hF_le_real : F.toReal ≤ sSup S := by
        have hle := hF_le
        rwa [← EReal.coe_toReal hF_ne_top hF_ne_bot, EReal.coe_le_coe_iff] at hle
      exact le_antisymm hF_le_real hS_le
    · rw [Real.sSup_of_not_bddAbove hbdd]
      have htop : F = ⊤ := by
        by_contra hntop
        refine hbdd ⟨F.toReal, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have hle := TauCeti.sub_le_fenchelConjugate (innerₗ E) (regExt h X) x y
        change _ ≤ F at hle
        simp only [hterm x, hx, ite_true] at hle
        rwa [← EReal.coe_toReal hntop hF_ne_bot, EReal.coe_le_coe_iff] at hle
      change F.toReal = 0
      rw [htop, EReal.toReal_top]
  · rw [Set.not_nonempty_iff_eq_empty] at hX
    have hbot : F = ⊥ := (TauCeti.fenchelConjugate_eq_bot_iff (innerₗ E)).2 fun x ↦ by
      rw [hX]; exact regExt_apply_notMem h (Set.notMem_empty x)
    change F.toReal = sSup ((fun x ↦ ⟪y, x⟫_ℝ - h x) '' X)
    rw [hbot, EReal.toReal_bot, hX, Set.image_empty, Real.sSup_empty]

/-- Regularized choice map (mirror map)
$Q(y) = \mathrm{argmax}_{x \in X} (\langle y, x \rangle - h(x))$
(`eq:mirror`, `eq:mirrori`, `Appendix/App-Mirror.tex:85`, `Body/Dynamics.tex:61`). Returns the
selected maximizer when one exists, and `0` otherwise. -/
def mirrorMap (h : E → ℝ) (X : Set E) (y : E) : E :=
  @dite _ (∃ x ∈ X, ∀ z ∈ X, ⟪y, z⟫_ℝ - h z ≤ ⟪y, x⟫_ℝ - h x) (Classical.propDecidable _)
    (fun hex ↦ Classical.choose hex) (fun _ ↦ 0)

/-- Fenchel coupling $F(p, y) = h(p) + h^*(y) - \langle y, p \rangle$ (`eq:Fench`,
`Appendix/App-Mirror.tex:94`). -/
@[expose] def fenchCoupling (h : E → ℝ) (X : Set E) (p y : E) : ℝ :=
  h p + conjReg h X y - ⟪y, p⟫_ℝ

/-- Unfolding formula for `fenchCoupling`. -/
theorem fenchCoupling_def (h : E → ℝ) (X : Set E) (p y : E) :
    fenchCoupling h X p y = h p + conjReg h X y - ⟪y, p⟫_ℝ :=
  rfl

/-- Polar cone
$\mathrm{PC}(x) = \{v \in E \mid \forall x' \in X,\ \langle v, x' - x \rangle \le 0\}$
to `X` at `x` (`eq:pcone`, `Appendix/App-Mirror.tex:186`). -/
@[expose] def polarCone (X : Set E) (x : E) : Set E :=
  {v | ∀ x' ∈ X, ⟪v, x' - x⟫_ℝ ≤ 0}

/-- Unfolding formula for `polarCone`. -/
theorem polarCone_def (X : Set E) (x : E) :
    polarCone X x = {v | ∀ x' ∈ X, ⟪v, x' - x⟫_ℝ ≤ 0} :=
  rfl

/-- Membership characterization for `polarCone`. -/
@[simp, grind =]
theorem mem_polarCone_iff {X : Set E} {x v : E} :
    v ∈ polarCone X x ↔ ∀ x' ∈ X, ⟪v, x' - x⟫_ℝ ≤ 0 :=
  Iff.rfl

end Definitions

section SubgradientTangent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Set E} {primalNorm dualNorm : E → ℝ} {K : ℝ} {h : E → ℝ}

/-- Quadratic lower bound from subgradient membership on `X` (restricted-domain counterpart of
`TauCeti.IsStronglyConvexWrt.subgradient_tangent_le`). -/
theorem regSubdiff_tangent_le (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) {x y z : E} (hy : y ∈ regSubdiff h X x)
    (hz : z ∈ X) :
    h x + ⟪y, z - x⟫_ℝ + (K / 2) * (primalNorm (z - x)) ^ 2 ≤ h z := by
  have hx : x ∈ X := mem_of_mem_regSubdiff hy
  have hsub := (mem_regSubdiff_iff h hx).1 hy
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ⟪y, z - x⟫_ℝ + (1 - t) * ((K / 2) * (primalNorm (z - x)) ^ 2) ≤ h z - h x := by
    intro t ht
    have hconv := hr.stronglyConvex.2 hx hz (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hcomb : (1 - t) • x + t • z ∈ X :=
      hr.convex hx hz (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hlin := hsub ((1 - t) • x + t • z) hcomb
    rw [show (1 - t) • x + t • z - x = t • (z - x) by module, inner_smul_right] at hlin
    rw [← neg_sub z x, hd.neg_left] at hconv
    exact le_of_mul_le_mul_left (by nlinarith) ht.1
  have hlim : Tendsto (fun t : ℝ ↦ ⟪y, z - x⟫_ℝ + (1 - t) * ((K / 2) * (primalNorm (z - x)) ^ 2))
      (𝓝[>] 0) (𝓝 (⟪y, z - x⟫_ℝ + (1 - 0) * ((K / 2) * (primalNorm (z - x)) ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  linarith [le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbound)]

end SubgradientTangent

section MirrorProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Set E} {primalNorm dualNorm : E → ℝ} {K : ℝ} {h : E → ℝ}

private lemma isRegularizer_strongConvexOn (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) :
    ∃ m : ℝ, 0 < m ∧ StrongConvexOn X m h := by
  obtain ⟨c, hcpos, hc⟩ := exists_primalNorm_coercive hd
  refine ⟨K * c ^ 2, mul_pos hr.pos (sq_pos_of_pos hcpos), ?_⟩
  rw [← TauCeti.isStronglyConvexWrt_norm_iff]
  refine ⟨hr.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsc := hr.stronglyConvex.2 hx hy ha hb hab
  have hsq : (c * ‖x - y‖) ^ 2 ≤ (primalNorm (x - y)) ^ 2 :=
    sq_le_sq' (by linarith [mul_nonneg hcpos.le (norm_nonneg (x - y)), hd.nonneg_left (x - y)])
      (hc (x - y))
  have hcoef : 0 ≤ a * b * (K / 2) := mul_nonneg (mul_nonneg ha hb) (half_pos hr.pos).le
  have hmul := mul_le_mul_of_nonneg_left hsq hcoef
  nlinarith

/-- Any regularizer paired with a dual-norm pair is strictly convex on `X`. -/
theorem strictConvexOn_of_isRegularizer (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) : StrictConvexOn ℝ X h := by
  obtain ⟨m, hmpos, hm⟩ := isRegularizer_strongConvexOn hd hr
  exact hm.strictConvexOn hmpos

/-- Existence and uniqueness of the regularized maximizer
$\arg\max_{x \in X} (\langle y, x \rangle - h(x))$ for arbitrary closed convex nonempty `X`
(bounded or unbounded) in finite dimensions. -/
theorem existsUnique_mirrorMaximizer (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (y : E) :
    ∃! x : E, x ∈ X ∧ ∀ z ∈ X, ⟪y, z⟫_ℝ - h z ≤ ⟪y, x⟫_ℝ - h x := by
  obtain ⟨m, hmpos, hm⟩ := isRegularizer_strongConvexOn hd hr
  let g : E → ℝ := fun x ↦ h x - ⟪y, x⟫_ℝ
  have hg_cont : ContinuousOn g X :=
    hr.continuousOn.sub ((innerSL ℝ y).continuous.continuousOn)
  have hg_sc : StrongConvexOn X m g := by
    refine ⟨hr.convex, fun x hx z hz a b ha hb hab ↦ ?_⟩
    have hsc := hm.2 hx hz ha hb hab
    have hlin : ⟪y, a • x + b • z⟫_ℝ = a * ⟪y, x⟫_ℝ + b * ⟪y, z⟫_ℝ := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    simp only [g, smul_eq_mul] at hsc ⊢
    linarith
  have hg_strict : StrictConvexOn ℝ X g := hg_sc.strictConvexOn hmpos
  obtain ⟨x₀, hx₀⟩ := hr.nonempty
  let S : Set E := X ∩ Metric.closedBall x₀ 1
  have hS_compact : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded (hr.isClosed.inter Metric.isClosed_closedBall)
      (Metric.isBounded_closedBall.subset Set.inter_subset_right)
  obtain ⟨z₀, _, hz₀_min⟩ := hS_compact.exists_isMinOn
    ⟨x₀, hx₀, Metric.mem_closedBall_self zero_le_one⟩ (hg_cont.mono Set.inter_subset_left)
  let M : ℝ := g z₀
  let R₀ : ℝ := max 1 (1 + 2 * (|g x₀ - M| + 1) / m)
  have hcoercive : ∀ x ∈ X, g x ≤ g x₀ → ‖x - x₀‖ ≤ R₀ := by
    intro x hx hgx
    by_contra! hgt
    have hR1 : 1 < ‖x - x₀‖ := lt_of_le_of_lt (le_max_left _ _) hgt
    have hR2 : 1 + 2 * (|g x₀ - M| + 1) / m < ‖x - x₀‖ := lt_of_le_of_lt (le_max_right _ _) hgt
    let R : ℝ := ‖x - x₀‖
    let t : ℝ := 1 / R
    have hRpos : 0 < R := zero_lt_one.trans hR1
    have htpos : 0 < t := div_pos one_pos hRpos
    have htle : t ≤ 1 := div_le_one_of_le₀ hR1.le hRpos.le
    let z : E := (1 - t) • x₀ + t • x
    have hzX : z ∈ X := hr.convex hx₀ hx (sub_nonneg.mpr htle) htpos.le (sub_add_cancel 1 t)
    have hzball : z ∈ Metric.closedBall x₀ 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, show z - x₀ = t • (x - x₀) by module, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg htpos.le]
      change t * R ≤ 1
      rw [one_div_mul_cancel hRpos.ne']
    have hMz : M ≤ g z := hz₀_min ⟨hzX, hzball⟩
    have hsc := hg_sc.2 hx₀ hx (sub_nonneg.mpr htle) htpos.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul, norm_sub_rev x₀ x] at hsc
    have hmul : (1 - t) * t * (m / 2 * R ^ 2) = (m / 2) * (R - 1) := by
      dsimp [t]; field_simp [hRpos.ne']
    have hlin : (1 - t) * g x₀ + t * g x - g x₀ = t * (g x - g x₀) := by ring
    have hgap : |g x₀ - M| + 1 < (m / 2) * (R - 1) := by
      have h1 : 2 * (|g x₀ - M| + 1) / m < R - 1 := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 (half_pos hmpos)
      have h3 : m / 2 * (2 * (|g x₀ - M| + 1) / m) = |g x₀ - M| + 1 := by
        field_simp [hmpos.ne']
      linarith
    have hpos_diff : 0 < t * (g x - g x₀) := by
      linarith [hMz, hsc, hmul, hlin, le_abs_self (g x₀ - M), hgap]
    have hnonpos : t * (g x - g x₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htpos.le (by linarith)
    linarith
  let K₀ : Set E := X ∩ {x | g x ≤ g x₀}
  have hK₀_ne : K₀.Nonempty := ⟨x₀, hx₀, by simp⟩
  have hK₀_compact : IsCompact K₀ :=
    Metric.isCompact_of_isClosed_isBounded
      (hg_cont.preimage_isClosed_of_isClosed hr.isClosed isClosed_Iic)
      (Metric.isBounded_closedBall.subset fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm]; exact hcoercive x hx.1 hx.2)
  obtain ⟨xStar, hxStarK, hxStarMin⟩ :=
    hK₀_compact.exists_isMinOn hK₀_ne (hg_cont.mono Set.inter_subset_left)
  have hxStar_isMin : IsMinOn g X xStar := fun z hz ↦ by
    by_cases hzK : z ∈ K₀
    · exact hxStarMin hzK
    · have hz_gt : g x₀ < g z := by by_contra! hle; exact hzK ⟨hz, hle⟩
      exact hxStarK.2.trans hz_gt.le
  refine ⟨xStar, ⟨hxStarK.1, fun z hz ↦ ?_⟩, fun x' hx' ↦ ?_⟩
  · have hle : g xStar ≤ g z := hxStar_isMin hz; dsimp [g] at hle; linarith
  · have hx'_isMin : IsMinOn g X x' := fun z hz ↦ by have hle := hx'.2 z hz; dsimp [g]; linarith
    exact hg_strict.eq_of_isMinOn hx'_isMin hxStar_isMin hx'.1 hxStarK.1

private lemma mirrorMap_spec (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (y : E) :
    mirrorMap h X y ∈ X ∧
      ∀ z ∈ X, ⟪y, z⟫_ℝ - h z ≤ ⟪y, mirrorMap h X y⟫_ℝ - h (mirrorMap h X y) := by
  have hex : ∃ x ∈ X, ∀ z ∈ X, ⟪y, z⟫_ℝ - h z ≤ ⟪y, x⟫_ℝ - h x :=
    let ⟨x, hx, _⟩ := existsUnique_mirrorMaximizer hd hr y; ⟨x, hx⟩
  change (@dite _ _ (Classical.propDecidable _) _ _) ∈ X ∧
    ∀ z ∈ X, ⟪y, z⟫_ℝ - h z ≤
      ⟪y, @dite _ _ (Classical.propDecidable _) _ _⟫_ℝ -
        h (@dite _ _ (Classical.propDecidable _) _ _)
  cases Classical.propDecidable (∃ x ∈ X, ∀ z ∈ X, ⟪y, z⟫_ℝ - h z ≤ ⟪y, x⟫_ℝ - h x) with
  | isTrue hex' => exact Classical.choose_spec hex'
  | isFalse hne => exact (hne hex).elim

/-- `mirrorMap h X y ∈ X`. -/
theorem mirrorMap_mem (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (y : E) : mirrorMap h X y ∈ X :=
  (mirrorMap_spec hd hr y).1

/-- `mirrorMap h X y` maximizes `z ↦ ⟪y, z⟫_ℝ - h z` on `X`. -/
theorem mirrorMap_isMaxOn (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (y : E) :
    IsMaxOn (fun z ↦ ⟪y, z⟫_ℝ - h z) X (mirrorMap h X y) :=
  fun _ hz ↦ (mirrorMap_spec hd hr y).2 _ hz

/-- `⟪y, mirrorMap h X y⟫_ℝ - h (mirrorMap h X y)` is the greatest value of
`z ↦ ⟪y, z⟫_ℝ - h z` on `X`. -/
theorem mirrorMap_isGreatest (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (y : E) :
    IsGreatest ((fun z ↦ ⟪y, z⟫_ℝ - h z) '' X)
      (⟪y, mirrorMap h X y⟫_ℝ - h (mirrorMap h X y)) :=
  ⟨⟨mirrorMap h X y, mirrorMap_mem hd hr y, rfl⟩,
    by rintro _ ⟨z, hz, rfl⟩; exact mirrorMap_isMaxOn hd hr y hz⟩

/-- Unique-maximizer characterization of `mirrorMap`: `x = mirrorMap h X y` iff `x ∈ X` and
`∀ z ∈ X, ⟪y, z⟫_ℝ - h z ≤ ⟪y, x⟫_ℝ - h x`. -/
theorem eq_mirrorMap_iff (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (x y : E) :
    x = mirrorMap h X y ↔ x ∈ X ∧ ∀ z ∈ X, ⟪y, z⟫_ℝ - h z ≤ ⟪y, x⟫_ℝ - h x := by
  constructor
  · rintro rfl
    exact ⟨mirrorMap_mem hd hr y, fun z hz ↦ mirrorMap_isMaxOn hd hr y hz⟩
  · intro hx
    obtain ⟨_, _, huniq⟩ := existsUnique_mirrorMaximizer hd hr y
    exact (huniq x hx).trans (huniq (mirrorMap h X y) (mirrorMap_spec hd hr y)).symm

/-- Attainment formula `conjReg h X y = ⟪y, mirrorMap h X y⟫_ℝ - h (mirrorMap h X y)`. -/
theorem conjReg_eq_sub_mirrorMap (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (y : E) :
    conjReg h X y = ⟪y, mirrorMap h X y⟫_ℝ - h (mirrorMap h X y) := by
  rw [conjReg_eq_sSup]
  exact (mirrorMap_isGreatest hd hr y).csSup_eq

/-- Every `x ∈ X` satisfies `⟪y, x⟫_ℝ - h x ≤ conjReg h X y`. -/
theorem sub_le_conjReg (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) {x : E} (hx : x ∈ X) (y : E) :
    ⟪y, x⟫_ℝ - h x ≤ conjReg h X y := by
  rw [conjReg_eq_sub_mirrorMap hd hr y]
  exact mirrorMap_isMaxOn hd hr y hx

/-- `conjReg h X y` is the greatest value of `z ↦ ⟪y, z⟫_ℝ - h z` on `X`. -/
theorem isGreatest_conjReg (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (y : E) :
    IsGreatest ((fun z ↦ ⟪y, z⟫_ℝ - h z) '' X) (conjReg h X y) := by
  rw [conjReg_eq_sub_mirrorMap hd hr y]
  exact mirrorMap_isGreatest hd hr y

/-- `TauCeti.fenchelConjugate (innerₗ E) (regExt h X) y` equals `(conjReg h X y : EReal)`. -/
theorem fenchelConjugate_regExt_eq_coe_conjReg (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (y : E) :
    TauCeti.fenchelConjugate (innerₗ E) (regExt h X) y = (conjReg h X y : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le (innerₗ E) fun z ↦ ?_
    by_cases hz : z ∈ X
    · rw [regExt_apply_mem h hz, innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      exact sub_le_conjReg hd hr hz y
    · rw [regExt_apply_notMem h hz, EReal.sub_top]
      exact bot_le
  · have hle := TauCeti.sub_le_fenchelConjugate (innerₗ E) (regExt h X) (mirrorMap h X y) y
    rwa [regExt_apply_mem h (mirrorMap_mem hd hr y), innerₗ_apply_apply, real_inner_comm,
      ← EReal.coe_sub, ← conjReg_eq_sub_mirrorMap hd hr y] at hle

/-- `fenchCoupling h X p y` expressed via `mirrorMap h X y`. -/
theorem fenchCoupling_eq_sub_mirrorMap (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (p y : E) :
    fenchCoupling h X p y =
      (⟪y, mirrorMap h X y⟫_ℝ - h (mirrorMap h X y)) - (⟪y, p⟫_ℝ - h p) := by
  rw [fenchCoupling_def, conjReg_eq_sub_mirrorMap hd hr y]
  ring

/-- Supremum characterization of the Fenchel coupling (`eq:Fenchi-max`, `Body/Algorithms.tex:307`,
`Appendix/App-Mirror.tex:344`): `F(p, y) = sup_{x ∈ X} ((⟪y, x⟫ - h x) - (⟪y, p⟫ - h p))`. -/
theorem fenchCoupling_eq_sSup (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (p y : E) :
    fenchCoupling h X p y =
      sSup ((fun x ↦ (⟪y, x⟫_ℝ - h x) - (⟪y, p⟫_ℝ - h p)) '' X) := by
  rw [fenchCoupling_eq_sub_mirrorMap hd hr p y]
  have hisg : IsGreatest ((fun x ↦ (⟪y, x⟫_ℝ - h x) - (⟪y, p⟫_ℝ - h p)) '' X)
      ((⟪y, mirrorMap h X y⟫_ℝ - h (mirrorMap h X y)) - (⟪y, p⟫_ℝ - h p)) :=
    ⟨⟨mirrorMap h X y, mirrorMap_mem hd hr y, rfl⟩,
      by rintro _ ⟨x, hx, rfl⟩; exact sub_le_sub_right (mirrorMap_isMaxOn hd hr y hx) _⟩
  exact hisg.csSup_eq.symm

/-- **Inverse / subdifferential characterization** (`prop:mirror` (a), `eq:hinv`,
`Appendix/App-Mirror.tex:123`): `x = mirrorMap h X y ↔ y ∈ regSubdiff h X x`. -/
theorem mirrorMap_eq_iff_mem_regSubdiff (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (x y : E) :
    x = mirrorMap h X y ↔ y ∈ regSubdiff h X x := by
  constructor
  · intro hx
    rw [eq_mirrorMap_iff hd hr] at hx
    rw [mem_regSubdiff_iff h hx.1]
    intro x' hx'
    rw [inner_sub_right]
    linarith [hx.2 x' hx']
  · intro hy
    have hx : x ∈ X := mem_of_mem_regSubdiff hy
    rw [mem_regSubdiff_iff h hx] at hy
    rw [eq_mirrorMap_iff hd hr]
    refine ⟨hx, fun z hz ↦ ?_⟩
    have hle := hy z hz
    rw [inner_sub_right] at hle
    linarith

/-- `Set.range (mirrorMap h X) ⊆ X` (`prop:mirror` (b)). -/
theorem range_mirrorMap_subset (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) :
    Set.range (mirrorMap h X) ⊆ X := by
  rintro _ ⟨y, rfl⟩
  exact mirrorMap_mem hd hr y

/-- **Range equals subdifferentiability domain** (`prop:mirror` (b),
`Appendix/App-Mirror.tex:135`): `Set.range (mirrorMap h X) = regSubdiffDom h X`. -/
theorem range_mirrorMap_eq_dom_regSubdiff (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) :
    Set.range (mirrorMap h X) = regSubdiffDom h X := by
  ext x
  simp only [Set.mem_range, mem_regSubdiffDom_iff, Set.Nonempty]
  exact exists_congr fun y ↦
    ⟨fun hy ↦ (mirrorMap_eq_iff_mem_regSubdiff hd hr x y).mp hy.symm,
     fun hy ↦ ((mirrorMap_eq_iff_mem_regSubdiff hd hr x y).mpr hy).symm⟩

/-- **Relative interior inclusion** (`prop:mirror` (b), `Appendix/App-Mirror.tex:135`):
`intrinsicInterior ℝ X ⊆ Set.range (mirrorMap h X)`. -/
theorem intrinsicInterior_subset_range_mirrorMap (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) :
    intrinsicInterior ℝ X ⊆ Set.range (mirrorMap h X) := by
  rw [range_mirrorMap_eq_dom_regSubdiff hd hr]
  intro x₀ hx₀
  obtain ⟨xA, hxA_int, hxA_eq⟩ := mem_intrinsicInterior.1 hx₀
  let A := affineSpan ℝ X
  let V := A.direction
  have hx₀A : x₀ ∈ A := hxA_eq ▸ xA.2
  have he_mem : ∀ v : V, (v : E) + x₀ ∈ A := fun v ↦ by
    simpa [add_comm, vadd_eq_add] using A.vadd_mem_of_mem_direction v.2 hx₀A
  have hei_mem : ∀ a : A, (a : E) - x₀ ∈ V := fun a ↦ by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction a.2 hx₀A
  let e : V ≃ₜ A :=
    { toFun := fun v ↦ ⟨(v : E) + x₀, he_mem v⟩
      invFun := fun a ↦ ⟨(a : E) - x₀, hei_mem a⟩
      left_inv := fun v ↦ Subtype.ext (by simp)
      right_inv := fun a ↦ Subtype.ext (by simp)
      continuous_toFun := (continuous_subtype_val.add continuous_const).subtype_mk he_mem
      continuous_invFun := (continuous_subtype_val.sub continuous_const).subtype_mk hei_mem }
  let g : V →ᵃ[ℝ] E :=
    { toFun := fun v ↦ (v : E) + x₀
      linear := V.subtype
      map_vadd' := fun p v ↦ by simp [vadd_eq_add, add_assoc] }
  let S_V : Set V := e ⁻¹' ((↑) ⁻¹' X)
  have hS_V_eq : S_V = g ⁻¹' X := rfl
  have hg_cont : Continuous g := continuous_subtype_val.add continuous_const
  have h0_int : (0 : V) ∈ interior S_V := by
    have he0 : e 0 = xA := Subtype.ext (by dsimp [e]; simp [hxA_eq])
    rw [← e.preimage_interior, Set.mem_preimage, he0]
    exact hxA_int
  have h0_mem : (0 : V) ∈ S_V := interior_subset h0_int
  let f_V : V → ℝ := fun v ↦ h (g v)
  have hf_V_conv : ConvexOn ℝ S_V f_V := by
    change ConvexOn ℝ (g ⁻¹' X) (h ∘ g)
    exact hr.convexOn.comp_affineMap g
  have hf_V_cont : ContinuousAt f_V 0 := by
    have hcw : ContinuousWithinAt f_V S_V 0 :=
      (hr.continuousOn (g 0) h0_mem).comp hg_cont.continuousWithinAt (fun _ hv ↦ hv)
    exact hcw.continuousAt (mem_interior_iff_mem_nhds.1 h0_int)
  classical
  obtain ⟨ℓ_V, hℓ_V⟩ := TauCeti.nonempty_subdifferential_ite hf_V_conv h0_int hf_V_cont
  rw [TauCeti.mem_subdifferential_ite_iff (topDualPairing ℝ V).flip h0_mem] at hℓ_V
  let ℓ : StrongDual ℝ E := ℓ_V.comp V.orthogonalProjectionOnto
  let y : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  refine ⟨y, ?_⟩
  rw [mem_regSubdiff_iff h (intrinsicInterior_subset hx₀)]
  intro x' hx'
  have hsub_mem : x' - x₀ ∈ V := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ X hx') hx₀A
  let v : V := ⟨x' - x₀, hsub_mem⟩
  have hg0 : g 0 = x₀ := by change (0 : E) + x₀ = x₀; simp
  have hgv : g v = x' := by change (x' - x₀) + x₀ = x'; abel
  have hvS : v ∈ S_V := by rw [hS_V_eq, Set.mem_preimage, hgv]; exact hx'
  have hproj : V.orthogonalProjectionOnto (x' - x₀) = v := by
    rw [← Subtype.coe_inj, Submodule.coe_orthogonalProjectionOnto_apply]
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hsub_mem
      (fun w _ ↦ by rw [sub_self, inner_zero_left])
  have hin : ⟪y, x' - x₀⟫_ℝ = ℓ_V v := by
    change ⟪(InnerProductSpace.toDual ℝ E).symm ℓ, x' - x₀⟫_ℝ = ℓ_V v
    rw [InnerProductSpace.toDual_symm_apply]
    change ℓ_V (V.orthogonalProjectionOnto (x' - x₀)) = ℓ_V v
    rw [hproj]
  have hstep := hℓ_V v hvS
  simp only [f_V, hg0, hgv, sub_zero] at hstep
  have hpair : (topDualPairing ℝ V).flip v ℓ_V = ℓ_V v := rfl
  rw [hpair] at hstep
  linarith

/-- Strong monotonicity of `mirrorMap`:
`K * (primalNorm (Q y' - Q y))^2 ≤ ⟪y' - y, Q y' - Q y⟫`. -/
theorem mirrorMap_inner_ge (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (y y' : E) :
    K * (primalNorm (mirrorMap h X y' - mirrorMap h X y)) ^ 2 ≤
      ⟪y' - y, mirrorMap h X y' - mirrorMap h X y⟫_ℝ := by
  let x := mirrorMap h X y
  let x' := mirrorMap h X y'
  have hx : y ∈ regSubdiff h X x := (mirrorMap_eq_iff_mem_regSubdiff hd hr x y).1 rfl
  have hx' : y' ∈ regSubdiff h X x' := (mirrorMap_eq_iff_mem_regSubdiff hd hr x' y').1 rfl
  have h1 := regSubdiff_tangent_le hd hr hx (mirrorMap_mem hd hr y')
  have h2 := regSubdiff_tangent_le hd hr hx' (mirrorMap_mem hd hr y)
  rw [← neg_sub x' x, hd.neg_left, inner_neg_right] at h2
  rw [inner_sub_left]
  linarith

/-- **Lipschitz continuity of the mirror map** (`prop:mirror` (d), `eq:QLips`,
`Appendix/App-Mirror.tex:150`): `primalNorm (Q y' - Q y) ≤ (1 / K) * dualNorm (y' - y)`. -/
theorem mirrorMap_lipschitz (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (y y' : E) :
    primalNorm (mirrorMap h X y' - mirrorMap h X y) ≤ (1 / K) * dualNorm (y' - y) := by
  set d := primalNorm (mirrorMap h X y' - mirrorMap h X y)
  have hd0 : 0 ≤ d := hd.nonneg_left _
  have hmono := mirrorMap_inner_ge hd hr y y'
  have hholder : ⟪y' - y, mirrorMap h X y' - mirrorMap h X y⟫_ℝ ≤ d * dualNorm (y' - y) := by
    rw [real_inner_comm]
    exact hd.inner_le _ _
  have hquad : K * d ^ 2 ≤ d * dualNorm (y' - y) := hmono.trans hholder
  rcases eq_or_lt_of_le hd0 with hdzero | hdpos
  · rw [← hdzero]
    exact mul_nonneg (div_nonneg zero_le_one hr.pos.le) (hd.nonneg_right _)
  · have hKd : K * d ≤ dualNorm (y' - y) := by nlinarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hr.pos]
    linarith

private lemma mirrorMap_hilbert_lipschitz (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) :
    ∃ L : ℝ, 0 < L ∧ ∀ y y' : E, ‖mirrorMap h X y' - mirrorMap h X y‖ ≤ L * ‖y' - y‖ := by
  obtain ⟨c, hcpos, hc⟩ := exists_primalNorm_coercive hd
  obtain ⟨D, hDpos, hD⟩ := exists_dualNorm_bound_finiteDim hd
  have hKc : 0 < K * c := mul_pos hr.pos hcpos
  refine ⟨D / (K * c), div_pos hDpos hKc, fun y y' ↦ ?_⟩
  have hK1 : K * (c * ‖mirrorMap h X y' - mirrorMap h X y‖) ≤
      K * primalNorm (mirrorMap h X y' - mirrorMap h X y) :=
    mul_le_mul_of_nonneg_left (hc _) hr.pos.le
  have hK2 : K * primalNorm (mirrorMap h X y' - mirrorMap h X y) ≤ dualNorm (y' - y) := by
    have := mul_le_mul_of_nonneg_left (mirrorMap_lipschitz hd hr y y') hr.pos.le
    rwa [← mul_assoc, mul_one_div_cancel hr.pos.ne', one_mul] at this
  have hK3 : dualNorm (y' - y) ≤ D * ‖y' - y‖ := hD _
  calc
    ‖mirrorMap h X y' - mirrorMap h X y‖
      ≤ (D * ‖y' - y‖) / (K * c) := (le_div_iff₀ hKc).2 (by linarith)
    _ = (D / (K * c)) * ‖y' - y‖ := by ring

/-- Continuity of `mirrorMap h X`. -/
theorem continuous_mirrorMap (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) : Continuous (mirrorMap h X) := by
  obtain ⟨L, hLpos, hL⟩ := mirrorMap_hilbert_lipschitz hd hr
  rw [Metric.continuous_iff]
  intro y ε hε
  refine ⟨ε / L, div_pos hε hLpos, fun y' hy' ↦ ?_⟩
  rw [dist_eq_norm] at hy' ⊢
  calc
    ‖mirrorMap h X y' - mirrorMap h X y‖ ≤ L * ‖y' - y‖ := hL y y'
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hy' hLpos
    _ = ε := mul_div_cancel₀ _ hLpos.ne'

/-- **Danskin's theorem for regularizers** (`prop:mirror` (c), `eq:Danskin`,
`Appendix/App-Mirror.tex:140`): `conjReg h X` has gradient `mirrorMap h X y` at every `y : E`. -/
theorem hasGradientAt_conjReg (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (y : E) :
    HasGradientAt (conjReg h X) (mirrorMap h X y) y := by
  obtain ⟨L, _, hL⟩ := mirrorMap_hilbert_lipschitz hd hr
  have hbound : ∀ y' : E,
      0 ≤ conjReg h X y' - conjReg h X y - ⟪mirrorMap h X y, y' - y⟫_ℝ ∧
      conjReg h X y' - conjReg h X y - ⟪mirrorMap h X y, y' - y⟫_ℝ ≤ L * ‖y' - y‖ ^ 2 := by
    intro y'
    have hy := conjReg_eq_sub_mirrorMap hd hr y
    have hy' := conjReg_eq_sub_mirrorMap hd hr y'
    have hlow := sub_le_conjReg hd hr (mirrorMap_mem hd hr y) y'
    have hhigh := sub_le_conjReg hd hr (mirrorMap_mem hd hr y') y
    have h1 : 0 ≤ conjReg h X y' - conjReg h X y - ⟪mirrorMap h X y, y' - y⟫_ℝ := by
      rw [hy, inner_sub_right]
      linarith [hlow, real_inner_comm (mirrorMap h X y) y', real_inner_comm (mirrorMap h X y) y]
    have h2 : conjReg h X y' - conjReg h X y - ⟪mirrorMap h X y, y' - y⟫_ℝ ≤
        ⟪mirrorMap h X y' - mirrorMap h X y, y' - y⟫_ℝ := by
      rw [hy', inner_sub_left, inner_sub_right, inner_sub_right]
      linarith [hhigh, real_inner_comm (mirrorMap h X y') y',
        real_inner_comm (mirrorMap h X y') y, real_inner_comm (mirrorMap h X y) y',
        real_inner_comm (mirrorMap h X y) y]
    have hcs : ⟪mirrorMap h X y' - mirrorMap h X y, y' - y⟫_ℝ ≤ L * ‖y' - y‖ ^ 2 :=
      calc
        ⟪mirrorMap h X y' - mirrorMap h X y, y' - y⟫_ℝ
          ≤ ‖mirrorMap h X y' - mirrorMap h X y‖ * ‖y' - y‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖y' - y‖) * ‖y' - y‖ := mul_le_mul_of_nonneg_right (hL y y') (norm_nonneg _)
        _ = L * ‖y' - y‖ ^ 2 := by ring
    exact ⟨h1, h2.trans hcs⟩
  rw [hasGradientAt_iff_tendsto]
  refine squeeze_zero (g := fun y' : E ↦ L * ‖y' - y‖)
    (fun _ ↦ mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (norm_nonneg _)) (fun y' ↦ ?_) ?_
  · have hb := hbound y'
    rw [Real.norm_of_nonneg hb.1]
    by_cases hy' : y' = y
    · simp [hy']
    · have hn : 0 < ‖y' - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hy')
      calc
        ‖y' - y‖⁻¹ * (conjReg h X y' - conjReg h X y - ⟪mirrorMap h X y, y' - y⟫_ℝ)
          ≤ ‖y' - y‖⁻¹ * (L * ‖y' - y‖ ^ 2) := mul_le_mul_of_nonneg_left hb.2 (inv_nonneg.2 hn.le)
        _ = L * ‖y' - y‖ := by field_simp [hn.ne']
  · have hlim : Tendsto (fun y' : E ↦ L * ‖y' - y‖) (𝓝 y) (𝓝 (L * ‖y - y‖)) :=
      (by fun_prop : Continuous fun y' : E ↦ L * ‖y' - y‖).continuousAt
    simpa [sub_self] using hlim

/-- Differentiability of `conjReg h X` everywhere on `E`. -/
theorem differentiable_conjReg (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) : Differentiable ℝ (conjReg h X) :=
  fun y ↦ (hasGradientAt_conjReg hd hr y).differentiableAt

/-- Gradient identity `∇ (conjReg h X) y = mirrorMap h X y` (`eq:Danskin`). -/
theorem gradient_conjReg (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (y : E) :
    ∇ (conjReg h X) y = mirrorMap h X y :=
  (hasGradientAt_conjReg hd hr y).gradient

/-- **Directional derivative inequality** (`prop:mirror` (e), `eq:hdir`,
`Appendix/App-Mirror.tex:162`): for `x = mirrorMap h X y` and `x' ∈ X`,
`⟪y, x' - x⟫_ℝ ≤ TauCeti.rightDirDerivOn h X x (x' - x)`. -/
theorem rightDirDerivOn_ge_of_eq_mirrorMap (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) {x y x' : E} (hx : x = mirrorMap h X y)
    (hx' : x' ∈ X) :
    ⟪y, x' - x⟫_ℝ ≤ TauCeti.rightDirDerivOn h X x (x' - x) := by
  have hy : y ∈ regSubdiff h X x := (mirrorMap_eq_iff_mem_regSubdiff hd hr x y).1 hx
  have hsub := (mem_regSubdiff_iff h (mem_of_mem_regSubdiff hy)).1 hy
  rw [TauCeti.rightDirDerivOn_def]
  refine le_csInf ⟨(h (x + (1 : ℝ) • (x' - x)) - h x) / 1,
      ⟨1, ⟨zero_lt_one, by simpa using hx'⟩, rfl⟩⟩ ?_
  rintro _ ⟨t, ⟨htpos, hxt⟩, rfl⟩
  have hle := hsub (x + t • (x' - x)) hxt
  rw [add_sub_cancel_left, inner_smul_right] at hle
  rw [le_div_iff₀ htpos]
  linarith

/-- **Continuous subdifferential selection inequality** (`prop:mirror` (e), `eq:subsel-var`,
`Appendix/App-Mirror.tex:169`): if `gradH` is a continuous selection of `regSubdiff h X` on
`regSubdiffDom h X`, then for all `x = mirrorMap h X y` and `x' ∈ X`,
`⟪y, x' - x⟫_ℝ ≤ ⟪gradH x, x' - x⟫_ℝ`. -/
theorem inner_subsel_ge_of_eq_mirrorMap (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) {gradH : E → E}
    (hgrad_mem : ∀ z ∈ regSubdiffDom h X, gradH z ∈ regSubdiff h X z)
    (hgrad_cont : ContinuousOn gradH (regSubdiffDom h X)) {x y x' : E}
    (hx : x = mirrorMap h X y) (hx' : x' ∈ X) :
    ⟪y, x' - x⟫_ℝ ≤ ⟪gradH x, x' - x⟫_ℝ := by
  have hy : y ∈ regSubdiff h X x := (mirrorMap_eq_iff_mem_regSubdiff hd hr x y).1 hx
  have hxX : x ∈ X := mem_of_mem_regSubdiff hy
  have hx_dom : x ∈ regSubdiffDom h X := ⟨y, hy⟩
  have hint_sub_dom : intrinsicInterior ℝ X ⊆ regSubdiffDom h X := by
    rw [← range_mirrorMap_eq_dom_regSubdiff hd hr]
    exact intrinsicInterior_subset_range_mirrorMap hd hr
  have hrelint :
      ∀ xTilde ∈ intrinsicInterior ℝ X, ⟪y, xTilde - x⟫_ℝ ≤ ⟪gradH x, xTilde - x⟫_ℝ := by
    intro xTilde hxTilde
    let γ : ℝ → E := fun θ ↦ x + θ • (xTilde - x)
    have hγ_maps : MapsTo γ (Icc (0 : ℝ) 1) (regSubdiffDom h X) := by
      intro θ hθ
      rcases eq_or_lt_of_le hθ.1 with rfl | hθpos
      · simpa [γ] using hx_dom
      · rcases eq_or_lt_of_le hθ.2 with rfl | hθlt
        · refine hint_sub_dom ?_; simpa [γ] using hxTilde
        · refine hint_sub_dom ?_
          have hseg : γ θ ∈ openSegment ℝ xTilde x := by
            rw [openSegment_eq_image']
            exact ⟨1 - θ, ⟨sub_pos.mpr hθlt, sub_lt_self 1 hθpos⟩, by dsimp [γ]; module⟩
          exact hr.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
            hxTilde (subset_intrinsicClosure hxX) hseg
    have hseg_ineq : ∀ θ ∈ Ioc (0 : ℝ) 1, ⟪y, xTilde - x⟫_ℝ ≤ ⟪gradH (γ θ), xTilde - x⟫_ℝ := by
      intro θ hθ
      have hγ_dom := hγ_maps (Ioc_subset_Icc_self hθ)
      have hγX := regSubdiffDom_subset h X hγ_dom
      have h1 : h x + θ * ⟪y, xTilde - x⟫_ℝ ≤ h (γ θ) := by
        simpa [γ, inner_smul_right] using (mem_regSubdiff_iff h hxX).1 hy (γ θ) hγX
      have h2 : h (γ θ) - θ * ⟪gradH (γ θ), xTilde - x⟫_ℝ ≤ h x := by
        have hs := (mem_regSubdiff_iff h hγX).1 (hgrad_mem _ hγ_dom) x hxX
        rw [show x - γ θ = (-θ) • (xTilde - x) by dsimp [γ]; module, inner_smul_right] at hs
        linarith
      exact le_of_mul_le_mul_left (by linarith) hθ.1
    have hγ_cont : Continuous (γ : ℝ → E) := by fun_prop
    have hcont_at : ContinuousWithinAt (fun θ : ℝ ↦ ⟪gradH (γ θ), xTilde - x⟫_ℝ) (Icc 0 1) 0 :=
      ((hgrad_cont (γ 0) (hγ_maps ⟨le_rfl, zero_le_one⟩)).comp
        hγ_cont.continuousWithinAt hγ_maps).inner continuousWithinAt_const
    have hlim : Tendsto (fun θ : ℝ ↦ ⟪gradH (γ θ), xTilde - x⟫_ℝ) (𝓝[>] 0)
        (𝓝 ⟪gradH x, xTilde - x⟫_ℝ) := by
      have h0 : γ 0 = x := by simp [γ]
      have htr := hcont_at.tendsto.mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self))
      rwa [h0] at htr
    exact ge_of_tendsto hlim (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) hseg_ineq)
  obtain ⟨x'', hx''⟩ := hr.nonempty.intrinsicInterior hr.convex
  let η : ℝ → E := fun s ↦ (1 - s) • x' + s • x''
  have hη_ineq : ∀ s ∈ Ioc (0 : ℝ) 1, ⟪y, η s - x⟫_ℝ ≤ ⟪gradH x, η s - x⟫_ℝ := by
    intro s hs
    have hs_int : η s ∈ intrinsicInterior ℝ X := by
      rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · simpa [η] using hx''
      · have hseg : η s ∈ openSegment ℝ x'' x' := by
          rw [openSegment_eq_image']
          exact ⟨1 - s, ⟨sub_pos.mpr hslt, sub_lt_self 1 hs.1⟩, by dsimp [η]; module⟩
        exact hr.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
          hx'' (subset_intrinsicClosure hx') hseg
    exact hrelint (η s) hs_int
  have hcont_lhs : Continuous (fun s : ℝ ↦ ⟪y, η s - x⟫_ℝ) :=
    continuous_const.inner ((by fun_prop : Continuous η).sub continuous_const)
  have hcont_rhs : Continuous (fun s : ℝ ↦ ⟪gradH x, η s - x⟫_ℝ) :=
    continuous_const.inner ((by fun_prop : Continuous η).sub continuous_const)
  have h0lhs : Tendsto (fun s : ℝ ↦ ⟪y, η s - x⟫_ℝ) (𝓝 (0 : ℝ)) (𝓝 ⟪y, x' - x⟫_ℝ) := by
    simpa [η] using hcont_lhs.tendsto (0 : ℝ)
  have h0rhs : Tendsto (fun s : ℝ ↦ ⟪gradH x, η s - x⟫_ℝ) (𝓝 (0 : ℝ))
      (𝓝 ⟪gradH x, x' - x⟫_ℝ) := by
    simpa [η] using hcont_rhs.tendsto (0 : ℝ)
  exact le_of_tendsto_of_tendsto (h0lhs.mono_left nhdsWithin_le_nhds)
    (h0rhs.mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) hη_ineq)

/-- **Subdifferential polar-cone decomposition** (`prop:mirror` (e), `eq:subsel-cone`,
`Appendix/App-Mirror.tex:178`): for a continuous selection `gradH` on `regSubdiffDom h X` and
`x ∈ regSubdiffDom h X`, `regSubdiff h X x = {gradH x + v | v ∈ polarCone X x}`. -/
theorem regSubdiff_eq_add_polarCone (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) {gradH : E → E}
    (hgrad_mem : ∀ z ∈ regSubdiffDom h X, gradH z ∈ regSubdiff h X z)
    (hgrad_cont : ContinuousOn gradH (regSubdiffDom h X)) {x : E}
    (hx : x ∈ regSubdiffDom h X) :
    regSubdiff h X x = {gradH x + v | v ∈ polarCone X x} := by
  ext y
  constructor
  · intro hy
    refine ⟨y - gradH x, ?_, by abel⟩
    rw [mem_polarCone_iff]
    intro x' hx'
    have hxm : x = mirrorMap h X y := (mirrorMap_eq_iff_mem_regSubdiff hd hr x y).2 hy
    have hle := inner_subsel_ge_of_eq_mirrorMap hd hr hgrad_mem hgrad_cont hxm hx'
    rw [inner_sub_left]
    linarith
  · rintro ⟨v, hv, rfl⟩
    have hxX : x ∈ X := regSubdiffDom_subset h X hx
    have hgx := (mem_regSubdiff_iff h hxX).1 (hgrad_mem x hx)
    rw [mem_regSubdiff_iff h hxX]
    intro x' hx'
    rw [inner_add_left]
    linarith [hgx x' hx', hv x' hx']

end MirrorProperties

section FenchelCouplingAndUpdates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Set E} {primalNorm dualNorm : E → ℝ} {K : ℝ} {h : E → ℝ}

/-- **Nonnegativity of the Fenchel coupling** (`prop:Fench` (a), `eq:Fench-posdef`,
`Appendix/App-Mirror.tex:278`): `0 ≤ fenchCoupling h X p y` for all `p ∈ X`. -/
theorem fenchCoupling_nonneg (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) {p : E} (hp : p ∈ X) (y : E) :
    0 ≤ fenchCoupling h X p y := by
  rw [fenchCoupling_def]
  linarith [sub_le_conjReg hd hr hp y]

/-- **Positive definiteness of the Fenchel coupling** (`prop:Fench` (a), `eq:Fench-posdef`,
`Appendix/App-Mirror.tex:281`): for `p ∈ X`, `fenchCoupling h X p y = 0 ↔ p = mirrorMap h X y`. -/
theorem fenchCoupling_eq_zero_iff (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) {p : E} (hp : p ∈ X) (y : E) :
    fenchCoupling h X p y = 0 ↔ p = mirrorMap h X y := by
  rw [mirrorMap_eq_iff_mem_regSubdiff hd hr p y, regSubdiff_def,
    TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, regExt_apply_mem h hp,
    fenchelConjugate_regExt_eq_coe_conjReg hd hr y, ← EReal.coe_add, innerₗ_apply_apply,
    real_inner_comm y p, EReal.coe_eq_coe_iff, fenchCoupling_def]
  constructor <;> intro heq <;> linarith

/-- **Quadratic lower bound on the Fenchel coupling** (`prop:Fench` (b), `eq:Fench-norm`,
`Appendix/App-Mirror.tex:289`): for `p ∈ X`,
`(K / 2) * (primalNorm (mirrorMap h X y - p)) ^ 2 ≤ fenchCoupling h X p y`. -/
theorem fenchCoupling_ge_sq (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) {p : E} (hp : p ∈ X) (y : E) :
    (K / 2) * (primalNorm (mirrorMap h X y - p)) ^ 2 ≤ fenchCoupling h X p y := by
  let x := mirrorMap h X y
  have hy : y ∈ regSubdiff h X x := (mirrorMap_eq_iff_mem_regSubdiff hd hr x y).1 rfl
  have htan := regSubdiff_tangent_le hd hr hy hp
  have hconj := conjReg_eq_sub_mirrorMap hd hr y
  rw [← neg_sub x p, hd.neg_left, inner_neg_right, inner_sub_right] at htan
  rw [fenchCoupling_def, hconj]
  change (K / 2) * (primalNorm (x - p)) ^ 2 ≤ h p + (⟪y, x⟫_ℝ - h x) - ⟪y, p⟫_ℝ
  linarith

/-- **Three-point identity for the Fenchel coupling** (`lem:3point`, `eq:3point`,
`Appendix/App-Mirror.tex:378`): for `x = mirrorMap h X y`,
`F(p, y⁺) = F(p, y) + F(x, y⁺) + ⟪y⁺ - y, x - p⟫_ℝ`. -/
theorem fenchCoupling_three_point (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (p y yPlus : E) :
    fenchCoupling h X p yPlus =
      fenchCoupling h X p y + fenchCoupling h X (mirrorMap h X y) yPlus +
        ⟪yPlus - y, mirrorMap h X y - p⟫_ℝ := by
  have hconj : h (mirrorMap h X y) + conjReg h X y = ⟪y, mirrorMap h X y⟫_ℝ := by
    linarith [conjReg_eq_sub_mirrorMap hd hr y]
  rw [fenchCoupling_def, fenchCoupling_def, fenchCoupling_def,
    inner_sub_left, inner_sub_right, inner_sub_right]
  linarith

/-- **One-step Fenchel coupling identity** (`lem:onestep`, `eq:onestep1`,
`Appendix/App-Mirror.tex:432-436`): letting `x⁺ = mirrorMap h X (y + w)`,
`F(p, y + w) = F(p, y) + ⟪w, x⁺ - p⟫_ℝ - F(x⁺, y)`. -/
theorem fenchCoupling_update_eq (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (p y w : E) :
    fenchCoupling h X p (y + w) =
      fenchCoupling h X p y + ⟪w, mirrorMap h X (y + w) - p⟫_ℝ -
        fenchCoupling h X (mirrorMap h X (y + w)) y := by
  have h3 := fenchCoupling_three_point hd hr p (y + w) y
  rw [show y - (y + w) = -w by abel, inner_neg_left] at h3
  linarith

omit [FiniteDimensional ℝ E] in
private lemma peter_paul_dual (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hK : 0 < K) (u w : E) :
    ⟪w, u⟫_ℝ ≤ (K / 2) * (primalNorm u) ^ 2 + (1 / (2 * K)) * (dualNorm w) ^ 2 := by
  have hinner : ⟪w, u⟫_ℝ ≤ primalNorm u * dualNorm w := by
    rw [real_inner_comm]; exact hd.inner_le u w
  have hsq : 0 ≤ (K * primalNorm u - dualNorm w) ^ 2 / (2 * K) :=
    div_nonneg (sq_nonneg _) (by linarith)
  have halg : (K / 2) * (primalNorm u) ^ 2 + (1 / (2 * K)) * (dualNorm w) ^ 2 -
      primalNorm u * dualNorm w = (K * primalNorm u - dualNorm w) ^ 2 / (2 * K) := by
    field_simp [hK.ne']; ring
  linarith

/-- **Repaired one-step Fenchel coupling inequality** (repaired `eq:onestep2`,
`Appendix/App-Mirror.tex:438-443`): letting `x = mirrorMap h X y`,
`F(p, y + w) ≤ F(p, y) + ⟪w, x - p⟫_ℝ + (1 / (2 * K)) * (dualNorm w) ^ 2`.
(Repairs the printed typos `F(p, x)` for `F(p, y)` and `(1/2) K ‖w‖_*^2` for
`(1 / (2 * K)) ‖w‖_*^2`.) -/
theorem fenchCoupling_update_le (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (p y w : E) :
    fenchCoupling h X p (y + w) ≤
      fenchCoupling h X p y + ⟪w, mirrorMap h X y - p⟫_ℝ +
        (1 / (2 * K)) * (dualNorm w) ^ 2 := by
  let x := mirrorMap h X y
  let xPlus := mirrorMap h X (y + w)
  have heq := fenchCoupling_update_eq hd hr p y w
  have hfb : (K / 2) * (primalNorm (x - xPlus)) ^ 2 ≤ fenchCoupling h X xPlus y :=
    fenchCoupling_ge_sq hd hr (mirrorMap_mem hd hr (y + w)) y
  have hpp := peter_paul_dual hd hr.pos (xPlus - x) w
  have hsym : primalNorm (xPlus - x) = primalNorm (x - xPlus) := by
    rw [← neg_sub x xPlus, hd.neg_left]
  have hsplit : ⟪w, xPlus - p⟫_ℝ = ⟪w, x - p⟫_ℝ + ⟪w, xPlus - x⟫_ℝ := by
    rw [show xPlus - p = (x - p) + (xPlus - x) by abel, inner_add_right]
  rw [hsym] at hpp
  dsimp [x, xPlus] at heq hfb hpp hsplit ⊢
  linarith

/-- **Two-step identity (part 1)** (`lem:twostep`, `eq:twostep1`,
`Appendix/App-Mirror.tex:483-488`): for `y₁ = y + w₁`, `y₂ = y + w₂`, `x₁ = Q(y₁)`, `x₂ = Q(y₂)`,
`F(p, y₂) = F(p, y) + ⟪w₂, x₁ - p⟫_ℝ + (⟪w₂, x₂ - x₁⟫_ℝ - F(x₂, y))`. -/
theorem fenchCoupling_twostep_eq_one (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (p y w₁ w₂ : E) :
    fenchCoupling h X p (y + w₂) =
      fenchCoupling h X p y + ⟪w₂, mirrorMap h X (y + w₁) - p⟫_ℝ +
        (⟪w₂, mirrorMap h X (y + w₂) - mirrorMap h X (y + w₁)⟫_ℝ -
          fenchCoupling h X (mirrorMap h X (y + w₂)) y) := by
  have h1 := fenchCoupling_update_eq hd hr p y w₂
  have hsplit : ⟪w₂, mirrorMap h X (y + w₂) - p⟫_ℝ =
      ⟪w₂, mirrorMap h X (y + w₁) - p⟫_ℝ +
        ⟪w₂, mirrorMap h X (y + w₂) - mirrorMap h X (y + w₁)⟫_ℝ := by
    rw [show mirrorMap h X (y + w₂) - p =
      (mirrorMap h X (y + w₁) - p) + (mirrorMap h X (y + w₂) - mirrorMap h X (y + w₁)) by abel,
      inner_add_right]
  linarith

/-- **Two-step identity (part 2)** (`lem:twostep`, `eq:twostep2`,
`Appendix/App-Mirror.tex:491-496`):
`F(p, y₂) = F(p, y) + ⟪w₂, x₁ - p⟫_ℝ + ⟪w₂ - w₁, x₂ - x₁⟫_ℝ - F(x₂, y₁) - F(x₁, y)`. -/
theorem fenchCoupling_twostep_eq_two (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (p y w₁ w₂ : E) :
    fenchCoupling h X p (y + w₂) =
      fenchCoupling h X p y + ⟪w₂, mirrorMap h X (y + w₁) - p⟫_ℝ +
        ⟪w₂ - w₁, mirrorMap h X (y + w₂) - mirrorMap h X (y + w₁)⟫_ℝ -
          fenchCoupling h X (mirrorMap h X (y + w₂)) (y + w₁) -
            fenchCoupling h X (mirrorMap h X (y + w₁)) y := by
  have h1 := fenchCoupling_twostep_eq_one hd hr p y w₁ w₂
  have h3 := fenchCoupling_three_point hd hr (mirrorMap h X (y + w₂)) (y + w₁) y
  have hinner : ⟪-w₁, mirrorMap h X (y + w₁) - mirrorMap h X (y + w₂)⟫_ℝ =
      ⟪w₁, mirrorMap h X (y + w₂) - mirrorMap h X (y + w₁)⟫_ℝ := by
    rw [show mirrorMap h X (y + w₁) - mirrorMap h X (y + w₂) =
      -(mirrorMap h X (y + w₂) - mirrorMap h X (y + w₁)) by abel,
      inner_neg_left, inner_neg_right, neg_neg]
  rw [show y - (y + w₁) = -w₁ by abel, hinner] at h3
  rw [inner_sub_left]
  linarith

/-- **Two-step inequality (part 3)** (`lem:twostep`, `eq:twostep3`,
`Appendix/App-Mirror.tex:499-504`):
`F(p, y₂) ≤ F(p, y) + ⟪w₂, x₁ - p⟫_ℝ + (1 / (2 * K)) * (dualNorm (w₂ - w₁)) ^ 2`
`- (K / 2) * (primalNorm (x₁ - x)) ^ 2`. -/
theorem fenchCoupling_twostep_le (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) (p y w₁ w₂ : E) :
    fenchCoupling h X p (y + w₂) ≤
      fenchCoupling h X p y + ⟪w₂, mirrorMap h X (y + w₁) - p⟫_ℝ +
        (1 / (2 * K)) * (dualNorm (w₂ - w₁)) ^ 2 -
          (K / 2) * (primalNorm (mirrorMap h X (y + w₁) - mirrorMap h X y)) ^ 2 := by
  let x := mirrorMap h X y
  let x₁ := mirrorMap h X (y + w₁)
  let x₂ := mirrorMap h X (y + w₂)
  have h2 := fenchCoupling_twostep_eq_two hd hr p y w₁ w₂
  have hfb21 : (K / 2) * (primalNorm (x₁ - x₂)) ^ 2 ≤ fenchCoupling h X x₂ (y + w₁) :=
    fenchCoupling_ge_sq hd hr (mirrorMap_mem hd hr (y + w₂)) (y + w₁)
  have hfb10 : (K / 2) * (primalNorm (x - x₁)) ^ 2 ≤ fenchCoupling h X x₁ y :=
    fenchCoupling_ge_sq hd hr (mirrorMap_mem hd hr (y + w₁)) y
  have hpp := peter_paul_dual hd hr.pos (x₂ - x₁) (w₂ - w₁)
  have hsym21 : primalNorm (x₂ - x₁) = primalNorm (x₁ - x₂) := by
    rw [← neg_sub x₁ x₂, hd.neg_left]
  have hsym10 : primalNorm (x - x₁) = primalNorm (x₁ - x) := by
    rw [← neg_sub x₁ x, hd.neg_left]
  rw [hsym21] at hpp
  rw [hsym10] at hfb10
  dsimp [x, x₁, x₂] at h2 hfb21 hfb10 hpp ⊢
  linarith

/-- **Variational update bound under continuous subdifferential selection** (`lem:subsel-var-new`,
`eq:subsel-var-new`, `Appendix/App-Mirror.tex:547`): for any `y, y⁺ : E`, `p ∈ X`, and continuous
selection `gradH` on `regSubdiffDom h X`,
`⟪y⁺ - y, p - mirrorMap h X y⁺⟫_ℝ ≤ ⟪gradH (mirrorMap h X y⁺) - y, p - mirrorMap h X y⁺⟫_ℝ`. -/
theorem inner_sub_le_subsel_sub (hd : TauCeti.IsDualNormPair primalNorm dualNorm)
    (hr : IsRegularizer X primalNorm K h) {gradH : E → E}
    (hgrad_mem : ∀ z ∈ regSubdiffDom h X, gradH z ∈ regSubdiff h X z)
    (hgrad_cont : ContinuousOn gradH (regSubdiffDom h X)) (y yPlus : E)
    {p : E} (hp : p ∈ X) :
    ⟪yPlus - y, p - mirrorMap h X yPlus⟫_ℝ ≤
      ⟪gradH (mirrorMap h X yPlus) - y, p - mirrorMap h X yPlus⟫_ℝ := by
  have hle := inner_subsel_ge_of_eq_mirrorMap hd hr hgrad_mem hgrad_cont (y := yPlus) rfl hp
  rw [inner_sub_left, inner_sub_left]
  linarith

end FenchelCouplingAndUpdates

section Counterexample

private abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)

private def e1 (r : ℝ) : E1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ r)

private lemma e1_norm_sq (r : ℝ) : ‖e1 r‖ ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [e1, Real.norm_eq_abs, sq_abs]

private lemma e1_inner (r s : ℝ) : ⟪e1 r, e1 s⟫_ℝ = r * s := by
  rw [PiLp.inner_apply]
  simp [e1, RCLike.inner_apply, mul_comm]

private lemma isRegularizer_quarter_sq :
    IsRegularizer (Set.univ : Set E1) norm (1 / 2 : ℝ) (fun z : E1 ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2) := by
  refine ⟨⟨0, Set.mem_univ _⟩, isClosed_univ, convex_univ, by fun_prop, by norm_num, ?_⟩
  rw [TauCeti.isStronglyConvexWrt_norm_iff, strongConvexOn_iff_convex]
  have hzero : (fun x : E1 ↦ (1 / 4 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
    ext x; ring
  rw [hzero]
  exact convexOn_const 0 convex_univ

private lemma mirrorMap_quarter_sq (y : E1) :
    mirrorMap (fun z : E1 ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2) Set.univ y = (2 : ℝ) • y := by
  have hiff := (eq_mirrorMap_iff TauCeti.isDualNormPair_norm isRegularizer_quarter_sq
    ((2 : ℝ) • y) y).2
  refine (hiff ⟨Set.mem_univ _, fun z _ ↦ ?_⟩).symm
  have hsq : 0 ≤ (1 / 4 : ℝ) * ‖z - (2 : ℝ) • y‖ ^ 2 := by positivity
  have hc : ⟪z, y⟫_ℝ = ⟪y, z⟫_ℝ := real_inner_comm _ _
  have h2n : ‖(2 : ℝ) • y‖ = 2 * ‖y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
  have h2i : ⟪y, (2 : ℝ) • y⟫_ℝ = 2 * ‖y‖ ^ 2 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
  rw [norm_sub_sq_real, inner_smul_right, h2n, hc] at hsq
  rw [h2i, h2n]
  ring_nf at hsq ⊢
  linarith

private lemma conjReg_quarter_sq (y : E1) :
    conjReg (fun z : E1 ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2) Set.univ y = ‖y‖ ^ 2 := by
  rw [conjReg_eq_sub_mirrorMap TauCeti.isDualNormPair_norm isRegularizer_quarter_sq y,
    mirrorMap_quarter_sq y, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_eq_abs, abs_of_pos two_pos]
  ring

private lemma fenchCoupling_quarter_sq (p y : E1) :
    fenchCoupling (fun z : E1 ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2) Set.univ p y =
      (1 / 4 : ℝ) * ‖p‖ ^ 2 + ‖y‖ ^ 2 - ⟪y, p⟫_ℝ := by
  rw [fenchCoupling_def, conjReg_quarter_sq]

/-- **Counterexample to the literal printed `eq:onestep2`** (`Appendix/App-Mirror.tex:438-440`):
under all standing and local hypotheses of `lem:onestep`, the printed inequality
`F(p, y + w) ≤ F(p, Q(y)) + ⟪w, Q(y) - p⟫ + (1 / 2) * K * ‖w‖_* ^ 2` is false.
Counterexample: `E = EuclideanSpace ℝ (Fin 1)`, `X = Set.univ`, `primalNorm = dualNorm = norm`,
`K = 1 / 2`, `h(z) = (1 / 4) ‖z‖²`, `p = 1`, `y = 0`, `w = 2`, giving
`LHS = 9 / 4 > -3 / 4 = RHS`. -/
theorem lem_onestep_literal_false :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Set E) (primalNorm dualNorm : E → ℝ) (K : ℝ) (h : E → ℝ),
      TauCeti.IsDualNormPair primalNorm dualNorm →
      IsRegularizer X primalNorm K h →
      ∀ p ∈ X, ∀ y w : E,
        let x := mirrorMap h X y
        fenchCoupling h X p (y + w) ≤
          fenchCoupling h X p x + ⟪w, x - p⟫_ℝ + (1 / 2) * K * (dualNorm w) ^ 2) := by
  intro hfor
  have hineq := hfor (Set.univ : Set E1) norm norm (1 / 2 : ℝ)
    (fun z : E1 ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2) TauCeti.isDualNormPair_norm
    isRegularizer_quarter_sq (e1 1) (Set.mem_univ _) (0 : E1) (e1 2)
  dsimp only at hineq
  rw [zero_add, mirrorMap_quarter_sq, smul_zero, fenchCoupling_quarter_sq,
    fenchCoupling_quarter_sq, zero_sub, inner_zero_left, sub_zero, norm_zero, zero_pow two_ne_zero,
    add_zero, inner_neg_right, ← sq, e1_norm_sq, e1_norm_sq, e1_inner] at hineq
  norm_num at hineq

/-- **Counterexample to the coefficient `(1 / 2) * K * ‖w‖_* ^ 2` even after replacing
`F(p, x)` with `F(p, y)`** (`Appendix/App-Mirror.tex:440`): for `E = EuclideanSpace ℝ (Fin 1)`,
`X = Set.univ`, `primalNorm = dualNorm = norm`, `K = 1 / 2`, `h(z) = (1 / 4) ‖z‖²`, `p = 0`,
`y = 0`, `w = 1`, `F(0, 1) = 1 > 1 / 4 = F(0, 0) + ⟪1, Q(0) - 0⟫ + (1 / 2) * K * ‖1‖²`. -/
theorem lem_onestep_coeff_false :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (X : Set E) (primalNorm dualNorm : E → ℝ) (K : ℝ) (h : E → ℝ),
      TauCeti.IsDualNormPair primalNorm dualNorm →
      IsRegularizer X primalNorm K h →
      ∀ p ∈ X, ∀ y w : E,
        let x := mirrorMap h X y
        fenchCoupling h X p (y + w) ≤
          fenchCoupling h X p y + ⟪w, x - p⟫_ℝ + (1 / 2) * K * (dualNorm w) ^ 2) := by
  intro hfor
  have hineq := hfor (Set.univ : Set E1) norm norm (1 / 2 : ℝ)
    (fun z : E1 ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2) TauCeti.isDualNormPair_norm
    isRegularizer_quarter_sq (0 : E1) (Set.mem_univ _) (0 : E1) (e1 1)
  dsimp only at hineq
  rw [zero_add, mirrorMap_quarter_sq, smul_zero, fenchCoupling_quarter_sq,
    fenchCoupling_quarter_sq, sub_self, inner_zero_right, norm_zero, zero_pow two_ne_zero,
    e1_norm_sq] at hineq
  norm_num at hineq

/-- Standing-hypothesis non-vacuity witness for `App-Mirror.tex`: on the nontrivial Euclidean space
`EuclideanSpace ℝ (Fin 1)`, `(norm, norm)` is a `TauCeti.IsDualNormPair` and
`z ↦ (1 / 4) * ‖z‖ ^ 2` satisfies `IsRegularizer Set.univ norm (1 / 2)`. -/
theorem exists_regularizer_nontrivial_witness :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (_ : Nontrivial E)
      (X : Set E) (primalNorm dualNorm : E → ℝ) (K : ℝ) (h : E → ℝ),
      TauCeti.IsDualNormPair primalNorm dualNorm ∧ IsRegularizer X primalNorm K h :=
  ⟨E1, inferInstance, inferInstance, inferInstance, inferInstance, Set.univ, norm, norm,
    1 / 2, fun z : E1 ↦ (1 / 4 : ℝ) * ‖z‖ ^ 2, TauCeti.isDualNormPair_norm,
    isRegularizer_quarter_sq⟩

end Counterexample

end Papers.arxiv_2412_20203

end
