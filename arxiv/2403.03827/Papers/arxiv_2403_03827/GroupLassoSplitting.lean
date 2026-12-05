module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad, "An L-BFGS-B approach for
   linear and nonlinear system identification under $\ell_1$ and group-Lasso regularization",
   arXiv:2403.03827 (v3), https://arxiv.org/abs/2403.03827. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03827.L1Splitting
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Coordinatewise Sign-Symmetric and Group-Lasso Variable Splitting

This module formalizes the non-separable coordinatewise sign-symmetric regularization splitting
results, group-Lasso corollary, directional derivative analysis, and partial subvector splitting
in Section 3 and Appendices A.3–A.4 of Alberto Bemporad, "An L-BFGS-B approach for linear and
nonlinear system identification under $\ell_1$ and group-Lasso regularization"
(`arXiv:2403.03827v3`), under standard Lean axioms.

## Main declarations

* `IsCoordSignSymmetric`, `IsNonnegOrthantMonotone`, `symmRegPrimalObj`, `symmRegSplitObj`,
  `complementarity_of_isMinOn_symmRegSplitObj`, `lemma_r_add`,
  `isMinOn_symmRegSplitObj_of_isMinOn_symmRegPrimalObj`.
* `coordGroupL2Norm`, `groupLassoPenalty`, `groupLassoPrimalObj`, `groupLassoSplitObj`,
  `complementarity_of_isMinOn_groupLassoSplitObj`, `cor_grouplasso`.
* `hasDerivWithinAt_splitL1_left_ray`, `hasDerivWithinAt_splitL1_right_ray`,
  `hasDerivWithinAt_coordGroupL2Norm_left_ray`, `hasDerivWithinAt_coordGroupL2Norm_right_ray`,
  `not_differentiableAt_vecL1Norm_ray`, `not_differentiableAt_coordGroupL2Norm_ray`.
* `subvecSymmRegPrimalObj`, `subvecSymmRegSplitObj`, `lemma_r_add_subvector`,
  `witness_cor_grouplasso_fin2`.

## Source correspondence

In `main.tex` (`arXiv:2403.03827v3`, Section 3 and
Appendices A.3–A.4):
* Lemma 3 (`\label{lemma:r(x+y)}`, lines 373–411; `\label{eq:x-prob-2}`), Appendix A.3
  (`\label{app:lemma-r(x+y)}`, lines 1023–1050) — `IsCoordSignSymmetric`,
  `IsNonnegOrthantMonotone`, `symmRegPrimalObj`, `symmRegSplitObj`,
  `complementarity_of_isMinOn_symmRegSplitObj`, `lemma_r_add`.
* Corollary 2 (`\label{cor:grouplasso}`, lines 413–430; `\label{eq:x-grouplasso}`), Appendix A.4
  (`\label{app:cor-r(x+y)}`, lines 1052–1063) — `coordGroupL2Norm`, `groupLassoPenalty`,
  `groupLassoPrimalObj`, `groupLassoSplitObj`, `cor_grouplasso`.
* Directional derivative remark (`main.tex`, lines 432–434) and partial subvector splitting remark
  (`main.tex`, lines 435–438) — `hasDerivWithinAt_*`, `not_differentiableAt_*`,
  `lemma_r_add_subvector`.
-/

public section

namespace Papers.arxiv_2403_03827

open PaperLib
open scoped BigOperators

private lemma single_one_apply {n : ℕ} (i j : Fin n) :
    (Pi.single i (1 : ℝ) : Fin n → ℝ) j = if j = i then 1 else 0 :=
  Pi.single_apply i (1 : ℝ) j

/-! ### Non-separable coordinate-symmetric regularizers -/

section CoordinateSymmetricRegularization

variable {n : ℕ}

/-- A function $r : \mathbb{R}^n \to \mathbb{R}$ is coordinatewise sign-symmetric if
$r(x - 2 x_i e_i) = r(x)$ for all $x \in \mathbb{R}^n$ and $i \in \{1, \ldots, n\}$. -/
def IsCoordSignSymmetric (r : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (x : Fin n → ℝ) (i : Fin n), r (x - (2 * x i) • Pi.single i (1 : ℝ)) = r x

@[simp, grind =]
theorem isCoordSignSymmetric_iff {r : (Fin n → ℝ) → ℝ} :
    IsCoordSignSymmetric r ↔
      ∀ (x : Fin n → ℝ) (i : Fin n), r (x - (2 * x i) • Pi.single i (1 : ℝ)) = r x := by rfl

/-- Subtracting $2 x_i e_i$ from $x \in \mathbb{R}^n$ updates the $i$-th coordinate to $-x_i$. -/
theorem sub_two_mul_single_eq_update (x : Fin n → ℝ) (i : Fin n) :
    x - (2 * x i) • (Pi.single i (1 : ℝ) : Fin n → ℝ) = Function.update x i (-x i) := by
  ext j
  change x j - (2 * x i) * (Pi.single i (1 : ℝ) : Fin n → ℝ) j = Function.update x i (-x i) j
  rw [single_one_apply]
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte, mul_one, Function.update_self]; ring
  · simp [hji]

/-- Coordinatewise sign symmetry is equivalent to invariance under negating any single
coordinate via `Function.update x i (-x i)`. -/
theorem isCoordSignSymmetric_iff_update {r : (Fin n → ℝ) → ℝ} :
    IsCoordSignSymmetric r ↔
      ∀ (x : Fin n → ℝ) (i : Fin n), r (Function.update x i (-x i)) = r x := by
  simp only [isCoordSignSymmetric_iff, sub_two_mul_single_eq_update]

/-- A function $r : \mathbb{R}^n \to \mathbb{R}$ is nondecreasing along coordinate rays on the
nonnegative orthant if $r(x_0 + \gamma e_i) \ge r(x_0)$ for all $x_0 \ge 0$ and $\gamma \ge 0$. -/
def IsNonnegOrthantMonotone (r : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (x₀ : Fin n → ℝ), 0 ≤ x₀ →
    ∀ (i : Fin n) (γ : ℝ), 0 ≤ γ → r x₀ ≤ r (x₀ + γ • Pi.single i (1 : ℝ))

@[simp, grind =]
theorem isNonnegOrthantMonotone_iff {r : (Fin n → ℝ) → ℝ} :
    IsNonnegOrthantMonotone r ↔
      ∀ (x₀ : Fin n → ℝ), 0 ≤ x₀ →
        ∀ (i : Fin n) (γ : ℝ), 0 ≤ γ → r x₀ ≤ r (x₀ + γ • Pi.single i (1 : ℝ)) := by rfl

/-- Primal regularized objective $f(x) + r(x) + \epsilon \|x\|_1$. -/
noncomputable def symmRegPrimalObj (f r : (Fin n → ℝ) → ℝ) (ε : ℝ) (x : Fin n → ℝ) : ℝ :=
  f x + r x + ε * Matrix.vecL1Norm x

theorem symmRegPrimalObj_def (f r : (Fin n → ℝ) → ℝ) (ε : ℝ) (x : Fin n → ℝ) :
    symmRegPrimalObj f r ε x = f x + r x + ε * Matrix.vecL1Norm x := by rfl

/-- Split objective $g(y, z) = f(y - z) + r(y + z) + \epsilon \sum_{i=1}^n (y_i + z_i)$. -/
def symmRegSplitObj (f r : (Fin n → ℝ) → ℝ) (ε : ℝ) (y z : Fin n → ℝ) : ℝ :=
  f (y - z) + r (y + z) + ε * (∑ i : Fin n, (y i + z i))

theorem symmRegSplitObj_def (f r : (Fin n → ℝ) → ℝ) (ε : ℝ) (y z : Fin n → ℝ) :
    symmRegSplitObj f r ε y z = f (y - z) + r (y + z) + ε * (∑ i : Fin n, (y i + z i)) := by rfl

/-- Coordinatewise sign-symmetric functions agree on vectors with equal coordinatewise absolute
values. -/
theorem apply_eq_of_isCoordSignSymmetric_of_abs_eq {r : (Fin n → ℝ) → ℝ}
    (hsym : IsCoordSignSymmetric r) {u v : Fin n → ℝ}
    (habs : ∀ i : Fin n, |u i| = |v i|) : r u = r v := by
  have haux : ∀ (s : Finset (Fin n)) (w : Fin n → ℝ),
      (∀ i : Fin n, |w i| = |v i|) → (∀ i ∉ s, w i = v i) → r w = r v := by
    intro s; induction s using Finset.cons_induction with
    | empty => intro w _ h_out; exact congrArg r (funext fun i ↦ h_out i (Finset.notMem_empty i))
    | cons j s hj ih =>
      intro w hw_abs hw_out
      rcases abs_eq_abs.mp (hw_abs j) with hjeq | hjneg
      · exact ih w hw_abs fun i hi ↦ by
          by_cases hij : i = j
          · exact hij ▸ hjeq
          · exact hw_out i (by simp [hij, hi])
      · rw [← isCoordSignSymmetric_iff_update.mp hsym w j]
        refine ih (Function.update w j (-w j)) (fun i ↦ ?_) (fun i hi ↦ ?_)
        · by_cases hij : i = j
          · subst hij; simp [hw_abs i]
          · simp [hij, hw_abs i]
        · by_cases hij : i = j
          · subst hij; rw [Function.update_self, hjneg, neg_neg]
          · rw [Function.update_of_ne hij]; exact hw_out i (by simp [hij, hi])
  exact haux Finset.univ u habs (fun i hi ↦ False.elim (hi (Finset.mem_univ i)))

/-- If $r$ is coordinatewise sign-symmetric and $y, z \ge 0$ satisfy $y_i z_i = 0$ for all $i$,
then $r(y + z) = r(y - z)$. -/
theorem map_add_eq_map_sub_of_isCoordSignSymmetric {r : (Fin n → ℝ) → ℝ}
    (hsym : IsCoordSignSymmetric r) {y z : Fin n → ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hcompl : ∀ i : Fin n, y i * z i = 0) : r (y + z) = r (y - z) := by
  refine apply_eq_of_isCoordSignSymmetric_of_abs_eq hsym fun i ↦ ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [abs_of_nonneg (add_nonneg (hy i) (hz i))]
  exact add_eq_abs_sub_of_nonneg_of_mul_eq_zero (hy i) (hz i) (hcompl i)

/-- Under nonnegativity, complementarity $y_i z_i = 0$, and coordinatewise sign symmetry of $r$,
the split objective coincides with the primal objective at $y - z$. -/
theorem symmRegSplitObj_eq_symmRegPrimalObj_of_mul_eq_zero (f : (Fin n → ℝ) → ℝ)
    {r : (Fin n → ℝ) → ℝ} (hsym : IsCoordSignSymmetric r) (ε : ℝ) {y z : Fin n → ℝ}
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hcompl : ∀ i : Fin n, y i * z i = 0) :
    symmRegSplitObj f r ε y z = symmRegPrimalObj f r ε (y - z) := by
  rw [symmRegSplitObj_def, symmRegPrimalObj_def,
    map_add_eq_map_sub_of_isCoordSignSymmetric hsym hy hz hcompl,
    sum_add_eq_vecL1Norm_of_mul_eq_zero hy hz hcompl]

/-- Evaluating the split objective at $(\max(x, 0), \max(-x, 0))$ recovers the primal objective
at $x$ whenever $r$ is coordinatewise sign-symmetric. -/
@[grind =]
theorem symmRegSplitObj_vecPosPart_vecNegPart (f : (Fin n → ℝ) → ℝ) {r : (Fin n → ℝ) → ℝ}
    (hsym : IsCoordSignSymmetric r) (ε : ℝ) (x : Fin n → ℝ) :
    symmRegSplitObj f r ε (vecPosPart x) (vecNegPart x) = symmRegPrimalObj f r ε x := by
  rw [symmRegSplitObj_eq_symmRegPrimalObj_of_mul_eq_zero f hsym ε (vecPosPart_nonneg x)
      (vecNegPart_nonneg x) (vecPosPart_mul_vecNegPart x), vecPosPart_sub_vecNegPart]

/-- Subtracting $\delta e_i$ ($0 \le \delta \le w_i$) from $w \ge 0$ does not increase a
nonnegative-orthant-monotone regularizer $r$. -/
theorem map_sub_single_le_of_isNonnegOrthantMonotone {r : (Fin n → ℝ) → ℝ}
    (hmono : IsNonnegOrthantMonotone r) {w : Fin n → ℝ} (hw : 0 ≤ w) (i : Fin n)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδw : δ ≤ w i) :
    r (w - δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) ≤ r w := by
  have hadd : (w - δ • (Pi.single i (1 : ℝ) : Fin n → ℝ)) +
      δ • (Pi.single i (1 : ℝ) : Fin n → ℝ) = w := sub_add_cancel w _
  simpa only [hadd] using hmono _ (sub_smul_single_nonneg hw i hδw) i δ hδ0

/-- Componentwise complementarity for the split problem with convex regularizer $r$ that is
nondecreasing on the nonnegative orthant: if $\epsilon > 0$, any minimizer $(y^*, z^*)$ over
$y, z \ge 0$ satisfies $y_i^* z_i^* = 0$ for all $i$. -/
theorem complementarity_of_isMinOn_symmRegSplitObj {f r : (Fin n → ℝ) → ℝ} {ε : ℝ}
    (hconv : ConvexOn ℝ Set.univ r) (hmono : IsNonnegOrthantMonotone r) (hε : 0 < ε)
    {yStar zStar : Fin n → ℝ} (hmem : (yStar, zStar) ∈ nonnegPairSet n)
    (hmin : IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ symmRegSplitObj f r ε p.1 p.2)
      (nonnegPairSet n) (yStar, zStar)) (i : Fin n) :
    yStar i * zStar i = 0 := by
  rcases mem_nonnegPairSet_iff.mp hmem with ⟨hyStar, hzStar⟩
  by_contra hne
  have hy_pos : 0 < yStar i := lt_of_le_of_ne (hyStar i) fun h ↦ hne (by rw [← h, zero_mul])
  have hz_pos : 0 < zStar i := lt_of_le_of_ne (hzStar i) fun h ↦ hne (by rw [← h, mul_zero])
  let α : ℝ := min (yStar i) (zStar i)
  have hα_pos : 0 < α := lt_min hy_pos hz_pos
  let yBar : Fin n → ℝ := yStar - α • (Pi.single i (1 : ℝ) : Fin n → ℝ)
  let zBar : Fin n → ℝ := zStar - α • (Pi.single i (1 : ℝ) : Fin n → ℝ)
  have hBar_mem : (yBar, zBar) ∈ nonnegPairSet n := mem_nonnegPairSet_iff.mpr
    ⟨sub_smul_single_nonneg hyStar i (min_le_left _ _),
      sub_smul_single_nonneg hzStar i (min_le_right _ _)⟩
  have hsub_eq : yBar - zBar = yStar - zStar := by dsimp [yBar, zBar]; abel
  have hsum_i_pos : 0 < yStar i + zStar i := add_pos hy_pos hz_pos
  let β : ℝ := (2 * α) / (yStar i + zStar i)
  have h2α_le : 2 * α ≤ yStar i + zStar i := by
    linarith [min_le_left (yStar i) (zStar i), min_le_right (yStar i) (zStar i)]
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) (le_of_lt hsum_i_pos)
  have hβ1 : β ≤ 1 := (div_le_one hsum_i_pos).mpr h2α_le
  let w0 : Fin n → ℝ := (yStar + zStar) - (yStar i + zStar i) • (Pi.single i (1 : ℝ) : Fin n → ℝ)
  have hcomb : (1 - β) • (yStar + zStar) + β • w0 = yBar + zBar := by
    ext j
    have hne_sum : yStar i + zStar i ≠ 0 := ne_of_gt hsum_i_pos
    change (1 - (2 * α) / (yStar i + zStar i)) * (yStar j + zStar j) +
      ((2 * α) / (yStar i + zStar i)) * (w0 j) = yBar j + zBar j
    dsimp [w0, yBar, zBar]; rw [single_one_apply]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, mul_one]; field_simp; ring
    · simp only [hji, ↓reduceIte, mul_zero, sub_zero]; ring
  have hjensen := hconv.2 (Set.mem_univ (yStar + zStar)) (Set.mem_univ w0)
    (sub_nonneg.mpr hβ1) hβ0 (sub_add_cancel 1 β)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hjensen
  have hw0_le : r w0 ≤ r (yStar + zStar) :=
    map_sub_single_le_of_isNonnegOrthantMonotone hmono (add_nonneg hyStar hzStar) i
      (le_of_lt hsum_i_pos) (le_refl _)
  have hr_le : r (yBar + zBar) ≤ r (yStar + zStar) := hjensen.trans (by nlinarith)
  have hsum_eq :
      (∑ j : Fin n, (yBar j + zBar j)) = (∑ j : Fin n, (yStar j + zStar j)) - 2 * α := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_sub_single_eq yStar i α, sum_sub_single_eq zStar i α]; ring
  have hobj_lt : symmRegSplitObj f r ε yBar zBar < symmRegSplitObj f r ε yStar zStar := by
    rw [symmRegSplitObj_def, symmRegSplitObj_def, hsub_eq, hsum_eq]; nlinarith
  exact not_lt_of_ge (isMinOn_iff.mp hmin (yBar, zBar) hBar_mem) hobj_lt

/-- Primal optimality of $x^* = y^* - z^*$ for $\min_x f(x) + r(x) + \epsilon \|x\|_1$ with
convex coordinatewise sign-symmetric, nonnegative-orthant-monotone $r$. -/
theorem isMinOn_symmRegPrimalObj_sub_of_isMinOn_symmRegSplitObj {f r : (Fin n → ℝ) → ℝ} {ε : ℝ}
    (hconv : ConvexOn ℝ Set.univ r) (hsym : IsCoordSignSymmetric r)
    (hmono : IsNonnegOrthantMonotone r) (hε : 0 < ε)
    {yStar zStar : Fin n → ℝ} (hmem : (yStar, zStar) ∈ nonnegPairSet n)
    (hmin : IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ symmRegSplitObj f r ε p.1 p.2)
      (nonnegPairSet n) (yStar, zStar)) :
    IsMinOn (symmRegPrimalObj f r ε) Set.univ (yStar - zStar) := by
  rcases mem_nonnegPairSet_iff.mp hmem with ⟨hyStar, hzStar⟩
  have hcompl := complementarity_of_isMinOn_symmRegSplitObj hconv hmono hε hmem hmin
  rw [isMinOn_iff]; intro x _
  have hStar_eq :=
    symmRegSplitObj_eq_symmRegPrimalObj_of_mul_eq_zero f hsym ε hyStar hzStar hcompl
  have hx_eq := symmRegSplitObj_vecPosPart_vecNegPart f hsym ε x
  have hle :=
    isMinOn_iff.mp hmin (vecPosPart x, vecNegPart x) (vecPosPart_NegPart_mem_nonnegPairSet x)
  linarith

/-- **Lemma 3**: If
$r : \mathbb{R}^n \to \mathbb{R}$ is convex, coordinatewise sign-symmetric, and nondecreasing on the
nonnegative orthant, and $\epsilon > 0$, then any minimizer $(y^*, z^*)$ of
$f(y - z) + r(y + z) + \epsilon \sum_i (y_i + z_i)$ over $y, z \ge 0$ satisfies $y_i^* z_i^* = 0$
for all $i$ and yields a global minimizer $x^* = y^* - z^*$ of $f(x) + r(x) + \epsilon \|x\|_1$. -/
theorem lemma_r_add {f r : (Fin n → ℝ) → ℝ} {ε : ℝ}
    (hconv : ConvexOn ℝ Set.univ r) (hsym : IsCoordSignSymmetric r)
    (hmono : IsNonnegOrthantMonotone r) (hε : 0 < ε)
    {yStar zStar : Fin n → ℝ} (hmem : (yStar, zStar) ∈ nonnegPairSet n)
    (hmin : IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ symmRegSplitObj f r ε p.1 p.2)
      (nonnegPairSet n) (yStar, zStar)) :
    (∀ i : Fin n, yStar i * zStar i = 0) ∧
      IsMinOn (symmRegPrimalObj f r ε) Set.univ (yStar - zStar) :=
  ⟨complementarity_of_isMinOn_symmRegSplitObj hconv hmono hε hmem hmin,
    isMinOn_symmRegPrimalObj_sub_of_isMinOn_symmRegSplitObj hconv hsym hmono hε hmem hmin⟩

/-- If $r$ is coordinatewise sign-symmetric and nondecreasing on the nonnegative orthant, then
$r(y - z) \le r(y + z)$ for all $y, z \ge 0$. -/
theorem map_sub_le_map_add_of_symm_of_mono {r : (Fin n → ℝ) → ℝ}
    (hsym : IsCoordSignSymmetric r) (hmono : IsNonnegOrthantMonotone r)
    {y z : Fin n → ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) : r (y - z) ≤ r (y + z) := by
  let absVec : Fin n → ℝ := fun i ↦ |y i - z i|
  rw [apply_eq_of_isCoordSignSymmetric_of_abs_eq hsym (v := absVec) fun i ↦ by simp [absVec]]
  have haux : ∀ (s : Finset (Fin n)) (w : Fin n → ℝ),
      0 ≤ w → (∀ i ∈ s, w i ≤ y i + z i) →
      r w ≤ r (fun i ↦ if i ∈ s then y i + z i else w i) := by
    intro s; induction s using Finset.cons_induction with
    | empty => intro w _ _; simp
    | cons j s hj ih =>
      intro w hw hle
      let w' : Fin n → ℝ := w + ((y j + z j) - w j) • (Pi.single j (1 : ℝ) : Fin n → ℝ)
      have hstep1 : r w ≤ r w' :=
        hmono w hw j ((y j + z j) - w j) (sub_nonneg.mpr (hle j (Finset.mem_cons_self j s)))
      have hw'_nonneg : 0 ≤ w' := fun i ↦ by
        dsimp [w']; rw [single_one_apply]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, mul_one, add_sub_cancel]; exact add_nonneg (hy i) (hz i)
        · simp only [hij, ↓reduceIte, mul_zero, add_zero]; exact hw i
      have hw'_le : ∀ i ∈ s, w' i ≤ y i + z i := fun i hi ↦ by
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        dsimp [w']; rw [single_one_apply]; simp only [hij, ↓reduceIte, mul_zero, add_zero]
        exact hle i (Finset.mem_cons_of_mem hi)
      have htarget : (fun i ↦ if i ∈ s then y i + z i else w' i) =
          (fun i ↦ if i ∈ Finset.cons j s hj then y i + z i else w i) := by
        ext i; dsimp [w']; rw [single_one_apply]
        by_cases hij : i = j <;> simp [hij, hj]
      exact hstep1.trans (htarget ▸ ih w' hw'_nonneg hw'_le)
  have hle_all : ∀ i ∈ (Finset.univ : Finset (Fin n)), absVec i ≤ y i + z i := fun i _ ↦ by
    simpa [absVec, abs_of_nonneg (hy i), abs_of_nonneg (hz i)] using abs_sub (y i) (z i)
  have hres := haux Finset.univ absVec (fun i ↦ abs_nonneg _) hle_all
  have huniv : (fun i ↦ if i ∈ (Finset.univ : Finset (Fin n)) then y i + z i else absVec i) =
      y + z := funext fun i ↦ by simp
  rwa [huniv] at hres

/-- Converse lifting: if $x^*$ globally minimizes $f(x) + r(x) + \epsilon \|x\|_1$ on
$\mathbb{R}^n$, then $(\max(x^*, 0), \max(-x^*, 0))$ minimizes the split objective over
$y, z \ge 0$. -/
theorem isMinOn_symmRegSplitObj_of_isMinOn_symmRegPrimalObj {f r : (Fin n → ℝ) → ℝ} {ε : ℝ}
    (hsym : IsCoordSignSymmetric r) (hmono : IsNonnegOrthantMonotone r) (hε : 0 ≤ ε)
    {xStar : Fin n → ℝ} (hmin : IsMinOn (symmRegPrimalObj f r ε) Set.univ xStar) :
    IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ symmRegSplitObj f r ε p.1 p.2)
      (nonnegPairSet n) (vecPosPart xStar, vecNegPart xStar) := by
  rw [isMinOn_iff]; rintro ⟨y, z⟩ hmem
  rcases mem_nonnegPairSet_iff.mp hmem with ⟨hy, hz⟩
  dsimp only at hy hz ⊢
  rw [symmRegSplitObj_vecPosPart_vecNegPart f hsym ε xStar]
  have hprimal_le := isMinOn_iff.mp hmin (y - z) (Set.mem_univ _)
  have hr_le := map_sub_le_map_add_of_symm_of_mono hsym hmono hy hz
  have hl1_le : Matrix.vecL1Norm (y - z) ≤ ∑ i : Fin n, (y i + z i) := by
    rw [Matrix.vecL1Norm_def]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa [abs_of_nonneg (hy i), abs_of_nonneg (hz i)] using abs_sub (y i) (z i)
  simp only [symmRegPrimalObj_def, symmRegSplitObj_def] at hprimal_le ⊢
  nlinarith

end CoordinateSymmetricRegularization

/-! ### Group-Lasso regularization -/

section GroupLasso

variable {n ng : ℕ}

/-- Euclidean norm $\|I_s x\|_2 = \sqrt{\sum_{j \in s} x_j^2}$ on a coordinate group $s$. -/
noncomputable def coordGroupL2Norm (s : Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ j ∈ s, x j ^ 2)

theorem coordGroupL2Norm_def (s : Finset (Fin n)) (x : Fin n → ℝ) :
    coordGroupL2Norm s x = Real.sqrt (∑ j ∈ s, x j ^ 2) := by rfl

/-- Group-Lasso penalty $\tau_g \sum_{i=1}^{n_g} \|I_i x\|_2$ for groups $J_1, \ldots, J_{n_g}$. -/
noncomputable def groupLassoPenalty (τg : ℝ) (J : Fin ng → Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  τg * ∑ i : Fin ng, coordGroupL2Norm (J i) x

theorem groupLassoPenalty_def (τg : ℝ) (J : Fin ng → Finset (Fin n)) (x : Fin n → ℝ) :
    groupLassoPenalty τg J x = τg * ∑ i : Fin ng, coordGroupL2Norm (J i) x := by rfl

/-- Primal group-Lasso objective $f(x) + \epsilon \|x\|_1 + \tau_g \sum_{i=1}^{n_g} \|I_i x\|_2$. -/
noncomputable def groupLassoPrimalObj (f : (Fin n → ℝ) → ℝ) (ε τg : ℝ)
    (J : Fin ng → Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  f x + ε * Matrix.vecL1Norm x + groupLassoPenalty τg J x

theorem groupLassoPrimalObj_def (f : (Fin n → ℝ) → ℝ) (ε τg : ℝ)
    (J : Fin ng → Finset (Fin n)) (x : Fin n → ℝ) :
    groupLassoPrimalObj f ε τg J x =
      f x + ε * Matrix.vecL1Norm x + groupLassoPenalty τg J x := by rfl

/-- Split group-Lasso objective
$f(y - z) + \epsilon \sum_{j=1}^n (y_j + z_j) + \tau_g \sum_{i=1}^{n_g} \|I_i(y + z)\|_2$. -/
noncomputable def groupLassoSplitObj (f : (Fin n → ℝ) → ℝ) (ε τg : ℝ)
    (J : Fin ng → Finset (Fin n)) (y z : Fin n → ℝ) : ℝ :=
  f (y - z) + ε * (∑ j : Fin n, (y j + z j)) + groupLassoPenalty τg J (y + z)

theorem groupLassoSplitObj_def (f : (Fin n → ℝ) → ℝ) (ε τg : ℝ)
    (J : Fin ng → Finset (Fin n)) (y z : Fin n → ℝ) :
    groupLassoSplitObj f ε τg J y z =
      f (y - z) + ε * (∑ j : Fin n, (y j + z j)) + groupLassoPenalty τg J (y + z) := by rfl

/-- `groupLassoPrimalObj` coincides with `symmRegPrimalObj` up to addition order. -/
theorem groupLassoPrimalObj_eq_symmRegPrimalObj (f : (Fin n → ℝ) → ℝ) (ε τg : ℝ)
    (J : Fin ng → Finset (Fin n)) (x : Fin n → ℝ) :
    groupLassoPrimalObj f ε τg J x = symmRegPrimalObj f (groupLassoPenalty τg J) ε x := by
  rw [groupLassoPrimalObj_def, symmRegPrimalObj_def]; ring

/-- `groupLassoSplitObj` coincides with `symmRegSplitObj` up to addition order. -/
theorem groupLassoSplitObj_eq_symmRegSplitObj (f : (Fin n → ℝ) → ℝ) (ε τg : ℝ)
    (J : Fin ng → Finset (Fin n)) (y z : Fin n → ℝ) :
    groupLassoSplitObj f ε τg J y z = symmRegSplitObj f (groupLassoPenalty τg J) ε y z := by
  rw [groupLassoSplitObj_def, symmRegSplitObj_def]; ring

@[simp]
theorem coordGroupL2Norm_nonneg (s : Finset (Fin n)) (x : Fin n → ℝ) :
    0 ≤ coordGroupL2Norm s x := Real.sqrt_nonneg _

@[simp]
theorem coordGroupL2Norm_zero (s : Finset (Fin n)) :
    coordGroupL2Norm s (0 : Fin n → ℝ) = 0 := by simp [coordGroupL2Norm_def]

/-- Triangle inequality $\|I_s(x + y)\|_2 \le \|I_s x\|_2 + \|I_s y\|_2$. -/
theorem coordGroupL2Norm_add_le (s : Finset (Fin n)) (x y : Fin n → ℝ) :
    coordGroupL2Norm s (x + y) ≤ coordGroupL2Norm s x + coordGroupL2Norm s y := by
  rw [coordGroupL2Norm_def, coordGroupL2Norm_def, coordGroupL2Norm_def]
  have hx0 : 0 ≤ ∑ j ∈ s, x j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j)
  have hy0 : 0 ≤ ∑ j ∈ s, y j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg (y j)
  have hcs : ∑ j ∈ s, x j * y j ≤ Real.sqrt (∑ j ∈ s, x j ^ 2) * Real.sqrt (∑ j ∈ s, y j ^ 2) :=
    (le_abs_self _).trans <| by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hx0]
      exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq s x y)
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  have hexpand : (∑ j ∈ s, (x + y) j ^ 2) =
      (∑ j ∈ s, x j ^ 2) + 2 * (∑ j ∈ s, x j * y j) + (∑ j ∈ s, y j ^ 2) := by
    have hpt : ∀ j ∈ s, (x + y) j ^ 2 = x j ^ 2 + 2 * (x j * y j) + y j ^ 2 := fun j _ ↦ by
      simp only [Pi.add_apply]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexpand]; nlinarith [Real.sq_sqrt hx0, Real.sq_sqrt hy0]

/-- Positive homogeneity: $\|I_s(\alpha x)\|_2 = \alpha \|I_s x\|_2$ for $\alpha \ge 0$. -/
theorem coordGroupL2Norm_smul_of_nonneg (s : Finset (Fin n)) {α : ℝ} (hα : 0 ≤ α)
    (x : Fin n → ℝ) : coordGroupL2Norm s (α • x) = α * coordGroupL2Norm s x := by
  rw [coordGroupL2Norm_def, coordGroupL2Norm_def]
  have hsum : (∑ j ∈ s, (α • x) j ^ 2) = α ^ 2 * ∑ j ∈ s, x j ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα]

/-- Each group Euclidean seminorm $x \mapsto \|I_s x\|_2$ is convex on $\mathbb{R}^n$. -/
theorem convexOn_coordGroupL2Norm (s : Finset (Fin n)) :
    ConvexOn ℝ Set.univ (coordGroupL2Norm s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ (coordGroupL2Norm_add_le s _ _).trans_eq ?_⟩
  simp [coordGroupL2Norm_smul_of_nonneg s ha, coordGroupL2Norm_smul_of_nonneg s hb, smul_eq_mul]

/-- The group-Lasso penalty $\tau_g \sum_{i=1}^{n_g} \|I_i x\|_2$ is convex for $\tau_g \ge 0$. -/
theorem convexOn_groupLassoPenalty {τg : ℝ} (hτg : 0 ≤ τg) (J : Fin ng → Finset (Fin n)) :
    ConvexOn ℝ Set.univ (groupLassoPenalty τg J) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [groupLassoPenalty_def, smul_eq_mul]
  have hsum : (∑ i : Fin ng, coordGroupL2Norm (J i) (a • x + b • y)) ≤
      ∑ i : Fin ng, (a * coordGroupL2Norm (J i) x + b * coordGroupL2Norm (J i) y) :=
    Finset.sum_le_sum fun i _ ↦ by
      simpa only [smul_eq_mul] using
        (convexOn_coordGroupL2Norm (J i)).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hlin : τg * (∑ i : Fin ng, (a * coordGroupL2Norm (J i) x + b * coordGroupL2Norm (J i) y)) =
      a * (τg * ∑ i : Fin ng, coordGroupL2Norm (J i) x) +
        b * (τg * ∑ i : Fin ng, coordGroupL2Norm (J i) y) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [← hlin]; exact mul_le_mul_of_nonneg_left hsum hτg

/-- Each group Euclidean seminorm $x \mapsto \|I_s x\|_2$ is coordinatewise sign-symmetric. -/
theorem isCoordSignSymmetric_coordGroupL2Norm (s : Finset (Fin n)) :
    IsCoordSignSymmetric (coordGroupL2Norm s) := by
  rw [isCoordSignSymmetric_iff_update]; intro x i
  simp only [coordGroupL2Norm_def]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i <;> simp [hji]

/-- The group-Lasso penalty is coordinatewise sign-symmetric. -/
theorem isCoordSignSymmetric_groupLassoPenalty (τg : ℝ) (J : Fin ng → Finset (Fin n)) :
    IsCoordSignSymmetric (groupLassoPenalty τg J) := fun x k ↦ by
  simp only [groupLassoPenalty_def]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ isCoordSignSymmetric_coordGroupL2Norm (J i) x k

/-- Each group Euclidean seminorm is nondecreasing along coordinate rays on the nonnegative
orthant. -/
theorem isNonnegOrthantMonotone_coordGroupL2Norm (s : Finset (Fin n)) :
    IsNonnegOrthantMonotone (coordGroupL2Norm s) := fun x₀ hx₀ i γ hγ ↦ by
  simp only [coordGroupL2Norm_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  change x₀ j ^ 2 ≤ (x₀ j + γ * (Pi.single i (1 : ℝ) : Fin n → ℝ) j) ^ 2
  rw [single_one_apply]
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte, mul_one]; have hx₀j : 0 ≤ x₀ j := hx₀ j; nlinarith
  · simp [hji]

/-- The group-Lasso penalty is nondecreasing along coordinate rays on the nonnegative orthant
for $\tau_g \ge 0$. -/
theorem isNonnegOrthantMonotone_groupLassoPenalty {τg : ℝ} (hτg : 0 ≤ τg)
    (J : Fin ng → Finset (Fin n)) :
    IsNonnegOrthantMonotone (groupLassoPenalty τg J) := fun x₀ hx₀ k γ hγ ↦ by
  simp only [groupLassoPenalty_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ isNonnegOrthantMonotone_coordGroupL2Norm (J i) x₀ hx₀ k γ hγ) hτg

/-- Any minimizer $(y^*, z^*)$ of the split group-Lasso objective over $y, z \ge 0$ with
$\tau_g > 0$ and $\epsilon > 0$ satisfies complementarity $y_j^* z_j^* = 0$ for all $j$. -/
theorem complementarity_of_isMinOn_groupLassoSplitObj {f : (Fin n → ℝ) → ℝ} {ε τg : ℝ}
    {J : Fin ng → Finset (Fin n)} (hτg : 0 < τg) (hε : 0 < ε)
    {yStar zStar : Fin n → ℝ} (hmem : (yStar, zStar) ∈ nonnegPairSet n)
    (hmin : IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ groupLassoSplitObj f ε τg J p.1 p.2)
      (nonnegPairSet n) (yStar, zStar)) (j : Fin n) :
    yStar j * zStar j = 0 :=
  complementarity_of_isMinOn_symmRegSplitObj (convexOn_groupLassoPenalty (le_of_lt hτg) J)
    (isNonnegOrthantMonotone_groupLassoPenalty (le_of_lt hτg) J) hε hmem
    (by simpa only [← groupLassoSplitObj_eq_symmRegSplitObj] using hmin) j

/-- **Corollary 2**: For $\tau_g > 0$ and
$\epsilon > 0$, if $(y^*, z^*)$ minimizes the split group-Lasso objective over $y, z \ge 0$, then
$x^* = y^* - z^*$ globally minimizes the primal group-Lasso objective
$f(x) + \epsilon \|x\|_1 + \tau_g \sum_{i=1}^{n_g} \|I_i x\|_2$. -/
theorem cor_grouplasso {f : (Fin n → ℝ) → ℝ} {ε τg : ℝ}
    {J : Fin ng → Finset (Fin n)} (hτg : 0 < τg) (hε : 0 < ε)
    {yStar zStar : Fin n → ℝ} (hmem : (yStar, zStar) ∈ nonnegPairSet n)
    (hmin : IsMinOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ groupLassoSplitObj f ε τg J p.1 p.2)
      (nonnegPairSet n) (yStar, zStar)) :
    IsMinOn (groupLassoPrimalObj f ε τg J) Set.univ (yStar - zStar) := by
  have hprimal := isMinOn_symmRegPrimalObj_sub_of_isMinOn_symmRegSplitObj
    (convexOn_groupLassoPenalty (le_of_lt hτg) J) (isCoordSignSymmetric_groupLassoPenalty τg J)
    (isNonnegOrthantMonotone_groupLassoPenalty (le_of_lt hτg) J) hε hmem
    (by simpa only [← groupLassoSplitObj_eq_symmRegSplitObj] using hmin)
  have hfun : symmRegPrimalObj f (groupLassoPenalty τg J) ε = groupLassoPrimalObj f ε τg J :=
    funext fun x ↦ (groupLassoPrimalObj_eq_symmRegPrimalObj f ε τg J x).symm
  rwa [hfun] at hprimal

end GroupLasso

/-! ### One-sided versus two-sided directional derivatives at the origin -/

section DirectionalDerivatives

variable {n : ℕ}

/-- Evaluating the $\ell_1$ norm along the $i$-th coordinate axis gives $\|\alpha e_i\|_1 =
|\alpha|$. -/
theorem vecL1Norm_smul_single (α : ℝ) (i : Fin n) :
    Matrix.vecL1Norm (α • (Pi.single i (1 : ℝ) : Fin n → ℝ)) = |α| := by
  rw [Matrix.vecL1Norm_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ i))

/-- Evaluating a group Euclidean seminorm along the $i$-th coordinate axis ($i \in s$) gives
$\|I_s(\alpha e_i)\|_2 = |\alpha|$. -/
@[simp, grind =]
theorem coordGroupL2Norm_smul_single_of_mem {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s)
    (α : ℝ) : coordGroupL2Norm s (α • (Pi.single i (1 : ℝ) : Fin n → ℝ)) = |α| := by
  rw [coordGroupL2Norm_def]
  have hsum : (∑ j ∈ s, (α • (Pi.single i (1 : ℝ) : Fin n → ℝ)) j ^ 2) = α ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hnot; exact False.elim (hnot hi)
  rw [hsum, Real.sqrt_sq_eq_abs]

/-- Along $y = \alpha e_i$, $z = 0$ ($\alpha \ge 0$), the right-hand directional derivative at
$\alpha = 0$ of $\tau \sum_j (y_j + z_j)$ exists and equals $\tau$. -/
theorem hasDerivWithinAt_splitL1_left_ray (τ : ℝ) (i : Fin n) :
    HasDerivWithinAt (fun α : ℝ ↦
      τ * ∑ j : Fin n, ((α • Pi.single i (1 : ℝ) : Fin n → ℝ) j + (0 : Fin n → ℝ) j))
      τ (Set.Ici 0) 0 := by
  have hfun : (fun α : ℝ ↦
      τ * ∑ j : Fin n, ((α • Pi.single i (1 : ℝ) : Fin n → ℝ) j + (0 : Fin n → ℝ) j)) =
      fun α : ℝ ↦ τ * α := by ext α; simp [Pi.single_apply]
  rw [hfun]; simpa using (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).const_mul τ

/-- Along $y = 0$, $z = \alpha e_i$ ($\alpha \ge 0$), the right-hand directional derivative at
$\alpha = 0$ of $\tau \sum_j (y_j + z_j)$ exists and equals $\tau$. -/
theorem hasDerivWithinAt_splitL1_right_ray (τ : ℝ) (i : Fin n) :
    HasDerivWithinAt (fun α : ℝ ↦
      τ * ∑ j : Fin n, ((0 : Fin n → ℝ) j + (α • Pi.single i (1 : ℝ) : Fin n → ℝ) j))
      τ (Set.Ici 0) 0 := by
  have hfun : (fun α : ℝ ↦
      τ * ∑ j : Fin n, ((0 : Fin n → ℝ) j + (α • Pi.single i (1 : ℝ) : Fin n → ℝ) j)) =
      fun α : ℝ ↦ τ * α := by ext α; simp [Pi.single_apply]
  rw [hfun]; simpa using (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).const_mul τ

/-- Along $y = \alpha e_i$, $z = 0$ ($\alpha \ge 0$, $i \in s$), the right-hand directional
derivative at $\alpha = 0$ of $\|I_s(y + z)\|_2$ exists and equals $1$. -/
theorem hasDerivWithinAt_coordGroupL2Norm_left_ray {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) :
    HasDerivWithinAt
      (fun α : ℝ ↦ coordGroupL2Norm s ((α • Pi.single i (1 : ℝ)) + 0)) 1 (Set.Ici 0) 0 := by
  refine (hasDerivWithinAt_id 0 (Set.Ici 0)).congr_of_mem (fun α hα ↦ ?_)
    (Set.mem_Ici.mpr (le_refl 0))
  rw [add_zero, coordGroupL2Norm_smul_single_of_mem hi, abs_of_nonneg hα]; rfl

/-- Along $y = 0$, $z = \alpha e_i$ ($\alpha \ge 0$, $i \in s$), the right-hand directional
derivative at $\alpha = 0$ of $\|I_s(y + z)\|_2$ exists and equals $1$. -/
theorem hasDerivWithinAt_coordGroupL2Norm_right_ray {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) :
    HasDerivWithinAt
      (fun α : ℝ ↦ coordGroupL2Norm s (0 + (α • Pi.single i (1 : ℝ)))) 1 (Set.Ici 0) 0 := by
  refine (hasDerivWithinAt_id 0 (Set.Ici 0)).congr_of_mem (fun α hα ↦ ?_)
    (Set.mem_Ici.mpr (le_refl 0))
  rw [zero_add, coordGroupL2Norm_smul_single_of_mem hi, abs_of_nonneg hα]; rfl

private lemma not_differentiableAt_abs_zero : ¬ DifferentiableAt ℝ (fun α : ℝ ↦ |α|) 0 := by
  intro hdiff
  have hd := hdiff.hasDerivAt
  have h0_Ici : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (le_refl 0)
  have h0_Iic : (0 : ℝ) ∈ Set.Iic (0 : ℝ) := Set.mem_Iic.mpr (le_refl 0)
  have hd1 := (uniqueDiffOn_Ici 0 0 h0_Ici).eq hd.hasDerivWithinAt <|
    (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).congr_of_mem (fun α hα ↦ abs_of_nonneg hα) h0_Ici
  have hd2 := (uniqueDiffOn_Iic 0 0 h0_Iic).eq hd.hasDerivWithinAt <|
    (hasDerivWithinAt_id (0 : ℝ) (Set.Iic 0)).neg.congr_of_mem (fun α hα ↦ abs_of_nonpos hα) h0_Iic
  have hval := congrArg (fun L ↦ L (1 : ℝ)) (hd1.symm.trans hd2)
  norm_num at hval

/-- Without sign restrictions on $x$, $\alpha \mapsto \|\alpha e_i\|_1$ is not differentiable at
$\alpha = 0$. -/
theorem not_differentiableAt_vecL1Norm_ray (i : Fin n) :
    ¬ DifferentiableAt ℝ (fun α : ℝ ↦ Matrix.vecL1Norm (α • Pi.single i (1 : ℝ))) 0 := by
  simpa only [vecL1Norm_smul_single] using not_differentiableAt_abs_zero

/-- Without sign restrictions on $x$, $\alpha \mapsto \|I_s(\alpha e_i)\|_2$ ($i \in s$) is not
differentiable at $\alpha = 0$. -/
theorem not_differentiableAt_coordGroupL2Norm_ray {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) :
    ¬ DifferentiableAt ℝ (fun α : ℝ ↦ coordGroupL2Norm s (α • Pi.single i (1 : ℝ))) 0 := by
  simpa only [coordGroupL2Norm_smul_single_of_mem hi] using not_differentiableAt_abs_zero

end DirectionalDerivatives

/-! ### Partial variable splitting on a regularized subvector -/

section SubvectorSplitting

variable {nI nU : ℕ}

/-- Primal objective $f(x_I, x_U) + r(x_I) + \epsilon \|x_I\|_1$ when only $x_I$ is regularized. -/
noncomputable def subvecSymmRegPrimalObj (f : (Fin nI → ℝ) → (Fin nU → ℝ) → ℝ)
    (r : (Fin nI → ℝ) → ℝ) (ε : ℝ) (xI : Fin nI → ℝ) (xU : Fin nU → ℝ) : ℝ :=
  symmRegPrimalObj (fun x ↦ f x xU) r ε xI

theorem subvecSymmRegPrimalObj_def (f : (Fin nI → ℝ) → (Fin nU → ℝ) → ℝ)
    (r : (Fin nI → ℝ) → ℝ) (ε : ℝ) (xI : Fin nI → ℝ) (xU : Fin nU → ℝ) :
    subvecSymmRegPrimalObj f r ε xI xU = f xI xU + r xI + ε * Matrix.vecL1Norm xI := by rfl

/-- Split objective $f(y_I - z_I, x_U) + r(y_I + z_I) + \epsilon \sum_i (y_{I,i} + z_{I,i})$. -/
def subvecSymmRegSplitObj (f : (Fin nI → ℝ) → (Fin nU → ℝ) → ℝ)
    (r : (Fin nI → ℝ) → ℝ) (ε : ℝ) (yI zI : Fin nI → ℝ) (xU : Fin nU → ℝ) : ℝ :=
  symmRegSplitObj (fun x ↦ f x xU) r ε yI zI

theorem subvecSymmRegSplitObj_def (f : (Fin nI → ℝ) → (Fin nU → ℝ) → ℝ)
    (r : (Fin nI → ℝ) → ℝ) (ε : ℝ) (yI zI : Fin nI → ℝ) (xU : Fin nU → ℝ) :
    subvecSymmRegSplitObj f r ε yI zI xU =
      f (yI - zI) xU + r (yI + zI) + ε * (∑ i : Fin nI, (yI i + zI i)) := by rfl

/-- Partial subvector splitting extension of **Lemma 3** (`\label{lemma:r(x+y)}`,
`main.tex:435–438`): any minimizer $(y_I^*, z_I^*, x_U^*)$ with $y_I^*, z_I^* \ge 0$ satisfies
$y_{I,i}^* z_{I,i}^* = 0$ and yields a primal minimizer $(y_I^* - z_I^*, x_U^*)$. -/
theorem lemma_r_add_subvector {f : (Fin nI → ℝ) → (Fin nU → ℝ) → ℝ}
    {r : (Fin nI → ℝ) → ℝ} {ε : ℝ}
    (hconv : ConvexOn ℝ Set.univ r) (hsym : IsCoordSignSymmetric r)
    (hmono : IsNonnegOrthantMonotone r) (hε : 0 < ε)
    {yIStar zIStar : Fin nI → ℝ} {xUStar : Fin nU → ℝ}
    (hmem : (yIStar, zIStar, xUStar) ∈ subvecNonnegSet nI nU)
    (hmin : IsMinOn (fun p : (Fin nI → ℝ) × (Fin nI → ℝ) × (Fin nU → ℝ) ↦
      subvecSymmRegSplitObj f r ε p.1 p.2.1 p.2.2)
      (subvecNonnegSet nI nU) (yIStar, zIStar, xUStar)) :
    (∀ i : Fin nI, yIStar i * zIStar i = 0) ∧
      IsMinOn (fun p : (Fin nI → ℝ) × (Fin nU → ℝ) ↦ subvecSymmRegPrimalObj f r ε p.1 p.2)
        Set.univ (yIStar - zIStar, xUStar) := by
  rcases mem_subvecNonnegSet_iff.mp hmem with ⟨hyIStar, hzIStar⟩
  have hmin_slice : IsMinOn (fun p : (Fin nI → ℝ) × (Fin nI → ℝ) ↦
      symmRegSplitObj (fun x ↦ f x xUStar) r ε p.1 p.2) (nonnegPairSet nI) (yIStar, zIStar) := by
    rw [isMinOn_iff]; rintro ⟨yI, zI⟩ hp
    rcases mem_nonnegPairSet_iff.mp hp with ⟨hyI, hzI⟩
    exact isMinOn_iff.mp hmin (yI, zI, xUStar) (mem_subvecNonnegSet_iff.mpr ⟨hyI, hzI⟩)
  have hcompl := complementarity_of_isMinOn_symmRegSplitObj hconv hmono hε
    (mem_nonnegPairSet_iff.mpr ⟨hyIStar, hzIStar⟩) hmin_slice
  refine ⟨hcompl, ?_⟩
  rw [isMinOn_iff]; rintro ⟨xI, xU⟩ _
  have hStar_eq := symmRegSplitObj_eq_symmRegPrimalObj_of_mul_eq_zero (fun x ↦ f x xUStar) hsym ε
    hyIStar hzIStar hcompl
  have hx_eq := symmRegSplitObj_vecPosPart_vecNegPart (fun x ↦ f x xU) hsym ε xI
  have hle := isMinOn_iff.mp hmin (vecPosPart xI, vecNegPart xI, xU)
    (mem_subvecNonnegSet_iff.mpr ⟨vecPosPart_nonneg xI, vecNegPart_nonneg xI⟩)
  simp only [subvecSymmRegPrimalObj_def, subvecSymmRegSplitObj_def,
    symmRegSplitObj_def, symmRegPrimalObj_def] at hStar_eq hx_eq hle ⊢
  linarith

end SubvectorSplitting

/-! ### Non-separable two-dimensional group-Lasso non-vacuity witness -/

section NonVacuityWitness

/-- Two-dimensional linear loss $f(x) = -4 x_0 + 5 x_1$ for the group-Lasso witness. -/
def witnessGroupLassoLoss (x : Fin 2 → ℝ) : ℝ := -4 * x 0 + 5 * x 1

theorem witnessGroupLassoLoss_def (x : Fin 2 → ℝ) :
    witnessGroupLassoLoss x = -4 * x 0 + 5 * x 1 := by rfl

/-- Single non-separable two-coordinate group $J_0 = \{0, 1\} \subseteq \mathrm{Fin}\, 2$. -/
def witnessGroupLassoGroups (_ : Fin 1) : Finset (Fin 2) := Finset.univ

theorem witnessGroupLassoGroups_def :
    witnessGroupLassoGroups = fun (_ : Fin 1) ↦ (Finset.univ : Finset (Fin 2)) := by rfl

@[simp]
theorem witnessGroupLassoGroups_apply (i : Fin 1) :
    witnessGroupLassoGroups i = Finset.univ := by rfl

/-- Optimal positive part $y^* = (3, 0) \in \mathbb{R}^2$ for the group-Lasso witness. -/
def witnessGroupLassoYStar : Fin 2 → ℝ := fun i ↦ if i = 0 then (3 : ℝ) else 0

theorem witnessGroupLassoYStar_def :
    witnessGroupLassoYStar = fun i : Fin 2 ↦ if i = 0 then (3 : ℝ) else 0 := by rfl

@[simp]
theorem witnessGroupLassoYStar_apply (i : Fin 2) :
    witnessGroupLassoYStar i = if i = 0 then (3 : ℝ) else 0 := by rfl

/-- Optimal negative part $z^* = (0, 4) \in \mathbb{R}^2$ for the group-Lasso witness. -/
def witnessGroupLassoZStar : Fin 2 → ℝ := fun i ↦ if i = 0 then (0 : ℝ) else 4

theorem witnessGroupLassoZStar_def :
    witnessGroupLassoZStar = fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 4 := by rfl

@[simp]
theorem witnessGroupLassoZStar_apply (i : Fin 2) :
    witnessGroupLassoZStar i = if i = 0 then (0 : ℝ) else 4 := by rfl

/-- Genuinely non-separable two-dimensional non-vacuity witness for group-Lasso splitting:
with $J_0 = \{0, 1\}$, $\epsilon = 1$, and $\tau_g = 5$, $(y^*, z^*) = ((3, 0), (0, 4))$ globally
minimizes the split objective, satisfies $y_i^* z_i^* = 0$, and recovers the primal global
minimizer $x^* = (3, -4)$ with $\|x^*\|_2 = 5$. -/
theorem witness_cor_grouplasso_fin2 :
    (witnessGroupLassoYStar, witnessGroupLassoZStar) ∈ nonnegPairSet 2 ∧
      witnessGroupLassoYStar ≠ 0 ∧ witnessGroupLassoZStar ≠ 0 ∧
      (witnessGroupLassoGroups 0).card = 2 ∧
      (∀ i : Fin 2, witnessGroupLassoYStar i * witnessGroupLassoZStar i = 0) ∧
      IsMinOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        groupLassoSplitObj witnessGroupLassoLoss 1 5 witnessGroupLassoGroups p.1 p.2)
        (nonnegPairSet 2) (witnessGroupLassoYStar, witnessGroupLassoZStar) ∧
      IsMinOn (groupLassoPrimalObj witnessGroupLassoLoss 1 5 witnessGroupLassoGroups) Set.univ
        (witnessGroupLassoYStar - witnessGroupLassoZStar) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hmem : (witnessGroupLassoYStar, witnessGroupLassoZStar) ∈ nonnegPairSet 2 := by
    rw [mem_nonnegPairSet_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      · fin_cases i <;> simp only [Pi.zero_apply, witnessGroupLassoYStar_apply,
          witnessGroupLassoZStar_apply] <;> norm_num
  have hy_ne : witnessGroupLassoYStar ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp only [witnessGroupLassoYStar_apply, Pi.zero_apply, ↓reduceIte] at h0; norm_num at h0
  have hz_ne : witnessGroupLassoZStar ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp only [witnessGroupLassoZStar_apply, Pi.zero_apply, h10, ↓reduceIte] at h1; norm_num at h1
  have hcard : (witnessGroupLassoGroups 0).card = 2 := by
    rw [witnessGroupLassoGroups_apply]; decide
  have hmin_split : IsMinOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      groupLassoSplitObj witnessGroupLassoLoss 1 5 witnessGroupLassoGroups p.1 p.2)
      (nonnegPairSet 2) (witnessGroupLassoYStar, witnessGroupLassoZStar) := by
    rw [isMinOn_iff]; rintro ⟨y, z⟩ hp
    rcases mem_nonnegPairSet_iff.mp hp with ⟨hy, hz⟩
    have hy0 : 0 ≤ y 0 := hy 0; have hy1 : 0 ≤ y 1 := hy 1
    have hz0 : 0 ≤ z 0 := hz 0; have hz1 : 0 ≤ z 1 := hz 1
    dsimp only
    simp only [groupLassoSplitObj_def, witnessGroupLassoLoss_def, groupLassoPenalty_def,
      Fin.sum_univ_one, Fin.sum_univ_two, witnessGroupLassoGroups_apply, coordGroupL2Norm_def,
      Pi.sub_apply, Pi.add_apply, witnessGroupLassoYStar_apply, witnessGroupLassoZStar_apply,
      ↓reduceIte, h10]
    have hsqrt25 : Real.sqrt ((3 + 0 : ℝ) ^ 2 + (0 + 4 : ℝ) ^ 2) = 5 := by
      have h25 : (3 + 0 : ℝ) ^ 2 + (0 + 4 : ℝ) ^ 2 = 5 ^ 2 := by norm_num
      rw [h25, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    rw [hsqrt25]
    set a : ℝ := y 0 + z 0
    set b : ℝ := y 1 + z 1
    have hcs : 3 * a + 4 * b ≤ 5 * Real.sqrt (a ^ 2 + b ^ 2) := by
      have hsq : (3 * a + 4 * b) ^ 2 ≤ (5 * Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (4 * a - 3 * b)]
      exact le_of_sq_le_sq hsq (by positivity)
    linarith
  have hτg : (0 : ℝ) < 5 := by norm_num
  exact ⟨hmem, hy_ne, hz_ne, hcard,
    complementarity_of_isMinOn_groupLassoSplitObj hτg zero_lt_one hmem hmin_split, hmin_split,
    cor_grouplasso hτg zero_lt_one hmem hmin_split⟩

end NonVacuityWitness

end Papers.arxiv_2403_03827

end
