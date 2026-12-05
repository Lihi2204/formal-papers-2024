module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Andrea Cristofari,
   Vyacheslav Kungurtsev, Francesco Rinaldi, "Probabilistic Iterative Hard Thresholding for
   Sparse Learning", arXiv:2409.01413, https://arxiv.org/abs/2409.01413. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01413.Background

/-!
# PIHT Clipped Step, Pseudo Hard Thresholding, and Linear Model Descent

This module formalizes the Probabilistic Iterative Hard Thresholding (PIHT) clipped gradient step
construction, the Pseudo Hard Thresholding (PHT) operator, the first-order linear model and
predicted model decrease, and the Beck–Eldar / subspace-preserving descent inequalities in Lean
with standard axioms.

## Main declarations

- **Clipped gradient step and Pseudo Hard Thresholding**:
  `Papers.arxiv_2409_01413.clippedStepScale`,
  `Papers.arxiv_2409_01413.pihtClippedPoint`,
  `Papers.arxiv_2409_01413.pseudoHardThreshold`,
  `Papers.arxiv_2409_01413.pihtTrialPoint`,
  `Papers.arxiv_2409_01413.pihtTrialPoint_mem_sparseProj`,
  `Papers.arxiv_2409_01413.norm_pihtTrialPoint_sub_le`.
- **Linear model and descent inequalities**:
  `Papers.arxiv_2409_01413.linearModel`,
  `Papers.arxiv_2409_01413.predictedDecrease`,
  `Papers.arxiv_2409_01413.inner_pihtTrialPoint_sub_le_max`,
  `Papers.arxiv_2409_01413.inner_pihtTrialPoint_sub_le`,
  `Papers.arxiv_2409_01413.predictedDecrease_pihtTrialPoint_ge`,
  `Papers.arxiv_2409_01413.inner_pihtTrialPoint_sub_le_of_subset`.

## Source correspondence

Corresponds to `main_rev_coap.tex` (`arXiv:2409.01413`), Section 3
(`\label{sec:algorithm}`, lines 373–451):
- `\label{eq:sigk}`: `clippedStepScale`, `pihtClippedPoint`.
- `\label{eq:pshtk}`: `pseudoHardThreshold`, `pseudoHardThreshold_isMin`.
- `\label{xk_proj}`, `\label{x_hataltin}`: `pihtTrialPoint`, `pihtTrialPoint_apply`.
- `\label{eq:htil}`, `\label{eq:desc}`: `linearModel`, `predictedDecrease`,
  `inner_pihtTrialPoint_sub_le_max`, `inner_pihtTrialPoint_sub_le`,
  `inner_pihtTrialPoint_sub_le_of_subset`.

## Implementation notes

- In `\eqref{eq:desc}` (lines 436–451), the stated descent bound with constant $1 / \alpha$
  holds when $I_{\mathcal{I}}(x_k) \subseteq I_k$ (`inner_pihtTrialPoint_sub_le_of_subset`);
  when support indices change ($x_k \in C_K$, $I_k$ top-$K$ of $|x_k - \tau_k g_k|$), the sharp
  Beck–Eldar constant is $1 / (2 \alpha)$ (`inner_pihtTrialPoint_sub_le`).
- In `\eqref{eq:sigk}`, `clippedStepScale` explicitly guards $\alpha \le 0$ and $g = 0$ (returning
  $\alpha$ for $\alpha \ge 0$ and $g = 0$ without dividing by zero).
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2409_01413

/-! ### 1. Clipped gradient step, Pseudo Hard Thresholding, and trial points -/

section ClippedStepAndPHT

/-- Clipped stepsize scale $\tau(\alpha, \delta, g) = \alpha \min\{1, \delta / (\alpha \|g\|)\}$
for $\alpha > 0$ and $g \ne 0$, guarded to equal $\alpha$ when $g = 0$ (or $\alpha = 0$) with
$\alpha \ge 0$, and $0$ when $\alpha < 0$. -/
noncomputable def clippedStepScale {n : ℕ} (α δ : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 0 < α ∧ g ≠ 0 then α * min 1 (δ / (α * ‖g‖)) else if 0 ≤ α then α else 0

/-- Definitional unfolding of `clippedStepScale`. -/
lemma clippedStepScale_def {n : ℕ} (α δ : ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    clippedStepScale α δ g =
      if 0 < α ∧ g ≠ 0 then α * min 1 (δ / (α * ‖g‖)) else if 0 ≤ α then α else 0 := by rfl

lemma clippedStepScale_zero_of_nonneg {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (δ : ℝ) :
    clippedStepScale α δ (0 : EuclideanSpace ℝ (Fin n)) = α := by simp [clippedStepScale_def, hα]

lemma clippedStepScale_zero_smul {n : ℕ} (α δ : ℝ) :
    clippedStepScale α δ (0 : EuclideanSpace ℝ (Fin n)) •
      (0 : EuclideanSpace ℝ (Fin n)) = 0 := by simp

lemma clippedStepScale_zero_mul_norm {n : ℕ} (α δ : ℝ) :
    clippedStepScale α δ (0 : EuclideanSpace ℝ (Fin n)) *
      ‖(0 : EuclideanSpace ℝ (Fin n))‖ = 0 := by simp

private lemma clippedStepScale_eq_mul_min {n : ℕ} {α δ : ℝ} (hα : 0 < α)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    clippedStepScale α δ g = α * min 1 (δ / (α * ‖g‖)) := by
  rw [clippedStepScale_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hα, hg⟩ h)]

lemma clippedStepScale_nonneg {n : ℕ} {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (g : EuclideanSpace ℝ (Fin n)) : 0 ≤ clippedStepScale α δ g := by
  rw [clippedStepScale_def]
  split_ifs
  · exact mul_nonneg hα (le_min zero_le_one (div_nonneg hδ (mul_nonneg hα (norm_nonneg g))))
  · exact hα

lemma clippedStepScale_pos {n : ℕ} {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) : 0 < clippedStepScale α δ g := by
  rw [clippedStepScale_eq_mul_min hα hg]
  exact mul_pos hα (lt_min zero_lt_one (div_pos hδ (mul_pos hα (norm_pos_iff.mpr hg))))

lemma clippedStepScale_le {n : ℕ} {α δ : ℝ} (hα : 0 ≤ α) (g : EuclideanSpace ℝ (Fin n)) :
    clippedStepScale α δ g ≤ α := by
  rw [clippedStepScale_def]
  split_ifs
  · exact mul_le_of_le_one_right hα (min_le_left _ _)
  · exact le_rfl

lemma clippedStepScale_eq_div_of_le {n : ℕ} {α δ : ℝ} (hα : 0 < α)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) (hle : δ ≤ α * ‖g‖) :
    clippedStepScale α δ g = δ / ‖g‖ := by
  have hgn : ‖g‖ ≠ 0 := (norm_pos_iff.mpr hg).ne'
  have hmin : δ / (α * ‖g‖) ≤ 1 := (div_le_one (mul_pos hα (norm_pos_iff.mpr hg))).mpr hle
  rw [clippedStepScale_eq_mul_min hα hg, min_eq_right hmin]
  field_simp [hα.ne', hgn]

lemma clippedStepScale_eq_self_of_le {n : ℕ} {α δ : ℝ} (hα : 0 < α)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) (hle : α * ‖g‖ ≤ δ) :
    clippedStepScale α δ g = α := by
  have hmin : 1 ≤ δ / (α * ‖g‖) := (one_le_div (mul_pos hα (norm_pos_iff.mpr hg))).mpr hle
  rw [clippedStepScale_eq_mul_min hα hg, min_eq_left hmin, mul_one]

/-- Norm bound $\tau(\alpha, \delta, g) \|g\| \le \delta$ for $\alpha \ge 0$ and $\delta \ge 0$,
valid even when $g = 0$. -/
theorem clippedStepScale_mul_norm_le {n : ℕ} {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (g : EuclideanSpace ℝ (Fin n)) : clippedStepScale α δ g * ‖g‖ ≤ δ := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp [clippedStepScale_def, hδ]
  · rcases eq_or_ne g 0 with rfl | hg
    · simpa using hδ
    · have hgn : ‖g‖ ≠ 0 := (norm_pos_iff.mpr hg).ne'
      rw [clippedStepScale_eq_mul_min hα_pos hg]
      calc α * min 1 (δ / (α * ‖g‖)) * ‖g‖
          ≤ α * (δ / (α * ‖g‖)) * ‖g‖ := by gcongr; exact min_le_right _ _
        _ = δ := by field_simp [hα_pos.ne', hgn]

/-- Euclidean norm bound on the clipped negative gradient step:
$\|\tau(\alpha, \delta, g) g\| \le \delta$. -/
theorem norm_clippedStepScale_smul_le {n : ℕ} {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (g : EuclideanSpace ℝ (Fin n)) : ‖clippedStepScale α δ g • g‖ ≤ δ := by
  rw [norm_smul, Real.norm_of_nonneg (clippedStepScale_nonneg hα hδ g)]
  exact clippedStepScale_mul_norm_le hα hδ g

/-- Exact inverse formula for the positive clipped step scale:
$\tau(\alpha, \delta, g)^{-1} = \frac{1}{\alpha} \max\left\{1, \frac{\alpha \|g\|}{\delta}\right\}$
when $\alpha > 0$, $\delta > 0$, and $g \ne 0$. -/
theorem clippedStepScale_inv_eq {n : ℕ} {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    (clippedStepScale α δ g)⁻¹ = (1 / α) * max 1 (α * ‖g‖ / δ) := by
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
  rcases le_total (α * ‖g‖) δ with hle | hge
  · rw [clippedStepScale_eq_self_of_le hα hg hle, max_eq_left ((div_le_one hδ).mpr hle),
      mul_one, one_div]
  · rw [clippedStepScale_eq_div_of_le hα hg hge, max_eq_right ((one_le_div hδ).mpr hge), inv_div]
    field_simp [hα.ne', hδ.ne', hgn.ne']

/-- The unprojected clipped gradient point
$x - \alpha \min\{1, \delta / (\alpha \|g\|)\} g$. -/
noncomputable def pihtClippedPoint {n : ℕ} (α δ : ℝ)
    (x g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x - clippedStepScale α δ g • g

/-- Definitional unfolding of `pihtClippedPoint`. -/
lemma pihtClippedPoint_def {n : ℕ} (α δ : ℝ) (x g : EuclideanSpace ℝ (Fin n)) :
    pihtClippedPoint α δ x g = x - clippedStepScale α δ g • g := by rfl

@[simp, grind =]
lemma pihtClippedPoint_apply {n : ℕ} (α δ : ℝ) (x g : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    pihtClippedPoint α δ x g i = x i - clippedStepScale α δ g * g i := by
  simp [pihtClippedPoint_def]

@[simp]
lemma pihtClippedPoint_zero_grad {n : ℕ} (α δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pihtClippedPoint α δ x 0 = x := by simp [pihtClippedPoint_def]

lemma norm_pihtClippedPoint_sub_le {n : ℕ} {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (x g : EuclideanSpace ℝ (Fin n)) : ‖pihtClippedPoint α δ x g - x‖ ≤ δ := by
  rw [pihtClippedPoint_def, sub_sub_cancel_left, norm_neg]
  exact norm_clippedStepScale_smul_le hα hδ g

/-- The Pseudo Hard Thresholding operator $\mathbf{PHT}_I(v) = P_I(v)$, projecting $v$ onto the
coordinate subspace supported in $I \subseteq \mathrm{Fin}\,n$. -/
def pseudoHardThreshold {n : ℕ} (I : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  subspaceProj I v

/-- Definitional unfolding of `pseudoHardThreshold`. -/
lemma pseudoHardThreshold_def {n : ℕ} (I : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    pseudoHardThreshold I v = subspaceProj I v := by rfl

@[simp, grind =]
lemma pseudoHardThreshold_eq_subspaceProj {n : ℕ} (I : Finset (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    pseudoHardThreshold I v = subspaceProj I v := by rfl

lemma pseudoHardThreshold_apply {n : ℕ} (I : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : pseudoHardThreshold I v i = if i ∈ I then v i else 0 := by simp

/-- Variational optimality of `pseudoHardThreshold`: $\mathbf{PHT}_I(v)$ vanishes outside $I$
and minimizes $\|v - w\|$ over all vectors $w$ vanishing outside $I$. -/
theorem pseudoHardThreshold_isMin {n : ℕ} (I : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)) :
    (∀ i ∉ I, pseudoHardThreshold I v i = 0) ∧
      ∀ w : EuclideanSpace ℝ (Fin n), (∀ i ∉ I, w i = 0) →
        ‖v - pseudoHardThreshold I v‖ ≤ ‖v - w‖ :=
  ⟨fun i hi ↦ by simp [hi], fun _ hw ↦ by
    simpa [pseudoHardThreshold_eq_subspaceProj] using norm_sub_subspaceProj_le I v hw⟩

/-- The PIHT trial point $\hat{x}_k = P_{I_k}(x_k - \tau_k g_k)$ obtained by applying
Pseudo Hard Thresholding on support $I$ to the clipped gradient point. -/
noncomputable def pihtTrialPoint {n : ℕ} (α δ : ℝ) (I : Finset (Fin n))
    (x g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  subspaceProj I (pihtClippedPoint α δ x g)

/-- Definitional unfolding of `pihtTrialPoint`. -/
lemma pihtTrialPoint_def {n : ℕ} (α δ : ℝ) (I : Finset (Fin n))
    (x g : EuclideanSpace ℝ (Fin n)) :
    pihtTrialPoint α δ I x g = subspaceProj I (pihtClippedPoint α δ x g) := by rfl

@[simp, grind =]
lemma pihtTrialPoint_apply {n : ℕ} (α δ : ℝ) (I : Finset (Fin n))
    (x g : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    pihtTrialPoint α δ I x g i =
      if i ∈ I then x i - clippedStepScale α δ g * g i else 0 := by
  rw [pihtTrialPoint_def, subspaceProj_apply, pihtClippedPoint_apply]

lemma pihtTrialPoint_eq_pseudoHardThreshold {n : ℕ} (α δ : ℝ) (I : Finset (Fin n))
    (x g : EuclideanSpace ℝ (Fin n)) :
    pihtTrialPoint α δ I x g = pseudoHardThreshold I (pihtClippedPoint α δ x g) := by rfl

/-- When $I = \mathrm{topKIndices}\,K\,\sigma$ for a magnitude-sorting permutation $\sigma$ of
the clipped point, the PIHT trial point is an exact hard-thresholding projection onto $C_K$. -/
theorem pihtTrialPoint_mem_sparseProj {n K : ℕ} (hKn : K ≤ n) {α δ : ℝ}
    {x g : EuclideanSpace ℝ (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sortingPerms (absVec (pihtClippedPoint α δ x g))) :
    pihtTrialPoint α δ (topKIndices K σ) x g ∈ sparseProj K (pihtClippedPoint α δ x g) :=
  (mem_sparseProj_iff_exists_sortingPerm hKn).mpr ⟨σ, hσ, rfl⟩

/-- Whenever $|I| \le K$, `pihtTrialPoint α δ I x g` lies in `sparseSet n K`. -/
theorem pihtTrialPoint_mem_sparseSet {n K : ℕ} {α δ : ℝ} {I : Finset (Fin n)}
    (hI : I.card ≤ K) (x g : EuclideanSpace ℝ (Fin n)) :
    pihtTrialPoint α δ I x g ∈ sparseSet n K :=
  subspaceProj_mem_sparseSet hI (pihtClippedPoint α δ x g)

/-- For every permutation $\sigma$, `pihtTrialPoint α δ (topKIndices K σ) x g` lies in
`sparseSet n K`. -/
theorem pihtTrialPoint_topKIndices_mem_sparseSet {n K : ℕ} (α δ : ℝ)
    (σ : Equiv.Perm (Fin n)) (x g : EuclideanSpace ℝ (Fin n)) :
    pihtTrialPoint α δ (topKIndices K σ) x g ∈ sparseSet n K :=
  pihtTrialPoint_mem_sparseSet ((card_topKIndices σ).trans_le (min_le_left K n)) x g

lemma subspaceProj_pihtTrialPoint_sub_eq {n : ℕ} (α δ : ℝ) (I : Finset (Fin n))
    (x g : EuclideanSpace ℝ (Fin n)) :
    subspaceProj I (pihtTrialPoint α δ I x g - x) =
      -(clippedStepScale α δ g • subspaceProj I g) := by
  rw [subspaceProj_sub, pihtTrialPoint_def, subspaceProj_idem, pihtClippedPoint_def,
    subspaceProj_sub, subspaceProj_smul]
  abel

/-- On any coordinate subset $I$, the projected step satisfies
$\|P_I(\hat{x} - x)\| \le \delta$ for $\alpha \ge 0$ and $\delta \ge 0$. -/
theorem norm_subspaceProj_pihtTrialPoint_sub_le {n : ℕ} {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (I : Finset (Fin n)) (x g : EuclideanSpace ℝ (Fin n)) :
    ‖subspaceProj I (pihtTrialPoint α δ I x g - x)‖ ≤ δ := by
  rw [subspaceProj_pihtTrialPoint_sub_eq, norm_neg, norm_smul,
    Real.norm_of_nonneg (clippedStepScale_nonneg hα hδ g)]
  exact (mul_le_mul_of_nonneg_left (norm_subspaceProj_le I g)
    (clippedStepScale_nonneg hα hδ g)).trans (clippedStepScale_mul_norm_le hα hδ g)

/-- Lower bound $\tau(\alpha, \delta, g) \|P_I(g)\| \le \|x - \hat{x}\|$ for any subset $I$. -/
theorem clippedStepScale_mul_norm_subspaceProj_le_norm_sub_pihtTrialPoint {n : ℕ} {α δ : ℝ}
    (hα : 0 ≤ α) (hδ : 0 ≤ δ) (I : Finset (Fin n)) (x g : EuclideanSpace ℝ (Fin n)) :
    clippedStepScale α δ g * ‖subspaceProj I g‖ ≤ ‖x - pihtTrialPoint α δ I x g‖ := by
  have hnorm : clippedStepScale α δ g * ‖subspaceProj I g‖ =
      ‖subspaceProj I (pihtTrialPoint α δ I x g - x)‖ := by
    rw [subspaceProj_pihtTrialPoint_sub_eq, norm_neg, norm_smul,
      Real.norm_of_nonneg (clippedStepScale_nonneg hα hδ g)]
  rw [hnorm, norm_sub_rev]
  exact norm_subspaceProj_le I _

/-- Full-step radius bound $\|\hat{x} - x\| \le 2\delta$ for $x \in C_K$, $\alpha \ge 0$,
$\delta \ge 0$, and $I = \mathrm{topKIndices}\,K\,\sigma$ sorting $|x - \tau g|$. -/
theorem norm_pihtTrialPoint_sub_le {n K : ℕ} (hKn : K ≤ n) {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    {x g : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sparseSet n K) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sortingPerms (absVec (pihtClippedPoint α δ x g))) :
    ‖pihtTrialPoint α δ (topKIndices K σ) x g - x‖ ≤ 2 * δ := by
  set u := pihtClippedPoint α δ x g
  set xHat := pihtTrialPoint α δ (topKIndices K σ) x g
  have hdist_u : ‖xHat - u‖ ≤ ‖x - u‖ :=
    (mem_sparseProj_iff.mp (pihtTrialPoint_mem_sparseProj hKn hσ)).2 x hx
  have hux : ‖u - x‖ ≤ δ := norm_pihtClippedPoint_sub_le hα hδ x g
  have hxu : ‖x - u‖ ≤ δ := by simpa [norm_sub_rev] using hux
  calc ‖xHat - x‖
      = ‖(xHat - u) + (u - x)‖ := by congr 1; abel
    _ ≤ ‖xHat - u‖ + ‖u - x‖ := norm_add_le _ _
    _ ≤ 2 * δ := by linarith

/-- When $I_{\mathcal{I}}(x) \subseteq I$, the step $\hat{x} - x$ equals
$-\tau(\alpha, \delta, g) P_I(g)$. -/
lemma pihtTrialPoint_sub_eq_of_subset {n : ℕ} (α δ : ℝ) {I : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hsub : inactiveSet x ⊆ I)
    (g : EuclideanSpace ℝ (Fin n)) :
    pihtTrialPoint α δ I x g - x = -(clippedStepScale α δ g • subspaceProj I g) := by
  ext i
  by_cases hi : i ∈ I
  · simp [hi]
  · have hxi : x i = 0 := by
      by_contra hnz
      exact hi (hsub (mem_inactiveSet_iff.mpr hnz))
    simp [hi, hxi]

/-- When $g = 0$ and $x \in C_K$, sorting $|x|$ keeps all nonzero entries of $x$ inside
`topKIndices K σ`, so the PIHT trial point equals $x$. -/
lemma pihtTrialPoint_eq_self_of_zero_grad {n K : ℕ} {α δ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sparseSet n K) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sortingPerms (absVec (pihtClippedPoint α δ x 0))) :
    pihtTrialPoint α δ (topKIndices K σ) x 0 = x := by
  rw [pihtClippedPoint_zero_grad] at hσ
  have hdiff := pihtTrialPoint_sub_eq_of_subset α δ
    (inactiveSet_subset_topKIndices_of_mem_sortingPerms_absVec hx hσ)
    (0 : EuclideanSpace ℝ (Fin n))
  simp only [subspaceProj_zero, smul_zero, neg_zero] at hdiff
  exact sub_eq_zero.mp hdiff

end ClippedStepAndPHT

/-! ### 2. Linear model, predicted decrease, and descent bounds -/

section LinearModelAndDescent

/-- First-order linear model $h(y) = f(x) + \langle g, y - x \rangle$. -/
noncomputable def linearModel {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + ⟪g, y - x⟫_ℝ

/-- Definitional unfolding of `linearModel`. -/
lemma linearModel_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g y : EuclideanSpace ℝ (Fin n)) : linearModel f x g y = f x + ⟪g, y - x⟫_ℝ := by rfl

@[simp]
lemma linearModel_self {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x g : EuclideanSpace ℝ (Fin n)) : linearModel f x g x = f x := by simp [linearModel_def]

/-- Predicted model decrease $-\langle g, \hat{x} - x \rangle = h(x) - h(\hat{x})$. -/
noncomputable def predictedDecrease {n : ℕ} (g x xHat : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -⟪g, xHat - x⟫_ℝ

/-- Definitional unfolding of `predictedDecrease`. -/
lemma predictedDecrease_def {n : ℕ} (g x xHat : EuclideanSpace ℝ (Fin n)) :
    predictedDecrease g x xHat = -⟪g, xHat - x⟫_ℝ := by rfl

@[simp]
lemma predictedDecrease_self {n : ℕ} (g x : EuclideanSpace ℝ (Fin n)) :
    predictedDecrease g x x = 0 := by simp [predictedDecrease_def]

lemma linearModel_sub_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g x xHat : EuclideanSpace ℝ (Fin n)) :
    linearModel f x g x - linearModel f x g xHat = predictedDecrease g x xHat := by
  rw [linearModel_self, linearModel_def, predictedDecrease_def]; ring

lemma linearModel_sub_self_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g x xHat : EuclideanSpace ℝ (Fin n)) :
    linearModel f x g xHat - linearModel f x g x = ⟪g, xHat - x⟫_ℝ := by
  rw [linearModel_self, linearModel_def]; ring

/-- General Beck–Eldar descent bound for the PIHT trial point with exact clipping factor:
$\langle g, \hat{x} - x \rangle \le -\frac{1}{2\alpha} \max\{1, \alpha \|g\| / \delta\}
\|\hat{x} - x\|^2$. -/
theorem inner_pihtTrialPoint_sub_le_max {n K : ℕ} (hKn : K ≤ n) {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) {x g : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sparseSet n K)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sortingPerms (absVec (pihtClippedPoint α δ x g))) :
    ⟪g, pihtTrialPoint α δ (topKIndices K σ) x g - x⟫_ℝ ≤
      -(1 / (2 * α)) * max 1 (α * ‖g‖ / δ) *
        ‖pihtTrialPoint α δ (topKIndices K σ) x g - x‖ ^ 2 := by
  rcases eq_or_ne g 0 with rfl | hg
  · rw [pihtTrialPoint_eq_self_of_zero_grad hx hσ]; simp
  · set xHat := pihtTrialPoint α δ (topKIndices K σ) x g
    set τ := clippedStepScale α δ g
    set u := pihtClippedPoint α δ x g
    have hτ : 0 < τ := clippedStepScale_pos hα hδ hg
    have hsq : ‖xHat - u‖ ^ 2 ≤ ‖x - u‖ ^ 2 :=
      (mem_sparseProj_iff_sq.mp (pihtTrialPoint_mem_sparseProj hKn hσ)).2 x hx
    have hxHat_u : xHat - u = (xHat - x) + τ • g := by
      change xHat - (x - τ • g) = (xHat - x) + τ • g; abel
    have hx_u : x - u = τ • g := by change x - (x - τ • g) = τ • g; abel
    rw [hxHat_u, hx_u, norm_add_sq_real, real_inner_smul_right, real_inner_comm] at hsq
    have hdiv : ⟪g, xHat - x⟫_ℝ ≤ -(τ⁻¹ / 2) * ‖xHat - x‖ ^ 2 := by
      have h2τ : 0 < 2 * τ := by positivity
      calc ⟪g, xHat - x⟫_ℝ
          = (2 * τ * ⟪g, xHat - x⟫_ℝ) / (2 * τ) := by field_simp [hτ.ne']
        _ ≤ (-‖xHat - x‖ ^ 2) / (2 * τ) := div_le_div_of_nonneg_right (by linarith) h2τ.le
        _ = -(τ⁻¹ / 2) * ‖xHat - x‖ ^ 2 := by field_simp [hτ.ne']
    have hinv : -(τ⁻¹ / 2) = -(1 / (2 * α)) * max 1 (α * ‖g‖ / δ) := by
      rw [show τ = clippedStepScale α δ g from rfl, clippedStepScale_inv_eq hα hδ hg]; ring
    rwa [hinv] at hdiv

/-- General Beck–Eldar descent bound for the PIHT trial point:
$\langle g, \hat{x} - x \rangle \le -\frac{1}{2\alpha} \|\hat{x} - x\|^2$. -/
theorem inner_pihtTrialPoint_sub_le {n K : ℕ} (hKn : K ≤ n) {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) {x g : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sparseSet n K)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sortingPerms (absVec (pihtClippedPoint α δ x g))) :
    ⟪g, pihtTrialPoint α δ (topKIndices K σ) x g - x⟫_ℝ ≤
      -(1 / (2 * α)) * ‖pihtTrialPoint α δ (topKIndices K σ) x g - x‖ ^ 2 := by
  have h1 := inner_pihtTrialPoint_sub_le_max hKn hα hδ hx hσ
  have hcoef : (1 / (2 * α)) * 1 ≤ (1 / (2 * α)) * max 1 (α * ‖g‖ / δ) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  nlinarith [sq_nonneg ‖pihtTrialPoint α δ (topKIndices K σ) x g - x‖]

theorem linearModel_pihtTrialPoint_sub_le_max {n K : ℕ} (hKn : K ≤ n) {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x g : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sparseSet n K) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sortingPerms (absVec (pihtClippedPoint α δ x g))) :
    linearModel f x g (pihtTrialPoint α δ (topKIndices K σ) x g) - linearModel f x g x ≤
      -(1 / (2 * α)) * max 1 (α * ‖g‖ / δ) *
        ‖pihtTrialPoint α δ (topKIndices K σ) x g - x‖ ^ 2 := by
  rw [linearModel_sub_self_eq]; exact inner_pihtTrialPoint_sub_le_max hKn hα hδ hx hσ

theorem linearModel_pihtTrialPoint_sub_le {n K : ℕ} (hKn : K ≤ n) {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x g : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sparseSet n K) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sortingPerms (absVec (pihtClippedPoint α δ x g))) :
    linearModel f x g (pihtTrialPoint α δ (topKIndices K σ) x g) - linearModel f x g x ≤
      -(1 / (2 * α)) * ‖pihtTrialPoint α δ (topKIndices K σ) x g - x‖ ^ 2 := by
  rw [linearModel_sub_self_eq]; exact inner_pihtTrialPoint_sub_le hKn hα hδ hx hσ

theorem predictedDecrease_pihtTrialPoint_ge_sq {n K : ℕ} (hKn : K ≤ n) {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) {x g : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sparseSet n K)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sortingPerms (absVec (pihtClippedPoint α δ x g))) :
    (1 / (2 * α)) * ‖pihtTrialPoint α δ (topKIndices K σ) x g - x‖ ^ 2 ≤
      predictedDecrease g x (pihtTrialPoint α δ (topKIndices K σ) x g) := by
  rw [predictedDecrease_def]; linarith [inner_pihtTrialPoint_sub_le hKn hα hδ hx hσ]

/-- Lower bound on predicted model decrease in terms of $\|P_{I_k}(g)\|^2$:
$\frac{\tau(\alpha, \delta, g)}{2} \|P_{I_k}(g)\|^2 \le -\langle g, \hat{x} - x \rangle$. -/
theorem predictedDecrease_pihtTrialPoint_ge {n K : ℕ} (hKn : K ≤ n) {α δ : ℝ}
    (hα : 0 < α) (hδ : 0 < δ) {x g : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sparseSet n K)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ sortingPerms (absVec (pihtClippedPoint α δ x g))) :
    (clippedStepScale α δ g / 2) * ‖subspaceProj (topKIndices K σ) g‖ ^ 2 ≤
      predictedDecrease g x (pihtTrialPoint α δ (topKIndices K σ) x g) := by
  set I := topKIndices K σ
  set xHat := pihtTrialPoint α δ I x g
  rcases eq_or_ne g 0 with rfl | hg
  · simp [predictedDecrease_def]
  · set τ := clippedStepScale α δ g
    have hτ : 0 < τ := clippedStepScale_pos hα hδ hg
    have hstep_sq : τ ^ 2 * ‖subspaceProj I g‖ ^ 2 ≤ ‖xHat - x‖ ^ 2 := by
      have hsub := clippedStepScale_mul_norm_subspaceProj_le_norm_sub_pihtTrialPoint
        hα.le hδ.le I x g
      simpa [xHat, τ, norm_sub_rev, mul_pow] using
        (sq_le_sq₀ (mul_nonneg hτ.le (norm_nonneg _)) (norm_nonneg _)).mpr hsub
    have hmax_le : ‖xHat - x‖ ^ 2 ≤ 2 * τ * predictedDecrease g x xHat := by
      have hdesc : ⟪g, xHat - x⟫_ℝ ≤ -(1 / (2 * α)) * max 1 (α * ‖g‖ / δ) * ‖xHat - x‖ ^ 2 :=
        inner_pihtTrialPoint_sub_le_max hKn hα hδ hx hσ
      have hinv : -(1 / (2 * α)) * max 1 (α * ‖g‖ / δ) = -(2 * τ)⁻¹ := by
        rw [show τ = clippedStepScale α δ g from rfl, mul_inv,
          clippedStepScale_inv_eq hα hδ hg]; ring
      rw [hinv] at hdesc
      have hmul := mul_le_mul_of_nonneg_left hdesc (by positivity : 0 ≤ 2 * τ)
      have hcancel : (2 * τ) * (-(2 * τ)⁻¹ * ‖xHat - x‖ ^ 2) = -‖xHat - x‖ ^ 2 := by
        field_simp [hτ.ne']
      rw [predictedDecrease_def]; linarith
    calc (τ / 2) * ‖subspaceProj I g‖ ^ 2
        = (τ ^ 2 * ‖subspaceProj I g‖ ^ 2) / (2 * τ) := by field_simp [hτ.ne']
      _ ≤ (2 * τ * predictedDecrease g x xHat) / (2 * τ) :=
          div_le_div_of_nonneg_right (hstep_sq.trans hmax_le) (by positivity)
      _ = predictedDecrease g x xHat := by field_simp [hτ.ne']

/-- Exact support-preserving descent bound: when $I_{\mathcal{I}}(x) \subseteq I$,
$\langle g, \hat{x} - x \rangle \le -\frac{1}{\alpha} \max\{1, \alpha \|g\| / \delta\}
\|\hat{x} - x\|^2$. -/
theorem inner_pihtTrialPoint_sub_le_of_subset_max {n : ℕ} {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    {I : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)} (hsub : inactiveSet x ⊆ I)
    (g : EuclideanSpace ℝ (Fin n)) :
    ⟪g, pihtTrialPoint α δ I x g - x⟫_ℝ ≤
      -(1 / α) * max 1 (α * ‖g‖ / δ) * ‖pihtTrialPoint α δ I x g - x‖ ^ 2 := by
  rcases eq_or_ne g 0 with rfl | hg
  · have h0 := pihtTrialPoint_sub_eq_of_subset α δ hsub (0 : EuclideanSpace ℝ (Fin n))
    simp only [subspaceProj_zero, smul_zero, neg_zero] at h0
    simp [h0]
  · set xHat := pihtTrialPoint α δ I x g
    set τ := clippedStepScale α δ g
    have hτ : 0 < τ := clippedStepScale_pos hα hδ hg
    have hdiff : xHat - x = -(τ • subspaceProj I g) :=
      pihtTrialPoint_sub_eq_of_subset α δ hsub g
    have hinner : ⟪g, xHat - x⟫_ℝ = -τ * ‖subspaceProj I g‖ ^ 2 := by
      rw [hdiff, inner_neg_right, real_inner_smul_right, inner_subspaceProj_right,
        norm_subspaceProj_sq]
      simp [sq, τ]
    have hnorm : ‖xHat - x‖ ^ 2 = τ ^ 2 * ‖subspaceProj I g‖ ^ 2 := by
      rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hτ.le, mul_pow]
    have hinv : -(1 / α) * max 1 (α * ‖g‖ / δ) = -τ⁻¹ := by
      rw [show τ = clippedStepScale α δ g from rfl, clippedStepScale_inv_eq hα hδ hg]; ring
    rw [hinner, hnorm, hinv]
    have hcancel : -τ⁻¹ * (τ ^ 2 * ‖subspaceProj I g‖ ^ 2) = -τ * ‖subspaceProj I g‖ ^ 2 := by
      field_simp [hτ.ne']
    rw [hcancel]

/-- Exact support-preserving descent bound: when $I_{\mathcal{I}}(x) \subseteq I$,
$\langle g, \hat{x} - x \rangle \le -\frac{1}{\alpha} \|\hat{x} - x\|^2$. -/
theorem inner_pihtTrialPoint_sub_le_of_subset {n : ℕ} {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    {I : Finset (Fin n)} {x : EuclideanSpace ℝ (Fin n)} (hsub : inactiveSet x ⊆ I)
    (g : EuclideanSpace ℝ (Fin n)) :
    ⟪g, pihtTrialPoint α δ I x g - x⟫_ℝ ≤ -(1 / α) * ‖pihtTrialPoint α δ I x g - x‖ ^ 2 := by
  have h1 := inner_pihtTrialPoint_sub_le_of_subset_max hα hδ hsub g
  have hcoef : (1 / α) * 1 ≤ (1 / α) * max 1 (α * ‖g‖ / δ) :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  nlinarith [sq_nonneg ‖pihtTrialPoint α δ I x g - x‖]

end LinearModelAndDescent

end Papers.arxiv_2409_01413
