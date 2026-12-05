module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Jan
Pablo Burgard, Maria Eduarda Pinheiro, Martin Schmidt, "Mixed-Integer Linear Optimization for
Semi-Supervised Optimal Classification Trees", arXiv:2401.09848, https://arxiv.org/abs/2401.09848.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2401.09848/README.md. -/

public import PaperLib.Optimization.BigM.Sos1McCormick
public import Papers.arxiv_2401_09848.Preliminaries

/-!
# Semi-Supervised Optimal Classification Trees: MILP Model (P2), Bounds, and Big-$M$ Exactness

Formalizes Section 3 (`MILP-model.tex`, `\label{sec:chapter-2}`) of Jan Pablo Burgard, Maria
Eduarda Pinheiro, and Martin Schmidt, *Mixed-Integer Linear Optimization for Semi-Supervised
Optimal Classification Trees* (`arXiv:2401.09848`):

- **Lemma 1 (`\label{lemma2}`)**: exact SOS1–McCormick reformulation of finite `min min`
  optimization (`lemma2_min_min_mccormick` and the bilinear product-identity refinement
  `lemma2_min_min_mccormick_eq_mul`), directly instantiating
  `Optimization.isMinMinSolution_iff_exists_isMcCormickMinSolution` on `EuclideanSpace ℝ (Fin p)`.
- **Data diameter and Euclidean margin bounds (`\label{boundhiperprop}`, `\eqref{boundLE}`)**:
  data diameter $\eta = \max_{i, k} \|x^i - x^k\|$ (`dataDiameter`), the exact hyperplane norm
  bound $\|\omega^b\| \le s\sqrt{p}$ (`norm_le_mul_sqrt_of_box`), the leaf-error bound
  $B(s) = D(\eta s \sqrt{p} + 1)$ (`leafErrorBound`), and the **sharp repaired Proposition 1**
  (`prop1_repaired_separating_bounds`: for every hyperplane separating the data into two nonempty
  sets or meeting the convex hull of the data, $|\langle \omega^b, x^i \rangle - \gamma_b| \le
  \eta s \sqrt{p}$, exact branch errors satisfy $\le \eta s \sqrt{p} + 1$, and exact leaf errors
  satisfy $0 \le \mathrm{LE}(x^i, t) \le B(s)$). Compiling counterexamples for the unguarded
  statement live in `Papers.arxiv_2401_09848.Witnesses`.
- **MILP Model `(P2)` (`\label{eq:MIO}`, `\eqref{eqMIOobj}`–`\eqref{sumbin}`)**:
  feasibility (`IsP2Feasible`), objective (`p2Objective`), optimality (`IsP2Optimal`), exact
  interpretation of McCormick variables $\beta_t^i = \alpha_t^i \mathrm{LE}(y^R, y^L; t)$
  (`IsP2Feasible.beta_eq_alpha_mul_leafError`), exact routing implications of big-$M$ constraints
  `\eqref{BIGM1}`–`\eqref{BIGM2}` (`IsP2Feasible.z_eq_one_of_margin_ge_one`,
  `IsP2Feasible.z_eq_zero_of_margin_le_neg_one`), exact leaf-indicator characterization of
  `\eqref{binarydelta1}`–`\eqref{binarysum2}` (`IsP2Feasible.delta_eq_one_iff`,
  `IsP2Feasible.delta_eq_leafIndicator`), and direct `(P1)`–`(P2)` projection/lift bridges
  (`IsP2Feasible.toP1Feasible`, `IsP1Feasible.exists_p2Feasible_eq_obj`,
  `IsP2Optimal.p1Objective_le_of_bounded`, `IsP2Optimal.toP1Optimal_of_exists_p1Optimal_bounded`,
  `IsP2Optimal.toP1Optimal_of_exists_p1Optimal_separating`,
  `IsP1Optimal.exists_p2Optimal_of_bounded`, `IsP1Optimal.exists_p2Optimal_of_separating`).
- **Proposition 2 (`\label{prop:BIGM}`)**: exact big-$M$ validity theorems
  (`theo2_bigM_repaired_sufficient`, `theo2_bigM_repaired_separating`, and the full-dataset form
  `theo2_bigM_repaired_separating_all` on `[X_l, X_u]`) showing that for every feasible point
  satisfying $|(\omega^b)^\top x^i - \gamma_b| \le \eta s \sqrt{p}$ (e.g., from the repaired
  Proposition 1), setting $M = \eta s \sqrt{p} + 1$ satisfies `\eqref{BIGM1}` and `\eqref{BIGM2}`
  without cutting off the solution.

## Main declarations

- `Papers.arxiv_2401_09848.lemma2_min_min_mccormick`,
  `Papers.arxiv_2401_09848.lemma2_min_min_mccormick_eq_mul` (`\label{lemma2}`).
- `Papers.arxiv_2401_09848.dataDiameter`, `Papers.arxiv_2401_09848.leafErrorBound`,
  `Papers.arxiv_2401_09848.bigMValue`, `Papers.arxiv_2401_09848.norm_le_mul_sqrt_of_box`,
  `Papers.arxiv_2401_09848.abs_margin_le_of_separating`,
  `Papers.arxiv_2401_09848.prop1_repaired_separating_bounds` (`\label{boundhiperprop}`).
- `Papers.arxiv_2401_09848.IsP2Feasible`, `Papers.arxiv_2401_09848.p2Objective`,
  `Papers.arxiv_2401_09848.IsP2Optimal`,
  `Papers.arxiv_2401_09848.IsP2Feasible.beta_eq_alpha_mul_leafError`,
  `Papers.arxiv_2401_09848.IsP2Feasible.z_eq_one_of_margin_ge_one`,
  `Papers.arxiv_2401_09848.IsP2Feasible.z_eq_zero_of_margin_le_neg_one`,
  `Papers.arxiv_2401_09848.IsP2Feasible.delta_eq_one_iff`,
  `Papers.arxiv_2401_09848.IsP2Feasible.delta_eq_leafIndicator`,
  `Papers.arxiv_2401_09848.IsP2Feasible.toP1Feasible`,
  `Papers.arxiv_2401_09848.IsP1Feasible.exists_p2Feasible_eq_obj`,
  `Papers.arxiv_2401_09848.IsP2Optimal.p1Objective_le_of_bounded`,
  `Papers.arxiv_2401_09848.IsP2Optimal.toP1Optimal_of_exists_p1Optimal_bounded`,
  `Papers.arxiv_2401_09848.IsP2Optimal.toP1Optimal_of_exists_p1Optimal_separating`,
  `Papers.arxiv_2401_09848.IsP1Optimal.exists_p2Optimal_of_bounded`,
  `Papers.arxiv_2401_09848.IsP1Optimal.exists_p2Optimal_of_separating`,
  `Papers.arxiv_2401_09848.IsP1Optimal.exists_tight_p2Optimal_of_separating` (`\label{eq:MIO}`).
- `Papers.arxiv_2401_09848.theo2_bigM_repaired_sufficient`,
  `Papers.arxiv_2401_09848.theo2_bigM_repaired_separating`,
  `Papers.arxiv_2401_09848.theo2_bigM_repaired_separating_all` (`\label{prop:BIGM}`).

## Source correspondence

Corresponds to `MILP-model.tex` (`\label{sec:chapter-2}`):
- Lemma 1 (`\label{lemma2}`, `\eqref{problemmain}`, `\eqref{problembeta}`):
  `lemma2_min_min_mccormick`, `lemma2_min_min_mccormick_eq_mul`.
- Proposition 1 (`\label{boundhiperprop}`, `\eqref{boundLE}`):
  `prop1_repaired_separating_bounds` (counterexamples in `Papers.arxiv_2401_09848.Witnesses`; see
  `README.md#formalization-notes`).
- Problem `(P2)` (`\label{eq:MIO}`, `\eqref{eqMIOobj}`–`\eqref{sumbin}`):
  `IsP2Feasible`, `p2Objective`, `IsP2Optimal`, `IsP2Feasible.beta_eq_alpha_mul_leafError`,
  `IsP2Feasible.z_eq_one_of_margin_ge_one`, `IsP2Feasible.z_eq_zero_of_margin_le_neg_one`,
  `IsP2Feasible.delta_eq_one_iff`, `IsP2Feasible.delta_eq_leafIndicator`,
  `IsP2Feasible.toP1Feasible`, `IsP1Feasible.exists_p2Feasible_eq_obj`,
  `IsP2Optimal.p1Objective_le_of_bounded`, `IsP2Optimal.toP1Optimal_of_exists_p1Optimal_bounded`,
  `IsP2Optimal.toP1Optimal_of_exists_p1Optimal_separating`,
  `IsP1Optimal.exists_p2Optimal_of_bounded`, `IsP1Optimal.exists_p2Optimal_of_separating`,
  `IsP1Optimal.exists_tight_p2Optimal_of_separating`.
- Proposition 2 (`\label{prop:BIGM}`): `theo2_bigM_repaired_sufficient`,
  `theo2_bigM_repaired_separating`, `theo2_bigM_repaired_separating_all` (counterexample in
  `Papers.arxiv_2401_09848.Witnesses`; see `README.md#formalization-notes`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2401_09848

/-! ### Lemma 1 (`\label{lemma2}`): SOS1–McCormick reformulation of `min min` -/

section Lemma2

/-- **SOS1–McCormick reformulation of finite `min min` optimization**: given $d \ge 1$ functions
$f_k : \mathbb{R}^p \to \mathbb{R}$ ($k \in \mathrm{Fin}\, d$), a feasible set
$\Omega \subseteq \mathbb{R}^p$, and upper bounds $u_k \in \mathbb{R}$ such that
$0 \le f_k(x) \le u_k$ for all $x \in \Omega$ and $k \in \mathrm{Fin}\, d$, a point
$x^* \in \mathbb{R}^p$ is a global minimizer of $\min_{x \in \Omega} \min_k f_k(x)$ if and only
if there exist $\alpha^*, \beta^* \in \mathbb{R}^d$ such that $(x^*, \alpha^*, \beta^*)$ solves
the McCormick linearized mixed-integer problem. (Continuity of $f_k$ is not needed.) -/
theorem lemma2_min_min_mccormick {p d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin p))} {f : Fin d → EuclideanSpace ℝ (Fin p) → ℝ}
    {u : Fin d → ℝ}
    (hf0 : ∀ x ∈ Ω, ∀ k, 0 ≤ f k x)
    (hfu : ∀ x ∈ Ω, ∀ k, f k x ≤ u k)
    {xStar : EuclideanSpace ℝ (Fin p)} :
    Optimization.IsMinMinSolution Ω f xStar ↔
      ∃ αStar βStar, Optimization.IsMcCormickMinSolution Ω f u xStar αStar βStar :=
  Optimization.isMinMinSolution_iff_exists_isMcCormickMinSolution hf0 hfu

/-- Explicit bilinear product-identity form of the SOS1–McCormick reformulation: in addition to
solving the McCormick linearized problem, every optimal witness satisfies
$\beta^*_k = \alpha^*_k f_k(x^*)$ for all $k \in \mathrm{Fin}\, d$. -/
theorem lemma2_min_min_mccormick_eq_mul {p d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin p))} {f : Fin d → EuclideanSpace ℝ (Fin p) → ℝ}
    {u : Fin d → ℝ}
    (hf0 : ∀ x ∈ Ω, ∀ k, 0 ≤ f k x)
    (hfu : ∀ x ∈ Ω, ∀ k, f k x ≤ u k)
    {xStar : EuclideanSpace ℝ (Fin p)} :
    Optimization.IsMinMinSolution Ω f xStar ↔
      ∃ αStar βStar, (∀ k, βStar k = αStar k * f k xStar) ∧
        Optimization.IsMcCormickMinSolution Ω f u xStar αStar βStar :=
  Optimization.isMinMinSolution_iff_exists_isMcCormickMinSolution_eq_mul hf0 hfu

end Lemma2

/-! ### Data diameter, Euclidean box norm bound, and Proposition 1 (`\label{boundhiperprop}`) -/

section DiameterAndBounds

variable {p N : ℕ}

/-- Data diameter $\eta = \max_{i, k \in \mathrm{Fin}\, N} \|x^i - x^k\|$ of a nonempty finite
data set $x : \mathrm{Fin}\, N \to \mathbb{R}^p$ in the Euclidean norm. -/
noncomputable def dataDiameter [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin p)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    fun ik : Fin N × Fin N ↦ ‖x ik.1 - x ik.2‖

/-- Definitional equality for `dataDiameter`. -/
lemma dataDiameter_def [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin p)) :
    dataDiameter x =
      Finset.univ.sup' Finset.univ_nonempty
        fun ik : Fin N × Fin N ↦ ‖x ik.1 - x ik.2‖ := rfl

/-- Every pairwise Euclidean distance $\|x^i - x^k\|$ is bounded above by `dataDiameter x`. -/
lemma norm_sub_le_dataDiameter [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin p))
    (i k : Fin N) :
    ‖x i - x k‖ ≤ dataDiameter x := by
  rw [dataDiameter_def]
  exact Finset.le_sup' (f := fun ik : Fin N × Fin N ↦ ‖x ik.1 - x ik.2‖)
    (Finset.mem_univ (i, k))

/-- `dataDiameter x` is always nonnegative. -/
lemma dataDiameter_nonneg [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin p)) :
    0 ≤ dataDiameter x := by
  have h0 : (0 : ℝ) ≤ ‖x 0 - x 0‖ := norm_nonneg _
  exact h0.trans (norm_sub_le_dataDiameter x 0 0)

/-- Leaf-error upper bound $B(s) = D(\eta s \sqrt{p} + 1)$. -/
noncomputable def leafErrorBound (D p : ℕ) (η s : ℝ) : ℝ :=
  (D : ℝ) * (η * s * Real.sqrt (p : ℝ) + 1)

/-- Definitional equality for `leafErrorBound`. -/
lemma leafErrorBound_def (D p : ℕ) (η s : ℝ) :
    leafErrorBound D p η s = (D : ℝ) * (η * s * Real.sqrt (p : ℝ) + 1) := rfl

/-- Big-$M$ hyperplane margin constant $M = \eta s \sqrt{p} + 1$. -/
noncomputable def bigMValue (p : ℕ) (η s : ℝ) : ℝ :=
  η * s * Real.sqrt (p : ℝ) + 1

/-- Definitional equality for `bigMValue`. -/
lemma bigMValue_def (p : ℕ) (η s : ℝ) :
    bigMValue p η s = η * s * Real.sqrt (p : ℝ) + 1 := rfl

/-- Box constraint `-s ≤ ω j ≤ s` for all `j : Fin p` implies the Euclidean norm bound
`‖ω‖ ≤ s * √p` (when `0 ≤ s`). -/
theorem norm_le_mul_sqrt_of_box {ω : EuclideanSpace ℝ (Fin p)} {s : ℝ} (hs : 0 ≤ s)
    (hbox : ∀ j : Fin p, -s ≤ ω j ∧ ω j ≤ s) :
    ‖ω‖ ≤ s * Real.sqrt (p : ℝ) := by
  have hsq : ‖ω‖ ^ 2 ≤ (s * Real.sqrt (p : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    calc
      ∑ j : Fin p, ‖ω j‖ ^ 2
        ≤ ∑ _j : Fin p, s ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have habs : |ω j| ≤ s := abs_le.mpr (hbox j)
          rw [Real.norm_eq_abs]
          nlinarith [abs_nonneg (ω j)]
      _ = (p : ℝ) * s ^ 2 := by simp
      _ = s ^ 2 * (p : ℝ) := by ring
  have hrhs : 0 ≤ s * Real.sqrt (p : ℝ) := mul_nonneg hs (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg ω]

/-- **Separating-hyperplane margin bound**: if a hyperplane $(\omega, \gamma)$ with
$\omega \in [-s, s]^p$ ($s \ge 0$) separates the data points $x^1, \dots, x^N$ in the weak sense
that $\min_k \mathrm{margin}(\omega, \gamma, x^k) \le 0 \le \max_k \mathrm{margin}(\omega, \gamma,
x^k)$ (i.e., there exist indices $i_-, i_+$ with $(\omega)^\top x^{i_-} - \gamma \le 0$ and
$(\omega)^\top x^{i_+} - \gamma \ge 0$), then for every $i \in \mathrm{Fin}\, N$,
$|(\omega)^\top x^i - \gamma| \le \eta s \sqrt{p}$. -/
theorem abs_margin_le_of_separating [NeZero N]
    {x : Fin N → EuclideanSpace ℝ (Fin p)}
    {ω : EuclideanSpace ℝ (Fin p)} {γ s : ℝ} (hs : 0 ≤ s)
    (hbox : ∀ j : Fin p, -s ≤ ω j ∧ ω j ≤ s)
    (hlo : ∃ iLo : Fin N, margin ω γ (x iLo) ≤ 0)
    (hhi : ∃ iHi : Fin N, 0 ≤ margin ω γ (x iHi))
    (i : Fin N) :
    |margin ω γ (x i)| ≤ dataDiameter x * s * Real.sqrt (p : ℝ) := by
  have hnorm : ‖ω‖ ≤ s * Real.sqrt (p : ℝ) := norm_le_mul_sqrt_of_box hs hbox
  rw [abs_le]
  constructor
  · obtain ⟨iHi, hiHi⟩ := hhi
    rw [margin_def] at hiHi ⊢
    have hdiff : -(inner ℝ ω (x i) - γ) ≤ inner ℝ ω (x iHi - x i) := by
      rw [inner_sub_right]
      linarith
    have hcs : inner ℝ ω (x iHi - x i) ≤ ‖ω‖ * ‖x iHi - x i‖ :=
      real_inner_le_norm ω (x iHi - x i)
    have hdiam : ‖x iHi - x i‖ ≤ dataDiameter x := norm_sub_le_dataDiameter x iHi i
    have hmul : ‖ω‖ * ‖x iHi - x i‖ ≤ s * Real.sqrt (p : ℝ) * dataDiameter x :=
      mul_le_mul hnorm hdiam (norm_nonneg _) (mul_nonneg hs (Real.sqrt_nonneg _))
    linarith
  · obtain ⟨iLo, hiLo⟩ := hlo
    rw [margin_def] at hiLo ⊢
    have hdiff : inner ℝ ω (x i) - γ ≤ inner ℝ ω (x i - x iLo) := by
      rw [inner_sub_right]
      linarith
    have hcs : inner ℝ ω (x i - x iLo) ≤ ‖ω‖ * ‖x i - x iLo‖ :=
      real_inner_le_norm ω (x i - x iLo)
    have hdiam : ‖x i - x iLo‖ ≤ dataDiameter x := norm_sub_le_dataDiameter x i iLo
    have hmul : ‖ω‖ * ‖x i - x iLo‖ ≤ s * Real.sqrt (p : ℝ) * dataDiameter x :=
      mul_le_mul hnorm hdiam (norm_nonneg _) (mul_nonneg hs (Real.sqrt_nonneg _))
    linarith

/-- **Separating-hyperplane margin, branch-error, and leaf-error bounds**:
for any data set $x : \mathrm{Fin}\, N \to \mathbb{R}^p$ ($N \ge 1$), depth $D \in \mathbb{N}$,
box bound $s > 0$, and branch hyperplanes $(\omega^b, \gamma_b)$ ($b \in \mathcal{T}_B$)
satisfying the box constraint $-s \le \omega^b_j \le s$ and separating the data set (for each
$b \in \mathcal{T}_B$, there exist $i_-, i_+ \in \mathrm{Fin}\, N$ with
$(\omega^b)^\top x^{i_-} - \gamma_b \le 0$ and $(\omega^b)^\top x^{i_+} - \gamma_b \ge 0$):
1. $|(\omega^b)^\top x^i - \gamma_b| \le \eta s \sqrt{p}$ for all $i \in \mathrm{Fin}\, N$ and
   $b \in \mathcal{T}_B$;
2. The exact branch errors satisfy $y_b^R(x^i) \le \eta s \sqrt{p} + 1$ and
   $y_b^L(x^i) \le \eta s \sqrt{p} + 1$ for all $i \in \mathrm{Fin}\, N$ and $b \in \mathcal{T}_B$;
3. The exact leaf errors satisfy $0 \le \mathrm{LE}(x^i, t) \le B(s) = D(\eta s \sqrt{p} + 1)$
   for all $i \in \mathrm{Fin}\, N$ and $t \in \mathcal{T}_L$. -/
theorem prop1_repaired_separating_bounds [NeZero N] {D : ℕ}
    {x : Fin N → EuclideanSpace ℝ (Fin p)} {s : ℝ} (hs : 0 < s)
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    (hbox : ∀ b ∈ branchNodes1 D, ∀ j : Fin p, -s ≤ ω b j ∧ ω b j ≤ s)
    (hsep : ∀ b ∈ branchNodes1 D,
      (∃ iLo : Fin N, margin (ω b) (γ b) (x iLo) ≤ 0) ∧
      (∃ iHi : Fin N, 0 ≤ margin (ω b) (γ b) (x iHi))) :
    (∀ b ∈ branchNodes1 D, ∀ i : Fin N,
      |margin (ω b) (γ b) (x i)| ≤ dataDiameter x * s * Real.sqrt (p : ℝ)) ∧
    (∀ b ∈ branchNodes1 D, ∀ i : Fin N,
      branchErrorR (ω b) (γ b) (x i) ≤ dataDiameter x * s * Real.sqrt (p : ℝ) + 1 ∧
      branchErrorL (ω b) (γ b) (x i) ≤ dataDiameter x * s * Real.sqrt (p : ℝ) + 1) ∧
    (∀ t ∈ leafNodes1 D, ∀ i : Fin N,
      0 ≤ leafError ω γ (x i) t ∧
      leafError ω γ (x i) t ≤ leafErrorBound D p (dataDiameter x) s) := by
  have hmargin : ∀ b ∈ branchNodes1 D, ∀ i : Fin N,
      |margin (ω b) (γ b) (x i)| ≤ dataDiameter x * s * Real.sqrt (p : ℝ) := by
    intro b hb i
    exact abs_margin_le_of_separating (le_of_lt hs) (hbox b hb) (hsep b hb).1 (hsep b hb).2 i
  have hbound_nn : 0 ≤ dataDiameter x * s * Real.sqrt (p : ℝ) + 1 := by
    have h1 : 0 ≤ dataDiameter x := dataDiameter_nonneg x
    have h2 : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
    nlinarith [mul_nonneg (mul_nonneg h1 (le_of_lt hs)) h2]
  have hbranch : ∀ b ∈ branchNodes1 D, ∀ i : Fin N,
      branchErrorR (ω b) (γ b) (x i) ≤ dataDiameter x * s * Real.sqrt (p : ℝ) + 1 ∧
      branchErrorL (ω b) (γ b) (x i) ≤ dataDiameter x * s * Real.sqrt (p : ℝ) + 1 := by
    intro b hb i
    have hm := abs_le.mp (hmargin b hb i)
    refine ⟨?_, ?_⟩
    · rw [branchErrorR_def]
      exact max_le hbound_nn (by linarith [hm.1])
    · rw [branchErrorL_def]
      exact max_le hbound_nn (by linarith [hm.2])
  refine ⟨hmargin, hbranch, ?_⟩
  intro t ht i
  refine ⟨leafError_nonneg ω γ (x i) t, ?_⟩
  rw [leafError_def, leafErrorBound_def]
  have hR : ∑ b ∈ rightAncestors t, branchErrorR (ω b) (γ b) (x i) ≤
      ((rightAncestors t).card : ℝ) * (dataDiameter x * s * Real.sqrt (p : ℝ) + 1) := by
    calc
      ∑ b ∈ rightAncestors t, branchErrorR (ω b) (γ b) (x i)
        ≤ ∑ _b ∈ rightAncestors t, (dataDiameter x * s * Real.sqrt (p : ℝ) + 1) :=
          Finset.sum_le_sum fun b hb ↦
            (hbranch b (rightAncestors_subset_branchNodes1 ht hb) i).1
      _ = ((rightAncestors t).card : ℝ) * (dataDiameter x * s * Real.sqrt (p : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hL : ∑ b ∈ leftAncestors t, branchErrorL (ω b) (γ b) (x i) ≤
      ((leftAncestors t).card : ℝ) * (dataDiameter x * s * Real.sqrt (p : ℝ) + 1) := by
    calc
      ∑ b ∈ leftAncestors t, branchErrorL (ω b) (γ b) (x i)
        ≤ ∑ _b ∈ leftAncestors t, (dataDiameter x * s * Real.sqrt (p : ℝ) + 1) :=
          Finset.sum_le_sum fun b hb ↦
            (hbranch b (leftAncestors_subset_branchNodes1 ht hb) i).2
      _ = ((leftAncestors t).card : ℝ) * (dataDiameter x * s * Real.sqrt (p : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((leftAncestors t).card : ℝ) + ((rightAncestors t).card : ℝ) = (D : ℝ) := by
    exact_mod_cast card_leftAncestors_add_rightAncestors ht
  nlinarith

end DiameterAndBounds

/-! ### Problem `(P2)` (`\label{eq:MIO}`) and Proposition 2 (`\label{prop:BIGM}`) -/

section ProblemP2

variable {p n m : ℕ}

/-- Feasibility predicate for the MILP formulation `(P2)` / $\mathrm{S}^2\mathrm{OCT}$.
Here `B` denotes the leaf-error upper bound $B(s)$ and `M` denotes the big-$M$ constant. -/
def IsP2Feasible (D : ℕ) (xL : Fin n → EuclideanSpace ℝ (Fin p)) (c : Fin n → ClassLabel)
    (xU : Fin m → EuclideanSpace ℝ (Fin p)) (s B M : ℝ) (lam : ℕ)
    (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (yR yL : ℕ → Fin n → ℝ) (ξ : ℝ)
    (α β : Fin n → ℕ → ℝ) (z : ℕ → Fin m → ℝ) (δ : ℕ → Fin m → ℝ) : Prop :=
  -- (P1a)–(P1d): branch error epigraphs, box constraint, nonnegativity
  (∀ b ∈ branchNodes1 D, ∀ i : Fin n, yR b i ≥ -margin (ω b) (γ b) (xL i) + 1) ∧
  (∀ b ∈ branchNodes1 D, ∀ i : Fin n, yL b i ≥ margin (ω b) (γ b) (xL i) + 1) ∧
  (∀ b ∈ branchNodes1 D, ∀ j : Fin p, -s ≤ ω b j ∧ ω b j ≤ s) ∧
  (∀ b ∈ branchNodes1 D, ∀ i : Fin n, 0 ≤ yR b i ∧ 0 ≤ yL b i) ∧
  -- (P2b)–(P2f): SOS1 and McCormick linearization for labeled leaf errors
  (∀ i : Fin n, ∑ t ∈ classLeafNodes D (c i), α i t = 1) ∧
  (∀ i : Fin n, ∀ t ∈ classLeafNodes D (c i), Optimization.IsBinary (α i t)) ∧
  (∀ i : Fin n, ∀ t ∈ classLeafNodes D (c i),
    β i t ≤ leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t) ∧
  (∀ i : Fin n, ∀ t ∈ classLeafNodes D (c i),
    leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t - B * (1 - α i t) ≤ β i t) ∧
  (∀ i : Fin n, ∀ t ∈ classLeafNodes D (c i), 0 ≤ β i t ∧ β i t ≤ B * α i t) ∧
  -- (P2g)–(P2i): big-M branching indicators for unlabeled points
  (∀ b ∈ branchNodes1 D, ∀ i : Fin m, margin (ω b) (γ b) (xU i) ≤ z b i * M - 1) ∧
  (∀ b ∈ branchNodes1 D, ∀ i : Fin m, -(1 - z b i) * M + 1 ≤ margin (ω b) (γ b) (xU i)) ∧
  (∀ b ∈ branchNodes1 D, ∀ i : Fin m, Optimization.IsBinary (z b i)) ∧
  -- (P2j)–(P2m): conjunction linearization for class-A leaf indicators
  (∀ t ∈ classLeafNodes D .A, ∀ b ∈ rightAncestors t, ∀ i : Fin m, δ t i ≤ z b i) ∧
  (∀ t ∈ classLeafNodes D .A, ∀ b ∈ leftAncestors t, ∀ i : Fin m, δ t i ≤ -z b i + 1) ∧
  (∀ t ∈ classLeafNodes D .A, ∀ i : Fin m,
    ∑ b ∈ rightAncestors t, z b i + ∑ b ∈ leftAncestors t, (-z b i + 1) - ((D : ℝ) - 1) ≤
      δ t i) ∧
  (∀ t ∈ classLeafNodes D .A, ∀ i : Fin m, Optimization.IsBinary (δ t i)) ∧
  -- (P2n)–(P2o): cardinality slack constraint and nonnegativity
  ((lam : ℝ) - ξ ≤ ∑ i : Fin m, ∑ t ∈ classLeafNodes D .A, δ t i ∧
    ∑ i : Fin m, ∑ t ∈ classLeafNodes D .A, δ t i ≤ (lam : ℝ) + ξ) ∧
  0 ≤ ξ

/-- Definitional equality for `IsP2Feasible`. -/
lemma isP2Feasible_def (D : ℕ) (xL : Fin n → EuclideanSpace ℝ (Fin p)) (c : Fin n → ClassLabel)
    (xU : Fin m → EuclideanSpace ℝ (Fin p)) (s B M : ℝ) (lam : ℕ)
    (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (yR yL : ℕ → Fin n → ℝ) (ξ : ℝ)
    (α β : Fin n → ℕ → ℝ) (z : ℕ → Fin m → ℝ) (δ : ℕ → Fin m → ℝ) :
    IsP2Feasible D xL c xU s B M lam ω γ yR yL ξ α β z δ =
      ((∀ b ∈ branchNodes1 D, ∀ i : Fin n, yR b i ≥ -margin (ω b) (γ b) (xL i) + 1) ∧
      (∀ b ∈ branchNodes1 D, ∀ i : Fin n, yL b i ≥ margin (ω b) (γ b) (xL i) + 1) ∧
      (∀ b ∈ branchNodes1 D, ∀ j : Fin p, -s ≤ ω b j ∧ ω b j ≤ s) ∧
      (∀ b ∈ branchNodes1 D, ∀ i : Fin n, 0 ≤ yR b i ∧ 0 ≤ yL b i) ∧
      (∀ i : Fin n, ∑ t ∈ classLeafNodes D (c i), α i t = 1) ∧
      (∀ i : Fin n, ∀ t ∈ classLeafNodes D (c i), Optimization.IsBinary (α i t)) ∧
      (∀ i : Fin n, ∀ t ∈ classLeafNodes D (c i),
        β i t ≤ leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t) ∧
      (∀ i : Fin n, ∀ t ∈ classLeafNodes D (c i),
        leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t - B * (1 - α i t) ≤ β i t) ∧
      (∀ i : Fin n, ∀ t ∈ classLeafNodes D (c i), 0 ≤ β i t ∧ β i t ≤ B * α i t) ∧
      (∀ b ∈ branchNodes1 D, ∀ i : Fin m, margin (ω b) (γ b) (xU i) ≤ z b i * M - 1) ∧
      (∀ b ∈ branchNodes1 D, ∀ i : Fin m, -(1 - z b i) * M + 1 ≤ margin (ω b) (γ b) (xU i)) ∧
      (∀ b ∈ branchNodes1 D, ∀ i : Fin m, Optimization.IsBinary (z b i)) ∧
      (∀ t ∈ classLeafNodes D .A, ∀ b ∈ rightAncestors t, ∀ i : Fin m, δ t i ≤ z b i) ∧
      (∀ t ∈ classLeafNodes D .A, ∀ b ∈ leftAncestors t, ∀ i : Fin m, δ t i ≤ -z b i + 1) ∧
      (∀ t ∈ classLeafNodes D .A, ∀ i : Fin m,
        ∑ b ∈ rightAncestors t, z b i + ∑ b ∈ leftAncestors t, (-z b i + 1) - ((D : ℝ) - 1) ≤
          δ t i) ∧
      (∀ t ∈ classLeafNodes D .A, ∀ i : Fin m, Optimization.IsBinary (δ t i)) ∧
      ((lam : ℝ) - ξ ≤ ∑ i : Fin m, ∑ t ∈ classLeafNodes D .A, δ t i ∧
        ∑ i : Fin m, ∑ t ∈ classLeafNodes D .A, δ t i ≤ (lam : ℝ) + ξ) ∧
      0 ≤ ξ) := rfl

/-- Objective function of Problem `(P2)`:
$\sum_{i=1}^n \sum_{t \in \mathcal{T}_L^{c_i}} \beta_t^i + C \xi$. -/
def p2Objective (D : ℕ) (c : Fin n → ClassLabel) (C : ℝ)
    (β : Fin n → ℕ → ℝ) (ξ : ℝ) : ℝ :=
  ∑ i : Fin n, ∑ t ∈ classLeafNodes D (c i), β i t + C * ξ

/-- Definitional equality for `p2Objective`. -/
lemma p2Objective_def (D : ℕ) (c : Fin n → ClassLabel) (C : ℝ)
    (β : Fin n → ℕ → ℝ) (ξ : ℝ) :
    p2Objective D c C β ξ = ∑ i : Fin n, ∑ t ∈ classLeafNodes D (c i), β i t + C * ξ := rfl

/-- Global optimality predicate for Problem `(P2)`. -/
def IsP2Optimal (D : ℕ) (xL : Fin n → EuclideanSpace ℝ (Fin p)) (c : Fin n → ClassLabel)
    (xU : Fin m → EuclideanSpace ℝ (Fin p)) (s B M C : ℝ) (lam : ℕ)
    (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (yR yL : ℕ → Fin n → ℝ) (ξ : ℝ)
    (α β : Fin n → ℕ → ℝ) (z : ℕ → Fin m → ℝ) (δ : ℕ → Fin m → ℝ) : Prop :=
  IsP2Feasible D xL c xU s B M lam ω γ yR yL ξ α β z δ ∧
    ∀ ω' γ' yR' yL' ξ' α' β' z' δ',
      IsP2Feasible D xL c xU s B M lam ω' γ' yR' yL' ξ' α' β' z' δ' →
        p2Objective D c C β ξ ≤ p2Objective D c C β' ξ'

/-- Definitional equality for `IsP2Optimal`. -/
lemma isP2Optimal_def (D : ℕ) (xL : Fin n → EuclideanSpace ℝ (Fin p)) (c : Fin n → ClassLabel)
    (xU : Fin m → EuclideanSpace ℝ (Fin p)) (s B M C : ℝ) (lam : ℕ)
    (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (yR yL : ℕ → Fin n → ℝ) (ξ : ℝ)
    (α β : Fin n → ℕ → ℝ) (z : ℕ → Fin m → ℝ) (δ : ℕ → Fin m → ℝ) :
    IsP2Optimal D xL c xU s B M C lam ω γ yR yL ξ α β z δ =
      (IsP2Feasible D xL c xU s B M lam ω γ yR yL ξ α β z δ ∧
        ∀ ω' γ' yR' yL' ξ' α' β' z' δ',
          IsP2Feasible D xL c xU s B M lam ω' γ' yR' yL' ξ' α' β' z' δ' →
            p2Objective D c C β ξ ≤ p2Objective D c C β' ξ') := rfl

/-- In any feasible point of `(P2)`, the McCormick constraints enforce
$\beta_t^i = \alpha_t^i \mathrm{LE}(y^R, y^L; t)$ for every $i \in \mathrm{Fin}\, n$ and
$t \in \mathcal{T}_L^{c_i}$. -/
theorem IsP2Feasible.beta_eq_alpha_mul_leafError
    {D : ℕ} {xL : Fin n → EuclideanSpace ℝ (Fin p)} {c : Fin n → ClassLabel}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {s B M : ℝ} {lam : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    {α β : Fin n → ℕ → ℝ} {z δ : ℕ → Fin m → ℝ}
    (hf : IsP2Feasible D xL c xU s B M lam ω γ yR yL ξ α β z δ)
    (i : Fin n) {t : ℕ} (ht : t ∈ classLeafNodes D (c i)) :
    β i t = α i t * leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t := by
  have hbin : Optimization.IsBinary (α i t) := hf.2.2.2.2.2.1 i t ht
  have hle : β i t ≤ leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t :=
    hf.2.2.2.2.2.2.1 i t ht
  have hge : leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t - B * (1 - α i t) ≤ β i t :=
    hf.2.2.2.2.2.2.2.1 i t ht
  have hbox : 0 ≤ β i t ∧ β i t ≤ B * α i t := hf.2.2.2.2.2.2.2.2.1 i t ht
  exact (Optimization.IsMcCormickBound.eq_mul_of_isBinary
    ⟨hbox.2, hle, hge, hbox.1⟩ hbin)

/-- In any feasible point of `(P2)`, if $(\omega^b)^\top x^i - \gamma_b \ge 1$ for an unlabeled
point $x^i$, then the upper big-$M$ constraint forces $z_i^b = 1$. -/
theorem IsP2Feasible.z_eq_one_of_margin_ge_one
    {D : ℕ} {xL : Fin n → EuclideanSpace ℝ (Fin p)} {c : Fin n → ClassLabel}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {s B M : ℝ} {lam : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    {α β : Fin n → ℕ → ℝ} {z δ : ℕ → Fin m → ℝ}
    (hf : IsP2Feasible D xL c xU s B M lam ω γ yR yL ξ α β z δ)
    {b : ℕ} (hb : b ∈ branchNodes1 D) (i : Fin m)
    (hge : margin (ω b) (γ b) (xU i) ≥ 1) :
    z b i = 1 := by
  have hbig1 := hf.2.2.2.2.2.2.2.2.2.1 b hb i
  have hbin := hf.2.2.2.2.2.2.2.2.2.2.2.1 b hb i
  rcases hbin with hz0 | hz1
  · exfalso; rw [hz0] at hbig1; linarith
  · exact hz1

/-- In any feasible point of `(P2)`, if $(\omega^b)^\top x^i - \gamma_b \le -1$ for an unlabeled
point $x^i$, then the lower big-$M$ constraint forces $z_i^b = 0$. -/
theorem IsP2Feasible.z_eq_zero_of_margin_le_neg_one
    {D : ℕ} {xL : Fin n → EuclideanSpace ℝ (Fin p)} {c : Fin n → ClassLabel}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {s B M : ℝ} {lam : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    {α β : Fin n → ℕ → ℝ} {z δ : ℕ → Fin m → ℝ}
    (hf : IsP2Feasible D xL c xU s B M lam ω γ yR yL ξ α β z δ)
    {b : ℕ} (hb : b ∈ branchNodes1 D) (i : Fin m)
    (hle : margin (ω b) (γ b) (xU i) ≤ -1) :
    z b i = 0 := by
  have hbig2 := hf.2.2.2.2.2.2.2.2.2.2.1 b hb i
  have hbin := hf.2.2.2.2.2.2.2.2.2.2.2.1 b hb i
  rcases hbin with hz0 | hz1
  · exact hz0
  · exfalso; rw [hz1] at hbig2; linarith

/-- In any feasible point of `(P2)`, `z b i = 1` implies `margin ≥ 1`, and `z b i = 0` implies
`margin ≤ -1`. Consequently every unlabeled point satisfies `|margin| ≥ 1` at every branch node,
and `z b i = 1 ↔ margin ≥ 1` as well as `z b i = 0 ↔ margin ≤ -1`. -/
theorem IsP2Feasible.z_iff_margin
    {D : ℕ} {xL : Fin n → EuclideanSpace ℝ (Fin p)} {c : Fin n → ClassLabel}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {s B M : ℝ} {lam : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    {α β : Fin n → ℕ → ℝ} {z δ : ℕ → Fin m → ℝ}
    (hf : IsP2Feasible D xL c xU s B M lam ω γ yR yL ξ α β z δ)
    {b : ℕ} (hb : b ∈ branchNodes1 D) (i : Fin m) :
    (z b i = 1 ↔ margin (ω b) (γ b) (xU i) ≥ 1) ∧
    (z b i = 0 ↔ margin (ω b) (γ b) (xU i) ≤ -1) := by
  have hbig1 := hf.2.2.2.2.2.2.2.2.2.1 b hb i
  have hbig2 := hf.2.2.2.2.2.2.2.2.2.2.1 b hb i
  refine ⟨⟨fun h1 ↦ by rw [h1] at hbig2; linarith, hf.z_eq_one_of_margin_ge_one hb i⟩,
    ⟨fun h0 ↦ by rw [h0] at hbig1; linarith, hf.z_eq_zero_of_margin_le_neg_one hb i⟩⟩

/-- In any feasible point of `(P2)`, the binary leaf-path linearization constraints enforce
$\delta_i^t = 1$ if and only if $z_i^b = 1$ for all $b \in \mathcal{N}_R(t)$ and $z_i^b = 0$ for
all $b \in \mathcal{N}_L(t)$. -/
theorem IsP2Feasible.delta_eq_one_iff
    {D : ℕ} {xL : Fin n → EuclideanSpace ℝ (Fin p)} {c : Fin n → ClassLabel}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {s B M : ℝ} {lam : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    {α β : Fin n → ℕ → ℝ} {z δ : ℕ → Fin m → ℝ}
    (hf : IsP2Feasible D xL c xU s B M lam ω γ yR yL ξ α β z δ)
    {t : ℕ} (ht : t ∈ classLeafNodes D .A) (i : Fin m) :
    δ t i = 1 ↔
      (∀ b ∈ rightAncestors t, z b i = 1) ∧ (∀ b ∈ leftAncestors t, z b i = 0) := by
  have htL : t ∈ leafNodes1 D := classLeafNodes_subset D .A ht
  have hzbin := hf.2.2.2.2.2.2.2.2.2.2.2.1
  have hδ1 := hf.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht
  have hδ2 := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht
  have hδsum := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht i
  have hδbin := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht i
  constructor
  · intro h1
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
    · have hle := hδ1 b hb i
      rcases hzbin b (rightAncestors_subset_branchNodes1 htL hb) i with hz0 | hz1
      · linarith
      · exact hz1
    · have hle := hδ2 b hb i
      rcases hzbin b (leftAncestors_subset_branchNodes1 htL hb) i with hz0 | hz1
      · exact hz0
      · linarith
  · rintro ⟨hR, hL⟩
    have hsumR : ∑ b ∈ rightAncestors t, z b i = ((rightAncestors t).card : ℝ) := by
      calc
        ∑ b ∈ rightAncestors t, z b i = ∑ _b ∈ rightAncestors t, (1 : ℝ) :=
          Finset.sum_congr rfl fun b hb ↦ hR b hb
        _ = ((rightAncestors t).card : ℝ) := by simp
    have hsumL : ∑ b ∈ leftAncestors t, (-z b i + 1) = ((leftAncestors t).card : ℝ) := by
      calc
        ∑ b ∈ leftAncestors t, (-z b i + 1) = ∑ _b ∈ leftAncestors t, (1 : ℝ) :=
          Finset.sum_congr rfl fun b hb ↦ by rw [hL b hb]; ring
        _ = ((leftAncestors t).card : ℝ) := by simp
    have hcard : ((leftAncestors t).card : ℝ) + ((rightAncestors t).card : ℝ) = (D : ℝ) := by
      exact_mod_cast card_leftAncestors_add_rightAncestors htL
    rw [hsumR, hsumL] at hδsum
    rcases hδbin with h0 | h1
    · exfalso; linarith
    · exact h1

/-- In any feasible point of `(P2)`, the binary variable $\delta_i^t$ equals the exact routing
indicator $\psi(x^i, t)$ for every $t \in \mathcal{T}_L^{\mathcal{A}}$ and
$i \in \mathrm{Fin}\, m$. -/
theorem IsP2Feasible.delta_eq_leafIndicator
    {D : ℕ} {xL : Fin n → EuclideanSpace ℝ (Fin p)} {c : Fin n → ClassLabel}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {s B M : ℝ} {lam : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    {α β : Fin n → ℕ → ℝ} {z δ : ℕ → Fin m → ℝ}
    (hf : IsP2Feasible D xL c xU s B M lam ω γ yR yL ξ α β z δ)
    {t : ℕ} (ht : t ∈ classLeafNodes D .A) (i : Fin m) :
    δ t i = leafIndicator ω γ (xU i) t := by
  have htL : t ∈ leafNodes1 D := classLeafNodes_subset D .A ht
  have hδbin := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht i
  have hpath_iff : SatisfiesLeafPath ω γ (xU i) t ↔ δ t i = 1 := by
    rw [satisfiesLeafPath_def, hf.delta_eq_one_iff ht i]
    constructor
    · rintro ⟨hR, hL⟩
      exact ⟨fun b hb ↦ (hf.z_iff_margin (rightAncestors_subset_branchNodes1 htL hb) i).1.mpr
          (hR b hb),
        fun b hb ↦ (hf.z_iff_margin (leftAncestors_subset_branchNodes1 htL hb) i).2.mpr
          (hL b hb)⟩
    · rintro ⟨hR, hL⟩
      exact ⟨fun b hb ↦ (hf.z_iff_margin (rightAncestors_subset_branchNodes1 htL hb) i).1.mp
          (hR b hb),
        fun b hb ↦ (hf.z_iff_margin (leftAncestors_subset_branchNodes1 htL hb) i).2.mp
          (hL b hb)⟩
  by_cases hp : SatisfiesLeafPath ω γ (xU i) t
  · rw [leafIndicator_eq_one_of hp, hpath_iff.mp hp]
  · rw [leafIndicator_eq_zero_of hp]
    exact hδbin.eq_zero_of_ne_one fun h1 ↦ hp (hpath_iff.mpr h1)

/-- Projection soundness from `(P2)` to `(P1)`: every feasible point of `(P2)` projects to a
feasible point of `(P1)` with objective value at most the `(P2)` objective value
$\sum_{i=1}^n \sum_{t \in \mathcal{T}_L^{c_i}} \beta_t^i + C\xi$. -/
theorem IsP2Feasible.toP1Feasible {D : ℕ} (hD : 1 ≤ D)
    {xL : Fin n → EuclideanSpace ℝ (Fin p)} {c : Fin n → ClassLabel}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {s B M C : ℝ} {lam : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    {α β : Fin n → ℕ → ℝ} {z δ : ℕ → Fin m → ℝ}
    (hf : IsP2Feasible D xL c xU s B M lam ω γ yR yL ξ α β z δ) :
    IsP1Feasible D xL xU s lam ω γ yR yL ξ ∧
      p1Objective hD c C yR yL ξ ≤ p2Objective D c C β ξ := by
  have hsum_ind : ∑ i : Fin m, ∑ t ∈ classLeafNodes D .A, δ t i =
      ∑ i : Fin m, ∑ t ∈ classLeafNodes D .A, leafIndicator ω γ (xU i) t :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t ht ↦ hf.delta_eq_leafIndicator ht i
  have hp1 : IsP1Feasible D xL xU s lam ω γ yR yL ξ :=
    ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1,
      ⟨hsum_ind ▸ hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1,
        hsum_ind ▸ hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2⟩,
      hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  refine ⟨hp1, ?_⟩
  rw [p1Objective_def, p2Objective_def]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
  let αFin : classLeafNodes D (c i) → ℝ := fun t ↦ α i t.1
  have hα_sos1 : Optimization.IsSos1 αFin := by
    refine ⟨fun t ↦ hf.2.2.2.2.2.1 i t.1 t.2, ?_⟩
    calc
      ∑ t : classLeafNodes D (c i), αFin t
        = ∑ t ∈ (classLeafNodes D (c i)).attach, α i t.1 := rfl
      _ = ∑ t ∈ classLeafNodes D (c i), α i t :=
          Finset.sum_attach (classLeafNodes D (c i)) (fun t ↦ α i t)
      _ = 1 := hf.2.2.2.2.1 i
  have hβ_sum : ∑ t ∈ classLeafNodes D (c i), β i t =
      ∑ t : classLeafNodes D (c i),
        αFin t * leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t.1 := by
    rw [← Finset.sum_attach (classLeafNodes D (c i)) (fun t ↦ β i t)]
    exact Finset.sum_congr rfl fun t _ ↦ hf.beta_eq_alpha_mul_leafError i t.2
  rw [hβ_sum]
  let _instNE : Nonempty (classLeafNodes D (c i)) := (classLeafNodes_nonempty hD (c i)).to_subtype
  have hinf := hα_sos1.inf'_le_sum_mul
    (fun t : classLeafNodes D (c i) ↦ leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t.1)
  have hmin_eq :
      Finset.univ.inf' Finset.univ_nonempty
          (fun t : classLeafNodes D (c i) ↦
            leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t.1) =
        (classLeafNodes D (c i)).inf' (classLeafNodes_nonempty hD (c i))
          (fun t ↦ leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t) := by
    apply le_antisymm
    · obtain ⟨t₀, ht₀, ht₀_eq⟩ := Finset.exists_mem_eq_inf' (classLeafNodes_nonempty hD (c i))
        (fun t ↦ leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t)
      exact ht₀_eq ▸ Finset.inf'_le
        (fun t : classLeafNodes D (c i) ↦
          leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t.1)
        (Finset.mem_univ ⟨t₀, ht₀⟩)
    · obtain ⟨t₀, _, ht₀_eq⟩ := Finset.exists_mem_eq_inf'
        (Finset.univ_nonempty :
          (Finset.univ : Finset (classLeafNodes D (c i))).Nonempty)
        (fun t : classLeafNodes D (c i) ↦
          leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t.1)
      exact ht₀_eq ▸ Finset.inf'_le
        (fun t ↦ leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t) t₀.2
  linarith

private lemma leafErrorOfVars_nonneg_of_p1Feasible {D p n m : ℕ}
    {xL : Fin n → EuclideanSpace ℝ (Fin p)} {xU : Fin m → EuclideanSpace ℝ (Fin p)}
    {s : ℝ} {lam : ℕ} {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    (hf : IsP1Feasible D xL xU s lam ω γ yR yL ξ)
    {t : ℕ} (ht : t ∈ leafNodes1 D) (i : Fin n) :
    0 ≤ leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t :=
  add_nonneg
    (Finset.sum_nonneg fun b hb ↦ (hf.2.2.2.1 b (rightAncestors_subset_branchNodes1 ht hb) i).1)
    (Finset.sum_nonneg fun b hb ↦ (hf.2.2.2.1 b (leftAncestors_subset_branchNodes1 ht hb) i).2)

private lemma sum_indicator_drop_le {s : Finset ℕ} {f : ℕ → ℝ} {b₀ : ℕ}
    (hb₀ : b₀ ∈ s) (hle : ∀ b ∈ s, f b ≤ 1) (hzero : f b₀ ≤ 0) :
    ∑ b ∈ s, f b ≤ (s.card : ℝ) - 1 := by
  have h1 : ∑ b ∈ s, f b ≤ ∑ b ∈ s, (if b = b₀ then (0 : ℝ) else 1) := by
    refine Finset.sum_le_sum fun b hb ↦ ?_
    by_cases hbb : b = b₀
    · subst hbb; simp [hzero]
    · simp [hbb, hle b hb]
  have hsum : ∑ b ∈ s, (if b = b₀ then (0 : ℝ) else (1 : ℝ)) = (s.card : ℝ) - 1 := by
    rw [Finset.sum_ite, Finset.filter_eq', Finset.sum_filter]
    have hcard_erase : (s.erase b₀).card + 1 = s.card := Finset.card_erase_add_one hb₀
    have hcast : ((s.erase b₀).card : ℝ) + 1 = (s.card : ℝ) := by exact_mod_cast hcard_erase
    simp only [hb₀, ↓reduceIte, Finset.sum_const, Finset.card_singleton, nsmul_eq_mul, mul_zero,
      zero_add]
    have h1s : ∑ x ∈ s, (if ¬x = b₀ then (1 : ℝ) else 0) = ((s.erase b₀).card : ℝ) := by
      have hfil : ∑ x ∈ s, (if ¬x = b₀ then (1 : ℝ) else 0) =
          ∑ _x ∈ s.filter (fun x ↦ x ≠ b₀), (1 : ℝ) := by
        rw [Finset.sum_filter]
      rw [hfil, Finset.filter_ne', Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  linarith

/-- Lift from `(P1)` to `(P2)`: any `(P1)`-feasible point $(\omega, \gamma, y^R, y^L, \xi)$ whose
labeled leaf errors satisfy $\mathrm{LE}(y^R, y^L; t) \le B$, whose unlabeled margins satisfy
$|(\omega^b)^\top x^i - \gamma_b| \ge 1$ (no unlabeled point lies strictly inside $(-1, 1)$) and
$|(\omega^b)^\top x^i - \gamma_b| \le M - 1$, admits binary McCormick/big-$M$ variables
$(\alpha, \beta, z, \delta)$ making it `(P2)`-feasible with identical objective value. -/
theorem IsP1Feasible.exists_p2Feasible_eq_obj {D : ℕ} (hD : 1 ≤ D)
    {xL : Fin n → EuclideanSpace ℝ (Fin p)} {c : Fin n → ClassLabel}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {s B M C : ℝ} {lam : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    (hf : IsP1Feasible D xL xU s lam ω γ yR yL ξ)
    (hB : ∀ i : Fin n, ∀ t ∈ classLeafNodes D (c i),
      leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t ≤ B)
    (hgapU : ∀ b ∈ branchNodes1 D, ∀ i : Fin m, 1 ≤ |margin (ω b) (γ b) (xU i)|)
    (hM : ∀ b ∈ branchNodes1 D, ∀ i : Fin m, |margin (ω b) (γ b) (xU i)| ≤ M - 1) :
    ∃ α β z δ,
      IsP2Feasible D xL c xU s B M lam ω γ yR yL ξ α β z δ ∧
        p2Objective D c C β ξ = p1Objective hD c C yR yL ξ := by
  classical
  have hmin : ∀ i : Fin n, ∃ t₀ ∈ classLeafNodes D (c i),
      leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t₀ =
        (classLeafNodes D (c i)).inf' (classLeafNodes_nonempty hD (c i))
          (fun t ↦ leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t) := by
    intro i
    obtain ⟨t₀, ht₀, ht₀_eq⟩ := Finset.exists_mem_eq_inf' (classLeafNodes_nonempty hD (c i))
      (fun t ↦ leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t)
    exact ⟨t₀, ht₀, ht₀_eq.symm⟩
  let tSel : Fin n → ℕ := fun i ↦ (hmin i).choose
  have htSel_mem : ∀ i : Fin n, tSel i ∈ classLeafNodes D (c i) := fun i ↦ (hmin i).choose_spec.1
  have htSel_eq : ∀ i : Fin n,
      leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) (tSel i) =
        (classLeafNodes D (c i)).inf' (classLeafNodes_nonempty hD (c i))
          (fun t ↦ leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t) :=
    fun i ↦ (hmin i).choose_spec.2
  let α : Fin n → ℕ → ℝ := fun i t ↦ if t = tSel i then 1 else 0
  let β : Fin n → ℕ → ℝ := fun i t ↦
    α i t * leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t
  let z : ℕ → Fin m → ℝ := fun b i ↦ if margin (ω b) (γ b) (xU i) ≥ 1 then 1 else 0
  let δ : ℕ → Fin m → ℝ := fun t i ↦ leafIndicator ω γ (xU i) t
  have hmc : ∀ i : Fin n, ∀ t ∈ classLeafNodes D (c i),
      Optimization.IsMcCormickBound B
        (leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t) (α i t) (β i t) := by
    intro i t ht
    have hnn := leafErrorOfVars_nonneg_of_p1Feasible hf (classLeafNodes_subset D (c i) ht) i
    exact (Optimization.isMcCormickBound_iff_eq_mul_of_isBinary hnn (hB i t ht)
      (Optimization.isBinary_ite (t = tSel i))).mpr rfl
  refine ⟨α, β, z, δ, ?_, ?_⟩
  · refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, ?_, ?_,
      fun i t ht ↦ (hmc i t ht).2.1,
      fun i t ht ↦ (hmc i t ht).2.2.1,
      fun i t ht ↦ ⟨(hmc i t ht).2.2.2, (hmc i t ht).1⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, hf.2.2.2.2.1, hf.2.2.2.2.2⟩
    · intro i
      simp [α, htSel_mem i]
    · intro i t _
      exact Optimization.isBinary_ite (t = tSel i)
    · intro b hb i
      have hm := abs_le.mp (hM b hb i)
      by_cases hge : margin (ω b) (γ b) (xU i) ≥ 1
      · simp only [z, hge, ↓reduceIte]; linarith [hm.2]
      · simp only [z, hge, ↓reduceIte]
        have hle : margin (ω b) (γ b) (xU i) ≤ -1 := by
          rcases le_abs.mp (hgapU b hb i) with h | h <;> linarith
        linarith
    · intro b hb i
      have hm := abs_le.mp (hM b hb i)
      by_cases hge : margin (ω b) (γ b) (xU i) ≥ 1
      · simp only [z, hge, ↓reduceIte]; linarith
      · simp only [z, hge, ↓reduceIte]; linarith [hm.1]
    · intro b _ i
      exact Optimization.isBinary_ite (margin (ω b) (γ b) (xU i) ≥ 1)
    · intro t _ b hb i
      by_cases hp : SatisfiesLeafPath ω γ (xU i) t
      · simp [δ, leafIndicator_eq_one_of hp, z, hp.1 b hb]
      · simpa [δ, leafIndicator_eq_zero_of hp] using (Optimization.isBinary_ite _).nonneg
    · intro t _ b hb i
      by_cases hp : SatisfiesLeafPath ω γ (xU i) t
      · have hnot : ¬ (margin (ω b) (γ b) (xU i) ≥ 1) := by linarith [hp.2 b hb]
        simp [δ, leafIndicator_eq_one_of hp, z, hnot]
      · have hzle1 : z b i ≤ 1 := (Optimization.isBinary_ite _).le_one
        simp only [δ, leafIndicator_eq_zero_of hp]
        linarith
    · intro t ht i
      have htL : t ∈ leafNodes1 D := classLeafNodes_subset D .A ht
      have hcard : ((leftAncestors t).card : ℝ) + ((rightAncestors t).card : ℝ) = (D : ℝ) := by
        exact_mod_cast card_leftAncestors_add_rightAncestors htL
      by_cases hp : SatisfiesLeafPath ω γ (xU i) t
      · have hδ1 : δ t i = 1 := leafIndicator_eq_one_of hp
        have hsumR : ∑ b ∈ rightAncestors t, z b i = ((rightAncestors t).card : ℝ) := by
          calc
            ∑ b ∈ rightAncestors t, z b i = ∑ _b ∈ rightAncestors t, (1 : ℝ) :=
              Finset.sum_congr rfl fun b hb ↦ by simp [z, hp.1 b hb]
            _ = ((rightAncestors t).card : ℝ) := by simp
        have hsumL : ∑ b ∈ leftAncestors t, (-z b i + 1) = ((leftAncestors t).card : ℝ) := by
          calc
            ∑ b ∈ leftAncestors t, (-z b i + 1) = ∑ _b ∈ leftAncestors t, (1 : ℝ) :=
              Finset.sum_congr rfl fun b hb ↦ by
                have hnot : ¬ (margin (ω b) (γ b) (xU i) ≥ 1) := by linarith [hp.2 b hb]
                simp [z, hnot]
            _ = ((leftAncestors t).card : ℝ) := by simp
        rw [hδ1, hsumR, hsumL]
        linarith
      · have hδ0 : δ t i = 0 := leafIndicator_eq_zero_of hp
        have hbad : (∃ b ∈ rightAncestors t, z b i = 0) ∨
            (∃ b ∈ leftAncestors t, z b i = 1) := by
          by_contra hnone
          push Not at hnone
          apply hp
          refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
          · by_cases hge : margin (ω b) (γ b) (xU i) ≥ 1
            · exact hge
            · exfalso; exact hnone.1 b hb (by simp [z, hge])
          · have hnot : ¬ (margin (ω b) (γ b) (xU i) ≥ 1) := fun hge ↦
              hnone.2 b hb (by simp [z, hge])
            rcases le_abs.mp (hgapU b (leftAncestors_subset_branchNodes1 htL hb) i) with h | h <;>
              linarith
        have hsumR_le : ∑ b ∈ rightAncestors t, z b i ≤ ((rightAncestors t).card : ℝ) := by
          calc
            ∑ b ∈ rightAncestors t, z b i ≤ ∑ _b ∈ rightAncestors t, (1 : ℝ) :=
              Finset.sum_le_sum fun b _ ↦ (Optimization.isBinary_ite _).le_one
            _ = ((rightAncestors t).card : ℝ) := by simp
        have hsumL_le : ∑ b ∈ leftAncestors t, (-z b i + 1) ≤ ((leftAncestors t).card : ℝ) := by
          calc
            ∑ b ∈ leftAncestors t, (-z b i + 1) ≤ ∑ _b ∈ leftAncestors t, (1 : ℝ) :=
              Finset.sum_le_sum fun b _ ↦ by linarith [(Optimization.isBinary_ite
                (margin (ω b) (γ b) (xU i) ≥ 1)).nonneg]
            _ = ((leftAncestors t).card : ℝ) := by simp
        rcases hbad with ⟨b₀, hb₀, hzb₀⟩ | ⟨b₀, hb₀, hzb₀⟩
        · have hdrop := sum_indicator_drop_le (f := fun b ↦ z b i) hb₀
            (fun b _ ↦ (Optimization.isBinary_ite _).le_one) (by linarith [hzb₀])
          rw [hδ0]; linarith
        · have hdrop := sum_indicator_drop_le (f := fun b ↦ -z b i + 1) hb₀
            (fun b _ ↦ by linarith [(Optimization.isBinary_ite
              (margin (ω b) (γ b) (xU i) ≥ 1)).nonneg]) (by linarith [hzb₀])
          rw [hδ0]; linarith
    · intro t _ i
      exact leafIndicator_eq_zero_or_one ω γ (xU i) t
  · rw [p2Objective_def, p1Objective_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      ∑ t ∈ classLeafNodes D (c i), β i t
        = β i (tSel i) := by
          refine Finset.sum_eq_single (tSel i) ?_ ?_
          · intro t _ hne; simp [β, α, hne]
          · intro hmem; exact (hmem (htSel_mem i)).elim
      _ = leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) (tSel i) := by simp [β, α]
      _ = (classLeafNodes D (c i)).inf' (classLeafNodes_nonempty hD (c i))
            (fun t ↦ leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t) := htSel_eq i

/-- Pointwise optimality bridge from `(P2)` to `(P1)`: if a tuple is `(P2)`-optimal, then its
`(P1)` projection is `(P1)`-feasible and achieves objective at most that of every `(P1)`-feasible
candidate `(ω', γ', yR', yL', ξ')` satisfying the leaf-error bound `B`, the unlabeled margin slab
condition `1 ≤ |margin|`, and the big-$M$ margin bound `|margin| ≤ M - 1`. -/
theorem IsP2Optimal.p1Objective_le_of_bounded {D : ℕ} (hD : 1 ≤ D)
    {xL : Fin n → EuclideanSpace ℝ (Fin p)} {c : Fin n → ClassLabel}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {s B M C : ℝ} {lam : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    {α β : Fin n → ℕ → ℝ} {z δ : ℕ → Fin m → ℝ}
    (hopt2 : IsP2Optimal D xL c xU s B M C lam ω γ yR yL ξ α β z δ)
    {ω' : ℕ → EuclideanSpace ℝ (Fin p)} {γ' : ℕ → ℝ}
    {yR' yL' : ℕ → Fin n → ℝ} {ξ' : ℝ}
    (hp1' : IsP1Feasible D xL xU s lam ω' γ' yR' yL' ξ')
    (hB' : ∀ i : Fin n, ∀ t ∈ classLeafNodes D (c i),
      leafErrorOfVars (fun b ↦ yR' b i) (fun b ↦ yL' b i) t ≤ B)
    (hgapU' : ∀ b ∈ branchNodes1 D, ∀ i : Fin m, 1 ≤ |margin (ω' b) (γ' b) (xU i)|)
    (hM' : ∀ b ∈ branchNodes1 D, ∀ i : Fin m, |margin (ω' b) (γ' b) (xU i)| ≤ M - 1) :
    IsP1Feasible D xL xU s lam ω γ yR yL ξ ∧
      p1Objective hD c C yR yL ξ ≤ p1Objective hD c C yR' yL' ξ' := by
  obtain ⟨hp1, hobj_le⟩ := hopt2.1.toP1Feasible hD
  refine ⟨hp1, ?_⟩
  obtain ⟨α', β', z', δ', hfeas', hobj'⟩ :=
    hp1'.exists_p2Feasible_eq_obj (C := C) hD hB' hgapU' hM'
  have hopt_le := hopt2.2 ω' γ' yR' yL' ξ' α' β' z' δ' hfeas'
  linarith

/-- Bridge from `(P2)` optimality to global `(P1)` optimality: if there exists a `(P1)`-optimal
solution `(ω₀, γ₀, yR₀, yL₀, ξ₀)` satisfying the leaf-error bound `B`, the unlabeled margin slab
condition `1 ≤ |margin|`, and the big-$M$ margin bound `|margin| ≤ M - 1`, then any
`(P2)`-optimal solution projects to a global `(P1)`-optimal solution. -/
theorem IsP2Optimal.toP1Optimal_of_exists_p1Optimal_bounded {D : ℕ} (hD : 1 ≤ D)
    {xL : Fin n → EuclideanSpace ℝ (Fin p)} {c : Fin n → ClassLabel}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {s B M C : ℝ} {lam : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    {α β : Fin n → ℕ → ℝ} {z δ : ℕ → Fin m → ℝ}
    (hopt2 : IsP2Optimal D xL c xU s B M C lam ω γ yR yL ξ α β z δ)
    (hex : ∃ ω₀ γ₀ yR₀ yL₀ ξ₀,
      IsP1Optimal hD xL c xU s C lam ω₀ γ₀ yR₀ yL₀ ξ₀ ∧
      (∀ i : Fin n, ∀ t ∈ classLeafNodes D (c i),
        leafErrorOfVars (fun b ↦ yR₀ b i) (fun b ↦ yL₀ b i) t ≤ B) ∧
      (∀ b ∈ branchNodes1 D, ∀ i : Fin m, 1 ≤ |margin (ω₀ b) (γ₀ b) (xU i)|) ∧
      (∀ b ∈ branchNodes1 D, ∀ i : Fin m, |margin (ω₀ b) (γ₀ b) (xU i)| ≤ M - 1)) :
    IsP1Optimal hD xL c xU s C lam ω γ yR yL ξ := by
  obtain ⟨hp1, _⟩ := hopt2.1.toP1Feasible (C := C) hD
  obtain ⟨ω₀, γ₀, yR₀, yL₀, ξ₀, hopt0, hB0, hgap0, hM0⟩ := hex
  have hle0 := (hopt2.p1Objective_le_of_bounded hD hopt0.1 hB0 hgap0 hM0).2
  exact ⟨hp1, fun ω' γ' yR' yL' ξ' hp1' ↦ hle0.trans (hopt0.2 ω' γ' yR' yL' ξ' hp1')⟩

/-- Forward lifting from `(P1)` optimality to `(P2)` optimality: any `(P1)`-optimal solution
satisfying the leaf-error bound `B`, the unlabeled margin slab condition `1 ≤ |margin|`, and the
big-$M$ margin bound `|margin| ≤ M - 1` extends to a `(P2)`-optimal solution. -/
theorem IsP1Optimal.exists_p2Optimal_of_bounded {D : ℕ} (hD : 1 ≤ D)
    {xL : Fin n → EuclideanSpace ℝ (Fin p)} {c : Fin n → ClassLabel}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {s B M C : ℝ} {lam : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    (hopt : IsP1Optimal hD xL c xU s C lam ω γ yR yL ξ)
    (hB : ∀ i : Fin n, ∀ t ∈ classLeafNodes D (c i),
      leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t ≤ B)
    (hgapU : ∀ b ∈ branchNodes1 D, ∀ i : Fin m, 1 ≤ |margin (ω b) (γ b) (xU i)|)
    (hM : ∀ b ∈ branchNodes1 D, ∀ i : Fin m, |margin (ω b) (γ b) (xU i)| ≤ M - 1) :
    ∃ α β z δ, IsP2Optimal D xL c xU s B M C lam ω γ yR yL ξ α β z δ := by
  obtain ⟨α, β, z, δ, hfeas2, hobj2⟩ :=
    hopt.1.exists_p2Feasible_eq_obj (C := C) hD hB hgapU hM
  refine ⟨α, β, z, δ, hfeas2, fun ω' γ' yR' yL' ξ' α' β' z' δ' hf' ↦ ?_⟩
  obtain ⟨hp1', hle'⟩ := hf'.toP1Feasible hD
  have hopt_le := hopt.2 ω' γ' yR' yL' ξ' hp1'
  linarith

private lemma prop1_bounds_for_split [NeZero (n + m)] {D : ℕ}
    {xL : Fin n → EuclideanSpace ℝ (Fin p)} {xU : Fin m → EuclideanSpace ℝ (Fin p)}
    {s : ℝ} (hs : 0 < s)
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    (hbox : ∀ b ∈ branchNodes1 D, ∀ j : Fin p, -s ≤ ω b j ∧ ω b j ≤ s)
    (hsep : ∀ b ∈ branchNodes1 D,
      (∃ iLo : Fin (n + m), margin (ω b) (γ b) (Fin.append xL xU iLo) ≤ 0) ∧
      (∃ iHi : Fin (n + m), 0 ≤ margin (ω b) (γ b) (Fin.append xL xU iHi))) :
    (∀ i : Fin n, ∀ t ∈ leafNodes1 D,
      leafError ω γ (xL i) t ≤ leafErrorBound D p (dataDiameter (Fin.append xL xU)) s) ∧
    (∀ b ∈ branchNodes1 D, ∀ i : Fin m,
      |margin (ω b) (γ b) (xU i)| ≤ bigMValue p (dataDiameter (Fin.append xL xU)) s - 1) := by
  have hprop := prop1_repaired_separating_bounds (D := D) (x := Fin.append xL xU) hs hbox hsep
  refine ⟨fun i t ht ↦ ?_, fun b hb i ↦ ?_⟩
  · simpa [Fin.append_left] using (hprop.2.2 t ht (Fin.castAdd m i)).2
  · rw [bigMValue_def]
    have hm := hprop.1 b hb (Fin.natAdd n i)
    rw [Fin.append_right] at hm
    linarith

private lemma leafErrorOfVars_eq_leafError_of_exact {D p n : ℕ}
    {xL : Fin n → EuclideanSpace ℝ (Fin p)}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ}
    (htight : ∀ b ∈ branchNodes1 D, ∀ i : Fin n,
      yR b i = branchErrorR (ω b) (γ b) (xL i) ∧ yL b i = branchErrorL (ω b) (γ b) (xL i))
    {t : ℕ} (ht : t ∈ leafNodes1 D) (i : Fin n) :
    leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t = leafError ω γ (xL i) t := by
  rw [leafErrorOfVars_def, leafError_def]
  congr 1
  · exact Finset.sum_congr rfl fun b hb ↦
      (htight b (rightAncestors_subset_branchNodes1 ht hb) i).1
  · exact Finset.sum_congr rfl fun b hb ↦
      (htight b (leftAncestors_subset_branchNodes1 ht hb) i).2

/-- Separating-hyperplane lifting from `(P1)` optimality to `(P2)` optimality:
any `(P1)`-optimal solution with exact branch errors, separating hyperplanes on `[X_l, X_u]`,
and unlabeled margin separation `1 ≤ |margin|` extends to a `(P2)`-optimal solution with
$B = B(s)$ and $M = \eta s \sqrt{p} + 1$. -/
theorem IsP1Optimal.exists_p2Optimal_of_separating [NeZero (n + m)] {D : ℕ} (hD : 1 ≤ D)
    {xL : Fin n → EuclideanSpace ℝ (Fin p)} {c : Fin n → ClassLabel}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {s C : ℝ} (hs : 0 < s) {lam : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    (hopt : IsP1Optimal hD xL c xU s C lam ω γ yR yL ξ)
    (htight : ∀ b ∈ branchNodes1 D, ∀ i : Fin n,
      yR b i = branchErrorR (ω b) (γ b) (xL i) ∧ yL b i = branchErrorL (ω b) (γ b) (xL i))
    (hsep : ∀ b ∈ branchNodes1 D,
      (∃ iLo : Fin (n + m), margin (ω b) (γ b) (Fin.append xL xU iLo) ≤ 0) ∧
      (∃ iHi : Fin (n + m), 0 ≤ margin (ω b) (γ b) (Fin.append xL xU iHi)))
    (hgapU : ∀ b ∈ branchNodes1 D, ∀ i : Fin m, 1 ≤ |margin (ω b) (γ b) (xU i)|) :
    let xAll := Fin.append xL xU
    ∃ α β z δ,
      IsP2Optimal D xL c xU s (leafErrorBound D p (dataDiameter xAll) s)
        (bigMValue p (dataDiameter xAll) s) C lam ω γ yR yL ξ α β z δ := by
  obtain ⟨hB_le, hM_le⟩ := prop1_bounds_for_split hs hopt.1.2.2.1 hsep
  refine hopt.exists_p2Optimal_of_bounded hD (fun i t ht ↦ ?_) hgapU hM_le
  have htL : t ∈ leafNodes1 D := classLeafNodes_subset D (c i) ht
  rw [leafErrorOfVars_eq_leafError_of_exact htight htL i]
  exact hB_le i t htL

/-- Combined `(P1)`-to-`(P2)` optimality bridge without pre-assumed exact branch errors:
if `(ω, γ, yR, yL, ξ)` is `(P1)`-optimal with separating hyperplanes on `[X_l, X_u]` and
`1 ≤ |margin|` on unlabeled data, replacing `(yR, yL)` with exact branch errors yields a
`(P2)`-optimal solution at $B = B(s)$ and $M = \eta s \sqrt{p} + 1$. -/
theorem IsP1Optimal.exists_tight_p2Optimal_of_separating [NeZero (n + m)] {D : ℕ} (hD : 1 ≤ D)
    {xL : Fin n → EuclideanSpace ℝ (Fin p)} {c : Fin n → ClassLabel}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {s C : ℝ} (hs : 0 < s) {lam : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    (hopt : IsP1Optimal hD xL c xU s C lam ω γ yR yL ξ)
    (hsep : ∀ b ∈ branchNodes1 D,
      (∃ iLo : Fin (n + m), margin (ω b) (γ b) (Fin.append xL xU iLo) ≤ 0) ∧
      (∃ iHi : Fin (n + m), 0 ≤ margin (ω b) (γ b) (Fin.append xL xU iHi)))
    (hgapU : ∀ b ∈ branchNodes1 D, ∀ i : Fin m, 1 ≤ |margin (ω b) (γ b) (xU i)|) :
    let xAll := Fin.append xL xU
    ∃ yR' yL' α β z δ,
      IsP2Optimal D xL c xU s (leafErrorBound D p (dataDiameter xAll) s)
        (bigMValue p (dataDiameter xAll) s) C lam ω γ yR' yL' ξ α β z δ := by
  let yR' : ℕ → Fin n → ℝ := fun b i ↦ branchErrorR (ω b) (γ b) (xL i)
  let yL' : ℕ → Fin n → ℝ := fun b i ↦ branchErrorL (ω b) (γ b) (xL i)
  obtain ⟨hfeas', hle'⟩ := hopt.1.tight_branchError hD
  have hopt' : IsP1Optimal hD xL c xU s C lam ω γ yR' yL' ξ :=
    ⟨hfeas', fun ω₁ γ₁ yR₁ yL₁ ξ₁ hf₁ ↦ hle'.trans (hopt.2 ω₁ γ₁ yR₁ yL₁ ξ₁ hf₁)⟩
  obtain ⟨α, β, z, δ, hopt2⟩ := hopt'.exists_p2Optimal_of_separating hD hs
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) hsep hgapU
  exact ⟨yR', yL', α, β, z, δ, hopt2⟩

/-- Combined `(P2)`-to-`(P1)` optimality bridge under separating `(P1)` existence:
if `(P1)` attains its global optimum at some solution whose hyperplanes separate `[X_l, X_u]` and
whose unlabeled margins satisfy `1 ≤ |margin|`, then any `(P2)`-optimal solution at $B = B(s)$
and $M = \eta s \sqrt{p} + 1$ projects to a global `(P1)`-optimal solution. -/
theorem IsP2Optimal.toP1Optimal_of_exists_p1Optimal_separating [NeZero (n + m)] {D : ℕ}
    (hD : 1 ≤ D) {xL : Fin n → EuclideanSpace ℝ (Fin p)} {c : Fin n → ClassLabel}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {s C : ℝ} (hs : 0 < s) {lam : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    {α β : Fin n → ℕ → ℝ} {z δ : ℕ → Fin m → ℝ}
    (hopt2 : IsP2Optimal D xL c xU s
      (leafErrorBound D p (dataDiameter (Fin.append xL xU)) s)
      (bigMValue p (dataDiameter (Fin.append xL xU)) s) C lam ω γ yR yL ξ α β z δ)
    (hex : ∃ ω₀ γ₀ yR₀ yL₀ ξ₀,
      IsP1Optimal hD xL c xU s C lam ω₀ γ₀ yR₀ yL₀ ξ₀ ∧
      (∀ b ∈ branchNodes1 D,
        (∃ iLo : Fin (n + m), margin (ω₀ b) (γ₀ b) (Fin.append xL xU iLo) ≤ 0) ∧
        (∃ iHi : Fin (n + m), 0 ≤ margin (ω₀ b) (γ₀ b) (Fin.append xL xU iHi))) ∧
      (∀ b ∈ branchNodes1 D, ∀ i : Fin m, 1 ≤ |margin (ω₀ b) (γ₀ b) (xU i)|)) :
    IsP1Optimal hD xL c xU s C lam ω γ yR yL ξ := by
  obtain ⟨ω₀, γ₀, yR₀, yL₀, ξ₀, hopt0, hsep0, hgap0⟩ := hex
  let yR₁ : ℕ → Fin n → ℝ := fun b i ↦ branchErrorR (ω₀ b) (γ₀ b) (xL i)
  let yL₁ : ℕ → Fin n → ℝ := fun b i ↦ branchErrorL (ω₀ b) (γ₀ b) (xL i)
  obtain ⟨hfeas1, hle1⟩ := hopt0.1.tight_branchError hD
  have hopt1 : IsP1Optimal hD xL c xU s C lam ω₀ γ₀ yR₁ yL₁ ξ₀ :=
    ⟨hfeas1, fun ω' γ' yR' yL' ξ' hf' ↦ hle1.trans (hopt0.2 ω' γ' yR' yL' ξ' hf')⟩
  obtain ⟨hB_le, hM_le⟩ := prop1_bounds_for_split hs hopt1.1.2.2.1 hsep0
  refine hopt2.toP1Optimal_of_exists_p1Optimal_bounded hD
    ⟨ω₀, γ₀, yR₁, yL₁, ξ₀, hopt1, fun i t ht ↦ ?_, hgap0, hM_le⟩
  have htL : t ∈ leafNodes1 D := classLeafNodes_subset D (c i) ht
  rw [leafErrorOfVars_eq_leafError_of_exact (fun _ _ _ ↦ ⟨rfl, rfl⟩) htL i]
  exact hB_le i t htL

/-- **Big-$M$ validity under explicit margin bounds**:
if a feasible point of `(P2)` (for some big-$M$ value $M'$) satisfies the margin bound
$|(\omega^b)^\top x^i - \gamma_b| \le \eta s \sqrt{p}$ for all $b \in \mathcal{T}_B$ and
$i \in \mathrm{Fin}\, m$, then it satisfies both big-$M$ branching constraints for
$M = \eta s \sqrt{p} + 1$, and is therefore feasible for `(P2)` at $M = \eta s \sqrt{p} + 1$. -/
theorem theo2_bigM_repaired_sufficient
    {D : ℕ} {xL : Fin n → EuclideanSpace ℝ (Fin p)} {c : Fin n → ClassLabel}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {s B M' η : ℝ} {lam : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    {α β : Fin n → ℕ → ℝ} {z δ : ℕ → Fin m → ℝ}
    (hf : IsP2Feasible D xL c xU s B M' lam ω γ yR yL ξ α β z δ)
    (hmargin : ∀ b ∈ branchNodes1 D, ∀ i : Fin m,
      |margin (ω b) (γ b) (xU i)| ≤ η * s * Real.sqrt (p : ℝ)) :
    IsP2Feasible D xL c xU s B (bigMValue p η s) lam ω γ yR yL ξ α β z δ := by
  have hbig1_new : ∀ b ∈ branchNodes1 D, ∀ i : Fin m,
      margin (ω b) (γ b) (xU i) ≤ z b i * bigMValue p η s - 1 := by
    intro b hb i
    have hm := abs_le.mp (hmargin b hb i)
    have hbin := hf.2.2.2.2.2.2.2.2.2.2.2.1 b hb i
    rcases hbin with hz0 | hz1
    · have hle : margin (ω b) (γ b) (xU i) ≤ -1 := (hf.z_iff_margin hb i).2.mp hz0
      rw [hz0]; linarith
    · rw [hz1, bigMValue_def]; linarith [hm.2]
  have hbig2_new : ∀ b ∈ branchNodes1 D, ∀ i : Fin m,
      -(1 - z b i) * bigMValue p η s + 1 ≤ margin (ω b) (γ b) (xU i) := by
    intro b hb i
    have hm := abs_le.mp (hmargin b hb i)
    have hbin := hf.2.2.2.2.2.2.2.2.2.2.2.1 b hb i
    rcases hbin with hz0 | hz1
    · rw [hz0, bigMValue_def]; linarith [hm.1]
    · have hge : margin (ω b) (γ b) (xU i) ≥ 1 := (hf.z_iff_margin hb i).1.mp hz1
      rw [hz1]; linarith
  exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hbig1_new, hbig2_new,
    hf.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **Big-$M$ validity for hyperplanes separating the unlabeled data**:
for a nonempty unlabeled dataset `xU : Fin m → EuclideanSpace ℝ (Fin p)` and `s > 0`, any feasible
point of `(P2)` (at any big-$M$ constant $M'$) whose branch hyperplanes separate `xU` satisfies
both big-$M$ branching constraints at $M = \eta s \sqrt{p} + 1$ with
$\eta = \max_{i, k \in \mathrm{Fin}\, m} \|x_U^i - x_U^k\|$. -/
theorem theo2_bigM_repaired_separating [NeZero m]
    {D : ℕ} {xL : Fin n → EuclideanSpace ℝ (Fin p)} {c : Fin n → ClassLabel}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {s B M' : ℝ} (hs : 0 < s) {lam : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    {α β : Fin n → ℕ → ℝ} {z δ : ℕ → Fin m → ℝ}
    (hf : IsP2Feasible D xL c xU s B M' lam ω γ yR yL ξ α β z δ)
    (hsep : ∀ b ∈ branchNodes1 D,
      (∃ iLo : Fin m, margin (ω b) (γ b) (xU iLo) ≤ 0) ∧
      (∃ iHi : Fin m, 0 ≤ margin (ω b) (γ b) (xU iHi))) :
    IsP2Feasible D xL c xU s B (bigMValue p (dataDiameter xU) s) lam ω γ yR yL ξ α β z δ :=
  theo2_bigM_repaired_sufficient hf fun b hb i ↦
    abs_margin_le_of_separating (le_of_lt hs) (hf.2.2.1 b hb) (hsep b hb).1 (hsep b hb).2 i

/-- **Big-$M$ validity for hyperplanes separating the full dataset `[X_l, X_u]`**:
for `s > 0` and nonempty combined data `Fin.append xL xU : Fin (n + m) → EuclideanSpace ℝ (Fin p)`,
any feasible point of `(P2)` (at any big-$M$ constant $M'$) whose branch hyperplanes separate the
combined dataset `[X_l, X_u]` satisfies both big-$M$ branching constraints at
$M = \eta s \sqrt{p} + 1$ with $\eta = \max_{i, k \in [1, N]} \|x^i - x^k\|$. -/
theorem theo2_bigM_repaired_separating_all [NeZero (n + m)]
    {D : ℕ} {xL : Fin n → EuclideanSpace ℝ (Fin p)} {c : Fin n → ClassLabel}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {s B M' : ℝ} (hs : 0 < s) {lam : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    {α β : Fin n → ℕ → ℝ} {z δ : ℕ → Fin m → ℝ}
    (hf : IsP2Feasible D xL c xU s B M' lam ω γ yR yL ξ α β z δ)
    (hsep : ∀ b ∈ branchNodes1 D,
      (∃ iLo : Fin (n + m), margin (ω b) (γ b) (Fin.append xL xU iLo) ≤ 0) ∧
      (∃ iHi : Fin (n + m), 0 ≤ margin (ω b) (γ b) (Fin.append xL xU iHi))) :
    IsP2Feasible D xL c xU s B (bigMValue p (dataDiameter (Fin.append xL xU)) s)
      lam ω γ yR yL ξ α β z δ :=
  theo2_bigM_repaired_sufficient hf fun b hb i ↦ by
    simpa [Fin.append_right] using
      abs_margin_le_of_separating (le_of_lt hs) (hf.2.2.1 b hb) (hsep b hb).1 (hsep b hb).2
        (Fin.natAdd n i)

end ProblemP2

end Papers.arxiv_2401_09848
