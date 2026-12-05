module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor N. Ignashin, Demyan V. Yarmoshik,
   "Modifications of the Frank-Wolfe algorithm in the problem of finding an equilibrium
   distribution of traffic flows", arXiv:2403.04863, https://arxiv.org/abs/2403.04863v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Igor N. Ignashin and Demyan V. Yarmoshik,
"Modifications of the Frank-Wolfe algorithm in the problem of finding an equilibrium distribution
of traffic flows", arXiv:2403.04863 (v1), https://arxiv.org/abs/2403.04863v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2403_04863/README.md.
-/

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric
/-!
# N-Conjugate, Bi-Conjugate, and Conjugate Frank-Wolfe Directions

Formalization of the algebraic direction recurrences, Hessian-conjugacy identities, uniqueness
laws, and window-reset rules for the Conjugate Frank-Wolfe (CFW), Bi-conjugate Frank-Wolfe (BFW),
and `N`-conjugate Frank-Wolfe (NFW) algorithms introduced in Igor N. Ignashin and
Demyan V. Yarmoshik, *"Modifications of the Frank-Wolfe algorithm in the problem of finding an
equilibrium distribution of traffic flows"* (`arXiv:2403.04863v1`).

All vector-space identities are developed over an arbitrary real module `V`, and all Hessian
conjugacy and coefficient recurrences are developed over an arbitrary real inner-product space `V`,
specializing directly to Euclidean edge-flow spaces `EuclideanSpace ℝ E`.

## Main declarations

- **Step residuals, telescoping sums, and NFW directions**:
  `Papers.arxiv_2403_04863.residualDir` ,
  `Papers.arxiv_2403_04863.target_sub_lineSearchStep_eq_residualDir` ,
  `Papers.arxiv_2403_04863.target_sub_add_smul_eq_residualDir` ,
  `Papers.arxiv_2403_04863.target_sub_eq_telescoping_sum` ,
  `Papers.arxiv_2403_04863.target_diff_eq_residualDir_sub_dir` ,
  `Papers.arxiv_2403_04863.nfwTarget` ,
  `Papers.arxiv_2403_04863.nfwTarget_mem_of_convex`, `Papers.arxiv_2403_04863.nfwDirection`,
  `Papers.arxiv_2403_04863.nfwDirection_eq_of_sum_eq_one` ,
  `Papers.arxiv_2403_04863.nfwDirection_eq_telescoping_traj` ,
  `Papers.arxiv_2403_04863.nfwDirection_eq_residual_diff_traj` ,
  `Papers.arxiv_2403_04863.nfwDirection_eq_expanded_traj` ,
  `Papers.arxiv_2403_04863.lagTarget_sub_eq_sum_residualDir_sub_sum`,
  `Papers.arxiv_2403_04863.nfwDirection_eq_expanded_lag`.
- **Pairwise `H`-conjugacy and simplified pairing identities**:
  `Papers.arxiv_2403_04863.IsHConjugate`, `Papers.arxiv_2403_04863.IsPairwiseHConjugateOn`,
  `Papers.arxiv_2403_04863.nfwCrossPairing`, `Papers.arxiv_2403_04863.nfwDiagPairing`,
  `Papers.arxiv_2403_04863.inner_H_nfwDirection_eq_simplified`,
  `Papers.arxiv_2403_04863.inner_H_nfwDirection_eq_add_pairings`,
  `Papers.arxiv_2403_04863.inner_H_nfwDirection_traj_eq_simplified`,
  `Papers.arxiv_2403_04863.inner_H_nfwDirection_traj_eq_add_pairings`.
- **Backward recurrence, conjugacy extension, and uniqueness**:
  `Papers.arxiv_2403_04863.nfwBeta` , `Papers.arxiv_2403_04863.nfwBeta_top` ,
  `Papers.arxiv_2403_04863.nfwBeta_step` ,
  `Papers.arxiv_2403_04863.nfwAlphaZero`, `Papers.arxiv_2403_04863.nfwAlpha`,
  `Papers.arxiv_2403_04863.nfwAlphaZero_add_sum_nfwAlpha` ,
  `Papers.arxiv_2403_04863.isHConjugate_nfwDirection` ,
  `Papers.arxiv_2403_04863.isHConjugate_nfwDirection_traj`,
  `Papers.arxiv_2403_04863.isPairwiseHConjugateOn_cons_nfwDirection`,
  `Papers.arxiv_2403_04863.isPairwiseHConjugateOn_cons_nfwDirection_traj`,
  `Papers.arxiv_2403_04863.eq_nfwAlpha_of_isHConjugate` ,
  `Papers.arxiv_2403_04863.exists_isHConjugate_nfwDirection_iff` .
- **Specializations (`N = 1`, `N = 2`), clamping, window reset, and concrete witnesses**:
  `Papers.arxiv_2403_04863.cfwAlpha` , `Papers.arxiv_2403_04863.projectToIcc` ,
  `Papers.arxiv_2403_04863.cfwTarget_isHConjugate` ,
  `Papers.arxiv_2403_04863.cfwAlpha_eq_nfwAlpha_one` ,
  `Papers.arxiv_2403_04863.cfwTarget_clamped_mem` ,
  `Papers.arxiv_2403_04863.nfwBeta_two_two`, `Papers.arxiv_2403_04863.nfwBeta_two_one`,
  `Papers.arxiv_2403_04863.isBiHConjugate_nfwDirection_two` ,
  `Papers.arxiv_2403_04863.nfwWindowNext` ,
  `Papers.arxiv_2403_04863.nfwWindowNext_mem_Icc` ,
  `Papers.arxiv_2403_04863.cfw_alg2_denom_discrepancy_witness` ,
  `Papers.arxiv_2403_04863.nfw_three_conjugate_witness`.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2403.04863v1`):
- Paragraph "Алгоритмы — Conjugate Frank-Wolfe", lines 279--323 (`\tag{convex combination}`,
  `\tag{conjugate}`, `\tag{bi-conjugate}`, `\tag{assumption}`, and Algorithm 2
  `\label{alg::conjugate-frank-wolfe}`): `cfwAlpha`, `projectToIcc`, `cfwTarget_isHConjugate`,
  `cfwAlpha_eq_nfwAlpha_one`, `cfwTarget_clamped_mem`, `nfwBeta_two_two`, `nfwBeta_two_one`,
  `isBiHConjugate_nfwDirection_two`.
- Paragraph "Алгоритмы — N-conjugate Frank-Wolfe", equations (1)--(9), lines 404--443
  (`\tag{convex combination}`, `\tag{direction}`, `\tag{telescop sum}`, `\tag{direction NFW}`):
  `residualDir`, `target_sub_lineSearchStep_eq_residualDir`, `target_sub_eq_telescoping_sum`,
  `target_diff_eq_residualDir_sub_dir`, `nfwTarget`, `nfwTarget_mem_of_convex`, `nfwDirection`,
  `nfwDirection_eq_telescoping_traj`, `nfwDirection_eq_residual_diff_traj`,
  `nfwDirection_eq_expanded_traj`, `nfwDirection_eq_expanded_lag`.
- Paragraph "Алгоритмы — N-conjugate Frank-Wolfe", equations (10)--(18), lines 445--473
  (`\tag{conjugate}`, `\tag{assumption}`, `\tag{A}`, `\tag{B}`, `\tag{simplified}`,
  `\tag{add A and B}`, `\tag{convex combination}`): `IsHConjugate`, `IsPairwiseHConjugateOn`,
  `nfwCrossPairing`, `nfwDiagPairing`, `inner_H_nfwDirection_eq_simplified`,
  `inner_H_nfwDirection_eq_add_pairings`, `nfwBeta`, `nfwBeta_top`, `nfwBeta_step`,
  `nfwAlphaZero`, `nfwAlpha`, `nfwAlphaZero_add_sum_nfwAlpha`, `isHConjugate_nfwDirection`,
  `isPairwiseHConjugateOn_cons_nfwDirection`, `eq_nfwAlpha_of_isHConjugate`.
- Window reset rule and Algorithm 5 (`\label{alg::N-conjugate-frank-wolfe}`, lines 476--503):
  `nfwWindowNext`, `nfwWindowNext_of_gt`, `nfwWindowNext_of_le_of_lt`,
  `nfwWindowNext_of_le_of_eq`, `nfwWindowNext_mem_Icc`.

## Formalization Notes

- **Algorithm 2, line 313 (`arXiv:2403.04863v1`)**:
  Line 313 prints the CFW step-weight denominator as `(x^* - f^k)^T H^k (s^k - f^{k-1})` rather
  than the Mitradjieva--Lindberg denominator `(x^* - f^k)^T H^k (s^k - x^*)`. When the prior step
  size satisfies `γ_{k-1} ∈ (0, 1)` and `x^* ≠ f^{k-1}`, replacing `x^*` by `f^{k-1}` in the
  denominator alters the ratio so that `(α x^* + (1 - α) s^k) - f^k` fails the conjugacy condition
  `(d^k)^T H^k d^{k-1} = 0` of line 289 (and disagrees with the `N_{curr} = 1` case of equations
  (16)--(18)). `Papers.arxiv_2403_04863.cfwAlpha` formalizes the repaired denominator
  `(s^k - x^*)`
  (`Papers.arxiv_2403_04863.cfwTarget_isHConjugate`,
  `Papers.arxiv_2403_04863.cfwAlpha_eq_nfwAlpha_one` ), while
  `Papers.arxiv_2403_04863.cfw_alg2_denom_discrepancy_witness` exhibits a concrete feasible
  trajectory in
  `EuclideanSpace ℝ (Fin 2)` where `cfwAlpha` lies strictly in `(0, 1)` and achieves `H`-conjugacy
  whereas the printed `(s^k - f^{k-1})` denominator fails `H`-conjugacy both before and after
  clamping to `[0, α_max]` for every `α_max ∈ [0, 1]`.
-/

@[expose] public section

namespace Papers.arxiv_2403_04863

open scoped InnerProductSpace
/-! ### Step Residuals, Telescoping Sums, and `N`-Conjugate Direction Expansions -/
section Telescoping

variable {V : Type*} [AddCommGroup V]

private lemma telescoping_range_sum (s : ℕ → V) (a n : ℕ) :
    (∑ i ∈ Finset.range n, (s (a + i) - s (a + i + 1))) = s a - s (a + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    abel

/-- Telescoping decomposition of the lagged target displacement `s (k - m) - fCurr` into adjacent
target differences plus the one-step lag displacement `s (k - 1) - fCurr` whenever `1 ≤ m ≤ k`. -/
theorem target_sub_eq_telescoping_sum (s : ℕ → V) (fCurr : V) {k m : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ k) :
    s (k - m) - fCurr =
      (∑ i ∈ Finset.range (m - 1), (s (k - m + i) - s (k - m + i + 1))) +
        (s (k - 1) - fCurr) := by
  rw [telescoping_range_sum]
  have hidx : k - m + (m - 1) = k - 1 := by omega
  rw [hidx]
  abel
end Telescoping
section StepResidualsAndDirections

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Residual direction `(1 - γ) • d` remaining toward the previous target after a convex step of
size `γ`. -/
def residualDir (γ : ℝ) (d : V) : V := (1 - γ) • d

/-- Definitional unfolding of `residualDir`. -/
theorem residualDir_def (γ : ℝ) (d : V) : residualDir γ d = (1 - γ) • d := rfl

/-- At zero step size, `residualDir 0 d` equals `d`. -/
@[simp, grind =]
theorem residualDir_zero (d : V) : residualDir 0 d = d := by simp [residualDir_def]

/-- At unit step size, `residualDir 1 d` vanishes. -/
@[simp, grind =]
theorem residualDir_one (d : V) : residualDir 1 d = 0 := by simp [residualDir_def]

/-- `residualDir γ` maps `0` to `0`. -/
@[simp, grind =]
theorem residualDir_zero_right (γ : ℝ) : residualDir γ (0 : V) = 0 := by simp [residualDir_def]

/-- Scalar multiplication commutes with `residualDir`. -/
theorem residualDir_smul (γ c : ℝ) (d : V) :
    residualDir γ (c • d) = c • residualDir γ d := by
  rw [residualDir_def, residualDir_def, smul_comm]

/-- After the convex line-search update `fNext = (1 - γ) • fPrev + γ • sPrev`, the remaining
displacement `sPrev - fNext` to the target `sPrev` equals `residualDir γ (sPrev - fPrev)`. -/
theorem target_sub_lineSearchStep_eq_residualDir (fPrev sPrev : V) (γ : ℝ) :
    sPrev - ((1 - γ) • fPrev + γ • sPrev) = residualDir γ (sPrev - fPrev) := by
  simp only [residualDir_def, sub_smul, smul_sub, one_smul]
  abel

/-- Equivalent directional-step form of `target_sub_lineSearchStep_eq_residualDir` for updates
written as `fPrev + γ • (sPrev - fPrev)`. -/
theorem target_sub_add_smul_eq_residualDir (fPrev sPrev : V) (γ : ℝ) :
    sPrev - (fPrev + γ • (sPrev - fPrev)) = residualDir γ (sPrev - fPrev) := by
  rw [residualDir_def, sub_smul, one_smul]
  abel

/-- Consecutive target difference `s j - s (j + 1)` along a convex step
`f (j + 1) = (1 - γ j) • f j + γ j • s j` expressed as the difference between the residual
direction at step `j` and the step direction at step `j + 1`. -/
theorem target_diff_eq_residualDir_sub_dir {f s : ℕ → V} {γ : ℕ → ℝ} {j : ℕ}
    (hf : f (j + 1) = (1 - γ j) • f j + γ j • s j) :
    s j - s (j + 1) = residualDir (γ j) (s j - f j) - (s (j + 1) - f (j + 1)) := by
  have hsub : s j - s (j + 1) = (s j - f (j + 1)) - (s (j + 1) - f (j + 1)) := by abel
  rw [hsub, hf, target_sub_lineSearchStep_eq_residualDir]

/-- Target point `α₀ • sFW + ∑ m ∈ Finset.Icc 1 Ncurr, α m • sHist m` formed as an affine or convex
combination of the Frank-Wolfe atom `sFW` and `Ncurr` historical targets `sHist m`. -/
def nfwTarget (sFW : V) (sHist : ℕ → V) (Ncurr : ℕ) (α₀ : ℝ) (α : ℕ → ℝ) : V :=
  α₀ • sFW + ∑ m ∈ Finset.Icc 1 Ncurr, α m • sHist m

/-- Definitional unfolding of `nfwTarget`. -/
theorem nfwTarget_def (sFW : V) (sHist : ℕ → V) (Ncurr : ℕ) (α₀ : ℝ) (α : ℕ → ℝ) :
    nfwTarget sFW sHist Ncurr α₀ α = α₀ • sFW + ∑ m ∈ Finset.Icc 1 Ncurr, α m • sHist m := rfl

/-- With empty history window `Ncurr = 0`, `nfwTarget` reduces to `α₀ • sFW`. -/
@[simp, grind =]
theorem nfwTarget_zero (sFW : V) (sHist : ℕ → V) (α₀ : ℝ) (α : ℕ → ℝ) :
    nfwTarget sFW sHist 0 α₀ α = α₀ • sFW := by simp [nfwTarget_def]

/-- Convex-set feasibility of `nfwTarget`: when `C` is convex, `sFW` and all historical targets in
`1..Ncurr` lie in `C`, and the nonnegative weights `(α₀, α)` sum to `1`, `nfwTarget` lies in `C`. -/
theorem nfwTarget_mem_of_convex {C : Set V} (hC : Convex ℝ C) {sFW : V} {sHist : ℕ → V}
    {Ncurr : ℕ} {α₀ : ℝ} {α : ℕ → ℝ} (hsFW : sFW ∈ C)
    (hsHist : ∀ m ∈ Finset.Icc 1 Ncurr, sHist m ∈ C) (hα₀ : 0 ≤ α₀)
    (hα : ∀ m ∈ Finset.Icc 1 Ncurr, 0 ≤ α m)
    (hsum : α₀ + ∑ m ∈ Finset.Icc 1 Ncurr, α m = 1) :
    nfwTarget sFW sHist Ncurr α₀ α ∈ C := by
  let w : ℕ → ℝ := fun i ↦ if i = 0 then α₀ else α i
  let p : ℕ → V := fun i ↦ if i = 0 then sFW else sHist i
  have hIcc : Finset.Icc 0 Ncurr = insert 0 (Finset.Icc 1 Ncurr) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h0not : (0 : ℕ) ∉ Finset.Icc 1 Ncurr := by simp
  have hw_nonneg : ∀ i ∈ Finset.Icc 0 Ncurr, 0 ≤ w i := by
    intro i hi
    rw [hIcc, Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · simpa [w] using hα₀
    · have hi0 : i ≠ 0 := by
        have h1 := (Finset.mem_Icc.mp hi).1
        omega
      simpa [w, hi0] using hα i hi
  have hw_sum : ∑ i ∈ Finset.Icc 0 Ncurr, w i = 1 := by
    rw [hIcc, Finset.sum_insert h0not]
    have hrest : ∑ m ∈ Finset.Icc 1 Ncurr, w m = ∑ m ∈ Finset.Icc 1 Ncurr, α m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm0 : m ≠ 0 := by
        have h1 := (Finset.mem_Icc.mp hm).1
        omega
      simp [w, hm0]
    simpa [w, hrest] using hsum
  have hp_mem : ∀ i ∈ Finset.Icc 0 Ncurr, p i ∈ C := by
    intro i hi
    rw [hIcc, Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · simpa [p] using hsFW
    · have hi0 : i ≠ 0 := by
        have h1 := (Finset.mem_Icc.mp hi).1
        omega
      simpa [p, hi0] using hsHist i hi
  have hcomb : ∑ i ∈ Finset.Icc 0 Ncurr, w i • p i = nfwTarget sFW sHist Ncurr α₀ α := by
    rw [hIcc, Finset.sum_insert h0not, nfwTarget_def]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m ≠ 0 := by
      have h1 := (Finset.mem_Icc.mp hm).1
      omega
    simp [w, p, hm0]
  rw [← hcomb]
  exact hC.sum_mem hw_nonneg hw_sum hp_mem

/-- Search direction `nfwTarget sFW sHist Ncurr α₀ α - fCurr` of the `N`-conjugate Frank-Wolfe
step from the current iterate `fCurr`. -/
def nfwDirection (fCurr sFW : V) (sHist : ℕ → V) (Ncurr : ℕ) (α₀ : ℝ) (α : ℕ → ℝ) : V :=
  nfwTarget sFW sHist Ncurr α₀ α - fCurr

/-- Definitional unfolding of `nfwDirection`. -/
theorem nfwDirection_def (fCurr sFW : V) (sHist : ℕ → V) (Ncurr : ℕ) (α₀ : ℝ) (α : ℕ → ℝ) :
    nfwDirection fCurr sFW sHist Ncurr α₀ α = nfwTarget sFW sHist Ncurr α₀ α - fCurr := rfl

/-- With empty history window `Ncurr = 0`, `nfwDirection` reduces to `α₀ • sFW - fCurr`. -/
@[simp, grind =]
theorem nfwDirection_zero (fCurr sFW : V) (sHist : ℕ → V) (α₀ : ℝ) (α : ℕ → ℝ) :
    nfwDirection fCurr sFW sHist 0 α₀ α = α₀ • sFW - fCurr := by simp [nfwDirection_def]

/-- When the combination weights `(α₀, α)` sum to `1`, `nfwDirection` decomposes into the weighted
sum of target displacements `sFW - fCurr` and `sHist m - fCurr`. -/
theorem nfwDirection_eq_of_sum_eq_one (fCurr sFW : V) (sHist : ℕ → V) {Ncurr : ℕ}
    {α₀ : ℝ} {α : ℕ → ℝ} (hsum : α₀ + ∑ m ∈ Finset.Icc 1 Ncurr, α m = 1) :
    nfwDirection fCurr sFW sHist Ncurr α₀ α =
      α₀ • (sFW - fCurr) + ∑ m ∈ Finset.Icc 1 Ncurr, α m • (sHist m - fCurr) := by
  rw [nfwDirection_def, nfwTarget_def]
  calc
    α₀ • sFW + (∑ m ∈ Finset.Icc 1 Ncurr, α m • sHist m) - fCurr
      = α₀ • sFW + (∑ m ∈ Finset.Icc 1 Ncurr, α m • sHist m) -
          (α₀ + ∑ m ∈ Finset.Icc 1 Ncurr, α m) • fCurr := by rw [hsum, one_smul]
    _ = α₀ • (sFW - fCurr) + ∑ m ∈ Finset.Icc 1 Ncurr, α m • (sHist m - fCurr) := by
      rw [add_smul, Finset.sum_smul, smul_sub]
      simp only [smul_sub, Finset.sum_sub_distrib]
      abel

/-- Telescoping-target expansion of `nfwDirection` along a step trajectory
`f (j + 1) = (1 - γ j) • f j + γ j • s j` when `Ncurr ≤ k` and the weights sum to `1`. -/
theorem nfwDirection_eq_telescoping_traj {f s : ℕ → V} {γ : ℕ → ℝ} {k Ncurr : ℕ}
    (hf : ∀ j < k, f (j + 1) = (1 - γ j) • f j + γ j • s j) (hNk : Ncurr ≤ k)
    (sFW : V) {α₀ : ℝ} {α : ℕ → ℝ} (hsum : α₀ + ∑ m ∈ Finset.Icc 1 Ncurr, α m = 1) :
    nfwDirection (f k) sFW (fun m ↦ s (k - m)) Ncurr α₀ α =
      α₀ • (sFW - f k) +
        ∑ m ∈ Finset.Icc 1 Ncurr, α m •
          ((∑ i ∈ Finset.range (m - 1), (s (k - m + i) - s (k - m + i + 1))) +
            residualDir (γ (k - 1)) (s (k - 1) - f (k - 1))) := by
  rw [nfwDirection_eq_of_sum_eq_one (f k) sFW (fun m ↦ s (k - m)) hsum]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
  have hmk : m ≤ k := le_trans hmN hNk
  have hk1 : k - 1 < k := by omega
  have hfk : f k = (1 - γ (k - 1)) • f (k - 1) + γ (k - 1) • s (k - 1) := by
    have hstep := hf (k - 1) hk1
    have hidx : k - 1 + 1 = k := by omega
    rwa [hidx] at hstep
  rw [target_sub_eq_telescoping_sum s (f k) hm1 hmk]
  congr 2
  rw [hfk, target_sub_lineSearchStep_eq_residualDir]

/-- Residual-difference expansion of `nfwDirection` along a step trajectory
`f (j + 1) = (1 - γ j) • f j + γ j • s j` before grouping the residual and direction sums. -/
theorem nfwDirection_eq_residual_diff_traj {f s : ℕ → V} {γ : ℕ → ℝ} {k Ncurr : ℕ}
    (hf : ∀ j < k, f (j + 1) = (1 - γ j) • f j + γ j • s j) (hNk : Ncurr ≤ k)
    (sFW : V) {α₀ : ℝ} {α : ℕ → ℝ} (hsum : α₀ + ∑ m ∈ Finset.Icc 1 Ncurr, α m = 1) :
    nfwDirection (f k) sFW (fun m ↦ s (k - m)) Ncurr α₀ α =
      α₀ • (sFW - f k) +
        ∑ m ∈ Finset.Icc 1 Ncurr, α m •
          ((∑ i ∈ Finset.range (m - 1),
              (residualDir (γ (k - m + i)) (s (k - m + i) - f (k - m + i)) -
                (s (k - m + i + 1) - f (k - m + i + 1)))) +
            residualDir (γ (k - 1)) (s (k - 1) - f (k - 1))) := by
  rw [nfwDirection_eq_telescoping_traj hf hNk sFW hsum]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i < m - 1 := Finset.mem_range.mp hi
  have hjk : k - m + i < k := by omega
  exact target_diff_eq_residualDir_sub_dir (hf (k - m + i) hjk)

/-- Grouped `N`-conjugate Frank-Wolfe direction identity along a step trajectory
`f (j + 1) = (1 - γ j) • f j + γ j • s j`, expressing `nfwDirection` solely in terms of the
Frank-Wolfe direction `sFW - f k`, prior step directions `s j - f j`, and their residuals. -/
theorem nfwDirection_eq_expanded_traj {f s : ℕ → V} {γ : ℕ → ℝ} {k Ncurr : ℕ}
    (hf : ∀ j < k, f (j + 1) = (1 - γ j) • f j + γ j • s j) (hNk : Ncurr ≤ k)
    (sFW : V) {α₀ : ℝ} {α : ℕ → ℝ} (hsum : α₀ + ∑ m ∈ Finset.Icc 1 Ncurr, α m = 1) :
    nfwDirection (f k) sFW (fun m ↦ s (k - m)) Ncurr α₀ α =
      α₀ • (sFW - f k) +
        ∑ m ∈ Finset.Icc 1 Ncurr, α m •
          ((∑ i ∈ Finset.range m,
              residualDir (γ (k - m + i)) (s (k - m + i) - f (k - m + i))) -
            ∑ i ∈ Finset.range (m - 1), (s (k - m + i + 1) - f (k - m + i + 1))) := by
  rw [nfwDirection_eq_residual_diff_traj hf hNk sFW hsum]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
  congr 1
  rw [Finset.sum_sub_distrib]
  have hrange :
      ∑ i ∈ Finset.range m,
          residualDir (γ (k - m + i)) (s (k - m + i) - f (k - m + i)) =
        (∑ i ∈ Finset.range (m - 1),
            residualDir (γ (k - m + i)) (s (k - m + i) - f (k - m + i))) +
          residualDir (γ (k - 1)) (s (k - 1) - f (k - 1)) := by
    rcases m with _ | m'
    · omega
    · simp only [Nat.add_sub_cancel, Finset.sum_range_succ]
      have hlast : k - (m' + 1) + m' = k - 1 := by omega
      rw [hlast]
  rw [hrange]
  abel

private lemma icc_one_insert_pred {m : ℕ} (hm : 1 ≤ m) :
    Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
  ext j
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private lemma notMem_icc_one_pred (m : ℕ) : m ∉ Finset.Icc 1 (m - 1) := by
  simp only [Finset.mem_Icc]
  omega

/-- Lag-indexed target displacement identity: when `sLag`, `dLag`, and `γLag` satisfy the one-step
residual law at lag `1` and the consecutive target-difference law on `2..Ncurr`, each displacement
`sLag m - fCurr` equals the sum of residual directions on `1..m` minus the sum of step directions
on `1..(m - 1)`. -/
theorem lagTarget_sub_eq_sum_residualDir_sub_sum {fCurr : V} {sLag dLag : ℕ → V} {γLag : ℕ → ℝ}
    {Ncurr : ℕ} (hLag1 : 1 ≤ Ncurr → sLag 1 - fCurr = residualDir (γLag 1) (dLag 1))
    (hLagStep : ∀ m ∈ Finset.Icc 2 Ncurr,
      sLag m - sLag (m - 1) = residualDir (γLag m) (dLag m) - dLag (m - 1))
    {m : ℕ} (hm : m ∈ Finset.Icc 1 Ncurr) :
    sLag m - fCurr =
      (∑ j ∈ Finset.Icc 1 m, residualDir (γLag j) (dLag j)) -
        ∑ j ∈ Finset.Icc 1 (m - 1), dLag j := by
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
  clear hm
  induction m with
  | zero => omega
  | succ r ih =>
    rcases eq_or_lt_of_le hm1 with h1 | hgt
    · have hr0 : r = 0 := by omega
      subst hr0
      have hN1 : 1 ≤ Ncurr := by omega
      simp [hLag1 hN1]
    · have hr1 : 1 ≤ r := by omega
      have hrN : r ≤ Ncurr := by omega
      have hrStep : r + 1 ∈ Finset.Icc 2 Ncurr := Finset.mem_Icc.mpr ⟨by omega, hmN⟩
      have hprev := ih hr1 hrN
      have hstep := hLagStep (r + 1) hrStep
      simp only [Nat.add_sub_cancel] at hstep ⊢
      have hsplit : sLag (r + 1) - fCurr = (sLag (r + 1) - sLag r) + (sLag r - fCurr) := by abel
      have hIcc_succ : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotMem_succ : r + 1 ∉ Finset.Icc 1 r := by
        simp only [Finset.mem_Icc]
        omega
      have hdLag_sum :
          ∑ j ∈ Finset.Icc 1 r, dLag j = dLag r + ∑ j ∈ Finset.Icc 1 (r - 1), dLag j := by
        rw [icc_one_insert_pred hr1, Finset.sum_insert (notMem_icc_one_pred r)]
      rw [hIcc_succ, Finset.sum_insert hnotMem_succ, hdLag_sum, hsplit, hstep, hprev]
      abel

/-- Lag-indexed `N`-conjugate Frank-Wolfe direction expansion on a rolling window `1..Ncurr`,
requiring only the lag residual relations on `1..Ncurr` and affine weight normalization. -/
theorem nfwDirection_eq_expanded_lag {fCurr sFW : V} {sLag dLag : ℕ → V} {γLag : ℕ → ℝ}
    {Ncurr : ℕ} (hLag1 : 1 ≤ Ncurr → sLag 1 - fCurr = residualDir (γLag 1) (dLag 1))
    (hLagStep : ∀ m ∈ Finset.Icc 2 Ncurr,
      sLag m - sLag (m - 1) = residualDir (γLag m) (dLag m) - dLag (m - 1))
    {α₀ : ℝ} {α : ℕ → ℝ} (hsum : α₀ + ∑ m ∈ Finset.Icc 1 Ncurr, α m = 1) :
    nfwDirection fCurr sFW sLag Ncurr α₀ α =
      α₀ • (sFW - fCurr) +
        ∑ m ∈ Finset.Icc 1 Ncurr, α m •
          ((∑ j ∈ Finset.Icc 1 m, residualDir (γLag j) (dLag j)) -
            ∑ j ∈ Finset.Icc 1 (m - 1), dLag j) := by
  rw [nfwDirection_eq_of_sum_eq_one fCurr sFW sLag hsum]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [lagTarget_sub_eq_sum_residualDir_sub_sum hLag1 hLagStep hm]

private lemma trajectory_lag1 {f s : ℕ → V} {γ : ℕ → ℝ} {k Ncurr : ℕ}
    (hf : ∀ j < k, f (j + 1) = (1 - γ j) • f j + γ j • s j) (hNk : Ncurr ≤ k) :
    1 ≤ Ncurr →
      s (k - 1) - f k = residualDir (γ (k - 1)) (s (k - 1) - f (k - 1)) := by
  intro hN1
  have hk1 : k - 1 < k := by omega
  have hstep := hf (k - 1) hk1
  have hidx : k - 1 + 1 = k := by omega
  rw [hidx] at hstep
  rw [hstep, target_sub_lineSearchStep_eq_residualDir]

private lemma trajectory_lagStep {f s : ℕ → V} {γ : ℕ → ℝ} {k Ncurr : ℕ}
    (hf : ∀ j < k, f (j + 1) = (1 - γ j) • f j + γ j • s j) (hNk : Ncurr ≤ k) :
    ∀ m ∈ Finset.Icc 2 Ncurr,
      s (k - m) - s (k - (m - 1)) =
        residualDir (γ (k - m)) (s (k - m) - f (k - m)) -
          (s (k - (m - 1)) - f (k - (m - 1))) := by
  intro m hm
  obtain ⟨hm2, hmN⟩ := Finset.mem_Icc.mp hm
  have hkm : k - m < k := by omega
  have hidx : k - m + 1 = k - (m - 1) := by omega
  have hdiff := target_diff_eq_residualDir_sub_dir (hf (k - m) hkm)
  rwa [hidx] at hdiff
end StepResidualsAndDirections
/-! ### Backward Recurrence for `β`, `α₀`, `α`, Clamping, and Window Reset -/
section ScalarRecurrences

/-- Backward-recurrence unnormalized weight `β_m` for the `N`-conjugate Frank-Wolfe direction at
window size `Ncurr`, returning `0` outside `1 ≤ m ≤ Ncurr`. -/
noncomputable def nfwBeta (A B γLag : ℕ → ℝ) (Ncurr m : ℕ) : ℝ :=
  if m = 0 ∨ Ncurr < m then 0
  else
    -A m / (B m * (1 - γLag m)) +
      (γLag m / (1 - γLag m)) *
        ∑ n ∈ (Finset.Icc (m + 1) Ncurr).attach, nfwBeta A B γLag Ncurr n.1
termination_by Ncurr + 1 - m
decreasing_by
  have hn := Finset.mem_Icc.mp n.2
  omega

/-- Definitional unfolding of `nfwBeta` in terms of `Finset.Icc`. -/
theorem nfwBeta_def (A B γLag : ℕ → ℝ) (Ncurr m : ℕ) :
    nfwBeta A B γLag Ncurr m =
      if m = 0 ∨ Ncurr < m then 0
      else
        -A m / (B m * (1 - γLag m)) +
          (γLag m / (1 - γLag m)) *
            ∑ n ∈ Finset.Icc (m + 1) Ncurr, nfwBeta A B γLag Ncurr n := by
  rw [nfwBeta]
  split_ifs
  · rfl
  · rw [Finset.sum_attach]

/-- Boundary convention `nfwBeta A B γLag Ncurr 0 = 0` at lag `0`. -/
@[simp, grind =]
theorem nfwBeta_zero (A B γLag : ℕ → ℝ) (Ncurr : ℕ) :
    nfwBeta A B γLag Ncurr 0 = 0 := by rw [nfwBeta_def]; simp

/-- With empty window `Ncurr = 0`, `nfwBeta A B γLag 0 m` vanishes for every `m`. -/
@[simp, grind =]
theorem nfwBeta_zero_window (A B γLag : ℕ → ℝ) (m : ℕ) :
    nfwBeta A B γLag 0 m = 0 := by
  rw [nfwBeta_def]
  have hm : m = 0 ∨ 0 < m := Nat.eq_zero_or_pos m
  simp [hm]

/-- `nfwBeta` vanishes above the active window `Ncurr`. -/
theorem nfwBeta_of_gt (A B γLag : ℕ → ℝ) {Ncurr m : ℕ} (hm : Ncurr < m) :
    nfwBeta A B γLag Ncurr m = 0 := by
  rw [nfwBeta_def]
  simp [hm]

/-- Unified backward recurrence for `nfwBeta` on `m ∈ Finset.Icc 1 Ncurr`. -/
theorem nfwBeta_eq_of_mem_Icc (A B γLag : ℕ → ℝ) {Ncurr m : ℕ} (hm : m ∈ Finset.Icc 1 Ncurr) :
    nfwBeta A B γLag Ncurr m =
      -A m / (B m * (1 - γLag m)) +
        (γLag m / (1 - γLag m)) *
          ∑ n ∈ Finset.Icc (m + 1) Ncurr, nfwBeta A B γLag Ncurr n := by
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
  have hm0 : m ≠ 0 := by omega
  have hnot : ¬ Ncurr < m := by omega
  rw [nfwBeta_def]
  simp [hm0, hnot]

/-- Top-level initialization of the backward recurrence at `m = Ncurr` when `1 ≤ Ncurr`. -/
theorem nfwBeta_top (A B γLag : ℕ → ℝ) {Ncurr : ℕ} (hN : 1 ≤ Ncurr) :
    nfwBeta A B γLag Ncurr Ncurr = -A Ncurr / (B Ncurr * (1 - γLag Ncurr)) := by
  have hm : Ncurr ∈ Finset.Icc 1 Ncurr := Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
  rw [nfwBeta_eq_of_mem_Icc A B γLag hm]
  have hemp : Finset.Icc (Ncurr + 1) Ncurr = ∅ := by
    ext n
    simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
    omega
  rw [hemp]
  simp

/-- Backward recurrence step for `nfwBeta` at `1 ≤ m < Ncurr`. -/
theorem nfwBeta_step (A B γLag : ℕ → ℝ) {Ncurr m : ℕ} (hm1 : 1 ≤ m) (hmN : m < Ncurr) :
    nfwBeta A B γLag Ncurr m =
      -A m / (B m * (1 - γLag m)) +
        (γLag m / (1 - γLag m)) *
          ∑ n ∈ Finset.Icc (m + 1) Ncurr, nfwBeta A B γLag Ncurr n :=
  nfwBeta_eq_of_mem_Icc A B γLag (Finset.mem_Icc.mpr ⟨hm1, le_of_lt hmN⟩)

/-- Closed-form expression for `β₂` in the Bi-conjugate Frank-Wolfe (`Ncurr = 2`) specialization. -/
theorem nfwBeta_two_two (A B γLag : ℕ → ℝ) :
    nfwBeta A B γLag 2 2 = -A 2 / (B 2 * (1 - γLag 2)) :=
  nfwBeta_top A B γLag (by omega)

/-- Closed-form expression for `β₁` in the Bi-conjugate Frank-Wolfe (`Ncurr = 2`) specialization. -/
theorem nfwBeta_two_one (A B γLag : ℕ → ℝ) :
    nfwBeta A B γLag 2 1 =
      -A 1 / (B 1 * (1 - γLag 1)) +
        (γLag 1 / (1 - γLag 1)) * (-A 2 / (B 2 * (1 - γLag 2))) := by
  rw [nfwBeta_step A B γLag (by omega) (by omega)]
  have hIcc : Finset.Icc 2 2 = {2} := by rfl
  rw [hIcc, Finset.sum_singleton, nfwBeta_two_two]

/-- Normalizing Frank-Wolfe atom weight `α₀ = 1 / (1 + ∑ i ∈ Finset.Icc 1 Ncurr, β_i)`. -/
noncomputable def nfwAlphaZero (A B γLag : ℕ → ℝ) (Ncurr : ℕ) : ℝ :=
  1 / (1 + ∑ i ∈ Finset.Icc 1 Ncurr, nfwBeta A B γLag Ncurr i)

/-- Definitional unfolding of `nfwAlphaZero`. -/
theorem nfwAlphaZero_def (A B γLag : ℕ → ℝ) (Ncurr : ℕ) :
    nfwAlphaZero A B γLag Ncurr =
      1 / (1 + ∑ i ∈ Finset.Icc 1 Ncurr, nfwBeta A B γLag Ncurr i) := rfl

/-- With empty window `Ncurr = 0`, `nfwAlphaZero` equals `1`. -/
@[simp, grind =]
theorem nfwAlphaZero_zero (A B γLag : ℕ → ℝ) :
    nfwAlphaZero A B γLag 0 = 1 := by simp [nfwAlphaZero_def]

/-- Historical target weight `α_m = β_m * α₀` for lag `m` in `N`-conjugate Frank-Wolfe. -/
noncomputable def nfwAlpha (A B γLag : ℕ → ℝ) (Ncurr m : ℕ) : ℝ :=
  nfwBeta A B γLag Ncurr m * nfwAlphaZero A B γLag Ncurr

/-- Definitional unfolding of `nfwAlpha`. -/
theorem nfwAlpha_def (A B γLag : ℕ → ℝ) (Ncurr m : ℕ) :
    nfwAlpha A B γLag Ncurr m = nfwBeta A B γLag Ncurr m * nfwAlphaZero A B γLag Ncurr := rfl

/-- Boundary convention `nfwAlpha A B γLag Ncurr 0 = 0` at lag `0`. -/
@[simp, grind =]
theorem nfwAlpha_zero_right (A B γLag : ℕ → ℝ) (Ncurr : ℕ) :
    nfwAlpha A B γLag Ncurr 0 = 0 := by simp [nfwAlpha_def]

/-- Whenever `1 + ∑ i ∈ Finset.Icc 1 Ncurr, β_i ≠ 0`, the normalized weights `nfwAlphaZero` and
`nfwAlpha` sum to `1`. -/
theorem nfwAlphaZero_add_sum_nfwAlpha {A B γLag : ℕ → ℝ} {Ncurr : ℕ}
    (hDenom : 1 + ∑ i ∈ Finset.Icc 1 Ncurr, nfwBeta A B γLag Ncurr i ≠ 0) :
    nfwAlphaZero A B γLag Ncurr + ∑ m ∈ Finset.Icc 1 Ncurr, nfwAlpha A B γLag Ncurr m = 1 := by
  simp only [nfwAlpha_def, ← Finset.sum_mul, nfwAlphaZero_def]
  have hfac :
      1 / (1 + ∑ i ∈ Finset.Icc 1 Ncurr, nfwBeta A B γLag Ncurr i) +
        (∑ m ∈ Finset.Icc 1 Ncurr, nfwBeta A B γLag Ncurr m) *
          (1 / (1 + ∑ i ∈ Finset.Icc 1 Ncurr, nfwBeta A B γLag Ncurr i)) =
      (1 + ∑ i ∈ Finset.Icc 1 Ncurr, nfwBeta A B γLag Ncurr i) /
        (1 + ∑ i ∈ Finset.Icc 1 Ncurr, nfwBeta A B γLag Ncurr i) := by ring
  rw [hfac, div_self hDenom]

/-- Scalar clamping projection `max 0 (min αMax α)` onto `[0, αMax]`. -/
def projectToIcc (αMax α : ℝ) : ℝ := max 0 (min αMax α)

/-- Definitional unfolding of `projectToIcc`. -/
theorem projectToIcc_def (αMax α : ℝ) : projectToIcc αMax α = max 0 (min αMax α) := rfl

/-- Clamping onto the degenerate interval `[0, 0]` returns `0`. -/
@[simp, grind =]
theorem projectToIcc_zero_left (α : ℝ) : projectToIcc 0 α = 0 := by
  rw [projectToIcc_def, max_eq_left (min_le_left 0 α)]

/-- `projectToIcc αMax α` lies in `Set.Icc 0 αMax` whenever `0 ≤ αMax`. -/
theorem projectToIcc_mem_Icc {αMax : ℝ} (hαMax : 0 ≤ αMax) (α : ℝ) :
    projectToIcc αMax α ∈ Set.Icc 0 αMax := by
  rw [projectToIcc_def]
  exact ⟨le_max_left _ _, max_le hαMax (min_le_left _ _)⟩

/-- `projectToIcc αMax` fixes every scalar already in `Set.Icc 0 αMax`. -/
theorem projectToIcc_eq_self {αMax α : ℝ} (hα : α ∈ Set.Icc 0 αMax) :
    projectToIcc αMax α = α := by
  rw [projectToIcc_def, min_eq_right hα.2, max_eq_right hα.1]

/-- Active conjugacy-window update rule for `N`-conjugate Frank-Wolfe: reset `Ncurr` to `1` when
the step size exceeds `γMax`, and otherwise increment `Ncurr` up to the cap `N`. -/
noncomputable def nfwWindowNext (N : ℕ) (γMax : ℝ) (Ncurr : ℕ) (γ : ℝ) : ℕ :=
  if γ > γMax then 1 else min (Ncurr + 1) N

/-- Definitional unfolding of `nfwWindowNext`. -/
theorem nfwWindowNext_def (N : ℕ) (γMax : ℝ) (Ncurr : ℕ) (γ : ℝ) :
    nfwWindowNext N γMax Ncurr γ = if γ > γMax then 1 else min (Ncurr + 1) N := rfl

/-- Reset branch of `nfwWindowNext` when `γ > γMax`. -/
@[simp, grind =]
theorem nfwWindowNext_of_gt (N : ℕ) {γMax : ℝ} (Ncurr : ℕ) {γ : ℝ} (hγ : γ > γMax) :
    nfwWindowNext N γMax Ncurr γ = 1 := by rw [nfwWindowNext_def]; simp [hγ]

/-- Non-reset branch of `nfwWindowNext` when `γ ≤ γMax`. -/
theorem nfwWindowNext_of_le (N : ℕ) {γMax : ℝ} (Ncurr : ℕ) {γ : ℝ} (hγ : γ ≤ γMax) :
    nfwWindowNext N γMax Ncurr γ = min (Ncurr + 1) N := by
  have hnot : ¬ γ > γMax := not_lt.mpr hγ
  rw [nfwWindowNext_def]
  simp [hnot]

/-- Strict-growth branch of `nfwWindowNext` when `γ ≤ γMax` and `Ncurr < N`. -/
theorem nfwWindowNext_of_le_of_lt {N Ncurr : ℕ} {γMax γ : ℝ} (hγ : γ ≤ γMax) (hN : Ncurr < N) :
    nfwWindowNext N γMax Ncurr γ = Ncurr + 1 := by
  rw [nfwWindowNext_of_le N Ncurr hγ, min_eq_left (by omega)]

/-- Saturation branch of `nfwWindowNext` when `γ ≤ γMax` and `Ncurr = N`. -/
theorem nfwWindowNext_of_le_of_eq (N : ℕ) {γMax γ : ℝ} (hγ : γ ≤ γMax) :
    nfwWindowNext N γMax N γ = N := by
  rw [nfwWindowNext_of_le N N hγ, min_eq_right (by omega)]

/-- Window-size invariance: whenever `1 ≤ N`, `nfwWindowNext N γMax Ncurr γ` lies in `1..N`. -/
theorem nfwWindowNext_mem_Icc {N : ℕ} (hN : 1 ≤ N) (γMax : ℝ) (Ncurr : ℕ) (γ : ℝ) :
    1 ≤ nfwWindowNext N γMax Ncurr γ ∧ nfwWindowNext N γMax Ncurr γ ≤ N := by
  rw [nfwWindowNext_def]
  split_ifs
  · exact ⟨le_rfl, hN⟩
  · exact ⟨le_min (Nat.le_add_left 1 Ncurr) hN, min_le_right _ _⟩
end ScalarRecurrences
/-! ### Pairwise `H`-Conjugacy, Simplified Reduction, and Uniqueness -/
section HConjugacy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Two vectors `u` and `w` are `H`-conjugate when `⟪u, H w⟫_ℝ = 0`. -/
def IsHConjugate (H : V →ₗ[ℝ] V) (u w : V) : Prop := ⟪u, H w⟫_ℝ = 0

/-- Definitional unfolding of `IsHConjugate`. -/
theorem isHConjugate_def (H : V →ₗ[ℝ] V) (u w : V) :
    IsHConjugate H u w = (⟪u, H w⟫_ℝ = 0) := rfl

/-- Equivalence characterization of `IsHConjugate` as `⟪u, H w⟫_ℝ = 0`. -/
@[simp, grind =]
theorem isHConjugate_iff (H : V →ₗ[ℝ] V) (u w : V) :
    IsHConjugate H u w ↔ ⟪u, H w⟫_ℝ = 0 := Iff.rfl

/-- Symmetry of `IsHConjugate` for symmetric linear operators `H`. -/
theorem IsHConjugate.symm {H : V →ₗ[ℝ] V} (hSymm : H.IsSymmetric) {u w : V}
    (h : IsHConjugate H u w) : IsHConjugate H w u := by
  rw [isHConjugate_iff] at h ⊢
  rw [← hSymm w u, real_inner_comm]
  exact h

/-- Commutativity equivalence for `IsHConjugate` under `H.IsSymmetric`. -/
theorem isHConjugate_comm {H : V →ₗ[ℝ] V} (hSymm : H.IsSymmetric) (u w : V) :
    IsHConjugate H u w ↔ IsHConjugate H w u :=
  ⟨fun h ↦ h.symm hSymm, fun h ↦ h.symm hSymm⟩

/-- Left scalar-multiple preservation of `IsHConjugate`. -/
theorem IsHConjugate.smul_left {H : V →ₗ[ℝ] V} {u w : V} (h : IsHConjugate H u w) (c : ℝ) :
    IsHConjugate H (c • u) w := by
  rw [isHConjugate_iff] at h ⊢
  rw [inner_smul_left, h, mul_zero]

/-- Right scalar-multiple preservation of `IsHConjugate`. -/
theorem IsHConjugate.smul_right {H : V →ₗ[ℝ] V} {u w : V} (h : IsHConjugate H u w) (c : ℝ) :
    IsHConjugate H u (c • w) := by
  rw [isHConjugate_iff] at h ⊢
  rw [map_smul, inner_smul_right, h, mul_zero]

/-- Pairwise `H`-conjugacy of an indexed family of directions `dLag` on an index set `S`. -/
def IsPairwiseHConjugateOn (H : V →ₗ[ℝ] V) (S : Set ℕ) (dLag : ℕ → V) : Prop :=
  S.Pairwise fun m n ↦ IsHConjugate H (dLag m) (dLag n)

/-- Definitional unfolding of `IsPairwiseHConjugateOn`. -/
theorem isPairwiseHConjugateOn_def (H : V →ₗ[ℝ] V) (S : Set ℕ) (dLag : ℕ → V) :
    IsPairwiseHConjugateOn H S dLag = S.Pairwise (fun m n ↦ IsHConjugate H (dLag m) (dLag n)) :=
  rfl

/-- Elementwise inner-product characterization of `IsPairwiseHConjugateOn`. -/
@[simp, grind =]
theorem isPairwiseHConjugateOn_iff (H : V →ₗ[ℝ] V) (S : Set ℕ) (dLag : ℕ → V) :
    IsPairwiseHConjugateOn H S dLag ↔
      ∀ ⦃m⦄, m ∈ S → ∀ ⦃n⦄, n ∈ S → m ≠ n → ⟪dLag m, H (dLag n)⟫_ℝ = 0 := by
  simp [isPairwiseHConjugateOn_def, Set.Pairwise]

/-- Subset monotonicity of `IsPairwiseHConjugateOn`. -/
theorem IsPairwiseHConjugateOn.mono {H : V →ₗ[ℝ] V} {S T : Set ℕ} {dLag : ℕ → V}
    (h : IsPairwiseHConjugateOn H T dLag) (hST : S ⊆ T) :
    IsPairwiseHConjugateOn H S dLag :=
  Set.Pairwise.mono hST h

/-- Cross `H`-pairing `A_{k-m} = ⟪dLag m, H dFW⟫_ℝ` between the `m`-th lagged step direction and
the Frank-Wolfe direction `dFW`. -/
def nfwCrossPairing (H : V →ₗ[ℝ] V) (dFW : V) (dLag : ℕ → V) (m : ℕ) : ℝ :=
  ⟪dLag m, H dFW⟫_ℝ

/-- Definitional unfolding of `nfwCrossPairing`. -/
theorem nfwCrossPairing_def (H : V →ₗ[ℝ] V) (dFW : V) (dLag : ℕ → V) (m : ℕ) :
    nfwCrossPairing H dFW dLag m = ⟪dLag m, H dFW⟫_ℝ := rfl

/-- Diagonal `H`-pairing `B_{k-m} = ⟪dLag m, H (dLag m)⟫_ℝ` of the `m`-th lagged step direction. -/
def nfwDiagPairing (H : V →ₗ[ℝ] V) (dLag : ℕ → V) (m : ℕ) : ℝ :=
  ⟪dLag m, H (dLag m)⟫_ℝ

/-- Definitional unfolding of `nfwDiagPairing`. -/
theorem nfwDiagPairing_def (H : V →ₗ[ℝ] V) (dLag : ℕ → V) (m : ℕ) :
    nfwDiagPairing H dLag m = ⟪dLag m, H (dLag m)⟫_ℝ := rfl

/-- Simplified `H`-inner product identity: under pairwise `H`-conjugacy of `dLag` on `1..Ncurr`
and unit-sum weights `(α₀, α)`, all off-diagonal lag terms cancel in
`⟪dLag m, H (nfwDirection fCurr sFW sLag Ncurr α₀ α)⟫_ℝ`. -/
theorem inner_H_nfwDirection_eq_simplified {H : V →ₗ[ℝ] V} {fCurr sFW : V}
    {sLag dLag : ℕ → V} {γLag : ℕ → ℝ} {Ncurr : ℕ}
    (hPair : IsPairwiseHConjugateOn H (Set.Icc 1 Ncurr) dLag)
    (hLag1 : 1 ≤ Ncurr → sLag 1 - fCurr = residualDir (γLag 1) (dLag 1))
    (hLagStep : ∀ r ∈ Finset.Icc 2 Ncurr,
      sLag r - sLag (r - 1) = residualDir (γLag r) (dLag r) - dLag (r - 1))
    {α₀ : ℝ} {α : ℕ → ℝ} (hsum : α₀ + ∑ r ∈ Finset.Icc 1 Ncurr, α r = 1)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 Ncurr) :
    ⟪dLag m, H (nfwDirection fCurr sFW sLag Ncurr α₀ α)⟫_ℝ =
      ⟪dLag m, H (α₀ • (sFW - fCurr) +
        (∑ i ∈ Finset.Icc m Ncurr, α i) • residualDir (γLag m) (dLag m) -
        (∑ i ∈ Finset.Icc (m + 1) Ncurr, α i) • dLag m)⟫_ℝ := by
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
  have hmSet : m ∈ Set.Icc 1 Ncurr := ⟨hm1, hmN⟩
  have hterm :
      ∀ r ∈ Finset.Icc 1 Ncurr,
        ⟪dLag m, H (α r • ((∑ j ∈ Finset.Icc 1 r, residualDir (γLag j) (dLag j)) -
            ∑ j ∈ Finset.Icc 1 (r - 1), dLag j))⟫_ℝ =
          (if m ≤ r then α r * ⟪dLag m, H (residualDir (γLag m) (dLag m))⟫_ℝ else 0) -
            (if m + 1 ≤ r then α r * ⟪dLag m, H (dLag m)⟫_ℝ else 0) := by
    intro r hr
    obtain ⟨hr1, hrN⟩ := Finset.mem_Icc.mp hr
    rw [map_smul, map_sub, map_sum, map_sum, inner_smul_right, inner_sub_right, inner_sum,
      inner_sum]
    have hsum1 :
        ∑ j ∈ Finset.Icc 1 r, ⟪dLag m, H (residualDir (γLag j) (dLag j))⟫_ℝ =
          if m ≤ r then ⟪dLag m, H (residualDir (γLag m) (dLag m))⟫_ℝ else 0 := by
      split_ifs with hmr
      · refine Finset.sum_eq_single m (fun j hj hjm ↦ ?_) (fun hm_abs ↦ ?_)
        · obtain ⟨hj1, hjr⟩ := Finset.mem_Icc.mp hj
          have hjSet : j ∈ Set.Icc 1 Ncurr := ⟨hj1, le_trans hjr hrN⟩
          have h0 := isPairwiseHConjugateOn_iff H _ _ |>.mp hPair hmSet hjSet hjm.symm
          rw [residualDir_def, map_smul, inner_smul_right, h0, mul_zero]
        · exact absurd (Finset.mem_Icc.mpr ⟨hm1, hmr⟩) hm_abs
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        obtain ⟨hj1, hjr⟩ := Finset.mem_Icc.mp hj
        have hjSet : j ∈ Set.Icc 1 Ncurr := ⟨hj1, le_trans hjr hrN⟩
        have hmj : m ≠ j := by omega
        have h0 := isPairwiseHConjugateOn_iff H _ _ |>.mp hPair hmSet hjSet hmj
        rw [residualDir_def, map_smul, inner_smul_right, h0, mul_zero]
    have hsum2 :
        ∑ j ∈ Finset.Icc 1 (r - 1), ⟪dLag m, H (dLag j)⟫_ℝ =
          if m + 1 ≤ r then ⟪dLag m, H (dLag m)⟫_ℝ else 0 := by
      split_ifs with hmr
      · refine Finset.sum_eq_single m (fun j hj hjm ↦ ?_) (fun hm_abs ↦ ?_)
        · obtain ⟨hj1, hjr⟩ := Finset.mem_Icc.mp hj
          have hjSet : j ∈ Set.Icc 1 Ncurr := ⟨hj1, by omega⟩
          exact isPairwiseHConjugateOn_iff H _ _ |>.mp hPair hmSet hjSet hjm.symm
        · exact absurd (Finset.mem_Icc.mpr ⟨hm1, by omega⟩) hm_abs
      · refine Finset.sum_eq_zero fun j hj ↦ ?_
        obtain ⟨hj1, hjr⟩ := Finset.mem_Icc.mp hj
        have hjSet : j ∈ Set.Icc 1 Ncurr := ⟨hj1, by omega⟩
        have hmj : m ≠ j := by omega
        exact isPairwiseHConjugateOn_iff H _ _ |>.mp hPair hmSet hjSet hmj
    rw [hsum1, hsum2]
    split_ifs <;> ring
  have hfilter1 : (Finset.Icc 1 Ncurr).filter (fun r ↦ m ≤ r) = Finset.Icc m Ncurr := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hfilter2 : (Finset.Icc 1 Ncurr).filter (fun r ↦ m + 1 ≤ r) = Finset.Icc (m + 1) Ncurr := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hlhs :
      ⟪dLag m, H (nfwDirection fCurr sFW sLag Ncurr α₀ α)⟫_ℝ =
        α₀ * ⟪dLag m, H (sFW - fCurr)⟫_ℝ +
          ((∑ i ∈ Finset.Icc m Ncurr, α i) * ⟪dLag m, H (residualDir (γLag m) (dLag m))⟫_ℝ -
            (∑ i ∈ Finset.Icc (m + 1) Ncurr, α i) * ⟪dLag m, H (dLag m)⟫_ℝ) := by
    rw [nfwDirection_eq_expanded_lag hLag1 hLagStep hsum, map_add, map_smul, map_sum,
      inner_add_right, inner_smul_right, inner_sum, Finset.sum_congr rfl hterm,
      Finset.sum_sub_distrib, ← Finset.sum_filter, hfilter1, ← Finset.sum_mul,
      ← Finset.sum_filter, hfilter2, ← Finset.sum_mul]
  have hrhs :
      ⟪dLag m, H (α₀ • (sFW - fCurr) +
          (∑ i ∈ Finset.Icc m Ncurr, α i) • residualDir (γLag m) (dLag m) -
          (∑ i ∈ Finset.Icc (m + 1) Ncurr, α i) • dLag m)⟫_ℝ =
        α₀ * ⟪dLag m, H (sFW - fCurr)⟫_ℝ +
          ((∑ i ∈ Finset.Icc m Ncurr, α i) * ⟪dLag m, H (residualDir (γLag m) (dLag m))⟫_ℝ -
            (∑ i ∈ Finset.Icc (m + 1) Ncurr, α i) * ⟪dLag m, H (dLag m)⟫_ℝ) := by
    rw [map_sub, map_add, map_smul, map_smul, map_smul, inner_sub_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right]
    ring
  rw [hlhs, hrhs]

/-- Pairing-coefficient expansion (`A` and `B` form) of
`⟪dLag m, H (nfwDirection fCurr sFW sLag Ncurr α₀ α)⟫_ℝ` for `m ∈ Finset.Icc 1 Ncurr`. -/
theorem inner_H_nfwDirection_eq_add_pairings {H : V →ₗ[ℝ] V} {fCurr sFW : V}
    {sLag dLag : ℕ → V} {γLag : ℕ → ℝ} {Ncurr : ℕ}
    (hPair : IsPairwiseHConjugateOn H (Set.Icc 1 Ncurr) dLag)
    (hLag1 : 1 ≤ Ncurr → sLag 1 - fCurr = residualDir (γLag 1) (dLag 1))
    (hLagStep : ∀ r ∈ Finset.Icc 2 Ncurr,
      sLag r - sLag (r - 1) = residualDir (γLag r) (dLag r) - dLag (r - 1))
    {α₀ : ℝ} {α : ℕ → ℝ} (hsum : α₀ + ∑ r ∈ Finset.Icc 1 Ncurr, α r = 1)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 Ncurr) :
    ⟪dLag m, H (nfwDirection fCurr sFW sLag Ncurr α₀ α)⟫_ℝ =
      α₀ * nfwCrossPairing H (sFW - fCurr) dLag m +
        (1 - γLag m) * nfwDiagPairing H dLag m * α m +
        nfwDiagPairing H dLag m * ∑ i ∈ Finset.Icc (m + 1) Ncurr, α i * (-γLag m) := by
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
  rw [inner_H_nfwDirection_eq_simplified hPair hLag1 hLagStep hsum hm]
  rw [residualDir_def, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
    inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_smul_right, ← nfwCrossPairing_def, ← nfwDiagPairing_def]
  have hsplit : Finset.Icc m Ncurr = insert m (Finset.Icc (m + 1) Ncurr) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hm_not : m ∉ Finset.Icc (m + 1) Ncurr := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert hm_not, ← Finset.sum_mul]
  ring

/-- Trajectory-indexed form of `inner_H_nfwDirection_eq_simplified` along a convex-step sequence
`f (j + 1) = (1 - γ j) • f j + γ j • s j`. -/
theorem inner_H_nfwDirection_traj_eq_simplified {H : V →ₗ[ℝ] V} {f s : ℕ → V} {γ : ℕ → ℝ}
    {k Ncurr : ℕ} (hf : ∀ j < k, f (j + 1) = (1 - γ j) • f j + γ j • s j) (hNk : Ncurr ≤ k)
    (hPair : IsPairwiseHConjugateOn H (Set.Icc 1 Ncurr) (fun m ↦ s (k - m) - f (k - m)))
    (sFW : V) {α₀ : ℝ} {α : ℕ → ℝ} (hsum : α₀ + ∑ r ∈ Finset.Icc 1 Ncurr, α r = 1)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 Ncurr) :
    let dLag := fun r ↦ s (k - r) - f (k - r)
    ⟪dLag m, H (nfwDirection (f k) sFW (fun r ↦ s (k - r)) Ncurr α₀ α)⟫_ℝ =
      ⟪dLag m, H (α₀ • (sFW - f k) +
        (∑ i ∈ Finset.Icc m Ncurr, α i) • residualDir (γ (k - m)) (dLag m) -
        (∑ i ∈ Finset.Icc (m + 1) Ncurr, α i) • dLag m)⟫_ℝ :=
  inner_H_nfwDirection_eq_simplified hPair (trajectory_lag1 hf hNk)
    (trajectory_lagStep hf hNk) hsum hm

/-- Trajectory-indexed form of `inner_H_nfwDirection_eq_add_pairings` along a convex-step sequence
`f (j + 1) = (1 - γ j) • f j + γ j • s j`. -/
theorem inner_H_nfwDirection_traj_eq_add_pairings {H : V →ₗ[ℝ] V} {f s : ℕ → V} {γ : ℕ → ℝ}
    {k Ncurr : ℕ} (hf : ∀ j < k, f (j + 1) = (1 - γ j) • f j + γ j • s j) (hNk : Ncurr ≤ k)
    (hPair : IsPairwiseHConjugateOn H (Set.Icc 1 Ncurr) (fun m ↦ s (k - m) - f (k - m)))
    (sFW : V) {α₀ : ℝ} {α : ℕ → ℝ} (hsum : α₀ + ∑ r ∈ Finset.Icc 1 Ncurr, α r = 1)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 Ncurr) :
    let dLag := fun r ↦ s (k - r) - f (k - r)
    let γLag := fun r ↦ γ (k - r)
    ⟪dLag m, H (nfwDirection (f k) sFW (fun r ↦ s (k - r)) Ncurr α₀ α)⟫_ℝ =
      α₀ * nfwCrossPairing H (sFW - f k) dLag m +
        (1 - γLag m) * nfwDiagPairing H dLag m * α m +
        nfwDiagPairing H dLag m * ∑ i ∈ Finset.Icc (m + 1) Ncurr, α i * (-γLag m) :=
  inner_H_nfwDirection_eq_add_pairings hPair (trajectory_lag1 hf hNk)
    (trajectory_lagStep hf hNk) hsum hm

private lemma nfwBeta_linear_eq_zero {A B γLag : ℕ → ℝ} {Ncurr m : ℕ}
    (hm : m ∈ Finset.Icc 1 Ncurr) (hBm : B m ≠ 0) (hγm : γLag m ≠ 1) :
    A m + (1 - γLag m) * B m * nfwBeta A B γLag Ncurr m +
      B m * ∑ i ∈ Finset.Icc (m + 1) Ncurr, nfwBeta A B γLag Ncurr i * (-γLag m) = 0 := by
  have h1γ : 1 - γLag m ≠ 0 := sub_ne_zero.mpr hγm.symm
  have hB1γ : B m * (1 - γLag m) ≠ 0 := mul_ne_zero hBm h1γ
  rw [nfwBeta_eq_of_mem_Icc A B γLag hm, ← Finset.sum_mul]
  field_simp [h1γ, hBm]
  ring

/-- Main `N`-conjugate Frank-Wolfe conjugacy theorem: under pairwise `H`-conjugacy of the previous
`Ncurr` directions, nonvanishing diagonal curvature `B_m ≠ 0`, non-unit step sizes `γ_m ≠ 1`, and
nonvanishing normalization `1 + ∑ β_i ≠ 0`, the direction formed with `nfwAlphaZero` and `nfwAlpha`
is `H`-conjugate to every previous direction `dLag m` for `m ∈ 1..Ncurr`. -/
theorem isHConjugate_nfwDirection {H : V →ₗ[ℝ] V} {fCurr sFW : V}
    {sLag dLag : ℕ → V} {γLag : ℕ → ℝ} {Ncurr : ℕ}
    (hPair : IsPairwiseHConjugateOn H (Set.Icc 1 Ncurr) dLag)
    (hLag1 : 1 ≤ Ncurr → sLag 1 - fCurr = residualDir (γLag 1) (dLag 1))
    (hLagStep : ∀ r ∈ Finset.Icc 2 Ncurr,
      sLag r - sLag (r - 1) = residualDir (γLag r) (dLag r) - dLag (r - 1))
    (hNondeg : ∀ m ∈ Finset.Icc 1 Ncurr, nfwDiagPairing H dLag m ≠ 0 ∧ γLag m ≠ 1)
    (hDenom : 1 + ∑ i ∈ Finset.Icc 1 Ncurr,
      nfwBeta (nfwCrossPairing H (sFW - fCurr) dLag) (nfwDiagPairing H dLag) γLag Ncurr i ≠ 0)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 Ncurr) :
    let A := nfwCrossPairing H (sFW - fCurr) dLag
    let B := nfwDiagPairing H dLag
    IsHConjugate H (dLag m)
      (nfwDirection fCurr sFW sLag Ncurr
        (nfwAlphaZero A B γLag Ncurr) (nfwAlpha A B γLag Ncurr)) := by
  dsimp only
  set A := nfwCrossPairing H (sFW - fCurr) dLag
  set B := nfwDiagPairing H dLag
  have hsum := nfwAlphaZero_add_sum_nfwAlpha hDenom
  rw [isHConjugate_iff, inner_H_nfwDirection_eq_add_pairings hPair hLag1 hLagStep hsum hm]
  obtain ⟨hBm, hγm⟩ := hNondeg m hm
  have hlin := nfwBeta_linear_eq_zero (A := A) (B := B) (γLag := γLag) hm hBm hγm
  have hsum_alpha :
      ∑ i ∈ Finset.Icc (m + 1) Ncurr, nfwAlpha A B γLag Ncurr i * (-γLag m) =
        nfwAlphaZero A B γLag Ncurr *
          ∑ i ∈ Finset.Icc (m + 1) Ncurr, nfwBeta A B γLag Ncurr i * (-γLag m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [nfwAlpha_def]
    ring
  rw [hsum_alpha, nfwAlpha_def]
  calc
    nfwAlphaZero A B γLag Ncurr * A m +
        (1 - γLag m) * B m * (nfwBeta A B γLag Ncurr m * nfwAlphaZero A B γLag Ncurr) +
        B m * (nfwAlphaZero A B γLag Ncurr *
          ∑ i ∈ Finset.Icc (m + 1) Ncurr, nfwBeta A B γLag Ncurr i * (-γLag m))
      = nfwAlphaZero A B γLag Ncurr *
          (A m + (1 - γLag m) * B m * nfwBeta A B γLag Ncurr m +
            B m * ∑ i ∈ Finset.Icc (m + 1) Ncurr, nfwBeta A B γLag Ncurr i * (-γLag m)) := by
        ring
    _ = 0 := by rw [hlin, mul_zero]

/-- Trajectory-indexed version of `isHConjugate_nfwDirection`. -/
theorem isHConjugate_nfwDirection_traj {H : V →ₗ[ℝ] V} {f s : ℕ → V} {γ : ℕ → ℝ}
    {k Ncurr : ℕ} (hf : ∀ j < k, f (j + 1) = (1 - γ j) • f j + γ j • s j) (hNk : Ncurr ≤ k)
    (hPair : IsPairwiseHConjugateOn H (Set.Icc 1 Ncurr) (fun m ↦ s (k - m) - f (k - m)))
    (sFW : V)
    (hNondeg : ∀ m ∈ Finset.Icc 1 Ncurr,
      nfwDiagPairing H (fun r ↦ s (k - r) - f (k - r)) m ≠ 0 ∧ γ (k - m) ≠ 1)
    (hDenom : 1 + ∑ i ∈ Finset.Icc 1 Ncurr,
      nfwBeta (nfwCrossPairing H (sFW - f k) (fun r ↦ s (k - r) - f (k - r)))
        (nfwDiagPairing H (fun r ↦ s (k - r) - f (k - r))) (fun r ↦ γ (k - r)) Ncurr i ≠ 0)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 Ncurr) :
    let dLag := fun r ↦ s (k - r) - f (k - r)
    let γLag := fun r ↦ γ (k - r)
    let A := nfwCrossPairing H (sFW - f k) dLag
    let B := nfwDiagPairing H dLag
    IsHConjugate H (dLag m)
      (nfwDirection (f k) sFW (fun r ↦ s (k - r)) Ncurr
        (nfwAlphaZero A B γLag Ncurr) (nfwAlpha A B γLag Ncurr)) :=
  isHConjugate_nfwDirection hPair (trajectory_lag1 hf hNk) (trajectory_lagStep hf hNk)
    hNondeg hDenom hm

/-- Pairwise conjugacy extension: when `H` is symmetric, prepending the newly computed NFW
direction at lag `0` extends pairwise `H`-conjugacy from `Set.Icc 1 Ncurr` to `Set.Icc 0 Ncurr`. -/
theorem isPairwiseHConjugateOn_cons_nfwDirection {H : V →ₗ[ℝ] V} (hSymm : H.IsSymmetric)
    {fCurr sFW : V} {sLag dLag : ℕ → V} {γLag : ℕ → ℝ} {Ncurr : ℕ}
    (hPair : IsPairwiseHConjugateOn H (Set.Icc 1 Ncurr) dLag)
    (hLag1 : 1 ≤ Ncurr → sLag 1 - fCurr = residualDir (γLag 1) (dLag 1))
    (hLagStep : ∀ r ∈ Finset.Icc 2 Ncurr,
      sLag r - sLag (r - 1) = residualDir (γLag r) (dLag r) - dLag (r - 1))
    (hNondeg : ∀ m ∈ Finset.Icc 1 Ncurr, nfwDiagPairing H dLag m ≠ 0 ∧ γLag m ≠ 1)
    (hDenom : 1 + ∑ i ∈ Finset.Icc 1 Ncurr,
      nfwBeta (nfwCrossPairing H (sFW - fCurr) dLag) (nfwDiagPairing H dLag) γLag Ncurr i ≠ 0) :
    let A := nfwCrossPairing H (sFW - fCurr) dLag
    let B := nfwDiagPairing H dLag
    let dNew := nfwDirection fCurr sFW sLag Ncurr
      (nfwAlphaZero A B γLag Ncurr) (nfwAlpha A B γLag Ncurr)
    IsPairwiseHConjugateOn H (Set.Icc 0 Ncurr) (fun j ↦ if j = 0 then dNew else dLag j) := by
  dsimp only
  intro m hm n hn hmn
  rcases eq_or_ne m 0 with rfl | hm0
  · have hn0 : n ≠ 0 := hmn.symm
    have hnFin : n ∈ Finset.Icc 1 Ncurr := Finset.mem_Icc.mpr ⟨by omega, hn.2⟩
    simp only [hn0, ↓reduceIte]
    exact (isHConjugate_nfwDirection hPair hLag1 hLagStep hNondeg hDenom hnFin).symm hSymm
  · rcases eq_or_ne n 0 with rfl | hn0
    · have hmFin : m ∈ Finset.Icc 1 Ncurr := Finset.mem_Icc.mpr ⟨by omega, hm.2⟩
      simp only [hm0, ↓reduceIte]
      exact isHConjugate_nfwDirection hPair hLag1 hLagStep hNondeg hDenom hmFin
    · simp only [hm0, hn0, ↓reduceIte]
      exact hPair ⟨by omega, hm.2⟩ ⟨by omega, hn.2⟩ hmn

/-- Trajectory-indexed version of `isPairwiseHConjugateOn_cons_nfwDirection`. -/
theorem isPairwiseHConjugateOn_cons_nfwDirection_traj {H : V →ₗ[ℝ] V} (hSymm : H.IsSymmetric)
    {f s : ℕ → V} {γ : ℕ → ℝ} {k Ncurr : ℕ}
    (hf : ∀ j < k, f (j + 1) = (1 - γ j) • f j + γ j • s j) (hNk : Ncurr ≤ k)
    (hPair : IsPairwiseHConjugateOn H (Set.Icc 1 Ncurr) (fun m ↦ s (k - m) - f (k - m)))
    (sFW : V)
    (hNondeg : ∀ m ∈ Finset.Icc 1 Ncurr,
      nfwDiagPairing H (fun r ↦ s (k - r) - f (k - r)) m ≠ 0 ∧ γ (k - m) ≠ 1)
    (hDenom : 1 + ∑ i ∈ Finset.Icc 1 Ncurr,
      nfwBeta (nfwCrossPairing H (sFW - f k) (fun r ↦ s (k - r) - f (k - r)))
        (nfwDiagPairing H (fun r ↦ s (k - r) - f (k - r))) (fun r ↦ γ (k - r)) Ncurr i ≠ 0) :
    let dLag := fun r ↦ s (k - r) - f (k - r)
    let γLag := fun r ↦ γ (k - r)
    let A := nfwCrossPairing H (sFW - f k) dLag
    let B := nfwDiagPairing H dLag
    let dNew := nfwDirection (f k) sFW (fun r ↦ s (k - r)) Ncurr
      (nfwAlphaZero A B γLag Ncurr) (nfwAlpha A B γLag Ncurr)
    IsPairwiseHConjugateOn H (Set.Icc 0 Ncurr) (fun j ↦ if j = 0 then dNew else dLag j) :=
  isPairwiseHConjugateOn_cons_nfwDirection hSymm hPair (trajectory_lag1 hf hNk)
    (trajectory_lagStep hf hNk) hNondeg hDenom

private lemma alpha_eq_nfwBeta_mul_of_isHConjugate {H : V →ₗ[ℝ] V} {fCurr sFW : V}
    {sLag dLag : ℕ → V} {γLag : ℕ → ℝ} {Ncurr : ℕ}
    (hPair : IsPairwiseHConjugateOn H (Set.Icc 1 Ncurr) dLag)
    (hLag1 : 1 ≤ Ncurr → sLag 1 - fCurr = residualDir (γLag 1) (dLag 1))
    (hLagStep : ∀ r ∈ Finset.Icc 2 Ncurr,
      sLag r - sLag (r - 1) = residualDir (γLag r) (dLag r) - dLag (r - 1))
    (hNondeg : ∀ m ∈ Finset.Icc 1 Ncurr, nfwDiagPairing H dLag m ≠ 0 ∧ γLag m ≠ 1)
    {α₀' : ℝ} {α' : ℕ → ℝ} (hsum' : α₀' + ∑ r ∈ Finset.Icc 1 Ncurr, α' r = 1)
    (hConj' : ∀ m ∈ Finset.Icc 1 Ncurr,
      IsHConjugate H (dLag m) (nfwDirection fCurr sFW sLag Ncurr α₀' α')) :
    ∀ m ∈ Finset.Icc 1 Ncurr,
      α' m = nfwBeta (nfwCrossPairing H (sFW - fCurr) dLag) (nfwDiagPairing H dLag) γLag Ncurr m *
        α₀' := by
  set A := nfwCrossPairing H (sFW - fCurr) dLag
  set B := nfwDiagPairing H dLag
  suffices hrec : ∀ t : ℕ, ∀ m ∈ Finset.Icc 1 Ncurr, Ncurr - m = t →
      α' m = nfwBeta A B γLag Ncurr m * α₀' by
    exact fun m hm ↦ hrec (Ncurr - m) m hm rfl
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro m hm htm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    obtain ⟨hBm, hγm⟩ := hNondeg m hm
    have h1γ : 1 - γLag m ≠ 0 := sub_ne_zero.mpr hγm.symm
    have hB1γ : (1 - γLag m) * B m ≠ 0 := mul_ne_zero h1γ hBm
    have heq0 := isHConjugate_iff H _ _ |>.mp (hConj' m hm)
    rw [inner_H_nfwDirection_eq_add_pairings hPair hLag1 hLagStep hsum' hm] at heq0
    have htail :
        ∑ i ∈ Finset.Icc (m + 1) Ncurr, α' i * (-γLag m) =
          (∑ i ∈ Finset.Icc (m + 1) Ncurr, nfwBeta A B γLag Ncurr i) * (-γLag m) * α₀' := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨him, hiN⟩ := Finset.mem_Icc.mp hi
      have hlt : Ncurr - i < t := by omega
      have hiMem : i ∈ Finset.Icc 1 Ncurr := Finset.mem_Icc.mpr ⟨by omega, hiN⟩
      rw [ih (Ncurr - i) hlt i hiMem rfl]
      ring
    rw [htail] at heq0
    rw [nfwBeta_eq_of_mem_Icc A B γLag hm]
    apply mul_left_cancel₀ hB1γ
    have hlin :
        (1 - γLag m) * B m * α' m =
          -α₀' * A m + B m * ((∑ i ∈ Finset.Icc (m + 1) Ncurr, nfwBeta A B γLag Ncurr i) *
            γLag m * α₀') := by linarith
    rw [hlin]
    field_simp [h1γ, hBm]

/-- Uniqueness of the `N`-conjugate Frank-Wolfe weights: any affine combination `(α₀', α')` whose
direction is `H`-conjugate to every `dLag m` (`m ∈ 1..Ncurr`) necessarily has nonvanishing
normalizer `1 + ∑ β_i ≠ 0`, `α₀' = nfwAlphaZero`, and `α' m = nfwAlpha m` on `1..Ncurr`. -/
theorem eq_nfwAlpha_of_isHConjugate {H : V →ₗ[ℝ] V} {fCurr sFW : V}
    {sLag dLag : ℕ → V} {γLag : ℕ → ℝ} {Ncurr : ℕ}
    (hPair : IsPairwiseHConjugateOn H (Set.Icc 1 Ncurr) dLag)
    (hLag1 : 1 ≤ Ncurr → sLag 1 - fCurr = residualDir (γLag 1) (dLag 1))
    (hLagStep : ∀ r ∈ Finset.Icc 2 Ncurr,
      sLag r - sLag (r - 1) = residualDir (γLag r) (dLag r) - dLag (r - 1))
    (hNondeg : ∀ m ∈ Finset.Icc 1 Ncurr, nfwDiagPairing H dLag m ≠ 0 ∧ γLag m ≠ 1)
    {α₀' : ℝ} {α' : ℕ → ℝ} (hsum' : α₀' + ∑ r ∈ Finset.Icc 1 Ncurr, α' r = 1)
    (hConj' : ∀ m ∈ Finset.Icc 1 Ncurr,
      IsHConjugate H (dLag m) (nfwDirection fCurr sFW sLag Ncurr α₀' α')) :
    let A := nfwCrossPairing H (sFW - fCurr) dLag
    let B := nfwDiagPairing H dLag
    (1 + ∑ i ∈ Finset.Icc 1 Ncurr, nfwBeta A B γLag Ncurr i ≠ 0) ∧
      α₀' = nfwAlphaZero A B γLag Ncurr ∧
      ∀ m ∈ Finset.Icc 1 Ncurr, α' m = nfwAlpha A B γLag Ncurr m := by
  dsimp only
  set A := nfwCrossPairing H (sFW - fCurr) dLag
  set B := nfwDiagPairing H dLag
  have hbeta := alpha_eq_nfwBeta_mul_of_isHConjugate hPair hLag1 hLagStep hNondeg hsum' hConj'
  have hsum_rew :
      ∑ m ∈ Finset.Icc 1 Ncurr, α' m =
        (∑ m ∈ Finset.Icc 1 Ncurr, nfwBeta A B γLag Ncurr m) * α₀' := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m hm ↦ hbeta m hm
  have hprod : α₀' * (1 + ∑ i ∈ Finset.Icc 1 Ncurr, nfwBeta A B γLag Ncurr i) = 1 := by
    linarith [hsum', hsum_rew]
  have hDenom : 1 + ∑ i ∈ Finset.Icc 1 Ncurr, nfwBeta A B γLag Ncurr i ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact zero_ne_one hprod
  have hα₀ : α₀' = nfwAlphaZero A B γLag Ncurr := by
    rw [nfwAlphaZero_def, eq_div_iff hDenom]
    exact hprod
  refine ⟨hDenom, hα₀, fun m hm ↦ ?_⟩
  rw [hbeta m hm, hα₀, nfwAlpha_def]

/-- Exact solvability criterion for the `N`-conjugate affine-combination problem: an affine
combination `(α₀', α')` making `nfwDirection` `H`-conjugate to every `dLag m` (`m ∈ 1..Ncurr`)
exists if and only if `1 + ∑ i ∈ Finset.Icc 1 Ncurr, β_i ≠ 0`. -/
theorem exists_isHConjugate_nfwDirection_iff {H : V →ₗ[ℝ] V} {fCurr sFW : V}
    {sLag dLag : ℕ → V} {γLag : ℕ → ℝ} {Ncurr : ℕ}
    (hPair : IsPairwiseHConjugateOn H (Set.Icc 1 Ncurr) dLag)
    (hLag1 : 1 ≤ Ncurr → sLag 1 - fCurr = residualDir (γLag 1) (dLag 1))
    (hLagStep : ∀ r ∈ Finset.Icc 2 Ncurr,
      sLag r - sLag (r - 1) = residualDir (γLag r) (dLag r) - dLag (r - 1))
    (hNondeg : ∀ m ∈ Finset.Icc 1 Ncurr, nfwDiagPairing H dLag m ≠ 0 ∧ γLag m ≠ 1) :
    (∃ (α₀' : ℝ) (α' : ℕ → ℝ),
      α₀' + ∑ r ∈ Finset.Icc 1 Ncurr, α' r = 1 ∧
        ∀ m ∈ Finset.Icc 1 Ncurr,
          IsHConjugate H (dLag m) (nfwDirection fCurr sFW sLag Ncurr α₀' α')) ↔
      1 + ∑ i ∈ Finset.Icc 1 Ncurr,
        nfwBeta (nfwCrossPairing H (sFW - fCurr) dLag)
          (nfwDiagPairing H dLag) γLag Ncurr i ≠ 0 := by
  constructor
  · rintro ⟨α₀', α', hsum', hConj'⟩
    exact (eq_nfwAlpha_of_isHConjugate hPair hLag1 hLagStep hNondeg hsum' hConj').1
  · intro hDenom
    set A := nfwCrossPairing H (sFW - fCurr) dLag
    set B := nfwDiagPairing H dLag
    exact ⟨nfwAlphaZero A B γLag Ncurr, nfwAlpha A B γLag Ncurr,
      nfwAlphaZero_add_sum_nfwAlpha hDenom, fun m hm ↦
        isHConjugate_nfwDirection hPair hLag1 hLagStep hNondeg hDenom hm⟩
end HConjugacy
/-! ### Specializations to Conjugate FW (`N = 1`) and Bi-Conjugate FW (`N = 2`) -/
section CFWAndBFW

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Mitradjieva--Lindberg Conjugate Frank-Wolfe step weight
`⟪xStar - fCurr, H (sFW - fCurr)⟫_ℝ / ⟪xStar - fCurr, H (sFW - xStar)⟫_ℝ`. -/
noncomputable def cfwAlpha (H : V →ₗ[ℝ] V) (fCurr xStar sFW : V) : ℝ :=
  ⟪xStar - fCurr, H (sFW - fCurr)⟫_ℝ / ⟪xStar - fCurr, H (sFW - xStar)⟫_ℝ

/-- Definitional unfolding of `cfwAlpha`. -/
theorem cfwAlpha_def (H : V →ₗ[ℝ] V) (fCurr xStar sFW : V) :
    cfwAlpha H fCurr xStar sFW =
      ⟪xStar - fCurr, H (sFW - fCurr)⟫_ℝ / ⟪xStar - fCurr, H (sFW - xStar)⟫_ℝ := rfl

/-- Conjugate Frank-Wolfe conjugacy theorem: when `xStar - fCurr = residualDir γPrev dPrev` with
`γPrev ≠ 1` and `⟪xStar - fCurr, H (sFW - xStar)⟫_ℝ ≠ 0`, the affine combination
`xStarNew = cfwAlpha H fCurr xStar sFW • xStar + (1 - cfwAlpha H fCurr xStar sFW) • sFW` yields a
direction `xStarNew - fCurr` that is `H`-conjugate to `dPrev`. -/
theorem cfwTarget_isHConjugate {H : V →ₗ[ℝ] V} {fCurr xStar sFW dPrev : V} {γPrev : ℝ}
    (hRes : xStar - fCurr = residualDir γPrev dPrev) (hγ : γPrev ≠ 1)
    (hDen : ⟪xStar - fCurr, H (sFW - xStar)⟫_ℝ ≠ 0) :
    let α := cfwAlpha H fCurr xStar sFW
    IsHConjugate H dPrev ((α • xStar + (1 - α) • sFW) - fCurr) := by
  dsimp only
  set α := cfwAlpha H fCurr xStar sFW
  have h1γ : 1 - γPrev ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hdir : (α • xStar + (1 - α) • sFW) - fCurr = (sFW - fCurr) - α • (sFW - xStar) := by
    rw [sub_smul, smul_sub, one_smul]
    abel
  have hScaled : ⟪xStar - fCurr, H ((α • xStar + (1 - α) • sFW) - fCurr)⟫_ℝ = 0 := by
    rw [hdir, map_sub, map_smul, inner_sub_right, inner_smul_right]
    have hmul : α * ⟪xStar - fCurr, H (sFW - xStar)⟫_ℝ = ⟪xStar - fCurr, H (sFW - fCurr)⟫_ℝ :=
      div_mul_cancel₀ _ hDen
    linarith
  rw [hRes, residualDir_def, inner_smul_left] at hScaled
  simp only [RCLike.conj_to_real] at hScaled
  rw [isHConjugate_iff]
  exact (mul_eq_zero.mp hScaled).resolve_left h1γ

/-- Exact agreement between `cfwAlpha` and the `Ncurr = 1` specialization of `nfwAlpha` and
`nfwAlphaZero` whenever `⟪dLag 1, H (dLag 1)⟫_ℝ ≠ 0`. -/
theorem cfwAlpha_eq_nfwAlpha_one {H : V →ₗ[ℝ] V} {fCurr xStar sFW : V}
    {dLag : ℕ → V} {γLag : ℕ → ℝ}
    (hRes : xStar - fCurr = residualDir (γLag 1) (dLag 1)) (hγ : γLag 1 ≠ 1)
    (hB : nfwDiagPairing H dLag 1 ≠ 0)
    (hDen : ⟪xStar - fCurr, H (sFW - xStar)⟫_ℝ ≠ 0) :
    let A := nfwCrossPairing H (sFW - fCurr) dLag
    let B := nfwDiagPairing H dLag
    cfwAlpha H fCurr xStar sFW = nfwAlpha A B γLag 1 1 ∧
      1 - cfwAlpha H fCurr xStar sFW = nfwAlphaZero A B γLag 1 := by
  dsimp only
  set A := nfwCrossPairing H (sFW - fCurr) dLag
  set B := nfwDiagPairing H dLag
  set c := 1 - γLag 1
  have hc : c ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hB1 : B 1 ≠ 0 := hB
  have hBc : B 1 * c ≠ 0 := mul_ne_zero hB1 hc
  have hnum : ⟪xStar - fCurr, H (sFW - fCurr)⟫_ℝ = c * A 1 := by
    rw [hRes, residualDir_def, inner_smul_left]
    simp [c, A, nfwCrossPairing_def]
  have hsub : sFW - xStar = (sFW - fCurr) - (xStar - fCurr) := by abel
  have hden : ⟪xStar - fCurr, H (sFW - xStar)⟫_ℝ = c * (A 1 - c * B 1) := by
    rw [hsub, hRes, residualDir_def, map_sub, map_smul, inner_sub_right, inner_smul_left,
      inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real, c, A, B, nfwCrossPairing_def, nfwDiagPairing_def]
    ring
  have hDen' : c * (A 1 - c * B 1) ≠ 0 := hden ▸ hDen
  have hBA : B 1 * c - A 1 ≠ 0 := by
    intro h0
    apply hDen'
    have h1 : A 1 - c * B 1 = 0 := by linarith
    rw [h1, mul_zero]
  have hIcc1 : Finset.Icc 1 1 = {1} := by rfl
  have hbeta1 : nfwBeta A B γLag 1 1 = -A 1 / (B 1 * c) := nfwBeta_top A B γLag le_rfl
  have ha0 : nfwAlphaZero A B γLag 1 = (B 1 * c) / (B 1 * c - A 1) := by
    rw [nfwAlphaZero_def, hIcc1, Finset.sum_singleton, hbeta1, one_add_div hBc, one_div_div]
    ring_nf
  have ha1 : nfwAlpha A B γLag 1 1 = -A 1 / (B 1 * c - A 1) := by
    rw [nfwAlpha_def, hbeta1, ha0, div_mul_div_cancel₀ hBc]
  rw [cfwAlpha_def, hnum, hden, ha1, ha0]
  constructor
  · rw [div_eq_div_iff hDen' hBA]
    ring
  · rw [one_sub_div hDen', div_eq_div_iff hDen' hBA]
    ring
end CFWAndBFW
section CFWClamped

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Clamped Conjugate Frank-Wolfe convex-combination feasibility: projecting any raw scalar weight
onto `[0, αMax]` with `αMax ∈ [0, 1]` keeps the weight in `[0, αMax] ⊆ [0, 1]` and keeps
`α • xStar + (1 - α) • sFW` inside any convex set `C` containing `xStar` and `sFW`. -/
theorem cfwTarget_clamped_mem {C : Set V} (hC : Convex ℝ C) {xStar sFW : V}
    (hxStar : xStar ∈ C) (hsFW : sFW ∈ C) {αMax : ℝ} (hαMax : αMax ∈ Set.Icc (0 : ℝ) 1)
    (rawAlpha : ℝ) :
    let α := projectToIcc αMax rawAlpha
    α ∈ Set.Icc 0 αMax ∧ α ∈ Set.Icc 0 1 ∧ α • xStar + (1 - α) • sFW ∈ C := by
  dsimp only
  have hmemMax := projectToIcc_mem_Icc hαMax.1 rawAlpha
  have hmem01 : projectToIcc αMax rawAlpha ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hmemMax.1, le_trans hmemMax.2 hαMax.2⟩
  refine ⟨hmemMax, hmem01, ?_⟩
  exact hC hxStar hsFW hmem01.1 (sub_nonneg.mpr hmem01.2) (by ring)
end CFWClamped
section BFW

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Bi-conjugate Frank-Wolfe (`Ncurr = 2`) theorem: when `H` is symmetric and `dLag 1` is
`H`-conjugate to `dLag 2`, the 2-conjugate direction is simultaneously `H`-conjugate to both
`dLag 1` and `dLag 2`. -/
theorem isBiHConjugate_nfwDirection_two {H : V →ₗ[ℝ] V} (hSymm : H.IsSymmetric)
    {fCurr sFW : V} {sLag dLag : ℕ → V} {γLag : ℕ → ℝ}
    (hConj12 : IsHConjugate H (dLag 1) (dLag 2))
    (hLag1 : sLag 1 - fCurr = residualDir (γLag 1) (dLag 1))
    (hLag2 : sLag 2 - sLag 1 = residualDir (γLag 2) (dLag 2) - dLag 1)
    (hB1 : nfwDiagPairing H dLag 1 ≠ 0) (hγ1 : γLag 1 ≠ 1)
    (hB2 : nfwDiagPairing H dLag 2 ≠ 0) (hγ2 : γLag 2 ≠ 1)
    (hDenom :
      let A := nfwCrossPairing H (sFW - fCurr) dLag
      let B := nfwDiagPairing H dLag
      1 + nfwBeta A B γLag 2 1 + nfwBeta A B γLag 2 2 ≠ 0) :
    let A := nfwCrossPairing H (sFW - fCurr) dLag
    let B := nfwDiagPairing H dLag
    let dNew := nfwDirection fCurr sFW sLag 2 (nfwAlphaZero A B γLag 2) (nfwAlpha A B γLag 2)
    IsHConjugate H (dLag 1) dNew ∧ IsHConjugate H (dLag 2) dNew := by
  dsimp only at hDenom ⊢
  have hPair : IsPairwiseHConjugateOn H (Set.Icc 1 2) dLag := by
    intro m hm n hn hmn
    have hm12 : m = 1 ∨ m = 2 := by
      have := hm.1; have := hm.2; omega
    have hn12 : n = 1 ∨ n = 2 := by
      have := hn.1; have := hn.2; omega
    rcases hm12 with rfl | rfl <;> rcases hn12 with rfl | rfl
    · exact absurd rfl hmn
    · exact hConj12
    · exact hConj12.symm hSymm
    · exact absurd rfl hmn
  have hStep : ∀ r ∈ Finset.Icc 2 2,
      sLag r - sLag (r - 1) = residualDir (γLag r) (dLag r) - dLag (r - 1) := by
    intro r hr
    have hr2 : r = 2 := by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
      omega
    subst hr2
    exact hLag2
  have hNondeg : ∀ m ∈ Finset.Icc 1 2, nfwDiagPairing H dLag m ≠ 0 ∧ γLag m ≠ 1 := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with rfl | rfl
    · exact ⟨hB1, hγ1⟩
    · exact ⟨hB2, hγ2⟩
  have hSum2 :
      1 + ∑ i ∈ Finset.Icc 1 2,
        nfwBeta (nfwCrossPairing H (sFW - fCurr) dLag) (nfwDiagPairing H dLag) γLag 2 i ≠ 0 := by
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_pair (by decide), ← add_assoc]
    exact hDenom
  exact ⟨isHConjugate_nfwDirection hPair (fun _ ↦ hLag1) hStep hNondeg hSum2
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩),
    isHConjugate_nfwDirection hPair (fun _ ↦ hLag1) hStep hNondeg hSum2
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)⟩
end BFW
/-! ### Concrete Intended-Domain Witnesses and Statement-Discrepancy Counterexample -/

section ConcreteWitnesses

/-- Concrete feasible witness in `EuclideanSpace ℝ (Fin 2)` demonstrating the Algorithm 2 line 313
denominator discrepancy: on the unit box `[0, 1]^2` with positive-definite symmetric Hessian
`H = LinearMap.id`, `f^0 = (0, 0)`, `x^* = (1, 1)`, step size `γ_0 = 1/2` giving `f^1 = (1/2, 1/2)`,
and Frank-Wolfe atom `s^1 = (1/2, 0)`, the repaired `cfwAlpha` equals `1/3 ∈ (0, 1)` and produces a
nonzero `H`-conjugate direction, whereas the printed `(s^1 - f^0)` denominator evaluates to `-1` and
fails `IsHConjugate` both before clamping and after `projectToIcc αMax` for all `αMax ∈ [0, 1]`. -/
theorem cfw_alg2_denom_discrepancy_witness :
    let f0 : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let xStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let γ0 : ℝ := 1 / 2
    let f1 : EuclideanSpace ℝ (Fin 2) := (1 - γ0) • f0 + γ0 • xStar
    let s1 : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0]
    let H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.id
    let d0 : EuclideanSpace ℝ (Fin 2) := xStar - f0
    let αCFW := cfwAlpha H f1 xStar s1
    let αAlg2 := ⟪xStar - f1, H (s1 - f1)⟫_ℝ / ⟪xStar - f1, H (s1 - f0)⟫_ℝ
    αCFW = 1 / 3 ∧
      IsHConjugate H d0 ((αCFW • xStar + (1 - αCFW) • s1) - f1) ∧
      ⟪xStar - f1, H (s1 - f0)⟫_ℝ ≠ 0 ∧
      ¬ IsHConjugate H d0 ((αAlg2 • xStar + (1 - αAlg2) • s1) - f1) ∧
      ∀ αMax ∈ Set.Icc (0 : ℝ) 1,
        let αClamped := projectToIcc αMax αAlg2
        ¬ IsHConjugate H d0 ((αClamped • xStar + (1 - αClamped) • s1) - f1) := by
  dsimp only
  set f0 : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  set xStar : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  set γ0 : ℝ := 1 / 2
  set f1 : EuclideanSpace ℝ (Fin 2) := (1 - γ0) • f0 + γ0 • xStar
  set s1 : EuclideanSpace ℝ (Fin 2) := !₂[1 / 2, 0]
  set H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.id
  have hinner :
      ∀ u w : EuclideanSpace ℝ (Fin 2), ⟪u, w⟫_ℝ = u 0 * w 0 + u 1 * w 1 := by
    intro u w
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have hαCFW : cfwAlpha H f1 xStar s1 = 1 / 3 := by
    rw [cfwAlpha_def, hinner, hinner]
    norm_num [H, f1, f0, xStar, s1, γ0]
  have hRes : xStar - f1 = residualDir γ0 (xStar - f0) :=
    target_sub_lineSearchStep_eq_residualDir f0 xStar γ0
  have hDenCFW : ⟪xStar - f1, H (s1 - xStar)⟫_ℝ ≠ 0 := by
    rw [hinner]
    norm_num [H, f1, f0, xStar, s1, γ0]
  have hAlg2 : ⟪xStar - f1, H (s1 - f1)⟫_ℝ / ⟪xStar - f1, H (s1 - f0)⟫_ℝ = -1 := by
    rw [hinner, hinner]
    norm_num [H, f1, f0, xStar, s1, γ0]
  refine ⟨hαCFW, cfwTarget_isHConjugate hRes (by norm_num [γ0]) hDenCFW, ?_, ?_, ?_⟩
  · rw [hinner]
    norm_num [H, f1, f0, xStar, s1, γ0]
  · rw [hAlg2, isHConjugate_iff, hinner]
    norm_num [H, f1, f0, xStar, s1, γ0]
  · intro αMax hαMax
    have hClamp : projectToIcc αMax (-1) = 0 := by
      rw [projectToIcc_def, min_eq_right (by linarith [hαMax.1]), max_eq_left (by norm_num)]
    rw [hAlg2, hClamp, isHConjugate_iff, hinner]
    simp [H, f1, f0, xStar, s1, γ0]

/-- Concrete 3-dimensional intended-domain witness in `EuclideanSpace ℝ (Fin 3)` with a diagonal
positive-definite Hessian operator `diag(1, 2, 3)` (modeling distinct positive BPR link-cost
derivatives), demonstrating joint inhabitation of all hypotheses of `isHConjugate_nfwDirection` and
`isPairwiseHConjugateOn_cons_nfwDirection` and producing three nonzero pairwise `H`-conjugate
directions on `Set.Icc 0 2`. -/
theorem nfw_three_conjugate_witness :
    let H : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearMap.comp
        ((LinearMap.pi fun i : Fin 3 ↦
            ((if i = 0 then (1 : ℝ) else if i = 1 then 2 else 3) • LinearMap.proj i)).comp
          (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap)
    let fCurr : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
    let sFW : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 1]
    let dLag : ℕ → EuclideanSpace ℝ (Fin 3) :=
      fun m ↦ if m = 1 then !₂[1, 0, 0] else !₂[0, 1, 0]
    let γLag : ℕ → ℝ := fun _ ↦ 1 / 2
    let sLag : ℕ → EuclideanSpace ℝ (Fin 3) :=
      fun m ↦ if m = 1 then !₂[1 / 2, 0, 0] else !₂[-1 / 2, 1 / 2, 0]
    let A := nfwCrossPairing H (sFW - fCurr) dLag
    let B := nfwDiagPairing H dLag
    let dNew := nfwDirection fCurr sFW sLag 2 (nfwAlphaZero A B γLag 2) (nfwAlpha A B γLag 2)
    H.IsSymmetric ∧
      dNew ≠ 0 ∧
      IsPairwiseHConjugateOn H (Set.Icc 0 2) (fun j ↦ if j = 0 then dNew else dLag j) := by
  dsimp only
  set H : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearMap.comp
      ((LinearMap.pi fun i : Fin 3 ↦
          ((if i = 0 then (1 : ℝ) else if i = 1 then 2 else 3) • LinearMap.proj i)).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap)
  have hH_apply : ∀ (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
      H v i = (if i = 0 then (1 : ℝ) else if i = 1 then 2 else 3) * v i := by
    intro v i
    rfl
  have hinner : ∀ u w : EuclideanSpace ℝ (Fin 3),
      ⟪u, w⟫_ℝ = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
    intro u w
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  have hSymm : H.IsSymmetric := by
    intro u w
    rw [hinner, hinner]
    simp only [hH_apply, ↓reduceIte, Fin.one_eq_zero_iff, Fin.reduceEq]
    ring
  set fCurr : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 0]
  set sFW : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 1]
  set dLag : ℕ → EuclideanSpace ℝ (Fin 3) :=
    fun m ↦ if m = 1 then !₂[1, 0, 0] else !₂[0, 1, 0]
  set γLag : ℕ → ℝ := fun _ ↦ 1 / 2
  set sLag : ℕ → EuclideanSpace ℝ (Fin 3) :=
    fun m ↦ if m = 1 then !₂[1 / 2, 0, 0] else !₂[-1 / 2, 1 / 2, 0]
  have hPair : IsPairwiseHConjugateOn H (Set.Icc 1 2) dLag := by
    intro m hm n hn hmn
    have hm12 : m = 1 ∨ m = 2 := by have := hm.1; have := hm.2; omega
    have hn12 : n = 1 ∨ n = 2 := by have := hn.1; have := hn.2; omega
    rw [isHConjugate_iff, hinner]
    rcases hm12 with rfl | rfl <;> rcases hn12 with rfl | rfl
    · exact absurd rfl hmn
    · simp [dLag, hH_apply]
    · simp [dLag, hH_apply]
    · exact absurd rfl hmn
  have hLag1 : 1 ≤ (2 : ℕ) → sLag 1 - fCurr = residualDir (γLag 1) (dLag 1) := by
    intro _
    ext i
    fin_cases i <;> norm_num [sLag, fCurr, γLag, dLag, residualDir_def]
  have hLagStep : ∀ r ∈ Finset.Icc 2 2,
      sLag r - sLag (r - 1) = residualDir (γLag r) (dLag r) - dLag (r - 1) := by
    intro r hr
    have hr2 : r = 2 := by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr; omega
    subst hr2
    ext i
    fin_cases i <;> norm_num [sLag, γLag, dLag, residualDir_def]
  have hB1 : nfwDiagPairing H dLag 1 = 1 := by
    rw [nfwDiagPairing_def, hinner]
    simp [dLag, hH_apply]
  have hB2 : nfwDiagPairing H dLag 2 = 2 := by
    rw [nfwDiagPairing_def, hinner]
    simp [dLag, hH_apply]
  have hA1 : nfwCrossPairing H (sFW - fCurr) dLag 1 = 1 := by
    rw [nfwCrossPairing_def, hinner]
    simp [dLag, sFW, fCurr, hH_apply]
  have hA2 : nfwCrossPairing H (sFW - fCurr) dLag 2 = 2 := by
    rw [nfwCrossPairing_def, hinner]
    simp [dLag, sFW, fCurr, hH_apply]
  have hNondeg : ∀ m ∈ Finset.Icc 1 2, nfwDiagPairing H dLag m ≠ 0 ∧ γLag m ≠ 1 := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with rfl | rfl
    · rw [hB1]; exact ⟨one_ne_zero, by norm_num [γLag]⟩
    · rw [hB2]; exact ⟨two_ne_zero, by norm_num [γLag]⟩
  set A := nfwCrossPairing H (sFW - fCurr) dLag
  set B := nfwDiagPairing H dLag
  have hbeta2 : nfwBeta A B γLag 2 2 = -2 := by
    rw [nfwBeta_two_two, hA2, hB2]
    norm_num [γLag]
  have hbeta1 : nfwBeta A B γLag 2 1 = -4 := by
    rw [nfwBeta_two_one, hA1, hB1, hA2, hB2]
    norm_num [γLag]
  have hIcc12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hDenom : 1 + ∑ i ∈ Finset.Icc 1 2, nfwBeta A B γLag 2 i ≠ 0 := by
    rw [hIcc12, Finset.sum_pair (by decide), hbeta1, hbeta2]
    norm_num
  have hdNew_coord2 :
      (nfwDirection fCurr sFW sLag 2 (nfwAlphaZero A B γLag 2) (nfwAlpha A B γLag 2)) 2 ≠ 0 := by
    rw [nfwDirection_def, nfwTarget_def, hIcc12, Finset.sum_pair (by decide), nfwAlphaZero_def,
      hIcc12, Finset.sum_pair (by decide), nfwAlpha_def, nfwAlpha_def, nfwAlphaZero_def, hIcc12,
      Finset.sum_pair (by decide), hbeta1, hbeta2]
    norm_num [fCurr, sFW, sLag]
  refine ⟨hSymm, fun h0 ↦ hdNew_coord2 (by simp [h0]), ?_⟩
  exact isPairwiseHConjugateOn_cons_nfwDirection hSymm hPair hLag1 hLagStep hNondeg hDenom

end ConcreteWitnesses

end Papers.arxiv_2403_04863
