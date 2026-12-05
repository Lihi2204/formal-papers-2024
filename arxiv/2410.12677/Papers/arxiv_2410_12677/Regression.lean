module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antônio H. Ribeiro, Thomas B. Schön, Dave
   Zachariah, Francis Bach, "Efficient Optimization Algorithms for Linear Adversarial Training",
   arXiv:2410.12677 (v1), https://arxiv.org/abs/2410.12677. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.AlbertSchur
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Papers.arxiv_2410_12677.AdversarialReformulation
public import Papers.arxiv_2410_12677.Defs

/-!
# Adversarial Linear Regression: Extended Formulations, IRRR, and Preconditioned CG

Formalization of Section 4 and Appendix C of *Efficient Optimization Algorithms for Linear
Adversarial Training* (`arXiv:2410.12677v1`), establishing the variational $\eta$-trick,
Schur-complement joint convexity of matrix-fractional quadratic forms, simplex-extended convex
reformulations for $\ell_\infty$ and $\ell_2$ adversarial regression, Iterative Reweighted Ridge
Regression (IRRR) with the repaired Woodbury identity, and Preconditioned Conjugate Gradient
Chebyshev convergence under standard Lean axioms.

## Main declarations

* `etaOptimal`, `etaOptimal_mem_openSimplex`, `etaTrick_le_sum_div`, `etaTrick_eval_etaOptimal`,
  `etaTrick_eq_iff_eq_etaOptimal`, `existsUnique_isMinOn_etaTrick`,
  `existsUnique_isMinOn_etaTrick_zero`, `sInf_etaTrick_zero`: the variational $\eta$-trick over
  `openSimplex T` (`\label{thm:eta-trick}`, `\label{proof-eta-trick}`).
* `matrixQuadFormAff`, `epigraph_matrixQuadFormAff_iff_posSemidef`, `convexOn_matrixQuadFormAff`,
  `convexOn_matrixQuadForm_f1`, `convexOn_matrixQuadForm_f3`, `convexOn_sq_div`: Schur-complement
  epigraph characterization and joint convexity (`\label{thm:joint-convexity}`).
* `convexOn_regrEtaObjLinf`, `regrEtaOptimalLinf`, `regrEtaObjLinf_min_eps`,
  `sInf_regrEtaObjLinf_zero`, `tendsto_regrEtaObjLinf_min_zero`, `convexOn_regrEtaObjL2`,
  `regrEtaOptimalL2`, `regrEtaObjL2_min_eps`, `sInf_regrEtaObjL2_zero`,
  `tendsto_regrEtaObjL2_min_zero`: extended formulations (`\label{thm:advtraining-closeform}`,
  `\label{ell2-attacks}`).
* `ridgeObj`, `ridgeMatrix`, `ridgeRhs`, `posDef_ridgeMatrix`, `isMinOn_ridgeObj_iff_eq`,
  `ridgeSolution_woodbury_eq`, `irrrLinfWeights_etaOptimal`, `irrrLinfWeights_etaOptimal_zero`,
  `irrrLinfBetaUpdate`, `irrrLinfStep`, `irrrLinfStep_descent`, `irrrL2Weights_etaOptimal`,
  `irrrL2BetaUpdate`, `irrrL2Step`, `irrrL2Step_descent`: weighted ridge subproblem, repaired
  Woodbury identity, closed-form weights, and monotone alternating minimization (`\label{alg:irrr}`,
  `\label{eq:update_weights}`, `\label{eq:ridge_solution}`,
  `\label{ridge_solution:inversionlemma}`).
* `diagPrecondMatrix`, `posDef_diagPrecondMatrix`, `pos_diag_of_posDef`, `pcgIterate`,
  `energyNorm_pcgIterate_sub_le`, `energyNorm_jacobiPcg_ridge_le`, `icgLinfStep`, `icgL2Step`,
  `icgLinfStep_eq_irrrLinfStep_of_card_le`, `icgL2Step_eq_irrrL2Step_of_card_le`: symmetrically
  preconditioned Conjugate Gradient convergence, Jacobi specialization, and Iterative Conjugate
  Gradient (`\label{alg:icg}`, `\label{alg:cg}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.12677v1`), Section 4
(`main.tex:381-519`) and Appendix C (`main.tex:1196-1352`).

* In Proposition `\label{thm:joint-convexity}` (`main.tex:1203-1212`), Part 2
  (`f_2(x, Y) = bᵀ Y⁻¹ A x`) is non-convex (`Counterexamples.lean`); joint convexity of the
  regression objectives follows instead from the combined affine-quadratic fractional form
  `matrixQuadFormAff`.
* In Proposition `\label{thm:advtraining-closeform}` (`\label{original_optimization}`,
  `main.tex:416-421`) and Appendix C.3 (`\label{ell2-attacks}`, `main.tex:1295-1302`), the squared
  perturbation radius factor is `δ ^ 2` rather than `δ` (with `p + 1` stabilized coordinates in
  `\eqref{original_optimization}`).
* In Eq. `\eqref{ridge_solution:inversionlemma}` (`main.tex:488`), the inner diagonal matrix in
  the dual Woodbury form is `(Matrix.diagonal γ)⁻¹` rather than `Matrix.diagonal γ`
  (`ridgeSolution_woodbury_eq`).
-/

public section

noncomputable section

open Filter Matrix Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2410_12677

/-! ### 1. The Variational $\eta$-Trick -/

section EtaTrick

/-- Convexity of the open positive probability simplex `openSimplex T`. -/
lemma convex_openSimplex (T : ℕ) : Convex ℝ (openSimplex T) := by
  intro η₁ hη₁ η₂ hη₂ u v hu hv huv; rw [mem_openSimplex_iff] at hη₁ hη₂ ⊢
  refine ⟨fun t ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hu with rfl | hu'
    · rw [zero_add] at huv; subst huv; linarith [hη₂.1 t]
    · linarith [mul_pos hu' (hη₁.1 t), mul_nonneg hv (hη₂.1 t).le]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hη₁.2, hη₂.2, mul_one, huv]

/-- Closed-form optimal simplex weights `η̂_t = √(a_t^2 + ε) / ∑ s, √(a_s^2 + ε)` for the
variational `η`-trick. -/
def etaOptimal {T : ℕ} (a : Fin T → ℝ) (ε : ℝ) (t : Fin T) : ℝ :=
  Real.sqrt (a t ^ 2 + ε) / ∑ s : Fin T, Real.sqrt (a s ^ 2 + ε)

/-- Unapplied definitional formula for `etaOptimal`. -/
lemma etaOptimal_def {T : ℕ} (a : Fin T → ℝ) (ε : ℝ) :
    etaOptimal a ε = fun t ↦ Real.sqrt (a t ^ 2 + ε) / ∑ s : Fin T, Real.sqrt (a s ^ 2 + ε) := by
  ext t; rw [etaOptimal]

/-- Coordinate evaluation of `etaOptimal`. -/
@[simp, grind =] lemma etaOptimal_apply {T : ℕ} (a : Fin T → ℝ) (ε : ℝ) (t : Fin T) :
    etaOptimal a ε t = Real.sqrt (a t ^ 2 + ε) / ∑ s : Fin T, Real.sqrt (a s ^ 2 + ε) := by
  rw [etaOptimal]

private lemma sqrt_sq_add_pos {T : ℕ} {a : Fin T → ℝ} {ε : ℝ}
    (h : 0 < ε ∨ (ε = 0 ∧ ∀ t : Fin T, 0 < a t)) (t : Fin T) : 0 < Real.sqrt (a t ^ 2 + ε) := by
  refine Real.sqrt_pos.mpr ?_
  rcases h with hε | ⟨rfl, ha⟩
  · linarith [sq_nonneg (a t)]
  · simpa using sq_pos_of_pos (ha t)

private lemma sum_sqrt_sq_add_pos {T : ℕ} [NeZero T] {a : Fin T → ℝ} {ε : ℝ}
    (h : 0 < ε ∨ (ε = 0 ∧ ∀ t : Fin T, 0 < a t)) : 0 < ∑ s : Fin T, Real.sqrt (a s ^ 2 + ε) :=
  lt_of_lt_of_le (sqrt_sq_add_pos h (0 : Fin T))
    (Finset.single_le_sum (fun s _ ↦ Real.sqrt_nonneg (a s ^ 2 + ε)) (Finset.mem_univ (0 : Fin T)))

/-- When `T > 0` and either `ε > 0` or (`ε = 0` with `a_t > 0` for all `t`), `etaOptimal a ε`
belongs to `openSimplex T`. -/
theorem etaOptimal_mem_openSimplex {T : ℕ} [NeZero T] {a : Fin T → ℝ} {ε : ℝ}
    (h : 0 < ε ∨ (ε = 0 ∧ ∀ t : Fin T, 0 < a t)) : etaOptimal a ε ∈ openSimplex T := by
  have hS := sum_sqrt_sq_add_pos h; rw [mem_openSimplex_iff]
  refine ⟨fun t ↦ div_pos (sqrt_sq_add_pos h t) hS, ?_⟩
  simp only [etaOptimal_apply, ← Finset.sum_div]; exact div_self hS.ne'

private lemma etaTrick_sub_sq_eq_sum_sq {T : ℕ} (a : Fin T → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {η : Fin T → ℝ} (hη : η ∈ openSimplex T) :
    (∑ t : Fin T, a t ^ 2 / η t + ε * ∑ t : Fin T, (η t)⁻¹) -
      (∑ t : Fin T, Real.sqrt (a t ^ 2 + ε)) ^ 2 = ∑ t : Fin T,
        (Real.sqrt (a t ^ 2 + ε) / Real.sqrt (η t) -
          (∑ s : Fin T, Real.sqrt (a s ^ 2 + ε)) * Real.sqrt (η t)) ^ 2 := by
  obtain ⟨hpos, hsum⟩ := (mem_openSimplex_iff T η).mp hη
  let b : Fin T → ℝ := fun t ↦ Real.sqrt (a t ^ 2 + ε); let S : ℝ := ∑ s : Fin T, b s
  have hterm (t : Fin T) : (b t / Real.sqrt (η t) - S * Real.sqrt (η t)) ^ 2 =
      a t ^ 2 / η t + ε * (η t)⁻¹ - 2 * S * b t + S ^ 2 * η t := by
    have hsη := (Real.sqrt_pos.mpr (hpos t)).ne'
    calc (b t / Real.sqrt (η t) - S * Real.sqrt (η t)) ^ 2
        = b t ^ 2 / Real.sqrt (η t) ^ 2 - 2 * S * (b t / Real.sqrt (η t) * Real.sqrt (η t)) +
            S ^ 2 * Real.sqrt (η t) ^ 2 := by ring
      _ = a t ^ 2 / η t + ε * (η t)⁻¹ - 2 * S * b t + S ^ 2 * η t := by
            rw [Real.sq_sqrt (by linarith [sq_nonneg (a t)]), Real.sq_sqrt (hpos t).le,
              div_mul_cancel₀ _ hsη, add_div, ← div_eq_mul_inv]
  calc (∑ t : Fin T, a t ^ 2 / η t + ε * ∑ t : Fin T, (η t)⁻¹) - S ^ 2
      = (∑ t : Fin T, a t ^ 2 / η t + ε * ∑ t : Fin T, (η t)⁻¹) -
          2 * S * (∑ t : Fin T, b t) + S ^ 2 * (∑ t : Fin T, η t) := by rw [hsum]; dsimp [S]; ring
    _ = ∑ t : Fin T, (a t ^ 2 / η t + ε * (η t)⁻¹ - 2 * S * b t + S ^ 2 * η t) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ∑ t : Fin T, (b t / Real.sqrt (η t) - S * Real.sqrt (η t)) ^ 2 :=
          Finset.sum_congr rfl fun t _ ↦ (hterm t).symm

/-- Cauchy-Schwarz variational lower bound for the `η`-trick over `openSimplex T`. -/
theorem etaTrick_le_sum_div {T : ℕ} (a : Fin T → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {η : Fin T → ℝ} (hη : η ∈ openSimplex T) :
    (∑ t : Fin T, Real.sqrt (a t ^ 2 + ε)) ^ 2 ≤
      ∑ t : Fin T, a t ^ 2 / η t + ε * ∑ t : Fin T, (η t)⁻¹ := by
  linarith [etaTrick_sub_sq_eq_sum_sq a hε hη, Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) ↦
    sq_nonneg (Real.sqrt (a t ^ 2 + ε) / Real.sqrt (η t) -
      (∑ s : Fin T, Real.sqrt (a s ^ 2 + ε)) * Real.sqrt (η t))]

/-- Exact evaluation of the `η`-trick objective at `etaOptimal a ε`. -/
theorem etaTrick_eval_etaOptimal {T : ℕ} [NeZero T] (a : Fin T → ℝ) {ε : ℝ}
    (h : 0 < ε ∨ (ε = 0 ∧ ∀ t : Fin T, 0 < a t)) :
    ∑ t : Fin T, a t ^ 2 / etaOptimal a ε t + ε * ∑ t : Fin T, (etaOptimal a ε t)⁻¹ =
      (∑ t : Fin T, Real.sqrt (a t ^ 2 + ε)) ^ 2 := by
  have hmem := etaOptimal_mem_openSimplex h
  have hpos := ((mem_openSimplex_iff T _).mp hmem).1
  have hS := sum_sqrt_sq_add_pos h
  have hsub := etaTrick_sub_sq_eq_sum_sq a (h.elim le_of_lt fun h0 ↦ h0.1.ge) hmem
  have hzero : ∑ t : Fin T, (Real.sqrt (a t ^ 2 + ε) / Real.sqrt (etaOptimal a ε t) -
      (∑ s : Fin T, Real.sqrt (a s ^ 2 + ε)) * Real.sqrt (etaOptimal a ε t)) ^ 2 = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      have hsη := (Real.sqrt_pos.mpr (hpos t)).ne'
      have hdiff : Real.sqrt (a t ^ 2 + ε) / Real.sqrt (etaOptimal a ε t) -
          (∑ s : Fin T, Real.sqrt (a s ^ 2 + ε)) * Real.sqrt (etaOptimal a ε t) = 0 :=
        sub_eq_zero.mpr (by rw [div_eq_iff hsη, mul_assoc, ← sq, Real.sq_sqrt (hpos t).le,
          etaOptimal_apply, mul_div_cancel₀ _ hS.ne'])
      rw [hdiff, sq, zero_mul]
  linarith

/-- Necessary and sufficient condition for equality in the `η`-trick on `openSimplex T`. -/
theorem etaTrick_eq_iff_eq_etaOptimal {T : ℕ} [NeZero T] (a : Fin T → ℝ) {ε : ℝ}
    (h : 0 < ε ∨ (ε = 0 ∧ ∀ t : Fin T, 0 < a t)) {η : Fin T → ℝ} (hη : η ∈ openSimplex T) :
    ∑ t : Fin T, a t ^ 2 / η t + ε * ∑ t : Fin T, (η t)⁻¹ =
      (∑ t : Fin T, Real.sqrt (a t ^ 2 + ε)) ^ 2 ↔ η = etaOptimal a ε := by
  refine ⟨fun heq ↦ ?_, fun h_eq ↦ h_eq ▸ etaTrick_eval_etaOptimal a h⟩
  have hpos := ((mem_openSimplex_iff T η).mp hη).1
  have hS := sum_sqrt_sq_add_pos h
  have hsub := etaTrick_sub_sq_eq_sum_sq a (h.elim le_of_lt fun h0 ↦ h0.1.ge) hη
  rw [heq, sub_self, eq_comm, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsub
  ext t
  have ht := sub_eq_zero.mp (sq_eq_zero_iff.mp (hsub t (Finset.mem_univ t)))
  rw [div_eq_iff (Real.sqrt_pos.mpr (hpos t)).ne', mul_assoc, ← sq, Real.sq_sqrt (hpos t).le] at ht
  rw [etaOptimal_apply, ht, mul_div_cancel_left₀ _ hS.ne']

/-- Unique minimization of the regularized `η`-trick objective on `openSimplex T` for `ε > 0`. -/
theorem existsUnique_isMinOn_etaTrick {T : ℕ} [NeZero T] (a : Fin T → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∃! η : Fin T → ℝ, η ∈ openSimplex T ∧
      IsMinOn (fun η' : Fin T → ℝ ↦ ∑ t : Fin T, a t ^ 2 / η' t + ε * ∑ t : Fin T, (η' t)⁻¹)
        (openSimplex T) η) ∧
    IsMinOn (fun η' : Fin T → ℝ ↦ ∑ t : Fin T, a t ^ 2 / η' t + ε * ∑ t : Fin T, (η' t)⁻¹)
      (openSimplex T) (etaOptimal a ε) ∧
    ∑ t : Fin T, a t ^ 2 / etaOptimal a ε t + ε * ∑ t : Fin T, (etaOptimal a ε t)⁻¹ =
      (∑ t : Fin T, Real.sqrt (a t ^ 2 + ε)) ^ 2 := by
  let f : (Fin T → ℝ) → ℝ := fun η' ↦ ∑ t : Fin T, a t ^ 2 / η' t + ε * ∑ t : Fin T, (η' t)⁻¹
  have hmem := etaOptimal_mem_openSimplex (a := a) (Or.inl hε)
  have heval := etaTrick_eval_etaOptimal a (Or.inl hε)
  have hmin : IsMinOn f (openSimplex T) (etaOptimal a ε) := fun η' hη' ↦ by
    dsimp [f]; rw [heval]; exact etaTrick_le_sum_div a hε.le hη'
  refine ⟨⟨etaOptimal a ε, ⟨hmem, hmin⟩, fun η ⟨hη_mem, hη_min⟩ ↦ ?_⟩, hmin, heval⟩
  exact (etaTrick_eq_iff_eq_etaOptimal a (Or.inl hε) hη_mem).mp
    ((le_antisymm (hη_min hmem) (hmin hη_mem)).trans heval)

/-- Unique minimization of the unregularized `η`-trick objective on `openSimplex T` when
`a_t > 0` for all `t`. -/
theorem existsUnique_isMinOn_etaTrick_zero {T : ℕ} [NeZero T] {a : Fin T → ℝ}
    (ha : ∀ t : Fin T, 0 < a t) :
    (∃! η : Fin T → ℝ, η ∈ openSimplex T ∧
      IsMinOn (fun η' : Fin T → ℝ ↦ ∑ t : Fin T, a t ^ 2 / η' t) (openSimplex T) η) ∧
    IsMinOn (fun η' : Fin T → ℝ ↦ ∑ t : Fin T, a t ^ 2 / η' t) (openSimplex T) (etaOptimal a 0) ∧
    ∑ t : Fin T, a t ^ 2 / etaOptimal a 0 t = (∑ t : Fin T, a t) ^ 2 := by
  have hor : (0 : ℝ) < 0 ∨ ((0 : ℝ) = 0 ∧ ∀ t : Fin T, 0 < a t) := Or.inr ⟨rfl, ha⟩
  let g : (Fin T → ℝ) → ℝ := fun η' ↦ ∑ t : Fin T, a t ^ 2 / η' t
  have hmem := etaOptimal_mem_openSimplex hor
  have heval0 := etaTrick_eval_etaOptimal a hor
  have hsum_sqrt : ∑ t : Fin T, Real.sqrt (a t ^ 2 + 0) = ∑ t : Fin T, a t :=
    Finset.sum_congr rfl fun t _ ↦ by rw [add_zero, Real.sqrt_sq (ha t).le]
  rw [zero_mul, add_zero, hsum_sqrt] at heval0
  have hmin : IsMinOn g (openSimplex T) (etaOptimal a 0) := fun η' hη' ↦ by
    dsimp [g]; rw [heval0, ← hsum_sqrt]; simpa using etaTrick_le_sum_div a le_rfl hη'
  refine ⟨⟨etaOptimal a 0, ⟨hmem, hmin⟩, fun η ⟨hη_mem, hη_min⟩ ↦ ?_⟩, hmin, heval0⟩
  refine (etaTrick_eq_iff_eq_etaOptimal a hor hη_mem).mp ?_
  rw [zero_mul, add_zero, hsum_sqrt]; exact (le_antisymm (hη_min hmem) (hmin hη_mem)).trans heval0

/-- Infimum form of the unregularized `η`-trick for arbitrary `a : Fin T → ℝ` (allowing zeros). -/
theorem sInf_etaTrick_zero {T : ℕ} [NeZero T] (a : Fin T → ℝ) :
    sInf {r : ℝ | ∃ η ∈ openSimplex T, r = ∑ t : Fin T, a t ^ 2 / η t} =
      (∑ t : Fin T, |a t|) ^ 2 := by
  let S : Set ℝ := {r : ℝ | ∃ η ∈ openSimplex T, r = ∑ t : Fin T, a t ^ 2 / η t}
  have hne : S.Nonempty := ⟨_, etaOptimal a 1, etaOptimal_mem_openSimplex (Or.inl one_pos), rfl⟩
  have hlb : ∀ r ∈ S, (∑ t : Fin T, |a t|) ^ 2 ≤ r := by
    rintro r ⟨η, hη, rfl⟩; simpa [Real.sqrt_sq_eq_abs] using etaTrick_le_sum_div a le_rfl hη
  refine le_antisymm (le_of_forall_pos_lt_add fun ξ hξ ↦ ?_) (le_csInf hne hlb)
  let φ : ℝ → ℝ := fun ε ↦ (∑ t : Fin T, Real.sqrt (a t ^ 2 + ε)) ^ 2
  have hcont : Continuous φ := by fun_prop
  have hφ0 : φ 0 = (∑ t : Fin T, |a t|) ^ 2 := by simp [φ, Real.sqrt_sq_eq_abs]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ξ hξ
  let ε := δ / 2; have hε_pos : 0 < ε := half_pos hδ_pos
  have hdist : |φ ε - φ 0| < ξ := by
    simpa [Real.dist_eq] using hδ (show dist ε 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ_pos)
  have hmem_ε := etaOptimal_mem_openSimplex (a := a) (Or.inl hε_pos)
  have hpen_nn : 0 ≤ ε * ∑ t : Fin T, (etaOptimal a ε t)⁻¹ := mul_nonneg hε_pos.le
    (Finset.sum_nonneg fun t _ ↦ inv_nonneg.mpr (((mem_openSimplex_iff T _).mp hmem_ε).1 t).le)
  have hlt : φ ε < (∑ t : Fin T, |a t|) ^ 2 + ξ := by rw [← hφ0]; linarith [(abs_lt.mp hdist).2]
  dsimp [φ] at hlt
  linarith [csInf_le ⟨_, hlb⟩ ⟨etaOptimal a ε, hmem_ε, rfl⟩,
    etaTrick_eval_etaOptimal a (Or.inl hε_pos)]

end EtaTrick

/-! ### 2. Joint Convexity via Schur Complement -/

section JointConvexity

/-- Affine matrix-fractional quadratic form `(A x - b)ᵀ Y⁻¹ (A x - b)`. -/
def matrixQuadFormAff {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) (b : Fin m → ℝ)
    (q : (Fin p → ℝ) × Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (A *ᵥ q.1 - b) ⬝ᵥ (q.2⁻¹ *ᵥ (A *ᵥ q.1 - b))

/-- Unapplied definitional formula for `matrixQuadFormAff`. -/
lemma matrixQuadFormAff_def {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) (b : Fin m → ℝ) :
    matrixQuadFormAff A b = fun q ↦ (A *ᵥ q.1 - b) ⬝ᵥ (q.2⁻¹ *ᵥ (A *ᵥ q.1 - b)) := by
  ext q; rw [matrixQuadFormAff]

/-- Evaluation of `matrixQuadFormAff`. -/
@[simp, grind =] lemma matrixQuadFormAff_apply {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) (q : (Fin p → ℝ) × Matrix (Fin m) (Fin m) ℝ) :
    matrixQuadFormAff A b q = (A *ᵥ q.1 - b) ⬝ᵥ (q.2⁻¹ *ᵥ (A *ᵥ q.1 - b)) := by
  rw [matrixQuadFormAff]

private lemma posSemidef_fin_one_iff {M : Matrix (Fin 1) (Fin 1) ℝ} : M.PosSemidef ↔ 0 ≤ M 0 0 := by
  refine ⟨fun h ↦ by simpa [Finsupp.sum_single_index] using h.2 (Finsupp.single 0 1), fun h0 ↦ ?_⟩
  rw [show M = Matrix.diagonal (fun _ : Fin 1 ↦ M 0 0) by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.diagonal_apply_eq]]
  exact Matrix.PosSemidef.diagonal fun _ ↦ h0

/-- Schur-complement linear matrix inequality characterization of the epigraph of
`matrixQuadFormAff` when `Y` is positive definite. -/
theorem epigraph_matrixQuadFormAff_iff_posSemidef {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) (x : Fin p → ℝ) {Y : Matrix (Fin m) (Fin m) ℝ} (hY : Y.PosDef) (z : ℝ) :
    matrixQuadFormAff A b (x, Y) ≤ z ↔
      (Matrix.fromBlocks Y (Matrix.replicateCol (Fin 1) (A *ᵥ x - b))
        (Matrix.replicateRow (Fin 1) (A *ᵥ x - b)) (Matrix.of fun _ _ : Fin 1 ↦ z)).PosSemidef := by
  let v : Fin m → ℝ := A *ᵥ x - b
  rw [show A *ᵥ x - b = v from rfl,
    show Matrix.replicateRow (Fin 1) v = (Matrix.replicateCol (Fin 1) v)ᴴ by ext i j; simp,
    Matrix.PosSemidef.fromBlocks_iff_of_posDef₁₁ hY, posSemidef_fin_one_iff]
  have hentry : ((Matrix.of fun _ _ : Fin 1 ↦ z) -
      (Matrix.replicateCol (Fin 1) v)ᴴ * Y⁻¹ * Matrix.replicateCol (Fin 1) v) 0 0 =
      z - matrixQuadFormAff A b (x, Y) := by
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      star_trivial, Matrix.replicateCol_apply, matrixQuadFormAff_apply, v, dotProduct,
      Matrix.mulVec]
    congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hentry, sub_nonneg]

private lemma convex_posDef_cone (m : ℕ) : Convex ℝ {Y : Matrix (Fin m) (Fin m) ℝ | Y.PosDef} := by
  intro Y₁ hY₁ Y₂ hY₂ u v hu hv huv
  rcases eq_or_lt_of_le hu with rfl | hu'
  · rw [zero_add] at huv; subst huv; simpa using hY₂
  · exact (hY₁.smul hu').add_posSemidef (hY₂.posSemidef.smul hv)

/-- Joint convexity of `matrixQuadFormAff` on `ℝ^p × {Y ≻ 0}` proved via convexity of its
Schur-complement epigraph. -/
theorem convexOn_matrixQuadFormAff {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) (b : Fin m → ℝ) :
    ConvexOn ℝ {q : (Fin p → ℝ) × Matrix (Fin m) (Fin m) ℝ | q.2.PosDef}
      (matrixQuadFormAff A b) := by
  rw [convexOn_iff_convex_epigraph]; intro r₁ ⟨hY₁, hr₁⟩ r₂ ⟨hY₂, hr₂⟩ u v hu hv huv
  have hY : (u • r₁.1.2 + v • r₂.1.2).PosDef := convex_posDef_cone m hY₁ hY₂ hu hv huv
  refine ⟨hY, ?_⟩
  change matrixQuadFormAff A b (u • r₁.1.1 + v • r₂.1.1, u • r₁.1.2 + v • r₂.1.2) ≤
    u * r₁.2 + v * r₂.2
  rw [epigraph_matrixQuadFormAff_iff_posSemidef A b _ hY₁] at hr₁
  rw [epigraph_matrixQuadFormAff_iff_posSemidef A b _ hY₂] at hr₂
  rw [epigraph_matrixQuadFormAff_iff_posSemidef A b _ hY]
  have haff : A *ᵥ (u • r₁.1.1 + v • r₂.1.1) - b =
      u • (A *ᵥ r₁.1.1 - b) + v • (A *ᵥ r₂.1.1 - b) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination b i * huv
  have hcomb : Matrix.fromBlocks (u • r₁.1.2 + v • r₂.1.2)
      (Matrix.replicateCol (Fin 1) (A *ᵥ (u • r₁.1.1 + v • r₂.1.1) - b))
      (Matrix.replicateRow (Fin 1) (A *ᵥ (u • r₁.1.1 + v • r₂.1.1) - b))
      (Matrix.of fun _ _ : Fin 1 ↦ u * r₁.2 + v * r₂.2) =
      u • Matrix.fromBlocks r₁.1.2 (Matrix.replicateCol (Fin 1) (A *ᵥ r₁.1.1 - b))
        (Matrix.replicateRow (Fin 1) (A *ᵥ r₁.1.1 - b)) (Matrix.of fun _ _ : Fin 1 ↦ r₁.2) +
      v • Matrix.fromBlocks r₂.1.2 (Matrix.replicateCol (Fin 1) (A *ᵥ r₂.1.1 - b))
        (Matrix.replicateRow (Fin 1) (A *ᵥ r₂.1.1 - b)) (Matrix.of fun _ _ : Fin 1 ↦ r₂.2) := by
    ext (i | i) (j | j) <;> simp [haff]
  rw [hcomb]; exact (hr₁.smul hu).add (hr₂.smul hv)

private lemma convex_pos_orthant (m : ℕ) : Convex ℝ {y : Fin m → ℝ | ∀ i, 0 < y i} := by
  intro y₁ hy₁ y₂ hy₂ u v hu hv huv i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le hu with rfl | hu'
  · rw [zero_add] at huv; subst huv; linarith [hy₂ i]
  · linarith [mul_pos hu' (hy₁ i), mul_nonneg hv (hy₂ i).le]

private lemma diagonal_linear_comb {m : ℕ} (u v : ℝ) (y₁ y₂ : Fin m → ℝ) :
    Matrix.diagonal (u • y₁ + v • y₂) = u • Matrix.diagonal y₁ + v • Matrix.diagonal y₂ := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Joint convexity of `(x, Y) ↦ (A x)ᵀ Y⁻¹ (A x)` on `{q | q.2.PosDef}` and on the positive
diagonal restriction `{(x, y) | ∀ i, 0 < y i}`. -/
theorem convexOn_matrixQuadForm_f1 {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) :
    ConvexOn ℝ {q : (Fin p → ℝ) × Matrix (Fin m) (Fin m) ℝ | q.2.PosDef}
      (fun q ↦ (A *ᵥ q.1) ⬝ᵥ (q.2⁻¹ *ᵥ (A *ᵥ q.1))) ∧
    ConvexOn ℝ {q : (Fin p → ℝ) × (Fin m → ℝ) | ∀ i, 0 < q.2 i}
      (fun q ↦ (A *ᵥ q.1) ⬝ᵥ ((Matrix.diagonal q.2)⁻¹ *ᵥ (A *ᵥ q.1))) := by
  have hmain : ConvexOn ℝ {q : (Fin p → ℝ) × Matrix (Fin m) (Fin m) ℝ | q.2.PosDef}
      (fun q ↦ (A *ᵥ q.1) ⬝ᵥ (q.2⁻¹ *ᵥ (A *ᵥ q.1))) := by
    simpa [matrixQuadFormAff_def] using convexOn_matrixQuadFormAff A 0
  refine ⟨hmain, ⟨fun _ hq₁ _ hq₂ _ _ hu hv huv ↦ convex_pos_orthant m hq₁ hq₂ hu hv huv,
    fun q₁ hq₁ q₂ hq₂ u v hu hv huv ↦ ?_⟩⟩
  have h := hmain.2 (x := (q₁.1, Matrix.diagonal q₁.2)) (Matrix.PosDef.diagonal hq₁)
    (y := (q₂.1, Matrix.diagonal q₂.2)) (Matrix.PosDef.diagonal hq₂) hu hv huv
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at h ⊢
  rwa [diagonal_linear_comb]

/-- Convexity of `Y ↦ bᵀ Y⁻¹ b` on `{Y | Y.PosDef}` and on the positive diagonal orthant
`{y | ∀ i, 0 < y i}`. -/
theorem convexOn_matrixQuadForm_f3 {m : ℕ} (b : Fin m → ℝ) :
    ConvexOn ℝ {Y : Matrix (Fin m) (Fin m) ℝ | Y.PosDef} (fun Y ↦ b ⬝ᵥ (Y⁻¹ *ᵥ b)) ∧
    ConvexOn ℝ {y : Fin m → ℝ | ∀ i, 0 < y i} (fun y ↦ b ⬝ᵥ ((Matrix.diagonal y)⁻¹ *ᵥ b)) := by
  have h0 := convexOn_matrixQuadFormAff (0 : Matrix (Fin m) (Fin 0) ℝ) (-b)
  have hmain : ConvexOn ℝ {Y : Matrix (Fin m) (Fin m) ℝ | Y.PosDef}
      (fun Y ↦ b ⬝ᵥ (Y⁻¹ *ᵥ b)) := ⟨convex_posDef_cone m, fun Y₁ hY₁ Y₂ hY₂ u v hu hv huv ↦ by
    simpa [matrixQuadFormAff_apply] using h0.2 (x := (0, Y₁)) hY₁ (y := (0, Y₂)) hY₂ hu hv huv⟩
  refine ⟨hmain, ⟨convex_pos_orthant m, fun y₁ hy₁ y₂ hy₂ u v hu hv huv ↦ ?_⟩⟩
  have h := hmain.2 (Matrix.PosDef.diagonal hy₁) (Matrix.PosDef.diagonal hy₂) hu hv huv
  dsimp only [smul_eq_mul] at h ⊢; rwa [diagonal_linear_comb]

/-- Joint convexity of the scalar quadratic-over-linear function `(u, t) ↦ u ^ 2 / t` on
`ℝ × (0, ∞)`. -/
theorem convexOn_sq_div :
    ConvexOn ℝ ((Set.univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) (fun q : ℝ × ℝ ↦ q.1 ^ 2 / q.2) := by
  have hf1 := (convexOn_matrixQuadForm_f1 (1 : Matrix (Fin 1) (Fin 1) ℝ)).2
  refine ⟨convex_univ.prod (convex_Ioi 0),
    fun ⟨u₁, t₁⟩ ⟨_, ht₁⟩ ⟨u₂, t₂⟩ ⟨_, ht₂⟩ a b ha hb hab ↦ ?_⟩
  have h := hf1.2 (x := (fun _ ↦ u₁, fun _ ↦ t₁)) (fun _ ↦ ht₁)
    (y := (fun _ ↦ u₂, fun _ ↦ t₂)) (fun _ ↦ ht₂) ha hb hab
  have heval (u t : ℝ) : ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ fun _ ↦ u) ⬝ᵥ
      ((Matrix.diagonal fun _ ↦ t)⁻¹ *ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ fun _ ↦ u)) =
      u ^ 2 / t := by simp [dotProduct, sq, div_eq_mul_inv, mul_assoc, mul_comm]
  change (a * u₁ + b * u₂) ^ 2 / (a * t₁ + b * t₂) ≤ a * (u₁ ^ 2 / t₁) + b * (u₂ ^ 2 / t₂)
  rwa [← heval, ← heval u₁ t₁, ← heval u₂ t₂]

end JointConvexity

/-! ### 3. Extended Reformulations for $\ell_\infty$ and $\ell_2$ Regression -/

section ExtendedReformulations

private lemma convex_prod_openSimplex (n T : ℕ) :
    Convex ℝ {η : Fin n → Fin T → ℝ | ∀ i, η i ∈ openSimplex T} :=
  fun _ hη₁ _ hη₂ _ _ hu hv huv i ↦ convex_openSimplex T (hη₁ i) (hη₂ i) hu hv huv

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (I : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ I, ConvexOn ℝ S (f i)) : ConvexOn ℝ S (fun z ↦ ∑ i ∈ I, f i z) := by
  refine ⟨hS, fun z₁ hz₁ z₂ hz₂ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ (hf i hi).2 hz₁ hz₂ hu hv huv

private lemma convexOn_affine_sq_div {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (f g : E → ℝ)
    (hf : ∀ z₁ ∈ S, ∀ z₂ ∈ S, ∀ u v : ℝ, u + v = 1 → f (u • z₁ + v • z₂) = u * f z₁ + v * f z₂)
    (hg : ∀ z₁ ∈ S, ∀ z₂ ∈ S, ∀ u v : ℝ, u + v = 1 → g (u • z₁ + v • z₂) = u * g z₁ + v * g z₂)
    (hpos : ∀ z ∈ S, 0 < g z) : ConvexOn ℝ S (fun z ↦ (f z) ^ 2 / g z) := by
  refine ⟨hS, fun z₁ hz₁ z₂ hz₂ u v hu hv huv ↦ ?_⟩
  have h := convexOn_sq_div.2 (x := (f z₁, g z₁)) ⟨mem_univ _, hpos z₁ hz₁⟩
    (y := (f z₂, g z₂)) ⟨mem_univ _, hpos z₂ hz₂⟩ hu hv huv
  change (u * f z₁ + v * f z₂) ^ 2 / (u * g z₁ + v * g z₂) ≤
    u * (f z₁ ^ 2 / g z₁) + v * (f z₂ ^ 2 / g z₂) at h
  dsimp only [smul_eq_mul]; rwa [← hf z₁ hz₁ z₂ hz₂ u v huv, ← hg z₁ hz₁ z₂ hz₂ u v huv] at h

private lemma convexOn_inv_pos {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (g : E → ℝ)
    (hg : ∀ z₁ ∈ S, ∀ z₂ ∈ S, ∀ u v : ℝ, u + v = 1 → g (u • z₁ + v • z₂) = u * g z₁ + v * g z₂)
    (hpos : ∀ z ∈ S, 0 < g z) : ConvexOn ℝ S (fun z ↦ (g z)⁻¹) :=
  (convexOn_affine_sq_div hS (fun _ ↦ 1) g (fun _ _ _ _ _ _ huv ↦ by linarith) hg hpos).congr
    fun _ _ ↦ by simp [div_eq_mul_inv]

private lemma affine_residual {p : ℕ} (xi : EuclideanSpace ℝ (Fin p)) (yi : ℝ)
    {β₁ β₂ : EuclideanSpace ℝ (Fin p)} {u v : ℝ} (huv : u + v = 1) :
    yi - ⟪xi, u • β₁ + v • β₂⟫_ℝ = u * (yi - ⟪xi, β₁⟫_ℝ) + v * (yi - ⟪xi, β₂⟫_ℝ) := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linear_combination yi * huv.symm

/-- Joint convexity of the $\ell_\infty$ extended regression objective `regrEtaObjLinf` on
`EuclideanSpace ℝ (Fin p) × Δ_{p+1}^n` for `ε ≥ 0`. -/
theorem convexOn_regrEtaObjLinf {n p : ℕ} (δ : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) :
    ConvexOn ℝ (univ ×ˢ {η : Fin n → Fin (p + 1) → ℝ | ∀ i, η i ∈ openSimplex (p + 1)})
      (fun q : EuclideanSpace ℝ (Fin p) × (Fin n → Fin (p + 1) → ℝ) ↦
        regrEtaObjLinf δ ε x y q.1 q.2) := by
  let S : Set (EuclideanSpace ℝ (Fin p) × (Fin n → Fin (p + 1) → ℝ)) :=
    univ ×ˢ {η | ∀ i, η i ∈ openSimplex (p + 1)}
  have hS : Convex ℝ S := convex_univ.prod (convex_prod_openSimplex n (p + 1))
  have hpos (q : EuclideanSpace ℝ (Fin p) × (Fin n → Fin (p + 1) → ℝ)) (hq : q ∈ S)
      (i : Fin n) (t : Fin (p + 1)) : 0 < q.2 i t :=
    ((mem_openSimplex_iff (p + 1) (q.2 i)).mp (hq.2 i)).1 t
  rw [show (fun q : EuclideanSpace ℝ (Fin p) × (Fin n → Fin (p + 1) → ℝ) ↦
      regrEtaObjLinf δ ε x y q.1 q.2) = fun q ↦ ∑ i : Fin n,
        ((y i - ⟪x i, q.1⟫_ℝ) ^ 2 / q.2 i 0 + δ ^ 2 * ∑ j : Fin p, (q.1 j) ^ 2 / q.2 i j.succ +
          ε * ∑ t : Fin (p + 1), (q.2 i t)⁻¹) from
            funext fun q ↦ regrEtaObjLinf_def δ ε x y q.1 q.2]
  refine convexOn_finset_sum hS Finset.univ fun i _ ↦ ?_
  have hres := convexOn_affine_sq_div hS (fun q ↦ y i - ⟪x i, q.1⟫_ℝ) (fun q ↦ q.2 i 0)
    (fun z₁ _ z₂ _ _ _ huv ↦ affine_residual (x i) (y i) huv)
    (fun _ _ _ _ _ _ _ ↦ rfl) (fun q hq ↦ hpos q hq i 0)
  have hreg := (convexOn_finset_sum hS Finset.univ fun j _ ↦
    convexOn_affine_sq_div hS (fun q ↦ q.1 j) (fun q ↦ q.2 i j.succ)
      (fun _ _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ _ ↦ rfl)
      (fun q hq ↦ hpos q hq i j.succ)).smul (sq_nonneg δ)
  have hpen := (convexOn_finset_sum hS Finset.univ fun t _ ↦
    convexOn_inv_pos hS (fun q ↦ q.2 i t) (fun _ _ _ _ _ _ _ ↦ rfl)
      (fun q hq ↦ hpos q hq i t)).smul hε
  exact (hres.add hreg).add hpen

/-- Joint convexity of the $\ell_2$ extended regression objective `regrEtaObjL2` on
`EuclideanSpace ℝ (Fin p) × Δ_2^n` for `ε ≥ 0`. -/
theorem convexOn_regrEtaObjL2 {n p : ℕ} (δ : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) :
    ConvexOn ℝ (univ ×ˢ {η : Fin n → Fin 2 → ℝ | ∀ i, η i ∈ openSimplex 2})
      (fun q : EuclideanSpace ℝ (Fin p) × (Fin n → Fin 2 → ℝ) ↦
        regrEtaObjL2 δ ε x y q.1 q.2) := by
  let S : Set (EuclideanSpace ℝ (Fin p) × (Fin n → Fin 2 → ℝ)) :=
    univ ×ˢ {η | ∀ i, η i ∈ openSimplex 2}
  have hS : Convex ℝ S := convex_univ.prod (convex_prod_openSimplex n 2)
  have hpos (q : EuclideanSpace ℝ (Fin p) × (Fin n → Fin 2 → ℝ)) (hq : q ∈ S)
      (i : Fin n) (t : Fin 2) : 0 < q.2 i t := ((mem_openSimplex_iff 2 (q.2 i)).mp (hq.2 i)).1 t
  have hfun : (fun q : EuclideanSpace ℝ (Fin p) × (Fin n → Fin 2 → ℝ) ↦
      regrEtaObjL2 δ ε x y q.1 q.2) = fun q ↦ ∑ i : Fin n,
        ((y i - ⟪x i, q.1⟫_ℝ) ^ 2 / q.2 i 0 + δ ^ 2 * ∑ j : Fin p, (q.1 j) ^ 2 / q.2 i 1 +
          ε * ((q.2 i 0)⁻¹ + (q.2 i 1)⁻¹)) := by
    ext q; rw [regrEtaObjL2_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnorm : ‖q.1‖ ^ 2 = ∑ j : Fin p, (q.1 j) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; simp
    rw [hnorm, mul_div_assoc, Finset.sum_div]
  rw [hfun]; refine convexOn_finset_sum hS Finset.univ fun i _ ↦ ?_
  have hres := convexOn_affine_sq_div hS (fun q ↦ y i - ⟪x i, q.1⟫_ℝ) (fun q ↦ q.2 i 0)
    (fun z₁ _ z₂ _ _ _ huv ↦ affine_residual (x i) (y i) huv)
    (fun _ _ _ _ _ _ _ ↦ rfl) (fun q hq ↦ hpos q hq i 0)
  have hreg := (convexOn_finset_sum hS Finset.univ fun j _ ↦
    convexOn_affine_sq_div hS (fun q ↦ q.1 j) (fun q ↦ q.2 i 1)
      (fun _ _ _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ _ ↦ rfl)
      (fun q hq ↦ hpos q hq i 1)).smul (sq_nonneg δ)
  have hpen0 := convexOn_inv_pos hS (fun q ↦ q.2 i 0) (fun _ _ _ _ _ _ _ ↦ rfl)
    (fun q hq ↦ hpos q hq i 0)
  have hpen1 := convexOn_inv_pos hS (fun q ↦ q.2 i 1) (fun _ _ _ _ _ _ _ ↦ rfl)
    (fun q hq ↦ hpos q hq i 1)
  exact (hres.add hreg).add ((hpen0.add hpen1).smul hε)

private def sampleEtaObj {n T : ℕ} (a : Fin n → Fin T → ℝ) (ε : ℝ) (η : Fin n → Fin T → ℝ) : ℝ :=
  ∑ i : Fin n, (∑ t : Fin T, (a i t) ^ 2 / η i t + ε * ∑ t : Fin T, (η i t)⁻¹)

private lemma sampleEtaObj_min_eps {n T : ℕ} [NeZero T] (a : Fin n → Fin T → ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    let ηOpt : Fin n → Fin T → ℝ := fun i ↦ etaOptimal (a i) ε
    (∀ i, ηOpt i ∈ openSimplex T) ∧
    IsMinOn (sampleEtaObj a ε) {η | ∀ i, η i ∈ openSimplex T} ηOpt ∧
    (∀ η, (∀ i, η i ∈ openSimplex T) →
      (IsMinOn (sampleEtaObj a ε) {η' | ∀ i, η' i ∈ openSimplex T} η ↔ η = ηOpt)) ∧
    sampleEtaObj a ε ηOpt = ∑ i : Fin n, (∑ t : Fin T, Real.sqrt ((a i t) ^ 2 + ε)) ^ 2 := by
  intro ηOpt
  have hfeas (i : Fin n) : ηOpt i ∈ openSimplex T := etaOptimal_mem_openSimplex (Or.inl hε)
  have heval : sampleEtaObj a ε ηOpt =
      ∑ i : Fin n, (∑ t : Fin T, Real.sqrt ((a i t) ^ 2 + ε)) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ etaTrick_eval_etaOptimal (a i) (Or.inl hε)
  have hmin : IsMinOn (sampleEtaObj a ε) {η | ∀ i, η i ∈ openSimplex T} ηOpt := fun η hη ↦ by
    change sampleEtaObj a ε ηOpt ≤ sampleEtaObj a ε η; rw [heval]
    exact Finset.sum_le_sum fun i _ ↦ etaTrick_le_sum_div (a i) hε.le (hη i)
  refine ⟨hfeas, hmin, fun η hη ↦ ⟨fun hη_min ↦ ?_, fun h_eq ↦ h_eq ▸ hmin⟩, heval⟩
  have hterm_eq := (Finset.sum_eq_sum_iff_of_le
    (fun i _ ↦ etaTrick_le_sum_div (a i) hε.le (hη i))).mp
      ((le_antisymm (hη_min hfeas) (hmin hη)).trans heval).symm
  ext i t
  exact congrFun ((etaTrick_eq_iff_eq_etaOptimal (a i) (Or.inl hε) (hη i)).mp
    (hterm_eq i (Finset.mem_univ i)).symm) t

private lemma sInf_sampleEtaObj_zero {n T : ℕ} [NeZero T] (a : Fin n → Fin T → ℝ) :
    sInf {r : ℝ | ∃ η : Fin n → Fin T → ℝ, (∀ i, η i ∈ openSimplex T) ∧
      r = sampleEtaObj a 0 η} = ∑ i : Fin n, (∑ t : Fin T, |a i t|) ^ 2 := by
  let S := {r : ℝ | ∃ η : Fin n → Fin T → ℝ, (∀ i, η i ∈ openSimplex T) ∧ r = sampleEtaObj a 0 η}
  have hne : S.Nonempty := ⟨_, fun i ↦ etaOptimal (a i) 1,
    fun i ↦ etaOptimal_mem_openSimplex (Or.inl one_pos), rfl⟩
  have hlb : ∀ r ∈ S, ∑ i : Fin n, (∑ t : Fin T, |a i t|) ^ 2 ≤ r := by
    rintro r ⟨η, hη, rfl⟩; exact Finset.sum_le_sum fun i _ ↦ by
      simpa [Real.sqrt_sq_eq_abs] using etaTrick_le_sum_div (a i) le_rfl (hη i)
  refine le_antisymm (le_of_forall_pos_lt_add fun ξ hξ ↦ ?_) (le_csInf hne hlb)
  let φ : ℝ → ℝ := fun ε ↦ ∑ i : Fin n, (∑ t : Fin T, Real.sqrt ((a i t) ^ 2 + ε)) ^ 2
  have hcont : Continuous φ := by fun_prop
  have hφ0 : φ 0 = ∑ i : Fin n, (∑ t : Fin T, |a i t|) ^ 2 := by simp [φ, Real.sqrt_sq_eq_abs]
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousAt_iff.mp hcont.continuousAt ξ hξ
  let ε := δ' / 2; have hε_pos : 0 < ε := half_pos hδ'_pos
  have hdist : |φ ε - φ 0| < ξ := by
    simpa [Real.dist_eq] using hδ' (show dist ε 0 < δ' by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact half_lt_self hδ'_pos)
  let ηε : Fin n → Fin T → ℝ := fun i ↦ etaOptimal (a i) ε
  have hfeas (i : Fin n) : ηε i ∈ openSimplex T := etaOptimal_mem_openSimplex (Or.inl hε_pos)
  have hle_eval : sampleEtaObj a 0 ηε ≤ sampleEtaObj a ε ηε := Finset.sum_le_sum fun i _ ↦ by
    have hnn := mul_nonneg hε_pos.le (Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) ↦
      inv_nonneg.mpr (((mem_openSimplex_iff T _).mp (hfeas i)).1 t).le)
    linarith
  have hlt : φ ε < ∑ i : Fin n, (∑ t : Fin T, |a i t|) ^ 2 + ξ := by
    rw [← hφ0]; linarith [(abs_lt.mp hdist).2]
  dsimp [φ] at hlt
  linarith [csInf_le ⟨_, hlb⟩ ⟨ηε, hfeas, rfl⟩, (sampleEtaObj_min_eps a hε_pos).2.2.2]

private lemma tendsto_param_sampleEtaObj {α : Type*} [Nonempty α] {n T : ℕ} [NeZero n]
    (a : α → Fin n → Fin T → ℝ) (g : ℝ → α → ℝ) (g₀ : α → ℝ)
    (hg_eps : ∀ {ε}, 0 < ε → ∀ β,
      g ε β = ∑ i : Fin n, (∑ t : Fin T, Real.sqrt ((a β i t) ^ 2 + ε)) ^ 2)
    (hg₀ : ∀ β, ∑ i : Fin n, (∑ t : Fin T, |a β i t|) ^ 2 = (n : ℝ) * g₀ β) :
    (∀ {ε}, 0 < ε → ∀ β, (n : ℝ) * g₀ β ≤ g ε β) ∧
    (∀ β, Tendsto (fun ε ↦ g ε β) (nhdsWithin 0 (Ioi 0)) (nhds ((n : ℝ) * g₀ β))) ∧
    Tendsto (fun ε ↦ sInf (Set.range (g ε))) (nhdsWithin 0 (Ioi 0))
      (nhds ((n : ℝ) * sInf (Set.range g₀))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let F : ℝ → α → ℝ := fun ε β ↦ ∑ i : Fin n, (∑ t : Fin T, Real.sqrt ((a β i t) ^ 2 + ε)) ^ 2
  have hF0 (β : α) : F 0 β = (n : ℝ) * g₀ β := by simpa [F, Real.sqrt_sq_eq_abs] using hg₀ β
  have hF_mono {ε : ℝ} (hε : 0 ≤ ε) (β : α) : F 0 β ≤ F ε β := by
    refine Finset.sum_le_sum fun i _ ↦ sq_le_sq' ?_
      (Finset.sum_le_sum fun t _ ↦ Real.sqrt_le_sqrt (by linarith))
    linarith [Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) ↦ Real.sqrt_nonneg ((a β i t) ^ 2 + 0),
      Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) ↦ Real.sqrt_nonneg ((a β i t) ^ 2 + ε)]
  have hF_cont (β : α) : Continuous (fun ε : ℝ ↦ F ε β) := by fun_prop
  refine ⟨fun {ε} hε β ↦ by rw [← hF0 β, hg_eps hε β]; exact hF_mono hε.le β, fun β ↦ ?_, ?_⟩
  · rw [← hF0 β]
    exact ((hF_cont β).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun ε hε ↦ (hg_eps hε β).symm)
  · have hbdd0 : BddBelow (Set.range (F 0)) :=
      ⟨0, by rintro _ ⟨β, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
    have hbddg0 : BddBelow (Set.range g₀) := ⟨0, by
      rintro _ ⟨β, rfl⟩
      exact nonneg_of_mul_nonneg_right
        (by rw [← hF0 β]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hn_pos⟩
    have h0_eq : sInf (Set.range (F 0)) = (n : ℝ) * sInf (Set.range g₀) := le_antisymm
      ((div_le_iff₀' hn_pos).mp (le_csInf (Set.range_nonempty g₀) (by
        rintro _ ⟨β, rfl⟩; rw [div_le_iff₀' hn_pos, ← hF0 β]; exact csInf_le hbdd0 ⟨β, rfl⟩)))
      (le_csInf (Set.range_nonempty (F 0)) (by
        rintro _ ⟨β, rfl⟩; rw [hF0 β]
        exact mul_le_mul_of_nonneg_left (csInf_le hbddg0 ⟨β, rfl⟩) hn_pos.le))
    rw [← h0_eq, Metric.tendsto_nhds]; intro ξ hξ
    obtain ⟨_, ⟨β₀, rfl⟩, hβ₀⟩ := exists_lt_of_csInf_lt (Set.range_nonempty (F 0))
      (lt_add_of_pos_right (sInf (Set.range (F 0))) (half_pos hξ))
    filter_upwards [Metric.tendsto_nhds.mp
      ((hF_cont β₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (ξ / 2) (half_pos hξ),
      self_mem_nhdsWithin] with ε hε_dist hε_pos
    rw [show Set.range (g ε) = Set.range (F ε) by ext r; simp [hg_eps hε_pos, F], Real.dist_eq,
      abs_lt]
    have hbddε : BddBelow (Set.range (F ε)) :=
      ⟨0, by rintro _ ⟨β, rfl⟩; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩
    have hV_ge : sInf (Set.range (F 0)) ≤ sInf (Set.range (F ε)) :=
      le_csInf (Set.range_nonempty (F ε)) (by
        rintro _ ⟨β, rfl⟩; exact (csInf_le hbdd0 ⟨β, rfl⟩).trans (hF_mono hε_pos.le β))
    have hV_le : sInf (Set.range (F ε)) ≤ F ε β₀ := csInf_le hbddε ⟨β₀, rfl⟩
    exact ⟨by linarith [(abs_lt.mp hε_dist).2], by linarith [(abs_lt.mp hε_dist).2]⟩

/-- Closed-form optimal simplex weights for $\ell_\infty$ extended regression. -/
def regrEtaOptimalLinf {n p : ℕ} (δ ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) (i : Fin n) : Fin (p + 1) → ℝ :=
  etaOptimal (Fin.cons (y i - ⟪x i, β⟫_ℝ) (fun j : Fin p ↦ δ * β j)) ε

/-- Unapplied definitional formula for `regrEtaOptimalLinf`. -/
lemma regrEtaOptimalLinf_def {n p : ℕ} (δ ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) : regrEtaOptimalLinf δ ε x y β =
      fun i ↦ etaOptimal (Fin.cons (y i - ⟪x i, β⟫_ℝ) (fun j : Fin p ↦ δ * β j)) ε := by
  ext i t; rw [regrEtaOptimalLinf]

/-- Sample-wise evaluation of `regrEtaOptimalLinf`. -/
@[simp, grind =] lemma regrEtaOptimalLinf_apply {n p : ℕ} (δ ε : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (i : Fin n) : regrEtaOptimalLinf δ ε x y β i =
      etaOptimal (Fin.cons (y i - ⟪x i, β⟫_ℝ) (fun j : Fin p ↦ δ * β j)) ε := by
  rw [regrEtaOptimalLinf]

private lemma regrEtaObjLinf_eq_sampleEtaObj {n p : ℕ} (δ ε : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (η : Fin n → Fin (p + 1) → ℝ) : regrEtaObjLinf δ ε x y β η =
      sampleEtaObj (fun i ↦ Fin.cons (y i - ⟪x i, β⟫_ℝ) (fun j : Fin p ↦ δ * β j)) ε η := by
  rw [regrEtaObjLinf_def]; dsimp only [sampleEtaObj]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; rw [Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ, mul_pow, mul_div_assoc, ← Finset.mul_sum]

/-- For `ε > 0`, `regrEtaOptimalLinf δ ε x y β` is the unique minimizer of
`η ↦ regrEtaObjLinf δ ε x y β η` on `Δ_{p+1}^n`, achieving the smoothed squared-norm sum. -/
theorem regrEtaObjLinf_min_eps {n p : ℕ} (δ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    (∀ i, regrEtaOptimalLinf δ ε x y β i ∈ openSimplex (p + 1)) ∧
    IsMinOn (regrEtaObjLinf δ ε x y β) {η | ∀ i, η i ∈ openSimplex (p + 1)}
      (regrEtaOptimalLinf δ ε x y β) ∧
    (∀ η, (∀ i, η i ∈ openSimplex (p + 1)) →
      (IsMinOn (regrEtaObjLinf δ ε x y β) {η' | ∀ i, η' i ∈ openSimplex (p + 1)} η ↔
        η = regrEtaOptimalLinf δ ε x y β)) ∧
    regrEtaObjLinf δ ε x y β (regrEtaOptimalLinf δ ε x y β) =
      ∑ i : Fin n, (Real.sqrt ((y i - ⟪x i, β⟫_ℝ) ^ 2 + ε) +
        ∑ j : Fin p, Real.sqrt ((δ * β j) ^ 2 + ε)) ^ 2 := by
  let a : Fin n → Fin (p + 1) → ℝ :=
    fun i ↦ Fin.cons (y i - ⟪x i, β⟫_ℝ) (fun j : Fin p ↦ δ * β j)
  have hfun : regrEtaObjLinf δ ε x y β = sampleEtaObj a ε :=
    funext (regrEtaObjLinf_eq_sampleEtaObj δ ε x y β)
  obtain ⟨hfeas, hmin, huniq, heval⟩ := sampleEtaObj_min_eps a hε
  rw [← regrEtaOptimalLinf_def δ ε x y β] at hfeas hmin huniq heval
  rw [← hfun] at hmin huniq heval
  refine ⟨hfeas, hmin, huniq, heval.trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  rw [Fin.sum_univ_succ]; simp [a]

/-- Exact equivalence of the unregularized $\ell_\infty$ extended objective infimum with
`(n : ℝ) * advRegObj (linfSeminorm p) δ x y β` and the adversarial squared-error empirical risk. -/
theorem sInf_regrEtaObjLinf_zero {n p : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 ≤ δ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    sInf {r : ℝ | ∃ η : Fin n → Fin (p + 1) → ℝ,
      (∀ i, η i ∈ openSimplex (p + 1)) ∧ r = regrEtaObjLinf δ 0 x y β η} =
      (n : ℝ) * advRegObj (linfSeminorm p) δ x y β ∧
    (n : ℝ) * advRegObj (linfSeminorm p) δ x y β =
      (n : ℝ) * advEmpiricalRisk (linfSeminorm p) δ (fun y' z ↦ (y' - z) ^ 2) x y β := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ⟨?_, by rw [advEmpiricalRisk_sq_eq_advRegObj (linfSeminorm p)
    (fun _ ↦ (linfSeminorm_eq_zero_iff p).mp) hδ x y β]⟩
  rw [funext (regrEtaObjLinf_eq_sampleEtaObj δ 0 x y β), sInf_sampleEtaObj_zero, advRegObj_def,
    dualNorm_linfSeminorm, l1Seminorm_apply, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_succ]; simp [abs_mul, abs_of_nonneg hδ, Finset.mul_sum]

/-- As `ε → 0⁺`, the smoothed $\ell_\infty$ objective dominates `(n : ℝ) * advRegObj` and converges
to it both pointwise in `β` and in global infimum over `β`. -/
theorem tendsto_regrEtaObjLinf_min_zero {n p : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 ≤ δ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) :
    (∀ {ε}, 0 < ε → ∀ β, (n : ℝ) * advRegObj (linfSeminorm p) δ x y β ≤
      regrEtaObjLinf δ ε x y β (regrEtaOptimalLinf δ ε x y β)) ∧
    (∀ β, Tendsto (fun ε ↦ regrEtaObjLinf δ ε x y β (regrEtaOptimalLinf δ ε x y β))
      (nhdsWithin 0 (Ioi 0)) (nhds ((n : ℝ) * advRegObj (linfSeminorm p) δ x y β))) ∧
    Tendsto
      (fun ε ↦ sInf (Set.range fun β ↦ regrEtaObjLinf δ ε x y β (regrEtaOptimalLinf δ ε x y β)))
      (nhdsWithin 0 (Ioi 0))
      (nhds ((n : ℝ) * sInf (Set.range (advRegObj (linfSeminorm p) δ x y)))) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine tendsto_param_sampleEtaObj
    (fun β i ↦ Fin.cons (y i - ⟪x i, β⟫_ℝ) (fun j : Fin p ↦ δ * β j))
    (fun ε β ↦ regrEtaObjLinf δ ε x y β (regrEtaOptimalLinf δ ε x y β))
    (advRegObj (linfSeminorm p) δ x y)
    (fun {ε} hε β ↦ ((regrEtaObjLinf_min_eps δ hε x y β).2.2.2).trans
      (Finset.sum_congr rfl fun i _ ↦ by rw [Fin.sum_univ_succ]; simp))
    (fun β ↦ ?_)
  rw [advRegObj_def, dualNorm_linfSeminorm, l1Seminorm_apply, ← mul_assoc, mul_inv_cancel₀ hn,
    one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_succ]; simp [abs_mul, abs_of_nonneg hδ, Finset.mul_sum]

/-- Closed-form optimal simplex weights for $\ell_2$ extended regression. -/
def regrEtaOptimalL2 {n p : ℕ} (δ ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) (i : Fin n) : Fin 2 → ℝ :=
  etaOptimal ![y i - ⟪x i, β⟫_ℝ, δ * ‖β‖] ε

/-- Unapplied definitional formula for `regrEtaOptimalL2`. -/
lemma regrEtaOptimalL2_def {n p : ℕ} (δ ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    regrEtaOptimalL2 δ ε x y β = fun i ↦ etaOptimal ![y i - ⟪x i, β⟫_ℝ, δ * ‖β‖] ε := by
  ext i t; rw [regrEtaOptimalL2]

/-- Sample-wise evaluation of `regrEtaOptimalL2`. -/
@[simp, grind =] lemma regrEtaOptimalL2_apply {n p : ℕ} (δ ε : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    regrEtaOptimalL2 δ ε x y β i = etaOptimal ![y i - ⟪x i, β⟫_ℝ, δ * ‖β‖] ε := by
  rw [regrEtaOptimalL2]

private lemma regrEtaObjL2_eq_sampleEtaObj {n p : ℕ} (δ ε : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (η : Fin n → Fin 2 → ℝ) :
    regrEtaObjL2 δ ε x y β η = sampleEtaObj (fun i ↦ ![y i - ⟪x i, β⟫_ℝ, δ * ‖β‖]) ε η := by
  rw [regrEtaObjL2_def]; dsimp only [sampleEtaObj]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.sum_univ_two, mul_pow]

/-- For `ε > 0`, `regrEtaOptimalL2 δ ε x y β` is the unique minimizer of
`η ↦ regrEtaObjL2 δ ε x y β η` on `Δ_2^n`, achieving the smoothed squared-norm sum. -/
theorem regrEtaObjL2_min_eps {n p : ℕ} (δ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    (∀ i, regrEtaOptimalL2 δ ε x y β i ∈ openSimplex 2) ∧
    IsMinOn (regrEtaObjL2 δ ε x y β) {η | ∀ i, η i ∈ openSimplex 2}
      (regrEtaOptimalL2 δ ε x y β) ∧
    (∀ η, (∀ i, η i ∈ openSimplex 2) →
      (IsMinOn (regrEtaObjL2 δ ε x y β) {η' | ∀ i, η' i ∈ openSimplex 2} η ↔
        η = regrEtaOptimalL2 δ ε x y β)) ∧
    regrEtaObjL2 δ ε x y β (regrEtaOptimalL2 δ ε x y β) =
      ∑ i : Fin n, (Real.sqrt ((y i - ⟪x i, β⟫_ℝ) ^ 2 + ε) +
        Real.sqrt ((δ * ‖β‖) ^ 2 + ε)) ^ 2 := by
  let a : Fin n → Fin 2 → ℝ := fun i ↦ ![y i - ⟪x i, β⟫_ℝ, δ * ‖β‖]
  have hfun : regrEtaObjL2 δ ε x y β = sampleEtaObj a ε :=
    funext (regrEtaObjL2_eq_sampleEtaObj δ ε x y β)
  obtain ⟨hfeas, hmin, huniq, heval⟩ := sampleEtaObj_min_eps a hε
  rw [← regrEtaOptimalL2_def δ ε x y β] at hfeas hmin huniq heval
  rw [← hfun] at hmin huniq heval
  refine ⟨hfeas, hmin, huniq, heval.trans (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  simp [a, Fin.sum_univ_two]

/-- Exact equivalence of the unregularized $\ell_2$ extended objective infimum with
`(n : ℝ) * advRegObj (l2Seminorm p) δ x y β` and the adversarial squared-error empirical risk. -/
theorem sInf_regrEtaObjL2_zero {n p : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 ≤ δ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    sInf {r : ℝ | ∃ η : Fin n → Fin 2 → ℝ,
      (∀ i, η i ∈ openSimplex 2) ∧ r = regrEtaObjL2 δ 0 x y β η} =
      (n : ℝ) * advRegObj (l2Seminorm p) δ x y β ∧
    (n : ℝ) * advRegObj (l2Seminorm p) δ x y β =
      (n : ℝ) * advEmpiricalRisk (l2Seminorm p) δ (fun y' z ↦ (y' - z) ^ 2) x y β := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ⟨?_, by rw [advEmpiricalRisk_sq_eq_advRegObj (l2Seminorm p)
    (fun _ ↦ (l2Seminorm_eq_zero_iff p).mp) hδ x y β]⟩
  rw [funext (regrEtaObjL2_eq_sampleEtaObj δ 0 x y β), sInf_sampleEtaObj_zero, advRegObj_def,
    dualNorm_l2Seminorm, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.sum_univ_two, abs_mul, abs_of_nonneg hδ]

/-- As `ε → 0⁺`, the smoothed $\ell_2$ objective dominates `(n : ℝ) * advRegObj` and converges
to it both pointwise in `β` and in global infimum over `β`. -/
theorem tendsto_regrEtaObjL2_min_zero {n p : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 ≤ δ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) :
    (∀ {ε}, 0 < ε → ∀ β, (n : ℝ) * advRegObj (l2Seminorm p) δ x y β ≤
      regrEtaObjL2 δ ε x y β (regrEtaOptimalL2 δ ε x y β)) ∧
    (∀ β, Tendsto (fun ε ↦ regrEtaObjL2 δ ε x y β (regrEtaOptimalL2 δ ε x y β))
      (nhdsWithin 0 (Ioi 0)) (nhds ((n : ℝ) * advRegObj (l2Seminorm p) δ x y β))) ∧
    Tendsto
      (fun ε ↦ sInf (Set.range fun β ↦ regrEtaObjL2 δ ε x y β (regrEtaOptimalL2 δ ε x y β)))
      (nhdsWithin 0 (Ioi 0))
      (nhds ((n : ℝ) * sInf (Set.range (advRegObj (l2Seminorm p) δ x y)))) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine tendsto_param_sampleEtaObj (fun β i ↦ ![y i - ⟪x i, β⟫_ℝ, δ * ‖β‖])
    (fun ε β ↦ regrEtaObjL2 δ ε x y β (regrEtaOptimalL2 δ ε x y β))
    (advRegObj (l2Seminorm p) δ x y)
    (fun {ε} hε β ↦ ((regrEtaObjL2_min_eps δ hε x y β).2.2.2).trans
      (Finset.sum_congr rfl fun i _ ↦ by simp [Fin.sum_univ_two]))
    (fun β ↦ ?_)
  rw [advRegObj_def, dualNorm_l2Seminorm, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.sum_univ_two, abs_mul, abs_of_nonneg hδ]

end ExtendedReformulations

/-! ### 4. IRRR, Weighted Ridge Regression, and Repaired Matrix Inversion Identity -/

section IRRR

/-- Reweighted ridge regression objective `∑ i, w_i (y_i - (X β)_i)^2 + δ ∑ j, γ_j β_j^2`. -/
def ridgeObj {n p : ℕ} (δ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (w : Fin n → ℝ)
    (γ : Fin p → ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) : ℝ :=
  ∑ i : Fin n, w i * (y i - (X *ᵥ β) i) ^ 2 + δ * ∑ j : Fin p, γ j * (β j) ^ 2

/-- Unapplied definitional formula for `ridgeObj`. -/
lemma ridgeObj_def {n p : ℕ} (δ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (w : Fin n → ℝ)
    (γ : Fin p → ℝ) (y : Fin n → ℝ) : ridgeObj δ X w γ y = fun β ↦
      ∑ i : Fin n, w i * (y i - (X *ᵥ β) i) ^ 2 + δ * ∑ j : Fin p, γ j * (β j) ^ 2 := by
  ext β; rw [ridgeObj]

/-- Evaluation of `ridgeObj`. -/
@[simp, grind =] lemma ridgeObj_apply {n p : ℕ} (δ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (w : Fin n → ℝ) (γ : Fin p → ℝ) (y : Fin n → ℝ) (β : Fin p → ℝ) :
    ridgeObj δ X w γ y β =
      ∑ i : Fin n, w i * (y i - (X *ᵥ β) i) ^ 2 + δ * ∑ j : Fin p, γ j * (β j) ^ 2 := by
  rw [ridgeObj]

/-- Normal-equation matrix `Xᵀ diag(w) X + δ diag(γ)` for weighted ridge regression. -/
def ridgeMatrix {n p : ℕ} (δ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (w : Fin n → ℝ)
    (γ : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Xᵀ * Matrix.diagonal w * X + δ • Matrix.diagonal γ

/-- Definitional formula for `ridgeMatrix`. -/
lemma ridgeMatrix_def {n p : ℕ} (δ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (w : Fin n → ℝ)
    (γ : Fin p → ℝ) : ridgeMatrix δ X w γ = Xᵀ * Matrix.diagonal w * X + δ • Matrix.diagonal γ := by
  rw [ridgeMatrix]

/-- Normal-equation right-hand side `Xᵀ diag(w) y` for weighted ridge regression. -/
def ridgeRhs {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (w y : Fin n → ℝ) : Fin p → ℝ :=
  Xᵀ *ᵥ (Matrix.diagonal w *ᵥ y)

/-- Definitional formula for `ridgeRhs`. -/
lemma ridgeRhs_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (w y : Fin n → ℝ) :
    ridgeRhs X w y = Xᵀ *ᵥ (Matrix.diagonal w *ᵥ y) := by rw [ridgeRhs]

/-- Positive definiteness of `ridgeMatrix δ X w γ` when `w ≥ 0`, `γ > 0`, and `δ > 0`. -/
theorem posDef_ridgeMatrix {n p : ℕ} {δ : ℝ} (X : Matrix (Fin n) (Fin p) ℝ)
    {w : Fin n → ℝ} {γ : Fin p → ℝ} (hw : ∀ i, 0 ≤ w i) (hγ : ∀ j, 0 < γ j) (hδ : 0 < δ) :
    (ridgeMatrix δ X w γ).PosDef := by
  rw [ridgeMatrix_def]
  have hXWX : (Xᵀ * Matrix.diagonal w * X).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.diagonal hw).conjTranspose_mul_mul_same X
  exact ((Matrix.PosDef.diagonal hγ).smul hδ).posSemidef_add hXWX

private lemma ridgeObj_eq_quad {n p : ℕ} (δ : ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (w y : Fin n → ℝ) (γ β : Fin p → ℝ) :
    ridgeObj δ X w γ y β = y ⬝ᵥ (Matrix.diagonal w *ᵥ y) - 2 * (β ⬝ᵥ ridgeRhs X w y) +
      β ⬝ᵥ (ridgeMatrix δ X w γ *ᵥ β) := by
  rw [ridgeObj_apply, ridgeMatrix_def, ridgeRhs_def]
  have h1 : ∑ i : Fin n, w i * (y i - (X *ᵥ β) i) ^ 2 = y ⬝ᵥ (Matrix.diagonal w *ᵥ y) -
      2 * ((X *ᵥ β) ⬝ᵥ (Matrix.diagonal w *ᵥ y)) + (X *ᵥ β) ⬝ᵥ (Matrix.diagonal w *ᵥ (X *ᵥ β)) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (X *ᵥ β) ⬝ᵥ (Matrix.diagonal w *ᵥ y) = β ⬝ᵥ (Xᵀ *ᵥ (Matrix.diagonal w *ᵥ y)) := by
    symm; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h3 : (X *ᵥ β) ⬝ᵥ (Matrix.diagonal w *ᵥ (X *ᵥ β)) =
      β ⬝ᵥ ((Xᵀ * Matrix.diagonal w * X) *ᵥ β) := by
    symm; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
  have h4 : δ * ∑ j : Fin p, γ j * (β j) ^ 2 = β ⬝ᵥ ((δ • Matrix.diagonal γ) *ᵥ β) := by
    simp only [dotProduct, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_diagonal,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2, h3, h4, Matrix.add_mulVec, dotProduct_add]; ring

/-- Unique global minimization of `ridgeObj δ X w γ y` at `(ridgeMatrix δ X w γ)⁻¹ *ᵥ ridgeRhs`. -/
theorem isMinOn_ridgeObj_iff_eq {n p : ℕ} {δ : ℝ} (X : Matrix (Fin n) (Fin p) ℝ)
    {w : Fin n → ℝ} {γ : Fin p → ℝ} (y : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hγ : ∀ j, 0 < γ j) (hδ : 0 < δ) (βStar : Fin p → ℝ) :
    IsMinOn (ridgeObj δ X w γ y) univ βStar ↔
      βStar = (ridgeMatrix δ X w γ)⁻¹ *ᵥ ridgeRhs X w y := by
  let A := ridgeMatrix δ X w γ
  let b := ridgeRhs X w y
  let β₀ := A⁻¹ *ᵥ b
  have hA : A.PosDef := posDef_ridgeMatrix X hw hγ hδ
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAb : A *ᵥ β₀ = b := by
    dsimp [β₀]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hAsymm : Aᵀ = A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hdiff (β : Fin p → ℝ) :
      ridgeObj δ X w γ y β - ridgeObj δ X w γ y β₀ = (β - β₀) ⬝ᵥ (A *ᵥ (β - β₀)) := by
    rw [ridgeObj_eq_quad δ X w y γ β, ridgeObj_eq_quad δ X w y γ β₀]
    change (y ⬝ᵥ (Matrix.diagonal w *ᵥ y) - 2 * (β ⬝ᵥ b) + β ⬝ᵥ (A *ᵥ β)) -
      (y ⬝ᵥ (Matrix.diagonal w *ᵥ y) - 2 * (β₀ ⬝ᵥ b) + β₀ ⬝ᵥ (A *ᵥ β₀)) =
      (β - β₀) ⬝ᵥ (A *ᵥ (β - β₀))
    have hsym : β₀ ⬝ᵥ (A *ᵥ β) = β ⬝ᵥ (A *ᵥ β₀) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsymm, dotProduct_comm]
    rw [← hAb, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym]; ring
  rw [isMinOn_univ_iff]; refine ⟨fun hmin ↦ ?_, fun h_eq β ↦ ?_⟩
  · by_contra hne
    have hpos : 0 < (βStar - β₀) ⬝ᵥ (A *ᵥ (βStar - β₀)) := by
      simpa using hA.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    linarith [hmin β₀, hdiff βStar]
  · rw [h_eq]
    have hnn : 0 ≤ (β - β₀) ⬝ᵥ (A *ᵥ (β - β₀)) := by
      simpa using hA.posSemidef.dotProduct_mulVec_nonneg (β - β₀)
    linarith [hdiff β]

/-- Repaired Woodbury push-through formula for the weighted ridge regression minimizer:
`(Xᵀ W X + δ Γ)⁻¹ Xᵀ W y = Γ⁻¹ Xᵀ (X Γ⁻¹ Xᵀ + δ W⁻¹)⁻¹ y`. -/
theorem ridgeSolution_woodbury_eq {n p : ℕ} {δ : ℝ} (X : Matrix (Fin n) (Fin p) ℝ)
    {w : Fin n → ℝ} {γ : Fin p → ℝ} (y : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (hγ : ∀ j, 0 < γ j) (hδ : 0 < δ) :
    (ridgeMatrix δ X w γ)⁻¹ *ᵥ ridgeRhs X w y = (Matrix.diagonal γ)⁻¹ *ᵥ
      (Xᵀ *ᵥ ((X * (Matrix.diagonal γ)⁻¹ * Xᵀ + δ • (Matrix.diagonal w)⁻¹)⁻¹ *ᵥ y)) := by
  let W := Matrix.diagonal w; let Γ := Matrix.diagonal γ
  let A := ridgeMatrix δ X w γ; let B := X * Γ⁻¹ * Xᵀ + δ • W⁻¹
  have hW_pos : W.PosDef := Matrix.PosDef.diagonal hw
  have hΓ_pos : Γ.PosDef := Matrix.PosDef.diagonal hγ
  have hA_pos : A.PosDef := posDef_ridgeMatrix X (fun i ↦ (hw i).le) hγ hδ
  have hB_pos : B.PosDef := (hW_pos.inv.smul hδ).posSemidef_add (by
    simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      hΓ_pos.inv.posSemidef.conjTranspose_mul_mul_same Xᵀ)
  have hW_det := (Matrix.isUnit_iff_isUnit_det W).mp hW_pos.isUnit
  have hΓ_det := (Matrix.isUnit_iff_isUnit_det Γ).mp hΓ_pos.isUnit
  have hA_det := (Matrix.isUnit_iff_isUnit_det A).mp hA_pos.isUnit
  have hB_det := (Matrix.isUnit_iff_isUnit_det B).mp hB_pos.isUnit
  have hpush : A * (Γ⁻¹ * Xᵀ) = Xᵀ * W * B := by
    dsimp [A, B]; rw [ridgeMatrix_def]
    change (Xᵀ * W * X + δ • Γ) * (Γ⁻¹ * Xᵀ) = Xᵀ * W * (X * Γ⁻¹ * Xᵀ + δ • W⁻¹)
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      show (Xᵀ * W * X) * (Γ⁻¹ * Xᵀ) = Xᵀ * W * (X * Γ⁻¹ * Xᵀ) by simp [Matrix.mul_assoc],
      show Γ * (Γ⁻¹ * Xᵀ) = Xᵀ by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Γ hΓ_det,
        Matrix.one_mul],
      show Xᵀ * W * W⁻¹ = Xᵀ by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv W hW_det,
        Matrix.mul_one]]
  have hinv_push : A⁻¹ * Xᵀ * W = Γ⁻¹ * Xᵀ * B⁻¹ := calc
    A⁻¹ * Xᵀ * W = A⁻¹ * (Xᵀ * W * B) * B⁻¹ := by
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB_det, Matrix.mul_one]
    _ = A⁻¹ * (A * (Γ⁻¹ * Xᵀ)) * B⁻¹ := by rw [← hpush]
    _ = Γ⁻¹ * Xᵀ * B⁻¹ := by
      rw [← Matrix.mul_assoc A⁻¹, Matrix.nonsing_inv_mul A hA_det, Matrix.one_mul]
  rw [ridgeRhs_def]; change A⁻¹ *ᵥ (Xᵀ *ᵥ (W *ᵥ y)) = Γ⁻¹ *ᵥ (Xᵀ *ᵥ (B⁻¹ *ᵥ y))
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hinv_push]

/-- Design matrix `X_{i,j} = x_i j` associated with Euclidean feature vectors `x`. -/
def designMatrix {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ x i j

/-- Definitional formula for `designMatrix`. -/
lemma designMatrix_def {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    designMatrix x = Matrix.of fun i j ↦ x i j := by rw [designMatrix]

/-- Entrywise evaluation of `designMatrix`. -/
@[simp, grind =] lemma designMatrix_apply {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (i : Fin n) (j : Fin p) : designMatrix x i j = x i j := by
  rw [designMatrix_def, Matrix.of_apply]

/-- Sample weights `w_i = (η_i 0)⁻¹` for $\ell_\infty$ IRRR. -/
def irrrLinfSampleWeights {n p : ℕ} (η : Fin n → Fin (p + 1) → ℝ) (i : Fin n) : ℝ := (η i 0)⁻¹

/-- Coordinate ridge weights `γ_j = δ^2 ∑ i, (η_i (j+1))⁻¹` for $\ell_\infty$ IRRR. -/
def irrrLinfParamWeights {n p : ℕ} (δ : ℝ) (η : Fin n → Fin (p + 1) → ℝ) (j : Fin p) : ℝ :=
  δ ^ 2 * ∑ i : Fin n, (η i j.succ)⁻¹

/-- Evaluation of `irrrLinfSampleWeights`. -/
@[simp, grind =] lemma irrrLinfSampleWeights_apply {n p : ℕ} (η : Fin n → Fin (p + 1) → ℝ)
    (i : Fin n) : irrrLinfSampleWeights η i = (η i 0)⁻¹ := by rw [irrrLinfSampleWeights]

/-- Evaluation of `irrrLinfParamWeights`. -/
@[simp, grind =] lemma irrrLinfParamWeights_apply {n p : ℕ} (δ : ℝ)
    (η : Fin n → Fin (p + 1) → ℝ) (j : Fin p) :
    irrrLinfParamWeights δ η j = δ ^ 2 * ∑ i : Fin n, (η i j.succ)⁻¹ := by rw [irrrLinfParamWeights]

/-- Closed-form IRRR sample and parameter weights evaluated at `regrEtaOptimalLinf δ ε x y β`. -/
theorem irrrLinfWeights_etaOptimal {n p : ℕ} (δ ε : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    (∀ i : Fin n, irrrLinfSampleWeights (regrEtaOptimalLinf δ ε x y β) i =
      (Real.sqrt ((y i - ⟪x i, β⟫_ℝ) ^ 2 + ε) + ∑ k : Fin p, Real.sqrt ((δ * β k) ^ 2 + ε)) /
        Real.sqrt ((y i - ⟪x i, β⟫_ℝ) ^ 2 + ε)) ∧
    (∀ j : Fin p, irrrLinfParamWeights δ (regrEtaOptimalLinf δ ε x y β) j =
      δ ^ 2 * ∑ i : Fin n,
        (Real.sqrt ((y i - ⟪x i, β⟫_ℝ) ^ 2 + ε) + ∑ k : Fin p, Real.sqrt ((δ * β k) ^ 2 + ε)) /
          Real.sqrt ((δ * β j) ^ 2 + ε)) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [irrrLinfSampleWeights_apply, regrEtaOptimalLinf_apply, etaOptimal_apply, inv_div,
      Fin.sum_univ_succ]; simp
  · rw [irrrLinfParamWeights_apply]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [regrEtaOptimalLinf_apply, etaOptimal_apply, inv_div, Fin.sum_univ_succ]; simp

/-- Unsmoothed (`ε = 0`) closed-form IRRR weights `(w_i, γ_j)` in terms of `|y_i - ⟪x_i, β⟫|`
and `l1Seminorm p β` when `δ > 0`. -/
theorem irrrLinfWeights_etaOptimal_zero {n p : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    (∀ i : Fin n, irrrLinfSampleWeights (regrEtaOptimalLinf δ 0 x y β) i =
      (|y i - ⟪x i, β⟫_ℝ| + δ * l1Seminorm p β) / |y i - ⟪x i, β⟫_ℝ|) ∧
    (∀ j : Fin p, irrrLinfParamWeights δ (regrEtaOptimalLinf δ 0 x y β) j =
      δ * ∑ i : Fin n, (|y i - ⟪x i, β⟫_ℝ| + δ * l1Seminorm p β) / |β j|) := by
  obtain ⟨hw, hγ⟩ := irrrLinfWeights_etaOptimal δ 0 x y β
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [hw i, l1Seminorm_apply]
    simp [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hδ, Finset.mul_sum]
  · rw [hγ j, l1Seminorm_apply]
    simp only [add_zero, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hδ, ← Finset.mul_sum]
    calc δ ^ 2 * ∑ i : Fin n, (|y i - ⟪x i, β⟫_ℝ| + δ * ∑ k : Fin p, |β k|) / (δ * |β j|)
        = ∑ i : Fin n, δ ^ 2 * ((|y i - ⟪x i, β⟫_ℝ| + δ * ∑ k : Fin p, |β k|) / (δ * |β j|)) :=
            Finset.mul_sum _ _ _
      _ = ∑ i : Fin n, δ * ((|y i - ⟪x i, β⟫_ℝ| + δ * ∑ k : Fin p, |β k|) / |β j|) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [sq, mul_assoc, ← mul_div_assoc, mul_div_mul_left _ _ hδ.ne']
      _ = δ * ∑ i : Fin n, (|y i - ⟪x i, β⟫_ℝ| + δ * ∑ k : Fin p, |β k|) / |β j| :=
            (Finset.mul_sum _ _ _).symm

/-- Exact representation of `regrEtaObjLinf` as `ridgeObj 1 (designMatrix x) w γ y β` plus an
`η`-only constant. -/
theorem regrEtaObjLinf_eq_ridgeObj_add {n p : ℕ} (δ ε : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (η : Fin n → Fin (p + 1) → ℝ) :
    regrEtaObjLinf δ ε x y β η =
      ridgeObj 1 (designMatrix x) (irrrLinfSampleWeights η) (irrrLinfParamWeights δ η) y β +
        ε * ∑ i : Fin n, ∑ t : Fin (p + 1), (η i t)⁻¹ := by
  rw [regrEtaObjLinf_def, ridgeObj_apply, one_mul, Finset.mul_sum]
  have hres : ∑ i : Fin n, (y i - ⟪x i, β⟫_ℝ) ^ 2 / η i 0 =
      ∑ i : Fin n, irrrLinfSampleWeights η i * (y i - (designMatrix x *ᵥ β.ofLp) i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hi : (designMatrix x *ᵥ β.ofLp) i = ⟪x i, β⟫_ℝ := by
        simp [Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
      rw [irrrLinfSampleWeights_apply, hi, div_eq_mul_inv, mul_comm]
  have hreg : ∑ i : Fin n, δ ^ 2 * ∑ j : Fin p, (β j) ^ 2 / η i j.succ =
      ∑ j : Fin p, irrrLinfParamWeights δ η j * (β j) ^ 2 := by
    calc ∑ i : Fin n, δ ^ 2 * ∑ j : Fin p, (β j) ^ 2 / η i j.succ
        = ∑ i : Fin n, ∑ j : Fin p, δ ^ 2 * (η i j.succ)⁻¹ * (β j) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv]; ring
      _ = ∑ j : Fin p, irrrLinfParamWeights δ η j * (β j) ^ 2 := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by
              rw [irrrLinfParamWeights_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hres, hreg]

private lemma isMinOn_add_const_ridge_iff {n p : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin p)}
    {w y : Fin n → ℝ} {γ : Fin p → ℝ} {c : ℝ} (hw : ∀ i, 0 ≤ w i) (hγ : ∀ j, 0 < γ j)
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : ∀ β, f β = ridgeObj 1 (designMatrix x) w γ y β + c) (β' : EuclideanSpace ℝ (Fin p)) :
    IsMinOn f univ β' ↔ β' = WithLp.toLp 2
      ((ridgeMatrix 1 (designMatrix x) w γ)⁻¹ *ᵥ ridgeRhs (designMatrix x) w y) := by
  have hridge := isMinOn_ridgeObj_iff_eq (designMatrix x) y hw hγ one_pos β'.ofLp
  rw [isMinOn_univ_iff] at hridge ⊢
  refine ⟨fun hmin ↦ WithLp.ofLp_injective 2 (hridge.mp fun v ↦ ?_), fun h_eq β'' ↦ ?_⟩
  · have h := hmin (WithLp.toLp 2 v); rw [hf β', hf (WithLp.toLp 2 v)] at h; linarith
  · subst h_eq; rw [hf, hf]; linarith [hridge.mpr rfl β''.ofLp]

/-- Closed-form IRRR `β`-block update for $\ell_\infty$ adversarial regression. -/
def irrrLinfBetaUpdate {n p : ℕ} (δ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (η : Fin n → Fin (p + 1) → ℝ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 ((ridgeMatrix 1 (designMatrix x) (irrrLinfSampleWeights η)
    (irrrLinfParamWeights δ η))⁻¹ *ᵥ ridgeRhs (designMatrix x) (irrrLinfSampleWeights η) y)

/-- Definitional formula for `irrrLinfBetaUpdate`. -/
lemma irrrLinfBetaUpdate_def {n p : ℕ} (δ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (η : Fin n → Fin (p + 1) → ℝ) : irrrLinfBetaUpdate δ x y η =
      WithLp.toLp 2 ((ridgeMatrix 1 (designMatrix x) (irrrLinfSampleWeights η)
        (irrrLinfParamWeights δ η))⁻¹ *ᵥ
          ridgeRhs (designMatrix x) (irrrLinfSampleWeights η) y) := by
  rw [irrrLinfBetaUpdate]

/-- Full alternating-minimization step `(β, η) ↦ (βNext, ηNext)` of $\ell_\infty$ IRRR. -/
def irrrLinfStep {n p : ℕ} (δ ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (q : EuclideanSpace ℝ (Fin p) × (Fin n → Fin (p + 1) → ℝ)) :
    EuclideanSpace ℝ (Fin p) × (Fin n → Fin (p + 1) → ℝ) :=
  let βNext := irrrLinfBetaUpdate δ x y q.2; (βNext, regrEtaOptimalLinf δ ε x y βNext)

/-- Definitional formula for `irrrLinfStep`. -/
lemma irrrLinfStep_def {n p : ℕ} (δ ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (q : EuclideanSpace ℝ (Fin p) × (Fin n → Fin (p + 1) → ℝ)) : irrrLinfStep δ ε x y q =
      (irrrLinfBetaUpdate δ x y q.2,
        regrEtaOptimalLinf δ ε x y (irrrLinfBetaUpdate δ x y q.2)) := by
  rw [irrrLinfStep]

/-- Exact blockwise optimality, simplex preservation, and monotone objective descent for one step
of $\ell_\infty$ IRRR when `δ > 0` and `ε > 0`. -/
theorem irrrLinfStep_descent {n p : ℕ} [NeZero n] {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    {η : Fin n → Fin (p + 1) → ℝ} (hη : ∀ i, η i ∈ openSimplex (p + 1)) :
    let qNext := irrrLinfStep δ ε x y (β, η)
    (∀ β', IsMinOn (fun β'' ↦ regrEtaObjLinf δ ε x y β'' η) univ β' ↔
      β' = irrrLinfBetaUpdate δ x y η) ∧
    (∀ i, qNext.2 i ∈ openSimplex (p + 1)) ∧
    regrEtaObjLinf δ ε x y qNext.1 qNext.2 ≤ regrEtaObjLinf δ ε x y β η := by
  intro qNext
  have hw (i : Fin n) : 0 ≤ irrrLinfSampleWeights η i := by
    rw [irrrLinfSampleWeights_apply]
    exact inv_nonneg.mpr (((mem_openSimplex_iff (p + 1) (η i)).mp (hη i)).1 0).le
  have hγ (j : Fin p) : 0 < irrrLinfParamWeights δ η j := by
    rw [irrrLinfParamWeights_apply]
    exact mul_pos (sq_pos_of_pos hδ) (lt_of_lt_of_le
      (inv_pos.mpr (((mem_openSimplex_iff (p + 1) (η 0)).mp (hη 0)).1 j.succ))
      (Finset.single_le_sum
        (fun i _ ↦ inv_nonneg.mpr (((mem_openSimplex_iff (p + 1) (η i)).mp (hη i)).1 j.succ).le)
        (Finset.mem_univ (0 : Fin n))))
  have hbeta_iff (β' : EuclideanSpace ℝ (Fin p)) :
      IsMinOn (fun β'' ↦ regrEtaObjLinf δ ε x y β'' η) univ β' ↔
        β' = irrrLinfBetaUpdate δ x y η := by
    rw [irrrLinfBetaUpdate_def]
    exact isMinOn_add_const_ridge_iff hw hγ
      (fun β'' ↦ regrEtaObjLinf_eq_ridgeObj_add δ ε x y β'' η) β'
  have hbeta_min := isMinOn_univ_iff.mp ((hbeta_iff (irrrLinfBetaUpdate δ x y η)).mpr rfl) β
  obtain ⟨hfeas, heta_min, _, _⟩ := regrEtaObjLinf_min_eps δ hε x y (irrrLinfBetaUpdate δ x y η)
  refine ⟨hbeta_iff, by dsimp [qNext]; rw [irrrLinfStep_def]; exact hfeas, ?_⟩
  dsimp [qNext]; rw [irrrLinfStep_def]; exact (heta_min hη).trans hbeta_min

/-- Sample weights `w_i = (η_i 0)⁻¹` for $\ell_2$ IRRR. -/
def irrrL2SampleWeights {n : ℕ} (η : Fin n → Fin 2 → ℝ) (i : Fin n) : ℝ := (η i 0)⁻¹

/-- Isotropic ridge weights `γ_j = δ^2 ∑ i, (η_i 1)⁻¹` for $\ell_2$ IRRR. -/
def irrrL2ParamWeights {n p : ℕ} (δ : ℝ) (η : Fin n → Fin 2 → ℝ) : Fin p → ℝ :=
  fun _ ↦ δ ^ 2 * ∑ i : Fin n, (η i 1)⁻¹

/-- Evaluation of `irrrL2SampleWeights`. -/
@[simp, grind =] lemma irrrL2SampleWeights_apply {n : ℕ} (η : Fin n → Fin 2 → ℝ) (i : Fin n) :
    irrrL2SampleWeights η i = (η i 0)⁻¹ := by rw [irrrL2SampleWeights]

/-- Evaluation of `irrrL2ParamWeights`. -/
@[simp, grind =] lemma irrrL2ParamWeights_apply {n p : ℕ} (δ : ℝ) (η : Fin n → Fin 2 → ℝ)
    (j : Fin p) : irrrL2ParamWeights δ η j = δ ^ 2 * ∑ i : Fin n, (η i 1)⁻¹ := by
  rw [irrrL2ParamWeights]

/-- Closed-form $\ell_2$ IRRR sample and parameter weights evaluated at `regrEtaOptimalL2`. -/
theorem irrrL2Weights_etaOptimal {n p : ℕ} (δ ε : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p)) :
    (∀ i : Fin n, irrrL2SampleWeights (regrEtaOptimalL2 δ ε x y β) i =
      (Real.sqrt ((y i - ⟪x i, β⟫_ℝ) ^ 2 + ε) + Real.sqrt ((δ * ‖β‖) ^ 2 + ε)) /
        Real.sqrt ((y i - ⟪x i, β⟫_ℝ) ^ 2 + ε)) ∧
    (∀ j : Fin p, irrrL2ParamWeights δ (regrEtaOptimalL2 δ ε x y β) j =
      δ ^ 2 * ∑ i : Fin n,
        (Real.sqrt ((y i - ⟪x i, β⟫_ℝ) ^ 2 + ε) + Real.sqrt ((δ * ‖β‖) ^ 2 + ε)) /
          Real.sqrt ((δ * ‖β‖) ^ 2 + ε)) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [irrrL2SampleWeights_apply, regrEtaOptimalL2_apply, etaOptimal_apply, inv_div,
      Fin.sum_univ_two]; simp
  · rw [irrrL2ParamWeights_apply]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [regrEtaOptimalL2_apply, etaOptimal_apply, inv_div, Fin.sum_univ_two]; simp

/-- Exact representation of `regrEtaObjL2` as `ridgeObj 1 (designMatrix x) w γ y β` plus an
`η`-only constant. -/
theorem regrEtaObjL2_eq_ridgeObj_add {n p : ℕ} (δ ε : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (η : Fin n → Fin 2 → ℝ) :
    regrEtaObjL2 δ ε x y β η =
      ridgeObj 1 (designMatrix x) (irrrL2SampleWeights η) (irrrL2ParamWeights δ η) y β +
        ε * ∑ i : Fin n, ((η i 0)⁻¹ + (η i 1)⁻¹) := by
  rw [regrEtaObjL2_def, ridgeObj_apply, one_mul, Finset.mul_sum]
  have hres : ∑ i : Fin n, (y i - ⟪x i, β⟫_ℝ) ^ 2 / η i 0 =
      ∑ i : Fin n, irrrL2SampleWeights η i * (y i - (designMatrix x *ᵥ β.ofLp) i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hi : (designMatrix x *ᵥ β.ofLp) i = ⟪x i, β⟫_ℝ := by
        simp [Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
      rw [irrrL2SampleWeights_apply, hi, div_eq_mul_inv, mul_comm]
  have hnorm_sq : ‖β‖ ^ 2 = ∑ j : Fin p, (β j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; simp
  have hreg : ∑ i : Fin n, δ ^ 2 * ‖β‖ ^ 2 / η i 1 =
      ∑ j : Fin p, irrrL2ParamWeights δ η j * (β j) ^ 2 := by
    simp only [irrrL2ParamWeights_apply, ← Finset.mul_sum, ← hnorm_sq]
    rw [mul_right_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [div_eq_mul_inv]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hres, hreg]

/-- Closed-form IRRR `β`-block update for $\ell_2$ adversarial regression. -/
def irrrL2BetaUpdate {n p : ℕ} (δ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (η : Fin n → Fin 2 → ℝ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 ((ridgeMatrix 1 (designMatrix x) (irrrL2SampleWeights η)
    (irrrL2ParamWeights δ η))⁻¹ *ᵥ ridgeRhs (designMatrix x) (irrrL2SampleWeights η) y)

/-- Definitional formula for `irrrL2BetaUpdate`. -/
lemma irrrL2BetaUpdate_def {n p : ℕ} (δ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (η : Fin n → Fin 2 → ℝ) : irrrL2BetaUpdate δ x y η =
      WithLp.toLp 2 ((ridgeMatrix 1 (designMatrix x) (irrrL2SampleWeights η)
        (irrrL2ParamWeights δ η))⁻¹ *ᵥ ridgeRhs (designMatrix x) (irrrL2SampleWeights η) y) := by
  rw [irrrL2BetaUpdate]

/-- Full alternating-minimization step `(β, η) ↦ (βNext, ηNext)` of $\ell_2$ IRRR. -/
def irrrL2Step {n p : ℕ} (δ ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (q : EuclideanSpace ℝ (Fin p) × (Fin n → Fin 2 → ℝ)) :
    EuclideanSpace ℝ (Fin p) × (Fin n → Fin 2 → ℝ) :=
  let βNext := irrrL2BetaUpdate δ x y q.2; (βNext, regrEtaOptimalL2 δ ε x y βNext)

/-- Definitional formula for `irrrL2Step`. -/
lemma irrrL2Step_def {n p : ℕ} (δ ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (q : EuclideanSpace ℝ (Fin p) × (Fin n → Fin 2 → ℝ)) : irrrL2Step δ ε x y q =
      (irrrL2BetaUpdate δ x y q.2, regrEtaOptimalL2 δ ε x y (irrrL2BetaUpdate δ x y q.2)) := by
  rw [irrrL2Step]

/-- Exact blockwise optimality, simplex preservation, and monotone objective descent for one step
of $\ell_2$ IRRR when `δ > 0` and `ε > 0`. -/
theorem irrrL2Step_descent {n p : ℕ} [NeZero n] {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ) (β : EuclideanSpace ℝ (Fin p))
    {η : Fin n → Fin 2 → ℝ} (hη : ∀ i, η i ∈ openSimplex 2) :
    let qNext := irrrL2Step δ ε x y (β, η)
    (∀ β', IsMinOn (fun β'' ↦ regrEtaObjL2 δ ε x y β'' η) univ β' ↔
      β' = irrrL2BetaUpdate δ x y η) ∧
    (∀ i, qNext.2 i ∈ openSimplex 2) ∧
    regrEtaObjL2 δ ε x y qNext.1 qNext.2 ≤ regrEtaObjL2 δ ε x y β η := by
  intro qNext
  have hw (i : Fin n) : 0 ≤ irrrL2SampleWeights η i := by
    rw [irrrL2SampleWeights_apply]
    exact inv_nonneg.mpr (((mem_openSimplex_iff 2 (η i)).mp (hη i)).1 0).le
  have hγ (j : Fin p) : 0 < irrrL2ParamWeights δ η j := by
    rw [irrrL2ParamWeights_apply]
    exact mul_pos (sq_pos_of_pos hδ) (lt_of_lt_of_le
      (inv_pos.mpr (((mem_openSimplex_iff 2 (η 0)).mp (hη 0)).1 1))
      (Finset.single_le_sum
        (fun i _ ↦ inv_nonneg.mpr (((mem_openSimplex_iff 2 (η i)).mp (hη i)).1 1).le)
        (Finset.mem_univ (0 : Fin n))))
  have hbeta_iff (β' : EuclideanSpace ℝ (Fin p)) :
      IsMinOn (fun β'' ↦ regrEtaObjL2 δ ε x y β'' η) univ β' ↔
        β' = irrrL2BetaUpdate δ x y η := by
    rw [irrrL2BetaUpdate_def]
    exact isMinOn_add_const_ridge_iff hw hγ
      (fun β'' ↦ regrEtaObjL2_eq_ridgeObj_add δ ε x y β'' η) β'
  have hbeta_min := isMinOn_univ_iff.mp ((hbeta_iff (irrrL2BetaUpdate δ x y η)).mpr rfl) β
  obtain ⟨hfeas, heta_min, _, _⟩ := regrEtaObjL2_min_eps δ hε x y (irrrL2BetaUpdate δ x y η)
  refine ⟨hbeta_iff, by dsimp [qNext]; rw [irrrL2Step_def]; exact hfeas, ?_⟩
  dsimp [qNext]; rw [irrrL2Step_def]; exact (heta_min hη).trans hbeta_min

end IRRR

/-! ### 5. Preconditioned Conjugate Gradient Convergence -/

section PreconditionedCG

/-- Symmetrically preconditioned matrix `diag(d)^{-1/2} A diag(d)^{-1/2}` associated with a
positive diagonal preconditioner `M = diag(d)`. -/
def diagPrecondMatrix {p : ℕ} (d : Fin p → ℝ) (A : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal (fun j ↦ (Real.sqrt (d j))⁻¹) * A * Matrix.diagonal (fun j ↦ (Real.sqrt (d j))⁻¹)

/-- Definitional formula for `diagPrecondMatrix`. -/
lemma diagPrecondMatrix_def {p : ℕ} (d : Fin p → ℝ) (A : Matrix (Fin p) (Fin p) ℝ) :
    diagPrecondMatrix d A = Matrix.diagonal (fun j ↦ (Real.sqrt (d j))⁻¹) * A *
      Matrix.diagonal (fun j ↦ (Real.sqrt (d j))⁻¹) := by rw [diagPrecondMatrix]

/-- Every positive definite matrix has strictly positive diagonal entries. -/
theorem pos_diag_of_posDef {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) (j : Fin p) :
    0 < A j j := hA.diag_pos

/-- Positive definiteness of `diagPrecondMatrix d A` when `A` is positive definite and `d > 0`. -/
theorem posDef_diagPrecondMatrix {p : ℕ} {d : Fin p → ℝ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (hd : ∀ j, 0 < d j) : (diagPrecondMatrix d A).PosDef := by
  rw [diagPrecondMatrix_def]
  let S : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal (fun j ↦ (Real.sqrt (d j))⁻¹)
  have hS_herm : Sᴴ = S := by rw [Matrix.diagonal_conjTranspose, star_trivial]
  have hS_inj : Function.Injective S.mulVec := fun u v huv ↦ by
    ext j; have hj := congrFun huv j; simp only [S, Matrix.mulVec_diagonal] at hj
    exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr (hd j)).ne') hj
  change (S * A * S).PosDef; nth_rw 1 [← hS_herm]; exact hA.conjTranspose_mul_mul_same hS_inj

/-- The `k`-th iterate of diagonally preconditioned Conjugate Gradient on `A x = b`. -/
def pcgIterate {p : ℕ} (d : Fin p → ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (b x0 : EuclideanSpace ℝ (Fin p)) (k : ℕ) : EuclideanSpace ℝ (Fin p) :=
  (Matrix.diagonal (fun j ↦ (Real.sqrt (d j))⁻¹)).toEuclideanLin
    ((diagPrecondMatrix d A).cgIterate
      ((Matrix.diagonal (fun j ↦ (Real.sqrt (d j))⁻¹)).toEuclideanLin b)
      ((Matrix.diagonal (fun j ↦ Real.sqrt (d j))).toEuclideanLin x0) k)

/-- Definitional formula for `pcgIterate`. -/
lemma pcgIterate_def {p : ℕ} (d : Fin p → ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (b x0 : EuclideanSpace ℝ (Fin p)) (k : ℕ) : pcgIterate d A b x0 k =
      (Matrix.diagonal (fun j ↦ (Real.sqrt (d j))⁻¹)).toEuclideanLin
        ((diagPrecondMatrix d A).cgIterate
          ((Matrix.diagonal (fun j ↦ (Real.sqrt (d j))⁻¹)).toEuclideanLin b)
          ((Matrix.diagonal (fun j ↦ Real.sqrt (d j))).toEuclideanLin x0) k) := by rw [pcgIterate]

/-- At iteration `k = 0`, `pcgIterate` equals the initial vector `x0` when `d > 0`. -/
@[simp, grind =] lemma pcgIterate_zero {p : ℕ} {d : Fin p → ℝ} (hd : ∀ j, 0 < d j)
    (A : Matrix (Fin p) (Fin p) ℝ) (b x0 : EuclideanSpace ℝ (Fin p)) :
    pcgIterate d A b x0 0 = x0 := by
  rw [pcgIterate_def, Matrix.cgIterate_zero]
  have hmul : Matrix.diagonal (fun j ↦ (Real.sqrt (d j))⁻¹) *
      Matrix.diagonal (fun j ↦ Real.sqrt (d j)) = (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd j)).ne'
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hmul,
    Matrix.toLpLin_one, LinearMap.id_apply]

/-- Chebyshev `A`-energy convergence bound for Preconditioned Conjugate Gradient in terms of the
spectral condition number `κ = ‖Ã‖ * ‖Ã⁻¹‖` of `Ã = diagPrecondMatrix d A`. -/
theorem energyNorm_pcgIterate_sub_le {p : ℕ} [NeZero p] {d : Fin p → ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) (hd : ∀ j, 0 < d j)
    (b x0 : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    let A_tilde := diagPrecondMatrix d A
    let xStar := A⁻¹.toEuclideanLin b
    let κ := ‖A_tilde‖ * ‖A_tilde⁻¹‖
    A.energyNorm (pcgIterate d A b x0 k - xStar) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * A.energyNorm (x0 - xStar) := by
  intro A_tilde xStar κ
  let S : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal (fun j ↦ Real.sqrt (d j))
  let S_inv : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal (fun j ↦ (Real.sqrt (d j))⁻¹)
  have hSS_inv : S * S_inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd j)).ne'
  have hS_invS : S_inv * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd j)).ne'
  have hS_inv_herm : S_invᴴ = S_inv := by rw [Matrix.diagonal_conjTranspose, star_trivial]
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAtilde_inv : A_tilde⁻¹ = S * A⁻¹ * S := Matrix.inv_eq_right_inv (by
    have hmul : A_tilde * (S * A⁻¹ * S) = S_inv * (A * ((S_inv * S) * A⁻¹)) * S := by
      dsimp [A_tilde]; rw [diagPrecondMatrix_def]; simp only [S_inv, Matrix.mul_assoc]
    rw [hmul, hS_invS, Matrix.one_mul, Matrix.mul_nonsing_inv A hA_det, Matrix.mul_one, hS_invS])
  let b_tilde := S_inv.toEuclideanLin b; let x0_tilde := S.toEuclideanLin x0
  let xStar_tilde := A_tilde⁻¹.toEuclideanLin b_tilde
  have hxStar_tilde : xStar_tilde = S.toEuclideanLin xStar := by
    dsimp [xStar_tilde, b_tilde, xStar]; rw [hAtilde_inv]
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_assoc, hSS_inv, Matrix.mul_one]
  have hxStar_back : S_inv.toEuclideanLin xStar_tilde = xStar := by
    rw [hxStar_tilde]
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      hS_invS, Matrix.toLpLin_one, LinearMap.id_apply]
  have henergy (u : EuclideanSpace ℝ (Fin p)) :
      A.energyNorm (S_inv.toEuclideanLin u) = A_tilde.energyNorm u := by
    rw [Matrix.energyNorm_def, Matrix.energyNorm_def]; congr 2
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hS_inv_herm]
    dsimp [A_tilde]; rw [diagPrecondMatrix_def]
    simp only [S_inv, Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_assoc]
  have herr_k : A.energyNorm (pcgIterate d A b x0 k - xStar) =
      A_tilde.energyNorm (A_tilde.cgIterate b_tilde x0_tilde k - xStar_tilde) := by
    rw [pcgIterate_def, ← hxStar_back, ← map_sub]; exact henergy _
  have herr_0 : A_tilde.energyNorm (x0_tilde - xStar_tilde) = A.energyNorm (x0 - xStar) := by
    rw [hxStar_tilde, ← map_sub, ← henergy]; congr 1
    simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      hS_invS, Matrix.toLpLin_one, LinearMap.id_apply]
  have hcg := Matrix.energyNorm_cgIterate_sub_le_l2CondNumber
    (posDef_diagPrecondMatrix hA hd) b_tilde x0_tilde k
  dsimp only at hcg; rw [Matrix.l2CondNumber_def] at hcg; rw [herr_k, ← herr_0]; exact hcg

/-- Jacobi-preconditioned Conjugate Gradient (`M = diag(A)`) Chebyshev convergence bound for the
reweighted ridge regression linear system `(Xᵀ W X + δ Γ) β = Xᵀ W y`. -/
theorem energyNorm_jacobiPcg_ridge_le {n p : ℕ} [NeZero p] {δ : ℝ}
    (X : Matrix (Fin n) (Fin p) ℝ) {w : Fin n → ℝ} {γ : Fin p → ℝ} (y : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hγ : ∀ j, 0 < γ j) (hδ : 0 < δ)
    (β0 : EuclideanSpace ℝ (Fin p)) (k : ℕ) :
    let A := ridgeMatrix δ X w γ
    let d := fun j : Fin p ↦ A j j
    let b : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (ridgeRhs X w y)
    let βStar := A⁻¹.toEuclideanLin b
    let A_tilde := diagPrecondMatrix d A
    let κ := ‖A_tilde‖ * ‖A_tilde⁻¹‖
    A.energyNorm (pcgIterate d A b β0 k - βStar) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * A.energyNorm (β0 - βStar) := by
  have hA := posDef_ridgeMatrix X hw hγ hδ
  exact energyNorm_pcgIterate_sub_le hA (pos_diag_of_posDef hA) (WithLp.toLp 2 (ridgeRhs X w y))
    β0 k

/-- Exact finite-step termination of `pcgIterate` after `p ≤ k` iterations. -/
theorem pcgIterate_eq_of_card_le {p : ℕ} {d : Fin p → ℝ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosDef) (hd : ∀ j, 0 < d j) (b x0 : EuclideanSpace ℝ (Fin p)) {k : ℕ}
    (hk : p ≤ k) :
    pcgIterate d A b x0 k = A⁻¹.toEuclideanLin b := by
  let S : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal (fun j ↦ Real.sqrt (d j))
  let S_inv : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal (fun j ↦ (Real.sqrt (d j))⁻¹)
  have hSS_inv : S * S_inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd j)).ne'
  have hS_invS : S_inv * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext j; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd j)).ne'
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAtilde_inv : (diagPrecondMatrix d A)⁻¹ = S * A⁻¹ * S := Matrix.inv_eq_right_inv (by
    have hmul : diagPrecondMatrix d A * (S * A⁻¹ * S) = S_inv * (A * ((S_inv * S) * A⁻¹)) * S := by
      rw [diagPrecondMatrix_def]; simp only [S_inv, Matrix.mul_assoc]
    rw [hmul, hS_invS, Matrix.one_mul, Matrix.mul_nonsing_inv A hA_det, Matrix.mul_one, hS_invS])
  rw [pcgIterate_def, Matrix.cgIterate_eq_of_card_le (posDef_diagPrecondMatrix hA hd) _ _
    (by simpa [Fintype.card_fin] using hk), hAtilde_inv]
  change (S_inv.toEuclideanLin (((S * A⁻¹ * S).toEuclideanLin (S_inv.toEuclideanLin b)))) =
    A⁻¹.toEuclideanLin b
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    ← Matrix.mul_assoc]
  rw [hS_invS, Matrix.one_mul, Matrix.mul_assoc, hSS_inv, Matrix.mul_one]

/-- One outer iteration of Iterative Conjugate Gradient (`\label{alg:icg}`) for $\ell_\infty$
adversarial regression, warm-starting `k` Jacobi-PCG iterations from the previous parameter `β`. -/
def icgLinfStep {n p : ℕ} (δ ε : ℝ) (k : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (q : EuclideanSpace ℝ (Fin p) × (Fin n → Fin (p + 1) → ℝ)) :
    EuclideanSpace ℝ (Fin p) × (Fin n → Fin (p + 1) → ℝ) :=
  let A := ridgeMatrix 1 (designMatrix x) (irrrLinfSampleWeights q.2) (irrrLinfParamWeights δ q.2)
  let b : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 (ridgeRhs (designMatrix x) (irrrLinfSampleWeights q.2) y)
  let βNext := pcgIterate (fun j ↦ A j j) A b q.1 k
  (βNext, regrEtaOptimalLinf δ ε x y βNext)

/-- Definitional formula for `icgLinfStep`. -/
lemma icgLinfStep_def {n p : ℕ} (δ ε : ℝ) (k : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (q : EuclideanSpace ℝ (Fin p) × (Fin n → Fin (p + 1) → ℝ)) :
    icgLinfStep δ ε k x y q =
      let A := ridgeMatrix 1 (designMatrix x) (irrrLinfSampleWeights q.2)
        (irrrLinfParamWeights δ q.2)
      let b : EuclideanSpace ℝ (Fin p) :=
        WithLp.toLp 2 (ridgeRhs (designMatrix x) (irrrLinfSampleWeights q.2) y)
      let βNext := pcgIterate (fun j ↦ A j j) A b q.1 k
      (βNext, regrEtaOptimalLinf δ ε x y βNext) := by rw [icgLinfStep]

/-- When the inner Jacobi-PCG loop runs `p ≤ k` iterations, `icgLinfStep` recovers the exact
IRRR alternating-minimization step `irrrLinfStep`. -/
theorem icgLinfStep_eq_irrrLinfStep_of_card_le {n p : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 < δ)
    (ε : ℝ) {k : ℕ} (hk : p ≤ k) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) {η : Fin n → Fin (p + 1) → ℝ}
    (hη : ∀ i, η i ∈ openSimplex (p + 1)) :
    icgLinfStep δ ε k x y (β, η) = irrrLinfStep δ ε x y (β, η) := by
  have hw (i : Fin n) : 0 ≤ irrrLinfSampleWeights η i := by
    rw [irrrLinfSampleWeights_apply]
    exact inv_nonneg.mpr (((mem_openSimplex_iff (p + 1) (η i)).mp (hη i)).1 0).le
  have hγ (j : Fin p) : 0 < irrrLinfParamWeights δ η j := by
    rw [irrrLinfParamWeights_apply]
    exact mul_pos (sq_pos_of_pos hδ) (lt_of_lt_of_le
      (inv_pos.mpr (((mem_openSimplex_iff (p + 1) (η 0)).mp (hη 0)).1 j.succ))
      (Finset.single_le_sum
        (fun i _ ↦ inv_nonneg.mpr (((mem_openSimplex_iff (p + 1) (η i)).mp (hη i)).1 j.succ).le)
        (Finset.mem_univ (0 : Fin n))))
  have hA := posDef_ridgeMatrix (designMatrix x) hw hγ zero_lt_one
  rw [icgLinfStep_def, irrrLinfStep_def, irrrLinfBetaUpdate_def]
  dsimp only
  rw [pcgIterate_eq_of_card_le hA (pos_diag_of_posDef hA) _ β hk]
  rfl

/-- One outer iteration of Iterative Conjugate Gradient (`\label{alg:icg}`) for $\ell_2$
adversarial regression. -/
def icgL2Step {n p : ℕ} (δ ε : ℝ) (k : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (q : EuclideanSpace ℝ (Fin p) × (Fin n → Fin 2 → ℝ)) :
    EuclideanSpace ℝ (Fin p) × (Fin n → Fin 2 → ℝ) :=
  let A := ridgeMatrix 1 (designMatrix x) (irrrL2SampleWeights q.2) (irrrL2ParamWeights δ q.2)
  let b : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 (ridgeRhs (designMatrix x) (irrrL2SampleWeights q.2) y)
  let βNext := pcgIterate (fun j ↦ A j j) A b q.1 k
  (βNext, regrEtaOptimalL2 δ ε x y βNext)

/-- Definitional formula for `icgL2Step`. -/
lemma icgL2Step_def {n p : ℕ} (δ ε : ℝ) (k : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (q : EuclideanSpace ℝ (Fin p) × (Fin n → Fin 2 → ℝ)) :
    icgL2Step δ ε k x y q =
      let A := ridgeMatrix 1 (designMatrix x) (irrrL2SampleWeights q.2) (irrrL2ParamWeights δ q.2)
      let b : EuclideanSpace ℝ (Fin p) :=
        WithLp.toLp 2 (ridgeRhs (designMatrix x) (irrrL2SampleWeights q.2) y)
      let βNext := pcgIterate (fun j ↦ A j j) A b q.1 k
      (βNext, regrEtaOptimalL2 δ ε x y βNext) := by rw [icgL2Step]

/-- When the inner Jacobi-PCG loop runs `p ≤ k` iterations, `icgL2Step` recovers the exact
IRRR alternating-minimization step `irrrL2Step`. -/
theorem icgL2Step_eq_irrrL2Step_of_card_le {n p : ℕ} [NeZero n] {δ : ℝ} (hδ : 0 < δ)
    (ε : ℝ) {k : ℕ} (hk : p ≤ k) (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) {η : Fin n → Fin 2 → ℝ}
    (hη : ∀ i, η i ∈ openSimplex 2) :
    icgL2Step δ ε k x y (β, η) = irrrL2Step δ ε x y (β, η) := by
  have hw (i : Fin n) : 0 ≤ irrrL2SampleWeights η i := by
    rw [irrrL2SampleWeights_apply]
    exact inv_nonneg.mpr (((mem_openSimplex_iff 2 (η i)).mp (hη i)).1 0).le
  have hγ (j : Fin p) : 0 < irrrL2ParamWeights δ η j := by
    rw [irrrL2ParamWeights_apply]
    exact mul_pos (sq_pos_of_pos hδ) (lt_of_lt_of_le
      (inv_pos.mpr (((mem_openSimplex_iff 2 (η 0)).mp (hη 0)).1 1))
      (Finset.single_le_sum
        (fun i _ ↦ inv_nonneg.mpr (((mem_openSimplex_iff 2 (η i)).mp (hη i)).1 1).le)
        (Finset.mem_univ (0 : Fin n))))
  have hA := posDef_ridgeMatrix (designMatrix x) hw hγ zero_lt_one
  rw [icgL2Step_def, irrrL2Step_def, irrrL2BetaUpdate_def]
  dsimp only
  rw [pcgIterate_eq_of_card_le hA (pos_diag_of_posDef hA) _ β hk]
  rfl

end PreconditionedCG

end Papers.arxiv_2410_12677

end

end
