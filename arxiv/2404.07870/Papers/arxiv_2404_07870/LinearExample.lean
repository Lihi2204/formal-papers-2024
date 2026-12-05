module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Fürnsinn, Christian Ebenbauer, and
   Bahman Gharesifard, "Flexible-step MPC for Switched Linear Systems with No Quadratic Common
   Lyapunov Function", arXiv:2404.07870v2, https://arxiv.org/abs/2404.07870v2 (2025). Original
   paper copyright (c) 2024-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2404_07870.LinearLMI

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real

/-!
# Numerical Example of Linear Flexible-Step MPC

This module formalizes the linear numerical example from Section 3.1 (Problem 3.2) of Annika
Fürnsinn, Christian Ebenbauer, and Bahman Gharesifard, *Flexible-step MPC for Switched Linear
Systems with No Quadratic Common Lyapunov Function* (`arXiv:2404.07870v2`):

- Exact system matrices `A`, `B`, stabilizing state feedback `K`, initial state `x₀`, non-quadratic
  stage cost `‖x‖₁ + 5‖u‖²`, and horizon `N_p = m = 10` (`q = 0`).
- Verification of Schur stability and open-unit-disk eigenvalues of the closed-loop matrix
  `A + B * K`.
- Verification that the ten printed weight values in Section 3.1 sum to `1` rather than `m = 10`,
  corresponding to the diagonal block weights `σ_j / 10` of `Λ`, so that the unscaled printed
  weights violate the average weight condition `(∑ j, σ j) / 10 ≥ 1` and `trace Λ ≥ 3`.
- Exact certification that the rescaled weights `σ = 10 • ex1PrintedWeights` solve the `m = 10`
  ADC LMI system for every `0 < ε ≤ 1 / 20`, and in particular for `ε = 10⁻¹⁰`, yielding a `q = 0`
  generalized DCLF and feasible MPC control sequence for Problem 3.2.

## Main declarations

- **Problem data**: `Papers.arxiv_2404_07870.ex1A`, `Papers.arxiv_2404_07870.ex1B`,
  `Papers.arxiv_2404_07870.ex1K`, `Papers.arxiv_2404_07870.ex1InitState`,
  `Papers.arxiv_2404_07870.ex1StageCost`, `Papers.arxiv_2404_07870.ex1StageCost_isPosDefFun`,
  `Papers.arxiv_2404_07870.ex1StageCost_mpcHorizonCost_nonneg`,
  `Papers.arxiv_2404_07870.ex1PrintedWeights`, `Papers.arxiv_2404_07870.ex1ScaledWeights`.
- **Closed-loop stability**: `Papers.arxiv_2404_07870.ex1_isSchurStable`,
  `Papers.arxiv_2404_07870.ex1_eigenvalues_lt_one`.
- **Printed-weights discrepancy**: `Papers.arxiv_2404_07870.ex1PrintedWeights_sum_eq`,
  `Papers.arxiv_2404_07870.ex1PrintedWeights_not_isADCWeightVec`,
  `Papers.arxiv_2404_07870.ex1PrintedWeights_trace_lt`,
  `Papers.arxiv_2404_07870.ex1PrintedWeights_not_isADCLMISolution`.
- **Repaired `m = 10` LMI and MPC feasibility**:
  `Papers.arxiv_2404_07870.ex1ScaledWeights_sum_eq`,
  `Papers.arxiv_2404_07870.ex1ScaledWeights_isADCWeightVec`,
  `Papers.arxiv_2404_07870.ex1ScaledWeights_isADCLMISolution_one_twentieth`,
  `Papers.arxiv_2404_07870.ex1ScaledWeights_isADCLMISolution`,
  `Papers.arxiv_2404_07870.ex1_isGeneralizedDCLFZero`,
  `Papers.arxiv_2404_07870.ex1_problem_isMPCFeasible`.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2404.07870v2`, Section 3.1).
- Problem 3.2 and Section 3.1 data: `Papers.arxiv_2404_07870.ex1A`, `Papers.arxiv_2404_07870.ex1B`,
  `Papers.arxiv_2404_07870.ex1K`, `Papers.arxiv_2404_07870.ex1InitState`,
  `Papers.arxiv_2404_07870.ex1StageCost`, `Papers.arxiv_2404_07870.ex1StageCost_isPosDefFun`,
  `Papers.arxiv_2404_07870.ex1StageCost_mpcHorizonCost_nonneg`,
  `Papers.arxiv_2404_07870.ex1PrintedWeights`, `Papers.arxiv_2404_07870.ex1ScaledWeights`.
- Closed-loop Schur stability of `A + B * K`: `Papers.arxiv_2404_07870.ex1_isSchurStable`,
  `Papers.arxiv_2404_07870.ex1_eigenvalues_lt_one`.
- Printed-weights discrepancy and rescaled `m = 10` LMI / MPC feasibility (see `README.md`
  `## Formalization Notes`): `Papers.arxiv_2404_07870.ex1PrintedWeights_sum_eq`,
  `Papers.arxiv_2404_07870.ex1PrintedWeights_not_isADCWeightVec`,
  `Papers.arxiv_2404_07870.ex1PrintedWeights_trace_lt`,
  `Papers.arxiv_2404_07870.ex1PrintedWeights_not_isADCLMISolution`,
  `Papers.arxiv_2404_07870.ex1ScaledWeights_sum_eq`,
  `Papers.arxiv_2404_07870.ex1ScaledWeights_isADCWeightVec`,
  `Papers.arxiv_2404_07870.ex1ScaledWeights_isADCLMISolution_one_twentieth`,
  `Papers.arxiv_2404_07870.ex1ScaledWeights_isADCLMISolution`,
  `Papers.arxiv_2404_07870.ex1_isGeneralizedDCLFZero`,
  `Papers.arxiv_2404_07870.ex1_problem_isMPCFeasible`.
-/

@[expose] public section

namespace Papers.arxiv_2404_07870

open scoped Matrix

/-! ### Section 3.1: Problem data and stage cost -/

section ProblemData

/-- System state matrix `A` of the 3-dimensional linear MPC numerical example. -/
noncomputable def ex1A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![(213 / 100 : ℝ), 1, 1],
    ![0, 1, (3 / 10 : ℝ)],
    ![0, 0, (1 / 2 : ℝ)]
  ]

/-- Definitional equality for `ex1A`. -/
theorem ex1A_def :
    ex1A = Matrix.of ![
      ![(213 / 100 : ℝ), 1, 1],
      ![0, 1, (3 / 10 : ℝ)],
      ![0, 0, (1 / 2 : ℝ)]
    ] := rfl

/-- Entrywise evaluation of `ex1A`. -/
@[simp, grind =]
lemma ex1A_apply (i j : Fin 3) :
    ex1A i j = ![
      ![(213 / 100 : ℝ), 1, 1],
      ![0, 1, (3 / 10 : ℝ)],
      ![0, 0, (1 / 2 : ℝ)]
    ] i j := rfl

/-- System input matrix `B` of the 3-dimensional linear MPC numerical example. -/
def ex1B : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of ![
    ![(0 : ℝ)],
    ![(0 : ℝ)],
    ![(1 : ℝ)]
  ]

/-- Definitional equality for `ex1B`. -/
theorem ex1B_def :
    ex1B = Matrix.of ![
      ![(0 : ℝ)],
      ![(0 : ℝ)],
      ![(1 : ℝ)]
    ] := rfl

/-- Entrywise evaluation of `ex1B`. -/
@[simp, grind =]
lemma ex1B_apply (i : Fin 3) (j : Fin 1) :
    ex1B i j = ![
      ![(0 : ℝ)],
      ![(0 : ℝ)],
      ![(1 : ℝ)]
    ] i j := rfl

/-- Stabilizing linear state-feedback gain `K` for `(ex1A, ex1B)`. -/
noncomputable def ex1K : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of ![
    ![(-35507 / 10000 : ℝ), (-26749 / 10000 : ℝ), (-24633 / 10000 : ℝ)]
  ]

/-- Definitional equality for `ex1K`. -/
theorem ex1K_def :
    ex1K = Matrix.of ![
      ![(-35507 / 10000 : ℝ), (-26749 / 10000 : ℝ), (-24633 / 10000 : ℝ)]
    ] := rfl

/-- Entrywise evaluation of `ex1K`. -/
@[simp, grind =]
lemma ex1K_apply (i : Fin 1) (j : Fin 3) :
    ex1K i j = ![
      ![(-35507 / 10000 : ℝ), (-26749 / 10000 : ℝ), (-24633 / 10000 : ℝ)]
    ] i j := rfl

/-- Initial state `x₀ = [4, 12, 15]ᵀ` of the linear MPC numerical example. -/
def ex1InitState : Fin 3 → ℝ := ![4, 12, 15]

/-- Definitional equality for `ex1InitState`. -/
theorem ex1InitState_def : ex1InitState = ![4, 12, 15] := rfl

/-- Entrywise evaluation of `ex1InitState`. -/
@[simp, grind =]
lemma ex1InitState_apply (i : Fin 3) : ex1InitState i = ![4, 12, 15] i := rfl

/-- Non-quadratic MPC stage cost `f₀ x u = ‖x‖₁ + 5‖u‖²`. -/
def ex1StageCost (x : Fin 3 → ℝ) (u : Fin 1 → ℝ) : ℝ :=
  (∑ i : Fin 3, |x i|) + 5 * (u ⬝ᵥ u)

/-- Definitional equality for `ex1StageCost`. -/
theorem ex1StageCost_def :
    ex1StageCost = fun (x : Fin 3 → ℝ) (u : Fin 1 → ℝ) ↦
      (∑ i : Fin 3, |x i|) + 5 * (u ⬝ᵥ u) := rfl

/-- Pointwise evaluation of `ex1StageCost`. -/
@[simp, grind =]
lemma ex1StageCost_apply (x : Fin 3 → ℝ) (u : Fin 1 → ℝ) :
    ex1StageCost x u = (∑ i : Fin 3, |x i|) + 5 * (u ⬝ᵥ u) := rfl

/-- Positive definiteness of `ex1StageCost` on `(Fin 3 → ℝ) × (Fin 1 → ℝ)`. -/
theorem ex1StageCost_isPosDefFun :
    IsPosDefFun (Function.uncurry ex1StageCost) := by
  rw [isPosDefFun_iff]
  refine ⟨by simp [Function.uncurry], fun z hz ↦ ?_⟩
  dsimp only [Function.uncurry]
  rw [ex1StageCost_apply]
  have hx_nn : 0 ≤ ∑ i : Fin 3, |z.1 i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (z.1 i)
  have hu_nn : 0 ≤ 5 * (z.2 ⬝ᵥ z.2) := by
    have hdot : 0 ≤ z.2 ⬝ᵥ z.2 := by simp [dotProduct, mul_self_nonneg]
    linarith
  by_cases hx0 : z.1 = 0
  · have hu0 : z.2 ≠ 0 := fun h ↦ hz (Prod.ext hx0 h)
    have hu_ne : z.2 0 ≠ 0 := fun h ↦ hu0 (funext fun i ↦ by fin_cases i; exact h)
    have hu_pos : 0 < 5 * (z.2 ⬝ᵥ z.2) := by
      simpa [dotProduct] using mul_pos (by norm_num : (0 : ℝ) < 5) (mul_self_pos.mpr hu_ne)
    linarith
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
    have hi_pos : 0 < |z.1 i| := abs_pos.mpr hi
    have hi_le : |z.1 i| ≤ ∑ k : Fin 3, |z.1 k| :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (z.1 k)) (Finset.mem_univ i)
    linarith

/-- Nonnegativity of the finite-horizon MPC objective with stage cost `ex1StageCost` and
zero terminal cost along any trajectory of `linearDynamics ex1A ex1B`. -/
theorem ex1StageCost_mpcHorizonCost_nonneg {N Np : ℕ} (hNp : Np ≤ N) (x : Fin 3 → ℝ)
    (u : Matrix (Fin 1) (Fin N) ℝ) :
    0 ≤ mpcHorizonCost (linearDynamics ex1A ex1B) ex1StageCost (fun _ ↦ 0) Np hNp x u :=
  mpcHorizonCost_nonneg ex1StageCost_isPosDefFun (fun _ ↦ le_rfl) hNp x u

/-- The ten printed weight values (which sum to `1` and correspond to the diagonal block weights
`σ_j / 10` of `Λ`). -/
noncomputable def ex1PrintedWeights : Fin 10 → ℝ :=
  ![55 / 10000, 524 / 10000, 660 / 10000, 655 / 10000, 762 / 10000,
    952 / 10000, 1201 / 10000, 1479 / 10000, 1745 / 10000, 1967 / 10000]

/-- Definitional equality for `ex1PrintedWeights`. -/
theorem ex1PrintedWeights_def :
    ex1PrintedWeights = ![55 / 10000, 524 / 10000, 660 / 10000, 655 / 10000, 762 / 10000,
      952 / 10000, 1201 / 10000, 1479 / 10000, 1745 / 10000, 1967 / 10000] := rfl

/-- Entrywise evaluation of `ex1PrintedWeights`. -/
@[simp, grind =]
lemma ex1PrintedWeights_apply (j : Fin 10) :
    ex1PrintedWeights j = ![55 / 10000, 524 / 10000, 660 / 10000, 655 / 10000, 762 / 10000,
      952 / 10000, 1201 / 10000, 1479 / 10000, 1745 / 10000, 1967 / 10000] j := rfl

/-- Rescaled ADC weight vector `σ = 10 • ex1PrintedWeights` (interpreting `ex1PrintedWeights` as
the diagonal block weights `σ_j / 10` of `Λ`). -/
noncomputable def ex1ScaledWeights : Fin 10 → ℝ := (10 : ℝ) • ex1PrintedWeights

/-- Definitional equality for `ex1ScaledWeights`. -/
theorem ex1ScaledWeights_def : ex1ScaledWeights = (10 : ℝ) • ex1PrintedWeights := rfl

/-- Entrywise evaluation of `ex1ScaledWeights`. -/
@[simp, grind =]
lemma ex1ScaledWeights_apply (j : Fin 10) :
    ex1ScaledWeights j = 10 * ex1PrintedWeights j := rfl

end ProblemData

/-! ### Integer scaling and closed-loop stability -/

section Stability

private def ex1AclInt : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![
    ![21300, 10000, 10000],
    ![0, 10000, 3000],
    ![-35507, -26749, -19633]
  ]

private lemma ex1Acl_eq_smul_int :
    ex1A + ex1B * ex1K = (10000 : ℝ)⁻¹ • ex1AclInt.map Int.cast := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, ex1AclInt] <;> norm_num

private lemma matrix_map_int_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    (M.map Int.cast : Matrix (Fin n) (Fin n) ℝ) ^ k = (M ^ k).map Int.cast := by
  change (M.map (Int.castRingHom ℝ)) ^ k = (M ^ k).map (Int.castRingHom ℝ)
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

private lemma ex1Acl_pow_eq_smul_int (k : ℕ) :
    (ex1A + ex1B * ex1K) ^ k = ((10000 : ℝ) ^ k)⁻¹ • (ex1AclInt ^ k).map Int.cast := by
  rw [ex1Acl_eq_smul_int, smul_pow, inv_pow, matrix_map_int_pow]

private def ex1AclPowTable : Fin 10 → Matrix (Fin 3) (Fin 3) ℤ
  | ⟨0, _⟩ => ex1AclInt
  | ⟨1, _⟩ => Matrix.of ![
      ![98620000, 45510000, 46670000],
      ![-106521000, 19753000, -28899000],
      ![-59190169, -97396883, -49862311]
    ]
  | ⟨2, _⟩ => Matrix.of ![
      ![443494310000, 192924170000, 206457890000],
      ![-1242780507000, -94660649000, -438576933000],
      ![509710476977, -232103563061, 94854412863]
    ]
  | ⟨3, _⟩ => Matrix.of ![
      ![2115728502770000, 841642700390000, 960327855630000],
      ![-10898673639069000, -1642917179183000, -4101206091411000],
      ![7488837522083559, 238808449487613, 2538517392847721]
    ]
  | ⟨4, _⟩ => Matrix.of ![
      ![10966655939146590000, 3885902221353130000, 4828096339286210000],
      ![-86520223824439323000, -15712746443367161000, -33396508735566837000],
      ![69377102152535777153, 9373657974428030971, 25766088595519122607]
    ]
  | ⟨5, _⟩ => Matrix.of ![
      ![62158554784786908530000, 19378832625430368710000, 26534250626319129070000],
      ![-657070931786785898541000, -129006490510387517087000, -256666821569111002179000],
      ![562855768087914566952151, 98290497428097070625357, 216026378052814930299769]
    ]
  | ⟨6, _⟩ => Matrix.of ![
      ![381825579927247835800510000, 105609204098762388906570000, 158775103177636730398690000],
      ![-4882142013604115284553547000, -995193412819583958993929000, -1918589081532665230890693000],
      ![4318379254751280545926918417, 832973068625369805186559019, 1682183292852521354822216223]
    ]
  | ⟨7, _⟩ => Matrix.of ![
      ![2495257263922031516284577170000, 627272605361497345636241190000,
        1017851810882223596807329230000],
      ![-35866282371787311207754714749000, -7453014922319730174379612943000,
        -14139340936769088244440281331000],
      ![32252195946887799882570930852039, 6516802333254409790995312610973,
        12656407164815363115604290120841]
    ]
  | ⟨8, _⟩ => Matrix.of ![
      ![17008115472544158045023654751390000, 3998780603546689628208934026730000,
        6850905852254111323636200497410000],
      ![-261906235877209712429834354933883000, -54979742223434072370810191597081000,
        -103424187873244793097589942947477000],
      ![237580724467611039352999297827729313, 49143747549775948756363278187744091,
        93589124601821204150036218410837647]
    ]
  | ⟨9, _⟩ => Matrix.of ![
      ![119017745469203835590653275143070130000, 26814080118963252936381160675979910000,
        47573661938776681717913825228439470000],
      ![-1906320185369264006239345655855642061000, -402366179585012877439012081407577727000,
        -753474504926984318525790774242257059000],
      ![1737400383923249642463549036617022034871, 363829226199754491284306953883237820397,
        685803204017882538721421736780549879449]
    ]

private lemma ex1AclPowTable_step :
    ∀ k : Fin 9, ex1AclPowTable k.castSucc * ex1AclInt = ex1AclPowTable k.succ := by
  intro k
  fin_cases k <;> ext a b <;> fin_cases a <;> fin_cases b <;> decide

private lemma ex1AclPow_eq_table (j : Fin 10) :
    ex1AclInt ^ (j.1 + 1) = ex1AclPowTable j := by
  induction j using Fin.induction with
  | zero =>
    rw [Fin.val_zero, zero_add, pow_one]
    rfl
  | succ k ih =>
    have hval : (k.succ : ℕ) + 1 = (k.castSucc : ℕ) + 1 + 1 := by simp
    rw [hval, pow_succ, ih, ex1AclPowTable_step k]

private lemma ex1AclInt_pow_seven_row_bound :
    ∀ i : Fin 3, 5 * (∑ j : Fin 3, |(ex1AclInt ^ 7) i j|) ≤ 4 * (10000 : ℤ) ^ 7 := by
  rw [show (7 : ℕ) = (6 : Fin 10).1 + 1 from rfl, ex1AclPow_eq_table 6]
  decide

/-- The closed-loop matrix `ex1A + ex1B * ex1K` is Schur stable, certified by the `ℓ_∞` operator
norm bound `‖(ex1A + ex1B * ex1K) ^ 7‖_∞ ≤ 4 / 5 < 1`. -/
theorem ex1_isSchurStable : (ex1A + ex1B * ex1K).IsSchurStable := by
  refine isSchurStable_of_linftyOpNorm_pow_lt_one (d := 7) (by omega) (r := (4 / 5 : ℝ))
    (by norm_num) fun i ↦ ?_
  rw [ex1Acl_pow_eq_smul_int 7]
  have hrow_int : ((5 * (∑ j : Fin 3, |(ex1AclInt ^ 7) i j|) : ℤ) : ℝ) ≤
      ((4 * (10000 : ℤ) ^ 7 : ℤ) : ℝ) := by
    exact_mod_cast ex1AclInt_pow_seven_row_bound i
  push_cast at hrow_int
  have hscale_pos : (0 : ℝ) < (10000 : ℝ) ^ 7 := by positivity
  have hsum_eq : (∑ j : Fin 3, |(((10000 : ℝ) ^ 7)⁻¹ • (ex1AclInt ^ 7).map Int.cast) i j|) =
      ((10000 : ℝ) ^ 7)⁻¹ * ∑ j : Fin 3, |((ex1AclInt ^ 7) i j : ℝ)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [abs_mul, abs_of_pos hscale_pos]
  rw [hsum_eq]
  have hcast : ∑ j : Fin 3, |((ex1AclInt ^ 7) i j : ℝ)| =
      ((∑ j : Fin 3, |(ex1AclInt ^ 7) i j| : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hcast]
  have hdiv : ((∑ j : Fin 3, |(ex1AclInt ^ 7) i j| : ℤ) : ℝ) / (10000 : ℝ) ^ 7 ≤ 4 / 5 := by
    rw [div_le_div_iff₀ hscale_pos (by norm_num)]
    linarith
  simpa [div_eq_inv_mul] using hdiv

/-- Every complex eigenvalue of `(ex1A + ex1B * ex1K).map Complex.ofRealHom` has modulus strictly
less than `1`. -/
theorem ex1_eigenvalues_lt_one :
    ∀ μ ∈ spectrum ℂ ((ex1A + ex1B * ex1K).map Complex.ofRealHom), ‖μ‖ < 1 :=
  Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp ex1_isSchurStable

end Stability

/-! ### Printed-weights discrepancy witness (`README.md#formalization-notes`) -/

section PrintedWeightsDiscrepancy

/-- The ten printed weight values `ex1PrintedWeights` sum to `1`. -/
theorem ex1PrintedWeights_sum_eq : ∑ j : Fin 10, ex1PrintedWeights j = 1 := by
  simp [Fin.sum_univ_succ]
  norm_num

/-- Because their sum is `1 < 10`, the ten printed weights `ex1PrintedWeights` do not form
a valid `m = 10` ADC weight vector (`IsADCWeightVec`). -/
theorem ex1PrintedWeights_not_isADCWeightVec : ¬ IsADCWeightVec 10 ex1PrintedWeights := by
  intro h
  have hsum := h.sum_ge
  rw [ex1PrintedWeights_sum_eq] at hsum
  norm_num at hsum

/-- The block-diagonal weight matrix `Λ` formed from the unscaled printed weights has trace
`3 / 10`, strictly below the LMI trace lower bound `n = 3`. -/
theorem ex1PrintedWeights_trace_lt :
    (adcWeightBlockMatrix 3 10 ex1PrintedWeights).trace = 3 / 10 ∧
      (adcWeightBlockMatrix 3 10 ex1PrintedWeights).trace < 3 := by
  have htr : (adcWeightBlockMatrix 3 10 ex1PrintedWeights).trace = 3 / 10 := by
    rw [trace_adcWeightBlockMatrix, ex1PrintedWeights_sum_eq]
    norm_num
  exact ⟨htr, by linarith⟩

/-- For every `ε : ℝ`, the unscaled printed weights fail `IsADCLMISolution` at `m = 10`. -/
theorem ex1PrintedWeights_not_isADCLMISolution :
    ∀ ε : ℝ, ¬ IsADCLMISolution ex1A ex1B ex1K 10 ε ex1PrintedWeights :=
  fun _ hsol ↦ ex1PrintedWeights_not_isADCWeightVec hsol.isADCWeightVec

end PrintedWeightsDiscrepancy

/-! ### Repaired `m = 10` LMI verification and MPC feasibility -/

section RepairedLMIFeasibility

/-- The rescaled ADC weights `ex1ScaledWeights = 10 • ex1PrintedWeights` sum to `10 = m`. -/
theorem ex1ScaledWeights_sum_eq : ∑ j : Fin 10, ex1ScaledWeights j = 10 := by
  calc ∑ j : Fin 10, ex1ScaledWeights j
      = ∑ j : Fin 10, 10 * ex1PrintedWeights j := by simp
    _ = 10 * ∑ j : Fin 10, ex1PrintedWeights j := (Finset.mul_sum _ _ _).symm
    _ = 10 := by rw [ex1PrintedWeights_sum_eq, mul_one]

/-- The rescaled weights `ex1ScaledWeights` form a valid `m = 10` ADC weight vector. -/
theorem ex1ScaledWeights_isADCWeightVec : IsADCWeightVec 10 ex1ScaledWeights := by
  rw [isADCWeightVec_iff]
  refine ⟨by omega, fun j ↦ ?_, ?_⟩
  · fin_cases j <;> simp <;> norm_num
  · rw [ex1ScaledWeights_sum_eq]
    norm_num

private def ex1PrintedWeightsInt : Fin 10 → ℤ :=
  ![55, 524, 660, 655, 762, 952, 1201, 1479, 1745, 1967]

private lemma ex1ScaledWeights_div_ten_eq (j : Fin 10) :
    ex1ScaledWeights j / 10 = (10000 : ℝ)⁻¹ * (ex1PrintedWeightsInt j : ℝ) := by
  fin_cases j <;> simp [ex1PrintedWeightsInt] <;> norm_num

private def ex1GramSumInt : Matrix (Fin 3) (Fin 3) ℤ :=
  ∑ j : Fin 10, (ex1PrintedWeightsInt j * (10000 : ℤ) ^ (20 - 2 * (j.1 + 1))) •
    ((ex1AclPowTable j)ᵀ * ex1AclPowTable j)

private def ex1LMIHalfInt : Matrix (Fin 3) (Fin 3) ℤ :=
  (19 * 500 * (10000 : ℤ) ^ 20) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - ex1GramSumInt

private def ex1LMIHalfVal : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![
    ![190445887420759311030461262942036814450876968864254415776098284236040346594839277153,
      -180022791730071319825967323239941192316700448548695532898137420012568509850897469029,
      -305296452304918773118807608833428540455902930485115297269356628137133109677064377393],
    ![-180022791730071319825967323239941192316700448548695532898137420012568509850897469029,
      817940009959767791413230546778933259124584148899550596044920309704329830598346623097,
      -99753492170410180054032274907686179603854218965632599095469256160399391050083904651],
    ![-305296452304918773118807608833428540455902930485115297269356628137133109677064377393,
      -99753492170410180054032274907686179603854218965632599095469256160399391050083904651,
      818886540934911322832619065035836129378633312057858867161051670380210451043259736833]
  ]

private lemma ex1LMIHalfInt_isSymm : ex1LMIHalfInt.IsSymm := by
  refine (Matrix.isSymm_one.smul _).sub ?_
  dsimp only [ex1GramSumInt]
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma ex1LMIHalfVal_isSymm : ex1LMIHalfVal.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma ex1LMIHalfInt_eq_val : ex1LMIHalfInt = ex1LMIHalfVal := by
  have h00 : ex1LMIHalfInt 0 0 = ex1LMIHalfVal 0 0 := by decide
  have h01 : ex1LMIHalfInt 0 1 = ex1LMIHalfVal 0 1 := by decide
  have h02 : ex1LMIHalfInt 0 2 = ex1LMIHalfVal 0 2 := by decide
  have h11 : ex1LMIHalfInt 1 1 = ex1LMIHalfVal 1 1 := by decide
  have h12 : ex1LMIHalfInt 1 2 = ex1LMIHalfVal 1 2 := by decide
  have h22 : ex1LMIHalfInt 2 2 = ex1LMIHalfVal 2 2 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp
  · exact h00
  · exact h01
  · exact h02
  · rw [ex1LMIHalfInt_isSymm.apply 0 1, ex1LMIHalfVal_isSymm.apply 0 1]; exact h01
  · exact h11
  · exact h12
  · rw [ex1LMIHalfInt_isSymm.apply 0 2, ex1LMIHalfVal_isSymm.apply 0 2]; exact h02
  · rw [ex1LMIHalfInt_isSymm.apply 1 2, ex1LMIHalfVal_isSymm.apply 1 2]; exact h12
  · exact h22

private lemma ex1LMIHalfVal_minors :
    0 < ex1LMIHalfVal 0 0 ∧
      0 < ex1LMIHalfVal 0 0 * ex1LMIHalfVal 1 1 - ex1LMIHalfVal 0 1 ^ 2 ∧
      0 ≤ ex1LMIHalfVal 0 0 * ex1LMIHalfVal 1 1 * ex1LMIHalfVal 2 2 +
        2 * ex1LMIHalfVal 0 1 * ex1LMIHalfVal 1 2 * ex1LMIHalfVal 0 2 -
        ex1LMIHalfVal 0 0 * ex1LMIHalfVal 1 2 ^ 2 -
        ex1LMIHalfVal 1 1 * ex1LMIHalfVal 0 2 ^ 2 -
        ex1LMIHalfVal 2 2 * ex1LMIHalfVal 0 1 ^ 2 := by
  decide

private lemma ex1LMIHalfInt_minors :
    0 < ex1LMIHalfInt 0 0 ∧
      0 < ex1LMIHalfInt 0 0 * ex1LMIHalfInt 1 1 - ex1LMIHalfInt 0 1 ^ 2 ∧
      0 ≤ ex1LMIHalfInt 0 0 * ex1LMIHalfInt 1 1 * ex1LMIHalfInt 2 2 +
        2 * ex1LMIHalfInt 0 1 * ex1LMIHalfInt 1 2 * ex1LMIHalfInt 0 2 -
        ex1LMIHalfInt 0 0 * ex1LMIHalfInt 1 2 ^ 2 -
        ex1LMIHalfInt 1 1 * ex1LMIHalfInt 0 2 ^ 2 -
        ex1LMIHalfInt 2 2 * ex1LMIHalfInt 0 1 ^ 2 := by
  rw [ex1LMIHalfInt_eq_val]
  exact ex1LMIHalfVal_minors

private lemma ex1LMI_one_twentieth_eq :
    -((stackedClosedLoopPow ex1A ex1B ex1K 10)ᵀ * adcWeightBlockMatrix 3 10 ex1ScaledWeights *
        stackedClosedLoopPow ex1A ex1B ex1K 10) + 1 - (1 / 20 : ℝ) • 1 =
      ((10000 : ℝ) ^ 21)⁻¹ • ex1LMIHalfInt.map Int.cast := by
  rw [transpose_stackedClosedLoopPow_mul_adcWeightBlockMatrix_mul]
  have hsum :
      (∑ j : Fin 10, (ex1ScaledWeights j / ((10 : ℕ) : ℝ)) •
          (((ex1A + ex1B * ex1K) ^ (j.1 + 1))ᵀ * ((ex1A + ex1B * ex1K) ^ (j.1 + 1)))) =
        ((10000 : ℝ) ^ 21)⁻¹ • ex1GramSumInt.map Int.cast := by
    have hterm : ∀ j : Fin 10,
        (ex1ScaledWeights j / ((10 : ℕ) : ℝ)) •
            (((ex1A + ex1B * ex1K) ^ (j.1 + 1))ᵀ * ((ex1A + ex1B * ex1K) ^ (j.1 + 1))) =
          ((10000 : ℝ) ^ 21)⁻¹ •
            (((ex1PrintedWeightsInt j * (10000 : ℤ) ^ (20 - 2 * (j.1 + 1))) •
              ((ex1AclPowTable j)ᵀ * ex1AclPowTable j)).map Int.cast) := by
      intro j
      have hdiv10 : ex1ScaledWeights j / ((10 : ℕ) : ℝ) =
          (10000 : ℝ)⁻¹ * (ex1PrintedWeightsInt j : ℝ) := by
        simpa using ex1ScaledWeights_div_ten_eq j
      rw [hdiv10, ex1Acl_pow_eq_smul_int (j.1 + 1), ex1AclPow_eq_table j]
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hmap : ((ex1AclPowTable j).map Int.cast : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
          ((ex1AclPowTable j).map Int.cast : Matrix (Fin 3) (Fin 3) ℝ) =
          (((ex1AclPowTable j)ᵀ * ex1AclPowTable j).map Int.cast : Matrix (Fin 3) (Fin 3) ℝ) := by
        ext a b
        simp [Matrix.mul_apply]
      rw [hmap, smul_smul]
      have hpow : (10000 : ℝ) ^ 21 =
          10000 * (10000 : ℝ) ^ (j.1 + 1) * (10000 : ℝ) ^ (j.1 + 1) *
            (10000 : ℝ) ^ (20 - 2 * (j.1 + 1)) := by
        rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, ← pow_succ']
        congr 1; omega
      have hcoef : (10000 : ℝ)⁻¹ * (ex1PrintedWeightsInt j : ℝ) *
          ((10000 : ℝ) ^ (j.1 + 1))⁻¹ * ((10000 : ℝ) ^ (j.1 + 1))⁻¹ =
          ((10000 : ℝ) ^ 21)⁻¹ *
            ((ex1PrintedWeightsInt j * (10000 : ℤ) ^ (20 - 2 * (j.1 + 1)) : ℤ) : ℝ) := by
        push_cast
        have hne : (10000 : ℝ) ^ (20 - 2 * (j.1 + 1)) ≠ 0 := by positivity
        rw [hpow, mul_inv, mul_inv, mul_inv]
        calc (10000 : ℝ)⁻¹ * (ex1PrintedWeightsInt j : ℝ) *
              ((10000 : ℝ) ^ (j.1 + 1))⁻¹ * ((10000 : ℝ) ^ (j.1 + 1))⁻¹
            = (10000 : ℝ)⁻¹ * ((10000 : ℝ) ^ (j.1 + 1))⁻¹ * ((10000 : ℝ) ^ (j.1 + 1))⁻¹ *
                ((ex1PrintedWeightsInt j : ℝ) *
                  (((10000 : ℝ) ^ (20 - 2 * (j.1 + 1)))⁻¹ *
                    (10000 : ℝ) ^ (20 - 2 * (j.1 + 1)))) := by
              rw [inv_mul_cancel₀ hne]; ring
          _ = _ := by ring
      rw [hcoef]
      ext a b
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow,
        Int.cast_ofNat]
      ring
    simp_rw [hterm]
    rw [← Finset.smul_sum]
    congr 1
    ext a b
    simp [ex1GramSumInt, Matrix.sum_apply]
  rw [hsum]
  ext a b
  simp only [ex1LMIHalfInt, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, smul_eq_mul, Int.cast_sub,
    Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero, Int.cast_pow, Int.cast_ofNat]
  split_ifs <;> ring

/-- The rescaled weight vector `ex1ScaledWeights` solves the `m = 10` ADC LMI system for
`ε = 1 / 20`. -/
theorem ex1ScaledWeights_isADCLMISolution_one_twentieth :
    IsADCLMISolution ex1A ex1B ex1K 10 (1 / 20) ex1ScaledWeights := by
  rw [isADCLMISolution_iff]
  have hσ_nn : ∀ j : Fin 10, 0 ≤ ex1ScaledWeights j := ex1ScaledWeights_isADCWeightVec.nonneg
  refine ⟨by omega, by norm_num, by norm_num, hσ_nn, ?_,
    posSemidef_adcWeightBlockMatrix_of_nonneg hσ_nn, ?_⟩
  · rw [ex1LMI_one_twentieth_eq]
    have hscale_pos : (0 : ℝ) < ((10000 : ℝ) ^ 21)⁻¹ := by positivity
    let H : Matrix (Fin 3) (Fin 3) ℝ := ((10000 : ℝ) ^ 21)⁻¹ • ex1LMIHalfInt.map Int.cast
    change H.PosSemidef
    have hSymm : H.IsSymm := by
      ext i j
      simp [H, ex1LMIHalfInt_isSymm.apply i j]
    obtain ⟨hm0, hm1, hm2⟩ := ex1LMIHalfInt_minors
    have h00_int : (0 : ℝ) < (ex1LMIHalfInt 0 0 : ℝ) := by exact_mod_cast hm0
    have h01_int :
        (0 : ℝ) < (ex1LMIHalfInt 0 0 : ℝ) * (ex1LMIHalfInt 1 1 : ℝ) -
          (ex1LMIHalfInt 0 1 : ℝ) ^ 2 := by exact_mod_cast hm1
    have hdet_int :
        (0 : ℝ) ≤ (ex1LMIHalfInt 0 0 : ℝ) * (ex1LMIHalfInt 1 1 : ℝ) * (ex1LMIHalfInt 2 2 : ℝ) +
          2 * (ex1LMIHalfInt 0 1 : ℝ) * (ex1LMIHalfInt 1 2 : ℝ) * (ex1LMIHalfInt 0 2 : ℝ) -
          (ex1LMIHalfInt 0 0 : ℝ) * (ex1LMIHalfInt 1 2 : ℝ) ^ 2 -
          (ex1LMIHalfInt 1 1 : ℝ) * (ex1LMIHalfInt 0 2 : ℝ) ^ 2 -
          (ex1LMIHalfInt 2 2 : ℝ) * (ex1LMIHalfInt 0 1 : ℝ) ^ 2 := by exact_mod_cast hm2
    refine posSemidef_finThree_of_minors hSymm ?_ ?_ ?_
    · simpa [H] using mul_pos hscale_pos h00_int
    · have hsq : H 0 0 * H 1 1 - H 0 1 ^ 2 =
          (((10000 : ℝ) ^ 21)⁻¹) ^ 2 *
            ((ex1LMIHalfInt 0 0 : ℝ) * (ex1LMIHalfInt 1 1 : ℝ) - (ex1LMIHalfInt 0 1 : ℝ) ^ 2) := by
        simp [H]; ring
      rw [hsq]
      exact mul_pos (sq_pos_of_pos hscale_pos) h01_int
    · have hcube : H 0 0 * H 1 1 * H 2 2 + 2 * H 0 1 * H 1 2 * H 0 2 -
          H 0 0 * H 1 2 ^ 2 - H 1 1 * H 0 2 ^ 2 - H 2 2 * H 0 1 ^ 2 =
          (((10000 : ℝ) ^ 21)⁻¹) ^ 3 *
            ((ex1LMIHalfInt 0 0 : ℝ) * (ex1LMIHalfInt 1 1 : ℝ) * (ex1LMIHalfInt 2 2 : ℝ) +
              2 * (ex1LMIHalfInt 0 1 : ℝ) * (ex1LMIHalfInt 1 2 : ℝ) * (ex1LMIHalfInt 0 2 : ℝ) -
              (ex1LMIHalfInt 0 0 : ℝ) * (ex1LMIHalfInt 1 2 : ℝ) ^ 2 -
              (ex1LMIHalfInt 1 1 : ℝ) * (ex1LMIHalfInt 0 2 : ℝ) ^ 2 -
              (ex1LMIHalfInt 2 2 : ℝ) * (ex1LMIHalfInt 0 1 : ℝ) ^ 2) := by
        simp [H]; ring
      rw [hcube]
      exact mul_nonneg (pow_nonneg hscale_pos.le 3) hdet_int
  · rw [ex1ScaledWeights_sum_eq]
    norm_num

/-- The rescaled weight vector `ex1ScaledWeights` solves the `m = 10` ADC LMI system for
the decay parameter `ε = 10⁻¹⁰` (via monotonicity from `ε = 1 / 20`). -/
theorem ex1ScaledWeights_isADCLMISolution :
    IsADCLMISolution ex1A ex1B ex1K 10 ((10 : ℝ) ^ (-10 : ℤ)) ex1ScaledWeights := by
  have h20 := ex1ScaledWeights_isADCLMISolution_one_twentieth
  rw [isADCLMISolution_iff] at h20 ⊢
  have hε0 : 0 < (10 : ℝ) ^ (-10 : ℤ) := by norm_num
  have hε20 : (10 : ℝ) ^ (-10 : ℤ) ≤ 1 / 20 := by norm_num
  have hε1 : (10 : ℝ) ^ (-10 : ℤ) < 1 := by norm_num
  refine ⟨h20.1, hε0, hε1, h20.2.2.2.1, ?_, h20.2.2.2.2.2.1, h20.2.2.2.2.2.2⟩
  have heq :
      -((stackedClosedLoopPow ex1A ex1B ex1K 10)ᵀ * adcWeightBlockMatrix 3 10 ex1ScaledWeights *
          stackedClosedLoopPow ex1A ex1B ex1K 10) + 1 - ((10 : ℝ) ^ (-10 : ℤ)) • 1 =
        (-((stackedClosedLoopPow ex1A ex1B ex1K 10)ᵀ * adcWeightBlockMatrix 3 10 ex1ScaledWeights *
            stackedClosedLoopPow ex1A ex1B ex1K 10) + 1 - (1 / 20 : ℝ) • 1) +
          ((1 / 20 : ℝ) - (10 : ℝ) ^ (-10 : ℤ)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [sub_smul]
    abel
  rw [heq]
  exact h20.2.2.2.2.1.add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hε20))

/-- `quadLyapunov` is a `q = 0` generalized DCLF (`IsGeneralizedDCLFZero`) of
order `m = 10` for `linearDynamics ex1A ex1B` with weight vector
`ex1ScaledWeights`. -/
theorem ex1_isGeneralizedDCLFZero :
    IsGeneralizedDCLFZero (linearDynamics ex1A ex1B) Set.univ Set.univ 10
      ex1ScaledWeights quadLyapunov :=
  isGeneralizedDCLFZero_of_isADCLMISolution ex1ScaledWeights_isADCLMISolution

/-- The state-feedback rollout `feedbackControlMat ex1A ex1B ex1K 10 ex1InitState` is
feasible for the unconstrained `q = 0` flexible-step MPC problem (`IsMPCFeasible`) with
`N_p = N = m = 10`, initial state `ex1InitState`, and `ε = 10⁻¹⁰`. -/
theorem ex1_problem_isMPCFeasible :
    IsMPCFeasible (linearDynamics ex1A ex1B) Set.univ Set.univ Set.univ 10 10 10 0
      ex1ScaledWeights (fun z ↦ quadLyapunov z.1)
      (fun z ↦ epsQuadDecay ((10 : ℝ) ^ (-10 : ℤ)) z.1) ex1InitState 0
      (feedbackControlMat ex1A ex1B ex1K 10 ex1InitState) :=
  isMPCFeasible_of_isADCLMISolution ex1ScaledWeights_isADCLMISolution ex1InitState 0 le_rfl le_rfl

end RepairedLMIFeasibility

end Papers.arxiv_2404_07870
