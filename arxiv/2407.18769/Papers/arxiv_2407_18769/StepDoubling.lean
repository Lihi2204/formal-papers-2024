module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhanhao Zhang, Steen Hørsholt, John Bagterp
   Jørgensen, "Numerical Discretization Methods for the Discounted Linear Quadratic Control
   Problem", arXiv:2407.18769v1, https://arxiv.org/abs/2407.18769. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18769.RungeKuttaDiscretization

/-!
# Step-Doubling Discretization Method and Exact Power-of-Two Equivalence

Formalization of the step-doubling discretization method (Section 3.2, Table 1, and Algorithm 2)
of Zhanhao Zhang, Steen Hørsholt, and John Bagterp Jørgensen, *Numerical Discretization Methods
for the Discounted Linear Quadratic Control Problem* (`arXiv:2407.18769v1`), proved under standard
Lean axioms:
1. Block-diagonal multiplier `barLambda`, quadrature weight concatenation `thetaO`, and scaled
   input concatenation `tildeBoc`, together with power and partial-sum block decompositions.
2. Six-matrix step-doubling iterate `StepDoublingIterate`, closed-form power-sum family
   `sdClosed`, doubling transformation `stepDoublingStep`, and matrix extraction `sdExtract`.
3. Exact step-doubling invariance (`stepDoublingStep_sdClosed`, `stepDoublingStep_iterate_one`)
   and exact equivalence (`alg2Discretize_eq_alg1Discretize`) between `j` step-doubling updates
   and `2 ^ j` fixed-time-step Runge–Kutta ODE updates.

## Main declarations

- `barLambda`, `thetaO`, `tildeBoc`, `barLambda_pow`, `sum_barLambda_pow`: block matrices for
  simultaneous `(A, A_v)` and `(B₁, B₂)` doubling.
- `StepDoublingIterate`, `sdClosed`, `sdClosed_one`, `stepDoublingStep`, `sdExtract`: step-doubling
  state, closed-form representation, single doubling step, and `(A, B_o, M, Q)` extraction.
- `stepDoublingStep_sdClosed`, `stepDoublingStep_iterate_one`: doubling invariance `N ↦ 2 * N` and
  `j`-step evaluation at `2 ^ j`.
- `alg2DiscretizeWithStages`, `alg2Discretize`,
  `alg2DiscretizeWithStages_eq_alg1DiscretizeWithStages`, `alg2Discretize_eq_alg1Discretize`:
  exact equality of step-doubling and fixed-step ODE methods at `N = 2 ^ j`.

## Source correspondence

- `tex/NumericalMethodsZHAZ.tex` (Section 3.2, lines 133–221):
  `barLambda`, `thetaO`, `tildeBoc`, `StepDoublingIterate`, `sdClosed`, `sdClosed_one`,
  `stepDoublingStep`, `sdExtract`, `stepDoublingStep_sdClosed`, `stepDoublingStep_iterate_one`,
  `sdExtract_sdClosed_eq_alg1Step_iter`, `alg2DiscretizeWithStages`, `alg2Discretize`,
  `alg2DiscretizeWithStages_eq_alg1DiscretizeWithStages`, `alg2Discretize_eq_alg1Discretize`.

## Formalization Notes

- `NumericalMethodsZHAZ.tex:170,192` writes `\tilde{M}(1) = I_{xu}` (of size
  `(n_x + n_u) × (n_x + n_u)`), whereas `\tilde{M}(N) = \sum_{i=0}^{N-1} (\Omega_m^i)'` at
  `N = 1`, Table `\ref{tab:Stepdoubling-numericalExpressions}` (`NumericalMethodsZHAZ.tex:150`),
  and `M(T_s) = E_2' \tilde{M}(N) \tilde{M}_c` (`NumericalMethodsZHAZ.tex:202`) all live on the
  three-block space `(ιx ⊕ ιu) × Fin 3` and require `\tilde{M}(1) = I_h = 1`; `sdClosed_one` uses
  `1` on `(ιx ⊕ ιu) × Fin 3`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2407_18769

section StepDoublingMethod

variable {s : ℕ} {ιx ιu ιz : Type*}

/-- Block-diagonal state-transition multiplier `Λ̄ = diag(Λ, Λ_v)`. -/
def barLambda (Λ Λv : Matrix ιx ιx ℝ) : Matrix (ιx ⊕ ιx) (ιx ⊕ ιx) ℝ :=
  Matrix.fromBlocks Λ 0 0 Λv

/-- Definitional unfolding of `barLambda`. -/
lemma barLambda_def (Λ Λv : Matrix ιx ιx ℝ) :
    barLambda Λ Λv = Matrix.fromBlocks Λ 0 0 Λv := by
  rfl

/-- Horizontal quadrature weight concatenation `Θ_o = [Θ₁, Θ₂]`. -/
def thetaO (Θ1 Θ2 : Matrix ιx ιx ℝ) : Matrix ιx (ιx ⊕ ιx) ℝ :=
  Matrix.fromCols Θ1 Θ2

/-- Definitional unfolding of `thetaO`. -/
lemma thetaO_def (Θ1 Θ2 : Matrix ιx ιx ℝ) :
    thetaO Θ1 Θ2 = Matrix.fromCols Θ1 Θ2 := by
  rfl

/-- Vertical scaled input concatenation `B̃_{oc} = [B̃_{1c}; B̃_{2c}]`. -/
def tildeBoc (B1 B2 : Matrix ιx ιu ℝ) : Matrix (ιx ⊕ ιx) ιu ℝ :=
  Matrix.fromRows B1 B2

/-- Definitional unfolding of `tildeBoc`. -/
lemma tildeBoc_def (B1 B2 : Matrix ιx ιu ℝ) :
    tildeBoc B1 B2 = Matrix.fromRows B1 B2 := by
  rfl

/-- Power law `(diag(Λ, Λ_v)) ^ r = diag(Λ ^ r, Λ_v ^ r)` for `barLambda`. -/
@[simp]
lemma barLambda_pow [Fintype ιx] [DecidableEq ιx] (Λ Λv : Matrix ιx ιx ℝ) (r : ℕ) :
    barLambda Λ Λv ^ r = Matrix.fromBlocks (Λ ^ r) 0 0 (Λv ^ r) := by
  induction r with
  | zero =>
    simp [Matrix.fromBlocks_one]
  | succ m ih =>
    rw [pow_succ, ih, barLambda_def, Matrix.fromBlocks_multiply]
    simp [pow_succ]

/-- Geometric partial-sum block decomposition of `barLambda`. -/
lemma sum_barLambda_pow [Fintype ιx] [DecidableEq ιx] (Λ Λv : Matrix ιx ιx ℝ) (N : ℕ) :
    (∑ r ∈ Finset.range N, barLambda Λ Λv ^ r) =
      Matrix.fromBlocks (∑ r ∈ Finset.range N, Λ ^ r) 0 0 (∑ r ∈ Finset.range N, Λv ^ r) := by
  induction N with
  | zero =>
    simp [Matrix.fromBlocks_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, barLambda_pow, Matrix.fromBlocks_add,
      Finset.sum_range_succ, Finset.sum_range_succ, add_zero]

/-- Six-matrix iterate `(Ã, B̃o, H̃_m, H̃_q, M̃, Q̃)` of the step-doubling algorithm. -/
@[ext]
structure StepDoublingIterate (ιx ιu : Type*) where
  /-- Augmented block-diagonal transition power `Ã`. -/
  tildeA : Matrix (ιx ⊕ ιx) (ιx ⊕ ιx) ℝ
  /-- Augmented input geometric sum `B̃o`. -/
  tildeBo : Matrix (ιx ⊕ ιx) (ιx ⊕ ιx) ℝ
  /-- Full-rate three-block transition power `H̃_m`. -/
  tildeHm : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ
  /-- Half-rate three-block transition power `H̃_q`. -/
  tildeHq : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ
  /-- Transposed full-rate geometric sum `M̃`. -/
  tildeM : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ
  /-- Discounted quadratic Gramian sum `Q̃`. -/
  tildeQ : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ

/-- Closed-form six-matrix step-doubling tuple `(Ã(N), B̃o(N), H̃_m(N), H̃_q(N), M̃(N), Q̃(N))`
at step count `N : ℕ`. -/
def sdClosed [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (barΛ : Matrix (ιx ⊕ ιx) (ιx ⊕ ιx) ℝ)
    (Ωm Ωq tildeQc : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) (N : ℕ) :
    StepDoublingIterate ιx ιu where
  tildeA := barΛ ^ N
  tildeBo := ∑ i ∈ Finset.range N, barΛ ^ i
  tildeHm := Ωm ^ N
  tildeHq := Ωq ^ N
  tildeM := ∑ i ∈ Finset.range N, (Ωm ^ i)ᵀ
  tildeQ := ∑ i ∈ Finset.range N, (Ωq ^ i)ᵀ * tildeQc * (Ωq ^ i)

/-- Definitional unfolding of `sdClosed`. -/
lemma sdClosed_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (barΛ : Matrix (ιx ⊕ ιx) (ιx ⊕ ιx) ℝ)
    (Ωm Ωq tildeQc : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) (N : ℕ) :
    sdClosed barΛ Ωm Ωq tildeQc N =
      ⟨barΛ ^ N, ∑ i ∈ Finset.range N, barΛ ^ i, Ωm ^ N, Ωq ^ N,
        ∑ i ∈ Finset.range N, (Ωm ^ i)ᵀ,
        ∑ i ∈ Finset.range N, (Ωq ^ i)ᵀ * tildeQc * (Ωq ^ i)⟩ := by
  rfl

/-- Evaluation of `sdClosed` at `N = 1`, giving the step-doubling initial tuple
`(Λ̄, 1, Ω_m, Ω_q, 1, Q̃_c)` with the three-block identity `1` in the `tildeM` slot. -/
@[simp]
theorem sdClosed_one [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (barΛ : Matrix (ιx ⊕ ιx) (ιx ⊕ ιx) ℝ)
    (Ωm Ωq tildeQc : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) :
    sdClosed barΛ Ωm Ωq tildeQc 1 = ⟨barΛ, 1, Ωm, Ωq, 1, tildeQc⟩ := by
  ext <;> simp [sdClosed_def]

/-- Single step-doubling transformation mapping the six-matrix iterate at horizon `m` to horizon
`2 * m`. -/
def stepDoublingStep [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (st : StepDoublingIterate ιx ιu) : StepDoublingIterate ιx ιu where
  tildeA := st.tildeA * st.tildeA
  tildeBo := st.tildeBo * (1 + st.tildeA)
  tildeHm := st.tildeHm * st.tildeHm
  tildeHq := st.tildeHq * st.tildeHq
  tildeM := st.tildeM * (1 + (st.tildeHm)ᵀ)
  tildeQ := st.tildeQ + (st.tildeHq)ᵀ * st.tildeQ * st.tildeHq

/-- Definitional unfolding of `stepDoublingStep`. -/
lemma stepDoublingStep_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (st : StepDoublingIterate ιx ιu) :
    stepDoublingStep st =
      ⟨st.tildeA * st.tildeA, st.tildeBo * (1 + st.tildeA),
        st.tildeHm * st.tildeHm, st.tildeHq * st.tildeHq,
        st.tildeM * (1 + (st.tildeHm)ᵀ),
        st.tildeQ + (st.tildeHq)ᵀ * st.tildeQ * st.tildeHq⟩ := by
  rfl

/-- Exact step-doubling identity: `stepDoublingStep` carries `sdClosed ... N` to
`sdClosed ... (2 * N)` for every `N : ℕ`. -/
theorem stepDoublingStep_sdClosed [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (barΛ : Matrix (ιx ⊕ ιx) (ιx ⊕ ιx) ℝ)
    (Ωm Ωq tildeQc : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) (N : ℕ) :
    stepDoublingStep (sdClosed barΛ Ωm Ωq tildeQc N) =
      sdClosed barΛ Ωm Ωq tildeQc (2 * N) := by
  ext : 1
  · simp only [stepDoublingStep_def, sdClosed_def, ← pow_add, two_mul]
  · rw [stepDoublingStep_def, sdClosed_def, sdClosed_def]
    dsimp only
    rw [Matrix.mul_add, Matrix.mul_one, Finset.sum_mul, two_mul, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pow_add, add_comm]
  · simp only [stepDoublingStep_def, sdClosed_def, ← pow_add, two_mul]
  · simp only [stepDoublingStep_def, sdClosed_def, ← pow_add, two_mul]
  · rw [stepDoublingStep_def, sdClosed_def, sdClosed_def]
    dsimp only
    rw [Matrix.mul_add, Matrix.mul_one, Finset.sum_mul, two_mul, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.transpose_mul, ← pow_add]
  · rw [stepDoublingStep_def, sdClosed_def, sdClosed_def]
    dsimp only
    rw [Matrix.mul_sum, Finset.sum_mul, two_mul, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hL : (Ωq ^ N)ᵀ * (Ωq ^ i)ᵀ = (Ωq ^ (N + i))ᵀ := by
      rw [← Matrix.transpose_mul, ← pow_add, add_comm]
    have hR : Ωq ^ i * Ωq ^ N = Ωq ^ (N + i) := by
      rw [← pow_add, add_comm]
    calc
      (Ωq ^ N)ᵀ * ((Ωq ^ i)ᵀ * tildeQc * Ωq ^ i) * Ωq ^ N
          = ((Ωq ^ N)ᵀ * (Ωq ^ i)ᵀ) * tildeQc * (Ωq ^ i * Ωq ^ N) := by
            simp only [Matrix.mul_assoc]
      _ = (Ωq ^ (N + i))ᵀ * tildeQc * Ωq ^ (N + i) := by rw [hL, hR]

/-- Iterating `stepDoublingStep` `j` times from `sdClosed ... 1` yields `sdClosed ... (2 ^ j)`. -/
theorem stepDoublingStep_iterate_one [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    (barΛ : Matrix (ιx ⊕ ιx) (ιx ⊕ ιx) ℝ)
    (Ωm Ωq tildeQc : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) (j : ℕ) :
    (stepDoublingStep^[j]) (sdClosed barΛ Ωm Ωq tildeQc 1) =
      sdClosed barΛ Ωm Ωq tildeQc (2 ^ j) := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, stepDoublingStep_sdClosed, pow_succ']

/-- Extraction map recovering `(A, B_o, M, Q)` from a `StepDoublingIterate` tuple. -/
def sdExtract [Fintype ιx] [Fintype ιu] [DecidableEq ιx] [DecidableEq ιu]
    (Θ1 Θ2 : Matrix ιx ιx ℝ) (tildeB1c tildeB2c : Matrix ιx ιu ℝ)
    (tildeMc : Matrix ((ιx ⊕ ιu) × Fin 3) ιz ℝ) (st : StepDoublingIterate ιx ιu) :
    Matrix ιx ιx ℝ × Matrix ιx ιu ℝ ×
      Matrix (ιx ⊕ ιu) ιz ℝ × Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  (st.tildeA.toBlocks₁₁,
    thetaO Θ1 Θ2 * st.tildeBo * tildeBoc tildeB1c tildeB2c,
    (tdE2 (ιx ⊕ ιu))ᵀ * st.tildeM * tildeMc,
    (tdE2 (ιx ⊕ ιu))ᵀ * st.tildeQ * tdE2 (ιx ⊕ ιu))

/-- Definitional unfolding of `sdExtract`. -/
lemma sdExtract_def [Fintype ιx] [Fintype ιu] [DecidableEq ιx] [DecidableEq ιu]
    (Θ1 Θ2 : Matrix ιx ιx ℝ) (tildeB1c tildeB2c : Matrix ιx ιu ℝ)
    (tildeMc : Matrix ((ιx ⊕ ιu) × Fin 3) ιz ℝ) (st : StepDoublingIterate ιx ιu) :
    sdExtract Θ1 Θ2 tildeB1c tildeB2c tildeMc st =
      (st.tildeA.toBlocks₁₁,
        thetaO Θ1 Θ2 * st.tildeBo * tildeBoc tildeB1c tildeB2c,
        (tdE2 (ιx ⊕ ιu))ᵀ * st.tildeM * tildeMc,
        (tdE2 (ιx ⊕ ιu))ᵀ * st.tildeQ * tdE2 (ιx ⊕ ιu)) := by
  rfl

/-- Extracting `(A, B_o, M, Q)` from `sdClosed` at step count `N` yields the exact `N`-step
iterate of `alg1Step` from `alg1Init`. -/
theorem sdExtract_sdClosed_eq_alg1Step_iter [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [DecidableEq ιu] (Λ Λv Θ1 Θ2 : Matrix ιx ιx ℝ)
    (Ωq Ωm : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ)
    (tildeB1c tildeB2c : Matrix ιx ιu ℝ)
    (tildeMc : Matrix ((ιx ⊕ ιu) × Fin 3) ιz ℝ)
    (tildeQc : Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) (N : ℕ) :
    let yN :=
      (alg1Step Λ Λv Θ1 Θ2 Ωq Ωm tildeB1c tildeB2c tildeMc tildeQc)^[N] alg1Init
    sdExtract Θ1 Θ2 tildeB1c tildeB2c tildeMc (sdClosed (barLambda Λ Λv) Ωm Ωq tildeQc N) =
      (yN.matA, yN.matB1 + yN.matB2, yN.matM, yN.matQ) := by
  intro yN
  have hyN := alg1_iter_closed_form Λ Λv Θ1 Θ2 Ωq Ωm tildeB1c tildeB2c tildeMc tildeQc N
  dsimp only [yN]
  rw [hyN, sdExtract_def, sdClosed_def, sum_barLambda_pow]
  simp [thetaO_def, tildeBoc_def, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]

/-- Step-doubling discretization output `(A, B_o, M, Q)` after `j` doubling steps (`N = 2 ^ j`,
`δt = Ts / 2 ^ j`) given arbitrary stage-coefficient families. -/
noncomputable def alg2DiscretizeWithStages [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [DecidableEq ιu] [Fintype ιz] (T : ButcherTableau s)
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ Ts : ℝ) (j : ℕ)
    (Λ_stages Λv_stages : Fin s → Matrix ιx ιx ℝ)
    (Ωm_stages Ωq_stages : Fin s → Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) :
    Matrix ιx ιx ℝ × Matrix ιx ιu ℝ ×
      Matrix (ιx ⊕ ιu) ιz ℝ × Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  let N : ℕ := 2 ^ j
  let δt : ℝ := Ts / (N : ℝ)
  let Λ := rkLambda T Ac δt Λ_stages
  let Λv := rkLambda T (V * Ac) δt Λv_stages
  let Θ1 := rkTheta T Λ_stages
  let Θ2 := rkTheta T Λv_stages
  let Ωm := rkLambda T (tdHcm Ac V B1c B2c μ) δt Ωm_stages
  let Ωq := rkLambda T (tdHcq Ac V B1c B2c μ) δt Ωq_stages
  let tildeB1c := rkTildeB1c δt B1c
  let tildeB2c := rkTildeB2c δt V B1c B2c
  let tildeMc := rkTildeMc T δt Ωm_stages (tdBarMc Cc Do Qc)
  let tildeQc := rkTildeQc T δt Ωq_stages (tdBarQc Cc Do Qc)
  let st := (stepDoublingStep^[j]) (sdClosed (barLambda Λ Λv) Ωm Ωq tildeQc 1)
  sdExtract Θ1 Θ2 tildeB1c tildeB2c tildeMc st

/-- Definitional unfolding of `alg2DiscretizeWithStages`. -/
lemma alg2DiscretizeWithStages_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz] (T : ButcherTableau s)
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ Ts : ℝ) (j : ℕ)
    (Λ_stages Λv_stages : Fin s → Matrix ιx ιx ℝ)
    (Ωm_stages Ωq_stages : Fin s → Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) :
    alg2DiscretizeWithStages T Ac V B1c B2c Cc Do Qc μ Ts j
        Λ_stages Λv_stages Ωm_stages Ωq_stages =
      let N : ℕ := 2 ^ j
      let δt : ℝ := Ts / (N : ℝ)
      let Λ := rkLambda T Ac δt Λ_stages
      let Λv := rkLambda T (V * Ac) δt Λv_stages
      let Θ1 := rkTheta T Λ_stages
      let Θ2 := rkTheta T Λv_stages
      let Ωm := rkLambda T (tdHcm Ac V B1c B2c μ) δt Ωm_stages
      let Ωq := rkLambda T (tdHcq Ac V B1c B2c μ) δt Ωq_stages
      let tildeB1c := rkTildeB1c δt B1c
      let tildeB2c := rkTildeB2c δt V B1c B2c
      let tildeMc := rkTildeMc T δt Ωm_stages (tdBarMc Cc Do Qc)
      let tildeQc := rkTildeQc T δt Ωq_stages (tdBarQc Cc Do Qc)
      sdExtract Θ1 Θ2 tildeB1c tildeB2c tildeMc
        ((stepDoublingStep^[j]) (sdClosed (barLambda Λ Λv) Ωm Ωq tildeQc 1)) := by
  rfl

/-- Step-doubling discretization output `(A, B_o, M, Q)` after `j` doubling iterations
(`N = 2 ^ j`, `δt = Ts / 2 ^ j`) using `rkExplicitLinearStages`. -/
noncomputable def alg2Discretize [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz] (T : ButcherTableau s)
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ Ts : ℝ) (j : ℕ) :
    Matrix ιx ιx ℝ × Matrix ιx ιu ℝ ×
      Matrix (ιx ⊕ ιu) ιz ℝ × Matrix (ιx ⊕ ιu) (ιx ⊕ ιu) ℝ :=
  let δt := Ts / ((2 ^ j : ℕ) : ℝ)
  alg2DiscretizeWithStages T Ac V B1c B2c Cc Do Qc μ Ts j
    (rkExplicitLinearStages T Ac δt)
    (rkExplicitLinearStages T (V * Ac) δt)
    (rkExplicitLinearStages T (tdHcm Ac V B1c B2c μ) δt)
    (rkExplicitLinearStages T (tdHcq Ac V B1c B2c μ) δt)

/-- Definitional unfolding of `alg2Discretize`. -/
lemma alg2Discretize_def [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιz] (T : ButcherTableau s)
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ Ts : ℝ) (j : ℕ) :
    alg2Discretize T Ac V B1c B2c Cc Do Qc μ Ts j =
      let δt := Ts / ((2 ^ j : ℕ) : ℝ)
      alg2DiscretizeWithStages T Ac V B1c B2c Cc Do Qc μ Ts j
        (rkExplicitLinearStages T Ac δt)
        (rkExplicitLinearStages T (V * Ac) δt)
        (rkExplicitLinearStages T (tdHcm Ac V B1c B2c μ) δt)
        (rkExplicitLinearStages T (tdHcq Ac V B1c B2c μ) δt) := by
  rfl

/-- For every Butcher tableau `T` and arbitrary stage-coefficient families, `j` step-doubling
updates produce the exact same `(A, B_o, M, Q)` matrices as `2 ^ j` fixed-step ODE updates. -/
theorem alg2DiscretizeWithStages_eq_alg1DiscretizeWithStages [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [DecidableEq ιu] [Fintype ιz] (T : ButcherTableau s)
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ Ts : ℝ) (j : ℕ)
    (Λ_stages Λv_stages : Fin s → Matrix ιx ιx ℝ)
    (Ωm_stages Ωq_stages : Fin s → Matrix ((ιx ⊕ ιu) × Fin 3) ((ιx ⊕ ιu) × Fin 3) ℝ) :
    alg2DiscretizeWithStages T Ac V B1c B2c Cc Do Qc μ Ts j
        Λ_stages Λv_stages Ωm_stages Ωq_stages =
      alg1DiscretizeWithStages T Ac V B1c B2c Cc Do Qc μ Ts (2 ^ j)
        Λ_stages Λv_stages Ωm_stages Ωq_stages := by
  rw [alg2DiscretizeWithStages_def, alg1DiscretizeWithStages_def]
  dsimp only
  rw [stepDoublingStep_iterate_one, sdExtract_sdClosed_eq_alg1Step_iter]

/-- Exact step-doubling equivalence: for every `j : ℕ`, `j` iterations of the step-doubling
algorithm produce the exact same `(A, B_o, M, Q)` discretization matrices as `2 ^ j` fixed-step
Runge–Kutta updates. -/
theorem alg2Discretize_eq_alg1Discretize [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    [DecidableEq ιu] [Fintype ιz] (T : ButcherTableau s)
    (Ac V : Matrix ιx ιx ℝ) (B1c B2c : Matrix ιx ιu ℝ)
    (Cc : Matrix ιz ιx ℝ) (Do : Matrix ιz ιu ℝ) (Qc : Matrix ιz ιz ℝ) (μ Ts : ℝ) (j : ℕ) :
    alg2Discretize T Ac V B1c B2c Cc Do Qc μ Ts j =
      alg1Discretize T Ac V B1c B2c Cc Do Qc μ Ts (2 ^ j) := by
  rw [alg2Discretize_def, alg1Discretize_def]
  exact alg2DiscretizeWithStages_eq_alg1DiscretizeWithStages
    T Ac V B1c B2c Cc Do Qc μ Ts j _ _ _ _

end StepDoublingMethod

end Papers.arxiv_2407_18769
