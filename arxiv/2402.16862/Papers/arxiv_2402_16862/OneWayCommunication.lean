module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Apurva Dhingra, Ankur A. Kulkarni,
"Revisiting Common Randomness, No-signaling and Information Structure in Decentralized Control",
arXiv:2402.16862 (v1), https://arxiv.org/abs/2402.16862v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2402_16862/README.md.
-/

public import Papers.arxiv_2402_16862.ActiveCommonRandomness

/-!
# No-Signaling Strategy via Passive Common Randomness and One-Way Communication

This module formalizes Section 4.2 ("Strategy within $\mathscr{NS}$ with one-way communication")
and the connecting posterior discussion in Section 5
(`Active_CR_SCL_Version2.tex:333-334`) of Dhingra and Kulkarni, *Revisiting Common Randomness,
No-signaling and Information Structure in Decentralized Control* (`arXiv:2402.16862v1`), proved
under standard Lean axioms.

Using uniform passive common randomness $W \in \{1, 2, 3\}$ (`oneWayUniformCR` on `Fin 3`) coupled
with one-way communication of $(A, X)$ from the first agent to the second agent when $W = 3$, the
agents construct `oneWayProtocolStrategy`. Despite direct communication and explicit dependence of
$Y$ on $(A, B, X)$, `oneWayProtocolStrategy` reproduces `binaryCounterexampleStrategy` (and hence
is statistically indistinguishable from the active common randomness protocol of Section 4.1.1),
lies in $\mathscr{NS} \setminus \mathscr{L}$, and satisfies the posterior invariance equations
$P(A \mid B, Y) = P(A \mid B)$ and $P(B \mid A, X) = P(B \mid A)$ unconditionally under any
strictly positive observation prior.

## Main declarations
- `Papers.arxiv_2402_16862.oneWayUniformCR`,
  `Papers.arxiv_2402_16862.isPassiveCommonRandomness_oneWayUniformCR`,
  `Papers.arxiv_2402_16862.oneWayKernelX`,
  `Papers.arxiv_2402_16862.oneWayKernelY`,
  `Papers.arxiv_2402_16862.oneWayCondStrategy`,
  `Papers.arxiv_2402_16862.oneWayProtocolStrategy`.
- `Papers.arxiv_2402_16862.oneWayProtocolStrategy_eq_binaryCounterexampleStrategy`,
  `Papers.arxiv_2402_16862.activeCRStrategy_counterexample_eq_oneWayProtocolStrategy`,
  `Papers.arxiv_2402_16862.isNoSignalingStrategy_oneWayProtocolStrategy`,
  `Papers.arxiv_2402_16862.not_isLocalStrategy_oneWayProtocolStrategy`,
  `Papers.arxiv_2402_16862.isPosteriorInvariant_oneWayProtocolStrategy`,
  `Papers.arxiv_2402_16862.posterior_oneWayProtocolStrategy_eq`.

## Source correspondence
In `Section3n4_version2.tex` (Section 4.2, lines 349–435),
`section4_proof2.tex` (Table 1, lines 117–149), and
`Active_CR_SCL_Version2.tex` (Section 5, lines 333–334) of
`arXiv:2402.16862v1`:
- Section 4.2: `oneWayUniformCR`,
  `isPassiveCommonRandomness_oneWayUniformCR`, `oneWayKernelX`, `isLocalActionDist_oneWayKernelX`,
  `oneWayKernelY`, `oneWayKernelY_nonneg`, `sum_oneWayKernelY_eq_one`,
  `oneWayKernelY_two_ne_of_obsA`, `oneWayKernelY_two_ne_of_actX`, `oneWayCondStrategy`,
  `oneWayCondStrategy_zero`, `oneWayCondStrategy_one`, `oneWayCondStrategy_two_of_mul_eq_zero`,
  `oneWayCondStrategy_two_one_one`, `oneWayCondStrategy_two`, `oneWayProtocolStrategy`,
  `oneWayProtocolStrategy_eq_binaryCounterexampleStrategy`,
  `activeCRStrategy_counterexample_eq_oneWayProtocolStrategy`,
  `isNoSignalingStrategy_oneWayProtocolStrategy`,
  `not_isLocalStrategy_oneWayProtocolStrategy`.
- Section 5 posterior discussion (`Active_CR_SCL_Version2.tex:333-334`):
  `isPosteriorInvariant_oneWayProtocolStrategy`, `posterior_oneWayProtocolStrategy_eq`.

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_16862

open scoped BigOperators

variable {A B : Type*}

/-- Uniform passive common randomness distribution on `Fin 3` (representing $W \in \{1, 2, 3\}$). -/
def oneWayUniformCR (_w : Fin 3) : ℝ := 1 / 3

/-- Definitional unfolding of `oneWayUniformCR`. -/
lemma oneWayUniformCR_def : oneWayUniformCR = fun (_ : Fin 3) ↦ (1 / 3 : ℝ) := by rfl

/-- Pointwise evaluation of `oneWayUniformCR`. -/
@[simp, grind =]
theorem oneWayUniformCR_apply (w : Fin 3) : oneWayUniformCR w = 1 / 3 := by rfl

/-- Every probability assigned by `oneWayUniformCR` is nonnegative. -/
theorem oneWayUniformCR_nonneg (w : Fin 3) : 0 ≤ oneWayUniformCR w := by
  norm_num

/-- `oneWayUniformCR` sums to `1` over `Fin 3`. -/
theorem sum_oneWayUniformCR_eq_one : ∑ w : Fin 3, oneWayUniformCR w = 1 := by
  simp

/-- Coupling `oneWayUniformCR` independently with any observation prior `pAB` defines passive
common randomness. -/
theorem isPassiveCommonRandomness_oneWayUniformCR [Fintype A] [Fintype B]
    {pAB : A → B → ℝ} (hpAB : IsObservationPrior pAB) :
    IsPassiveCommonRandomness (fun w a b ↦ oneWayUniformCR w * pAB a b) := by
  refine isPassiveCommonRandomness_iff.mpr fun w a b ↦ ?_
  have hL : (∑ a' : A, ∑ b' : B, oneWayUniformCR w * pAB a' b') = oneWayUniformCR w := by
    simp_rw [← Finset.mul_sum]
    rw [hpAB.sum_eq_one, mul_one]
  have hR : (∑ w' : Fin 3, oneWayUniformCR w' * pAB a b) = pAB a b := by
    rw [← Finset.sum_mul, sum_oneWayUniformCR_eq_one, one_mul]
  rw [hL, hR]

/-- First agent's action distribution $P(X = x \mid A = a, W = w)$ in the one-way communication
protocol on $W = \mathrm{Fin}\,3$:
- `w = 0`: `X = A + 1`;
- `w = 1`: `X = A`;
- `w = 2`: `X` uniform on `Fin 2` (`1 / 2`), independent of `A`. -/
def oneWayKernelX (a : Fin 2) (w : Fin 3) (x : Fin 2) : ℝ :=
  if w = 0 then (if x = a + 1 then 1 else 0)
  else if w = 1 then (if x = a then 1 else 0)
  else 1 / 2

/-- Definitional unfolding of `oneWayKernelX`. -/
lemma oneWayKernelX_def :
    oneWayKernelX = fun a w x ↦
      if w = 0 then (if x = a + 1 then (1 : ℝ) else 0)
      else if w = 1 then (if x = a then 1 else 0)
      else 1 / 2 := by rfl

/-- Pointwise evaluation of `oneWayKernelX`. -/
@[simp, grind =]
theorem oneWayKernelX_apply (a : Fin 2) (w : Fin 3) (x : Fin 2) :
    oneWayKernelX a w x =
      if w = 0 then (if x = a + 1 then 1 else 0)
      else if w = 1 then (if x = a then 1 else 0)
      else 1 / 2 := by rfl

/-- For every `w : Fin 3`, `oneWayKernelX · w ·` is a valid local action distribution. -/
theorem isLocalActionDist_oneWayKernelX (w : Fin 3) :
    IsLocalActionDist (fun a x ↦ oneWayKernelX a w x) := by
  refine isLocalActionDist_iff.mpr ⟨fun a x ↦ ?_, fun a ↦ ?_⟩
  · fin_cases w <;> fin_cases a <;> fin_cases x <;> simp
  · fin_cases w <;> fin_cases a <;> simp

/-- Second agent's action distribution $P(Y = y \mid A = a, B = b, X = x, W = w)$ in the
one-way communication protocol:
- `w = 0`: `Y = B`;
- `w = 1`: `Y = 0`;
- `w = 2`: `Y = X + A * B` (using `(A, X)` communicated by the first agent together with `B`). -/
def oneWayKernelY (a b x : Fin 2) (w : Fin 3) (y : Fin 2) : ℝ :=
  if w = 0 then (if y = b then 1 else 0)
  else if w = 1 then (if y = 0 then 1 else 0)
  else (if y = x + a * b then 1 else 0)

/-- Definitional unfolding of `oneWayKernelY`. -/
lemma oneWayKernelY_def :
    oneWayKernelY = fun a b x w y ↦
      if w = 0 then (if y = b then (1 : ℝ) else 0)
      else if w = 1 then (if y = 0 then 1 else 0)
      else (if y = x + a * b then 1 else 0) := by rfl

/-- Pointwise evaluation of `oneWayKernelY`. -/
@[simp, grind =]
theorem oneWayKernelY_apply (a b x : Fin 2) (w : Fin 3) (y : Fin 2) :
    oneWayKernelY a b x w y =
      if w = 0 then (if y = b then 1 else 0)
      else if w = 1 then (if y = 0 then 1 else 0)
      else (if y = x + a * b then 1 else 0) := by rfl

/-- All entries of `oneWayKernelY` are nonnegative. -/
theorem oneWayKernelY_nonneg (a b x : Fin 2) (w : Fin 3) (y : Fin 2) :
    0 ≤ oneWayKernelY a b x w y := by
  fin_cases w <;> fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp

/-- For all `a, b, x, w`, `oneWayKernelY a b x w` sums to `1` over `y : Fin 2`. -/
theorem sum_oneWayKernelY_eq_one (a b x : Fin 2) (w : Fin 3) :
    ∑ y : Fin 2, oneWayKernelY a b x w y = 1 := by
  fin_cases w <;> fin_cases a <;> fin_cases b <;> fin_cases x <;> simp

/-- When `w = 2`, `oneWayKernelY` genuinely depends on the first agent's observation `a`. -/
theorem oneWayKernelY_two_ne_of_obsA :
    oneWayKernelY 1 1 0 2 1 ≠ oneWayKernelY 0 1 0 2 1 := by
  simp

/-- When `w = 2`, `oneWayKernelY` genuinely depends on the first agent's action `x`. -/
theorem oneWayKernelY_two_ne_of_actX :
    oneWayKernelY 0 0 1 2 1 ≠ oneWayKernelY 0 0 0 2 1 := by
  simp

/-- Conditional strategy $P(x, y \mid a, b, w)$ induced by the one-way communication protocol for
each realization `w : Fin 3`. -/
def oneWayCondStrategy (w : Fin 3) : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  fun a b x y ↦ oneWayKernelX a w x * oneWayKernelY a b x w y

/-- Definitional unfolding of `oneWayCondStrategy`. -/
lemma oneWayCondStrategy_def (w : Fin 3) :
    oneWayCondStrategy w = fun a b x y ↦ oneWayKernelX a w x * oneWayKernelY a b x w y := by rfl

/-- Pointwise evaluation of `oneWayCondStrategy`. -/
@[simp, grind =]
theorem oneWayCondStrategy_apply (w : Fin 3) (a b x y : Fin 2) :
    oneWayCondStrategy w a b x y = oneWayKernelX a w x * oneWayKernelY a b x w y := by rfl

/-- At `w = 0`, `oneWayCondStrategy 0` equals `counterexampleActiveSlice 0`. -/
theorem oneWayCondStrategy_zero :
    oneWayCondStrategy 0 = counterexampleActiveSlice 0 := by
  funext a b x y
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp

/-- At `w = 0`, `oneWayCondStrategy 0` equals `localVertex 1 1 1 0`. -/
theorem oneWayCondStrategy_zero_eq_localVertex :
    oneWayCondStrategy 0 = localVertex 1 1 1 0 :=
  oneWayCondStrategy_zero.trans counterexampleActiveSlice_zero

/-- At `w = 1`, `oneWayCondStrategy 1` equals `counterexampleActiveSlice 1`. -/
theorem oneWayCondStrategy_one :
    oneWayCondStrategy 1 = counterexampleActiveSlice 1 := by
  funext a b x y
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp

/-- At `w = 1`, `oneWayCondStrategy 1` equals `localVertex 1 0 0 0`. -/
theorem oneWayCondStrategy_one_eq_localVertex :
    oneWayCondStrategy 1 = localVertex 1 0 0 0 :=
  oneWayCondStrategy_one.trans counterexampleActiveSlice_one

/-- At `w = 2`, whenever `a * b = 0`, `oneWayCondStrategy 2 a b x y` equals `1 / 2` on the
diagonal `x = y` and `0` off the diagonal. -/
theorem oneWayCondStrategy_two_of_mul_eq_zero {a b : Fin 2} (hab : a * b = 0) (x y : Fin 2) :
    oneWayCondStrategy 2 a b x y = if x = y then 1 / 2 else 0 := by
  fin_cases a <;> fin_cases b
  · fin_cases x <;> fin_cases y <;> simp
  · fin_cases x <;> fin_cases y <;> simp
  · fin_cases x <;> fin_cases y <;> simp
  · simp at hab

/-- At `(a, b) = (1, 1)` and `w = 2`, `oneWayCondStrategy 2 1 1 x y` equals `1 / 2` when `x ≠ y`
and `0` when `x = y`. -/
theorem oneWayCondStrategy_two_one_one (x y : Fin 2) :
    oneWayCondStrategy 2 1 1 x y = if x ≠ y then 1 / 2 else 0 := by
  fin_cases x <;> fin_cases y <;> simp

/-- At `w = 2`, `oneWayCondStrategy 2` equals the Popescu–Rohrlich vertex `nonLocalVertex 0 0 0`. -/
theorem oneWayCondStrategy_two :
    oneWayCondStrategy 2 = nonLocalVertex 0 0 0 := by
  funext a b x y
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp

/-- Overall bipartite strategy induced by the one-way communication protocol with passive common
randomness `oneWayUniformCR`. -/
def oneWayProtocolStrategy : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  fun a b x y ↦ ∑ w : Fin 3, oneWayUniformCR w * oneWayCondStrategy w a b x y

/-- Definitional unfolding of `oneWayProtocolStrategy`. -/
lemma oneWayProtocolStrategy_def :
    oneWayProtocolStrategy =
      fun a b x y ↦ ∑ w : Fin 3, oneWayUniformCR w * oneWayCondStrategy w a b x y := by rfl

/-- Pointwise evaluation of `oneWayProtocolStrategy`. -/
@[simp, grind =]
theorem oneWayProtocolStrategy_apply (a b x y : Fin 2) :
    oneWayProtocolStrategy a b x y =
      ∑ w : Fin 3, oneWayUniformCR w * oneWayCondStrategy w a b x y := by rfl

/-- The one-way communication protocol strategy equals `binaryCounterexampleStrategy`. -/
theorem oneWayProtocolStrategy_eq_binaryCounterexampleStrategy :
    oneWayProtocolStrategy = binaryCounterexampleStrategy := by
  rw [binaryCounterexampleStrategy_eq_vertex_combination]
  funext a b x y
  simp only [oneWayProtocolStrategy_apply, Fin.sum_univ_three, oneWayUniformCR_apply,
    Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [oneWayCondStrategy_zero_eq_localVertex, oneWayCondStrategy_one_eq_localVertex,
    oneWayCondStrategy_two]

/-- The active common randomness realization and the passive-CR + one-way communication protocol
produce the exact same conditional distribution (`BipartiteStrategy`). -/
theorem activeCRStrategy_counterexample_eq_oneWayProtocolStrategy :
    activeCRStrategy counterexampleActiveCRKernel counterexampleActiveKernelX
      counterexampleActiveKernelY = oneWayProtocolStrategy :=
  activeCRStrategy_counterexample_eq_binaryCounterexampleStrategy.trans
    oneWayProtocolStrategy_eq_binaryCounterexampleStrategy.symm

/-- Despite using one-way direct communication, `oneWayProtocolStrategy` satisfies the no-signaling
conditions. -/
theorem isNoSignalingStrategy_oneWayProtocolStrategy :
    IsNoSignalingStrategy oneWayProtocolStrategy := by
  rw [oneWayProtocolStrategy_eq_binaryCounterexampleStrategy]
  exact isNoSignalingStrategy_binaryCounterexampleStrategy

/-- `oneWayProtocolStrategy` cannot be realized without active common randomness or direct
communication (it is not a local strategy). -/
theorem not_isLocalStrategy_oneWayProtocolStrategy :
    ¬ IsLocalStrategy oneWayProtocolStrategy := by
  rw [oneWayProtocolStrategy_eq_binaryCounterexampleStrategy]
  exact not_isLocalStrategy_binaryCounterexampleStrategy

/-- Even though `oneWayKernelY` constructs $Y$ using $(A, B, X)$, the induced strategy
`oneWayProtocolStrategy` is posterior-invariant (`IsPosteriorInvariant`) under any strictly
positive observation prior `pAB`. -/
theorem isPosteriorInvariant_oneWayProtocolStrategy
    {pAB : Fin 2 → Fin 2 → ℝ} (hpAB : IsStrictlyPositivePrior pAB) :
    IsPosteriorInvariant pAB oneWayProtocolStrategy :=
  isNoSignalingStrategy_oneWayProtocolStrategy.isPosteriorInvariant hpAB

/-- Under any strictly positive observation prior `pAB`, `oneWayProtocolStrategy` has strictly
positive action marginals, so the posterior equations
$P(A = a \mid B = b, Y = y) = P(A = a \mid B = b)$ and
$P(B = b \mid A = a, X = x) = P(B = b \mid A = a)$ hold unconditionally for all
$a, b, x, y \in \mathrm{Fin}\,2$. -/
theorem posterior_oneWayProtocolStrategy_eq
    {pAB : Fin 2 → Fin 2 → ℝ} (hpAB : IsStrictlyPositivePrior pAB) :
    (∀ a b y : Fin 2, posteriorAGivenBY pAB oneWayProtocolStrategy a b y = priorAGivenB pAB a b) ∧
      (∀ a b x : Fin 2,
        posteriorBGivenAX pAB oneWayProtocolStrategy b a x = priorBGivenA pAB b a) := by
  rw [oneWayProtocolStrategy_eq_binaryCounterexampleStrategy]
  exact (isNoSignalingStrategy_iff_posterior_eq_of_marginal_pos hpAB
    isBipartiteStrategy_binaryCounterexampleStrategy
    (fun a b x ↦ by rw [marginalX_binaryCounterexampleStrategy]; norm_num)
    marginalY_binaryCounterexampleStrategy_pos).mp
    isNoSignalingStrategy_binaryCounterexampleStrategy

end Papers.arxiv_2402_16862
