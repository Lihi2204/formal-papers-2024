module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Manh Hong Duong,
   Christian Hilbe, "Adaptive dynamics of direct reciprocity with N rounds of memory",
   arXiv:2411.09535 (v1), https://arxiv.org/abs/2411.09535v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09535.Defs
public import Papers.arxiv_2411_09535.Mem1AntisymmDynamics
public import Papers.arxiv_2411_09535.ModelAndMarkov
public import Papers.arxiv_2411_09535.PerturbationDynamics
public import Papers.arxiv_2411_09535.ReactiveAndMem1Appendix
public import Papers.arxiv_2411_09535.Z2SymmetryDynamics
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Counting-Strategy Perturbation Dynamics and Appendix (A.4) (Section 4.2.3)

Formalizes the three-dimensional counting-strategy analysis of Section 4.2.3 (`main.tex:1568-1617`)
and Appendix (A.4) (`main.tex:2085-2095`) of `arXiv:2411.09535v1` under standard Lean axioms:

* **Counting cubes, tube domain, and Eq. (A.4)**: `closedCountingCube`, `openCountingCube`,
  `countingTubeDomain`, `memory1ToCounting`, `countingDenomFactor`, the SOS lower bound
  `neg_countingDenomFactor_ge`, `appendixCountingAntisymmPoly`, `desingCountingAntisymm`,
  `desingCountingSymm`, exact rescaling identities, and `counterexample_appendix_A4_omitted_factor`
  for the omitted factor $-(b + c)$ in Appendix Eq. (A.4).
* **Equilibria, edge counterexamples, and sign analysis (`main.tex:1589-1600`)**: exact vanishing
  locus $q_0 = 0 \land q_2 = 1$ on $[0, 1]^3$ (`appendixCountingAntisymmPoly_eq_zero_iff_of_mem`,
  `desingCountingAntisymm_eq_zero_iff_of_mem`), counterexamples to the two swapped-index edges
  (`counterexample_counting_edge_q0_one_q2_zero`, `counterexample_counting_edge_q1_one_q2_zero`,
  `counterexample_counting_edge_swap`), strict negativity of $\dot{q}_0^a, \dot{q}_2^a$ on
  $(0, 1)^3$ and sharp boundary intervals, plus boundary counterexamples at $q_2 = 1, q_0 = 0$.
* **Theorem 4.12 (`main.tex:1604-1606`)**: `norm_counting_perturbation_le` and
  `counting_perturbation_closeness` on `countingTubeDomain ε₁`.
* **Corollary 4.13 (`main.tex:1609-1615`)**: `desingCountingAntisymm_sum02_le`,
  `counting_finite_time_escape`, `counting_desing_finite_time_escape`,
  `counting_adaptive_finite_time_escape`, `counting_no_forward_invariant_trajectory`, and
  `counting_no_periodic_trajectory`.
-/

public section

namespace Papers.arxiv_2411_09535

open Matrix BigOperators

/-! ### Part 1: Counting Cube, Tube Domain, Eq. (A.4), SOS Bound, and Polynomial Fields -/

/-- Closed 3D cube $[0, 1]^3$ of memory-1 counting strategies $(q_0, q_1, q_2)$ (`main.tex:286,
1568-1595`). -/
def closedCountingCube : Set CountingSpace :=
  {q | ∀ i, q.ofLp i ∈ Set.Icc (0 : ℝ) 1}

theorem closedCountingCube_def :
    closedCountingCube = {q | ∀ i, q.ofLp i ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp]
theorem mem_closedCountingCube_iff {q : CountingSpace} :
    q ∈ closedCountingCube ↔ ∀ i, 0 ≤ q.ofLp i ∧ q.ofLp i ≤ 1 := by rfl

/-- Open interior cube $(0, 1)^3$ of strictly stochastic counting strategies (`main.tex:1591`). -/
def openCountingCube : Set CountingSpace :=
  {q | ∀ i, q.ofLp i ∈ Set.Ioo (0 : ℝ) 1}

theorem openCountingCube_def :
    openCountingCube = {q | ∀ i, q.ofLp i ∈ Set.Ioo (0 : ℝ) 1} := by rfl

@[simp]
theorem mem_openCountingCube_iff {q : CountingSpace} :
    q ∈ openCountingCube ↔ ∀ i, 0 < q.ofLp i ∧ q.ofLp i < 1 := by rfl

theorem openCountingCube_subset_closedCountingCube :
    openCountingCube ⊆ closedCountingCube :=
  fun _ hq i ↦ ⟨(hq i).1.le, (hq i).2.le⟩

theorem isOpen_openCountingCube : IsOpen openCountingCube := by
  have heq : openCountingCube =
      ⋂ i : Fin 3, (fun q : CountingSpace ↦ q.ofLp i) ⁻¹' Set.Ioo (0 : ℝ) 1 := by
    ext q; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

theorem convex_closedCountingCube : Convex ℝ closedCountingCube :=
  convex_coordBox (fun _ ↦ 0) (fun _ ↦ 1)

theorem isCompact_closedCountingCube : IsCompact closedCountingCube :=
  isCompact_coordBox (fun _ ↦ 0) (fun _ ↦ 1)

/-- The $\varepsilon_1$-tube complement $C_{\varepsilon_1} \subset (0, 1)^3$ removing the
$\varepsilon_1$-neighborhood of the equilibrium edge $q_0 = 0, q_2 = 1$ (repaired from the
misprinted edge in `main.tex:1591`). -/
def countingTubeDomain (ε₁ : ℝ) : Set CountingSpace :=
  {q ∈ openCountingCube | ε₁ ^ 2 < q.ofLp 0 ^ 2 + (1 - q.ofLp 2) ^ 2}

theorem countingTubeDomain_def (ε₁ : ℝ) :
    countingTubeDomain ε₁ =
      {q ∈ openCountingCube | ε₁ ^ 2 < q.ofLp 0 ^ 2 + (1 - q.ofLp 2) ^ 2} := by rfl

@[simp]
theorem mem_countingTubeDomain_iff {ε₁ : ℝ} {q : CountingSpace} :
    q ∈ countingTubeDomain ε₁ ↔
      q ∈ openCountingCube ∧ ε₁ ^ 2 < q.ofLp 0 ^ 2 + (1 - q.ofLp 2) ^ 2 := by rfl

theorem countingTubeDomain_subset_openCountingCube (ε₁ : ℝ) :
    countingTubeDomain ε₁ ⊆ openCountingCube := fun _ hq ↦ hq.1

theorem isOpen_countingTubeDomain (ε₁ : ℝ) : IsOpen (countingTubeDomain ε₁) := by
  have h0 : Continuous fun q : CountingSpace ↦ q.ofLp 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have h2 : Continuous fun q : CountingSpace ↦ q.ofLp 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  have hcont : Continuous fun q : CountingSpace ↦ q.ofLp 0 ^ 2 + (1 - q.ofLp 2) ^ 2 := by
    fun_prop
  exact isOpen_openCountingCube.inter (isOpen_lt continuous_const hcont)

/-- Projection from `StrategySpace 1` $(p_{CC}, p_{CD}, p_{DC}, p_{DD})$ to counting coordinates
$(q_0, q_1, q_2) = (p_{DD}, p_{CD}, p_{CC})$ (`main.tex:286`). -/
noncomputable def memory1ToCounting (p : StrategySpace 1) : CountingSpace :=
  WithLp.toLp 2 ![p.ofLp 3, p.ofLp 1, p.ofLp 0]

theorem memory1ToCounting_def (p : StrategySpace 1) :
    memory1ToCounting p = WithLp.toLp 2 ![p.ofLp 3, p.ofLp 1, p.ofLp 0] := by rfl

@[simp] theorem memory1ToCounting_zero (p : StrategySpace 1) :
    (memory1ToCounting p).ofLp 0 = p.ofLp 3 := by rfl
@[simp] theorem memory1ToCounting_one (p : StrategySpace 1) :
    (memory1ToCounting p).ofLp 1 = p.ofLp 1 := by rfl
@[simp] theorem memory1ToCounting_two (p : StrategySpace 1) :
    (memory1ToCounting p).ofLp 2 = p.ofLp 0 := by rfl

@[simp]
theorem memory1ToCounting_countingToMemory1 (q : CountingSpace) :
    memory1ToCounting (countingToMemory1 q) = q := by
  ext i; fin_cases i <;> simp

theorem countingToMemory1_mem_openStrategyCube_iff {q : CountingSpace} :
    countingToMemory1 q ∈ openStrategyCube 1 ↔ q ∈ openCountingCube := by
  rw [mem_openStrategyCube_iff, mem_openCountingCube_iff]
  constructor
  · intro h i; fin_cases i
    · simpa [countingToMemory1_three] using h 3
    · simpa [countingToMemory1_one] using h 1
    · simpa [countingToMemory1_zero] using h 0
  · intro h i; fin_cases i
    · simpa [countingToMemory1_zero] using h 2
    · simpa [countingToMemory1_one] using h 1
    · simpa [countingToMemory1_two] using h 1
    · simpa [countingToMemory1_three] using h 0

theorem countingToMemory1_mem_closedStrategyCube_iff {q : CountingSpace} :
    countingToMemory1 q ∈ closedStrategyCube 1 ↔ q ∈ closedCountingCube := by
  rw [mem_closedStrategyCube_iff, mem_closedCountingCube_iff]
  constructor
  · intro h i; fin_cases i
    · simpa [countingToMemory1_three] using h 3
    · simpa [countingToMemory1_one] using h 1
    · simpa [countingToMemory1_zero] using h 0
  · intro h i; fin_cases i
    · simpa [countingToMemory1_zero] using h 2
    · simpa [countingToMemory1_one] using h 1
    · simpa [countingToMemory1_two] using h 1
    · simpa [countingToMemory1_three] using h 0

private theorem memory1ToCounting_add (u v : StrategySpace 1) :
    memory1ToCounting (u + v) = memory1ToCounting u + memory1ToCounting v := by
  ext i; fin_cases i <;> simp

/-- Predicate stating that `q : ℝ → CountingSpace` is a trajectory of the counting vector field
`F : CountingSpace → CountingSpace` on the time set `I ⊆ ℝ`. -/
def IsCountingTrajectoryOn (F : CountingSpace → CountingSpace) (I : Set ℝ)
    (q : ℝ → CountingSpace) : Prop :=
  ∀ t ∈ I, HasDerivAt q (F (q t)) t

theorem isCountingTrajectoryOn_def (F : CountingSpace → CountingSpace) (I : Set ℝ)
    (q : ℝ → CountingSpace) :
    IsCountingTrajectoryOn F I q = ∀ t ∈ I, HasDerivAt q (F (q t)) t := by rfl

@[simp]
theorem isCountingTrajectoryOn_iff {F : CountingSpace → CountingSpace} {I : Set ℝ}
    {q : ℝ → CountingSpace} :
    IsCountingTrajectoryOn F I q ↔ ∀ t ∈ I, HasDerivAt q (F (q t)) t := by rfl

/-- Common cubic denominator factor $F(q_0, q_1, q_2)$ appearing in Appendix Eq. (A.4)
(`main.tex:2090-2092`). -/
def countingDenomFactor (q : CountingSpace) : ℝ :=
  -2 * q.ofLp 0 * (-q.ofLp 2 ^ 2 + q.ofLp 1 ^ 2 + 1) +
    q.ofLp 0 ^ 2 * (-2 * q.ofLp 2 + 2 * q.ofLp 1 + 1) +
    (q.ofLp 2 - 1) * (2 * q.ofLp 1 * (-q.ofLp 2 + q.ofLp 1 - 1) + q.ofLp 2 + 1)

theorem countingDenomFactor_def (q : CountingSpace) :
    countingDenomFactor q =
      -2 * q.ofLp 0 * (-q.ofLp 2 ^ 2 + q.ofLp 1 ^ 2 + 1) +
        q.ofLp 0 ^ 2 * (-2 * q.ofLp 2 + 2 * q.ofLp 1 + 1) +
        (q.ofLp 2 - 1) * (2 * q.ofLp 1 * (-q.ofLp 2 + q.ofLp 1 - 1) + q.ofLp 2 + 1) := by rfl

theorem mem1DenomQuad_countingToMemory1 (q : CountingSpace) :
    mem1DenomQuad (countingToMemory1 q) = countingDenomFactor q := by
  rw [mem1DenomQuad_def, countingDenomFactor_def]
  simp only [countingToMemory1_zero, countingToMemory1_one, countingToMemory1_two,
    countingToMemory1_three]
  ring

theorem pressDysonDet_one_countingToMemory1_eq (q : CountingSpace) :
    pressDysonDet 1 (onesVec 1) (countingToMemory1 q) (countingToMemory1 q) =
      countingDenomFactor q := by
  rw [pressDysonDet_one_onesVec_diag_eq, mem1DenomQuad_countingToMemory1]
  simp only [countingToMemory1_one, countingToMemory1_two]
  ring

theorem mem1AntisymmDenom_countingToMemory1 (q : CountingSpace) :
    mem1AntisymmDenom (countingToMemory1 q) = -2 * countingDenomFactor q := by
  rw [mem1AntisymmDenom_def, mem1DenomQuad_countingToMemory1]
  simp only [countingToMemory1_one, countingToMemory1_two]
  ring

theorem mem1AppendixDenom_countingToMemory1 (q : CountingSpace) :
    mem1AppendixDenom (countingToMemory1 q) = -(countingDenomFactor q) ^ 2 := by
  rw [mem1AppendixDenom_def, mem1DenomQuad_countingToMemory1]
  simp only [countingToMemory1_one, countingToMemory1_two]
  ring

private def countingE2 (q0 q1 : ℝ) : ℝ := 2 * q1 * (q1 - q0) + q0

private def countingE0 (q1 q2 : ℝ) : ℝ := 2 * q1 * (-q2 + q1 - 1) + q2 + 1

private theorem countingE2_ge {q0 q1 : ℝ} (hq0 : q0 ∈ Set.Icc (0 : ℝ) 1) :
    q0 / 2 ≤ countingE2 q0 q1 := by
  have hid : countingE2 q0 q1 - q0 / 2 =
      2 * (q1 - q0 / 2) ^ 2 + q0 * (1 - q0) / 2 := by
    dsimp [countingE2]; ring
  have h1 : 0 ≤ 2 * (q1 - q0 / 2) ^ 2 := by positivity
  have h2 : 0 ≤ q0 * (1 - q0) / 2 := by nlinarith [hq0.1, hq0.2]
  linarith

private theorem countingE0_ge {q1 q2 : ℝ} (hq2 : q2 ∈ Set.Icc (0 : ℝ) 1) :
    (1 - q2) / 2 ≤ countingE0 q1 q2 := by
  have hid : countingE0 q1 q2 - (1 - q2) / 2 =
      2 * (q1 - (q2 + 1) / 2) ^ 2 + (1 - q2) * q2 / 2 := by
    dsimp [countingE0]; ring
  have h1 : 0 ≤ 2 * (q1 - (q2 + 1) / 2) ^ 2 := by positivity
  have h2 : 0 ≤ (1 - q2) * q2 / 2 := by nlinarith [hq2.1, hq2.2]
  linarith

private theorem neg_countingDenomFactor_decomp (q : CountingSpace) :
    -countingDenomFactor q =
      q.ofLp 0 * countingE2 (q.ofLp 0) (q.ofLp 1) +
        2 * q.ofLp 0 * (1 - q.ofLp 2) * (1 + q.ofLp 2 - q.ofLp 0) +
        (1 - q.ofLp 2) * countingE0 (q.ofLp 1) (q.ofLp 2) := by
  rw [countingDenomFactor_def]
  dsimp [countingE2, countingE0]; ring

/-- Sum-of-squares lower bound on $-F(q_0, q_1, q_2)$ over the closed counting cube $[0, 1]^3$. -/
theorem neg_countingDenomFactor_ge {q : CountingSpace} (hq : q ∈ closedCountingCube) :
    (q.ofLp 0 ^ 2 + (1 - q.ofLp 2) ^ 2) / 2 ≤ -countingDenomFactor q := by
  rw [mem_closedCountingCube_iff] at hq
  have h0 := hq 0; have h2 := hq 2
  have he2 := countingE2_ge (q1 := q.ofLp 1) h0
  have he0 := countingE0_ge (q1 := q.ofLp 1) h2
  have ht1 : q.ofLp 0 ^ 2 / 2 ≤ q.ofLp 0 * countingE2 (q.ofLp 0) (q.ofLp 1) := by
    nlinarith [h0.1]
  have ht2 : 0 ≤ 2 * q.ofLp 0 * (1 - q.ofLp 2) * (1 + q.ofLp 2 - q.ofLp 0) := by
    have h12 : 0 ≤ 1 - q.ofLp 2 := by linarith [h2.2]
    have h120 : 0 ≤ 1 + q.ofLp 2 - q.ofLp 0 := by linarith [h0.2, h2.1]
    exact mul_nonneg (by nlinarith [mul_nonneg h0.1 h12]) h120
  have ht3 : (1 - q.ofLp 2) ^ 2 / 2 ≤ (1 - q.ofLp 2) * countingE0 (q.ofLp 1) (q.ofLp 2) := by
    nlinarith [h2.2]
  rw [neg_countingDenomFactor_decomp]; linarith

/-- Exact zero locus of `countingDenomFactor` on $[0, 1]^3$: the single edge $q_0 = 0, q_2 = 1$. -/
theorem countingDenomFactor_eq_zero_iff {q : CountingSpace} (hq : q ∈ closedCountingCube) :
    countingDenomFactor q = 0 ↔ q.ofLp 0 = 0 ∧ q.ofLp 2 = 1 := by
  constructor
  · intro hz
    have hge := neg_countingDenomFactor_ge hq
    rw [hz, neg_zero] at hge
    exact ⟨by nlinarith [sq_nonneg (q.ofLp 0), sq_nonneg (1 - q.ofLp 2)],
      by nlinarith [sq_nonneg (q.ofLp 0), sq_nonneg (1 - q.ofLp 2)]⟩
  · rintro ⟨h0, h2⟩
    rw [countingDenomFactor_def, h0, h2]; ring

/-- Strict negativity of `countingDenomFactor` on the open counting cube $(0, 1)^3$. -/
theorem countingDenomFactor_lt_zero {q : CountingSpace} (hq : q ∈ openCountingCube) :
    countingDenomFactor q < 0 := by
  have hge := neg_countingDenomFactor_ge (openCountingCube_subset_closedCountingCube hq)
  rw [mem_openCountingCube_iff] at hq
  have hpos : 0 < (q.ofLp 0 ^ 2 + (1 - q.ofLp 2) ^ 2) / 2 := by
    have : 0 < q.ofLp 0 ^ 2 := sq_pos_of_pos (hq 0).1
    nlinarith [sq_nonneg (1 - q.ofLp 2)]
  linarith

/-- The literal polynomial vector field printed in Appendix Eq. (A.4) (`main.tex:2089-2093`),
ordered in `CountingSpace` as $(\dot{q}_0^a, \dot{q}_1^a, \dot{q}_2^a)$. Note that Eq. (A.4) omits
the overall payoff factor $f_2 - f_3 = -(b + c)$. -/
noncomputable def appendixCountingAntisymmPoly (q : CountingSpace) : CountingSpace :=
  let q0 := q.ofLp 0; let q1 := q.ofLp 1; let q2 := q.ofLp 2; let F := countingDenomFactor q
  WithLp.toLp 2
    ![(1 / 2 : ℝ) * (q2 - 1) * (2 * q1 * (-q2 + q1 - 1) + q2 + 1) * F,
      (1 / 2 : ℝ) * (q2 - 1) * q0 * (q2 - q0 + 1) * F,
      -(1 / 2 : ℝ) * q0 * (2 * q1 * (q1 - q0) + q0) * F]

theorem appendixCountingAntisymmPoly_def (q : CountingSpace) :
    appendixCountingAntisymmPoly q =
      WithLp.toLp 2
        ![(1 / 2 : ℝ) * (q.ofLp 2 - 1) * (2 * q.ofLp 1 * (-q.ofLp 2 + q.ofLp 1 - 1) +
            q.ofLp 2 + 1) * countingDenomFactor q,
          (1 / 2 : ℝ) * (q.ofLp 2 - 1) * q.ofLp 0 * (q.ofLp 2 - q.ofLp 0 + 1) *
            countingDenomFactor q,
          -(1 / 2 : ℝ) * q.ofLp 0 * (2 * q.ofLp 1 * (q.ofLp 1 - q.ofLp 0) + q.ofLp 0) *
            countingDenomFactor q] := by rfl

private theorem appendixCountingAntisymmPoly_zero (q : CountingSpace) :
    (appendixCountingAntisymmPoly q).ofLp 0 =
      (1 / 2 : ℝ) * (q.ofLp 2 - 1) * countingE0 (q.ofLp 1) (q.ofLp 2) *
        countingDenomFactor q := by
  rw [appendixCountingAntisymmPoly_def]; rfl

private theorem appendixCountingAntisymmPoly_one (q : CountingSpace) :
    (appendixCountingAntisymmPoly q).ofLp 1 =
      (1 / 2 : ℝ) * (q.ofLp 2 - 1) * q.ofLp 0 * (q.ofLp 2 - q.ofLp 0 + 1) *
        countingDenomFactor q := by
  rw [appendixCountingAntisymmPoly_def]; rfl

private theorem appendixCountingAntisymmPoly_two (q : CountingSpace) :
    (appendixCountingAntisymmPoly q).ofLp 2 =
      -(1 / 2 : ℝ) * q.ofLp 0 * countingE2 (q.ofLp 0) (q.ofLp 1) *
        countingDenomFactor q := by
  rw [appendixCountingAntisymmPoly_def]; rfl

/-- Counting-space projection of the full memory-1 adaptive dynamics vector field. -/
noncomputable def countingAdaptiveField (f : StrategySpace 1) (q : CountingSpace) :
    CountingSpace :=
  memory1ToCounting (adaptiveField 1 f (countingToMemory1 q))

theorem countingAdaptiveField_def (f : StrategySpace 1) (q : CountingSpace) :
    countingAdaptiveField f q = memory1ToCounting (adaptiveField 1 f (countingToMemory1 q)) := by
  rfl

/-- Counting-space projection of the anti-symmetric donation-game vector field
$\dot{\mathbf{q}}_a$. -/
noncomputable def countingAntisymmField (b c : ℝ) (q : CountingSpace) : CountingSpace :=
  memory1ToCounting
    (antisymmAdaptiveField 1 (payoffVec 1 (donationStageMatrix b c)) (countingToMemory1 q))

theorem countingAntisymmField_def (b c : ℝ) (q : CountingSpace) :
    countingAntisymmField b c q =
      memory1ToCounting
        (antisymmAdaptiveField 1 (payoffVec 1 (donationStageMatrix b c))
          (countingToMemory1 q)) := by
  rfl

/-- Counting-space projection of the symmetric donation-game vector field $\dot{\mathbf{q}}_s$. -/
noncomputable def countingSymmField (b c : ℝ) (q : CountingSpace) : CountingSpace :=
  memory1ToCounting
    (symmAdaptiveField 1 (payoffVec 1 (donationStageMatrix b c)) (countingToMemory1 q))

theorem countingSymmField_def (b c : ℝ) (q : CountingSpace) :
    countingSymmField b c q =
      memory1ToCounting
        (symmAdaptiveField 1 (payoffVec 1 (donationStageMatrix b c))
          (countingToMemory1 q)) := by
  rfl

/-- Polynomial-desingularized anti-symmetric counting vector field $F(\mathbf{q})^2
\dot{\mathbf{q}}_a = -(b + c) \cdot \mathrm{appendixCountingAntisymmPoly}(\mathbf{q})$. -/
noncomputable def desingCountingAntisymm (b c : ℝ) (q : CountingSpace) : CountingSpace :=
  -(b + c) • appendixCountingAntisymmPoly q

theorem desingCountingAntisymm_def (b c : ℝ) (q : CountingSpace) :
    desingCountingAntisymm b c q = -(b + c) • appendixCountingAntisymmPoly q := by rfl

private theorem desingCountingAntisymm_zero (b c : ℝ) (q : CountingSpace) :
    (desingCountingAntisymm b c q).ofLp 0 =
      -(b + c) * ((1 / 2 : ℝ) * (q.ofLp 2 - 1) * countingE0 (q.ofLp 1) (q.ofLp 2) *
        countingDenomFactor q) := by
  rw [desingCountingAntisymm_def, PiLp.smul_apply, smul_eq_mul,
    appendixCountingAntisymmPoly_zero]

private theorem desingCountingAntisymm_two (b c : ℝ) (q : CountingSpace) :
    (desingCountingAntisymm b c q).ofLp 2 =
      -(b + c) * (-(1 / 2 : ℝ) * q.ofLp 0 * countingE2 (q.ofLp 0) (q.ofLp 1) *
        countingDenomFactor q) := by
  rw [desingCountingAntisymm_def, PiLp.smul_apply, smul_eq_mul,
    appendixCountingAntisymmPoly_two]

/-- Polynomial-desingularized unit symmetric counting field (`main.tex:1572`). -/
noncomputable def desingCountingSymmUnit (q : CountingSpace) : CountingSpace :=
  -memory1ToCounting (toStrategy (mem1AppendixNum donationSymmUnitVec (countingToMemory1 q)))

theorem desingCountingSymmUnit_def (q : CountingSpace) :
    desingCountingSymmUnit q =
      -memory1ToCounting (toStrategy (mem1AppendixNum donationSymmUnitVec
        (countingToMemory1 q))) := by rfl

/-- Polynomial-desingularized symmetric counting vector field $(b - c) \cdot
\mathrm{desingCountingSymmUnit}(\mathbf{q})$. -/
noncomputable def desingCountingSymm (b c : ℝ) (q : CountingSpace) : CountingSpace :=
  (b - c) • desingCountingSymmUnit q

theorem desingCountingSymm_def (b c : ℝ) (q : CountingSpace) :
    desingCountingSymm b c q = (b - c) • desingCountingSymmUnit q := by rfl

private theorem memory1ToCounting_smul (r : ℝ) (u : StrategySpace 1) :
    memory1ToCounting (r • u) = r • memory1ToCounting u := by
  ext i; fin_cases i <;> simp

/-- Correspondence between 3D `countingAdaptiveField` trajectories and 4D `adaptiveField 1`
trajectories embedded via `countingToMemory1` on non-singular domains. -/
theorem isCountingTrajectoryOn_countingToMemory1_iff (f : StrategySpace 1) {I : Set ℝ}
    {q : ℝ → CountingSpace} (hF : ∀ t ∈ I, countingDenomFactor (q t) ≠ 0) :
    IsCountingTrajectoryOn (countingAdaptiveField f) I q ↔
      IsTrajectoryOn (adaptiveField 1 f) I (fun t ↦ countingToMemory1 (q t)) := by
  let L₁ : CountingSpace →L[ℝ] StrategySpace 1 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3),
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3),
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3),
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)])
  let L₂ : StrategySpace 1 →L[ℝ] CountingSpace :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4),
        EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4),
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)])
  have hL₁ : ∀ x : CountingSpace, L₁ x = countingToMemory1 x := fun x ↦ by
    ext i; rcases i with ⟨i, hi⟩; interval_cases i
    · change (L₁ x).ofLp 0 = (countingToMemory1 x).ofLp 0
      simp [L₁, countingToMemory1_zero]
    · change (L₁ x).ofLp 1 = (countingToMemory1 x).ofLp 1
      simp [L₁, countingToMemory1_one]
    · change (L₁ x).ofLp 2 = (countingToMemory1 x).ofLp 2
      simp [L₁, countingToMemory1_two]
    · change (L₁ x).ofLp 3 = (countingToMemory1 x).ofLp 3
      simp [L₁, countingToMemory1_three]
  have hL₂ : ∀ x : StrategySpace 1, L₂ x = memory1ToCounting x := fun x ↦ by
    ext i; rcases i with ⟨i, hi⟩; interval_cases i
    · change (L₂ x).ofLp 0 = (memory1ToCounting x).ofLp 0
      simp [L₂, memory1ToCounting_zero]
    · change (L₂ x).ofLp 1 = (memory1ToCounting x).ofLp 1
      simp [L₂, memory1ToCounting_one]
    · change (L₂ x).ofLp 2 = (memory1ToCounting x).ofLp 2
      simp [L₂, memory1ToCounting_two]
  constructor
  · intro hq
    rw [isTrajectoryOn_iff]
    intro t ht
    have hd := L₁.hasFDerivAt.comp_hasDerivAt t ((isCountingTrajectoryOn_iff.mp hq) t ht)
    simp only [Function.comp_def, hL₁] at hd
    have hdet : pressDysonDet 1 (onesVec 1) (countingToMemory1 (q t))
        (countingToMemory1 (q t)) ≠ 0 := by
      rw [pressDysonDet_one_countingToMemory1_eq]; exact hF t ht
    have htang := adaptiveField_one_countingToMemory1_eq f hdet
    have heq : countingToMemory1 (countingAdaptiveField f (q t)) =
        adaptiveField 1 f (countingToMemory1 (q t)) := by
      rw [countingAdaptiveField_def]
      ext i; fin_cases i <;> simp [htang]
    rwa [heq] at hd
  · intro hp
    rw [isCountingTrajectoryOn_iff]
    intro t ht
    have hd := L₂.hasFDerivAt.comp_hasDerivAt t ((isTrajectoryOn_iff.mp hp) t ht)
    simp only [Function.comp_def, hL₂, memory1ToCounting_countingToMemory1] at hd
    exact hd

/-- Exact $F^2$-desingularization of the anti-symmetric counting field for any payoff vector
`f : StrategySpace 1` whenever $F(\mathbf{q}) \ne 0$. -/
theorem countingDenomFactor_sq_smul_antisymm_eq (f : StrategySpace 1) {q : CountingSpace}
    (hF : countingDenomFactor q ≠ 0) :
    (countingDenomFactor q ^ 2) •
        memory1ToCounting (antisymmAdaptiveField 1 f (countingToMemory1 q)) =
      (f.ofLp 1 - f.ofLp 2) • appendixCountingAntisymmPoly q := by
  have hdet : pressDysonDet 1 (onesVec 1) (countingToMemory1 q)
      (countingToMemory1 q) ≠ 0 := by
    rw [pressDysonDet_one_countingToMemory1_eq]; exact hF
  rw [antisymmAdaptiveField_one_eq_explicit f hdet]
  ext i
  rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  fin_cases i <;> dsimp
  · rw [memory1ToCounting_zero, mem1AntisymmFormula_def, toStrategy_apply,
      appendixCountingAntisymmPoly_zero, mem1AntisymmDenom_countingToMemory1]
    simp only [Matrix.cons_val, countingToMemory1_zero, countingToMemory1_one,
      countingToMemory1_two, countingToMemory1_three, countingE0]
    field_simp [hF]; ring
  · rw [memory1ToCounting_one, mem1AntisymmFormula_def, toStrategy_apply,
      appendixCountingAntisymmPoly_one, mem1AntisymmDenom_countingToMemory1]
    simp only [Matrix.cons_val, countingToMemory1_zero, countingToMemory1_one,
      countingToMemory1_two, countingToMemory1_three]
    field_simp [hF]
  · rw [memory1ToCounting_two, mem1AntisymmFormula_def, toStrategy_apply,
      appendixCountingAntisymmPoly_two, mem1AntisymmDenom_countingToMemory1]
    simp only [Matrix.cons_val, countingToMemory1_zero, countingToMemory1_one,
      countingToMemory1_two, countingToMemory1_three, countingE2]
    field_simp [hF]; ring

private theorem donationPayoffVec_one_sub_two (b c : ℝ) :
    (payoffVec 1 (donationStageMatrix b c)).ofLp 1 -
      (payoffVec 1 (donationStageMatrix b c)).ofLp 2 = -(b + c) := by
  have hrp1 : roundPair 1 1 0 = 1 := by ext; simp
  have hrp2 : roundPair 1 2 0 = 2 := by ext; simp
  simp only [payoffVec_apply, Fin.sum_univ_one, hrp1, hrp2, stageRoundPayoff_one,
    stageRoundPayoff_two, donationStageMatrix_01, donationStageMatrix_10, Nat.cast_one,
    div_one, one_mul]
  ring

/-- Exact $F^2$-desingularization of `countingAntisymmField` (`main.tex:1570-1573, 2088-2094`). -/
theorem countingDenomFactor_sq_smul_countingAntisymmField (b c : ℝ) {q : CountingSpace}
    (hF : countingDenomFactor q ≠ 0) :
    (countingDenomFactor q ^ 2) • countingAntisymmField b c q =
      -(b + c) • appendixCountingAntisymmPoly q := by
  rw [countingAntisymmField_def, countingDenomFactor_sq_smul_antisymm_eq _ hF,
    donationPayoffVec_one_sub_two]

/-- Exact $F^2$-desingularization of `countingSymmField` (`main.tex:1572`). -/
theorem countingDenomFactor_sq_smul_countingSymmField (b c : ℝ) {q : CountingSpace}
    (hF : countingDenomFactor q ≠ 0) :
    (countingDenomFactor q ^ 2) • countingSymmField b c q =
      (b - c) • desingCountingSymmUnit q := by
  have hdet : pressDysonDet 1 (onesVec 1) (countingToMemory1 q)
      (countingToMemory1 q) ≠ 0 := by
    rw [pressDysonDet_one_countingToMemory1_eq]; exact hF
  have heq : (fun x ↦ symmPayoffDet 1 (payoffVec 1 (donationStageMatrix b c)) x
        (countingToMemory1 q)) =
      fun x ↦ payoffDet 1 ((b - c) • donationSymmUnitVec) x (countingToMemory1 q) := by
    ext x; rw [symmPayoffDet_eq_payoffDet, (donation_payoffVec_playerSwap_eq 1 b c).1]
    congr 1; ext i; fin_cases i <;>
      simp [donationSymmVec_def, donationSymmUnitVec_def, toStrategy_apply, roundPair_def] <;>
      ring
  have hsymm : symmAdaptiveField 1 (payoffVec 1 (donationStageMatrix b c))
        (countingToMemory1 q) =
      mem1AppendixField ((b - c) • donationSymmUnitVec) (countingToMemory1 q) := by
    rw [symmAdaptiveField_def, heq, ← adaptiveField_def, adaptiveField_one_eq_appendix _ hdet]
  rw [countingSymmField_def, hsymm]
  ext i
  rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, desingCountingSymmUnit_def,
    PiLp.neg_apply, mem1AppendixField_def]
  have hden := mem1AppendixDenom_countingToMemory1 q
  fin_cases i <;> dsimp
  · simp only [memory1ToCounting_zero, toStrategy_apply, hden, mem1AppendixNum_smul]
    field_simp [hF]
  · simp only [memory1ToCounting_one, toStrategy_apply, hden, mem1AppendixNum_smul]
    field_simp [hF]
  · simp only [memory1ToCounting_two, toStrategy_apply, hden, mem1AppendixNum_smul]
    field_simp [hF]

/-- Exact $F^2$-desingularization of `countingAdaptiveField` for the donation game
(`main.tex:1570-1573`). -/
theorem countingDenomFactor_sq_smul_countingAdaptiveField (b c : ℝ) {q : CountingSpace}
    (hF : countingDenomFactor q ≠ 0) :
    (countingDenomFactor q ^ 2) •
        countingAdaptiveField (payoffVec 1 (donationStageMatrix b c)) q =
      desingCountingAntisymm b c q + (b - c) • desingCountingSymmUnit q := by
  have hdet : pressDysonDet 1 (onesVec 1) (countingToMemory1 q)
      (countingToMemory1 q) ≠ 0 := by
    rw [pressDysonDet_one_countingToMemory1_eq]; exact hF
  rw [countingAdaptiveField_def, adaptiveField_eq_antisymm_add_symm_of_ne_zero _ hdet,
    memory1ToCounting_add, smul_add, ← countingAntisymmField_def, ← countingSymmField_def,
    countingDenomFactor_sq_smul_countingAntisymmField b c hF,
    countingDenomFactor_sq_smul_countingSymmField b c hF, desingCountingAntisymm_def]

/-- Counterexample showing Appendix Eq. (A.4) (`main.tex:2090-2092`) omits the factor
$f_2 - f_3 = -(b + c)$ multiplying `appendixCountingAntisymmPoly`. -/
theorem counterexample_appendix_A4_omitted_factor :
    ∃ (b c : ℝ) (q : CountingSpace),
      0 < b ∧ 0 < c ∧ c < b ∧ q ∈ openCountingCube ∧
        (countingDenomFactor q ^ 2) • countingAntisymmField b c q ≠
          appendixCountingAntisymmPoly q := by
  let q : CountingSpace := WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2]
  have hq : q ∈ openCountingCube := by
    rw [mem_openCountingCube_iff]; intro i; fin_cases i <;> norm_num [q]
  have hF : countingDenomFactor q ≠ 0 := (countingDenomFactor_lt_zero hq).ne
  refine ⟨2, 1, q, by norm_num, by norm_num, by norm_num, hq, fun h ↦ ?_⟩
  rw [countingDenomFactor_sq_smul_countingAntisymmField 2 1 hF] at h
  have h0 := congrArg (fun v : CountingSpace ↦ v.ofLp 0) h
  rw [PiLp.smul_apply, smul_eq_mul, appendixCountingAntisymmPoly_zero] at h0
  have hq0 : q.ofLp 0 = 1 / 2 := rfl
  have hq1 : q.ofLp 1 = 1 / 2 := rfl
  have hq2 : q.ofLp 2 = 1 / 2 := rfl
  rw [countingDenomFactor_def, countingE0, hq0, hq1, hq2] at h0
  norm_num at h0

/-! ### Part 2: §4.2.3 Equilibria, Edge Counterexamples, and Sign Analysis (`main.tex:1589-1600`) -/

/-- Exact vanishing locus of `appendixCountingAntisymmPoly` on $[0, 1]^3$: the equilibrium edge
$q_0 = 0 \land q_2 = 1$ (repaired from the misprinted edge in `main.tex:1589`). -/
theorem appendixCountingAntisymmPoly_eq_zero_iff_of_mem {q : CountingSpace}
    (hq : q ∈ closedCountingCube) :
    appendixCountingAntisymmPoly q = 0 ↔ q.ofLp 0 = 0 ∧ q.ofLp 2 = 1 := by
  constructor
  · intro hz
    have hq' := mem_closedCountingCube_iff.mp hq
    have h0_mem := hq' 0; have h2_mem := hq' 2
    have hge := neg_countingDenomFactor_ge hq
    constructor
    · by_contra h0_ne
      have h0_pos : 0 < q.ofLp 0 := lt_of_le_of_ne h0_mem.1 (Ne.symm h0_ne)
      have he2 := countingE2_ge (q1 := q.ofLp 1) h0_mem
      have hF_neg : countingDenomFactor q < 0 := by
        have : 0 < q.ofLp 0 ^ 2 := sq_pos_of_pos h0_pos
        linarith [sq_nonneg (1 - q.ofLp 2)]
      have h2_val := congrArg (fun v : CountingSpace ↦ v.ofLp 2) hz
      rw [PiLp.zero_apply, appendixCountingAntisymmPoly_two] at h2_val
      have hpos : 0 < -(1 / 2 : ℝ) * q.ofLp 0 * countingE2 (q.ofLp 0) (q.ofLp 1) *
          countingDenomFactor q := by
        have h1 : 0 < q.ofLp 0 * countingE2 (q.ofLp 0) (q.ofLp 1) := by nlinarith
        nlinarith
      linarith
    · by_contra h2_ne
      have h2_lt : q.ofLp 2 < 1 := lt_of_le_of_ne h2_mem.2 h2_ne
      have he0 := countingE0_ge (q1 := q.ofLp 1) h2_mem
      have hF_neg : countingDenomFactor q < 0 := by
        have : 0 < (1 - q.ofLp 2) ^ 2 := sq_pos_of_pos (sub_pos.mpr h2_lt)
        linarith [sq_nonneg (q.ofLp 0)]
      have h0_val := congrArg (fun v : CountingSpace ↦ v.ofLp 0) hz
      rw [PiLp.zero_apply, appendixCountingAntisymmPoly_zero] at h0_val
      have hpos : 0 < (1 / 2 : ℝ) * (q.ofLp 2 - 1) * countingE0 (q.ofLp 1) (q.ofLp 2) *
          countingDenomFactor q := by
        have h1 : (q.ofLp 2 - 1) * countingE0 (q.ofLp 1) (q.ofLp 2) < 0 := by nlinarith
        nlinarith
      linarith
  · rintro ⟨h0, h2⟩
    have hF : countingDenomFactor q = 0 := (countingDenomFactor_eq_zero_iff hq).mpr ⟨h0, h2⟩
    ext i; fin_cases i <;> dsimp <;>
      simp [appendixCountingAntisymmPoly_zero, appendixCountingAntisymmPoly_one,
        appendixCountingAntisymmPoly_two, hF]

/-- Exact vanishing locus of `desingCountingAntisymm b c` on $[0, 1]^3$ when $b + c \ne 0$:
the equilibrium edge $q_0 = 0 \land q_2 = 1$. -/
theorem desingCountingAntisymm_eq_zero_iff_of_mem {b c : ℝ} (hbc : b + c ≠ 0)
    {q : CountingSpace} (hq : q ∈ closedCountingCube) :
    desingCountingAntisymm b c q = 0 ↔ q.ofLp 0 = 0 ∧ q.ofLp 2 = 1 := by
  rw [desingCountingAntisymm_def, smul_eq_zero, neg_eq_zero, or_iff_right hbc]
  exact appendixCountingAntisymmPoly_eq_zero_iff_of_mem hq

private theorem counting_non_eq_of_poly_ne {q : CountingSpace} (hF : countingDenomFactor q ≠ 0)
    (hp : appendixCountingAntisymmPoly q ≠ 0) (b c : ℝ) (hbc : b + c ≠ 0) :
    desingCountingAntisymm b c q ≠ 0 ∧ countingAntisymmField b c q ≠ 0 ∧
      antisymmAdaptiveField 1 (payoffVec 1 (donationStageMatrix b c))
        (countingToMemory1 q) ≠ 0 := by
  have hd : desingCountingAntisymm b c q ≠ 0 := fun h ↦ by
    rw [desingCountingAntisymm_def, smul_eq_zero, neg_eq_zero] at h
    exact h.elim hbc hp
  have hc : countingAntisymmField b c q ≠ 0 := fun h ↦ by
    have hsq := countingDenomFactor_sq_smul_countingAntisymmField b c hF
    rw [h, smul_zero, ← desingCountingAntisymm_def] at hsq
    exact hd hsq.symm
  refine ⟨hd, hc, fun h ↦ hc ?_⟩
  rw [countingAntisymmField_def, h]
  ext i; fin_cases i <;> rfl

/-- Counterexample refuting the misprinted equilibrium edge $q_0 = 1, q_2 = 0$ in `main.tex:1589`:
the midpoint $(1, 1/2, 0)$ is non-singular and has nonzero anti-symmetric velocity whenever
$b + c \ne 0$. -/
theorem counterexample_counting_edge_q0_one_q2_zero :
    ∃ q ∈ closedCountingCube, q.ofLp 0 = 1 ∧ q.ofLp 2 = 0 ∧
      pressDysonDet 1 (onesVec 1) (countingToMemory1 q) (countingToMemory1 q) ≠ 0 ∧
      appendixCountingAntisymmPoly q ≠ 0 ∧
      ∀ b c : ℝ, b + c ≠ 0 →
        desingCountingAntisymm b c q ≠ 0 ∧ countingAntisymmField b c q ≠ 0 ∧
          antisymmAdaptiveField 1 (payoffVec 1 (donationStageMatrix b c))
            (countingToMemory1 q) ≠ 0 := by
  let q : CountingSpace := WithLp.toLp 2 ![1, 1 / 2, 0]
  have hq : q ∈ closedCountingCube := by
    rw [mem_closedCountingCube_iff]; intro i; fin_cases i <;> norm_num [q]
  have hq0 : q.ofLp 0 = 1 := rfl
  have hq2 : q.ofLp 2 = 0 := rfl
  have hF : countingDenomFactor q ≠ 0 := by
    rw [ne_eq, countingDenomFactor_eq_zero_iff hq, hq0]; norm_num
  have hp : appendixCountingAntisymmPoly q ≠ 0 := fun h ↦ by
    have he := (appendixCountingAntisymmPoly_eq_zero_iff_of_mem hq).mp h
    linarith [he.1, hq0]
  refine ⟨q, hq, hq0, hq2, ?_, hp, fun b c hbc ↦ counting_non_eq_of_poly_ne hF hp b c hbc⟩
  rwa [pressDysonDet_one_countingToMemory1_eq]

/-- Counterexample refuting the misprinted tube-center edge $q_1 = 1, q_2 = 0$ in `main.tex:1591`:
the midpoint $(1/2, 1, 0)$ is non-singular and has nonzero anti-symmetric velocity whenever
$b + c \ne 0$. -/
theorem counterexample_counting_edge_q1_one_q2_zero :
    ∃ q ∈ closedCountingCube, q.ofLp 1 = 1 ∧ q.ofLp 2 = 0 ∧
      pressDysonDet 1 (onesVec 1) (countingToMemory1 q) (countingToMemory1 q) ≠ 0 ∧
      appendixCountingAntisymmPoly q ≠ 0 ∧
      ∀ b c : ℝ, b + c ≠ 0 →
        desingCountingAntisymm b c q ≠ 0 ∧ countingAntisymmField b c q ≠ 0 ∧
          antisymmAdaptiveField 1 (payoffVec 1 (donationStageMatrix b c))
            (countingToMemory1 q) ≠ 0 := by
  let q : CountingSpace := WithLp.toLp 2 ![1 / 2, 1, 0]
  have hq : q ∈ closedCountingCube := by
    rw [mem_closedCountingCube_iff]; intro i; fin_cases i <;> norm_num [q]
  have hq0 : q.ofLp 0 = 1 / 2 := rfl
  have hq1 : q.ofLp 1 = 1 := rfl
  have hq2 : q.ofLp 2 = 0 := rfl
  have hF : countingDenomFactor q ≠ 0 := by
    rw [ne_eq, countingDenomFactor_eq_zero_iff hq, hq0]; norm_num
  have hp : appendixCountingAntisymmPoly q ≠ 0 := fun h ↦ by
    have he := (appendixCountingAntisymmPoly_eq_zero_iff_of_mem hq).mp h
    linarith [he.1, hq0]
  refine ⟨q, hq, hq1, hq2, ?_, hp, fun b c hbc ↦ counting_non_eq_of_poly_ne hF hp b c hbc⟩
  rwa [pressDysonDet_one_countingToMemory1_eq]

/-- Combined contrast demonstrating both index-swap misprints (`main.tex:1589, 1591`): neither
$q_0 = 1, q_2 = 0$ nor $q_1 = 1, q_2 = 0$ vanishes, whereas every point on $q_0 = 0, q_2 = 1$
in $[0, 1]^3$ is a zero of `countingDenomFactor` and `appendixCountingAntisymmPoly`. -/
theorem counterexample_counting_edge_swap :
    (∃ q ∈ closedCountingCube, q.ofLp 0 = 1 ∧ q.ofLp 2 = 0 ∧
        appendixCountingAntisymmPoly q ≠ 0) ∧
      (∃ q ∈ closedCountingCube, q.ofLp 1 = 1 ∧ q.ofLp 2 = 0 ∧
        appendixCountingAntisymmPoly q ≠ 0) ∧
      (∀ q ∈ closedCountingCube, q.ofLp 0 = 0 → q.ofLp 2 = 1 →
        countingDenomFactor q = 0 ∧ appendixCountingAntisymmPoly q = 0) := by
  obtain ⟨q₁, hq₁, hq₁0, hq₁2, _, hp₁, _⟩ := counterexample_counting_edge_q0_one_q2_zero
  obtain ⟨q₂, hq₂, hq₂1, hq₂2, _, hp₂, _⟩ := counterexample_counting_edge_q1_one_q2_zero
  exact ⟨⟨q₁, hq₁, hq₁0, hq₁2, hp₁⟩, ⟨q₂, hq₂, hq₂1, hq₂2, hp₂⟩,
    fun q hq h0 h2 ↦ ⟨(countingDenomFactor_eq_zero_iff hq).mpr ⟨h0, h2⟩,
      (appendixCountingAntisymmPoly_eq_zero_iff_of_mem hq).mpr ⟨h0, h2⟩⟩⟩

/-- Strict negativity of $(\dot{\mathbf{q}}_a^{\mathrm{desing}})_0$ on $[0, 1]^3 \cap \{q_2 < 1\}$
for $0 < b + c$ (`main.tex:1599`, sharp boundary repair). -/
theorem desingCountingAntisymm_zero_lt_zero_of_lt_one {b c : ℝ} (hbc : 0 < b + c)
    {q : CountingSpace} (hq : q ∈ closedCountingCube) (hq2 : q.ofLp 2 < 1) :
    (desingCountingAntisymm b c q).ofLp 0 < 0 := by
  have hq' := mem_closedCountingCube_iff.mp hq
  have hge := neg_countingDenomFactor_ge hq
  have hF_neg : countingDenomFactor q < 0 := by
    have : 0 < (1 - q.ofLp 2) ^ 2 := sq_pos_of_pos (sub_pos.mpr hq2)
    linarith [sq_nonneg (q.ofLp 0)]
  have he0 : 0 < countingE0 (q.ofLp 1) (q.ofLp 2) :=
    lt_of_lt_of_le (by linarith) (countingE0_ge (hq' 2))
  rw [desingCountingAntisymm_zero]
  have h1 : (q.ofLp 2 - 1) * countingE0 (q.ofLp 1) (q.ofLp 2) < 0 := by nlinarith
  have h2 : 0 < (1 / 2 : ℝ) * (q.ofLp 2 - 1) * countingE0 (q.ofLp 1) (q.ofLp 2) *
      countingDenomFactor q := by nlinarith
  nlinarith

/-- Strict negativity of $(\dot{\mathbf{q}}_a^{\mathrm{desing}})_2$ on $[0, 1]^3 \cap \{0 < q_0\}$
for $0 < b + c$ (`main.tex:1599`, sharp boundary repair). -/
theorem desingCountingAntisymm_two_lt_zero_of_pos {b c : ℝ} (hbc : 0 < b + c)
    {q : CountingSpace} (hq : q ∈ closedCountingCube) (hq0 : 0 < q.ofLp 0) :
    (desingCountingAntisymm b c q).ofLp 2 < 0 := by
  have hq' := mem_closedCountingCube_iff.mp hq
  have hge := neg_countingDenomFactor_ge hq
  have hF_neg : countingDenomFactor q < 0 := by
    have : 0 < q.ofLp 0 ^ 2 := sq_pos_of_pos hq0
    linarith [sq_nonneg (1 - q.ofLp 2)]
  have he2 : 0 < countingE2 (q.ofLp 0) (q.ofLp 1) :=
    lt_of_lt_of_le (by linarith) (countingE2_ge (hq' 0))
  rw [desingCountingAntisymm_two]
  have h1 : 0 < q.ofLp 0 * countingE2 (q.ofLp 0) (q.ofLp 1) := by nlinarith
  have h2 : 0 < -(1 / 2 : ℝ) * q.ofLp 0 * countingE2 (q.ofLp 0) (q.ofLp 1) *
      countingDenomFactor q := by nlinarith
  nlinarith

theorem desingCountingAntisymm_zero_lt_zero {b c : ℝ} (hbc : 0 < b + c)
    {q : CountingSpace} (hq : q ∈ openCountingCube) :
    (desingCountingAntisymm b c q).ofLp 0 < 0 :=
  desingCountingAntisymm_zero_lt_zero_of_lt_one hbc
    (openCountingCube_subset_closedCountingCube hq) ((mem_openCountingCube_iff.mp hq) 2).2

theorem desingCountingAntisymm_two_lt_zero {b c : ℝ} (hbc : 0 < b + c)
    {q : CountingSpace} (hq : q ∈ openCountingCube) :
    (desingCountingAntisymm b c q).ofLp 2 < 0 :=
  desingCountingAntisymm_two_lt_zero_of_pos hbc
    (openCountingCube_subset_closedCountingCube hq) ((mem_openCountingCube_iff.mp hq) 0).1

/-- Strict negativity of $(\dot{\mathbf{q}}_a)_0$ on $[0, 1]^3 \cap \{q_2 < 1\}$ for $0 < b + c$. -/
theorem countingAntisymmField_zero_lt_zero_of_lt_one {b c : ℝ} (hbc : 0 < b + c)
    {q : CountingSpace} (hq : q ∈ closedCountingCube) (hq2 : q.ofLp 2 < 1) :
    (countingAntisymmField b c q).ofLp 0 < 0 := by
  have hge := neg_countingDenomFactor_ge hq
  have hF_ne : countingDenomFactor q ≠ 0 := by
    have : 0 < (1 - q.ofLp 2) ^ 2 := sq_pos_of_pos (sub_pos.mpr hq2)
    linarith [sq_nonneg (q.ofLp 0)]
  have hmul := congrArg (fun v : CountingSpace ↦ v.ofLp 0)
    (countingDenomFactor_sq_smul_countingAntisymmField b c hF_ne)
  rw [PiLp.smul_apply, smul_eq_mul, ← desingCountingAntisymm_def] at hmul
  have hneg : countingDenomFactor q ^ 2 * (countingAntisymmField b c q).ofLp 0 < 0 :=
    hmul ▸ desingCountingAntisymm_zero_lt_zero_of_lt_one hbc hq hq2
  exact neg_of_mul_neg_right hneg (sq_nonneg _)

/-- Strict negativity of $(\dot{\mathbf{q}}_a)_2$ on $[0, 1]^3 \cap \{0 < q_0\}$ for $0 < b + c$. -/
theorem countingAntisymmField_two_lt_zero_of_pos {b c : ℝ} (hbc : 0 < b + c)
    {q : CountingSpace} (hq : q ∈ closedCountingCube) (hq0 : 0 < q.ofLp 0) :
    (countingAntisymmField b c q).ofLp 2 < 0 := by
  have hge := neg_countingDenomFactor_ge hq
  have hF_ne : countingDenomFactor q ≠ 0 := by
    have : 0 < q.ofLp 0 ^ 2 := sq_pos_of_pos hq0
    linarith [sq_nonneg (1 - q.ofLp 2)]
  have hmul := congrArg (fun v : CountingSpace ↦ v.ofLp 2)
    (countingDenomFactor_sq_smul_countingAntisymmField b c hF_ne)
  rw [PiLp.smul_apply, smul_eq_mul, ← desingCountingAntisymm_def] at hmul
  have hneg : countingDenomFactor q ^ 2 * (countingAntisymmField b c q).ofLp 2 < 0 :=
    hmul ▸ desingCountingAntisymm_two_lt_zero_of_pos hbc hq hq0
  exact neg_of_mul_neg_right hneg (sq_nonneg _)

theorem countingAntisymmField_zero_lt_zero {b c : ℝ} (hbc : 0 < b + c)
    {q : CountingSpace} (hq : q ∈ openCountingCube) :
    (countingAntisymmField b c q).ofLp 0 < 0 :=
  countingAntisymmField_zero_lt_zero_of_lt_one hbc
    (openCountingCube_subset_closedCountingCube hq) ((mem_openCountingCube_iff.mp hq) 2).2

theorem countingAntisymmField_two_lt_zero {b c : ℝ} (hbc : 0 < b + c)
    {q : CountingSpace} (hq : q ∈ openCountingCube) :
    (countingAntisymmField b c q).ofLp 2 < 0 :=
  countingAntisymmField_two_lt_zero_of_pos hbc
    (openCountingCube_subset_closedCountingCube hq) ((mem_openCountingCube_iff.mp hq) 0).1

/-- Boundary counterexample to the literal inequality $\dot{q}_0 < 0$ on
$0 \le q_0 < 1, 0 \le q_1 \le 1, 0 < q_2 \le 1$ (`main.tex:1599`): at $q = (1/2, 1/2, 1)$, the
denominator is nonzero and $(\dot{\mathbf{q}}_a)_0 = 0$. -/
theorem counterexample_counting_sign_boundary_q2_one :
    ∃ q : CountingSpace,
      (0 ≤ q.ofLp 0 ∧ q.ofLp 0 < 1) ∧ (0 ≤ q.ofLp 1 ∧ q.ofLp 1 ≤ 1) ∧
      (0 < q.ofLp 2 ∧ q.ofLp 2 ≤ 1) ∧ countingDenomFactor q ≠ 0 ∧
      ∀ b c : ℝ, (desingCountingAntisymm b c q).ofLp 0 = 0 ∧
        (countingAntisymmField b c q).ofLp 0 = 0 := by
  let q : CountingSpace := WithLp.toLp 2 ![1 / 2, 1 / 2, 1]
  have hq : q ∈ closedCountingCube := by
    rw [mem_closedCountingCube_iff]; intro i; fin_cases i <;> norm_num [q]
  have hq0 : q.ofLp 0 = 1 / 2 := rfl
  have hq2 : q.ofLp 2 = 1 := rfl
  have hF : countingDenomFactor q ≠ 0 := by
    rw [ne_eq, countingDenomFactor_eq_zero_iff hq, hq0]; norm_num
  refine ⟨q, by norm_num [hq0], by norm_num [show q.ofLp 1 = 1 / 2 from rfl],
    by norm_num [hq2], hF, fun b c ↦ ?_⟩
  have hd : (desingCountingAntisymm b c q).ofLp 0 = 0 := by
    rw [desingCountingAntisymm_zero, hq2]; ring
  have hc := congrArg (fun v : CountingSpace ↦ v.ofLp 0)
    (countingDenomFactor_sq_smul_countingAntisymmField b c hF)
  rw [PiLp.smul_apply, smul_eq_mul, ← desingCountingAntisymm_def, hd, mul_eq_zero] at hc
  exact ⟨hd, hc.resolve_left (pow_ne_zero 2 hF)⟩

/-- Boundary counterexample to the literal inequality $\dot{q}_2 < 0$ on
$0 \le q_0 < 1, 0 \le q_1 \le 1, 0 < q_2 \le 1$ (`main.tex:1599`): at $q = (0, 1/2, 1/2)$, the
denominator is nonzero and $(\dot{\mathbf{q}}_a)_2 = 0$. -/
theorem counterexample_counting_sign_boundary_q0_zero :
    ∃ q : CountingSpace,
      (0 ≤ q.ofLp 0 ∧ q.ofLp 0 < 1) ∧ (0 ≤ q.ofLp 1 ∧ q.ofLp 1 ≤ 1) ∧
      (0 < q.ofLp 2 ∧ q.ofLp 2 ≤ 1) ∧ countingDenomFactor q ≠ 0 ∧
      ∀ b c : ℝ, (desingCountingAntisymm b c q).ofLp 2 = 0 ∧
        (countingAntisymmField b c q).ofLp 2 = 0 := by
  let q : CountingSpace := WithLp.toLp 2 ![0, 1 / 2, 1 / 2]
  have hq : q ∈ closedCountingCube := by
    rw [mem_closedCountingCube_iff]; intro i; fin_cases i <;> norm_num [q]
  have hq0 : q.ofLp 0 = 0 := rfl
  have hq2 : q.ofLp 2 = 1 / 2 := rfl
  have hF : countingDenomFactor q ≠ 0 := by
    rw [ne_eq, countingDenomFactor_eq_zero_iff hq, hq2]; norm_num
  refine ⟨q, by norm_num [hq0], by norm_num [show q.ofLp 1 = 1 / 2 from rfl],
    by norm_num [hq2], hF, fun b c ↦ ?_⟩
  have hd : (desingCountingAntisymm b c q).ofLp 2 = 0 := by
    rw [desingCountingAntisymm_two, hq0]; ring
  have hc := congrArg (fun v : CountingSpace ↦ v.ofLp 2)
    (countingDenomFactor_sq_smul_countingAntisymmField b c hF)
  rw [PiLp.smul_apply, smul_eq_mul, ← desingCountingAntisymm_def, hd, mul_eq_zero] at hc
  exact ⟨hd, hc.resolve_left (pow_ne_zero 2 hF)⟩

/-! ### Part 3: Lipschitz Bound, Theorem 4.12, and Corollary 4.13 (`main.tex:1604-1615`) -/

private theorem contDiff_countingDenomFactor : ContDiff ℝ 1 countingDenomFactor := by
  have hc : ∀ k : Fin 3, ContDiff ℝ 1 fun q : CountingSpace ↦ q.ofLp k :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hq0 := hc 0; have hq1 := hc 1; have hq2 := hc 2
  have heq : countingDenomFactor = fun q : CountingSpace ↦
      -2 * q.ofLp 0 * (-q.ofLp 2 ^ 2 + q.ofLp 1 ^ 2 + 1) +
        q.ofLp 0 ^ 2 * (-2 * q.ofLp 2 + 2 * q.ofLp 1 + 1) +
        (q.ofLp 2 - 1) * (2 * q.ofLp 1 * (-q.ofLp 2 + q.ofLp 1 - 1) + q.ofLp 2 + 1) :=
    funext countingDenomFactor_def
  rw [heq]; fun_prop

/-- Lipschitz regularity of `appendixCountingAntisymmPoly` on $[0, 1]^3$ (`main.tex:1573-1588`). -/
theorem exists_lipschitzOnWith_appendixCountingAntisymmPoly :
    ∃ K : NNReal, 0 < (K : ℝ) ∧ LipschitzOnWith K appendixCountingAntisymmPoly closedCountingCube :=
  lipschitzOnWith_of_contDiffAt (Set.subset_univ _) isCompact_closedCountingCube
    convex_closedCountingCube fun i x _ ↦ by
      have hc : ∀ k : Fin 3, ContDiff ℝ 1 fun q : CountingSpace ↦ q.ofLp k :=
        fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
      have hq0 := hc 0; have hq1 := hc 1; have hq2 := hc 2
      have hF := contDiff_countingDenomFactor
      rcases i with ⟨i, hi⟩; interval_cases i
      · have heq : (fun q ↦ (appendixCountingAntisymmPoly q).ofLp 0) = fun q ↦
            (1 / 2 : ℝ) * (q.ofLp 2 - 1) * (2 * q.ofLp 1 * (-q.ofLp 2 + q.ofLp 1 - 1) +
              q.ofLp 2 + 1) * countingDenomFactor q :=
          funext appendixCountingAntisymmPoly_zero
        change ContDiffAt ℝ 1 (fun q ↦ (appendixCountingAntisymmPoly q).ofLp 0) x
        rw [heq]; exact (by fun_prop : ContDiff ℝ 1 _).contDiffAt
      · have heq : (fun q ↦ (appendixCountingAntisymmPoly q).ofLp 1) = fun q ↦
            (1 / 2 : ℝ) * (q.ofLp 2 - 1) * q.ofLp 0 * (q.ofLp 2 - q.ofLp 0 + 1) *
              countingDenomFactor q :=
          funext appendixCountingAntisymmPoly_one
        change ContDiffAt ℝ 1 (fun q ↦ (appendixCountingAntisymmPoly q).ofLp 1) x
        rw [heq]; exact (by fun_prop : ContDiff ℝ 1 _).contDiffAt
      · have heq : (fun q ↦ (appendixCountingAntisymmPoly q).ofLp 2) = fun q ↦
            -(1 / 2 : ℝ) * q.ofLp 0 * (2 * q.ofLp 1 * (q.ofLp 1 - q.ofLp 0) + q.ofLp 0) *
              countingDenomFactor q :=
          funext appendixCountingAntisymmPoly_two
        change ContDiffAt ℝ 1 (fun q ↦ (appendixCountingAntisymmPoly q).ofLp 2) x
        rw [heq]; exact (by fun_prop : ContDiff ℝ 1 _).contDiffAt

/-- Uniform Lipschitz bound for `desingCountingAntisymm b c` on $[0, 1]^3$. -/
theorem exists_lipschitzOnWith_desingCountingAntisymm (b c : ℝ) :
    ∃ K : NNReal, 0 < (K : ℝ) ∧
      LipschitzOnWith K (desingCountingAntisymm b c) closedCountingCube := by
  obtain ⟨K₀, hK₀, hlip⟩ := exists_lipschitzOnWith_appendixCountingAntisymmPoly
  let cNN : NNReal := max (|b + c|.toNNReal) 1
  have hc_pos : 0 < (cNN : ℝ) := lt_of_lt_of_le zero_lt_one (by simp [cNN])
  refine ⟨cNN * K₀, mul_pos hc_pos hK₀, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul] at hlip ⊢
  intro x hx y hy
  rw [desingCountingAntisymm_def, desingCountingAntisymm_def, dist_eq_norm, ← smul_sub,
    norm_smul, Real.norm_eq_abs, abs_neg, ← dist_eq_norm]
  have hle : |b + c| ≤ (cNN : ℝ) := by
    dsimp [cNN]; rw [NNReal.coe_max, Real.coe_toNNReal _ (abs_nonneg _)]
    exact le_max_left _ _
  simpa [NNReal.coe_mul, mul_assoc] using
    mul_le_mul hle (hlip x hx y hy) dist_nonneg (by positivity)

/-- Uniform bound on `‖desingCountingSymmUnit q‖` over the compact closed counting cube $[0, 1]^3$
(`main.tex:1572`). -/
theorem exists_norm_desingCountingSymmUnit_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ closedCountingCube, ‖desingCountingSymmUnit q‖ ≤ M := by
  have hc_emb : Continuous countingToMemory1 := continuous_iff_continuousAt.mpr fun q ↦
    continuousAt_of_coord fun i ↦ by
      rcases i with ⟨i, hi⟩; interval_cases i
      · change ContinuousAt (fun q : CountingSpace ↦ (countingToMemory1 q).ofLp 0) q
        simpa [countingToMemory1_zero] using
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt (x := q)
      · change ContinuousAt (fun q : CountingSpace ↦ (countingToMemory1 q).ofLp 1) q
        simpa [countingToMemory1_one] using
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousAt (x := q)
      · change ContinuousAt (fun q : CountingSpace ↦ (countingToMemory1 q).ofLp 2) q
        simpa [countingToMemory1_two] using
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousAt (x := q)
      · change ContinuousAt (fun q : CountingSpace ↦ (countingToMemory1 q).ofLp 3) q
        simpa [countingToMemory1_three] using
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt (x := q)
  have hcoord : ∀ i : Fin 3, Continuous fun q ↦ (desingCountingSymmUnit q).ofLp i := fun i ↦ by
    fin_cases i <;> dsimp <;>
      simp only [desingCountingSymmUnit_def, PiLp.neg_apply, memory1ToCounting_zero,
        memory1ToCounting_one, memory1ToCounting_two, toStrategy_apply] <;>
      exact ((continuous_mem1AppendixNum_coord donationSymmUnitVec _).comp hc_emb).neg
  have hc_symm : Continuous desingCountingSymmUnit := continuous_iff_continuousAt.mpr fun q ↦
    continuousAt_of_coord fun i ↦ (hcoord i).continuousAt
  obtain ⟨M₀, hM₀⟩ := isCompact_closedCountingCube.exists_bound_of_continuousOn hc_symm.continuousOn
  exact ⟨max M₀ 0, le_max_right _ _, fun q hq ↦ (hM₀ q hq).trans (le_max_left M₀ 0)⟩

/-- Explicit Grönwall bound (`main.tex:1604-1606`) comparing trajectories of
`desingCountingAntisymm` and the full desingularized counting system on $[0, 1]^3$. -/
theorem norm_counting_perturbation_le {B : ℝ} :
    ∃ (K : NNReal) (M : ℝ), 0 < (K : ℝ) ∧ 0 ≤ M ∧
      ∀ {b c t : ℝ} {q₀ q_eps : ℝ → CountingSpace},
        |b + c| ≤ B → 0 ≤ t →
        IsCountingTrajectoryOn (desingCountingAntisymm b c) (Set.Icc 0 t) q₀ →
        IsCountingTrajectoryOn
          (fun q ↦ desingCountingAntisymm b c q + desingCountingSymm b c q)
          (Set.Icc 0 t) q_eps →
        (∀ s ∈ Set.Icc 0 t, q₀ s ∈ closedCountingCube) →
        (∀ s ∈ Set.Icc 0 t, q_eps s ∈ closedCountingCube) →
        q_eps 0 = q₀ 0 →
        ‖q_eps t - q₀ t‖ ≤ (|b - c| * M / (K : ℝ)) * (Real.exp ((K : ℝ) * t) - 1) := by
  obtain ⟨K₀, _, hlip⟩ := exists_lipschitzOnWith_appendixCountingAntisymmPoly
  obtain ⟨M, hM, hbound⟩ := exists_norm_desingCountingSymmUnit_le
  obtain ⟨K, hK, hres⟩ := norm_perturbation_bound_of_bounded hlip hbound (B := B)
  refine ⟨K, M, hK, hM, fun {b c t q₀ q_eps} hB ht hq₀ hq_eps hm₀ hm_eps hinit ↦ ?_⟩
  refine hres (a := -(b + c)) (b := b - c) (by rwa [abs_neg]) ht
    (fun s hs ↦ (isCountingTrajectoryOn_iff.mp hq₀) s hs)
    (fun s hs ↦ (isCountingTrajectoryOn_iff.mp hq_eps) s hs) hm₀ hm_eps hinit

/-- **Theorem 4.12 (`main.tex:1604-1606`)**: for any $\varepsilon_1 > 0$, bound $|b + c| \le B$,
horizon $T$, and $\delta > 0$, trajectories of the full desingularized counting system inside
$C_{\varepsilon_1}$ stay $\delta$-close to those of the anti-symmetric system whenever $|b - c|$
is sufficiently small. -/
theorem counting_perturbation_closeness {ε₁ B T δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ b c : ℝ, |b + c| ≤ B → |b - c| < η →
      ∀ {q₀ q_eps : ℝ → CountingSpace},
        IsCountingTrajectoryOn (desingCountingAntisymm b c) (Set.Icc 0 T) q₀ →
        IsCountingTrajectoryOn
          (fun q ↦ desingCountingAntisymm b c q + desingCountingSymm b c q)
          (Set.Icc 0 T) q_eps →
        (∀ t ∈ Set.Icc 0 T, q₀ t ∈ countingTubeDomain ε₁) →
        (∀ t ∈ Set.Icc 0 T, q_eps t ∈ countingTubeDomain ε₁) →
        q_eps 0 = q₀ 0 → ∀ t ∈ Set.Icc 0 T, ‖q_eps t - q₀ t‖ < δ := by
  obtain ⟨K, M, hK, _hM, hres⟩ := norm_counting_perturbation_le (B := B)
  let η : ℝ := δ * (K : ℝ) / ((M + 1) * Real.exp ((K : ℝ) * T))
  have hη : 0 < η := by positivity
  refine ⟨η, hη, fun b c hB hbc {q₀ q_eps} hq₀ hq_eps hm₀ hm_eps hinit t ht ↦ ?_⟩
  have hsub₀ : ∀ s ∈ Set.Icc 0 t, q₀ s ∈ closedCountingCube := fun s hs ↦
    openCountingCube_subset_closedCountingCube
      (countingTubeDomain_subset_openCountingCube ε₁ (hm₀ s ⟨hs.1, hs.2.trans ht.2⟩))
  have hsub_eps : ∀ s ∈ Set.Icc 0 t, q_eps s ∈ closedCountingCube := fun s hs ↦
    openCountingCube_subset_closedCountingCube
      (countingTubeDomain_subset_openCountingCube ε₁ (hm_eps s ⟨hs.1, hs.2.trans ht.2⟩))
  have hle := hres hB ht.1
    (fun s hs ↦ (isCountingTrajectoryOn_iff.mp hq₀) s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs ↦ (isCountingTrajectoryOn_iff.mp hq_eps) s ⟨hs.1, hs.2.trans ht.2⟩)
    hsub₀ hsub_eps hinit
  have hexp : Real.exp ((K : ℝ) * t) - 1 < Real.exp ((K : ℝ) * T) := by
    have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK.le); linarith
  have hmul : (|b - c| * M / (K : ℝ)) * (Real.exp ((K : ℝ) * t) - 1) ≤
      (|b - c| * (M + 1) / (K : ℝ)) * Real.exp ((K : ℝ) * T) := by
    have h1 : |b - c| * M / (K : ℝ) ≤ |b - c| * (M + 1) / (K : ℝ) := by gcongr; linarith
    have h2 : 0 ≤ Real.exp ((K : ℝ) * t) - 1 := by
      have := Real.one_le_exp (mul_nonneg hK.le ht.1); linarith
    exact mul_le_mul h1 hexp.le h2 (by positivity)
  have hlt : (|b - c| * (M + 1) / (K : ℝ)) * Real.exp ((K : ℝ) * T) < δ := by
    have hstep : (|b - c| * (M + 1) / (K : ℝ)) * Real.exp ((K : ℝ) * T) <
        (η * (M + 1) / (K : ℝ)) * Real.exp ((K : ℝ) * T) := by gcongr
    have hsimp : (η * (M + 1) / (K : ℝ)) * Real.exp ((K : ℝ) * T) = δ := by
      dsimp [η]; field_simp [hK.ne']
    linarith
  linarith

/-- Explicit uniform drift bound for `desingCountingAntisymm` on the $\varepsilon_1$-tube
complement $C_{\varepsilon_1}$ (`main.tex:1609-1615`). -/
theorem desingCountingAntisymm_sum02_le {b c ε₁ : ℝ} (hbc : 0 < b + c)
    {q : CountingSpace} (hq : q ∈ countingTubeDomain ε₁) :
    (desingCountingAntisymm b c q).ofLp 0 + (desingCountingAntisymm b c q).ofLp 2 ≤
      -((b + c) / 8) * ε₁ ^ 4 := by
  have htube := mem_countingTubeDomain_iff.mp hq
  have hclosed := openCountingCube_subset_closedCountingCube htube.1
  have hq' := mem_closedCountingCube_iff.mp hclosed
  have hF_ge := neg_countingDenomFactor_ge hclosed
  have he0 := countingE0_ge (q1 := q.ofLp 1) (hq' 2)
  have he2 := countingE2_ge (q1 := q.ofLp 1) (hq' 0)
  have h1q2 : 0 ≤ 1 - q.ofLp 2 := by linarith [(hq' 2).2]
  have hq0_nn : 0 ≤ q.ofLp 0 := (hq' 0).1
  have hP_ge : ε₁ ^ 2 / 2 ≤ -countingDenomFactor q := by linarith [htube.2]
  have hsum_ge : ε₁ ^ 2 / 2 ≤
      (1 - q.ofLp 2) * countingE0 (q.ofLp 1) (q.ofLp 2) +
        q.ofLp 0 * countingE2 (q.ofLp 0) (q.ofLp 1) := by
    have h1 : (1 - q.ofLp 2) ^ 2 / 2 ≤ (1 - q.ofLp 2) * countingE0 (q.ofLp 1) (q.ofLp 2) := by
      nlinarith
    have h2 : q.ofLp 0 ^ 2 / 2 ≤ q.ofLp 0 * countingE2 (q.ofLp 0) (q.ofLp 1) := by nlinarith
    linarith [htube.2]
  have hneg_id :
      -((desingCountingAntisymm b c q).ofLp 0 + (desingCountingAntisymm b c q).ofLp 2) =
        ((b + c) / 2) * (-countingDenomFactor q) *
          ((1 - q.ofLp 2) * countingE0 (q.ofLp 1) (q.ofLp 2) +
            q.ofLp 0 * countingE2 (q.ofLp 0) (q.ofLp 1)) := by
    rw [desingCountingAntisymm_zero, desingCountingAntisymm_two]; ring
  have hprod_ge : ((b + c) / 2) * (ε₁ ^ 2 / 2) * (ε₁ ^ 2 / 2) ≤
      -((desingCountingAntisymm b c q).ofLp 0 + (desingCountingAntisymm b c q).ofLp 2) := by
    rw [hneg_id]
    have h1 : 0 ≤ ε₁ ^ 2 / 2 := by positivity
    have h2 : ((b + c) / 2) * (ε₁ ^ 2 / 2) ≤ ((b + c) / 2) * (-countingDenomFactor q) :=
      mul_le_mul_of_nonneg_left hP_ge (by positivity)
    exact mul_le_mul h2 hsum_ge h1 (mul_nonneg (by positivity) (h1.trans hP_ge))
  linarith [show ((b + c) / 2) * (ε₁ ^ 2 / 2) * (ε₁ ^ 2 / 2) = ((b + c) / 8) * ε₁ ^ 4 by ring]

private noncomputable def countingSum02Proj : CountingSpace →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) + EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)

private theorem countingSum02Proj_apply (q : CountingSpace) :
    countingSum02Proj q = q.ofLp 0 + q.ofLp 2 := by rfl

private theorem countingSum02Proj_mem_Ioo {ε₁ : ℝ} {q : CountingSpace}
    (hq : q ∈ countingTubeDomain ε₁) : countingSum02Proj q ∈ Set.Ioo (0 : ℝ) 2 := by
  have ho := mem_openCountingCube_iff.mp (countingTubeDomain_subset_openCountingCube ε₁ hq)
  rw [countingSum02Proj_apply]
  exact ⟨by linarith [(ho 0).1, (ho 2).1], by linarith [(ho 0).2, (ho 2).2]⟩

private theorem desing_sum02_drift_bound {ε₁ s : ℝ} (hε₁ : 0 < ε₁) (hs : 0 < s) :
    ∃ η : ℝ, 0 < η ∧ ∀ b c : ℝ, s ≤ b + c → |b - c| < η →
      ∀ q ∈ countingTubeDomain ε₁,
        countingSum02Proj (desingCountingAntisymm b c q + desingCountingSymm b c q) ≤
          -(s * ε₁ ^ 4 / 16) := by
  obtain ⟨M, _hM, hbound⟩ := exists_norm_desingCountingSymmUnit_le
  let η : ℝ := s * ε₁ ^ 4 / (32 * (M + 1))
  have hη : 0 < η := by positivity
  refine ⟨η, hη, fun b c hbc_ge hbc_lt q hq ↦ ?_⟩
  have hpos : 0 < b + c := lt_of_lt_of_le hs hbc_ge
  have hanti := desingCountingAntisymm_sum02_le hpos hq
  have hclosed := openCountingCube_subset_closedCountingCube
    (countingTubeDomain_subset_openCountingCube ε₁ hq)
  have hsymm_norm : |(desingCountingSymmUnit q).ofLp 0 + (desingCountingSymmUnit q).ofLp 2| ≤
      2 * (M + 1) := by
    have h0 := PiLp.norm_apply_le (desingCountingSymmUnit q) 0
    have h2 := PiLp.norm_apply_le (desingCountingSymmUnit q) 2
    have hM' := hbound q hclosed
    rw [Real.norm_eq_abs] at h0 h2
    exact (abs_add_le _ _).trans (by linarith)
  have hsymm_le : (b - c) * ((desingCountingSymmUnit q).ofLp 0 +
      (desingCountingSymmUnit q).ofLp 2) ≤ s * ε₁ ^ 4 / 16 := by
    have h1 : |(b - c) * ((desingCountingSymmUnit q).ofLp 0 +
        (desingCountingSymmUnit q).ofLp 2)| ≤ |b - c| * (2 * (M + 1)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsymm_norm (abs_nonneg _)
    have h2 : |b - c| * (2 * (M + 1)) ≤ η * (2 * (M + 1)) :=
      mul_le_mul_of_nonneg_right hbc_lt.le (by positivity)
    have heq : η * (2 * (M + 1)) = s * ε₁ ^ 4 / 16 := by
      dsimp [η]; field_simp [show M + 1 ≠ 0 by linarith]; norm_num
    linarith [le_abs_self ((b - c) * ((desingCountingSymmUnit q).ofLp 0 +
      (desingCountingSymmUnit q).ofLp 2))]
  rw [countingSum02Proj_apply, PiLp.add_apply, PiLp.add_apply, desingCountingSymm_def,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  have hanti' : (desingCountingAntisymm b c q).ofLp 0 + (desingCountingAntisymm b c q).ofLp 2 ≤
      -(s * ε₁ ^ 4 / 8) := by
    have : -((b + c) / 8) * ε₁ ^ 4 ≤ -(s * ε₁ ^ 4 / 8) := by nlinarith [pow_pos hε₁ 4]
    linarith
  linarith [show (b - c) * (desingCountingSymmUnit q).ofLp 0 +
      (b - c) * (desingCountingSymmUnit q).ofLp 2 =
    (b - c) * ((desingCountingSymmUnit q).ofLp 0 + (desingCountingSymmUnit q).ofLp 2) by ring]

/-- **Corollary 4.13 for the desingularized 3D counting system (`main.tex:1609-1615`)**: finite-time
escape from $C_{\varepsilon_1}$, absence of forward-invariant trajectories, and absence of periodic
trajectories for small $|b - c|$ when $0 < s \le b + c$. -/
theorem counting_desing_finite_time_escape {ε₁ s : ℝ} (hε₁ : 0 < ε₁) (hs : 0 < s) :
    ∃ (η T_max : ℝ), 0 < η ∧ 0 < T_max ∧ ∀ b c : ℝ, s ≤ b + c → |b - c| < η →
      (∀ q : ℝ → CountingSpace,
        IsCountingTrajectoryOn (fun x ↦ desingCountingAntisymm b c x + desingCountingSymm b c x)
          (Set.Icc 0 T_max) q →
        ¬ ∀ t ∈ Set.Icc 0 T_max, q t ∈ countingTubeDomain ε₁) ∧
      (∀ q : ℝ → CountingSpace,
        IsCountingTrajectoryOn (fun x ↦ desingCountingAntisymm b c x + desingCountingSymm b c x)
          (Set.Ici 0) q →
        ¬ ∀ t ∈ Set.Ici 0, q t ∈ countingTubeDomain ε₁) ∧
      (∀ (q : ℝ → CountingSpace) (t₀ P : ℝ), 0 < P →
        IsCountingTrajectoryOn (fun x ↦ desingCountingAntisymm b c x + desingCountingSymm b c x)
          (Set.Icc t₀ (t₀ + P)) q →
        (∀ t ∈ Set.Icc t₀ (t₀ + P), q t ∈ countingTubeDomain ε₁) → q (t₀ + P) ≠ q t₀) := by
  obtain ⟨η, hη, hdrift⟩ := desing_sum02_drift_bound (ε₁ := ε₁) hε₁ hs
  let κ : ℝ := s * ε₁ ^ 4 / 16
  have hκ : 0 < κ := by positivity
  refine ⟨η, 2 / κ, hη, by positivity, fun b c hbc_ge hbc_lt ↦ ?_⟩
  have hres := escape_and_nonperiodic_of_linear_drift (d := 3) countingSum02Proj
    hκ zero_lt_two (fun _ hq ↦ countingSum02Proj_mem_Ioo hq) (hdrift b c hbc_ge hbc_lt)
  have h20 : ((2 : ℝ) - 0) / κ = 2 / κ := by rw [sub_zero]
  rw [h20] at hres
  exact ⟨fun q hq ↦ hres.1 q (isCountingTrajectoryOn_iff.mp hq),
    fun q hq ↦ hres.2.1 q (isCountingTrajectoryOn_iff.mp hq),
    fun q t₀ P hP hq ↦ hres.2.2 q t₀ P hP (isCountingTrajectoryOn_iff.mp hq)⟩

/-- **Corollary 4.13 for the un-reparameterized 3D adaptive field (`main.tex:1609-1615`)**:
finite-time escape from $C_{\varepsilon_1}$, absence of forward-invariant trajectories, and
absence of periodic trajectories for `countingAdaptiveField`. -/
theorem counting_adaptive_finite_time_escape {ε₁ s : ℝ} (hε₁ : 0 < ε₁) (hs : 0 < s) :
    ∃ (η T_max : ℝ), 0 < η ∧ 0 < T_max ∧ ∀ b c : ℝ, s ≤ b + c → |b - c| < η →
      (∀ q : ℝ → CountingSpace,
        IsCountingTrajectoryOn (countingAdaptiveField (payoffVec 1 (donationStageMatrix b c)))
          (Set.Icc 0 T_max) q →
        ¬ ∀ t ∈ Set.Icc 0 T_max, q t ∈ countingTubeDomain ε₁) ∧
      (∀ q : ℝ → CountingSpace,
        IsCountingTrajectoryOn (countingAdaptiveField (payoffVec 1 (donationStageMatrix b c)))
          (Set.Ici 0) q →
        ¬ ∀ t ∈ Set.Ici 0, q t ∈ countingTubeDomain ε₁) ∧
      (∀ (q : ℝ → CountingSpace) (t₀ P : ℝ), 0 < P →
        IsCountingTrajectoryOn (countingAdaptiveField (payoffVec 1 (donationStageMatrix b c)))
          (Set.Icc t₀ (t₀ + P)) q →
        (∀ t ∈ Set.Icc t₀ (t₀ + P), q t ∈ countingTubeDomain ε₁) → q (t₀ + P) ≠ q t₀) := by
  obtain ⟨M_F, hM_F⟩ := isCompact_closedCountingCube.exists_bound_of_continuousOn
    contDiff_countingDenomFactor.continuous.continuousOn
  let B_F : ℝ := (max M_F 0 + 1) ^ 2
  have hB_F : 0 < B_F := by positivity
  obtain ⟨η, hη, hdrift⟩ := desing_sum02_drift_bound (ε₁ := ε₁) hε₁ hs
  let κ : ℝ := (s * ε₁ ^ 4 / 16) / B_F
  have hκ : 0 < κ := by positivity
  refine ⟨η, 2 / κ, hη, by positivity, fun b c hbc_ge hbc_lt ↦ ?_⟩
  have hdrift_ad : ∀ q ∈ countingTubeDomain ε₁,
      countingSum02Proj (countingAdaptiveField (payoffVec 1 (donationStageMatrix b c)) q) ≤ -κ :=
    fun q hq ↦ by
      have hF_ne : countingDenomFactor q ≠ 0 :=
        (countingDenomFactor_lt_zero (countingTubeDomain_subset_openCountingCube ε₁ hq)).ne
      have hF_sq_pos : 0 < countingDenomFactor q ^ 2 := sq_pos_of_ne_zero hF_ne
      have hclosed := openCountingCube_subset_closedCountingCube
        (countingTubeDomain_subset_openCountingCube ε₁ hq)
      have hF_le : countingDenomFactor q ^ 2 ≤ B_F := by
        have h1 : |countingDenomFactor q| ≤ max M_F 0 + 1 := by
          have := hM_F q hclosed; rw [Real.norm_eq_abs] at this
          exact this.trans (by linarith [le_max_left M_F 0])
        have h2 : |countingDenomFactor q| ^ 2 ≤ B_F :=
          sq_le_sq' (by linarith [abs_nonneg (countingDenomFactor q)]) h1
        simpa [sq_abs] using h2
      have hsmul := congrArg countingSum02Proj
        (countingDenomFactor_sq_smul_countingAdaptiveField b c hF_ne)
      rw [map_smul, smul_eq_mul, ← desingCountingSymm_def] at hsmul
      have hle_des : countingSum02Proj
          (desingCountingAntisymm b c q + desingCountingSymm b c q) ≤ -(s * ε₁ ^ 4 / 16) :=
        hdrift b c hbc_ge hbc_lt q hq
      have hinv : B_F⁻¹ ≤ (countingDenomFactor q ^ 2)⁻¹ :=
        (inv_le_inv₀ hB_F hF_sq_pos).mpr hF_le
      have hprod := mul_le_mul_of_nonneg_left (hsmul ▸ hle_des) (inv_nonneg.mpr hF_sq_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hF_sq_pos.ne', one_mul] at hprod
      have hprod2 : (countingDenomFactor q ^ 2)⁻¹ * -(s * ε₁ ^ 4 / 16) ≤
          B_F⁻¹ * -(s * ε₁ ^ 4 / 16) :=
        mul_le_mul_of_nonpos_right hinv (neg_nonpos.mpr (by positivity))
      linarith [show B_F⁻¹ * -(s * ε₁ ^ 4 / 16) = -κ by dsimp [κ]; ring]
  have hres := escape_and_nonperiodic_of_linear_drift (d := 3) countingSum02Proj
    hκ zero_lt_two (fun _ hq ↦ countingSum02Proj_mem_Ioo hq) hdrift_ad
  have h20 : ((2 : ℝ) - 0) / κ = 2 / κ := by rw [sub_zero]
  rw [h20] at hres
  exact ⟨fun q hq ↦ hres.1 q (isCountingTrajectoryOn_iff.mp hq),
    fun q hq ↦ hres.2.1 q (isCountingTrajectoryOn_iff.mp hq),
    fun q t₀ P hP hq ↦ hres.2.2 q t₀ P hP (isCountingTrajectoryOn_iff.mp hq)⟩

/-- **Corollary 4.13(1) (`main.tex:1611`)**: combined finite-time escape from $C_{\varepsilon_1}$
for both the desingularized and un-reparameterized 3D counting systems. -/
theorem counting_finite_time_escape {ε₁ s : ℝ} (hε₁ : 0 < ε₁) (hs : 0 < s) :
    ∃ (η T_max : ℝ), 0 < η ∧ 0 < T_max ∧ ∀ b c : ℝ, s ≤ b + c → |b - c| < η →
      (∀ q : ℝ → CountingSpace,
        IsCountingTrajectoryOn (fun x ↦ desingCountingAntisymm b c x + desingCountingSymm b c x)
          (Set.Icc 0 T_max) q →
        ¬ ∀ t ∈ Set.Icc 0 T_max, q t ∈ countingTubeDomain ε₁) ∧
      (∀ q : ℝ → CountingSpace,
        IsCountingTrajectoryOn (countingAdaptiveField (payoffVec 1 (donationStageMatrix b c)))
          (Set.Icc 0 T_max) q →
        ¬ ∀ t ∈ Set.Icc 0 T_max, q t ∈ countingTubeDomain ε₁) := by
  obtain ⟨η₁, T₁, hη₁, hT₁, h1⟩ := counting_desing_finite_time_escape (ε₁ := ε₁) hε₁ hs
  obtain ⟨η₂, T₂, hη₂, hT₂, h2⟩ := counting_adaptive_finite_time_escape (ε₁ := ε₁) hε₁ hs
  refine ⟨min η₁ η₂, max T₁ T₂, lt_min hη₁ hη₂, lt_max_iff.mpr (Or.inl hT₁),
    fun b c hge hlt ↦ ⟨fun q hq hall ↦ ?_, fun q hq hall ↦ ?_⟩⟩
  · exact (h1 b c hge (lt_of_lt_of_le hlt (min_le_left _ _))).1 q
      (fun t ht ↦ (isCountingTrajectoryOn_iff.mp hq) t ⟨ht.1, ht.2.trans (le_max_left _ _)⟩)
      fun t ht ↦ hall t ⟨ht.1, ht.2.trans (le_max_left _ _)⟩
  · exact (h2 b c hge (lt_of_lt_of_le hlt (min_le_right _ _))).1 q
      (fun t ht ↦ (isCountingTrajectoryOn_iff.mp hq) t ⟨ht.1, ht.2.trans (le_max_right _ _)⟩)
      fun t ht ↦ hall t ⟨ht.1, ht.2.trans (le_max_right _ _)⟩

/-- Absence of forward-invariant trajectories inside $C_{\varepsilon_1}$ on $[0, \infty)$ for both
the desingularized and un-reparameterized 3D counting systems. -/
theorem counting_no_forward_invariant_trajectory {ε₁ s : ℝ} (hε₁ : 0 < ε₁) (hs : 0 < s) :
    ∃ η : ℝ, 0 < η ∧ ∀ b c : ℝ, s ≤ b + c → |b - c| < η →
      (∀ q : ℝ → CountingSpace,
        IsCountingTrajectoryOn (fun x ↦ desingCountingAntisymm b c x + desingCountingSymm b c x)
          (Set.Ici 0) q →
        ¬ ∀ t ∈ Set.Ici 0, q t ∈ countingTubeDomain ε₁) ∧
      (∀ q : ℝ → CountingSpace,
        IsCountingTrajectoryOn (countingAdaptiveField (payoffVec 1 (donationStageMatrix b c)))
          (Set.Ici 0) q →
        ¬ ∀ t ∈ Set.Ici 0, q t ∈ countingTubeDomain ε₁) := by
  obtain ⟨η₁, _, hη₁, _, h1⟩ := counting_desing_finite_time_escape (ε₁ := ε₁) hε₁ hs
  obtain ⟨η₂, _, hη₂, _, h2⟩ := counting_adaptive_finite_time_escape (ε₁ := ε₁) hε₁ hs
  exact ⟨min η₁ η₂, lt_min hη₁ hη₂, fun b c hge hlt ↦
    ⟨(h1 b c hge (lt_of_lt_of_le hlt (min_le_left _ _))).2.1,
     (h2 b c hge (lt_of_lt_of_le hlt (min_le_right _ _))).2.1⟩⟩

/-- **Corollary 4.13(2) (`main.tex:1612`)**: absence of periodic trajectories inside
$C_{\varepsilon_1}$ for both the desingularized and un-reparameterized 3D counting systems. -/
theorem counting_no_periodic_trajectory {ε₁ s : ℝ} (hε₁ : 0 < ε₁) (hs : 0 < s) :
    ∃ η : ℝ, 0 < η ∧ ∀ b c : ℝ, s ≤ b + c → |b - c| < η →
      (∀ (q : ℝ → CountingSpace) (t₀ P : ℝ), 0 < P →
        IsCountingTrajectoryOn (fun x ↦ desingCountingAntisymm b c x + desingCountingSymm b c x)
          (Set.Icc t₀ (t₀ + P)) q →
        (∀ t ∈ Set.Icc t₀ (t₀ + P), q t ∈ countingTubeDomain ε₁) → q (t₀ + P) ≠ q t₀) ∧
      (∀ (q : ℝ → CountingSpace) (t₀ P : ℝ), 0 < P →
        IsCountingTrajectoryOn (countingAdaptiveField (payoffVec 1 (donationStageMatrix b c)))
          (Set.Icc t₀ (t₀ + P)) q →
        (∀ t ∈ Set.Icc t₀ (t₀ + P), q t ∈ countingTubeDomain ε₁) → q (t₀ + P) ≠ q t₀) := by
  obtain ⟨η₁, _, hη₁, _, h1⟩ := counting_desing_finite_time_escape (ε₁ := ε₁) hε₁ hs
  obtain ⟨η₂, _, hη₂, _, h2⟩ := counting_adaptive_finite_time_escape (ε₁ := ε₁) hε₁ hs
  exact ⟨min η₁ η₂, lt_min hη₁ hη₂, fun b c hge hlt ↦
    ⟨(h1 b c hge (lt_of_lt_of_le hlt (min_le_left _ _))).2.2,
     (h2 b c hge (lt_of_lt_of_le hlt (min_le_right _ _))).2.2⟩⟩

end Papers.arxiv_2411_09535
