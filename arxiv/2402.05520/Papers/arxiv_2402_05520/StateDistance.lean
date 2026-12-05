module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Aguilar, Katrine von Bornemann
   Hjelmborg, Frederic Latremoliere, "Domains of quantum metrics on AF algebras",
   arXiv:2402.05520, https://arxiv.org/abs/2402.05520. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2402_05520.Defs
public import Papers.arxiv_2402_05520.DomainDimension
public import Papers.arxiv_2402_05520.QuantizedInterval

/-!
# Explicit State-Space Distance Calculations and Pure-State Quantum Metrics
on $C(\overline{\mathbb{N}})$

This module formalizes the state-distance machinery and explicit calculations on the quantized
interval $C(\overline{\mathbb{N}}, \mathbb{C})$ from *Domains of quantum metrics on AF algebras*
(`arXiv:2402.05520`, `main3.tex:349-421` and `584-645`) by Konrad Aguilar, Katrine von Bornemann
Hjelmborg, and Frédéric Latrémolière, proved strictly under standard Lean axioms:

* **General state-distance bounds (`\label{t:state-calc}`, `main3.tex:369-421`)**:
  two-sided bounds on the Monge–Kantorovich distance $mk_{L_\beta}(\mu, \nu)$ between states
  agreeing on a stage subalgebra $A_n$, together with the sharp exact-equality corollary under
  the unit-norm normalization $\|\mu(\varphi_n)\| = 1$.
* **$\tau_v$-preserving conditional expectations on $C(\overline{\mathbb{N}}, \mathbb{C})$**:
  explicit construction of `quantizedStageExpectation` and `quantizedAFExpectation`,
  trace-preservation for `dyadicTracialFunctional`, idempotence on $\varphi_n$ for $m \ge n + 1$,
  and orthogonality vanishing $E_m(\varphi_n) = 0$ for $1 \le m \le n$.
* **Coordinate polynomial example (`main3.tex:349-362`)**:
  for $p_1(x) = x$ on $\overline{\mathbb{N}}$, $p_1 \notin \bigcup_k \mathcal{C}_{k+1}$,
  $L_{\beta_{p_1}}(p_1) = 1$, $L_{\beta_{p_1}^\infty}(p_1) = \infty$, and $L_{d_1}(p_1) = 1$.
* **AF Lip-seminorm on basis functions (`\label{l:}`, `main3.tex:584-616`)**:
  `quantizedAFLipSeminorm` is a closed $L$-seminorm for positive null sequences $\beta$, and
  $L_\beta(\varphi_n) = 1 / \beta(n)$ for every non-increasing positive sequence $\beta$ and
  $n \ge 1$.
* **Pure-state distances on $C(\overline{\mathbb{N}}, \mathbb{C})$ (`main3.tex:620-645`)**:
  exact evaluation of
  $mk_{L_\beta}(\delta_x, \delta_y) = 2 \beta(\min\{1 - \log_2 y, 1 - \log_2 x\})$
  for distinct $x, y \in \overline{\mathbb{N}}$, with $\log_2 0 = -\infty$.
* **Counterexamples for literal statements**:
  concrete witnesses on $C(\overline{\mathbb{N}}, \mathbb{C})$ showing that the exact-equality
  clause without $\|\mu(\varphi_n)\| = 1$ and the pure-state distance formula at $x = y$ fail
  without their sharp hypotheses.
-/

public section

open scoped ENNReal NNReal ComplexOrder PaperLib.CStarAlgebra.Inclusion

namespace Papers.arxiv_2402_05520

/-! ### 1. General Two-Sided State Distance Bounds -/

section StateCalc

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Two-sided Monge–Kantorovich extended distance bounds between states agreeing on a stage
subalgebra `seq n` (`\label{t:state-calc}`, `main3.tex:384-387`). -/
theorem mongeKantorovichEDist_state_calc_bounds (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {β : ℕ → ℝ} (hβ_pos : ∀ k, 0 < β k)
    {φ : ℕ → A} {n : ℕ} (hφ_sa : IsSelfAdjoint (φ n))
    (hφ_lip : afLipSeminorm seq E β (φ n) = (ENNReal.ofReal (β n))⁻¹)
    {μ ν : WeakDual ℂ A} (hμ : μ ∈ TauCeti.stateSpace A) (hν : ν ∈ TauCeti.stateSpace A)
    (hagree : ∀ a ∈ seq n, μ a = ν a) :
    ENNReal.ofReal (β n * ‖μ (φ n) - ν (φ n)‖) ≤
      (afLipSeminorm seq E β).mongeKantorovichEDist μ ν ∧
    (afLipSeminorm seq E β).mongeKantorovichEDist μ ν ≤ ENNReal.ofReal (2 * β n) := by
  have hβn_pos : 0 < β n := hβ_pos n
  rw [(afLipSeminorm seq E β).mongeKantorovichEDist_eq_sSup_selfAdjointUnitBall hμ hν]
  constructor
  · let a : A := ((β n : ℝ) : ℂ) • φ n
    have ha_sa : IsSelfAdjoint a := by
      rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hφ_sa.star_eq]
    have ha_lip : afLipSeminorm seq E β a ≤ 1 := by
      rw [(afLipSeminorm seq E β).map_smul, hφ_lip, ENNReal.coe_nnreal_eq, coe_nnNorm,
        Complex.norm_real, Real.norm_of_nonneg hβn_pos.le,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hβn_pos).ne' ENNReal.ofReal_ne_top]
    have ha_mem : a ∈ (afLipSeminorm seq E β).selfAdjointUnitBall :=
      CStarAlgebra.ExtendedLipSeminorm.mem_selfAdjointUnitBall_iff.mpr ⟨ha_sa, ha_lip⟩
    have hnorm_eq : ENNReal.ofReal (β n * ‖μ (φ n) - ν (φ n)‖) = (‖μ a - ν a‖₊ : ℝ≥0∞) := by
      rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
      congr 1
      have hsub : μ a - ν a = ((β n : ℝ) : ℂ) * (μ (φ n) - ν (φ n)) := by
        simp only [a, map_smul, smul_eq_mul]
        ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβn_pos.le]
    rw [hnorm_eq]
    exact le_sSup ⟨a, ha_mem, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩
    have ha_lip : afLipSeminorm seq E β a ≤ 1 :=
      (CStarAlgebra.ExtendedLipSeminorm.mem_selfAdjointUnitBall_iff.mp ha).2
    have hdiff_le : ‖a - (E n a : A)‖ ≤ β n :=
      norm_sub_expectation_le_of_afLipSeminorm_le_one seq E hβ_pos ha_lip n
    have hE_eq : μ (E n a : A) = ν (E n a : A) := hagree (E n a : A) (E n a).2
    have hsub : μ a - ν a = μ (a - (E n a : A)) - ν (a - (E n a : A)) := by
      rw [map_sub, map_sub, hE_eq]
      ring
    have hbound : ‖μ a - ν a‖ ≤ 2 * β n := by
      calc ‖μ a - ν a‖
        _ = ‖μ (a - (E n a : A)) - ν (a - (E n a : A))‖ := by rw [hsub]
        _ ≤ ‖μ (a - (E n a : A))‖ + ‖ν (a - (E n a : A))‖ := norm_sub_le _ _
        _ ≤ ‖a - (E n a : A)‖ + ‖a - (E n a : A)‖ :=
            add_le_add (TauCeti.norm_apply_le_of_mem_stateSpace hμ _)
              (TauCeti.norm_apply_le_of_mem_stateSpace hν _)
        _ ≤ β n + β n := add_le_add hdiff_le hdiff_le
        _ = 2 * β n := by ring
    dsimp only
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm]
    exact ENNReal.ofReal_le_ofReal hbound

/-- Real-valued two-sided Monge–Kantorovich distance bounds between states agreeing on a stage
subalgebra `seq n` (`\label{t:state-calc}`, `main3.tex:384-387`). -/
theorem mongeKantorovichDist_state_calc_bounds (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {β : ℕ → ℝ} (hβ_pos : ∀ k, 0 < β k)
    {φ : ℕ → A} {n : ℕ} (hφ_sa : IsSelfAdjoint (φ n))
    (hφ_lip : afLipSeminorm seq E β (φ n) = (ENNReal.ofReal (β n))⁻¹)
    {μ ν : WeakDual ℂ A} (hμ : μ ∈ TauCeti.stateSpace A) (hν : ν ∈ TauCeti.stateSpace A)
    (hagree : ∀ a ∈ seq n, μ a = ν a) :
    β n * ‖μ (φ n) - ν (φ n)‖ ≤
      PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist
        (afLipSeminorm seq E β) ⟨μ, hμ⟩ ⟨ν, hν⟩ ∧
    PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist
        (afLipSeminorm seq E β) ⟨μ, hμ⟩ ⟨ν, hν⟩ ≤ 2 * β n := by
  obtain ⟨hlo, hhi⟩ :=
    mongeKantorovichEDist_state_calc_bounds seq E hβ_pos hφ_sa hφ_lip hμ hν hagree
  have hfin : (afLipSeminorm seq E β).mongeKantorovichEDist μ ν ≠ ⊤ :=
    (hhi.trans_lt ENNReal.ofReal_lt_top).ne
  rw [PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist_def]
  constructor
  · calc β n * ‖μ (φ n) - ν (φ n)‖
      _ = (ENNReal.ofReal (β n * ‖μ (φ n) - ν (φ n)‖)).toReal :=
          (ENNReal.toReal_ofReal (mul_nonneg (hβ_pos n).le (norm_nonneg _))).symm
      _ ≤ ((afLipSeminorm seq E β).mongeKantorovichEDist μ ν).toReal :=
          ENNReal.toReal_mono hfin hlo
  · calc ((afLipSeminorm seq E β).mongeKantorovichEDist μ ν).toReal
      _ ≤ (ENNReal.ofReal (2 * β n)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
      _ = 2 * β n := ENNReal.toReal_ofReal (by linarith [hβ_pos n])

/-- Exact Monge–Kantorovich extended distance equality when $\mu(\varphi_n) = -\nu(\varphi_n)$
and $\|\mu(\varphi_n)\| = 1$ (sharp repaired corollary of `\label{t:state-calc}`,
`main3.tex:388-391`). -/
theorem mongeKantorovichEDist_state_calc_eq_two_mul (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {β : ℕ → ℝ} (hβ_pos : ∀ k, 0 < β k)
    {φ : ℕ → A} {n : ℕ} (hφ_sa : IsSelfAdjoint (φ n))
    (hφ_lip : afLipSeminorm seq E β (φ n) = (ENNReal.ofReal (β n))⁻¹)
    {μ ν : WeakDual ℂ A} (hμ : μ ∈ TauCeti.stateSpace A) (hν : ν ∈ TauCeti.stateSpace A)
    (hagree : ∀ a ∈ seq n, μ a = ν a)
    (hneg : μ (φ n) = -ν (φ n)) (hnorm : ‖μ (φ n)‖ = 1) :
    (afLipSeminorm seq E β).mongeKantorovichEDist μ ν = ENNReal.ofReal (2 * β n) := by
  obtain ⟨hlo, hhi⟩ :=
    mongeKantorovichEDist_state_calc_bounds seq E hβ_pos hφ_sa hφ_lip hμ hν hagree
  have hsub : μ (φ n) - ν (φ n) = (2 : ℂ) * μ (φ n) := by
    have hνeq : ν (φ n) = -μ (φ n) := by rw [hneg, neg_neg]
    rw [hνeq]
    ring
  have hnorm_sub : ‖μ (φ n) - ν (φ n)‖ = 2 := by
    rw [hsub, norm_mul, Complex.norm_ofNat, hnorm, mul_one]
  rw [hnorm_sub, mul_comm] at hlo
  exact le_antisymm hhi hlo

/-- Exact real-valued Monge–Kantorovich distance equality when $\mu(\varphi_n) = -\nu(\varphi_n)$
and $\|\mu(\varphi_n)\| = 1$ (sharp repaired corollary of `\label{t:state-calc}`,
`main3.tex:388-391`). -/
theorem mongeKantorovichDist_state_calc_eq_two_mul (seq : ℕ → StarSubalgebra ℂ A)
    [∀ k, IsClosed ((seq k : StarSubalgebra ℂ A) : Set A)]
    (E : ∀ k, TauCeti.CStarConditionalExpectation (seq k).subtype)
    {β : ℕ → ℝ} (hβ_pos : ∀ k, 0 < β k)
    {φ : ℕ → A} {n : ℕ} (hφ_sa : IsSelfAdjoint (φ n))
    (hφ_lip : afLipSeminorm seq E β (φ n) = (ENNReal.ofReal (β n))⁻¹)
    {μ ν : WeakDual ℂ A} (hμ : μ ∈ TauCeti.stateSpace A) (hν : ν ∈ TauCeti.stateSpace A)
    (hagree : ∀ a ∈ seq n, μ a = ν a)
    (hneg : μ (φ n) = -ν (φ n)) (hnorm : ‖μ (φ n)‖ = 1) :
    PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist
      (afLipSeminorm seq E β) ⟨μ, hμ⟩ ⟨ν, hν⟩ = 2 * β n := by
  rw [PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist_def,
    mongeKantorovichEDist_state_calc_eq_two_mul seq E hβ_pos hφ_sa hφ_lip hμ hν hagree hneg hnorm,
    ENNReal.toReal_ofReal (by linarith [hβ_pos n])]

end StateCalc

/-! ### 2. The $\tau_v$-Preserving Conditional Expectations on $C(\overline{\mathbb{N}})$ -/

section QuantizedExpectations

/-- The $0$-indexed AF filtration $\mathcal{C}_{k+1}$ of $C(\overline{\mathbb{N}}, \mathbb{C})$,
starting at $\mathcal{C}_1 = \mathbb{C} \mathds{1}$. -/
def quantizedAFSeq (k : ℕ) : StarSubalgebra ℂ C(QuantizedInterval, ℂ) :=
  quantizedStageSubalgebra (k + 1)

/-- Definitional unfolding of `quantizedAFSeq`. -/
theorem quantizedAFSeq_def (k : ℕ) : quantizedAFSeq k = quantizedStageSubalgebra (k + 1) := by
  rfl

/-- Membership characterization for `quantizedAFSeq k`. -/
@[simp, grind =]
theorem mem_quantizedAFSeq_iff {k : ℕ} {f : C(QuantizedInterval, ℂ)} :
    f ∈ quantizedAFSeq k ↔
      ∀ x : QuantizedInterval, (x : ℝ) ≤ 1 / 2 ^ k → f (quantizedInvPow k) = f x := by
  simp [quantizedAFSeq]

/-- The base stage `quantizedAFSeq 0` equals the scalar subalgebra $\mathbb{C} \mathds{1}$. -/
theorem quantizedAFSeq_zero_eq_bot : quantizedAFSeq 0 = ⊥ :=
  quantizedStageSubalgebra_one_eq_bot

/-- The $0$-indexed AF filtration `quantizedAFSeq` is monotone. -/
theorem monotone_quantizedAFSeq : Monotone quantizedAFSeq := by
  intro j k hjk
  exact monotone_quantizedStageSubalgebra (Nat.add_le_add_right hjk 1)

/-- Each stage `quantizedStageSubalgebra m` is norm-closed in
$C(\overline{\mathbb{N}}, \mathbb{C})$. -/
instance instIsClosedQuantizedStageSubalgebra (m : ℕ) :
    IsClosed ((quantizedStageSubalgebra m : StarSubalgebra ℂ C(QuantizedInterval, ℂ)) :
      Set C(QuantizedInterval, ℂ)) :=
  isClosed_quantizedStageSubalgebra m

/-- Each stage `quantizedAFSeq k` is norm-closed in $C(\overline{\mathbb{N}}, \mathbb{C})$. -/
instance instIsClosedQuantizedAFSeq (k : ℕ) :
    IsClosed ((quantizedAFSeq k : StarSubalgebra ℂ C(QuantizedInterval, ℂ)) :
      Set C(QuantizedInterval, ℂ)) :=
  isClosed_quantizedStageSubalgebra (k + 1)

/-- Each stage `quantizedAFSeq k` is finite-dimensional over $\mathbb{C}$. -/
instance instFiniteDimensionalQuantizedAFSeq (k : ℕ) :
    FiniteDimensional ℂ (quantizedAFSeq k) :=
  finiteDimensional_quantizedStageSubalgebra (k + 1)

/-- The union $\bigcup_{k \in \mathbb{N}} \mathcal{C}_{k+1}$ is norm-dense in
$C(\overline{\mathbb{N}}, \mathbb{C})$. -/
theorem dense_iUnion_quantizedAFSeq :
    Dense (⋃ k : ℕ, (quantizedAFSeq k : Set C(QuantizedInterval, ℂ))) := by
  have heq : (⋃ k : ℕ, (quantizedAFSeq k : Set C(QuantizedInterval, ℂ))) =
      ⋃ n : ℕ, (quantizedStageSubalgebra n : Set C(QuantizedInterval, ℂ)) := by
    ext f
    simp only [Set.mem_iUnion, SetLike.mem_coe, quantizedAFSeq_def]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, hk⟩
    · rintro ⟨n, hn⟩
      cases n with
      | zero =>
        rw [quantizedStageSubalgebra_zero_eq_bot, ← quantizedStageSubalgebra_one_eq_bot] at hn
        exact ⟨0, hn⟩
      | succ k =>
        exact ⟨k, hn⟩
  rw [heq]
  exact dense_iUnion_quantizedStageSubalgebra

private theorem summable_quantizedTailAvg (m : ℕ) (f : C(QuantizedInterval, ℂ)) :
    Summable (fun j : ℕ ↦ (dyadicWeight (j + 1) : ℂ) * f (quantizedInvPow (m - 1 + j))) := by
  refine Summable.of_norm_bounded (g := fun j : ℕ ↦ dyadicWeight (j + 1) * ‖f‖)
    (hasSum_dyadicWeight.summable.mul_right ‖f‖) fun j ↦ ?_
  have hw : 0 ≤ dyadicWeight (j + 1) := (dyadicWeight_pos (j + 1) (Nat.succ_pos j)).le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left
    (ContinuousMap.norm_coe_le_norm f (quantizedInvPow (m - 1 + j))) hw

/-- The conditional tail average of `f : C(QuantizedInterval, ℂ)` on the tail
$\{x \in \overline{\mathbb{N}} : x \le 1 / 2^{m-1}\}$ with respect to the dyadic tracial weight
$v_n = 2^{-n}$. -/
noncomputable def quantizedTailAvg (m : ℕ) (f : C(QuantizedInterval, ℂ)) : ℂ :=
  ∑' j : ℕ, (dyadicWeight (j + 1) : ℂ) * f (quantizedInvPow (m - 1 + j))

/-- Definitional unfolding of `quantizedTailAvg`. -/
theorem quantizedTailAvg_def (m : ℕ) (f : C(QuantizedInterval, ℂ)) :
    quantizedTailAvg m f =
      ∑' j : ℕ, (dyadicWeight (j + 1) : ℂ) * f (quantizedInvPow (m - 1 + j)) := by
  rfl

/-- At stage $m = 1$, `quantizedTailAvg 1` coincides with `dyadicTracialFunctional`. -/
@[simp, grind =]
theorem quantizedTailAvg_one_stage (f : C(QuantizedInterval, ℂ)) :
    quantizedTailAvg 1 f = dyadicTracialFunctional f := by
  simp [quantizedTailAvg_def]

/-- At stage $m = 0$, `quantizedTailAvg 0` coincides with `dyadicTracialFunctional`. -/
@[simp, grind =]
theorem quantizedTailAvg_zero_stage (f : C(QuantizedInterval, ℂ)) :
    quantizedTailAvg 0 f = dyadicTracialFunctional f := by
  simp [quantizedTailAvg_def]

/-- `quantizedTailAvg m` maps the constant function $1$ to $1$. -/
@[simp, grind =]
theorem quantizedTailAvg_one (m : ℕ) : quantizedTailAvg m 1 = 1 := by
  simp only [quantizedTailAvg_def, ContinuousMap.one_apply, mul_one, ← Complex.ofReal_tsum]
  rw [hasSum_dyadicWeight.tsum_eq, Complex.ofReal_one]

/-- `quantizedTailAvg m` is additive. -/
theorem quantizedTailAvg_add (m : ℕ) (f g : C(QuantizedInterval, ℂ)) :
    quantizedTailAvg m (f + g) = quantizedTailAvg m f + quantizedTailAvg m g := by
  simp only [quantizedTailAvg_def, ContinuousMap.add_apply, mul_add]
  exact (summable_quantizedTailAvg m f).tsum_add (summable_quantizedTailAvg m g)

/-- `quantizedTailAvg m` is $\mathbb{C}$-homogeneous. -/
theorem quantizedTailAvg_smul (m : ℕ) (c : ℂ) (f : C(QuantizedInterval, ℂ)) :
    quantizedTailAvg m (c • f) = c * quantizedTailAvg m f := by
  simp only [quantizedTailAvg_def, ContinuousMap.smul_apply, smul_eq_mul]
  have h : (fun j : ℕ ↦ (dyadicWeight (j + 1) : ℂ) * (c * f (quantizedInvPow (m - 1 + j)))) =
      fun j : ℕ ↦ c * ((dyadicWeight (j + 1) : ℂ) * f (quantizedInvPow (m - 1 + j))) := by
    ext j; ring
  rw [h, tsum_mul_left]

/-- `quantizedTailAvg m` preserves positivity. -/
theorem quantizedTailAvg_nonneg (m : ℕ) {f : C(QuantizedInterval, ℂ)} (hf : 0 ≤ f) :
    0 ≤ quantizedTailAvg m f := by
  rw [quantizedTailAvg_def]
  have hterm : ∀ j : ℕ,
      (dyadicWeight (j + 1) : ℂ) * f (quantizedInvPow (m - 1 + j)) =
        ((dyadicWeight (j + 1) * (f (quantizedInvPow (m - 1 + j))).re : ℝ) : ℂ) := by
    intro j
    have hfj : 0 ≤ f (quantizedInvPow (m - 1 + j)) := hf (quantizedInvPow (m - 1 + j))
    rw [Complex.nonneg_iff] at hfj
    apply Complex.ext
    · simp
    · simp [hfj.2.symm]
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.nonneg_iff]
  refine ⟨tsum_nonneg fun j ↦ ?_, rfl⟩
  have hfj : 0 ≤ f (quantizedInvPow (m - 1 + j)) := hf (quantizedInvPow (m - 1 + j))
  rw [Complex.nonneg_iff] at hfj
  exact mul_nonneg (dyadicWeight_pos (j + 1) (Nat.succ_pos j)).le hfj.1

/-- For $b \in \mathcal{C}_m$, `quantizedTailAvg m` factors out $b(1 / 2^{m-1})$ on the left. -/
theorem quantizedTailAvg_mul_of_mem_left {m : ℕ} {b f : C(QuantizedInterval, ℂ)}
    (hb : b ∈ quantizedStageSubalgebra m) :
    quantizedTailAvg m (b * f) = b (quantizedInvPow (m - 1)) * quantizedTailAvg m f := by
  rw [quantizedTailAvg_def, quantizedTailAvg_def]
  have hterm : ∀ j : ℕ,
      (dyadicWeight (j + 1) : ℂ) * (b * f) (quantizedInvPow (m - 1 + j)) =
        b (quantizedInvPow (m - 1)) *
          ((dyadicWeight (j + 1) : ℂ) * f (quantizedInvPow (m - 1 + j))) := by
    intro j
    have hle : (quantizedInvPow (m - 1 + j) : ℝ) ≤ 1 / 2 ^ (m - 1) := by
      simpa only [coe_quantizedInvPow] using
        quantizedInvPow_le_iff.mpr (Nat.le_add_right (m - 1) j)
    have hbeq : b (quantizedInvPow (m - 1 + j)) = b (quantizedInvPow (m - 1)) :=
      ((mem_quantizedStageSubalgebra_iff.mp hb) _ hle).symm
    simp only [ContinuousMap.mul_apply, hbeq]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]

/-- For $b \in \mathcal{C}_m$, `quantizedTailAvg m` factors out $b(1 / 2^{m-1})$ on the right. -/
theorem quantizedTailAvg_mul_of_mem_right {m : ℕ} {f b : C(QuantizedInterval, ℂ)}
    (hb : b ∈ quantizedStageSubalgebra m) :
    quantizedTailAvg m (f * b) = quantizedTailAvg m f * b (quantizedInvPow (m - 1)) := by
  rw [mul_comm f b, quantizedTailAvg_mul_of_mem_left hb, mul_comm]

/-- For $f \in \mathcal{C}_m$, `quantizedTailAvg m f` recovers $f(1 / 2^{m-1})$. -/
theorem quantizedTailAvg_of_mem {m : ℕ} {f : C(QuantizedInterval, ℂ)}
    (hf : f ∈ quantizedStageSubalgebra m) :
    quantizedTailAvg m f = f (quantizedInvPow (m - 1)) := by
  simpa using quantizedTailAvg_mul_of_mem_left (f := 1) hf

/-- Rescaling identity relating `quantizedTailAvg m f` to the dyadic tail sum for $m \ge 1$. -/
theorem two_zpow_mul_quantizedTailAvg {m : ℕ} (hm : 1 ≤ m) (f : C(QuantizedInterval, ℂ)) :
    (((2 : ℝ) ^ (-((m - 1 : ℕ) : ℤ)) : ℝ) : ℂ) * quantizedTailAvg m f =
      ∑' j : ℕ, (dyadicWeight (m + j) : ℂ) * f (quantizedInvPow (m - 1 + j)) := by
  rw [quantizedTailAvg_def, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have hweight : ((2 : ℝ) ^ (-((m - 1 : ℕ) : ℤ))) * dyadicWeight (j + 1) =
      dyadicWeight (m + j) := by
    rw [dyadicWeight_eq_inv_pow, dyadicWeight_eq_inv_pow, zpow_neg, zpow_natCast]
    have hadd : m - 1 + (j + 1) = m + j := by omega
    rw [← hadd, pow_add]
    ring
  rw [← mul_assoc, ← Complex.ofReal_mul, hweight]

private noncomputable def quantizedStageExpectationFun (m : ℕ)
    (f : C(QuantizedInterval, ℂ)) : C(QuantizedInterval, ℂ) where
  toFun x := if (x : ℝ) ≤ 1 / 2 ^ (m - 1) then quantizedTailAvg m f else f x
  continuous_toFun := by
    rw [continuous_quantizedInterval_iff]
    have h0 : (if (quantizedZero : ℝ) ≤ 1 / 2 ^ (m - 1) then quantizedTailAvg m f
        else f quantizedZero) = quantizedTailAvg m f :=
      ite_eq_left_iff.mpr fun h ↦ absurd (by simp only [coe_quantizedZero]; positivity) h
    rw [h0]
    refine tendsto_atTop_of_eventually_const (i₀ := m - 1) fun k hk ↦ ?_
    have hle : (quantizedInvPow k : ℝ) ≤ 1 / 2 ^ (m - 1) := by
      simpa only [coe_quantizedInvPow] using quantizedInvPow_le_iff.mpr hk
    exact ite_eq_left_iff.mpr fun h ↦ absurd hle h

private theorem quantizedStageExpectationFun_mem (m : ℕ) (f : C(QuantizedInterval, ℂ)) :
    quantizedStageExpectationFun m f ∈ quantizedStageSubalgebra m := by
  rw [mem_quantizedStageSubalgebra_iff]
  intro x hx
  have h1 : (quantizedInvPow (m - 1) : ℝ) ≤ 1 / 2 ^ (m - 1) := by
    rw [coe_quantizedInvPow]
  change (if (quantizedInvPow (m - 1) : ℝ) ≤ 1 / 2 ^ (m - 1) then quantizedTailAvg m f
      else f (quantizedInvPow (m - 1))) =
    if (x : ℝ) ≤ 1 / 2 ^ (m - 1) then quantizedTailAvg m f else f x
  rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- The unique `dyadicTracialFunctional`-preserving $C^*$-conditional expectation
$E_m : C(\overline{\mathbb{N}}, \mathbb{C}) \to \mathcal{C}_m$ onto `quantizedStageSubalgebra m`. -/
noncomputable def quantizedStageExpectation (m : ℕ) :
    TauCeti.CStarConditionalExpectation (quantizedStageSubalgebra m).subtype :=
  let toPos : C(QuantizedInterval, ℂ) →ₚ[ℂ] quantizedStageSubalgebra m :=
    PositiveLinearMap.mk₀
      { toFun := fun f ↦ ⟨quantizedStageExpectationFun m f, quantizedStageExpectationFun_mem m f⟩
        map_add' := fun f g ↦ by
          apply Subtype.ext
          ext x
          change (if (x : ℝ) ≤ 1 / 2 ^ (m - 1) then quantizedTailAvg m (f + g) else (f + g) x) =
            (if (x : ℝ) ≤ 1 / 2 ^ (m - 1) then quantizedTailAvg m f else f x) +
            (if (x : ℝ) ≤ 1 / 2 ^ (m - 1) then quantizedTailAvg m g else g x)
          split_ifs
          · exact quantizedTailAvg_add m f g
          · rfl
        map_smul' := fun c f ↦ by
          apply Subtype.ext
          ext x
          change (if (x : ℝ) ≤ 1 / 2 ^ (m - 1) then quantizedTailAvg m (c • f) else (c • f) x) =
            c * (if (x : ℝ) ≤ 1 / 2 ^ (m - 1) then quantizedTailAvg m f else f x)
          split_ifs
          · exact quantizedTailAvg_smul m c f
          · rfl }
      (fun f hf ↦ by
        change (0 : C(QuantizedInterval, ℂ)) ≤ quantizedStageExpectationFun m f
        intro x
        change 0 ≤ if (x : ℝ) ≤ 1 / 2 ^ (m - 1) then quantizedTailAvg m f else f x
        split_ifs
        · exact quantizedTailAvg_nonneg m hf
        · exact hf x)
  { toPositiveLinearMap := toPos
    map_one' := by
      apply Subtype.ext
      ext x
      change (if (x : ℝ) ≤ 1 / 2 ^ (m - 1) then quantizedTailAvg m 1 else (1 : C(_, ℂ)) x) = 1
      split_ifs
      · exact quantizedTailAvg_one m
      · rfl
    map_mul_left' := fun b a ↦ by
      apply Subtype.ext
      ext x
      change (if (x : ℝ) ≤ 1 / 2 ^ (m - 1) then
          quantizedTailAvg m ((b : C(QuantizedInterval, ℂ)) * a)
          else ((b : C(QuantizedInterval, ℂ)) * a) x) =
        (b : C(QuantizedInterval, ℂ)) x *
          (if (x : ℝ) ≤ 1 / 2 ^ (m - 1) then quantizedTailAvg m a else a x)
      split_ifs with hx
      · rw [quantizedTailAvg_mul_of_mem_left b.2,
          (mem_quantizedStageSubalgebra_iff.mp b.2) x hx]
      · rfl
    map_mul_right' := fun a b ↦ by
      apply Subtype.ext
      ext x
      change (if (x : ℝ) ≤ 1 / 2 ^ (m - 1) then
          quantizedTailAvg m (a * (b : C(QuantizedInterval, ℂ)))
          else (a * (b : C(QuantizedInterval, ℂ))) x) =
        (if (x : ℝ) ≤ 1 / 2 ^ (m - 1) then quantizedTailAvg m a else a x) *
          (b : C(QuantizedInterval, ℂ)) x
      split_ifs with hx
      · rw [quantizedTailAvg_mul_of_mem_right b.2,
          (mem_quantizedStageSubalgebra_iff.mp b.2) x hx]
      · rfl }

/-- Evaluation of `quantizedStageExpectation m f` at a point $x \le 1 / 2^{m-1}$. -/
theorem quantizedStageExpectation_apply_of_le {m : ℕ} (f : C(QuantizedInterval, ℂ))
    {x : QuantizedInterval} (hx : (x : ℝ) ≤ 1 / 2 ^ (m - 1)) :
    (quantizedStageExpectation m f : C(QuantizedInterval, ℂ)) x = quantizedTailAvg m f := by
  change (if (x : ℝ) ≤ 1 / 2 ^ (m - 1) then quantizedTailAvg m f else f x) =
    quantizedTailAvg m f
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Evaluation of `quantizedStageExpectation m f` at a point $x > 1 / 2^{m-1}$. -/
theorem quantizedStageExpectation_apply_of_gt {m : ℕ} (f : C(QuantizedInterval, ℂ))
    {x : QuantizedInterval} (hx : 1 / 2 ^ (m - 1) < (x : ℝ)) :
    (quantizedStageExpectation m f : C(QuantizedInterval, ℂ)) x = f x := by
  change (if (x : ℝ) ≤ 1 / 2 ^ (m - 1) then quantizedTailAvg m f else f x) = f x
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

/-- At stage $m = 0$, `quantizedStageExpectation 0` is the scalar expectation
$f \mapsto \tau_v(f) \cdot \mathds{1}$. -/
theorem quantizedStageExpectation_zero (f : C(QuantizedInterval, ℂ)) :
    (quantizedStageExpectation 0 f : C(QuantizedInterval, ℂ)) =
      dyadicTracialFunctional f • (1 : C(QuantizedInterval, ℂ)) := by
  ext x
  have hx : (x : ℝ) ≤ 1 / 2 ^ (0 - 1) := by
    simpa using quantizedInterval_coe_le_one x
  rw [quantizedStageExpectation_apply_of_le f hx, quantizedTailAvg_zero_stage]
  simp

private theorem summable_dyadic_eval (f : C(QuantizedInterval, ℂ)) :
    Summable (fun k : ℕ ↦ (dyadicWeight (k + 1) : ℂ) * f (quantizedInvPow k)) := by
  simpa [Nat.zero_add] using summable_quantizedTailAvg 1 f

/-- Each conditional expectation `quantizedStageExpectation m` preserves
`dyadicTracialFunctional`. -/
theorem quantizedStageExpectation_isTracePreserving (m : ℕ) :
    (quantizedStageExpectation m).IsTracePreserving dyadicTracialFunctional := by
  intro f
  change dyadicTracialFunctional (quantizedStageExpectation m f : C(QuantizedInterval, ℂ)) =
    dyadicTracialFunctional f
  rw [dyadicTracialFunctional_apply, dyadicTracialFunctional_apply]
  let r : ℕ := m - 1
  have hL := (summable_dyadic_eval (quantizedStageExpectation m f : C(QuantizedInterval, ℂ)))
    |>.sum_add_tsum_nat_add r
  have hR := (summable_dyadic_eval f).sum_add_tsum_nat_add r
  rw [← hL, ← hR]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k < r := Finset.mem_range.mp hk
    have hgt : 1 / 2 ^ (m - 1) < (quantizedInvPow k : ℝ) := by
      simpa only [coe_quantizedInvPow] using quantizedInvPow_lt_iff.mpr hkr
    rw [quantizedStageExpectation_apply_of_gt f hgt]
  · have hscale : ∀ j : ℕ,
        (dyadicWeight (j + r + 1) : ℂ) =
          (((1 / 2 ^ r : ℝ) : ℂ) * (dyadicWeight (j + 1) : ℂ)) := by
      intro j
      rw [← Complex.ofReal_mul]
      congr 1
      rw [dyadicWeight_eq_inv_pow, dyadicWeight_eq_inv_pow]
      have hpow : (2 : ℝ) ^ (j + r + 1) = (2 : ℝ) ^ r * (2 : ℝ) ^ (j + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      ring
    have hE_tail :
        (∑' j : ℕ, (dyadicWeight (j + r + 1) : ℂ) *
          (quantizedStageExpectation m f : C(QuantizedInterval, ℂ)) (quantizedInvPow (j + r))) =
        (((1 / 2 ^ r : ℝ) : ℂ) * quantizedTailAvg m f) := by
      have hterm : ∀ j : ℕ,
          (dyadicWeight (j + r + 1) : ℂ) *
            (quantizedStageExpectation m f : C(QuantizedInterval, ℂ)) (quantizedInvPow (j + r)) =
          (((1 / 2 ^ r : ℝ) : ℂ) * quantizedTailAvg m f) * (dyadicWeight (j + 1) : ℂ) := by
        intro j
        have hle : (quantizedInvPow (j + r) : ℝ) ≤ 1 / 2 ^ (m - 1) := by
          simpa only [coe_quantizedInvPow] using quantizedInvPow_le_iff.mpr (Nat.le_add_left r j)
        rw [quantizedStageExpectation_apply_of_le f hle, hscale j]
        ring
      simp_rw [hterm]
      rw [tsum_mul_left, ← Complex.ofReal_tsum, hasSum_dyadicWeight.tsum_eq,
        Complex.ofReal_one, mul_one]
    have hf_tail :
        (∑' j : ℕ, (dyadicWeight (j + r + 1) : ℂ) * f (quantizedInvPow (j + r))) =
        (((1 / 2 ^ r : ℝ) : ℂ) * quantizedTailAvg m f) := by
      rw [quantizedTailAvg_def, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      rw [hscale j, Nat.add_comm j r]
      ring
    rw [hE_tail, hf_tail]

/-- The $0$-indexed conditional expectation $E_{k+1} : C(\overline{\mathbb{N}}, \mathbb{C}) \to
\mathcal{C}_{k+1}$ matching the filtration `quantizedAFSeq`. -/
noncomputable def quantizedAFExpectation (k : ℕ) :
    TauCeti.CStarConditionalExpectation (quantizedAFSeq k).subtype :=
  quantizedStageExpectation (k + 1)

/-- Evaluation formula for `quantizedAFExpectation`. -/
@[simp, grind =]
theorem quantizedAFExpectation_apply (k : ℕ) (f : C(QuantizedInterval, ℂ)) :
    (quantizedAFExpectation k f : C(QuantizedInterval, ℂ)) =
      (quantizedStageExpectation (k + 1) f : C(QuantizedInterval, ℂ)) := by
  rfl

/-- Every conditional expectation `quantizedAFExpectation k` preserves `dyadicTracialFunctional`. -/
theorem quantizedAFExpectation_isTracePreserving (k : ℕ) :
    (quantizedAFExpectation k).IsTracePreserving dyadicTracialFunctional :=
  quantizedStageExpectation_isTracePreserving (k + 1)

/-- For $n + 1 \le m$, $\varphi_n \in \mathcal{C}_m$, so $E_m(\varphi_n) = \varphi_n$
(`main3.tex:592`). -/
theorem quantizedStageExpectation_phiFunc_eq_self {m n : ℕ} (hmn : n + 1 ≤ m) :
    (quantizedStageExpectation m (phiFunc n) : C(QuantizedInterval, ℂ)) = phiFunc n := by
  have hmem : phiFunc n ∈ quantizedStageSubalgebra m :=
    phiFunc_mem_quantizedStageSubalgebra hmn
  simpa using congrArg Subtype.val
    ((quantizedStageExpectation m).map_inclusion ⟨phiFunc n, hmem⟩)

/-- For $1 \le m \le n$, $E_m(\varphi_n) = 0$ by orthogonality of $\varphi_n$ to
$\mathcal{C}_m = \mathrm{span}\{\varphi_0, \ldots, \varphi_{m-1}\}$ with respect to $\tau_v$
(`main3.tex:601-606`). -/
theorem quantizedStageExpectation_phiFunc_eq_zero {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (quantizedStageExpectation m (phiFunc n) : C(QuantizedInterval, ℂ)) = 0 := by
  let g : quantizedStageSubalgebra m := quantizedStageExpectation m (phiFunc n)
  let B := orthogonalBasis_quantizedStageSubalgebra hm
  have hcoeff : ∀ i : Fin m, B.repr g i = 0 := by
    intro i
    have horth : dyadicTracialFunctional (star (phiFunc i.1) * (g : C(QuantizedInterval, ℂ))) =
        0 := by
      let bi : quantizedStageSubalgebra m := B i
      have hbi : (bi : C(QuantizedInterval, ℂ)) = phiFunc i.1 :=
        orthogonalBasis_quantizedStageSubalgebra_apply hm i
      have htrace :
          dyadicTracialFunctional (star (bi : C(QuantizedInterval, ℂ)) *
            (g : C(QuantizedInterval, ℂ))) =
          dyadicTracialFunctional (star (bi : C(QuantizedInterval, ℂ)) * phiFunc n) := by
        change dyadicTracialFunctional
          ((quantizedStageSubalgebra m).subtype (star bi) *
            (quantizedStageSubalgebra m).subtype (quantizedStageExpectation m (phiFunc n))) = _
        rw [← map_mul (quantizedStageSubalgebra m).subtype,
          ← (quantizedStageExpectation m).map_mul_left,
          quantizedStageExpectation_isTracePreserving m]
        rfl
      rw [← hbi, htrace, hbi]
      exact dyadicTracialFunctional_star_phiFunc_mul_phiFunc_of_ne
        (Nat.ne_of_lt (lt_of_lt_of_le i.2 hmn))
    have hexp : (g : C(QuantizedInterval, ℂ)) = ∑ j : Fin m, B.repr g j • phiFunc j.1 := by
      have hsum : g = ∑ j : Fin m, B.repr g j • B j := (B.sum_repr g).symm
      have hval := congrArg (quantizedStageSubalgebra m).subtype hsum
      simp only [map_sum, map_smul, StarSubalgebra.coe_subtype] at hval
      refine hval.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [show (B j : C(QuantizedInterval, ℂ)) = phiFunc j.1 from
        orthogonalBasis_quantizedStageSubalgebra_apply hm j]
    have heval :
        dyadicTracialFunctional (star (phiFunc i.1) * (g : C(QuantizedInterval, ℂ))) =
          B.repr g i * dyadicTracialFunctional (star (phiFunc i.1) * phiFunc i.1) := by
      rw [hexp, Finset.mul_sum, map_sum]
      rw [Finset.sum_eq_single i]
      · rw [mul_smul_comm, map_smul, smul_eq_mul]
      · intro j _ hji
        rw [mul_smul_comm, map_smul, smul_eq_mul,
          dyadicTracialFunctional_star_phiFunc_mul_phiFunc_of_ne (Fin.val_ne_of_ne hji.symm),
          mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [heval] at horth
    exact (mul_eq_zero.mp horth).resolve_right
      (dyadicTracialFunctional_star_phiFunc_mul_self_ne_zero i.1)
  have hg_zero : g = 0 := by
    rw [← B.sum_repr g]
    simp [hcoeff]
  exact congrArg Subtype.val hg_zero

end QuantizedExpectations

/-! ### 3. Coordinate Polynomial Example on $C(\overline{\mathbb{N}})$ -/

section CoordinateExample

/-- The coordinate polynomial $p_1(x) = x$ in $C(\overline{\mathbb{N}}, \mathbb{C})$
(`main3.tex:349`). -/
noncomputable def identityCoordFunc : C(QuantizedInterval, ℂ) :=
  ⟨fun x ↦ ((x : ℝ) : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩

/-- Pointwise evaluation of `identityCoordFunc`. -/
@[simp, grind =]
theorem identityCoordFunc_apply (x : QuantizedInterval) :
    identityCoordFunc x = ((x : ℝ) : ℂ) := by
  rfl

/-- `identityCoordFunc` is self-adjoint in $C(\overline{\mathbb{N}}, \mathbb{C})$. -/
theorem isSelfAdjoint_identityCoordFunc : IsSelfAdjoint identityCoordFunc := by
  ext x
  simp

/-- The coordinate polynomial $p_1$ does not belong to
$\bigcup_{k \in \mathbb{N}} \mathcal{C}_{k+1}$ (`main3.tex:349`). -/
theorem identityCoordFunc_not_mem_iUnion_quantizedAFSeq :
    identityCoordFunc ∉ ⋃ k : ℕ, (quantizedAFSeq k : Set C(QuantizedInterval, ℂ)) := by
  intro hmem
  rw [Set.mem_iUnion] at hmem
  rcases hmem with ⟨k, hk⟩
  rw [SetLike.mem_coe, mem_quantizedAFSeq_iff] at hk
  have h0le : (quantizedZero : ℝ) ≤ 1 / 2 ^ k := by
    rw [coe_quantizedZero]
    positivity
  have heq := hk quantizedZero h0le
  simp only [identityCoordFunc_apply, coe_quantizedInvPow, coe_quantizedZero] at heq
  have heq' : (1 / 2 ^ k : ℝ) = 0 := Complex.ofReal_inj.mp heq
  have hpos : (0 : ℝ) < 1 / 2 ^ k := by positivity
  linarith

/-- For the adapted sequence $\beta_{p_1}$, $L_{\beta_{p_1}}(p_1) = 1$ (`main3.tex:354-356`). -/
theorem afLipSeminorm_betaSeq_identityCoordFunc :
    afLipSeminorm quantizedAFSeq quantizedAFExpectation
      (betaSeq quantizedAFSeq quantizedAFExpectation identityCoordFunc) identityCoordFunc = 1 :=
  afLipSeminorm_betaSeq_self quantizedAFSeq quantizedAFExpectation
    identityCoordFunc_not_mem_iUnion_quantizedAFSeq

/-- For the squared sequence $\beta_{p_1}^\infty$, $L_{\beta_{p_1}^\infty}(p_1) = \infty$
(`main3.tex:350-352`). -/
theorem afLipSeminorm_betaInftySeq_identityCoordFunc :
    afLipSeminorm quantizedAFSeq quantizedAFExpectation
      (betaInftySeq quantizedAFSeq quantizedAFExpectation identityCoordFunc)
      identityCoordFunc = ⊤ :=
  afLipSeminorm_betaInftySeq_self quantizedAFSeq monotone_quantizedAFSeq
    dense_iUnion_quantizedAFSeq quantizedAFExpectation
    identityCoordFunc_not_mem_iUnion_quantizedAFSeq

/-- The classical metric Lipschitz seminorm
$L_{d_1}(f) = \sup_{x \ne y \in \overline{\mathbb{N}}} |f(x) - f(y)| / |x - y|$
on $C(\overline{\mathbb{N}}, \mathbb{C})$ (`main3.tex:361`). -/
noncomputable def classicalLipSeminorm (f : C(QuantizedInterval, ℂ)) : ℝ≥0∞ :=
  ⨆ (x : QuantizedInterval) (y : QuantizedInterval) (_ : x ≠ y),
    (‖f x - f y‖₊ : ℝ≥0∞) / ENNReal.ofReal |(x : ℝ) - (y : ℝ)|

/-- Definitional unfolding of `classicalLipSeminorm`. -/
theorem classicalLipSeminorm_def (f : C(QuantizedInterval, ℂ)) :
    classicalLipSeminorm f =
      ⨆ (x : QuantizedInterval) (y : QuantizedInterval) (_ : x ≠ y),
        (‖f x - f y‖₊ : ℝ≥0∞) / ENNReal.ofReal |(x : ℝ) - (y : ℝ)| := by
  rfl

/-- The coordinate polynomial $p_1$ has classical Lipschitz seminorm $L_{d_1}(p_1) = 1$
(`main3.tex:359`). -/
theorem classicalLipSeminorm_identityCoordFunc :
    classicalLipSeminorm identityCoordFunc = 1 := by
  rw [classicalLipSeminorm_def]
  apply le_antisymm
  · refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun hxy ↦ ?_
    have hpos : 0 < |(x : ℝ) - (y : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy))
    have hnum : (‖identityCoordFunc x - identityCoordFunc y‖₊ : ℝ≥0∞) =
        ENNReal.ofReal |(x : ℝ) - (y : ℝ)| := by
      rw [ENNReal.coe_nnreal_eq, coe_nnNorm, identityCoordFunc_apply, identityCoordFunc_apply,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnum, ENNReal.div_self (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]
  · have hne : quantizedInvPow 0 ≠ quantizedZero := quantizedInvPow_ne_quantizedZero 0
    have hpos : 0 < |(quantizedInvPow 0 : ℝ) - (quantizedZero : ℝ)| :=
      abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne))
    calc (1 : ℝ≥0∞)
      _ = ENNReal.ofReal |(quantizedInvPow 0 : ℝ) - (quantizedZero : ℝ)| /
            ENNReal.ofReal |(quantizedInvPow 0 : ℝ) - (quantizedZero : ℝ)| :=
          (ENNReal.div_self (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top).symm
      _ = (‖identityCoordFunc (quantizedInvPow 0) - identityCoordFunc quantizedZero‖₊ : ℝ≥0∞) /
            ENNReal.ofReal |(quantizedInvPow 0 : ℝ) - (quantizedZero : ℝ)| := by
          congr 1
          rw [ENNReal.coe_nnreal_eq, coe_nnNorm, identityCoordFunc_apply, identityCoordFunc_apply,
            ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ⨆ (x : QuantizedInterval) (y : QuantizedInterval) (_ : x ≠ y),
            (‖identityCoordFunc x - identityCoordFunc y‖₊ : ℝ≥0∞) /
              ENNReal.ofReal |(x : ℝ) - (y : ℝ)| :=
          le_iSup_of_le (quantizedInvPow 0)
            (le_iSup_of_le quantizedZero (le_iSup_of_le hne le_rfl))

end CoordinateExample

/-! ### 4. AF Lip-Seminorm on $C(\overline{\mathbb{N}})$ and Evaluation on $\varphi_n$ -/

section QuantizedAFLipSeminorm

/-- The $1$-indexed AF Lip-seminorm $L_\beta$ on $C(\overline{\mathbb{N}}, \mathbb{C})$ using the
dyadic conditional expectations $E_1, E_2, \ldots$ onto $\mathcal{C}_1, \mathcal{C}_2, \ldots$. -/
noncomputable def quantizedAFLipSeminorm (β : ℕ → ℝ) :
    CStarAlgebra.ExtendedLipSeminorm C(QuantizedInterval, ℂ) :=
  afLipSeminorm quantizedAFSeq quantizedAFExpectation (fun k ↦ β (k + 1))

/-- Definitional unfolding of `quantizedAFLipSeminorm`. -/
theorem quantizedAFLipSeminorm_def (β : ℕ → ℝ) :
    quantizedAFLipSeminorm β =
      afLipSeminorm quantizedAFSeq quantizedAFExpectation (fun k ↦ β (k + 1)) := by
  rfl

/-- Evaluation formula for `quantizedAFLipSeminorm`. -/
@[simp, grind =]
theorem quantizedAFLipSeminorm_apply (β : ℕ → ℝ) (f : C(QuantizedInterval, ℂ)) :
    quantizedAFLipSeminorm β f =
      ⨆ k : ℕ,
        (‖f - (quantizedStageExpectation (k + 1) f : C(QuantizedInterval, ℂ))‖₊ : ℝ≥0∞) /
          ENNReal.ofReal (β (k + 1)) := by
  rw [quantizedAFLipSeminorm_def, afLipSeminorm_apply]
  simp only [quantizedAFExpectation_apply]

/-- For any positive sequence $\beta$ with $\beta(n) \to 0$, `quantizedAFLipSeminorm β` is a closed
$L$-seminorm on $C(\overline{\mathbb{N}}, \mathbb{C})$. -/
theorem isClosedLSeminorm_quantizedAFLipSeminorm {β : ℕ → ℝ}
    (hβ_pos : ∀ n ≥ 1, 0 < β n) (hβ_lim : Filter.Tendsto β Filter.atTop (nhds 0)) :
    IsClosedLSeminorm (quantizedAFLipSeminorm β) := by
  rw [quantizedAFLipSeminorm_def]
  exact isClosedLSeminorm_afLipSeminorm quantizedAFSeq quantizedAFSeq_zero_eq_bot
    monotone_quantizedAFSeq dense_iUnion_quantizedAFSeq dyadicTracialFunctional_isTracialState
    quantizedAFExpectation quantizedAFExpectation_isTracePreserving
    (fun k ↦ hβ_pos (k + 1) (Nat.succ_pos k))
    (hβ_lim.comp (Filter.tendsto_add_atTop_nat 1))

/-- For any non-increasing sequence $\beta$ on $\mathbb{N}_{\ge 1}$ and every $n \ge 1$,
$L_\beta(\varphi_n) = 1 / \beta(n)$ in $\mathbb{R}_{\ge 0}^\infty$ (`\label{l:}`,
`main3.tex:584-616`). -/
theorem quantizedAFLipSeminorm_phiFunc {β : ℕ → ℝ}
    (hβ_anti : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → β n ≤ β m)
    {n : ℕ} (hn : 1 ≤ n) :
    quantizedAFLipSeminorm β (phiFunc n) = (ENNReal.ofReal (β n))⁻¹ := by
  rw [quantizedAFLipSeminorm_apply]
  apply le_antisymm
  · refine iSup_le fun k ↦ ?_
    rcases le_or_gt (k + 1) n with hkn | hnk
    · rw [quantizedStageExpectation_phiFunc_eq_zero (Nat.succ_pos k) hkn, sub_zero,
        ENNReal.coe_nnreal_eq, coe_nnNorm, norm_phiFunc, ENNReal.ofReal_one, one_div]
      exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (hβ_anti (Nat.succ_pos k) hkn))
    · rw [quantizedStageExpectation_phiFunc_eq_self hnk, sub_self, nnNorm_zero, ENNReal.coe_zero,
        ENNReal.zero_div]
      exact bot_le
  · have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
    calc (ENNReal.ofReal (β n))⁻¹
      _ = (‖phiFunc n - (quantizedStageExpectation (n - 1 + 1) (phiFunc n) :
              C(QuantizedInterval, ℂ))‖₊ : ℝ≥0∞) / ENNReal.ofReal (β (n - 1 + 1)) := by
          rw [hsub, quantizedStageExpectation_phiFunc_eq_zero hn le_rfl, sub_zero,
            ENNReal.coe_nnreal_eq, coe_nnNorm, norm_phiFunc, ENNReal.ofReal_one, one_div]
      _ ≤ ⨆ k : ℕ,
            (‖phiFunc n - (quantizedStageExpectation (k + 1) (phiFunc n) :
              C(QuantizedInterval, ℂ))‖₊ : ℝ≥0∞) / ENNReal.ofReal (β (k + 1)) :=
          le_iSup (fun k : ℕ ↦
            (‖phiFunc n - (quantizedStageExpectation (k + 1) (phiFunc n) :
              C(QuantizedInterval, ℂ))‖₊ : ℝ≥0∞) / ENNReal.ofReal (β (k + 1))) (n - 1)

end QuantizedAFLipSeminorm

/-! ### 5. Pure-State Distances on $C(\overline{\mathbb{N}})$ -/

section PureStateDistances

private noncomputable def evalPositiveLinearMap (x : QuantizedInterval) :
    C(QuantizedInterval, ℂ) →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (fun _ hf ↦ hf x)

/-- The pure point-evaluation state $\delta_x : f \mapsto f(x)$ on
$C(\overline{\mathbb{N}}, \mathbb{C})$ (`main3.tex:627`). -/
noncomputable def evalState (x : QuantizedInterval) : WeakDual ℂ C(QuantizedInterval, ℂ) :=
  weakDualOfPositiveLinearMap (evalPositiveLinearMap x)

/-- Evaluation formula for `evalState`. -/
@[simp, grind =]
theorem evalState_apply (x : QuantizedInterval) (f : C(QuantizedInterval, ℂ)) :
    evalState x f = f x := by
  rw [evalState, weakDualOfPositiveLinearMap_apply]
  rfl

/-- Every point-evaluation functional `evalState x` belongs to `TauCeti.stateSpace`. -/
theorem evalState_mem_stateSpace (x : QuantizedInterval) :
    evalState x ∈ TauCeti.stateSpace C(QuantizedInterval, ℂ) :=
  weakDualOfPositiveLinearMap_mem_stateSpace rfl

/-- Distinct points of $\overline{\mathbb{N}}$ define distinct evaluation states. -/
theorem evalState_injective : Function.Injective evalState := by
  intro x y hxy
  have heval := congrArg (fun φ : WeakDual ℂ C(QuantizedInterval, ℂ) ↦ φ identityCoordFunc) hxy
  simp only [evalState_apply, identityCoordFunc_apply, Complex.ofReal_inj] at heval
  exact Subtype.ext heval

/-- The index function $x \mapsto 1 - \log_2(x)$ on $\overline{\mathbb{N}}$ valued in
$\mathbb{N}_\infty$, mapping $1 / 2^k \mapsto k + 1$ and $0 \mapsto \infty$
(`main3.tex:624-626`). -/
noncomputable def quantizedIndex (x : QuantizedInterval) : ℕ∞ := by
  classical
  exact if hx : ∃ k : ℕ, x = quantizedInvPow k then
    ((Classical.choose hx + 1 : ℕ) : ℕ∞)
  else
    ⊤

/-- On `quantizedInvPow k` ($x = 1 / 2^k$), `quantizedIndex` evaluates to $k + 1$. -/
@[simp, grind =]
theorem quantizedIndex_quantizedInvPow (k : ℕ) :
    quantizedIndex (quantizedInvPow k) = ((k + 1 : ℕ) : ℕ∞) := by
  rw [quantizedIndex]
  split_ifs with hx
  · have hkj : Classical.choose hx = k :=
      quantizedInvPow_injective (Classical.choose_spec hx).symm
    rw [hkj]
  · exact absurd ⟨k, rfl⟩ hx

/-- At $0 \in \overline{\mathbb{N}}$, `quantizedIndex` evaluates to $\infty$. -/
@[simp, grind =]
theorem quantizedIndex_quantizedZero : quantizedIndex quantizedZero = ⊤ := by
  rw [quantizedIndex]
  split_ifs with hx
  · rcases hx with ⟨k, hk⟩
    exact absurd hk.symm (quantizedInvPow_ne_quantizedZero k)
  · rfl

/-- Explicit logarithmic formula $1 - \log_2(1 / 2^k) = k + 1$ in $\mathbb{R}$. -/
theorem one_sub_logb_eq_quantizedIndex (k : ℕ) :
    (1 : ℝ) - Real.logb 2 (quantizedInvPow k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
  rw [coe_quantizedInvPow, one_div, Real.logb_inv, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  push_cast
  ring

/-- For every nonzero $x \in \overline{\mathbb{N}}$, `quantizedIndex x` equals
$\lfloor 1 - \log_2(x) \rfloor = 1 - \log_2(x)$. -/
theorem quantizedIndex_eq_one_sub_logb {x : QuantizedInterval} (hx : x ≠ quantizedZero) :
    quantizedIndex x = ((Nat.floor ((1 : ℝ) - Real.logb 2 (x : ℝ)) : ℕ) : ℕ∞) := by
  rcases quantizedInterval_cases x with ⟨k, rfl⟩ | rfl
  · rw [quantizedIndex_quantizedInvPow, one_sub_logb_eq_quantizedIndex, Nat.floor_natCast]
  · exact absurd rfl hx

/-- For distinct $x, y \in \overline{\mathbb{N}}$, $\min(\mathrm{quantizedIndex}\ y,
\mathrm{quantizedIndex}\ x)$ is finite. -/
theorem min_quantizedIndex_ne_top {x y : QuantizedInterval} (hxy : x ≠ y) :
    min (quantizedIndex y) (quantizedIndex x) ≠ ⊤ := by
  rcases quantizedInterval_cases x with ⟨j, rfl⟩ | rfl
  · simp only [quantizedIndex_quantizedInvPow, ne_eq, min_eq_top]
    intro h
    exact ENat.natCast_ne_top (j + 1) h.2
  · rcases quantizedInterval_cases y with ⟨k, rfl⟩ | rfl
    · simp only [quantizedIndex_quantizedInvPow, quantizedIndex_quantizedZero, min_top_right,
        ne_eq]
      exact ENat.natCast_ne_top (k + 1)
    · exact absurd rfl hxy

private theorem toNat_min_quantizedIndex_of_lt {x y : QuantizedInterval}
    (hxy : (x : ℝ) < (y : ℝ)) :
    ∃ k : ℕ, y = quantizedInvPow k ∧
      (min (quantizedIndex y) (quantizedIndex x)).toNat = k + 1 := by
  rcases quantizedInterval_cases y with ⟨k, rfl⟩ | rfl
  · refine ⟨k, rfl, ?_⟩
    rcases quantizedInterval_cases x with ⟨j, rfl⟩ | rfl
    · have hkj : k < j := quantizedInvPow_lt_iff.mp hxy
      rw [quantizedIndex_quantizedInvPow, quantizedIndex_quantizedInvPow,
        ← (Nat.mono_cast (α := ℕ∞)).map_min,
        min_eq_left (Nat.add_le_add_right hkj.le 1), ENat.toNat_natCast]
    · rw [quantizedIndex_quantizedInvPow, quantizedIndex_quantizedZero, min_top_right,
        ENat.toNat_natCast]
  · have hx_nonneg : 0 ≤ (x : ℝ) := quantizedInterval_coe_nonneg x
    rw [coe_quantizedZero] at hxy
    linarith

private theorem mongeKantorovichDist_evalState_of_lt {β : ℕ → ℝ}
    (hβ_anti : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → β n ≤ β m)
    (hβ_pos : ∀ n ≥ 1, 0 < β n)
    {x y : QuantizedInterval} (hxy : (x : ℝ) < (y : ℝ)) :
    PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist (quantizedAFLipSeminorm β)
      ⟨evalState x, evalState_mem_stateSpace x⟩ ⟨evalState y, evalState_mem_stateSpace y⟩ =
      2 * β (min (quantizedIndex y) (quantizedIndex x)).toNat := by
  obtain ⟨k, hy_eq, hmin_eq⟩ := toNat_min_quantizedIndex_of_lt hxy
  rw [hmin_eq, quantizedAFLipSeminorm_def]
  have hφ_lip : afLipSeminorm quantizedAFSeq quantizedAFExpectation (fun j ↦ β (j + 1))
      (phiFunc (k + 1)) = (ENNReal.ofReal (β (k + 1)))⁻¹ :=
    quantizedAFLipSeminorm_phiFunc hβ_anti (Nat.succ_pos k)
  have hagree : ∀ f ∈ quantizedAFSeq k, evalState x f = evalState y f := by
    intro f hf
    rw [mem_quantizedAFSeq_iff] at hf
    have hxle : (x : ℝ) ≤ 1 / 2 ^ k := by
      have : (y : ℝ) = 1 / 2 ^ k := by rw [hy_eq, coe_quantizedInvPow]
      linarith
    simp only [evalState_apply, hy_eq]
    exact (hf x hxle).symm
  have hphiy : phiFunc (k + 1) y = -1 := by
    rw [hy_eq, phiFunc_apply_quantizedInvPow]
    have hnot : ¬ k + 1 ≤ k := by omega
    simp [hnot]
  have hphix : phiFunc (k + 1) x = 1 := by
    rw [phiFunc_succ_apply]
    have hyval : (y : ℝ) = 1 / 2 ^ k := by rw [hy_eq, coe_quantizedInvPow]
    have hxlt : (x : ℝ) < 1 / 2 ^ k := by linarith
    split_ifs <;> first | linarith | rfl
  have hneg : evalState x (phiFunc (k + 1)) = -evalState y (phiFunc (k + 1)) := by
    simp [hphix, hphiy]
  have hnorm : ‖evalState x (phiFunc (k + 1))‖ = 1 := by
    simp [hphix]
  exact mongeKantorovichDist_state_calc_eq_two_mul quantizedAFSeq quantizedAFExpectation
    (fun j ↦ hβ_pos (j + 1) (Nat.succ_pos j)) (φ := fun j ↦ phiFunc (j + 1)) (n := k)
    (isSelfAdjoint_phiFunc (k + 1)) hφ_lip
    (evalState_mem_stateSpace x) (evalState_mem_stateSpace y) hagree hneg hnorm

/-- Exact Monge–Kantorovich distance between distinct pure evaluation states on
$C(\overline{\mathbb{N}}, \mathbb{C})$ (repaired with $x \ne y$, `main3.tex:620-645`). -/
theorem mongeKantorovichDist_evalState_of_ne {β : ℕ → ℝ}
    (hβ_anti : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → β n ≤ β m)
    (hβ_pos : ∀ n ≥ 1, 0 < β n)
    {x y : QuantizedInterval} (hxy : x ≠ y) :
    PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist (quantizedAFLipSeminorm β)
      ⟨evalState x, evalState_mem_stateSpace x⟩ ⟨evalState y, evalState_mem_stateSpace y⟩ =
      2 * β (min (quantizedIndex y) (quantizedIndex x)).toNat := by
  rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hxy) with hlt | hgt
  · exact mongeKantorovichDist_evalState_of_lt hβ_anti hβ_pos hlt
  · rw [PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist_comm, min_comm]
    exact mongeKantorovichDist_evalState_of_lt hβ_anti hβ_pos hgt

/-- Exact Monge–Kantorovich distance between pure states at distinct nonzero points
$1 / 2^j$ and $1 / 2^k$ of $\overline{\mathbb{N}}$. -/
theorem mongeKantorovichDist_evalState_quantizedInvPow {β : ℕ → ℝ}
    (hβ_anti : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → β n ≤ β m)
    (hβ_pos : ∀ n ≥ 1, 0 < β n)
    {j k : ℕ} (hjk : j ≠ k) :
    PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist (quantizedAFLipSeminorm β)
      ⟨evalState (quantizedInvPow j), evalState_mem_stateSpace _⟩
      ⟨evalState (quantizedInvPow k), evalState_mem_stateSpace _⟩ =
      2 * β (min (k + 1) (j + 1)) := by
  rw [mongeKantorovichDist_evalState_of_ne hβ_anti hβ_pos
    (fun h ↦ hjk (quantizedInvPow_injective h)),
    quantizedIndex_quantizedInvPow, quantizedIndex_quantizedInvPow,
    ← (Nat.mono_cast (α := ℕ∞)).map_min, ENat.toNat_natCast]

/-- Exact Monge–Kantorovich distance between the evaluation state at $0$ and the evaluation state
at $1 / 2^k$ on $\overline{\mathbb{N}}$. -/
theorem mongeKantorovichDist_evalState_quantizedZero {β : ℕ → ℝ}
    (hβ_anti : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → β n ≤ β m)
    (hβ_pos : ∀ n ≥ 1, 0 < β n) (k : ℕ) :
    PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist (quantizedAFLipSeminorm β)
      ⟨evalState quantizedZero, evalState_mem_stateSpace _⟩
      ⟨evalState (quantizedInvPow k), evalState_mem_stateSpace _⟩ =
      2 * β (k + 1) := by
  rw [mongeKantorovichDist_evalState_of_ne hβ_anti hβ_pos
    (quantizedInvPow_ne_quantizedZero k).symm,
    quantizedIndex_quantizedInvPow, quantizedIndex_quantizedZero, min_top_right, ENat.toNat_natCast]

/-- In the compact quantum metric space structure on `TauCeti.stateSpace C(QuantizedInterval, ℂ)`
induced by `quantizedAFLipSeminorm β`, the metric distance between distinct pure states agrees
with $2 \beta(\min\{1 - \log_2 y, 1 - \log_2 x\})$. -/
theorem stateSpaceMetricSpace_dist_evalState_of_ne {β : ℕ → ℝ}
    (hβ_anti : ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → β n ≤ β m)
    (hβ_pos : ∀ n ≥ 1, 0 < β n)
    (hβ_lim : Filter.Tendsto β Filter.atTop (nhds 0))
    {x y : QuantizedInterval} (hxy : x ≠ y) :
    let hL := isClosedLSeminorm_quantizedAFLipSeminorm hβ_pos hβ_lim
    let hdense := (dense_selfAdjointDomain_iff (quantizedAFLipSeminorm β)).mp
      hL.dense_selfAdjointDomain
    @dist _ (PaperLib.CStarAlgebra.ExtendedLipSeminorm.stateSpaceMetricSpace
        (quantizedAFLipSeminorm β) hL.isCompactQuantumMetric hdense).toDist
      ⟨evalState x, evalState_mem_stateSpace x⟩ ⟨evalState y, evalState_mem_stateSpace y⟩ =
      2 * β (min (quantizedIndex y) (quantizedIndex x)).toNat := by
  intro hL hdense
  rw [PaperLib.CStarAlgebra.ExtendedLipSeminorm.stateSpaceMetricSpace_dist]
  exact mongeKantorovichDist_evalState_of_ne hβ_anti hβ_pos hxy

end PureStateDistances

/-! ### 6. Counterexamples for Literal Statements -/

section ErrataCounterexamples

private theorem half_pow_anti :
    ∀ ⦃m n : ℕ⦄, 1 ≤ m → m ≤ n → (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ m := by
  intro m n _ hmn
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) hmn

private theorem half_pow_pos : ∀ n ≥ 1, (0 : ℝ) < (1 / 2 : ℝ) ^ n := by
  intro n _
  positivity

/-- Counterexample showing that the literal exact-equality clause without the unit-norm condition
$\|\mu(\varphi_n)\| = 1$ fails even for distinct states $\mu \ne \nu$ on
$C(\overline{\mathbb{N}}, \mathbb{C})$ (`main3.tex:388-391`). -/
theorem state_calc_neg_without_unit_norm_counterexample :
    ∃ (μ ν : WeakDual ℂ C(QuantizedInterval, ℂ))
      (hμ : μ ∈ TauCeti.stateSpace C(QuantizedInterval, ℂ))
      (hν : ν ∈ TauCeti.stateSpace C(QuantizedInterval, ℂ)),
      quantizedAFLipSeminorm (fun k ↦ (1 / 2 : ℝ) ^ k) (phiFunc 1) =
        (ENNReal.ofReal ((1 / 2 : ℝ) ^ 1))⁻¹ ∧
      IsSelfAdjoint (phiFunc 1) ∧
      (∀ a ∈ quantizedAFSeq 0, μ a = ν a) ∧
      μ (phiFunc 1) = -ν (phiFunc 1) ∧
      μ ≠ ν ∧
      PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist
        (quantizedAFLipSeminorm (fun k ↦ (1 / 2 : ℝ) ^ k))
        ⟨μ, hμ⟩ ⟨ν, hν⟩ < 2 * (1 / 2 : ℝ) ^ 1 := by
  let β : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let μ : WeakDual ℂ C(QuantizedInterval, ℂ) :=
    (1 / 2 : ℝ) • evalState (quantizedInvPow 0) + (1 / 2 : ℝ) • evalState (quantizedInvPow 1)
  let ν : WeakDual ℂ C(QuantizedInterval, ℂ) :=
    (1 / 2 : ℝ) • evalState (quantizedInvPow 0) + (1 / 2 : ℝ) • evalState quantizedZero
  have hμ : μ ∈ TauCeti.stateSpace C(QuantizedInterval, ℂ) :=
    TauCeti.convex_stateSpace (evalState_mem_stateSpace (quantizedInvPow 0))
      (evalState_mem_stateSpace (quantizedInvPow 1)) (by norm_num) (by norm_num) (by norm_num)
  have hν : ν ∈ TauCeti.stateSpace C(QuantizedInterval, ℂ) :=
    TauCeti.convex_stateSpace (evalState_mem_stateSpace (quantizedInvPow 0))
      (evalState_mem_stateSpace quantizedZero) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨μ, ν, hμ, hν,
    quantizedAFLipSeminorm_phiFunc half_pow_anti le_rfl,
    isSelfAdjoint_phiFunc 1, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [quantizedAFSeq_zero_eq_bot, StarSubalgebra.mem_bot, Set.mem_range] at ha
    rcases ha with ⟨c, rfl⟩
    have h1 : Algebra.algebraMap ℂ C(QuantizedInterval, ℂ) c = c • (1 : C(QuantizedInterval, ℂ)) :=
      Algebra.algebraMap_eq_smul_one c
    rw [h1, map_smul, map_smul, TauCeti.map_one_of_mem_stateSpace hμ,
      TauCeti.map_one_of_mem_stateSpace hν]
  · have h0 : phiFunc 1 (quantizedInvPow 0) = -1 := by
      rw [phiFunc_apply_quantizedInvPow]
      simp
    have h1 : phiFunc 1 (quantizedInvPow 1) = 1 := by
      rw [phiFunc_apply_quantizedInvPow]
      simp
    have hz : phiFunc 1 quantizedZero = 1 := phiFunc_apply_quantizedZero 1
    have hμval : μ (phiFunc 1) = 0 := by
      change ((1 / 2 : ℝ) • evalState (quantizedInvPow 0) (phiFunc 1) +
        (1 / 2 : ℝ) • evalState (quantizedInvPow 1) (phiFunc 1)) = 0
      simp only [evalState_apply, h0, h1, Complex.real_smul]
      norm_num
    have hνval : ν (phiFunc 1) = 0 := by
      change ((1 / 2 : ℝ) • evalState (quantizedInvPow 0) (phiFunc 1) +
        (1 / 2 : ℝ) • evalState quantizedZero (phiFunc 1)) = 0
      simp only [evalState_apply, h0, hz, Complex.real_smul]
      norm_num
    rw [hμval, hνval, neg_zero]
  · intro heq
    have hcoord := congrArg (fun φ : WeakDual ℂ C(QuantizedInterval, ℂ) ↦ φ identityCoordFunc) heq
    have hμc : μ identityCoordFunc = (3 / 4 : ℂ) := by
      change ((1 / 2 : ℝ) • evalState (quantizedInvPow 0) identityCoordFunc +
        (1 / 2 : ℝ) • evalState (quantizedInvPow 1) identityCoordFunc) = (3 / 4 : ℂ)
      simp only [evalState_apply, identityCoordFunc_apply, coe_quantizedInvPow, Complex.real_smul]
      norm_num
    have hνc : ν identityCoordFunc = (1 / 2 : ℂ) := by
      change ((1 / 2 : ℝ) • evalState (quantizedInvPow 0) identityCoordFunc +
        (1 / 2 : ℝ) • evalState quantizedZero identityCoordFunc) = (1 / 2 : ℂ)
      simp only [evalState_apply, identityCoordFunc_apply, coe_quantizedInvPow, coe_quantizedZero,
        Complex.real_smul]
      norm_num
    rw [hμc, hνc] at hcoord
    norm_num at hcoord
  · have hμ_eq : μ = ((1 / 2 : ℂ) • evalState (quantizedInvPow 1)) +
        ((1 / 2 : ℂ) • evalState (quantizedInvPow 0)) := by
      refine DFunLike.ext _ _ fun f ↦ ?_
      change ((1 / 2 : ℝ) • evalState (quantizedInvPow 0) f +
        (1 / 2 : ℝ) • evalState (quantizedInvPow 1) f) =
        (1 / 2 : ℂ) * evalState (quantizedInvPow 1) f +
        (1 / 2 : ℂ) * evalState (quantizedInvPow 0) f
      simp only [Complex.real_smul]
      push_cast
      ring
    have hν_eq : ν = ((1 / 2 : ℂ) • evalState quantizedZero) +
        ((1 / 2 : ℂ) • evalState (quantizedInvPow 0)) := by
      refine DFunLike.ext _ _ fun f ↦ ?_
      change ((1 / 2 : ℝ) • evalState (quantizedInvPow 0) f +
        (1 / 2 : ℝ) • evalState quantizedZero f) =
        (1 / 2 : ℂ) * evalState quantizedZero f +
        (1 / 2 : ℂ) * evalState (quantizedInvPow 0) f
      simp only [Complex.real_smul]
      push_cast
      ring
    have hed : (quantizedAFLipSeminorm β).mongeKantorovichEDist μ ν =
        (‖(1 / 2 : ℂ)‖₊ : ℝ≥0∞) *
          (quantizedAFLipSeminorm β).mongeKantorovichEDist
            (evalState (quantizedInvPow 1)) (evalState quantizedZero) := by
      rw [hμ_eq, hν_eq, CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichEDist_add_right,
        CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichEDist_smul]
    have hdist01 :
        PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist (quantizedAFLipSeminorm β)
          ⟨evalState quantizedZero, evalState_mem_stateSpace _⟩
          ⟨evalState (quantizedInvPow 1), evalState_mem_stateSpace _⟩ = 2 * β 2 :=
      mongeKantorovichDist_evalState_quantizedZero half_pow_anti half_pow_pos 1
    have hdist_val :
        PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist (quantizedAFLipSeminorm β)
          ⟨μ, hμ⟩ ⟨ν, hν⟩ = 1 / 4 := by
      rw [PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist_def, hed,
        ENNReal.toReal_mul,
        ENNReal.coe_nnreal_eq, coe_nnNorm, ENNReal.toReal_ofReal (norm_nonneg _),
        CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichEDist_comm,
        ← PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist_def _
          ⟨evalState quantizedZero, evalState_mem_stateSpace _⟩
          ⟨evalState (quantizedInvPow 1), evalState_mem_stateSpace _⟩,
        hdist01]
      simp only [β]
      norm_num
    rw [hdist_val]
    norm_num

/-- Diagonal witness showing that `dyadicTracialState` satisfies $\tau_v(\varphi_1) = 0 =
-\tau_v(\varphi_1)$ while $mk_{L_\beta}(\tau_v, \tau_v) = 0 < 2 \beta(1)$. -/
theorem state_calc_neg_without_unit_norm_diag_counterexample :
    quantizedAFLipSeminorm (fun k ↦ (1 / 2 : ℝ) ^ k) (phiFunc 1) =
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ 1))⁻¹ ∧
    IsSelfAdjoint (phiFunc 1) ∧
    (∀ a ∈ quantizedAFSeq 0, dyadicTracialState a = dyadicTracialState a) ∧
    dyadicTracialState (phiFunc 1) = -dyadicTracialState (phiFunc 1) ∧
    PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist
      (quantizedAFLipSeminorm (fun k ↦ (1 / 2 : ℝ) ^ k))
      ⟨dyadicTracialState, dyadicTracialState_mem_stateSpace⟩
      ⟨dyadicTracialState, dyadicTracialState_mem_stateSpace⟩ = 0 ∧
    (0 : ℝ) < 2 * (1 / 2 : ℝ) ^ 1 := by
  refine ⟨quantizedAFLipSeminorm_phiFunc half_pow_anti le_rfl,
    isSelfAdjoint_phiFunc 1, fun _ _ ↦ rfl, ?_,
    PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist_self _ _, by norm_num⟩
  rw [dyadicTracialState_apply, dyadicTracialFunctional_phiFunc_eq_zero le_rfl, neg_zero]

/-- Counterexample showing that the literal pure-state distance formula fails on the diagonal
$x = y$ (`main3.tex:622-625`): at $x = y = 1$, $mk_{L_\beta}(\delta_1, \delta_1) = 0 \ne
2 \beta(\min\{1 - \log_2 1, 1 - \log_2 1\}) = 1$. -/
theorem evalState_distance_diag_counterexample :
    PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist
      (quantizedAFLipSeminorm (fun k ↦ (1 / 2 : ℝ) ^ k))
      ⟨evalState (quantizedInvPow 0), evalState_mem_stateSpace _⟩
      ⟨evalState (quantizedInvPow 0), evalState_mem_stateSpace _⟩ = 0 ∧
    2 * (1 / 2 : ℝ) ^
      (min (quantizedIndex (quantizedInvPow 0)) (quantizedIndex (quantizedInvPow 0))).toNat = 1 ∧
    PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist
      (quantizedAFLipSeminorm (fun k ↦ (1 / 2 : ℝ) ^ k))
      ⟨evalState (quantizedInvPow 0), evalState_mem_stateSpace _⟩
      ⟨evalState (quantizedInvPow 0), evalState_mem_stateSpace _⟩ ≠
      2 * (1 / 2 : ℝ) ^
        (min (quantizedIndex (quantizedInvPow 0)) (quantizedIndex (quantizedInvPow 0))).toNat := by
  have h0 : PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist
      (quantizedAFLipSeminorm (fun k ↦ (1 / 2 : ℝ) ^ k))
      ⟨evalState (quantizedInvPow 0), evalState_mem_stateSpace _⟩
      ⟨evalState (quantizedInvPow 0), evalState_mem_stateSpace _⟩ = 0 :=
    PaperLib.CStarAlgebra.ExtendedLipSeminorm.mongeKantorovichDist_self _ _
  have h1 : 2 * (1 / 2 : ℝ) ^
      (min (quantizedIndex (quantizedInvPow 0))
        (quantizedIndex (quantizedInvPow 0))).toNat = 1 := by
    rw [quantizedIndex_quantizedInvPow, min_self, ENat.toNat_natCast]
    norm_num
  refine ⟨h0, h1, ?_⟩
  rw [h0, h1]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2402_05520
