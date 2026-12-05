module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Gadjev, Parvan Parvanov, Rumen
   Uluchev, "Higher Order Approximation of Functions by Modified Goodman-Sharma Operators",
   arXiv:2410.06908v1, https://arxiv.org/abs/2410.06908v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06908.BernsteinInequality
public import Papers.arxiv_2410_06908.VoronovskayaLemma

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong Converse Theorem and K-Functional Equivalence

Formalization of commutativity of $\widetilde{U}_m$ and $\widetilde{U}_n$ on $C([0, 1])$,
Ditzian--Ivanov Type B strong converse inequality (`Theorem 1.2`, `\label{th:1.2}`),
equivalence $K(f, 1/n^2) \sim \|\widetilde{U}_n f - f\| + \|\widetilde{U}_{kn} f - f\|$
(Section 1 Remark), and explicit counterexample to `\eqref{eq:4.5}` in Lemma 4.2, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_06908.modifiedGoodmanSharmaOp_comm`: commutativity
  $\widetilde{U}_m \widetilde{U}_n f = \widetilde{U}_n \widetilde{U}_m f$ for $m, n \ge 2$ and
  all $f \in C([0, 1])$.
- `Papers.arxiv_2410_06908.goodmanSharmaConverseC`,
  `Papers.arxiv_2410_06908.goodmanSharmaConverseL`: universal constants
  $C = 4 + \sqrt{3} + \widetilde{C}^2$ and $L = 16\widetilde{C}/9$.
- `Papers.arxiv_2410_06908.theorem_1_2_uniform`: Type B strong converse inequality with universal
  constants `goodmanSharmaConverseC` and `goodmanSharmaConverseL`.
- `Papers.arxiv_2410_06908.theorem_1_2`: Theorem 1.2 matching the literal quantifier order of
  `main.tex` `\label{th:1.2}`.
- `Papers.arxiv_2410_06908.goodmanSharmaKFunctional_mono`,
  `Papers.arxiv_2410_06908.kFunctional_equiv_modifiedGoodmanSharmaOp`: monotonicity of
  $K(f, t)$ and two-sided equivalence
  $K(f, 1/n^2) \sim \|\widetilde{U}_n f - f\| + \|\widetilde{U}_{kn} f - f\|$
  from the Remark following Theorem 1.2.
- `Papers.arxiv_2410_06908.erratum_eq_4_5_counterexample`: refutation of the intermediate
  formula `\eqref{eq:4.5}` in the proof of Lemma 4.2.

## Source correspondence

- `main.tex` (arXiv:2410.06908v1):
  Section 1 Theorem `th:1.2` and following Remark, and Section 4 Proof of Theorem `th:1.2`
  (`\eqref{eq:4.12}`, `\eqref{eq:4.13}`). Refutes `\eqref{eq:4.5}` (`main.tex` line 779), which
  omits the factor of $2$ in the negative part (`erratum_eq_4_5_counterexample`);
  `\eqref{eq:4.10}` is refuted in `BernsteinInequality.lean` (`erratum_eq_4_10_counterexample`).
  Both are repaired via `auxiliaryB_le` and `auxiliaryD_le`, so `theorem_1_2` holds
  unconditionally.
-/

public section

namespace Papers.arxiv_2410_06908

open Filter MeasureTheory Set
open scoped Topology unitInterval

/-! ### Commutativity on $C([0, 1])$ -/

private lemma continuous_modifiedGoodmanSharmaOp {k : ℕ} (hk : 1 ≤ k) :
    Continuous (modifiedGoodmanSharmaOp k) :=
  AddMonoidHomClass.continuous_of_bound
    ({ toFun := modifiedGoodmanSharmaOp k,
       map_zero' := modifiedGoodmanSharmaOp_zero k,
       map_add' := modifiedGoodmanSharmaOp_add k } :
      C(unitInterval, ℝ) →+ C(unitInterval, ℝ))
    (Real.sqrt 3) fun g ↦ lemma_3_1 hk g

/-- Commutativity $\widetilde{U}_m \widetilde{U}_n f = \widetilde{U}_n \widetilde{U}_m f$
for all $m, n \ge 2$ and every continuous function $f \in C([0, 1])$. -/
theorem modifiedGoodmanSharmaOp_comm {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (f : C(unitInterval, ℝ)) :
    modifiedGoodmanSharmaOp m (modifiedGoodmanSharmaOp n f) =
      modifiedGoodmanSharmaOp n (modifiedGoodmanSharmaOp m f) := by
  have hcomm_poly : ∀ r : ℕ,
      modifiedGoodmanSharmaOp m (modifiedGoodmanSharmaOp n (goodmanSharmaOp (r + 1) f)) =
        modifiedGoodmanSharmaOp n (modifiedGoodmanSharmaOp m (goodmanSharmaOp (r + 1) f)) :=
    fun r ↦ proposition_2_2_e hm hn (goodmanSharmaOp_inWeightedSobolevW2Zero (r + 1) f).1
  have ht := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_goodmanSharmaOp f)
  exact tendsto_nhds_unique
    (((continuous_modifiedGoodmanSharmaOp (by omega : 1 ≤ m)).comp
      (continuous_modifiedGoodmanSharmaOp (by omega : 1 ≤ n))).continuousAt.tendsto.comp ht)
    ((((continuous_modifiedGoodmanSharmaOp (by omega : 1 ≤ n)).comp
      (continuous_modifiedGoodmanSharmaOp (by omega : 1 ≤ m))).continuousAt.tendsto.comp ht).congr
      fun r ↦ (hcomm_poly r).symm)

private lemma modifiedGoodmanSharmaOp_comm_three {l n : ℕ} (hl : 2 ≤ l) (hn : 2 ≤ n)
    (f : C(unitInterval, ℝ)) :
    modifiedGoodmanSharmaOp l
        (modifiedGoodmanSharmaOp n (modifiedGoodmanSharmaOp n (modifiedGoodmanSharmaOp n f))) =
      modifiedGoodmanSharmaOp n
        (modifiedGoodmanSharmaOp n (modifiedGoodmanSharmaOp n (modifiedGoodmanSharmaOp l f))) := by
  rw [modifiedGoodmanSharmaOp_comm hl hn, modifiedGoodmanSharmaOp_comm hl hn,
    modifiedGoodmanSharmaOp_comm hl hn]

/-! ### Smooth Witness API and Iterated Weighted Derivatives -/

private lemma iteratedDeriv_comp_iteratedDeriv (p : ℝ → ℝ) (r k : ℕ) :
    iteratedDeriv r (iteratedDeriv k p) = iteratedDeriv (r + k) p := by
  induction r with
  | zero => simp
  | succ r ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]

private lemma contDiff_iteratedDeriv_of_infty {p : ℝ → ℝ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k p) := by
  rw [contDiff_infty]
  intro m
  apply contDiff_of_differentiable_iteratedDeriv
  intro r _
  rw [iteratedDeriv_comp_iteratedDeriv]
  have hd : ContDiff ℝ (r + k + 1 : ℕ) p := hp.of_le (by simp)
  exact hd.differentiable_iteratedDeriv (r + k) (by norm_cast; omega)

private noncomputable def smoothD (p : ℝ → ℝ) (x : ℝ) : ℝ :=
  jacobiWeight x * iteratedDeriv 2 p x

private lemma contDiff_smoothD {p : ℝ → ℝ} (hp : ContDiff ℝ (⊤ : ℕ∞) p) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothD p) := by
  have hj : ContDiff ℝ (⊤ : ℕ∞) jacobiWeight := by
    rw [show jacobiWeight = fun t : ℝ ↦ t * (1 - t) from funext jacobiWeight_def]
    exact contDiff_id.mul (contDiff_const.sub contDiff_id)
  exact hj.mul (contDiff_iteratedDeriv_of_infty hp 2)

private lemma smoothD_add {p₁ p₂ : ℝ → ℝ}
    (hp₁ : ContDiff ℝ (⊤ : ℕ∞) p₁) (hp₂ : ContDiff ℝ (⊤ : ℕ∞) p₂) :
    smoothD (fun t ↦ p₁ t + p₂ t) = fun t ↦ smoothD p₁ t + smoothD p₂ t := by
  ext t
  have hadd : (fun s ↦ p₁ s + p₂ s) = p₁ + p₂ := rfl
  simp only [smoothD]
  rw [hadd, iteratedDeriv_add ((hp₁.of_le (by simp)).contDiffAt)
    ((hp₂.of_le (by simp)).contDiffAt)]
  ring

private lemma smooth_deriv_witness {g : C(unitInterval, ℝ)} {p : ℝ → ℝ}
    (hp : ContDiff ℝ (⊤ : ℕ∞) p) (heq : ∀ x : unitInterval, g x = p (x : ℝ)) :
    ∃ Dg : C(unitInterval, ℝ),
      evalUnit Dg = weightedSecondDeriv g ∧
      (∀ x : unitInterval, Dg x = smoothD p (x : ℝ)) ∧
      InWeightedSobolevW2Zero Dg ∧
      InWeightedSobolevW2ZeroFun (evalUnit Dg) ∧
      InWeightedSobolevW2Fun (weightedSecondDeriv Dg) := by
  have hpD := contDiff_smoothD hp
  let Dg : C(unitInterval, ℝ) :=
    ⟨unitInterval.domRestrict (smoothD p), hpD.continuous.continuousOn.domRestrict⟩
  have hDg_on : ∀ x : unitInterval, Dg x = smoothD p (x : ℝ) := fun _ ↦ rfl
  have hW_on : ∀ x : unitInterval, weightedSecondDeriv g (x : ℝ) = smoothD p (x : ℝ) := by
    intro x
    rcases x.2.1.eq_or_lt with hx0 | hx0
    · have hx' : x = 0 := Subtype.ext hx0.symm
      subst hx'
      simp [smoothD]
    rcases x.2.2.eq_or_lt with hx1 | hx1
    · have hx' : x = 1 := Subtype.ext hx1
      subst hx'
      simp [smoothD]
    have hxIoo : (x : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
    have hIoo : Set.EqOn (evalUnit g) p (Set.Ioo (0 : ℝ) 1) := fun t ht ↦ by
      rw [evalUnit_of_mem _ (Ioo_subset_Icc_self ht)]
      exact heq ⟨t, Ioo_subset_Icc_self ht⟩
    rw [weightedSecondDeriv_of_mem_Ioo g hxIoo,
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxIoo) hIoo).iteratedDeriv_eq 2,
      smoothD]
  have heval : evalUnit Dg = weightedSecondDeriv g := by
    ext t
    by_cases ht : t ∈ unitInterval
    · rw [evalUnit_of_mem Dg ht]
      exact (hDg_on ⟨t, ht⟩).trans (hW_on ⟨t, ht⟩).symm
    · rw [evalUnit_def, dite_eq_right_iff.mpr (fun h ↦ absurd h ht),
        weightedSecondDeriv_def,
        weightedSecondDerivFun_of_notMem_Ioo _ (fun h ↦ ht (Ioo_subset_Icc_self h))]
  have hreg := restrictUnit_inWeightedSobolevW2Zero_of_contDiff hpD
  dsimp only at hreg
  refine ⟨Dg, heval, hDg_on, hreg.1, inWeightedSobolevW2ZeroFun_of_inWeightedSobolevW2Zero hreg.1,
    hreg.2⟩

private lemma modifiedGoodmanSharmaOp_isSmooth (n : ℕ) (f : C(unitInterval, ℝ)) :
    ∃ p : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) p ∧
      ∀ x : unitInterval, modifiedGoodmanSharmaOp n f x = p (x : ℝ) := by
  have hj : ContDiff ℝ (⊤ : ℕ∞) jacobiWeight := by
    rw [show jacobiWeight = fun t : ℝ ↦ t * (1 - t) from funext jacobiWeight_def]
    exact contDiff_id.mul (contDiff_const.sub contDiff_id)
  let bSmooth : ℤ → ℝ → ℝ := fun k x ↦
    bernsteinBasis n k x -
      (1 / (n : ℝ)) * (jacobiWeight x * iteratedDeriv 2 (bernsteinBasis n k) x)
  have hbSmooth : ∀ k : ℤ, ContDiff ℝ (⊤ : ℕ∞) (bSmooth k) := fun k ↦
    (contDiff_bernsteinBasis n k).sub
      (contDiff_const.mul
        (hj.mul (contDiff_iteratedDeriv_of_infty (contDiff_bernsteinBasis n k) 2)))
  refine ⟨fun x : ℝ ↦
      ∑ k ∈ Finset.range (n + 1), goodmanSharmaCoeff n k f * bSmooth (k : ℤ) x,
    ContDiff.sum fun k _ ↦ contDiff_const.mul (hbSmooth (k : ℤ)), fun x ↦ ?_⟩
  rw [modifiedGoodmanSharmaOp_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  dsimp [bSmooth]
  rw [modifiedBernsteinBasis_def]
  congr 2
  rcases x.2.1.eq_or_lt with hx0 | hx0
  · simp [← hx0]
  rcases x.2.2.eq_or_lt with hx1 | hx1
  · simp [hx1]
  exact weightedSecondDerivFun_of_mem_Ioo _ ⟨hx0, hx1⟩

private lemma weightedSecondDerivFun_evalUnit (g : C(unitInterval, ℝ)) :
    weightedSecondDerivFun (evalUnit g) = weightedSecondDeriv g :=
  funext fun t ↦ (weightedSecondDeriv_def g t).symm

private lemma weightedSecondDeriv_eq_fun (g : C(unitInterval, ℝ)) :
    weightedSecondDeriv g = weightedSecondDerivFun (evalUnit g) :=
  funext (weightedSecondDeriv_def g)

private lemma linftyUnitNorm_D2_add_le {g₁ g₂ : C(unitInterval, ℝ)} {p₁ p₂ : ℝ → ℝ}
    (hp₁ : ContDiff ℝ (⊤ : ℕ∞) p₁) (hp₂ : ContDiff ℝ (⊤ : ℕ∞) p₂)
    (heq₁ : ∀ x : unitInterval, g₁ x = p₁ (x : ℝ))
    (heq₂ : ∀ x : unitInterval, g₂ x = p₂ (x : ℝ)) :
    linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit (g₁ + g₂))) ≤
      linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit g₁)) +
        linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit g₂)) := by
  obtain ⟨Dg₁, heval_Dg₁, hDg₁_on, _, _, _⟩ := smooth_deriv_witness hp₁ heq₁
  obtain ⟨Dg₂, heval_Dg₂, hDg₂_on, _, _, _⟩ := smooth_deriv_witness hp₂ heq₂
  obtain ⟨Dsum, heval_Dsum, hDsum_on, _, _, _⟩ :=
    smooth_deriv_witness (g := g₁ + g₂) (hp₁.add hp₂) fun x ↦ by
      rw [ContinuousMap.add_apply, heq₁ x, heq₂ x]
  obtain ⟨D2g₁, heval_D2g₁, hD2g₁_on, _, _, _⟩ :=
    smooth_deriv_witness (contDiff_smoothD hp₁) hDg₁_on
  obtain ⟨D2g₂, heval_D2g₂, hD2g₂_on, _, _, _⟩ :=
    smooth_deriv_witness (contDiff_smoothD hp₂) hDg₂_on
  obtain ⟨D2sum, heval_D2sum, hD2sum_on, _, _, _⟩ :=
    smooth_deriv_witness (contDiff_smoothD (hp₁.add hp₂)) hDsum_on
  have hD2_eq : D2sum = D2g₁ + D2g₂ := by
    ext x
    rw [ContinuousMap.add_apply, hD2sum_on x, hD2g₁_on x, hD2g₂_on x,
      smoothD_add hp₁ hp₂, smoothD_add (contDiff_smoothD hp₁) (contDiff_smoothD hp₂)]
  have hiter_eq : ∀ {g Dg D2g : C(unitInterval, ℝ)},
      evalUnit Dg = weightedSecondDeriv g →
      evalUnit D2g = weightedSecondDeriv Dg →
      linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit g)) = ‖D2g‖ := by
    intro g Dg D2g h1 h2
    rw [iteratedWeightedSecondDeriv_succ, iteratedWeightedSecondDeriv_succ,
      iteratedWeightedSecondDeriv_zero, weightedSecondDerivFun_evalUnit, ← h1,
      weightedSecondDerivFun_evalUnit, ← h2, linftyUnitNorm_evalUnit_eq_norm]
  rw [hiter_eq heval_Dsum heval_D2sum, hiter_eq heval_Dg₁ heval_D2g₁,
    hiter_eq heval_Dg₂ heval_D2g₂, hD2_eq]
  exact norm_add_le D2g₁ D2g₂

private lemma linftyUnitNorm_D2_modifiedGoodmanSharmaOp_sq_le {n : ℕ} (hn : 2 ≤ n)
    (h : C(unitInterval, ℝ)) :
    linftyUnitNorm (iteratedWeightedSecondDeriv 2
        (evalUnit (modifiedGoodmanSharmaOp n (modifiedGoodmanSharmaOp n h)))) ≤
      bernsteinTypeConst ^ 2 * (n : ℝ) ^ 2 * ‖h‖ := by
  let U₁ := modifiedGoodmanSharmaOp n h
  let U₂ := modifiedGoodmanSharmaOp n U₁
  obtain ⟨p₁, hp₁, heq₁⟩ := modifiedGoodmanSharmaOp_isSmooth n h
  obtain ⟨DU₁, heval_DU₁, _, _, _, _⟩ := smooth_deriv_witness hp₁ heq₁
  have hU₁_W20 : InWeightedSobolevW2Zero U₁ :=
    (modifiedGoodmanSharmaOp_inWeightedSobolevW2Zero n h).1
  have hprop : weightedSecondDeriv U₂ = evalUnit (modifiedGoodmanSharmaOp n DU₁) := by
    rw [show U₂ = modifiedGoodmanSharmaOp n U₁ from rfl,
      proposition_2_2_c hn hU₁_W20, ← heval_DU₁, modifiedGoodmanSharmaOpFun_evalUnit]
  have hD2 : iteratedWeightedSecondDeriv 2 (evalUnit U₂) =
      weightedSecondDeriv (modifiedGoodmanSharmaOp n DU₁) := by
    rw [iteratedWeightedSecondDeriv_succ, iteratedWeightedSecondDeriv_succ,
      iteratedWeightedSecondDeriv_zero, weightedSecondDerivFun_evalUnit, hprop,
      ← weightedSecondDeriv_eq_fun]
  have h1 : ‖DU₁‖ ≤ bernsteinTypeConst * (n : ℝ) * ‖h‖ := by
    rw [← linftyUnitNorm_evalUnit_eq_norm DU₁, heval_DU₁]
    exact lemma_4_2 hn h
  have h2 := lemma_4_2 hn DU₁
  rw [hD2]
  calc linftyUnitNorm (weightedSecondDeriv (modifiedGoodmanSharmaOp n DU₁))
      ≤ bernsteinTypeConst * (n : ℝ) * ‖DU₁‖ := h2
    _ ≤ bernsteinTypeConst * (n : ℝ) * (bernsteinTypeConst * (n : ℝ) * ‖h‖) :=
        mul_le_mul_of_nonneg_left h1
          (mul_nonneg bernsteinTypeConst_pos.le (Nat.cast_nonneg n))
    _ = bernsteinTypeConst ^ 2 * (n : ℝ) ^ 2 * ‖h‖ := by ring

private lemma linftyUnitNorm_D3_modifiedGoodmanSharmaOp_cube_le {n : ℕ} (hn : 2 ≤ n)
    (f : C(unitInterval, ℝ)) :
    let U₁ := modifiedGoodmanSharmaOp n f
    let U₂ := modifiedGoodmanSharmaOp n U₁
    let U₃ := modifiedGoodmanSharmaOp n U₂
    linftyUnitNorm (iteratedWeightedSecondDeriv 3 (evalUnit U₃)) ≤
      bernsteinTypeConst ^ 3 * (n : ℝ) ^ 3 * ‖U₁ - f‖ +
        bernsteinTypeConst * (n : ℝ) *
          linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit U₃)) := by
  intro U₁ U₂ U₃
  obtain ⟨p₂, hp₂, heq₂⟩ := modifiedGoodmanSharmaOp_isSmooth n U₁
  obtain ⟨DU₂, heval_DU₂, hDU₂_on, hDU₂_W20, _, _⟩ := smooth_deriv_witness hp₂ heq₂
  obtain ⟨D2U₂, heval_D2U₂, _, _, _, _⟩ := smooth_deriv_witness (contDiff_smoothD hp₂) hDU₂_on
  have hU₂_W20 : InWeightedSobolevW2Zero U₂ :=
    (modifiedGoodmanSharmaOp_inWeightedSobolevW2Zero n U₁).1
  have hprop1 : weightedSecondDeriv U₃ = evalUnit (modifiedGoodmanSharmaOp n DU₂) := by
    rw [show U₃ = modifiedGoodmanSharmaOp n U₂ from rfl,
      proposition_2_2_c hn hU₂_W20, ← heval_DU₂, modifiedGoodmanSharmaOpFun_evalUnit]
  have hprop2 : iteratedWeightedSecondDeriv 2 (evalUnit U₃) =
      evalUnit (modifiedGoodmanSharmaOp n D2U₂) := by
    rw [iteratedWeightedSecondDeriv_succ, iteratedWeightedSecondDeriv_succ,
      iteratedWeightedSecondDeriv_zero, weightedSecondDerivFun_evalUnit, hprop1,
      weightedSecondDerivFun_evalUnit, proposition_2_2_c hn hDU₂_W20, ← heval_D2U₂,
      modifiedGoodmanSharmaOpFun_evalUnit]
  have hD3 : iteratedWeightedSecondDeriv 3 (evalUnit U₃) =
      weightedSecondDeriv (modifiedGoodmanSharmaOp n D2U₂) := by
    rw [iteratedWeightedSecondDeriv_succ, hprop2, weightedSecondDerivFun_evalUnit]
  have hnorm_D2U₂ :
      ‖D2U₂‖ = linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit U₂)) := by
    rw [← linftyUnitNorm_evalUnit_eq_norm D2U₂, heval_D2U₂,
      iteratedWeightedSecondDeriv_succ, iteratedWeightedSecondDeriv_succ,
      iteratedWeightedSecondDeriv_zero, weightedSecondDerivFun_evalUnit, ← heval_DU₂,
      weightedSecondDerivFun_evalUnit]
  have hbern := lemma_4_2 hn D2U₂
  rw [← hD3, hnorm_D2U₂] at hbern
  let V := modifiedGoodmanSharmaOp n (modifiedGoodmanSharmaOp n (f - U₁))
  have hU₂_split : U₂ = V + U₃ := by
    dsimp [V, U₃, U₂, U₁]
    rw [modifiedGoodmanSharmaOp_sub, modifiedGoodmanSharmaOp_sub]
    abel
  obtain ⟨pV, hpV, heqV⟩ :=
    modifiedGoodmanSharmaOp_isSmooth n (modifiedGoodmanSharmaOp n (f - U₁))
  obtain ⟨pU₃, hpU₃, heqU₃⟩ := modifiedGoodmanSharmaOp_isSmooth n U₂
  have hD2_split := linftyUnitNorm_D2_add_le hpV hpU₃ heqV heqU₃
  rw [← hU₂_split] at hD2_split
  have hV_le := linftyUnitNorm_D2_modifiedGoodmanSharmaOp_sq_le hn (f - U₁)
  rw [norm_sub_rev f U₁] at hV_le
  have hD2U₂_le : linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit U₂)) ≤
      bernsteinTypeConst ^ 2 * (n : ℝ) ^ 2 * ‖U₁ - f‖ +
        linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit U₃)) :=
    hD2_split.trans (add_le_add hV_le le_rfl)
  have hcn_nonneg : 0 ≤ bernsteinTypeConst * (n : ℝ) :=
    mul_nonneg bernsteinTypeConst_pos.le (Nat.cast_nonneg n)
  calc linftyUnitNorm (iteratedWeightedSecondDeriv 3 (evalUnit U₃))
      ≤ bernsteinTypeConst * (n : ℝ) *
          linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit U₂)) := hbern
    _ ≤ bernsteinTypeConst * (n : ℝ) *
          (bernsteinTypeConst ^ 2 * (n : ℝ) ^ 2 * ‖U₁ - f‖ +
            linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit U₃))) :=
        mul_le_mul_of_nonneg_left hD2U₂_le hcn_nonneg
    _ = bernsteinTypeConst ^ 3 * (n : ℝ) ^ 3 * ‖U₁ - f‖ +
          bernsteinTypeConst * (n : ℝ) *
            linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit U₃)) := by ring

/-! ### Strong Converse Inequality (Theorem 1.2) and $K$-Functional Equivalence -/

/-- Universal outer constant $C = 4 + \sqrt{3} + \widetilde{C}^2$ in Theorem 1.2. -/
noncomputable def goodmanSharmaConverseC : ℝ :=
  4 + Real.sqrt 3 + bernsteinTypeConst ^ 2

/-- Definitional unfolding of `goodmanSharmaConverseC`. -/
lemma goodmanSharmaConverseC_def :
    goodmanSharmaConverseC = 4 + Real.sqrt 3 + bernsteinTypeConst ^ 2 := by
  rw [goodmanSharmaConverseC]

/-- Positivity of `goodmanSharmaConverseC`. -/
lemma goodmanSharmaConverseC_pos : 0 < goodmanSharmaConverseC := by
  rw [goodmanSharmaConverseC_def]
  positivity

/-- Universal step threshold constant $L = \frac{16 \widetilde{C}}{9}$ in Theorem 1.2. -/
noncomputable def goodmanSharmaConverseL : ℝ :=
  16 * bernsteinTypeConst / 9

/-- Definitional unfolding of `goodmanSharmaConverseL`. -/
lemma goodmanSharmaConverseL_def :
    goodmanSharmaConverseL = 16 * bernsteinTypeConst / 9 := by
  rw [goodmanSharmaConverseL]

/-- Positivity of `goodmanSharmaConverseL`. -/
lemma goodmanSharmaConverseL_pos : 0 < goodmanSharmaConverseL := by
  rw [goodmanSharmaConverseL_def]
  have hpos := bernsteinTypeConst_pos
  positivity

/-- Lower bound $1 < L = \frac{16 \widetilde{C}}{9}$. -/
lemma one_lt_goodmanSharmaConverseL : 1 < goodmanSharmaConverseL := by
  rw [goodmanSharmaConverseL_def, bernsteinTypeConst_def]
  have hsqrt6 : (2 : ℝ) < Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma twelve_mul_sqrt_three_le_converseC :
    12 * Real.sqrt 3 ≤ goodmanSharmaConverseC := by
  rw [goodmanSharmaConverseC_def, bernsteinTypeConst_def]
  have hsqrt3_lt : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt6_gt : (2 : ℝ) < Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-- **Theorem 1.2 (universal constants)**: For every $n \ge 2$, $f \in C([0, 1])$, and
$\ell \ge L n$,
$K(f, 1/n^2) \le C \frac{\ell^2}{n^2} (\|\widetilde{U}_n f - f\| + \|\widetilde{U}_\ell f - f\|)$
with universal constants $C = 4 + \sqrt{3} + \widetilde{C}^2$ and $L = 16 \widetilde{C} / 9$
(`main.tex` `th:1.2`). -/
theorem theorem_1_2_uniform {n : ℕ} (hn : 2 ≤ n) (f : C(unitInterval, ℝ)) {l : ℕ}
    (hl : goodmanSharmaConverseL * (n : ℝ) ≤ (l : ℝ)) :
    goodmanSharmaKFunctional f (1 / (n : ℝ) ^ 2) ≤
      goodmanSharmaConverseC * ((l : ℝ) ^ 2 / (n : ℝ) ^ 2) *
        (‖modifiedGoodmanSharmaOp n f - f‖ + ‖modifiedGoodmanSharmaOp l f - f‖) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hl_gt_n : (n : ℝ) < (l : ℝ) :=
    (lt_mul_of_one_lt_left hn_pos one_lt_goodmanSharmaConverseL).trans_le hl
  have hl2 : 2 ≤ l := by
    by_contra hlt
    have hl_le1 : (l : ℝ) ≤ 1 := by exact_mod_cast (by omega : l ≤ 1)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  let U₁ := modifiedGoodmanSharmaOp n f
  let U₂ := modifiedGoodmanSharmaOp n U₁
  let U₃ := modifiedGoodmanSharmaOp n U₂
  obtain ⟨p₃, hp₃, heq₃⟩ := modifiedGoodmanSharmaOp_isSmooth n U₂
  obtain ⟨DU₃, heval_DU₃, hDU₃_on, _, hDU₃_W20fun, hDU₃_W2⟩ := smooth_deriv_witness hp₃ heq₃
  obtain ⟨D2U₃, heval_D2U₃, _, _, _, _⟩ := smooth_deriv_witness (contDiff_smoothD hp₃) hDU₃_on
  have hU₃_reg := restrictUnit_inWeightedSobolevW2Zero_of_contDiff hp₃
  dsimp only at hU₃_reg
  have hU₃_eq : ⟨unitInterval.domRestrict p₃, hp₃.continuous.continuousOn.domRestrict⟩ = U₃ := by
    ext x
    exact (heq₃ x).symm
  rw [hU₃_eq] at hU₃_reg
  have hU₃_W20 : InWeightedSobolevW2Zero U₃ := hU₃_reg.1
  have hU₃_W21 : InWeightedSobolevW2Fun (weightedSecondDeriv U₃) := hU₃_reg.2
  have hU₃_D1_W20fun : InWeightedSobolevW2ZeroFun (weightedSecondDeriv U₃) := by
    simpa [heval_DU₃] using hDU₃_W20fun
  have hU₃_D2_W2fun :
      InWeightedSobolevW2Fun (iteratedWeightedSecondDeriv 2 (evalUnit U₃)) := by
    rw [iteratedWeightedSecondDeriv_succ, iteratedWeightedSecondDeriv_succ,
      iteratedWeightedSecondDeriv_zero, weightedSecondDerivFun_evalUnit, ← heval_DU₃,
      weightedSecondDerivFun_evalUnit]
    exact hDU₃_W2
  have hD2U₃_eq :
      (⟨unitInterval.domRestrict (iteratedWeightedSecondDeriv 2 (evalUnit U₃)),
          hU₃_D2_W2fun.1.domRestrict⟩ : C(unitInterval, ℝ)) = D2U₃ := by
    ext x
    rw [ContinuousMap.coe_mk, unitInterval.domRestrict_apply, ← evalUnit_of_mem D2U₃ x.2,
      heval_D2U₃, iteratedWeightedSecondDeriv_succ, iteratedWeightedSecondDeriv_succ,
      iteratedWeightedSecondDeriv_zero, weightedSecondDerivFun_evalUnit, ← heval_DU₃,
      weightedSecondDerivFun_evalUnit]
  have hnorm_D2U₃ :
      linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit U₃)) = ‖D2U₃‖ := by
    rw [← linftyUnitNorm_evalUnit_eq_norm D2U₃, heval_D2U₃,
      iteratedWeightedSecondDeriv_succ, iteratedWeightedSecondDeriv_succ,
      iteratedWeightedSecondDeriv_zero, weightedSecondDerivFun_evalUnit, ← heval_DU₃,
      weightedSecondDerivFun_evalUnit]
  have hVoro := lemma_4_1 (by omega : 1 ≤ l) hU₃_W20 hU₃_D1_W20fun hU₃_D2_W2fun
  rw [hD2U₃_eq] at hVoro
  have hlam_pos : 0 < tailLambda l :=
    lt_of_lt_of_le (by positivity) (proposition_2_4 hl2).1
  have hcomm_diff : modifiedGoodmanSharmaOp l U₃ - U₃ =
      modifiedGoodmanSharmaOp n
        (modifiedGoodmanSharmaOp n
          (modifiedGoodmanSharmaOp n (modifiedGoodmanSharmaOp l f - f))) := by
    dsimp [U₃, U₂, U₁]
    rw [modifiedGoodmanSharmaOp_comm_three hl2 hn f, modifiedGoodmanSharmaOp_sub,
      modifiedGoodmanSharmaOp_sub, modifiedGoodmanSharmaOp_sub]
  have hcomm_bound :
      ‖modifiedGoodmanSharmaOp l U₃ - U₃‖ ≤
        3 * Real.sqrt 3 * ‖modifiedGoodmanSharmaOp l f - f‖ := by
    rw [hcomm_diff]
    have h1 := lemma_3_1 (by omega : 1 ≤ n)
      (modifiedGoodmanSharmaOp n (modifiedGoodmanSharmaOp n (modifiedGoodmanSharmaOp l f - f)))
    have h2 := lemma_3_1 (by omega : 1 ≤ n)
      (modifiedGoodmanSharmaOp n (modifiedGoodmanSharmaOp l f - f))
    have h3 := lemma_3_1 (by omega : 1 ≤ n) (modifiedGoodmanSharmaOp l f - f)
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    calc ‖modifiedGoodmanSharmaOp n (modifiedGoodmanSharmaOp n
            (modifiedGoodmanSharmaOp n (modifiedGoodmanSharmaOp l f - f)))‖
        ≤ Real.sqrt 3 * ‖modifiedGoodmanSharmaOp n
            (modifiedGoodmanSharmaOp n (modifiedGoodmanSharmaOp l f - f))‖ := h1
      _ ≤ Real.sqrt 3 * (Real.sqrt 3 *
            ‖modifiedGoodmanSharmaOp n (modifiedGoodmanSharmaOp l f - f)‖) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg 3)
      _ ≤ Real.sqrt 3 * (Real.sqrt 3 * (Real.sqrt 3 * ‖modifiedGoodmanSharmaOp l f - f‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg 3)) (Real.sqrt_nonneg 3)
      _ = 3 * Real.sqrt 3 * ‖modifiedGoodmanSharmaOp l f - f‖ := by
          rw [← mul_assoc (Real.sqrt 3) (Real.sqrt 3), hsq3]; ring
  have hlam_D2 : tailLambda l * ‖D2U₃‖ ≤
      tailTheta l * linftyUnitNorm (iteratedWeightedSecondDeriv 3 (evalUnit U₃)) +
        3 * Real.sqrt 3 * ‖modifiedGoodmanSharmaOp l f - f‖ := by
    have hident : tailLambda l • D2U₃ =
        (modifiedGoodmanSharmaOp l U₃ - U₃ + tailLambda l • D2U₃) -
          (modifiedGoodmanSharmaOp l U₃ - U₃) := by abel
    have hnorm_smul : ‖tailLambda l • D2U₃‖ = tailLambda l * ‖D2U₃‖ := by
      rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
    have htri : ‖tailLambda l • D2U₃‖ ≤
        ‖modifiedGoodmanSharmaOp l U₃ - U₃ + tailLambda l • D2U₃‖ +
          ‖modifiedGoodmanSharmaOp l U₃ - U₃‖ := by
      conv_lhs => rw [hident]
      exact norm_sub_le (modifiedGoodmanSharmaOp l U₃ - U₃ + tailLambda l • D2U₃)
        (modifiedGoodmanSharmaOp l U₃ - U₃)
    calc tailLambda l * ‖D2U₃‖
        = ‖tailLambda l • D2U₃‖ := hnorm_smul.symm
      _ ≤ ‖modifiedGoodmanSharmaOp l U₃ - U₃ + tailLambda l • D2U₃‖ +
            ‖modifiedGoodmanSharmaOp l U₃ - U₃‖ := htri
      _ ≤ tailTheta l * linftyUnitNorm (iteratedWeightedSecondDeriv 3 (evalUnit U₃)) +
            3 * Real.sqrt 3 * ‖modifiedGoodmanSharmaOp l f - f‖ :=
          add_le_add hVoro hcomm_bound
  have hD3 : linftyUnitNorm (iteratedWeightedSecondDeriv 3 (evalUnit U₃)) ≤
      bernsteinTypeConst ^ 3 * (n : ℝ) ^ 3 * ‖U₁ - f‖ +
        bernsteinTypeConst * (n : ℝ) * ‖D2U₃‖ := by
    have hD3_raw := linftyUnitNorm_D3_modifiedGoodmanSharmaOp_cube_le hn f
    dsimp only at hD3_raw
    change linftyUnitNorm (iteratedWeightedSecondDeriv 3 (evalUnit U₃)) ≤
      bernsteinTypeConst ^ 3 * (n : ℝ) ^ 3 * ‖U₁ - f‖ +
        bernsteinTypeConst * (n : ℝ) *
          linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit U₃)) at hD3_raw
    rw [hnorm_D2U₃] at hD3_raw
    exact hD3_raw
  have hprop24 := proposition_2_4 hl2
  have htheta_nonneg : 0 ≤ tailTheta l := by
    rw [tailTheta_def]
    exact tsum_nonneg fun k ↦ by split_ifs <;> positivity
  have hstep_theta :
      tailTheta l * linftyUnitNorm (iteratedWeightedSecondDeriv 3 (evalUnit U₃)) ≤
        (4 / (9 * (l : ℝ) ^ 3)) *
          (bernsteinTypeConst ^ 3 * (n : ℝ) ^ 3 * ‖U₁ - f‖ +
            bernsteinTypeConst * (n : ℝ) * ‖D2U₃‖) := by
    have hbt_nonneg : 0 ≤ bernsteinTypeConst := bernsteinTypeConst_pos.le
    have hrhs_nonneg :
        0 ≤ bernsteinTypeConst ^ 3 * (n : ℝ) ^ 3 * ‖U₁ - f‖ +
          bernsteinTypeConst * (n : ℝ) * ‖D2U₃‖ :=
      add_nonneg
        (mul_nonneg (mul_nonneg (pow_nonneg hbt_nonneg 3) (by positivity)) (norm_nonneg _))
        (mul_nonneg (mul_nonneg hbt_nonneg (Nat.cast_nonneg n)) (norm_nonneg _))
    calc tailTheta l * linftyUnitNorm (iteratedWeightedSecondDeriv 3 (evalUnit U₃))
        ≤ tailTheta l * (bernsteinTypeConst ^ 3 * (n : ℝ) ^ 3 * ‖U₁ - f‖ +
            bernsteinTypeConst * (n : ℝ) * ‖D2U₃‖) :=
          mul_le_mul_of_nonneg_left hD3 htheta_nonneg
      _ ≤ (4 / (9 * (l : ℝ) ^ 3)) *
            (bernsteinTypeConst ^ 3 * (n : ℝ) ^ 3 * ‖U₁ - f‖ +
              bernsteinTypeConst * (n : ℝ) * ‖D2U₃‖) :=
          mul_le_mul_of_nonneg_right hprop24.2.2 hrhs_nonneg
  have hL_rew : (4 / (9 * (l : ℝ) ^ 3)) * (bernsteinTypeConst * (n : ℝ) * ‖D2U₃‖) ≤
      (1 / (4 * (l : ℝ) ^ 2)) * ‖D2U₃‖ := by
    rw [goodmanSharmaConverseL_def] at hl
    have hcoeff : (4 / (9 * (l : ℝ) ^ 3)) * (bernsteinTypeConst * (n : ℝ)) ≤
        1 / (4 * (l : ℝ) ^ 2) := by
      rw [show (4 / (9 * (l : ℝ) ^ 3)) * (bernsteinTypeConst * (n : ℝ)) =
            (16 * bernsteinTypeConst * (n : ℝ)) / (36 * (l : ℝ) ^ 3) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
      have hl_mul : 16 * bernsteinTypeConst * (n : ℝ) ≤ 9 * (l : ℝ) := by
        linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 9)).mp
          (by simpa [div_mul_eq_mul_div] using hl)]
      nlinarith [sq_nonneg (l : ℝ)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg D2U₃)
  have hmain_D2 : (1 / (4 * (l : ℝ) ^ 2)) * ‖D2U₃‖ ≤
      (4 * bernsteinTypeConst ^ 3 * (n : ℝ) ^ 3 / (9 * (l : ℝ) ^ 3)) * ‖U₁ - f‖ +
        3 * Real.sqrt 3 * ‖modifiedGoodmanSharmaOp l f - f‖ := by
    have hlow : (1 / (2 * (l : ℝ) ^ 2)) * ‖D2U₃‖ ≤ tailLambda l * ‖D2U₃‖ :=
      mul_le_mul_of_nonneg_right hprop24.1 (norm_nonneg D2U₃)
    have hcomb := (hlow.trans hlam_D2).trans (add_le_add hstep_theta le_rfl)
    have hsplit :
        (4 / (9 * (l : ℝ) ^ 3)) *
            (bernsteinTypeConst ^ 3 * (n : ℝ) ^ 3 * ‖U₁ - f‖ +
              bernsteinTypeConst * (n : ℝ) * ‖D2U₃‖) =
          (4 * bernsteinTypeConst ^ 3 * (n : ℝ) ^ 3 / (9 * (l : ℝ) ^ 3)) * ‖U₁ - f‖ +
            (4 / (9 * (l : ℝ) ^ 3)) * (bernsteinTypeConst * (n : ℝ) * ‖D2U₃‖) := by ring
    have hhalf :
        (1 / (2 * (l : ℝ) ^ 2)) * ‖D2U₃‖ =
          (1 / (4 * (l : ℝ) ^ 2)) * ‖D2U₃‖ + (1 / (4 * (l : ℝ) ^ 2)) * ‖D2U₃‖ := by
      field_simp; ring
    rw [hsplit, hhalf] at hcomb
    linarith [hcomb, hL_rew]
  have hmul_scale : (1 / (n : ℝ) ^ 2) * ‖D2U₃‖ ≤
      (16 * bernsteinTypeConst ^ 3 * (n : ℝ) / (9 * (l : ℝ))) * ‖U₁ - f‖ +
        12 * Real.sqrt 3 * ((l : ℝ) ^ 2 / (n : ℝ) ^ 2) * ‖modifiedGoodmanSharmaOp l f - f‖ := by
    have hscaled := mul_le_mul_of_nonneg_left hmain_D2
      (by positivity : 0 ≤ 4 * (l : ℝ) ^ 2 / (n : ℝ) ^ 2)
    have hleft_eq : (4 * (l : ℝ) ^ 2 / (n : ℝ) ^ 2) * ((1 / (4 * (l : ℝ) ^ 2)) * ‖D2U₃‖) =
        (1 / (n : ℝ) ^ 2) * ‖D2U₃‖ := by field_simp
    have hright_eq :
        (4 * (l : ℝ) ^ 2 / (n : ℝ) ^ 2) *
          ((4 * bernsteinTypeConst ^ 3 * (n : ℝ) ^ 3 / (9 * (l : ℝ) ^ 3)) * ‖U₁ - f‖ +
            3 * Real.sqrt 3 * ‖modifiedGoodmanSharmaOp l f - f‖) =
          (16 * bernsteinTypeConst ^ 3 * (n : ℝ) / (9 * (l : ℝ))) * ‖U₁ - f‖ +
            12 * Real.sqrt 3 * ((l : ℝ) ^ 2 / (n : ℝ) ^ 2) *
              ‖modifiedGoodmanSharmaOp l f - f‖ := by
      field_simp; ring
    linarith
  have h16_le : 16 * bernsteinTypeConst ^ 3 * (n : ℝ) / (9 * (l : ℝ)) ≤
      bernsteinTypeConst ^ 2 := by
    rw [goodmanSharmaConverseL_def] at hl
    rw [div_le_iff₀ (by positivity)]
    have hl_mul : 16 * bernsteinTypeConst * (n : ℝ) ≤ 9 * (l : ℝ) := by
      linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 9)).mp
        (by simpa [div_mul_eq_mul_div] using hl)]
    nlinarith [sq_nonneg bernsteinTypeConst]
  have h412 : (1 / (n : ℝ) ^ 2) * ‖D2U₃‖ ≤
      bernsteinTypeConst ^ 2 * ‖U₁ - f‖ +
        12 * Real.sqrt 3 * ((l : ℝ) ^ 2 / (n : ℝ) ^ 2) *
          ‖modifiedGoodmanSharmaOp l f - f‖ := by
    calc (1 / (n : ℝ) ^ 2) * ‖D2U₃‖
        ≤ (16 * bernsteinTypeConst ^ 3 * (n : ℝ) / (9 * (l : ℝ))) * ‖U₁ - f‖ +
            12 * Real.sqrt 3 * ((l : ℝ) ^ 2 / (n : ℝ) ^ 2) *
              ‖modifiedGoodmanSharmaOp l f - f‖ := hmul_scale
      _ ≤ bernsteinTypeConst ^ 2 * ‖U₁ - f‖ +
            12 * Real.sqrt 3 * ((l : ℝ) ^ 2 / (n : ℝ) ^ 2) *
              ‖modifiedGoodmanSharmaOp l f - f‖ :=
          add_le_add (mul_le_mul_of_nonneg_right h16_le (norm_nonneg _)) le_rfl
  have h413 : ‖f - U₃‖ ≤ (4 + Real.sqrt 3) * ‖U₁ - f‖ := by
    have hd1 : U₁ - U₂ = modifiedGoodmanSharmaOp n (f - U₁) := by
      dsimp [U₂, U₁]; rw [modifiedGoodmanSharmaOp_sub]
    have hd2 : U₂ - U₃ = modifiedGoodmanSharmaOp n (modifiedGoodmanSharmaOp n (f - U₁)) := by
      dsimp [U₃, U₂, U₁]; rw [modifiedGoodmanSharmaOp_sub, modifiedGoodmanSharmaOp_sub]
    have hb1 : ‖U₁ - U₂‖ ≤ Real.sqrt 3 * ‖U₁ - f‖ := by
      rw [hd1, ← norm_sub_rev f U₁]
      exact lemma_3_1 (by omega : 1 ≤ n) (f - U₁)
    have hb2 : ‖U₂ - U₃‖ ≤ 3 * ‖U₁ - f‖ := by
      rw [hd2]
      have h_a := lemma_3_1 (by omega : 1 ≤ n) (modifiedGoodmanSharmaOp n (f - U₁))
      have h_b := lemma_3_1 (by omega : 1 ≤ n) (f - U₁)
      rw [norm_sub_rev f U₁] at h_b
      calc ‖modifiedGoodmanSharmaOp n (modifiedGoodmanSharmaOp n (f - U₁))‖
          ≤ Real.sqrt 3 * ‖modifiedGoodmanSharmaOp n (f - U₁)‖ := h_a
        _ ≤ Real.sqrt 3 * (Real.sqrt 3 * ‖U₁ - f‖) :=
            mul_le_mul_of_nonneg_left h_b (Real.sqrt_nonneg 3)
        _ = 3 * ‖U₁ - f‖ := by
            rw [← mul_assoc, Real.mul_self_sqrt (by norm_num)]
    have hsplit : f - U₃ = (f - U₁) + (U₁ - U₂) + (U₂ - U₃) := by abel
    have htri : ‖f - U₃‖ ≤ ‖f - U₁‖ + ‖U₁ - U₂‖ + ‖U₂ - U₃‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_sub_rev f U₁] at htri
    linarith
  have hK := goodmanSharmaKFunctional_le f (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2) hU₃_W20 hU₃_W21
  rw [hnorm_D2U₃] at hK
  have hK_mid : goodmanSharmaKFunctional f (1 / (n : ℝ) ^ 2) ≤
      goodmanSharmaConverseC * ‖U₁ - f‖ +
        12 * Real.sqrt 3 * ((l : ℝ) ^ 2 / (n : ℝ) ^ 2) *
          ‖modifiedGoodmanSharmaOp l f - f‖ := by
    rw [goodmanSharmaConverseC_def]
    linarith
  have hratio_ge : 1 ≤ (l : ℝ) ^ 2 / (n : ℝ) ^ 2 :=
    (one_le_div (by positivity)).mpr (pow_le_pow_left₀ hn_pos.le hl_gt_n.le 2)
  have hterm1 : goodmanSharmaConverseC * ‖U₁ - f‖ ≤
      goodmanSharmaConverseC * ((l : ℝ) ^ 2 / (n : ℝ) ^ 2) * ‖U₁ - f‖ := by
    rw [mul_assoc goodmanSharmaConverseC ((l : ℝ) ^ 2 / (n : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (norm_nonneg _) hratio_ge) goodmanSharmaConverseC_pos.le
  have hterm2 :
      12 * Real.sqrt 3 * ((l : ℝ) ^ 2 / (n : ℝ) ^ 2) * ‖modifiedGoodmanSharmaOp l f - f‖ ≤
        goodmanSharmaConverseC * ((l : ℝ) ^ 2 / (n : ℝ) ^ 2) *
          ‖modifiedGoodmanSharmaOp l f - f‖ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right twelve_mul_sqrt_three_le_converseC (by positivity))
      (norm_nonneg _)
  calc goodmanSharmaKFunctional f (1 / (n : ℝ) ^ 2)
      ≤ goodmanSharmaConverseC * ‖U₁ - f‖ +
          12 * Real.sqrt 3 * ((l : ℝ) ^ 2 / (n : ℝ) ^ 2) *
            ‖modifiedGoodmanSharmaOp l f - f‖ := hK_mid
    _ ≤ goodmanSharmaConverseC * ((l : ℝ) ^ 2 / (n : ℝ) ^ 2) * ‖U₁ - f‖ +
          goodmanSharmaConverseC * ((l : ℝ) ^ 2 / (n : ℝ) ^ 2) *
            ‖modifiedGoodmanSharmaOp l f - f‖ := add_le_add hterm1 hterm2
    _ = goodmanSharmaConverseC * ((l : ℝ) ^ 2 / (n : ℝ) ^ 2) *
          (‖modifiedGoodmanSharmaOp n f - f‖ + ‖modifiedGoodmanSharmaOp l f - f‖) := by ring

/-- **Theorem 1.2**: Strong converse inequality of Type B in the Ditzian--Ivanov sense
(`main.tex` `th:1.2`). -/
theorem theorem_1_2 (f : C(unitInterval, ℝ)) {n : ℕ} (hn : 2 ≤ n) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧
      ∀ {l : ℕ}, L * (n : ℝ) ≤ (l : ℝ) →
        goodmanSharmaKFunctional f (1 / (n : ℝ) ^ 2) ≤
          C * ((l : ℝ) ^ 2 / (n : ℝ) ^ 2) *
            (‖modifiedGoodmanSharmaOp n f - f‖ + ‖modifiedGoodmanSharmaOp l f - f‖) :=
  ⟨goodmanSharmaConverseC, goodmanSharmaConverseL,
    goodmanSharmaConverseC_pos, goodmanSharmaConverseL_pos,
    fun {_} hl ↦ theorem_1_2_uniform hn f hl⟩

/-- Monotonicity of `goodmanSharmaKFunctional f t` in `t ≥ 0`. -/
theorem goodmanSharmaKFunctional_mono (f : C(unitInterval, ℝ)) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    goodmanSharmaKFunctional f s ≤ goodmanSharmaKFunctional f t := by
  have hne : {r : ℝ | ∃ g : C(unitInterval, ℝ), InWeightedSobolevW2Zero g ∧
      InWeightedSobolevW2Fun (weightedSecondDeriv g) ∧
      r = ‖f - g‖ + t * linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit g))}.Nonempty := by
    refine ⟨‖f - 0‖ + t * linftyUnitNorm (iteratedWeightedSecondDeriv 2 (evalUnit 0)),
      0, inWeightedSobolevW2Zero_zero, ?_, rfl⟩
    have hev : evalUnit (0 : C(unitInterval, ℝ)) = fun _ ↦ 0 := by
      ext x
      by_cases hx : x ∈ unitInterval
      · simp [hx]
      · simp [evalUnit_def, hx]
    have hD : weightedSecondDeriv (0 : C(unitInterval, ℝ)) = fun _ ↦ 0 := by
      ext x
      rw [weightedSecondDeriv_def, hev, weightedSecondDerivFun_zero_fun]
    rw [hD]
    exact inWeightedSobolevW2Fun_zero
  rw [goodmanSharmaKFunctional_def f t]
  refine le_csInf hne ?_
  rintro r ⟨g, hg₀, hg₁, rfl⟩
  exact (goodmanSharmaKFunctional_le f hs hg₀ hg₁).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hst (linftyUnitNorm_nonneg _)))

/-- **Remark (Section 1)**: Equivalence
$K(f, 1/n^2) \sim \|\widetilde{U}_n f - f\| + \|\widetilde{U}_{kn} f - f\|$
uniformly for $n \ge 2$ and $f \in C([0, 1])$ (`main.tex` lines 192--195), realized with
$k = 16$. -/
theorem kFunctional_equiv_modifiedGoodmanSharmaOp :
    ∃ (k : ℕ), 1 ≤ k ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ f : C(unitInterval, ℝ),
        c₁ * (‖modifiedGoodmanSharmaOp n f - f‖ + ‖modifiedGoodmanSharmaOp (k * n) f - f‖) ≤
          goodmanSharmaKFunctional f (1 / (n : ℝ) ^ 2) ∧
        goodmanSharmaKFunctional f (1 / (n : ℝ) ^ 2) ≤
          c₂ * (‖modifiedGoodmanSharmaOp n f - f‖ + ‖modifiedGoodmanSharmaOp (k * n) f - f‖) := by
  let c₁ : ℝ := 1 / (2 * (1 + Real.sqrt 3))
  let c₂ : ℝ := goodmanSharmaConverseC * ((16 : ℕ) : ℝ) ^ 2
  refine ⟨16, by omega, c₁, c₂, by positivity,
    mul_pos goodmanSharmaConverseC_pos (by norm_num), fun {n} hn f ↦ ⟨?_, ?_⟩⟩
  · have hkn2 : 2 ≤ 16 * n := by omega
    have h1 := theorem_1_1 hn f
    have h2 := theorem_1_1 hkn2 f
    have ht_le : 1 / ((16 * n : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact pow_le_pow_left₀ hn_pos (by push_cast; linarith) 2
    have hK_mono := goodmanSharmaKFunctional_mono f
      (by positivity : 0 ≤ 1 / ((16 * n : ℕ) : ℝ) ^ 2) ht_le
    have hsum : ‖modifiedGoodmanSharmaOp n f - f‖ +
          ‖modifiedGoodmanSharmaOp (16 * n) f - f‖ ≤
        (2 * (1 + Real.sqrt 3)) * goodmanSharmaKFunctional f (1 / (n : ℝ) ^ 2) := by
      have h2' := h2.trans (mul_le_mul_of_nonneg_left hK_mono (by positivity))
      linarith
    rw [show c₁ = (2 * (1 + Real.sqrt 3))⁻¹ from one_div _]
    exact (inv_mul_le_iff₀ (by positivity)).mpr hsum
  · have hL_le : goodmanSharmaConverseL ≤ (16 : ℝ) := by
      rw [goodmanSharmaConverseL_def, bernsteinTypeConst_def]
      have hsqrt6 : Real.sqrt 6 < 5 / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hcond : goodmanSharmaConverseL * (n : ℝ) ≤ ((16 * n : ℕ) : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right hL_le (Nat.cast_nonneg n)
    have hconv := theorem_1_2_uniform hn f hcond
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hratio : ((16 * n : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 2 = ((16 : ℕ) : ℝ) ^ 2 := by
      push_cast
      field_simp
    rw [hratio] at hconv
    exact hconv

/-! ### Counterexample Refuting `\eqref{eq:4.5}` in the Proof of Lemma 4.2 -/

/-- Counterexample refuting `\eqref{eq:4.5}` (`main.tex` line 779), which omits the factor of `2`
in the negative-part correction: for $n = 200$, $k = 1$ ($\xi_1 = 0$), and
$x = 1/500 \in (\xi_1, 1/n] \subset [\frac{k-1}{n}, \frac{k}{n}]$, we have $B_{200, 1}(1/500) < 0$
and $b_{200}(1/500) > 4(200 - 1) + |B_{200, 1}(1/500)|$ (in fact equal to
$4(200 - 1) + 2|B_{200, 1}(1/500)|$). -/
theorem erratum_eq_4_5_counterexample :
    ∃ (n k : ℕ) (x : ℝ), 2 ≤ n ∧ 1 ≤ k ∧ 2 * k < n ∧
      ((k : ℝ) - 1) / (n : ℝ) ≤ x ∧ x ≤ (k : ℝ) / (n : ℝ) ∧
      Real.sqrt (k.choose 2 : ℝ) /
          (Real.sqrt (k.choose 2 : ℝ) + Real.sqrt ((n - k).choose 2 : ℝ)) ≤ x ∧
      0 < x ∧ x < 1 ∧ termB n (k : ℤ) x < 0 ∧
      4 * ((n : ℝ) - 1) + |termB n (k : ℤ) x| < auxiliaryB n x := by
  have hx : (1 / 500 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hB1_neg : termB 200 (1 : ℤ) (1 / 500 : ℝ) < 0 := by
    have hT' : 0 < deriv (auxiliaryT 200 (1 : ℤ)) (1 / 500 : ℝ) := by
      rw [deriv_auxiliaryT 200 (1 : ℤ) hx]
      norm_num
    have hP' : 0 < deriv (bernsteinBasis 200 (1 : ℤ)) (1 / 500 : ℝ) := by
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl,
        deriv_bernsteinBasis_interior le_rfl (by omega) (1 / 500 : ℝ)]
      norm_num
    have hj : 0 < jacobiWeight (1 / 500 : ℝ) := jacobiWeight_pos hx
    rw [termB_def]
    have hneg_fac : -(2 * jacobiWeight (1 / 500 : ℝ) / (200 : ℝ)) < 0 := by linarith
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg_fac hT') hP'
  refine ⟨200, 1, (1 / 500 : ℝ), by omega, le_rfl, by omega, by norm_num, by norm_num,
    by rw [Nat.choose_eq_zero_of_lt (by norm_num : 1 < 2), Nat.cast_zero,
      Real.sqrt_zero, zero_div]; norm_num,
    hx.1, hx.2, hB1_neg, ?_⟩
  have hzero : ∀ j ∈ Finset.range (200 + 1), j ≠ 1 →
      max (-termB 200 (j : ℤ) (1 / 500 : ℝ)) 0 = 0 := by
    intro j hj hne
    rw [max_eq_right_iff, neg_nonpos]
    by_contra hlt
    push Not at hlt
    obtain ⟨hj1, _, hj_low, _, _⟩ :=
      termB_neg_imp (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        (by norm_num) (by norm_num) hlt
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 2 ≤ j)
    norm_num at hj_low
    linarith
  have hb := auxiliaryB_eq_four_pred_add_two_max (by omega : 2 ≤ 200) hx
  rw [Finset.sum_eq_single 1 hzero (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h),
    Nat.cast_one, max_eq_left (neg_nonneg.mpr hB1_neg.le)] at hb
  rw [Nat.cast_one, abs_of_neg hB1_neg]
  linarith

end Papers.arxiv_2410_06908
