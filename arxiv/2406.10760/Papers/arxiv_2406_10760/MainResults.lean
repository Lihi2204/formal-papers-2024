module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Kuo Chen, Arnab Sen, Qiang Wu, "Joint
   parameter estimations for spin glasses", arXiv:2406.10760, https://arxiv.org/abs/2406.10760.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10760.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import Papers.arxiv_2406_10760.HessianLowerBound
import Papers.arxiv_2406_10760.MPLEConsistency
import Papers.arxiv_2406_10760.OperatorNorm
import PaperLib.Probability.Concentration.SubgaussianMomentClass
import PaperLib.Probability.Concentration.HansonWright.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Main Joint Estimation Results and Sherrington–Kirkpatrick Witness (`arXiv:2406.10760`)

This module combines the deterministic existence and $\sqrt{N}$-consistency theorem
(`Papers.arxiv_2406_10760.MPLEConsistency`), the operator-norm concentration theorem
(`Papers.arxiv_2406_10760.OperatorNorm`), and the exponential Hessian dispersion lower bound
(`Papers.arxiv_2406_10760.HessianLowerBound`) to establish:

- **Theorem 1.7 (`thm:conclu`)** in both quenched (`thm_conclu_quenched`) and annealed
  (`thm_conclu_annealed`) forms: under Assumption `ass:graph`, symmetric $\kappa^2$-sub-Gaussian
  disorder with vanishing diagonal, and a uniform positive variance lower bound
  $\sigma_0^2 \le \mathbb{E}[G_{ij}^2]$, the bivariate MPLE $(\hat{\beta}(\tau), \hat{h}(\tau))$
  exists and is jointly $\sqrt{N}$-consistent with high disorder probability (and high annealed
  probability).
- **Example 1.8 (Classical Sherrington–Kirkpatrick model)**
  (`example_classical_SK_mple_consistency`): constructs the i.i.d. standard Gaussian disorder
  `skGaussianMatrix` under `skGaussianMeasure` on complete graphs `(⊤ : SimpleGraph (Fin N))`,
  verifies all hypotheses of Theorem 1.7 jointly (`C_deg = 1`, `κ = 1`, `σ₀ = 1`), and deduces
  quenched and annealed joint $\sqrt{N}$-consistency of the bivariate MPLE.
- **Remark 1.9 (`remark_curie_weiss_nonidentifiability`)**: verifies the algebraic
  non-identifiability observation for the dense ferromagnetic Curie–Weiss mean-field equation
  $t = \tanh(\beta t + h)$ on $(0, \infty)^2$.

## Main declarations

- `Papers.arxiv_2406_10760.thm_conclu_quenched`
- `Papers.arxiv_2406_10760.thm_conclu_annealed`
- `Papers.arxiv_2406_10760.skGaussianMeasure`
- `Papers.arxiv_2406_10760.skGaussianMatrix`
- `Papers.arxiv_2406_10760.isSubgaussianSymmMatrix_skGaussianMatrix`
- `Papers.arxiv_2406_10760.skGaussianMatrix_var_eq_one`
- `Papers.arxiv_2406_10760.example_classical_SK_mple_consistency`
- `Papers.arxiv_2406_10760.remark_curie_weiss_nonidentifiability`

## Source correspondence

In `main.tex` (`arXiv:2406.10760`, lines 400–421):
- Theorem 1.7 (`\label{thm:conclu}`, lines 400–407): `thm_conclu_quenched`, `thm_conclu_annealed`.
- Example 1.8 (lines 413–415): `skGaussianMeasure`, `skGaussianMatrix`,
  `example_classical_SK_mple_consistency`.
- Remark 1.9 (lines 417–421): `remark_curie_weiss_nonidentifiability`.

## Formalization Notes

In `main.tex` lines 400–407 (`thm:conclu`), the statement requires only that $G$ be a symmetric
$\kappa^2$-sub-Gaussian matrix with vanishing diagonal, omitting a lower bound on the entry
variances (satisfied trivially by $G \equiv 0$, for which no MPLE exists; see
`erratum_thm_conclu_zero_disorder_counterexample`). Both `thm_conclu_quenched` and
`thm_conclu_annealed` include the sharp uniform variance lower bound
$\sigma_0^2 \le \mathbb{E}[G_{ij}^2]$ ($\sigma_0 > 0$).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology BigOperators Matrix.Norms.L2Operator

namespace Papers.arxiv_2406_10760

/-! ### 1. Moment Extraction from Sub-Gaussianity and Good Disorder Event -/

section Theorem17

private lemma integrable_abs_cube_and_le_of_hasSubgaussianMGF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c P) :
    Integrable (fun ω ↦ |X ω| ^ 3) P ∧
      ∫ ω, |X ω| ^ 3 ∂P ≤ (2 * Real.sqrt (c : ℝ) * Real.sqrt 3) ^ 3 := by
  have hmb := PaperLib.ProbabilityTheory.HasSubgaussianMGF.isSubgaussianMomentBounded hX
  have hmem3 : MemLp X (3 : ℝ≥0∞) P := hmb.memLp_natCast (k := 3) (by omega)
  have hint3 : Integrable (fun ω ↦ |X ω| ^ 3) P := by
    have h1 := hmem3.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.norm_eq_abs, Real.rpow_natCast] using h1
  have hle : ∫ ω, |X ω| ^ 3 ∂P ≤ (2 * Real.sqrt (c : ℝ) * Real.sqrt 3) ^ 3 := by
    have h1 := hmb.integral_abs_rpow_le (p := (3 : ℝ)) (by norm_num)
    simpa [Real.rpow_natCast] using h1
  exact ⟨hint3, hle⟩

private lemma measurable_disorderCouplingMatrix {Ω V : Type*} [MeasurableSpace Ω]
    [Fintype V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    {G : Ω → Matrix V V ℝ} (hGmeas : ∀ i j, Measurable (fun ω ↦ G ω i j)) :
    ∀ i j : V, Measurable (fun ω ↦ disorderCouplingMatrix Γ (G ω) i j) := fun i j ↦ by
  by_cases hadj : Γ.Adj i j
  · have heq : (fun ω ↦ disorderCouplingMatrix Γ (G ω) i j) =
        fun ω ↦ (1 / Real.sqrt Γ.averageDegree) * G ω i j := by
      ext ω; simp [disorderCouplingMatrix_apply, hadj]
    rw [heq]; exact measurable_const.mul (hGmeas i j)
  · have heq : (fun ω ↦ disorderCouplingMatrix Γ (G ω) i j) = fun _ ↦ 0 := by
      ext ω; simp [disorderCouplingMatrix_apply, hadj]
    rw [heq]; exact measurable_const

private lemma measurable_l2_opNorm_matrix {Ω V : Type*} [MeasurableSpace Ω]
    [Fintype V] [DecidableEq V] {A : Ω → Matrix V V ℝ}
    (hA : ∀ i j : V, Measurable (fun ω ↦ A ω i j)) :
    Measurable (fun ω ↦ ‖A ω‖) := by
  have hcont : Continuous (fun f : (V × V → ℝ) ↦ ‖Matrix.of (fun i j ↦ f (i, j))‖) :=
    Metric.continuous_iff.mpr fun x ε hε ↦ by
      let M : ℝ := (Fintype.card V : ℝ) + 1
      have hM : 0 < M := by positivity
      refine ⟨ε / M, div_pos hε hM, fun y hy ↦ ?_⟩
      have htri : |‖Matrix.of (fun i j ↦ y (i, j))‖ - ‖Matrix.of (fun i j ↦ x (i, j))‖| ≤
          ‖Matrix.of (fun i j ↦ y (i, j) - x (i, j))‖ := by
        have hsub : Matrix.of (fun i j ↦ y (i, j)) - Matrix.of (fun i j ↦ x (i, j)) =
            Matrix.of (fun i j ↦ y (i, j) - x (i, j)) := by ext i j; rfl
        rw [← hsub]
        exact abs_norm_sub_norm_le _ _
      have hfrob : ‖Matrix.of (fun i j ↦ y (i, j) - x (i, j))‖ ≤
          Real.sqrt (∑ i : V, ∑ j : V, (y (i, j) - x (i, j)) ^ 2) :=
        l2_opNorm_le_frobenius _
      have hsum : ∑ i : V, ∑ j : V, (y (i, j) - x (i, j)) ^ 2 ≤
          ((Fintype.card V : ℝ) * dist y x) ^ 2 := by
        have hpt : ∀ i j : V, (y (i, j) - x (i, j)) ^ 2 ≤ dist y x ^ 2 := fun i j ↦ by
          have hd : |y (i, j) - x (i, j)| ≤ dist y x := by
            simpa [Real.dist_eq] using dist_le_pi_dist y x (i, j)
          nlinarith [sq_abs (y (i, j) - x (i, j)), abs_nonneg (y (i, j) - x (i, j)),
            dist_nonneg (x := y) (y := x)]
        calc ∑ i : V, ∑ j : V, (y (i, j) - x (i, j)) ^ 2
            ≤ ∑ _i : V, ∑ _j : V, dist y x ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
          _ = ((Fintype.card V : ℝ) * dist y x) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hsq : Real.sqrt (∑ i : V, ∑ j : V, (y (i, j) - x (i, j)) ^ 2) ≤
          (Fintype.card V : ℝ) * dist y x :=
        (Real.sqrt_le_sqrt hsum).trans_eq
          (Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) dist_nonneg))
      have hMlt : M * dist y x < ε := by
        simpa [mul_div_cancel₀ ε hM.ne'] using mul_lt_mul_of_pos_left hy hM
      rw [Real.dist_eq]
      nlinarith [dist_nonneg (x := y) (y := x)]
  have heq : (fun ω ↦ ‖A ω‖) =
      (fun f : (V × V → ℝ) ↦ ‖Matrix.of (fun i j ↦ f (i, j))‖) ∘
        fun ω p ↦ A ω p.1 p.2 := by
    ext ω; rfl
  rw [heq]
  exact hcont.measurable.comp (measurable_pi_iff.mpr fun p ↦ hA p.1 p.2)

private lemma measurable_tildeTN_disorder {Ω V : Type*} [MeasurableSpace Ω]
    [Fintype V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    {G : Ω → Matrix V V ℝ} (hGmeas : ∀ i j, Measurable (fun ω ↦ G ω i j))
    (σ : V → Bool) (β h : ℝ) :
    Measurable (fun ω ↦ tildeTN (disorderCouplingMatrix Γ (G ω)) σ β h) := by
  have hmJ := measurable_disorderCouplingMatrix Γ hGmeas
  have hm_lf : ∀ i : V, Measurable (fun ω ↦ localField (disorderCouplingMatrix Γ (G ω)) σ i) :=
    fun i ↦ by
      have heq : (fun ω ↦ localField (disorderCouplingMatrix Γ (G ω)) σ i) =
          fun ω ↦ ∑ j : V, disorderCouplingMatrix Γ (G ω) i j * isingSpin (σ j) := by
        ext ω; exact localField_apply _ _ _
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun j _ ↦ (hmJ i j).mul measurable_const
  have hm_sech : ∀ i : V, Measurable (fun ω ↦ sechSq (disorderCouplingMatrix Γ (G ω)) σ β h i) :=
    fun i ↦ by
      have heq : (fun ω ↦ sechSq (disorderCouplingMatrix Γ (G ω)) σ β h i) =
          fun ω ↦ (Real.cosh (β * localField (disorderCouplingMatrix Γ (G ω)) σ i + h))⁻¹ ^ 2 := by
        ext ω; exact sechSq_apply _ _ _ _ _
      rw [heq]
      exact (((Real.continuous_cosh.comp
        ((continuous_const.mul continuous_id).add continuous_const)).inv₀ fun _ ↦
        (Real.cosh_pos _).ne').pow 2).measurable.comp (hm_lf i)
  have heq : (fun ω ↦ tildeTN (disorderCouplingMatrix Γ (G ω)) σ β h) =
      fun ω ↦ (1 / (Fintype.card V : ℝ) ^ 2) * ∑ i : V, ∑ j : V,
        sechSq (disorderCouplingMatrix Γ (G ω)) σ β h i *
        sechSq (disorderCouplingMatrix Γ (G ω)) σ β h j *
        (localField (disorderCouplingMatrix Γ (G ω)) σ i -
          localField (disorderCouplingMatrix Γ (G ω)) σ j) ^ 2 := by
    ext ω; exact tildeTN_def _ _ _ _
  rw [heq]
  exact measurable_const.mul <| Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦
      ((hm_sech i).mul (hm_sech j)).mul (((hm_lf i).sub (hm_lf j)).pow_const 2)

private lemma exists_good_disorder_event
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    (Γ : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (Γ n).Adj] {C_deg : ℝ}
    (hgraph : SatisfiesSpinGlassGraphAssumptions atTop Γ C_deg)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : ∀ n, Ω n → Matrix (V n) (V n) ℝ} {κ : ℝ≥0} {σ₀ β₀ h₀ : ℝ}
    (hκ : 0 < (κ : ℝ)) (hσ₀ : 0 < σ₀) (hβ₀ : 0 < β₀)
    (hG : ∀ n, IsSubgaussianSymmMatrix (P n) (G n) κ)
    (hvar : ∀ n, ∀ p : {p : V n × V n // p.1 < p.2},
      σ₀ ^ 2 ≤ ∫ ω, G n ω p.1.1 p.1.2 ^ 2 ∂(P n)) :
    ∃ M : ℝ, 0 < M ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      let E : ∀ n, Set (Ω n) := fun n ↦
        {ω | ‖disorderCouplingMatrix (Γ n) (G n ω)‖ ≤ M ∧
          ∀ σ : V n → Bool, c₀ < tildeTN (disorderCouplingMatrix (Γ n) (G n ω)) σ β₀ h₀}
      (∀ n, MeasurableSet (E n)) ∧
      Tendsto (fun n ↦ (P n).real (E n)) atTop (𝓝 1) := by
  classical
  obtain ⟨hC_pos, _, hdeg_ev⟩ := satisfiesSpinGlassGraphAssumptions_iff.mp hgraph
  obtain ⟨hev_V, hV_top, hd_top, _⟩ := tendsto_card_and_averageDegree_of_graphAssumptions Γ hgraph
  obtain ⟨M, hM_pos, hnorm_one⟩ := tendsto_prob_l2_opNorm_le_one Γ hgraph hκ hG
  let B : ℝ := (2 * Real.sqrt ((κ ^ 2 : ℝ≥0) : ℝ) * Real.sqrt 3) ^ 3
  have hB_pos : 0 < B := by
    dsimp only [B]
    have hk2 : (0 : ℝ) < ((κ ^ 2 : ℝ≥0) : ℝ) := by exact_mod_cast pow_pos hκ 2
    positivity
  obtain ⟨c₀, hc₀_pos, c, hc_pos, K, _, d₀, _, hTN_single⟩ :=
    prob_min_tildeTN_le_of_var_ge (β := β₀) (h := h₀) hβ₀ hσ₀ hB_pos hC_pos
  have hE_meas : ∀ n, MeasurableSet
      {ω | ‖disorderCouplingMatrix (Γ n) (G n ω)‖ ≤ M ∧
        ∀ σ : V n → Bool, c₀ < tildeTN (disorderCouplingMatrix (Γ n) (G n ω)) σ β₀ h₀} := by
    intro n
    obtain ⟨_, _, hG_meas, _, _⟩ := isSubgaussianSymmMatrix_iff.mp (hG n)
    have hnorm_meas : MeasurableSet {ω | ‖disorderCouplingMatrix (Γ n) (G n ω)‖ ≤ M} :=
      measurableSet_le
        (measurable_l2_opNorm_matrix (measurable_disorderCouplingMatrix (Γ n) hG_meas))
        measurable_const
    have hTN_meas : MeasurableSet
        {ω | ∀ σ : V n → Bool, c₀ < tildeTN (disorderCouplingMatrix (Γ n) (G n ω)) σ β₀ h₀} := by
      have heq :
          {ω | ∀ σ : V n → Bool, c₀ < tildeTN (disorderCouplingMatrix (Γ n) (G n ω)) σ β₀ h₀} =
            ⋂ σ : V n → Bool,
              {ω | c₀ < tildeTN (disorderCouplingMatrix (Γ n) (G n ω)) σ β₀ h₀} := by
        ext ω; simp
      rw [heq]
      exact MeasurableSet.iInter fun σ ↦
        measurableSet_lt measurable_const (measurable_tildeTN_disorder (Γ n) hG_meas σ β₀ h₀)
    exact hnorm_meas.inter hTN_meas
  refine ⟨M, hM_pos, c₀, hc₀_pos, hE_meas, ?_⟩
  have hbad_norm_zero : Tendsto
      (fun n ↦ (P n).real {ω | M < ‖disorderCouplingMatrix (Γ n) (G n ω)‖}) atTop (𝓝 0) := by
    have heq :
        (fun n ↦ (P n).real {ω | M < ‖disorderCouplingMatrix (Γ n) (G n ω)‖}) =
          fun n ↦ 1 - (P n).real {ω | ‖disorderCouplingMatrix (Γ n) (G n ω)‖ ≤ M} :=
      funext fun n ↦ by
        obtain ⟨_, _, hG_meas, _, _⟩ := isSubgaussianSymmMatrix_iff.mp (hG n)
        have hm : NullMeasurableSet {ω | ‖disorderCouplingMatrix (Γ n) (G n ω)‖ ≤ M} (P n) :=
          (measurableSet_le
            (measurable_l2_opNorm_matrix (measurable_disorderCouplingMatrix (Γ n) hG_meas))
            measurable_const).nullMeasurableSet
        rw [← show ({ω | ‖disorderCouplingMatrix (Γ n) (G n ω)‖ ≤ M})ᶜ =
            {ω | M < ‖disorderCouplingMatrix (Γ n) (G n ω)‖} by ext ω; simp [not_le]]
        exact probReal_compl_eq_one_sub₀ (μ := P n) hm
    rw [heq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hnorm_one
  have hbad_TN_zero : Tendsto
      (fun n ↦ (P n).real {ω | ∃ σ : V n → Bool,
        tildeTN (disorderCouplingMatrix (Γ n) (G n ω)) σ β₀ h₀ ≤ c₀}) atTop (𝓝 0) := by
    have hexp_zero : Tendsto
        (fun n ↦ K * Real.exp (-c * (Fintype.card (V n) : ℝ))) atTop (𝓝 0) := by
      have hneg : Tendsto (fun n ↦ -c * (Fintype.card (V n) : ℝ)) atTop atBot := by
        have h1 : Tendsto (fun n ↦ -(c * (Fintype.card (V n) : ℝ))) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (hV_top.const_mul_atTop hc_pos)
        exact h1.congr fun n ↦ by ring
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul K
    have hle_ev : ∀ᶠ n in atTop,
        (P n).real {ω | ∃ σ : V n → Bool,
          tildeTN (disorderCouplingMatrix (Γ n) (G n ω)) σ β₀ h₀ ≤ c₀} ≤
          K * Real.exp (-c * (Fintype.card (V n) : ℝ)) := by
      filter_upwards [hev_V, hd_top.eventually (eventually_ge_atTop d₀), hdeg_ev] with
        n hNn hdn hdegn
      obtain ⟨hG_symm, _, hG_meas, hG_ind, hG_sub⟩ := isSubgaussianSymmMatrix_iff.mp (hG n)
      exact hTN_single (Γ n) hNn hdn hdegn hG_symm hG_meas hG_ind
        (fun p ↦ (integrable_abs_cube_and_le_of_hasSubgaussianMGF (hG_sub p)).1)
        (fun p ↦ (hG_sub p).integral_eq_zero)
        (hvar n)
        (fun p ↦ (integrable_abs_cube_and_le_of_hasSubgaussianMGF (hG_sub p)).2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle_ev
  have hbad_sum_zero : Tendsto
      (fun n ↦ (P n).real {ω | M < ‖disorderCouplingMatrix (Γ n) (G n ω)‖} +
        (P n).real {ω | ∃ σ : V n → Bool,
          tildeTN (disorderCouplingMatrix (Γ n) (G n ω)) σ β₀ h₀ ≤ c₀}) atTop (𝓝 0) := by
    simpa using hbad_norm_zero.add hbad_TN_zero
  have hlow : ∀ n,
      1 - ((P n).real {ω | M < ‖disorderCouplingMatrix (Γ n) (G n ω)‖} +
        (P n).real {ω | ∃ σ : V n → Bool,
          tildeTN (disorderCouplingMatrix (Γ n) (G n ω)) σ β₀ h₀ ≤ c₀}) ≤
        (P n).real {ω | ‖disorderCouplingMatrix (Γ n) (G n ω)‖ ≤ M ∧
          ∀ σ : V n → Bool, c₀ < tildeTN (disorderCouplingMatrix (Γ n) (G n ω)) σ β₀ h₀} := by
    intro n
    let E : Set (Ω n) :=
      {ω | ‖disorderCouplingMatrix (Γ n) (G n ω)‖ ≤ M ∧
        ∀ σ : V n → Bool, c₀ < tildeTN (disorderCouplingMatrix (Γ n) (G n ω)) σ β₀ h₀}
    have hcompl_eq : Eᶜ =
        {ω | M < ‖disorderCouplingMatrix (Γ n) (G n ω)‖} ∪
        {ω | ∃ σ : V n → Bool,
          tildeTN (disorderCouplingMatrix (Γ n) (G n ω)) σ β₀ h₀ ≤ c₀} := by
      ext ω
      simp only [E, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_and_or, not_le,
        not_forall, not_lt]
    have hprob := probReal_compl_eq_one_sub₀ (μ := P n) (hE_meas n).nullMeasurableSet
    have hunion := measureReal_union_le (μ := P n)
      {ω | M < ‖disorderCouplingMatrix (Γ n) (G n ω)‖}
      {ω | ∃ σ : V n → Bool, tildeTN (disorderCouplingMatrix (Γ n) (G n ω)) σ β₀ h₀ ≤ c₀}
    rw [← hcompl_eq] at hunion
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using tendsto_const_nhds.sub hbad_sum_zero) tendsto_const_nhds hlow
    (fun _ ↦ measureReal_le_one)

/-- **Theorem 1.7 (`thm:conclu`, quenched form)**: for fixed $\beta_0 > 0$ and $h_0 \in \mathbb{R}$,
under Assumption `ass:graph`, symmetric $\kappa^2$-sub-Gaussian disorder $G_n$ with vanishing
diagonal, and a uniform variance lower bound $\sigma_0^2 \le \mathbb{E}[(G_n)_{ij}^2]$
($\sigma_0 > 0$), with $\mathbb{P}_n$-probability tending to $1$ the quenched Gibbs probability
of unique MPLE existence and joint $\sqrt{|V_n|}$-consistency exceeds $1 - \varepsilon$ (for any
$\varepsilon > 0$ and a corresponding deterministic radius $L \ge 0$). -/
theorem thm_conclu_quenched
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    (Γ : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (Γ n).Adj] {C_deg : ℝ}
    (hgraph : SatisfiesSpinGlassGraphAssumptions atTop Γ C_deg)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : ∀ n, Ω n → Matrix (V n) (V n) ℝ} {κ : ℝ≥0} {σ₀ β₀ h₀ : ℝ}
    (hκ : 0 < (κ : ℝ)) (hσ₀ : 0 < σ₀) (hβ₀ : 0 < β₀)
    (hG : ∀ n, IsSubgaussianSymmMatrix (P n) (G n) κ)
    (hvar : ∀ n, ∀ p : {p : V n × V n // p.1 < p.2},
      σ₀ ^ 2 ≤ ∫ ω, G n ω p.1.1 p.1.2 ^ 2 ∂(P n)) :
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real
        {ω | 1 - ε ≤ (spinGlassGibbsMeasure (disorderCouplingMatrix (Γ n) (G n ω)) β₀ h₀).real
          {σ | ∃ p : ℝ × ℝ, IsMPLE (disorderCouplingMatrix (Γ n) (G n ω)) σ p}})
        atTop (𝓝 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun n ↦ (P n).real
        {ω | 1 - ε ≤ (spinGlassGibbsMeasure (disorderCouplingMatrix (Γ n) (G n ω)) β₀ h₀).real
          {σ | (∃ p : ℝ × ℝ, IsMPLE (disorderCouplingMatrix (Γ n) (G n ω)) σ p) ∧
            Real.sqrt (((mple (disorderCouplingMatrix (Γ n) (G n ω)) σ).1 - β₀) ^ 2 +
              ((mple (disorderCouplingMatrix (Γ n) (G n ω)) σ).2 - h₀) ^ 2) ≤
              L / Real.sqrt (Fintype.card (V n) : ℝ)}})
        atTop (𝓝 1)) := by
  classical
  obtain ⟨_, hV_top, _, _⟩ := tendsto_card_and_averageDegree_of_graphAssumptions Γ hgraph
  obtain ⟨M, hM_pos, c₀, hc₀_pos, _, hE_one⟩ :=
    exists_good_disorder_event (h₀ := h₀) Γ hgraph hκ hσ₀ hβ₀ hG hvar
  obtain ⟨A_cons, hA_pos, hcons⟩ :=
    prob_mple_error_gt_le_of_norm_le (h₀ := h₀) hβ₀ hM_pos.le hc₀_pos
  have hjoint : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun n ↦ (P n).real
        {ω | 1 - ε ≤ (spinGlassGibbsMeasure (disorderCouplingMatrix (Γ n) (G n ω)) β₀ h₀).real
          {σ | (∃ p : ℝ × ℝ, IsMPLE (disorderCouplingMatrix (Γ n) (G n ω)) σ p) ∧
            Real.sqrt (((mple (disorderCouplingMatrix (Γ n) (G n ω)) σ).1 - β₀) ^ 2 +
              ((mple (disorderCouplingMatrix (Γ n) (G n ω)) σ).2 - h₀) ^ 2) ≤
              L / Real.sqrt (Fintype.card (V n) : ℝ)}})
        atTop (𝓝 1) := by
    intro ε hε
    let L : ℝ := Real.sqrt (2 * A_cons / ε) + 1
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    refine ⟨L, hL_pos.le, ?_⟩
    have hsub_ev : ∀ᶠ n in atTop,
        (P n).real {ω | ‖disorderCouplingMatrix (Γ n) (G n ω)‖ ≤ M ∧
          ∀ σ : V n → Bool, c₀ < tildeTN (disorderCouplingMatrix (Γ n) (G n ω)) σ β₀ h₀} ≤
        (P n).real {ω | 1 - ε ≤
          (spinGlassGibbsMeasure (disorderCouplingMatrix (Γ n) (G n ω)) β₀ h₀).real
            {σ | (∃ p : ℝ × ℝ, IsMPLE (disorderCouplingMatrix (Γ n) (G n ω)) σ p) ∧
              Real.sqrt (((mple (disorderCouplingMatrix (Γ n) (G n ω)) σ).1 - β₀) ^ 2 +
                ((mple (disorderCouplingMatrix (Γ n) (G n ω)) σ).2 - h₀) ^ 2) ≤
                L / Real.sqrt (Fintype.card (V n) : ℝ)}} := by
      filter_upwards [hV_top.eventually
        (eventually_ge_atTop (max (max 1 (L ^ 2 + 1)) (2 * A_cons / ε)))] with n hN
      refine measureReal_mono fun ω ⟨hnorm, hTN⟩ ↦ ?_
      set N : ℝ := (Fintype.card (V n) : ℝ)
      have hN_ge_one : 1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
      have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN_ge_one
      have : Nonempty (V n) := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hN_pos)
      have hL_lt : L < Real.sqrt N := by
        have hL2 : L ^ 2 < N := by
          linarith [le_trans (le_max_right 1 (L ^ 2 + 1)) (le_trans (le_max_left _ _) hN)]
        rw [← Real.sqrt_sq hL_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg L) hL2
      let J := disorderCouplingMatrix (Γ n) (G n ω)
      obtain ⟨hG_symm, _, _, _, _⟩ := isSubgaussianSymmMatrix_iff.mp (hG n)
      have hJsymm : J.IsSymm := isSymm_disorderCouplingMatrix (Γ n) (hG_symm ω)
      have hJdiag : ∀ k, J k k = 0 := fun k ↦ disorderCouplingMatrix_diag (Γ n) (G n ω) k
      have hbad := hcons hJsymm hJdiag hnorm hL_pos hL_lt
      have hempty : {σ : V n → Bool | tildeTN J σ β₀ h₀ < c₀} = ∅ :=
        Set.ext fun σ ↦ ⟨fun h ↦ (not_lt.mpr (hTN σ).le) h, False.elim⟩
      rw [hempty, measureReal_empty, mul_zero, zero_add] at hbad
      have hA_N : A_cons / N ≤ ε / 2 := by
        rw [div_le_iff₀ hN_pos]
        have h1 : 2 * A_cons / ε ≤ N := le_trans (le_max_right _ _) hN
        linarith [(div_le_iff₀ hε).mp h1]
      have hA_L : A_cons / L ^ 2 ≤ ε / 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]
        have h1 : 2 * A_cons / ε < L ^ 2 := by
          have hsq := pow_lt_pow_left₀
            (by dsimp only [L]; linarith : Real.sqrt (2 * A_cons / ε) < L)
            (Real.sqrt_nonneg _) two_ne_zero
          rwa [Real.sq_sqrt (by positivity)] at hsq
        linarith [(div_lt_iff₀ hε).mp h1]
      have hcompl :
          ({σ : V n → Bool | (∃ p : ℝ × ℝ, IsMPLE J σ p) ∧
            Real.sqrt (((mple J σ).1 - β₀) ^ 2 + ((mple J σ).2 - h₀) ^ 2) ≤
              L / Real.sqrt N})ᶜ =
          {σ : V n → Bool | ¬ (∃ p : ℝ × ℝ, IsMPLE J σ p) ∨
            L / Real.sqrt N <
              Real.sqrt (((mple J σ).1 - β₀) ^ 2 + ((mple J σ).2 - h₀) ^ 2)} := by
        ext σ; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le]
      have hprob := probReal_compl_eq_one_sub₀ (μ := spinGlassGibbsMeasure J β₀ h₀)
        (s := {σ | (∃ p : ℝ × ℝ, IsMPLE J σ p) ∧
          Real.sqrt (((mple J σ).1 - β₀) ^ 2 + ((mple J σ).2 - h₀) ^ 2) ≤ L / Real.sqrt N})
        MeasurableSet.of_discrete.nullMeasurableSet
      rw [hcompl] at hprob
      simp only [Set.mem_ofPred_eq]
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hE_one tendsto_const_nhds hsub_ev
      (Eventually.of_forall fun _ ↦ measureReal_le_one)
  refine ⟨fun ε hε ↦ ?_, hjoint⟩
  obtain ⟨L, _, hL⟩ := hjoint ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hL tendsto_const_nhds (fun n ↦ ?_)
    (fun _ ↦ measureReal_le_one)
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact hω.trans (measureReal_mono fun _ hσ ↦ hσ.1)

/-- **Theorem 1.7 (`thm:conclu`, annealed form)**: under the hypotheses of `thm_conclu_quenched`,
the annealed probability (expectation over the disorder $G_n$ of the quenched Gibbs probability)
of unique MPLE existence converges to $1$, and for every $\varepsilon > 0$ there exists $L \ge 0$
such that eventually the annealed probability of joint existence and $\sqrt{|V_n|}$-consistency
within radius $L / \sqrt{|V_n|}$ is at least $1 - \varepsilon$. -/
theorem thm_conclu_annealed
    {V : ℕ → Type*} [∀ n, Fintype (V n)] [∀ n, LinearOrder (V n)]
    (Γ : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (Γ n).Adj] {C_deg : ℝ}
    (hgraph : SatisfiesSpinGlassGraphAssumptions atTop Γ C_deg)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : ∀ n, Ω n → Matrix (V n) (V n) ℝ} {κ : ℝ≥0} {σ₀ β₀ h₀ : ℝ}
    (hκ : 0 < (κ : ℝ)) (hσ₀ : 0 < σ₀) (hβ₀ : 0 < β₀)
    (hG : ∀ n, IsSubgaussianSymmMatrix (P n) (G n) κ)
    (hvar : ∀ n, ∀ p : {p : V n × V n // p.1 < p.2},
      σ₀ ^ 2 ≤ ∫ ω, G n ω p.1.1 p.1.2 ^ 2 ∂(P n)) :
    Tendsto (fun n ↦
      (∫⁻ ω, spinGlassGibbsMeasure (disorderCouplingMatrix (Γ n) (G n ω)) β₀ h₀
        {σ | ∃ p : ℝ × ℝ, IsMPLE (disorderCouplingMatrix (Γ n) (G n ω)) σ p} ∂(P n)).toReal)
      atTop (𝓝 1) ∧
    (∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧
      ∀ᶠ n in atTop, 1 - ε ≤
        (∫⁻ ω, spinGlassGibbsMeasure (disorderCouplingMatrix (Γ n) (G n ω)) β₀ h₀
          {σ | (∃ p : ℝ × ℝ, IsMPLE (disorderCouplingMatrix (Γ n) (G n ω)) σ p) ∧
            Real.sqrt (((mple (disorderCouplingMatrix (Γ n) (G n ω)) σ).1 - β₀) ^ 2 +
              ((mple (disorderCouplingMatrix (Γ n) (G n ω)) σ).2 - h₀) ^ 2) ≤
              L / Real.sqrt (Fintype.card (V n) : ℝ)} ∂(P n)).toReal) := by
  classical
  obtain ⟨_, hV_top, _, _⟩ := tendsto_card_and_averageDegree_of_graphAssumptions Γ hgraph
  obtain ⟨M, hM_pos, c₀, hc₀_pos, hE_meas, hE_one⟩ :=
    exists_good_disorder_event (h₀ := h₀) Γ hgraph hκ hσ₀ hβ₀ hG hvar
  obtain ⟨A_cons, hA_pos, hcons⟩ :=
    prob_mple_error_gt_le_of_norm_le (h₀ := h₀) hβ₀ hM_pos.le hc₀_pos
  have hle_one_lin : ∀ (n : ℕ) (S : Ω n → Set (V n → Bool)),
      ∫⁻ ω, spinGlassGibbsMeasure (disorderCouplingMatrix (Γ n) (G n ω)) β₀ h₀ (S ω) ∂(P n) ≤
        1 := fun n S ↦ by
    calc ∫⁻ ω, spinGlassGibbsMeasure (disorderCouplingMatrix (Γ n) (G n ω)) β₀ h₀ (S ω) ∂(P n)
        ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂(P n) := lintegral_mono fun ω ↦ prob_le_one
      _ = 1 := by simp
  have hjoint : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧
      ∀ᶠ n in atTop, 1 - ε ≤
        (∫⁻ ω, spinGlassGibbsMeasure (disorderCouplingMatrix (Γ n) (G n ω)) β₀ h₀
          {σ | (∃ p : ℝ × ℝ, IsMPLE (disorderCouplingMatrix (Γ n) (G n ω)) σ p) ∧
            Real.sqrt (((mple (disorderCouplingMatrix (Γ n) (G n ω)) σ).1 - β₀) ^ 2 +
              ((mple (disorderCouplingMatrix (Γ n) (G n ω)) σ).2 - h₀) ^ 2) ≤
              L / Real.sqrt (Fintype.card (V n) : ℝ)} ∂(P n)).toReal := by
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    let L : ℝ := Real.sqrt (2 * A_cons / δ) + 1
    have hL_pos : 0 < L := by dsimp only [L]; positivity
    refine ⟨L, hL_pos.le, ?_⟩
    filter_upwards [hV_top.eventually
        (eventually_ge_atTop (max (max 1 (L ^ 2 + 1)) (2 * A_cons / δ))),
      hE_one.eventually (Ici_mem_nhds (by linarith : 1 - δ < 1))] with n hN hPE
    let E : Set (Ω n) :=
      {ω | ‖disorderCouplingMatrix (Γ n) (G n ω)‖ ≤ M ∧
        ∀ σ : V n → Bool, c₀ < tildeTN (disorderCouplingMatrix (Γ n) (G n ω)) σ β₀ h₀}
    let Good : Ω n → Set (V n → Bool) := fun ω ↦
      {σ | (∃ p : ℝ × ℝ, IsMPLE (disorderCouplingMatrix (Γ n) (G n ω)) σ p) ∧
        Real.sqrt (((mple (disorderCouplingMatrix (Γ n) (G n ω)) σ).1 - β₀) ^ 2 +
          ((mple (disorderCouplingMatrix (Γ n) (G n ω)) σ).2 - h₀) ^ 2) ≤
          L / Real.sqrt (Fintype.card (V n) : ℝ)}
    have hpt : ∀ ω ∈ E, ENNReal.ofReal (1 - δ) ≤
        spinGlassGibbsMeasure (disorderCouplingMatrix (Γ n) (G n ω)) β₀ h₀ (Good ω) := by
      intro ω ⟨hnorm, hTN⟩
      set N : ℝ := (Fintype.card (V n) : ℝ)
      have hN_ge_one : 1 ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
      have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN_ge_one
      have : Nonempty (V n) := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hN_pos)
      have hL_lt : L < Real.sqrt N := by
        have hL2 : L ^ 2 < N := by
          linarith [le_trans (le_max_right 1 (L ^ 2 + 1)) (le_trans (le_max_left _ _) hN)]
        rw [← Real.sqrt_sq hL_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg L) hL2
      let J := disorderCouplingMatrix (Γ n) (G n ω)
      obtain ⟨hG_symm, _, _, _, _⟩ := isSubgaussianSymmMatrix_iff.mp (hG n)
      have hbad := hcons (isSymm_disorderCouplingMatrix (Γ n) (hG_symm ω))
        (fun k ↦ disorderCouplingMatrix_diag (Γ n) (G n ω) k) hnorm hL_pos hL_lt
      have hempty : {σ : V n → Bool | tildeTN J σ β₀ h₀ < c₀} = ∅ :=
        Set.ext fun σ ↦ ⟨fun h ↦ (not_lt.mpr (hTN σ).le) h, False.elim⟩
      rw [hempty, measureReal_empty, mul_zero, zero_add] at hbad
      have hA_N : A_cons / N ≤ δ / 2 := by
        rw [div_le_iff₀ hN_pos]
        have h1 : 2 * A_cons / δ ≤ N := le_trans (le_max_right _ _) hN
        linarith [(div_le_iff₀ hδ_pos).mp h1]
      have hA_L : A_cons / L ^ 2 ≤ δ / 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]
        have h1 : 2 * A_cons / δ < L ^ 2 := by
          have hsq := pow_lt_pow_left₀
            (by dsimp only [L]; linarith : Real.sqrt (2 * A_cons / δ) < L)
            (Real.sqrt_nonneg _) two_ne_zero
          rwa [Real.sq_sqrt (by positivity)] at hsq
        linarith [(div_lt_iff₀ hδ_pos).mp h1]
      have hcompl : (Good ω)ᶜ = {σ : V n → Bool | ¬ (∃ p : ℝ × ℝ, IsMPLE J σ p) ∨
          L / Real.sqrt N < Real.sqrt (((mple J σ).1 - β₀) ^ 2 + ((mple J σ).2 - h₀) ^ 2)} := by
        ext σ; simp only [Good, J, N, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le]
      have hprob := probReal_compl_eq_one_sub₀ (μ := spinGlassGibbsMeasure J β₀ h₀) (s := Good ω)
        MeasurableSet.of_discrete.nullMeasurableSet
      rw [hcompl] at hprob
      have hreal : 1 - δ ≤ (spinGlassGibbsMeasure J β₀ h₀).real (Good ω) := by linarith
      rw [measureReal_def] at hreal
      exact (ENNReal.ofReal_le_ofReal hreal).trans (ENNReal.ofReal_toReal_le)
    have hlin_ge : ENNReal.ofReal (1 - δ) * (P n) E ≤
        ∫⁻ ω, spinGlassGibbsMeasure (disorderCouplingMatrix (Γ n) (G n ω)) β₀ h₀
          (Good ω) ∂(P n) := by
      calc ENNReal.ofReal (1 - δ) * (P n) E
          = ∫⁻ _ω in E, ENNReal.ofReal (1 - δ) ∂(P n) := by rw [setLIntegral_const]
        _ ≤ ∫⁻ ω in E, spinGlassGibbsMeasure (disorderCouplingMatrix (Γ n) (G n ω)) β₀ h₀
              (Good ω) ∂(P n) :=
            setLIntegral_mono_ae' (hE_meas n) (ae_of_all _ hpt)
        _ ≤ ∫⁻ ω, spinGlassGibbsMeasure (disorderCouplingMatrix (Γ n) (G n ω)) β₀ h₀
              (Good ω) ∂(P n) :=
            setLIntegral_le_lintegral E _
    have hfin : ∫⁻ ω, spinGlassGibbsMeasure (disorderCouplingMatrix (Γ n) (G n ω)) β₀ h₀
        (Good ω) ∂(P n) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (hle_one_lin n Good)
    have htoReal := ENNReal.toReal_mono hfin hlin_ge
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [min_le_right (ε / 2) (1 / 2)]),
      ← measureReal_def] at htoReal
    have h1 : (1 - δ) * (1 - δ) ≤ (1 - δ) * (P n).real E :=
      mul_le_mul_of_nonneg_left hPE (by linarith [min_le_right (ε / 2) (1 / 2)])
    have h2 : 1 - ε ≤ (1 - δ) * (1 - δ) := by
      have hδ_le : δ ≤ ε / 2 := min_le_left _ _
      nlinarith [sq_nonneg δ]
    linarith
  refine ⟨?_, hjoint⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L, _, hL⟩ := hjoint (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hL
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hge := hN₀ n hn
  have hmono :
      ∫⁻ ω, spinGlassGibbsMeasure (disorderCouplingMatrix (Γ n) (G n ω)) β₀ h₀
        {σ | (∃ p : ℝ × ℝ, IsMPLE (disorderCouplingMatrix (Γ n) (G n ω)) σ p) ∧
          Real.sqrt (((mple (disorderCouplingMatrix (Γ n) (G n ω)) σ).1 - β₀) ^ 2 +
            ((mple (disorderCouplingMatrix (Γ n) (G n ω)) σ).2 - h₀) ^ 2) ≤
            L / Real.sqrt (Fintype.card (V n) : ℝ)} ∂(P n) ≤
      ∫⁻ ω, spinGlassGibbsMeasure (disorderCouplingMatrix (Γ n) (G n ω)) β₀ h₀
        {σ | ∃ p : ℝ × ℝ, IsMPLE (disorderCouplingMatrix (Γ n) (G n ω)) σ p} ∂(P n) :=
    lintegral_mono fun ω ↦ measure_mono fun _ hσ ↦ hσ.1
  have hle1 :
      (∫⁻ ω, spinGlassGibbsMeasure (disorderCouplingMatrix (Γ n) (G n ω)) β₀ h₀
        {σ | ∃ p : ℝ × ℝ, IsMPLE (disorderCouplingMatrix (Γ n) (G n ω)) σ p} ∂(P n)).toReal ≤
        1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top
      (hle_one_lin n fun ω ↦ {σ | ∃ p : ℝ × ℝ, IsMPLE (disorderCouplingMatrix (Γ n) (G n ω)) σ p})
  have hge_ex : 1 - ε / 2 ≤
      (∫⁻ ω, spinGlassGibbsMeasure (disorderCouplingMatrix (Γ n) (G n ω)) β₀ h₀
        {σ | ∃ p : ℝ × ℝ, IsMPLE (disorderCouplingMatrix (Γ n) (G n ω)) σ p} ∂(P n)).toReal :=
    hge.trans (ENNReal.toReal_mono
      (ne_top_of_le_ne_top ENNReal.one_ne_top (hle_one_lin n _)) hmono)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Theorem17

/-! ### 2. Example 1.8: Classical Sherrington–Kirkpatrick Model (Joint Non-Vacuity Witness) -/

section ClassicalSK

/-- Product of i.i.d. standard Gaussian measures $\mathcal{N}(0, 1)$ over strictly upper-triangular
index pairs of `Fin N` (Example 1.8: classical Sherrington–Kirkpatrick disorder law). -/
noncomputable def skGaussianMeasure (N : ℕ) :
    Measure ({p : Fin N × Fin N // p.1 < p.2} → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

/-- Definitional unfolding of `skGaussianMeasure`. -/
theorem skGaussianMeasure_def (N : ℕ) :
    skGaussianMeasure N =
      Measure.pi (fun _ : {p : Fin N × Fin N // p.1 < p.2} ↦ gaussianReal 0 1) := by
  rfl

/-- `skGaussianMeasure N` is a probability measure. -/
theorem isProbabilityMeasure_skGaussianMeasure (N : ℕ) :
    IsProbabilityMeasure (skGaussianMeasure N) := by
  rw [skGaussianMeasure_def]; infer_instance

/-- Symmetric zero-diagonal Gaussian disorder matrix $G \in \mathbb{R}^{N \times N}$ constructed
from its strictly upper-triangular coordinates (Example 1.8). -/
def skGaussianMatrix (N : ℕ) (ω : {p : Fin N × Fin N // p.1 < p.2} → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if hij : i < j then ω ⟨(i, j), hij⟩
    else if hji : j < i then ω ⟨(j, i), hji⟩
    else 0

/-- Definitional unfolding of `skGaussianMatrix`. -/
theorem skGaussianMatrix_def (N : ℕ) (ω : {p : Fin N × Fin N // p.1 < p.2} → ℝ) :
    skGaussianMatrix N ω =
      Matrix.of fun i j ↦
        if hij : i < j then ω ⟨(i, j), hij⟩
        else if hji : j < i then ω ⟨(j, i), hji⟩
        else 0 := by
  rfl

/-- Entry evaluation of `skGaussianMatrix`. -/
@[simp]
theorem skGaussianMatrix_apply (N : ℕ) (ω : {p : Fin N × Fin N // p.1 < p.2} → ℝ)
    (i j : Fin N) :
    skGaussianMatrix N ω i j =
      if hij : i < j then ω ⟨(i, j), hij⟩
      else if hji : j < i then ω ⟨(j, i), hji⟩
      else 0 := by
  rfl

private lemma completeGraph_satisfiesSpinGlassGraphAssumptions_sk :
    SatisfiesSpinGlassGraphAssumptions atTop (fun N : ℕ ↦ (⊤ : SimpleGraph (Fin N))) 1 := by
  rw [satisfiesSpinGlassGraphAssumptions_iff]
  refine ⟨one_pos, ?_, ?_⟩
  · have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) / 4) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
        (by norm_num : (0 : ℝ) < 4)
    refine tendsto_atTop_mono' atTop ?_ hsqrt
    filter_upwards [eventually_ge_atTop 4] with N hN
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    rw [SimpleGraph.averageDegree_top, Fintype.card_fin]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
    have hlog_le : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      calc Real.log (N : ℝ) = Real.log (Real.sqrt (N : ℝ) ^ 2) := by rw [hsq]
        _ = 2 * Real.log (Real.sqrt (N : ℝ)) := by rw [Real.log_pow]; norm_num
        _ ≤ 2 * (Real.sqrt (N : ℝ) - 1) := by linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
        _ ≤ 2 * Real.sqrt (N : ℝ) := by linarith
    have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [div_le_div_iff₀ (by norm_num) hlog_pos]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with N hN i
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    rw [SimpleGraph.averageDegree_top, Fintype.card_fin, one_mul]
    have hdeg : (⊤ : SimpleGraph (Fin N)).degree i = N - 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hset : (⊤ : SimpleGraph (Fin N)).neighborFinset i = Finset.univ.erase i := by
        ext j; simp [ne_comm]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [hdeg, Nat.cast_sub hN, Nat.cast_one]

/-- The classical SK Gaussian disorder matrix `skGaussianMatrix N` under `skGaussianMeasure N`
satisfies `IsSubgaussianSymmMatrix` with parameter $\kappa = 1$. -/
theorem isSubgaussianSymmMatrix_skGaussianMatrix (N : ℕ) :
    IsSubgaussianSymmMatrix (skGaussianMeasure N) (skGaussianMatrix N) 1 := by
  have : IsProbabilityMeasure (skGaussianMeasure N) := isProbabilityMeasure_skGaussianMeasure N
  rw [isSubgaussianSymmMatrix_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    ext i j
    simp only [Matrix.transpose_apply, skGaussianMatrix_apply]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [dite_eq_right (lt_asymm hlt), dite_eq_left hlt, dite_eq_left hlt]
    · simp
    · rw [dite_eq_left hgt, dite_eq_right (lt_asymm hgt), dite_eq_left hgt]
  · intro ω i; simp [skGaussianMatrix_apply]
  · intro i j
    have heq : (fun ω ↦ skGaussianMatrix N ω i j) =
        if hij : i < j then fun ω ↦ ω ⟨(i, j), hij⟩
        else if hji : j < i then fun ω ↦ ω ⟨(j, i), hji⟩
        else fun _ ↦ 0 := by
      ext ω; by_cases hij : i < j <;> by_cases hji : j < i <;> simp [hij, hji]
    rw [heq]
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_pi_apply _
    · exact measurable_const
  · have hcoord :
        (fun (p : {p : Fin N × Fin N // p.1 < p.2}) ω ↦ skGaussianMatrix N ω p.1.1 p.1.2) =
          fun p ω ↦ ω p := by
      ext p ω; simp [skGaussianMatrix_apply, p.2]
    rw [hcoord, skGaussianMeasure_def]
    exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  · intro p
    have hcoord : (fun ω ↦ skGaussianMatrix N ω p.1.1 p.1.2) = fun ω ↦ ω p := by
      ext ω; simp [skGaussianMatrix_apply, p.2]
    rw [hcoord, skGaussianMeasure_def]
    have hlaw : HasLaw (fun ω : {q : Fin N × Fin N // q.1 < q.2} → ℝ ↦ ω p) (gaussianReal 0 1)
        (Measure.pi fun _ : {q : Fin N × Fin N // q.1 < q.2} ↦ gaussianReal 0 1) :=
      { aemeasurable := (measurable_pi_apply p).aemeasurable
        map_eq := (measurePreserving_eval _ p).map_eq }
    simpa only [one_pow] using hasSubgaussianMGF_of_hasLaw_gaussianReal hlaw

/-- Every strictly upper-triangular entry of `skGaussianMatrix N` has variance $1$ under
`skGaussianMeasure N`. -/
theorem skGaussianMatrix_var_eq_one (N : ℕ) (p : {p : Fin N × Fin N // p.1 < p.2}) :
    ∫ ω, skGaussianMatrix N ω p.1.1 p.1.2 ^ 2 ∂(skGaussianMeasure N) = 1 := by
  have hcoord : (fun ω ↦ skGaussianMatrix N ω p.1.1 p.1.2 ^ 2) = fun ω ↦ ω p ^ 2 := by
    ext ω; simp [skGaussianMatrix_apply, p.2]
  rw [hcoord, skGaussianMeasure_def]
  have hmp : MeasurePreserving (fun ω : {q : Fin N × Fin N // q.1 < q.2} → ℝ ↦ ω p)
      (Measure.pi fun _ ↦ gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval _ p
  have hcomp := integral_map
    (μ := Measure.pi fun _ : {q : Fin N × Fin N // q.1 < q.2} ↦ gaussianReal 0 1)
    (measurable_pi_apply p).aemeasurable (continuous_pow 2).aestronglyMeasurable
  rw [hmp.map_eq] at hcomp
  rw [← hcomp]
  simpa using integral_sq_gaussianReal 0 1

/-- **Example 1.8 (Classical Sherrington–Kirkpatrick model)** and **joint non-vacuity witness**
for Theorem 1.7 (`thm_conclu_quenched`, `thm_conclu_annealed`): on the complete graph
`(⊤ : SimpleGraph (Fin N))` with i.i.d. standard Gaussian disorder `skGaussianMatrix N` under
`skGaussianMeasure N`, all hypotheses of Theorem 1.7 hold jointly (`C_deg = 1`, `κ = 1`, `σ₀ = 1`)
and the bivariate MPLE is both quenched and annealed jointly $\sqrt{N}$-consistent for every
$\beta_0 > 0$ and $h_0 \in \mathbb{R}$. -/
theorem example_classical_SK_mple_consistency {β₀ h₀ : ℝ} (hβ₀ : 0 < β₀) :
    SatisfiesSpinGlassGraphAssumptions atTop (fun N : ℕ ↦ (⊤ : SimpleGraph (Fin N))) 1 ∧
    (∀ N : ℕ, IsSubgaussianSymmMatrix (skGaussianMeasure N) (skGaussianMatrix N) 1) ∧
    (∀ (N : ℕ) (p : {p : Fin N × Fin N // p.1 < p.2}),
      (1 : ℝ) ^ 2 ≤ ∫ ω, skGaussianMatrix N ω p.1.1 p.1.2 ^ 2 ∂(skGaussianMeasure N)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun N : ℕ ↦ (skGaussianMeasure N).real
        {ω | 1 - ε ≤
          (spinGlassGibbsMeasure
            (disorderCouplingMatrix (⊤ : SimpleGraph (Fin N)) (skGaussianMatrix N ω)) β₀ h₀).real
            {σ | (∃ p : ℝ × ℝ,
                IsMPLE (disorderCouplingMatrix (⊤ : SimpleGraph (Fin N)) (skGaussianMatrix N ω))
                  σ p) ∧
              Real.sqrt
                (((mple (disorderCouplingMatrix (⊤ : SimpleGraph (Fin N))
                    (skGaussianMatrix N ω)) σ).1 - β₀) ^ 2 +
                 ((mple (disorderCouplingMatrix (⊤ : SimpleGraph (Fin N))
                    (skGaussianMatrix N ω)) σ).2 - h₀) ^ 2) ≤
                L / Real.sqrt (Fintype.card (Fin N) : ℝ)}})
        atTop (𝓝 1)) ∧
    (Tendsto (fun N : ℕ ↦
      (∫⁻ ω, spinGlassGibbsMeasure
        (disorderCouplingMatrix (⊤ : SimpleGraph (Fin N)) (skGaussianMatrix N ω)) β₀ h₀
        {σ | ∃ p : ℝ × ℝ,
          IsMPLE (disorderCouplingMatrix (⊤ : SimpleGraph (Fin N)) (skGaussianMatrix N ω)) σ p}
        ∂(skGaussianMeasure N)).toReal)
      atTop (𝓝 1)) := by
  have : ∀ N : ℕ, IsProbabilityMeasure (skGaussianMeasure N) :=
    isProbabilityMeasure_skGaussianMeasure
  have hgraph := completeGraph_satisfiesSpinGlassGraphAssumptions_sk
  have hG := isSubgaussianSymmMatrix_skGaussianMatrix
  have hvar : ∀ (N : ℕ) (p : {p : Fin N × Fin N // p.1 < p.2}),
      (1 : ℝ) ^ 2 ≤ ∫ ω, skGaussianMatrix N ω p.1.1 p.1.2 ^ 2 ∂(skGaussianMeasure N) :=
    fun N p ↦ by rw [skGaussianMatrix_var_eq_one N p, one_pow]
  have hq := thm_conclu_quenched (h₀ := h₀) (fun N : ℕ ↦ (⊤ : SimpleGraph (Fin N)))
    hgraph (κ := 1) (σ₀ := 1) (by norm_num) one_pos hβ₀ hG hvar
  have ha := thm_conclu_annealed (h₀ := h₀) (fun N : ℕ ↦ (⊤ : SimpleGraph (Fin N)))
    hgraph (κ := 1) (σ₀ := 1) (by norm_num) one_pos hβ₀ hG hvar
  exact ⟨hgraph, hG, hvar, hq.2, ha.1⟩

end ClassicalSK

/-! ### 3. Remark 1.9: Non-Identifiability of the Mean-Field Equation $t = \tanh(\beta t + h)$ -/

section Remark19

private lemma tanh_lt_one_of_pos (x : ℝ) : Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos x)]
  rw [Real.sinh_eq, Real.cosh_eq]
  have hpos := Real.exp_pos (-x)
  linarith

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh ((Real.cosh x)⁻¹ ^ 2) x := by
  have heq : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  convert hd using 1
  have hsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have hcp := (Real.cosh_pos x).ne'
  field_simp [hcp]
  nlinarith

private lemma differentiable_tanh' : Differentiable ℝ Real.tanh := fun x ↦
  (hasDerivAt_tanh' x).differentiableAt

private lemma continuous_tanh' : Continuous Real.tanh := differentiable_tanh'.continuous

private lemma strictConcaveOn_tanh_Ici : StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) Real.tanh := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici 0) continuous_tanh'.continuousOn ?_
  intro x hx
  have hx_pos : 0 < x := by simpa [interior_Ici] using hx
  have hderiv1 : ∀ y : ℝ, deriv Real.tanh y = (Real.cosh y)⁻¹ ^ 2 := fun y ↦
    (hasDerivAt_tanh' y).deriv
  have hderiv2 : deriv (deriv Real.tanh) x = -2 * Real.sinh x / Real.cosh x ^ 3 := by
    rw [funext hderiv1]
    have hch : HasDerivAt (fun y ↦ Real.cosh y) (Real.sinh x) x := Real.hasDerivAt_cosh x
    have hinv : HasDerivAt (fun y ↦ (Real.cosh y)⁻¹)
        (-Real.sinh x / Real.cosh x ^ 2) x := hch.inv (Real.cosh_pos x).ne'
    have hsq : HasDerivAt (fun y ↦ (Real.cosh y)⁻¹ ^ 2)
        (2 * (Real.cosh x)⁻¹ ^ (2 - 1) * (-Real.sinh x / Real.cosh x ^ 2)) x := hinv.pow 2
    rw [hsq.deriv]
    have hcp := (Real.cosh_pos x).ne'
    norm_num
    field_simp [hcp]
  change deriv (deriv Real.tanh) x < 0
  rw [hderiv2]
  have hs : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx_pos
  have hc : 0 < Real.cosh x ^ 3 := pow_pos (Real.cosh_pos x) 3
  exact div_neg_of_neg_of_pos (by linarith) hc

/-- **Remark 1.9 (`main.tex` lines 417–421)**: for any $(\beta_0, h_0) \in (0, \infty)^2$,
there exists a unique $t \in (0, 1)$ solving the mean-field fixed-point equation
$t = \tanh(\beta_0 t + h_0)$, and there always exists a distinct pair
$(\beta_1, h_1) \in (0, \infty)^2$ with $(\beta_1, h_1) \ne (\beta_0, h_0)$ belonging to the same
level set $\Theta_t = \{(\beta, h) \in (0, \infty)^2 : t = \tanh(\beta t + h)\}$. -/
theorem remark_curie_weiss_nonidentifiability {β₀ h₀ : ℝ} (hβ₀ : 0 < β₀) (hh₀ : 0 < h₀) :
    (∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ t = Real.tanh (β₀ * t + h₀)) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, t = Real.tanh (β₀ * t + h₀) →
      ∃ β₁ h₁ : ℝ, 0 < β₁ ∧ 0 < h₁ ∧ (β₁, h₁) ≠ (β₀, h₀) ∧
        t = Real.tanh (β₁ * t + h₁)) := by
  constructor
  · let f : ℝ → ℝ := fun t ↦ Real.tanh (β₀ * t + h₀) - t
    have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
      (continuous_tanh'.comp
        ((continuous_const.mul continuous_id).add continuous_const)).sub continuous_id
        |>.continuousOn
    have hf0 : 0 < f 0 := by
      dsimp only [f]; rw [mul_zero, zero_add, sub_zero]; exact tanh_pos_of_pos hh₀
    have hf1 : f 1 < 0 := by
      dsimp only [f]; linarith [tanh_lt_one_of_pos (β₀ * 1 + h₀)]
    have h0_mem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨hf1.le, hf0.le⟩
    obtain ⟨t, ht_icc, hft⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hf_cont h0_mem
    have ht_eq : t = Real.tanh (β₀ * t + h₀) := by dsimp only [f] at hft; linarith
    have ht_pos : 0 < t := lt_of_le_of_ne ht_icc.1 fun h0 ↦ by
      rw [← h0] at hft; linarith
    have ht_lt1 : t < 1 := lt_of_le_of_ne ht_icc.2 fun h1 ↦ by
      rw [h1] at hft; linarith
    refine ⟨t, ⟨⟨ht_pos, ht_lt1⟩, ht_eq⟩, fun s ⟨hs_ioo, hs_eq⟩ ↦ ?_⟩
    by_contra hne
    have hconc : ∀ u v : ℝ, 0 < u → u < v →
        u = Real.tanh (β₀ * u + h₀) → v = Real.tanh (β₀ * v + h₀) → False := by
      intro u v hu huv hu_eq hv_eq
      have hv_pos : 0 < v := lt_trans hu huv
      have h0_mem_ici : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_refl 0
      have hv_mem_ici : β₀ * v + h₀ ∈ Set.Ici (0 : ℝ) :=
        Set.mem_Ici.mpr (by nlinarith)
      have h0_ne : (0 : ℝ) ≠ β₀ * v + h₀ := ne_of_lt (by nlinarith)
      let a : ℝ := (v - u) / v
      let b : ℝ := u / v
      have ha_pos : 0 < a := div_pos (by linarith) hv_pos
      have hb_pos : 0 < b := div_pos hu hv_pos
      have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hv_pos.ne']; ring
      have hmid : 0 + b * (β₀ * v + h₀) = β₀ * u + (u / v) * h₀ := by
        dsimp only [b]; field_simp [hv_pos.ne']; ring
      have hlt_strict := strictConcaveOn_tanh_Ici.2 h0_mem_ici hv_mem_ici h0_ne ha_pos hb_pos hab
      simp only [smul_eq_mul] at hlt_strict
      rw [Real.tanh_zero, mul_zero, zero_add, hmid, ← hv_eq] at hlt_strict
      have harg_le : β₀ * u + (u / v) * h₀ ≤ β₀ * u + h₀ := by
        have hdiv_le : u / v ≤ 1 := (div_le_one hv_pos).mpr huv.le
        nlinarith
      have hmono : Real.tanh (β₀ * u + (u / v) * h₀) ≤ Real.tanh (β₀ * u + h₀) := by
        have hinc : Monotone Real.tanh := monotone_of_deriv_nonneg differentiable_tanh'
          fun y ↦ by rw [(hasDerivAt_tanh' y).deriv]; positivity
        exact hinc harg_le
      have hbv : b * v = u := by dsimp only [b]; field_simp [hv_pos.ne']
      rw [hbv] at hlt_strict
      linarith
    rcases lt_or_gt_of_ne hne with hst | hts
    · exact hconc s t hs_ioo.1 hst hs_eq ht_eq
    · exact hconc t s ht_pos hts ht_eq hs_eq
  · intro t ht ht_eq
    refine ⟨β₀ / 2, h₀ + (β₀ / 2) * t, half_pos hβ₀, by nlinarith [ht.1], ?_, ?_⟩
    · intro heq
      have h1 := congrArg Prod.fst heq
      dsimp only at h1
      linarith
    · rw [show (β₀ / 2) * t + (h₀ + (β₀ / 2) * t) = β₀ * t + h₀ by ring]
      exact ht_eq

end Remark19

end Papers.arxiv_2406_10760
