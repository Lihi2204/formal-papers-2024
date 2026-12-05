module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Minheng Xiao, Lei Ying, "On the
   Approximation and Convergence of Distributional Policy Gradient Algorithms for Risk-Sensitive
   Reinforcement Learning", arXiv:2405.14749 (v3), https://arxiv.org/abs/2405.14749. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14749.CategoricalPolicyGrad
public import Papers.arxiv_2405_14749.DistributionalPolicyGrad

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Categorical Policy Gradient Theorem, CVaR Gradient, and CDPG Algorithm (`arXiv:2405.14749v3`)

Section 4.2 and Appendix B (`theorem:CatPolicyGrad`, `eq:CarPolicyGradient`,
`remark:CatPolicyGradComputation`, `eq:CVaR_Grad`, `algorithm:CDPG`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

`root.tex` (`arXiv:2405.14749v3`), Section 4.2
(`root.tex:447–538`) and Appendix B (`root.tex:1009–1029`).

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_14749

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Papers.arxiv_2405_14749

universe u v

section Helpers
private lemma catPrefixExpectationSigned_eq_vec {S A : Type u} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (N : ℕ) (π₀ : S → PMF A) (ν : S → Fin N → ℝ) (t : ℕ) (s₀ : S) :
    catPrefixExpectationSigned M N π₀ ν t s₀ = realDiscreteSignedMeasure
      (gridNode M.zMin M.zMax N) (catPrefixExpectationVec M N π₀ ν t s₀) := by
  rw [catPrefixExpectationSigned_eq_sum, catPrefixExpectationVec_def,
    realDiscreteSignedMeasure_sum]

private lemma signedMeasure_finset_sum_apply_eval {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → SignedMeasure α) (E : Set α) :
    (∑ t ∈ s, ν t) E = ∑ t ∈ s, ν t E := by
  classical
  induction s using Finset.induction with
  | empty => simp | @insert a t ha ih => simp [Finset.sum_insert ha, ih]

private lemma one_sub_sqrt_gamma_pos {S A : Type u} [Fintype S] [Fintype A] (M : FiniteMDP S A) :
    0 < 1 - Real.sqrt M.gamma :=
  sub_pos.2 (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt M.gamma_nonneg M.gamma_lt_one)

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (t : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ t, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ t, f i x) l (𝓝 (∑ i ∈ t, a i)) := by
  classical
  induction t using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma catBellmanVecOp_catStateProbs {S A : Type u} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N) (hz : M.zMin < M.zMax) (π₁ π₂ : S → PMF A)
    (s : S) (j : Fin N) : catBellmanVecOp M N π₁ (catStateProbs M N π₂) s j =
      ∑ a : A, (π₁ s a).toReal * catActionProbs M N π₂ s a j := by
  rw [catBellmanVecOp_apply]; refine Finset.sum_congr rfl fun a _ ↦ congrArg (_ * ·) ?_
  simpa [Finset.sum_apply, smul_eq_mul] using
    (congrFun (catActionProbs_eq_sum_catProjPushforwardVec M hN hz π₂ s a) j).symm

private lemma catBellmanVecOp_fixed_abs_le {S A : Type u} [Fintype S] [Fintype A] [Nonempty S]
    (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N) (hz : M.zMin < M.zMax) (π₀ : S → PMF A)
    {u diff : S → Fin N → ℝ} {B : ℝ} (hu0 : ∀ s, ∑ j, u s j = 0)
    (hueq : ∀ s, u s = diff s + catBellmanVecOp M N π₀ u s)
    (hsum : ∀ s, ∑ j : Fin N, |diff s j| ≤ B) (s : S) (i : Fin N) :
    |u s i| ≤ 2 * (1 - Real.sqrt M.gamma)⁻¹ * Real.sqrt (N - 1 : ℕ) * B := by
  have h1γ := one_sub_sqrt_gamma_pos M
  have hdiff : cramerSupNorm N diff ≤ Real.sqrt (N - 1 : ℕ) * B := cramerSupNorm_le fun s' ↦
    (norm_catPartialSumVec_le N _).trans (mul_le_mul_of_nonneg_left (hsum s') (Real.sqrt_nonneg _))
  have hcram := (cramerSupNorm_fixed_sub_le M hN hz π₀ hu0 hueq).trans
    (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.2 h1γ.le))
  exact (((abs_le_two_mul_norm_catPartialSumVec (hu0 s) i).trans (mul_le_mul_of_nonneg_left
    (norm_catPartialSumVec_le_cramerSupNorm N u s) zero_le_two)).trans
    (mul_le_mul_of_nonneg_left hcram zero_le_two)).trans_eq (by ring)

private lemma cramerSupNorm_catBellmanVecOp_iterate_le {S A : Type u} [Fintype S] [Fintype A]
    [Nonempty S] (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N) (hz : M.zMin < M.zMax)
    (π₀ : S → PMF A) {u : S → Fin N → ℝ} (hu : ∀ s, ∑ j : Fin N, u s j = 0) (H : ℕ) :
    (∀ s, ∑ j : Fin N, ((catBellmanVecOp M N π₀)^[H] u) s j = 0) ∧
      cramerSupNorm N ((catBellmanVecOp M N π₀)^[H] u) ≤
        (Real.sqrt M.gamma) ^ H * cramerSupNorm N u := by
  induction H with
  | zero => simp [hu]
  | succ H ih =>
    refine ⟨fun s ↦ ?_, ?_⟩
    · rw [Function.iterate_succ_apply']; exact sum_catBellmanVecOp_eq_zero M hN hz π₀ ih.1 s
    · rw [Function.iterate_succ_apply']
      exact (cramerSupNorm_catBellmanVecOp_le M hN hz π₀ ih.1).trans
        ((mul_le_mul_of_nonneg_left ih.2 (Real.sqrt_nonneg _)).trans_eq (by rw [pow_succ']; ring))
end Helpers

/-! ### 1. Categorical Policy Gradient Theorem (`theorem:CatPolicyGrad`) -/

section CatPolicyGradTheorem
variable {Θ : Type v} {S A : Type u} [Fintype S] [Fintype A]
variable (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N) (hz : M.zMin < M.zMax)
include hN hz

/-- At a zero-cost absorbing state `sAbs`, `catActionProbs` is independent of `a`. -/
theorem catActionProbs_of_absorbing (π₀ : S → PMF A) {sAbs : S}
    (habs : IsZeroCostAbsorbingState M sAbs) (a : A) : catActionProbs M N π₀ sAbs a =
      catProjPushforwardVec M.zMin M.zMax N 0 M.gamma (catStateProbs M N π₀ sAbs) := by
  classical
  rw [isZeroCostAbsorbingState_iff] at habs
  rw [catActionProbs_eq_sum_catProjPushforwardVec M hN hz π₀ sAbs a, habs.1 a, habs.2 a,
    Finset.sum_eq_single sAbs] <;> simp +contextual [PMF.pure_apply]

/-- At a zero-cost absorbing state `sAbs`, `catStateProbs M N (π.policy θ) sAbs` is constant. -/
theorem catStateProbs_const_of_absorbing (π : ParamPolicy Θ S A) {sAbs : S}
    (habs : IsZeroCostAbsorbingState M sAbs) (θ θ₀ : Θ) :
    catStateProbs M N (π.policy θ) sAbs = catStateProbs M N (π.policy θ₀) sAbs := by
  have hfix : ∀ π₀ : S → PMF A, catStateProbs M N π₀ sAbs =
      catProjPushforwardVec M.zMin M.zMax N 0 M.gamma (catStateProbs M N π₀ sAbs) := fun π₀ ↦ by
    ext j; rw [catStateProbs_eq_sum]; simp_rw [catActionProbs_of_absorbing M hN hz π₀ habs]
    rw [← Finset.sum_mul, (π₀ sAbs).sum_toReal_eq_one, one_mul]
  let u : Fin N → ℝ := catStateProbs M N (π.policy θ) sAbs - catStateProbs M N (π.policy θ₀) sAbs
  have hu_sum : ∑ j : Fin N, u j = 0 := by simp only [u, Pi.sub_apply, Finset.sum_sub_distrib,
    (isWeightVec_catStateProbs M hN hz _ sAbs).sum_eq_one, sub_self]
  have hnorm : ‖catPartialSumVec N u‖ ≤ Real.sqrt M.gamma * ‖catPartialSumVec N u‖ := by
    conv_lhs => rw [show u = catProjPushforwardVec M.zMin M.zMax N 0 M.gamma u from by
      dsimp only [u]; rw [catProjPushforwardVec_sub, ← hfix, ← hfix]]
    exact norm_catPartialSumVec_catProjPushforwardVec_le hN hz 0 M.gamma_nonneg hu_sum
  have h1γ := one_sub_sqrt_gamma_pos M
  have hzero : ‖catPartialSumVec N u‖ = 0 := by nlinarith [norm_nonneg (catPartialSumVec N u)]
  ext i; exact sub_eq_zero.mp (abs_nonpos_iff.mp
    ((abs_le_two_mul_norm_catPartialSumVec hu_sum i).trans_eq (by rw [hzero, mul_zero])))

/-- At a zero-cost absorbing state `sAbs`, `catStateGradVec` vanishes identically. -/
theorem catStateGradVec_of_absorbing [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ} {θ₀ : Θ} {sAbs : S}
    (hdπ : ∀ a, HasFDerivAt (fun θ ↦ π.prob θ sAbs a) (dπ sAbs a) θ₀)
    (habs : IsZeroCostAbsorbingState M sAbs) (v : Θ) : catStateGradVec M N π dπ θ₀ v sAbs = 0 := by
  ext i; simp_rw [catStateGradVec_apply, catActionProbs_of_absorbing M hN hz (π.policy θ₀) habs]
  rw [← Finset.sum_mul]
  have hsum : ∑ a : A, dπ sAbs a v = 0 := by
    simpa only [FunLike.coe_sum, Finset.sum_apply, zero_apply]
      using congrArg (fun L : Θ →L[ℝ] ℝ ↦ L v) (sum_fderiv_policy_prob_eq_zero hdπ)
  rw [hsum, zero_mul, Pi.zero_apply]

section WithPolicyDeriv
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
variable {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ} {θ₀ : Θ}
variable (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀)
include hdπ

/-- Local Lipschitz continuity of `θ ↦ catStateProbs M N (π.policy θ) s i` around `θ₀`. -/
theorem catStateProbs_lipschitz_nhds : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ θ in 𝓝 θ₀, ∀ s i, |catStateProbs M N (π.policy θ) s i -
      catStateProbs M N (π.policy θ₀) s i| ≤ C * ‖θ - θ₀‖ := by
  rcases isEmpty_or_nonempty S with hS | _
  · exact ⟨0, le_rfl, Eventually.of_forall fun _ s _ ↦ hS.elim s⟩
  · obtain ⟨K, hK0, hK⟩ := policy_prob_lipschitz_nhds hdπ
    have h1γ := one_sub_sqrt_gamma_pos M
    refine ⟨2 * (1 - Real.sqrt M.gamma)⁻¹ * Real.sqrt (N - 1 : ℕ) * (Fintype.card A : ℝ) * K,
      by positivity, ?_⟩
    filter_upwards [hK] with θ hθ s i
    let u s' j := catStateProbs M N (π.policy θ) s' j - catStateProbs M N (π.policy θ₀) s' j
    let diff s' j := catBellmanVecOp M N (π.policy θ) (catStateProbs M N (π.policy θ)) s' j -
      catBellmanVecOp M N (π.policy θ₀) (catStateProbs M N (π.policy θ)) s' j
    have hu0 : ∀ s', ∑ j, u s' j = 0 := fun s' ↦ by simp only [u, Finset.sum_sub_distrib,
      (isWeightVec_catStateProbs M hN hz (π.policy θ) s').sum_eq_one,
      (isWeightVec_catStateProbs M hN hz (π.policy θ₀) s').sum_eq_one, sub_self]
    have hueq : ∀ s', u s' = diff s' + catBellmanVecOp M N (π.policy θ₀) u s' := fun s' ↦ by
      ext j
      have h1 := congrFun (catStateProbs_eq_catBellmanVecOp M hN hz (π.policy θ) s') j
      have h0 := congrFun (catStateProbs_eq_catBellmanVecOp M hN hz (π.policy θ₀) s') j
      have hs : catBellmanVecOp M N (π.policy θ₀) u s' j =
          catBellmanVecOp M N (π.policy θ₀) (catStateProbs M N (π.policy θ)) s' j -
            catBellmanVecOp M N (π.policy θ₀) (catStateProbs M N (π.policy θ₀)) s' j :=
        (congrFun (catBellmanVecOp_sub M N (π.policy θ₀)
          (catStateProbs M N (π.policy θ)) (catStateProbs M N (π.policy θ₀)) s') j).trans
          (Pi.sub_apply _ _ j)
      rw [Pi.add_apply, hs]; dsimp only [u, diff]; linarith
    have hsum : ∀ s', ∑ j, |diff s' j| ≤ (Fintype.card A : ℝ) * K * ‖θ - θ₀‖ := fun s' ↦ by
      have hd : ∀ j, diff s' j = ∑ a : A, (π.prob θ s' a - π.prob θ₀ s' a) *
          catActionProbs M N (π.policy θ) s' a j := fun j ↦ by simp only [diff,
        catBellmanVecOp_catStateProbs M hN hz, ParamPolicy.prob_apply, ← Finset.sum_sub_distrib,
        ← sub_mul]
      calc ∑ j, |diff s' j|
          ≤ ∑ j, ∑ a, |π.prob θ s' a - π.prob θ₀ s' a| *
              catActionProbs M N (π.policy θ) s' a j := Finset.sum_le_sum fun j _ ↦ by
            rw [hd j]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
              by rw [abs_mul, abs_of_nonneg (catActionProbs_nonneg _ _ _ _ _ j)])
        _ = ∑ a, |π.prob θ s' a - π.prob θ₀ s' a| := by
            rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum,
              (isWeightVec_catActionProbs M hN hz (π.policy θ) s' _).sum_eq_one, mul_one]
        _ ≤ (Fintype.card A : ℝ) * K * ‖θ - θ₀‖ := (Finset.sum_le_sum fun a _ ↦ hθ s' a).trans_eq
            (by simp [nsmul_eq_mul, mul_assoc])
    exact (catBellmanVecOp_fixed_abs_le M hN hz (π.policy θ₀) hu0 hueq hsum s i).trans_eq
      (by ring)

/-- Local continuity of `θ ↦ catStateProbs M N (π.policy θ) s i` at `θ₀`. -/
theorem catStateProbs_tendsto_nhds (s : S) (i : Fin N) :
    Tendsto (fun θ ↦ catStateProbs M N (π.policy θ) s i) (𝓝 θ₀)
      (𝓝 (catStateProbs M N (π.policy θ₀) s i)) := by
  obtain ⟨C, _, hC⟩ := catStateProbs_lipschitz_nhds M hN hz hdπ
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hC, Metric.ball_mem_nhds θ₀ (div_pos hε (by positivity : 0 < C + 1))]
    with θ hθ hb
  rw [Metric.mem_ball, dist_eq_norm] at hb; rw [Real.dist_eq]
  exact (hθ s i).trans_lt ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_left hb (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))))

/-- Local continuity of `θ ↦ catActionProbs M N (π.policy θ) s a j` at `θ₀`. -/
theorem catActionProbs_tendsto_nhds (s : S) (a : A) (j : Fin N) :
    Tendsto (fun θ ↦ catActionProbs M N (π.policy θ) s a j) (𝓝 θ₀)
      (𝓝 (catActionProbs M N (π.policy θ₀) s a j)) := by
  have hfun : ∀ θ, catActionProbs M N (π.policy θ) s a j = ∑ s' : S, (M.trans s a s').toReal *
      ∑ i : Fin N, catStateProbs M N (π.policy θ) s' i * gridProjPointWeight M.zMin M.zMax N
        (M.cost s a + M.gamma * gridNode M.zMin M.zMax N i) j := fun θ ↦ by
    simpa [Finset.sum_apply, smul_eq_mul, catProjPushforwardVec_apply] using
      congrFun (catActionProbs_eq_sum_catProjPushforwardVec M hN hz (π.policy θ) s a) j
  simp_rw [hfun]; exact tendsto_finset_sum_real _ fun s' _ ↦ (tendsto_finset_sum_real _ fun i _ ↦
    (catStateProbs_tendsto_nhds M hN hz hdπ s' i).mul_const _).const_mul _

/-- **Fréchet differentiability of `catStateProbs` (`theorem:CatPolicyGrad`)**. -/
theorem hasFDerivAt_catStateProbs (s : S) (i : Fin N) :
    HasFDerivAt (fun θ ↦ catStateProbs M N (π.policy θ) s i)
      (catStateProbsGrad M N π dπ θ₀ s i) θ₀ := by
  have _ : Nonempty S := ⟨s⟩
  let r θ s' j := catStateProbs M N (π.policy θ) s' j - catStateProbs M N (π.policy θ₀) s' j -
    catStateProbsGrad M N π dπ θ₀ s' j (θ - θ₀)
  let diff θ s' j := catBellmanVecOp M N (π.policy θ) (catStateProbs M N (π.policy θ)) s' j -
    catBellmanVecOp M N (π.policy θ₀) (catStateProbs M N (π.policy θ)) s' j -
    catStateGradVec M N π dπ θ₀ (θ - θ₀) s' j
  have hr0 : ∀ θ s', ∑ j, r θ s' j = 0 := fun θ s' ↦ by simp only [r, Finset.sum_sub_distrib,
    (isWeightVec_catStateProbs M hN hz (π.policy θ) s').sum_eq_one,
    (isWeightVec_catStateProbs M hN hz (π.policy θ₀) s').sum_eq_one,
    sum_catStateProbsGrad_eq_zero M hN hz hdπ s' (θ - θ₀), sub_self]
  have hreq : ∀ θ s', r θ s' = diff θ s' + catBellmanVecOp M N (π.policy θ₀) (r θ) s' :=
    fun θ s' ↦ by
      ext j
      have h1 := congrFun (catStateProbs_eq_catBellmanVecOp M hN hz (π.policy θ) s') j
      have h0 := congrFun (catStateProbs_eq_catBellmanVecOp M hN hz (π.policy θ₀) s') j
      have hg := catStateProbsGrad_bellman_eq M hN hz hdπ s' j (θ - θ₀)
      have hs1 : catBellmanVecOp M N (π.policy θ₀) (r θ) s' j =
          catBellmanVecOp M N (π.policy θ₀)
            (fun s'' ↦ catStateProbs M N (π.policy θ) s'' - catStateProbs M N (π.policy θ₀) s'')
            s' j -
          catBellmanVecOp M N (π.policy θ₀)
            (fun s'' k ↦ catStateProbsGrad M N π dπ θ₀ s'' k (θ - θ₀)) s' j :=
        (congrFun (catBellmanVecOp_sub M N (π.policy θ₀)
          (fun s'' ↦ catStateProbs M N (π.policy θ) s'' - catStateProbs M N (π.policy θ₀) s'')
          (fun s'' k ↦ catStateProbsGrad M N π dπ θ₀ s'' k (θ - θ₀)) s') j).trans
          (Pi.sub_apply _ _ j)
      have hs2 := (congrFun (catBellmanVecOp_sub M N (π.policy θ₀)
        (catStateProbs M N (π.policy θ)) (catStateProbs M N (π.policy θ₀)) s') j).trans
        (Pi.sub_apply _ _ j)
      rw [Pi.add_apply, hs1, hs2]; dsimp only [r, diff]; linarith
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  have h1γ := one_sub_sqrt_gamma_pos M
  let K := 2 * (1 - Real.sqrt M.gamma)⁻¹ * Real.sqrt (N - 1 : ℕ) * (N : ℝ) + 1
  have hK : 0 < K := by positivity
  let η := ε / (K * ((Fintype.card A : ℝ) + 1))
  have hη : 0 < η := by positivity
  have hdiff_ev : ∀ s' j, ∀ᶠ θ in 𝓝 θ₀, |diff θ s' j| ≤ (ε / K) * ‖θ - θ₀‖ := fun s' j ↦ by
    have h1 : ∀ a, ∀ᶠ θ in 𝓝 θ₀,
        |π.prob θ s' a - π.prob θ₀ s' a - dπ s' a (θ - θ₀)| ≤ (η / 2) * ‖θ - θ₀‖ := fun a ↦ by
      filter_upwards [(Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 (hdπ s' a)))
        (half_pos hη)] with θ hθ; simpa [Real.norm_eq_abs] using hθ
    have h2 : ∀ a, ∀ᶠ θ in 𝓝 θ₀, |catActionProbs M N (π.policy θ) s' a j -
        catActionProbs M N (π.policy θ₀) s' a j| ≤ (η / 2) / (‖dπ s' a‖ + 1) := fun a ↦ by
      filter_upwards [Metric.tendsto_nhds.1 (catActionProbs_tendsto_nhds M hN hz hdπ s' a j)
        ((η / 2) / (‖dπ s' a‖ + 1)) (by positivity)] with θ hθ
      simpa [Real.dist_eq] using hθ.le
    filter_upwards [eventually_all.2 h1, eventually_all.2 h2] with θ hθ1 hθ2
    have hrew : diff θ s' j = ∑ a : A, ((π.prob θ s' a - π.prob θ₀ s' a - dπ s' a (θ - θ₀)) *
        catActionProbs M N (π.policy θ) s' a j + dπ s' a (θ - θ₀) * (catActionProbs M N
        (π.policy θ) s' a j - catActionProbs M N (π.policy θ₀) s' a j)) := by
      simp only [diff, catBellmanVecOp_catStateProbs M hN hz, ParamPolicy.prob_apply,
        catStateGradVec_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ a ∈ Finset.univ, |(π.prob θ s' a - π.prob θ₀ s' a - dπ s' a (θ - θ₀)) *
        catActionProbs M N (π.policy θ) s' a j + dπ s' a (θ - θ₀) * (catActionProbs M N
        (π.policy θ) s' a j - catActionProbs M N (π.policy θ₀) s' a j)| ≤ η * ‖θ - θ₀‖ :=
      fun a _ ↦ by
        have ha1 : |(π.prob θ s' a - π.prob θ₀ s' a - dπ s' a (θ - θ₀)) *
            catActionProbs M N (π.policy θ) s' a j| ≤ (η / 2) * ‖θ - θ₀‖ := by
          rw [abs_mul, abs_of_nonneg (catActionProbs_nonneg _ _ _ _ _ j)]
          exact (mul_le_mul (hθ1 a) ((isWeightVec_catActionProbs M hN hz (π.policy θ) s' a).le_one
            j) (catActionProbs_nonneg _ _ _ _ _ j) (by positivity)).trans_eq (mul_one _)
        have ha2 : |dπ s' a (θ - θ₀) * (catActionProbs M N (π.policy θ) s' a j -
            catActionProbs M N (π.policy θ₀) s' a j)| ≤ (η / 2) * ‖θ - θ₀‖ := by
          rw [abs_mul]
          have hM : 0 < ‖dπ s' a‖ + 1 := by positivity
          exact (mul_le_mul ((dπ s' a).le_opNorm (θ - θ₀) |>.trans (mul_le_mul_of_nonneg_right
            (by linarith [norm_nonneg (dπ s' a)]) (norm_nonneg _))) (hθ2 a) (abs_nonneg _)
            (mul_nonneg hM.le (norm_nonneg _))).trans_eq (by field_simp [hM.ne'])
        exact (abs_add_le _ _).trans (by linarith)
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hA : (Fintype.card A : ℝ) * η ≤ ε / K := by
      dsimp only [η]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hK]
      nlinarith [hε.le]
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  filter_upwards [eventually_all.2 fun s' ↦ eventually_all.2 fun j ↦ hdiff_ev s' j] with θ hθ
  have hsum : ∀ s', ∑ j : Fin N, |diff θ s' j| ≤ (N : ℝ) * ((ε / K) * ‖θ - θ₀‖) :=
    fun s' ↦ (Finset.sum_le_sum fun j _ ↦ hθ s' j).trans_eq (by simp [nsmul_eq_mul])
  have hle := catBellmanVecOp_fixed_abs_le M hN hz (π.policy θ₀) (hr0 θ) (hreq θ) hsum s i
  rw [Real.norm_eq_abs]; refine hle.trans ?_
  have hKle : 2 * (1 - Real.sqrt M.gamma)⁻¹ * Real.sqrt (N - 1 : ℕ) * (N : ℝ) ≤ K := by
    dsimp [K]; linarith
  calc 2 * (1 - Real.sqrt M.gamma)⁻¹ * Real.sqrt (N - 1 : ℕ) * ((N : ℝ) * (ε / K * ‖θ - θ₀‖))
      = (2 * (1 - Real.sqrt M.gamma)⁻¹ * Real.sqrt (N - 1 : ℕ) * (N : ℝ)) * (ε / K * ‖θ - θ₀‖)
        := by ring
    _ ≤ K * (ε / K * ‖θ - θ₀‖) := mul_le_mul_of_nonneg_right hKle (by positivity)
    _ = ε * ‖θ - θ₀‖ := by rw [← mul_assoc, mul_div_cancel₀ _ hK.ne']

/-- Fréchet differentiability of `θ ↦ catActionProbs M N (π.policy θ) s a j`. -/
theorem hasFDerivAt_catActionProbs (s : S) (a : A) (j : Fin N) :
    HasFDerivAt (fun θ ↦ catActionProbs M N (π.policy θ) s a j) (∑ s' : S, (M.trans s a s').toReal
      • ∑ i : Fin N, gridProjPointWeight M.zMin M.zMax N (M.cost s a + M.gamma *
        gridNode M.zMin M.zMax N i) j • catStateProbsGrad M N π dπ θ₀ s' i) θ₀ := by
  have hfun : (fun θ ↦ catActionProbs M N (π.policy θ) s a j) = fun θ ↦ ∑ s' : S,
      (M.trans s a s').toReal * catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma
        (catStateProbs M N (π.policy θ) s') j := funext fun θ ↦ by
    simpa [Finset.sum_apply, smul_eq_mul] using
      congrFun (catActionProbs_eq_sum_catProjPushforwardVec M hN hz (π.policy θ) s a) j
  rw [hfun]; exact HasFDerivAt.fun_sum fun s' _ ↦ (hasFDerivAt_catProjPushforwardVec M.zMin
    M.zMax N (M.cost s a) M.gamma (fun i ↦ hasFDerivAt_catStateProbs M hN hz hdπ s' i) j).const_mul
    _

/-- `HasMeasureGrad` for `catStateReturnMeasure` (`remark:CatPolicyGradComputation`). -/
theorem hasMeasureGrad_catStateReturnMeasure (s : S) :
    HasMeasureGrad (fun θ ↦ catStateReturnMeasure M N (π.policy θ) s)
      (fun v ↦ catStateReturnSignedGrad M N π dπ θ₀ v s) θ₀ := by
  rw [show (fun θ ↦ catStateReturnMeasure M N (π.policy θ) s) = fun θ ↦ finiteProbMeasure
      (gridNode M.zMin M.zMax N) (catStateProbs M N (π.policy θ) s) from funext fun θ ↦
        catStateReturnMeasure_eq_finiteProbMeasure M hN hz (π.policy θ) s,
    show (fun v ↦ catStateReturnSignedGrad M N π dπ θ₀ v s) = fun v ↦ realDiscreteSignedMeasure
      (gridNode M.zMin M.zMax N) (fun i ↦ catStateProbsGrad M N π dπ θ₀ s i v) from
        funext fun v ↦ catStateReturnSignedGrad_def M N π dπ θ₀ v s]
  exact hasMeasureGrad_finiteProbMeasure _ (fun θ i ↦ catStateProbs_nonneg M N (π.policy θ) s i)
    (fun i ↦ hasFDerivAt_catStateProbs M hN hz hdπ s i)

/-- **Exact finite-horizon unrolling (`theorem:CatPolicyGrad`)**. -/
theorem catPolicyGrad_finite_unroll (v : Θ) (s₀ : S) (H : ℕ) :
    (fun i ↦ catStateProbsGrad M N π dπ θ₀ s₀ i v) =
      (∑ t ∈ Finset.range H, catPrefixExpectationVec M N (π.policy θ₀)
        (catStateGradVec M N π dπ θ₀ v) t s₀) + catPrefixExpectationVec M N (π.policy θ₀)
        (fun s j ↦ catStateProbsGrad M N π dπ θ₀ s j v) H s₀ := by
  let U s j := catStateProbsGrad M N π dπ θ₀ s j v
  let g := catStateGradVec M N π dπ θ₀ v; let π₀ := π.policy θ₀
  have hunroll : ∀ m : ℕ, U s₀ = (∑ t ∈ Finset.range m, catExpectedSubTrajVec M N π₀ g t s₀) +
      catExpectedSubTrajVec M N π₀ U m s₀ := fun m ↦ by
    induction m with
    | zero => simp [catExpectedSubTrajVec_zero]
    | succ m ih =>
      have hexp : catExpectedSubTrajVec M N π₀ U m s₀ = catExpectedSubTrajVec M N π₀ g m s₀ +
          catExpectedSubTrajVec M N π₀ U (m + 1) s₀ := by
        have hU_eq : U = fun s ↦ g s + catExpectedSubTrajVec M N π₀ U 1 s := funext fun s ↦ by
          ext i
          exact (catStateProbsGrad_bellman_eq M hN hz hdπ s i v).trans
            (by rw [Pi.add_apply, catExpectedSubTrajVec_one])
        conv_lhs => rw [hU_eq]
        rw [catExpectedSubTrajVec_add, catExpectedSubTrajVec_shift]
      rw [ih, hexp, Finset.sum_range_succ, add_assoc]
  simpa only [U, catExpectedSubTrajVec_eq_catPrefixExpectationVec] using hunroll H

omit hN hz hdπ in
private lemma realDiscreteSignedMeasure_sum_prefix (π₀ : S → PMF A) (ν : S → Fin N → ℝ)
    (s₀ : S) (H : ℕ) : realDiscreteSignedMeasure (gridNode M.zMin M.zMax N)
      (∑ t ∈ Finset.range H, catPrefixExpectationVec M N π₀ ν t s₀) =
      ∑ t ∈ Finset.range H, catPrefixExpectationSigned M N π₀ ν t s₀ := by
  rw [show ∑ t ∈ Finset.range H, catPrefixExpectationVec M N π₀ ν t s₀ = ∑ t ∈ Finset.range H,
    (1 : ℝ) • catPrefixExpectationVec M N π₀ ν t s₀ from Finset.sum_congr rfl fun _ _ ↦
    (one_smul ℝ _).symm, realDiscreteSignedMeasure_sum]
  simp_rw [one_smul, ← catPrefixExpectationSigned_eq_vec]

/-- Signed-measure form of `catPolicyGrad_finite_unroll`. -/
theorem catPolicyGrad_finite_unroll_signed (v : Θ) (s₀ : S) (H : ℕ) :
    catStateReturnSignedGrad M N π dπ θ₀ v s₀ = (∑ t ∈ Finset.range H,
      catPrefixExpectationSigned M N (π.policy θ₀) (catStateGradVec M N π dπ θ₀ v) t s₀) +
      catPrefixExpectationSigned M N (π.policy θ₀)
        (fun s j ↦ catStateProbsGrad M N π dπ θ₀ s j v) H s₀ := by
  have hv := congrArg (realDiscreteSignedMeasure (gridNode M.zMin M.zMax N))
    (catPolicyGrad_finite_unroll M hN hz hdπ v s₀ H)
  rw [catStateReturnSignedGrad_def]
  rwa [realDiscreteSignedMeasure_add, realDiscreteSignedMeasure_sum_prefix M,
    ← catPrefixExpectationSigned_eq_vec] at hv

/-- `MDP.trajMeasure` integral representation of `catPolicyGrad_finite_unroll_signed` on `E`. -/
theorem catPolicyGrad_trajMeasure [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (v : Θ) (s₀ : S) (H : ℕ) {E : Set ℝ} (hE : MeasurableSet E) :
    catStateReturnSignedGrad M N π dπ θ₀ v s₀ E =
      (∑ t ∈ Finset.range H, ∫ ω, realDiscreteSignedMeasure (gridNode M.zMin M.zMax N)
          (catProjChainVec M.zMin M.zMax N (fun k ↦ M.cost (ω k).1 (ω k).2) M.gamma t
            (catStateGradVec M N π dπ θ₀ v (ω t).1)) E
        ∂(MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀)) +
      ∫ ω, realDiscreteSignedMeasure (gridNode M.zMin M.zMax N)
          (catProjChainVec M.zMin M.zMax N (fun k ↦ M.cost (ω k).1 (ω k).2) M.gamma H
            (fun j ↦ catStateProbsGrad M N π dπ θ₀ (ω H).1 j v)) E
        ∂(MDP.trajMeasure M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀)) s₀) := by
  have h := congrArg (fun ν : SignedMeasure ℝ ↦ ν E)
    (catPolicyGrad_finite_unroll_signed M hN hz hdπ v s₀ H)
  rw [add_apply, signedMeasure_finset_sum_apply_eval,
    catPrefixExpectationSigned_apply_eq_integral_trajMeasure M N (π.policy θ₀) _ H s₀ hE] at h
  exact h.trans (congrArg (· + _) (Finset.sum_congr rfl fun t _ ↦
    catPrefixExpectationSigned_apply_eq_integral_trajMeasure M N (π.policy θ₀) _ t s₀ hE))

/-- At a zero-cost absorbing state `sAbs`, `catStateProbsGrad M N π dπ θ₀ sAbs i = 0`. -/
theorem catStateProbsGrad_of_absorbing {sAbs : S} (habs : IsZeroCostAbsorbingState M sAbs)
    (i : Fin N) : catStateProbsGrad M N π dπ θ₀ sAbs i = 0 := by
  have hd := hasFDerivAt_catStateProbs M hN hz hdπ sAbs i
  rw [show (fun θ ↦ catStateProbs M N (π.policy θ) sAbs i) =
      fun _ ↦ catStateProbs M N (π.policy θ₀) sAbs i from
    funext fun θ ↦ congrFun (catStateProbs_const_of_absorbing M hN hz π habs θ θ₀) i] at hd
  exact hd.unique (hasFDerivAt_const _ θ₀)

/-- **Finite absorbing-horizon categorical policy gradient (`theorem:CatPolicyGrad`)**. -/
theorem catPolicyGrad_absorbing (v : Θ) (s₀ : S) (H : ℕ)
    (hreach : ∀ h : MDP.History S A H, MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy
      (π.policy θ₀)) s₀ H h ≠ 0 → IsZeroCostAbsorbingState M h.lastState) :
    (fun i ↦ catStateProbsGrad M N π dπ θ₀ s₀ i v) = ∑ t ∈ Finset.range H,
      catPrefixExpectationVec M N (π.policy θ₀) (catStateGradVec M N π dπ θ₀ v) t s₀ := by
  have hrem : catPrefixExpectationVec M N (π.policy θ₀)
      (fun s j ↦ catStateProbsGrad M N π dπ θ₀ s j v) H s₀ = 0 := by
    rw [catPrefixExpectationVec_def]; refine Finset.sum_eq_zero fun h _ ↦ ?_
    by_cases hp : MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy (π.policy θ₀))
      s₀ H h = 0
    · simp [hp]
    · rw [show (fun j ↦ catStateProbsGrad M N π dπ θ₀ h.lastState j v) = 0 from funext fun j ↦
        by simp [catStateProbsGrad_of_absorbing M hN hz hdπ (hreach h hp) j],
        catProjChainVec_zero_vec, smul_zero]
  rw [catPolicyGrad_finite_unroll M hN hz hdπ v s₀ H, hrem, add_zero]

/-- Signed-measure form of `catPolicyGrad_absorbing`. -/
theorem catPolicyGrad_absorbing_signed (v : Θ) (s₀ : S) (H : ℕ)
    (hreach : ∀ h : MDP.History S A H, MDP.prefixPMF M.trans (MDP.StationaryPolicy.toHistoryPolicy
      (π.policy θ₀)) s₀ H h ≠ 0 → IsZeroCostAbsorbingState M h.lastState) :
    catStateReturnSignedGrad M N π dπ θ₀ v s₀ = ∑ t ∈ Finset.range H,
      catPrefixExpectationSigned M N (π.policy θ₀) (catStateGradVec M N π dπ θ₀ v) t s₀ := by
  have hv := congrArg (realDiscreteSignedMeasure (gridNode M.zMin M.zMax N))
    (catPolicyGrad_absorbing M hN hz hdπ v s₀ H hreach)
  rw [catStateReturnSignedGrad_def]
  rwa [realDiscreteSignedMeasure_sum_prefix M] at hv

private lemma catPolicyGrad_rem_eq (v : Θ) (s₀ : S) (H : ℕ) :
    (fun i ↦ catStateProbsGrad M N π dπ θ₀ s₀ i v) - ∑ t ∈ Finset.range H,
      catPrefixExpectationVec M N (π.policy θ₀) (catStateGradVec M N π dπ θ₀ v) t s₀ =
      ((catBellmanVecOp M N (π.policy θ₀))^[H]
        (fun s j ↦ catStateProbsGrad M N π dπ θ₀ s j v)) s₀ := by
  have hu := catPolicyGrad_finite_unroll M hN hz hdπ v s₀ H
  rw [← catExpectedSubTrajVec_eq_catPrefixExpectationVec] at hu
  rw [hu, add_sub_cancel_left, catExpectedSubTrajVec_def]

/-- **Cramér-norm geometric tail convergence (`theorem:CatPolicyGrad`)**. -/
theorem catPolicyGrad_tendsto_l2 (v : Θ) (s₀ : S) :
    let _ : Nonempty S := ⟨s₀⟩
    (∀ H : ℕ, ‖catPartialSumVec N ((fun i ↦ catStateProbsGrad M N π dπ θ₀ s₀ i v) -
        ∑ t ∈ Finset.range H, catPrefixExpectationVec M N (π.policy θ₀)
          (catStateGradVec M N π dπ θ₀ v) t s₀)‖ ≤ (Real.sqrt M.gamma) ^ H *
        cramerSupNorm N (fun s j ↦ catStateProbsGrad M N π dπ θ₀ s j v)) ∧
    Tendsto (fun H : ℕ ↦ ‖catPartialSumVec N ((fun i ↦ catStateProbsGrad M N π dπ θ₀ s₀ i v) -
        ∑ t ∈ Finset.range H, catPrefixExpectationVec M N (π.policy θ₀)
          (catStateGradVec M N π dπ θ₀ v) t s₀)‖) atTop (𝓝 0) := by
  have _ : Nonempty S := ⟨s₀⟩
  have hbd (H : ℕ) := (norm_catPartialSumVec_le_cramerSupNorm N _ s₀).trans
    (cramerSupNorm_catBellmanVecOp_iterate_le M hN hz (π.policy θ₀)
      (fun s ↦ sum_catStateProbsGrad_eq_zero M hN hz hdπ s v) H).2
  simp_rw [← catPolicyGrad_rem_eq M hN hz hdπ v s₀] at hbd
  refine ⟨hbd, squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_⟩
  have h1γ := one_sub_sqrt_gamma_pos M
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) (by linarith)).mul_const
    (cramerSupNorm N (fun s j ↦ catStateProbsGrad M N π dπ θ₀ s j v))

/-- **Coordinatewise geometric convergence (`theorem:CatPolicyGrad`)**. -/
theorem catPolicyGrad_tendsto (v : Θ) (s₀ : S) (i : Fin N) :
    let _ : Nonempty S := ⟨s₀⟩
    (∀ H : ℕ, |(∑ t ∈ Finset.range H, catPrefixExpectationVec M N (π.policy θ₀)
        (catStateGradVec M N π dπ θ₀ v) t s₀ i) - catStateProbsGrad M N π dπ θ₀ s₀ i v| ≤
      2 * (Real.sqrt M.gamma) ^ H *
        cramerSupNorm N (fun s j ↦ catStateProbsGrad M N π dπ θ₀ s j v)) ∧
    Tendsto (fun H : ℕ ↦ ∑ t ∈ Finset.range H, catPrefixExpectationVec M N (π.policy θ₀)
      (catStateGradVec M N π dπ θ₀ v) t s₀ i) atTop (𝓝 (catStateProbsGrad M N π dπ θ₀ s₀ i v)) := by
  have _ : Nonempty S := ⟨s₀⟩; refine ⟨fun H ↦ ?_, ?_⟩
  · have hsum : ∑ j : Fin N, (((fun k ↦ catStateProbsGrad M N π dπ θ₀ s₀ k v) -
        ∑ t ∈ Finset.range H, catPrefixExpectationVec M N (π.policy θ₀)
          (catStateGradVec M N π dπ θ₀ v) t s₀) j) = 0 := by
      rw [catPolicyGrad_rem_eq M hN hz hdπ v s₀ H]
      exact (cramerSupNorm_catBellmanVecOp_iterate_le M hN hz (π.policy θ₀)
        (fun s ↦ sum_catStateProbsGrad_eq_zero M hN hz hdπ s v) H).1 s₀
    have habs : |(∑ t ∈ Finset.range H, catPrefixExpectationVec M N (π.policy θ₀)
        (catStateGradVec M N π dπ θ₀ v) t s₀ i) - catStateProbsGrad M N π dπ θ₀ s₀ i v| =
        |((fun k ↦ catStateProbsGrad M N π dπ θ₀ s₀ k v) - ∑ t ∈ Finset.range H,
          catPrefixExpectationVec M N (π.policy θ₀) (catStateGradVec M N π dπ θ₀ v) t s₀) i| := by
      rw [← abs_neg]; congr 1; simp [Finset.sum_apply]
    rw [habs]; exact ((abs_le_two_mul_norm_catPartialSumVec hsum i).trans (mul_le_mul_of_nonneg_left
      ((catPolicyGrad_tendsto_l2 M hN hz hdπ v s₀).1 H) zero_le_two)).trans_eq (by ring)
  · rw [catStateProbsGrad_apply_eq_tsum M hN hz hdπ s₀ i v]
    exact (summable_catPrefixExpectationVec M hN hz hdπ s₀ i v).hasSum.tendsto_sum_nat

/-- **Setwise signed-measure convergence (`eq:CarPolicyGradient`, `theorem:CatPolicyGrad`)**. -/
theorem catPolicyGrad_tendsto_measureSet (v : Θ) (s₀ : S) {E : Set ℝ} (hE : MeasurableSet E) :
    let _ : Nonempty S := ⟨s₀⟩
    (∀ H : ℕ, |(∑ t ∈ Finset.range H, catPrefixExpectationSigned M N (π.policy θ₀)
        (catStateGradVec M N π dπ θ₀ v) t s₀) E -
        catStateReturnSignedGrad M N π dπ θ₀ v s₀ E| ≤ 2 * (N : ℝ) * (Real.sqrt M.gamma) ^ H *
        cramerSupNorm N (fun s j ↦ catStateProbsGrad M N π dπ θ₀ s j v)) ∧
    Tendsto (fun H : ℕ ↦ (∑ t ∈ Finset.range H, catPrefixExpectationSigned M N (π.policy θ₀)
        (catStateGradVec M N π dπ θ₀ v) t s₀) E) atTop
      (𝓝 (catStateReturnSignedGrad M N π dπ θ₀ v s₀ E)) := by
  have _ : Nonempty S := ⟨s₀⟩
  let U s j := catStateProbsGrad M N π dπ θ₀ s j v
  have hbd (H : ℕ) : |(∑ t ∈ Finset.range H, catPrefixExpectationSigned M N (π.policy θ₀)
      (catStateGradVec M N π dπ θ₀ v) t s₀) E - catStateReturnSignedGrad M N π dπ θ₀ v s₀ E| ≤
      2 * (N : ℝ) * (Real.sqrt M.gamma) ^ H * cramerSupNorm N U := by
    rw [signedMeasure_finset_sum_apply_eval]; simp_rw [catPrefixExpectationSigned_eq_vec,
      catStateReturnSignedGrad_def, realDiscreteSignedMeasure_apply _ _ hE]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ 2 * (Real.sqrt M.gamma) ^ H * cramerSupNorm N U) fun i _ ↦ ?_).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
    rw [← Finset.sum_mul, ← sub_mul, abs_mul]
    have hind : |E.indicator (1 : ℝ → ℝ) (gridNode M.zMin M.zMax N i)| ≤ 1 := by
      by_cases hi : gridNode M.zMin M.zMax N i ∈ E
      · rw [Set.indicator_of_mem hi]; norm_num
      · rw [Set.indicator_of_notMem hi]; norm_num
    have hcr := cramerSupNorm_nonneg N U
    exact (mul_le_mul ((catPolicyGrad_tendsto M hN hz hdπ v s₀ i).1 H) hind (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  refine ⟨hbd, ?_⟩; rw [tendsto_iff_norm_sub_tendsto_zero]; have h1γ := one_sub_sqrt_gamma_pos M
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun H ↦ by simpa [Real.norm_eq_abs] using hbd H) ?_
  simpa [mul_assoc] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _)
    (by linarith)).const_mul (2 * (N : ℝ))).mul_const (cramerSupNorm N U)
end WithPolicyDeriv
end CatPolicyGradTheorem

/-! ### 2. Categorical Risk Computation and CVaR (`remark:CatPolicyGradComputation`) -/

section CategoricalRiskAndCVaR
variable {Θ : Type v} {S A : Type u} [Fintype S] [Fintype A]
variable (M : FiniteMDP S A) {N : ℕ} (hN : 2 ≤ N) (hz : M.zMin < M.zMax)
include hN hz

/-- Probability-distribution witness `IsProbDist (catStateProbs M N π₀ s)`. -/
theorem isProbDist_catStateProbs (π₀ : S → PMF A) (s : S) :
    IsProbDist (catStateProbs M N π₀ s) :=
  let h := isWeightVec_catStateProbs M hN hz π₀ s; ⟨h.nonneg, h.sum_eq_one⟩

/-- Bridge `catStateReturnMeasure M N π₀ s = toPMF.toMeasure.map (gridNode M.zMin M.zMax N)`. -/
theorem catStateReturnMeasure_eq_toPMF_map (π₀ : S → PMF A) (s : S) :
    catStateReturnMeasure M N π₀ s =
      (isProbDist_catStateProbs M hN hz π₀ s).toPMF.toMeasure.map (gridNode M.zMin M.zMax N) := by
  rw [catStateReturnMeasure_eq_finiteProbMeasure M hN hz π₀ s]; ext E hE
  rw [finiteProbMeasure_apply _ _ hE, Measure.map_apply (measurable_of_countable _) hE,
    PMF.toMeasure_apply_fintype]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : gridNode M.zMin M.zMax N i ∈ E
  · rw [Set.indicator_of_mem hi, Set.indicator_of_mem (Set.mem_preimage.mpr hi),
      IsProbDist.toPMF_apply]; simp
  · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem (Set.mem_preimage.not.mpr hi),
      mul_zero]

/-- Bridge between `finVaR (catStateProbs ...)` and `valueAtRisk (catStateReturnMeasure ...)`. -/
theorem finVaR_catStateProbs_eq_valueAtRisk (π₀ : S → PMF A) (s : S) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    finVaR (catStateProbs M N π₀ s) (1 - α) (gridNode M.zMin M.zMax N) =
      valueAtRisk (catStateReturnMeasure M N π₀ s) (1 - α) := by
  rw [finVaR_eq_rvValueAtRisk (isProbDist_catStateProbs M hN hz π₀ s)
    ⟨sub_pos.mpr hα.2, sub_lt_self 1 hα.1⟩, rvValueAtRisk_apply,
    ← catStateReturnMeasure_eq_toPMF_map M hN hz π₀ s]

/-- Identification of `finUpperTailCVaR (catStateProbs ...)` with `upperTailCVaR`. -/
theorem finUpperTailCVaR_catStateProbs_eq_upperTailCVaR [NeZero N] (π₀ : S → PMF A) (s : S)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    finUpperTailCVaR (catStateProbs M N π₀ s) α (gridNode M.zMin M.zMax N) =
      upperTailCVaR (catStateReturnMeasure M N π₀ s) α := by
  rw [finUpperTailCVaR_eq_upperTailCVaR (isProbDist_catStateProbs M hN hz π₀ s) hα,
    ← catStateReturnMeasure_eq_toPMF_map M hN hz π₀ s]

section RiskDeriv
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
variable {π : ParamPolicy Θ S A} {dπ : S → A → Θ →L[ℝ] ℝ} {θ₀ : Θ}
variable (hdπ : ∀ s a, HasFDerivAt (fun θ ↦ π.prob θ s a) (dπ s a) θ₀)
include hdπ

/-- **Categorical Coherent Risk Envelope Gradient (`remark:CatPolicyGradComputation`)**. -/
theorem hasFDerivAt_finCoherentRisk_catStateProbs {E I : Type*} [Fintype E] [Fintype I] (s₀ : S)
    {eqCon : E → (Fin N → ℝ) → (Fin N → ℝ) → ℝ} {ineqCon : I → (Fin N → ℝ) → (Fin N → ℝ) → ℝ}
    {gradEq : E → Θ →L[ℝ] ℝ} {gradIneq : I → Θ →L[ℝ] ℝ}
    {ξ : Θ → Fin N → ℝ} {lamF : Θ → ℝ} {lamE : Θ → E → ℝ} {lamI : Θ → I → ℝ}
    (hsaddle : ∀ᶠ θ in 𝓝 θ₀, IsFinRiskLagrangianSaddle eqCon ineqCon
      (gridNode M.zMin M.zMax N) (catStateProbs M N (π.policy θ) s₀) (ξ θ) (lamF θ) (lamE θ)
      (lamI θ)) (hξ_cont : ∀ i, ContinuousAt (fun θ ↦ ξ θ i) θ₀)
    (hlamF_cont : ContinuousAt lamF θ₀) (hlamE_cont : ∀ e, ContinuousAt (fun θ ↦ lamE θ e) θ₀)
    (hlamI_cont : ∀ i, ContinuousAt (fun θ ↦ lamI θ i) θ₀) (hEq₀_deriv : ∀ e, HasFDerivAt
      (fun θ ↦ eqCon e (ξ θ₀) (catStateProbs M N (π.policy θ) s₀)) (gradEq e) θ₀)
    (hIneq₀_deriv : ∀ i, HasFDerivAt
      (fun θ ↦ ineqCon i (ξ θ₀) (catStateProbs M N (π.policy θ) s₀)) (gradIneq i) θ₀)
    (hEq_rem : ∀ e, (fun θ ↦ eqCon e (ξ θ) (catStateProbs M N (π.policy θ) s₀) -
      eqCon e (ξ θ) (catStateProbs M N (π.policy θ₀) s₀) - gradEq e (θ - θ₀)) =o[𝓝 θ₀]
      (fun θ ↦ θ - θ₀))
    (hIneq_rem : ∀ i, (fun θ ↦ ineqCon i (ξ θ) (catStateProbs M N (π.policy θ) s₀) -
      ineqCon i (ξ θ) (catStateProbs M N (π.policy θ₀) s₀) - gradIneq i (θ - θ₀)) =o[𝓝 θ₀]
      (fun θ ↦ θ - θ₀)) :
    HasFDerivAt (fun θ ↦ ∑ i : Fin N,
        ξ θ i * catStateProbs M N (π.policy θ) s₀ i * gridNode M.zMin M.zMax N i)
      ((∑ i : Fin N, (ξ θ₀ i * (gridNode M.zMin M.zMax N i - lamF θ₀)) •
          catStateProbsGrad M N π dπ θ₀ s₀ i) -
        (∑ e : E, lamE θ₀ e • gradEq e) - (∑ i : I, lamI θ₀ i • gradIneq i)) θ₀ :=
  hasFDerivAt_finCoherentRisk_of_saddleSelection
    (fun i ↦ hasFDerivAt_catStateProbs M hN hz hdπ s₀ i) hsaddle hξ_cont hlamF_cont hlamE_cont
    hlamI_cont hEq₀_deriv hIneq₀_deriv hEq_rem hIneq_rem

/-- **Categorical CVaR Gradient (`remark:CatPolicyGradComputation`, `eq:CVaR_Grad`,
`root.tex:465–470`, discrete form)**. -/
theorem hasFDerivAt_catState_finUpperTailCVaR [NeZero N] (s₀ : S) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hq_const : ∀ᶠ θ in 𝓝 θ₀,
      finVaR (catStateProbs M N (π.policy θ) s₀) (1 - α) (gridNode M.zMin M.zMax N) =
      finVaR (catStateProbs M N (π.policy θ₀) s₀) (1 - α) (gridNode M.zMin M.zMax N)) :
    let q₀ := finVaR (catStateProbs M N (π.policy θ₀) s₀) (1 - α) (gridNode M.zMin M.zMax N)
    HasFDerivAt (fun θ ↦ finUpperTailCVaR (catStateProbs M N (π.policy θ) s₀) α
        (gridNode M.zMin M.zMax N))
      (α⁻¹ • ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ q₀ < gridNode M.zMin M.zMax N i),
        (gridNode M.zMin M.zMax N i - q₀) • catStateProbsGrad M N π dπ θ₀ s₀ i) θ₀ :=
  hasFDerivAt_finUpperTailCVaR (gridNode M.zMin M.zMax N) hα
    (Eventually.of_forall fun θ ↦ isProbDist_catStateProbs M hN hz (π.policy θ) s₀)
    (fun i ↦ hasFDerivAt_catStateProbs M hN hz hdπ s₀ i) hq_const

/-- **Categorical CVaR Gradient (`remark:CatPolicyGradComputation`, `eq:CVaR_Grad`,
`root.tex:465–470`, measure `upperTailCVaR`)**. -/
theorem hasFDerivAt_catState_upperTailCVaR (s₀ : S) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hq_const : ∀ᶠ θ in 𝓝 θ₀,
      valueAtRisk (catStateReturnMeasure M N (π.policy θ) s₀) (1 - α) =
      valueAtRisk (catStateReturnMeasure M N (π.policy θ₀) s₀) (1 - α)) :
    let q₀ := valueAtRisk (catStateReturnMeasure M N (π.policy θ₀) s₀) (1 - α)
    HasFDerivAt (fun θ ↦ upperTailCVaR (catStateReturnMeasure M N (π.policy θ) s₀) α)
      (α⁻¹ • ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ q₀ < gridNode M.zMin M.zMax N i),
        (gridNode M.zMin M.zMax N i - q₀) • catStateProbsGrad M N π dπ θ₀ s₀ i) θ₀ := by
  have _ : NeZero N := ⟨by omega⟩
  have hvar θ : finVaR (catStateProbs M N (π.policy θ) s₀) (1 - α) (gridNode M.zMin M.zMax N) =
      valueAtRisk (catStateReturnMeasure M N (π.policy θ) s₀) (1 - α) :=
    finVaR_catStateProbs_eq_valueAtRisk M hN hz (π.policy θ) s₀ hα
  rw [show (fun θ ↦ upperTailCVaR (catStateReturnMeasure M N (π.policy θ) s₀) α) =
      fun θ ↦ finUpperTailCVaR (catStateProbs M N (π.policy θ) s₀) α (gridNode M.zMin M.zMax N)
      from funext fun θ ↦ (finUpperTailCVaR_catStateProbs_eq_upperTailCVaR M hN hz (π.policy θ)
        s₀ hα).symm]
  simpa only [← hvar θ₀] using hasFDerivAt_catState_finUpperTailCVaR M hN hz hdπ s₀ hα
    (by filter_upwards [hq_const] with θ hθ; simpa only [hvar] using hθ)
end RiskDeriv
end CategoricalRiskAndCVaR

/-! ### 3. Algorithm `algo:CDPG` (`algorithm:CDPG`) -/

section AlgorithmCDPG
section EvalAndContraction
variable {S A : Type u} [Fintype S] [Fintype A] (M : FiniteMDP S A)

section EvalDefs
variable (N : ℕ) (π : S → PMF A) (k : ℕ)

/-- `k`-step categorical distributional policy evaluation `η_{N, k} = (Π_C T^π)^k η₀`. -/
def cdpgEval (η₀ : S × A → Measure ℝ) : S × A → Measure ℝ := (projBellmanOp M N π)^[k] η₀
lemma cdpgEval_def (η₀ : S × A → Measure ℝ) :
    cdpgEval M N π k η₀ = (projBellmanOp M N π)^[k] η₀ := by rfl
@[simp, grind =] lemma cdpgEval_apply (η₀ : S × A → Measure ℝ) (sa : S × A) :
    cdpgEval M N π k η₀ sa = ((projBellmanOp M N π)^[k] η₀) sa := by rfl
@[simp] lemma cdpgEval_zero (η₀ : S × A → Measure ℝ) : cdpgEval M N π 0 η₀ = η₀ := by rfl
@[simp] lemma cdpgEval_succ (η₀ : S × A → Measure ℝ) :
    cdpgEval M N π (k + 1) η₀ = projBellmanOp M N π (cdpgEval M N π k η₀) := by
  rw [cdpgEval_def, cdpgEval_def, Function.iterate_succ_apply']

/-- `k`-step state-level vector policy evaluation `(catBellmanVecOp M N π)^[k] p₀`. -/
def cdpgEvalStateProbs (p₀ : S → Fin N → ℝ) : S → Fin N → ℝ := (catBellmanVecOp M N π)^[k] p₀
lemma cdpgEvalStateProbs_def (p₀ : S → Fin N → ℝ) :
    cdpgEvalStateProbs M N π k p₀ = (catBellmanVecOp M N π)^[k] p₀ := by rfl
@[simp, grind =] lemma cdpgEvalStateProbs_apply (p₀ : S → Fin N → ℝ) (s : S) :
    cdpgEvalStateProbs M N π k p₀ s = ((catBellmanVecOp M N π)^[k] p₀) s := by rfl
@[simp] lemma cdpgEvalStateProbs_zero (p₀ : S → Fin N → ℝ) :
    cdpgEvalStateProbs M N π 0 p₀ = p₀ := by rfl
@[simp] lemma cdpgEvalStateProbs_succ (p₀ : S → Fin N → ℝ) :
    cdpgEvalStateProbs M N π (k + 1) p₀ = catBellmanVecOp M N π (cdpgEvalStateProbs M N π k p₀) :=
  by rw [cdpgEvalStateProbs_def, cdpgEvalStateProbs_def, Function.iterate_succ_apply']

/-- Grid atom probability vector `q_k(s, a, j) = η_{N, k}^{(s, a)}({z_j})`. -/
def cdpgEvalActionProbs (η₀ : S × A → Measure ℝ) (s : S) (a : A) (j : Fin N) : ℝ :=
  (cdpgEval M N π k η₀ (s, a) {gridNode M.zMin M.zMax N j}).toReal
lemma cdpgEvalActionProbs_def (η₀ : S × A → Measure ℝ) (s : S) (a : A) :
    cdpgEvalActionProbs M N π k η₀ s a = fun j ↦
      (cdpgEval M N π k η₀ (s, a) {gridNode M.zMin M.zMax N j}).toReal := by rfl
@[simp, grind =] lemma cdpgEvalActionProbs_apply (η₀ : S × A → Measure ℝ) (s : S) (a : A)
    (j : Fin N) : cdpgEvalActionProbs M N π k η₀ s a j =
      (cdpgEval M N π k η₀ (s, a) {gridNode M.zMin M.zMax N j}).toReal := by rfl
lemma cdpgEvalActionProbs_nonneg (η₀ : S × A → Measure ℝ) (s : S) (a : A) (j : Fin N) :
    0 ≤ cdpgEvalActionProbs M N π k η₀ s a j := ENNReal.toReal_nonneg

theorem cdpgEval_succ_compl_range_eq_zero (η₀ : S × A → Measure ℝ) (m : ℕ) (sa : S × A) :
    cdpgEval M N π (m + 1) η₀ sa (Set.range (gridNode M.zMin M.zMax N))ᶜ = 0 := by
  rw [cdpgEval_succ, projBellmanOp_apply]
  exact projDistBellmanOp_compl_range_eq_zero M.zMin M.zMax N M.trans M.cost M.gamma π _ sa

theorem cdpgEval_compl_range_eq_zero {η₀ : S × A → Measure ℝ}
    (hη₀ : ∀ sa, η₀ sa (Set.range (gridNode M.zMin M.zMax N))ᶜ = 0) (sa : S × A) :
    cdpgEval M N π k η₀ sa (Set.range (gridNode M.zMin M.zMax N))ᶜ = 0 := by
  cases k with
  | zero => exact hη₀ sa
  | succ m => exact cdpgEval_succ_compl_range_eq_zero M N π η₀ m sa
end EvalDefs

section EvalTheorems
variable {N : ℕ} (hN : 2 ≤ N) (hz : M.zMin < M.zMax) (π : S → PMF A) (k : ℕ)
include hN hz

theorem isProbabilityMeasure_cdpgEval {η₀ : S × A → Measure ℝ}
    (hη₀ : ∀ sa, IsProbabilityMeasure (η₀ sa)) (sa : S × A) :
    IsProbabilityMeasure (cdpgEval M N π k η₀ sa) := by
  induction k generalizing sa with
  | zero => exact hη₀ sa
  | succ k ih =>
    have _ := ih; rw [cdpgEval_succ, projBellmanOp_apply]
    exact isProbabilityMeasure_projDistBellmanOp hN hz M.trans M.cost M.gamma π _ sa

theorem cdpgEval_eq_finiteProbMeasure {η₀ : S × A → Measure ℝ}
    (hη₀_prob : ∀ sa, IsProbabilityMeasure (η₀ sa))
    (hη₀_supp : ∀ sa, η₀ sa (Set.range (gridNode M.zMin M.zMax N))ᶜ = 0) (s : S) (a : A) :
    cdpgEval M N π k η₀ (s, a) =
      finiteProbMeasure (gridNode M.zMin M.zMax N) (cdpgEvalActionProbs M N π k η₀ s a) := by
  have _ := isProbabilityMeasure_cdpgEval M hN hz π k hη₀_prob (s, a)
  have hae : ∀ᵐ x ∂cdpgEval M N π k η₀ (s, a),
      x ∈ Finset.univ.image (gridNode M.zMin M.zMax N) := by
    rw [ae_iff]; convert cdpgEval_compl_range_eq_zero M N π k hη₀_supp (s, a) using 2; ext x; simp
  conv_lhs => rw [Measure.ae_mem_finset_iff.1 hae, Finset.sum_image
    (f := fun x ↦ (cdpgEval M N π k η₀ (s, a)) {x} • Measure.dirac x)
    fun i _ j _ h ↦ (strictMono_gridNode hN hz).injective h]
  rw [finiteProbMeasure_def]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [cdpgEvalActionProbs_apply, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem isWeightVec_cdpgEvalActionProbs {η₀ : S × A → Measure ℝ}
    (hη₀_prob : ∀ sa, IsProbabilityMeasure (η₀ sa))
    (hη₀_supp : ∀ sa, η₀ sa (Set.range (gridNode M.zMin M.zMax N))ᶜ = 0) (s : S) (a : A) :
    IsWeightVec (cdpgEvalActionProbs M N π k η₀ s a) := by
  have _ := isProbabilityMeasure_cdpgEval M hN hz π k hη₀_prob (s, a)
  refine ⟨cdpgEvalActionProbs_nonneg M N π k η₀ s a, ?_⟩
  have h1 := congrArg (· Set.univ) (cdpgEval_eq_finiteProbMeasure M hN hz π k hη₀_prob hη₀_supp s a)
  rw [measure_univ, finiteProbMeasure_apply _ _ MeasurableSet.univ] at h1
  simp only [indicator_univ, Pi.one_apply, mul_one] at h1
  rwa [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ cdpgEvalActionProbs_nonneg M N π k η₀ s a i),
    eq_comm, ENNReal.ofReal_eq_one] at h1

theorem isWeightVec_cdpgEvalStateProbs {p₀ : S → Fin N → ℝ} (hp₀ : ∀ s, IsWeightVec (p₀ s))
    (s : S) : IsWeightVec (cdpgEvalStateProbs M N π k p₀ s) := by
  induction k generalizing s with
  | zero => exact hp₀ s
  | succ k ih =>
    rw [cdpgEvalStateProbs_succ]; refine ⟨fun j ↦ ?_, ?_⟩
    · rw [catBellmanVecOp_apply]; exact Finset.sum_nonneg fun a _ ↦ mul_nonneg
        ENNReal.toReal_nonneg (Finset.sum_nonneg fun s' _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (catProjPushforwardVec_nonneg _ _ _ _ _ (ih s').nonneg j))
    · simp_rw [catBellmanVecOp_apply]; rw [Finset.sum_comm]
      have hswap : ∀ a : A, ∑ j : Fin N, (π s a).toReal * ∑ s' : S, (M.trans s a s').toReal *
          catProjPushforwardVec M.zMin M.zMax N (M.cost s a) M.gamma
            (cdpgEvalStateProbs M N π k p₀ s') j = (π s a).toReal := fun a ↦ by
        rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum,
          sum_catProjPushforwardVec hN hz, (ih _).sum_eq_one, mul_one,
          (M.trans s a).sum_toReal_eq_one, mul_one]
      simp_rw [hswap]; exact (π s).sum_toReal_eq_one

/-- **Geometric Cramér contraction for `cdpgEval` (`algorithm:CDPG`)**. -/
theorem cramerDist_cdpgEval_le {η₀ : S × A → Measure ℝ}
    (hη₀ : ∀ sa, IsProbabilityMeasure (η₀ sa)) (hint : ∀ sa, Integrable (fun x : ℝ ↦
      (cdf (η₀ sa) x - cdf (catActionReturnMeasure M N π sa.1 sa.2) x) ^ 2)) (s : S) (a : A) :
    cramerDist (cdpgEval M N π k η₀ (s, a)) (catActionReturnMeasure M N π s a) ≤
      (Real.sqrt M.gamma) ^ k *
        supCramerDist η₀ (fun sa ↦ catActionReturnMeasure M N π sa.1 sa.2) := by
  have h1 : cdpgEval M N π k η₀ =
      (projDistBellmanOp M.zMin M.zMax N M.trans M.cost M.gamma π)^[k] η₀ := by
    rw [cdpgEval_def, show projBellmanOp M N π =
      projDistBellmanOp M.zMin M.zMax N M.trans M.cost M.gamma π from
      funext fun ν ↦ projBellmanOp_def M N π ν]
  have h2 : (fun sa : S × A ↦ catActionReturnMeasure M N π sa.1 sa.2) =
      projDistReturnLaw M.zMin M.zMax N M.trans M.cost M.gamma π :=
    funext fun sa ↦ catActionReturnMeasure_apply M N π sa.1 sa.2
  rw [catActionReturnMeasure_apply, h1]
  have hint' : ∀ sa, Integrable (fun x : ℝ ↦ (cdf (η₀ sa) x -
      cdf (projDistReturnLaw M.zMin M.zMax N M.trans M.cost M.gamma π sa) x) ^ 2) :=
    fun sa ↦ by simpa only [← h2] using hint sa
  simpa only [← h2] using (cramerDist_le_supCramerDist _
    (projDistReturnLaw M.zMin M.zMax N M.trans M.cost M.gamma π) (s, a)).trans
    (supCramerDist_iterate_projDistBellmanOp_le hN hz M.gamma_nonneg M.gamma_lt_one M.trans M.cost
      π hint' k)

/-- **State-level geometric Cramér contraction for `cdpgEval` (`algorithm:CDPG`)**. -/
theorem cramerDist_cdpgEvalState_le {η₀ : S × A → Measure ℝ}
    (hη₀ : ∀ sa, IsProbabilityMeasure (η₀ sa)) (hint : ∀ sa, Integrable (fun x : ℝ ↦
      (cdf (η₀ sa) x - cdf (catActionReturnMeasure M N π sa.1 sa.2) x) ^ 2)) (s : S) :
    cramerDist (distStateLaw π (cdpgEval M N π k η₀) s) (catStateReturnMeasure M N π s) ≤
      (Real.sqrt M.gamma) ^ k *
        supCramerDist η₀ (fun sa ↦ catActionReturnMeasure M N π sa.1 sa.2) := by
  have _ := fun sa ↦ isProbabilityMeasure_cdpgEval M hN hz π k hη₀ sa
  have hint_k : ∀ a : A, Integrable (fun x : ℝ ↦ (cdf (cdpgEval M N π k η₀ (s, a)) x -
      cdf (catActionReturnMeasure M N π s a) x) ^ 2) := fun a ↦ by
    cases k with
    | zero => exact hint (s, a)
    | succ m =>
      refine integrable_cdf_sub_sq_of_compl_Icc_eq_zero ?_
        (catActionReturnMeasure_compl_Icc_eq_zero M hN hz π s a)
      exact measure_mono_null (t := (Set.range (gridNode M.zMin M.zMax N))ᶜ)
        (fun _ hx ⟨i, hi⟩ ↦ hx (hi ▸ gridNode_mem_Icc hN hz.le i))
        (cdpgEval_succ_compl_range_eq_zero M N π η₀ m (s, a))
  rw [catStateReturnMeasure_apply]; exact cramerDist_distStateLaw_le π (cdpgEval M N π k η₀)
    (fun sa ↦ catActionReturnMeasure M N π sa.1 sa.2) s hint_k
    fun a ↦ cramerDist_cdpgEval_le M hN hz π k hη₀ hint s a

omit M hN hz π k [Fintype S] [Fintype A] in
private lemma pmf_mixture_finiteProbMeasure {ι : Type*} [Fintype ι] (z : Fin N → ℝ) (p : PMF ι)
    {q : ι → Fin N → ℝ} (hq : ∀ r i, 0 ≤ q r i) :
    ∑ r : ι, p r • finiteProbMeasure z (q r) =
      finiteProbMeasure z (fun i ↦ ∑ r : ι, (p r).toReal * q r i) := by
  ext E hE; rw [sum_apply, finiteProbMeasure_apply _ _ hE]
  simp only [smul_apply, smul_eq_mul, finiteProbMeasure_apply _ _ hE, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ∀ r : ι, p r * (ENNReal.ofReal (q r i) * E.indicator 1 (z i)) =
      ENNReal.ofReal ((p r).toReal * q r i) * E.indicator 1 (z i) := fun r ↦ by
    conv_lhs => rw [← ENNReal.ofReal_toReal (p.apply_ne_top r), ← mul_assoc,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  simp_rw [h1]; rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun r _ ↦
    mul_nonneg ENNReal.toReal_nonneg (hq r i)]

/-- Equivalence between `distStateLaw π (cdpgEval M N π k η₀)` and
`finiteProbMeasure gridNode (cdpgEvalStateProbs M N π k p₀)` under consistent initialization. -/
theorem cdpgEvalStateProbs_eq_distStateLaw_cdpgEval {η₀ : S × A → Measure ℝ}
    {q₀ : S → A → Fin N → ℝ} {p₀ : S → Fin N → ℝ} (hq₀ : ∀ s a i, 0 ≤ q₀ s a i)
    (hη₀ : ∀ s a, η₀ (s, a) = finiteProbMeasure (gridNode M.zMin M.zMax N) (q₀ s a))
    (hp₀ : ∀ s i, p₀ s i = ∑ a : A, (π s a).toReal * q₀ s a i) (s : S) :
    distStateLaw π (cdpgEval M N π k η₀) s =
      finiteProbMeasure (gridNode M.zMin M.zMax N) (cdpgEvalStateProbs M N π k p₀ s) := by
  let z := gridNode M.zMin M.zMax N
  have hfull : ∀ m : ℕ, (∀ s' i, 0 ≤ cdpgEvalStateProbs M N π m p₀ s' i) ∧
      (∀ s', distStateLaw π (cdpgEval M N π m η₀) s' =
        finiteProbMeasure z (cdpgEvalStateProbs M N π m p₀ s')) := by
    intro m; induction m with
    | zero =>
      refine ⟨fun s' i ↦ ?_, fun s' ↦ ?_⟩
      · rw [cdpgEvalStateProbs_zero, hp₀]; exact Finset.sum_nonneg fun a _ ↦
          mul_nonneg ENNReal.toReal_nonneg (hq₀ s' a i)
      · rw [distStateLaw_apply, cdpgEval_zero, cdpgEvalStateProbs_zero]; simp_rw [hη₀]
        rw [pmf_mixture_finiteProbMeasure z (π s') (hq₀ s')]; congr 1; funext i; exact
          (hp₀ s' i).symm
    | succ m ih =>
      have hnn : ∀ s' i, 0 ≤ cdpgEvalStateProbs M N π (m + 1) p₀ s' i := fun s' i ↦ by
        rw [cdpgEvalStateProbs_succ, catBellmanVecOp_apply]; exact Finset.sum_nonneg fun a _ ↦
          mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun s'' _ ↦ mul_nonneg
            ENNReal.toReal_nonneg (catProjPushforwardVec_nonneg _ _ _ _ _ (ih.1 s'') i))
      refine ⟨hnn, fun s' ↦ ?_⟩
      have hstep : ∀ s₁ a₁, cdpgEval M N π (m + 1) η₀ (s₁, a₁) = finiteProbMeasure z
          (fun j ↦ ∑ s'' : S, (M.trans s₁ a₁ s'').toReal * catProjPushforwardVec M.zMin M.zMax N
            (M.cost s₁ a₁) M.gamma (cdpgEvalStateProbs M N π m p₀ s'') j) := fun s₁ a₁ ↦ by
        rw [cdpgEval_succ, projBellmanOp_apply, projDistBellmanOp_apply,
          distBellmanOp_eq_sum_map_distStateLaw]; simp_rw [ih.2]
        have _ : ∀ s'' : S, IsFiniteMeasure ((finiteProbMeasure z
            (cdpgEvalStateProbs M N π m p₀ s'')).map fun y : ℝ ↦ M.cost s₁ a₁ + M.gamma * y) :=
          fun _ ↦ (Measure.isFiniteMeasure_map_iff (by fun_prop : Continuous _).aemeasurable).2
            inferInstance
        rw [gridProjMeasure_pmf_sum_smul hN hz (M.trans s₁ a₁)]
        have hterm : ∀ s'' : S, gridProjMeasure M.zMin M.zMax N ((finiteProbMeasure z
            (cdpgEvalStateProbs M N π m p₀ s'')).map fun y : ℝ ↦ M.cost s₁ a₁ + M.gamma * y) =
            finiteProbMeasure z (catProjPushforwardVec M.zMin M.zMax N (M.cost s₁ a₁) M.gamma
              (cdpgEvalStateProbs M N π m p₀ s'')) := fun s'' ↦ by
          rw [← catProj_apply, show (fun y : ℝ ↦ M.cost s₁ a₁ + M.gamma * y) =
            affineBootstrap (M.cost s₁ a₁) M.gamma from
              funext fun y ↦ (affineBootstrap_apply (M.cost s₁ a₁) M.gamma y).symm,
            ← affinePushforward_def]; exact catProj_affinePushforward_finiteProbMeasure M hN hz _ _
              (ih.1 s'')
        simp_rw [hterm]; exact pmf_mixture_finiteProbMeasure z (M.trans s₁ a₁) fun s'' j ↦
          catProjPushforwardVec_nonneg _ _ _ _ _ (ih.1 s'') j
      rw [distStateLaw_apply]; simp_rw [hstep]
      rw [pmf_mixture_finiteProbMeasure z (π s') fun a j ↦ Finset.sum_nonneg fun s'' _ ↦
        mul_nonneg ENNReal.toReal_nonneg (catProjPushforwardVec_nonneg _ _ _ _ _ (ih.1 s'') j)]
      congr 1; funext j; rw [cdpgEvalStateProbs_succ, catBellmanVecOp_apply]
  exact (hfull k).2 s
end EvalTheorems
end EvalAndContraction

section GradAndUpdates
variable {Θ : Type v} {S A : Type u} [Fintype S] [Fintype A]
section GradDefs
variable [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (M : FiniteMDP S A) (N : ℕ)
variable (π : ParamPolicy Θ S A) (dπ : S → A → Θ →L[ℝ] ℝ) (k : ℕ)
variable (η₀ : S × A → Measure ℝ) (θ₀ : Θ)

/-- Empirical categorical state policy-gradient vector (`algorithm:CDPG`). -/
def cdpgStateGradVec (v : Θ) (s : S) : Fin N → ℝ :=
  fun i ↦ ∑ a : A, dπ s a v * cdpgEvalActionProbs M N (π.policy θ₀) k η₀ s a i
lemma cdpgStateGradVec_def (v : Θ) (s : S) : cdpgStateGradVec M N π dπ k η₀ θ₀ v s =
    fun i ↦ ∑ a : A, dπ s a v * cdpgEvalActionProbs M N (π.policy θ₀) k η₀ s a i := by rfl
@[simp, grind =] lemma cdpgStateGradVec_apply (v : Θ) (s : S) (i : Fin N) :
    cdpgStateGradVec M N π dπ k η₀ θ₀ v s i =
      ∑ a : A, dπ s a v * cdpgEvalActionProbs M N (π.policy θ₀) k η₀ s a i := by rfl

/-- Continuous linear map form of `cdpgStateGradVec`. -/
def cdpgStateGradCLM (s : S) (i : Fin N) : Θ →L[ℝ] ℝ :=
  ∑ a : A, cdpgEvalActionProbs M N (π.policy θ₀) k η₀ s a i • dπ s a
@[simp] lemma cdpgStateGradCLM_apply (s : S) (i : Fin N) (v : Θ) :
    cdpgStateGradCLM M N π dπ k η₀ θ₀ s i v = cdpgStateGradVec M N π dπ k η₀ θ₀ v s i := by
  simp only [cdpgStateGradCLM, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    cdpgStateGradVec_apply, mul_comm]

private def catProjChainCLM (zMin zMax : ℝ) (N : ℕ) (c : ℕ → ℝ) (γ : ℝ) :
    ℕ → (Fin N → Θ →L[ℝ] ℝ) → (Fin N → Θ →L[ℝ] ℝ)
  | 0, U => U
  | t + 1, U => fun j ↦ ∑ i : Fin N, gridProjPointWeight zMin zMax N (c 0 + γ *
      gridNode zMin zMax N i) j • catProjChainCLM zMin zMax N (fun m ↦ c (m + 1)) γ t U i
private lemma catProjChainCLM_apply (zMin zMax : ℝ) (N : ℕ) (c : ℕ → ℝ) (γ : ℝ) (t : ℕ)
    (U : Fin N → Θ →L[ℝ] ℝ) (j : Fin N) (v : Θ) : catProjChainCLM zMin zMax N c γ t U j v =
      catProjChainVec zMin zMax N c γ t (fun i ↦ U i v) j := by
  induction t generalizing c j with
  | zero => simp [catProjChainCLM]
  | succ t ih =>
    simp only [catProjChainCLM, catProjChainVec_succ, catProjPushforwardVec_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ih, mul_comm]

/-- Trajectory-truncated CDPG policy gradient vector (`algorithm:CDPG`, `root.tex:498, 521–528`). -/
def cdpgGradTrunc (v : Θ) (ω : ℕ → S × A) (H : ℕ) : Fin N → ℝ :=
  cdpgStateGradVec M N π dπ k η₀ θ₀ v (ω 0).1 + ∑ t ∈ Finset.Ico 1 (H + 1),
    catProjChainVec M.zMin M.zMax N (fun m ↦ M.cost (ω m).1 (ω m).2) M.gamma t
      (cdpgStateGradVec M N π dπ k η₀ θ₀ v (ω t).1)

theorem cdpgGradTrunc_eq_sum_range (v : Θ) (ω : ℕ → S × A) (H : ℕ) :
    cdpgGradTrunc M N π dπ k η₀ θ₀ v ω H = ∑ t ∈ Finset.range (H + 1),
      catProjChainVec M.zMin M.zMax N (fun m ↦ M.cost (ω m).1 (ω m).2) M.gamma t
        (cdpgStateGradVec M N π dπ k η₀ θ₀ v (ω t).1) := by
  rw [cdpgGradTrunc, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ H),
    catProjChainVec_zero]

/-- Continuous linear map form of `cdpgGradTrunc`. -/
def cdpgGradTruncCLM (ω : ℕ → S × A) (H : ℕ) (i : Fin N) : Θ →L[ℝ] ℝ :=
  cdpgStateGradCLM M N π dπ k η₀ θ₀ (ω 0).1 i + ∑ t ∈ Finset.Ico 1 (H + 1),
    catProjChainCLM M.zMin M.zMax N (fun m ↦ M.cost (ω m).1 (ω m).2) M.gamma t
      (cdpgStateGradCLM M N π dπ k η₀ θ₀ (ω t).1) i
@[simp] lemma cdpgGradTruncCLM_apply (ω : ℕ → S × A) (H : ℕ) (i : Fin N) (v : Θ) :
    cdpgGradTruncCLM M N π dπ k η₀ θ₀ ω H i v = cdpgGradTrunc M N π dπ k η₀ θ₀ v ω H i := by
  simp only [cdpgGradTruncCLM, cdpgGradTrunc, Pi.add_apply, add_apply,
    FunLike.coe_sum, Finset.sum_apply, cdpgStateGradCLM_apply, catProjChainCLM_apply]

/-- Plugging `cdpgGradTruncCLM` into the categorical CVaR gradient formula `eq:CVaR_Grad`. -/
def cdpgCVaRGradCLM (s₀ : S) (α : ℝ) (ω : ℕ → S × A) (H : ℕ) : Θ →L[ℝ] ℝ :=
  let p : Fin N → ℝ := fun i ↦
    ∑ a : A, π.prob θ₀ s₀ a * cdpgEvalActionProbs M N (π.policy θ₀) k η₀ s₀ a i
  let q := finVaR p (1 - α) (gridNode M.zMin M.zMax N)
  α⁻¹ • ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ q < gridNode M.zMin M.zMax N i),
    (gridNode M.zMin M.zMax N i - q) • cdpgGradTruncCLM M N π dπ k η₀ θ₀ ω H i

@[simp, grind =] lemma cdpgCVaRGradCLM_apply (s₀ : S) (α : ℝ) (ω : ℕ → S × A) (H : ℕ) (v : Θ) :
    cdpgCVaRGradCLM M N π dπ k η₀ θ₀ s₀ α ω H v =
      let p : Fin N → ℝ := fun i ↦
        ∑ a : A, π.prob θ₀ s₀ a * cdpgEvalActionProbs M N (π.policy θ₀) k η₀ s₀ a i
      let q := finVaR p (1 - α) (gridNode M.zMin M.zMax N)
      α⁻¹ * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ q < gridNode M.zMin M.zMax N i),
        (gridNode M.zMin M.zMax N i - q) * cdpgGradTrunc M N π dπ k η₀ θ₀ v ω H i := by
  simp only [cdpgCVaRGradCLM, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
    cdpgGradTruncCLM_apply]
end GradDefs

/-- Parameter-space CVaR policy gradient estimator via Riesz representation on `Θ`. -/
def cdpgCVaRGradVec [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (M : FiniteMDP S A) (N : ℕ) (π : ParamPolicy Θ S A) (dπ : S → A → Θ →L[ℝ] ℝ) (k : ℕ)
    (η₀ : S × A → Measure ℝ) (θ₀ : Θ) (s₀ : S) (α : ℝ) (ω : ℕ → S × A) (H : ℕ) : Θ :=
  (InnerProductSpace.toDual ℝ Θ).symm (cdpgCVaRGradCLM M N π dπ k η₀ θ₀ s₀ α ω H)
lemma inner_cdpgCVaRGradVec_eq [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (M : FiniteMDP S A) (N : ℕ) (π : ParamPolicy Θ S A) (dπ : S → A → Θ →L[ℝ] ℝ) (k : ℕ)
    (η₀ : S × A → Measure ℝ) (θ₀ : Θ) (s₀ : S) (α : ℝ) (ω : ℕ → S × A) (H : ℕ) (v : Θ) :
    ⟪cdpgCVaRGradVec M N π dπ k η₀ θ₀ s₀ α ω H, v⟫_ℝ =
      cdpgCVaRGradCLM M N π dπ k η₀ θ₀ s₀ α ω H v := by
  rw [cdpgCVaRGradVec]; exact InnerProductSpace.toDual_symm_apply

section Updates
variable {Θ' : Type*} [Sub Θ'] [SMul ℝ Θ']
/-- Single CDPG gradient descent update `θ ↦ θ - δ • gradRisk θ` (`algorithm:CDPG`). -/
def cdpgStep (δ : ℝ) (gradRisk : Θ' → Θ') (θ : Θ') : Θ' := θ - δ • gradRisk θ
@[simp, grind =] lemma cdpgStep_apply (δ : ℝ) (gradRisk : Θ' → Θ') (θ : Θ') :
    cdpgStep δ gradRisk θ = θ - δ • gradRisk θ := by rfl
/-- `t`-step unrolled CDPG parameter sequence (`algorithm:CDPG`). -/
def cdpgIter (δ : ℝ) (gradRisk : Θ' → Θ') (θ₁ : Θ') : ℕ → Θ'
  | 0 => θ₁ | t + 1 => cdpgStep δ gradRisk (cdpgIter δ gradRisk θ₁ t)
@[simp] lemma cdpgIter_zero (δ : ℝ) (gradRisk : Θ' → Θ') (θ₁ : Θ') :
    cdpgIter δ gradRisk θ₁ 0 = θ₁ := by rfl
@[simp] lemma cdpgIter_succ (δ : ℝ) (gradRisk : Θ' → Θ') (θ₁ : Θ') (t : ℕ) :
    cdpgIter δ gradRisk θ₁ (t + 1) = cdpgStep δ gradRisk (cdpgIter δ gradRisk θ₁ t) := by rfl
end Updates

section StoppingLoop
variable {Θ' : Type*} [NormedAddCommGroup Θ'] [NormedSpace ℝ Θ']
/-- Stopping-criterion CDPG loop (`algorithm:CDPG`): stops when `‖gradRisk θ‖ < ε`. -/
def cdpgRun (δ ε : ℝ) (gradRisk : Θ' → Θ') : ℕ → Θ' → Θ'
  | 0, θ => θ
  | T + 1, θ => if ‖gradRisk θ‖ < ε then θ else cdpgRun δ ε gradRisk T (cdpgStep δ gradRisk θ)
@[simp] lemma cdpgRun_zero (δ ε : ℝ) (gradRisk : Θ' → Θ') (θ : Θ') :
    cdpgRun δ ε gradRisk 0 θ = θ := by rfl
lemma cdpgRun_succ (δ ε : ℝ) (gradRisk : Θ' → Θ') (T : ℕ) (θ : Θ') :
    cdpgRun δ ε gradRisk (T + 1) θ =
      if ‖gradRisk θ‖ < ε then θ else cdpgRun δ ε gradRisk T (cdpgStep δ gradRisk θ) := by rfl
/-- Stationarity invariance of `cdpgIter`: if `gradRisk θ₁ = 0`, every iterate stays at `θ₁`. -/
theorem cdpgIter_eq_self_of_grad_eq_zero (δ : ℝ) {gradRisk : Θ' → Θ'} {θ₁ : Θ'}
    (h0 : gradRisk θ₁ = 0) (t : ℕ) : cdpgIter δ gradRisk θ₁ t = θ₁ := by
  induction t with | zero => rfl | succ t ih => simp [ih, h0]
end StoppingLoop
end GradAndUpdates
end AlgorithmCDPG

/-! ### 4. Non-Degenerate Concrete Witness on `twoStateMDP` -/

section ConcreteWitness
private lemma twoStateMDP_trans_eq (s a : Bool) : twoStateMDP.trans s a = if a then
    PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
      simp [ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)])
  else PMF.pure false := twoStateMDP_trans s a
private lemma twoStateMDP_cost_eq (s a : Bool) :
    twoStateMDP.cost s a = if s then (30 : ℝ) else if a then (20 : ℝ) else (10 : ℝ) :=
  twoStateMDP_cost s a
private lemma twoStateSoftmaxPolicy_eq : twoStateSoftmaxPolicy = linearSoftmaxPolicy 1
    (fun (s a : Bool) ↦ WithLp.toLp 2 ![if s then (1 : ℝ) else 0, if a then (1 : ℝ) else 0]) :=
  twoStateSoftmaxPolicy_def
private lemma twoStateMDP_prob_zero (s a : Bool) : twoStateSoftmaxPolicy.prob 0 s a = 1 / 2 := by
  rw [twoStateSoftmaxPolicy_eq, linearSoftmaxPolicy_prob, gibbsWeight_def]; simp [Real.exp_zero]

/-- Explicit derivative `∇_θ π_θ(a ∣ s)` of `twoStateSoftmaxPolicy` at `θ₀ = 0`. -/
def twoStateDpi (s a : Bool) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  innerSL ℝ (((1 / 2 : ℝ) / 1) • (WithLp.toLp 2
    ![if s then (1 : ℝ) else 0, if a then (1 : ℝ) else 0] - ∑ b : Bool, (1 / 2 : ℝ) •
      WithLp.toLp 2 ![if s then (1 : ℝ) else 0, if b then (1 : ℝ) else 0]))
@[simp] lemma twoStateDpi_apply (s a : Bool) (v : EuclideanSpace ℝ (Fin 2)) :
    twoStateDpi s a v = (if a then (1 / 4 : ℝ) else -(1 / 4 : ℝ)) * v.ofLp 1 := by
  rw [twoStateDpi, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, PiLp.smul_apply, PiLp.sub_apply,
    Fintype.sum_bool, smul_eq_mul]; cases a <;> cases s <;> norm_num <;> ring

private lemma hasFDerivAt_twoStateSoftmax (s a : Bool) :
    HasFDerivAt (fun θ ↦ twoStateSoftmaxPolicy.prob θ s a) (twoStateDpi s a) 0 := by
  have h := hasFDerivAt_linearSoftmaxPolicy_prob (one_ne_zero : (1 : ℝ) ≠ 0)
    (fun s' a' ↦ WithLp.toLp 2 ![if s' then (1 : ℝ) else 0, if a' then (1 : ℝ) else 0]) 0 s a
  simpa only [twoStateDpi, ← twoStateSoftmaxPolicy_eq, twoStateMDP_prob_zero] using h
private lemma gridSpacing_20_60_3 : gridSpacing 20 60 3 = 20 := by rw [gridSpacing_def]; norm_num
private lemma gridNode_20_60_3 (i : Fin 3) : gridNode 20 60 3 i = ![20, 40, 60] i := by
  fin_cases i <;> simp [gridNode_apply, gridSpacing_20_60_3] <;> norm_num

private lemma twoStateMDP_bellman_unique {u : Bool → Fin 3 → ℝ}
    (hu_sum : ∀ b, ∑ j : Fin 3, u b j = 0) (hu_fix : ∀ b, u b = (0 : Fin 3 → ℝ) +
      catBellmanVecOp twoStateMDP 3 (twoStateSoftmaxPolicy.policy 0) u b) (b : Bool) : u b = 0 := by
  have hz : twoStateMDP.zMin < twoStateMDP.zMax := by
    rw [twoStateMDP_zMin, twoStateMDP_zMax]; norm_num
  have hcram := cramerSupNorm_fixed_sub_le twoStateMDP (by decide : 2 ≤ 3) hz
    (twoStateSoftmaxPolicy.policy 0) hu_sum hu_fix
  have hzero : cramerSupNorm 3 (fun _ : Bool ↦ (0 : Fin 3 → ℝ)) = 0 :=
    le_antisymm (cramerSupNorm_le fun _ ↦ by simp) (cramerSupNorm_nonneg _ _)
  rw [hzero, mul_zero] at hcram
  have h0 : cramerSupNorm 3 u = 0 := le_antisymm hcram (cramerSupNorm_nonneg _ _)
  ext i; exact abs_nonpos_iff.mp ((abs_le_two_mul_norm_catPartialSumVec (hu_sum b) i).trans_eq
    (by rw [le_antisymm ((norm_catPartialSumVec_le_cramerSupNorm 3 u b).trans_eq h0)
      (norm_nonneg _), mul_zero]))

private lemma twoStateMDP_catStateProbs_zero (s : Bool) :
    catStateProbs twoStateMDP 3 (twoStateSoftmaxPolicy.policy 0) s =
      if s then ![0, 9 / 16, 7 / 16] else ![3 / 8, 9 / 16, 1 / 16] := by
  have hN : 2 ≤ 3 := by decide
  have hz : twoStateMDP.zMin < twoStateMDP.zMax := by
    rw [twoStateMDP_zMin, twoStateMDP_zMax]; norm_num
  let w : Bool → Fin 3 → ℝ := fun b ↦ if b then ![0, 9 / 16, 7 / 16] else ![3 / 8, 9 / 16, 1 / 16]
  have hfix : ∀ b, w b = catBellmanVecOp twoStateMDP 3 (twoStateSoftmaxPolicy.policy 0) w b :=
    fun b ↦ by
      ext j; rw [catBellmanVecOp_apply]; simp_rw [← ParamPolicy.prob_apply, twoStateMDP_prob_zero,
        catProjPushforwardVec_apply, twoStateMDP_zMin, twoStateMDP_zMax, twoStateMDP_gamma,
        twoStateMDP_trans_eq, twoStateMDP_cost_eq]
      cases b <;> fin_cases j <;> simp [w, Fin.sum_univ_three, PMF.pure_apply, PMF.ofFintype_apply,
        gridProjPointWeight_apply, gridSpacing_20_60_3] <;> norm_num
  refine sub_eq_zero.mp (twoStateMDP_bellman_unique
    (u := fun b ↦ catStateProbs twoStateMDP 3 (twoStateSoftmaxPolicy.policy 0) b - w b)
    (fun b ↦ by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib,
        (isWeightVec_catStateProbs twoStateMDP hN hz _ b).sum_eq_one]
      cases b <;> simp [w, Fin.sum_univ_three] <;> norm_num)
    (fun b ↦ by
      ext j; rw [Pi.add_apply, Pi.zero_apply, zero_add, catBellmanVecOp_sub]
      have h1 := congrFun (catStateProbs_eq_catBellmanVecOp twoStateMDP hN hz
        (twoStateSoftmaxPolicy.policy 0) b) j
      have h2 := congrFun (hfix b) j; simp only [Pi.sub_apply] at h1 ⊢; linarith) s)

private lemma twoStateMDP_catStateProbsGrad_zero_val (v : EuclideanSpace ℝ (Fin 2)) (s : Bool) :
    (fun i ↦ catStateProbsGrad twoStateMDP 3 twoStateSoftmaxPolicy twoStateDpi 0 s i v) =
      (v.ofLp 1) • if s then ![0, -(3 / 16), 3 / 16] else ![-(1 / 4), 3 / 16, 1 / 16] := by
  have hN : 2 ≤ 3 := by decide
  have hz : twoStateMDP.zMin < twoStateMDP.zMax := by
    rw [twoStateMDP_zMin, twoStateMDP_zMax]; norm_num
  let W : Bool → Fin 3 → ℝ := fun b ↦
    (v.ofLp 1) • if b then ![0, -(3 / 16), 3 / 16] else ![-(1 / 4), 3 / 16, 1 / 16]
  have hW_fix : ∀ b, W b = catStateGradVec twoStateMDP 3 twoStateSoftmaxPolicy twoStateDpi 0 v b +
      catBellmanVecOp twoStateMDP 3 (twoStateSoftmaxPolicy.policy 0) W b := fun b ↦ by
    ext j; rw [Pi.add_apply, catStateGradVec_apply, catBellmanVecOp_apply]
    simp_rw [catActionProbs_eq_sum_catProjPushforwardVec twoStateMDP hN hz, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, twoStateMDP_catStateProbs_zero, twoStateDpi_apply,
      ← ParamPolicy.prob_apply, twoStateMDP_prob_zero, catProjPushforwardVec_apply,
      twoStateMDP_zMin, twoStateMDP_zMax, twoStateMDP_gamma, twoStateMDP_trans_eq,
      twoStateMDP_cost_eq]
    cases b <;> fin_cases j <;> simp [W, Fin.sum_univ_three, PMF.pure_apply, PMF.ofFintype_apply,
      gridProjPointWeight_apply, gridSpacing_20_60_3] <;> norm_num <;> ring
  let U b j := catStateProbsGrad twoStateMDP 3 twoStateSoftmaxPolicy twoStateDpi 0 b j v
  refine sub_eq_zero.mp (twoStateMDP_bellman_unique (u := fun b ↦ U b - W b)
    (fun b ↦ by
      simp only [U, Pi.sub_apply, Finset.sum_sub_distrib,
        sum_catStateProbsGrad_eq_zero twoStateMDP hN hz hasFDerivAt_twoStateSoftmax b v, zero_sub]
      cases b <;> simp [W, Fin.sum_univ_three]; ring)
    (fun b ↦ by
      ext j; rw [Pi.add_apply, Pi.zero_apply, zero_add, catBellmanVecOp_sub]
      have h1 := catStateProbsGrad_bellman_eq twoStateMDP hN hz hasFDerivAt_twoStateSoftmax b j v
      have h2 := congrFun (hW_fix b) j; simp only [U, Pi.sub_apply, Pi.add_apply] at h1 h2 ⊢
      linarith) s)

private lemma finVaR_twoState_40 {p : Fin 3 → ℝ} (hp : IsProbDist p) (hlt : p 0 < 3 / 4)
    (hle : 3 / 4 ≤ p 0 + p 1) :
    finVaR p (1 - 1 / 4) (gridNode twoStateMDP.zMin twoStateMDP.zMax 3) = 40 := by
  let z := gridNode twoStateMDP.zMin twoStateMDP.zMax 3
  have hgn (i : Fin 3) : z i = ![20, 40, 60] i := by
    dsimp only [z]; rw [twoStateMDP_zMin, twoStateMDP_zMax, gridNode_20_60_3]
  have hcdf40 : finCdf p z 40 = p 0 + p 1 := by
    rw [finCdf_apply, Fin.sum_univ_three]; simp only [Set.indicator_apply, Set.mem_ofPred_eq, hgn]
    norm_num
  have hset : {η : ℝ | (1 - (1 / 4 : ℝ)) ≤ finCdf p z η} = Set.Ici 40 := by
    ext η; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    refine ⟨fun hη ↦ ?_, fun hη ↦ le_trans (by norm_num; linarith)
      (hcdf40 ▸ finCdf_mono hp.nonneg z hη)⟩
    by_contra h40; push Not at h40
    have hle_cdf : finCdf p z η ≤ p 0 + 0 + 0 := by
      rw [finCdf_apply, Fin.sum_univ_three]; refine add_le_add (add_le_add ?_ ?_) ?_
      · by_cases h20 : (20 : ℝ) ≤ η <;> simp [Set.indicator_apply, Set.mem_ofPred_eq, hgn, h20,
          hp.nonneg 0]
      · simp [Set.mem_ofPred_eq, hgn, show ¬ (40 : ℝ) ≤ η by linarith]
      · simp [Set.mem_ofPred_eq, hgn, show ¬ (60 : ℝ) ≤ η by linarith]
    linarith
  rw [finVaR_def, hset, csInf_Ici]

/-- **Non-degenerate witness (`theorem:CatPolicyGrad`, `remark:CatPolicyGradComputation`,
`algorithm:CDPG`)** on `twoStateMDP`, `twoStateSoftmaxPolicy`, `N = 3`, `θ₀ = 0`, `s₀ = false`,
`α = 1 / 4`. -/
theorem twoStateMDP_catPolicyGrad_witness :
    (∀ i : Fin 3, HasFDerivAt (fun θ ↦ catStateProbs twoStateMDP 3 (twoStateSoftmaxPolicy.policy θ)
        false i) (catStateProbsGrad twoStateMDP 3 twoStateSoftmaxPolicy twoStateDpi 0 false i) 0) ∧
    HasMeasureGrad
      (fun θ ↦ catStateReturnMeasure twoStateMDP 3 (twoStateSoftmaxPolicy.policy θ) false)
      (fun v ↦ catStateReturnSignedGrad twoStateMDP 3 twoStateSoftmaxPolicy twoStateDpi 0 v false)
      0 ∧
    (∀ k : ℕ, cramerDist (cdpgEval twoStateMDP 3 (twoStateSoftmaxPolicy.policy 0) k
        (fun _ ↦ Measure.dirac 20) (false, true))
        (catActionReturnMeasure twoStateMDP 3 (twoStateSoftmaxPolicy.policy 0) false true) ≤
      (Real.sqrt (1 / 2)) ^ k * supCramerDist (fun _ : Bool × Bool ↦ Measure.dirac 20)
        (fun sa ↦ catActionReturnMeasure twoStateMDP 3 (twoStateSoftmaxPolicy.policy 0) sa.1
          sa.2)) ∧
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, HasFDerivAt (fun θ ↦ upperTailCVaR
        (catStateReturnMeasure twoStateMDP 3 (twoStateSoftmaxPolicy.policy θ) false) (1 / 4))
        D 0 ∧ D (WithLp.toLp 2 ![0, 1]) = 5 := by
  have hN : 2 ≤ 3 := by decide
  have hz : twoStateMDP.zMin < twoStateMDP.zMax := by
    rw [twoStateMDP_zMin, twoStateMDP_zMax]; norm_num
  have hα : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hprob θ := isProbDist_catStateProbs twoStateMDP hN hz (twoStateSoftmaxPolicy.policy θ) false
  have hvar0 : finVaR (catStateProbs twoStateMDP 3 (twoStateSoftmaxPolicy.policy 0) false)
      (1 - 1 / 4) (gridNode twoStateMDP.zMin twoStateMDP.zMax 3) = 40 :=
    finVaR_twoState_40 (hprob 0) (by rw [twoStateMDP_catStateProbs_zero]; norm_num)
      (by rw [twoStateMDP_catStateProbs_zero]; norm_num)
  have hq_const : ∀ᶠ θ in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      valueAtRisk (catStateReturnMeasure twoStateMDP 3 (twoStateSoftmaxPolicy.policy θ) false)
        (1 - 1 / 4) =
      valueAtRisk (catStateReturnMeasure twoStateMDP 3 (twoStateSoftmaxPolicy.policy 0) false)
        (1 - 1 / 4) := by
    have ht0 := catStateProbs_tendsto_nhds twoStateMDP hN hz hasFDerivAt_twoStateSoftmax false 0
    have ht1 := catStateProbs_tendsto_nhds twoStateMDP hN hz hasFDerivAt_twoStateSoftmax false 1
    filter_upwards
      [ht0.eventually (Iio_mem_nhds (a := 3 / 4)
        (by rw [twoStateMDP_catStateProbs_zero]; norm_num)),
       (ht0.add ht1).eventually (Ioi_mem_nhds (a := 3 / 4)
         (by rw [twoStateMDP_catStateProbs_zero]; norm_num))] with θ h0 h01
    rw [← finVaR_catStateProbs_eq_valueAtRisk twoStateMDP hN hz _ false hα,
      ← finVaR_catStateProbs_eq_valueAtRisk twoStateMDP hN hz _ false hα,
      finVaR_twoState_40 (hprob θ) h0 h01.le, hvar0]
  refine ⟨fun i ↦ hasFDerivAt_catStateProbs twoStateMDP hN hz hasFDerivAt_twoStateSoftmax false i,
    hasMeasureGrad_catStateReturnMeasure twoStateMDP hN hz hasFDerivAt_twoStateSoftmax false,
    fun k ↦ ?_, _, hasFDerivAt_catState_upperTailCVaR twoStateMDP hN hz
      hasFDerivAt_twoStateSoftmax false hα hq_const, ?_⟩
  · have hint : ∀ sa : Bool × Bool, Integrable (fun x : ℝ ↦ (cdf (Measure.dirac (20 : ℝ)) x -
        cdf (catActionReturnMeasure twoStateMDP 3 (twoStateSoftmaxPolicy.policy 0) sa.1 sa.2) x) ^
        2) := fun sa ↦ integrable_cdf_sub_sq_of_compl_Icc_eq_zero (a := 20) (b := 60)
          (by norm_num) (by simpa [twoStateMDP_zMin, twoStateMDP_zMax] using
            (catActionReturnMeasure_compl_Icc_eq_zero twoStateMDP hN hz
              (twoStateSoftmaxPolicy.policy 0) sa.1 sa.2))
    simpa [twoStateMDP_gamma] using cramerDist_cdpgEval_le twoStateMDP hN hz
      (twoStateSoftmaxPolicy.policy 0) k (fun _ ↦ inferInstance) hint false true
  · rw [← finVaR_catStateProbs_eq_valueAtRisk twoStateMDP hN hz _ false hα, hvar0]
    have hgn (i : Fin 3) : gridNode twoStateMDP.zMin twoStateMDP.zMax 3 i = ![20, 40, 60] i := by
      rw [twoStateMDP_zMin, twoStateMDP_zMax, gridNode_20_60_3]
    have hfilt : Finset.univ.filter (fun i : Fin 3 ↦ (40 : ℝ) <
        gridNode twoStateMDP.zMin twoStateMDP.zMax 3 i) = {2} := by
      ext i; rw [Finset.mem_filter, Finset.mem_singleton]; fin_cases i <;> rw [hgn] <;> norm_num
    rw [hfilt, Finset.sum_singleton, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hgn 2]
    have hgrad2 :=
      congrFun (twoStateMDP_catStateProbsGrad_zero_val (WithLp.toLp 2 ![0, 1]) false) 2
    dsimp only [Pi.smul_apply, smul_eq_mul] at hgrad2
    rw [show catStateProbsGrad twoStateMDP 3 twoStateSoftmaxPolicy twoStateDpi 0 false 2
        (WithLp.toLp 2 ![0, 1]) = 1 / 16 by simpa using hgrad2]
    norm_num
end ConcreteWitness
end Papers.arxiv_2405_14749
end
