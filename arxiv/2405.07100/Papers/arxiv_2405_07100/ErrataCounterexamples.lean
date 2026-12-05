module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basil M. Idrees, Shivangi Dubey Sharma,
   Ketan Rajawat, "Analysis of Decentralized Stochastic Successive Convex Approximation for
   composite non-convex problems", arXiv:2405.07100 (v4), https://arxiv.org/abs/2405.07100.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07100.Tracking

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Errata Counterexamples for Decentralized Momentum Stochastic SCA

Concrete counterexamples on genuine `DMsscaMethod`, `IsCommunicationNetwork`, and
`IsIndependentSampleOracle` instances satisfying all standing assumptions: open `{g < 0}` vs.
closed `{g ≤ 0}`, Assumption `A4` equality / unsquared vs. squared MSS, `lamWMax` vs. `rhoW`,
Lemma 1(b) missing `1 / n` factor, initial tracking `1 / b₀²` and `‖∇u(x¹)‖²`, surrogate
threshold `1 / n` vs. `1 / √n`, surrogate smoothness `LHat` vs. `L`, and steady-state `O(α⁴, α⁶)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_07100

section Helpers

private lemma infinitePi_isIndependentSampleOracle (n b₀ : ℕ) (μ₀ : Measure ℝ)
    [IsProbabilityMeasure μ₀] :
    IsIndependentSampleOracle (Measure.infinitePi fun _ : SampleIndex b₀ n ↦ μ₀) (fun _ ↦ μ₀)
      (fun i r ω ↦ ω (Sum.inl (i, r))) (fun k i ω ↦ ω (Sum.inr (k, i))) := by
  let Ω := SampleIndex b₀ n → ℝ; let P : Measure Ω := Measure.infinitePi fun _ ↦ μ₀
  let ξInit : Fin n → Fin b₀ → Ω → ℝ := fun i r ω ↦ ω (Sum.inl (i, r))
  let ξStep : ℕ → Fin n → Ω → ℝ := fun k i ω ↦ ω (Sum.inr (k, i))
  refine ⟨?_, fun _ _ ↦ measurable_pi_apply _, fun _ _ ↦ measurable_pi_apply _,
    fun i r ↦ (measurePreserving_eval_infinitePi _ (Sum.inl (i, r))).map_eq,
    fun k i ↦ (measurePreserving_eval_infinitePi _ (Sum.inr (k, i))).map_eq⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map fun idx ↦ by
    rcases idx with ⟨i, r⟩ | ⟨k, i⟩ <;> exact measurable_pi_apply _]
  rw [show (fun (a : Ω) (idx : SampleIndex b₀ n) ↦ sampleProcess ξInit ξStep idx a) = id from
    funext fun a ↦ funext fun idx ↦ by rcases idx with ⟨i, r⟩ | ⟨k, i⟩ <;> rfl, Measure.map_id,
    show (fun idx ↦ Measure.map (sampleProcess ξInit ξStep idx) P) = fun _ ↦ μ₀ from
      funext fun idx ↦ by
        rw [show sampleProcess ξInit ξStep idx = Function.eval idx from funext fun ω ↦ by
          rcases idx with ⟨a, b⟩ | ⟨a, b⟩ <;> rfl]
        exact (measurePreserving_eval_infinitePi (fun _ ↦ μ₀) idx).map_eq]

private lemma dirac0_oracle_props {n d : ℕ} (gradF : Fin n → StateSpace d → ℝ → StateSpace d)
    (hconst : ∀ i x ξ, gradF i x ξ = gradF i x 0) :
    (∀ i x, MemLp (gradF i x) 2 (Measure.dirac (0 : ℝ))) ∧
    IsUnbiasedGrad gradF (fun i x ↦ gradF i x 0) (fun _ ↦ Measure.dirac 0) ∧
    IsBoundedVariance gradF (fun i x ↦ gradF i x 0) (fun _ ↦ Measure.dirac 0) (fun _ ↦ 0) :=
  let hm : ∀ i x, MemLp (gradF i x) 2 (Measure.dirac (0 : ℝ)) := fun i x ↦
    (show gradF i x = fun _ ↦ gradF i x 0 from funext (hconst i x)) ▸ memLp_const _
  ⟨hm, ⟨hm, fun _ _ ↦ by rw [integral_dirac]⟩,
   ⟨fun _ ↦ le_rfl, hm, fun _ _ ↦ by rw [integral_dirac]; simp⟩⟩

private def uniformLazyMatrix (n : ℕ) (δ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 - δ) / n + δ else (1 - δ) / n

private lemma uniformLazyMatrix_isSymm (n : ℕ) (δ : ℝ) : (uniformLazyMatrix n δ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, uniformLazyMatrix, Matrix.of_apply]
  by_cases h : i = j <;> simp [h, Ne.symm]

private lemma uniformLazyMatrix_sub_completeConsensus {n : ℕ} [NeZero n] (δ : ℝ) :
    uniformLazyMatrix n δ - Matrix.completeConsensus (Fin n) =
      δ • Matrix.consensusProjMatrix (Fin n) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  ext i j; simp only [Matrix.sub_apply, uniformLazyMatrix, Matrix.of_apply,
    Matrix.completeConsensus_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.consensusProjMatrix_apply, Fintype.card_fin]; split_ifs <;> field_simp [hn] <;> ring

private lemma uniformLazyMatrix_isCommunicationNetwork {n : ℕ} (hn2 : 2 ≤ n) {δ : ℝ}
    (hdiag : 0 < (1 - δ) / n + δ) (hoff : 0 < (1 - δ) / n) :
    IsCommunicationNetwork (⊤ : SimpleGraph (Fin n)) (uniformLazyMatrix n δ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hrow : ∀ i : Fin n, ∑ j : Fin n, uniformLazyMatrix n δ i j = 1 := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Finset.sum_congr rfl fun j hj ↦
      show uniformLazyMatrix n δ i j = (1 - δ) / n by
        simp [uniformLazyMatrix, (Finset.mem_erase.mp hj).1.symm], Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega), Nat.cast_one]
    simp only [uniformLazyMatrix, Matrix.of_apply, ↓reduceIte]; field_simp [hn_pos.ne']; ring
  have hsym := uniformLazyMatrix_isSymm n δ; have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨SimpleGraph.connected_top, mem_doublyStochastic_iff_sum.mpr ⟨fun i j ↦ by
      dsimp [uniformLazyMatrix]; split_ifs <;> linarith, hrow,
    fun j ↦ by simpa only [← hsym.apply j] using hrow j⟩, hsym,
    fun i ↦ by simp [uniformLazyMatrix, hdiag],
    fun i j hij ↦ by simp [uniformLazyMatrix, hij, hoff, SimpleGraph.top_adj]⟩

private lemma opNorm_kronIdCLM_consensusProj {n : ℕ} (hn2 : 2 ≤ n) :
    ‖Matrix.kronIdCLM (E := ℝ) (Matrix.consensusProjMatrix (Fin n))‖ = 1 := by
  let P : Matrix (Fin n) (Fin n) ℝ := Matrix.consensusProjMatrix (Fin n)
  have hPSD : ((1 : ℝ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - Pᵀ * P).PosSemidef := by
    rw [one_pow, one_smul, Matrix.transpose_consensusProjMatrix,
      Matrix.consensusProjMatrix_mul_self]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_one.sub Matrix.isHermitian_consensusProjMatrix) fun v ↦ ?_
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]; simp only [star_trivial]
    rw [Matrix.dotProduct_consensusProjMatrix_mulVec_eq_sub, sub_sub_cancel]; exact sq_nonneg _
  have hle : ‖Matrix.kronIdCLM (E := ℝ) P‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [Matrix.kronIdCLM_apply]
      simpa only [one_mul] using Matrix.norm_kronIdMap_le_of_mul_transpose zero_le_one hPSD x
  have hge : 1 ≤ ‖Matrix.kronIdCLM (E := ℝ) P‖ := by
    let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1 - EuclideanSpace.single i1 1
    have hPx : Matrix.kronIdCLM (E := ℝ) P x = x := by
      ext i; rw [Matrix.kronIdCLM_apply, Matrix.kronIdMap_apply]; change (P *ᵥ ⇑x) i = x i
      rw [Matrix.consensusProjMatrix_mulVec_apply, show ∑ j : Fin n, x j = 0 by
          simp [x, PiLp.sub_apply, EuclideanSpace.single, Finset.sum_sub_distrib],
        zero_div, sub_zero]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i0) h0
      simp [x, EuclideanSpace.single, hi01] at this
    have hop := (Matrix.kronIdCLM (E := ℝ) P).le_opNorm x
    rw [hPx] at hop; exact le_of_mul_le_mul_right (by simpa [one_mul] using hop) hx_pos
  exact le_antisymm hle hge

private lemma rhoW_uniformLazyMatrix {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (δ : ℝ) :
    rhoW (uniformLazyMatrix n δ) = |δ| := by
  change ‖Matrix.kronIdCLM (E := ℝ) (uniformLazyMatrix n δ - Matrix.completeConsensus (Fin n))‖ =
    |δ|
  rw [uniformLazyMatrix_sub_completeConsensus,
    show Matrix.kronIdCLM (E := ℝ) (δ • Matrix.consensusProjMatrix (Fin n)) =
        δ • Matrix.kronIdCLM (E := ℝ) (Matrix.consensusProjMatrix (Fin n)) from
      ContinuousLinearMap.ext fun x ↦ by
        simp only [Matrix.kronIdCLM_apply, smul_apply, Matrix.kronIdMap_smul,
          LinearMap.smul_apply],
    norm_smul, Real.norm_eq_abs, opNorm_kronIdCLM_consensusProj hn2, mul_one]

private lemma lamWMax_uniformLazyMatrix_of_nonneg {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    lamWMax (uniformLazyMatrix n δ) (uniformLazyMatrix_isSymm n δ) = δ := by
  have hSymm := uniformLazyMatrix_isSymm n δ
  have hPSD : (uniformLazyMatrix n δ - Matrix.completeConsensus (Fin n)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_sub_completeConsensus hSymm) fun v ↦ ?_
    rw [uniformLazyMatrix_sub_completeConsensus, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg hδ (by simpa [star_trivial] using
      Matrix.posSemidef_consensusProjMatrix.dotProduct_mulVec_nonneg v)
  rw [← rhoW_eq_lamWMax_of_posSemidef _ hPSD, rhoW_uniformLazyMatrix hn2 δ, abs_of_nonneg hδ]

private lemma lamWMax_uniformLazyMatrix_of_nonpos {n : ℕ} [NeZero n] {δ : ℝ} (hδ : δ ≤ 0) :
    lamWMax (uniformLazyMatrix n δ) (uniformLazyMatrix_isSymm n δ) = 0 := by
  let hSymm := uniformLazyMatrix_isSymm n δ
  let M : Matrix (Fin n) (Fin n) ℝ := uniformLazyMatrix n δ - Matrix.completeConsensus (Fin n)
  let hM := isHermitian_sub_completeConsensus hSymm
  have hM_eq : M = δ • Matrix.consensusProjMatrix (Fin n) :=
    uniformLazyMatrix_sub_completeConsensus δ
  have hle : lamWMax (uniformLazyMatrix n δ) hSymm ≤ 0 := by
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
    let i₀ : Fin n := e ⟨0, Fintype.card_pos⟩; let v : Fin n → ℝ := ⇑(hM.eigenvectorBasis i₀)
    have hv1 : v ⬝ᵥ v = 1 := by
      have h1 : ‖hM.eigenvectorBasis i₀‖ ^ 2 = 1 := by
        rw [hM.eigenvectorBasis.orthonormal.1 i₀, one_pow]
      rw [PiLp.norm_sq_eq_of_L2] at h1; simpa [dotProduct, sq, v] using h1
    have hlam_eq : lamWMax (uniformLazyMatrix n δ) hSymm = hM.eigenvalues i₀ := by
      change Matrix.largestEigenvalue hM = hM.eigenvalues i₀
      simp [Matrix.largestEigenvalue_def, i₀, e, Matrix.IsHermitian.eigenvalues]
    rw [hlam_eq, show hM.eigenvalues i₀ = v ⬝ᵥ (M *ᵥ v) by
        rw [hM.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul, hv1, mul_one],
      hM_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg hδ (by simpa [star_trivial] using
      Matrix.posSemidef_consensusProjMatrix.dotProduct_mulVec_nonneg v)
  have hge : 0 ≤ lamWMax (uniformLazyMatrix n δ) hSymm := by
    let v₁ : Fin n → ℝ := fun _ ↦ 1; let U : Matrix (Fin n) (Fin n) ℝ := hM.eigenvectorUnitary
    let y : Fin n → ℝ := star U *ᵥ v₁
    have hMv₁ : M *ᵥ v₁ = 0 := by
      rw [hM_eq, Matrix.smul_mulVec, Matrix.consensusProjMatrix_mulVec_const, smul_zero]
    have hq : v₁ ⬝ᵥ (M *ᵥ v₁) = ∑ i : Fin n, hM.eigenvalues i * (y i) ^ 2 := by
      conv_lhs => rw [show M = U * Matrix.diagonal hM.eigenvalues * star U by
        simpa [U, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star] using hM.spectral_theorem]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        show Uᵀ = star U by simp [Matrix.star_eq_conjTranspose]]
      simp [dotProduct, Matrix.mulVec_diagonal, y, sq, mul_left_comm]
    have hyy : ∑ i : Fin n, (y i) ^ 2 = (n : ℝ) := by
      rw [show ∑ i : Fin n, (y i) ^ 2 = y ⬝ᵥ y by simp [dotProduct, sq]]
      calc y ⬝ᵥ y = ((star U *ᵥ v₁) ᵥ* star U) ⬝ᵥ v₁ := Matrix.dotProduct_mulVec _ _ _
        _ = ((U * star U) *ᵥ v₁) ⬝ᵥ v₁ := by
            rw [← Matrix.mulVec_transpose,
              show (star U)ᵀ = U by simp [Matrix.star_eq_conjTranspose], Matrix.mulVec_mulVec]
        _ = (n : ℝ) := by
            rw [show U * star U = 1 by simp [U], Matrix.one_mulVec]; simp [dotProduct, v₁]
    have hsum_le : ∑ i : Fin n, hM.eigenvalues i * (y i) ^ 2 ≤
        lamWMax (uniformLazyMatrix n δ) hSymm * ∑ i : Fin n, (y i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      change hM.eigenvalues i ≤ Matrix.largestEigenvalue hM
      rw [Matrix.largestEigenvalue_def, Matrix.IsHermitian.eigenvalues]
      exact hM.eigenvalues₀_antitone (Fin.zero_le _)
    rw [hyy] at hsum_le; rw [hMv₁, dotProduct_zero] at hq
    exact nonneg_of_mul_nonneg_left (by linarith) (Nat.cast_pos.mpr (NeZero.pos n))
  exact le_antisymm hle hge

end Helpers

/-- The open strict constraint set `{x | g x < 0}` fails to attain a constrained minimum even
for a strongly convex quadratic objective and a convex linear constraint, whereas `{x | g x ≤ 0}`
attains the unique constrained minimum at `0`. -/
theorem strictFeasibleSet_subproblem_no_min :
    ∃ (Φ g : StateSpace 1 → ℝ),
      StrongConvexOn Set.univ 2 Φ ∧ ConvexOn ℝ Set.univ g ∧
      (strictFeasibleSet g).Nonempty ∧
      (¬ ∃ x ∈ strictFeasibleSet g, IsMinOn Φ (strictFeasibleSet g) x) ∧
      ((0 : StateSpace 1) ∈ feasibleSet g ∧ IsMinOn Φ (feasibleSet g) 0) := by
  let Φ : StateSpace 1 → ℝ := fun x ↦ (x 0) ^ 2; let g : StateSpace 1 → ℝ := fun x ↦ x 0
  have hΦ_sc : StrongConvexOn Set.univ 2 Φ := by
    rw [show Φ = fun x : StateSpace 1 ↦ ‖x‖ ^ 2 from funext fun x ↦ by
      rw [PiLp.norm_sq_eq_of_L2]; simp [Φ]]
    exact strongConvexOn_iff_convex.mpr (by
      simpa using (convexOn_const (0 : ℝ) convex_univ :
        ConvexOn ℝ Set.univ (fun _ : StateSpace 1 ↦ (0 : ℝ))))
  have hno : ¬ ∃ x ∈ strictFeasibleSet g, IsMinOn Φ (strictFeasibleSet g) x := by
    rintro ⟨x, hx, hmin⟩
    have hx0 : x 0 < 0 := hx
    have hle : Φ x ≤ Φ ((1 / 2 : ℝ) • x) := hmin (by change (1 / 2 : ℝ) * x 0 < 0; linarith)
    have hxsq : 0 < (x 0) ^ 2 := sq_pos_of_neg hx0
    dsimp only [Φ] at hle; rw [PiLp.smul_apply, smul_eq_mul, mul_pow] at hle; linarith
  exact ⟨Φ, g, hΦ_sc, ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ le_of_eq (by simp [g])⟩,
    ⟨-(EuclideanSpace.single (0 : Fin 1) (1 : ℝ)), by change g _ < 0; simp [g]⟩, hno,
    ⟨by rw [mem_feasibleSet_iff]; simp [g], fun x _ ↦ by simp [Φ, sq_nonneg]⟩⟩

/-- Counterexample showing that `lamWMax` does not bound the consensus contraction of `(W ⊗ I_d)`:
on `K_2` with `W_{ii} = 1/4` and `W_{ij} = 3/4`, `lamWMax = 0` while `rhoW = 1/2` and the
disagreement vector `(1, -1)` violates the contraction inequality with `lamWMax`. -/
theorem erratum_lamWMax_counterexample :
    ∃ (G : SimpleGraph (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ) (hSymm : W.IsSymm),
      IsCommunicationNetwork G W ∧ lamWMax W hSymm = 0 ∧ rhoW W = 1 / 2 ∧
      ∃ x : NetworkSpace 2 1,
        lamWMax W hSymm * ‖x - Matrix.kronIdMap (Matrix.completeConsensus (Fin 2)) x‖ <
          ‖Matrix.kronIdMap W x - Matrix.kronIdMap (Matrix.completeConsensus (Fin 2)) x‖ := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := uniformLazyMatrix 2 (-1 / 2)
  have hlam0 : lamWMax W (uniformLazyMatrix_isSymm 2 (-1 / 2)) = 0 :=
    lamWMax_uniformLazyMatrix_of_nonpos (by norm_num)
  let e0 : StateSpace 1 := EuclideanSpace.single 0 1
  let x : NetworkSpace 2 1 := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then e0 else -e0
  have hWx :
      0 < ‖Matrix.kronIdMap W x - Matrix.kronIdMap (Matrix.completeConsensus (Fin 2)) x‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have h00 := congrArg (fun v : NetworkSpace 2 1 ↦ (v 0) 0) h0
    simp only [PiLp.zero_apply, PiLp.sub_apply, Matrix.kronIdMap_apply,
      Matrix.completeConsensus_apply, Fintype.card_fin, Fin.sum_univ_two, W, uniformLazyMatrix,
      Matrix.of_apply, x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte,
      e0, EuclideanSpace.single] at h00; norm_num at h00
  exact ⟨⊤, W, uniformLazyMatrix_isSymm 2 (-1 / 2),
    uniformLazyMatrix_isCommunicationNetwork (le_refl 2) (by norm_num) (by norm_num),
    hlam0, by rw [rhoW_uniformLazyMatrix (le_refl 2) (-1 / 2)]; norm_num, x,
    by rw [hlam0, zero_mul]; exact hWx⟩

/-- Counterexample refuting the literal Lemma 1(b) display equation without the `1 / n` factor on
`∑ i, ∇u_i(\bar{x})`: on a 2-node network with `1`-smooth quadratic objectives
`u_i(x) = x_0 + ‖x‖² / 2` and consensus vector `x = 0`, the literal right-hand side is `0` while
`‖∑ i, ∇u_i(\bar{x}) - (1/n)(1_nᵀ ⊗ I_d)∇u(x)‖² = 1 > 0`. -/
theorem erratum_lemma1_7b_counterexample :
    ∃ (u : Fin 2 → StateSpace 1 → ℝ) (gradU : Fin 2 → StateSpace 1 → StateSpace 1)
      (L : ℝ) (x : NetworkSpace 2 1),
      0 < L ∧ (∀ i, TauCeti.HasLipschitzGrad L (u i) (gradU i)) ∧
      L ^ 2 / 2 * ‖x - Matrix.kronIdMap (Matrix.completeConsensus (Fin 2)) x‖ ^ 2 <
        ‖(∑ i : Fin 2, gradU i (networkAvg x)) -
          networkAvg (stackedGrad gradU x)‖ ^ 2 := by
  let e0 : StateSpace 1 := EuclideanSpace.single 0 1
  let u : Fin 2 → StateSpace 1 → ℝ := fun _ z ↦ z 0 + 1 / 2 * ‖z‖ ^ 2
  let gradU : Fin 2 → StateSpace 1 → StateSpace 1 := fun _ z ↦ e0 + z
  have hLip : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (u i) (gradU i) := fun _ ↦
    ⟨zero_le_one, fun z ↦ by
      have h1 : HasFDerivAt (fun w : StateSpace 1 ↦ w 0) (innerSL ℝ e0) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.congr_fderiv
          (by ext v; simp [e0, EuclideanSpace.inner_single_left])
      have h2 : HasFDerivAt (fun w : StateSpace 1 ↦ 1 / 2 * ‖w‖ ^ 2) (innerSL ℝ z) z :=
        ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv
          (by ext v; simp)
      exact (h1.add h2).congr_fderiv (by ext v; simp [gradU]),
      fun y z ↦ by simp [gradU]⟩
  refine ⟨u, gradU, 1, 0, zero_lt_one, hLip, ?_⟩
  have he1 : ‖e0‖ ^ 2 = 1 := by simp [e0, EuclideanSpace.single]
  have hzero : (0 : NetworkSpace 2 1) -
      Matrix.kronIdMap (Matrix.completeConsensus (Fin 2)) (0 : NetworkSpace 2 1) = 0 := by
    simp
  have hlhs : ‖(∑ i : Fin 2, gradU i (networkAvg (0 : NetworkSpace 2 1))) -
      networkAvg (stackedGrad gradU (0 : NetworkSpace 2 1))‖ ^ 2 = 1 := by
    have havg : networkAvg (0 : NetworkSpace 2 1) = 0 := by simp [networkAvg_def]
    have hstk : networkAvg (stackedGrad gradU (0 : NetworkSpace 2 1)) = e0 := by
      rw [networkAvg_stackedGrad, Fin.sum_univ_two]; simp [gradU, ← two_smul ℝ e0, smul_smul]
    rw [havg, hstk, Fin.sum_univ_two]
    simp [gradU, he1]
  rw [hzero, norm_zero, hlhs]; norm_num

/-- Counterexample on Assumption `A4`'s display equation `E‖∇f_i(x, ξ) - ∇f_i(y, ξ)‖ = L E‖x - y‖`:
(1) even for a smooth `1`-MSS quadratic `f_i(x, ξ) = ‖x‖² / 4`, the literal equality fails; and
(2) the unsquared `L^1`-MSS condition `E‖∇f_i(x, ξ) - ∇f_i(y, ξ)‖ ≤ L ‖x - y‖` (`L = 1`) does not
imply squared `IsMeanSquaredSmooth L gradF ν` (with `P(ξ = 4) = 1/4, P(ξ = 0) = 3/4`). -/
theorem erratum_assm4_display_counterexample :
    (∃ (ν : Fin 1 → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (ν i))
        (f : Fin 1 → StateSpace 1 → ℝ → ℝ) (gradF : Fin 1 → StateSpace 1 → ℝ → StateSpace 1)
        (L : ℝ) (x y : StateSpace 1),
        0 < L ∧ IsSamplewiseSmooth L f gradF ∧ IsMeanSquaredSmooth L gradF ν ∧
        ∫ ξ, ‖gradF 0 x ξ - gradF 0 y ξ‖ ∂(ν 0) < L * ‖x - y‖) ∧
    (∃ (ν : Fin 1 → Measure ℝ) (_ : ∀ i, IsProbabilityMeasure (ν i))
        (gradF : Fin 1 → StateSpace 1 → ℝ → StateSpace 1) (L : ℝ),
        0 < L ∧ (∀ i x, MemLp (gradF i x) 2 (ν i)) ∧
        (∀ i x y, ∫ ξ, ‖gradF i x ξ - gradF i y ξ‖ ∂(ν i) ≤ L * ‖x - y‖) ∧
        ¬ IsMeanSquaredSmooth L gradF ν) := by
  let e0 : StateSpace 1 := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single]
  refine ⟨?_, ?_⟩
  · let ν : Fin 1 → Measure ℝ := fun _ ↦ Measure.dirac 0
    let f : Fin 1 → StateSpace 1 → ℝ → ℝ := fun _ z _ ↦ 1 / 4 * ‖z‖ ^ 2
    let gradF : Fin 1 → StateSpace 1 → ℝ → StateSpace 1 := fun _ z _ ↦ (1 / 2 : ℝ) • z
    have hSm : IsSamplewiseSmooth 1 f gradF := ⟨zero_le_one, fun _ _ ↦ ⟨zero_le_one, fun z ↦
      ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (1 / 4 : ℝ)).congr_fderiv
        (by ext v; simp [gradF]; ring),
      fun z w ↦ by
        change ‖(1 / 2 : ℝ) • z - (1 / 2 : ℝ) • w‖ ≤ 1 * ‖z - w‖
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)⟩⟩
    have hMem : ∀ i x, MemLp (gradF i x) 2 (ν i) := fun _ x ↦ memLp_const _
    refine ⟨ν, fun _ ↦ inferInstance, f, gradF, 1, e0, 0, zero_lt_one, hSm,
      hSm.isMeanSquaredSmooth hMem, ?_⟩
    rw [show ν 0 = Measure.dirac 0 from rfl, integral_dirac, sub_zero, one_mul, he0]
    dsimp only [gradF]; rw [smul_zero, sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num), he0]
    norm_num
  · let μ₀ : Measure ℝ := (1 / 4 : ℝ≥0∞) • Measure.dirac 4 + (3 / 4 : ℝ≥0∞) • Measure.dirac 0
    have h34_lt : (3 / 4 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by simp) (by simp)
    have h14_lt : (1 / 4 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by simp) (by simp)
    have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by
      have h14 : (1 / 4 : ℝ≥0∞) + (3 / 4 : ℝ≥0∞) = 1 := by
        rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h14_lt, h34_lt⟩) (by simp),
          ENNReal.toReal_add h14_lt h34_lt, ENNReal.toReal_div, ENNReal.toReal_div]; norm_num
      simpa [μ₀] using h14⟩
    let ν : Fin 1 → Measure ℝ := fun _ ↦ μ₀
    let gradF : Fin 1 → StateSpace 1 → ℝ → StateSpace 1 := fun _ z ξ ↦ ξ • z
    have hint : ∀ (φ : ℝ → ℝ), Integrable φ μ₀ ∧
        ∫ ξ, φ ξ ∂μ₀ = 1 / 4 * φ 4 + 3 / 4 * φ 0 := fun φ ↦ by
      have hi1 : Integrable φ ((1 / 4 : ℝ≥0∞) • Measure.dirac 4) :=
        (integrable_dirac (by simp : ‖φ 4‖ₑ < ∞)).smul_measure h14_lt
      have hi2 : Integrable φ ((3 / 4 : ℝ≥0∞) • Measure.dirac 0) :=
        (integrable_dirac (by simp : ‖φ 0‖ₑ < ∞)).smul_measure h34_lt
      refine ⟨hi1.add_measure hi2, ?_⟩
      have h14 : (1 / 4 : ℝ≥0∞).toReal = 1 / 4 := by rw [ENNReal.toReal_div]; norm_num
      have h34 : (3 / 4 : ℝ≥0∞).toReal = 3 / 4 := by rw [ENNReal.toReal_div]; norm_num
      rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac, h14, h34]; ring
    have hMem : ∀ i x, MemLp (gradF i x) 2 (ν i) := fun _ x ↦ by
      refine MemLp.mono' (memLp_const (4 * ‖x‖))
        (continuous_id.smul continuous_const).measurable.aestronglyMeasurable ?_
      have hae : ∀ᵐ ξ ∂μ₀, ξ = 4 ∨ ξ = 0 := by rw [ae_iff]; simp [μ₀]
      filter_upwards [hae] with ξ hξ
      rcases hξ with rfl | rfl <;> simp [gradF, norm_smul, norm_nonneg]
    refine ⟨ν, fun _ ↦ hμ₀, gradF, 1, zero_lt_one, hMem, fun _ x y ↦ ?_, fun hMSS ↦ ?_⟩
    · have hsub : (fun ξ : ℝ ↦ ‖gradF 0 x ξ - gradF 0 y ξ‖) = fun ξ ↦ |ξ| * ‖x - y‖ :=
        funext fun ξ ↦ by dsimp [gradF]; rw [← smul_sub, norm_smul, Real.norm_eq_abs]
      rw [show ν 0 = μ₀ from rfl, hsub, (hint _).2, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        abs_zero]; linarith
    · have hbad := hMSS.2.2 0 e0 0
      have hsub : (fun ξ : ℝ ↦ ‖gradF 0 e0 ξ - gradF 0 0 ξ‖ ^ 2) = fun ξ ↦ ξ ^ 2 :=
        funext fun ξ ↦ by dsimp [gradF]; rw [smul_zero, sub_zero, norm_smul, he0, mul_one,
          Real.norm_eq_abs, sq_abs]
      rw [show ν 0 = μ₀ from rfl, hsub, (hint _).2, sub_zero, he0] at hbad; norm_num at hbad

/-- Counterexample showing that the initial tracking bound cannot scale as `1 / b₀²`: on a
3-node complete network with `b₀ = 4` independent Rademacher gradient draws of unit variance and
zero expected gradient, `2 σ̄² / b₀² + 2 ‖∇u(x¹)‖² = 3 / 8 < 1 / 2 ≤ ε¹`. -/
theorem erratum_epsilonInit_batch_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ν : Fin 3 → Measure ℝ) (G : SimpleGraph (Fin 3)) (cfg : DMsscaMethod Ω ℝ 3 1 4)
      (f : Fin 3 → StateSpace 1 → ℝ → ℝ) (u : Fin 3 → StateSpace 1 → ℝ)
      (gradU : Fin 3 → StateSpace 1 → StateSpace 1) (σ : Fin 3 → ℝ) (L μ : ℝ),
      IsCommunicationNetwork G cfg.W ∧ IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep ∧
      IsStochasticOracleMeasurable f cfg.gradF ∧ IsObjectiveBoundedBelow u cfg.h ∧
      (∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x) ∧
      IsUnbiasedGrad cfg.gradF gradU ν ∧ IsBoundedVariance cfg.gradF gradU ν σ ∧
      IsMeanSquaredSmooth L cfg.gradF ν ∧
      IsSurrogateDiff cfg.fHat cfg.gradFHat ∧ IsTangentMatching cfg.gradF cfg.gradFHat ∧
      IsStronglyConvexSurrogate μ cfg.fHat ∧ IsSmoothSurrogate μ cfg.gradFHat ∧
      IsSurrogateMeasurable cfg.fHat cfg.gradFHat ∧ ConvexOn ℝ Set.univ cfg.h ∧
      ConvexOn ℝ Set.univ cfg.g ∧ cfg.xInit ∈ feasibleSet cfg.g ∧
      0 < cfg.α ∧ cfg.α < 1 ∧ 0 < cfg.β ∧ cfg.β < 1 ∧
      sigmaBarSq σ = 3 ∧ (∀ i x, gradU i x = 0) ∧
      2 * sigmaBarSq σ / (4 : ℝ) ^ 2 + 2 * ‖globalSmoothGrad gradU cfg.xInit‖ ^ 2 <
        epsilonSeq cfg P 0 := by
  let Ω := SampleIndex 4 3 → ℝ
  let ν : Fin 3 → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let P : Measure Ω := Measure.infinitePi fun _ ↦ TauCeti.Probability.rademacherMeasure
  let e0 : StateSpace 1 := EuclideanSpace.single 0 1
  let f : Fin 3 → StateSpace 1 → ℝ → ℝ := fun _ x ξ ↦ ξ * x 0
  let gradF : Fin 3 → StateSpace 1 → ℝ → StateSpace 1 := fun _ _ ξ ↦ ξ • e0
  let u : Fin 3 → StateSpace 1 → ℝ := fun _ _ ↦ 0
  let gradU : Fin 3 → StateSpace 1 → StateSpace 1 := fun _ _ ↦ 0
  let cfg : DMsscaMethod Ω ℝ 3 1 4 :=
    { W := uniformLazyMatrix 3 0, α := 1 / 2, β := 1 / 4, xInit := 0, gradF := gradF,
      fHat := proxLinearSurrogate f gradF 1, gradFHat := proxLinearSurrogateGrad gradF 1,
      h := fun _ ↦ 0, g := fun _ ↦ -1,
      ξInit := fun i r ω ↦ ω (Sum.inl (i, r)), ξStep := fun k i ω ↦ ω (Sum.inr (k, i)) }
  have hNet : IsCommunicationNetwork (⊤ : SimpleGraph (Fin 3)) cfg.W :=
    uniformLazyMatrix_isCommunicationNetwork (by norm_num) (by norm_num) (by norm_num)
  have hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep :=
    infinitePi_isIndependentSampleOracle 3 4 TauCeti.Probability.rademacherMeasure
  have hMeas : IsStochasticOracleMeasurable f cfg.gradF := ⟨fun _ ↦
    (continuous_snd.mul ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)).measurable,
    fun _ ↦ (continuous_snd.smul continuous_const).measurable⟩
  have he1 : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single]
  have hMem : ∀ i x, MemLp (cfg.gradF i x) 2 (ν i) := fun _ _ ↦ by
    refine MemLp.mono' (memLp_const (1 : ℝ))
      (continuous_id.smul continuous_const).measurable.aestronglyMeasurable ?_
    have hae : ∀ᵐ ξ ∂TauCeti.Probability.rademacherMeasure, ξ = 1 ∨ ξ = -1 :=
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
    filter_upwards [hae] with ξ hξ; rcases hξ with rfl | rfl <;> simp [cfg, gradF, he1]
  have hUnb : IsUnbiasedGrad cfg.gradF gradU ν := ⟨hMem, fun i x ↦ by
    rw [show ν i = TauCeti.Probability.rademacherMeasure from rfl,
      TauCeti.Probability.integral_rademacherMeasure]; dsimp [gradF, gradU]; module⟩
  have hVar : IsBoundedVariance cfg.gradF gradU ν (fun _ ↦ 1) := ⟨fun _ ↦ zero_le_one, hMem,
    fun i x ↦ by
      rw [show (fun ξ : ℝ ↦ ‖cfg.gradF i x ξ - gradU i x‖ ^ 2) = fun ξ ↦ ξ ^ 2 from funext fun ξ ↦
          by dsimp [cfg, gradF, gradU]; rw [sub_zero, norm_smul, he1, mul_one, Real.norm_eq_abs,
            sq_abs],
        show ν i = TauCeti.Probability.rademacherMeasure from rfl,
        TauCeti.Probability.integral_rademacherMeasure]; norm_num⟩
  have hMSS : IsMeanSquaredSmooth 0 cfg.gradF ν :=
    ⟨le_rfl, hMem, fun _ _ _ ↦ by simp [cfg, gradF]⟩
  have hzLp := (dmsscaTraj_memLp hOra hMeas.2 hMSS
    (isSurrogateMeasurable_proxLinearSurrogate hMeas)
    (isSurrogateDiff_proxLinearSurrogate f gradF 1)
    (isTangentMatching_proxLinearSurrogate gradF 1)
    (isStronglyConvexSurrogate_proxLinearSurrogate f gradF zero_lt_one)
    (convexOn_const (-1 : ℝ) convex_univ) (convexOn_const (0 : ℝ) convex_univ)
    (by rw [mem_feasibleSet_iff]; norm_num [cfg]) hNet.doublyStochastic
    (by norm_num [cfg]) (by norm_num [cfg]) 0).2.1
  have hsig : sigmaBarSq (fun _ : Fin 3 ↦ (1 : ℝ)) = 3 := by
    change ∑ _ : Fin 3, (1 : ℝ) ^ 2 = 3; norm_num
  have hphi_le : ∫ ω, ‖networkAvg (zIter cfg 0 ω)‖ ^ 2 ∂P ≤ 1 / 12 := by
    have hphi := phiSeq_init_le cfg hOra hMeas.2 hUnb hVar hMSS
    have hphi_eq : phiSeq cfg gradU P 0 = ∫ ω, ‖networkAvg (zIter cfg 0 ω)‖ ^ 2 ∂P := by
      change ∫ ω, ‖networkAvg (zIter cfg 0 ω) -
        networkAvg (stackedGrad gradU (xIter cfg 0 ω))‖ ^ 2 ∂P = _
      simp [networkAvg_stackedGrad, gradU]
    rw [hphi_eq] at hphi; exact hphi.trans_eq (by rw [hsig]; norm_num)
  have hcomp_Lp : ∀ i : Fin 3, ∀ r : Fin 4,
      MemLp (fun ω ↦ cfg.gradF i cfg.xInit (cfg.ξInit i r ω)) 2 P := fun i r ↦
    (hMSS.2.1 i cfg.xInit).comp_measurePreserving ⟨hOra.measurable_init i r, hOra.map_init i r⟩
  have hcoord_eq : ∀ i : Fin 3, ∫ ω, ‖zIter cfg 0 ω i‖ ^ 2 ∂P = 1 / 4 := fun i ↦ by
    let s4 := (Finset.univ ×ˢ Finset.univ).filter (fun q : Fin 4 × Fin 4 ↦ q.1 ≠ q.2)
    have hpt : (fun ω ↦ ‖zIter cfg 0 ω i‖ ^ 2) = fun ω ↦ (1 / 16 : ℝ) *
        ((∑ r : Fin 4, ‖cfg.gradF i cfg.xInit (cfg.ξInit i r ω)‖ ^ 2) +
          ∑ q ∈ s4, ⟪cfg.gradF i cfg.xInit (cfg.ξInit i q.1 ω),
            cfg.gradF i cfg.xInit (cfg.ξInit i q.2 ω)⟫_ℝ) := funext fun ω ↦ by
      rw [zIter_zero]; dsimp only [s4]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
        norm_sq_sum_eq_add_cross Finset.univ (fun r ↦ cfg.gradF i cfg.xInit (cfg.ξInit i r ω))]
      norm_num
    have hIs : ∀ r ∈ (Finset.univ : Finset (Fin 4)),
        Integrable (fun ω ↦ ‖cfg.gradF i cfg.xInit (cfg.ξInit i r ω)‖ ^ 2) P := fun r _ ↦
      (hcomp_Lp i r).norm.integrable_sq
    have hIc : ∀ q ∈ s4, Integrable (fun ω ↦ ⟪cfg.gradF i cfg.xInit (cfg.ξInit i q.1 ω),
        cfg.gradF i cfg.xInit (cfg.ξInit i q.2 ω)⟫_ℝ) P := fun q _ ↦
      integrable_inner_of_memLp (hcomp_Lp i q.1) (hcomp_Lp i q.2)
    have hdiag : ∀ r : Fin 4, ∫ ω, ‖cfg.gradF i cfg.xInit (cfg.ξInit i r ω)‖ ^ 2 ∂P = 1 :=
      fun r ↦ by
        have hae : AEStronglyMeasurable (fun ξ ↦ ‖cfg.gradF i cfg.xInit ξ‖ ^ 2)
            (P.map (cfg.ξInit i r)) := by
          rw [hOra.map_init i r]; exact (hMSS.2.1 i cfg.xInit).aestronglyMeasurable.norm.pow 2
        rw [← integral_map (hOra.measurable_init i r).aemeasurable hae, hOra.map_init i r,
          show (fun ξ : ℝ ↦ ‖cfg.gradF i cfg.xInit ξ‖ ^ 2) = fun ξ ↦ ξ ^ 2 from funext fun ξ ↦
            by dsimp only [cfg, gradF]; rw [norm_smul, he1, mul_one, Real.norm_eq_abs, sq_abs],
          show ν i = TauCeti.Probability.rademacherMeasure from rfl,
          TauCeti.Probability.integral_rademacherMeasure]; norm_num
    have hcr0 : ∑ q ∈ s4, ∫ ω, ⟪cfg.gradF i cfg.xInit (cfg.ξInit i q.1 ω),
        cfg.gradF i cfg.xInit (cfg.ξInit i q.2 ω)⟫_ℝ ∂P = 0 := Finset.sum_eq_zero fun q hq ↦ by
      simpa [gradU] using integral_inner_init_cross_eq_zero hOra hMeas.2 hUnb hMSS
        (fun heq ↦ (Finset.mem_filter.mp hq).2 (congrArg Prod.snd heq) : (i, q.1) ≠ (i, q.2))
        cfg.xInit
    have hadd := integral_add (integrable_finset_sum_local _ _ hIs)
      (integrable_finset_sum_local _ _ hIc)
    rw [integral_finset_sum_local _ _ hIs, integral_finset_sum_local _ _ hIc, hcr0, add_zero]
      at hadd
    rw [hpt, integral_const_mul, hadd]; simp_rw [hdiag]; norm_num
  have hz_eq : ∫ ω, ‖zIter cfg 0 ω‖ ^ 2 ∂P = 3 / 4 := by
    rw [show (fun ω ↦ ‖zIter cfg 0 ω‖ ^ 2) = fun ω ↦ ∑ i : Fin 3, ‖zIter cfg 0 ω i‖ ^ 2 from
        funext fun ω ↦ PiLp.norm_sq_eq_of_L2 _ (zIter cfg 0 ω),
      integral_finset_sum_local _ _ (fun i _ ↦ (memLp_piLp_iff.mp hzLp i).norm.integrable_sq)]
    simp_rw [hcoord_eq]; norm_num
  have heps_ge : 1 / 2 ≤ epsilonSeq cfg P 0 := by
    have heq : epsilonSeq cfg P 0 =
        ∫ ω, ‖zIter cfg 0 ω‖ ^ 2 ∂P - 3 * ∫ ω, ‖networkAvg (zIter cfg 0 ω)‖ ^ 2 ∂P := by
      change ∫ ω, ‖yIter cfg 0 ω - consensusLift (networkAvg (yIter cfg 0 ω))‖ ^ 2 ∂P = _
      rw [show (fun ω ↦ ‖yIter cfg 0 ω - consensusLift (networkAvg (yIter cfg 0 ω))‖ ^ 2) =
          fun ω ↦ ‖zIter cfg 0 ω‖ ^ 2 - 3 * ‖networkAvg (zIter cfg 0 ω)‖ ^ 2 from
            funext fun ω ↦ by
              have h := norm_sq_eq_consensus_add_disagreement (yIter cfg 0 ω)
              rw [yIter_zero] at h ⊢; rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at h; linarith,
        integral_sub hzLp.norm.integrable_sq
          ((memLp_networkAvg hzLp).norm.integrable_sq.const_mul 3), integral_const_mul]
    linarith [heq, hz_eq, hphi_le]
  refine ⟨Ω, inferInstance, P, inferInstance, ν, ⊤, cfg, f, u, gradU, fun _ ↦ 1, 0, 1,
    hNet, hOra, hMeas, ⟨0, fun y ⟨x, hx⟩ ↦ by
      rw [← hx, globalObjective_def, globalSmooth_def]; simp [u, cfg]⟩,
    fun _ x ↦ by simpa [u, gradU] using hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x, hUnb, hVar, hMSS,
    isSurrogateDiff_proxLinearSurrogate f gradF 1, isTangentMatching_proxLinearSurrogate gradF 1,
    isStronglyConvexSurrogate_proxLinearSurrogate f gradF zero_lt_one,
    isSmoothSurrogate_proxLinearSurrogate gradF zero_le_one,
    isSurrogateMeasurable_proxLinearSurrogate hMeas, convexOn_const (0 : ℝ) convex_univ,
    convexOn_const (-1 : ℝ) convex_univ, by rw [mem_feasibleSet_iff]; norm_num [cfg],
    by norm_num [cfg], by norm_num [cfg], by norm_num [cfg], by norm_num [cfg], hsig,
    fun _ _ ↦ rfl, ?_⟩
  have hgs0 : globalSmoothGrad gradU cfg.xInit = 0 := by
    change (3 : ℝ)⁻¹ • ∑ i : Fin 3, gradU i cfg.xInit = 0; simp [gradU]
  rw [hsig, hgs0, norm_zero]; linarith [heps_ge]

/-- Counterexample showing that the initial tracking bound cannot replace `∑ i ‖∇u_i(x¹)‖²` by
`‖∇u(x¹)‖²`: on a 2-node complete network with deterministic opposite gradients `e₀` and `-e₀`,
`2 σ̄² / b₀² + 2 ‖∇u(x¹)‖² = 0 < 2 = ε¹`. -/
theorem erratum_epsilonInit_gradU_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ν : Fin 2 → Measure ℝ) (G : SimpleGraph (Fin 2)) (cfg : DMsscaMethod Ω ℝ 2 1 1)
      (f : Fin 2 → StateSpace 1 → ℝ → ℝ) (u : Fin 2 → StateSpace 1 → ℝ)
      (gradU : Fin 2 → StateSpace 1 → StateSpace 1) (σ : Fin 2 → ℝ) (L μ : ℝ),
      IsCommunicationNetwork G cfg.W ∧ IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep ∧
      IsStochasticOracleMeasurable f cfg.gradF ∧ IsObjectiveBoundedBelow u cfg.h ∧
      (∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x) ∧
      IsUnbiasedGrad cfg.gradF gradU ν ∧ IsBoundedVariance cfg.gradF gradU ν σ ∧
      IsMeanSquaredSmooth L cfg.gradF ν ∧
      IsSurrogateDiff cfg.fHat cfg.gradFHat ∧ IsTangentMatching cfg.gradF cfg.gradFHat ∧
      IsStronglyConvexSurrogate μ cfg.fHat ∧ IsSmoothSurrogate μ cfg.gradFHat ∧
      IsSurrogateMeasurable cfg.fHat cfg.gradFHat ∧ ConvexOn ℝ Set.univ cfg.h ∧
      ConvexOn ℝ Set.univ cfg.g ∧ cfg.xInit ∈ feasibleSet cfg.g ∧
      0 < cfg.α ∧ cfg.α < 1 ∧ 0 < cfg.β ∧ cfg.β < 1 ∧
      (∀ i, σ i = 0) ∧ globalSmoothGrad gradU cfg.xInit = 0 ∧
      2 * sigmaBarSq σ / (1 : ℝ) ^ 2 + 2 * ‖globalSmoothGrad gradU cfg.xInit‖ ^ 2 <
        epsilonSeq cfg P 0 := by
  let Ω := SampleIndex 1 2 → ℝ; let ν : Fin 2 → Measure ℝ := fun _ ↦ Measure.dirac 0
  let P : Measure Ω := Measure.infinitePi fun _ ↦ Measure.dirac 0
  let e0 : StateSpace 1 := EuclideanSpace.single 0 1
  let f : Fin 2 → StateSpace 1 → ℝ → ℝ := fun i x _ ↦ if i = 0 then x 0 else -(x 0)
  let gradF : Fin 2 → StateSpace 1 → ℝ → StateSpace 1 := fun i _ _ ↦ if i = 0 then e0 else -e0
  let u : Fin 2 → StateSpace 1 → ℝ := fun i x ↦ f i x 0
  let gradU : Fin 2 → StateSpace 1 → StateSpace 1 := fun i x ↦ gradF i x 0
  let cfg : DMsscaMethod Ω ℝ 2 1 1 :=
    { W := uniformLazyMatrix 2 0, α := 1 / 2, β := 1 / 4, xInit := 0, gradF := gradF,
      fHat := proxLinearSurrogate f gradF 1, gradFHat := proxLinearSurrogateGrad gradF 1,
      h := fun _ ↦ 0, g := fun _ ↦ -1,
      ξInit := fun i r ω ↦ ω (Sum.inl (i, r)), ξStep := fun k i ω ↦ ω (Sum.inr (k, i)) }
  obtain ⟨hMem, hUnb, hVar⟩ := dirac0_oracle_props gradF (fun _ _ _ ↦ rfl)
  have hMeas : IsStochasticOracleMeasurable f cfg.gradF := ⟨fun i ↦ by
    fin_cases i
    · exact ((PiLp.continuous_apply 2 _ 0).comp continuous_fst).measurable
    · exact (((PiLp.continuous_apply 2 _ 0).comp continuous_fst).neg).measurable,
    fun _ ↦ measurable_const⟩
  have huDeriv : ∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x := fun i x ↦ by
    fin_cases i
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_fderiv
        (by ext v; simp [gradU, gradF, e0, EuclideanSpace.inner_single_left])
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).neg).congr_fderiv
        (by ext v; simp [gradU, gradF, e0, EuclideanSpace.inner_single_left])
  have hgr : globalSmoothGrad gradU cfg.xInit = 0 := by
    change (2 : ℝ)⁻¹ • ∑ i : Fin 2, gradU i cfg.xInit = 0
    rw [Fin.sum_univ_two]; simp [gradU, gradF]
  have heps : epsilonSeq cfg P 0 = 2 := by
    have he1 : ‖e0‖ ^ 2 = 1 := by simp [e0, EuclideanSpace.single]
    change ∫ ω, ‖yIter cfg 0 ω - consensusLift (networkAvg (yIter cfg 0 ω))‖ ^ 2 ∂P = 2
    rw [show (fun ω ↦ ‖yIter cfg 0 ω - consensusLift (networkAvg (yIter cfg 0 ω))‖ ^ 2) =
        fun _ ↦ (2 : ℝ) from funext fun ω ↦ by
          have hy : yIter cfg 0 ω = WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then e0 else -e0 := by
            ext i j; fin_cases i <;> simp [yIter_zero, zIter_zero, cfg, gradF]
          rw [show networkAvg (yIter cfg 0 ω) = 0 by
              rw [hy, networkAvg_def, Fin.sum_univ_two]; simp,
            consensusLift_zero, sub_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hy]
          simp [he1]; norm_num, integral_const]; simp
  refine ⟨Ω, inferInstance, P, inferInstance, ν, ⊤, cfg, f, u, gradU, fun _ ↦ 0, 0, 1,
    uniformLazyMatrix_isCommunicationNetwork (le_refl 2) (by norm_num) (by norm_num),
    infinitePi_isIndependentSampleOracle 2 1 (Measure.dirac 0), hMeas,
    ⟨0, fun y ⟨x, hx⟩ ↦ by
      rw [← hx, globalObjective_def, globalSmooth_def, Fin.sum_univ_two]; simp [u, f, cfg]⟩,
    huDeriv, hUnb, hVar, ⟨le_rfl, hMem, fun _ _ _ ↦ by simp [cfg, gradF]⟩,
    isSurrogateDiff_proxLinearSurrogate f gradF 1, isTangentMatching_proxLinearSurrogate gradF 1,
    isStronglyConvexSurrogate_proxLinearSurrogate f gradF zero_lt_one,
    isSmoothSurrogate_proxLinearSurrogate gradF zero_le_one,
    isSurrogateMeasurable_proxLinearSurrogate hMeas, convexOn_const (0 : ℝ) convex_univ,
    convexOn_const (-1 : ℝ) convex_univ, by rw [mem_feasibleSet_iff]; norm_num [cfg],
    by norm_num [cfg], by norm_num [cfg], by norm_num [cfg], by norm_num [cfg],
    fun _ ↦ rfl, hgr, ?_⟩
  have hsig0 : sigmaBarSq (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := by
    change ∑ _ : Fin 2, (0 : ℝ) ^ 2 = 0; simp
  rw [hsig0, hgr, heps]; norm_num

/-- Counterexample refuting the printed `1 / n` threshold on surrogate strong convexity `μ` and
the printed `‖∇u(x¹)‖²` initial tracking term: on a 12-node complete network with
`W_{ii} = 37/400`, `W_{ij} = 33/400` (`ρ_W = 1/100`), deterministic opposite linear local losses
at nodes `0` and `1` (`L = 1`), `μ = 1`, and `α = 1/114`, all hypotheses of the printed
average-progress lemma hold, yet the printed right-hand side is `0` while `Δ² ≥ 1 > 0`. -/
theorem erratum_lemma10_mu_threshold_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ν : Fin 12 → Measure ℝ) (G : SimpleGraph (Fin 12)) (cfg : DMsscaMethod Ω ℝ 12 1 1)
      (hSymm : cfg.W.IsSymm) (f : Fin 12 → StateSpace 1 → ℝ → ℝ)
      (u : Fin 12 → StateSpace 1 → ℝ) (gradU : Fin 12 → StateSpace 1 → StateSpace 1)
      (σ : Fin 12 → ℝ) (L μ : ℝ),
      IsCommunicationNetwork G cfg.W ∧ IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep ∧
      IsStochasticOracleMeasurable f cfg.gradF ∧ IsObjectiveBoundedBelow u cfg.h ∧
      (∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x) ∧
      IsUnbiasedGrad cfg.gradF gradU ν ∧ IsBoundedVariance cfg.gradF gradU ν σ ∧
      IsMeanSquaredSmooth L cfg.gradF ν ∧
      IsSurrogateDiff cfg.fHat cfg.gradFHat ∧ IsTangentMatching cfg.gradF cfg.gradFHat ∧
      IsStronglyConvexSurrogate μ cfg.fHat ∧ IsSmoothSurrogate μ cfg.gradFHat ∧
      IsSurrogateMeasurable cfg.fHat cfg.gradFHat ∧ ConvexOn ℝ Set.univ cfg.h ∧
      ConvexOn ℝ Set.univ cfg.g ∧ cfg.xInit ∈ feasibleSet cfg.g ∧
      0 < cfg.α ∧ cfg.α < 1 ∧ 0 < cfg.β ∧ cfg.β = cfg.α ^ 2 ∧ cfg.β < 1 ∧
      0 < rhoW cfg.W ∧ rhoW cfg.W = lamWMax cfg.W hSymm ∧
      6 * Real.sqrt 3 * L / 12 * (1 + 8 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2)) ≤ μ ∧
      cfg.α ≤ min (1 / 114) (min ((1 - rhoW cfg.W ^ 2) ^ 2 / (432 * rhoW cfg.W ^ 2))
        (min ((1 - rhoW cfg.W ^ 2) ^ (2 / 3 : ℝ) / (8 * rhoW cfg.W ^ (2 / 3 : ℝ)))
          (min (μ / (6 * L))
            (μ ^ 2 * (1 - rhoW cfg.W ^ 2) ^ 2 / (48 * L ^ 2 * rhoW cfg.W ^ 2))))) ∧
      4 * 12 / (cfg.α * 2 * μ) *
          (globalObjective u cfg.h cfg.xInit - optimalValue u cfg.h cfg.g) +
        24 / (2 * μ ^ 2 * (1 - rhoW cfg.W ^ 2)) * ‖globalSmoothGrad gradU cfg.xInit‖ ^ 2 +
        12 * sigmaBarSq σ / (2 * 2 * μ ^ 2) *
          (1 / (1 * cfg.α ^ 2 * 12) + 2 * cfg.α ^ 2 * 2 / 12 +
            4 / (1 ^ 2 * (1 - rhoW cfg.W ^ 2)) +
            2 * rhoW cfg.W ^ 2 * cfg.α ^ 4 / (1 - rhoW cfg.W ^ 2) *
              (4 / ((1 - rhoW cfg.W ^ 2) * 1 * cfg.α ^ 2) +
                8 * cfg.α ^ 2 * 2 / (1 - rhoW cfg.W ^ 2) + 3 * 2)) <
        avgIterateProgress cfg P 2 := by
  let Ω := SampleIndex 1 12 → ℝ; let ν : Fin 12 → Measure ℝ := fun _ ↦ Measure.dirac 0
  let P : Measure Ω := Measure.infinitePi fun _ ↦ Measure.dirac 0
  let e0 : StateSpace 1 := EuclideanSpace.single 0 1
  let f : Fin 12 → StateSpace 1 → ℝ → ℝ := fun i x _ ↦
    if i = 0 then x 0 else if i = 1 then -(x 0) else 0
  let gradF : Fin 12 → StateSpace 1 → ℝ → StateSpace 1 := fun i _ _ ↦
    if i = 0 then e0 else if i = 1 then -e0 else 0
  let u : Fin 12 → StateSpace 1 → ℝ := fun i x ↦ f i x 0
  let gradU : Fin 12 → StateSpace 1 → StateSpace 1 := fun i x ↦ gradF i x 0
  let cfg : DMsscaMethod Ω ℝ 12 1 1 :=
    { W := uniformLazyMatrix 12 (1 / 100), α := 1 / 114, β := (1 / 114) ^ 2, xInit := 0,
      gradF := gradF, fHat := proxLinearSurrogate f gradF 1,
      gradFHat := proxLinearSurrogateGrad gradF 1, h := fun _ ↦ 0, g := fun _ ↦ -1,
      ξInit := fun i r ω ↦ ω (Sum.inl (i, r)), ξStep := fun k i ω ↦ ω (Sum.inr (k, i)) }
  obtain ⟨hMem, hUnb, hVar⟩ := dirac0_oracle_props gradF (fun _ _ _ ↦ rfl)
  have hSymm : cfg.W.IsSymm := uniformLazyMatrix_isSymm 12 (1 / 100)
  have hrho : rhoW cfg.W = 1 / 100 := by
    rw [rhoW_uniformLazyMatrix (by norm_num) (1 / 100)]; norm_num
  have hMeas : IsStochasticOracleMeasurable f cfg.gradF := ⟨fun i ↦ by
    fin_cases i
    · exact ((PiLp.continuous_apply 2 _ 0).comp continuous_fst).measurable
    · exact (((PiLp.continuous_apply 2 _ 0).comp continuous_fst).neg).measurable
    all_goals exact measurable_const, fun _ ↦ measurable_const⟩
  have hU_zero : ∀ x : StateSpace 1, globalObjective u cfg.h x = 0 := fun x ↦ by
    rw [globalObjective_def, globalSmooth_def]
    simp [show ∑ i : Fin 12, u i x = 0 by simp [u, f, Finset.sum_ite, Finset.filter_eq'], cfg]
  have huDeriv : ∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x := fun i x ↦ by
    fin_cases i
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_fderiv
        (by ext v; simp [gradU, gradF, e0, EuclideanSpace.inner_single_left])
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).neg).congr_fderiv
        (by ext v; simp [gradU, gradF, e0, EuclideanSpace.inner_single_left])
    all_goals simpa [u, f, gradU, gradF] using hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x
  have hmu : 6 * Real.sqrt 3 * 1 / 12 * (1 + 8 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2)) ≤ 1 := by
    have hsq3 : Real.sqrt 3 ≤ 18 / 10 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hrho]; nlinarith
  have halpha : cfg.α ≤ min (1 / 114) (min ((1 - rhoW cfg.W ^ 2) ^ 2 / (432 * rhoW cfg.W ^ 2))
      (min ((1 - rhoW cfg.W ^ 2) ^ (2 / 3 : ℝ) / (8 * rhoW cfg.W ^ (2 / 3 : ℝ)))
        (min (1 / (6 * 1))
          (1 ^ 2 * (1 - rhoW cfg.W ^ 2) ^ 2 / (48 * 1 ^ 2 * rhoW cfg.W ^ 2))))) := by
    rw [hrho]
    have h1 : (1 - (1 / 100 : ℝ) ^ 2) ^ (1 : ℝ) ≤ (1 - (1 / 100 : ℝ) ^ 2) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h1
    have hden : (1 / 100 : ℝ) ^ (2 / 3 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    exact le_min (by norm_num [cfg]) (le_min (by norm_num [cfg])
      (le_min (by rw [le_div_iff₀ (by positivity)]; nlinarith)
        (le_min (by norm_num [cfg]) (by norm_num [cfg]))))
  have hgr : globalSmoothGrad gradU cfg.xInit = 0 := by
    change (12 : ℝ)⁻¹ • ∑ i : Fin 12, gradU i cfg.xInit = 0
    simp [gradU, gradF, Finset.sum_ite, Finset.filter_eq']
  have hopt : optimalValue u cfg.h cfg.g = 0 := by
    change sInf (globalObjective u cfg.h '' feasibleSet cfg.g) = 0
    rw [show globalObjective u cfg.h '' feasibleSet cfg.g = {0} from by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ hU_zero x, fun hy ↦
        ⟨0, by rw [mem_feasibleSet_iff]; norm_num [cfg], hy ▸ hU_zero 0⟩⟩, csInf_singleton]
  have hgConv : ConvexOn ℝ Set.univ cfg.g := convexOn_const (-1 : ℝ) convex_univ
  have hhConv : ConvexOn ℝ Set.univ cfg.h := convexOn_const (0 : ℝ) convex_univ
  have hSC := isStronglyConvexSurrogate_proxLinearSurrogate f gradF zero_lt_one
  have hprog : 1 ≤ avgIterateProgress cfg P 2 := by
    have hmin : ∀ i ω, xHatIter cfg 0 ω i = -gradU i 0 := fun i ω ↦ by
      rw [xHatIter_zero]
      change argminOn (subproblemObj0 cfg i ω) (feasibleSet cfg.g) = -gradU i 0
      refine argminOn_eq_of_isMinOn (μ := 1) (isClosed_feasibleSet_of_convexOn hgConv)
        (convex_feasibleSet hgConv) ((continuous_iff_continuousAt.mpr fun y ↦
          (hasFDerivAt_initBatchSurrogate (isSurrogateDiff_proxLinearSurrogate f gradF 1)
            i cfg.xInit _ y).continuousAt).add continuous_const)
        zero_lt_one ⟨convex_feasibleSet hgConv, fun _ _ _ _ _ _ ha hb hab ↦
          (strongConvexOn_add_convexOn (strongConvexOn_initBatchSurrogate hSC i cfg.xInit
            (fun r ↦ cfg.ξInit i r ω)) hhConv).2 (mem_univ _) (mem_univ _) ha hb hab⟩
        (by rw [mem_feasibleSet_iff]; norm_num [cfg]) fun y _ ↦ ?_
      have heval : ∀ z : StateSpace 1, subproblemObj0 cfg i ω z =
          f i 0 0 + ⟪gradU i 0, z⟫_ℝ + 1 / 2 * ‖z‖ ^ 2 := fun z ↦ by
        change ((1 : ℕ) : ℝ)⁻¹ * ∑ r : Fin 1, (f i 0 (ω (Sum.inl (i, r))) +
          ⟪gradF i 0 (ω (Sum.inl (i, r))), z - 0⟫_ℝ + 1 / 2 * ‖z - 0‖ ^ 2) + 0 = _
        simp only [Fin.sum_univ_one, Fin.isValue, Nat.cast_one, inv_one, one_mul, sub_zero,
          add_zero]; rfl
      change subproblemObj0 cfg i ω (-gradU i 0) ≤ subproblemObj0 cfg i ω y
      rw [heval y, heval (-gradU i 0), inner_neg_right, norm_neg, real_inner_self_eq_norm_sq]
      have hsq : 0 ≤ 1 / 2 * ‖y + gradU i 0‖ ^ 2 := by positivity
      rw [norm_add_sq_real, real_inner_comm] at hsq; linarith
    have hdelta0 : ∀ ω, ‖deltaVec cfg 0 ω‖ ^ 2 = 2 := fun ω ↦ by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_congr rfl fun i _ ↦ show ‖deltaVec cfg 0 ω i‖ ^ 2 =
          if i = 0 then (1 : ℝ) else if i = 1 then 1 else 0 from by
        change ‖(xHatIter cfg 0 ω - xIter cfg 0 ω) i‖ ^ 2 = _
        rw [PiLp.sub_apply, hmin i ω, xIter_zero, consensusLift_apply]
        simp only [cfg, sub_zero, norm_neg]
        fin_cases i <;> simp [gradU, gradF, e0, EuclideanSpace.single]]
      simp [Finset.sum_ite, Finset.filter_eq']; norm_num
    change 1 ≤ (2 : ℝ)⁻¹ * ∑ k ∈ Finset.range 2, ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    linarith [show ∫ ω, ‖deltaVec cfg 0 ω‖ ^ 2 ∂P = 2 by
        rw [show (fun ω ↦ ‖deltaVec cfg 0 ω‖ ^ 2) = fun _ ↦ (2 : ℝ) from funext hdelta0,
          integral_const]; simp,
      integral_nonneg (μ := P) fun ω ↦ sq_nonneg ‖deltaVec cfg 1 ω‖]
  refine ⟨Ω, inferInstance, P, inferInstance, ν, ⊤, cfg, hSymm, f, u, gradU, fun _ ↦ 0, 1, 1,
    uniformLazyMatrix_isCommunicationNetwork (by norm_num) (by norm_num) (by norm_num),
    infinitePi_isIndependentSampleOracle 12 1 (Measure.dirac 0), hMeas,
    ⟨0, fun y ⟨x, hx⟩ ↦ by rw [← hx, hU_zero]⟩, huDeriv, hUnb, hVar,
    ⟨zero_le_one, hMem, fun _ _ _ ↦ by simp [cfg, gradF]⟩,
    isSurrogateDiff_proxLinearSurrogate f gradF 1, isTangentMatching_proxLinearSurrogate gradF 1,
    hSC, isSmoothSurrogate_proxLinearSurrogate gradF zero_le_one,
    isSurrogateMeasurable_proxLinearSurrogate hMeas, hhConv, hgConv,
    by rw [mem_feasibleSet_iff]; norm_num [cfg], by norm_num [cfg], by norm_num [cfg],
    by norm_num [cfg], by norm_num [cfg], by norm_num [cfg], by rw [hrho]; norm_num,
    by rw [hrho, lamWMax_uniformLazyMatrix_of_nonneg (by norm_num) (by norm_num)],
    hmu, halpha, ?_⟩
  have hsig12 : sigmaBarSq (fun _ : Fin 12 ↦ (0 : ℝ)) = 0 := by
    change ∑ _ : Fin 12, (0 : ℝ) ^ 2 = 0; simp
  rw [hU_zero cfg.xInit, hopt, hgr, norm_zero, hsig12]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self, mul_zero,
    zero_mul, zero_div, add_zero]; linarith [hprog]

/-- Counterexample refuting the printed stationary-gap bound where `L` appears in place of the
surrogate smoothness constant `LHat`: on a 2-node complete network with `W_{ii} = 3/4`,
`W_{ij} = 1/4` (`ρ_W = 1/2`), deterministic quadratic objective `(L/2) ‖x‖²` (`L = 1/10000`),
nonsmooth regularizer `h(x) = ‖x‖`, initialization `x¹ = e₀`, `μ = LHat = 10`, and `α = 1/200`,
all standing assumptions and stepsize thresholds hold, yet the printed right-hand side is strictly
less than `1 / 2 ≤ meanSquaredStationaryGap`. -/
theorem erratum_theorem1_LHat_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ν : Fin 2 → Measure ℝ) (G : SimpleGraph (Fin 2)) (cfg : DMsscaMethod Ω ℝ 2 1 1)
      (hSymm : cfg.W.IsSymm) (f : Fin 2 → StateSpace 1 → ℝ → ℝ)
      (u : Fin 2 → StateSpace 1 → ℝ) (gradU : Fin 2 → StateSpace 1 → StateSpace 1)
      (σ : Fin 2 → ℝ) (L LHat μ : ℝ),
      IsCommunicationNetwork G cfg.W ∧ IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep ∧
      IsStochasticOracleMeasurable f cfg.gradF ∧ IsObjectiveBoundedBelow u cfg.h ∧
      (∀ i x, HasFDerivAt (u i) (innerSL ℝ (gradU i x)) x) ∧
      IsUnbiasedGrad cfg.gradF gradU ν ∧ IsBoundedVariance cfg.gradF gradU ν σ ∧
      IsMeanSquaredSmooth L cfg.gradF ν ∧
      IsSurrogateDiff cfg.fHat cfg.gradFHat ∧ IsTangentMatching cfg.gradF cfg.gradFHat ∧
      IsStronglyConvexSurrogate μ cfg.fHat ∧ IsSmoothSurrogate LHat cfg.gradFHat ∧
      IsSurrogateMeasurable cfg.fHat cfg.gradFHat ∧ ConvexOn ℝ Set.univ cfg.h ∧
      ConvexOn ℝ Set.univ cfg.g ∧ cfg.xInit ∈ feasibleSet cfg.g ∧
      0 < cfg.α ∧ cfg.α < 1 ∧ 0 < cfg.β ∧ cfg.β = cfg.α ^ 2 ∧ cfg.β < 1 ∧
      0 < rhoW cfg.W ∧ rhoW cfg.W = lamWMax cfg.W hSymm ∧
      6 * Real.sqrt 3 * L / 2 * (1 + 8 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2)) ≤ μ ∧
      cfg.α ≤ min (1 / 116) (min ((1 - rhoW cfg.W ^ 2) ^ 2 / (432 * rhoW cfg.W ^ 2))
        (min (((1 - rhoW cfg.W ^ 2) / (24 * rhoW cfg.W)) ^ (2 / 3 : ℝ))
          (min (μ / (6 * L))
            (μ ^ 2 * (1 - rhoW cfg.W ^ 2) ^ 2 / (48 * L ^ 2 * rhoW cfg.W ^ 2))))) ∧
      let Ps : ℝ := 8 * L ^ 2 / μ ^ 2 + 36 * L ^ 2 / (2 * μ ^ 2) +
        288 * L ^ 2 * rhoW cfg.W ^ 2 / (2 * μ ^ 2 * (1 - rhoW cfg.W ^ 2) ^ 2) + 1
      8 * L ^ 2 / 2 * (2 + 9 / 2 + 72 * rhoW cfg.W ^ 2 / (2 * (1 - rhoW cfg.W ^ 2) ^ 2)) *
          (4 / (cfg.α * μ) * (globalObjective u cfg.h cfg.xInit - optimalValue u cfg.h cfg.g)) +
        48 * ‖globalSmoothGrad gradU cfg.xInit‖ ^ 2 / (2 * 2 * (1 - rhoW cfg.W ^ 2)) * Ps +
        48 * sigmaBarSq σ / (2 * 2 * 1 ^ 2 * (1 - rhoW cfg.W ^ 2)) * Ps +
        12 * sigmaBarSq σ / (2 * 2 ^ 2 * 1 * cfg.α ^ 2) * Ps +
        24 * cfg.α ^ 2 * sigmaBarSq σ / 2 * Ps *
          (4 * rhoW cfg.W ^ 2 / (2 * 1 * (1 - rhoW cfg.W ^ 2) ^ 2) + 1 / 2) +
        72 * cfg.α ^ 4 * rhoW cfg.W ^ 2 * sigmaBarSq σ / (2 * (1 - rhoW cfg.W ^ 2)) * Ps +
        192 * cfg.α ^ 6 * rhoW cfg.W ^ 2 * sigmaBarSq σ / (2 * (1 - rhoW cfg.W ^ 2) ^ 2) * Ps <
        meanSquaredStationaryGap cfg gradU P 2 := by
  let Ω := SampleIndex 1 2 → ℝ; let ν : Fin 2 → Measure ℝ := fun _ ↦ Measure.dirac 0
  let P : Measure Ω := Measure.infinitePi fun _ ↦ Measure.dirac 0
  let e0 : StateSpace 1 := EuclideanSpace.single 0 1; let L : ℝ := 1 / 10000; let μ : ℝ := 10
  let f : Fin 2 → StateSpace 1 → ℝ → ℝ := fun _ x _ ↦ L / 2 * ‖x‖ ^ 2
  let gradF : Fin 2 → StateSpace 1 → ℝ → StateSpace 1 := fun _ x _ ↦ L • x
  let u : Fin 2 → StateSpace 1 → ℝ := fun i x ↦ f i x 0
  let gradU : Fin 2 → StateSpace 1 → StateSpace 1 := fun i x ↦ gradF i x 0
  let cfg : DMsscaMethod Ω ℝ 2 1 1 :=
    { W := uniformLazyMatrix 2 (1 / 2), α := 1 / 200, β := (1 / 200) ^ 2, xInit := e0,
      gradF := gradF, fHat := proxLinearSurrogate f gradF μ,
      gradFHat := proxLinearSurrogateGrad gradF μ, h := fun x ↦ ‖x‖, g := fun _ ↦ -1,
      ξInit := fun i r ω ↦ ω (Sum.inl (i, r)), ξStep := fun k i ω ↦ ω (Sum.inr (k, i)) }
  obtain ⟨hMem, hUnb, hVar⟩ := dirac0_oracle_props gradF (fun _ _ _ ↦ rfl)
  have hSymm : cfg.W.IsSymm := uniformLazyMatrix_isSymm 2 (1 / 2)
  have hrho : rhoW cfg.W = 1 / 2 := by rw [rhoW_uniformLazyMatrix (le_refl 2) (1 / 2)]; norm_num
  have hMeas : IsStochasticOracleMeasurable f cfg.gradF := ⟨fun _ ↦
    ((continuous_norm.comp (continuous_fst (X := StateSpace 1))).pow 2 |>.const_mul _).measurable,
    fun _ ↦ ((continuous_fst (X := StateSpace 1)).const_smul L).measurable⟩
  have hU_nn : ∀ x : StateSpace 1, 0 ≤ globalObjective u cfg.h x := fun x ↦ by
    rw [globalObjective_def, globalSmooth_def]
    positivity [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 2))) fun i _ ↦
      show 0 ≤ u i x by dsimp [u, f]; positivity]
  have hBdd : IsObjectiveBoundedBelow u cfg.h := ⟨0, fun y ⟨x, hx⟩ ↦ hx ▸ hU_nn x⟩
  have hMSS : IsMeanSquaredSmooth L cfg.gradF ν := ⟨by norm_num [L], hMem, fun i x y ↦ by
    rw [show ν i = Measure.dirac 0 from rfl, integral_dirac]; dsimp [cfg, gradF]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num [L]), mul_pow]⟩
  have hmu : 6 * Real.sqrt 3 * L / 2 * (1 + 8 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2)) ≤ μ := by
    have hsq3 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hrho]; dsimp only [L, μ]; nlinarith
  have halpha : cfg.α ≤ min (1 / 116) (min ((1 - rhoW cfg.W ^ 2) ^ 2 / (432 * rhoW cfg.W ^ 2))
      (min (((1 - rhoW cfg.W ^ 2) / (24 * rhoW cfg.W)) ^ (2 / 3 : ℝ))
        (min (μ / (6 * L))
          (μ ^ 2 * (1 - rhoW cfg.W ^ 2) ^ 2 / (48 * L ^ 2 * rhoW cfg.W ^ 2))))) := by
    rw [hrho]
    have h1 : ((1 - (1 / 2 : ℝ) ^ 2) / (24 * (1 / 2 : ℝ))) ^ (1 : ℝ) ≤
        ((1 - (1 / 2 : ℝ) ^ 2) / (24 * (1 / 2 : ℝ))) ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h1
    exact le_min (by norm_num [cfg]) (le_min (by norm_num [cfg])
      (le_min (by linarith) (le_min (by norm_num [cfg, L, μ]) (by norm_num [cfg, L, μ]))))
  let c : ℝ := 1 - (1 + L) / 10; let yStar : StateSpace 1 := c • e0
  have hc_pos : 0 < c := by dsimp [c, L]; norm_num
  have hgConv : ConvexOn ℝ Set.univ cfg.g := convexOn_const (-1 : ℝ) convex_univ
  have hhConv : ConvexOn ℝ Set.univ cfg.h := convexOn_norm convex_univ
  have hSC := isStronglyConvexSurrogate_proxLinearSurrogate f gradF (show 0 < μ by norm_num [μ])
  have hxHat0 : ∀ i ω, xHatIter cfg 0 ω i = yStar := fun i ω ↦ by
    rw [xHatIter_zero]
    change argminOn (subproblemObj0 cfg i ω) (feasibleSet cfg.g) = yStar
    refine argminOn_eq_of_isMinOn (μ := μ) (isClosed_feasibleSet_of_convexOn hgConv)
      (convex_feasibleSet hgConv) ((continuous_iff_continuousAt.mpr fun y ↦
        (hasFDerivAt_initBatchSurrogate (isSurrogateDiff_proxLinearSurrogate f gradF μ)
          i cfg.xInit _ y).continuousAt).add continuous_norm)
      (show 0 < μ by norm_num [μ]) ⟨convex_feasibleSet hgConv, fun _ _ _ _ _ _ ha hb hab ↦
        (strongConvexOn_add_convexOn (strongConvexOn_initBatchSurrogate hSC i cfg.xInit
          (fun r ↦ cfg.ξInit i r ω)) hhConv).2 (mem_univ _) (mem_univ _) ha hb hab⟩
      (by rw [mem_feasibleSet_iff]; norm_num [cfg]) fun y _ ↦ ?_
    have heval : ∀ z : StateSpace 1, subproblemObj0 cfg i ω z =
        L / 2 + L * (z 0 - 1) + 5 * (z 0 - 1) ^ 2 + |z 0| := fun z ↦ by
      have he1 : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.single]
      have hzn : ‖z - e0‖ ^ 2 = (z 0 - 1) ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [e0]
      have hzabs : ‖z‖ = |z 0| := by rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
      have hinn : ⟪L • e0, z - e0⟫_ℝ = L * (z 0 - 1) := by
        simp [e0, real_inner_smul_left, inner_sub_right, EuclideanSpace.inner_single_left]; ring
      change ((1 : ℕ) : ℝ)⁻¹ * ∑ _ : Fin 1, (L / 2 * ‖e0‖ ^ 2 + ⟪L • e0, z - e0⟫_ℝ +
        μ / 2 * ‖z - e0‖ ^ 2) + ‖z‖ = _
      simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, he1, one_pow, mul_one, μ]
      rw [hinn, hzn, hzabs]; ring
    change subproblemObj0 cfg i ω yStar ≤ subproblemObj0 cfg i ω y
    rw [heval y, heval yStar]
    have hy0 : yStar 0 = c := by simp [yStar, e0]
    have hdiff : (L / 2 + L * (y 0 - 1) + 5 * (y 0 - 1) ^ 2 + y 0) -
        (L / 2 + L * (yStar 0 - 1) + 5 * (yStar 0 - 1) ^ 2 + yStar 0) =
        5 * (y 0 - c) ^ 2 := by rw [hy0]; dsimp only [c]; ring
    calc L / 2 + L * (yStar 0 - 1) + 5 * (yStar 0 - 1) ^ 2 + |yStar 0|
        = L / 2 + L * (yStar 0 - 1) + 5 * (yStar 0 - 1) ^ 2 + yStar 0 := by
          rw [abs_of_pos (by simpa [hy0] using hc_pos)]
      _ ≤ L / 2 + L * (y 0 - 1) + 5 * (y 0 - 1) ^ 2 + y 0 :=
          sub_nonneg.mp (hdiff.symm ▸ (by positivity : 0 ≤ 5 * (y 0 - c) ^ 2))
      _ ≤ L / 2 + L * (y 0 - 1) + 5 * (y 0 - 1) ^ 2 + |y 0| := by gcongr; exact le_abs_self _
  have hw0 : ∀ i ω, wHatIter cfg 0 ω i = e0 := fun i ω ↦ by
    have hstep : initBatchSurrogateGrad (proxLinearSurrogateGrad gradF μ) i yStar e0
        (fun r ↦ cfg.ξInit i r ω) = -e0 := by
      change ((1 : ℕ) : ℝ)⁻¹ • ∑ _ : Fin 1, (L • e0 + μ • (yStar - e0)) = -e0
      simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul, yStar, c, μ]
      ext j; fin_cases j
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul,
        e0, EuclideanSpace.single]; ring
    change -(initBatchSurrogateGrad (proxLinearSurrogateGrad gradF μ) i
      (xHatIter cfg 0 ω i) e0 (fun r ↦ cfg.ξInit i r ω)) = e0
    rw [hxHat0 i ω, hstep, neg_neg]
  have he1 : ‖e0‖ ^ 2 = 1 := by simp [e0, EuclideanSpace.single]
  have hgap_ge : 1 / 2 ≤ meanSquaredStationaryGap cfg gradU P 2 := by
    have hgs : globalSmoothGrad gradU yStar = (L * c) • e0 := by
      change (2 : ℝ)⁻¹ • ∑ i : Fin 2, gradU i yStar = (L * c) • e0
      rw [Fin.sum_univ_two]; simp only [gradU, gradF, yStar, smul_smul]; module
    have hnorm_ge : 1 ≤ ‖(L * c + 1) • e0‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity [show 0 ≤ L by norm_num [L]]),
        mul_pow, he1, mul_one]
      nlinarith [show 0 ≤ L * c by positivity [show 0 ≤ L by norm_num [L]]]
    have hI0 : ∀ i : Fin 2, 1 ≤
        ∫ ω, ‖globalSmoothGrad gradU (xHatIter cfg 0 ω i) + wHatIter cfg 0 ω i‖ ^ 2 ∂P :=
      fun i ↦ by
        rw [show (fun ω ↦ ‖globalSmoothGrad gradU (xHatIter cfg 0 ω i) +
              wHatIter cfg 0 ω i‖ ^ 2) = fun _ ↦ ‖(L * c + 1) • e0‖ ^ 2 from funext fun ω ↦ by
                rw [hxHat0 i ω, hw0 i ω, hgs]; congr 1; congr 1; module, integral_const]
        simpa using hnorm_ge
    change 1 / 2 ≤ (2 : ℝ)⁻¹ * ∑ i : Fin 2, (2 : ℝ)⁻¹ * ∑ k ∈ Finset.range 2,
      ∫ ω, ‖globalSmoothGrad gradU (xHatIter cfg k ω i) + wHatIter cfg k ω i‖ ^ 2 ∂P
    rw [Fin.sum_univ_two]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    linarith [hI0 0, hI0 1,
      integral_nonneg (μ := P) fun ω ↦
        sq_nonneg ‖globalSmoothGrad gradU (xHatIter cfg 1 ω 0) + wHatIter cfg 1 ω 0‖,
      integral_nonneg (μ := P) fun ω ↦
        sq_nonneg ‖globalSmoothGrad gradU (xHatIter cfg 1 ω 1) + wHatIter cfg 1 ω 1‖]
  have hopt : optimalValue u cfg.h cfg.g = 0 := le_antisymm
    ((optimalValueOn_le (x := 0) hBdd (by rw [mem_feasibleSet_iff]; norm_num [cfg])).trans_eq
      (by simp [globalObjective_def, globalSmooth_def, u, f, cfg]))
    (le_csInf ⟨0, 0, by rw [mem_feasibleSet_iff]; norm_num [cfg],
      by simp [globalObjective_def, globalSmooth_def, u, f, cfg]⟩
      fun _ ⟨x, _, hx⟩ ↦ hx ▸ hU_nn x)
  have hU_init : globalObjective u cfg.h cfg.xInit = L / 2 + 1 := by
    rw [globalObjective_def, globalSmooth_def, Fin.sum_univ_two]
    simp only [cfg, u, f, show ‖e0‖ = 1 by simp [e0, EuclideanSpace.single]]; ring
  have hgr_init : ‖globalSmoothGrad gradU cfg.xInit‖ ^ 2 = L ^ 2 := by
    have hgs_init : globalSmoothGrad gradU cfg.xInit = L • e0 := by
      change (2 : ℝ)⁻¹ • ∑ i : Fin 2, gradU i cfg.xInit = L • e0
      rw [Fin.sum_univ_two]; simp only [cfg, gradU, gradF]; module
    rw [hgs_init, norm_smul, Real.norm_of_nonneg (by norm_num [L]), mul_pow, he1, mul_one]
  refine ⟨Ω, inferInstance, P, inferInstance, ν, ⊤, cfg, hSymm, f, u, gradU, fun _ ↦ 0, L, μ, μ,
    uniformLazyMatrix_isCommunicationNetwork (le_refl 2) (by norm_num) (by norm_num),
    infinitePi_isIndependentSampleOracle 2 1 (Measure.dirac 0), hMeas, hBdd,
    fun _ x ↦ ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (L / 2)).congr_fderiv
      (by ext v; simp [gradU, gradF]; ring), hUnb, hVar, hMSS,
    isSurrogateDiff_proxLinearSurrogate f gradF μ, isTangentMatching_proxLinearSurrogate gradF μ,
    hSC, isSmoothSurrogate_proxLinearSurrogate gradF (show 0 ≤ μ by norm_num [μ]),
    isSurrogateMeasurable_proxLinearSurrogate hMeas, hhConv, hgConv,
    by rw [mem_feasibleSet_iff]; norm_num [cfg], by norm_num [cfg], by norm_num [cfg],
    by norm_num [cfg], by norm_num [cfg], by norm_num [cfg], by rw [hrho]; norm_num,
    by rw [hrho, lamWMax_uniformLazyMatrix_of_nonneg (le_refl 2) (by norm_num)], hmu, halpha, ?_⟩
  have hsig2 : sigmaBarSq (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := by
    change ∑ _ : Fin 2, (0 : ℝ) ^ 2 = 0; simp
  dsimp only; rw [hrho, hU_init, hopt, hgr_init, hsig2]
  simp only [sub_zero, mul_zero, zero_mul, zero_div, add_zero]
  exact (show 8 * L ^ 2 / 2 *
      (2 + 9 / 2 + 72 * (1 / 2 : ℝ) ^ 2 / (2 * (1 - (1 / 2) ^ 2) ^ 2)) *
      (4 / (cfg.α * μ) * (L / 2 + 1)) + 48 * L ^ 2 / (2 * 2 * (1 - (1 / 2 : ℝ) ^ 2)) *
      (8 * L ^ 2 / μ ^ 2 + 36 * L ^ 2 / (2 * μ ^ 2) +
        288 * L ^ 2 * (1 / 2) ^ 2 / (2 * μ ^ 2 * (1 - (1 / 2) ^ 2) ^ 2) + 1) < 1 / 2 by
    norm_num [cfg, L, μ]).trans_le hgap_ge

/-- Exact `T → ∞` limit of the stationary-gap right-hand side retains both the `O(α⁴)` and
`O(α⁶)` variance terms alongside the `O(α²)` term. -/
theorem theorem1_rhs_tendsto_steady_state {n b₀ : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ} {α L μ initObjDiff initGradSq Ps : ℝ} :
    Tendsto (fun T : ℕ ↦
      8 * L ^ 2 / T * (2 + 9 / n + 72 * rhoW W ^ 2 / (n * (1 - rhoW W ^ 2) ^ 2)) *
          (4 / (α * μ) * initObjDiff) +
        48 * initGradSq / (n * T * (1 - rhoW W ^ 2)) * Ps +
        48 * sigmaBarSq σ / (n * T * (b₀ : ℝ) ^ 2 * (1 - rhoW W ^ 2)) * Ps +
        12 * sigmaBarSq σ / (T * n ^ 2 * b₀ * α ^ 2) * Ps +
        24 * α ^ 2 * sigmaBarSq σ / n * Ps *
          (4 * rhoW W ^ 2 / (T * b₀ * (1 - rhoW W ^ 2) ^ 2) + 1 / n) +
        72 * α ^ 4 * rhoW W ^ 2 * sigmaBarSq σ / (n * (1 - rhoW W ^ 2)) * Ps +
        192 * α ^ 6 * rhoW W ^ 2 * sigmaBarSq σ / (n * (1 - rhoW W ^ 2) ^ 2) * Ps)
      atTop
      (𝓝 (24 * α ^ 2 * sigmaBarSq σ / (n : ℝ) ^ 2 * Ps +
        72 * α ^ 4 * rhoW W ^ 2 * sigmaBarSq σ / ((n : ℝ) * (1 - rhoW W ^ 2)) * Ps +
        192 * α ^ 6 * rhoW W ^ 2 * sigmaBarSq σ / ((n : ℝ) * (1 - rhoW W ^ 2) ^ 2) * Ps)) := by
  have h0 (c : ℝ) : Tendsto (fun T : ℕ ↦ c / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht1 := (h0 (8 * L ^ 2 * (2 + 9 / n + 72 * rhoW W ^ 2 / (n * (1 - rhoW W ^ 2) ^ 2)) *
    (4 / (α * μ) * initObjDiff))).congr fun T : ℕ ↦
      show _ = 8 * L ^ 2 / T * (2 + 9 / n + 72 * rhoW W ^ 2 / (n * (1 - rhoW W ^ 2) ^ 2)) *
        (4 / (α * μ) * initObjDiff) by simp only [div_eq_mul_inv]; ring
  have ht2 := (h0 (48 * initGradSq * Ps / (n * (1 - rhoW W ^ 2)))).congr fun T : ℕ ↦
    show _ = 48 * initGradSq / (n * T * (1 - rhoW W ^ 2)) * Ps by
      simp only [div_eq_mul_inv, mul_inv]; ring
  have ht3 := (h0 (48 * sigmaBarSq σ * Ps / (n * (b₀ : ℝ) ^ 2 * (1 - rhoW W ^ 2)))).congr
    fun T : ℕ ↦ show _ = 48 * sigmaBarSq σ / (n * T * (b₀ : ℝ) ^ 2 * (1 - rhoW W ^ 2)) * Ps by
      simp only [div_eq_mul_inv, mul_inv]; ring
  have ht4 := (h0 (12 * sigmaBarSq σ * Ps / (n ^ 2 * b₀ * α ^ 2))).congr fun T : ℕ ↦
    show _ = 12 * sigmaBarSq σ / (T * n ^ 2 * b₀ * α ^ 2) * Ps by
      simp only [div_eq_mul_inv, mul_inv]; ring
  have ht5 : Tendsto (fun T : ℕ ↦ 24 * α ^ 2 * sigmaBarSq σ / n * Ps *
      (4 * rhoW W ^ 2 / (T * b₀ * (1 - rhoW W ^ 2) ^ 2) + 1 / n))
      atTop (𝓝 (24 * α ^ 2 * sigmaBarSq σ / (n : ℝ) ^ 2 * Ps)) := by
    have hin := ((h0 (4 * rhoW W ^ 2 / (b₀ * (1 - rhoW W ^ 2) ^ 2))).congr fun T : ℕ ↦
      show _ = 4 * rhoW W ^ 2 / ((T : ℝ) * b₀ * (1 - rhoW W ^ 2) ^ 2) by
        simp only [div_eq_mul_inv, mul_inv]; ring).add (tendsto_const_nhds (x := 1 / (n : ℝ)))
    rw [zero_add] at hin; rw [show 24 * α ^ 2 * sigmaBarSq σ / (n : ℝ) ^ 2 * Ps =
      24 * α ^ 2 * sigmaBarSq σ / (n : ℝ) * Ps * (1 / (n : ℝ)) by ring]; exact hin.const_mul _
  simpa using ((((ht1.add ht2).add ht3).add ht4).add ht5).add tendsto_const_nhds |>.add
    tendsto_const_nhds

/-- For any connected nontrivial communication matrix (`0 < ρ_W < 1`), nonzero stepsize `α > 0`,
nonzero noise variance `σ̄² > 0`, and positive multiplier `Ps > 0`, the true asymptotic
steady-state bound strictly exceeds the remark's `24 α² σ̄² / n² * Ps`. -/
theorem erratum_steady_state_rhs_strictly_larger {n : ℕ} [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} {σ : Fin n → ℝ} {α Ps : ℝ}
    (hW0 : 0 < rhoW W) (hW1 : rhoW W < 1) (hα : 0 < α) (hσ : 0 < sigmaBarSq σ) (hPs : 0 < Ps) :
    24 * α ^ 2 * sigmaBarSq σ / (n : ℝ) ^ 2 * Ps <
      24 * α ^ 2 * sigmaBarSq σ / (n : ℝ) ^ 2 * Ps +
      72 * α ^ 4 * rhoW W ^ 2 * sigmaBarSq σ / ((n : ℝ) * (1 - rhoW W ^ 2)) * Ps +
      192 * α ^ 6 * rhoW W ^ 2 * sigmaBarSq σ / ((n : ℝ) * (1 - rhoW W ^ 2) ^ 2) * Ps := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h1m : 0 < 1 - rhoW W ^ 2 := sub_pos.mpr (by nlinarith)
  linarith [show 0 < 72 * α ^ 4 * rhoW W ^ 2 * sigmaBarSq σ / ((n : ℝ) * (1 - rhoW W ^ 2)) * Ps
    by positivity, show 0 < 192 * α ^ 6 * rhoW W ^ 2 * sigmaBarSq σ /
      ((n : ℝ) * (1 - rhoW W ^ 2) ^ 2) * Ps by positivity]

end Papers.arxiv_2405_07100
