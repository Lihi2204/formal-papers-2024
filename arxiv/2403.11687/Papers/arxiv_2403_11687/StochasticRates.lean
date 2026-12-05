module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Grazzi, Massimiliano Pontil, and Saverio Salzo, "Nonsmooth Implicit Differentiation:
Deterministic and Stochastic Convergence Rates", arXiv:2403.11687 (v1),
https://arxiv.org/abs/2403.11687v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2403_11687.StochasticBatch

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Nonsmooth Stochastic Implicit Differentiation: General Convergence Rates

Formalizes Assumption `ass:new`, the general stochastic Jacobian-vector product estimator
`nsidEst`, its explicit non-asymptotic MSE bound, and the general convergence rate (`th:nsidrate`)
for `arXiv:2403.11687v1` (Section 5 and Appendix D).

## Main declarations

- `Papers.arxiv_2403_11687.AssNew`: general stochastic assumptions on $(w_t(\lambda))$,
  the linear-system solver $v_k$, and the target vector $y$ (Assumption `ass:new`).
- `Papers.arxiv_2403_11687.nsidEst`: general NSID Jacobian-vector product estimator.
- `Papers.arxiv_2403_11687.nsid_mse_bound`, `Papers.arxiv_2403_11687.nsid_rate_uniform`,
  `Papers.arxiv_2403_11687.nsid_rate`: explicit non-asymptotic MSE bound and general
  convergence rate (Theorem `th:nsidrate`).

## Source correspondence

- `main.tex` (`arXiv:2403.11687v1`):
  - Assumption `ass:new` (lines 566–585): `Papers.arxiv_2403_11687.AssNew`.
  - Theorem `th:nsidrate` (lines 588–599, proof lines 1229–1388):
    `Papers.arxiv_2403_11687.nsidEst`, `Papers.arxiv_2403_11687.nsid_mse_bound`,
    `Papers.arxiv_2403_11687.nsid_rate_uniform`, and `Papers.arxiv_2403_11687.nsid_rate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_11687

open Set Filter Metric MeasureTheory ProbabilityTheory TopologicalSpace Topology
open scoped RealInnerProductSpace ENNReal

/-! ### General Stochastic Assumptions (`ass:new`) and NSID Estimator -/

/-- General stochastic assumptions (`ass:new`) for an approximate fixed-point sequence
$(w_t(\lambda))_{t \in \mathbb{N}}$, a linear-system solver $v_k(u_1, u_2, y)$ driven by an
auxiliary stochastic seed, and a vector $y$ with uniformly bounded conditional second moment
given $w_t(\lambda)$. -/
structure AssNew {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    (C : AssContlip D d m rT rG) (l : Euc m) {Ω Γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Γ] (μ : Measure Ω) where
  /-- Upper bound $\rho_\lambda(t) \ge 0$ on $\mathbb{E}\lVert w_t(\lambda) - w(\lambda)
  \rVert^2$. -/
  rho : ℕ → ℝ
  /-- Conditional MSE decay bound $\sigma_\lambda(k) \ge 0$ for the linear-system solver. -/
  sigma : ℕ → ℝ
  /-- Uniform conditional second-moment bound $b \ge 0$ on $\lVert y \rVert$. -/
  b : ℝ
  rho_nonneg : ∀ t : ℕ, 0 ≤ rho t
  sigma_nonneg : ∀ k : ℕ, 0 ≤ sigma k
  b_nonneg : 0 ≤ b
  tendsto_rho : Tendsto rho atTop (𝓝 0)
  tendsto_sigma : Tendsto sigma atTop (𝓝 0)
  /-- Approximate fixed-point sequence $w_t(\lambda)$. -/
  wSeq : ℕ → Ω → Euc d
  measurable_wSeq : ∀ t : ℕ, Measurable (wSeq t)
  memLp_wSeq : ∀ t : ℕ, MemLp (wSeq t) 2 μ
  mse_wSeq : ∀ t : ℕ, ∫ ω, ‖wSeq t ω - C.fixedPointSol l‖ ^ 2 ∂μ ≤ rho t
  /-- Random target vector $y$ in the implicit Jacobian-vector product. -/
  y : Ω → Euc d
  measurable_y : Measurable y
  memLp_y : MemLp y 2 μ
  condExp_y_sq_le : ∀ t : ℕ,
    μ[fun ω ↦ ‖y ω‖ ^ 2 | MeasurableSpace.comap (wSeq t) inferInstance] ≤ᵐ[μ] fun _ ↦ b ^ 2
  /-- Auxiliary stochastic seed driving the linear-system solver. -/
  solverSeed : Ω → Γ
  measurable_solverSeed : Measurable solverSeed
  /-- Linear-system solver mapping $(k, u_1, u_2, y, \text{seed}) \mapsto v_k(u_1, u_2)$. -/
  vAlg : ℕ → Euc d → Euc d → Euc d → Γ → Euc d
  measurable_vAlg : ∀ k : ℕ,
    Measurable (fun p : Euc d × Euc d × Euc d × Γ ↦ vAlg k p.1 p.2.1 p.2.2.1 p.2.2.2)
  memLp_vAlg : ∀ k : ℕ, ∀ u₁ u₂ yVal : Euc d, MemLp (fun ω ↦ vAlg k u₁ u₂ yVal (solverSeed ω)) 2 μ
  mse_vAlg : ∀ k : ℕ, ∀ u₁ u₂ yVal : Euc d,
    ∫ ω, ‖vAlg k u₁ u₂ yVal (solverSeed ω) - linearSystemSol C l u₁ u₂ yVal‖ ^ 2 ∂μ ≤
      ‖yVal‖ ^ 2 * sigma k

/-- General NSID Jacobian-vector product estimator
$\hat{\jmath} := \partial_2 \bar{\Phi}(w_t(\lambda), \lambda)^\top
v_k(w_t(\lambda), \bar{T}(w_t(\lambda), \lambda))$ using mini-batch $\bm{\xi}^{(1)}$. -/
noncomputable def nsidEst {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace Γ] {μ : Measure Ω} {ξ : Ω → Ξ} (V : AssVariance C μ ξ) {l : Euc m}
    (N : AssNew (Γ := Γ) C l μ) {J : ℕ} (ξ₁ : Fin J → Ω → Ξ) (t k : ℕ) (ω : Ω) : Euc m :=
  let xBatch : Fin J → Ξ := fun j ↦ ξ₁ j ω
  (dPhi₂Bar C V.tHat V.tHatDeriv xBatch (N.wSeq t ω) l).adjoint
    (N.vAlg k (N.wSeq t ω) (tBar V.tHat xBatch (pair2 (N.wSeq t ω) l)) (N.y ω) (N.solverSeed ω))

lemma nsidEst_def {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace Γ] {μ : Measure Ω} {ξ : Ω → Ξ} (V : AssVariance C μ ξ) {l : Euc m}
    (N : AssNew (Γ := Γ) C l μ) {J : ℕ} (ξ₁ : Fin J → Ω → Ξ) (t k : ℕ) :
    nsidEst V N ξ₁ t k = fun ω ↦
      (dPhi₂Bar C V.tHat V.tHatDeriv (fun j ↦ ξ₁ j ω) (N.wSeq t ω) l).adjoint
        (N.vAlg k (N.wSeq t ω) (tBar V.tHat (fun j ↦ ξ₁ j ω) (pair2 (N.wSeq t ω) l))
          (N.y ω) (N.solverSeed ω)) := by rfl

@[simp] lemma nsidEst_apply {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace Γ] {μ : Measure Ω} {ξ : Ω → Ξ} (V : AssVariance C μ ξ) {l : Euc m}
    (N : AssNew (Γ := Γ) C l μ) {J : ℕ} (ξ₁ : Fin J → Ω → Ξ) (t k : ℕ) (ω : Ω) :
    nsidEst V N ξ₁ t k ω =
      (dPhi₂Bar C V.tHat V.tHatDeriv (fun j ↦ ξ₁ j ω) (N.wSeq t ω) l).adjoint
        (N.vAlg k (N.wSeq t ω) (tBar V.tHat (fun j ↦ ξ₁ j ω) (pair2 (N.wSeq t ω) l))
          (N.y ω) (N.solverSeed ω)) := by rfl

/-! ### Continuity, Measurability, and Conditional Expectation Helpers -/

private lemma sq_le_two_sum {x a b : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ a + b) :
    x ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have : x ^ 2 ≤ (a + b) ^ 2 := sq_le_sq' (by linarith) hx
  nlinarith [sq_nonneg (a - b)]

private lemma sq_le_three_sum {x a b c : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ a + b + c) :
    x ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  have : x ^ 2 ≤ (a + b + c) ^ 2 := sq_le_sq' (by linarith) hx
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private lemma nonempty_impConservativeDeriv_contlip {D : Real.OMinimalStructure}
    {d m rT rG : ℕ} (C : AssContlip D d m rT rG) {l : Euc m} (hl : l ∈ C.openLambda) :
    (C.impConservativeDeriv l).Nonempty := by
  obtain ⟨M, hM⟩ := C.nonempty_DPhi (C.fixedPointSol l) hl
  exact ⟨(linv (1 - block₁ M)).comp (block₂ M), M, hM, rfl⟩

private lemma isBounded_impConservativeDeriv_contlip {D : Real.OMinimalStructure}
    {d m rT rG : ℕ} (C : AssContlip D d m rT rG) {l : Euc m} (hl : l ∈ C.openLambda) :
    Bornology.IsBounded (C.impConservativeDeriv l) :=
  (C.isBounded_fixConservativeDeriv l).subset
    (C.impConservativeDeriv_subset_fixConservativeDeriv hl)

private lemma continuous_excess_adjoint_image {d m : ℕ}
    {S : Set (Euc m →L[ℝ] Euc d)} (hSne : S.Nonempty) (hSb : Bornology.IsBounded S) :
    Continuous (fun p : Euc m × Euc d ↦
      excess {p.1} ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint p.2) '' S)) := by
  have hone : ∀ p₁ p₂ : Euc m × Euc d,
      excess {p₁.1} ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint p₁.2) '' S) -
        excess {p₂.1} ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint p₂.2) '' S) ≤
        (1 + setSupNorm S) * dist p₁ p₂ := by
    rintro ⟨a₁, y₁⟩ ⟨a₂, y₂⟩
    rw [excess_singleton_left, excess_singleton_left, sub_le_iff_le_add]
    have hle : Metric.infDist a₁ ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint y₁) '' S) -
        (‖a₁ - a₂‖ + setSupNorm S * ‖y₁ - y₂‖) ≤
        Metric.infDist a₂ ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint y₂) '' S) := by
      refine (Metric.le_infDist (hSne.image _)).mpr ?_
      rintro _ ⟨X, hX, rfl⟩
      have hX_norm : ‖X.adjoint‖ ≤ setSupNorm S :=
        (norm_adjoint X).le.trans (norm_le_setSupNorm hSb hX)
      have h1 : Metric.infDist a₁ ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint y₁) '' S) ≤
          ‖a₁ - X.adjoint y₁‖ := by
        rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hX)
      have htri : ‖a₁ - X.adjoint y₁‖ ≤
          ‖a₁ - a₂‖ + ‖a₂ - X.adjoint y₂‖ + ‖X.adjoint (y₂ - y₁)‖ := by
        calc ‖a₁ - X.adjoint y₁‖ = ‖(a₁ - a₂) + (a₂ - X.adjoint y₂) + X.adjoint (y₂ - y₁)‖ := by
              congr 1; rw [map_sub]; abel
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hadj : ‖X.adjoint (y₂ - y₁)‖ ≤ setSupNorm S * ‖y₁ - y₂‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (by rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hX_norm (norm_nonneg _))
      rw [dist_eq_norm]; linarith
    have ha : ‖a₁ - a₂‖ ≤ dist (a₁, y₁) (a₂, y₂) := by simp [dist_eq_norm]
    have hy : ‖y₁ - y₂‖ ≤ dist (a₁, y₁) (a₂, y₂) := by simp [dist_eq_norm]
    have hsn : 0 ≤ setSupNorm S := setSupNorm_nonneg S
    nlinarith
  let f : Euc m × Euc d → ℝ := fun p ↦
    excess {p.1} ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint p.2) '' S)
  refine (LipschitzWith.of_dist_le_mul (f := f)
    (K := ⟨1 + setSupNorm S, by linarith [setSupNorm_nonneg S]⟩) fun p₁ p₂ ↦ ?_).continuous
  change |f p₁ - f p₂| ≤ (1 + setSupNorm S) * dist p₁ p₂
  rw [abs_sub_le_iff]; exact ⟨hone p₁ p₂, (hone p₂ p₁).trans_eq (by rw [dist_comm])⟩

private lemma measurable_tBar_pair {D : Real.OMinimalStructure} {d m rT rG J : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ξ : Ω → Ξ} (V : AssVariance C μ ξ) (l : Euc m) :
    Measurable (fun p : (Fin J → Ξ) × Euc d ↦ tBar V.tHat p.1 (pair2 p.2 l)) :=
  (Finset.measurable_sum Finset.univ fun j _ ↦ V.measurable_tHat.comp
    (((measurable_pi_apply j).comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_const (a := l))))).const_smul (J : ℝ)⁻¹

private lemma measurable_block₂_tDerivBar_pair {D : Real.OMinimalStructure} {d m rT rG J : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ξ : Ω → Ξ} (V : AssVariance C μ ξ) (l : Euc m) :
    Measurable (fun p : (Fin J → Ξ) × Euc d ↦ block₂ (tDerivBar V.tHatDeriv p.1 (pair2 p.2 l))) :=
  continuous_block₂.measurable.comp
    ((Finset.measurable_sum Finset.univ fun j _ ↦ V.measurable_tHatDeriv.comp
      (((measurable_pi_apply j).comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_const (a := l))))).const_smul (J : ℝ)⁻¹)

private lemma measurable_dPhi₂Bar_pair {D : Real.OMinimalStructure} {d m rT rG J : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ξ : Ω → Ξ} (V : AssVariance C μ ξ) (l : Euc m) :
    Measurable (fun p : (Fin J → Ξ) × Euc d ↦ dPhi₂Bar C V.tHat V.tHatDeriv p.1 p.2 l) := by
  have hgSel := C.measurable_gDerivSel.comp
    ((measurable_tBar_pair (J := J) V l).prodMk
      (@measurable_const (Euc m) ((Fin J → Ξ) × Euc d) _ _ l))
  exact ((ContinuousLinearMap.compL ℝ (Euc m) (Euc d) (Euc d)).continuous₂.measurable.comp
    ((continuous_block₁.measurable.comp hgSel).prodMk
      (measurable_block₂_tDerivBar_pair V l))).add (continuous_block₂.measurable.comp hgSel)

private lemma lintegral_mul_sq_y_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d : ℕ} {w : Ω → Euc d} (hw : Measurable w)
    {y : Ω → Euc d} (hy_meas : Measurable y) (hy : MemLp y 2 μ) {b : ℝ}
    (hcond : μ[fun ω ↦ ‖y ω‖ ^ 2 | MeasurableSpace.comap w inferInstance] ≤ᵐ[μ] fun _ ↦ b ^ 2)
    {φ : Euc d → ℝ} (hφ_meas : Measurable φ) (hφ_nonneg : ∀ u, 0 ≤ φ u)
    (hφ_int : Integrable (fun ω ↦ φ (w ω)) μ) :
    ∫⁻ ω, ENNReal.ofReal (φ (w ω) * ‖y ω‖ ^ 2) ∂μ ≤ ENNReal.ofReal (b ^ 2 * ∫ ω, φ (w ω) ∂μ) := by
  have hm : MeasurableSpace.comap w inferInstance ≤ mΩ := hw.comap_le
  let g : Ω → ℝ := fun ω ↦ ‖y ω‖ ^ 2
  have hg_int : Integrable g μ := (memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable).1 hy
  let fSeq : ℕ → Ω → ℝ := fun n ω ↦ min (φ (w ω)) (n : ℝ)
  have hf_le : ∀ n, ∫⁻ ω, ENNReal.ofReal (fSeq n ω * g ω) ∂μ ≤
      ENNReal.ofReal (b ^ 2 * ∫ ω, φ (w ω) ∂μ) := by
    intro n
    have hfn_w : Measurable[MeasurableSpace.comap w inferInstance] (fSeq n) :=
      (hφ_meas.comp (Measurable.of_comap_le le_rfl)).min measurable_const
    have hfn_meas : Measurable (fSeq n) := hfn_w.mono hm le_rfl
    have hfn_nonneg : ∀ ω, 0 ≤ fSeq n ω := fun ω ↦ le_min (hφ_nonneg (w ω)) (Nat.cast_nonneg n)
    have hfn_bound : ∀ ω, ‖fSeq n ω‖ ≤ (n : ℝ) := fun ω ↦ by
      rw [Real.norm_of_nonneg (hfn_nonneg ω)]; exact min_le_right _ _
    have hfg_int : Integrable (fun ω ↦ fSeq n ω * g ω) μ :=
      hg_int.bdd_mul hfn_meas.aestronglyMeasurable (ae_of_all μ hfn_bound)
    have hpull : μ[fSeq n * g | MeasurableSpace.comap w inferInstance] =ᵐ[μ]
        fSeq n * μ[g | MeasurableSpace.comap w inferInstance] :=
      condExp_stronglyMeasurable_mul_of_bound hm hfn_w.stronglyMeasurable hg_int n
        (ae_of_all μ hfn_bound)
    have hrhs_int : Integrable (fun ω ↦ fSeq n ω * b ^ 2) μ :=
      (integrable_const (b ^ 2)).bdd_mul hfn_meas.aestronglyMeasurable (ae_of_all μ hfn_bound)
    have hmono1 : ∫ ω, fSeq n ω * μ[g | MeasurableSpace.comap w inferInstance] ω ∂μ ≤
        ∫ ω, fSeq n ω * b ^ 2 ∂μ := by
      refine integral_mono_ae (integrable_condExp.congr hpull) hrhs_int ?_
      filter_upwards [hcond] with ω hω; exact mul_le_mul_of_nonneg_left hω (hfn_nonneg ω)
    have hmono2 : ∫ ω, fSeq n ω * b ^ 2 ∂μ ≤ b ^ 2 * ∫ ω, φ (w ω) ∂μ :=
      (integral_mono hrhs_int (hφ_int.mul_const (b ^ 2)) fun ω ↦
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg b)).trans_eq
        (by rw [integral_mul_const, mul_comm])
    rw [← ofReal_integral_eq_lintegral_ofReal hfg_int
      (ae_of_all μ fun ω ↦ mul_nonneg (hfn_nonneg ω) (sq_nonneg _)),
      ← integral_condExp hm]
    have hint_pull : ∫ x, μ[fun ω ↦ fSeq n ω * g ω | MeasurableSpace.comap w inferInstance] x ∂μ =
        ∫ ω, fSeq n ω * μ[g | MeasurableSpace.comap w inferInstance] ω ∂μ :=
      integral_congr_ae hpull
    rw [hint_pull]
    exact ENNReal.ofReal_le_ofReal (hmono1.trans hmono2)
  have hmono_en : ∀ᵐ ω ∂μ, Monotone (fun n ↦ ENNReal.ofReal (fSeq n ω * g ω)) :=
    ae_of_all μ fun ω _ _ hmn ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (min_le_min_left _ (Nat.cast_le.mpr hmn)) (sq_nonneg _))
  have htend : ∀ ω, Tendsto (fun n ↦ ENNReal.ofReal (fSeq n ω * g ω))
      atTop (𝓝 (ENNReal.ofReal (φ (w ω) * g ω))) := by
    intro ω; obtain ⟨K, hK⟩ := exists_nat_ge (φ (w ω))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K] with n hn
    simp [fSeq, min_eq_left (hK.trans (Nat.cast_le.mpr hn))]
  have hmeas_en : ∀ n, AEMeasurable (fun ω ↦ ENNReal.ofReal (fSeq n ω * g ω)) μ := fun n ↦
    (ENNReal.continuous_ofReal.measurable.comp
      (((hφ_meas.comp hw).min measurable_const).mul (hy_meas.norm.pow_const 2))).aemeasurable
  exact le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone hmeas_en hmono_en
    (ae_of_all μ htend)) (Filter.Eventually.of_forall hf_le)

/-! ### Non-Asymptotic Pre-$O$ MSE Bound (`th:nsidrate`) -/

private lemma nsid_pointwise_decomp {D : Real.OMinimalStructure} {d m rT rG J : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ξ : Ω → Ξ} (V : AssVariance C μ ξ) {l : Euc m} (hl : l ∈ C.openLambda)
    {R_Gl R_Tl : ℝ} (hR_Gl : 0 < R_Gl)
    (hG_lip : ∀ u : Euc d,
      excess (C.DG u l) (C.DG (C.tMap (pair2 (C.fixedPointSol l) l)) l) ≤
        (C.lipG + localJumpConstant C.gSeq C.gDerivSeq C.gMap
          (pair2 (C.tMap (pair2 (C.fixedPointSol l) l)) l) / R_Gl) *
          ‖u - C.tMap (pair2 (C.fixedPointSol l) l)‖)
    (hT_lip : ∀ u : Euc d,
      excess (C.DT u l) (C.DT (C.fixedPointSol l) l) ≤
        (C.lipT + localJumpConstant C.tSeq C.tDerivSeq C.tMap
          (pair2 (C.fixedPointSol l) l) / R_Tl) * ‖u - C.fixedPointSol l‖)
    (u yVal : Euc d) (xBatch : Fin J → Ξ) :
    let wStar := C.fixedPointSol l; let TwStar := C.tMap (pair2 wStar l)
    let C_Gl := C.lipG + localJumpConstant C.gSeq C.gDerivSeq C.gMap (pair2 TwStar l) / R_Gl
    let C_Tl := C.lipT + localJumpConstant C.tSeq C.tDerivSeq C.tMap (pair2 wStar l) / R_Tl
    let M_Tl2 := 1 + setSupNorm (C.DT₂ wStar l); let B_Phi2 := setSupNorm (C.DPhi₂ wStar l)
    let κ := (1 - C.q)⁻¹; let uBar := tBar V.tHat xBatch (pair2 u l)
    let vBar := linearSystemSol C l u uBar yVal
    let dPhi2hat := dPhi₂Bar C V.tHat V.tHatDeriv xBatch u l
    ∃ (A₂ : Euc m →L[ℝ] Euc d) (wExact : Euc d),
      A₂.adjoint wExact ∈
        (fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint yVal) '' C.impConservativeDeriv l ∧
      ‖A₂‖ ≤ B_Phi2 ∧
      ‖vBar - wExact‖ ≤ κ ^ 2 * ‖yVal‖ * C_Gl * ‖uBar - C.tMap (pair2 u l)‖ +
        κ ^ 2 * ‖yVal‖ * (C_Gl + C_Tl) * ‖u - wStar‖ ∧
      ‖dPhi2hat - A₂‖ ^ 2 ≤
        3 * ‖block₂ (tDerivBar V.tHatDeriv xBatch (pair2 u l)) -
            block₂ (C.tDerivSel (pair2 u l))‖ ^ 2 +
          3 * (C_Tl + C_Gl * M_Tl2) ^ 2 * ‖u - wStar‖ ^ 2 +
          3 * C_Gl ^ 2 * M_Tl2 ^ 2 * ‖uBar - C.tMap (pair2 u l)‖ ^ 2 := by
  dsimp only
  set wStar : Euc d := C.fixedPointSol l; set TwStar : Euc d := C.tMap (pair2 wStar l)
  set C_Gl : ℝ := C.lipG + localJumpConstant C.gSeq C.gDerivSeq C.gMap (pair2 TwStar l) / R_Gl
  set C_Tl : ℝ := C.lipT + localJumpConstant C.tSeq C.tDerivSeq C.tMap (pair2 wStar l) / R_Tl
  set M_Tl2 : ℝ := 1 + setSupNorm (C.DT₂ wStar l); set B_Phi2 : ℝ := setSupNorm (C.DPhi₂ wStar l)
  set κ : ℝ := (1 - C.q)⁻¹; set uBar : Euc d := tBar V.tHat xBatch (pair2 u l)
  set vBar : Euc d := linearSystemSol C l u uBar yVal
  set dPhi2hat : Euc m →L[ℝ] Euc d := dPhi₂Bar C V.tHat V.tHatDeriv xBatch u l
  have hC_Gl0 : 0 ≤ C_Gl :=
    add_nonneg C.lipG_nonneg (div_nonneg (localJumpConstant_nonneg _ _ _ _) hR_Gl.le)
  obtain ⟨B, hB_mem, hB_dist⟩ := exists_dist_eq_infDist_of_isCompact
    (C.nonempty_DG TwStar hl) (C.isCompact_DG TwStar l) (C.gDerivSel (pair2 uBar l))
  obtain ⟨C', hC_mem, hC_dist⟩ := exists_dist_eq_infDist_of_isCompact
    (C.nonempty_DT wStar hl) (C.isCompact_DT wStar l) (C.tDerivSel (pair2 u l))
  have hB_le : ‖C.gDerivSel (pair2 uBar l) - B‖ ≤ C_Gl * ‖uBar - TwStar‖ := by
    rw [← dist_eq_norm, hB_dist]
    exact (infDist_le_excess (C.isBounded_DG uBar l)
      (C.gDerivSel_mem _ (C.pair2_mem_domain hl))).trans (hG_lip uBar)
  have hC_le : ‖C.tDerivSel (pair2 u l) - C'‖ ≤ C_Tl * ‖u - wStar‖ := by
    rw [← dist_eq_norm, hC_dist]
    exact (infDist_le_excess (C.isBounded_DT u l)
      (C.tDerivSel_mem _ (C.pair2_mem_domain hl))).trans (hT_lip u)
  set M : EucSum d m →L[ℝ] Euc d := B.comp (blockLift C')
  have hM_mem : M ∈ C.DPhi wStar l := mem_compChainLiftSet_iff.mpr ⟨B, hB_mem, C', hC_mem, rfl⟩
  set A₁ : Euc d →L[ℝ] Euc d := block₁ M; set A₂ : Euc m →L[ℝ] Euc d := block₂ M
  have hA₁_le : ‖A₁‖ ≤ C.q :=
    (norm_le_setSupNorm (C.isBounded_DPhi₁ wStar l) (mem_image_of_mem block₁ hM_mem)).trans
      (C.setSupNorm_DPhi₁_le wStar hl)
  have hA₂_le : ‖A₂‖ ≤ B_Phi2 :=
    norm_le_setSupNorm (C.isBounded_DPhi₂ wStar l) (mem_image_of_mem block₂ hM_mem)
  set wExact : Euc d := (linv (1 - A₁)).adjoint yVal
  have hX_adj_mem : A₂.adjoint wExact ∈
      (fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint yVal) '' C.impConservativeDeriv l :=
    ⟨(linv (1 - A₁)).comp A₂, (C.mem_impConservativeDeriv_iff l _).mpr ⟨M, hM_mem, rfl⟩, by
      dsimp only; rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]⟩
  set B₁hat : Euc d →L[ℝ] Euc d := block₁ (C.gDerivSel (pair2 uBar l))
  set C₁hat : Euc d →L[ℝ] Euc d := block₁ (C.tDerivSel (pair2 u l))
  set A₁hat : Euc d →L[ℝ] Euc d := B₁hat.comp C₁hat
  have hA₁hat_le : ‖A₁hat‖ ≤ C.q :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (C.norm_block₁_gDerivSel_le uBar hl) (C.norm_block₁_tDerivSel_le u hl)
        (norm_nonneg _) C.contrG_nonneg).trans_eq (by rw [C.q_def, mul_comm]))
  have huBar_tri : ‖uBar - TwStar‖ ≤ ‖uBar - C.tMap (pair2 u l)‖ + ‖u - wStar‖ := by
    have hlip : ‖C.tMap (pair2 u l) - TwStar‖ ≤ ‖u - wStar‖ := by
      simpa only [dist_eq_norm, TwStar, NNReal.coe_one, one_mul] using
        (C.lipschitzWith_tMap_slice hl).dist_le_mul u wStar
    calc ‖uBar - TwStar‖ = ‖(uBar - C.tMap (pair2 u l)) + (C.tMap (pair2 u l) - TwStar)‖ := by
          congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl hlip)
  have hB₁_diff : ‖B₁hat - block₁ B‖ ≤ C_Gl * ‖uBar - TwStar‖ :=
    (norm_block₁_le (C.gDerivSel (pair2 uBar l) - B)).trans hB_le
  have hB₂_diff : ‖block₂ (C.gDerivSel (pair2 uBar l)) - block₂ B‖ ≤ C_Gl * ‖uBar - TwStar‖ :=
    (norm_block₂_le (C.gDerivSel (pair2 uBar l) - B)).trans hB_le
  have hC₁_diff : ‖C₁hat - block₁ C'‖ ≤ C_Tl * ‖u - wStar‖ :=
    (norm_block₁_le (C.tDerivSel (pair2 u l) - C')).trans hC_le
  have hC₂_diff : ‖block₂ (C.tDerivSel (pair2 u l)) - block₂ C'‖ ≤ C_Tl * ‖u - wStar‖ :=
    (norm_block₂_le (C.tDerivSel (pair2 u l) - C')).trans hC_le
  have hA₁_diff : ‖A₁hat - A₁‖ ≤
      C_Gl * ‖uBar - C.tMap (pair2 u l)‖ + (C_Gl + C_Tl) * ‖u - wStar‖ := by
    have hsub : A₁hat - A₁ =
        (B₁hat - block₁ B).comp C₁hat + (block₁ B).comp (C₁hat - block₁ C') := by
      dsimp only [A₁, M]; rw [block₁_comp_blockLift B C']; ext x; simp [A₁hat]
    have hB1_le1 : ‖block₁ B‖ ≤ 1 :=
      (norm_le_setSupNorm (C.isBounded_DG₁ TwStar l) (mem_image_of_mem block₁ hB_mem)).trans
        ((C.contractive_G TwStar l hl).trans C.contrG_le_one)
    calc ‖A₁hat - A₁‖ ≤ ‖B₁hat - block₁ B‖ * ‖C₁hat‖ + ‖block₁ B‖ * ‖C₁hat - block₁ C'‖ := by
          rw [hsub]; exact (norm_add_le _ _).trans (add_le_add
            (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _))
      _ ≤ (C_Gl * ‖uBar - TwStar‖) * 1 + 1 * (C_Tl * ‖u - wStar‖) :=
          add_le_add (mul_le_mul hB₁_diff (C.norm_block₁_tDerivSel_le_one u hl)
            (norm_nonneg _) (mul_nonneg hC_Gl0 (norm_nonneg _)))
            (mul_le_mul hB1_le1 hC₁_diff (norm_nonneg _) zero_le_one)
      _ ≤ C_Gl * (‖uBar - C.tMap (pair2 u l)‖ + ‖u - wStar‖) + C_Tl * ‖u - wStar‖ := by
          rw [mul_one, one_mul]; gcongr
      _ = _ := by ring
  have hvBar_diff : ‖vBar - wExact‖ ≤
      κ ^ 2 * ‖yVal‖ * C_Gl * ‖uBar - C.tMap (pair2 u l)‖ +
        κ ^ 2 * ‖yVal‖ * (C_Gl + C_Tl) * ‖u - wStar‖ := by
    have hsub_linv : linv (1 - A₁hat.adjoint) - linv (1 - A₁.adjoint) =
        linv (1 - A₁hat.adjoint) * (A₁hat.adjoint - A₁.adjoint) * linv (1 - A₁.adjoint) := by
      rw [linv_sub_linv
        (isUnit_one_sub_of_norm_lt_one _
          (by rw [norm_adjoint]; exact hA₁hat_le.trans_lt C.q_lt_one))
        (isUnit_one_sub_of_norm_lt_one _
          (by rw [norm_adjoint]; exact hA₁_le.trans_lt C.q_lt_one))]
      congr 2; abel
    have hop_le : ‖linv (1 - A₁hat.adjoint) - linv (1 - A₁.adjoint)‖ ≤ κ ^ 2 * ‖A₁hat - A₁‖ := by
      rw [hsub_linv]
      have h1 :=
        norm_linv_one_sub_le (E := Euc d) _ (by rw [norm_adjoint]; exact hA₁hat_le) C.q_lt_one
      have h2 := norm_linv_one_sub_le (E := Euc d) _ (by rw [norm_adjoint]; exact hA₁_le) C.q_lt_one
      have ha : ‖A₁hat.adjoint - A₁.adjoint‖ = ‖A₁hat - A₁‖ := by rw [← map_sub, norm_adjoint]
      have hκ0 : 0 ≤ κ := inv_nonneg.mpr (sub_nonneg.mpr C.q_lt_one.le)
      calc ‖linv (1 - A₁hat.adjoint) * (A₁hat.adjoint - A₁.adjoint) * linv (1 - A₁.adjoint)‖
          ≤ ‖linv (1 - A₁hat.adjoint)‖ * ‖A₁hat.adjoint - A₁.adjoint‖ *
              ‖linv (1 - A₁.adjoint)‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ κ * ‖A₁hat - A₁‖ * κ := by rw [ha]; gcongr
        _ = κ ^ 2 * ‖A₁hat - A₁‖ := by ring
    calc ‖vBar - wExact‖
        = ‖((linv (1 - A₁hat.adjoint) - linv (1 - A₁.adjoint) : Euc d →L[ℝ] Euc d)) yVal‖ := by
            dsimp only [vBar, wExact, A₁hat, B₁hat, C₁hat]
            rw [linearSystemSol_def, ContinuousLinearMap.adjoint_comp, adjoint_linv, map_sub,
              ContinuousLinearMap.adjoint_one, sub_apply]
      _ ≤ (κ ^ 2 * ‖A₁hat - A₁‖) * ‖yVal‖ := (ContinuousLinearMap.le_opNorm _ yVal).trans
            (mul_le_mul_of_nonneg_right hop_le (norm_nonneg _))
      _ ≤ κ ^ 2 * (C_Gl * ‖uBar - C.tMap (pair2 u l)‖ + (C_Gl + C_Tl) * ‖u - wStar‖) * ‖yVal‖ := by
            gcongr
      _ = _ := by ring
  set t2Diff : ℝ :=
    ‖block₂ (tDerivBar V.tHatDeriv xBatch (pair2 u l)) - block₂ (C.tDerivSel (pair2 u l))‖
  have hdPhi2_sq : ‖dPhi2hat - A₂‖ ^ 2 ≤
      3 * t2Diff ^ 2 + 3 * (C_Tl + C_Gl * M_Tl2) ^ 2 * ‖u - wStar‖ ^ 2 +
        3 * C_Gl ^ 2 * M_Tl2 ^ 2 * ‖uBar - C.tMap (pair2 u l)‖ ^ 2 := by
    have hsub : dPhi2hat - A₂ =
        B₁hat.comp (block₂ (tDerivBar V.tHatDeriv xBatch (pair2 u l)) - block₂ C') +
          (B₁hat - block₁ B).comp (block₂ C') +
          (block₂ (C.gDerivSel (pair2 uBar l)) - block₂ B) := by
      dsimp only [A₂, M]; rw [block₂_comp_blockLift B C']
      dsimp only [dPhi2hat, B₁hat, uBar]; rw [dPhi₂Bar_apply]
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply]
      rw [map_sub]; abel
    have hC2_norm : ‖block₂ C'‖ ≤ setSupNorm (C.DT₂ wStar l) :=
      norm_le_setSupNorm (C.isBounded_DT₂ wStar l) (mem_image_of_mem block₂ hC_mem)
    have ht2_tri : ‖block₂ (tDerivBar V.tHatDeriv xBatch (pair2 u l)) - block₂ C'‖ ≤
        t2Diff + C_Tl * ‖u - wStar‖ := by
      calc ‖block₂ (tDerivBar V.tHatDeriv xBatch (pair2 u l)) - block₂ C'‖
          = ‖(block₂ (tDerivBar V.tHatDeriv xBatch (pair2 u l)) -
              block₂ (C.tDerivSel (pair2 u l))) +
              (block₂ (C.tDerivSel (pair2 u l)) - block₂ C')‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl hC₂_diff)
    have hdPhi2_diff : ‖dPhi2hat - A₂‖ ≤
        t2Diff + (C_Tl + C_Gl * M_Tl2) * ‖u - wStar‖ +
          C_Gl * M_Tl2 * ‖uBar - C.tMap (pair2 u l)‖ := by
      have hCM0 : 0 ≤ C_Gl * M_Tl2 :=
        mul_nonneg hC_Gl0 (by linarith [setSupNorm_nonneg (C.DT₂ wStar l)])
      calc ‖dPhi2hat - A₂‖
          ≤ ‖B₁hat‖ * ‖block₂ (tDerivBar V.tHatDeriv xBatch (pair2 u l)) - block₂ C'‖ +
              ‖B₁hat - block₁ B‖ * ‖block₂ C'‖ +
              ‖block₂ (C.gDerivSel (pair2 uBar l)) - block₂ B‖ := by
              rw [hsub]; exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
                (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
                  (ContinuousLinearMap.opNorm_comp_le _ _))) le_rfl)
        _ ≤ 1 * (t2Diff + C_Tl * ‖u - wStar‖) +
              (C_Gl * ‖uBar - TwStar‖) * setSupNorm (C.DT₂ wStar l) + C_Gl * ‖uBar - TwStar‖ :=
              add_le_add (add_le_add (mul_le_mul (C.norm_block₁_gDerivSel_le_one uBar hl) ht2_tri
                (norm_nonneg _) zero_le_one) (mul_le_mul hB₁_diff hC2_norm (norm_nonneg _)
                  (mul_nonneg hC_Gl0 (norm_nonneg _)))) hB₂_diff
        _ = t2Diff + C_Tl * ‖u - wStar‖ + (C_Gl * M_Tl2) * ‖uBar - TwStar‖ := by
              dsimp only [M_Tl2]; ring
        _ ≤ t2Diff + C_Tl * ‖u - wStar‖ +
              (C_Gl * M_Tl2) * (‖uBar - C.tMap (pair2 u l)‖ + ‖u - wStar‖) := by gcongr
        _ = _ := by ring
    exact (sq_le_three_sum (norm_nonneg _) hdPhi2_diff).trans_eq (by ring)
  exact ⟨A₂, wExact, hX_adj_mem, hA₂_le, hvBar_diff, hdPhi2_sq⟩

private lemma excess_singleton_adjoint_sq_le {d m : ℕ}
    {S : Set (Euc m →L[ℝ] Euc d)} {dPhi2hat A₂ : Euc m →L[ℝ] Euc d}
    {vk vBar wExact yVal : Euc d} {B_Phi2 κ e₁ e₂ : ℝ}
    (hA₂_le : ‖A₂‖ ≤ B_Phi2)
    (hX_adj_mem : A₂.adjoint wExact ∈ (fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint yVal) '' S)
    (hvBar_norm : ‖vBar‖ ≤ κ * ‖yVal‖)
    (hvBar_diff : ‖vBar - wExact‖ ≤ κ ^ 2 * ‖yVal‖ * e₁ + κ ^ 2 * ‖yVal‖ * e₂) :
    excess (Set.singleton (dPhi2hat.adjoint vk))
      ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint yVal) '' S) ^ 2 ≤
      (4 * ‖dPhi2hat - A₂‖ ^ 2 + 6 * B_Phi2 ^ 2) * ‖vk - vBar‖ ^ 2 +
        (4 * ‖dPhi2hat - A₂‖ ^ 2 * κ ^ 2 * ‖yVal‖ ^ 2 +
          6 * B_Phi2 ^ 2 * κ ^ 4 * ‖yVal‖ ^ 2 * (e₁ ^ 2 + e₂ ^ 2)) := by
  have hinf_le : excess (Set.singleton (dPhi2hat.adjoint vk))
      ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint yVal) '' S) ≤
      ‖dPhi2hat - A₂‖ * ‖vk‖ + B_Phi2 * ‖vk - wExact‖ := by
    change excess {dPhi2hat.adjoint vk} _ ≤ _
    rw [excess_singleton_left]
    have h1 : Metric.infDist (dPhi2hat.adjoint vk)
        ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint yVal) '' S) ≤
        ‖dPhi2hat.adjoint vk - A₂.adjoint wExact‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hX_adj_mem
    have h2 : ‖dPhi2hat.adjoint vk - A₂.adjoint wExact‖ ≤
        ‖(dPhi2hat - A₂).adjoint vk‖ + ‖A₂.adjoint (vk - wExact)‖ := by
      calc ‖dPhi2hat.adjoint vk - A₂.adjoint wExact‖
          = ‖(dPhi2hat - A₂).adjoint vk + A₂.adjoint (vk - wExact)‖ := by
              congr 1; simp only [map_sub, sub_apply]; abel
        _ ≤ _ := norm_add_le _ _
    have h3 : ‖(dPhi2hat - A₂).adjoint vk‖ ≤ ‖dPhi2hat - A₂‖ * ‖vk‖ :=
      (ContinuousLinearMap.le_opNorm (dPhi2hat - A₂).adjoint vk).trans_eq (by rw [norm_adjoint])
    have h4 : ‖A₂.adjoint (vk - wExact)‖ ≤ B_Phi2 * ‖vk - wExact‖ :=
      (ContinuousLinearMap.le_opNorm A₂.adjoint (vk - wExact)).trans
        (by rw [norm_adjoint]; exact mul_le_mul_of_nonneg_right hA₂_le (norm_nonneg _))
    linarith
  have hvk_sq : ‖vk‖ ^ 2 ≤ 2 * ‖vk - vBar‖ ^ 2 + 2 * κ ^ 2 * ‖yVal‖ ^ 2 := by
    have htri : ‖vk‖ ≤ ‖vk - vBar‖ + κ * ‖yVal‖ := by
      calc ‖vk‖ = ‖(vk - vBar) + vBar‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl hvBar_norm)
    exact (sq_le_two_sum (norm_nonneg _) htri).trans_eq (by ring)
  have hwEx_sq : ‖vk - wExact‖ ^ 2 ≤
      3 * ‖vk - vBar‖ ^ 2 + 3 * κ ^ 4 * ‖yVal‖ ^ 2 * (e₁ ^ 2 + e₂ ^ 2) := by
    have htri : ‖vk - wExact‖ ≤ ‖vk - vBar‖ + κ ^ 2 * ‖yVal‖ * e₁ + κ ^ 2 * ‖yVal‖ * e₂ := by
      calc ‖vk - wExact‖ = ‖(vk - vBar) + (vBar - wExact)‖ := by congr 1; abel
        _ ≤ ‖vk - vBar‖ + (κ ^ 2 * ‖yVal‖ * e₁ + κ ^ 2 * ‖yVal‖ * e₂) :=
            (norm_add_le _ _).trans (add_le_add le_rfl hvBar_diff)
        _ = _ := by ring
    exact (sq_le_three_sum (norm_nonneg _) htri).trans_eq (by ring)
  calc excess (Set.singleton (dPhi2hat.adjoint vk))
        ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint yVal) '' S) ^ 2
      ≤ 2 * ‖dPhi2hat - A₂‖ ^ 2 * ‖vk‖ ^ 2 + 2 * B_Phi2 ^ 2 * ‖vk - wExact‖ ^ 2 :=
          (sq_le_two_sum (excess_nonneg _ _) hinf_le).trans_eq (by ring)
    _ ≤ 2 * ‖dPhi2hat - A₂‖ ^ 2 * (2 * ‖vk - vBar‖ ^ 2 + 2 * κ ^ 2 * ‖yVal‖ ^ 2) +
          2 * B_Phi2 ^ 2 * (3 * ‖vk - vBar‖ ^ 2 + 3 * κ ^ 4 * ‖yVal‖ ^ 2 * (e₁ ^ 2 + e₂ ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left hvk_sq (by positivity))
            (mul_le_mul_of_nonneg_left hwEx_sq (by positivity))
    _ = _ := by ring

private lemma nsid_solver_lintegral_bound {D : Real.OMinimalStructure} {d m rT rG J : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace Γ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ξ}
    (V : AssVariance C μ ξ) {l : Euc m} (hl : l ∈ C.openLambda) (N : AssNew (Γ := Γ) C l μ)
    {R_Gl R_Tl : ℝ} (hR_Gl : 0 < R_Gl)
    (hG_lip : ∀ u : Euc d,
      excess (C.DG u l) (C.DG (C.tMap (pair2 (C.fixedPointSol l) l)) l) ≤
        (C.lipG + localJumpConstant C.gSeq C.gDerivSeq C.gMap
          (pair2 (C.tMap (pair2 (C.fixedPointSol l) l)) l) / R_Gl) *
          ‖u - C.tMap (pair2 (C.fixedPointSol l) l)‖)
    (hT_lip : ∀ u : Euc d,
      excess (C.DT u l) (C.DT (C.fixedPointSol l) l) ≤
        (C.lipT + localJumpConstant C.tSeq C.tDerivSeq C.tMap
          (pair2 (C.fixedPointSol l) l) / R_Tl) * ‖u - C.fixedPointSol l‖)
    (k : ℕ) (u yVal : Euc d) (xBatch : Fin J → Ξ) :
    let wStar := C.fixedPointSol l; let TwStar := C.tMap (pair2 wStar l)
    let C_Gl := C.lipG + localJumpConstant C.gSeq C.gDerivSeq C.gMap (pair2 TwStar l) / R_Gl
    let C_Tl := C.lipT + localJumpConstant C.tSeq C.tDerivSeq C.tMap (pair2 wStar l) / R_Tl
    let M_Tl2 := 1 + setSupNorm (C.DT₂ wStar l); let B_Phi2 := setSupNorm (C.DPhi₂ wStar l)
    let κ := (1 - C.q)⁻¹; let uBar := tBar V.tHat xBatch (pair2 u l)
    ∫⁻ s : Γ, ENNReal.ofReal
      (excess (Set.singleton ((dPhi₂Bar C V.tHat V.tHatDeriv xBatch u l).adjoint
          (N.vAlg k u uBar yVal s)))
        ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint yVal) '' C.impConservativeDeriv l) ^ 2)
      ∂(μ.map N.solverSeed) ≤
      ENNReal.ofReal
        (4 * ‖yVal‖ ^ 2 * (N.sigma k + κ ^ 2) *
          (3 * ‖block₂ (tDerivBar V.tHatDeriv xBatch (pair2 u l)) -
              block₂ (C.tDerivSel (pair2 u l))‖ ^ 2 +
            3 * (C_Tl + C_Gl * M_Tl2) ^ 2 * ‖u - wStar‖ ^ 2 +
            3 * C_Gl ^ 2 * M_Tl2 ^ 2 * ‖uBar - C.tMap (pair2 u l)‖ ^ 2) +
          6 * ‖yVal‖ ^ 2 * B_Phi2 ^ 2 *
            (N.sigma k + κ ^ 4 *
              (C_Gl ^ 2 * ‖uBar - C.tMap (pair2 u l)‖ ^ 2 +
                (C_Gl + C_Tl) ^ 2 * ‖u - wStar‖ ^ 2))) := by
  dsimp only
  obtain ⟨A₂, wExact, hX_adj_mem, hA₂_le, hvBar_diff, hdPhi2_sq⟩ :=
    nsid_pointwise_decomp V hl hR_Gl hG_lip hT_lip u yVal xBatch
  set wStar : Euc d := C.fixedPointSol l; set TwStar : Euc d := C.tMap (pair2 wStar l)
  set C_Gl : ℝ := C.lipG + localJumpConstant C.gSeq C.gDerivSeq C.gMap (pair2 TwStar l) / R_Gl
  set C_Tl : ℝ := C.lipT + localJumpConstant C.tSeq C.tDerivSeq C.tMap (pair2 wStar l) / R_Tl
  set M_Tl2 : ℝ := 1 + setSupNorm (C.DT₂ wStar l); set B_Phi2 : ℝ := setSupNorm (C.DPhi₂ wStar l)
  set κ : ℝ := (1 - C.q)⁻¹; set uBar : Euc d := tBar V.tHat xBatch (pair2 u l)
  set vBar : Euc d := linearSystemSol C l u uBar yVal
  set dPhi2hat : Euc m →L[ℝ] Euc d := dPhi₂Bar C V.tHat V.tHatDeriv xBatch u l
  have hvBar_norm : ‖vBar‖ ≤ κ * ‖yVal‖ := by
    simpa [κ, vBar, div_eq_mul_inv, mul_comm] using norm_linearSystemSol_le C hl u uBar yVal
  let vk : Γ → Euc d := fun s ↦ N.vAlg k u uBar yVal s
  let c₀ : ℝ := 4 * ‖dPhi2hat - A₂‖ ^ 2 + 6 * B_Phi2 ^ 2
  let c₁ : ℝ := 4 * ‖dPhi2hat - A₂‖ ^ 2 * κ ^ 2 * ‖yVal‖ ^ 2 + 6 * B_Phi2 ^ 2 * κ ^ 4 * ‖yVal‖ ^ 2 *
    ((C_Gl * ‖uBar - C.tMap (pair2 u l)‖) ^ 2 + ((C_Gl + C_Tl) * ‖u - wStar‖) ^ 2)
  have hpt : ∀ s : Γ, excess (Set.singleton (dPhi2hat.adjoint (vk s)))
      ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint yVal) '' C.impConservativeDeriv l) ^ 2 ≤
      c₀ * ‖vk s - vBar‖ ^ 2 + c₁ := fun s ↦ by
    refine excess_singleton_adjoint_sq_le hA₂_le hX_adj_mem hvBar_norm ?_
    exact hvBar_diff.trans_eq (by ring)
  have hvk_meas : Measurable vk := (N.measurable_vAlg k).comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hvk_lp : MemLp (fun ω ↦ vk (N.solverSeed ω) - vBar) 2 μ :=
    (N.memLp_vAlg k u uBar yVal).sub (memLp_const vBar)
  have hvk_sub_meas : Measurable (fun s : Γ ↦ ‖vk s - vBar‖ ^ 2) :=
    (hvk_meas.sub_const vBar).norm.pow_const 2
  have hvk_int_map : Integrable (fun s : Γ ↦ ‖vk s - vBar‖ ^ 2) (μ.map N.solverSeed) :=
    (integrable_map_measure hvk_sub_meas.aestronglyMeasurable
      N.measurable_solverSeed.aemeasurable).mpr
      ((memLp_two_iff_integrable_sq_norm hvk_lp.aestronglyMeasurable).1 hvk_lp)
  have hrhs_int_map : Integrable (fun s : Γ ↦ c₀ * ‖vk s - vBar‖ ^ 2 + c₁) (μ.map N.solverSeed) :=
    (hvk_int_map.const_mul c₀).add (integrable_const c₁)
  have hbound_int : ∫ s : Γ, (c₀ * ‖vk s - vBar‖ ^ 2 + c₁) ∂(μ.map N.solverSeed) ≤
      4 * ‖yVal‖ ^ 2 * (N.sigma k + κ ^ 2) *
        (3 * ‖block₂ (tDerivBar V.tHatDeriv xBatch (pair2 u l)) -
            block₂ (C.tDerivSel (pair2 u l))‖ ^ 2 +
          3 * (C_Tl + C_Gl * M_Tl2) ^ 2 * ‖u - wStar‖ ^ 2 +
          3 * C_Gl ^ 2 * M_Tl2 ^ 2 * ‖uBar - C.tMap (pair2 u l)‖ ^ 2) +
        6 * ‖yVal‖ ^ 2 * B_Phi2 ^ 2 * (N.sigma k + κ ^ 4 *
          (C_Gl ^ 2 * ‖uBar - C.tMap (pair2 u l)‖ ^ 2 + (C_Gl + C_Tl) ^ 2 * ‖u - wStar‖ ^ 2)) := by
    have hint_eq : ∫ s : Γ, (c₀ * ‖vk s - vBar‖ ^ 2 + c₁) ∂(μ.map N.solverSeed) =
        c₀ * (∫ ω, ‖vk (N.solverSeed ω) - vBar‖ ^ 2 ∂μ) + c₁ := by
      rw [integral_add (hvk_int_map.const_mul c₀) (integrable_const c₁), integral_const_mul,
        integral_const, Measure.real_def, Measure.map_apply N.measurable_solverSeed
          MeasurableSet.univ, Set.preimage_univ, measure_univ, ENNReal.toReal_one, one_smul,
        integral_map N.measurable_solverSeed.aemeasurable hvk_sub_meas.aestronglyMeasurable]
    have hstep1 : c₀ * (∫ ω, ‖vk (N.solverSeed ω) - vBar‖ ^ 2 ∂μ) + c₁ ≤
        c₀ * (‖yVal‖ ^ 2 * N.sigma k) + c₁ :=
      add_le_add (mul_le_mul_of_nonneg_left (N.mse_vAlg k u uBar yVal)
        (by dsimp only [c₀]; positivity)) le_rfl
    have hstep2 : c₀ * (‖yVal‖ ^ 2 * N.sigma k) + c₁ =
        4 * ‖yVal‖ ^ 2 * (N.sigma k + κ ^ 2) * ‖dPhi2hat - A₂‖ ^ 2 +
          6 * ‖yVal‖ ^ 2 * B_Phi2 ^ 2 * (N.sigma k + κ ^ 4 *
            (C_Gl ^ 2 * ‖uBar - C.tMap (pair2 u l)‖ ^ 2 +
              (C_Gl + C_Tl) ^ 2 * ‖u - wStar‖ ^ 2)) := by dsimp only [c₀, c₁]; ring
    rw [hint_eq]
    refine hstep1.trans (hstep2.symm ▸ add_le_add (mul_le_mul_of_nonneg_left hdPhi2_sq ?_) le_rfl)
    have := N.sigma_nonneg k; positivity
  calc ∫⁻ s : Γ, ENNReal.ofReal
        (excess (Set.singleton (dPhi2hat.adjoint (vk s)))
          ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint yVal) '' C.impConservativeDeriv l) ^ 2)
        ∂(μ.map N.solverSeed)
      ≤ ∫⁻ s : Γ, ENNReal.ofReal (c₀ * ‖vk s - vBar‖ ^ 2 + c₁) ∂(μ.map N.solverSeed) :=
          lintegral_mono fun s ↦ ENNReal.ofReal_le_ofReal (hpt s)
    _ ≤ ENNReal.ofReal _ := by
          rw [← ofReal_integral_eq_lintegral_ofReal hrhs_int_map
            (ae_of_all _ fun _ ↦ by dsimp only [c₀, c₁]; positivity)]
          exact ENNReal.ofReal_le_ofReal hbound_int

private lemma nsid_batch_lintegral_bound {D : Real.OMinimalStructure} {d m rT rG J : ℕ}
    (hJ : 1 ≤ J) {C : AssContlip D d m rT rG} {Ω Ξ Γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] [MeasurableSpace Γ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → Ξ} (V : AssVariance C μ ξ) {l : Euc m} (hl : l ∈ C.Λ)
    (N : AssNew (Γ := Γ) C l μ) {C_Gl C_Tl : ℝ}
    {ξ₁ : Fin J → Ω → Ξ} (hξ₁_meas : ∀ j : Fin J, Measurable (ξ₁ j))
    (hξ₁_indep : iIndepFun ξ₁ μ) (hξ₁_law : ∀ j : Fin J, μ.map (ξ₁ j) = μ.map ξ)
    (k : ℕ) (u yVal : Euc d) :
    let wStar := C.fixedPointSol l
    let TwStar := C.tMap (pair2 wStar l)
    let a_l := ‖wStar - TwStar‖
    let M_Tl2 := 1 + setSupNorm (C.DT₂ wStar l)
    let B_Phi2 := setSupNorm (C.DPhi₂ wStar l)
    let κ := (1 - C.q)⁻¹
    ∫⁻ xBatch : Fin J → Ξ, ENNReal.ofReal
      (4 * ‖yVal‖ ^ 2 * (N.sigma k + κ ^ 2) *
        (3 * ‖block₂ (tDerivBar V.tHatDeriv xBatch (pair2 u l)) -
            block₂ (C.tDerivSel (pair2 u l))‖ ^ 2 +
          3 * (C_Tl + C_Gl * M_Tl2) ^ 2 * ‖u - wStar‖ ^ 2 +
          3 * C_Gl ^ 2 * M_Tl2 ^ 2 * ‖tBar V.tHat xBatch (pair2 u l) - C.tMap (pair2 u l)‖ ^ 2) +
        6 * ‖yVal‖ ^ 2 * B_Phi2 ^ 2 *
          (N.sigma k + κ ^ 4 *
            (C_Gl ^ 2 * ‖tBar V.tHat xBatch (pair2 u l) - C.tMap (pair2 u l)‖ ^ 2 +
              (C_Gl + C_Tl) ^ 2 * ‖u - wStar‖ ^ 2)))
      ∂(μ.map fun ω j ↦ ξ₁ j ω) ≤
      ENNReal.ofReal
        ((12 * (N.sigma k + κ ^ 2) *
            (((min d m : ℝ) * V.sigmaDeriv2) / J +
              (C_Tl + C_Gl * M_Tl2) ^ 2 * ‖u - wStar‖ ^ 2 +
              C_Gl ^ 2 * M_Tl2 ^ 2 *
                (V.sigma1 + 3 * V.sigma2 * (2 * ‖u - wStar‖ ^ 2 + a_l ^ 2)) / J) +
          6 * B_Phi2 ^ 2 *
            (N.sigma k + κ ^ 4 *
              (C_Gl ^ 2 * (V.sigma1 + 3 * V.sigma2 * (2 * ‖u - wStar‖ ^ 2 + a_l ^ 2)) / J +
                (C_Gl + C_Tl) ^ 2 * ‖u - wStar‖ ^ 2))) * ‖yVal‖ ^ 2) := by
  dsimp only
  have hlO : l ∈ C.openLambda := C.subset_O hl
  set wStar : Euc d := C.fixedPointSol l
  set TwStar : Euc d := C.tMap (pair2 wStar l)
  set a_l : ℝ := ‖wStar - TwStar‖
  set M_Tl2 : ℝ := 1 + setSupNorm (C.DT₂ wStar l)
  set B_Phi2 : ℝ := setSupNorm (C.DPhi₂ wStar l)
  set κ : ℝ := (1 - C.q)⁻¹
  have hκ0 : 0 ≤ κ := inv_nonneg.mpr (sub_pos.mpr C.q_lt_one).le
  have hBP2_0 : 0 ≤ B_Phi2 := setSupNorm_nonneg _
  have hMT_0 : 0 ≤ M_Tl2 := by linarith [setSupNorm_nonneg (C.DT₂ wStar l)]
  have hσk0 : 0 ≤ N.sigma k := N.sigma_nonneg k
  have hxBatch_meas : Measurable (fun ω (j : Fin J) ↦ ξ₁ j ω) := measurable_pi_iff.mpr hξ₁_meas
  let t2Sq : (Fin J → Ξ) → ℝ := fun xBatch ↦
    ‖block₂ (tDerivBar V.tHatDeriv xBatch (pair2 u l)) - block₂ (C.tDerivSel (pair2 u l))‖ ^ 2
  let tBarSq : (Fin J → Ξ) → ℝ := fun xBatch ↦
    ‖tBar V.tHat xBatch (pair2 u l) - C.tMap (pair2 u l)‖ ^ 2
  have ht2_meas : Measurable t2Sq :=
    (((measurable_block₂_tDerivBar_pair V l).comp (measurable_id.prodMk measurable_const)).sub_const
      (block₂ (C.tDerivSel (pair2 u l)))).norm.pow_const 2
  have htBar_meas : Measurable tBarSq :=
    (((measurable_tBar_pair V l).comp (measurable_id.prodMk measurable_const)).sub_const
      (C.tMap (pair2 u l))).norm.pow_const 2
  have ht2_lp : MemLp (fun ω ↦ block₂ (tDerivBar V.tHatDeriv (fun j ↦ ξ₁ j ω) (pair2 u l)) -
      block₂ (C.tDerivSel (pair2 u l))) 2 μ :=
    (((ContinuousLinearMap.compL ℝ (Euc m) (EucSum d m) (Euc d)).flip (inr2 d m)).comp_memLp'
      (tDerivBar_memLp V hξ₁_meas hξ₁_law u l)).sub (memLp_const _)
  have htBar_lp : MemLp (fun ω ↦ tBar V.tHat (fun j ↦ ξ₁ j ω) (pair2 u l) -
      C.tMap (pair2 u l)) 2 μ := (tBar_memLp V hξ₁_meas hξ₁_law u l).sub (memLp_const _)
  have ht2_int : Integrable (fun ω ↦ t2Sq (fun j ↦ ξ₁ j ω)) μ :=
    (memLp_two_iff_integrable_sq_norm ht2_lp.aestronglyMeasurable).1 ht2_lp
  have htBar_int : Integrable (fun ω ↦ tBarSq (fun j ↦ ξ₁ j ω)) μ :=
    (memLp_two_iff_integrable_sq_norm htBar_lp.aestronglyMeasurable).1 htBar_lp
  let α₁ : ℝ := 12 * ‖yVal‖ ^ 2 * (N.sigma k + κ ^ 2)
  let α₂ : ℝ := 12 * ‖yVal‖ ^ 2 * (N.sigma k + κ ^ 2) * (C_Gl ^ 2 * M_Tl2 ^ 2) +
    6 * ‖yVal‖ ^ 2 * B_Phi2 ^ 2 * κ ^ 4 * C_Gl ^ 2
  let α₀ : ℝ :=
    12 * ‖yVal‖ ^ 2 * (N.sigma k + κ ^ 2) * ((C_Tl + C_Gl * M_Tl2) ^ 2 * ‖u - wStar‖ ^ 2) +
      6 * ‖yVal‖ ^ 2 * B_Phi2 ^ 2 * (N.sigma k + κ ^ 4 * ((C_Gl + C_Tl) ^ 2 * ‖u - wStar‖ ^ 2))
  have hα₁0 : 0 ≤ α₁ := by dsimp only [α₁]; positivity
  have hα₂0 : 0 ≤ α₂ := by dsimp only [α₂]; positivity
  have hα₀0 : 0 ≤ α₀ := by dsimp only [α₀]; positivity
  have hfg_eq : (fun xBatch : Fin J → Ξ ↦
      4 * ‖yVal‖ ^ 2 * (N.sigma k + κ ^ 2) *
        (3 * ‖block₂ (tDerivBar V.tHatDeriv xBatch (pair2 u l)) -
            block₂ (C.tDerivSel (pair2 u l))‖ ^ 2 +
          3 * (C_Tl + C_Gl * M_Tl2) ^ 2 * ‖u - wStar‖ ^ 2 +
          3 * C_Gl ^ 2 * M_Tl2 ^ 2 * ‖tBar V.tHat xBatch (pair2 u l) - C.tMap (pair2 u l)‖ ^ 2) +
        6 * ‖yVal‖ ^ 2 * B_Phi2 ^ 2 * (N.sigma k + κ ^ 4 *
          (C_Gl ^ 2 * ‖tBar V.tHat xBatch (pair2 u l) - C.tMap (pair2 u l)‖ ^ 2 +
            (C_Gl + C_Tl) ^ 2 * ‖u - wStar‖ ^ 2))) =
      fun xBatch ↦ α₁ * t2Sq xBatch + α₂ * tBarSq xBatch + α₀ := by
    ext xBatch; dsimp only [α₁, α₂, α₀, t2Sq, tBarSq]; ring
  have htot_meas :
      Measurable (fun xBatch : Fin J → Ξ ↦ α₁ * t2Sq xBatch + α₂ * tBarSq xBatch + α₀) :=
    ((measurable_const.mul ht2_meas).add (measurable_const.mul htBar_meas)).add measurable_const
  have htot_int : Integrable (fun ω ↦ α₁ * t2Sq (fun j ↦ ξ₁ j ω) +
      α₂ * tBarSq (fun j ↦ ξ₁ j ω) + α₀) μ :=
    ((ht2_int.const_mul α₁).add (htBar_int.const_mul α₂)).add (integrable_const α₀)
  have hu_tMap_sq : ‖u - C.tMap (pair2 u l)‖ ^ 2 ≤ 3 * (2 * ‖u - wStar‖ ^ 2 + a_l ^ 2) := by
    have hlip : ‖TwStar - C.tMap (pair2 u l)‖ ≤ ‖u - wStar‖ := by
      rw [norm_sub_rev]; simpa only [dist_eq_norm, TwStar, NNReal.coe_one, one_mul] using
        (C.lipschitzWith_tMap_slice hlO).dist_le_mul u wStar
    have htri : ‖u - C.tMap (pair2 u l)‖ ≤ ‖u - wStar‖ + a_l + ‖u - wStar‖ := by
      calc ‖u - C.tMap (pair2 u l)‖
          = ‖(u - wStar) + (wStar - TwStar) + (TwStar - C.tMap (pair2 u l))‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans
              (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl le_rfl)) hlip)
    exact (sq_le_three_sum (norm_nonneg _) htri).trans_eq (by ring)
  have htBar_var : ∫ ω, tBarSq (fun j ↦ ξ₁ j ω) ∂μ ≤
      (V.sigma1 + 3 * V.sigma2 * (2 * ‖u - wStar‖ ^ 2 + a_l ^ 2)) / J :=
    (tBar_var_le hJ V hξ₁_meas hξ₁_indep hξ₁_law u hl).trans (div_le_div_of_nonneg_right
      (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hu_tMap_sq V.sigma2_nonneg).trans_eq
        (by ring))) (Nat.cast_nonneg J))
  have hint_eq : ∫ ω, (α₁ * t2Sq (fun j ↦ ξ₁ j ω) + α₂ * tBarSq (fun j ↦ ξ₁ j ω) + α₀) ∂μ =
      α₁ * ∫ ω, t2Sq (fun j ↦ ξ₁ j ω) ∂μ + α₂ * ∫ ω, tBarSq (fun j ↦ ξ₁ j ω) ∂μ + α₀ := by
    have h1 := integral_add ((ht2_int.const_mul α₁).add (htBar_int.const_mul α₂))
      (integrable_const (μ := μ) α₀)
    have h2 := integral_add (ht2_int.const_mul α₁) (htBar_int.const_mul α₂)
    simp only [Pi.add_apply] at h1 h2
    rw [h1, h2, integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
  have hint_le : ∫ ω, (α₁ * t2Sq (fun j ↦ ξ₁ j ω) + α₂ * tBarSq (fun j ↦ ξ₁ j ω) + α₀) ∂μ ≤
      (12 * (N.sigma k + κ ^ 2) * (((min d m : ℝ) * V.sigmaDeriv2) / J +
          (C_Tl + C_Gl * M_Tl2) ^ 2 * ‖u - wStar‖ ^ 2 + C_Gl ^ 2 * M_Tl2 ^ 2 *
            (V.sigma1 + 3 * V.sigma2 * (2 * ‖u - wStar‖ ^ 2 + a_l ^ 2)) / J) +
        6 * B_Phi2 ^ 2 * (N.sigma k + κ ^ 4 *
          (C_Gl ^ 2 * (V.sigma1 + 3 * V.sigma2 * (2 * ‖u - wStar‖ ^ 2 + a_l ^ 2)) / J +
            (C_Gl + C_Tl) ^ 2 * ‖u - wStar‖ ^ 2))) * ‖yVal‖ ^ 2 := by
    rw [hint_eq]
    refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
        (block₂_tDerivBar_var_le hJ V hξ₁_meas hξ₁_indep hξ₁_law u hl) hα₁0)
      (mul_le_mul_of_nonneg_left htBar_var hα₂0)) le_rfl).trans_eq
      (by dsimp only [α₁, α₂, α₀]; ring)
  simp_rw [congrFun hfg_eq]
  have hmap := lintegral_map (μ := μ)
    (ENNReal.continuous_ofReal.measurable.comp htot_meas) hxBatch_meas
  exact hmap.trans_le ((ofReal_integral_eq_lintegral_ofReal htot_int
    (ae_of_all μ fun _ ↦ by positivity)).symm.trans_le (ENNReal.ofReal_le_ofReal hint_le))

private lemma nsid_mse_bound_at {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace Γ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ξ}
    (V : AssVariance C μ ξ) {l : Euc m} (hl : l ∈ C.Λ) (N : AssNew (Γ := Γ) C l μ)
    {R_Gl R_Tl : ℝ} (hR_Gl : 0 < R_Gl) (_hR_Tl : 0 < R_Tl)
    (hG_lip : ∀ u : Euc d,
      excess (C.DG u l) (C.DG (C.tMap (pair2 (C.fixedPointSol l) l)) l) ≤
        (C.lipG + localJumpConstant C.gSeq C.gDerivSeq C.gMap
          (pair2 (C.tMap (pair2 (C.fixedPointSol l) l)) l) / R_Gl) *
          ‖u - C.tMap (pair2 (C.fixedPointSol l) l)‖)
    (hT_lip : ∀ u : Euc d,
      excess (C.DT u l) (C.DT (C.fixedPointSol l) l) ≤
        (C.lipT + localJumpConstant C.tSeq C.tDerivSeq C.tMap
          (pair2 (C.fixedPointSol l) l) / R_Tl) *
          ‖u - C.fixedPointSol l‖)
    (t k : ℕ) {J : ℕ} (hJ : 1 ≤ J) (ξ₁ : Fin J → Ω → Ξ)
    (hξ₁_meas : ∀ j : Fin J, Measurable (ξ₁ j)) (hξ₁_indep : iIndepFun ξ₁ μ)
    (hξ₁_law : ∀ j : Fin J, μ.map (ξ₁ j) = μ.map ξ)
    (hindep_wy_ξ₁ : IndepFun (fun ω ↦ (N.wSeq t ω, N.y ω)) (fun ω j ↦ ξ₁ j ω) μ)
    (hindep_seed : IndepFun (fun ω ↦ (N.wSeq t ω, N.y ω, fun j ↦ ξ₁ j ω)) N.solverSeed μ) :
    let wStar := C.fixedPointSol l
    let TwStar := C.tMap (pair2 wStar l)
    let C_Gl := C.lipG + localJumpConstant C.gSeq C.gDerivSeq C.gMap (pair2 TwStar l) / R_Gl
    let C_Tl := C.lipT + localJumpConstant C.tSeq C.tDerivSeq C.tMap (pair2 wStar l) / R_Tl
    let a_l := ‖wStar - TwStar‖
    let M_Tl2 := 1 + setSupNorm (C.DT₂ wStar l)
    let B_Phi2 := setSupNorm (C.DPhi₂ wStar l)
    let κ := (1 - C.q)⁻¹
    Integrable (fun ω ↦
      excess ({nsidEst V N ξ₁ t k ω} : Set (Euc m))
        ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint (N.y ω)) '' C.impConservativeDeriv l) ^ 2) μ ∧
    ∫ ω, excess ({nsidEst V N ξ₁ t k ω} : Set (Euc m))
      ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint (N.y ω)) '' C.impConservativeDeriv l) ^ 2 ∂μ ≤
      12 * N.b ^ 2 * (N.sigma k + κ ^ 2) *
        (((min d m : ℝ) * V.sigmaDeriv2) / J +
          (C_Tl + C_Gl * M_Tl2) ^ 2 * N.rho t +
          C_Gl ^ 2 * M_Tl2 ^ 2 * (V.sigma1 + 3 * V.sigma2 * (2 * N.rho t + a_l ^ 2)) / J) +
      6 * N.b ^ 2 * B_Phi2 ^ 2 *
        (N.sigma k + κ ^ 4 *
          (C_Gl ^ 2 * (V.sigma1 + 3 * V.sigma2 * (2 * N.rho t + a_l ^ 2)) / J +
            (C_Gl + C_Tl) ^ 2 * N.rho t)) := by
  dsimp only
  have hlO : l ∈ C.openLambda := C.subset_O hl
  set wStar : Euc d := C.fixedPointSol l
  set TwStar : Euc d := C.tMap (pair2 wStar l)
  set C_Gl : ℝ := C.lipG + localJumpConstant C.gSeq C.gDerivSeq C.gMap (pair2 TwStar l) / R_Gl
  set C_Tl : ℝ := C.lipT + localJumpConstant C.tSeq C.tDerivSeq C.tMap (pair2 wStar l) / R_Tl
  set a_l : ℝ := ‖wStar - TwStar‖
  set M_Tl2 : ℝ := 1 + setSupNorm (C.DT₂ wStar l)
  set B_Phi2 : ℝ := setSupNorm (C.DPhi₂ wStar l)
  set κ : ℝ := (1 - C.q)⁻¹
  have hxBatch_meas : Measurable (fun ω (j : Fin J) ↦ ξ₁ j ω) := measurable_pi_iff.mpr hξ₁_meas
  let W : Ω → Euc d × Euc d := fun ω ↦ (N.wSeq t ω, N.y ω)
  let Ξ₁ : Ω → (Fin J → Ξ) := fun ω j ↦ ξ₁ j ω
  let X : Ω → (Euc d × Euc d) × (Fin J → Ξ) := fun ω ↦ (W ω, Ξ₁ ω)
  have hW_meas : Measurable W := (N.measurable_wSeq t).prodMk N.measurable_y
  have hX_meas : Measurable X := hW_meas.prodMk hxBatch_meas
  have hindep_X_seed : IndepFun X N.solverSeed μ := hindep_seed.comp
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)) measurable_id
  have hprod_XS : μ.map (fun ω ↦ (X ω, N.solverSeed ω)) = (μ.map X).prod (μ.map N.solverSeed) :=
    hindep_X_seed.map_prod_eq_prod_map_map hX_meas.aemeasurable N.measurable_solverSeed.aemeasurable
  have hprod_WΞ₁ : μ.map X = (μ.map W).prod (μ.map Ξ₁) :=
    hindep_wy_ξ₁.map_prod_eq_prod_map_map hW_meas.aemeasurable hxBatch_meas.aemeasurable
  obtain ⟨fRaw, hfRaw⟩ : ∃ f : ((Euc d × Euc d) × (Fin J → Ξ)) × Γ → ℝ, f = fun q ↦
      excess (Set.singleton ((dPhi₂Bar C V.tHat V.tHatDeriv q.1.2 q.1.1.1 l).adjoint
          (N.vAlg k q.1.1.1 (tBar V.tHat q.1.2 (pair2 q.1.1.1 l)) q.1.1.2 q.2)))
        ((fun A : Euc m →L[ℝ] Euc d ↦ A.adjoint q.1.1.2) ''
          C.impConservativeDeriv l) ^ 2 := ⟨_, rfl⟩
  have hfRaw_meas : Measurable fRaw := by
    rw [hfRaw]
    have hq_batch : Measurable (fun q : ((Euc d × Euc d) × (Fin J → Ξ)) × Γ ↦ q.1.2) :=
      measurable_snd.comp measurable_fst
    have hq_u : Measurable (fun q : ((Euc d × Euc d) × (Fin J → Ξ)) × Γ ↦ q.1.1.1) :=
      measurable_fst.comp (measurable_fst.comp measurable_fst)
    have hq_y : Measurable (fun q : ((Euc d × Euc d) × (Fin J → Ξ)) × Γ ↦ q.1.1.2) :=
      measurable_snd.comp (measurable_fst.comp measurable_fst)
    have huBar := (measurable_tBar_pair V l).comp (hq_batch.prodMk hq_u)
    have hdPhi := ContinuousLinearMap.adjoint.continuous.measurable.comp
      ((measurable_dPhi₂Bar_pair V l).comp (hq_batch.prodMk hq_u))
    have hv := (N.measurable_vAlg k).comp (hq_u.prodMk (huBar.prodMk (hq_y.prodMk measurable_snd)))
    exact ((continuous_excess_adjoint_image (nonempty_impConservativeDeriv_contlip C hlO)
      (isBounded_impConservativeDeriv_contlip C hlO)).measurable.comp
        (((ContinuousLinearMap.id ℝ (Euc d →L[ℝ] Euc m)).continuous₂.measurable.comp
          (hdPhi.prodMk hv)).prodMk hq_y)).pow_const 2
  obtain ⟨gMid, hgMid⟩ : ∃ g : (Euc d × Euc d) × (Fin J → Ξ) → ℝ, g = fun q ↦
      4 * ‖q.1.2‖ ^ 2 * (N.sigma k + κ ^ 2) *
        (3 * ‖block₂ (tDerivBar V.tHatDeriv q.2 (pair2 q.1.1 l)) -
            block₂ (C.tDerivSel (pair2 q.1.1 l))‖ ^ 2 +
          3 * (C_Tl + C_Gl * M_Tl2) ^ 2 * ‖q.1.1 - wStar‖ ^ 2 + 3 * C_Gl ^ 2 * M_Tl2 ^ 2 *
            ‖tBar V.tHat q.2 (pair2 q.1.1 l) - C.tMap (pair2 q.1.1 l)‖ ^ 2) +
      6 * ‖q.1.2‖ ^ 2 * B_Phi2 ^ 2 * (N.sigma k + κ ^ 4 *
        (C_Gl ^ 2 * ‖tBar V.tHat q.2 (pair2 q.1.1 l) - C.tMap (pair2 q.1.1 l)‖ ^ 2 +
          (C_Gl + C_Tl) ^ 2 * ‖q.1.1 - wStar‖ ^ 2)) := ⟨_, rfl⟩
  have hgMid_meas : Measurable gMid := by
    rw [hgMid]
    have hq_u : Measurable (fun q : (Euc d × Euc d) × (Fin J → Ξ) ↦ q.1.1) :=
      measurable_fst.comp measurable_fst
    have hq_y : Measurable (fun q : (Euc d × Euc d) × (Fin J → Ξ) ↦ q.1.2) :=
      measurable_snd.comp measurable_fst
    have ht2 := (((measurable_block₂_tDerivBar_pair V l).comp (measurable_snd.prodMk hq_u)).sub
      (continuous_block₂.measurable.comp
        (C.measurable_tDerivSel.comp (hq_u.prodMk (measurable_const (a := l)))))).norm.pow_const 2
    have htBar := (((measurable_tBar_pair V l).comp (measurable_snd.prodMk hq_u)).sub
      ((C.lipschitzWith_tMap_slice hlO).continuous.measurable.comp hq_u)).norm.pow_const 2
    have hy2 := hq_y.norm.pow_const 2
    have hΔ2 := (hq_u.sub_const wStar).norm.pow_const 2
    exact (((hy2.const_mul _).mul_const _).mul
      (((ht2.const_mul _).add (hΔ2.const_mul _)).add (htBar.const_mul _))).add
      (((hy2.const_mul _).mul_const _).mul ((measurable_const (a := N.sigma k)).add
        (((htBar.const_mul _).add (hΔ2.const_mul _)).const_mul _)))
  obtain ⟨φ_w, hφ_def⟩ : ∃ φ : Euc d → ℝ, φ = fun u ↦
      12 * (N.sigma k + κ ^ 2) * (((min d m : ℝ) * V.sigmaDeriv2) / J +
        (C_Tl + C_Gl * M_Tl2) ^ 2 * ‖u - wStar‖ ^ 2 + C_Gl ^ 2 * M_Tl2 ^ 2 *
          (V.sigma1 + 3 * V.sigma2 * (2 * ‖u - wStar‖ ^ 2 + a_l ^ 2)) / J) +
      6 * B_Phi2 ^ 2 * (N.sigma k + κ ^ 4 *
        (C_Gl ^ 2 * (V.sigma1 + 3 * V.sigma2 * (2 * ‖u - wStar‖ ^ 2 + a_l ^ 2)) / J +
          (C_Gl + C_Tl) ^ 2 * ‖u - wStar‖ ^ 2)) := ⟨_, rfl⟩
  have hφ_meas : Measurable φ_w := by
    rw [hφ_def]
    have hΔ2 : Measurable (fun u : Euc d ↦ ‖u - wStar‖ ^ 2) :=
      (measurable_id.sub_const wStar).norm.pow_const 2
    exact (measurable_const.mul (((measurable_const.add (measurable_const.mul hΔ2)).add
      ((measurable_const.mul (measurable_const.add (measurable_const.mul
        ((measurable_const.mul hΔ2).add measurable_const)))).div_const _)))).add
      (measurable_const.mul (measurable_const.add (measurable_const.mul
        (((measurable_const.mul (measurable_const.add (measurable_const.mul
          ((measurable_const.mul hΔ2).add measurable_const)))).div_const _).add
          (measurable_const.mul hΔ2)))))
  have hφ_nonneg : ∀ u, 0 ≤ φ_w u := fun u ↦ by
    rw [hφ_def]; have := N.sigma_nonneg k; have := V.sigmaDeriv2_nonneg
    have := V.sigma1_nonneg; have := V.sigma2_nonneg; positivity
  have hΔ_lp := (N.memLp_wSeq t).sub (memLp_const wStar)
  have hΔ_int : Integrable (fun ω ↦ ‖N.wSeq t ω - wStar‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hΔ_lp.aestronglyMeasurable).1 hΔ_lp
  let c₀ : ℝ :=
    12 * (N.sigma k + κ ^ 2) * (((min d m : ℝ) * V.sigmaDeriv2) / J +
      C_Gl ^ 2 * M_Tl2 ^ 2 * (V.sigma1 + 3 * V.sigma2 * a_l ^ 2) / J) +
    6 * B_Phi2 ^ 2 * (N.sigma k + κ ^ 4 * (C_Gl ^ 2 * (V.sigma1 + 3 * V.sigma2 * a_l ^ 2) / J))
  let c₁ : ℝ := 12 * (N.sigma k + κ ^ 2) *
      ((C_Tl + C_Gl * M_Tl2) ^ 2 + 6 * C_Gl ^ 2 * M_Tl2 ^ 2 * V.sigma2 / J) +
    6 * B_Phi2 ^ 2 * κ ^ 4 * (6 * C_Gl ^ 2 * V.sigma2 / J + (C_Gl + C_Tl) ^ 2)
  have hφ_eq : (fun ω ↦ φ_w (N.wSeq t ω)) = fun ω ↦ c₀ + c₁ * ‖N.wSeq t ω - wStar‖ ^ 2 := by
    ext ω; rw [hφ_def]; dsimp only [c₀, c₁]; ring
  have hφ_int : Integrable (fun ω ↦ φ_w (N.wSeq t ω)) μ := by
    rw [hφ_eq]; exact (integrable_const c₀).add (hΔ_int.const_mul c₁)
  have hφ_int_le : ∫ ω, φ_w (N.wSeq t ω) ∂μ ≤ c₀ + c₁ * N.rho t := by
    have hc₁0 : 0 ≤ c₁ := by
      have := N.sigma_nonneg k; have := V.sigma2_nonneg; dsimp only [c₁]; positivity
    rw [hφ_eq, integral_add (integrable_const c₀) (hΔ_int.const_mul c₁),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (N.mse_wSeq t) hc₁0)
  let rhs : ℝ :=
    12 * N.b ^ 2 * (N.sigma k + κ ^ 2) * (((min d m : ℝ) * V.sigmaDeriv2) / J +
      (C_Tl + C_Gl * M_Tl2) ^ 2 * N.rho t +
      C_Gl ^ 2 * M_Tl2 ^ 2 * (V.sigma1 + 3 * V.sigma2 * (2 * N.rho t + a_l ^ 2)) / J) +
    6 * N.b ^ 2 * B_Phi2 ^ 2 * (N.sigma k + κ ^ 4 *
      (C_Gl ^ 2 * (V.sigma1 + 3 * V.sigma2 * (2 * N.rho t + a_l ^ 2)) / J +
        (C_Gl + C_Tl) ^ 2 * N.rho t))
  have heq_fRaw : (fun ω ↦ excess ({nsidEst V N ξ₁ t k ω} : Set (Euc m))
      ((fun A : Euc m →L[ℝ] Euc d ↦ A.adjoint (N.y ω)) '' C.impConservativeDeriv l) ^ 2) =
      fun ω ↦ fRaw (X ω, N.solverSeed ω) := by ext ω; rw [hfRaw]; rfl
  have hex_meas : Measurable (fun ω ↦ excess ({nsidEst V N ξ₁ t k ω} : Set (Euc m))
      ((fun A : Euc m →L[ℝ] Euc d ↦ A.adjoint (N.y ω)) '' C.impConservativeDeriv l) ^ 2) := by
    rw [heq_fRaw]; exact hfRaw_meas.comp (hX_meas.prodMk N.measurable_solverSeed)
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (excess ({nsidEst V N ξ₁ t k ω} : Set (Euc m))
      ((fun A : Euc m →L[ℝ] Euc d ↦ A.adjoint (N.y ω)) '' C.impConservativeDeriv l) ^ 2) ∂μ ≤
      ENNReal.ofReal rhs := by
    have hmap := lintegral_map (μ := μ) (ENNReal.continuous_ofReal.measurable.comp hfRaw_meas)
      (hX_meas.prodMk N.measurable_solverSeed)
    simp only [Function.comp_apply] at hmap
    simp_rw [congrFun heq_fRaw]
    rw [← hmap, hprod_XS, lintegral_prod (fun q ↦ ENNReal.ofReal (fRaw q))
      (ENNReal.continuous_ofReal.measurable.comp hfRaw_meas).aemeasurable]
    refine (lintegral_mono (g := fun x ↦ ENNReal.ofReal (gMid x)) fun x ↦ ?_).trans ?_
    · rw [hfRaw, hgMid]
      exact nsid_solver_lintegral_bound V hlO N hR_Gl hG_lip hT_lip k x.1.1 x.1.2 x.2
    rw [hprod_WΞ₁, lintegral_prod (fun q ↦ ENNReal.ofReal (gMid q))
      (ENNReal.continuous_ofReal.measurable.comp hgMid_meas).aemeasurable]
    refine (lintegral_mono (g := fun w ↦ ENNReal.ofReal (φ_w w.1 * ‖w.2‖ ^ 2))
      fun w ↦ ?_).trans ?_
    · rw [hgMid, hφ_def]
      exact nsid_batch_lintegral_bound hJ V hl N hξ₁_meas hξ₁_indep hξ₁_law k w.1 w.2
    have hmapW := lintegral_map (μ := μ) (ENNReal.continuous_ofReal.measurable.comp
      ((hφ_meas.comp measurable_fst).mul (measurable_snd.norm.pow_const 2))) hW_meas
    simp only [Function.comp_apply, Pi.mul_apply] at hmapW
    rw [hmapW]
    exact (lintegral_mul_sq_y_le (N.measurable_wSeq t) N.measurable_y N.memLp_y
      (N.condExp_y_sq_le t) hφ_meas hφ_nonneg hφ_int).trans (ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_left hφ_int_le (sq_nonneg N.b)).trans_eq
          (by dsimp only [rhs, c₀, c₁]; ring)))
  have hex_int : Integrable (fun ω ↦ excess ({nsidEst V N ξ₁ t k ω} : Set (Euc m))
      ((fun A : Euc m →L[ℝ] Euc d ↦ A.adjoint (N.y ω)) '' C.impConservativeDeriv l) ^ 2) μ := by
    refine ⟨hex_meas.aestronglyMeasurable, ?_⟩
    have heq_norm : (fun ω ↦ ‖excess ({nsidEst V N ξ₁ t k ω} : Set (Euc m))
        ((fun A : Euc m →L[ℝ] Euc d ↦ A.adjoint (N.y ω)) '' C.impConservativeDeriv l) ^ 2‖ₑ) =
        fun ω ↦ ENNReal.ofReal (excess ({nsidEst V N ξ₁ t k ω} : Set (Euc m))
          ((fun A : Euc m →L[ℝ] Euc d ↦ A.adjoint (N.y ω)) '' C.impConservativeDeriv l) ^ 2) := by
      ext ω; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    change ∫⁻ ω, ‖excess _ _ ^ 2‖ₑ ∂μ < ⊤; rw [heq_norm]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hex_int, ?_⟩
  have hnonneg_rhs : 0 ≤ rhs := by
    have := N.sigma_nonneg k; have := N.rho_nonneg t; have := V.sigmaDeriv2_nonneg
    have := V.sigma1_nonneg; have := V.sigma2_nonneg; dsimp only [rhs]; positivity
  rw [← ENNReal.ofReal_le_ofReal_iff hnonneg_rhs,
    ofReal_integral_eq_lintegral_ofReal hex_int (ae_of_all μ fun _ ↦ sq_nonneg _)]
  exact hlint_le

/-- Explicit non-asymptotic pre-$O$ MSE bound for the general NSID estimator (`th:nsidrate`). -/
theorem nsid_mse_bound {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace Γ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ξ}
    (V : AssVariance C μ ξ) {l : Euc m} (hl : l ∈ C.Λ) (N : AssNew (Γ := Γ) C l μ) :
    let wStar := C.fixedPointSol l; let TwStar := C.tMap (pair2 wStar l)
    let M_Gl := localJumpConstant C.gSeq C.gDerivSeq C.gMap (pair2 TwStar l)
    let M_Tl := localJumpConstant C.tSeq C.tDerivSeq C.tMap (pair2 wStar l)
    let a_l := ‖wStar - TwStar‖; let M_Tl2 := 1 + setSupNorm (C.DT₂ wStar l)
    let B_Phi2 := setSupNorm (C.DPhi₂ wStar l); let κ := (1 - C.q)⁻¹
    ∃ R_Gl > 0, ∃ R_Tl > 0,
      let C_Gl := C.lipG + M_Gl / R_Gl; let C_Tl := C.lipT + M_Tl / R_Tl
      ∀ (t k : ℕ) {J : ℕ}, 1 ≤ J → ∀ (ξ₁ : Fin J → Ω → Ξ),
        (∀ j : Fin J, Measurable (ξ₁ j)) → iIndepFun ξ₁ μ →
        (∀ j : Fin J, μ.map (ξ₁ j) = μ.map ξ) →
        IndepFun (fun ω ↦ (N.wSeq t ω, N.y ω)) (fun ω j ↦ ξ₁ j ω) μ →
        IndepFun (fun ω ↦ (N.wSeq t ω, N.y ω, fun j ↦ ξ₁ j ω)) N.solverSeed μ →
        Integrable (fun ω ↦ excess ({nsidEst V N ξ₁ t k ω} : Set (Euc m))
          ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint (N.y ω)) '' C.impConservativeDeriv l) ^ 2) μ ∧
        ∫ ω, excess ({nsidEst V N ξ₁ t k ω} : Set (Euc m))
          ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint (N.y ω)) '' C.impConservativeDeriv l) ^ 2 ∂μ ≤
          12 * N.b ^ 2 * (N.sigma k + κ ^ 2) * (((min d m : ℝ) * V.sigmaDeriv2) / J +
            (C_Tl + C_Gl * M_Tl2) ^ 2 * N.rho t + C_Gl ^ 2 * M_Tl2 ^ 2 *
              (V.sigma1 + 3 * V.sigma2 * (2 * N.rho t + a_l ^ 2)) / J) +
          6 * N.b ^ 2 * B_Phi2 ^ 2 * (N.sigma k + κ ^ 4 *
            (C_Gl ^ 2 * (V.sigma1 + 3 * V.sigma2 * (2 * N.rho t + a_l ^ 2)) / J +
              (C_Gl + C_Tl) ^ 2 * N.rho t)) := by
  obtain ⟨R_Gl, hR_Gl, R_Tl, hR_Tl, hG_lip, hT_lip⟩ := C.lipgt_bound (C.subset_O hl)
  exact ⟨R_Gl, hR_Gl, R_Tl, hR_Tl, fun t k J hJ ξ₁ h1 h2 h3 h4 h5 ↦
    nsid_mse_bound_at V hl N hR_Gl hR_Tl hG_lip hT_lip t k hJ ξ₁ h1 h2 h3 h4 h5⟩

/-- Uniform version of Theorem `th:nsidrate` yielding a constant `M` independent of
`N : AssNew` across any family with `N.rho t ≤ R_rho`. -/
theorem nsid_rate_uniform {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace Γ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ξ}
    (V : AssVariance C μ ξ) {l : Euc m} (hl : l ∈ C.Λ)
    {R_rho : ℝ} (hR_rho : 0 ≤ R_rho) :
    ∃ M ≥ 0, ∀ (N : AssNew (Γ := Γ) C l μ), (∀ t : ℕ, N.rho t ≤ R_rho) →
      ∀ (t k : ℕ) {J : ℕ}, 1 ≤ J →
        ∀ (ξ₁ : Fin J → Ω → Ξ),
          (∀ j : Fin J, Measurable (ξ₁ j)) →
          iIndepFun ξ₁ μ →
          (∀ j : Fin J, μ.map (ξ₁ j) = μ.map ξ) →
          IndepFun (fun ω ↦ (N.wSeq t ω, N.y ω)) (fun ω j ↦ ξ₁ j ω) μ →
          IndepFun (fun ω ↦ (N.wSeq t ω, N.y ω, fun j ↦ ξ₁ j ω)) N.solverSeed μ →
          Integrable (fun ω ↦
            excess ({nsidEst V N ξ₁ t k ω} : Set (Euc m))
              ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint (N.y ω)) ''
                C.impConservativeDeriv l) ^ 2) μ ∧
          ∫ ω, excess ({nsidEst V N ξ₁ t k ω} : Set (Euc m))
            ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint (N.y ω)) ''
              C.impConservativeDeriv l) ^ 2 ∂μ ≤
            M * N.b ^ 2 * (N.sigma k + (1 - C.q)⁻¹ ^ 4 * ((J : ℝ)⁻¹ + N.rho t)) := by
  obtain ⟨R_Gl, hR_Gl, R_Tl, hR_Tl, hG_lip, hT_lip⟩ := C.lipgt_bound (C.subset_O hl)
  set wStar : Euc d := C.fixedPointSol l
  set TwStar : Euc d := C.tMap (pair2 wStar l)
  set C_Gl : ℝ := C.lipG + localJumpConstant C.gSeq C.gDerivSeq C.gMap (pair2 TwStar l) / R_Gl
  set C_Tl : ℝ := C.lipT + localJumpConstant C.tSeq C.tDerivSeq C.tMap (pair2 wStar l) / R_Tl
  set a_l : ℝ := ‖wStar - TwStar‖
  set M_Tl2 : ℝ := 1 + setSupNorm (C.DT₂ wStar l)
  set B_Phi2 : ℝ := setSupNorm (C.DPhi₂ wStar l)
  set κ : ℝ := (1 - C.q)⁻¹
  have h1q_pos : 0 < 1 - C.q := sub_pos.mpr C.q_lt_one
  have hκ_ge1 : 1 ≤ κ := (one_le_inv₀ h1q_pos).mpr (by linarith [C.q_nonneg])
  have hκ2_le4 : κ ^ 2 ≤ κ ^ 4 := by
    have : 1 ≤ κ ^ 2 := one_le_pow₀ hκ_ge1
    nlinarith [sq_nonneg κ]
  let A₁ : ℝ := (min d m : ℝ) * V.sigmaDeriv2 +
    C_Gl ^ 2 * M_Tl2 ^ 2 * (V.sigma1 + 3 * V.sigma2 * a_l ^ 2)
  let A₂ : ℝ := (C_Tl + C_Gl * M_Tl2) ^ 2 + 6 * C_Gl ^ 2 * M_Tl2 ^ 2 * V.sigma2
  let B₁ : ℝ := C_Gl ^ 2 * (V.sigma1 + 3 * V.sigma2 * a_l ^ 2)
  let B₂ : ℝ := 6 * C_Gl ^ 2 * V.sigma2 + (C_Gl + C_Tl) ^ 2
  have hC_Gl0 : 0 ≤ C_Gl :=
    add_nonneg C.lipG_nonneg (div_nonneg (localJumpConstant_nonneg _ _ _ _) hR_Gl.le)
  have hMT0 : 0 ≤ M_Tl2 := by linarith [setSupNorm_nonneg (C.DT₂ wStar l)]
  have hA₁0 : 0 ≤ A₁ := by
    have := V.sigmaDeriv2_nonneg; have := V.sigma1_nonneg; have := V.sigma2_nonneg
    dsimp only [A₁]; positivity
  have hA₂0 : 0 ≤ A₂ := by have := V.sigma2_nonneg; dsimp only [A₂]; positivity
  have hB₁0 : 0 ≤ B₁ := by
    have := V.sigma1_nonneg; have := V.sigma2_nonneg; dsimp only [B₁]; positivity
  have hB₂0 : 0 ≤ B₂ := by have := V.sigma2_nonneg; dsimp only [B₂]; positivity
  let c₁ := max (A₁ + A₂ * R_rho) (max A₁ A₂)
  let c₂ := max (1 : ℝ) (max B₁ B₂)
  let M : ℝ := 12 * c₁ + 6 * B_Phi2 ^ 2 * c₂
  have hc₁0 : 0 ≤ c₁ := hA₁0.trans ((le_max_left A₁ A₂).trans (le_max_right _ _))
  have hc₂0 : 0 ≤ c₂ := zero_le_one.trans (le_max_left _ _)
  refine ⟨M, by dsimp only [M]; positivity, fun N hN_rho t k J hJ ξ₁ h1 h2 h3 h4 h5 ↦ ?_⟩
  obtain ⟨hint, hbound⟩ :=
    nsid_mse_bound_at V hl N hR_Gl hR_Tl hG_lip hT_lip t k hJ ξ₁ h1 h2 h3 h4 h5
  refine ⟨hint, hbound.trans ?_⟩
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hJ_inv_le : (J : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hJ)
  have hrho_div_le : N.rho t / J ≤ N.rho t := div_le_self (N.rho_nonneg t) (by exact_mod_cast hJ)
  have hσk0 : 0 ≤ N.sigma k := N.sigma_nonneg k
  have hρt0 : 0 ≤ N.rho t := N.rho_nonneg t
  have hterm1 :
      ((min d m : ℝ) * V.sigmaDeriv2) / J + (C_Tl + C_Gl * M_Tl2) ^ 2 * N.rho t +
        C_Gl ^ 2 * M_Tl2 ^ 2 * (V.sigma1 + 3 * V.sigma2 * (2 * N.rho t + a_l ^ 2)) / J ≤
      A₁ * (J : ℝ)⁻¹ + A₂ * N.rho t := by
    rw [show ((min d m : ℝ) * V.sigmaDeriv2) / J + (C_Tl + C_Gl * M_Tl2) ^ 2 * N.rho t +
        C_Gl ^ 2 * M_Tl2 ^ 2 * (V.sigma1 + 3 * V.sigma2 * (2 * N.rho t + a_l ^ 2)) / J =
        A₁ * (J : ℝ)⁻¹ + (C_Tl + C_Gl * M_Tl2) ^ 2 * N.rho t +
          6 * C_Gl ^ 2 * M_Tl2 ^ 2 * V.sigma2 * (N.rho t / J) by dsimp only [A₁]; ring,
      show A₁ * (J : ℝ)⁻¹ + A₂ * N.rho t = A₁ * (J : ℝ)⁻¹ +
        (C_Tl + C_Gl * M_Tl2) ^ 2 * N.rho t + 6 * C_Gl ^ 2 * M_Tl2 ^ 2 * V.sigma2 * N.rho t by
        dsimp only [A₂]; ring]
    have := V.sigma2_nonneg; gcongr
  have hterm2 : C_Gl ^ 2 * (V.sigma1 + 3 * V.sigma2 * (2 * N.rho t + a_l ^ 2)) / J +
      (C_Gl + C_Tl) ^ 2 * N.rho t ≤ max B₁ B₂ * ((J : ℝ)⁻¹ + N.rho t) := by
    have hmax := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left B₁ B₂) (inv_nonneg.mpr hJ_pos.le))
      (mul_le_mul_of_nonneg_right (le_max_right B₁ B₂) hρt0)
    have h12 : B₁ * (J : ℝ)⁻¹ + 6 * C_Gl ^ 2 * V.sigma2 * (N.rho t / J) +
        (C_Gl + C_Tl) ^ 2 * N.rho t ≤ B₁ * (J : ℝ)⁻¹ + B₂ * N.rho t := by
      rw [show B₁ * (J : ℝ)⁻¹ + B₂ * N.rho t =
        B₁ * (J : ℝ)⁻¹ + 6 * C_Gl ^ 2 * V.sigma2 * N.rho t + (C_Gl + C_Tl) ^ 2 * N.rho t by
        dsimp only [B₂]; ring]
      have := V.sigma2_nonneg; gcongr
    rw [show C_Gl ^ 2 * (V.sigma1 + 3 * V.sigma2 * (2 * N.rho t + a_l ^ 2)) / J +
        (C_Gl + C_Tl) ^ 2 * N.rho t = B₁ * (J : ℝ)⁻¹ +
        6 * C_Gl ^ 2 * V.sigma2 * (N.rho t / J) + (C_Gl + C_Tl) ^ 2 * N.rho t by
      dsimp only [B₁]; ring]
    linarith
  have h1 : (N.sigma k + κ ^ 2) * (A₁ * (J : ℝ)⁻¹ + A₂ * N.rho t) ≤
      c₁ * (N.sigma k + κ ^ 4 * ((J : ℝ)⁻¹ + N.rho t)) := by
    have ha : A₁ * (J : ℝ)⁻¹ + A₂ * N.rho t ≤ c₁ := (add_le_add
      (mul_le_mul_of_nonneg_left hJ_inv_le hA₁0) (mul_le_mul_of_nonneg_left (hN_rho t) hA₂0)).trans
      ((by ring : A₁ * 1 + A₂ * R_rho = A₁ + A₂ * R_rho).le.trans (le_max_left _ _))
    have hmax := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left A₁ A₂) (inv_nonneg.mpr hJ_pos.le))
      (mul_le_mul_of_nonneg_right (le_max_right A₁ A₂) hρt0)
    have hb : A₁ * (J : ℝ)⁻¹ + A₂ * N.rho t ≤ c₁ * ((J : ℝ)⁻¹ + N.rho t) :=
      (by linarith : A₁ * (J : ℝ)⁻¹ + A₂ * N.rho t ≤ max A₁ A₂ * ((J : ℝ)⁻¹ + N.rho t)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    calc (N.sigma k + κ ^ 2) * (A₁ * (J : ℝ)⁻¹ + A₂ * N.rho t)
        = N.sigma k * (A₁ * (J : ℝ)⁻¹ + A₂ * N.rho t) +
            κ ^ 2 * (A₁ * (J : ℝ)⁻¹ + A₂ * N.rho t) := by ring
      _ ≤ N.sigma k * c₁ + κ ^ 4 * (c₁ * ((J : ℝ)⁻¹ + N.rho t)) :=
            add_le_add (mul_le_mul_of_nonneg_left ha hσk0)
              (mul_le_mul hκ2_le4 hb (by positivity) (by positivity))
      _ = c₁ * (N.sigma k + κ ^ 4 * ((J : ℝ)⁻¹ + N.rho t)) := by ring
  have h2 : N.sigma k + κ ^ 4 *
        (C_Gl ^ 2 * (V.sigma1 + 3 * V.sigma2 * (2 * N.rho t + a_l ^ 2)) / J +
          (C_Gl + C_Tl) ^ 2 * N.rho t) ≤ c₂ * (N.sigma k + κ ^ 4 * ((J : ℝ)⁻¹ + N.rho t)) := by
    have ha : N.sigma k ≤ c₂ * N.sigma k := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (max B₁ B₂)) hσk0
    have hb :=
      hterm2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (max B₁ B₂)) (by positivity))
    calc _ ≤ c₂ * N.sigma k + κ ^ 4 * (c₂ * ((J : ℝ)⁻¹ + N.rho t)) :=
            add_le_add ha (mul_le_mul_of_nonneg_left hb (by positivity))
      _ = _ := by ring
  have hleft :
      12 * N.b ^ 2 * (N.sigma k + κ ^ 2) * (((min d m : ℝ) * V.sigmaDeriv2) / J +
        (C_Tl + C_Gl * M_Tl2) ^ 2 * N.rho t +
        C_Gl ^ 2 * M_Tl2 ^ 2 * (V.sigma1 + 3 * V.sigma2 * (2 * N.rho t + a_l ^ 2)) / J) ≤
      12 * N.b ^ 2 * (c₁ * (N.sigma k + κ ^ 4 * ((J : ℝ)⁻¹ + N.rho t))) := by
    rw [mul_assoc (12 * N.b ^ 2)]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hterm1 (by positivity)).trans h1)
      (by positivity)
  exact (add_le_add hleft (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq
    (by dsimp only [M]; ring)

/-- **Theorem `th:nsidrate`**: Under `AssContlip`, `AssVariance`, and `AssNew`, there is a
constant $M \ge 0$ independent of $t, k, J, \bm{\xi}^{(1)}$, and $b$ such that for every
$t, k \in \mathbb{N}$ and $J \ge 1$,
$$\mathbb{E}\big[\gap(\hat{\jmath}, \D{w}^{\imp}(\lambda)^\top y)^2\big]
  \le M b^2 \big(\sigma_\lambda(k) + \kappa^4 (J^{-1} + \rho_\lambda(t))\big),$$
where $\kappa = (1 - q)^{-1}$. -/
theorem nsid_rate {D : Real.OMinimalStructure} {d m rT rG : ℕ}
    {C : AssContlip D d m rT rG} {Ω Ξ Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [MeasurableSpace Γ] {μ : Measure Ω} [IsProbabilityMeasure μ] {ξ : Ω → Ξ}
    (V : AssVariance C μ ξ) {l : Euc m} (hl : l ∈ C.Λ) (N : AssNew (Γ := Γ) C l μ) :
    ∃ M ≥ 0, ∀ (t k : ℕ) {J : ℕ}, 1 ≤ J →
      ∀ (ξ₁ : Fin J → Ω → Ξ),
        (∀ j : Fin J, Measurable (ξ₁ j)) →
        iIndepFun ξ₁ μ →
        (∀ j : Fin J, μ.map (ξ₁ j) = μ.map ξ) →
        IndepFun (fun ω ↦ (N.wSeq t ω, N.y ω)) (fun ω j ↦ ξ₁ j ω) μ →
        IndepFun (fun ω ↦ (N.wSeq t ω, N.y ω, fun j ↦ ξ₁ j ω)) N.solverSeed μ →
        ∫ ω, excess ({nsidEst V N ξ₁ t k ω} : Set (Euc m))
          ((fun X : Euc m →L[ℝ] Euc d ↦ X.adjoint (N.y ω)) ''
            C.impConservativeDeriv l) ^ 2 ∂μ ≤
          M * N.b ^ 2 * (N.sigma k + (1 - C.q)⁻¹ ^ 4 * ((J : ℝ)⁻¹ + N.rho t)) := by
  obtain ⟨R₀, hR₀⟩ := N.tendsto_rho.bddAbove_range
  obtain ⟨M, hM0, hrate⟩ := nsid_rate_uniform (Γ := Γ) V hl (le_max_right R₀ 0)
  exact ⟨M, hM0, fun t k J hJ ξ₁ h1 h2 h3 h4 h5 ↦
    (hrate N (fun s ↦ (hR₀ (Set.mem_range_self s)).trans (le_max_left R₀ 0))
      t k hJ ξ₁ h1 h2 h3 h4 h5).2⟩

end Papers.arxiv_2403_11687
