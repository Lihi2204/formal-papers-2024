module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feijie Wu, Xingchen Wang, Yaqing Wang,
   Tianci Liu, Lu Su, Jing Gao, "FIARSE: Model-Heterogeneous Federated Learning via
   Importance-Aware Submodel Extraction", arXiv:2407.19389 (v1),
   https://arxiv.org/abs/2407.19389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2407_19389.ConvergenceTheorem
public import Papers.arxiv_2407_19389.LemmaCounterexamples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Source Counterexamples for Theorem 5.4 and Intended-Domain Witness

Formal disproofs of the un-repaired explicit non-asymptotic convergence bound Theorem 5.4
(`main/convergence.tex` Section 5, `\label{theo:algo}` Eq. (4) `\label{eq:theorem_main}`,
upon which Corollary 5.5 `\label{theorem}` Eq. (5) `\label{eq:corollary}` relies;
`appendix/proof.tex` Appendix C.3 Eqs. (93)–(112)) of `arXiv:2407.19389`
(`arXiv:2407.19389v1`, documented in `README.md#formalization-notes` Erratum 4) using
global `thresholdMask` submodel operators, together with a concrete non-convex intended-domain
witness satisfying all hypotheses of the repaired convergence theorem simultaneously.

## Main declarations

- `Papers.«arxiv-2407.19389».theorem1_unrepaired_false_dropped_clients` and
  `Papers.«arxiv-2407.19389».theorem1_unrepaired_false_missing_K_stepsize`: Erratum 4 disproofs
  for the explicit Theorem 5.4 (`\label{theo:algo}` Eq. (4) `\label{eq:theorem_main}`)
  convergence bound upon which Corollary 5.5 (`\label{theorem}` Eq. (5) `\label{eq:corollary}`)
  relies (`main/convergence.tex` Section 5, `appendix/proof.tex` Appendix C.3 Eqs. (93)–(112)).
- `Papers.«arxiv-2407.19389».exists_joint_fiarse_nondegenerate_witness`: joint non-vacuity of the
  repaired convergence theorem in `Papers.«arxiv-2407.19389».ConvergenceTheorem` on genuinely
  non-convex objectives with global `thresholdMask` operators (see `README.md#formalization-notes`
  Erratum 4).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2407_19389

/-! ### Erratum 4: Theorem 5.4 & Corollary 5.5 (`main/convergence.tex` §5, Appendix C.3) -/

section Erratum3Theorem1

private lemma isProb_fiarseUniformRunMeasure {κ : Type*} [Fintype κ]
    {A : ℕ} (hAN : A ≤ Fintype.card κ) (T : ℕ) :
    IsProbabilityMeasure (fiarseUniformRunMeasure κ A T) :=
  @Measure.pi.instIsProbabilityMeasure _ _ inferInstance (fun _ ↦ inferInstance)
    (fun _ : Fin T ↦ uniformSubsetMeasure κ A)
    (fun _ ↦ isProbabilityMeasure_uniformSubsetMeasure hAN)

private lemma one_div_le_one_div_of_sq_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsq : b ^ 2 ≤ a ^ 2) : 1 / a ≤ 1 / b := by
  rw [one_div_le_one_div ha hb]
  exact (Real.sqrt_sq hb.le).symm.trans_le ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq ha.le))

private lemma one_div_le_one_div_mul_sqrt {m a b : ℝ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 2 * b ≤ m ^ 2) : 1 / m ≤ 1 / (a * Real.sqrt b) :=
  one_div_le_one_div_of_sq_le hm (by positivity) (by rwa [mul_pow, Real.sq_sqrt hb.le])

private lemma hasDerivAt_sub_const {f : ℝ → ℝ} {f' : ℝ} (u c : ℝ)
    (hf : HasDerivAt f f' (u - c)) : HasDerivAt (fun x : ℝ ↦ f (x - c)) f' u := by
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  simpa [Function.comp_def, sub_sub_sub_cancel_right] using
    hf.comp ((continuous_id.sub continuous_const).continuousAt (x := u))

private lemma hasLipschitzGrad_coord2 {f₀ f₀' f₁ f₁' : ℝ → ℝ} {L₀ L₁ L : ℝ}
    (hL : 0 ≤ L) (hL₀_le : L₀ ≤ L) (hL₁_le : L₁ ≤ L)
    (hd₀ : ∀ u, HasDerivAt f₀ (f₀' u) u) (hd₁ : ∀ u, HasDerivAt f₁ (f₁' u) u)
    (hlip₀ : ∀ a b, |f₀' a - f₀' b| ≤ L₀ * |a - b|)
    (hlip₁ : ∀ a b, |f₁' a - f₁' b| ≤ L₁ * |a - b|) :
    TauCeti.HasLipschitzGrad L (fun w : EuclideanSpace ℝ (Fin 2) ↦ f₀ (w 0) + f₁ (w 1))
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ vec2 (f₀' (w 0)) (f₁' (w 1))) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hL, fun w ↦ ?_, fun w v ↦ ?_⟩
  · have hp0 := HasDerivAt.comp_hasFDerivAt (h₂ := f₀) w (hd₀ (w 0))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hp1 := HasDerivAt.comp_hasFDerivAt (h₂ := f₁) w (hd₁ (w 1))
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    refine (hp0.add hp1).congr_fderiv ?_
    ext u; simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]; ring
  · rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _)), mul_pow,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, vec2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 := (hlip₀ (w 0) (v 0)).trans (mul_le_mul_of_nonneg_right hL₀_le (abs_nonneg _))
    have h1 := (hlip₁ (w 1) (v 1)).trans (mul_le_mul_of_nonneg_right hL₁_le (abs_nonneg _))
    have hsq0 := pow_le_pow_left₀ (abs_nonneg _) h0 2
    have hsq1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow, sq_abs] at hsq0 hsq1; linarith

private lemma hasLipschitzGrad_localDip_coord1_sub_ten :
    TauCeti.HasLipschitzGrad 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ localDip (w 1 - 10))
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ vec2 0 (localDipDeriv (w 1 - 10))) := by
  simpa [zero_add] using hasLipschitzGrad_coord2 (L₀ := 0) (L₁ := 1) (L := 1)
    zero_le_one zero_le_one le_rfl (fun u ↦ hasDerivAt_const u 0)
    (fun u ↦ hasDerivAt_sub_const u 10 (hasDerivAt_localDip (u - 10)))
    (fun _ _ ↦ by simp) (fun a b ↦ by
      simpa [show |(a - 10) - (b - 10)| = |a - b| by ring_nf] using
        abs_localDipDeriv_sub_le (a - 10) (b - 10))

private lemma isBlockMaskAligned_fin2_singletons {κ : Type*}
    (Nset : Fin 2 → Finset κ) (M : κ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2))
    (hM : ∀ b i, M i x b = @ite ℝ (i ∈ Nset b) (Classical.propDecidable _) 1 0) :
    IsBlockMaskAligned Finset.univ (fun b : Fin 2 ↦ {b}) Nset M x := by
  rw [isBlockMaskAligned_iff]
  refine ⟨by ext j; fin_cases j <;> simp,
    fun a _ b _ hab ↦ by fin_cases a <;> fin_cases b <;> simp_all, ?_⟩
  intro b _ j hj i; rcases Finset.mem_singleton.mp hj with rfl; exact hM j i

private lemma isMaskedReductionAt_zero_of_eq {κ ι : Type*} [Fintype ι]
    {g M : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {θ : κ → ℝ} {x : EuclideanSpace ℝ ι}
    (h : ∀ i, hadamard (g i x) (M i x) = tcbGrad (g i) (M i) (θ i) x) :
    IsMaskedReductionAt g M θ 0 x := by
  rw [isMaskedReductionAt_iff]
  exact ⟨le_rfl, zero_lt_one, fun i ↦ by rw [h i, sub_self]; simp⟩

/-- Concrete counterexample showing that without blockwise gradient consistency, the un-repaired
multi-round convergence bound fails even with global `thresholdMask` operators: for `N = 2`,
`A = 2`, `d = 2`, `K = 1`, `T = 200000`, `L = 1`, `η_s = 1`, `η_l = 1 / 128`, nonnegative
`1`-smooth objectives `F_0(w) = localDip (w_1)` and `F_1(w) = localDip (w_1 - 10)` (`F_* = 0`),
global masks `M t 0 = thresholdMask 10` and `M t 1 = thresholdMask 0`, and `x_0 = (20, 0)`, every
round leaves `x_t = (20, 0)` fixed with `𝔼[‖∇F(x_t)‖^2] = 1 / 4`, strictly exceeding the
un-repaired upper bound (`< 1 / 4`) for all `t < 200000`. -/
theorem theorem1_unrepaired_false_dropped_clients :
    ∃ (F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (M : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (θ : ℕ → Fin 2 → ℝ) (s : ℕ → EuclideanSpace ℝ (Fin 2) → Finset (Fin 2))
      (B Nset : ℕ → EuclideanSpace ℝ (Fin 2) → Fin 2 → Finset (Fin 2))
      (σSq : ℕ → Fin 2 → ℝ) (x0 : EuclideanSpace ℝ (Fin 2)) (L ηs ηl FStar : ℝ),
      0 < L ∧ 0 < ηs ∧ 0 < ηl ∧ (∀ w, FStar ≤ globalObjective F w) ∧
      (∀ i, TauCeti.HasLipschitzGrad L (F i) (g i)) ∧ (∀ t i, M t i = thresholdMask (θ t i)) ∧
      (∀ t < 200000, ∀ ω : Fin 200000 → Finset (Fin 2),
        ∑ b ∈ s t (fiarseTrajectory s B Nset g M θ 1 ηs ηl x0 ω t), σSq t b ≤ 1 / 4) ∧
      (∀ t < 200000, ∀ ω : Fin 200000 → Finset (Fin 2),
        let xt := fiarseTrajectory s B Nset g M θ 1 ηs ηl x0 ω t
        ∀ b ∈ s t xt, (Nset t xt b).Nonempty) ∧
      (∀ t < 200000, IsMaskedLSmooth L g (M t) (θ t)) ∧
      (∀ t < 200000, ∀ ω : Fin 200000 → Finset (Fin 2),
        let xt := fiarseTrajectory s B Nset g M θ 1 ηs ηl x0 ω t
        IsBoundedBlockVariance (s t xt) (B t xt) (Nset t xt) g (σSq t)) ∧
      (∀ t < 200000, ∀ ω : Fin 200000 → Finset (Fin 2),
        IsMaskedReductionAt g (M t) (θ t) 0 (fiarseTrajectory s B Nset g M θ 1 ηs ηl x0 ω t)) ∧
      (∀ t < 200000, ∀ ω : Fin 200000 → Finset (Fin 2),
        let xt := fiarseTrajectory s B Nset g M θ 1 ηs ηl x0 ω t
        IsBlockMaskAligned (s t xt) (B t xt) (Nset t xt) (M t) xt) ∧
      ηl ≤ 1 / (2 * L * Real.sqrt ((1 : ℝ) * ((1 : ℝ) + 1))) ∧
      ηl ≤ 1 / (6 * L * Real.sqrt (((1 : ℝ) + 1) * (2 : ℝ))) ∧ ηl ≤ ηs / (9 * L) ∧
      ηl ≤ 1 / (12 * L * Real.sqrt ((1 : ℝ) * (2 : ℝ))) ∧
      ηl ≤ (2 : ℝ) / (32 * (1 : ℝ) * (2 : ℝ) * L * ηs) ∧
      ∀ t < 200000,
        (8 * (globalObjective F x0 - FStar) * (2 : ℝ)) /
            (ηs * ηl * (1 : ℝ) * (2 : ℝ) * (200000 : ℝ)) +
          (64 * (2 : ℝ) / (2 : ℝ)) * ηs * ηl * (1 : ℝ) * L * (1 / 4) +
          (32 * (2 : ℝ) / (200000 : ℝ)) * ∑ t' ∈ Finset.range 200000,
            (0 : ℝ) * ∫ ω, ‖fiarseTrajectory s B Nset g M θ 1 ηs ηl x0 ω t'‖ ^ 2
              ∂(fiarseUniformRunMeasure (Fin 2) 2 200000) <
        ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ 1 ηs ηl x0 ω t)‖ ^ 2
          ∂(fiarseUniformRunMeasure (Fin 2) 2 200000) := by
  let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i w ↦
    if i = 0 then localDip (w 1) else localDip (w 1 - 10)
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i w ↦
    if i = 0 then vec2 0 (localDipDeriv (w 1)) else vec2 0 (localDipDeriv (w 1 - 10))
  let θ : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 10 else 0
  let M : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t i ↦ thresholdMask (θ t i)
  let s : ℕ → EuclideanSpace ℝ (Fin 2) → Finset (Fin 2) := fun _ _ ↦ Finset.univ
  let B : ℕ → EuclideanSpace ℝ (Fin 2) → Fin 2 → Finset (Fin 2) := fun _ _ b ↦ {b}
  let Nset : ℕ → EuclideanSpace ℝ (Fin 2) → Fin 2 → Finset (Fin 2) := fun _ _ b ↦
    if b = 0 then Finset.univ else {1}
  let σSq : ℕ → Fin 2 → ℝ := fun _ b ↦ if b = 0 then 0 else 1 / 4
  let x0 : EuclideanSpace ℝ (Fin 2) := vec2 20 0
  have hFsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (F i) (g i) := fun i ↦ by
    fin_cases i
    · simpa [F, g] using hasLipschitzGrad_localDip_coord1
    · simpa [F, g] using hasLipschitzGrad_localDip_coord1_sub_ten
  have htcb0 : ∀ (t : ℕ) (w : EuclideanSpace ℝ (Fin 2)),
      tcbGrad (g 0) (M t 0) (θ t 0) w = 0 := fun t w ↦ by
    refine PiLp.ext fun j ↦ ?_; fin_cases j
    · simp [g, tcbGrad_apply]
    · by_cases hw : (10 : ℝ) ≤ |w 1|
      · simp [tcbGrad_apply, g, M, θ, thresholdMask_apply, hw,
          localDipDeriv_eq_zero_of_abs_ge (le_trans (by norm_num) hw)]
      · simp [tcbGrad_apply, M, θ, thresholdMask_apply, hw]
  have htcb1 : ∀ (t : ℕ) (w : EuclideanSpace ℝ (Fin 2)),
      tcbGrad (g 1) (M t 1) (θ t 1) w = g 1 w := fun _ w ↦ by
    refine PiLp.ext fun j ↦ ?_; fin_cases j <;> simp [g, M, θ, tcbGrad_apply, thresholdMask_apply]
  have hld_neg10 : localDipDeriv (-10) = 0 := localDipDeriv_eq_zero_of_abs_ge (by norm_num)
  have htcb_x0 : ∀ (t : ℕ) (i : Fin 2), tcbGrad (g i) (M t i) (θ t i) x0 = 0 := fun t i ↦ by
    fin_cases i
    · exact htcb0 t x0
    · simp only [Fin.mk_one]; rw [htcb1 t x0]
      refine PiLp.ext fun j ↦ ?_; fin_cases j <;> simp [g, x0, hld_neg10]
  have hround_zero : ∀ (t : ℕ) (Aset : Finset (Fin 2)),
      roundUpdateVec (s t x0) (B t x0) (Nset t x0) Aset g (M t) (θ t) 1 1 (1 / 128) x0 = 0 := by
    intro t Aset; refine PiLp.ext fun j ↦ ?_
    fin_cases j <;>
      simp [roundUpdateVec_def, blockPartialAgg_def, subsetAvg_def, s, B, Nset, htcb_x0]
  have htraj : ∀ (ω : Fin 200000 → Finset (Fin 2)) (t : ℕ),
      fiarseTrajectory s B Nset g M θ 1 1 (1 / 128) x0 ω t = x0 := by
    intro ω t; induction t with
    | zero => rfl
    | succ t ih =>
        rw [fiarseTrajectory_step]; dsimp only
        split_ifs with ht
        · rw [ih, hround_zero t, add_zero]
        · exact ih
  have hglobal : ∀ w : EuclideanSpace ℝ (Fin 2), globalGrad g w =
      vec2 0 ((1 / 2 : ℝ) * (localDipDeriv (w 1) + localDipDeriv (w 1 - 10))) := fun w ↦ by
    refine PiLp.ext fun j ↦ ?_; fin_cases j <;> simp [globalGrad_def, Fin.sum_univ_two, g]; ring
  have hF0 : globalObjective F x0 = 3 := by
    have hld_m10 : localDip (-10) = 0 := by
      rw [localDip_def, clampedRamp_def, clampedRamp_def, softZone_def, softZone_def]; norm_num
    simp only [globalObjective_def, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two,
      ↓reduceIte, one_ne_zero, F, x0, vec2_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_sub, localDip_zero, hld_m10]; norm_num
  have hprob : IsProbabilityMeasure (fiarseUniformRunMeasure (Fin 2) 2 200000) :=
    isProb_fiarseUniformRunMeasure (by norm_num) 200000
  refine ⟨F, g, M, θ, s, B, Nset, σSq, x0, 1, 1, 1 / 128, 0,
    zero_lt_one, zero_lt_one, by norm_num, ?_, hFsmooth, fun _ _ ↦ rfl,
    fun _ _ _ ↦ by simp [s, Fin.sum_univ_two, σSq],
    fun _ _ _ b _ ↦ by fin_cases b <;> simp [Nset], ?_, ?_, ?_, ?_,
    one_div_le_one_div_mul_sqrt (by positivity) (by positivity) (by positivity) (by norm_num),
    one_div_le_one_div_mul_sqrt (by positivity) (by positivity) (by positivity) (by norm_num),
    by norm_num,
    one_div_le_one_div_mul_sqrt (by positivity) (by positivity) (by positivity) (by norm_num),
    by norm_num, fun t _ ↦ ?_⟩
  · intro w
    simp only [globalObjective_def, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two,
      ↓reduceIte, one_ne_zero, F]
    have h0 := localDip_nonneg (w 1); have h1 := localDip_nonneg (w 1 - 10); positivity
  · intro t _; rw [isMaskedLSmooth_iff]; refine ⟨zero_le_one, fun i w v ↦ ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta]; rw [htcb0 t, htcb0 t]; simp
    · simp only [Fin.mk_one]; rw [htcb1 t, htcb1 t]; exact (hFsmooth 1).lipschitz w v
  · intro t _ ω; dsimp only; rw [htraj, isBoundedBlockVariance_iff]
    refine ⟨fun b _ ↦ by fin_cases b <;> simp [σSq], fun b _ _ w ↦ ?_⟩
    fin_cases b
    · simp only [Fin.zero_eta, B, Nset, σSq, g, hglobal w]
      simp [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_two, blockRestrict_apply,
        EuclideanSpace.real_norm_sq_eq]
    · simp only [Fin.mk_one, Nset, one_ne_zero, ↓reduceIte, Finset.card_singleton, Nat.cast_one,
        inv_one, Finset.sum_singleton, one_mul, B, σSq, g, hglobal w, ← blockRestrict_sub,
        norm_blockRestrict_sq_eq, PiLp.sub_apply, vec2_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith [localDipDeriv_bounds (w 1), localDipDeriv_bounds (w 1 - 10)]
  · intro t _ ω; rw [htraj]; refine isMaskedReductionAt_zero_of_eq fun i ↦ ?_
    rw [htcb_x0 t i]; fin_cases i
    · refine PiLp.ext fun j ↦ ?_
      fin_cases j <;> simp [Fin.zero_eta, g, M, θ, thresholdMask_apply, x0]
    · refine PiLp.ext fun j ↦ ?_; fin_cases j <;> simp [Fin.mk_one, g, x0, hld_neg10]
  · intro t _ ω; dsimp only; rw [htraj]
    refine isBlockMaskAligned_fin2_singletons (Nset t x0) (M t) x0 fun b i ↦ ?_
    fin_cases b <;> fin_cases i <;> simp [M, θ, thresholdMask_apply, x0, Nset]; norm_num
  · have hfun : (fun ω : Fin 200000 → Finset (Fin 2) ↦
        ‖globalGrad g (fiarseTrajectory s B Nset g M θ 1 1 (1 / 128) x0 ω t)‖ ^ 2) =
        fun _ ↦ ‖globalGrad g x0‖ ^ 2 := funext fun ω ↦ by rw [htraj]
    rw [hfun, integral_const, probReal_univ, one_smul, hglobal, norm_sq_vec2, hF0]
    simp only [x0, vec2_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_sub,
      localDipDeriv_zero, hld_neg10, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
    norm_num

private lemma one_sub_pow_ge_one_sub_mul {η : ℝ} (hη1 : η ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * η ≤ (1 - η) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ (1 - η) k, Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hη1),
        sq_nonneg η, Nat.cast_nonneg (α := ℝ) k]

private lemma one_sub_pow_ge_cubic {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * u + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2 - ((n : ℝ) ^ 3 / 6) * u ^ 3 ≤
      (1 - u) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ (1 - u) n, Nat.cast_succ]
      have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu1)
      have hrem : 0 ≤ ((6 * (n : ℝ) + 1) / 6) * u ^ 3 + ((n : ℝ) ^ 3 / 6) * u ^ 4 := by positivity
      linarith [show (1 - (n : ℝ) * u + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2 -
            ((n : ℝ) ^ 3 / 6) * u ^ 3) * (1 - u) -
          (1 - ((n : ℝ) + 1) * u + (((n : ℝ) + 1) * (((n : ℝ) + 1) - 1) / 2) * u ^ 2 -
            (((n : ℝ) + 1) ^ 3 / 6) * u ^ 3) =
        ((6 * (n : ℝ) + 1) / 6) * u ^ 3 + ((n : ℝ) ^ 3 / 6) * u ^ 4 by ring]

private lemma sum_tcbGrad_localUpdateSeq_eq {ι : Type*}
    (g M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (θ : ℝ) {ηl : ℝ} (hηl : ηl ≠ 0)
    (x0 : EuclideanSpace ℝ ι) (K : ℕ) :
    (∑ k ∈ Finset.range K, tcbGrad g M θ (localUpdateSeq g M θ ηl x0 k)) =
      -(ηl⁻¹) • (localUpdateSeq g M θ ηl x0 K - x0) := by
  rw [localUpdateSeq_sub_init_eq_sum, smul_smul, neg_mul_neg, inv_mul_cancel₀ hηl, one_smul]

private lemma ae_all_card_eq_two (T : ℕ) :
    ∀ᵐ ω : Fin T → Finset (Fin 2) ∂(fiarseUniformRunMeasure (Fin 2) 2 T),
      ∀ i : Fin T, (ω i).card = 2 := by
  have : IsProbabilityMeasure (uniformSubsetMeasure (Fin 2) 2) :=
    isProbabilityMeasure_uniformSubsetMeasure (by decide)
  rw [ae_iff, fiarseUniformRunMeasure_def]
  have hsub : {ω : Fin T → Finset (Fin 2) | ¬ ∀ i : Fin T, (ω i).card = 2} ⊆
      ⋃ i : Fin T, {ω : Fin T → Finset (Fin 2) | (ω i).card ≠ 2} := by
    intro ω hω; push Not at hω; obtain ⟨i, hi⟩ := hω; exact Set.mem_iUnion.mpr ⟨i, hi⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  have hcyl : {ω : Fin T → Finset (Fin 2) | (ω i).card ≠ 2} =
      Set.univ.pi (fun j : Fin T ↦
        if j = i then {S : Finset (Fin 2) | S.card ≠ 2} else Set.univ) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    exact ⟨fun h j ↦ by split_ifs with hji <;> simp [hji, h], fun h ↦ by simpa using h i⟩
  rw [hcyl, Measure.pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [↓reduceIte]
  let bad : Finset (Finset (Fin 2)) :=
    (Finset.univ : Finset (Finset (Fin 2))).filter fun S ↦ S.card ≠ 2
  rw [show ({S : Finset (Fin 2) | S.card ≠ 2} : Set (Finset (Fin 2))) = (bad : Set _) by
    ext S; simp [bad], uniformSubsetMeasure_def, uniformOn_apply_finset]
  have hinter : (Finset.univ : Finset (Fin 2)).powersetCard 2 ∩ bad = ∅ := by
    ext S; simp only [bad, Finset.mem_inter, Finset.mem_powersetCard, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    exact fun hS hne ↦ hne hS.2
  rw [hinter]; simp

private theorem theorem1_unrepaired_false_missing_K_aux (K T : ℕ)
    (hK : K = 1000000) (hT : T = 100000000) :
    ∃ (F : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (M : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (θ : ℕ → Fin 2 → ℝ) (s : ℕ → EuclideanSpace ℝ (Fin 1) → Finset (Fin 1))
      (B : ℕ → EuclideanSpace ℝ (Fin 1) → Fin 1 → Finset (Fin 1))
      (Nset : ℕ → EuclideanSpace ℝ (Fin 1) → Fin 1 → Finset (Fin 2))
      (σSq : ℕ → Fin 1 → ℝ) (x0 : EuclideanSpace ℝ (Fin 1)) (L ηs ηl FStar : ℝ),
      0 < L ∧ 0 < ηs ∧ 0 < ηl ∧ (∀ w, FStar ≤ globalObjective F w) ∧
      (∀ i, TauCeti.HasLipschitzGrad L (F i) (g i)) ∧ (∀ t i, M t i = thresholdMask (θ t i)) ∧
      (∀ t < T, ∀ ω : Fin T → Finset (Fin 2),
        ∑ b ∈ s t (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t), σSq t b ≤ 256) ∧
      (∀ t < T, ∀ ω : Fin T → Finset (Fin 2),
        let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
        ∀ b ∈ s t xt, (Nset t xt b).Nonempty) ∧
      (∀ t < T, IsMaskedLSmooth L g (M t) (θ t)) ∧
      (∀ t < T, ∀ ω : Fin T → Finset (Fin 2),
        let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
        IsBoundedBlockVariance (s t xt) (B t xt) (Nset t xt) g (σSq t)) ∧
      (∀ t < T, ∀ ω : Fin T → Finset (Fin 2),
        IsMaskedReductionAt g (M t) (θ t) 0 (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)) ∧
      (∀ t < T, ∀ ω : Fin T → Finset (Fin 2),
        let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
        IsBlockMaskAligned (s t xt) (B t xt) (Nset t xt) (M t) xt) ∧
      (∀ t < T, ∀ ω : Fin T → Finset (Fin 2),
        let xt := fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t
        IsBlockGradConsistent (s t xt) (B t xt) (Nset t xt) g xt) ∧
      ηl ≤ 1 / (2 * L * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1))) ∧
      ηl ≤ 1 / (6 * L * Real.sqrt (((K : ℝ) + 1) * (2 : ℝ))) ∧ ηl ≤ ηs / (9 * L) ∧
      ηl ≤ 1 / (12 * L * Real.sqrt ((K : ℝ) * (2 : ℝ))) ∧
      ηl ≤ (2 : ℝ) / (32 * (K : ℝ) * (2 : ℝ) * L * ηs) ∧
      ∀ t < T,
        (8 * (globalObjective F x0 - FStar) * (2 : ℝ)) /
            (ηs * ηl * (K : ℝ) * (2 : ℝ) * (T : ℝ)) +
          (64 * (2 : ℝ) / (2 : ℝ)) * ηs * ηl * (K : ℝ) * L * 256 +
          (32 * (2 : ℝ) / (T : ℝ)) * ∑ t' ∈ Finset.range T,
            (0 : ℝ) * ∫ ω, ‖fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t'‖ ^ 2
              ∂(fiarseUniformRunMeasure (Fin 2) 2 T) <
        ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2
          ∂(fiarseUniformRunMeasure (Fin 2) 2 T) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by rw [hK]; norm_num
  set ηl : ℝ := 1 / (2 * 1 * Real.sqrt ((K : ℝ) * ((K : ℝ) + 1)))
  set ηs : ℝ := 9 * ηl
  set α : ℝ := 1 - (1 - ηl) ^ K
  set c : ℝ := (α / ηl) / ((K : ℝ) - α / ηl)
  let F : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i w ↦
    if i = 0 then (1 / 2 : ℝ) * (w 0 + c) ^ 2 else softZone (w 0) - c * w 0 + (1 / 2 : ℝ) * c ^ 2
  let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun i w ↦
    if i = 0 then vec1 (w 0 + c) else vec1 (softZoneDeriv (w 0) - c)
  let θ : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
  let M : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun t i ↦ thresholdMask (θ t i)
  let s : ℕ → EuclideanSpace ℝ (Fin 1) → Finset (Fin 1) := fun _ _ ↦ Finset.univ
  let B : ℕ → EuclideanSpace ℝ (Fin 1) → Fin 1 → Finset (Fin 1) := fun _ _ _ ↦ Finset.univ
  let Nset : ℕ → EuclideanSpace ℝ (Fin 1) → Fin 1 → Finset (Fin 2) := fun _ _ _ ↦ Finset.univ
  let σSq : ℕ → Fin 1 → ℝ := fun _ _ ↦ 256
  let x0 : EuclideanSpace ℝ (Fin 1) := vec1 1
  have hM_one : ∀ (t : ℕ) (i : Fin 2) (w : EuclideanSpace ℝ (Fin 1)), M t i w = vec1 1 :=
    fun _ _ w ↦ by refine PiLp.ext fun j ↦ ?_; fin_cases j; simp [M, θ, thresholdMask_apply]
  have hηl_pos : 0 < ηl := by positivity
  have hηs_pos : 0 < ηs := by positivity
  have hηl_ub : ηl ≤ 1 / 2000000 := by
    dsimp only [ηl]; rw [one_div_le_one_div (by positivity) (by positivity)]
    have hsq : (1000000 : ℝ) ≤ Real.sqrt ((K : ℝ) * ((K : ℝ) + 1)) := by
      rw [Real.le_sqrt (by positivity) (by positivity), hK]; norm_num
    linarith
  have hηl_lb : (1 / 2000002 : ℝ) ≤ ηl := by
    dsimp only [ηl]; rw [one_div_le_one_div (by positivity) (by positivity)]
    have hsq : Real.sqrt ((K : ℝ) * ((K : ℝ) + 1)) ≤ 1000001 := by
      rw [Real.sqrt_le_iff, hK]; norm_num
    linarith
  have hηl_le1 : ηl ≤ 1 := hηl_ub.trans (by norm_num)
  have hα_nonneg : 0 ≤ α := by
    change 0 ≤ 1 - (1 - ηl) ^ K
    have hp := pow_le_pow_left₀ (sub_nonneg.mpr hηl_le1) (by linarith : 1 - ηl ≤ 1) K
    rw [one_pow] at hp; linarith
  have hα_div_ub : α / ηl ≤ (K : ℝ) := by
    rw [div_le_iff₀ hηl_pos]; have hpow := one_sub_pow_ge_one_sub_mul hηl_le1 K
    change 1 - (1 - ηl) ^ K ≤ (K : ℝ) * ηl; linarith
  have hdenom_lb : (100000 : ℝ) ≤ (K : ℝ) - α / ηl := by
    have hcub := one_sub_pow_ge_cubic hηl_pos.le hηl_le1 K
    have hdiff : (((K : ℝ) * ((K : ℝ) - 1) / 2) - ((K : ℝ) ^ 3 / 6) * ηl) * ηl ^ 2 ≤
        (1 - ηl) ^ K - (1 - (K : ℝ) * ηl) := by
      linarith [show 1 - (K : ℝ) * ηl + ((K : ℝ) * ((K : ℝ) - 1) / 2) * ηl ^ 2 -
          ((K : ℝ) ^ 3 / 6) * ηl ^ 3 = (1 - (K : ℝ) * ηl) +
          (((K : ℝ) * ((K : ℝ) - 1) / 2) - ((K : ℝ) ^ 3 / 6) * ηl) * ηl ^ 2 by ring]
    have hcoef : (1000000 ^ 2 / 3 : ℝ) ≤
        ((K : ℝ) * ((K : ℝ) - 1) / 2) - ((K : ℝ) ^ 3 / 6) * ηl := by rw [hK]; linarith
    have hmul1 := (mul_le_mul_of_nonneg_right hcoef (sq_nonneg ηl)).trans hdiff
    rw [show (K : ℝ) - α / ηl = ((1 - ηl) ^ K - (1 - (K : ℝ) * ηl)) / ηl by
      change (K : ℝ) - (1 - (1 - ηl) ^ K) / ηl = _; field_simp [hηl_pos.ne']; ring,
      le_div_iff₀ hηl_pos]
    have h2 := mul_le_mul_of_nonneg_right
      (by linarith : (100000 : ℝ) ≤ (1000000 ^ 2 / 3 : ℝ) * ηl) hηl_pos.le
    exact (by linarith [show (1000000 ^ 2 / 3 : ℝ) * ηl * ηl =
      (1000000 ^ 2 / 3 : ℝ) * ηl ^ 2 by ring] : (100000 : ℝ) * ηl ≤ _).trans hmul1
  have hdenom_pos : 0 < (K : ℝ) - α / ηl := lt_of_lt_of_le (by norm_num) hdenom_lb
  have hc_nonneg : 0 ≤ c := div_nonneg (div_nonneg hα_nonneg hηl_pos.le) hdenom_pos.le
  have hc_le : c ≤ 10 := by
    change (α / ηl) / ((K : ℝ) - α / ηl) ≤ 10; rw [div_le_iff₀ hdenom_pos]
    have hK_val : (K : ℝ) = 1000000 := by rw [hK]; norm_num
    linarith
  have hF_lb : ∀ x : EuclideanSpace ℝ (Fin 1), (1 / 2 : ℝ) * c ^ 2 ≤ globalObjective F x := by
    intro x
    simp only [globalObjective_def, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two,
      ↓reduceIte, one_ne_zero, F]
    rw [show (2 : ℝ)⁻¹ * ((1 / 2 : ℝ) * (x 0 + c) ^ 2 +
          (softZone (x 0) - c * x 0 + (1 / 2 : ℝ) * c ^ 2)) =
        (1 / 2 : ℝ) * c ^ 2 + (1 / 4 : ℝ) * (x 0) ^ 2 + (1 / 2 : ℝ) * softZone (x 0) by ring]
    linarith [softZone_nonneg (x 0), sq_nonneg (x 0)]
  have hFsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (F i) (g i) := fun i ↦ by
    fin_cases i
    · simpa [F, g, sub_neg_eq_add] using hasLipschitzGrad_shift_quad1 (-c)
    · simpa [F, g] using hasLipschitzGrad_softZone_lin c
  have htcb0 : ∀ (t : ℕ) (w : EuclideanSpace ℝ (Fin 1)),
      tcbGrad (g 0) (M t 0) (θ t 0) w = vec1 (w 0 + c) := fun t w ↦ by
    refine PiLp.ext fun j ↦ ?_; fin_cases j; simp [g, hM_one t 0, θ, tcbGrad_apply]
  have htcb1 : ∀ (t : ℕ) (w : EuclideanSpace ℝ (Fin 1)),
      tcbGrad (g 1) (M t 1) (θ t 1) w = vec1 (softZoneDeriv (w 0) - c) := fun t w ↦ by
    refine PiLp.ext fun j ↦ ?_; fin_cases j; simp [g, hM_one t 1, θ, tcbGrad_apply]
  have hglobal : ∀ w : EuclideanSpace ℝ (Fin 1),
      globalGrad g w = vec1 ((1 / 2 : ℝ) * (w 0 + softZoneDeriv (w 0))) := fun w ↦ by
    refine PiLp.ext fun j ↦ ?_; fin_cases j; simp [globalGrad_def, Fin.sum_univ_two, g]; ring
  have hseq0 : ∀ (t k : ℕ),
      localUpdateSeq (g 0) (M t 0) (θ t 0) ηl x0 k = vec1 (-c + (1 + c) * (1 - ηl) ^ k) := by
    intro t k; induction k with
    | zero => refine PiLp.ext fun j ↦ ?_; fin_cases j; simp [x0]
    | succ k ih =>
        rw [localUpdateSeq_succ, ih, htcb0 t]
        refine PiLp.ext fun j ↦ ?_; fin_cases j; simp [pow_succ]; ring
  have hseq1 : ∀ (t k : ℕ), k ≤ K →
      localUpdateSeq (g 1) (M t 1) (θ t 1) ηl x0 k = vec1 (1 + (k : ℝ) * ηl * c) := by
    intro t k hk; induction k with
    | zero => refine PiLp.ext fun j ↦ ?_; fin_cases j; simp [x0]
    | succ k ih =>
        have hk_le : k ≤ K := Nat.le_of_succ_le hk
        rw [localUpdateSeq_succ, ih hk_le, htcb1 t]
        have hk_real : (k : ℝ) ≤ 1000000 := by
          have : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk_le
          rwa [hK] at this
        have hkη_nonneg : 0 ≤ (k : ℝ) * ηl := mul_nonneg (Nat.cast_nonneg k) hηl_pos.le
        have hkη_ub : (k : ℝ) * ηl ≤ 1 / 2 := by
          linarith [mul_le_mul hk_real hηl_ub hηl_pos.le (by norm_num)]
        have hpos_coord : 0 < 1 + (k : ℝ) * ηl * c := by
          linarith [mul_nonneg hkη_nonneg hc_nonneg]
        have hub_coord : 1 + (k : ℝ) * ηl * c ≤ 12 := by
          linarith [mul_le_mul hkη_ub hc_le hc_nonneg (by norm_num)]
        have hszd : softZoneDeriv (1 + (k : ℝ) * ηl * c) = 0 := by
          rw [softZoneDeriv_def]; split_ifs <;> linarith
        refine PiLp.ext fun j ↦ ?_; fin_cases j
        simp only [vec1_apply, hszd, zero_sub, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, Nat.cast_succ]; ring
  have hround_zero : ∀ (t : ℕ) (Aset : Finset (Fin 2)), Aset.card = 2 →
      roundUpdateVec (s t x0) (B t x0) (Nset t x0) Aset g (M t) (θ t) K ηs ηl x0 = 0 := by
    intro t Aset hcard
    have hA_univ : Aset = Finset.univ := Finset.eq_univ_of_card Aset (by simpa using hcard)
    subst hA_univ
    have hsum0 : (∑ k ∈ Finset.range K,
        tcbGrad (g 0) (M t 0) (θ t 0) (localUpdateSeq (g 0) (M t 0) (θ t 0) ηl x0 k)) =
        vec1 ((1 + c) * (α / ηl)) := by
      rw [sum_tcbGrad_localUpdateSeq_eq _ _ _ hηl_pos.ne' x0 K, hseq0 t K]
      refine PiLp.ext fun j ↦ ?_; fin_cases j
      simp only [x0, vec1_apply, α, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hηl_pos.ne']; ring
    have hsum1 : (∑ k ∈ Finset.range K,
        tcbGrad (g 1) (M t 1) (θ t 1) (localUpdateSeq (g 1) (M t 1) (θ t 1) ηl x0 k)) =
        vec1 (-(K : ℝ) * c) := by
      rw [sum_tcbGrad_localUpdateSeq_eq _ _ _ hηl_pos.ne' x0 K, hseq1 t K le_rfl]
      refine PiLp.ext fun j ↦ ?_; fin_cases j
      simp only [x0, vec1_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hηl_pos.ne']; ring
    have havg0 : ((1 + c) * (α / ηl)) + (-(K : ℝ) * c) = 0 := by
      linarith [div_mul_cancel₀ (α / ηl) hdenom_pos.ne']
    refine PiLp.ext fun j ↦ ?_; fin_cases j
    simp only [roundUpdateVec_def, blockPartialAgg_def, s, B, Nset, Fin.sum_univ_one,
      blockRestrict_univ, subsetAvg_def, Finset.inter_self, Finset.card_univ, Fintype.card_fin,
      Nat.cast_ofNat, OfNat.ofNat_ne_zero, ↓reduceIte, Fin.sum_univ_two, Fin.zero_eta,
      hsum0, hsum1, PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, smul_eq_mul, vec1_apply]
    rw [show -(ηs * ηl) * (2⁻¹ * ((1 + c) * (α / ηl) + -(K : ℝ) * c)) =
      -(ηs * ηl) * (2⁻¹ * (((1 + c) * (α / ηl)) + (-(K : ℝ) * c))) from rfl, havg0]; ring
  have hsupp_eq : ∀ (ω : Fin T → Finset (Fin 2)), (∀ i : Fin T, (ω i).card = 2) →
      ∀ t : ℕ, fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t = x0 := by
    intro ω hω t; induction t with
    | zero => rfl
    | succ t ih =>
        rw [fiarseTrajectory_step]; dsimp only
        split_ifs with ht
        · rw [ih, hround_zero t (ω ⟨t, ht⟩) (hω ⟨t, ht⟩), add_zero]
        · exact ih
  have hηl2 : ηl ≤ 1 / (6 * 1 * Real.sqrt (((K : ℝ) + 1) * (2 : ℝ))) :=
    one_div_le_one_div_of_sq_le (by positivity) (by positivity)
      (by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), hK]; norm_num)
  have hηl4 : ηl ≤ 1 / (12 * 1 * Real.sqrt ((K : ℝ) * (2 : ℝ))) :=
    one_div_le_one_div_of_sq_le (by positivity) (by positivity)
      (by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), hK]; norm_num)
  have hηl5 : ηl ≤ (2 : ℝ) / (32 * (K : ℝ) * (2 : ℝ) * 1 * ηs) := by
    rw [le_div_iff₀ (by positivity)]
    have hηl_sq : ηl ^ 2 = 1 / (4 * ((K : ℝ) * ((K : ℝ) + 1))) := by
      dsimp only [ηl]; rw [one_div, inv_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [show ηl * (32 * (K : ℝ) * (2 : ℝ) * 1 * ηs) = 576 * (K : ℝ) * ηl ^ 2 by
      dsimp only [ηs]; ring, hηl_sq, hK]; norm_num
  have hsz1 : softZone 1 = 0 := by rw [softZone_def]; norm_num
  have hszd1 : softZoneDeriv 1 = 0 := by rw [softZoneDeriv_def]; norm_num
  have hobj0 : globalObjective F x0 - (1 / 2 : ℝ) * c ^ 2 = 1 / 4 := by
    simp only [globalObjective_def, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two,
      ↓reduceIte, one_ne_zero, F, x0, vec1_apply, hsz1]; ring
  have hprob : IsProbabilityMeasure (fiarseUniformRunMeasure (Fin 2) 2 T) :=
    isProb_fiarseUniformRunMeasure (by norm_num) T
  have hint_qtr : ∀ t : ℕ,
      (∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2
        ∂(fiarseUniformRunMeasure (Fin 2) 2 T)) = 1 / 4 := fun t ↦ by
    have hae : (fun ω ↦ ‖globalGrad g (fiarseTrajectory s B Nset g M θ K ηs ηl x0 ω t)‖ ^ 2)
        =ᵐ[fiarseUniformRunMeasure (Fin 2) 2 T] fun _ ↦ (1 / 4 : ℝ) := by
      filter_upwards [ae_all_card_eq_two T] with ω hω
      rw [hsupp_eq ω hω t, hglobal, norm_sq_vec1]; simp only [x0, vec1_apply, hszd1]; norm_num
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  refine ⟨F, g, M, θ, s, B, Nset, σSq, x0, 1, ηs, ηl, (1 / 2 : ℝ) * c ^ 2,
    zero_lt_one, hηs_pos, hηl_pos, hF_lb, hFsmooth, fun _ _ ↦ rfl,
    fun _ _ _ ↦ by simp [s, σSq], fun _ _ _ _ _ ↦ by simp [Nset], ?_, ?_, ?_, ?_,
    fun _ _ _ ↦ isBlockGradConsistent_of_eq_univ (fun _ _ ↦ rfl) g _,
    le_rfl, hηl2, by dsimp only [ηs]; ring_nf; exact le_rfl, hηl4, hηl5, fun t _ ↦ ?_⟩
  · intro t _; rw [isMaskedLSmooth_iff]; refine ⟨zero_le_one, fun i w v ↦ ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta]; rw [htcb0 t, htcb0 t]; exact (hFsmooth 0).lipschitz w v
    · simp only [Fin.mk_one]; rw [htcb1 t, htcb1 t]; exact (hFsmooth 1).lipschitz w v
  · intro t _ ω; dsimp only; rw [isBoundedBlockVariance_iff]
    refine ⟨fun _ _ ↦ by norm_num [σSq], fun _ _ _ w ↦ ?_⟩
    simp only [B, Nset, σSq, hglobal, blockRestrict_univ, Finset.card_univ, Fintype.card_fin,
      Nat.cast_ofNat, Fin.sum_univ_two, g, ↓reduceIte, one_ne_zero]
    have hd0 : vec1 (w 0 + c) - vec1 ((1 / 2 : ℝ) * (w 0 + softZoneDeriv (w 0))) =
        vec1 ((1 / 2 : ℝ) * (w 0 - softZoneDeriv (w 0)) + c) := by
      refine PiLp.ext fun j ↦ ?_; fin_cases j; simp; ring
    have hd1 : vec1 (softZoneDeriv (w 0) - c) -
        vec1 ((1 / 2 : ℝ) * (w 0 + softZoneDeriv (w 0))) =
        vec1 (-((1 / 2 : ℝ) * (w 0 - softZoneDeriv (w 0)) + c)) := by
      refine PiLp.ext fun j ↦ ?_; fin_cases j; simp; ring
    rw [hd0, hd1, norm_sq_vec1, norm_sq_vec1]
    obtain ⟨hb0, hb12⟩ := sub_softZoneDeriv_bounds (w 0)
    set q : ℝ := (1 / 2 : ℝ) * (w 0 - softZoneDeriv (w 0)) + c
    have hq0 : 0 ≤ q := by change 0 ≤ (1 / 2 : ℝ) * (w 0 - softZoneDeriv (w 0)) + c; linarith
    have hq16 : q ≤ 16 := by change (1 / 2 : ℝ) * (w 0 - softZoneDeriv (w 0)) + c ≤ 16; linarith
    have hq_sq : q ^ 2 ≤ 16 ^ 2 := pow_le_pow_left₀ hq0 hq16 2
    rw [show (2 : ℝ)⁻¹ * (q ^ 2 + (-q) ^ 2) = q ^ 2 by ring]; linarith
  · intro t _ ω; refine isMaskedReductionAt_zero_of_eq fun i ↦ ?_
    fin_cases i
    · simp only [Fin.zero_eta]; rw [htcb0 t]
      refine PiLp.ext fun j ↦ ?_; fin_cases j; simp [g, hM_one t 0]
    · simp only [Fin.mk_one]; rw [htcb1 t]
      refine PiLp.ext fun j ↦ ?_; fin_cases j; simp [g, hM_one t 1]
  · intro t _ ω; dsimp only; rw [isBlockMaskAligned_iff]
    refine ⟨by simp [s, B], fun a _ b _ hab ↦ False.elim (hab (Subsingleton.elim a b)), ?_⟩
    intro _ _ j _ i; fin_cases j; simp [hM_one t i, Nset]
  · rw [hint_qtr t, hobj0]
    have hηl_sq_lb : (1 / 2000002 : ℝ) ^ 2 ≤ ηl ^ 2 := pow_le_pow_left₀ (by norm_num) hηl_lb 2
    have hηl_sq_ub : ηl ^ 2 ≤ (1 / 2000000 : ℝ) ^ 2 := pow_le_pow_left₀ hηl_pos.le hηl_ub 2
    have h1 :
        (8 * (1 / 4 : ℝ) * (2 : ℝ)) / (ηs * ηl * (K : ℝ) * (2 : ℝ) * (T : ℝ)) < 1 / 8 := by
      have hden : (32 : ℝ) < ηs * ηl * (K : ℝ) * (2 : ℝ) * (T : ℝ) := by
        rw [show ηs * ηl * (K : ℝ) * (2 : ℝ) * (T : ℝ) = 1800000000000000 * ηl ^ 2 by
          dsimp only [ηs]; rw [hK, hT]; ring]; linarith
      rw [div_lt_iff₀ (by positivity)]; linarith
    have h2 : (64 * (2 : ℝ) / (2 : ℝ)) * ηs * ηl * (K : ℝ) * 1 * 256 < 1 / 8 := by
      rw [show (64 * (2 : ℝ) / (2 : ℝ)) * ηs * ηl * (K : ℝ) * 1 * 256 =
        147456000000 * ηl ^ 2 by dsimp only [ηs]; rw [hK]; ring]; linarith
    simp only [zero_mul, Finset.sum_const_zero, mul_zero, add_zero]; linarith

/-- Concrete counterexample showing that even in the homogeneous full-model setting where
`IsBlockGradConsistent` holds everywhere (`N = 2`, `A = 2`, `d = 1`, `θ t i = 0`, global masks
`M t i = thresholdMask 0`, `δ_t^2 = 0`), omitting the extra `K` factor from the local stepsize
constraints invalidates the un-repaired multi-round convergence bound: at `K = 10^6`, `T = 10^8`,
`L = 1`, `η_l = 1 / (2 √(K(K + 1)))`, and `η_s = 9 η_l`, bounded-below `1`-smooth objectives
`F_0(w) = (1 / 2)(w_0 + c)^2` and `F_1(w) = softZone(w_0) - c w_0 + (1 / 2) c^2` (`σ^2 = 256`)
keep `x_t = 1` almost surely for all rounds while `‖∇F(1)‖^2 = 1 / 4` strictly exceeds the
un-repaired upper bound (`< 1 / 4`). -/
theorem theorem1_unrepaired_false_missing_K_stepsize :
    ∃ (F : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (M : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (θ : ℕ → Fin 2 → ℝ) (s : ℕ → EuclideanSpace ℝ (Fin 1) → Finset (Fin 1))
      (B : ℕ → EuclideanSpace ℝ (Fin 1) → Fin 1 → Finset (Fin 1))
      (Nset : ℕ → EuclideanSpace ℝ (Fin 1) → Fin 1 → Finset (Fin 2))
      (σSq : ℕ → Fin 1 → ℝ) (x0 : EuclideanSpace ℝ (Fin 1)) (L ηs ηl FStar : ℝ),
      0 < L ∧ 0 < ηs ∧ 0 < ηl ∧ (∀ w, FStar ≤ globalObjective F w) ∧
      (∀ i, TauCeti.HasLipschitzGrad L (F i) (g i)) ∧ (∀ t i, M t i = thresholdMask (θ t i)) ∧
      (∀ t < 100000000, ∀ ω : Fin 100000000 → Finset (Fin 2),
        ∑ b ∈ s t (fiarseTrajectory s B Nset g M θ 1000000 ηs ηl x0 ω t), σSq t b ≤ 256) ∧
      (∀ t < 100000000, ∀ ω : Fin 100000000 → Finset (Fin 2),
        let xt := fiarseTrajectory s B Nset g M θ 1000000 ηs ηl x0 ω t
        ∀ b ∈ s t xt, (Nset t xt b).Nonempty) ∧
      (∀ t < 100000000, IsMaskedLSmooth L g (M t) (θ t)) ∧
      (∀ t < 100000000, ∀ ω : Fin 100000000 → Finset (Fin 2),
        let xt := fiarseTrajectory s B Nset g M θ 1000000 ηs ηl x0 ω t
        IsBoundedBlockVariance (s t xt) (B t xt) (Nset t xt) g (σSq t)) ∧
      (∀ t < 100000000, ∀ ω : Fin 100000000 → Finset (Fin 2),
        IsMaskedReductionAt g (M t) (θ t) 0
          (fiarseTrajectory s B Nset g M θ 1000000 ηs ηl x0 ω t)) ∧
      (∀ t < 100000000, ∀ ω : Fin 100000000 → Finset (Fin 2),
        let xt := fiarseTrajectory s B Nset g M θ 1000000 ηs ηl x0 ω t
        IsBlockMaskAligned (s t xt) (B t xt) (Nset t xt) (M t) xt) ∧
      (∀ t < 100000000, ∀ ω : Fin 100000000 → Finset (Fin 2),
        let xt := fiarseTrajectory s B Nset g M θ 1000000 ηs ηl x0 ω t
        IsBlockGradConsistent (s t xt) (B t xt) (Nset t xt) g xt) ∧
      ηl ≤ 1 / (2 * L * Real.sqrt ((1000000 : ℝ) * ((1000000 : ℝ) + 1))) ∧
      ηl ≤ 1 / (6 * L * Real.sqrt (((1000000 : ℝ) + 1) * (2 : ℝ))) ∧ ηl ≤ ηs / (9 * L) ∧
      ηl ≤ 1 / (12 * L * Real.sqrt ((1000000 : ℝ) * (2 : ℝ))) ∧
      ηl ≤ (2 : ℝ) / (32 * (1000000 : ℝ) * (2 : ℝ) * L * ηs) ∧
      ∀ t < 100000000,
        (8 * (globalObjective F x0 - FStar) * (2 : ℝ)) /
            (ηs * ηl * (1000000 : ℝ) * (2 : ℝ) * (100000000 : ℝ)) +
          (64 * (2 : ℝ) / (2 : ℝ)) * ηs * ηl * (1000000 : ℝ) * L * 256 +
          (32 * (2 : ℝ) / (100000000 : ℝ)) * ∑ t' ∈ Finset.range 100000000,
            (0 : ℝ) * ∫ ω, ‖fiarseTrajectory s B Nset g M θ 1000000 ηs ηl x0 ω t'‖ ^ 2
              ∂(fiarseUniformRunMeasure (Fin 2) 2 100000000) <
        ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ 1000000 ηs ηl x0 ω t)‖ ^ 2
          ∂(fiarseUniformRunMeasure (Fin 2) 2 100000000) :=
  theorem1_unrepaired_false_missing_K_aux 1000000 100000000 rfl rfl

end Erratum3Theorem1

/-! ### Joint Non-Convex Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

private lemma clampedRamp_steBias_lipschitz_ten (a b : ℝ) :
    |clampedRampDeriv (a - 12) * steBiasFactor 10 a -
      clampedRampDeriv (b - 12) * steBiasFactor 10 b| ≤ 2 * |a - b| := by
  let ψ : ℝ → ℝ := fun u ↦ clampedRampDeriv (u - 12) * steBiasFactor 10 u
  have hψ_le12 : ∀ u : ℝ, u ≤ 12 → ψ u = 0 := fun u hu ↦ by
    dsimp only [ψ]; rw [clampedRampDeriv_eq_zero_of_nonpos (by linarith), zero_mul]
  have hge12 : ∀ x y : ℝ, 12 ≤ x → x ≤ y → |ψ y - ψ x| ≤ 2 * (y - x) := by
    intro x y hx hxy
    have hy : 12 ≤ y := hx.trans hxy
    have hx0 : 0 ≤ x := by linarith
    have hy0 : 0 ≤ y := by linarith
    have hdx : (x + 10) ^ 2 ≠ 0 := by positivity
    have hdy : (y + 10) ^ 2 ≠ 0 := by positivity
    have hsbf_diff : steBiasFactor 10 x - steBiasFactor 10 y =
        20 * (y - x) * (x * y - 100) / ((x + 10) ^ 2 * (y + 10) ^ 2) := by
      simp only [steBiasFactor_def, abs_of_nonneg hx0, abs_of_nonneg hy0]
      field_simp [hdx, hdy]; ring
    have hsbf_nonneg : 0 ≤ steBiasFactor 10 x - steBiasFactor 10 y := by
      rw [hsbf_diff]
      exact div_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hxy)) (by nlinarith))
        (by positivity)
    have habs_sbf : |steBiasFactor 10 y - steBiasFactor 10 x| ≤ (1 / 24 : ℝ) * (y - x) := by
      rw [abs_sub_comm, abs_of_nonneg hsbf_nonneg, hsbf_diff, div_le_iff₀ (by positivity)]
      have hu : 0 ≤ x - 12 := by linarith
      have hv : 0 ≤ y - 12 := by linarith
      set P := (x - 12) ^ 2 * (y - 12) ^ 2 + 44 * (x - 12) ^ 2 * (y - 12) +
        44 * (x - 12) * (y - 12) ^ 2 + 484 * (x - 12) ^ 2 + 484 * (y - 12) ^ 2 +
        1456 * (x - 12) * (y - 12) + 15536 * (x - 12) + 15536 * (y - 12) + 213136
      have hP : 0 ≤ P := by positivity
      have hid : (x + 10) ^ 2 * (y + 10) ^ 2 - 480 * (x * y - 100) = P := by dsimp only [P]; ring
      linarith [mul_le_mul_of_nonneg_left
        (by linarith : 480 * (x * y - 100) ≤ (x + 10) ^ 2 * (y + 10) ^ 2) (sub_nonneg.mpr hxy)]
    have hcrd_lip : |clampedRampDeriv (y - 12) - clampedRampDeriv (x - 12)| ≤ y - x := by
      have h := abs_clampedRampDeriv_sub_le (y - 12) (x - 12)
      rwa [show (y - 12) - (x - 12) = y - x by ring, abs_of_nonneg (sub_nonneg.mpr hxy)] at h
    have hsbf_pos : 0 ≤ steBiasFactor 10 y :=
      zero_le_one.trans (one_le_steBiasFactor (by positivity) y)
    have hsbf_32 : steBiasFactor 10 y ≤ 3 / 2 := steBiasFactor_le_three_halves 10 y
    obtain ⟨hcx0, hcx12⟩ := clampedRampDeriv_bounds (x - 12)
    have ht1 : |(clampedRampDeriv (y - 12) - clampedRampDeriv (x - 12)) * steBiasFactor 10 y| ≤
        (3 / 2 : ℝ) * (y - x) := by
      rw [abs_mul, abs_of_nonneg hsbf_pos]
      linarith [mul_le_mul hcrd_lip hsbf_32 hsbf_pos (sub_nonneg.mpr hxy)]
    have ht2 : |clampedRampDeriv (x - 12) * (steBiasFactor 10 y - steBiasFactor 10 x)| ≤
        (1 / 2 : ℝ) * (y - x) := by
      rw [abs_mul, abs_of_nonneg hcx0]
      linarith [mul_le_mul hcx12 habs_sbf (abs_nonneg _) (by positivity)]
    rw [show ψ y - ψ x =
      (clampedRampDeriv (y - 12) - clampedRampDeriv (x - 12)) * steBiasFactor 10 y +
        clampedRampDeriv (x - 12) * (steBiasFactor 10 y - steBiasFactor 10 x) by
      dsimp only [ψ]; ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hord : ∀ x y : ℝ, x ≤ y → |ψ y - ψ x| ≤ 2 * (y - x) := by
    intro x y hxy
    by_cases hy : y ≤ 12
    · rw [hψ_le12 y hy, hψ_le12 x (hxy.trans hy), sub_self, abs_zero]; linarith
    · push Not at hy
      by_cases hx : 12 ≤ x
      · exact hge12 x y hx hxy
      · push Not at hx; rw [hψ_le12 x hx.le, ← hψ_le12 12 le_rfl]
        exact (hge12 12 y le_rfl hy.le).trans (by linarith)
  change |ψ a - ψ b| ≤ 2 * |a - b|
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr hab)]; linarith [hord a b hab]
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]; exact hord b a hba

private lemma hasLipschitzGrad_witness_F0 :
    TauCeti.HasLipschitzGrad 2
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        clampedRamp (w 0 - 12) + localDip (w 0) + localDip (w 1))
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        vec2 (clampedRampDeriv (w 0 - 12) + localDipDeriv (w 0)) (localDipDeriv (w 1))) :=
  hasLipschitzGrad_coord2 (L₀ := 2) (L₁ := 1) (L := 2) (by positivity) le_rfl (by norm_num)
    (fun u ↦ (hasDerivAt_sub_const u 12 (hasDerivAt_clampedRamp (u - 12))).add
      (hasDerivAt_localDip u)) hasDerivAt_localDip
    (fun a b ↦ by
      have hc := abs_clampedRampDeriv_sub_le (a - 12) (b - 12)
      rw [show |(a - 12) - (b - 12)| = |a - b| by ring_nf] at hc
      have hd := abs_localDipDeriv_sub_le a b
      rw [show (clampedRampDeriv (a - 12) + localDipDeriv a) -
            (clampedRampDeriv (b - 12) + localDipDeriv b) =
          (clampedRampDeriv (a - 12) - clampedRampDeriv (b - 12)) +
            (localDipDeriv a - localDipDeriv b) by ring]
      exact (abs_add_le _ _).trans (by linarith))
    (fun a b ↦ by simpa using abs_localDipDeriv_sub_le a b)

private lemma hasLipschitzGrad_witness_F1 :
    TauCeti.HasLipschitzGrad 2
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ clampedRamp (w 0 - 12) + localDip (w 1))
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        vec2 (clampedRampDeriv (w 0 - 12)) (localDipDeriv (w 1))) :=
  hasLipschitzGrad_coord2 (L₀ := 1) (L₁ := 1) (L := 2) (by positivity) (by norm_num) (by norm_num)
    (fun u ↦ hasDerivAt_sub_const u 12 (hasDerivAt_clampedRamp (u - 12))) hasDerivAt_localDip
    (fun a b ↦ by simpa [show |(a - 12) - (b - 12)| = |a - b| by ring_nf] using
      abs_clampedRampDeriv_sub_le (a - 12) (b - 12))
    (fun a b ↦ by simpa using abs_localDipDeriv_sub_le a b)

private lemma norm_subsetAvg_le {κ E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset κ) (v : κ → E) {C : ℝ} (hC : 0 ≤ C) (hv : ∀ i ∈ S, ‖v i‖ ≤ C) :
    ‖subsetAvg S v‖ ≤ C := by
  rw [subsetAvg_def]; split_ifs with hcard
  · simpa using hC
  · have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos]
    exact (norm_sum_le S v).trans
      ((Finset.sum_le_sum hv).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))

private lemma norm_blockRestrict_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset ι) (u : EuclideanSpace ℝ ι) : ‖blockRestrict B u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_blockRestrict_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (u j)

private lemma abs_coord_le_norm_fin2 (u : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    |u j| ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  fin_cases j
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

/-- Concrete non-convex intended-domain non-vacuity witness: for any horizon `T ≥ 1`, constructs
a 2-client, 2-dimensional, 2-block model-heterogeneous federated system (`N = 2`, `A = 1`,
`K = 2`, `L = 2`, `F_* = 0`, `σ_0^2 = 1 / 4`, `σ_1^2 = 0`, `δ_t^2 = 1 / 4`, `η_s = 1`,
`η_l = 1 / (512 T)`, `x_0 = (20, 1)`) with distinct client objectives (`F 0 ≠ F 1`), genuinely
non-convex global objective (`¬ ConvexOn ℝ Set.univ (globalObjective F)`), global magnitude
threshold masks (`M t i = thresholdMask (θ t i)` with `M 0 0 x_0 ≠ M 0 1 x_0` and `0 < θ 0 1`),
and active non-zero straight-through bias at `x_0`, proving that all trajectory and stepsize
hypotheses of `fiarse_nonconvex_convergence_avg` hold simultaneously together with its average
squared-gradient bound. -/
theorem exists_joint_fiarse_nondegenerate_witness (T : ℕ) (hT : 1 ≤ T) :
    ∃ (F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (M : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (θ : ℕ → Fin 2 → ℝ) (s : ℕ → EuclideanSpace ℝ (Fin 2) → Finset (Fin 2))
      (B Nset : ℕ → EuclideanSpace ℝ (Fin 2) → Fin 2 → Finset (Fin 2))
      (σSq : ℕ → Fin 2 → ℝ) (δSq : ℕ → ℝ) (x0 : EuclideanSpace ℝ (Fin 2)) (L ηs ηl : ℝ),
      F 0 ≠ F 1 ∧ ¬ ConvexOn ℝ Set.univ (globalObjective F) ∧
      (∀ t i, M t i = thresholdMask (θ t i)) ∧ M 0 0 x0 ≠ M 0 1 x0 ∧
      0 < θ 0 1 ∧ 0 < σSq 0 0 ∧ 0 < δSq 0 ∧
      tcbGrad (g 1) (M 0 1) (θ 0 1) x0 ≠ hadamard (g 1 x0) (M 0 1 x0) ∧
      0 < L ∧ 0 < ηs ∧ 0 < ηl ∧
      ηl ≤ 1 / (2 * L * Real.sqrt ((2 : ℝ) * ((2 : ℝ) + 1))) ∧
      ηl ≤ 1 / (6 * (2 : ℝ) * L * Real.sqrt (1 : ℝ)) ∧
      ηl ≤ ηs / (9 * (1 : ℝ) * (2 : ℝ) * L) ∧
      ηl ≤ 1 / (12 * (2 : ℝ) * L * Real.sqrt (2 : ℝ)) ∧
      ηl ≤ (1 : ℝ) / (32 * (2 : ℝ) * (2 : ℝ) * L * ηs) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), (0 : ℝ) ≤ globalObjective F x) ∧
      (∀ i, TauCeti.HasLipschitzGrad L (F i) (g i)) ∧
      (∀ t < T, ∀ ω : Fin T → Finset (Fin 2),
        ∑ b ∈ s t (fiarseTrajectory s B Nset g M θ 2 ηs ηl x0 ω t), σSq t b ≤ 1 / 4) ∧
      (∀ t < T, ∀ ω : Fin T → Finset (Fin 2),
        let xt := fiarseTrajectory s B Nset g M θ 2 ηs ηl x0 ω t
        ∀ b ∈ s t xt, (Nset t xt b).Nonempty) ∧
      (∀ t < T, IsMaskedLSmooth L g (M t) (θ t)) ∧
      (∀ t < T, ∀ ω : Fin T → Finset (Fin 2),
        let xt := fiarseTrajectory s B Nset g M θ 2 ηs ηl x0 ω t
        IsBoundedBlockVariance (s t xt) (B t xt) (Nset t xt) g (σSq t)) ∧
      (∀ t < T, ∀ ω : Fin T → Finset (Fin 2),
        IsMaskedReductionAt g (M t) (θ t) (δSq t)
          (fiarseTrajectory s B Nset g M θ 2 ηs ηl x0 ω t)) ∧
      (∀ t < T, ∀ ω : Fin T → Finset (Fin 2),
        let xt := fiarseTrajectory s B Nset g M θ 2 ηs ηl x0 ω t
        IsBlockMaskAligned (s t xt) (B t xt) (Nset t xt) (M t) xt) ∧
      (∀ t < T, ∀ ω : Fin T → Finset (Fin 2),
        let xt := fiarseTrajectory s B Nset g M θ 2 ηs ηl x0 ω t
        IsBlockGradConsistent (s t xt) (B t xt) (Nset t xt) g xt) ∧
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, ‖globalGrad g (fiarseTrajectory s B Nset g M θ 2 ηs ηl x0 ω t)‖ ^ 2
            ∂(fiarseUniformRunMeasure (Fin 2) 1 T) ≤
        (8 * (globalObjective F x0 - 0) * (2 : ℝ)) /
            (ηs * ηl * (2 : ℝ) * (1 : ℝ) * (T : ℝ)) +
          (64 * (2 : ℝ) / (1 : ℝ)) * ηs * ηl * (2 : ℝ) * L * (1 / 4) +
          (32 * (2 : ℝ) / (T : ℝ)) * ∑ t ∈ Finset.range T,
            (δSq t) * ∫ ω, ‖fiarseTrajectory s B Nset g M θ 2 ηs ηl x0 ω t‖ ^ 2
              ∂(fiarseUniformRunMeasure (Fin 2) 1 T) := by
  have hT_real : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le zero_lt_one hT_real
  let ηl : ℝ := 1 / (512 * (T : ℝ))
  have hηl_pos : 0 < ηl := by positivity
  have hηl_le : ηl ≤ 1 / 512 := by
    dsimp only [ηl]; rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
  let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i w ↦
    if i = 0 then clampedRamp (w 0 - 12) + localDip (w 0) + localDip (w 1)
    else clampedRamp (w 0 - 12) + localDip (w 1)
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i w ↦
    if i = 0 then vec2 (clampedRampDeriv (w 0 - 12) + localDipDeriv (w 0)) (localDipDeriv (w 1))
    else vec2 (clampedRampDeriv (w 0 - 12)) (localDipDeriv (w 1))
  let θ : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 0 else 10
  let M : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t i ↦ thresholdMask (θ t i)
  let s : ℕ → EuclideanSpace ℝ (Fin 2) → Finset (Fin 2) := fun _ _ ↦ Finset.univ
  let B : ℕ → EuclideanSpace ℝ (Fin 2) → Fin 2 → Finset (Fin 2) := fun _ _ b ↦ {b}
  let Nset : ℕ → EuclideanSpace ℝ (Fin 2) → Fin 2 → Finset (Fin 2) := fun _ _ b ↦
    if b = 0 then Finset.univ else {0}
  let σSq : ℕ → Fin 2 → ℝ := fun _ b ↦ if b = 0 then 1 / 4 else 0
  let δSq : ℕ → ℝ := fun _ ↦ 1 / 4
  let x0 : EuclideanSpace ℝ (Fin 2) := vec2 20 1
  have hcr_m12 : clampedRamp (-12) = 0 := by rw [clampedRamp_def, softZone_def]; norm_num
  have hF_ne : F 0 ≠ F 1 := by
    intro hEq; have h0 := congrFun hEq (vec2 0 0)
    simp only [F, ↓reduceIte, one_ne_zero, vec2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_sub, hcr_m12, localDip_zero] at h0; norm_num at h0
  have hnot_conv : ¬ ConvexOn ℝ Set.univ (globalObjective F) := by
    intro hconv
    have hmid : (1 / 2 : ℝ) • vec2 0 0 + (1 / 2 : ℝ) • vec2 0 8 = vec2 0 4 := by
      refine PiLp.ext fun j ↦ ?_; fin_cases j <;> simp; norm_num
    have hineq := hconv.2 (Set.mem_univ (vec2 0 0)) (Set.mem_univ (vec2 0 8))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid, smul_eq_mul, smul_eq_mul] at hineq
    simp only [globalObjective_def, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two,
      ↓reduceIte, one_ne_zero, F, vec2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_sub, hcr_m12, localDip_zero, localDip_four, localDip_eight] at hineq
    norm_num at hineq
  have hM_ne : M 0 0 x0 ≠ M 0 1 x0 := fun hEq ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hEq
    simp [M, θ, x0, thresholdMask_apply] at h1
  have htcb0 : ∀ (t : ℕ) (z : EuclideanSpace ℝ (Fin 2)),
      tcbGrad (g 0) (M t 0) (θ t 0) z = g 0 z := fun _ z ↦ by
    refine PiLp.ext fun j ↦ ?_; fin_cases j <;> simp [g, M, θ, tcbGrad_apply, thresholdMask_apply]
  have htcb1 : ∀ (t : ℕ) (z : EuclideanSpace ℝ (Fin 2)), tcbGrad (g 1) (M t 1) (θ t 1) z =
      vec2 (clampedRampDeriv (z 0 - 12) * steBiasFactor 10 (z 0)) 0 := fun t z ↦ by
    refine PiLp.ext fun j ↦ ?_; fin_cases j
    · by_cases hz : z 0 ≤ 12
      · have hrhs : clampedRampDeriv (z 0 - 12) = 0 :=
          clampedRampDeriv_eq_zero_of_nonpos (by linarith)
        by_cases hm : (10 : ℝ) ≤ |z 0| <;>
          simp [tcbGrad_apply, g, M, θ, thresholdMask_apply, hm, hrhs]
      · push Not at hz
        have hm : (10 : ℝ) ≤ |z 0| := le_trans (by linarith) (le_abs_self (z 0))
        simp [tcbGrad_apply, g, M, θ, thresholdMask_apply, hm]
    · by_cases hm : (10 : ℝ) ≤ |z 1|
      · simp [tcbGrad_apply, g, M, θ, thresholdMask_apply, hm,
          localDipDeriv_eq_zero_of_abs_ge (le_trans (by norm_num) hm)]
      · simp [tcbGrad_apply, M, θ, thresholdMask_apply, hm]
  have hbias_ne : tcbGrad (g 1) (M 0 1) (θ 0 1) x0 ≠ hadamard (g 1 x0) (M 0 1 x0) := fun hEq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq; rw [htcb1 0 x0] at h0
    have hcr8 : clampedRampDeriv (20 - 12) = 8 := by
      rw [clampedRampDeriv_def, softZoneDeriv_def]; norm_num
    simp only [x0, vec2_apply, Matrix.cons_val_zero, hcr8, steBiasFactor_def, hadamard_apply,
      g, one_ne_zero, ↓reduceIte, M, θ, thresholdMask_apply] at h0; norm_num at h0
  have hF_lb : ∀ x : EuclideanSpace ℝ (Fin 2), (0 : ℝ) ≤ globalObjective F x := fun x ↦ by
    simp only [globalObjective_def, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two,
      ↓reduceIte, one_ne_zero, F]
    have hc := clampedRamp_nonneg (x 0 - 12)
    have hd0 := localDip_nonneg (x 0); have hd1 := localDip_nonneg (x 1); positivity
  have hFsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 2 (F i) (g i) := fun i ↦ by
    fin_cases i
    · simpa [F, g] using hasLipschitzGrad_witness_F0
    · simpa [F, g] using hasLipschitzGrad_witness_F1
  have hsmooth : ∀ t < T, IsMaskedLSmooth 2 g (M t) (θ t) := fun t _ ↦ by
    rw [isMaskedLSmooth_iff]; refine ⟨by positivity, fun i w v ↦ ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta]; rw [htcb0 t, htcb0 t]; exact (hFsmooth 0).lipschitz w v
    · simp only [Fin.mk_one]
      rw [htcb1 t, htcb1 t, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, vec2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hsq := pow_le_pow_left₀ (abs_nonneg _)
        (clampedRamp_steBias_lipschitz_ten (w 0) (v 0)) 2
      rw [sq_abs, mul_pow, sq_abs] at hsq; nlinarith [sq_nonneg (w 1 - v 1)]
  have htcb_norm : ∀ (t : ℕ) (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)),
      ‖tcbGrad (g i) (M t i) (θ t i) z‖ ≤ 30 := fun t i z ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    fin_cases i
    · simp only [Fin.zero_eta]; rw [htcb0 t z]
      simp only [g, ↓reduceIte, vec2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [clampedRampDeriv_bounds (z 0 - 12), localDipDeriv_bounds (z 0),
        localDipDeriv_bounds (z 1)]
    · simp only [Fin.mk_one]; rw [htcb1 t z]
      simp only [vec2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      obtain ⟨hc0, hc12⟩ := clampedRampDeriv_bounds (z 0 - 12)
      have hs0 : 0 ≤ steBiasFactor 10 (z 0) :=
        zero_le_one.trans (one_le_steBiasFactor (by positivity) (z 0))
      have hs32 : steBiasFactor 10 (z 0) ≤ 3 / 2 := steBiasFactor_le_three_halves 10 (z 0)
      have hprod : clampedRampDeriv (z 0 - 12) * steBiasFactor 10 (z 0) ≤ 18 := by
        linarith [mul_le_mul hc12 hs32 hs0 (by positivity)]
      nlinarith [pow_le_pow_left₀ (mul_nonneg hc0 hs0) hprod 2]
  have hround_norm : ∀ (t : ℕ) (Aset : Finset (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)),
      ‖roundUpdateVec (s t z) (B t z) (Nset t z) Aset g (M t) (θ t) 2 1 ηl z‖ ≤ 120 * ηl := by
    intro t Aset z
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ ∑ k ∈ Finset.range 2,
      tcbGrad (g i) (M t i) (θ t i) (localUpdateSeq (g i) (M t i) (θ t i) ηl z k)
    have hv_norm : ∀ i : Fin 2, ‖v i‖ ≤ 60 := fun i ↦ by
      dsimp only [v]; rw [Finset.sum_range_succ, Finset.sum_range_one]
      exact (norm_add_le _ _).trans
        ((add_le_add (htcb_norm t i _) (htcb_norm t i _)).trans (by norm_num))
    have hbpa : ‖blockPartialAgg (s t z) (B t z) (Nset t z) Aset v‖ ≤ 120 := by
      rw [blockPartialAgg_def]; simp only [s, Fin.sum_univ_two]
      exact (norm_add_le _ _).trans ((add_le_add
        ((norm_blockRestrict_le _ _).trans
          (norm_subsetAvg_le _ v (by positivity) fun i _ ↦ hv_norm i))
        ((norm_blockRestrict_le _ _).trans
          (norm_subsetAvg_le _ v (by positivity) fun i _ ↦ hv_norm i))).trans (by norm_num))
    rw [roundUpdateVec_def, one_mul, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg hηl_pos.le]; nlinarith
  have htraj_ball : ∀ (ω : Fin T → Finset (Fin 2)) (t : ℕ), t ≤ T →
      ‖fiarseTrajectory s B Nset g M θ 2 1 ηl x0 ω t - x0‖ ≤ (t : ℝ) * (120 * ηl) := by
    intro ω t ht_le; induction t with
    | zero => simp
    | succ t ih =>
        have ht : t < T := ht_le
        rw [fiarseTrajectory_succ s B Nset g M θ 2 1 ηl x0 ω ht]; dsimp only
        set xt := fiarseTrajectory s B Nset g M θ 2 1 ηl x0 ω t
        rw [show xt + roundUpdateVec (s t xt) (B t xt) (Nset t xt) (ω ⟨t, ht⟩) g (M t) (θ t)
              2 1 ηl xt - x0 = (xt - x0) +
            roundUpdateVec (s t xt) (B t xt) (Nset t xt) (ω ⟨t, ht⟩) g (M t) (θ t)
              2 1 ηl xt by abel]
        have hstep := add_le_add (ih (Nat.le_of_succ_le ht_le)) (hround_norm t (ω ⟨t, ht⟩) xt)
        refine (norm_add_le _ _).trans ?_; rw [Nat.cast_succ]; linarith
  have htraj_coords : ∀ t < T, ∀ ω : Fin T → Finset (Fin 2),
      let xt := fiarseTrajectory s B Nset g M θ 2 1 ηl x0 ω t
      19 < xt 0 ∧ |xt 1| < 10 := fun t ht ω ↦ by
    dsimp only; set xt := fiarseTrajectory s B Nset g M θ 2 1 ηl x0 ω t
    have hlt1 : ‖xt - x0‖ < 1 := by
      have ht_le_T : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht.le
      have hmul := mul_le_mul_of_nonneg_right ht_le_T (by positivity : 0 ≤ 120 * ηl)
      have heq : (T : ℝ) * (120 * ηl) = 120 / 512 := by dsimp only [ηl]; field_simp [hT_pos.ne']
      linarith [htraj_ball ω t ht.le]
    have hc0 : |xt 0 - 20| < 1 := by
      simpa [x0] using (abs_coord_le_norm_fin2 (xt - x0) 0).trans_lt hlt1
    have hc1 : |xt 1 - 1| < 1 := by
      simpa [x0] using (abs_coord_le_norm_fin2 (xt - x0) 1).trans_lt hlt1
    rw [abs_lt] at hc0 hc1 ⊢; exact ⟨by linarith, by linarith, by linarith⟩
  have hglobal : ∀ w : EuclideanSpace ℝ (Fin 2), globalGrad g w =
      vec2 (clampedRampDeriv (w 0 - 12) + (1 / 2 : ℝ) * localDipDeriv (w 0))
        (localDipDeriv (w 1)) := fun w ↦ by
    refine PiLp.ext fun j ↦ ?_
    fin_cases j <;> simp [globalGrad_def, Fin.sum_univ_two, g] <;> ring
  have hvar : ∀ t < T, ∀ ω : Fin T → Finset (Fin 2),
      let xt := fiarseTrajectory s B Nset g M θ 2 1 ηl x0 ω t
      IsBoundedBlockVariance (s t xt) (B t xt) (Nset t xt) g (σSq t) := fun t _ ω ↦ by
    dsimp only; rw [isBoundedBlockVariance_iff]
    refine ⟨fun b _ ↦ by fin_cases b <;> simp [σSq], fun b _ _ w ↦ ?_⟩
    fin_cases b
    · simp only [Fin.zero_eta, Nset, ↓reduceIte, Finset.card_univ, Fintype.card_fin,
        Nat.cast_ofNat, Fin.sum_univ_two, one_ne_zero, B, σSq, g, hglobal w, ← blockRestrict_sub,
        norm_blockRestrict_sq_eq, Finset.sum_singleton, PiLp.sub_apply, vec2_apply,
        Matrix.cons_val_zero]
      nlinarith [localDipDeriv_bounds (w 0)]
    · simp only [Fin.mk_one, Nset, one_ne_zero, ↓reduceIte, Finset.card_singleton, Nat.cast_one,
        inv_one, Finset.sum_singleton, one_mul, B, σSq, g, hglobal w, ← blockRestrict_sub,
        norm_blockRestrict_sq_eq, PiLp.sub_apply, vec2_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, le_refl]
  have hred : ∀ t < T, ∀ ω : Fin T → Finset (Fin 2),
      IsMaskedReductionAt g (M t) (θ t) (δSq t)
        (fiarseTrajectory s B Nset g M θ 2 1 ηl x0 ω t) := fun t ht ω ↦ by
    set xt := fiarseTrajectory s B Nset g M θ 2 1 ηl x0 ω t
    obtain ⟨hxt0, hxt1⟩ := htraj_coords t ht ω
    rw [isMaskedReductionAt_iff]; refine ⟨by norm_num [δSq], by norm_num [δSq], fun i ↦ ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta]; rw [htcb0 t xt]
      have hhad : hadamard (g 0 xt) (M t 0 xt) = g 0 xt := by
        refine PiLp.ext fun j ↦ ?_; fin_cases j <;> simp [M, θ, thresholdMask_apply]
      rw [hhad, sub_self]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, δSq]
      positivity
    · simp only [Fin.mk_one]
      have hm0 : (10 : ℝ) ≤ |xt 0| := le_trans (by linarith) (le_abs_self (xt 0))
      have hm1 : ¬ (10 : ℝ) ≤ |xt 1| := not_le.mpr hxt1
      have hdiff : hadamard (g 1 xt) (M t 1 xt) - tcbGrad (g 1) (M t 1) (θ t 1) xt =
          vec2 (clampedRampDeriv (xt 0 - 12) * (1 - steBiasFactor 10 (xt 0))) 0 := by
        rw [htcb1 t xt]; refine PiLp.ext fun j ↦ ?_; fin_cases j
        · simp [g, M, θ, thresholdMask_apply, hm0]; ring
        · simp [g, M, θ, thresholdMask_apply, hm1]
      rw [hdiff, norm_sq_vec2, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [δSq, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      obtain ⟨hc0, hc12⟩ := clampedRampDeriv_bounds (xt 0 - 12)
      have hs0 : 1 ≤ steBiasFactor 10 (xt 0) := one_le_steBiasFactor (by positivity) (xt 0)
      have hs32 : steBiasFactor 10 (xt 0) ≤ 3 / 2 := steBiasFactor_le_three_halves 10 (xt 0)
      have habs_prod : |clampedRampDeriv (xt 0 - 12) * (1 - steBiasFactor 10 (xt 0))| ≤ 6 := by
        rw [abs_mul, abs_of_nonneg hc0]
        have hb : |1 - steBiasFactor 10 (xt 0)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith [mul_le_mul hc12 hb (abs_nonneg _) (by positivity)]
      have hsq_le : (clampedRampDeriv (xt 0 - 12) * (1 - steBiasFactor 10 (xt 0))) ^ 2 ≤ 36 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs_prod 2; rw [sq_abs] at hsq; linarith
      nlinarith [sq_nonneg (xt 1), show 361 ≤ (xt 0) ^ 2 by nlinarith]
  have halign : ∀ t < T, ∀ ω : Fin T → Finset (Fin 2),
      let xt := fiarseTrajectory s B Nset g M θ 2 1 ηl x0 ω t
      IsBlockMaskAligned (s t xt) (B t xt) (Nset t xt) (M t) xt := fun t ht ω ↦ by
    dsimp only; set xt := fiarseTrajectory s B Nset g M θ 2 1 ηl x0 ω t
    obtain ⟨hxt0, hxt1⟩ := htraj_coords t ht ω
    have hm0 : (10 : ℝ) ≤ |xt 0| := le_trans (by linarith) (le_abs_self _)
    have hm1 : ¬ (10 : ℝ) ≤ |xt 1| := not_le.mpr hxt1
    refine isBlockMaskAligned_fin2_singletons (Nset t xt) (M t) xt fun b i ↦ ?_
    fin_cases b <;> fin_cases i <;> simp [M, θ, thresholdMask_apply, hm0, hm1, Nset]
  have hcons : ∀ t < T, ∀ ω : Fin T → Finset (Fin 2),
      let xt := fiarseTrajectory s B Nset g M θ 2 1 ηl x0 ω t
      IsBlockGradConsistent (s t xt) (B t xt) (Nset t xt) g xt := fun t _ ω ↦ by
    dsimp only; set xt := fiarseTrajectory s B Nset g M θ 2 1 ηl x0 ω t
    rw [isBlockGradConsistent_iff]; intro b _; fin_cases b
    · simp [B, Nset, blockRestrict_globalGrad]
    · simp only [Fin.mk_one]; rw [hglobal xt]
      refine PiLp.ext fun j ↦ ?_; fin_cases j <;> simp [B, Nset, g, blockRestrict_apply]
  have hN : ∀ t < T, ∀ ω : Fin T → Finset (Fin 2),
      let xt := fiarseTrajectory s B Nset g M θ 2 1 ηl x0 ω t
      ∀ b ∈ s t xt, (Nset t xt b).Nonempty := fun _ _ _ b _ ↦ by fin_cases b <;> simp [Nset]
  have hsig : ∀ t < T, ∀ ω : Fin T → Finset (Fin 2),
      ∑ b ∈ s t (fiarseTrajectory s B Nset g M θ 2 1 ηl x0 ω t), σSq t b ≤ 1 / 4 :=
    fun _ _ _ ↦ by simp [s, σSq]
  have hηl1 : ηl ≤ 1 / (2 * 2 * Real.sqrt ((2 : ℝ) * ((2 : ℝ) + 1))) :=
    hηl_le.trans (one_div_le_one_div_mul_sqrt (by positivity) (by positivity) (by positivity)
      (by norm_num))
  have hηl2 : ηl ≤ 1 / (6 * (2 : ℝ) * 2 * Real.sqrt (1 : ℝ)) :=
    hηl_le.trans (by rw [one_div_le_one_div (by positivity) (by positivity)]; norm_num)
  have hηl3 : ηl ≤ (1 : ℝ) / (9 * (1 : ℝ) * (2 : ℝ) * 2) := hηl_le.trans (by norm_num)
  have hηl4 : ηl ≤ 1 / (12 * (2 : ℝ) * 2 * Real.sqrt (2 : ℝ)) :=
    hηl_le.trans (one_div_le_one_div_mul_sqrt (by positivity) (by positivity) (by positivity)
      (by norm_num))
  have hηl5 : ηl ≤ (1 : ℝ) / (32 * (2 : ℝ) * (2 : ℝ) * 2 * 1) := hηl_le.trans (by norm_num)
  have hconv := fiarse_nonconvex_convergence_avg (κ := Fin 2) (ι := Fin 2) (β := Fin 2)
    (A := 1) (K := 2) (T := T) (L := 2) (ηs := 1) (ηl := ηl) (FStar := 0)
    (sigmaTotSq := 1 / 4) (x0 := x0)
    hT (le_refl 1) (by decide) (by decide) (by norm_num) zero_lt_one hηl_pos
    (by push_cast; exact hηl1) (by push_cast; exact hηl2) (by push_cast; exact hηl3)
    (by push_cast; exact hηl4) (by push_cast; exact hηl5)
    hF_lb hFsmooth hsig hN hsmooth hvar hred halign hcons
  rw [Fintype.card_fin] at hconv; push_cast at hconv
  exact ⟨F, g, M, θ, s, B, Nset, σSq, δSq, x0, 2, 1, ηl,
    hF_ne, hnot_conv, fun _ _ ↦ rfl, hM_ne,
    by norm_num [θ], by norm_num [σSq], by norm_num [δSq], hbias_ne,
    by norm_num, zero_lt_one, hηl_pos, hηl1, hηl2, hηl3, hηl4, hηl5,
    hF_lb, hFsmooth, hsig, hN, hsmooth, hvar, hred, halign, hcons, hconv⟩

end NonVacuityWitness

end Papers.arxiv_2407_19389
