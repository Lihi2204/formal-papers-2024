module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Luxembourg, Dor Tsur, Haim Permuter,
   "TREET: TRansfer Entropy Estimation via Transformers", arXiv:2402.06919 (v1),
   https://arxiv.org/abs/2402.06919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06919.UniversalApprox
public import Papers.arxiv_2402_06919.VariationalDuality

/-!
# Statement Discrepancies and Counterexamples for TREET

Formalizes self-contained counterexamples on canonical carriers for the statement and
typographical discrepancies in Omer Luxembourg, Dor Tsur, and Haim Permuter, *TREET: TRansfer
Entropy Estimation via Transformers* (`arXiv:2402.06919v1`), proved under standard Lean axioms.

## Main declarations
* Open-domain approximation: `continuous_of_mem_transformerClass`,
  `continuous_of_mem_transformerUnionClass`, `openUnitSeqDomain`, `openPosSeqCodomain`,
  `invSeqMap`, `exists_mem_openUnitSeqDomain_lt_seqL1Dist_of_continuous`,
  `not_universal_approx_transformers_open_domain`,
  `not_forall_open_domain_universal_approx_transformers`.
* Literal FPCA & LLR reference expectation: `literalFpcaWindow`, `literalFpcaWeight`,
  `literalFpcaSeqMap`, `fpcaWeight_eq_zero_of_lt`, `literalFpcaWeight_pos`,
  `not_isCausalSeqMap_literalFpca`, `integral_exp_log_rnDeriv_ref_eq_one`,
  `integral_llr_ref_le_zero_and_ne_one`, `integral_llr_ref_lt_zero_of_ne`,
  `exists_probMeasures_real_integral_llr_ref_neg`.
* Appendix B.3 bound & empirical DV: `empiricalLinearized`,
  `one_add_empiricalLinearized_le_empiricalDV`, `exists_counterexample_appendix_eq32_abs_bound`,
  `exists_sample_counterexample_appendix_eq32`, `mul_mem_causalScalarTransformerClass`,
  `exists_width_not_bddAbove_empiricalDV_causalScalarTransformerClass`,
  `unbounded_empiricalDV_causalScalarTransformerUnionClass`,
  `not_bddAbove_empiricalDV_causalScalarTransformerUnionClass`,
  `exists_samples_not_bddAbove_empiricalDV_causalScalarTransformerUnionClass`,
  `bddAbove_empiricalDV_boundedCausalScalarTransformerClass`.

## Source correspondence
* `arXiv:2402.06919v1`: Section II-D, Section III-C.1, and Appendix B.3
  (`\label{theorem:dv_representation}`, `main.tex:1147-1276`).

## Formalization Notes
* Section II-D: open-domain uniform approximation fails on
  `(0, 1)` (`not_universal_approx_transformers_open_domain`).
* Section III-C.1 (`main.tex:489-494`): literal mask `j - i < l ∧ j ≥ i` is anti-causal
  (`not_isCausalSeqMap_literalFpca`).
* Appendix B.3 (`main.tex:1165-1169`): without `exp`, reference expectation equals
  `-(klDiv Q P).toReal ≤ 0 ≠ 1` (`integral_llr_ref_le_zero_and_ne_one`).
* Appendix B.3 (`\label{eq:dv_bound}`, `main.tex:1147-1276`): `-log x ≥ 1 - x` reverses inside
  `|·|` (`exists_counterexample_appendix_eq32_abs_bound`), and unconstrained empirical DV is
  unbounded above (`not_bddAbove_empiricalDV_causalScalarTransformerUnionClass`).
-/
@[expose] public section
namespace Papers.arxiv_2402_06919
open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Discrepancy 1: Failure of Uniform Transformer Approximation on Open Domains -/
section OpenDomainApprox
/-- Every map in `transformerClass d_i d_o l v` is globally continuous. -/
theorem continuous_of_mem_transformerClass {d_i d_o l v : ℕ}
    {g : (Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)}
    (hg : g ∈ transformerClass d_i d_o l v) : Continuous g := by
  rcases mem_transformerClass_iff.mp hg with ⟨_, _, _, _, _, p, rfl⟩; exact p.continuous_eval
/-- Every map in `transformerUnionClass d_i d_o l` is globally continuous. -/
theorem continuous_of_mem_transformerUnionClass {d_i d_o l : ℕ}
    {g : (Fin d_i → Fin l → ℝ) → (Fin d_o → Fin l → ℝ)}
    (hg : g ∈ transformerUnionClass d_i d_o l) : Continuous g := by
  rcases mem_transformerUnionClass_iff.mp hg with ⟨_, hv⟩
  exact continuous_of_mem_transformerClass hv
/-- Bounded open domain `{X : Fin 1 → Fin 1 → ℝ | X 0 0 ∈ (0, 1)}`. -/
def openUnitSeqDomain : Set (Fin 1 → Fin 1 → ℝ) := {X | X 0 0 ∈ Set.Ioo 0 1}
theorem openUnitSeqDomain_def : openUnitSeqDomain = {X | X 0 0 ∈ Set.Ioo 0 1} := rfl
@[simp, grind =] theorem mem_openUnitSeqDomain_iff {X : Fin 1 → Fin 1 → ℝ} :
    X ∈ openUnitSeqDomain ↔ X 0 0 ∈ Set.Ioo 0 1 := Iff.rfl
/-- Open positive codomain `{Z : Fin 1 → Fin 1 → ℝ | 0 < Z 0 0}`. -/
def openPosSeqCodomain : Set (Fin 1 → Fin 1 → ℝ) := {Z | 0 < Z 0 0}
theorem openPosSeqCodomain_def : openPosSeqCodomain = {Z | 0 < Z 0 0} := rfl
@[simp, grind =] theorem mem_openPosSeqCodomain_iff {Z : Fin 1 → Fin 1 → ℝ} :
    Z ∈ openPosSeqCodomain ↔ 0 < Z 0 0 := Iff.rfl
/-- Entrywise reciprocal map `X ↦ (X 0 0)⁻¹` on scalar length-`1` sequences. -/
noncomputable def invSeqMap (X : Fin 1 → Fin 1 → ℝ) : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ (X 0 0)⁻¹
theorem invSeqMap_def (X : Fin 1 → Fin 1 → ℝ) : invSeqMap X = fun _ _ ↦ (X 0 0)⁻¹ := rfl
@[simp, grind =] theorem invSeqMap_apply (X : Fin 1 → Fin 1 → ℝ) (o t : Fin 1) :
    invSeqMap X o t = (X 0 0)⁻¹ := rfl
/-- For every globally continuous `g` on `Fin 1 → Fin 1 → ℝ` and `R : ℝ`, `seqL1Dist (invSeqMap u)
(g u)` exceeds `R` at some `u ∈ openUnitSeqDomain`. -/
theorem exists_mem_openUnitSeqDomain_lt_seqL1Dist_of_continuous
    {g : (Fin 1 → Fin 1 → ℝ) → (Fin 1 → Fin 1 → ℝ)} (hg : Continuous g) (R : ℝ) :
    ∃ u ∈ openUnitSeqDomain, R < seqL1Dist (invSeqMap u) (g u) := by
  let γ : ℝ → (Fin 1 → Fin 1 → ℝ) := fun x _ _ ↦ x
  have hγ : Continuous γ := continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_id
  have hφ : Continuous fun x : ℝ ↦ |g (γ x) 0 0| :=
    continuous_abs.comp ((continuous_apply 0).comp ((continuous_apply 0).comp (hg.comp hγ)))
  obtain ⟨M, hM⟩ := (isCompact_Icc.image (s := Set.Icc (0 : ℝ) 1) hφ).bddAbove
  let B : ℝ := max 0 R + max 0 M + 2
  have hB1 : 1 < B := by linarith [le_max_left 0 R, le_max_left 0 M]
  have hx0 : 0 < B⁻¹ := inv_pos.mpr (zero_lt_one.trans hB1)
  have hx1 : B⁻¹ < 1 := inv_lt_one_of_one_lt₀ hB1
  refine ⟨γ B⁻¹, ⟨hx0, hx1⟩, ?_⟩
  have hg_le : |g (γ B⁻¹) 0 0| ≤ M := hM ⟨B⁻¹, ⟨hx0.le, hx1.le⟩, rfl⟩
  have hinv : invSeqMap (γ B⁻¹) 0 0 = B := by simp only [invSeqMap_apply, γ, inv_inv]
  have hseq := abs_sub_le_seqL1Dist (invSeqMap (γ B⁻¹)) (g (γ B⁻¹)) 0 0; rw [hinv] at hseq
  linarith [le_abs_self (B - g (γ B⁻¹) 0 0), le_abs_self (g (γ B⁻¹) 0 0),
    le_max_right 0 R, le_max_right 0 M]
/-- **Failure of uniform transformer approximation on open domains**: `openUnitSeqDomain` and
`openPosSeqCodomain` are open, and `invSeqMap` is continuous on `openUnitSeqDomain` with values in
`openPosSeqCodomain`, yet no transformer in `transformerClass 1 1 1 v` or
`transformerUnionClass 1 1 1` achieves uniform `seqL1Dist` error `≤ ε` for any `ε > 0`. -/
theorem not_universal_approx_transformers_open_domain :
    IsOpen openUnitSeqDomain ∧ IsOpen openPosSeqCodomain ∧
      ContinuousOn invSeqMap openUnitSeqDomain ∧
      MapsTo invSeqMap openUnitSeqDomain openPosSeqCodomain ∧
      (∀ (v : ℕ), ∀ g ∈ transformerClass 1 1 1 v, ∀ ε : ℝ, 0 < ε →
        ∃ u ∈ openUnitSeqDomain, ε < seqL1Dist (invSeqMap u) (g u)) ∧
      (∀ g ∈ transformerUnionClass 1 1 1, ∀ ε : ℝ, 0 < ε →
        ∃ u ∈ openUnitSeqDomain, ε < seqL1Dist (invSeqMap u) (g u)) := by
  have heval00 : Continuous fun X : Fin 1 → Fin 1 → ℝ ↦ X 0 0 :=
    (continuous_apply 0).comp (continuous_apply 0)
  refine ⟨isOpen_Ioo.preimage heval00, (isOpen_lt continuous_const continuous_id).preimage heval00,
    continuousOn_pi.mpr fun _ ↦ continuousOn_pi.mpr fun _ ↦
      heval00.continuousOn.inv₀ fun _ hX ↦ hX.1.ne', fun _ hX ↦ inv_pos.mpr hX.1,
    fun _ _ hg ε _ ↦ exists_mem_openUnitSeqDomain_lt_seqL1Dist_of_continuous
      (continuous_of_mem_transformerClass hg) ε,
    fun _ hg ε _ ↦ exists_mem_openUnitSeqDomain_lt_seqL1Dist_of_continuous
      (continuous_of_mem_transformerUnionClass hg) ε⟩
/-- Negation of the uncompactified open-domain universal approximation statement on length-`1`
scalar sequences. -/
theorem not_forall_open_domain_universal_approx_transformers :
    ¬ ∀ (U Z : Set (Fin 1 → Fin 1 → ℝ)) (f : (Fin 1 → Fin 1 → ℝ) → (Fin 1 → Fin 1 → ℝ)),
      IsOpen U → IsOpen Z → ContinuousOn f U → MapsTo f U Z → ∀ ε : ℝ, 0 < ε →
        ∃ v : ℕ, ∃ g ∈ transformerClass 1 1 1 v, ∀ u ∈ U, seqL1Dist (f u) (g u) ≤ ε := by
  intro hall
  rcases not_universal_approx_transformers_open_domain with ⟨hUo, hZo, hfc, hfU, hfail, _⟩
  obtain ⟨v, g, hg, happrox⟩ :=
    hall openUnitSeqDomain openPosSeqCodomain invSeqMap hUo hZo hfc hfU 1 zero_lt_one
  obtain ⟨u, hu, hgt⟩ := hfail v g hg 1 zero_lt_one; exact not_lt_of_ge (happrox u hu) hgt
end OpenDomainApprox

/-! ### Discrepancy 2: Anti-Causality of the Literal Banded Mask Condition -/
section LiteralFpcaMask
/-- Active key-index window `{j : Fin L | j ≥ i ∧ j.1 - i.1 < l}` of the literal banded mask. -/
def literalFpcaWindow {L : ℕ} (l : ℕ) (i : Fin L) : Finset (Fin L) :=
  Finset.univ.filter fun j : Fin L ↦ j ≥ i ∧ j.1 - i.1 < l
theorem literalFpcaWindow_def {L : ℕ} (l : ℕ) (i : Fin L) :
    literalFpcaWindow l i = Finset.univ.filter fun j : Fin L ↦ j ≥ i ∧ j.1 - i.1 < l := rfl
@[simp, grind =] theorem mem_literalFpcaWindow_iff {L l : ℕ} {i j : Fin L} :
    j ∈ literalFpcaWindow l i ↔ j ≥ i ∧ j.1 - i.1 < l := by
  simp only [literalFpcaWindow_def, Finset.mem_filter, Finset.mem_univ, true_and]
/-- Softmax attention weight over `literalFpcaWindow l i` induced by `j ≥ i ∧ j.1 - i.1 < l`. -/
noncomputable def literalFpcaWeight {L d : ℕ} (l : ℕ) (q k : Fin L → Fin d → ℝ)
    (i j : Fin L) : ℝ := if j ≥ i ∧ j.1 - i.1 < l then
      (literalFpcaWindow l i).softmax (fun m ↦ dotProduct (q i) (k m)) j else 0
theorem literalFpcaWeight_def {L d : ℕ} (l : ℕ) (q k : Fin L → Fin d → ℝ) (i j : Fin L) :
    literalFpcaWeight l q k i j = if j ≥ i ∧ j.1 - i.1 < l then
      (literalFpcaWindow l i).softmax (fun m ↦ dotProduct (q i) (k m)) j else 0 := rfl
/-- Self-attention sequence map with identity projections `q_t = k_t = v_t = U_{\cdot, t}` under
`literalFpcaWeight`. -/
noncomputable def literalFpcaSeqMap {d L : ℕ} (l : ℕ)
    (U : Fin d → Fin L → ℝ) : Fin d → Fin L → ℝ :=
  fun r i ↦ ∑ j : Fin L, literalFpcaWeight l (fun t c ↦ U c t) (fun t c ↦ U c t) i j * U r j
theorem literalFpcaSeqMap_apply {d L : ℕ} (l : ℕ) (U : Fin d → Fin L → ℝ) (r : Fin d)
    (i : Fin L) : literalFpcaSeqMap l U r i =
      ∑ j : Fin L, literalFpcaWeight l (fun t c ↦ U c t) (fun t c ↦ U c t) i j * U r j := rfl
/-- Every causal `fpcaWeight` vanishes strictly in the future (`i < j`). -/
theorem fpcaWeight_eq_zero_of_lt {d : ℕ} (l : ℕ) (q k : ℕ → Fin d → ℝ) {i j : ℕ} (hij : i < j) :
    fpcaWeight l q k i j = 0 :=
  fpcaWeight_of_notMem_Icc l q k fun hmem ↦ (Finset.mem_Icc.mp hmem).2.not_gt hij
/-- Whenever `j ≥ i` and `j.1 - i.1 < l`, `literalFpcaWeight l q k i j` is strictly positive. -/
theorem literalFpcaWeight_pos {L d l : ℕ} (q k : Fin L → Fin d → ℝ) {i j : Fin L}
    (hge : j ≥ i) (hlt : j.1 - i.1 < l) : 0 < literalFpcaWeight l q k i j := by
  have hj : j ∈ literalFpcaWindow l i := mem_literalFpcaWindow_iff.mpr ⟨hge, hlt⟩
  rw [literalFpcaWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hge, hlt⟩ h, Finset.softmax_apply]
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, hj⟩)
/-- **Anti-causality of the literal banded mask**: for `L = 2`, `l = 2`, `literalFpcaSeqMap 2` is
not causal since two inputs agreeing at `t = 0` differ strictly at output `t = 0`. -/
theorem not_isCausalSeqMap_literalFpca :
    (∃ U₀ U₁ : Fin 1 → Fin 2 → ℝ, (∀ r (t : Fin 2), t ≤ 0 → U₀ r t = U₁ r t) ∧
      literalFpcaSeqMap 2 U₀ 0 0 ≠ literalFpcaSeqMap 2 U₁ 0 0) ∧
    ¬ IsCausalSeqMap (literalFpcaSeqMap (d := 1) (L := 2) 2) := by
  let U₀ : Fin 1 → Fin 2 → ℝ := 0; let U₁ : Fin 1 → Fin 2 → ℝ := fun _ t ↦ if t = 0 then 0 else 1
  have hagree : ∀ r (t : Fin 2), t ≤ 0 → U₀ r t = U₁ r t := fun _ t ht ↦ by
    obtain rfl : t = 0 := Fin.le_zero_iff.mp ht; simp only [U₀, U₁, Pi.zero_apply, ↓reduceIte]
  have hval0 : literalFpcaSeqMap 2 U₀ 0 0 = 0 := by
    simp only [literalFpcaSeqMap_apply, U₀, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hpos1 : 0 < literalFpcaSeqMap 2 U₁ 0 0 := by
    rw [literalFpcaSeqMap_apply, Fin.sum_univ_two]; change 0 < _ * (0 : ℝ) + _ * (1 : ℝ)
    rw [mul_zero, zero_add, mul_one]; exact literalFpcaWeight_pos _ _ (Fin.zero_le _) (by decide)
  have hne : literalFpcaSeqMap 2 U₀ 0 0 ≠ literalFpcaSeqMap 2 U₁ 0 0 := hval0 ▸ hpos1.ne
  exact ⟨⟨U₀, U₁, hagree, hne⟩, fun hc ↦ hne ((isCausalSeqMap_def _).mp hc U₀ U₁ 0 hagree 0)⟩
end LiteralFpcaMask

/-! ### Discrepancy 3: Reference Expectation of the Optimal Log-Likelihood Ratio -/
section ReferenceExpectationLLR
/-- For `P ≪ Q` and `Q ≪ P`, `exp (log ((P.rnDeriv Q x).toReal))` integrates to `1` under `Q`. -/
theorem integral_exp_log_rnDeriv_ref_eq_one {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    ∫ x, Real.exp (Real.log ((P.rnDeriv Q x).toReal)) ∂Q = 1 := by
  have hexp_ae : (fun x ↦ Real.exp (Real.log ((P.rnDeriv Q x).toReal))) =ᵐ[Q]
      fun x ↦ (P.rnDeriv Q x).toReal := by
    filter_upwards [hQP.ae_le (Measure.rnDeriv_pos hPQ), Measure.rnDeriv_lt_top P Q] with _ hx0 hxt
    exact Real.exp_log (ENNReal.toReal_pos hx0.ne' hxt.ne)
  rw [integral_congr_ae hexp_ae, Measure.integral_toReal_rnDeriv hPQ, probReal_univ]
private lemma log_rnDeriv_eq_neg_llr_ae {α : Type*} [MeasurableSpace α] {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P) :
    (fun x ↦ Real.log ((P.rnDeriv Q x).toReal)) =ᵐ[Q] fun x ↦ -llr Q P x := by
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := Q) hQP, Q.rnDeriv_self,
    hQP.ae_le (Measure.rnDeriv_pos hPQ), Measure.rnDeriv_lt_top P Q,
    Measure.rnDeriv_pos hQP, hQP.ae_le (Measure.rnDeriv_lt_top Q P)] with
    x hxeq hself hPQ0 hPQt hQP0 hQPt
  have h1 := ENNReal.toReal_pos hPQ0.ne' hPQt.ne; have h2 := ENNReal.toReal_pos hQP0.ne' hQPt.ne
  have hprod : (Q.rnDeriv P x).toReal * (P.rnDeriv Q x).toReal = 1 := by
    rw [← ENNReal.toReal_mul, ← Pi.mul_apply, hxeq, hself, ENNReal.toReal_one]
  have hlog : Real.log ((Q.rnDeriv P x).toReal) + Real.log ((P.rnDeriv Q x).toReal) = 0 := by
    rw [← Real.log_mul h2.ne' h1.ne', hprod, Real.log_one]
  rw [llr_def]; linarith
/-- **Missing `exp` in reference expectation of the optimal log-likelihood ratio**: for `P ≪ Q` and
`Q ≪ P` with `Q`-integrable log-likelihood ratio, `∫ exp(f*) ∂Q = 1`, whereas `∫ f* ∂Q =
-(klDiv Q P).toReal ≤ 0 ≠ 1`. -/
theorem integral_llr_ref_le_zero_and_ne_one {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hQP : Q ≪ P) (hint : Integrable (fun x ↦ Real.log ((P.rnDeriv Q x).toReal)) Q) :
    klDiv Q P ≠ ⊤ ∧ ∫ x, Real.exp (Real.log ((P.rnDeriv Q x).toReal)) ∂Q = 1 ∧
      ∫ x, Real.log ((P.rnDeriv Q x).toReal) ∂Q = -(klDiv Q P).toReal ∧
      ∫ x, Real.log ((P.rnDeriv Q x).toReal) ∂Q ≤ 0 ∧
      ∫ x, Real.log ((P.rnDeriv Q x).toReal) ∂Q ≠ 1 := by
  have hae := log_rnDeriv_eq_neg_llr_ae hPQ hQP
  have hint_QP : Integrable (llr Q P) Q :=
    hint.neg.congr (hae.mono fun _ hx ↦ by dsimp only [Pi.neg_apply] at hx ⊢; linarith)
  have hne_top : klDiv Q P ≠ ⊤ := klDiv_ne_top hQP hint_QP
  have heq : ∫ x, Real.log ((P.rnDeriv Q x).toReal) ∂Q = -(klDiv Q P).toReal := by
    rw [integral_congr_ae hae, integral_neg, toReal_klDiv hQP hint_QP, probReal_univ,
      probReal_univ, add_sub_cancel_right]
  have hle : ∫ x, Real.log ((P.rnDeriv Q x).toReal) ∂Q ≤ 0 :=
    heq ▸ neg_nonpos.mpr ENNReal.toReal_nonneg
  exact ⟨hne_top, integral_exp_log_rnDeriv_ref_eq_one P Q hPQ hQP, heq, hle, by linarith⟩
/-- When `P ≠ Q` in addition to `P ≪ Q`, `Q ≪ P`, and `Q`-integrability, the un-exponentiated
reference expectation is strictly negative. -/
theorem integral_llr_ref_lt_zero_of_ne {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    (hQP : Q ≪ P) (hne : P ≠ Q) (hint : Integrable (fun x ↦ Real.log ((P.rnDeriv Q x).toReal)) Q) :
    ∫ x, Real.log ((P.rnDeriv Q x).toReal) ∂Q < 0 := by
  rcases integral_llr_ref_le_zero_and_ne_one P Q hPQ hQP hint with ⟨hne_top, _, heq, _, _⟩
  linarith [ENNReal.toReal_pos (fun h0 ↦ hne (klDiv_eq_zero_iff.mp h0).symm) hne_top]
/-- Concrete Lebesgue-absolutely-continuous probability measures `P, Q` on `ℝ` (`P ≪ volume` and
`Q ≪ volume`) where `x ↦ log ((P.rnDeriv Q x).toReal)` attains `(klDiv P Q).toReal` and satisfies
`∫ exp(f*) ∂Q = 1` while `∫ f* ∂Q = (1/2) * log(3/4) < 0`. -/
theorem exists_probMeasures_real_integral_llr_ref_neg :
    ∃ P Q : Measure ℝ, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      P ≪ (volume : Measure ℝ) ∧ Q ≪ (volume : Measure ℝ) ∧ P ≪ Q ∧ Q ≪ P ∧
      Integrable (fun x ↦ Real.log ((P.rnDeriv Q x).toReal)) P ∧
      Integrable (fun x ↦ Real.log ((P.rnDeriv Q x).toReal)) Q ∧
      dvFunctional P Q (fun x ↦ Real.log ((P.rnDeriv Q x).toReal)) = (klDiv P Q).toReal ∧
      ∫ x, Real.exp (Real.log ((P.rnDeriv Q x).toReal)) ∂Q = 1 ∧
      ∫ x, Real.log ((P.rnDeriv Q x).toReal) ∂Q = (1 / 2 : ℝ) * Real.log (3 / 4) ∧
      ∫ x, Real.log ((P.rnDeriv Q x).toReal) ∂Q < 0 := by
  let I : Set ℝ := Set.Icc 0 1
  let I₁ : Set ℝ := Set.Icc 0 (1 / 2)
  let I₂ : Set ℝ := Set.Ioc (1 / 2) 1
  have hI_disj : Disjoint I₁ I₂ := Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
  have hI_union : I₁ ∪ I₂ = I := Set.Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)
  let Q : Measure ℝ := (volume : Measure ℝ).restrict I
  have hQ_split : Q = (volume : Measure ℝ).restrict I₁ + (volume : Measure ℝ).restrict I₂ := by
    rw [← Measure.restrict_union hI_disj measurableSet_Ioc, hI_union]
  let ρ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (if x ≤ 1 / 2 then (1 / 2 : ℝ) else 3 / 2)
  let P : Measure ℝ := Q.withDensity ρ
  have hρ_meas : Measurable ρ := ENNReal.measurable_ofReal.comp
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have hQ_vol : Q ≪ (volume : Measure ℝ) := Measure.restrict_le_self.absolutelyContinuous
  have hPQ : P ≪ Q := withDensity_absolutelyContinuous Q ρ
  have hP_vol : P ≪ (volume : Measure ℝ) := hPQ.trans hQ_vol
  have hQP : Q ≪ P := withDensity_absolutelyContinuous' hρ_meas.aemeasurable
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_zero_iff.mpr (by split_ifs <;> norm_num))
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have hP_prob : IsProbabilityMeasure P := ⟨by
    have hc1 : ∫⁻ x in I₁, ρ x ∂volume = ∫⁻ _ in I₁, ENNReal.ofReal (1 / 2) ∂volume :=
      setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ by simp only [ρ, hx.2, ↓reduceIte]
    have hc2 : ∫⁻ x in I₂, ρ x ∂volume = ∫⁻ _ in I₂, ENNReal.ofReal (3 / 2) ∂volume :=
      setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        simp only [ρ, not_le_of_gt hx.1, ↓reduceIte]
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hQ_split, lintegral_add_measure,
      hc1, hc2, setLIntegral_const, setLIntegral_const, Real.volume_Icc, Real.volume_Ioc]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) * (1 / 2 - 0) + (3 / 2) * (1 - 1 / 2) = 1 by norm_num, ENNReal.ofReal_one]⟩
  let g : ℝ → ℝ := fun x ↦ if x ≤ 1 / 2 then Real.log (1 / 2) else Real.log (3 / 2)
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hg_bdd : ∀ x : ℝ, ‖g x‖ ≤ |Real.log (1 / 2)| + |Real.log (3 / 2)| := fun x ↦ by
    rw [Real.norm_eq_abs]; dsimp only [g]
    split_ifs <;> [linarith [abs_nonneg (Real.log (3 / 2))];
      linarith [abs_nonneg (Real.log (1 / 2))]]
  have hrn_Q : (fun x ↦ Real.log ((P.rnDeriv Q x).toReal)) =ᵐ[Q] g := by
    filter_upwards [Measure.rnDeriv_withDensity Q hρ_meas] with x hx
    rw [hx]; dsimp only [ρ, g]; split_ifs <;> rw [ENNReal.toReal_ofReal (by norm_num)]
  have hdir_int : ∀ μ : Measure ℝ, IsFiniteMeasure μ → Integrable g μ := fun _ _ ↦
    Integrable.of_bound hg_meas.aestronglyMeasurable _ (Eventually.of_forall hg_bdd)
  have hint_Q := (hdir_int Q inferInstance).congr hrn_Q.symm
  have hint_P := (hdir_int P inferInstance).congr (hrn_Q.filter_mono hPQ.ae_le).symm
  have hint_val : ∫ x, Real.log ((P.rnDeriv Q x).toReal) ∂Q = (1 / 2 : ℝ) * Real.log (3 / 4) := by
    have hi1 : ∫ x in I₁, g x ∂volume = ∫ _ in I₁, Real.log (1 / 2) ∂volume :=
      setIntegral_congr_fun measurableSet_Icc fun x hx ↦ by simp only [g, hx.2, ↓reduceIte]
    have hi2 : ∫ x in I₂, g x ∂volume = ∫ _ in I₂, Real.log (3 / 2) ∂volume :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
        simp only [g, not_le_of_gt hx.1, ↓reduceIte]
    rw [integral_congr_ae hrn_Q, hQ_split,
      integral_add_measure (hdir_int _ inferInstance) (hdir_int _ inferInstance),
      hi1, hi2, setIntegral_const, setIntegral_const, Measure.real_def, Measure.real_def,
      Real.volume_Icc, Real.volume_Ioc, smul_eq_mul, smul_eq_mul]
    rw [show (1 / 2 : ℝ) - 0 = 1 / 2 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ENNReal.toReal_ofReal (by norm_num), ← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hneg : ∫ x, Real.log ((P.rnDeriv Q x).toReal) ∂Q < 0 :=
    hint_val ▸ mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
  exact ⟨P, Q, hP_prob, hQ_prob, hP_vol, hQ_vol, hPQ, hQP, hint_P, hint_Q,
    dvFunctional_log_rnDeriv_eq_klDiv_toReal P Q hPQ hQP hint_P,
    integral_exp_log_rnDeriv_ref_eq_one P Q hPQ hQP, hint_val, hneg⟩
end ReferenceExpectationLLR
/-! ### Discrepancy 4: Linearized Absolute-Value Bound and Unconstrained Empirical DV Supremum -/
section AppendixBoundAndEmpiricalSupremum
private lemma log_two_lt_one : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr <| by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
/-- Linearized empirical objective `(1/n) ∑ g(posSamples i) - (1/n) ∑ exp(g(refSamples i))`. -/
noncomputable def empiricalLinearized {E : Type*} (n : ℕ) (posSamples refSamples : ℕ → E)
    (g : E → ℝ) : ℝ := (∑ i ∈ Finset.range n, g (posSamples i)) / (n : ℝ) -
      (∑ i ∈ Finset.range n, Real.exp (g (refSamples i))) / (n : ℝ)
theorem empiricalLinearized_def {E : Type*} (n : ℕ) (posSamples refSamples : ℕ → E) (g : E → ℝ) :
    empiricalLinearized n posSamples refSamples g =
      (∑ i ∈ Finset.range n, g (posSamples i)) / (n : ℝ) -
        (∑ i ∈ Finset.range n, Real.exp (g (refSamples i))) / (n : ℝ) := rfl
/-- Because `log x ≤ x - 1` for `x > 0`, `1 + empiricalLinearized ≤ empiricalDV` for `n ≥ 1`. -/
theorem one_add_empiricalLinearized_le_empiricalDV {E : Type*} {n : ℕ} (hn : 0 < n)
    (posSamples refSamples : ℕ → E) (g : E → ℝ) :
    1 + empiricalLinearized n posSamples refSamples g ≤ empiricalDV n posSamples refSamples g := by
  have hx_pos := div_pos (Finset.sum_pos (fun i _ ↦ Real.exp_pos (g (refSamples i)))
    ⟨0, Finset.mem_range.mpr hn⟩) (Nat.cast_pos.mpr hn)
  rw [empiricalLinearized_def, empiricalDV_def]; linarith [Real.log_le_sub_one_of_pos hx_pos]
/-- **Failure of the absolute-value step from `log x ≤ x - 1`**: there exist `d ≥ 0`, `x > 0`,
`s_log`, and `s_lin` satisfying `Real.log x ≤ x - 1` and `1 + s_lin ≤ s_log` while strictly
violating `|s_log - d| ≤ |1 - d + s_lin|`. -/
theorem exists_counterexample_appendix_eq32_abs_bound :
    ∃ d s_log s_lin x : ℝ, 0 ≤ d ∧ 0 < x ∧ Real.log x ≤ x - 1 ∧ 1 + s_lin ≤ s_log ∧
      |1 - d + s_lin| < |s_log - d| := by
  have hpos : 0 < 1 - Real.log 2 := sub_pos.mpr log_two_lt_one
  refine ⟨0, 1 - Real.log 2, -1, 2, le_rfl, by norm_num,
    Real.log_le_sub_one_of_pos (by norm_num), by linarith, ?_⟩
  simp only [sub_zero, add_neg_cancel, abs_zero, abs_of_pos hpos]; exact hpos
/-- **Boundedness on compact weight-bounded classes**: for every `v` and `B`, `empiricalDV` over
`boundedCausalScalarTransformerClass d_i l v B` is bounded above for all sample trajectories. -/
theorem bddAbove_empiricalDV_boundedCausalScalarTransformerClass
    (d_i l v : ℕ) (B : ℝ) (n : ℕ) (posSamples refSamples : ℕ → (Fin d_i → Fin (l + 1) → ℝ)) :
    BddAbove (empiricalDV n posSamples refSamples ''
      boundedCausalScalarTransformerClass d_i l v B) := by
  classical
  let K_fin := (Finset.range n).image posSamples ∪ (Finset.range n).image refSamples
  have hposK : ∀ i < n, posSamples i ∈ (↑K_fin : Set _) := fun i hi ↦ Finset.mem_coe.mpr
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩))
  have hrefK : ∀ j < n, refSamples j ∈ (↑K_fin : Set _) := fun j hj ↦ Finset.mem_coe.mpr
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))
  obtain ⟨S, _, hcov⟩ := exists_finite_eps_net_boundedCausalScalarTransformerClass (d_i := d_i)
    (l := l) (v := v) B K_fin.finite_toSet.isCompact zero_lt_one
  obtain ⟨M, hM⟩ := (S.image (empiricalDV n posSamples refSamples)).bddAbove
  refine ⟨M + 2, ?_⟩; rintro y ⟨f, hf, rfl⟩; obtain ⟨g, hgS, hfg⟩ := hcov f hf
  have hdiff := abs_empiricalDV_sub_le_of_abs_sub_le n hposK hrefK zero_le_one fun x hx ↦
    (hfg x hx).le
  linarith [hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hgS)),
    le_abs_self (empiricalDV n posSamples refSamples f - empiricalDV n posSamples refSamples g)]
/-- Sample-level counterexample (`n = 1`, `d = 0`) on the causal scalar transformer class
`boundedCausalScalarTransformerClass 1 0 1 1` where `1 + empiricalLinearized ≤ empiricalDV` holds
across the class and both empirical suprema are finite, yet
`|treetClassDvy 1 posSamples refSamples G - d| ≤ |1 - d + sSup (empiricalLinearized … '' G)|`
strictly fails. -/
theorem exists_sample_counterexample_appendix_eq32 :
    ∃ (posSamples refSamples : ℕ → (Fin 1 → Fin 1 → ℝ)) (d : ℝ),
      0 ≤ d ∧ (boundedCausalScalarTransformerClass 1 0 1 1).Nonempty ∧
      BddAbove (empiricalDV 1 posSamples refSamples ''
        boundedCausalScalarTransformerClass 1 0 1 1) ∧
      BddAbove (empiricalLinearized 1 posSamples refSamples ''
        boundedCausalScalarTransformerClass 1 0 1 1) ∧
      (∀ g ∈ boundedCausalScalarTransformerClass 1 0 1 1,
        1 + empiricalLinearized 1 posSamples refSamples g ≤
          empiricalDV 1 posSamples refSamples g) ∧
      |1 - d + sSup (empiricalLinearized 1 posSamples refSamples ''
          boundedCausalScalarTransformerClass 1 0 1 1)| <
        |treetClassDvy 1 posSamples refSamples
          (boundedCausalScalarTransformerClass 1 0 1 1) - d| := by
  let G := boundedCausalScalarTransformerClass 1 0 1 1
  let posSamples : ℕ → (Fin 1 → Fin 1 → ℝ) := fun _ _ _ ↦ -10
  let refSamples : ℕ → (Fin 1 → Fin 1 → ℝ) := fun _ _ _ ↦ -11
  have h0G : (0 : (Fin 1 → Fin 1 → ℝ) → ℝ) ∈ G :=
    zero_mem_boundedCausalScalarTransformerClass zero_le_one
  have hlin_ub : ∀ g ∈ G, empiricalLinearized 1 posSamples refSamples g ≤ -(1 / 2 : ℝ) := by
    intro g hg
    rcases mem_boundedCausalScalarTransformerClass_iff.mp hg with
      ⟨d_e, h, d_m, d_r, hbud, p, hp, rfl⟩
    rcases eq_or_ne d_e 0 with rfl | hde
    · have hdv0 : empiricalDV 1 posSamples refSamples (seqFinalReadout p.causalEval) = 0 := by
        rw [empiricalDV_def]
        simp [seqFinalReadout_def, TransformerBlock.causalEval_def, TransformerBlock.outProj_def,
          Real.log_exp]
      linarith [one_add_empiricalLinearized_le_empiricalDV Nat.one_pos posSamples refSamples
        (seqFinalReadout p.causalEval)]
    · have hd1 : d_e = 1 := by omega
      have hh0 : h = 0 := by omega
      have hdm0 : d_m = 0 := by omega
      have hdr0 : d_r = 0 := by omega
      subst hd1 hh0 hdm0 hdr0
      let a : ℝ := p.wOut 0 0 * p.w1 0 0
      let b : ℝ := p.wOut 0 0 * (p.posEnc 0 0 + p.b2 0) + p.bOut 0
      have heval : ∀ X : Fin 1 → Fin 1 → ℝ, seqFinalReadout p.causalEval X = a * X 0 0 + b := by
        intro X
        simp only [seqFinalReadout_def, Fin.last_zero, TransformerBlock.causalEval_def,
          TransformerBlock.outProj_def, TransformerBlock.ffLayer_def,
          TransformerBlock.causalAttnLayer_def, TransformerBlock.posEncoded_def,
          Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, a, b]
        ring
      rcases le_or_gt a (1 / 2) with ha | ha
      · have hdv_a : empiricalDV 1 posSamples refSamples (seqFinalReadout p.causalEval) = a := by
          rw [empiricalDV_def]
          simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, div_one, heval,
            posSamples, refSamples, Real.log_exp]
          ring
        linarith [one_add_empiricalLinearized_le_empiricalDV Nat.one_pos posSamples refSamples
          (seqFinalReadout p.causalEval)]
      · rcases hp with ⟨_, hpe, _, _, _, _, _, _, _, hb2, hwOut, hbOut⟩
        have hb_le : b ≤ 3 := by
          have h1 : |p.posEnc 0 0 + p.b2 0| ≤ 2 :=
            (abs_add_le _ _).trans (by linarith [hpe 0 0, hb2 0])
          have h2 : |p.wOut 0 0 * (p.posEnc 0 0 + p.b2 0)| ≤ 2 := by
            rw [abs_mul]
            exact (mul_le_mul (hwOut 0 0) h1 (abs_nonneg _) zero_le_one).trans (by norm_num)
          linarith [le_abs_self (p.wOut 0 0 * (p.posEnc 0 0 + p.b2 0)), le_abs_self (p.bOut 0),
            hbOut 0]
        have hpos_lt : seqFinalReadout p.causalEval (posSamples 0) < -2 := by
          rw [heval]; dsimp only [posSamples]; linarith
        have hexp_pos : 0 < Real.exp (seqFinalReadout p.causalEval (refSamples 0)) :=
          Real.exp_pos _
        rw [empiricalLinearized_def]
        simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_one, div_one]
        linarith
  have hbdd_dv := bddAbove_empiricalDV_boundedCausalScalarTransformerClass
    1 0 1 1 1 posSamples refSamples
  have hbdd_lin : BddAbove (empiricalLinearized 1 posSamples refSamples '' G) :=
    ⟨-(1 / 2 : ℝ), by rintro _ ⟨g, hg, rfl⟩; exact hlin_ub g hg⟩
  let p₁ : TransformerBlock 1 1 1 1 0 0 0 :=
    ⟨fun _ _ ↦ 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, fun _ _ ↦ 1, 0⟩
  have hg₁G : seqFinalReadout p₁.causalEval ∈ G :=
    ⟨1, 0, 0, 0, le_rfl, p₁, by simp [p₁], rfl⟩
  have hdv₁ : empiricalDV 1 posSamples refSamples (seqFinalReadout p₁.causalEval) = 1 := by
    rw [empiricalDV_def]
    simp [seqFinalReadout_def, TransformerBlock.causalEval_def, TransformerBlock.outProj_def,
      TransformerBlock.ffLayer_def, TransformerBlock.causalAttnLayer_def,
      TransformerBlock.posEncoded_def, p₁, posSamples, refSamples, Real.log_exp]; norm_num
  have hlin₀ : empiricalLinearized 1 posSamples refSamples 0 = -1 := by
    rw [empiricalLinearized_def]; simp
  have hs_dv : 1 ≤ treetClassDvy 1 posSamples refSamples G := by
    rw [treetClassDvy_def]; exact hdv₁ ▸ le_csSup hbdd_dv ⟨_, hg₁G, rfl⟩
  have hs_lin_lo : -1 ≤ sSup (empiricalLinearized 1 posSamples refSamples '' G) :=
    hlin₀ ▸ le_csSup hbdd_lin ⟨0, h0G, rfl⟩
  have hs_lin_hi : sSup (empiricalLinearized 1 posSamples refSamples '' G) ≤ -(1 / 2 : ℝ) :=
    csSup_le ⟨_, ⟨0, h0G, rfl⟩⟩ (by rintro _ ⟨g, hg, rfl⟩; exact hlin_ub g hg)
  refine ⟨posSamples, refSamples, 0, le_rfl, ⟨0, h0G⟩, hbdd_dv, hbdd_lin,
    fun g _ ↦ one_add_empiricalLinearized_le_empiricalDV Nat.one_pos posSamples refSamples g, ?_⟩
  rw [sub_zero, sub_zero, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  linarith
/-- `causalScalarTransformerClass d_i l v` is closed under scalar multiplication via scaling
`(wOut, bOut)` of the underlying `TransformerBlock`. -/
theorem mul_mem_causalScalarTransformerClass {d_i l v : ℕ}
    {g : (Fin d_i → Fin (l + 1) → ℝ) → ℝ}
    (hg : g ∈ causalScalarTransformerClass d_i l v) (c : ℝ) :
    (fun u ↦ c * g u) ∈ causalScalarTransformerClass d_i l v := by
  rcases (causalScalarTransformerClass_def d_i l v ▸ hg) with ⟨_, hmem, rfl⟩
  rcases mem_causalTransformerClass_iff.mp hmem with ⟨d_e, h, d_m, d_r, hbud, p, rfl⟩
  let q : TransformerBlock d_i 1 (l + 1) d_e h d_m d_r :=
    { p with wOut := fun o e ↦ c * p.wOut o e, bOut := fun o ↦ c * p.bOut o }
  have hpe : ∀ u, q.posEncoded u = p.posEncoded u := fun _ ↦ by
    ext; simp only [TransformerBlock.posEncoded_def, q]
  have hk : ∀ Xpe i j, q.headKey Xpe i j = p.headKey Xpe i j := fun _ _ _ ↦ by
    ext; simp only [TransformerBlock.headKey_def, q]
  have hq : ∀ Xpe i t, q.headQuery Xpe i t = p.headQuery Xpe i t := fun _ _ _ ↦ by
    ext; simp only [TransformerBlock.headQuery_def, q]
  have hsc : ∀ Xpe i, q.headScore Xpe i = p.headScore Xpe i := fun _ _ ↦ by
    ext; simp only [TransformerBlock.headScore_def, hk, hq]
  have hattn : ∀ Xpe, q.causalAttnLayer Xpe = p.causalAttnLayer Xpe := fun _ ↦ by
    ext; simp only [TransformerBlock.causalAttnLayer_def, TransformerBlock.headValue_def, hsc, q]
  have hff : ∀ A, q.ffLayer A = p.ffLayer A := fun _ ↦ by
    ext; simp only [TransformerBlock.ffLayer_def, q]
  refine (causalScalarTransformerClass_def d_i l v).symm ▸
    ⟨q.causalEval, mem_causalTransformerClass_iff.mpr ⟨d_e, h, d_m, d_r, hbud, q, rfl⟩, ?_⟩
  ext u; simp only [seqFinalReadout_def, TransformerBlock.causalEval_def,
    TransformerBlock.outProj_def, hpe, hattn, hff, q, mul_assoc, ← Finset.mul_sum, ← mul_add]
/-- **Fixed-width unboundedness of empirical DV**: for `n ≥ 1` and disjoint positive/reference
windows, `empiricalDV` is unbounded on `causalScalarTransformerClass d_i l v` at some width `v`. -/
theorem exists_width_not_bddAbove_empiricalDV_causalScalarTransformerClass {d_i l n : ℕ}
    (hn : 0 < n) {posSamples refSamples : ℕ → (Fin d_i → Fin (l + 1) → ℝ)}
    (hdisj : ∀ i < n, ∀ j < n, posSamples i ≠ refSamples j) :
    ∃ v : ℕ, (∀ R : ℝ, ∃ g ∈ causalScalarTransformerClass d_i l v,
        R < empiricalDV n posSamples refSamples g) ∧
      ¬ BddAbove (empiricalDV n posSamples refSamples '' causalScalarTransformerClass d_i l v) := by
  classical
  let P_set := (Finset.range n).image posSamples; let Q_set := (Finset.range n).image refSamples
  let K : Set (Fin d_i → Fin (l + 1) → ℝ) := ↑(P_set ∪ Q_set)
  have hK_fin : K.Finite := (P_set ∪ Q_set).finite_toSet
  let f₀ : (Fin d_i → Fin (l + 1) → ℝ) → ℝ := fun u ↦ if u ∈ P_set then 1 else -1
  obtain ⟨v, g₀, hg₀, happrox⟩ := universal_approx_causalScalarTransformers hK_fin.isCompact
    (hK_fin.continuousOn f₀) (ε := (1 : ℝ) / 2) (by norm_num)
  have hpos_gt : ∀ i < n, (1 : ℝ) / 2 < g₀ (posSamples i) := fun i hi ↦ by
    have hmemP : posSamples i ∈ P_set := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    have herr := abs_lt.mp (happrox _ (Finset.mem_coe.mpr (Finset.mem_union_left _ hmemP)))
    have hf0 : f₀ (posSamples i) = 1 := by simp only [f₀, hmemP, ↓reduceIte]
    linarith
  have href_lt : ∀ j < n, g₀ (refSamples j) < -((1 : ℝ) / 2) := fun j hj ↦ by
    have hnotP : refSamples j ∉ P_set := fun hmemP ↦ by
      rcases Finset.mem_image.mp hmemP with ⟨i, hi, heq⟩
      exact hdisj i (Finset.mem_range.mp hi) j hj heq
    have hmemQ : refSamples j ∈ Q_set := Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    have herr := abs_lt.mp (happrox _ (Finset.mem_coe.mpr (Finset.mem_union_right _ hmemQ)))
    have hf0 : f₀ (refSamples j) = -1 := by simp only [f₀, hnotP, ↓reduceIte]
    linarith
  have hunb : ∀ R : ℝ, ∃ g ∈ causalScalarTransformerClass d_i l v,
      R < empiricalDV n posSamples refSamples g := fun R ↦ by
    let c : ℝ := max 0 R + 1; have hc_pos : 0 < c := by linarith [le_max_left 0 R]
    refine ⟨fun u ↦ c * g₀ u, mul_mem_causalScalarTransformerClass hg₀ c, ?_⟩
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmean_ge : c / 2 ≤ (∑ i ∈ Finset.range n, c * g₀ (posSamples i)) / (n : ℝ) := by
      rw [le_div_iff₀ hnR]
      calc c / 2 * (n : ℝ) = ∑ _i ∈ Finset.range n, (c * ((1 : ℝ) / 2)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ ∑ i ∈ Finset.range n, c * g₀ (posSamples i) := Finset.sum_le_sum fun i hi ↦
              mul_le_mul_of_nonneg_left (hpos_gt i (Finset.mem_range.mp hi)).le hc_pos.le
    have hexp_pos : 0 < (∑ j ∈ Finset.range n, Real.exp (c * g₀ (refSamples j))) / (n : ℝ) :=
      div_pos (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, Finset.mem_range.mpr hn⟩) hnR
    have hexp_le : (∑ j ∈ Finset.range n, Real.exp (c * g₀ (refSamples j))) / (n : ℝ) ≤
        Real.exp (-(c / 2)) := by
      rw [div_le_iff₀ hnR]
      calc ∑ j ∈ Finset.range n, Real.exp (c * g₀ (refSamples j))
          ≤ ∑ _j ∈ Finset.range n, Real.exp (-(c / 2)) := Finset.sum_le_sum fun j hj ↦
              Real.exp_le_exp.mpr (by nlinarith [href_lt j (Finset.mem_range.mp hj)])
        _ = Real.exp (-(c / 2)) * (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    have hlog_le := (Real.log_le_log hexp_pos hexp_le).trans_eq (Real.log_exp _)
    rw [empiricalDV_def]; linarith [le_max_right 0 R]
  refine ⟨v, hunb, fun ⟨B, hB⟩ ↦ ?_⟩; obtain ⟨g, hg, hgt⟩ := hunb B
  exact not_lt_of_ge (hB ⟨g, hg, rfl⟩) hgt
/-- **Unboundedness of empirical DV over `causalScalarTransformerUnionClass`** on disjoint finite
sample windows (`n ≥ 1`). -/
theorem unbounded_empiricalDV_causalScalarTransformerUnionClass {d_i l n : ℕ}
    (hn : 0 < n) {posSamples refSamples : ℕ → (Fin d_i → Fin (l + 1) → ℝ)}
    (hdisj : ∀ i < n, ∀ j < n, posSamples i ≠ refSamples j) (R : ℝ) :
    ∃ g ∈ causalScalarTransformerUnionClass d_i l,
      R < empiricalDV n posSamples refSamples g := by
  obtain ⟨v, hunb, _⟩ := exists_width_not_bddAbove_empiricalDV_causalScalarTransformerClass hn hdisj
  obtain ⟨g, hg, hgt⟩ := hunb R
  rcases (causalScalarTransformerClass_def d_i l v ▸ hg) with ⟨F, hF, rfl⟩
  exact ⟨seqFinalReadout F, (causalScalarTransformerUnionClass_def d_i l).symm ▸
    ⟨F, mem_causalTransformerUnionClass_iff.mpr ⟨v, hF⟩, rfl⟩, hgt⟩
/-- **Failure of `BddAbove` for unconstrained empirical DV** over
`causalScalarTransformerUnionClass d_i l` on disjoint finite sample windows (`n ≥ 1`). -/
theorem not_bddAbove_empiricalDV_causalScalarTransformerUnionClass {d_i l n : ℕ}
    (hn : 0 < n) {posSamples refSamples : ℕ → (Fin d_i → Fin (l + 1) → ℝ)}
    (hdisj : ∀ i < n, ∀ j < n, posSamples i ≠ refSamples j) :
    ¬ BddAbove
        (empiricalDV n posSamples refSamples '' causalScalarTransformerUnionClass d_i l) := by
  intro ⟨R, hR⟩
  obtain ⟨g, hg, hgt⟩ := unbounded_empiricalDV_causalScalarTransformerUnionClass hn hdisj R
  exact not_lt_of_ge (hR ⟨g, hg, rfl⟩) hgt
/-- Concrete non-vacuous witness of disjoint sample trajectories (`n ≥ 1`, feature dimension
`d_i + 1`) on which `empiricalDV` over `causalScalarTransformerUnionClass` is not bounded above. -/
theorem exists_samples_not_bddAbove_empiricalDV_causalScalarTransformerUnionClass
    (d_i l : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ posSamples refSamples : ℕ → (Fin (d_i + 1) → Fin (l + 1) → ℝ),
      (∀ i < n, ∀ j < n, posSamples i ≠ refSamples j) ∧
      ¬ BddAbove (empiricalDV n posSamples refSamples ''
          causalScalarTransformerUnionClass (d_i + 1) l) :=
  ⟨fun _ _ _ ↦ 1, fun _ _ _ ↦ 0, fun _ _ _ _ h ↦ one_ne_zero (congrFun (congrFun h 0) 0),
    not_bddAbove_empiricalDV_causalScalarTransformerUnionClass hn
      fun _ _ _ _ h ↦ one_ne_zero (congrFun (congrFun h 0) 0)⟩
end AppendixBoundAndEmpiricalSupremum

end Papers.arxiv_2402_06919
