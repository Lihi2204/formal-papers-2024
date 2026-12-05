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

public import PaperLib.InformationTheory.Entropy.Differential
public import Papers.arxiv_2402_06919.TransferEntropy
import PaperLib.Dynamics.Ergodic.SkewShiftMixing
import TauCeti.Probability.Independence.InfinitePi

/-!
# Donsker–Varadhan Variational Duality, Entropy Bridges, and Positive-TE Witness

Formalizes the Section II-A differential/cross-entropy KL identities, Section II-E Theorem 2
(Donsker–Varadhan variational representation and bounded-continuous duality), sup-norm Lipschitz
stability of population and empirical Donsker–Varadhan functionals, Section III-A variational
representations of $\mathsf{D}_Y$ and $\mathsf{D}_{YX}$, and a stationary Markov positive-TE
witness for Omer Luxembourg, Dor Tsur, and Haim Permuter, *TREET: TRansfer Entropy Estimation via
Transformers* (`arXiv:2402.06919v1`), proved under standard Lean axioms.

## Main declarations

* **Section II-A (Differential & Cross-Entropy Bridges)**:
  `relDiffEntropy_eq_pdfDiffEntropy`, `diffEntropy_eq_pdfDiffEntropy`,
  `pdfCrossEntropy_sub_pdfDiffEntropy_eq_toReal_klDiv`.
* **Section II-E (Theorem 2 — Donsker–Varadhan Representation & Stability)**:
  `dvFunctional_add_const`, `ofReal_dvFunctional_le_klDiv`, `dvFunctional_le_klDiv_toReal`,
  `donsker_varadhan_representation`, `klDiv_toReal_eq_iSup_dvFunctional`,
  `klDiv_eq_iSup_boundedContinuousFunction_dvFunctional`,
  `klDiv_toReal_eq_iSup_boundedContinuousFunction_dvFunctional`,
  `dvFunctional_log_rnDeriv_eq_klDiv_toReal`, `dvFunctional_log_rnDeriv_add_const_eq_klDiv_toReal`,
  `abs_dvFunctional_sub_le_of_abs_sub_le`, `abs_empiricalDV_sub_le_of_abs_sub_le`.
* **Section III-A (TREET Variational Objectives & Positive-TE Witness)**:
  `treetKLTermYReal_eq_iSup_dvFunctional`, `treetKLTermYXReal_eq_iSup_dvFunctional`,
  `uniformZeroOneMeasureReal`, `exists_stationary_markov_positive_te_real`.

## Source correspondence

* Section II-A: `relDiffEntropy_eq_pdfDiffEntropy`,
  `diffEntropy_eq_pdfDiffEntropy`, `pdfCrossEntropy_sub_pdfDiffEntropy_eq_toReal_klDiv`.
* Section II-E, Theorem 2:
  `donsker_varadhan_representation`, `klDiv_toReal_eq_iSup_dvFunctional`,
  `klDiv_toReal_eq_iSup_boundedContinuousFunction_dvFunctional`,
  `dvFunctional_log_rnDeriv_eq_klDiv_toReal`.
* Section III-A:
  `treetKLTermYReal_eq_iSup_dvFunctional`, `treetKLTermYXReal_eq_iSup_dvFunctional`,
  `abs_dvFunctional_sub_le_of_abs_sub_le`, `abs_empiricalDV_sub_le_of_abs_sub_le`,
  `exists_stationary_markov_positive_te_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_06919

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Section II-A: Differential Entropy and Cross-Entropy Bridges -/

section EntropyBridge

/-- When `P ≪ m` for `σ`-finite measures with integrable `rnDeriv * log rnDeriv`, canonical
`InformationTheory.relDiffEntropy m P` agrees with `pdfDiffEntropy P` evaluated at the
Radon–Nikodym density `x ↦ (P.rnDeriv m x).toReal`. -/
theorem relDiffEntropy_eq_pdfDiffEntropy {α : Type*} [MeasurableSpace α] {m P : Measure α}
    [SigmaFinite m] [SigmaFinite P] (hPm : P ≪ m)
    (hi : Integrable (fun x ↦ (P.rnDeriv m x).toReal * Real.log ((P.rnDeriv m x).toReal)) m) :
    InformationTheory.relDiffEntropy m P =
      (pdfDiffEntropy P (fun x ↦ (P.rnDeriv m x).toReal) : EReal) := by
  rw [InformationTheory.relDiffEntropy_eq_neg_integral_llr hPm hi, pdfDiffEntropy_eq_neg_integral,
    MeasureTheory.llr_def]

/-- When `P ≪ volume` on `ℝ` is `σ`-finite with integrable `rnDeriv * log rnDeriv`, canonical
`InformationTheory.diffEntropy P` agrees with `pdfDiffEntropy P` at `(P.rnDeriv volume ·).toReal`.
-/
theorem diffEntropy_eq_pdfDiffEntropy {P : Measure ℝ} [SigmaFinite P] (hP : P ≪ volume)
    (hi : Integrable (fun x ↦
      (P.rnDeriv volume x).toReal * Real.log ((P.rnDeriv volume x).toReal)) volume) :
    InformationTheory.diffEntropy P =
      (pdfDiffEntropy P (fun x ↦ (P.rnDeriv volume x).toReal) : EReal) := by
  rw [InformationTheory.diffEntropy_def]
  exact relDiffEntropy_eq_pdfDiffEntropy hP hi

/-- **Cross-entropy minus differential entropy equals KL divergence**: for probability measures
`P ≪ m`, `Q ≪ m` with `P ≪ Q` and `P`-integrable log-densities, subtracting `pdfDiffEntropy P p`
from `pdfCrossEntropy P q` yields `(klDiv P Q).toReal`. -/
theorem pdfCrossEntropy_sub_pdfDiffEntropy_eq_toReal_klDiv {α : Type*} [MeasurableSpace α]
    {m P Q : Measure α} [SigmaFinite m] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPm : P ≪ m) (hQm : Q ≪ m) (hPQ : P ≪ Q)
    (hp : Integrable (fun x ↦ Real.log ((P.rnDeriv m x).toReal)) P)
    (hq : Integrable (fun x ↦ Real.log ((Q.rnDeriv m x).toReal)) P) :
    pdfCrossEntropy P (fun x ↦ (Q.rnDeriv m x).toReal) -
        pdfDiffEntropy P (fun x ↦ (P.rnDeriv m x).toReal) = (klDiv P Q).toReal := by
  have hmul : (fun x ↦ P.rnDeriv Q x * Q.rnDeriv m x) =ᵐ[P] P.rnDeriv m :=
    hPm.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := m) hPQ)
  have hlog_ae : (fun x ↦ Real.log ((P.rnDeriv Q x).toReal)) =ᵐ[P]
      fun x ↦ Real.log ((P.rnDeriv m x).toReal) - Real.log ((Q.rnDeriv m x).toReal) := by
    filter_upwards [hmul, Measure.rnDeriv_pos hPQ, hPQ.ae_le (Measure.rnDeriv_lt_top P Q),
      hPQ.ae_le (Measure.rnDeriv_pos hQm), hPm.ae_le (Measure.rnDeriv_lt_top Q m)] with
      x hxeq hPQ0 hPQt hQm0 hQmt
    have h1 : 0 < (P.rnDeriv Q x).toReal := ENNReal.toReal_pos hPQ0.ne' hPQt.ne
    have h2 : 0 < (Q.rnDeriv m x).toReal := ENNReal.toReal_pos hQm0.ne' hQmt.ne
    have htoReal : (P.rnDeriv m x).toReal = (P.rnDeriv Q x).toReal * (Q.rnDeriv m x).toReal := by
      rw [← hxeq, ENNReal.toReal_mul]
    rw [htoReal, Real.log_mul h1.ne' h2.ne', add_sub_cancel_right]
  have hint_PQ : Integrable (fun x ↦ Real.log ((P.rnDeriv Q x).toReal)) P :=
    (hp.sub hq).congr hlog_ae.symm
  rw [pdfCrossEntropy_def, pdfDiffEntropy_eq_neg_integral, neg_sub_neg, ← integral_sub hp hq,
    ← integral_congr_ae hlog_ae, toReal_klDiv hPQ hint_PQ, probReal_univ, probReal_univ,
    add_sub_cancel_right]; rfl

end EntropyBridge

/-! ### Section II-E: Theorem 2 — Donsker–Varadhan Variational Representation -/

section DonskerVaradhan

variable {α : Type*} [MeasurableSpace α]

/-- **Shift-invariance of the Donsker–Varadhan functional** under additive constants. -/
theorem dvFunctional_add_const (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : α → ℝ} (hf : Integrable f P) (hexp : Integrable (fun x ↦ Real.exp (f x)) Q) (c : ℝ) :
    dvFunctional P Q (fun x ↦ f x + c) = dvFunctional P Q f := by
  have hint_P : ∫ x, (f x + c) ∂P = (∫ x, f x ∂P) + c := by
    rw [integral_add hf (integrable_const c), integral_const, probReal_univ, one_smul]
  have hint_Q : ∫ x, Real.exp (f x + c) ∂Q = (∫ x, Real.exp (f x) ∂Q) * Real.exp c := by
    simp_rw [Real.exp_add]; exact integral_mul_const _ _
  rw [dvFunctional_def, dvFunctional_def, hint_P, hint_Q,
    Real.log_mul (integral_exp_pos hexp).ne' (Real.exp_pos c).ne', Real.log_exp]; ring

/-- **Donsker–Varadhan Gibbs inequality (`ℝ≥0∞` form)**. -/
theorem ofReal_dvFunctional_le_klDiv (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : α → ℝ} (hf : Integrable f P)
    (hexp : Integrable (fun x ↦ Real.exp (f x)) Q) :
    ENNReal.ofReal (dvFunctional P Q f) ≤ klDiv P Q :=
  TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hf hexp

/-- **Donsker–Varadhan Gibbs inequality (`ℝ` form)** when `klDiv P Q ≠ ⊤`. -/
theorem dvFunctional_le_klDiv_toReal (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : α → ℝ} (hf : Integrable f P)
    (hexp : Integrable (fun x ↦ Real.exp (f x)) Q) (hkl : klDiv P Q ≠ ⊤) :
    dvFunctional P Q f ≤ (klDiv P Q).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hkl).1 (ofReal_dvFunctional_le_klDiv P Q hf hexp)

/-- **Donsker–Varadhan variational representation (`ℝ≥0∞` form)** over integrable potentials. -/
theorem donsker_varadhan_representation (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] :
    klDiv P Q = ⨆ (f : α → ℝ) (_ : Integrable f P)
      (_ : Integrable (fun x ↦ Real.exp (f x)) Q), ENNReal.ofReal (dvFunctional P Q f) := by
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦ iSup_le fun hexp ↦
    ofReal_dvFunctional_le_klDiv P Q hf hexp)
  rw [TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp]
  refine iSup₂_le fun f hf_meas ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
  have hfP : Integrable f P :=
    .of_bound hf_meas.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  have hexpQ : Integrable (fun x ↦ Real.exp (f x)) Q :=
    .of_bound hf_meas.exp.aestronglyMeasurable (Real.exp C) (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (le_of_abs_le (hC x)))
  exact le_iSup₂_of_le f hfP (le_iSup_of_le hexpQ le_rfl)

/-- **Donsker–Varadhan variational representation (`ℝ` form)** when `klDiv P Q ≠ ⊤`. -/
theorem klDiv_toReal_eq_iSup_dvFunctional (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hkl : klDiv P Q ≠ ⊤) :
    (klDiv P Q).toReal = ⨆ (f : α → ℝ) (_ : Integrable f P)
      (_ : Integrable (fun x ↦ Real.exp (f x)) Q), dvFunctional P Q f := by
  let G : (α → ℝ) → ℝ := fun f ↦
    ⨆ (_ : Integrable f P) (_ : Integrable (fun x ↦ Real.exp (f x)) Q), dvFunctional P Q f
  have hG_eq : ∀ {f : α → ℝ}, Integrable f P → Integrable (fun x ↦ Real.exp (f x)) Q →
      G f = dvFunctional P Q f := fun {f} hf hexp ↦ by
    dsimp only [G]
    have _ : Unique (Integrable f P) := ⟨⟨hf⟩, fun _ ↦ rfl⟩
    have _ : Unique (Integrable (fun x ↦ Real.exp (f x)) Q) := ⟨⟨hexp⟩, fun _ ↦ rfl⟩
    rw [ciSup_unique, ciSup_unique]
  have hG_le : ∀ f : α → ℝ, G f ≤ (klDiv P Q).toReal := fun f ↦ by
    dsimp only [G]; by_cases hf : Integrable f P
    · have _ : Unique (Integrable f P) := ⟨⟨hf⟩, fun _ ↦ rfl⟩; rw [ciSup_unique]
      by_cases hexp : Integrable (fun x ↦ Real.exp (f x)) Q
      · have _ : Unique (Integrable (fun x ↦ Real.exp (f x)) Q) := ⟨⟨hexp⟩, fun _ ↦ rfl⟩
        rw [ciSup_unique]; exact dvFunctional_le_klDiv_toReal P Q hf hexp hkl
      · have _ : IsEmpty (Integrable (fun x ↦ Real.exp (f x)) Q) := ⟨hexp⟩
        rw [Real.iSup_of_isEmpty]; exact ENNReal.toReal_nonneg
    · have _ : IsEmpty (Integrable f P) := ⟨hf⟩
      rw [Real.iSup_of_isEmpty]; exact ENNReal.toReal_nonneg
  have hbdd : BddAbove (Set.range G) := ⟨(klDiv P Q).toReal, Set.forall_mem_range.2 hG_le⟩
  have hG0 : G (fun _ ↦ 0) = 0 := by rw [hG_eq (integrable_const 0) (by simp), dvFunctional_zero]
  refine le_antisymm ((ENNReal.le_ofReal_iff_toReal_le hkl
    (hG0 ▸ le_ciSup hbdd (fun _ ↦ 0))).1 ?_) (ciSup_le hG_le)
  rw [donsker_varadhan_representation P Q]
  exact iSup₂_le fun f hf ↦ iSup_le fun hexp ↦
    ENNReal.ofReal_le_ofReal (hG_eq hf hexp ▸ le_ciSup hbdd f)

/-- **Bounded-continuous Donsker–Varadhan representation (`ℝ≥0∞` form)** on a normal Borel space
with `(P + Q).WeaklyRegular`. -/
theorem klDiv_eq_iSup_boundedContinuousFunction_dvFunctional
    [TopologicalSpace α] [NormalSpace α] [BorelSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [(P + Q).WeaklyRegular] :
    klDiv P Q = ⨆ f : α →ᵇ ℝ, ENNReal.ofReal (dvFunctional P Q f) :=
  TauCeti.klDiv_eq_iSup_boundedContinuousFunction_integral_sub_log_integral_exp

/-- **Bounded-continuous Donsker–Varadhan representation (`ℝ` form)** on a normal Borel space
with `(P + Q).WeaklyRegular` when `klDiv P Q ≠ ⊤`. -/
theorem klDiv_toReal_eq_iSup_boundedContinuousFunction_dvFunctional
    [TopologicalSpace α] [NormalSpace α] [BorelSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [(P + Q).WeaklyRegular] (hkl : klDiv P Q ≠ ⊤) :
    (klDiv P Q).toReal = ⨆ f : α →ᵇ ℝ, dvFunctional P Q f := by
  have hint : ∀ f : α →ᵇ ℝ, Integrable f P ∧ Integrable (fun x ↦ Real.exp (f x)) Q := fun f ↦
    ⟨.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
        (Filter.Eventually.of_forall f.norm_coe_le_norm),
      .of_bound f.continuous.measurable.exp.aestronglyMeasurable (Real.exp ‖f‖)
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.2 ((le_abs_self _).trans (f.norm_coe_le_norm x)))⟩
  have hle : ∀ f : α →ᵇ ℝ, dvFunctional P Q f ≤ (klDiv P Q).toReal := fun f ↦
    dvFunctional_le_klDiv_toReal P Q (hint f).1 (hint f).2 hkl
  have hbdd : BddAbove (Set.range fun f : α →ᵇ ℝ ↦ dvFunctional P Q f) :=
    ⟨(klDiv P Q).toReal, Set.forall_mem_range.2 hle⟩
  have h0 : (0 : ℝ) ≤ ⨆ f : α →ᵇ ℝ, dvFunctional P Q f := by
    have hz : dvFunctional P Q ((0 : α →ᵇ ℝ) : α → ℝ) = 0 := dvFunctional_zero P Q
    exact hz ▸ le_ciSup hbdd (0 : α →ᵇ ℝ)
  refine le_antisymm ((ENNReal.le_ofReal_iff_toReal_le hkl h0).1 ?_) (ciSup_le hle)
  rw [klDiv_eq_iSup_boundedContinuousFunction_dvFunctional P Q]
  exact iSup_le fun f ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd f)

/-- **Attainment of the Donsker–Varadhan supremum by the log-likelihood ratio**. -/
theorem dvFunctional_log_rnDeriv_eq_klDiv_toReal (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hint : Integrable (fun x ↦ Real.log ((P.rnDeriv Q x).toReal)) P) :
    dvFunctional P Q (fun x ↦ Real.log ((P.rnDeriv Q x).toReal)) = (klDiv P Q).toReal := by
  have hexp_ae : (fun x ↦ Real.exp (Real.log ((P.rnDeriv Q x).toReal))) =ᵐ[Q]
      fun x ↦ (P.rnDeriv Q x).toReal := by
    filter_upwards [hQP.ae_le (Measure.rnDeriv_pos hPQ), Measure.rnDeriv_lt_top P Q] with _ hx0 hxt
    exact Real.exp_log (ENNReal.toReal_pos hx0.ne' hxt.ne)
  have hint_exp_Q : ∫ x, Real.exp (Real.log ((P.rnDeriv Q x).toReal)) ∂Q = 1 := by
    rw [integral_congr_ae hexp_ae, Measure.integral_toReal_rnDeriv hPQ, probReal_univ]
  rw [dvFunctional_def, hint_exp_Q, Real.log_one, sub_zero, toReal_klDiv hPQ hint,
    probReal_univ, probReal_univ, add_sub_cancel_right]; rfl

/-- **Attainment of the Donsker–Varadhan supremum by shifted log-likelihood ratios**. -/
theorem dvFunctional_log_rnDeriv_add_const_eq_klDiv_toReal (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) (hQP : Q ≪ P)
    (hint : Integrable (fun x ↦ Real.log ((P.rnDeriv Q x).toReal)) P) (c : ℝ) :
    dvFunctional P Q (fun x ↦ Real.log ((P.rnDeriv Q x).toReal) + c) = (klDiv P Q).toReal := by
  have hexp_ae : (fun x ↦ (P.rnDeriv Q x).toReal) =ᵐ[Q]
      fun x ↦ Real.exp (Real.log ((P.rnDeriv Q x).toReal)) := by
    filter_upwards [hQP.ae_le (Measure.rnDeriv_pos hPQ), Measure.rnDeriv_lt_top P Q] with _ hx0 hxt
    exact (Real.exp_log (ENNReal.toReal_pos hx0.ne' hxt.ne)).symm
  rw [dvFunctional_add_const P Q hint (Measure.integrable_toReal_rnDeriv.congr hexp_ae) c,
    dvFunctional_log_rnDeriv_eq_klDiv_toReal P Q hPQ hQP hint]

private lemma log_integral_exp_sub_le {P : Measure α} [IsProbabilityMeasure P] {K : Set α}
    (hK : ∀ᵐ x ∂P, x ∈ K) {f g : α → ℝ} (hf : Integrable (fun x ↦ Real.exp (f x)) P)
    (hg : Integrable (fun x ↦ Real.exp (g x)) P) {δ : ℝ} (hfg : ∀ x ∈ K, f x - g x ≤ δ) :
    Real.log (∫ x, Real.exp (f x) ∂P) - Real.log (∫ x, Real.exp (g x) ∂P) ≤ δ := by
  have hle : ∫ x, Real.exp (f x) ∂P ≤ (∫ x, Real.exp (g x) ∂P) * Real.exp δ := by
    rw [← integral_mul_const]
    refine integral_mono_ae hf (hg.mul_const _) (hK.mono fun x hx ↦ ?_)
    dsimp only; rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hfg x hx])
  have hlog := Real.log_le_log (integral_exp_pos hf) hle
  rw [Real.log_mul (integral_exp_pos hg).ne' (Real.exp_pos δ).ne', Real.log_exp] at hlog
  linarith

/-- **2-Lipschitz sup-norm stability of `dvFunctional`** on any common support set `K`. -/
theorem abs_dvFunctional_sub_le_of_abs_sub_le (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {K : Set α} (hPK : ∀ᵐ x ∂P, x ∈ K) (hQK : ∀ᵐ x ∂Q, x ∈ K)
    {f g : α → ℝ} (hfP : Integrable f P) (hgP : Integrable g P)
    (hfQ : Integrable (fun x ↦ Real.exp (f x)) Q) (hgQ : Integrable (fun x ↦ Real.exp (g x)) Q)
    {δ : ℝ} (hfg : ∀ x ∈ K, |f x - g x| ≤ δ) :
    |dvFunctional P Q f - dvFunctional P Q g| ≤ 2 * δ := by
  have hlin : |∫ x, f x ∂P - ∫ x, g x ∂P| ≤ δ := by
    rw [← integral_sub hfP hgP, ← Real.norm_eq_abs]
    calc ‖∫ x, (f x - g x) ∂P‖
        ≤ ∫ x, ‖f x - g x‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ _, δ ∂P := integral_mono_ae (hfP.sub hgP).norm (integrable_const δ)
            (hPK.mono fun x hx ↦ (Real.norm_eq_abs _).trans_le (hfg x hx))
      _ = δ := by rw [integral_const, probReal_univ, one_smul]
  have hlog : |Real.log (∫ x, Real.exp (f x) ∂Q) - Real.log (∫ x, Real.exp (g x) ∂Q)| ≤ δ :=
    abs_sub_le_iff.2 ⟨log_integral_exp_sub_le hQK hfQ hgQ fun x hx ↦ (le_abs_self _).trans
      (hfg x hx), log_integral_exp_sub_le hQK hgQ hfQ fun x hx ↦
      (le_abs_self _).trans (abs_sub_comm (f x) (g x) ▸ hfg x hx)⟩
  rw [dvFunctional_def, dvFunctional_def]
  calc |(∫ x, f x ∂P - Real.log (∫ x, Real.exp (f x) ∂Q)) -
          (∫ x, g x ∂P - Real.log (∫ x, Real.exp (g x) ∂Q))|
      = |(∫ x, f x ∂P - ∫ x, g x ∂P) -
          (Real.log (∫ x, Real.exp (f x) ∂Q) - Real.log (∫ x, Real.exp (g x) ∂Q))| := by ring_nf
    _ ≤ |∫ x, f x ∂P - ∫ x, g x ∂P| +
          |Real.log (∫ x, Real.exp (f x) ∂Q) - Real.log (∫ x, Real.exp (g x) ∂Q)| := abs_sub _ _
    _ ≤ 2 * δ := by linarith

private lemma log_empirical_exp_sub_le {E : Type*} {n : ℕ} (hn : 0 < n) {refSamples : ℕ → E}
    {K : Set E} (href : ∀ i < n, refSamples i ∈ K) {f g : E → ℝ} {δ : ℝ}
    (hfg : ∀ x ∈ K, f x - g x ≤ δ) :
    Real.log ((∑ i ∈ Finset.range n, Real.exp (f (refSamples i))) / (n : ℝ)) -
      Real.log ((∑ i ∈ Finset.range n, Real.exp (g (refSamples i))) / (n : ℝ)) ≤ δ := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpos : ∀ h : E → ℝ, 0 < (∑ i ∈ Finset.range n, Real.exp (h (refSamples i))) / (n : ℝ) :=
    fun h ↦ div_pos (Finset.sum_pos (fun i _ ↦ Real.exp_pos _)
      ⟨0, Finset.mem_range.2 hn⟩) hnR
  have hsum : ∑ i ∈ Finset.range n, Real.exp (f (refSamples i)) ≤
      (∑ i ∈ Finset.range n, Real.exp (g (refSamples i))) * Real.exp δ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hfg _ (href i (Finset.mem_range.1 hi))])
  have hdiv : (∑ i ∈ Finset.range n, Real.exp (f (refSamples i))) / (n : ℝ) ≤
      ((∑ i ∈ Finset.range n, Real.exp (g (refSamples i))) / (n : ℝ)) * Real.exp δ := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hsum hnR.le
  have hlog := Real.log_le_log (hpos f) hdiv
  rw [Real.log_mul (hpos g).ne' (Real.exp_pos δ).ne', Real.log_exp] at hlog
  linarith

/-- **2-Lipschitz sup-norm stability of `empiricalDV`** for sample trajectories in `K`. -/
theorem abs_empiricalDV_sub_le_of_abs_sub_le {E : Type*} (n : ℕ) {posSamples refSamples : ℕ → E}
    {K : Set E} (hpos : ∀ i < n, posSamples i ∈ K) (href : ∀ i < n, refSamples i ∈ K)
    {f g : E → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hfg : ∀ x ∈ K, |f x - g x| ≤ δ) :
    |empiricalDV n posSamples refSamples f - empiricalDV n posSamples refSamples g| ≤ 2 * δ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [empiricalDV_zero_samples, empiricalDV_zero_samples, sub_self, abs_zero]; linarith
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hlin : |(∑ i ∈ Finset.range n, f (posSamples i)) / (n : ℝ) -
        (∑ i ∈ Finset.range n, g (posSamples i)) / (n : ℝ)| ≤ δ := by
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hnR, div_le_iff₀ hnR]
      calc |∑ i ∈ Finset.range n, (f (posSamples i) - g (posSamples i))|
          ≤ ∑ i ∈ Finset.range n, |f (posSamples i) - g (posSamples i)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range n, δ :=
              Finset.sum_le_sum fun i hi ↦ hfg _ (hpos i (Finset.mem_range.1 hi))
        _ = δ * (n : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    have hlog : |Real.log ((∑ i ∈ Finset.range n, Real.exp (f (refSamples i))) / (n : ℝ)) -
        Real.log ((∑ i ∈ Finset.range n, Real.exp (g (refSamples i))) / (n : ℝ))| ≤ δ :=
      abs_sub_le_iff.2 ⟨log_empirical_exp_sub_le hn href fun x hx ↦ (le_abs_self _).trans
        (hfg x hx), log_empirical_exp_sub_le hn href fun x hx ↦
        (le_abs_self _).trans (abs_sub_comm (f x) (g x) ▸ hfg x hx)⟩
    rw [empiricalDV_def, empiricalDV_def]
    calc |((∑ i ∈ Finset.range n, f (posSamples i)) / (n : ℝ) -
            Real.log ((∑ i ∈ Finset.range n, Real.exp (f (refSamples i))) / (n : ℝ))) -
          ((∑ i ∈ Finset.range n, g (posSamples i)) / (n : ℝ) -
            Real.log ((∑ i ∈ Finset.range n, Real.exp (g (refSamples i))) / (n : ℝ)))|
        = |((∑ i ∈ Finset.range n, f (posSamples i)) / (n : ℝ) -
              (∑ i ∈ Finset.range n, g (posSamples i)) / (n : ℝ)) -
            (Real.log ((∑ i ∈ Finset.range n, Real.exp (f (refSamples i))) / (n : ℝ)) -
              Real.log ((∑ i ∈ Finset.range n, Real.exp (g (refSamples i))) / (n : ℝ)))| := by
          ring_nf
      _ ≤ |(∑ i ∈ Finset.range n, f (posSamples i)) / (n : ℝ) -
              (∑ i ∈ Finset.range n, g (posSamples i)) / (n : ℝ)| +
            |Real.log ((∑ i ∈ Finset.range n, Real.exp (f (refSamples i))) / (n : ℝ)) -
              Real.log ((∑ i ∈ Finset.range n, Real.exp (g (refSamples i))) / (n : ℝ))| :=
          abs_sub _ _
      _ ≤ 2 * δ := by linarith

end DonskerVaradhan

/-! ### Section III-A: TREET Variational Objectives and Stationary Positive-TE Witness -/

section TREETVariationalAndWitness

/-- **Donsker–Varadhan variational representation of $\mathsf{D}_Y$**. -/
theorem treetKLTermYReal_eq_iSup_dvFunctional {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {Y : ℤ → Ω → β} {P : Measure Ω} [IsProbabilityMeasure P] (hY : ∀ t : ℤ, Measurable (Y t))
    (refY : Measure β) [IsProbabilityMeasure refY] (l : ℕ) (hfin : treetKLTermY Y P refY l ≠ ⊤) :
    treetKLTermYReal Y P refY l =
      ⨆ (g : (Fin l → β) × β → ℝ)
        (_ : Integrable g (P.map fun ω ↦ (processPastWindow Y (l : ℤ) l ω, Y (l : ℤ) ω)))
        (_ : Integrable (fun u ↦ Real.exp (g u))
          ((P.map (processPastWindow Y (l : ℤ) l)).prod refY)),
        dvFunctional (P.map fun ω ↦ (processPastWindow Y (l : ℤ) l ω, Y (l : ℤ) ω))
          ((P.map (processPastWindow Y (l : ℤ) l)).prod refY) g := by
  have hZ := measurable_processPastWindow hY (l : ℤ) l
  have _ : IsProbabilityMeasure (P.map fun ω ↦ (processPastWindow Y (l : ℤ) l ω, Y (l : ℤ) ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hZ.prodMk (hY (l : ℤ))).aemeasurable).2 inferInstance
  have _ : IsProbabilityMeasure (P.map (processPastWindow Y (l : ℤ) l)) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance
  exact klDiv_toReal_eq_iSup_dvFunctional _ _ hfin

/-- **Donsker–Varadhan variational representation of $\mathsf{D}_{YX}$**. -/
theorem treetKLTermYXReal_eq_iSup_dvFunctional {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {X : ℤ → Ω → α} {Y : ℤ → Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ t : ℤ, Measurable (X t)) (hY : ∀ t : ℤ, Measurable (Y t))
    (refY : Measure β) [IsProbabilityMeasure refY] (l : ℕ)
    (hfin : treetKLTermYX X Y P refY l ≠ ⊤) :
    treetKLTermYXReal X Y P refY l =
      ⨆ (g : ((Fin l → β) × (Fin (l + 1) → α)) × β → ℝ)
        (_ : Integrable g
          (jointLawZXY (processBlock X (l : ℤ) l) (Y (l : ℤ)) (processPastWindow Y (l : ℤ) l) P))
        (_ : Integrable (fun u ↦ Real.exp (g u))
          ((P.map fun ω ↦
            (processPastWindow Y (l : ℤ) l ω, processBlock X (l : ℤ) l ω)).prod refY)),
        dvFunctional
          (jointLawZXY (processBlock X (l : ℤ) l) (Y (l : ℤ)) (processPastWindow Y (l : ℤ) l) P)
          ((P.map fun ω ↦
            (processPastWindow Y (l : ℤ) l ω, processBlock X (l : ℤ) l ω)).prod refY) g := by
  have hB := measurable_processBlock hX (l : ℤ) l
  have hZ := measurable_processPastWindow hY (l : ℤ) l
  have _ := isProbabilityMeasure_jointLawZXY (P := P) hB.aemeasurable (hY (l : ℤ)).aemeasurable
    hZ.aemeasurable
  have _ : IsProbabilityMeasure
      (P.map fun ω ↦ (processPastWindow Y (l : ℤ) l ω, processBlock X (l : ℤ) l ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hZ.prodMk hB).aemeasurable).2 inferInstance
  exact klDiv_toReal_eq_iSup_dvFunctional _ _ hfin

/-- Two-point uniform probability measure $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ on `ℝ`. -/
noncomputable def uniformZeroOneMeasureReal : Measure ℝ :=
  InformationTheory.uniformBoolMeasure.map (fun b : Bool ↦ if b then (1 : ℝ) else 0)

/-- Definitional unfolding of `uniformZeroOneMeasureReal`. -/
theorem uniformZeroOneMeasureReal_def : uniformZeroOneMeasureReal =
    InformationTheory.uniformBoolMeasure.map (fun b : Bool ↦ if b then (1 : ℝ) else 0) := by
  unfold uniformZeroOneMeasureReal; rfl

/-- `uniformZeroOneMeasureReal` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUniformZeroOneMeasureReal :
    IsProbabilityMeasure uniformZeroOneMeasureReal := by
  rw [uniformZeroOneMeasureReal_def]; infer_instance

private lemma nonempty_of_prob_measure {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] : Nonempty E := by
  by_contra! h
  have h1 : μ univ = 1 := measure_univ
  rw [univ_eq_empty_iff.mpr h, measure_empty] at h1
  exact zero_ne_one h1

private lemma condMutualInfoRV_eq_zero_of_indepFun {Ω γ α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace α]
    [StandardBorelSpace β] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hind : (fun ω ↦ (Z ω, X ω)) ⟂ᵢ[P] Y) : condMutualInfoRV X Y Z P = 0 := by
  have _ := isProbabilityMeasure_jointLawZXY (P := P) hX.aemeasurable hY.aemeasurable
    hZ.aemeasurable
  have hmi0 : mutualInfo (jointLawZXY X Y Z P) = 0 := by
    rw [jointLawZXY_def, ← mutualInfoRV_def]
    exact (mutualInfoRV_eq_zero_iff_indepFun (hZ.prodMk hX).aemeasurable hY.aemeasurable).2 hind
  have hd := mutualInfo_eq_mutualInfo_map_projZY_add_condMutualInfoMeasure (jointLawZXY X Y Z P)
  rw [hmi0, ← condMutualInfoRV_def] at hd
  exact nonpos_iff_eq_zero.1 (hd ▸ le_add_self)

private lemma condMutualInfoRV_eq_zero_of_comp_cond {Ω γ α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] [MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace α]
    [StandardBorelSpace β] {X : Ω → α} {Z : Ω → γ} {f : γ → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : Measurable X) (hZ : Measurable Z) (hf : Measurable f) :
    condMutualInfoRV X (fun ω ↦ f (Z ω)) Z P = 0 := by
  let μZX : Measure (γ × α) := P.map fun ω ↦ (Z ω, X ω)
  have _ : IsProbabilityMeasure μZX :=
    (Measure.isProbabilityMeasure_map_iff (hZ.prodMk hX).aemeasurable).2 inferInstance
  obtain ⟨_, a₀⟩ := nonempty_of_prob_measure μZX
  have : Nonempty α := ⟨a₀⟩
  have hg : Measurable fun p : γ × α ↦ (p, f p.1) := measurable_id.prodMk (hf.comp measurable_fst)
  have hlaw : jointLawZXY X (fun ω ↦ f (Z ω)) Z P =
      (μZX.fst ⊗ₘ μZX.condKernel) ⊗ₘ Kernel.deterministic (fun p : γ × α ↦ f p.1)
        (hf.comp measurable_fst) := by
    rw [μZX.disintegrate μZX.condKernel, Measure.compProd_deterministic,
      show μZX = P.map (fun ω ↦ (Z ω, X ω)) from rfl, jointLawZXY_def,
      Measure.map_map hg (hZ.prodMk hX)]; rfl
  rw [condMutualInfoRV_def, hlaw, condMutualInfoMeasure_compProd_eq_lintegral_mutualInfo]
  have hzero : ∀ z : γ,
      mutualInfo ((μZX.condKernel ⊗ₖ Kernel.deterministic (fun p : γ × α ↦ f p.1)
        (hf.comp measurable_fst)) z) = 0 := fun z ↦ by
    have hprod : (μZX.condKernel ⊗ₖ Kernel.deterministic (fun p : γ × α ↦ f p.1)
        (hf.comp measurable_fst)) z = (μZX.condKernel z).prod (Measure.dirac (f z)) :=
      (Measure.prod_eq fun s t hs ht ↦ by
        rw [Kernel.compProd_apply_prod hs ht]
        simp only [Kernel.deterministic_apply, setLIntegral_const, mul_comm]).symm
    rw [hprod]; exact mutualInfo_prod (μZX.condKernel z) (Measure.dirac (f z))
  simp [hzero]

/-- **Strictly positive transfer entropy stationary Markov witness on `ℝ`**: the bi-infinite
i.i.d. Bernoulli($1/2$) process `X_t = Y_t` on `Ω = ℤ → ℝ` satisfies `IsJointMarkovOrder X Y P l`
and `transferEntropyOrderReal X Y P l = Real.log 2 > 0` for every `l : ℕ`. -/
theorem exists_stationary_markov_positive_te_real :
    ∃ (P : Measure (ℤ → ℝ)) (refY : Measure ℝ) (X Y : ℤ → (ℤ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure refY ∧
      (∀ l : ℕ, IsJointMarkovOrder X Y P l) ∧
      (∀ l : ℕ, transferEntropyOrderReal X Y P l = Real.log 2) ∧
      (∀ l : ℕ, 0 < transferEntropyOrderReal X Y P l) ∧
      (∀ l : ℕ, TendstoDirectedInfoRate X Y P (transferEntropyOrderReal X Y P l)) ∧
      directedInfoRate X Y P = Real.log 2 ∧
      (∀ l : ℕ, treetKLTermYX X Y P refY l ≠ ⊤) ∧
      (∀ l : ℕ, treetKLTermYReal Y P refY l = 0) ∧
      (∀ l : ℕ, treetKLTermYXReal X Y P refY l = Real.log 2) ∧
      (∀ l : ℕ, transferEntropyOrderReal X Y P l =
        treetKLTermYXReal X Y P refY l - treetKLTermYReal Y P refY l) := by
  classical
  let refY : Measure ℝ := uniformZeroOneMeasureReal
  let P : Measure (ℤ → ℝ) := Measure.infinitePi fun _ : ℤ ↦ refY
  let X : ℤ → (ℤ → ℝ) → ℝ := fun t ω ↦ ω t
  have hcoord : ∀ t : ℤ, Measurable (X t) := fun t ↦ measurable_pi_apply t
  have hstat : IsJointlyStationaryZ X X P := by
    refine ⟨hcoord, hcoord, fun s ↦ ?_⟩
    have hmp := MeasureTheory.measurePreserving_coordShift_infinitePi refY (add_left_injective s)
    have hdiag : Measurable fun ω : ℤ → ℝ ↦ fun t : ℤ ↦ (ω t, ω t) :=
      measurable_pi_iff.2 fun t ↦ (measurable_pi_apply t).prodMk (measurable_pi_apply t)
    have hcomp : (fun ω : ℤ → ℝ ↦ fun t : ℤ ↦ (ω (t + s), ω (t + s))) =
        (fun ω : ℤ → ℝ ↦ fun t : ℤ ↦ (ω t, ω t)) ∘ coordShift (· + s) := by
      ext ω t <;> simp [coordShift_apply]
    rw [hcomp, ← Measure.map_map hdiag (measurable_coordShift (· + s)), hmp.map_eq]
  have hindep_past : ∀ l k₁ k₂ : ℕ,
      (fun ω : ℤ → ℝ ↦ (processPastWindow X (l : ℤ) k₁ ω, processPastWindow X 0 k₂ ω))
        ⟂ᵢ[P] X (l : ℤ) := fun l k₁ k₂ ↦ by
    let S : Set ℤ := {t : ℤ | t < (l : ℤ)}; let T : Set ℤ := {(l : ℤ)}
    have hST : Disjoint S T :=
      Set.disjoint_left.2 fun t ht htl ↦ ht.ne (Set.mem_singleton_iff.1 htl)
    have hdom := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℤ ↦ refY) hST
    let φ₁ : (S → ℝ) → (Fin k₁ → ℝ) × (Fin k₂ → ℝ) := fun r ↦
      (fun i ↦ r ⟨(l : ℤ) - ↑k₁ + ↑i.1, by change (l : ℤ) - ↑k₁ + ↑i.1 < ↑l; omega⟩,
        fun j ↦ r ⟨(0 : ℤ) - ↑k₂ + ↑j.1, by change (0 : ℤ) - ↑k₂ + ↑j.1 < ↑l; omega⟩)
    have hφ₁ : Measurable φ₁ := (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _)
    exact hdom.comp hφ₁ (measurable_pi_apply ⟨(l : ℤ), Set.mem_singleton (l : ℤ)⟩)
  have hmarkov : ∀ l : ℕ, IsJointMarkovOrder X X P l := fun l ↦
    (isJointMarkovOrder_def X X P l).2
      ⟨hstat, fun m _ ↦ condMutualInfoRV_eq_zero_of_indepFun
          (measurable_processPastWindow hcoord 0 (m - l)) (hcoord (l : ℤ))
          (measurable_processPastWindow hcoord (l : ℤ) l) (hindep_past l l (m - l)),
        fun m _ ↦ by
          have hdet : X (l : ℤ) = fun ω ↦
              (fun p : (Fin (l + 1) → ℝ) × (Fin l → ℝ) ↦ p.1 (Fin.last l))
                (processBlock X (l : ℤ) l ω, processPastWindow X (l : ℤ) l ω) :=
            funext fun ω ↦ (processBlock_last X (l : ℤ) l ω).symm
          rw [hdet]
          exact condMutualInfoRV_eq_zero_of_comp_cond
            ((measurable_processPastWindow hcoord 0 (m - l)).prodMk
              (measurable_processPastWindow hcoord 0 (m - l)))
            ((measurable_processBlock hcoord (l : ℤ) l).prodMk
              (measurable_processPastWindow hcoord (l : ℤ) l))
            ((measurable_pi_apply (Fin.last l)).comp measurable_fst)⟩
  have hmi0 : mutualInfoRV (X 0) (X 0) P = ENNReal.ofReal (Real.log 2) := by
    let b2r : Bool → ℝ := fun b ↦ if b then 1 else 0
    let r2b : ℝ → Bool := fun r ↦ if r = 1 then true else false
    have hb2r : Measurable b2r := by fun_prop
    have hr2b : Measurable r2b :=
      Measurable.ite (measurableSet_singleton (1 : ℝ)) measurable_const measurable_const
    have hdiagR : Measurable fun r : ℝ ↦ (r, r) := measurable_id.prodMk measurable_id
    have hmap0 : P.map (fun ω ↦ (X 0 ω, X 0 ω)) = diagonalBoolMeasure.map (Prod.map b2r b2r) := by
      have heval0 : P.map (fun ω : ℤ → ℝ ↦ ω 0) = refY :=
        Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ refY) 0
      have hd : P.map (fun ω ↦ (X 0 ω, X 0 ω)) =
          (P.map (fun ω : ℤ → ℝ ↦ ω 0)).map (fun r : ℝ ↦ (r, r)) := by
        rw [Measure.map_map hdiagR (measurable_pi_apply 0)]; rfl
      rw [hd, heval0, show refY = InformationTheory.uniformBoolMeasure.map b2r from rfl,
        diagonalBoolMeasure_def, Measure.map_map hdiagR hb2r,
        Measure.map_map (hb2r.prodMap hb2r) (by fun_prop)]; rfl
    have hback : (diagonalBoolMeasure.map (Prod.map b2r b2r)).map (Prod.map r2b r2b) =
        diagonalBoolMeasure := by
      rw [Measure.map_map (hr2b.prodMap hr2b) (hb2r.prodMap hb2r)]
      have hid : Prod.map r2b r2b ∘ Prod.map b2r b2r = id := by
        ext ⟨b₁, b₂⟩ <;> [cases b₁; cases b₂] <;> simp [b2r, r2b]
      rw [hid, Measure.map_id]
    rw [mutualInfoRV_def, hmap0, ← mutualInfo_diagonalBoolMeasure]
    refine le_antisymm (mutualInfo_map_prodMap_le diagonalBoolMeasure hb2r hb2r) ?_
    calc mutualInfo diagonalBoolMeasure
        = mutualInfo ((diagonalBoolMeasure.map (Prod.map b2r b2r)).map (Prod.map r2b r2b)) := by
            rw [hback]
      _ ≤ mutualInfo (diagonalBoolMeasure.map (Prod.map b2r b2r)) :=
            mutualInfo_map_prodMap_le _ hr2b hr2b
  have hTE_ennreal : ∀ l : ℕ, transferEntropyOrder X X P l = ENNReal.ofReal (Real.log 2) :=
    fun l ↦ by
      rw [(hmarkov 0).transferEntropyOrder_eq_of_le (Nat.zero_le l), transferEntropyOrder_def,
        stationaryTransferEntropy_zero_zero_eq_mutualInfoRV (hcoord 0) (hcoord 0), hmi0]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hTE_real : ∀ l : ℕ, transferEntropyOrderReal X X P l = Real.log 2 := fun l ↦ by
    rw [transferEntropyOrderReal_def, hTE_ennreal l, ENNReal.toReal_ofReal hlog2_pos.le]
  have hKL_Y : ∀ l : ℕ, treetKLTermY X P refY l = 0 := fun l ↦ by
    have hind_l : processPastWindow X (l : ℤ) l ⟂ᵢ[P] X (l : ℤ) :=
      (hindep_past l l 0).comp measurable_fst measurable_id
    have heval_l : P.map (X (l : ℤ)) = refY :=
      Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ refY) (l : ℤ)
    have hprod_eq : P.map (fun ω ↦ (processPastWindow X (l : ℤ) l ω, X (l : ℤ) ω)) =
        (P.map (processPastWindow X (l : ℤ) l)).prod refY := by
      rw [← heval_l]
      exact (indepFun_iff_map_prod_eq_prod_map_map
        (measurable_processPastWindow hcoord (l : ℤ) l).aemeasurable
        (hcoord (l : ℤ)).aemeasurable).1 hind_l
    have _ : IsProbabilityMeasure (P.map (processPastWindow X (l : ℤ) l)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_processPastWindow hcoord (l : ℤ) l).aemeasurable).2 inferInstance
    rw [treetKLTermY_def, hprod_eq, klDiv_self]
  have hKL_YX : ∀ l : ℕ, treetKLTermYX X X P refY l = ENNReal.ofReal (Real.log 2) := fun l ↦ by
    rw [treetKLTermYX_eq_treetKLTermY_add_transferEntropyOrder (P := P) hcoord hcoord refY l,
      hKL_Y l, hTE_ennreal l, zero_add]
  have hKL_YX_fin : ∀ l : ℕ, treetKLTermYX X X P refY l ≠ ⊤ := fun l ↦
    hKL_YX l ▸ ENNReal.ofReal_ne_top
  exact ⟨P, refY, X, X, inferInstance, inferInstance, hmarkov, hTE_real,
    fun l ↦ (hTE_real l).symm ▸ hlog2_pos, fun l ↦ (hmarkov l).tendstoDirectedInfoRate,
    ((hmarkov 0).directedInfoRate_eq).trans (hTE_real 0), hKL_YX_fin,
    fun l ↦ by rw [treetKLTermYReal_def, hKL_Y l, ENNReal.toReal_zero],
    fun l ↦ by rw [treetKLTermYXReal_def, hKL_YX l, ENNReal.toReal_ofReal hlog2_pos.le],
    fun l ↦ transferEntropyOrderReal_eq_treetKLTermYXReal_sub_treetKLTermYReal
      (P := P) hcoord hcoord refY l (hKL_YX_fin l)⟩

end TREETVariationalAndWitness

end Papers.arxiv_2402_06919
