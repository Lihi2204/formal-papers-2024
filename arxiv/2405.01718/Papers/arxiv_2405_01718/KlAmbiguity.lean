module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinyi Ni and Lifeng Lai, "Robust Risk-Sensitive Reinforcement Learning with Conditional
Value-at-Risk", arXiv:2405.01718 (v1), https://arxiv.org/abs/2405.01718. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2405_01718.PredeterminedAmbiguity

/-!
# Kullback–Leibler Ambiguity Reduction, EVaR Relaxation, and Fixed-Budget Ordering

Formalization of Section 3.B (*KL Divergence*, `\eqref{eq:kl_prob}` and `\eqref{eq:evar_prob}`) and
Section 5 fixed-budget confidence-level ordering from Xinyi Ni and
Lifeng Lai, *Robust Risk-Sensitive Reinforcement Learning with Conditional Value-at-Risk*
(`arXiv:2405.01718v1`):

1. **Section 3.B KL divergence ambiguity (`\eqref{eq:kl_prob}`, `\eqref{eq:evar_prob}`)**:
   forward-KL kernel chain bound with $+\alpha^{-1} e^{-1}$ via `finKlDiv_le_of_rn_le`,
   positive-part KL ambiguity `posKlKernelAmbiguitySet` yielding $-\ln(\alpha / \kappa^{1/\alpha})$,
   trajectory and finite-state $\mathrm{EVaR}$ duality, and `Fin 2` discrepancy witnesses.
2. **Section 5 fixed-budget parameters**: confidence-level antitonicity,
   $\mathrm{CVaR} \le \mathrm{EVaR}$ dominance, and ordering for $\alpha = 12/25$, $K = 2$.

## Main declarations

* `posKlKernelAmbiguitySet`,
  `self_mem_posKlKernelAmbiguitySet`,
  `posKlKernelAmbiguitySet_subset_klKernelAmbiguitySet`,
  `neg_log_div_rpow_inv_eq`, `mem_Ioc_div_rpow_inv`,
  `mem_klKernelAmbiguitySet_of_kl_of_rn`,
  `kernelRobustCVaRPolicyVal_kl_le_envelopePolicyVal_kl`,
  `kernelRobustCVaROptVal_kl_le_envelopeOptVal_kl`,
  `mem_klKernelAmbiguitySet_of_posKl_of_rn`,
  `kernelRobustCVaRPolicyVal_posKl_le_envelopePolicyVal_kl`,
  `kernelRobustCVaROptVal_posKl_le_envelopeOptVal_kl`.
* `sSup_klRiskBudget_discountedReturn_eq_evarPolicyVal`,
  `sInf_sSup_klRiskBudget_eq_evarOptVal`,
  `sSup_finKlAmbiguitySet_eq_finEVaR_div_rpow`,
  `exists_forwardKl_rn_exceeds_kl_bound_fin2`,
  `finKlAmbiguitySet_zero`,
  `finCVaR_lt_finEVaR_at_unit_budget_fin2`.
* `cvarPolicyVal_anti`, `cvarOptVal_anti`,
  `evarPolicyVal_anti`, `cvarPolicyVal_le_evarPolicyVal`,
  `evarOptVal_anti`, `cvarOptVal_le_evarOptVal`,
  `experiment_confidence_levels_ordering`,
  `experiment_cvarOptVal_le_evarOptVal_chain`.

## Source correspondence

* Section 3.B: `\eqref{eq:kl_prob}` and `\eqref{eq:evar_prob}`.
* Section 5: fixed-budget confidence transformation $\alpha = 0.48$,
  $K = 2$, $\alpha'_{\mathrm{CVaR}} = 0.24$, $\alpha'_{\mathrm{EVaR}} = 0.48 / 2^{1/0.48}$.

## Formalization Notes

* In Section 3.B (`\eqref{eq:kl_prob}`), under forward KL divergence
  $D_{\mathrm{KL}}(\tilde{P} \parallel P) \le \ln \kappa$ and
  $Q(x' \mid x, a) \le \alpha^{-1} \tilde{P}(x' \mid x, a)$, negative terms where
  $\tilde{P} < P$ can be zeroed out by $Q$, so $D_{\mathrm{KL}}(Q \parallel P)$ can strictly exceed
  $-\ln(\alpha / \kappa^{1/\alpha})$ (`exists_forwardKl_rn_exceeds_kl_bound_fin2`); by
  `finKlDiv_le_of_rn_le`, the universal forward-KL bound includes $+\alpha^{-1} e^{-1}$
  (`mem_klKernelAmbiguitySet_of_kl_of_rn`), while the unshifted bound holds under
  `posKlKernelAmbiguitySet` (`mem_klKernelAmbiguitySet_of_posKl_of_rn`). Moreover, even at
  $\kappa = 1$, `\eqref{eq:evar_prob}` strictly exceeds `\eqref{eq:ori_prob}` because
  $\mathrm{CVaR}_\alpha < \mathrm{EVaR}_\alpha$ (`finCVaR_lt_finEVaR_at_unit_budget_fin2`).
-/

public section

open Filter MeasureTheory Set InformationTheory ProbabilityTheory PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2405_01718

universe u

/-! ### 1. Section 3.B: KL Divergence Ambiguity (Eq. (6) and EVaR Reduction) -/

section KLDivergenceAmbiguity

/-- Rectangular positive-part Kullback–Leibler transition-kernel ambiguity set around
$P : S \to A \to \mathrm{PMF}(S)$ with radius $K : S \to A \to \mathbb{R}$, requiring
$\tilde{P}(\cdot \mid x, a) \ll P(\cdot \mid x, a)$ and
$\sum_{x' \in S} \tilde{P}(x' \mid x, a) \max(\log(\tilde{P}(x' \mid x, a) / P(x' \mid x, a)), 0)
\le K(x, a)$ for every $(x, a)$. -/
def posKlKernelAmbiguitySet {S A : Type*} [Fintype S] (P : S → A → PMF S) (K : S → A → ℝ) :
    Set (S → A → PMF S) :=
  {Ptilde | ∀ x a, (∀ x', P x a x' = 0 → Ptilde x a x' = 0) ∧
    ∑ x' : S, (Ptilde x a x').toReal *
      max (Real.log ((Ptilde x a x').toReal / (P x a x').toReal)) 0 ≤ K x a}

lemma posKlKernelAmbiguitySet_def {S A : Type*} [Fintype S] (P : S → A → PMF S)
    (K : S → A → ℝ) : posKlKernelAmbiguitySet P K =
      {Ptilde | ∀ x a, (∀ x', P x a x' = 0 → Ptilde x a x' = 0) ∧
        ∑ x' : S, (Ptilde x a x').toReal *
          max (Real.log ((Ptilde x a x').toReal / (P x a x').toReal)) 0 ≤ K x a} := by rfl

@[simp, grind =]
lemma mem_posKlKernelAmbiguitySet_iff {S A : Type*} [Fintype S] {P : S → A → PMF S}
    {K : S → A → ℝ} {Ptilde : S → A → PMF S} :
    Ptilde ∈ posKlKernelAmbiguitySet P K ↔
      ∀ x a, (∀ x', P x a x' = 0 → Ptilde x a x' = 0) ∧
        ∑ x' : S, (Ptilde x a x').toReal *
          max (Real.log ((Ptilde x a x').toReal / (P x a x').toReal)) 0 ≤ K x a := by rfl

/-- Nominal kernel membership in `posKlKernelAmbiguitySet` whenever $0 \le K(x, a)$ everywhere. -/
theorem self_mem_posKlKernelAmbiguitySet {S A : Type*} [Fintype S] {P : S → A → PMF S}
    {K : S → A → ℝ} (hK : ∀ x a, 0 ≤ K x a) : P ∈ posKlKernelAmbiguitySet P K := fun x a ↦
  ⟨fun _ h ↦ h, by
    have h0 : ∀ x' : S, (P x a x').toReal *
        max (Real.log ((P x a x').toReal / (P x a x').toReal)) 0 = 0 := fun x' ↦ by
      by_cases hpx' : (P x a x').toReal = 0 <;> simp [hpx']
    simp_rw [h0]; simp [hK x a]⟩

/-- Every kernel in `posKlKernelAmbiguitySet P K` belongs to `klKernelAmbiguitySet P K`. -/
theorem posKlKernelAmbiguitySet_subset_klKernelAmbiguitySet {S A : Type*} [Fintype S]
    (P : S → A → PMF S) (K : S → A → ℝ) :
    posKlKernelAmbiguitySet P K ⊆ klKernelAmbiguitySet P K := by
  intro Ptilde hPt
  rw [mem_klKernelAmbiguitySet_iff_fintype]
  intro x a
  refine ⟨(hPt x a).1, (Finset.sum_le_sum fun x' _ ↦
    mul_le_mul_of_nonneg_left (le_max_left _ _) ENNReal.toReal_nonneg).trans (hPt x a).2⟩

/-- Logarithmic confidence transformation identity: for $\alpha > 0$ and $\kappa > 0$,
$-\ln(\alpha / \kappa^{1/\alpha}) = -\ln \alpha + \alpha^{-1} \ln \kappa$. -/
lemma neg_log_div_rpow_inv_eq {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    -Real.log (α / κ ^ α⁻¹) = -Real.log α + α⁻¹ * Real.log κ := by
  rw [Real.log_div hα.ne' (Real.rpow_pos_of_pos hκ _).ne', Real.log_rpow hκ,
    neg_sub, sub_eq_neg_add]

/-- For $\alpha \in (0, 1]$ and $1 \le \kappa$, the transformed confidence level
$\alpha' = \alpha / \kappa^{1/\alpha}$ lies in $(0, 1]$. -/
lemma mem_Ioc_div_rpow_inv {α κ : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (hκ : 1 ≤ κ) :
    α / κ ^ α⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := by
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ
  have hrpow : 1 ≤ κ ^ α⁻¹ := Real.one_le_rpow hκ (inv_nonneg.mpr hα.1.le)
  exact ⟨div_pos hα.1 (Real.rpow_pos_of_pos hκ_pos _),
    (div_le_self hα.1.le hrpow).trans hα.2⟩

/-- **Forward-KL transition-kernel chain bound via `finKlDiv_le_of_rn_le`**: if
$\tilde{P} \in \mathrm{klKernelAmbiguitySet}\,P\,(\mathrm{fun}\ \_ \_\ \mapsto \ln \kappa)$
($\kappa \ge 1$) and
$Q \in \mathrm{rnKernelAmbiguitySet}\,\tilde{P}\,(\mathrm{fun}\ \_ \_\ \mapsto \alpha^{-1})$
($\alpha \in (0, 1]$), then
$Q \in \mathrm{klKernelAmbiguitySet}\,P\,(\mathrm{fun}\ \_ \_\ \mapsto
-\ln(\alpha / \kappa^{1/\alpha}) + \alpha^{-1} e^{-1})$. -/
theorem mem_klKernelAmbiguitySet_of_kl_of_rn {S A : Type*} [Finite S]
    {P Ptilde Q : S → A → PMF S} {κ α : ℝ} (hκ : 1 ≤ κ) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hPt : Ptilde ∈ klKernelAmbiguitySet P (fun _ _ ↦ Real.log κ))
    (hQ : Q ∈ rnKernelAmbiguitySet Ptilde (fun _ _ ↦ α⁻¹)) :
    Q ∈ klKernelAmbiguitySet P (fun _ _ ↦ -Real.log (α / κ ^ α⁻¹) + α⁻¹ * Real.exp (-1)) := by
  have : Fintype S := Fintype.ofFinite S
  rw [mem_klKernelAmbiguitySet_iff_fintype] at hPt ⊢
  rw [mem_rnKernelAmbiguitySet_iff] at hQ
  intro x a
  let p : S → ℝ := fun x' ↦ (P x a x').toReal
  let ptilde : S → ℝ := fun x' ↦ (Ptilde x a x').toReal
  let q : S → ℝ := fun x' ↦ (Q x a x').toReal
  have hp : IsProbDist p := (P x a).isProbDist_toProbDist
  have hpt : IsProbDist ptilde := (Ptilde x a).isProbDist_toProbDist
  have hq : IsProbDist q := (Q x a).isProbDist_toProbDist
  have hptp : ∀ x', p x' = 0 → ptilde x' = 0 := fun x' hx' ↦ by
    have h0 := (ENNReal.toReal_eq_zero_iff _).mp hx' |>.resolve_right ((P x a).apply_ne_top x')
    simp [ptilde, (hPt x a).1 x' h0]
  have hqpt : ∀ x', ptilde x' = 0 → q x' = 0 := fun x' hx' ↦
    le_antisymm ((hQ x a x').trans_eq (by change α⁻¹ * ptilde x' = 0; rw [hx', mul_zero]))
      (hq.nonneg x')
  have hQP_zero : ∀ x', P x a x' = 0 → Q x a x' = 0 := fun x' hx' ↦
    (ENNReal.toReal_eq_zero_iff _).mp (hqpt x' (hptp x' (by simp [p, hx'])))
      |>.resolve_right ((Q x a).apply_ne_top x')
  refine ⟨hQP_zero, ?_⟩
  have hchain := finKlDiv_le_of_rn_le hq hpt hp hqpt hptp hα (hQ x a)
  have hkl_q : (∑ x' : S, q x' * Real.log (q x' / p x')) = finKlDiv q p := by
    rw [finKlDiv_apply]; refine Finset.sum_congr rfl fun x' _ ↦ by split_ifs with hq0 <;> simp [hq0]
  have hkl_pt : finKlDiv ptilde p = ∑ x' : S, ptilde x' * Real.log (ptilde x' / p x') := by
    rw [finKlDiv_apply]
    refine Finset.sum_congr rfl fun x' _ ↦ by split_ifs with hpt0 <;> simp [hpt0]
  have hmul_le := mul_le_mul_of_nonneg_left
    (add_le_add_right (hkl_pt.trans_le (hPt x a).2) (Real.exp (-1))) (inv_nonneg.mpr hα.1.le)
  rw [neg_log_div_rpow_inv_eq hα.1 (zero_lt_one.trans_le hκ)]
  change (∑ x' : S, q x' * Real.log (q x' / p x')) ≤ _
  rw [hkl_q]; linarith

/-- **Positive-part KL transition-kernel chain bound**: if
$\tilde{P} \in \mathrm{posKlKernelAmbiguitySet}\,P\,(\mathrm{fun}\ \_ \_\ \mapsto \ln \kappa)$
($\kappa \ge 1$) and
$Q \in \mathrm{rnKernelAmbiguitySet}\,\tilde{P}\,(\mathrm{fun}\ \_ \_\ \mapsto \alpha^{-1})$
($\alpha \in (0, 1]$), then
$Q \in \mathrm{klKernelAmbiguitySet}\,P\,(\mathrm{fun}\ \_ \_\ \mapsto
-\ln(\alpha / \kappa^{1/\alpha}))$. -/
theorem mem_klKernelAmbiguitySet_of_posKl_of_rn {S A : Type*} [Fintype S]
    {P Ptilde Q : S → A → PMF S} {κ α : ℝ} (hκ : 1 ≤ κ) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hPt : Ptilde ∈ posKlKernelAmbiguitySet P (fun _ _ ↦ Real.log κ))
    (hQ : Q ∈ rnKernelAmbiguitySet Ptilde (fun _ _ ↦ α⁻¹)) :
    Q ∈ klKernelAmbiguitySet P (fun _ _ ↦ -Real.log (α / κ ^ α⁻¹)) := by
  rw [mem_posKlKernelAmbiguitySet_iff] at hPt
  rw [mem_rnKernelAmbiguitySet_iff] at hQ
  rw [mem_klKernelAmbiguitySet_iff_fintype]
  intro x a
  let p : S → ℝ := fun x' ↦ (P x a x').toReal
  let ptilde : S → ℝ := fun x' ↦ (Ptilde x a x').toReal
  let q : S → ℝ := fun x' ↦ (Q x a x').toReal
  have hq : IsProbDist q := (Q x a).isProbDist_toProbDist
  have hqpt : ∀ x', ptilde x' = 0 → q x' = 0 := fun x' hx' ↦
    le_antisymm ((hQ x a x').trans_eq (by change α⁻¹ * ptilde x' = 0; rw [hx', mul_zero]))
      (hq.nonneg x')
  have hQP_zero : ∀ x', P x a x' = 0 → Q x a x' = 0 := fun x' hx' ↦
    (ENNReal.toReal_eq_zero_iff _).mp (hqpt x' (by simp [ptilde, (hPt x a).1 x' hx']))
      |>.resolve_right ((Q x a).apply_ne_top x')
  refine ⟨hQP_zero, ?_⟩
  have hpt_bound : ∀ x' : S,
      q x' * Real.log (q x' / p x') ≤
        q x' * (-Real.log α) + α⁻¹ * (ptilde x' * max (Real.log (ptilde x' / p x')) 0) :=
    fun x' ↦ by
      by_cases hq0 : q x' = 0
      · simp only [hq0, zero_mul, zero_add]
        exact mul_nonneg (inv_nonneg.mpr hα.1.le)
          (mul_nonneg ENNReal.toReal_nonneg (le_max_right _ _))
      · have hq_pos : 0 < q x' := lt_of_le_of_ne (hq.nonneg x') (Ne.symm hq0)
        have hpt0 : ptilde x' ≠ 0 := fun h ↦ hq0 (hqpt x' h)
        have hpt_pos : 0 < ptilde x' := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpt0)
        have hp0 : p x' ≠ 0 := fun h ↦ hq0 (by
          have hP0 := (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right ((P x a).apply_ne_top x')
          simp [q, hQP_zero x' hP0])
        rw [show q x' / p x' = (q x' / ptilde x') * (ptilde x' / p x') by field_simp [hpt0, hp0],
          Real.log_mul (div_ne_zero hq0 hpt0) (div_ne_zero hpt0 hp0), mul_add]
        have h1 : Real.log (q x' / ptilde x') ≤ -Real.log α := by
          rw [← Real.log_inv]
          exact Real.log_le_log (div_pos hq_pos hpt_pos) ((div_le_iff₀ hpt_pos).mpr (hQ x a x'))
        have h2 : q x' * Real.log (ptilde x' / p x') ≤
            α⁻¹ * (ptilde x' * max (Real.log (ptilde x' / p x')) 0) :=
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hq_pos.le).trans
            ((mul_le_mul_of_nonneg_right (hQ x a x') (le_max_right _ _)).trans_eq (by ring))
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hq_pos.le) h2
  have hsum := Finset.sum_le_sum fun x' (_ : x' ∈ Finset.univ) ↦ hpt_bound x'
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hq.sum_eq_one, one_mul, ← Finset.mul_sum] at hsum
  have hpos_le := mul_le_mul_of_nonneg_left (hPt x a).2 (inv_nonneg.mpr hα.1.le)
  rw [neg_log_div_rpow_inv_eq hα.1 (zero_lt_one.trans_le hκ)]
  change (∑ x' : S, q x' * Real.log (q x' / p x')) ≤ _
  linarith

variable {S A : Type u} [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Countable A]

/-- **Section 3.B forward-KL policy envelope upper bound (`\eqref{eq:kl_prob}`)** via
`finKlDiv_le_of_rn_le` with the sharp $+\alpha^{-1} e^{-1}$ correction. -/
theorem kernelRobustCVaRPolicyVal_kl_le_envelopePolicyVal_kl [Finite S]
    (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {κ α : ℝ} (hκ : 1 ≤ κ) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (π : MDP.HistoryPolicy S A) (x₀ : S) :
    kernelRobustCVaRPolicyVal (klKernelAmbiguitySet P (fun _ _ ↦ Real.log κ)) C γ α π x₀ ≤
      envelopePolicyVal
        (klKernelAmbiguitySet P (fun _ _ ↦ -Real.log (α / κ ^ α⁻¹) + α⁻¹ * Real.exp (-1)))
        C γ π x₀ := by
  refine kernelRobustCVaRPolicyVal_le_envelopePolicyVal_of_subset
    ⟨P, self_mem_klKernelAmbiguitySet fun _ _ ↦ Real.log_nonneg hκ⟩ hγ₀ hγ₁ hC hα ?_ π x₀
  rintro Q hQ_mem; rw [Set.mem_iUnion₂] at hQ_mem; obtain ⟨Ptilde, hPt, hQ⟩ := hQ_mem
  exact mem_klKernelAmbiguitySet_of_kl_of_rn hκ hα hPt hQ

/-- **Section 3.B forward-KL optimal-value envelope upper bound (`\eqref{eq:kl_prob}`)** via
`finKlDiv_le_of_rn_le` with the sharp $+\alpha^{-1} e^{-1}$ correction. -/
theorem kernelRobustCVaROptVal_kl_le_envelopeOptVal_kl [Finite S]
    (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {κ α : ℝ} (hκ : 1 ≤ κ) (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    kernelRobustCVaROptVal (klKernelAmbiguitySet P (fun _ _ ↦ Real.log κ)) C γ α x₀ ≤
      envelopeOptVal
        (klKernelAmbiguitySet P (fun _ _ ↦ -Real.log (α / κ ^ α⁻¹) + α⁻¹ * Real.exp (-1)))
        C γ x₀ := by
  refine kernelRobustCVaROptVal_le_envelopeOptVal_of_subset
    ⟨P, self_mem_klKernelAmbiguitySet fun _ _ ↦ Real.log_nonneg hκ⟩ hγ₀ hγ₁ hC hα ?_ x₀
  rintro Q hQ_mem; rw [Set.mem_iUnion₂] at hQ_mem; obtain ⟨Ptilde, hPt, hQ⟩ := hQ_mem
  exact mem_klKernelAmbiguitySet_of_kl_of_rn hκ hα hPt hQ

/-- **Section 3.B positive-part KL policy envelope upper bound (`\eqref{eq:kl_prob}`)** with the
unshifted radius $-\ln(\alpha / \kappa^{1/\alpha})$. -/
theorem kernelRobustCVaRPolicyVal_posKl_le_envelopePolicyVal_kl [Fintype S]
    (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {κ α : ℝ} (hκ : 1 ≤ κ) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (π : MDP.HistoryPolicy S A) (x₀ : S) :
    kernelRobustCVaRPolicyVal (posKlKernelAmbiguitySet P (fun _ _ ↦ Real.log κ)) C γ α π x₀ ≤
      envelopePolicyVal
        (klKernelAmbiguitySet P (fun _ _ ↦ -Real.log (α / κ ^ α⁻¹))) C γ π x₀ := by
  refine kernelRobustCVaRPolicyVal_le_envelopePolicyVal_of_subset
    ⟨P, self_mem_posKlKernelAmbiguitySet fun _ _ ↦ Real.log_nonneg hκ⟩ hγ₀ hγ₁ hC hα ?_ π x₀
  rintro Q hQ_mem; rw [Set.mem_iUnion₂] at hQ_mem; obtain ⟨Ptilde, hPt, hQ⟩ := hQ_mem
  exact mem_klKernelAmbiguitySet_of_posKl_of_rn hκ hα hPt hQ

/-- **Section 3.B positive-part KL optimal-value envelope upper bound (`\eqref{eq:kl_prob}`)**
with the unshifted radius $-\ln(\alpha / \kappa^{1/\alpha})$. -/
theorem kernelRobustCVaROptVal_posKl_le_envelopeOptVal_kl [Fintype S]
    (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {κ α : ℝ} (hκ : 1 ≤ κ) (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    kernelRobustCVaROptVal (posKlKernelAmbiguitySet P (fun _ _ ↦ Real.log κ)) C γ α x₀ ≤
      envelopeOptVal
        (klKernelAmbiguitySet P (fun _ _ ↦ -Real.log (α / κ ^ α⁻¹))) C γ x₀ := by
  refine kernelRobustCVaROptVal_le_envelopeOptVal_of_subset
    ⟨P, self_mem_posKlKernelAmbiguitySet fun _ _ ↦ Real.log_nonneg hκ⟩ hγ₀ hγ₁ hC hα ?_ x₀
  rintro Q hQ_mem; rw [Set.mem_iUnion₂] at hQ_mem; obtain ⟨Ptilde, hPt, hQ⟩ := hQ_mem
  exact mem_klKernelAmbiguitySet_of_posKl_of_rn hκ hα hPt hQ

end KLDivergenceAmbiguity

section TrajectoryEVaRDualityAndDiscrepancies

variable {S A : Type u} [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Countable S] [Countable A]

/-- **Trajectory-level KL envelope dual equivalence with
$\mathrm{EVaR}_{\alpha / \kappa^{1/\alpha}}$ (`\eqref{eq:kl_prob}` and `\eqref{eq:evar_prob}`)**
for policy evaluation. -/
theorem sSup_klRiskBudget_discountedReturn_eq_evarPolicyVal
    (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {κ α : ℝ} (hκ : 1 ≤ κ) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (π : MDP.HistoryPolicy S A) (x₀ : S) :
    sSup ((fun Q : Measure (ℕ → S × A) ↦ ∫ ω, MDP.discountedReturn C γ ω ∂Q) ''
      klRiskBudget (MDP.trajMeasure P π x₀) (-Real.log (α / κ ^ α⁻¹))) =
      evarPolicyVal P C γ (α / κ ^ α⁻¹) π x₀ := by
  rw [evarPolicyVal_apply]
  exact (entropicValueAtRisk_eq_sSup_klRiskBudget (mem_Ioc_div_rpow_inv hα hκ)
    (MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ hC)
    ⟨max M 0 / (1 - γ), MDP.abs_discountedReturn_le hγ₀ hγ₁ hC⟩).symm

/-- **Optimal-value trajectory-level KL envelope dual equivalence with
$\mathrm{evarOptVal}$ at confidence level $\alpha / \kappa^{1/\alpha}$
(`\eqref{eq:evar_prob}`)**. -/
theorem sInf_sSup_klRiskBudget_eq_evarOptVal
    (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {κ α : ℝ} (hκ : 1 ≤ κ) (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    sInf (Set.range fun π : MDP.HistoryPolicy S A ↦
      sSup ((fun Q : Measure (ℕ → S × A) ↦ ∫ ω, MDP.discountedReturn C γ ω ∂Q) ''
        klRiskBudget (MDP.trajMeasure P π x₀) (-Real.log (α / κ ^ α⁻¹)))) =
      evarOptVal P C γ (α / κ ^ α⁻¹) x₀ := by
  rw [evarOptVal_apply]
  congr 1; ext y; simp only [Set.mem_range]
  exact exists_congr fun π ↦ by
    rw [sSup_klRiskBudget_discountedReturn_eq_evarPolicyVal P hγ₀ hγ₁ hC hκ hα π x₀]

/-- **Finite-state KL envelope dual equivalence with $\mathrm{finEVaR}_{\alpha / \kappa^{1/\alpha}}$
(`\eqref{eq:evar_prob}`)**. -/
theorem sSup_finKlAmbiguitySet_eq_finEVaR_div_rpow {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {p : Ω → ℝ} (hp : IsProbDist p) {κ α : ℝ} (hκ : 1 ≤ κ) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (Z : Ω → ℝ) :
    sSup ((fun q : Ω → ℝ ↦ ∑ ω, q ω * Z ω) ''
      finKlAmbiguitySet p (-Real.log (α / κ ^ α⁻¹))) =
      finEVaR p (α / κ ^ α⁻¹) Z :=
  (finEVaR_eq_sSup_finKlAmbiguitySet hp (mem_Ioc_div_rpow_inv hα hκ) Z).symm

/-- **Section 3.B Discrepancy 1 (Forward-KL counterexample on `Fin 2`)**: under the paper's
forward KL divergence $D_{\mathrm{KL}}(\tilde{P} \parallel P) \le \ln \kappa$, there exist
distributions $p, \tilde{p}, q$ on `Fin 2`, $\alpha \in (0, 1]$, and $\kappa \ge 1$ with
$\tilde{p} \in \mathrm{finKlAmbiguitySet}\,p\,(\ln \kappa)$ and
$q \in \mathrm{finRnAmbiguitySet}\,\tilde{p}\,\alpha^{-1}$ such that
$D_{\mathrm{KL}}(q \parallel p) > -\ln(\alpha / \kappa^{1/\alpha})$. -/
theorem exists_forwardKl_rn_exceeds_kl_bound_fin2 :
    ∃ (p ptilde q : Fin 2 → ℝ) (α κ : ℝ),
      IsProbDist p ∧ IsProbDist ptilde ∧ IsProbDist q ∧
      1 ≤ κ ∧ α ∈ Set.Ioc (0 : ℝ) 1 ∧
      ptilde ∈ finKlAmbiguitySet p (Real.log κ) ∧
      q ∈ finRnAmbiguitySet ptilde α⁻¹ ∧
      -Real.log (α / κ ^ α⁻¹) < finKlDiv q p ∧
      q ∉ finKlAmbiguitySet p (-Real.log (α / κ ^ α⁻¹)) := by
  let p : Fin 2 → ℝ := fun i ↦ if i = 0 then 99 / 100 else 1 / 100
  let ptilde : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 / 5 else 1 / 5
  let q : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1; let α : ℝ := 1 / 5
  let κ : ℝ := Real.exp (finKlDiv ptilde p)
  have hp : IsProbDist p := ⟨fun i ↦ by fin_cases i <;> norm_num [p],
    by rw [Fin.sum_univ_two]; norm_num [p]⟩
  have hpt : IsProbDist ptilde := ⟨fun i ↦ by fin_cases i <;> norm_num [ptilde],
    by rw [Fin.sum_univ_two]; norm_num [ptilde]⟩
  have hq : IsProbDist q := ⟨fun i ↦ by fin_cases i <;> norm_num [q],
    by rw [Fin.sum_univ_two]; norm_num [q]⟩
  have hptp : ∀ i : Fin 2, p i = 0 → ptilde i = 0 := fun i hi ↦ by
    fin_cases i <;> norm_num [p] at hi
  have hκ : 1 ≤ κ := Real.one_le_exp (finKlDiv_nonneg hpt hp hptp)
  have hα : α ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hkl_q : finKlDiv q p = Real.log 100 := by rw [finKlDiv_apply, Fin.sum_univ_two]; simp [q, p]
  have hkl_pt : finKlDiv ptilde p = (4 / 5 : ℝ) * Real.log (80 / 99) + (1 / 5 : ℝ) * Real.log 20 :=
    by rw [finKlDiv_apply, Fin.sum_univ_two]; norm_num [ptilde, p]
  have h_lhs : -Real.log (α / κ ^ α⁻¹) = Real.log (5 * ((80 / 99 : ℝ) ^ 4 * 20)) := by
    rw [neg_log_div_rpow_inv_eq hα.1 (zero_lt_one.trans_le hκ), Real.log_exp, ← Real.log_inv,
      show α⁻¹ = 5 by norm_num [α], hkl_pt,
      show (5 : ℝ) * ((4 / 5 : ℝ) * Real.log (80 / 99) + (1 / 5 : ℝ) * Real.log 20) =
        Real.log ((80 / 99 : ℝ) ^ 4 * 20) by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring,
      ← Real.log_mul (by positivity) (by positivity)]
  have hgt : -Real.log (α / κ ^ α⁻¹) < finKlDiv q p := by
    rw [hkl_q, h_lhs]; exact Real.log_lt_log (by positivity) (by norm_num)
  exact ⟨p, ptilde, q, α, κ, hp, hpt, hq, hκ, hα, ⟨hpt, hptp, by simp [κ]⟩,
    ⟨hq, fun i ↦ by fin_cases i <;> norm_num [q, ptilde, α]⟩, hgt,
    fun ⟨_, _, hle⟩ ↦ hgt.not_ge hle⟩

/-- At zero KL radius $r = 0$, `finKlAmbiguitySet p 0` collapses to the singleton `{p}` for any
finite probability distribution $p$. -/
theorem finKlAmbiguitySet_zero {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p) :
    finKlAmbiguitySet p 0 = {p} := by
  ext q
  refine ⟨fun ⟨hq, hqp, hkl⟩ ↦ ?_, fun h ↦ by rw [h]; exact self_mem_finKlAmbiguitySet hp le_rfl⟩
  have hterm_nn : ∀ ω : Ω,
      0 ≤ (if q ω = 0 then 0 else q ω * Real.log (q ω / p ω)) - (q ω - p ω) := fun ω ↦ by
    split_ifs with hq0
    · simp [hq0, hp.nonneg ω]
    · have hq_pos : 0 < q ω := lt_of_le_of_ne (hq.nonneg ω) (Ne.symm hq0)
      have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm (fun h ↦ hq0 (hqp ω h)))
      have hlog := mul_le_mul_of_nonneg_left
        (Real.one_sub_inv_le_log_of_pos (div_pos hq_pos hp_pos)) hq_pos.le
      rw [inv_div, mul_sub, mul_one, mul_div_cancel₀ _ hq_pos.ne'] at hlog
      linarith
  have hsum_le : (∑ ω : Ω, ((if q ω = 0 then 0 else q ω * Real.log (q ω / p ω)) -
      (q ω - p ω))) ≤ 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hq.sum_eq_one, hp.sum_eq_one,
      sub_self, sub_zero, ← finKlDiv_apply]
    exact hkl
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ ↦ hterm_nn ω).mp
    (le_antisymm hsum_le (Finset.sum_nonneg fun ω _ ↦ hterm_nn ω))
  ext ω
  have hω : (if q ω = 0 then 0 else q ω * Real.log (q ω / p ω)) - (q ω - p ω) = 0 :=
    hzero ω (Finset.mem_univ ω)
  split_ifs at hω with hq0
  · linarith
  · have hq_pos : 0 < q ω := lt_of_le_of_ne (hq.nonneg ω) (Ne.symm hq0)
    have hp_pos : 0 < p ω := lt_of_le_of_ne (hp.nonneg ω) (Ne.symm (fun h ↦ hq0 (hqp ω h)))
    by_contra hne
    have hdiv_ne : p ω / q ω ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hq0).mp h).symm
    have hlt := Real.log_lt_sub_one_of_pos (div_pos hp_pos hq_pos) hdiv_ne
    have hlog_sum : Real.log (p ω / q ω) + Real.log (q ω / p ω) = 0 := by
      rw [← Real.log_mul (div_ne_zero hp_pos.ne' hq_pos.ne') (div_ne_zero hq_pos.ne' hp_pos.ne'),
        div_mul_div_cancel₀ hq_pos.ne', div_self hp_pos.ne', Real.log_one]
    have hlt2 : 1 - p ω / q ω < Real.log (q ω / p ω) := by linarith
    have hmul := mul_lt_mul_of_pos_left hlt2 hq_pos
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hq_pos.ne'] at hmul
    linarith

/-- **Section 3.B Discrepancy 2 (Strict inequality between robust CVaR and transformed EVaR at
unit budget $\kappa = 1$ on `Fin 2`)**. -/
theorem finCVaR_lt_finEVaR_at_unit_budget_fin2 :
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let Z : Fin 2 → ℝ := fun i ↦ (i.1 : ℝ)
    let α : ℝ := 3 / 4
    let κ : ℝ := 1
    sSup ((fun ptilde : Fin 2 → ℝ ↦ finCVaR ptilde (1 - α) Z) ''
      finKlAmbiguitySet p (Real.log κ)) = 2 / 3 ∧
    sSup ((fun ptilde : Fin 2 → ℝ ↦ finCVaR ptilde (1 - α) Z) ''
      finKlAmbiguitySet p (Real.log κ)) <
      finEVaR p (α / κ ^ α⁻¹) Z := by
  intro p Z α κ
  have hp : IsProbDist p := ⟨fun _ ↦ by norm_num [p], by simp [p]⟩
  have hset : finKlAmbiguitySet p (Real.log κ) = {p} := by
    dsimp only [κ]; rw [Real.log_one]; exact finKlAmbiguitySet_zero hp
  have hα' : α / κ ^ α⁻¹ = 3 / 4 := by dsimp only [α, κ]; rw [Real.one_rpow, div_one]
  obtain ⟨hcvar, hlt⟩ := finCVaR_lt_finEVaR_fin2
  rw [hset, Set.image_singleton, csSup_singleton, hα']
  exact ⟨hcvar, hlt⟩

end TrajectoryEVaRDualityAndDiscrepancies

/-! ### 2. Section 5 Fixed-Budget Parameters and Risk-Aversion Monotonicity -/

section FixedBudgetExperiment

variable {S A : Type u} [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Countable S] [Countable A]

/-- **Risk-aversion antitonicity of `cvarPolicyVal` in the confidence level $\alpha$**. -/
theorem cvarPolicyVal_anti (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hle : α₁ ≤ α₂) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    cvarPolicyVal P C γ α₂ π x₀ ≤ cvarPolicyVal P C γ α₁ π x₀ := by
  have hZ_meas : Measurable (MDP.discountedReturn C γ) :=
    MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ hC
  have hZ_bdd : ∃ B, ∀ ω, |MDP.discountedReturn C γ ω| ≤ B :=
    ⟨max M 0 / (1 - γ), MDP.abs_discountedReturn_le hγ₀ hγ₁ hC⟩
  rw [cvarPolicyVal_apply, cvarPolicyVal_apply,
    rvExpectedShortfall_one_sub_eq_sSup_rnRiskBudget hα₂ hZ_meas hZ_bdd,
    rvExpectedShortfall_one_sub_eq_sSup_rnRiskBudget hα₁ hZ_meas hZ_bdd]
  have hbdd₁ : BddAbove ((fun Q : Measure (ℕ → S × A) ↦
      ∫ ω, MDP.discountedReturn C γ ω ∂Q) ''
        rnRiskBudget (MDP.trajMeasure P π x₀) α₁⁻¹) :=
    ⟨max M 0 / (1 - γ), by
      rintro _ ⟨Q, hQ, rfl⟩
      let _ : IsProbabilityMeasure Q := hQ.1
      exact (le_abs_self _).trans (abs_integral_discountedReturn_le hγ₀ hγ₁ hC Q)⟩
  have hne₂ : ((fun Q : Measure (ℕ → S × A) ↦
      ∫ ω, MDP.discountedReturn C γ ω ∂Q) ''
        rnRiskBudget (MDP.trajMeasure P π x₀) α₂⁻¹).Nonempty :=
    ⟨_, ⟨MDP.trajMeasure P π x₀,
      self_mem_rnRiskBudget _ (one_le_inv₀ hα₂.1 |>.mpr hα₂.2), rfl⟩⟩
  exact csSup_le_csSup hbdd₁ hne₂
    (Set.image_mono (rnRiskBudget_mono _ (inv_anti₀ hα₁.1 hle)))

/-- **Risk-aversion antitonicity of `cvarOptVal` in the confidence level $\alpha$**. -/
theorem cvarOptVal_anti (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hle : α₁ ≤ α₂) (x₀ : S) :
    cvarOptVal P C γ α₂ x₀ ≤ cvarOptVal P C γ α₁ x₀ := by
  rw [cvarOptVal_apply, cvarOptVal_apply]
  exact csInf_range_le_csInf_range
    (fun π ↦ (abs_le.mp (abs_cvarPolicyVal_le P hγ₀ hγ₁ hC hα₂ π x₀)).1)
    (fun π ↦ cvarPolicyVal_anti P hγ₀ hγ₁ hC hα₁ hα₂ hle π x₀)

/-- **Risk-aversion antitonicity of `evarPolicyVal` in the confidence level $\alpha$**. -/
theorem evarPolicyVal_anti (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hle : α₁ ≤ α₂) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    evarPolicyVal P C γ α₂ π x₀ ≤ evarPolicyVal P C γ α₁ π x₀ := by
  rw [evarPolicyVal_apply, evarPolicyVal_apply]
  exact antitoneOn_entropicValueAtRisk (MDP.trajMeasure P π x₀)
    (MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ hC)
    ⟨max M 0 / (1 - γ), MDP.abs_discountedReturn_le hγ₀ hγ₁ hC⟩ hα₁ hα₂ hle

/-- **Dominance $\mathrm{CVaR}_\alpha \le \mathrm{EVaR}_\alpha$ for policy evaluation**. -/
theorem cvarPolicyVal_le_evarPolicyVal (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (π : MDP.HistoryPolicy S A) (x₀ : S) :
    cvarPolicyVal P C γ α π x₀ ≤ evarPolicyVal P C γ α π x₀ := by
  rw [cvarPolicyVal_apply, evarPolicyVal_apply]
  exact rvExpectedShortfall_le_entropicValueAtRisk hα
    (MDP.measurable_discountedReturn_of_countable hγ₀ hγ₁ hC)
    ⟨max M 0 / (1 - γ), MDP.abs_discountedReturn_le hγ₀ hγ₁ hC⟩

/-- **Risk-aversion antitonicity of `evarOptVal` in the confidence level $\alpha$**. -/
theorem evarOptVal_anti (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hle : α₁ ≤ α₂) (x₀ : S) :
    evarOptVal P C γ α₂ x₀ ≤ evarOptVal P C γ α₁ x₀ := by
  rw [evarOptVal_apply, evarOptVal_apply]
  exact csInf_range_le_csInf_range
    (fun π ↦ (abs_le.mp (abs_cvarPolicyVal_le P hγ₀ hγ₁ hC hα₂ π x₀)).1.trans
      (cvarPolicyVal_le_evarPolicyVal P hγ₀ hγ₁ hC hα₂ π x₀))
    (fun π ↦ evarPolicyVal_anti P hγ₀ hγ₁ hC hα₁ hα₂ hle π x₀)

/-- **Dominance $\mathrm{cvarOptVal} \le \mathrm{evarOptVal}$** at any confidence level
$\alpha \in (0, 1]$. -/
theorem cvarOptVal_le_evarOptVal (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) (x₀ : S) :
    cvarOptVal P C γ α x₀ ≤ evarOptVal P C γ α x₀ := by
  rw [cvarOptVal_apply, evarOptVal_apply]
  exact csInf_range_le_csInf_range
    (fun π ↦ (abs_le.mp (abs_cvarPolicyVal_le P hγ₀ hγ₁ hC hα π x₀)).1)
    (fun π ↦ cvarPolicyVal_le_evarPolicyVal P hγ₀ hγ₁ hC hα π x₀)

/-- **Section 5 confidence-parameter ordering**: for nominal confidence
$\alpha = 0.48 = 12/25$ and budget $K = 2$, $\alpha'_{\mathrm{CVaR}} = (12/25) / 2 = 6/25 = 0.24$
and $\alpha'_{\mathrm{EVaR}} = (12/25) / 2^{(12/25)^{-1}} \in (0, 6/25)$. -/
theorem experiment_confidence_levels_ordering :
    (12 / 25 : ℝ) / 2 = 6 / 25 ∧
    0 < (12 / 25 : ℝ) / (2 : ℝ) ^ (12 / 25 : ℝ)⁻¹ ∧
    (12 / 25 : ℝ) / (2 : ℝ) ^ (12 / 25 : ℝ)⁻¹ < 6 / 25 ∧
    (6 / 25 : ℝ) < 12 / 25 ∧
    (12 / 25 : ℝ) ≤ 1 := by
  refine ⟨by norm_num, by positivity, ?_, by norm_num, by norm_num⟩
  have hrpow : (2 : ℝ) < (2 : ℝ) ^ (12 / 25 : ℝ)⁻¹ := by
    conv_lhs => rw [← Real.rpow_one (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
  exact (div_lt_div_of_pos_left (by norm_num) zero_lt_two hrpow).trans_eq (by norm_num)

/-- **Section 5 optimal value ordering across fixed-budget uncertainty
sets**: for $\alpha = 12/25 = 0.48$ and $K = 2$,
$$\mathrm{cvarOptVal}_{12/25} \le \mathrm{cvarOptVal}_{6/25} \le \mathrm{evarOptVal}_{6/25} \le
\mathrm{evarOptVal}_{(12/25) / 2^{(12/25)^{-1}}}.$$ -/
theorem experiment_cvarOptVal_le_evarOptVal_chain
    (P : S → A → PMF S) {C : S → A → ℝ} {γ M : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : ∀ x a, |C x a| ≤ M) (x₀ : S) :
    cvarOptVal P C γ (12 / 25) x₀ ≤ cvarOptVal P C γ (6 / 25) x₀ ∧
    cvarOptVal P C γ (6 / 25) x₀ ≤ evarOptVal P C γ (6 / 25) x₀ ∧
    evarOptVal P C γ (6 / 25) x₀ ≤
      evarOptVal P C γ ((12 / 25 : ℝ) / (2 : ℝ) ^ (12 / 25 : ℝ)⁻¹) x₀ := by
  obtain ⟨_, hpos, hlt1, hlt2, hle1⟩ := experiment_confidence_levels_ordering
  have hα_nom : (12 / 25 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, hle1⟩
  have hα_cvar : (6 / 25 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨by norm_num, hlt2.le.trans hle1⟩
  have hα_evar : (12 / 25 : ℝ) / (2 : ℝ) ^ (12 / 25 : ℝ)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨hpos, hlt1.le.trans hα_cvar.2⟩
  exact ⟨cvarOptVal_anti P hγ₀ hγ₁ hC hα_cvar hα_nom hlt2.le x₀,
    cvarOptVal_le_evarOptVal P hγ₀ hγ₁ hC hα_cvar x₀,
    evarOptVal_anti P hγ₀ hγ₁ hC hα_evar hα_cvar hlt1.le x₀⟩

end FixedBudgetExperiment

end Papers.arxiv_2405_01718
