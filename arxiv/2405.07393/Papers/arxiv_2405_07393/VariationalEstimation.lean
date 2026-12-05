module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meiyu Zhong, Ravi Tandon, "Intrinsic
   Fairness-Accuracy Tradeoffs under Equalized Odds", arXiv:2405.07393 (v1),
   https://arxiv.org/abs/2405.07393v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Divergence.Variational
public import Papers.arxiv_2405_07393.Defs
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Variational $f$-Divergence Estimation of Total Variation Bounds (Section III, Equations (17)–(19))

Formalizes the *Estimation of Upper Bounds* subsection of Section III (lines 373–389, Equations
(17)–(19)) of
Meiyu Zhong and Ravi Tandon, *Intrinsic Fairness-Accuracy Tradeoffs under Equalized Odds*,
`arXiv:2405.07393v1`, directly on the canonical shared carriers `InformationTheory.fDiv`,
`InformationTheory.fDivConjugate` (`TauCeti.fenchelConjugate`), and `ProbabilityTheory.probTvDist`:

1. **Equation (17)**: Nguyen–Wainwright–Jordan variational
   representation of Csiszár $f$-divergences (`fDiv_eq_variational_iSup`,
   `toReal_fDiv_eq_variational_sSup`) and its specialization to total variation distance
   $d_{\mathrm{TV}}(P, Q)$ (`probTvDist_eq_variational_sSup`), applied to the class-conditional
   and subgroup-class conditional feature distributions $P_1, P_0, P_1^a, P_0^a, P_1^b, P_0^b$.
2. **Equation (18)**: parametric variational lower bound
   $\sup_{\theta \in \Theta} (\mathbb{E}_{X \sim P}[T_\theta(X)] -
   \mathbb{E}_{X \sim Q}[f^*(T_\theta(X))]) \le D_f(P \parallel Q)$
   (`parametricVariationalSup_le_toReal_fDiv`) and its unconditional total-variation form
   (`parametricVariationalSup_le_probTvDist`, `parametricVariationalSup_le_classCondDist_tv`,
   `parametricVariationalSup_le_groupClassCondDist_tv`).
3. **Equation (19)**: empirical $M$-sample variational objective
   (`empiricalVariationalObj`) and supremum estimator (`empiricalVariationalEstimator`) together
   with exact fixed-$\theta$ unbiasedness under i.i.d. product samples
   (`integral_empiricalVariationalObj_eq`).

## Main declarations

- `Papers.arxiv_2405_07393.parametricVariationalSup`: parametric variational supremum
  $\sup_\theta (\mathbb{E}_P[T_\theta] - \mathbb{E}_Q[f^*(T_\theta)])$.
- `Papers.arxiv_2405_07393.fDiv_eq_variational_iSup`,
  `Papers.arxiv_2405_07393.toReal_fDiv_eq_variational_sSup`,
  `Papers.arxiv_2405_07393.probTvDist_eq_variational_sSup`: Equation (17) variational equality
  for general $f$-divergences and for total variation distance.
- `Papers.arxiv_2405_07393.parametricVariationalSup_le_toReal_fDiv`,
  `Papers.arxiv_2405_07393.parametricVariationalSup_le_probTvDist`,
  `Papers.arxiv_2405_07393.parametricVariationalSup_le_classCondDist_tv`,
  `Papers.arxiv_2405_07393.parametricVariationalSup_le_groupClassCondDist_tv`: Equation (18)
  parametric lower bounds.
- `Papers.arxiv_2405_07393.empiricalVariationalObj`,
  `Papers.arxiv_2405_07393.empiricalVariationalEstimator`,
  `Papers.arxiv_2405_07393.integral_empiricalVariationalObj_eq`: Equation (19) $M$-sample
  estimator and exact unbiasedness under i.i.d. samples.

## Source correspondence

From `template_isit24.tex` (`arXiv:2405.07393v1`):
- `\label{dp_f_div_variational}` (Equation (17), lines 374–378):
  `fDiv_eq_variational_iSup`, `toReal_fDiv_eq_variational_sSup`, `probTvDist_eq_variational_sSup`.
- `\label{dp_lower_bound}` (Equation (18), lines 379–383): `parametricVariationalSup`,
  `parametricVariationalSup_le_toReal_fDiv`, `parametricVariationalSup_le_probTvDist`,
  `parametricVariationalSup_le_classCondDist_tv`,
  `parametricVariationalSup_le_groupClassCondDist_tv`.
- `\label{dp_div}` (Equation (19), lines 384–389): `empiricalVariationalObj`,
  `empiricalVariationalEstimator`, `integral_empiricalVariationalObj_eq`.

## Formalization Notes

None.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2405_07393

section VariationalEstimation

variable {𝒳 Θ : Type*} [MeasurableSpace 𝒳]

/-- Parametric variational supremum
$\sup_{\theta \in \Theta} (\mathbb{E}_{X \sim P}[T_\theta(X)] -
\mathbb{E}_{X \sim Q}[f^*(T_\theta(X))])$ over a parametric family
$\{T_\theta\}_{\theta \in \Theta}$ (Equation (18)), using the canonical
Fenchel conjugate `InformationTheory.fDivConjugate`. -/
noncomputable def parametricVariationalSup (f : ℝ → ℝ) (P Q : Measure 𝒳)
    (T : Θ → 𝒳 → ℝ) : ℝ :=
  ⨆ θ, fDivVariationalObj f P Q (T θ)

theorem parametricVariationalSup_def (f : ℝ → ℝ) (P Q : Measure 𝒳) (T : Θ → 𝒳 → ℝ) :
    parametricVariationalSup f P Q T = ⨆ θ, fDivVariationalObj f P Q (T θ) := by rfl

/-- **Equation (17)** (`\label{dp_f_div_variational}`, `ℝ≥0∞` form):
variational representation of the Csiszár $f$-divergence $D_f(P \parallel Q)$ over all
admissible measurable test functions $T$. -/
theorem fDiv_eq_variational_iSup {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {P Q : Measure 𝒳} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    fDiv f P Q =
      ⨆ T : {T : 𝒳 → ℝ // IsFDivAdmissible f P Q T},
        ENNReal.ofReal (fDivVariationalObj f P Q T.1) :=
  fDiv_eq_iSup_variationalObj hf hf1 hPQ

/-- **Equation (17)** (`\label{dp_f_div_variational}`, `ℝ` form):
when $D_f(P \parallel Q) < \infty$,
$D_f(P \parallel Q) = \sup_{T} (\mathbb{E}_{X \sim P}[T(X)] -
\mathbb{E}_{X \sim Q}[f^*(T(X))])$. -/
theorem toReal_fDiv_eq_variational_sSup {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {P Q : Measure 𝒳} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hfin : fDiv f P Q ≠ ⊤) :
    (fDiv f P Q).toReal =
      sSup (fDivVariationalObj f P Q '' {T | IsFDivAdmissible f P Q T}) :=
  toReal_fDiv_eq_sSup_variationalObj hf hf1 hPQ hfin

/-- **Equation (17) specialized to Total Variation Distance** (lines 374–378):
total variation distance $d_{\mathrm{TV}}(P, Q)$ is the $f$-divergence with generator
$f_{\mathrm{TV}}(t) = |t - 1| / 2$ and admits the exact variational representation
$d_{\mathrm{TV}}(P, Q) = \sup_{|T| \le 1/2}
(\mathbb{E}_{X \sim P}[T(X)] - \mathbb{E}_{X \sim Q}[f_{\mathrm{TV}}^*(T(X))])$
for any probability measures $P, Q$. -/
theorem probTvDist_eq_variational_sSup (P Q : Measure 𝒳)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    probTvDist P Q =
      sSup (fDivVariationalObj (fun t : ℝ ↦ |t - 1| / 2) P Q ''
        {T : 𝒳 → ℝ | Measurable T ∧ ∀ x, |T x| ≤ 1 / 2}) :=
  probTvDist_eq_sSup_fDivVariationalObj P Q

/-- **Equation (18)** (`\label{dp_lower_bound}`, general $f$-divergence):
restricting the variational supremum to a parametric family $\{T_\theta\}_{\theta \in \Theta}$
of admissible test functions yields a lower bound on $D_f(P \parallel Q)$. -/
theorem parametricVariationalSup_le_toReal_fDiv [Nonempty Θ] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {P Q : Measure 𝒳} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) (hfin : fDiv f P Q ≠ ⊤)
    (T : Θ → 𝒳 → ℝ) (hT : ∀ θ, IsFDivAdmissible f P Q (T θ)) :
    parametricVariationalSup f P Q T ≤ (fDiv f P Q).toReal := by
  rw [parametricVariationalSup_def]
  exact parametric_iSup_variationalObj_le_toReal_fDiv hf hf1 hPQ hfin T hT

/-- **Equation (18) specialized to Total Variation Distance**:
for any parametric family $\{T_\theta\}_{\theta \in \Theta}$ of measurable functions bounded by
$|T_\theta(x)| \le 1/2$, the parametric variational supremum lower bounds $d_{\mathrm{TV}}(P, Q)$
for arbitrary probability measures $P, Q$ (without requiring $P \ll Q$). -/
theorem parametricVariationalSup_le_probTvDist [Nonempty Θ] (P Q : Measure 𝒳)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (T : Θ → 𝒳 → ℝ) (hT_meas : ∀ θ, Measurable (T θ)) (hT_bd : ∀ θ x, |T θ x| ≤ 1 / 2) :
    parametricVariationalSup (fun t : ℝ ↦ |t - 1| / 2) P Q T ≤ probTvDist P Q := by
  rw [parametricVariationalSup_def]
  refine ciSup_le fun θ ↦ ?_
  have heq : (fun x ↦ (fDivConjugate (fun t : ℝ ↦ |t - 1| / 2) (T θ x)).toReal) = T θ := by
    ext x
    have hbd := abs_le.mp (hT_bd θ x)
    have hlo : (-1 / 2 : ℝ) ≤ T θ x := by linarith
    rw [fDivConjugate_abs_sub_one_div_two, ite_eq_left hbd.2, EReal.toReal_coe, max_eq_left hlo]
  rw [fDivVariationalObj_def, heq]
  have habs := abs_integral_sub_integral_le_two_mul_probTvDist P Q (hT_meas θ)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (Filter.Eventually.of_forall (hT_bd θ))
    (Filter.Eventually.of_forall (hT_bd θ))
  have hmul : 2 * (1 / 2 : ℝ) * probTvDist P Q = probTvDist P Q := by ring
  rw [hmul] at habs
  exact (le_abs_self _).trans habs

/-- Application of Equation (18) to the class-conditional feature distributions $P_1, P_0$
(lines 374, 384): parametric variational lower bound on $d_{\mathrm{TV}}(P_1, P_0)$. -/
theorem parametricVariationalSup_le_classCondDist_tv {Ω : Type*} [MeasurableSpace Ω] [Nonempty Θ]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → 𝒳} (hX : Measurable X) {Y : Ω → Fin 2}
    (h1 : μ (Y ⁻¹' {1}) ≠ 0) (h0 : μ (Y ⁻¹' {0}) ≠ 0)
    (T : Θ → 𝒳 → ℝ) (hT_meas : ∀ θ, Measurable (T θ)) (hT_bd : ∀ θ x, |T θ x| ≤ 1 / 2) :
    parametricVariationalSup (fun t : ℝ ↦ |t - 1| / 2)
        (classCondDist μ X Y 1) (classCondDist μ X Y 0) T ≤
      probTvDist (classCondDist μ X Y 1) (classCondDist μ X Y 0) := by
  have : IsProbabilityMeasure (classCondDist μ X Y 1) :=
    isProbabilityMeasure_classCondDist μ hX h1
  have : IsProbabilityMeasure (classCondDist μ X Y 0) :=
    isProbabilityMeasure_classCondDist μ hX h0
  exact parametricVariationalSup_le_probTvDist _ _ T hT_meas hT_bd

/-- Application of Equation (18) to the subgroup-class conditional feature distributions
$P_1^z, P_0^z$ ($z \in \{a, b\}$, line 374): parametric variational lower bound on
$d_{\mathrm{TV}}(P_1^z, P_0^z)$. -/
theorem parametricVariationalSup_le_groupClassCondDist_tv {Ω : Type*} [MeasurableSpace Ω]
    [Nonempty Θ] (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → Fin 2} {Z : Ω → SensitiveGroup} (z : SensitiveGroup)
    (h1z : μ (Y ⁻¹' {1} ∩ Z ⁻¹' {z}) ≠ 0) (h0z : μ (Y ⁻¹' {0} ∩ Z ⁻¹' {z}) ≠ 0)
    (T : Θ → 𝒳 → ℝ) (hT_meas : ∀ θ, Measurable (T θ)) (hT_bd : ∀ θ x, |T θ x| ≤ 1 / 2) :
    parametricVariationalSup (fun t : ℝ ↦ |t - 1| / 2)
        (groupClassCondDist μ X Y Z 1 z) (groupClassCondDist μ X Y Z 0 z) T ≤
      probTvDist (groupClassCondDist μ X Y Z 1 z) (groupClassCondDist μ X Y Z 0 z) := by
  have : IsProbabilityMeasure (groupClassCondDist μ X Y Z 1 z) :=
    isProbabilityMeasure_groupClassCondDist μ hX h1z
  have : IsProbabilityMeasure (groupClassCondDist μ X Y Z 0 z) :=
    isProbabilityMeasure_groupClassCondDist μ hX h0z
  exact parametricVariationalSup_le_probTvDist _ _ T hT_meas hT_bd

/-- Empirical $M$-sample variational objective for a single test function $T : \mathcal{X} \to
\mathbb{R}$: $\frac{1}{M}\bigl(\sum_{m=1}^M T(X_1^{(m)}) -
\sum_{m=1}^M f^*(T(X_0^{(m)}))\bigr)$ (Equation (19)). -/
noncomputable def empiricalVariationalObj (f : ℝ → ℝ) (T : 𝒳 → ℝ) {M : ℕ}
    (X₁ X₀ : Fin M → 𝒳) : ℝ :=
  ((∑ m : Fin M, T (X₁ m)) - ∑ m : Fin M, (fDivConjugate f (T (X₀ m))).toReal) / (M : ℝ)

omit [MeasurableSpace 𝒳] in
theorem empiricalVariationalObj_def (f : ℝ → ℝ) (T : 𝒳 → ℝ) {M : ℕ} (X₁ X₀ : Fin M → 𝒳) :
    empiricalVariationalObj f T X₁ X₀ =
      ((∑ m : Fin M, T (X₁ m)) -
        ∑ m : Fin M, (fDivConjugate f (T (X₀ m))).toReal) / (M : ℝ) := by rfl

/-- Empirical $M$-sample variational estimator
$\sup_{\theta \in \Theta} \frac{1}{M}\bigl(\sum_{m=1}^M T_\theta(X_1^{(m)}) -
\sum_{m=1}^M f^*(T_\theta(X_0^{(m)}))\bigr)$ in Equation (19). -/
noncomputable def empiricalVariationalEstimator (f : ℝ → ℝ) (T : Θ → 𝒳 → ℝ) {M : ℕ}
    (X₁ X₀ : Fin M → 𝒳) : ℝ :=
  ⨆ θ, empiricalVariationalObj f (T θ) X₁ X₀

omit [MeasurableSpace 𝒳] in
theorem empiricalVariationalEstimator_def (f : ℝ → ℝ) (T : Θ → 𝒳 → ℝ) {M : ℕ}
    (X₁ X₀ : Fin M → 𝒳) :
    empiricalVariationalEstimator f T X₁ X₀ =
      ⨆ θ, empiricalVariationalObj f (T θ) X₁ X₀ := by rfl

private lemma integral_pi_eval {M : ℕ} (P : Measure 𝒳) [IsProbabilityMeasure P]
    {g : 𝒳 → ℝ} (hg : Integrable g P) (m : Fin M) :
    ∫ xs : Fin M → 𝒳, g (xs m) ∂Measure.pi (fun _ : Fin M ↦ P) = ∫ x, g x ∂P := by
  have hmap : Measure.map (Function.eval m) (Measure.pi (fun _ : Fin M ↦ P)) = P :=
    (measurePreserving_eval (fun _ : Fin M ↦ P) m).map_eq
  calc ∫ xs : Fin M → 𝒳, g (xs m) ∂Measure.pi (fun _ : Fin M ↦ P)
      = ∫ x, g x ∂Measure.map (Function.eval m) (Measure.pi (fun _ : Fin M ↦ P)) :=
        (integral_map (measurable_pi_apply m).aemeasurable
          (hmap.symm ▸ hg.aestronglyMeasurable)).symm
    _ = ∫ x, g x ∂P := by rw [hmap]

private lemma integrable_pi_eval {M : ℕ} (P : Measure 𝒳) [IsProbabilityMeasure P]
    {g : 𝒳 → ℝ} (hg : Integrable g P) (m : Fin M) :
    Integrable (fun xs : Fin M → 𝒳 ↦ g (xs m)) (Measure.pi (fun _ : Fin M ↦ P)) :=
  (measurePreserving_eval (fun _ : Fin M ↦ P) m).integrable_comp_of_integrable hg

private lemma integrable_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {F : ι → α → ℝ} (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, F i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hadd : (fun x ↦ ∑ i ∈ insert a t, F i x) =
        fun x ↦ F a x + ∑ i ∈ t, F i x := by
      ext x; exact Finset.sum_insert ha
    rw [hadd]
    exact (hF a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {F : ι → α → ℝ} (hF : ∀ i ∈ s, Integrable (F i) μ) :
    ∫ x, (∑ i ∈ s, F i x) ∂μ = ∑ i ∈ s, ∫ x, F i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hadd : (fun x ↦ ∑ i ∈ insert a t, F i x) =
        fun x ↦ F a x + ∑ i ∈ t, F i x := by
      ext x; exact Finset.sum_insert ha
    rw [hadd, integral_add (hF a (Finset.mem_insert_self a t))
        (integrable_sum_aux t fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- **Fixed-$\theta$ unbiasedness of the empirical variational objective (Equation (19))**:
for $M > 0$ i.i.d. samples $X_1^{(1)}, \dots, X_1^{(M)} \sim P$ and
$X_0^{(1)}, \dots, X_0^{(M)} \sim Q$ drawn independently from $P^{\otimes M} \otimes Q^{\otimes M}$,
the expectation of `empiricalVariationalObj f T` equals the population variational objective
`fDivVariationalObj f P Q T`. -/
theorem integral_empiricalVariationalObj_eq {M : ℕ} (hM : 0 < M)
    (f : ℝ → ℝ) (P Q : Measure 𝒳) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {T : 𝒳 → ℝ} (hTP : Integrable T P)
    (hTQ : Integrable (fun x ↦ (fDivConjugate f (T x)).toReal) Q) :
    ∫ p : (Fin M → 𝒳) × (Fin M → 𝒳), empiricalVariationalObj f T p.1 p.2
        ∂((Measure.pi fun _ : Fin M ↦ P).prod (Measure.pi fun _ : Fin M ↦ Q)) =
      fDivVariationalObj f P Q T := by
  set μP : Measure (Fin M → 𝒳) := Measure.pi fun _ : Fin M ↦ P
  set μQ : Measure (Fin M → 𝒳) := Measure.pi fun _ : Fin M ↦ Q
  have hsumP_int : Integrable (fun xs : Fin M → 𝒳 ↦ ∑ m : Fin M, T (xs m)) μP :=
    integrable_sum_aux Finset.univ fun m _ ↦ integrable_pi_eval P hTP m
  have hsumQ_int :
      Integrable (fun ys : Fin M → 𝒳 ↦ ∑ m : Fin M, (fDivConjugate f (T (ys m))).toReal) μQ :=
    integrable_sum_aux Finset.univ fun m _ ↦ integrable_pi_eval Q hTQ m
  have hfst : Integrable (fun p : (Fin M → 𝒳) × (Fin M → 𝒳) ↦ ∑ m : Fin M, T (p.1 m))
      (μP.prod μQ) :=
    hsumP_int.comp_fst μQ
  have hsnd : Integrable
      (fun p : (Fin M → 𝒳) × (Fin M → 𝒳) ↦ ∑ m : Fin M, (fDivConjugate f (T (p.2 m))).toReal)
      (μP.prod μQ) :=
    hsumQ_int.comp_snd μP
  have hE1 : ∫ xs : Fin M → 𝒳, (∑ m : Fin M, T (xs m)) ∂μP = (M : ℝ) * ∫ x, T x ∂P := by
    rw [integral_sum_aux Finset.univ fun m _ ↦ integrable_pi_eval P hTP m]
    simp_rw [integral_pi_eval P hTP]
    simp
  have hE0 :
      ∫ ys : Fin M → 𝒳, (∑ m : Fin M, (fDivConjugate f (T (ys m))).toReal) ∂μQ =
        (M : ℝ) * ∫ x, (fDivConjugate f (T x)).toReal ∂Q := by
    rw [integral_sum_aux Finset.univ fun m _ ↦ integrable_pi_eval Q hTQ m]
    simp_rw [integral_pi_eval Q hTQ]
    simp
  have hprod1 :
      ∫ p : (Fin M → 𝒳) × (Fin M → 𝒳), (∑ m : Fin M, T (p.1 m)) ∂(μP.prod μQ) =
        ∫ xs : Fin M → 𝒳, (∑ m : Fin M, T (xs m)) ∂μP := by
    rw [integral_prod _ hfst]
    simp [integral_const, probReal_univ]
  have hprod0 :
      ∫ p : (Fin M → 𝒳) × (Fin M → 𝒳), (∑ m : Fin M, (fDivConjugate f (T (p.2 m))).toReal)
          ∂(μP.prod μQ) =
        ∫ ys : Fin M → 𝒳, (∑ m : Fin M, (fDivConjugate f (T (ys m))).toReal) ∂μQ := by
    rw [integral_prod_symm _ hsnd]
    simp [integral_const, probReal_univ]
  simp_rw [empiricalVariationalObj_def]
  rw [integral_div, integral_sub hfst hsnd, hprod1, hprod0, hE1, hE0, ← mul_sub,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hM.ne'), fDivVariationalObj_def]

end VariationalEstimation

end Papers.arxiv_2405_07393
