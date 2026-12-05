module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingcheng Luo, Joshua Chen, Peng Chen, Omar
   Ghattas, "Gaussian mixture Taylor approximations of risk measures constrained by PDEs with
   Gaussian random field inputs", arXiv:2408.06615 (v1), https://arxiv.org/abs/2408.06615.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06615.Defs

/-!
# Dimension-Independent, Recursive, and Multi-Direction Gaussian Mixture Total-Variation Bounds

Total-variation distance identities and bounds for single-direction, recursive, and tensor-product
Karhunen–Loève Gaussian mixture approximations for D. Luo, J. Chen, P. Chen, and O. Ghattas,
*Gaussian mixture Taylor approximations of risk measures constrained by PDEs with Gaussian random
field inputs* (`arXiv:2408.06615v1`, Section 5.1).

## Main declarations

* `Papers.«arxiv-2408.06615».probTvDist_prod_right`,
  `Papers.«arxiv-2408.06615».probTvDist_prod_left`,
  `Papers.«arxiv-2408.06615».probTvDist_pi_le`: product invariance and subadditivity of
  `probTvDist`.
* `Papers.«arxiv-2408.06615».probTvDist_dirDecompMixturePhi_eq`:
  $d_{\mathrm{TV}}(\nu, \nu_{\mathrm{mix}}) = d_{\mathrm{TV}}(\mathcal{N}(0,1),
  \nu_{0,\mathrm{mix}})$ for unit direction $\|\varphi\| = 1$.
* `Papers.«arxiv-2408.06615».probTvDist_replaceMixtureComponent`,
  `Papers.«arxiv-2408.06615».probTvDist_replaceMultivariateGaussianMixtureComponent`,
  `Papers.«arxiv-2408.06615».probTvDist_finiteMixtureMeasure_le`,
  `Papers.«arxiv-2408.06615».probTvDist_finiteMixtureMeasure_le_of_forall_le`,
  `Papers.«arxiv-2408.06615».probTvDist_multivariateGaussianMixture_le`:
  single-component and full-mixture recursive total-variation bounds.
* `Papers.«arxiv-2408.06615».probTvDist_kleTensorMixture_eq_pi`,
  `Papers.«arxiv-2408.06615».probTvDist_kleTensorMixture_le`,
  `Papers.«arxiv-2408.06615».probTvDist_kleTensorMixture_fin_one`,
  `Papers.«arxiv-2408.06615».exists_counterexample_kleTensorMixture_tv_eq`:
  product reduction, multi-mode upper bound `≤`, `rK = 1` equality, and `rK = 2` counterexample.

## Source correspondence

* `taylorgm_main.tex` Section 5.1 (lines 620–777): `\label{thm:gm}`, `\label{lemma:recursive_mix}`,
  `\label{lemma:recursive_entire}`, and multi-mode KLE proposition (lines 766–777) of
  `arXiv:2408.06615v1`.

## Formalization notes

* Equation `(5.6)` (`taylorgm_main.tex` line 769) prints `=` instead of `≤` for the $r_K$-mode
  Karhunen–Loève tensor-product total-variation error; equality holds for $r_K = 1$
  (`probTvDist_kleTensorMixture_fin_one`), while `probTvDist_kleTensorMixture_le` proves `≤` for
  all $r_K$ and `exists_counterexample_kleTensorMixture_tv_eq` refutes `=` for $r_K = 2$. See
  `Papers/arxiv-2408.06615/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_06615

open Complex Convexity Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

section ProductAndMixtureTV

private lemma probTvDist_le_of_forall_measurableSet {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ B, MeasurableSet B → |μ.real B - ν.real B| ≤ c) : probTvDist μ ν ≤ c := by
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · simpa [ciSup_pos hB] using h B hB
  · simp [hB, hc]

private lemma isProbabilityMeasure_gaussianMixture {κ : Type*} [Fintype κ]
    (w : StdSimplex ℝ≥0 κ) (μ : κ → ℝ) (v : κ → ℝ≥0) :
    IsProbabilityMeasure (TauCeti.Probability.gaussianMixtureMeasure w μ v) := by
  rw [TauCeti.Probability.gaussianMixtureMeasure_def,
    ← TauCeti.Probability.finiteMixtureMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_finiteMixtureMeasure

/-- Product on the right with an independent probability measure $\gamma$ preserves normalized
total-variation distance: $d_{\mathrm{TV}}(\mu_1 \otimes \gamma, \mu_2 \otimes \gamma) =
d_{\mathrm{TV}}(\mu_1, \mu_2)$. -/
theorem probTvDist_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (γ : Measure β) [IsProbabilityMeasure γ] :
    probTvDist (μ₁.prod γ) (μ₂.prod γ) = probTvDist μ₁ μ₂ := by
  refine le_antisymm ?_
    (by simpa [Measure.fst_prod] using probTvDist_map_le measurable_fst (μ₁.prod γ) (μ₂.prod γ))
  refine probTvDist_le_of_forall_measurableSet _ _ (probTvDist_nonneg μ₁ μ₂) fun E hE ↦ ?_
  have hslice (μ : Measure α) [IsProbabilityMeasure μ] :
      (μ.prod γ).real E = ∫ y, μ.real ((fun x ↦ (x, y)) ⁻¹' E) ∂γ := by
    rw [measureReal_def, Measure.prod_apply_symm hE,
      ← integral_toReal (measurable_measure_prodMk_right hE).aemeasurable
        (Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
    simp_rw [← measureReal_def]
  have hint (μ : Measure α) [IsProbabilityMeasure μ] :
      Integrable (fun y ↦ μ.real ((fun x ↦ (x, y)) ⁻¹' E)) γ :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_measure_prodMk_right hE).ennreal_toReal.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [hslice μ₁, hslice μ₂, ← integral_sub (hint μ₁) (hint μ₂)]
  exact abs_integral_le_integral_abs.trans ((integral_mono ((hint μ₁).sub (hint μ₂)).abs
    (integrable_const _) fun _ ↦ abs_measureReal_sub_le_probTvDist μ₁ μ₂
      (hE.preimage (measurable_id.prodMk measurable_const))).trans (by simp))

/-- Product on the left with an independent probability measure $\gamma$ preserves normalized
total-variation distance: $d_{\mathrm{TV}}(\gamma \otimes \mu_1, \gamma \otimes \mu_2) =
d_{\mathrm{TV}}(\mu_1, \mu_2)$. -/
theorem probTvDist_prod_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (γ : Measure α) [IsProbabilityMeasure γ]
    (μ₁ μ₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    probTvDist (γ.prod μ₁) (γ.prod μ₂) = probTvDist μ₁ μ₂ := by
  rw [← probTvDist_map_eq_of_measurableEquiv (MeasurableEquiv.prodComm (α := α) (β := β)),
    show (γ.prod μ₁).map (MeasurableEquiv.prodComm (α := α) (β := β)) = μ₁.prod γ from
      Measure.prod_swap,
    show (γ.prod μ₂).map (MeasurableEquiv.prodComm (α := α) (β := β)) = μ₂.prod γ from
      Measure.prod_swap, probTvDist_prod_right]

/-- Subadditivity of normalized total-variation distance across finite product measures:
$d_{\mathrm{TV}}(\bigotimes_{k=1}^n P_k, \bigotimes_{k=1}^n Q_k) \le \sum_{k=1}^n
d_{\mathrm{TV}}(P_k, Q_k)$. -/
theorem probTvDist_pi_le {n : ℕ} {α : Fin n → Type*} [∀ k, MeasurableSpace (α k)]
    (P Q : ∀ k, Measure (α k)) [hP_prob : ∀ k, IsProbabilityMeasure (P k)]
    [hQ_prob : ∀ k, IsProbabilityMeasure (Q k)] :
    probTvDist (Measure.pi P) (Measure.pi Q) ≤ ∑ k : Fin n, probTvDist (P k) (Q k) := by
  induction n with
  | zero =>
    have heq : Measure.pi P = Measure.pi Q := by
      ext s _
      by_cases hz : (fun k : Fin 0 ↦ k.elim0) ∈ s
      · simp [eq_univ_of_forall fun x ↦ by convert hz]
      · simp [eq_empty_of_forall_notMem fun x hx ↦ hz (by convert hx)]
    simp [heq]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove α 0
    have hP_tail : ∀ k : Fin n, IsProbabilityMeasure (Fin.tail P k) := fun k ↦ hP_prob k.succ
    have hQ_tail : ∀ k : Fin n, IsProbabilityMeasure (Fin.tail Q k) := fun k ↦ hQ_prob k.succ
    have hP_eq : (Measure.pi P).map e = (P 0).prod (Measure.pi (Fin.tail P)) :=
      (measurePreserving_piFinSuccAbove P 0).map_eq
    have hQ_eq : (Measure.pi Q).map e = (Q 0).prod (Measure.pi (Fin.tail Q)) :=
      (measurePreserving_piFinSuccAbove Q 0).map_eq
    rw [← probTvDist_map_eq_of_measurableEquiv e, hP_eq, hQ_eq, Fin.sum_univ_succ]
    refine (probTvDist_triangle _ ((Q 0).prod (Measure.pi (Fin.tail P))) _).trans ?_
    rw [probTvDist_prod_right, probTvDist_prod_left]
    exact add_le_add le_rfl (ih (Fin.tail P) (Fin.tail Q))

private lemma measureReal_finiteMixtureMeasure {κ E : Type*} [Fintype κ] [MeasurableSpace E]
    (w : StdSimplex ℝ≥0 κ) (ν : κ → Measure E) [∀ i, IsProbabilityMeasure (ν i)] (A : Set E) :
    (TauCeti.Probability.finiteMixtureMeasure w ν).real A =
      ∑ i : κ, (w.weights i : ℝ) * (ν i).real A := by
  rw [measureReal_def, TauCeti.Probability.finiteMixtureMeasure_def, _root_.sum_apply,
    ENNReal.toReal_sum fun i _ ↦ by
      rw [_root_.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top (ν i) A)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, measureReal_def]

/-- **Single-component mixture replacement identity.** Replacing component $i_0$ of a finite
probability mixture $\sum_i w_i \nu_i$ by $\nu_{\mathrm{sub}}$ incurs normalized total-variation
distance $w_{i_0} d_{\mathrm{TV}}(\nu_{i_0}, \nu_{\mathrm{sub}})$. -/
theorem probTvDist_replaceMixtureComponent {κ E : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace E] (w : StdSimplex ℝ≥0 κ) (ν : κ → Measure E)
    [hν : ∀ i, IsProbabilityMeasure (ν i)] (i₀ : κ) (νSub : Measure E)
    [hSub : IsProbabilityMeasure νSub] :
    probTvDist (TauCeti.Probability.finiteMixtureMeasure w ν)
        (replaceMixtureComponent w ν i₀ νSub) =
      (w.weights i₀ : ℝ) * probTvDist (ν i₀) νSub := by
  have hupd : ∀ i, IsProbabilityMeasure (Function.update ν i₀ νSub i) := fun i ↦ by
    by_cases h : i = i₀
    · subst h; simpa using hSub
    · simpa [h] using hν i
  have hdiff (A : Set E) :
      |(TauCeti.Probability.finiteMixtureMeasure w ν).real A -
          (replaceMixtureComponent w ν i₀ νSub).real A| =
        (w.weights i₀ : ℝ) * |(ν i₀).real A - νSub.real A| := by
    rw [replaceMixtureComponent_def, measureReal_finiteMixtureMeasure w ν A,
      measureReal_finiteMixtureMeasure w (Function.update ν i₀ νSub) A, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [Function.update_of_ne hi])
        (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
    simp [← mul_sub, abs_mul, abs_of_nonneg (NNReal.coe_nonneg (w.weights i₀))]
  refine le_antisymm (probTvDist_le_of_forall_measurableSet _ _
    (mul_nonneg (NNReal.coe_nonneg _) (probTvDist_nonneg _ _)) fun A hA ↦ by
      rw [hdiff A]
      exact mul_le_mul_of_nonneg_left (abs_measureReal_sub_le_probTvDist _ _ hA)
        (NNReal.coe_nonneg _)) ?_
  rcases eq_or_lt_of_le (zero_le : 0 ≤ w.weights i₀) with hw0 | hw_pos
  · rw [← hw0, NNReal.coe_zero, zero_mul]; exact probTvDist_nonneg _ _
  · have hw_real : 0 < (w.weights i₀ : ℝ) := NNReal.coe_pos.mpr hw_pos
    rw [← le_inv_mul_iff₀ hw_real]
    refine probTvDist_le_of_forall_measurableSet _ _
      (mul_nonneg (inv_nonneg.mpr hw_real.le) (probTvDist_nonneg _ _)) fun A hA ↦ ?_
    have hle := abs_measureReal_sub_le_probTvDist
      (TauCeti.Probability.finiteMixtureMeasure w ν) (replaceMixtureComponent w ν i₀ νSub) hA
    rw [hdiff A] at hle
    exact (le_inv_mul_iff₀ hw_real).mpr hle

/-- Specialization of single-component replacement to multivariate Gaussian mixtures
$\sum_i w_i \mathcal{N}(\bar{m}_i, \mathcal{C}_i)$. -/
theorem probTvDist_replaceMultivariateGaussianMixtureComponent {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (w : StdSimplex ℝ≥0 κ)
    (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ) (i₀ : κ)
    (νSub : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure νSub] :
    probTvDist (TauCeti.Probability.multivariateGaussianMixtureMeasure w m S)
        (replaceMixtureComponent w (fun i ↦ multivariateGaussian (m i) (S i)) i₀ νSub) =
      (w.weights i₀ : ℝ) * probTvDist (multivariateGaussian (m i₀) (S i₀)) νSub := by
  rw [show TauCeti.Probability.multivariateGaussianMixtureMeasure w m S =
      TauCeti.Probability.finiteMixtureMeasure w (fun i ↦ multivariateGaussian (m i) (S i)) by
    rw [TauCeti.Probability.multivariateGaussianMixtureMeasure_def,
      TauCeti.Probability.finiteMixtureMeasure_def]]
  exact probTvDist_replaceMixtureComponent w _ i₀ νSub

/-- **Full-mixture recursive total-variation bound:**
$d_{\mathrm{TV}}(\sum_j w_j \nu_j, \sum_j w_j \nu_{\mathrm{mix},j}) \le
\sum_j w_j d_{\mathrm{TV}}(\nu_j, \nu_{\mathrm{mix},j})$. -/
theorem probTvDist_finiteMixtureMeasure_le {κ E : Type*} [Fintype κ] [MeasurableSpace E]
    (w : StdSimplex ℝ≥0 κ) (ν νMix : κ → Measure E)
    [∀ j, IsProbabilityMeasure (ν j)] [∀ j, IsProbabilityMeasure (νMix j)] :
    probTvDist (TauCeti.Probability.finiteMixtureMeasure w ν)
        (TauCeti.Probability.finiteMixtureMeasure w νMix) ≤
      ∑ j : κ, (w.weights j : ℝ) * probTvDist (ν j) (νMix j) := by
  refine probTvDist_le_of_forall_measurableSet _ _
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (probTvDist_nonneg _ _))
    fun A hA ↦ ?_
  rw [measureReal_finiteMixtureMeasure, measureReal_finiteMixtureMeasure, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (NNReal.coe_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_measureReal_sub_le_probTvDist _ _ hA) (NNReal.coe_nonneg _)

/-- Uniform-bound corollary for full-mixture approximation: if $d_{\mathrm{TV}}(\nu_j,
\nu_{\mathrm{mix},j}) \le B$ for all $j$, then $d_{\mathrm{TV}}(\sum_j w_j \nu_j,
\sum_j w_j \nu_{\mathrm{mix},j}) \le B$. -/
theorem probTvDist_finiteMixtureMeasure_le_of_forall_le {κ E : Type*} [Fintype κ]
    [MeasurableSpace E] (w : StdSimplex ℝ≥0 κ) (ν νMix : κ → Measure E)
    [∀ j, IsProbabilityMeasure (ν j)] [∀ j, IsProbabilityMeasure (νMix j)]
    {B : ℝ} (hB : ∀ j, probTvDist (ν j) (νMix j) ≤ B) :
    probTvDist (TauCeti.Probability.finiteMixtureMeasure w ν)
        (TauCeti.Probability.finiteMixtureMeasure w νMix) ≤ B := by
  have hw_sum : ∑ j : κ, (w.weights j : ℝ) = 1 := by exact_mod_cast w.total_of_fintype
  refine (probTvDist_finiteMixtureMeasure_le w ν νMix).trans
    ((Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hB j) (NNReal.coe_nonneg _)).trans ?_)
  rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Specialization of full-mixture total-variation subadditivity to multivariate Gaussian mixtures
whose components $\mathcal{N}(\bar{m}_j, \mathcal{C}_j)$ are approximated by $\nu_{\mathrm{mix},j}$.
-/
theorem probTvDist_multivariateGaussianMixture_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (w : StdSimplex ℝ≥0 κ) (m : κ → EuclideanSpace ℝ ι) (S : κ → Matrix ι ι ℝ)
    (νMix : κ → Measure (EuclideanSpace ℝ ι)) [∀ j, IsProbabilityMeasure (νMix j)] :
    probTvDist (TauCeti.Probability.multivariateGaussianMixtureMeasure w m S)
        (TauCeti.Probability.finiteMixtureMeasure w νMix) ≤
      ∑ j : κ, (w.weights j : ℝ) *
        probTvDist (multivariateGaussian (m j) (S j)) (νMix j) := by
  rw [show TauCeti.Probability.multivariateGaussianMixtureMeasure w m S =
      TauCeti.Probability.finiteMixtureMeasure w (fun j ↦ multivariateGaussian (m j) (S j)) by
    rw [TauCeti.Probability.multivariateGaussianMixtureMeasure_def,
      TauCeti.Probability.finiteMixtureMeasure_def]]
  exact probTvDist_finiteMixtureMeasure_le w _ νMix

end ProductAndMixtureTV

section OrthogonalGaussianPushforward

private lemma finset_sum_smul_prod {α β J : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype J] {c : J → ℝ≥0∞} (hc : ∀ j, c j ≠ ∞) (μ : J → Measure α)
    [hμ : ∀ j, IsProbabilityMeasure (μ j)] (γ : Measure β) [IsProbabilityMeasure γ] :
    (∑ j : J, c j • μ j).prod γ = ∑ j : J, c j • (μ j).prod γ := by
  have hfin : IsFiniteMeasure (∑ j : J, c j • μ j) := ⟨by
    rw [_root_.sum_apply]
    refine ENNReal.sum_lt_top.mpr fun j _ ↦ ?_
    rw [_root_.smul_apply, smul_eq_mul, @measure_univ _ _ _ (hμ j), mul_one]
    exact (hc j).lt_top⟩
  refine Measure.prod_eq (μ := ∑ j : J, c j • μ j) (ν := γ) fun s t _ _ ↦ ?_
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, Measure.prod_prod, Finset.sum_mul,
    mul_assoc]

private lemma finset_sum_smul_map {α β J : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype J] (c : J → ℝ≥0∞) (μ : J → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ j : J, c j • μ j).map f = ∑ j : J, c j • (μ j).map f := by
  ext B hB; simp only [Measure.map_apply hf hB, _root_.sum_apply, _root_.smul_apply]

private lemma pi_finiteMixtureMeasure_eq {rK : ℕ} {κ : Fin rK → Type*} [∀ k, Fintype (κ k)]
    (w : ∀ k : Fin rK, StdSimplex ℝ≥0 (κ k))
    (ν : ∀ k : Fin rK, κ k → Measure ℝ) [∀ k i, IsProbabilityMeasure (ν k i)] :
    Measure.pi (fun k ↦ TauCeti.Probability.finiteMixtureMeasure (w k) (ν k)) =
      ∑ idx : (∀ k : Fin rK, κ k),
        ((kleTensorWeights w).weights idx : ℝ≥0∞) • Measure.pi (fun k ↦ ν k (idx k)) := by
  have hcoe (idx : ∀ k : Fin rK, κ k) :
      ((∏ k : Fin rK, (w k).weights (idx k) : ℝ≥0) : ℝ≥0∞) =
        ∏ k : Fin rK, ((w k).weights (idx k) : ℝ≥0∞) := by push_cast; rfl
  refine Measure.pi_eq fun s _ ↦ ?_
  rw [_root_.sum_apply]
  simp_rw [_root_.smul_apply, smul_eq_mul, Measure.pi_pi, kleTensorWeights_apply, hcoe,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun k i ↦ ((w k).weights i : ℝ≥0∞) * ν k i (s k))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [TauCeti.Probability.finiteMixtureMeasure_def, _root_.sum_apply]; simp [_root_.smul_apply]

private lemma integral_pi_prod_complex {n : ℕ} (ν : Fin n → Measure ℝ)
    [hν : ∀ k, IsProbabilityMeasure (ν k)] (g : Fin n → ℝ → ℂ) :
    (∫ y : Fin n → ℝ, ∏ k : Fin n, g k (y k) ∂Measure.pi ν) =
      ∏ k : Fin n, ∫ s, g k s ∂ν k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have htail : ∀ k : Fin n, IsProbabilityMeasure (Fin.tail ν k) := fun k ↦ hν k.succ
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmap : ((ν 0).prod (Measure.pi (Fin.tail ν))).map e.symm = Measure.pi ν := by
      have h1 : (Measure.pi ν).map e = (ν 0).prod (Measure.pi (Fin.tail ν)) :=
        (measurePreserving_piFinSuccAbove ν 0).map_eq
      rw [← h1, Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
    rw [← hmap, integral_map_equiv]; dsimp only [e]
    simp_rw [Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
      Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [integral_prod_mul (fun s ↦ g 0 s) (fun y : Fin n → ℝ ↦ ∏ i : Fin n, g i.succ (y i)),
      ih (Fin.tail ν) (fun i ↦ g i.succ)]
    rfl

private lemma mem_orthogonal_span_range_sub_proj {ι : Type*} [Fintype ι] {rK : ℕ}
    {φ : Fin rK → EuclideanSpace ℝ ι} (hφ : Orthonormal ℝ φ) (z : EuclideanSpace ℝ ι) :
    z - ∑ k : Fin rK, ⟪φ k, z⟫ • φ k ∈ (Submodule.span ℝ (Set.range φ))ᗮ := by
  rw [Submodule.mem_orthogonal]; intro u hu
  refine Submodule.span_induction (p := fun u _ ↦ ⟪u, z - ∑ k : Fin rK, ⟪φ k, z⟫ • φ k⟫ = 0)
    ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [inner_smul_left, RCLike.conj_to_real, ha, mul_zero]) hu
  rintro _ ⟨k, rfl⟩
  rw [inner_sub_right, inner_sum]; simp_rw [inner_smul_right]
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hφ.2 hjk.symm])
    (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  simp [hφ.1 k]

private lemma mul_vecMulVec_aux {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (a b : ι → ℝ) :
    A * Matrix.vecMulVec a b = Matrix.vecMulVec (A *ᵥ a) b := by
  ext r s
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def orthoSqrtEquiv {rK : ℕ} (mBar : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {φ : Fin rK → EuclideanSpace ℝ ι} (hφ : Orthonormal ℝ φ) :
    ((Fin rK → ℝ) × ↥(Submodule.span ℝ (Set.range φ))ᗮ) ≃ᵐ EuclideanSpace ℝ ι :=
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ (Set.range φ)
  let hdet : (CFC.sqrt C).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (hC.isStrictlyPositive.isUnit_cfcSqrt C)).ne_zero
  let S_cle : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLE (CFC.sqrt C) hdet
  ({ toFun := fun p ↦ mBar + S_cle (∑ k : Fin rK, p.1 k • φ k + (p.2 : EuclideanSpace ℝ ι))
     invFun := fun x ↦
       let z := S_cle.symm (x - mBar)
       (fun k ↦ ⟪φ k, z⟫, ⟨z - ∑ k : Fin rK, ⟪φ k, z⟫ • φ k,
         mem_orthogonal_span_range_sub_proj hφ z⟩)
     left_inv := fun ⟨y, u⟩ ↦ by
       have hu_orth (k : Fin rK) : ⟪φ k, (u : EuclideanSpace ℝ ι)⟫ = 0 :=
         (K.mem_orthogonal u.1).mp u.2 (φ k) (Submodule.subset_span ⟨k, rfl⟩)
       have hcoord (k : Fin rK) :
           ⟪φ k, ∑ j : Fin rK, y j • φ j + (u : EuclideanSpace ℝ ι)⟫ = y k := by
         rw [inner_add_right, hu_orth k, add_zero, inner_sum]; simp_rw [inner_smul_right]
         rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hφ.2 hjk.symm])
           (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
         simp [hφ.1 k]
       dsimp only; rw [add_sub_cancel_left, S_cle.symm_apply_apply]
       refine Prod.ext (funext hcoord) (Subtype.ext ?_)
       dsimp only; simp_rw [hcoord]; exact add_sub_cancel_left _ _
     right_inv := fun x ↦ by dsimp only; rw [add_sub_cancel, S_cle.apply_symm_apply, add_sub_cancel]
     continuous_toFun := by fun_prop
     continuous_invFun :=
       Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) _) } :
    ((Fin rK → ℝ) × ↥Kᗮ) ≃ₜ EuclideanSpace ℝ ι).toMeasurableEquiv

private lemma dotProduct_sqrt_sandwich_mulVec {rK : ℕ} (C : Matrix ι ι ℝ)
    (φ : Fin rK → EuclideanSpace ℝ ι) (a : Fin rK → ℝ) (t : EuclideanSpace ℝ ι) :
    t.ofLp ⬝ᵥ (CFC.sqrt C *
        (1 + ∑ k : Fin rK, (a k - 1) • Matrix.vecMulVec (φ k).ofLp (φ k).ofLp) *
          CFC.sqrt C) *ᵥ t.ofLp =
      (‖Matrix.toEuclideanLin (CFC.sqrt C) t‖ ^ 2 -
        ∑ k : Fin rK, ⟪φ k, Matrix.toEuclideanLin (CFC.sqrt C) t⟫ ^ 2) +
        ∑ k : Fin rK, a k * ⟪φ k, Matrix.toEuclideanLin (CFC.sqrt C) t⟫ ^ 2 := by
  let Θ : Matrix ι ι ℝ := 1 + ∑ k : Fin rK, (a k - 1) • Matrix.vecMulVec (φ k).ofLp (φ k).ofLp
  let w : EuclideanSpace ℝ ι := Matrix.toEuclideanLin (CFC.sqrt C) t
  have h1 := Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin C Θ t
  simp only [Matrix.toEuclideanCLM_apply] at h1
  have hdot_eq (A : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
      z.ofLp ⬝ᵥ A *ᵥ z.ofLp = ⟪z, Matrix.toEuclideanLin A z⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  rw [hdot_eq (CFC.sqrt C * Θ * CFC.sqrt C) t, ← h1,
    show Matrix.toEuclideanLin (CFC.sqrt C) t = w from rfl, ← hdot_eq Θ w]
  have hw_self : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hw_phi (k : Fin rK) : (φ k).ofLp ⬝ᵥ w.ofLp = ⟪φ k, w⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hw_phi' (k : Fin rK) : w.ofLp ⬝ᵥ (φ k).ofLp = ⟪φ k, w⟫ := by rw [dotProduct_comm, hw_phi]
  simp only [Θ, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, dotProduct_add, dotProduct_sum, dotProduct_smul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, hw_self, hw_phi, hw_phi']
  have hsum_split : ∑ k : Fin rK, (a k - 1) * (⟪φ k, w⟫ * ⟪φ k, w⟫) =
      (∑ k : Fin rK, a k * ⟪φ k, w⟫ ^ 2) - ∑ k : Fin rK, ⟪φ k, w⟫ ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_split]; ring

private lemma posSemidef_sqrt_sandwich_orthonormal {rK : ℕ} (C : Matrix ι ι ℝ)
    {φ : Fin rK → EuclideanSpace ℝ ι} (hφ : Orthonormal ℝ φ) (σ : Fin rK → ℝ) :
    (CFC.sqrt C * (1 + ∑ k : Fin rK, ((σ k) ^ 2 - 1) • Matrix.vecMulVec (φ k).ofLp (φ k).ofLp) *
      CFC.sqrt C).PosSemidef := by
  let Θ : Matrix ι ι ℝ :=
    1 + ∑ k : Fin rK, ((σ k) ^ 2 - 1) • Matrix.vecMulVec (φ k).ofLp (φ k).ofLp
  have hΘ_herm : Θ.IsHermitian := by
    ext i j; simp [Θ, Matrix.one_apply, eq_comm, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_sqrt_mul_mul_sqrt C hΘ_herm) fun x ↦ ?_
  let y : EuclideanSpace ℝ ι := Matrix.toEuclideanLin (CFC.sqrt C) (WithLp.toLp 2 x)
  have hbessel : ∑ k : Fin rK, ⟪φ k, y⟫ ^ 2 ≤ ‖y‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using hφ.sum_inner_products_le (x := y)
  have hnn : 0 ≤ ∑ k : Fin rK, (σ k) ^ 2 * ⟪φ k, y⟫ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [star_trivial, show x = (WithLp.toLp 2 x).ofLp from rfl,
    dotProduct_sqrt_sandwich_mulVec C φ (fun k ↦ (σ k) ^ 2) (WithLp.toLp 2 x)]
  linarith

private lemma map_orthoSqrtEquiv_gaussian {rK : ℕ} (mBar : EuclideanSpace ℝ ι)
    {C : Matrix ι ι ℝ} (hC : C.PosDef) {φ : Fin rK → EuclideanSpace ℝ ι} (hφ : Orthonormal ℝ φ)
    (μ : Fin rK → ℝ) (v : Fin rK → ℝ≥0) :
    ((Measure.pi fun k : Fin rK ↦ gaussianReal (μ k) (v k)).prod
        (stdGaussian ↥(Submodule.span ℝ (Set.range φ))ᗮ)).map (orthoSqrtEquiv mBar hC hφ) =
      multivariateGaussian (mBar + ∑ k : Fin rK, μ k • Matrix.toEuclideanLin (CFC.sqrt C) (φ k))
        (CFC.sqrt C * (1 + ∑ k : Fin rK, ((v k : ℝ) - 1) •
          Matrix.vecMulVec (φ k).ofLp (φ k).ofLp) * CFC.sqrt C) := by
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ (Set.range φ)
  let P_pi := Measure.pi fun k : Fin rK ↦ gaussianReal (μ k) (v k)
  let F := orthoSqrtEquiv mBar hC hφ
  let mOut := mBar + ∑ k : Fin rK, μ k • Matrix.toEuclideanLin (CFC.sqrt C) (φ k)
  let COut := CFC.sqrt C *
    (1 + ∑ k : Fin rK, ((v k : ℝ) - 1) • Matrix.vecMulVec (φ k).ofLp (φ k).ofLp) * CFC.sqrt C
  have hCOut_psd : COut.PosSemidef := by
    have heq : (fun k : Fin rK ↦ (v k : ℝ)) = fun k ↦ (√(v k : ℝ)) ^ 2 :=
      funext fun k ↦ (Real.sq_sqrt (NNReal.coe_nonneg (v k))).symm
    simpa [COut, ← heq] using posSemidef_sqrt_sandwich_orthonormal C hφ (fun k ↦ √(v k : ℝ))
  have hmap_prob : IsProbabilityMeasure ((P_pi.prod (stdGaussian ↥Kᗮ)).map F) :=
    (Measure.isProbabilityMeasure_map_iff F.measurable.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map F.measurable.aemeasurable (by fun_prop),
    charFun_multivariateGaussian hCOut_psd]
  let w : EuclideanSpace ℝ ι := Matrix.toEuclideanLin (CFC.sqrt C) t
  let wPerp : ↥Kᗮ := ⟨w - ∑ k : Fin rK, ⟪φ k, w⟫ • φ k, mem_orthogonal_span_range_sub_proj hφ w⟩
  have hS_symm (a b : EuclideanSpace ℝ ι) :
      ⟪Matrix.toEuclideanLin (CFC.sqrt C) a, b⟫ = ⟪a, Matrix.toEuclideanLin (CFC.sqrt C) b⟫ := by
    have hherm := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg C)).isHermitian
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial]
    change b.ofLp ⬝ᵥ (CFC.sqrt C *ᵥ a.ofLp) = (CFC.sqrt C *ᵥ b.ofLp) ⬝ᵥ a.ofLp
    rw [dotProduct_comm, ← Matrix.vecMul_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hherm.eq, ← Matrix.dotProduct_mulVec,
      dotProduct_comm]
  have Dinner (p : (Fin rK → ℝ) × ↥Kᗮ) :
      ⟪F p, t⟫ = ⟪mBar, t⟫ + (∑ k : Fin rK, p.1 k * ⟪φ k, w⟫) + ⟪p.2, wPerp⟫ := by
    have hFp : F p = mBar + Matrix.toEuclideanLin (CFC.sqrt C)
        (∑ k : Fin rK, p.1 k • φ k + (p.2 : EuclideanSpace ℝ ι)) := by
      dsimp [F, orthoSqrtEquiv]; rw [Matrix.toEuclideanCLE_apply]
    have hu_orth : ⟪(p.2 : EuclideanSpace ℝ ι), ∑ k : Fin rK, ⟪φ k, w⟫ • φ k⟫ = 0 := by
      rw [inner_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [inner_smul_right, real_inner_comm (φ k),
        (K.mem_orthogonal p.2.1).mp p.2.2 (φ k) (Submodule.subset_span ⟨k, rfl⟩), mul_zero]
    have hu_vp : ⟪(p.2 : EuclideanSpace ℝ ι), w⟫ = ⟪p.2, wPerp⟫ := by
      change ⟪(p.2 : EuclideanSpace ℝ ι), w⟫ =
        ⟪(p.2 : EuclideanSpace ℝ ι), w - ∑ k : Fin rK, ⟪φ k, w⟫ • φ k⟫
      rw [inner_sub_right, hu_orth, sub_zero]
    rw [hFp, inner_add_left, hS_symm, inner_add_left, sum_inner, hu_vp]
    simp_rw [inner_smul_left, RCLike.conj_to_real]; rw [← add_assoc]
  have hfactor (p : (Fin rK → ℝ) × ↥Kᗮ) : cexp (↑⟪F p, t⟫ * I) =
      (cexp (↑⟪mBar, t⟫ * I) * ∏ k : Fin rK, cexp (↑(⟪φ k, w⟫ * p.1 k) * I)) *
        cexp (↑⟪p.2, wPerp⟫ * I) := by
    rw [Dinner p, ofReal_add, ofReal_add, add_mul, add_mul, Complex.exp_add, Complex.exp_add,
      ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    congr 2; exact Finset.prod_congr rfl fun k _ ↦ by rw [mul_comm (p.1 k)]
  simp_rw [hfactor]
  rw [integral_prod_mul (μ := P_pi) (ν := stdGaussian ↥Kᗮ)
      (fun y : Fin rK → ℝ ↦ cexp (↑⟪mBar, t⟫ * I) * ∏ k : Fin rK, cexp (↑(⟪φ k, w⟫ * y k) * I))
      (fun u : ↥Kᗮ ↦ cexp (↑⟪u, wPerp⟫ * I)), integral_const_mul]
  have hpi_int : (∫ y : Fin rK → ℝ, ∏ k : Fin rK, cexp (↑(⟪φ k, w⟫ * y k) * I) ∂P_pi) =
      ∏ k : Fin rK, charFun (gaussianReal (μ k) (v k)) ⟪φ k, w⟫ := by
    rw [integral_pi_prod_complex (fun k ↦ gaussianReal (μ k) (v k))
      (fun k s ↦ cexp (↑(⟪φ k, w⟫ * s) * I))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [charFun_apply_real]; simp_rw [ofReal_mul]
  have hstd_int : (∫ u : ↥Kᗮ, cexp (↑⟪u, wPerp⟫ * I) ∂stdGaussian ↥Kᗮ) =
      cexp (- ↑(‖wPerp‖ ^ 2) / 2) := by
    rw [← charFun_apply, charFun_stdGaussian]; push_cast; rfl
  have hwPerp_sq : ‖wPerp‖ ^ 2 = ‖w‖ ^ 2 - ∑ k : Fin rK, ⟪φ k, w⟫ ^ 2 := by
    change ‖w - ∑ k : Fin rK, ⟪φ k, w⟫ • φ k‖ ^ 2 = ‖w‖ ^ 2 - ∑ k : Fin rK, ⟪φ k, w⟫ ^ 2
    have horth : ⟪∑ k : Fin rK, ⟪φ k, w⟫ • φ k, w - ∑ k : Fin rK, ⟪φ k, w⟫ • φ k⟫ = 0 :=
      (K.mem_orthogonal wPerp.1).mp wPerp.2 _
        (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
    have hP_sq : ‖∑ k : Fin rK, ⟪φ k, w⟫ • φ k‖ ^ 2 = ∑ k : Fin rK, ⟪φ k, w⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, inner_sum]; simp_rw [inner_smul_right]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hφ.2 hjk.symm])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim), real_inner_self_eq_norm_sq, hφ.1 k]; ring
    have hpyth := @norm_add_sq_real (EuclideanSpace ℝ ι) _ _
      (∑ k : Fin rK, ⟪φ k, w⟫ • φ k) (w - ∑ k : Fin rK, ⟪φ k, w⟫ • φ k)
    rw [add_sub_cancel, horth, hP_sq] at hpyth; linarith
  have hmOut_inner : ⟪t, mOut⟫ = ⟪mBar, t⟫ + ∑ k : Fin rK, ⟪φ k, w⟫ * μ k := by
    rw [real_inner_comm mOut t, inner_add_left, sum_inner]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, hS_symm, mul_comm]
  rw [hpi_int, hstd_int, hwPerp_sq]; simp_rw [charFun_gaussianReal]
  rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add, hmOut_inner,
    dotProduct_sqrt_sandwich_mulVec C φ (fun k ↦ (v k : ℝ)) t]
  congr 1; push_cast; dsimp only [w]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]; ring

private lemma probTvDist_orthoSqrtEquiv_mixture_eq {rK : ℕ} {κ : Fin rK → Type*}
    [∀ k, Fintype (κ k)] (mBar : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {φ : Fin rK → EuclideanSpace ℝ ι} (hφ : Orthonormal ℝ φ)
    (w : ∀ k : Fin rK, StdSimplex ℝ≥0 (κ k)) (μ σ : ∀ k : Fin rK, κ k → ℝ) :
    probTvDist (multivariateGaussian mBar C)
        (TauCeti.Probability.multivariateGaussianMixtureMeasure (kleTensorWeights w)
          (fun idx ↦ mBar + ∑ k : Fin rK, μ k (idx k) • Matrix.toEuclideanLin (CFC.sqrt C) (φ k))
          (fun idx ↦ CFC.sqrt C * (1 + ∑ k : Fin rK, (((σ k (idx k)) ^ 2 - 1) •
            Matrix.vecMulVec (φ k).ofLp (φ k).ofLp)) * CFC.sqrt C)) =
      probTvDist (Measure.pi fun _ : Fin rK ↦ gaussianReal 0 1) (Measure.pi fun k : Fin rK ↦
        TauCeti.Probability.gaussianMixtureMeasure (w k) (μ k)
          (fun i ↦ ⟨(σ k i) ^ 2, sq_nonneg _⟩)) := by
  let v : ∀ k : Fin rK, κ k → ℝ≥0 := fun k i ↦ ⟨(σ k i) ^ 2, sq_nonneg _⟩
  let F := orthoSqrtEquiv mBar hC hφ
  let K_perp := ↥(Submodule.span ℝ (Set.range φ))ᗮ
  have hQ : ∀ k : Fin rK, IsProbabilityMeasure
      (TauCeti.Probability.gaussianMixtureMeasure (w k) (μ k) (v k)) :=
    fun k ↦ isProbabilityMeasure_gaussianMixture (w k) (μ k) (v k)
  have hmap_ref : ((Measure.pi fun _ : Fin rK ↦ gaussianReal 0 1).prod
      (stdGaussian K_perp)).map F = multivariateGaussian mBar C := by
    simpa [F, K_perp, CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg] using
      map_orthoSqrtEquiv_gaussian mBar hC hφ (fun _ ↦ 0) (fun _ ↦ 1)
  have hmap_mix : ((Measure.pi fun k : Fin rK ↦
        TauCeti.Probability.gaussianMixtureMeasure (w k) (μ k) (v k)).prod
      (stdGaussian K_perp)).map F =
    TauCeti.Probability.multivariateGaussianMixtureMeasure (kleTensorWeights w)
      (fun idx ↦ mBar + ∑ k : Fin rK, μ k (idx k) • Matrix.toEuclideanLin (CFC.sqrt C) (φ k))
      (fun idx ↦ CFC.sqrt C * (1 + ∑ k : Fin rK, (((σ k (idx k)) ^ 2 - 1) •
        Matrix.vecMulVec (φ k).ofLp (φ k).ofLp)) * CFC.sqrt C) := by
    have hgmm : (fun k : Fin rK ↦ TauCeti.Probability.gaussianMixtureMeasure (w k) (μ k) (v k)) =
        fun k : Fin rK ↦ TauCeti.Probability.finiteMixtureMeasure (w k)
          (fun i ↦ gaussianReal (μ k i) (v k i)) := by
      ext k : 1
      rw [TauCeti.Probability.gaussianMixtureMeasure_def,
        TauCeti.Probability.finiteMixtureMeasure_def]
    rw [hgmm, pi_finiteMixtureMeasure_eq, finset_sum_smul_prod (fun _ ↦ ENNReal.coe_ne_top),
      finset_sum_smul_map _ _ F.measurable,
      TauCeti.Probability.multivariateGaussianMixtureMeasure_def]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hv (k : Fin rK) : (v k (idx k) : ℝ) = (σ k (idx k)) ^ 2 := rfl
    simpa [F, K_perp, hv] using congrArg (((kleTensorWeights w).weights idx : ℝ≥0∞) • ·)
      (map_orthoSqrtEquiv_gaussian mBar hC hφ (fun k ↦ μ k (idx k)) (fun k ↦ v k (idx k)))
  change probTvDist _ _ = probTvDist (Measure.pi fun _ : Fin rK ↦ gaussianReal 0 1)
    (Measure.pi fun k : Fin rK ↦ TauCeti.Probability.gaussianMixtureMeasure (w k) (μ k) (v k))
  rw [← hmap_ref, ← hmap_mix, probTvDist_map_eq_of_measurableEquiv F, probTvDist_prod_right]

end OrthogonalGaussianPushforward

section SingleAndMultiDirectionTV

private lemma probTvDist_pi_fin_one (Q : Fin 1 → Measure ℝ) :
    probTvDist (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) (Measure.pi Q) =
      probTvDist (gaussianReal 0 1) (Q 0) := by
  rw [← probTvDist_map_eq_of_measurableEquiv (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)),
    (measurePreserving_piUnique (fun _ : Fin 1 ↦ gaussianReal 0 1)).map_eq,
    (measurePreserving_piUnique Q).map_eq]
  rfl

/-- **Dimension-independent total-variation identity** for a single-direction multivariate Gaussian
mixture along unit white-noise direction $\|\varphi\| = 1$:
$d_{\mathrm{TV}}(\mathcal{N}(\bar{m}, \mathcal{C}), \nu_{\mathrm{mix}}) =
d_{\mathrm{TV}}(\mathcal{N}(0, 1), \nu_{0,\mathrm{mix}})$, independent of the ambient dimension,
mean $\bar{m}$, covariance $\mathcal{C}$, and direction $\varphi$. -/
theorem probTvDist_dirDecompMixturePhi_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (mBar : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {φ : EuclideanSpace ℝ ι} (hφ : ‖φ‖ = 1) (w : StdSimplex ℝ≥0 κ) (μ σ : κ → ℝ) :
    probTvDist (multivariateGaussian mBar C) (dirDecompMixturePhi mBar C φ w μ σ) =
      probTvDist (gaussianReal 0 1)
        (TauCeti.Probability.gaussianMixtureMeasure w μ
          (fun i ↦ ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩)) := by
  let v : κ → ℝ≥0 := fun i ↦ ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩
  have hv_prob : ∀ _ : Fin 1, IsProbabilityMeasure
      (TauCeti.Probability.gaussianMixtureMeasure w μ v) :=
    fun _ ↦ isProbabilityMeasure_gaussianMixture w μ v
  have hφ_orth : Orthonormal ℝ (fun _ : Fin 1 ↦ φ) :=
    ⟨fun _ ↦ hφ, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  have hmix_eq : dirDecompMixturePhi mBar C φ w μ σ =
      TauCeti.Probability.multivariateGaussianMixtureMeasure (kleTensorWeights (fun _ : Fin 1 ↦ w))
        (fun idx ↦ mBar + ∑ k : Fin 1, μ (idx k) • Matrix.toEuclideanLin (CFC.sqrt C) φ)
        (fun idx ↦ CFC.sqrt C * (1 + ∑ k : Fin 1, (((σ (idx k)) ^ 2 - 1) •
          Matrix.vecMulVec φ.ofLp φ.ofLp)) * CFC.sqrt C) := by
    rw [dirDecompMixturePhi_def, TauCeti.Probability.multivariateGaussianMixtureMeasure_def,
      TauCeti.Probability.multivariateGaussianMixtureMeasure_def,
      ← (Equiv.piUnique (fun _ : Fin 1 ↦ κ)).symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Equiv.piUnique_symm_apply, kleTensorWeights_apply, dirDecompMeanPhi_apply,
      dirDecompCovPhi_apply]
  rw [hmix_eq, probTvDist_orthoSqrtEquiv_mixture_eq mBar hC hφ_orth (fun _ ↦ w)
      (fun _ ↦ μ) (fun _ ↦ σ)]
  exact probTvDist_pi_fin_one (fun _ ↦ TauCeti.Probability.gaussianMixtureMeasure w μ v)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_sqrt_of_eigenvector {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {φ : EuclideanSpace ℝ ι} {lam : ℝ} (hlam : 0 < lam)
    (heig : Matrix.toEuclideanLin C φ = lam • φ) :
    Matrix.toEuclideanLin (CFC.sqrt C) φ = √lam • φ := by
  let S := CFC.sqrt C
  let u : ι → ℝ := (S - √lam • (1 : Matrix ι ι ℝ)) *ᵥ φ.ofLp
  have hvec : C *ᵥ φ.ofLp = lam • φ.ofLp := congrArg WithLp.ofLp heig
  have hprod : (S + √lam • (1 : Matrix ι ι ℝ)) *ᵥ u = 0 := by
    have hmul : (S + √lam • (1 : Matrix ι ι ℝ)) * (S - √lam • (1 : Matrix ι ι ℝ)) =
        C - lam • (1 : Matrix ι ι ℝ) := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        smul_smul, Real.mul_self_sqrt hlam.le, CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg]
      ext i j; simp
    rw [show u = (S - √lam • (1 : Matrix ι ι ℝ)) *ᵥ φ.ofLp from rfl, Matrix.mulVec_mulVec, hmul,
      Matrix.sub_mulVec, hvec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have hdot : u ⬝ᵥ (S *ᵥ u) + √lam * (u ⬝ᵥ u) = 0 := by
    have h0 : u ⬝ᵥ ((S + √lam • (1 : Matrix ι ι ℝ)) *ᵥ u) = 0 := by rw [hprod, dotProduct_zero]
    rwa [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul] at h0
  have hpsd : 0 ≤ u ⬝ᵥ (S *ᵥ u) := by
    simpa using (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg C)).dotProduct_mulVec_nonneg u
  have hu_nn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
  have hu_zero : u = 0 := dotProduct_self_eq_zero.mp (by nlinarith [Real.sqrt_pos.mpr hlam])
  rw [show u = (S - √lam • (1 : Matrix ι ι ℝ)) *ᵥ φ.ofLp from rfl, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu_zero
  exact WithLp.ofLp_injective 2 hu_zero

/-- Exact reduction of the total-variation distance between $\mathcal{N}(\bar{m}, \mathcal{C})$
and its $r_K$-mode Karhunen–Loève tensor-product mixture `kleTensorMixture` to the
total-variation distance between $\mathcal{N}(0, 1)^{\otimes r_K}$ and
$\bigotimes_{k=1}^{r_K} \nu_{0,\mathrm{mix}}^{(k)}$. -/
theorem probTvDist_kleTensorMixture_eq_pi {rK : ℕ} {κ : Fin rK → Type*} [∀ k, Fintype (κ k)]
    (mBar : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosDef) {lam : Fin rK → ℝ}
    (hlam : ∀ k, 0 < lam k) {φ : Fin rK → EuclideanSpace ℝ ι} (hφ : Orthonormal ℝ φ)
    (heig : ∀ k, Matrix.toEuclideanLin C (φ k) = lam k • φ k)
    (w : ∀ k : Fin rK, StdSimplex ℝ≥0 (κ k)) (μ σ : ∀ k : Fin rK, κ k → ℝ) :
    probTvDist (multivariateGaussian mBar C) (kleTensorMixture mBar C lam φ w μ σ) =
      probTvDist (Measure.pi fun _ : Fin rK ↦ gaussianReal 0 1) (Measure.pi fun k : Fin rK ↦
        TauCeti.Probability.gaussianMixtureMeasure (w k) (μ k)
          (fun i ↦ ⟨(σ k i) ^ 2, sq_nonneg _⟩)) := by
  have hSφ (k : Fin rK) : Matrix.toEuclideanLin (CFC.sqrt C) (φ k) = √(lam k) • φ k :=
    toEuclideanLin_sqrt_of_eigenvector hC (hlam k) (heig k)
  have hm_eq : kleTensorMean mBar lam φ μ = fun idx ↦
      mBar + ∑ k : Fin rK, μ k (idx k) • Matrix.toEuclideanLin (CFC.sqrt C) (φ k) := by
    ext idx : 1; rw [kleTensorMean_apply]; simp_rw [hSφ, smul_smul]
  have hc_eq : kleTensorCov C lam φ σ = fun idx ↦ CFC.sqrt C *
      (1 + ∑ k : Fin rK, (((σ k (idx k)) ^ 2 - 1) • Matrix.vecMulVec (φ k).ofLp (φ k).ofLp)) *
        CFC.sqrt C := by
    have htr : (CFC.sqrt C)ᵀ = CFC.sqrt C := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg C)).isHermitian.eq
    ext idx : 1
    rw [kleTensorCov_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg, Matrix.mul_sum, Matrix.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hvec : CFC.sqrt C *ᵥ (φ k).ofLp = √(lam k) • (φ k).ofLp := congrArg WithLp.ofLp (hSφ k)
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec_aux, Matrix.vecMulVec_mul,
      show (φ k).ofLp ᵥ* CFC.sqrt C = CFC.sqrt C *ᵥ (φ k).ofLp by
        rw [← Matrix.mulVec_transpose, htr],
      hvec, Matrix.vecMulVec_smul, Matrix.smul_vecMulVec, smul_smul, smul_smul,
      mul_assoc (((σ k (idx k)) ^ 2 - 1)), Real.mul_self_sqrt (hlam k).le]
  rw [kleTensorMixture_def, hm_eq, hc_eq]
  exact probTvDist_orthoSqrtEquiv_mixture_eq mBar hC hφ w μ σ

/-- **Multi-direction Karhunen–Loève tensor-product mixture total-variation bound:**
$d_{\mathrm{TV}}(\mathcal{N}(\bar{m}, \mathcal{C}), \nu_{\mathrm{mix}}) \le
\sum_{k=1}^{r_K} d_{\mathrm{TV}}(\mathcal{N}(0,1), \nu_{0,\mathrm{mix}}^{(k)})$. -/
theorem probTvDist_kleTensorMixture_le {rK : ℕ} {κ : Fin rK → Type*} [∀ k, Fintype (κ k)]
    (mBar : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosDef) {lam : Fin rK → ℝ}
    (hlam : ∀ k, 0 < lam k) {φ : Fin rK → EuclideanSpace ℝ ι} (hφ : Orthonormal ℝ φ)
    (heig : ∀ k, Matrix.toEuclideanLin C (φ k) = lam k • φ k)
    (w : ∀ k : Fin rK, StdSimplex ℝ≥0 (κ k)) (μ σ : ∀ k : Fin rK, κ k → ℝ) :
    probTvDist (multivariateGaussian mBar C) (kleTensorMixture mBar C lam φ w μ σ) ≤
      ∑ k : Fin rK, probTvDist (gaussianReal 0 1)
        (TauCeti.Probability.gaussianMixtureMeasure (w k) (μ k)
          (fun i ↦ ⟨(σ k i) ^ 2, sq_nonneg _⟩)) := by
  let v : ∀ k : Fin rK, κ k → ℝ≥0 := fun k i ↦ ⟨(σ k i) ^ 2, sq_nonneg _⟩
  have hQ : ∀ k : Fin rK, IsProbabilityMeasure
      (TauCeti.Probability.gaussianMixtureMeasure (w k) (μ k) (v k)) :=
    fun k ↦ isProbabilityMeasure_gaussianMixture (w k) (μ k) (v k)
  rw [probTvDist_kleTensorMixture_eq_pi mBar hC hlam hφ heig w μ σ]
  exact probTvDist_pi_le (fun _ ↦ gaussianReal 0 1)
    (fun k ↦ TauCeti.Probability.gaussianMixtureMeasure (w k) (μ k) (v k))

/-- **Single-mode (`rK = 1`) equality** for the Karhunen–Loève tensor-product mixture:
$d_{\mathrm{TV}}(\mathcal{N}(\bar{m}, \mathcal{C}), \nu_{\mathrm{mix}}) =
\sum_{k : \mathrm{Fin}\,1} d_{\mathrm{TV}}(\mathcal{N}(0,1), \nu_{0,\mathrm{mix}}^{(k)})$. -/
theorem probTvDist_kleTensorMixture_fin_one {κ : Fin 1 → Type*} [∀ k, Fintype (κ k)]
    (mBar : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosDef) {lam : Fin 1 → ℝ}
    (hlam : ∀ k, 0 < lam k) {φ : Fin 1 → EuclideanSpace ℝ ι} (hφ : Orthonormal ℝ φ)
    (heig : ∀ k, Matrix.toEuclideanLin C (φ k) = lam k • φ k)
    (w : ∀ k : Fin 1, StdSimplex ℝ≥0 (κ k)) (μ σ : ∀ k : Fin 1, κ k → ℝ) :
    probTvDist (multivariateGaussian mBar C) (kleTensorMixture mBar C lam φ w μ σ) =
      ∑ k : Fin 1, probTvDist (gaussianReal 0 1)
        (TauCeti.Probability.gaussianMixtureMeasure (w k) (μ k)
          (fun i ↦ ⟨(σ k i) ^ 2, sq_nonneg _⟩)) := by
  let v : ∀ k : Fin 1, κ k → ℝ≥0 := fun k i ↦ ⟨(σ k i) ^ 2, sq_nonneg _⟩
  have hQ : ∀ k : Fin 1, IsProbabilityMeasure
      (TauCeti.Probability.gaussianMixtureMeasure (w k) (μ k) (v k)) :=
    fun k ↦ isProbabilityMeasure_gaussianMixture (w k) (μ k) (v k)
  rw [probTvDist_kleTensorMixture_eq_pi mBar hC hlam hφ heig w μ σ, Fin.sum_univ_one]
  exact probTvDist_pi_fin_one (fun k ↦ TauCeti.Probability.gaussianMixtureMeasure (w k) (μ k) (v k))

private lemma measureReal_sq_sub_ge_le (m : ℝ) (v : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    (gaussianReal m v).real {x : ℝ | c ≤ (x - m) ^ 2} ≤ (v : ℝ) / c := by
  have hvar := variance_id_gaussianReal (μ := m) (v := v)
  rw [variance_eq_integral aemeasurable_id] at hvar
  have hint_eq : ∫ x, (x - m) ^ 2 ∂gaussianReal m v = (v : ℝ) := by
    simpa [id_eq, integral_id_gaussianReal] using hvar
  have hint_f : Integrable (fun x : ℝ ↦ (x - m) ^ 2) (gaussianReal m v) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      ((memLp_id_gaussianReal 2).sub (memLp_const m)).integrable_norm_pow (by norm_num)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal m v)
    (f := fun x : ℝ ↦ (x - m) ^ 2) (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_f c
  rw [hint_eq, mul_comm] at hmarkov; exact (le_div_iff₀ hc).mpr hmarkov

/-- **Counterexample to literal equality for $r_K = 2$ in the multi-direction KLE error formula.**
On $\mathbb{R}^2$ with standard Gaussian $\mathcal{N}(0, I_2)$, orthonormal KLE basis
$(e_1, e_2)$ with eigenvalues $\lambda_1 = \lambda_2 = 1$, and symmetric two-component 1D mixtures
with uniform standard deviation $\sigma = 2^{-1/2}$ ($N = 2, p = 1/2 \in (0, 1)$),
$d_{\mathrm{TV}}(\nu, \nu_{\mathrm{mix}}) \le 1 <
\sum_{k=1}^2 d_{\mathrm{TV}}(\mathcal{N}(0,1), \nu_{0,\mathrm{mix}}^{(k)})$. -/
theorem exists_counterexample_kleTensorMixture_tv_eq :
    ∃ (mBar : EuclideanSpace ℝ (Fin 2)) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (lam : Fin 2 → ℝ) (φ : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (w : ∀ _ : Fin 2, StdSimplex ℝ≥0 (Fin 2)) (μ σ : ∀ _ : Fin 2, Fin 2 → ℝ),
      C.PosDef ∧ (∀ k, 0 < lam k) ∧ Orthonormal ℝ φ ∧
      (∀ k, Matrix.toEuclideanLin C (φ k) = lam k • φ k) ∧
      (∀ k i, σ k i = (2 : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      probTvDist (multivariateGaussian mBar C) (kleTensorMixture mBar C lam φ w μ σ) <
        ∑ k : Fin 2, probTvDist (gaussianReal 0 1)
          (TauCeti.Probability.gaussianMixtureMeasure (w k) (μ k)
            (fun i ↦ ⟨(σ k i) ^ 2, sq_nonneg _⟩)) := by
  let mBar : EuclideanSpace ℝ (Fin 2) := 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let lam : Fin 2 → ℝ := fun _ ↦ 1
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦ (EuclideanSpace.basisFun (Fin 2) ℝ) k
  let w₀ : StdSimplex ℝ≥0 (Fin 2) :=
    { weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (1 / 2 : ℝ≥0)
      nonneg := fun _ ↦ zero_le
      total := by rw [Finsupp.equivFunOnFinite_symm_sum, Fin.sum_univ_two]; norm_num }
  let μ₀ : Fin 2 → ℝ := ![-10, 10]
  let s₀ : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  let v₀ : ℝ≥0 := ⟨s₀ ^ 2, sq_nonneg _⟩
  have hv₀ : (v₀ : ℝ) = 1 / 2 := by
    change ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  let mix₁ : Measure ℝ := TauCeti.Probability.gaussianMixtureMeasure w₀ μ₀ (fun _ ↦ v₀)
  have hmix_prob : IsProbabilityMeasure mix₁ :=
    isProbabilityMeasure_gaussianMixture w₀ μ₀ (fun _ ↦ v₀)
  have hgt_half : (1 / 2 : ℝ) < probTvDist (gaussianReal 0 1) mix₁ := by
    let A : Set ℝ := Set.Icc (-3 : ℝ) 3
    have hA_meas : MeasurableSet A := measurableSet_Icc
    have hstd_compl : (gaussianReal 0 1).real Aᶜ ≤ 1 / 9 := by
      have hsub : Aᶜ ⊆ {x : ℝ | (9 : ℝ) ≤ x ^ 2} := fun x hx ↦ by
        simp only [A, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
        change (9 : ℝ) ≤ x ^ 2; rcases hx with hlt | hgt <;> nlinarith
      have h9 := measureReal_sq_sub_ge_le 0 1 (by norm_num : (0 : ℝ) < 9)
      norm_num at h9; linarith [measureReal_mono hsub (μ := gaussianReal 0 1)]
    have hstd_A : 8 / 9 ≤ (gaussianReal 0 1).real A := by
      have hprob : (gaussianReal 0 1).real A + (gaussianReal 0 1).real Aᶜ = 1 := by
        rw [← measureReal_union disjoint_compl_right hA_meas.compl, Set.union_compl_self,
          probReal_univ]
      linarith
    have hcomp_A (m : ℝ) (hm : m = -10 ∨ m = 10) : (gaussianReal m v₀).real A ≤ 1 / 98 := by
      have hsub : A ⊆ {x : ℝ | (49 : ℝ) ≤ (x - m) ^ 2} := fun x hx ↦ by
        simp only [A, Set.mem_Icc] at hx
        change (49 : ℝ) ≤ (x - m) ^ 2; rcases hm with rfl | rfl <;> nlinarith [hx.1, hx.2]
      have h49 := measureReal_sq_sub_ge_le m v₀ (by norm_num : (0 : ℝ) < 49)
      rw [hv₀] at h49; linarith [measureReal_mono hsub (μ := gaussianReal m v₀)]
    have hmix_A : mix₁.real A ≤ 1 / 98 := by
      rw [show mix₁ = TauCeti.Probability.finiteMixtureMeasure w₀
            (fun i ↦ gaussianReal (μ₀ i) v₀) by
          dsimp only [mix₁]
          rw [TauCeti.Probability.gaussianMixtureMeasure_def,
            TauCeti.Probability.finiteMixtureMeasure_def],
        measureReal_finiteMixtureMeasure, Fin.sum_univ_two]
      have hw0 : (w₀.weights 0 : ℝ) = 1 / 2 := by simp [w₀]
      have hw1 : (w₀.weights 1 : ℝ) = 1 / 2 := by simp [w₀]
      rw [hw0, hw1]; linarith [hcomp_A (μ₀ 0) (Or.inl rfl), hcomp_A (μ₀ 1) (Or.inr rfl)]
    linarith [abs_measureReal_sub_le_probTvDist (gaussianReal 0 1) mix₁ hA_meas,
      le_abs_self ((gaussianReal 0 1).real A - mix₁.real A)]
  refine ⟨mBar, C, lam, φ, fun _ ↦ w₀, fun _ ↦ μ₀, fun _ _ ↦ s₀, Matrix.PosDef.one,
    fun _ ↦ one_pos, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal,
    fun k ↦ by simp [C, lam, Matrix.toEuclideanLin], fun _ _ ↦ rfl, ?_⟩
  have hle_one : probTvDist (multivariateGaussian mBar C)
      (kleTensorMixture mBar C lam φ (fun _ ↦ w₀) (fun _ ↦ μ₀) (fun _ _ ↦ s₀)) ≤ 1 :=
    probTvDist_le_one _ _
  rw [Fin.sum_univ_two]
  change _ < probTvDist (gaussianReal 0 1) mix₁ + probTvDist (gaussianReal 0 1) mix₁
  linarith

end SingleAndMultiDirectionTV

end Papers.arxiv_2408_06615
