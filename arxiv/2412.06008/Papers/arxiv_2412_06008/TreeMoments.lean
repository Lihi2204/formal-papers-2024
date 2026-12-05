module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Bárány, Michał Rams, "Smoothness of
   random self-similar measures on the line and the existence of interior points",
   arXiv:2412.06008, https://arxiv.org/abs/2412.06008. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06008.RandomIFS

import PaperLib.Analysis.Bochner.PlancherelDensity

/-!
# Tree Fourier Moments and Almost-Sure $L^2$ Densities (`arXiv:2412.06008`, §2–§3)

Fourier-analytic moment bounds on the i.i.d. perturbation tree, almost-sure $L^2$ absolute
continuity of $\nu_{\underline{\Theta}}$, and the master $p$-point weighted Fourier moment
integrability theorem for Balázs Bárány and Michał Rams, *Smoothness of random self-similar
measures on the line and the existence of interior points*
(`internalpoints_revision_M.tex`, ll. 329–333 and 504–584).

## Main declarations

- `Papers.arxiv_2412_06008.norm_integral_exp_sum_randomCodingMap_le_prod`,
  `Papers.arxiv_2412_06008.norm_integral_prod_charFun_randomProjMeasure_le`.
- `Papers.arxiv_2412_06008.splitDepth`, `Papers.arxiv_2412_06008.splitWord`,
  `Papers.arxiv_2412_06008.splitCluster`, `Papers.arxiv_2412_06008.splitWord_injective`,
  `Papers.arxiv_2412_06008.lintegral_prod_splitWord_rpow_neg_lt_top`.
- `Papers.arxiv_2412_06008.ae_boundedTreeMeasure_absolutelyContinuous_and_memLp_rnDeriv_two`,
  `Papers.arxiv_2412_06008.ae_treePerturbMeasure_absolutelyContinuous_and_memLp_rnDeriv_two`,
  `Papers.arxiv_2412_06008.ae_treePerturbMeasure_absolutelyContinuous_and_memLp_rnDeriv_two_of_le`.
- `Papers.arxiv_2412_06008.lintegral_comp_upperTriangular_fin`,
  `Papers.arxiv_2412_06008.integrable_prod_rpow_mul_norm_integral_prod_charFun_randomProjMeasure`.
- `Papers.arxiv_2412_06008.ae_treePerturbMeasure_threeBranch_uniformSumLaw_two`,
  `Papers.arxiv_2412_06008.integrable_threeBranch_uniformSumLaw_two`,
  `Papers.arxiv_2412_06008.ae_not_absolutelyContinuous_randomProjMeasure_dirac_sym`,
  `Papers.arxiv_2412_06008.ae_not_absolutelyContinuous_threeBranch_dirac_perturb`.

## Source correspondence

- `\label{prop:L2}` (ll. 329–333):
  `Papers.arxiv_2412_06008.ae_boundedTreeMeasure_absolutelyContinuous_and_memLp_rnDeriv_two`,
  `Papers.arxiv_2412_06008.ae_treePerturbMeasure_absolutelyContinuous_and_memLp_rnDeriv_two`,
  `Papers.arxiv_2412_06008.ae_treePerturbMeasure_absolutelyContinuous_and_memLp_rnDeriv_two_of_le`.
- Tree Fourier expectation factorization (ll. 508–531):
  `Papers.arxiv_2412_06008.norm_integral_exp_sum_randomCodingMap_le_prod`,
  `Papers.arxiv_2412_06008.norm_integral_prod_charFun_randomProjMeasure_le`.
- Minimal separating prefix tree, upper-triangular peeling, and $p$-point weighted Fourier moment
  bound `\eqref{eqn:rozne}`–`\eqref{eqn:calcula}` (ll. 526–584):
  `Papers.arxiv_2412_06008.splitDepth`, `Papers.arxiv_2412_06008.splitWord`,
  `splitCluster`, `lintegral_comp_upperTriangular_fin`,
  `Papers.arxiv_2412_06008.lintegral_prod_splitWord_rpow_neg_lt_top`,
  `Papers.arxiv_2412_06008.integrable_prod_rpow_mul_norm_integral_prod_charFun_randomProjMeasure`.

## Formalization notes

In l. 539 of `internalpoints_revision_M.tex`, inverting
$\eta_k = \lambda_{v_k} \sum_{\ell \in S_k} \xi_\ell$ gives
$\xi_k = \lambda_{v_k}^{-1} \eta_k - \sum_{m \in \mathrm{ch}(k)} \lambda_{v_m}^{-1} \eta_m$, so each
factor $\lambda_{v_m}^{-1} \eta_m$ appears up to twice in $\prod_{k=1}^p |\xi_k|^\gamma$ (at $m$
and $\mathrm{parent}(m)$), yielding exponent $-1 - 2\gamma$ rather than $-1 - \gamma$ (matching ll.
469–471). Choosing $\gamma > 0$ with $1 + 2\gamma < \min(s', M)$ uses the identical top-level
hypotheses $1 < s'$ and $1 < M$ at l. 584.
-/

@[expose] public section

open Dynamics Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_06008

/-! ### Section 1: Finite-Word Tree Expectation Factorization -/

section TreeFactorization

private lemma seqRestrict_eq_ofFn_fin {ι : Type*} (ω : ℕ → ι) (j : ℕ) :
    seqRestrict ω j = List.ofFn (fun i : Fin j ↦ ω i) := by
  induction j generalizing ω with
  | zero => simp
  | succ j ih => rw [seqRestrict_succ, ih (seqShift ω), List.ofFn_succ]; rfl

private lemma measurable_prod_randomCodingMap {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t : ι → ℝ} {B : ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    Measurable (fun q : BoundedPerturbSpace ι B × (ℕ → ι) ↦
      randomCodingMap r t (coeBoundedPerturb q.1) q.2) := by
  cases nonempty_fintype ι; classical
  refine measurable_of_tendsto_metrizable
    (f := fun n (q : BoundedPerturbSpace ι B × (ℕ → ι)) ↦
      ∑ j ∈ Finset.range n, randomCodingTerm r t (coeBoundedPerturb q.1) q.2 j)
    (fun n ↦ Finset.measurable_sum _ fun j _ ↦ ?_)
    (tendsto_pi_nhds.mpr fun q ↦
      tendsto_sum_randomCodingTerm hr0 hr1 (abs_coeBoundedPerturb_le q.1) q.2)
  have hΘ : Measurable (fun q : BoundedPerturbSpace ι B × (ℕ → ι) ↦
      coeBoundedPerturb q.1 (seqRestrict q.2 j)) := by
    rw [show (fun q : BoundedPerturbSpace ι B × (ℕ → ι) ↦
        coeBoundedPerturb q.1 (seqRestrict q.2 j)) = fun q ↦ ∑ u : Fin j → ι,
          (if (fun i : Fin j ↦ q.2 i) = u then (1 : ℝ) else 0) * (q.1 (List.ofFn u) : ℝ) by
      ext q; rw [coeBoundedPerturb_apply, seqRestrict_eq_ofFn_fin]; simp]
    exact Finset.measurable_sum _ fun u _ ↦
      ((Measurable.of_discrete (f := fun v : Fin j → ι ↦ if v = u then (1 : ℝ) else 0)).comp
        (Measurable.of_eval fun i : Fin j ↦ (measurable_pi_apply i.1).comp measurable_snd)).mul
      (measurable_subtype_coe.comp ((measurable_pi_apply (List.ofFn u)).comp measurable_fst))
  simp_rw [randomCodingTerm_def]
  exact (Finset.measurable_prod _ fun i _ ↦
    Measurable.of_discrete.comp ((measurable_pi_apply i).comp measurable_snd)).mul
    ((Measurable.of_discrete.comp ((measurable_pi_apply j).comp measurable_snd)).add hΘ)

private lemma charFun_randomProjMeasure_eq_integral {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t : ι → ℝ} {B : ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (μ : Measure (ℕ → ι)) (Θ : BoundedPerturbSpace ι B) (η : ℝ) :
    charFun (randomProjMeasure r t μ (coeBoundedPerturb Θ)) η = ∫ ω : ℕ → ι,
      Complex.exp (↑η * ↑(randomCodingMap r t (coeBoundedPerturb Θ) ω) * Complex.I) ∂μ := by
  rw [charFun_apply_real, randomProjMeasure_def]
  exact integral_map
    (measurable_randomCodingMap_of_bdd hr0 hr1 (abs_coeBoundedPerturb_le Θ)).aemeasurable
    (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable

private lemma measurable_charFun_randomProjMeasure {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t : ι → ℝ} {B : ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ] :
    Measurable (fun q : BoundedPerturbSpace ι B × ℝ ↦
      charFun (randomProjMeasure r t μ (coeBoundedPerturb q.1)) q.2) := by
  have heq : (fun q : BoundedPerturbSpace ι B × ℝ ↦
      charFun (randomProjMeasure r t μ (coeBoundedPerturb q.1)) q.2) = fun q ↦ ∫ ω : ℕ → ι,
        Complex.exp (↑q.2 * ↑(randomCodingMap r t (coeBoundedPerturb q.1) ω) * Complex.I) ∂μ :=
    funext fun q ↦ charFun_randomProjMeasure_eq_integral hr0 hr1 μ q.1 q.2
  rw [heq]
  have hrc : Measurable (fun p : (BoundedPerturbSpace ι B × ℝ) × (ℕ → ι) ↦
      randomCodingMap r t (coeBoundedPerturb p.1.1) p.2) :=
    (measurable_prod_randomCodingMap hr0 hr1).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact ((Complex.continuous_exp.measurable.comp
    (((Complex.continuous_ofReal.measurable.comp (measurable_snd.comp measurable_fst)).mul
      (Complex.continuous_ofReal.measurable.comp hrc)).mul
      measurable_const)).stronglyMeasurable.integral_prod_right').measurable

/-- **Finite-word tree expectation bound**: for any $p$-tuple $\omega$, frequencies $\xi$, and
finite set of words $F \subseteq \mathrm{Word}\,\iota$, the modulus of the tree expectation of
$\exp\left(i \sum_{k=1}^p \xi_k \Pi_{\underline{\Theta}}(\omega^{(k)})\right)$ under
`Dynamics.boundedTreeMeasure` is at most $\prod_{w \in F}
\left\|\widehat{\Theta}\left(r_w \sum_{k : [\omega^{(k)}]_{|w|} = w} \xi_k\right)\right\|$. -/
theorem norm_integral_exp_sum_randomCodingMap_le_prod {ι : Type*} [Finite ι] [DecidableEq ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {B : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw] (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0)
    {p : ℕ} (ω : Fin p → (ℕ → ι)) (ξ : Fin p → ℝ) (F : Finset (Word ι)) :
    ‖∫ Θ : BoundedPerturbSpace ι B,
        Complex.exp ((∑ k : Fin p, ξ k * randomCodingMap r t (coeBoundedPerturb Θ) (ω k) : ℝ) *
          Complex.I) ∂boundedTreeMeasure (B := B) ι θLaw‖ ≤
      ∏ w ∈ F, ‖charFun θLaw (wordProd r w *
        ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ seqRestrict (ω k) w.length = w), ξ k)‖ := by
  let P := boundedTreeMeasure (B := B) ι θLaw
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_boundedTreeMeasure ι hsupp
  let ν₀ : Measure (Set.Icc (-B) B) := θLaw.comap Subtype.val
  have hν₀ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_comap_Icc hsupp
  let c : Word ι → ℝ := fun w ↦
    wordProd r w * ∑ k ∈ Finset.univ.filter (fun k : Fin p ↦ seqRestrict (ω k) w.length = w), ξ k
  let g : ℕ → BoundedPerturbSpace ι B → ℂ := fun L Θ ↦ Complex.exp ((∑ k : Fin p, ξ k *
    ∑ j ∈ Finset.range L, randomCodingTerm r t (coeBoundedPerturb Θ) (ω k) j : ℝ) * Complex.I)
  have hg_cont (L : ℕ) : Continuous (g L) := by
    refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun k _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun j _ ↦ ?_))).mul continuous_const)
    simp_rw [randomCodingTerm_def, coeBoundedPerturb_apply]
    exact continuous_const.mul (continuous_const.add
      (continuous_subtype_val.comp (continuous_apply (seqRestrict (ω k) j))))
  have hint_tendsto : Tendsto (fun L ↦ ‖∫ Θ, g L Θ ∂P‖) atTop
      (𝓝 ‖∫ Θ, Complex.exp ((∑ k : Fin p, ξ k *
        randomCodingMap r t (coeBoundedPerturb Θ) (ω k) : ℝ) * Complex.I) ∂P‖) :=
    (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun L ↦ (hg_cont L).aestronglyMeasurable) (integrable_const (1 : ℝ))
      (fun _ ↦ ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
      (ae_of_all _ fun Θ ↦ (Complex.continuous_exp.tendsto _).comp
        (((Complex.continuous_ofReal.tendsto _).comp
          (((continuous_finsetSum Finset.univ fun k : Fin p ↦ fun _ ↦ continuous_apply k).tendsto
            _).comp (tendsto_pi_nhds.mpr fun k ↦ (tendsto_sum_randomCodingTerm hr0 hr1
              (abs_coeBoundedPerturb_le Θ) (ω k)).const_mul (ξ k)))).mul_const Complex.I))).norm
  refine le_of_tendsto hint_tendsto (eventually_atTop.mpr ⟨F.sup List.length + 1, fun L hL ↦ ?_⟩)
  let W : Finset (Word ι) :=
    Finset.univ.biUnion fun k : Fin p ↦ (Finset.range L).image (fun j ↦ seqRestrict (ω k) j)
  let C_det : ℝ := ∑ k : Fin p, ξ k *
    ∑ j ∈ Finset.range L, wordProd r (seqRestrict (ω k) j) * t (ω k j)
  have hsum_eq (Θ : BoundedPerturbSpace ι B) :
      (∑ k : Fin p, ξ k *
        ∑ j ∈ Finset.range L, randomCodingTerm r t (coeBoundedPerturb Θ) (ω k) j) =
        C_det + ∑ w ∈ W, c w * (Θ w : ℝ) := by
    have hW_len : ∀ w ∈ W, w.length < L := fun w hw ↦ by
      rcases Finset.mem_biUnion.mp hw with ⟨_, -, hj⟩
      rcases Finset.mem_image.mp hj with ⟨j, hjL, rfl⟩; simpa using Finset.mem_range.mp hjL
    have hinner (k : Fin p) : (∑ j ∈ Finset.range L,
        ξ k * (wordProd r (seqRestrict (ω k) j) * (Θ (seqRestrict (ω k) j) : ℝ))) =
        ∑ w ∈ W, (if seqRestrict (ω k) w.length = w then ξ k else 0) *
          (wordProd r w * (Θ w : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun j ↦ seqRestrict (ω k) j) (t := W)
        (fun j hj ↦ Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ hj⟩)]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      by_cases hkw : seqRestrict (ω k) w.length = w
      · have hfilt : (Finset.range L).filter (fun j ↦ seqRestrict (ω k) j = w) = {w.length} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          exact ⟨fun ⟨_, hjw⟩ ↦ by simpa using congrArg List.length hjw,
            fun hjeq ↦ ⟨hjeq ▸ hW_len w hw, hjeq ▸ hkw⟩⟩
        simp [hfilt, hkw]
      · have hfilt : (Finset.range L).filter (fun j ↦ seqRestrict (ω k) j = w) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro j _ hjw
          exact hkw ((by simpa using congrArg List.length hjw : j = w.length) ▸ hjw)
        rw [hfilt, Finset.sum_empty, ite_eq_right hkw, zero_mul]
    rw [show (∑ k : Fin p, ξ k *
        ∑ j ∈ Finset.range L, randomCodingTerm r t (coeBoundedPerturb Θ) (ω k) j) =
        C_det + ∑ k : Fin p, ∑ j ∈ Finset.range L,
          ξ k * (wordProd r (seqRestrict (ω k) j) * (Θ (seqRestrict (ω k) j) : ℝ)) by
      dsimp only [C_det]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [randomCodingTerm_eq_wordProd_mul, coeBoundedPerturb_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    congr 1; simp_rw [hinner]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp_rw [← Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    dsimp only [c]; ring
  have hg_prod (Θ : BoundedPerturbSpace ι B) : g L Θ = Complex.exp (↑C_det * Complex.I) *
      ∏ w : W, Complex.exp (↑(c w.1) * ↑((W.restrict Θ w : Set.Icc (-B) B) : ℝ) * Complex.I) := by
    dsimp only [g]; rw [hsum_eq Θ, Complex.ofReal_add, add_mul, Complex.exp_add]; congr 1
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum, ← Finset.prod_coe_sort W]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp
  have hint_eq : ∫ Θ, g L Θ ∂P =
      Complex.exp (↑C_det * Complex.I) * ∏ w ∈ W, charFun θLaw (c w) := by
    simp_rw [hg_prod, integral_const_mul]; congr 1
    let Φ : ((_ : W) → Set.Icc (-B) B) → ℂ := fun x ↦
      ∏ w : W, Complex.exp (↑(c w.1) * ↑(x w : ℝ) * Complex.I)
    have hΦ_cont : Continuous Φ := continuous_finsetProd _ fun w _ ↦ Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp (continuous_apply w)))).mul continuous_const)
    calc ∫ Θ, Φ (W.restrict Θ) ∂P
        = ∫ x, Φ x ∂(Measure.pi fun _ : W ↦ ν₀) := by
          rw [← integral_map (Finset.measurable_restrict W).aemeasurable
            hΦ_cont.aestronglyMeasurable]
          dsimp only [P, ν₀]; rw [boundedTreeMeasure_def, Measure.infinitePi_map_restrict]
      _ = ∏ w ∈ W, charFun θLaw (c w) := by
          rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : W ↦ ν₀)
            (fun (w : W) (y : Set.Icc (-B) B) ↦ Complex.exp (↑(c w.1) * ↑(y : ℝ) * Complex.I))]
          exact (Finset.prod_congr rfl fun w _ ↦
            integral_exp_comap_Icc_eq_charFun hsupp (c w.1)).trans
            (Finset.prod_coe_sort W (fun w ↦ charFun θLaw (c w)))
  rw [hint_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod]
  have hsub : ∏ w ∈ W, ‖charFun θLaw (c w)‖ ≤ ∏ w ∈ F ∩ W, ‖charFun θLaw (c w)‖ := by
    rw [← Finset.prod_sdiff (Finset.inter_subset_right : F ∩ W ⊆ W)]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        (fun w _ ↦ norm_charFun_le_one (c w))).trans_eq Finset.prod_const_one)
  have h1 : ∏ w ∈ F \ (F ∩ W), ‖charFun θLaw (c w)‖ = 1 := Finset.prod_eq_one fun w hw ↦ by
    have hwF : w ∈ F := (Finset.mem_sdiff.mp hw).1
    have hw_notW : w ∉ W := fun hm ↦ (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mpr ⟨hwF, hm⟩)
    have hlen_lt : w.length < L := Nat.lt_of_le_of_lt (Finset.le_sup (f := List.length) hwF) hL
    have hemp : Finset.univ.filter (fun k : Fin p ↦ seqRestrict (ω k) w.length = w) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro k _ hkw
      exact hw_notW (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
        Finset.mem_image.mpr ⟨w.length, Finset.mem_range.mpr hlen_lt, hkw⟩⟩)
    simp [c, hemp]
  exact hsub.trans_eq (by
    rw [← Finset.prod_sdiff (Finset.inter_subset_left : F ∩ W ⊆ F), h1, one_mul])

/-- **Fubini bound for $p$-fold products of random projected characteristic functions**: for any
finite symbolic measure $\mu$ and frequencies $\xi : \mathrm{Fin}\,p \to \mathbb{R}$,
$\left\|\int \prod_{k=1}^p \widehat{\nu}_{\underline{\Theta}}(\xi_k)\,\mathrm{d}\mathbb{P}\right\|$
is bounded above by the $\mu^p$-integral of the inner tree expectation modulus. -/
theorem norm_integral_prod_charFun_randomProjMeasure_le {ι : Type*} [Finite ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ]
    {B : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw] (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0)
    {p : ℕ} (ξ : Fin p → ℝ) :
    ‖∫ Θ : BoundedPerturbSpace ι B,
        (∏ k : Fin p, charFun (randomProjMeasure r t μ (coeBoundedPerturb Θ)) (ξ k))
        ∂boundedTreeMeasure (B := B) ι θLaw‖ ≤
      ∫ ω : Fin p → (ℕ → ι),
        ‖∫ Θ : BoundedPerturbSpace ι B,
            Complex.exp ((∑ k : Fin p,
              ξ k * randomCodingMap r t (coeBoundedPerturb Θ) (ω k) : ℝ) * Complex.I)
            ∂boundedTreeMeasure (B := B) ι θLaw‖
        ∂(Measure.pi fun _ : Fin p ↦ μ) := by
  let P := boundedTreeMeasure (B := B) ι θLaw
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_boundedTreeMeasure ι hsupp
  let Μ : Measure (Fin p → (ℕ → ι)) := Measure.pi fun _ : Fin p ↦ μ
  let Φ : BoundedPerturbSpace ι B → (Fin p → (ℕ → ι)) → ℂ := fun Θ ω ↦
    Complex.exp ((∑ k : Fin p, ξ k * randomCodingMap r t (coeBoundedPerturb Θ) (ω k) : ℝ) *
      Complex.I)
  have hprod_eq (Θ : BoundedPerturbSpace ι B) :
      (∏ k : Fin p, charFun (randomProjMeasure r t μ (coeBoundedPerturb Θ)) (ξ k)) =
        ∫ ω, Φ Θ ω ∂Μ := by
    simp_rw [charFun_randomProjMeasure_eq_integral hr0 hr1 μ Θ,
      ← MeasureTheory.integral_fintype_prod_eq_prod]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [Φ]; rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp
  have hint_Φ : Integrable (Function.uncurry Φ) (P.prod Μ) :=
    (integrable_const (1 : ℝ)).mono' (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (Finset.measurable_sum _ fun k _ ↦
        measurable_const.mul ((measurable_prod_randomCodingMap hr0 hr1).comp
          (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))))).mul
        measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  simp_rw [hprod_eq]; rw [integral_integral_swap hint_Φ]; exact norm_integral_le_integral_norm _

private lemma measurable_norm_integral_exp_sum {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t : ι → ℝ} {B : ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw] (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) {p : ℕ} :
    Measurable (fun q : (Fin p → ℝ) × (Fin p → (ℕ → ι)) ↦
      ‖∫ Θ : BoundedPerturbSpace ι B, Complex.exp ((∑ k : Fin p,
        q.1 k * randomCodingMap r t (coeBoundedPerturb Θ) (q.2 k) : ℝ) * Complex.I)
        ∂boundedTreeMeasure (B := B) ι θLaw‖) := by
  have hP : IsProbabilityMeasure (boundedTreeMeasure (B := B) ι θLaw) :=
    isProbabilityMeasure_boundedTreeMeasure ι hsupp
  have hexp : Measurable (fun z : BoundedPerturbSpace ι B × ((Fin p → ℝ) × (Fin p → (ℕ → ι))) ↦
      Complex.exp ((∑ k : Fin p,
        z.2.1 k * randomCodingMap r t (coeBoundedPerturb z.1) (z.2.2 k) : ℝ) * Complex.I)) :=
    Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (Finset.measurable_sum _ fun k _ ↦
        ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)).mul
          ((measurable_prod_randomCodingMap hr0 hr1).comp (measurable_fst.prodMk
            ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)))))).mul
        measurable_const)
  exact (hexp.stronglyMeasurable.integral_prod_left').measurable.norm

private lemma ofReal_mul_norm_integral_prod_charFun_le {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (μ : Measure (ℕ → ι)) [IsFiniteMeasure μ]
    {B : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw] (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0)
    {p : ℕ} (ξ : Fin p → ℝ) {w : ℝ} (hw : 0 ≤ w) :
    ENNReal.ofReal (w * ‖∫ Θ : BoundedPerturbSpace ι B,
        (∏ k : Fin p, charFun (randomProjMeasure r t μ (coeBoundedPerturb Θ)) (ξ k))
        ∂boundedTreeMeasure (B := B) ι θLaw‖) ≤
      ∫⁻ ω : Fin p → (ℕ → ι), ENNReal.ofReal (w *
        ‖∫ Θ : BoundedPerturbSpace ι B, Complex.exp ((∑ k : Fin p,
          ξ k * randomCodingMap r t (coeBoundedPerturb Θ) (ω k) : ℝ) * Complex.I)
          ∂boundedTreeMeasure (B := B) ι θLaw‖) ∂(Measure.pi fun _ : Fin p ↦ μ) := by
  let P := boundedTreeMeasure (B := B) ι θLaw
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_boundedTreeMeasure ι hsupp
  have hg_int : Integrable (fun ω : Fin p → (ℕ → ι) ↦ w *
      ‖∫ Θ : BoundedPerturbSpace ι B, Complex.exp ((∑ k : Fin p,
        ξ k * randomCodingMap r t (coeBoundedPerturb Θ) (ω k) : ℝ) * Complex.I) ∂P‖)
      (Measure.pi fun _ : Fin p ↦ μ) := by
    refine ((integrable_const (1 : ℝ)).mono' ((measurable_norm_integral_exp_sum hr0 hr1 hsupp).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)).const_mul w
    change ‖‖∫ Θ, Complex.exp ((∑ k : Fin p,
      ξ k * randomCodingMap r t (coeBoundedPerturb Θ) (ω k) : ℝ) * Complex.I) ∂P‖‖ ≤ 1
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_integral_le_integral_norm _).trans
      (by simp_rw [Complex.norm_exp_ofReal_mul_I]; simp)
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int
    (ae_of_all _ fun _ ↦ mul_nonneg hw (norm_nonneg _)), integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (norm_integral_prod_charFun_randomProjMeasure_le hr0 hr1 μ hsupp ξ) hw)

end TreeFactorization

/-! ### Section 2: Symbolic Laminar Split Tree and Iterated Geometric Series -/

section SymbolicSplitTree
variable {ι : Type*} {p : ℕ}

private lemma seqRestrict_eq_iff_forall_lt {x y : ℕ → ι} {n : ℕ} :
    seqRestrict x n = seqRestrict y n ↔ ∀ i < n, x i = y i := by
  rw [seqRestrict_eq_ofFn_fin, seqRestrict_eq_ofFn_fin, List.ofFn_inj, funext_iff]
  exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h ⟨i, hi⟩ ↦ h i hi⟩

private lemma seqRestrict_eq_of_le {x y : ℕ → ι} {m n : ℕ} (hmn : m ≤ n)
    (h : seqRestrict x n = seqRestrict y n) : seqRestrict x m = seqRestrict y m :=
  seqRestrict_eq_iff_forall_lt.mpr fun i hi ↦
    seqRestrict_eq_iff_forall_lt.mp h i (hi.trans_le hmn)

private lemma exists_sep_of_forall_lt_ne {ω : Fin p → (ℕ → ι)} {k : Fin p}
    (hne : ∀ j < k, ω k ≠ ω j) :
    ∃ n : ℕ, ∀ j < k, seqRestrict (ω k) n ≠ seqRestrict (ω j) n := by
  classical
  let S : Finset (Fin p) := Finset.univ.filter (· < k)
  refine ⟨S.sup fun j ↦ if h : ∃ m : ℕ, ω k m ≠ ω j m then Nat.find h + 1 else 0,
    fun j hj hseq ↦ ?_⟩
  have hex : ∃ m : ℕ, ω k m ≠ ω j m := Function.ne_iff.mp (hne j hj)
  have hle := Finset.le_sup (s := S)
    (f := fun j ↦ if h : ∃ m : ℕ, ω k m ≠ ω j m then Nat.find h + 1 else 0)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  rw [dite_eq_left hex] at hle
  exact Nat.find_spec hex (seqRestrict_eq_iff_forall_lt.mp hseq _ (Nat.lt_of_succ_le hle))

/-- Minimal prefix length separating `ω k` from `ω j` for all `j < k` (`0` at `k.1 = 0`, or if no
separating prefix exists). -/
noncomputable def splitDepth (ω : Fin p → (ℕ → ι)) (k : Fin p) : ℕ :=
  @dite _ (k.1 ≠ 0 ∧ ∃ n : ℕ, ∀ j < k, seqRestrict (ω k) n ≠ seqRestrict (ω j) n)
    (Classical.dec _)
    (fun h ↦ @Nat.find (fun n ↦ ∀ j < k, seqRestrict (ω k) n ≠ seqRestrict (ω j) n)
      (Classical.decPred _) h.2) (fun _ ↦ 0)

lemma splitDepth_def (ω : Fin p → (ℕ → ι)) (k : Fin p) :
    splitDepth ω k =
      @dite _ (k.1 ≠ 0 ∧ ∃ n : ℕ, ∀ j < k, seqRestrict (ω k) n ≠ seqRestrict (ω j) n)
        (Classical.dec _)
        (fun h ↦ @Nat.find (fun n ↦ ∀ j < k, seqRestrict (ω k) n ≠ seqRestrict (ω j) n)
          (Classical.decPred _) h.2) (fun _ ↦ 0) := rfl

lemma splitDepth_of_val_eq_zero (ω : Fin p → (ℕ → ι)) {k : Fin p} (hk : k.1 = 0) :
    splitDepth ω k = 0 := by rw [splitDepth_def, dite_eq_right (fun h ↦ h.1 hk)]

@[simp, grind =]
lemma splitDepth_zero (ω : Fin p → (ℕ → ι)) (hp : 1 ≤ p) : splitDepth ω ⟨0, hp⟩ = 0 :=
  splitDepth_of_val_eq_zero ω rfl

private lemma splitDepth_pos_of_forall_lt_ne {ω : Fin p → (ℕ → ι)} {k : Fin p} (hk : 0 < k.1)
    (hne : ∀ j < k, ω k ≠ ω j) : 0 < splitDepth ω k := by
  have cond : k.1 ≠ 0 ∧ ∃ n : ℕ, ∀ j < k, seqRestrict (ω k) n ≠ seqRestrict (ω j) n :=
    ⟨hk.ne', exists_sep_of_forall_lt_ne hne⟩
  rw [splitDepth_def, dite_eq_left cond]; refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have hspec := @Nat.find_spec (fun n ↦ ∀ j < k, seqRestrict (ω k) n ≠ seqRestrict (ω j) n)
    (Classical.decPred _) cond.2
  rw [h0] at hspec; exact hspec ⟨0, hk.trans k.2⟩ hk (by simp)

lemma splitDepth_pos {ω : Fin p → (ℕ → ι)} (hω : Function.Injective ω) {k : Fin p} (hk : 0 < k.1) :
    0 < splitDepth ω k := splitDepth_pos_of_forall_lt_ne hk fun _ hj ↦ hω.ne (ne_of_gt hj)

lemma seqRestrict_ne_of_lt_splitDepth {ω : Fin p → (ℕ → ι)} (hω : Function.Injective ω)
    {j k : Fin p} (hjk : j < k) :
    seqRestrict (ω k) (splitDepth ω k) ≠ seqRestrict (ω j) (splitDepth ω k) := by
  have cond : k.1 ≠ 0 ∧ ∃ n : ℕ, ∀ i < k, seqRestrict (ω k) n ≠ seqRestrict (ω i) n :=
    ⟨(Nat.zero_lt_of_lt hjk).ne', exists_sep_of_forall_lt_ne fun _ hi ↦ hω.ne (ne_of_gt hi)⟩
  rw [splitDepth_def, dite_eq_left cond]
  exact @Nat.find_spec (fun n ↦ ∀ i < k, seqRestrict (ω k) n ≠ seqRestrict (ω i) n)
    (Classical.decPred _) cond.2 j hjk

lemma exists_lt_seqRestrict_eq_of_lt_splitDepth {ω : Fin p → (ℕ → ι)} {k : Fin p} {m : ℕ}
    (hm : m < splitDepth ω k) : ∃ j < k, seqRestrict (ω k) m = seqRestrict (ω j) m := by
  rw [splitDepth_def] at hm
  by_cases cond : k.1 ≠ 0 ∧ ∃ n : ℕ, ∀ j < k, seqRestrict (ω k) n ≠ seqRestrict (ω j) n
  · rw [dite_eq_left cond] at hm
    have hnot := @Nat.find_min (fun n ↦ ∀ j < k, seqRestrict (ω k) n ≠ seqRestrict (ω j) n)
      (Classical.decPred _) cond.2 _ hm
    push Not at hnot; exact hnot
  · rw [dite_eq_right cond] at hm; omega

/-- The minimal separating prefix word $[\omega^{(k)}]_{N_k}$ at index $k$. -/
noncomputable def splitWord (ω : Fin p → (ℕ → ι)) (k : Fin p) : Word ι :=
  seqRestrict (ω k) (splitDepth ω k)

lemma splitWord_def (ω : Fin p → (ℕ → ι)) (k : Fin p) :
    splitWord ω k = seqRestrict (ω k) (splitDepth ω k) := rfl

@[simp, grind =]
lemma length_splitWord (ω : Fin p → (ℕ → ι)) (k : Fin p) :
    (splitWord ω k).length = splitDepth ω k := length_seqRestrict (ω k) (splitDepth ω k)

@[simp, grind =]
lemma splitWord_zero (ω : Fin p → (ℕ → ι)) (hp : 1 ≤ p) : splitWord ω ⟨0, hp⟩ = [] := by
  rw [splitWord_def, splitDepth_zero, seqRestrict_zero]

/-- For any injective $p$-tuple $\omega$, $k \mapsto \mathrm{splitWord}\,\omega\,k$ is injective. -/
theorem splitWord_injective {ω : Fin p → (ℕ → ι)} (hω : Function.Injective ω) :
    Function.Injective (splitWord ω) := by
  intro k₁ k₂ heq
  have hd : splitDepth ω k₁ = splitDepth ω k₂ := by simpa using congrArg List.length heq
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact seqRestrict_ne_of_lt_splitDepth hω hlt
      (by rw [← splitWord_def, ← heq, splitWord_def, hd])
  · exact seqRestrict_ne_of_lt_splitDepth hω hgt
      (by rw [← splitWord_def, heq, splitWord_def, ← hd])

/-- Upper-triangular cluster $\{\ell : \mathrm{Fin}\,p \mid [\omega^{(\ell)}]_{N_k} = v_k\}$ of
indices sharing the separating prefix `Dynamics.splitWord ω k`. -/
noncomputable def splitCluster (ω : Fin p → (ℕ → ι)) (k : Fin p) : Finset (Fin p) :=
  @Finset.filter (Fin p) (fun ℓ ↦ seqRestrict (ω ℓ) (splitDepth ω k) = splitWord ω k)
    (Classical.decPred _) Finset.univ

lemma splitCluster_def (ω : Fin p → (ℕ → ι)) (k : Fin p) :
    splitCluster ω k =
      @Finset.filter (Fin p) (fun ℓ ↦ seqRestrict (ω ℓ) (splitDepth ω k) = splitWord ω k)
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_splitCluster_iff {ω : Fin p → (ℕ → ι)} {k ℓ : Fin p} :
    ℓ ∈ splitCluster ω k ↔ seqRestrict (ω ℓ) (splitDepth ω k) = splitWord ω k := by
  rw [splitCluster_def, @Finset.mem_filter]; simp

lemma mem_splitCluster_self (ω : Fin p → (ℕ → ι)) (k : Fin p) : k ∈ splitCluster ω k := by
  rw [mem_splitCluster_iff, splitWord_def]

lemma notMem_splitCluster_of_lt {ω : Fin p → (ℕ → ι)} (hω : Function.Injective ω)
    {j k : Fin p} (hjk : j < k) : j ∉ splitCluster ω k := by
  rw [mem_splitCluster_iff, splitWord_def]; exact (seqRestrict_ne_of_lt_splitDepth hω hjk).symm

lemma le_of_mem_splitCluster {ω : Fin p → (ℕ → ι)} (hω : Function.Injective ω)
    {k ℓ : Fin p} (hℓ : ℓ ∈ splitCluster ω k) : k ≤ ℓ :=
  le_of_not_gt fun hlt ↦ notMem_splitCluster_of_lt hω hlt hℓ

@[simp, grind =]
lemma splitCluster_zero (ω : Fin p → (ℕ → ι)) (hp : 1 ≤ p) :
    splitCluster ω ⟨0, hp⟩ = Finset.univ := by ext ℓ; simp [splitDepth_zero, splitWord_zero]

private lemma mem_splitCluster_of_le_of_mem_both {ω : Fin p → (ℕ → ι)} (hω : Function.Injective ω)
    {k₁ k₂ ℓ : Fin p} (h₁ : ℓ ∈ splitCluster ω k₁) (h₂ : ℓ ∈ splitCluster ω k₂)
    (hle : k₁ ≤ k₂) : k₂ ∈ splitCluster ω k₁ := by
  have hd : splitDepth ω k₁ ≤ splitDepth ω k₂ := by
    by_contra hnot
    have hk₁_in₂ : k₁ ∈ splitCluster ω k₂ := by
      rw [mem_splitCluster_iff] at h₁ h₂ ⊢; rw [splitWord_def] at h₁
      exact (seqRestrict_eq_of_le (le_of_not_ge hnot) h₁).symm.trans h₂
    have heq : k₁ = k₂ := le_antisymm hle (le_of_mem_splitCluster hω hk₁_in₂)
    exact hnot (heq ▸ le_rfl)
  rw [mem_splitCluster_iff] at h₁ h₂ ⊢; rw [splitWord_def] at h₂
  exact (seqRestrict_eq_of_le hd h₂).symm.trans h₁

private lemma splitCluster_subset_of_mem {ω : Fin p → (ℕ → ι)} (hω : Function.Injective ω)
    {k m : Fin p} (hm : m ∈ splitCluster ω k) : splitCluster ω m ⊆ splitCluster ω k := by
  intro ℓ hℓ
  have hd : splitDepth ω k ≤ splitDepth ω m := by
    by_contra hnot
    have hk_in_m : k ∈ splitCluster ω m := by
      rw [mem_splitCluster_iff] at hm ⊢; rw [splitWord_def] at hm
      exact (seqRestrict_eq_of_le (le_of_not_ge hnot) hm).symm
    exact hnot (le_antisymm (le_of_mem_splitCluster hω hm) (le_of_mem_splitCluster hω hk_in_m) ▸
      le_rfl)
  rw [mem_splitCluster_iff] at hm hℓ ⊢; rw [splitWord_def] at hℓ
  exact (seqRestrict_eq_of_le hd hℓ).trans hm

private noncomputable def splitParent (ω : Fin p → (ℕ → ι)) (m : Fin p) : Fin p :=
  if h : (Finset.univ.filter (fun k : Fin p ↦ k < m ∧ m ∈ splitCluster ω k)).Nonempty then
    Finset.max' _ h else m

private lemma splitParent_spec (ω : Fin p → (ℕ → ι)) {m : Fin p} (hm : 0 < m.1) :
    splitParent ω m < m ∧ m ∈ splitCluster ω (splitParent ω m) ∧
      ∀ k : Fin p, k < m → m ∈ splitCluster ω k → k ≤ splitParent ω m := by
  let A : Finset (Fin p) := Finset.univ.filter (fun k : Fin p ↦ k < m ∧ m ∈ splitCluster ω k)
  have hA : A.Nonempty := ⟨⟨0, hm.trans m.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm,
    by rw [splitCluster_zero ω (Nat.succ_le_of_lt (hm.trans m.2))]; exact Finset.mem_univ m⟩⟩
  have heq : splitParent ω m = A.max' hA := dite_eq_left hA
  obtain ⟨-, hlt, hcl⟩ := Finset.mem_filter.mp (heq ▸ Finset.max'_mem A hA)
  exact ⟨hlt, hcl, fun k hkm hmk ↦ heq ▸ Finset.le_max' A k
    (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkm, hmk⟩)⟩

private noncomputable def splitChildren (ω : Fin p → (ℕ → ι)) (k : Fin p) : Finset (Fin p) :=
  Finset.univ.filter (fun m : Fin p ↦ 0 < m.1 ∧ splitParent ω m = k)

private lemma mem_splitChildren_iff {ω : Fin p → (ℕ → ι)} {k m : Fin p} :
    m ∈ splitChildren ω k ↔ 0 < m.1 ∧ splitParent ω m = k := by
  change m ∈ Finset.univ.filter _ ↔ _; simp

private lemma notMem_splitChildren_self (ω : Fin p → (ℕ → ι)) (k : Fin p) :
    k ∉ splitChildren ω k := fun hk ↦ by
  obtain ⟨hm0, hpar⟩ := mem_splitChildren_iff.mp hk
  exact (hpar ▸ (splitParent_spec ω hm0).1).ne rfl

private lemma eq_sum_splitCluster_sub_sum_splitChildren {ω : Fin p → (ℕ → ι)}
    (hω : Function.Injective ω) (ξ : Fin p → ℝ) (k : Fin p) :
    ξ k = (∑ ℓ ∈ splitCluster ω k, ξ ℓ) -
      ∑ m ∈ splitChildren ω k, ∑ ℓ ∈ splitCluster ω m, ξ ℓ := by
  have hdisj : Set.PairwiseDisjoint (splitChildren ω k : Set (Fin p)) (splitCluster ω) := by
    have haux {m₁ m₂ ℓ : Fin p} (hm₁ : m₁ ∈ splitChildren ω k) (hm₂ : m₂ ∈ splitChildren ω k)
        (hℓ₁ : ℓ ∈ splitCluster ω m₁) (hℓ₂ : ℓ ∈ splitCluster ω m₂) (hlt : m₁ < m₂) : False := by
      obtain ⟨hm₁0, hpar₁⟩ := mem_splitChildren_iff.mp hm₁
      obtain ⟨hm₂0, hpar₂⟩ := mem_splitChildren_iff.mp hm₂
      have hm₁_le : m₁ ≤ splitParent ω m₂ := (splitParent_spec ω hm₂0).2.2 m₁ hlt
        (mem_splitCluster_of_le_of_mem_both hω hℓ₁ hℓ₂ hlt.le)
      exact not_lt_of_ge (hpar₂ ▸ hm₁_le) (hpar₁ ▸ (splitParent_spec ω hm₁0).1)
    intro m₁ hm₁ m₂ hm₂ hne; refine Finset.disjoint_left.mpr fun ℓ hℓ₁ hℓ₂ ↦ ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact haux hm₁ hm₂ hℓ₁ hℓ₂ hlt
    · exact haux hm₂ hm₁ hℓ₂ hℓ₁ hgt
  have hpart : splitCluster ω k = insert k ((splitChildren ω k).biUnion (splitCluster ω)) := by
    refine Finset.Subset.antisymm (fun ℓ hℓ ↦ ?_) (fun ℓ hℓ ↦ ?_)
    · rcases eq_or_ne ℓ k with rfl | hne
      · exact Finset.mem_insert_self _ _
      · have hkℓ : k < ℓ := lt_of_le_of_ne (le_of_mem_splitCluster hω hℓ) hne.symm
        let B : Finset (Fin p) := Finset.univ.filter (fun m : Fin p ↦ k < m ∧ ℓ ∈ splitCluster ω m)
        have hB : B.Nonempty := ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hkℓ,
          mem_splitCluster_self ω ℓ⟩⟩
        let m := B.min' hB
        obtain ⟨-, hkm, hℓm⟩ := Finset.mem_filter.mp (Finset.min'_mem B hB)
        have hm0 : 0 < m.1 := Nat.zero_lt_of_lt hkm
        obtain ⟨hp_lt, hm_par, hp_max⟩ := splitParent_spec ω hm0
        have hkp_le : k ≤ splitParent ω m :=
          hp_max k hkm (mem_splitCluster_of_le_of_mem_both hω hℓ hℓm hkm.le)
        have hpar_eq : splitParent ω m = k := le_antisymm (le_of_not_gt fun hkp_lt ↦
          not_lt_of_ge (Finset.min'_le B (splitParent ω m) (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hkp_lt, splitCluster_subset_of_mem hω hm_par hℓm⟩)) hp_lt) hkp_le
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨m, mem_splitChildren_iff.mpr ⟨hm0, hpar_eq⟩, hℓm⟩)
    · rcases Finset.mem_insert.mp hℓ with rfl | hbi
      · exact mem_splitCluster_self ω _
      · obtain ⟨m, hm_ch, hℓm⟩ := Finset.mem_biUnion.mp hbi
        obtain ⟨hm0, rfl⟩ := mem_splitChildren_iff.mp hm_ch
        exact splitCluster_subset_of_mem hω (splitParent_spec ω hm0).2.1 hℓm
  have hk_not : k ∉ (splitChildren ω k).biUnion (splitCluster ω) := fun hmem ↦ by
    obtain ⟨m, hm_ch, hkm⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨hm0, rfl⟩ := mem_splitChildren_iff.mp hm_ch
    exact notMem_splitCluster_of_lt hω (splitParent_spec ω hm0).1 hkm
  have hsum : (∑ ℓ ∈ splitCluster ω k, ξ ℓ) =
      ξ k + ∑ m ∈ splitChildren ω k, ∑ ℓ ∈ splitCluster ω m, ξ ℓ := by
    rw [hpart, Finset.sum_insert hk_not, Finset.sum_biUnion hdisj]
  linarith

private lemma measurableSet_splitDepth_eq [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (k : Fin p) (n : ℕ) : MeasurableSet {ω : Fin p → (ℕ → ι) | splitDepth ω k = n} := by
  cases nonempty_fintype ι
  let sep : ℕ → Set (Fin p → (ℕ → ι)) := fun m ↦
    {ω | ∀ j < k, seqRestrict (ω k) m ≠ seqRestrict (ω j) m}
  have hsep_meas (m : ℕ) : MeasurableSet (sep m) := by
    let proj : (Fin p → (ℕ → ι)) → (Fin p → Fin m → ι) := fun ω j i ↦ ω j i.1
    have heq : sep m = proj ⁻¹' {u : Fin p → Fin m → ι | ∀ j < k, u k ≠ u j} := by
      ext ω; simp only [sep, proj, Set.mem_ofPred_eq, Set.mem_preimage, seqRestrict_eq_ofFn_fin]
      exact forall₂_congr fun _ _ ↦ not_congr List.ofFn_inj
    rw [heq]; exact (Set.to_countable _).measurableSet.preimage
      (Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
        (measurable_pi_apply i.1).comp (measurable_pi_apply j))
  have hsucc (d : ℕ) : MeasurableSet {ω : Fin p → (ℕ → ι) | splitDepth ω k = d + 1} := by
    by_cases hk0 : k.1 = 0
    · rw [show {ω : Fin p → (ℕ → ι) | splitDepth ω k = d + 1} = ∅ by
        ext ω; simp [splitDepth_of_val_eq_zero ω hk0]]; exact MeasurableSet.empty
    · rw [show {ω : Fin p → (ℕ → ι) | splitDepth ω k = d + 1} =
          sep (d + 1) ∩ ⋂ m ∈ (Set.Iio (d + 1) : Set ℕ), (sep m)ᶜ by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_Iio,
          Set.mem_compl_iff, splitDepth_def]
        by_cases cond : k.1 ≠ 0 ∧ ∃ m : ℕ, ∀ j < k, seqRestrict (ω k) m ≠ seqRestrict (ω j) m
        · rw [dite_eq_left cond, @Nat.find_eq_iff (d + 1) _ (Classical.decPred _) cond.2]; rfl
        · rw [dite_eq_right cond]; simp only [Nat.reduceEqDiff, false_iff, not_and]
          exact fun hsd _ ↦ False.elim (cond ⟨hk0, d + 1, hsd⟩)]
      exact (hsep_meas (d + 1)).inter
        (MeasurableSet.biInter (Set.to_countable _) fun m _ ↦ (hsep_meas m).compl)
  cases n with
  | zero =>
    rw [show {ω : Fin p → (ℕ → ι) | splitDepth ω k = 0} =
        (⋃ d : ℕ, {ω : Fin p → (ℕ → ι) | splitDepth ω k = d + 1})ᶜ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
      cases splitDepth ω k <;> simp]
    exact (MeasurableSet.iUnion hsucc).compl
  | succ d => exact hsucc d

private lemma measurable_wordProd_splitWord [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (r : ι → ℝ) (k : Fin p) :
    Measurable (fun ω : Fin p → (ℕ → ι) ↦ wordProd r (splitWord ω k)) := by
  intro S hS
  have hwp (ω : Fin p → (ℕ → ι)) (n : ℕ) :
      wordProd r (seqRestrict (ω k) n) = ∏ i ∈ Finset.range n, r (ω k i) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [seqRestrict_succ_append, wordProd_append, wordProd_singleton, Finset.prod_range_succ, ih]
  rw [show (fun ω : Fin p → (ℕ → ι) ↦ wordProd r (splitWord ω k)) ⁻¹' S = ⋃ n : ℕ,
      {ω | splitDepth ω k = n} ∩ (fun ω ↦ ∏ i ∈ Finset.range n, r (ω k i)) ⁻¹' S by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      splitWord_def, ← hwp]
    exact ⟨fun hx ↦ ⟨splitDepth ω k, rfl, hx⟩, fun ⟨n, hdn, hgn⟩ ↦ hdn ▸ hgn⟩]
  have hr_meas : Measurable r := Measurable.of_discrete
  exact MeasurableSet.iUnion fun n ↦ (measurableSet_splitDepth_eq k n).inter
    ((Finset.measurable_prod _ fun i _ ↦
      hr_meas.comp ((measurable_pi_apply i).comp (measurable_pi_apply k))) hS)

private lemma splitWord_insertNth_last_castSucc {n : ℕ}
    (x : ℕ → ι) (ω' : Fin n → (ℕ → ι)) (j : Fin n) :
    splitWord ((Fin.last n).insertNth (α := fun _ ↦ ℕ → ι) x ω') j.castSucc = splitWord ω' j := by
  let ω := (Fin.last n).insertNth (α := fun _ ↦ ℕ → ι) x ω'
  have hcast (i : Fin n) : ω i.castSucc = ω' i := by
    dsimp only [ω]; rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
  suffices hd : splitDepth ω j.castSucc = splitDepth ω' j by
    change seqRestrict (ω j.castSucc) (splitDepth ω j.castSucc) = _; rw [hd, hcast j, splitWord_def]
  have hiff (m : ℕ) : (∀ i < j.castSucc, seqRestrict (ω j.castSucc) m ≠ seqRestrict (ω i) m) ↔
      (∀ i' < j, seqRestrict (ω' j) m ≠ seqRestrict (ω' i') m) := by
    rw [hcast j]; refine ⟨fun h i' hi' ↦ hcast i' ▸ h i'.castSucc
      (Fin.castSucc_lt_castSucc_iff.mpr hi'), fun h i hi ↦ ?_⟩
    let i' : Fin n := ⟨i.1, (Fin.lt_def.mp hi).trans j.2⟩
    have hi_eq : i'.castSucc = i := Fin.ext rfl; rw [← hi_eq, hcast i']; exact h i' hi
  rw [splitDepth_def, splitDepth_def]
  by_cases hj0 : j.1 = 0
  · have hjc0 : (j.castSucc).1 = 0 := by rwa [Fin.val_castSucc]
    rw [dite_eq_right (fun h ↦ h.1 hjc0), dite_eq_right (fun h ↦ h.1 hj0)]
  · have hjc0 : (j.castSucc).1 ≠ 0 := by rwa [Fin.val_castSucc]
    by_cases hex : ∃ m : ℕ, ∀ i' < j, seqRestrict (ω' j) m ≠ seqRestrict (ω' i') m
    · have hexc : ∃ m : ℕ, ∀ i < j.castSucc, seqRestrict (ω j.castSucc) m ≠ seqRestrict (ω i) m :=
        let ⟨m, hm⟩ := hex; ⟨m, (hiff m).mpr hm⟩
      rw [dite_eq_left ⟨hjc0, hexc⟩, dite_eq_left ⟨hj0, hex⟩]
      exact @Nat.find_congr' _ _ (Classical.decPred _) (Classical.decPred _) hexc hex
        (fun {m} ↦ hiff m)
    · have hexc : ¬ ∃ m : ℕ, ∀ i < j.castSucc, seqRestrict (ω j.castSucc) m ≠ seqRestrict (ω i) m :=
        fun ⟨m, hm⟩ ↦ hex ⟨m, (hiff m).mp hm⟩
      rw [dite_eq_right (not_and_of_not_right _ hexc), dite_eq_right (not_and_of_not_right _ hex)]

private lemma prod_splitWord_filter_pos_eq {p : ℕ} (ω : Fin p → (ℕ → ι)) (f : Word ι → ℝ≥0∞)
    (hf0 : f [] = 1) :
    (∏ k ∈ Finset.univ.filter (fun k : Fin p ↦ 0 < k.1), f (splitWord ω k)) =
      ∏ k : Fin p, f (splitWord ω k) := by
  refine Finset.prod_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  have hk0 : k.1 = 0 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hk; exact hk
  rw [splitWord_def, splitDepth_of_val_eq_zero ω hk0, seqRestrict_zero, hf0]

private lemma lintegral_prod_univ_splitWord_rpow_neg_lt_top [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    (p : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβs : β < s') :
    ∫⁻ ω : Fin p → (ℕ → ι),
        (∏ k : Fin p, ENNReal.ofReal ((wordProd r (splitWord ω k)) ^ (-β)))
        ∂(Measure.pi fun _ : Fin p ↦ μ) < ⊤ := by
  cases nonempty_fintype ι; have hfin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  rcases isEmpty_or_nonempty ι with hempty | hne_ι
  · cases p with
    | zero => simp
    | succ q =>
      have : IsEmpty (Fin (q + 1) → (ℕ → ι)) := ⟨fun ω ↦ hempty.false (ω 0 0)⟩
      rw [Measure.eq_zero_of_isEmpty (Measure.pi fun _ : Fin (q + 1) ↦ μ), lintegral_zero_measure]
      exact ENNReal.zero_lt_top
  have hne_univ : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  let r_min : ℝ := Finset.univ.inf' hne_univ r
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff hne_univ).mpr fun i _ ↦ hr0 i
  let r_max : ℝ := Finset.univ.sup' hne_univ r
  have hr_max_pos : 0 < r_max :=
    (hr0 hne_ι.some).trans_le (Finset.le_sup' r (Finset.mem_univ hne_ι.some))
  have hwp_le_pow (w : Word ι) : wordProd r w ≤ r_max ^ w.length := by
    induction w with
    | nil => simp
    | cons a u ih =>
      rw [wordProd_cons, List.length_cons, pow_succ']
      exact mul_le_mul (Finset.le_sup' r (Finset.mem_univ a)) ih (wordProd_pos hr0 u).le
        hr_max_pos.le
  induction p with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 (ω : Fin 1 → (ℕ → ι)) : splitWord ω 0 = [] := splitWord_zero ω (le_refl 1)
      simp [h0, measure_lt_top]
    · let Μ' : Measure (Fin n → (ℕ → ι)) := Measure.pi fun _ : Fin n ↦ μ
      let A : (Fin n → (ℕ → ι)) → ℝ≥0∞ := fun ω' ↦
        ∏ j : Fin n, ENNReal.ofReal ((wordProd r (splitWord ω' j)) ^ (-β))
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℕ → ι) (Fin.last n)).symm
      let B_last : (ℕ → ι) × (Fin n → (ℕ → ι)) → ℝ≥0∞ := fun q ↦
        ENNReal.ofReal ((wordProd r (splitWord (e q) (Fin.last n))) ^ (-β))
      have hA_meas : Measurable A := Finset.measurable_prod _ fun j _ ↦
        ((measurable_wordProd_splitWord r j).pow_const (-β)).ennreal_ofReal
      have hB_meas : Measurable B_last :=
        (((measurable_wordProd_splitWord r (Fin.last n)).comp e.measurable).pow_const
          (-β)).ennreal_ofReal
      have he_mp : MeasurePreserving e (μ.prod Μ') (Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
        dsimp only [e, Μ']; simpa [Fin.succAbove_last] using
          (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)).symm
      set q_geom : ℝ := r_max ^ (s' - β)
      have hq0 : 0 ≤ q_geom := Real.rpow_nonneg hr_max_pos.le _
      have hq1 : q_geom < 1 := Real.rpow_lt_one hr_max_pos.le
        ((Finset.sup'_lt_iff hne_univ).mpr fun i _ ↦ hr1 i) (sub_pos.mpr hβs)
      let C_inner : ℝ≥0∞ :=
        ∑' m : ℕ, (n : ℝ≥0∞) * ENNReal.ofReal (K * r_min ^ (-β) * q_geom ^ m)
      have hC_lt_top : C_inner < ⊤ := by
        dsimp only [C_inner]; rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
          (fun m ↦ mul_nonneg (mul_nonneg hμ.const_pos.le (Real.rpow_nonneg hr_min_pos.le _))
            (pow_nonneg hq0 m)) ((summable_geometric_of_lt_one hq0 hq1).mul_left _)]
        exact ENNReal.mul_lt_top (ENNReal.natCast_ne_top n).lt_top ENNReal.ofReal_lt_top
      have hinner_le (ω' : Fin n → (ℕ → ι)) : ∫⁻ x : ℕ → ι, B_last (x, ω') ∂μ ≤ C_inner := by
        have hae_ne : ∀ᵐ x ∂μ, ∀ j : Fin n, x ≠ ω' j := by
          rw [ae_all_iff]; intro j; rw [ae_iff, show {x : ℕ → ι | ¬ x ≠ ω' j} = {ω' j} by ext; simp]
          exact hμ.measure_singleton_eq_zero hr0 hr1 (ω' j)
        have hae_bound : ∀ᵐ x ∂μ, B_last (x, ω') ≤ ∑' m : ℕ, ∑ j : Fin n,
            (PiNat.wordCylinder (seqRestrict (ω' j) m)).indicator (fun _ ↦ ENNReal.ofReal
              (r_min ^ (-β) * (wordProd r (seqRestrict (ω' j) m)) ^ (-β))) x := by
          filter_upwards [hae_ne] with x hx_ne
          let ω := e (x, ω')
          have hω_last : ω (Fin.last n) = x :=
            Fin.insertNth_apply_same (α := fun _ ↦ ℕ → ι) (Fin.last n) x ω'
          have hω_cast (j : Fin n) : ω j.castSucc = ω' j := by
            change (Fin.last n).insertNth (α := fun _ ↦ ℕ → ι) x ω' j.castSucc = ω' j
            rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
          have hd_pos : 0 < splitDepth ω (Fin.last n) := splitDepth_pos_of_forall_lt_ne hn
            fun i hi ↦ by
              let j : Fin n := ⟨i.1, hi⟩
              have hij : j.castSucc = i := Fin.ext rfl
              rw [hω_last, ← hij, hω_cast j]; exact hx_ne j
          let m : ℕ := splitDepth ω (Fin.last n) - 1
          obtain ⟨i, hi_lt, hseq_m⟩ := exists_lt_seqRestrict_eq_of_lt_splitDepth (ω := ω)
            (k := Fin.last n) (m := m) (by omega)
          let j : Fin n := ⟨i.1, hi_lt⟩
          have hij : j.castSucc = i := Fin.ext rfl
          rw [hω_last, ← hij, hω_cast j] at hseq_m
          have hx_cyl : x ∈ PiNat.wordCylinder (seqRestrict (ω' j) m) := by
            rw [← hseq_m, PiNat.mem_wordCylinder_iff]; intro l _; simp [seqRestrict_eq_ofFn_fin]
          have hwp_ge : r_min * wordProd r (seqRestrict (ω' j) m) ≤
              wordProd r (splitWord ω (Fin.last n)) := by
            rw [splitWord_def, ← Nat.sub_add_cancel hd_pos, hω_last, seqRestrict_succ_append,
              wordProd_append, wordProd_singleton, hseq_m, mul_comm]
            exact mul_le_mul_of_nonneg_left (Finset.inf'_le r (Finset.mem_univ (x m)))
              (wordProd_pos hr0 _).le
          have hpos_lhs := mul_pos hr_min_pos (wordProd_pos hr0 (seqRestrict (ω' j) m))
          have hrpow_le : (wordProd r (splitWord ω (Fin.last n))) ^ (-β) ≤
              r_min ^ (-β) * (wordProd r (seqRestrict (ω' j) m)) ^ (-β) := by
            rw [← Real.mul_rpow hr_min_pos.le (wordProd_pos hr0 _).le (z := -β),
              Real.rpow_neg (wordProd_pos hr0 _).le, Real.rpow_neg hpos_lhs.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hpos_lhs β)
              (Real.rpow_le_rpow hpos_lhs.le hwp_ge hβ0)
          let term : ℕ → Fin n → ℝ≥0∞ := fun l k ↦
            (PiNat.wordCylinder (seqRestrict (ω' k) l)).indicator (fun _ ↦ ENNReal.ofReal
              (r_min ^ (-β) * (wordProd r (seqRestrict (ω' k) l)) ^ (-β))) x
          exact (show B_last (x, ω') ≤ term m j by
            dsimp only [term]; rw [Set.indicator_of_mem hx_cyl]
            exact ENNReal.ofReal_le_ofReal hrpow_le).trans
            ((Finset.single_le_sum (f := term m) (fun _ _ ↦ bot_le) (Finset.mem_univ j)).trans
              (le_tsum (fun l ↦ ∑ k : Fin n, term l k) m))
        refine (lintegral_mono_ae hae_bound).trans ?_
        rw [lintegral_tsum (fun m ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦
          (measurable_const.indicator (PiNat.measurableSet_wordCylinder _)).aemeasurable)]
        dsimp only [C_inner]; gcongr with m
        rw [lintegral_finsetSum _ fun j _ ↦
          measurable_const.indicator (PiNat.measurableSet_wordCylinder _)]
        refine (Finset.sum_le_sum (g := fun _ : Fin n ↦
          ENNReal.ofReal (K * r_min ^ (-β) * q_geom ^ m)) fun j _ ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
        rw [lintegral_indicator (PiNat.measurableSet_wordCylinder _), setLIntegral_const]
        let w := seqRestrict (ω' j) m
        have hw_pos : 0 < wordProd r w := wordProd_pos hr0 w
        refine (mul_le_mul_right (hμ.measure_wordCylinder_le w) _).trans ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hr_min_pos.le _)
          (Real.rpow_nonneg hw_pos.le _)), show (r_min ^ (-β) * (wordProd r w) ^ (-β)) *
            (K * (wordProd r w) ^ s') = K * r_min ^ (-β) *
              ((wordProd r w) ^ s' * (wordProd r w) ^ (-β)) by ring,
          ← Real.rpow_add hw_pos, ← sub_eq_add_neg]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow hw_pos.le (by simpa [w] using hwp_le_pow w)
            (sub_pos.mpr hβs).le).trans_eq ?_)
          (mul_nonneg hμ.const_pos.le (Real.rpow_nonneg hr_min_pos.le _)))
        dsimp only [q_geom]; rw [← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul hr_max_pos.le, ← Real.rpow_mul hr_max_pos.le, mul_comm]
      have hprod_split (q : (ℕ → ι) × (Fin n → (ℕ → ι))) :
          (∏ k : Fin (n + 1), ENNReal.ofReal ((wordProd r (splitWord (e q) k)) ^ (-β))) =
            A q.2 * B_last q := by
        rw [Fin.prod_univ_castSucc]; congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [e]; rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
        change ENNReal.ofReal ((wordProd r (splitWord
          ((Fin.last n).insertNth (α := fun _ ↦ ℕ → ι) q.1 q.2) j.castSucc)) ^ (-β)) = _
        rw [splitWord_insertNth_last_castSucc]
      rw [← he_mp.lintegral_comp_emb e.measurableEmbedding]; simp_rw [hprod_split]
      have hAB_meas : Measurable (fun a : (ℕ → ι) × (Fin n → (ℕ → ι)) ↦ A a.2 * B_last a) :=
        (hA_meas.comp measurable_snd).mul hB_meas
      rw [lintegral_prod_symm _ hAB_meas.aemeasurable]
      exact ((lintegral_congr fun ω' ↦ lintegral_const_mul (A ω')
        (hB_meas.comp (measurable_id.prodMk measurable_const))).trans_le
        ((lintegral_mono fun ω' ↦ mul_le_mul_right (hinner_le ω') (A ω')).trans_eq
          (lintegral_mul_const C_inner hA_meas))).trans_lt (ENNReal.mul_lt_top ih hC_lt_top)

/-- **Iterated symbolic negative-moment finiteness**: under
`Dynamics.HasSymbolicLocalDimGt r K s' μ`, for every $p \in \mathbb{N}$ and $0 \le \beta < s'$,
the $\mu^p$-integral of $\prod_{0 < k} r_{v_k}^{-\beta}$ is strictly finite. -/
theorem lintegral_prod_splitWord_rpow_neg_lt_top [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    (p : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβs : β < s') :
    ∫⁻ ω : Fin p → (ℕ → ι),
        (∏ k ∈ Finset.univ.filter (fun k : Fin p ↦ 0 < k.1),
          ENNReal.ofReal ((wordProd r (splitWord ω k)) ^ (-β)))
        ∂(Measure.pi fun _ : Fin p ↦ μ) < ⊤ := by
  simp_rw [prod_splitWord_filter_pos_eq _ (fun w ↦ ENNReal.ofReal ((wordProd r w) ^ (-β)))
    (by simp)]
  exact lintegral_prod_univ_splitWord_rpow_neg_lt_top hr0 hr1 hμ p hβ0 hβs

end SymbolicSplitTree

/-! ### Section 3: Almost-Sure Absolute Continuity and $L^2$ Density (Proposition 2.3) -/

section PropositionL2

private lemma lintegral_rpow_mul_div_one_add_abs_rpow_lt_top {C M α : ℝ}
    (hα0 : 0 ≤ α) (hαM : 1 + α < M) :
    ∫⁻ u : ℝ, ENNReal.ofReal (|u| ^ α * (C / (1 + |u|) ^ M)) ∂volume < ⊤ := by
  let B : ℝ := max C 0
  let g : ℝ → ℝ := fun u ↦ B * (1 + ‖u‖) ^ (-(M - α))
  have hg_int : Integrable g volume := by
    refine (integrable_one_add_norm (E := ℝ) ?_).const_mul B
    rw [Module.finrank_self, Nat.cast_one]; linarith
  refine (lintegral_mono fun u ↦ ?_).trans_lt hg_int.2
  have h1pos : 0 < 1 + |u| := by positivity
  have hreal : |u| ^ α * (C / (1 + |u|) ^ M) ≤ g u :=
    calc |u| ^ α * (C / (1 + |u|) ^ M)
        ≤ |u| ^ α * (B / (1 + |u|) ^ M) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_max_left C 0)
            (Real.rpow_nonneg h1pos.le M)) (Real.rpow_nonneg (abs_nonneg u) α)
      _ ≤ (1 + |u|) ^ α * (B / (1 + |u|) ^ M) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg u) (by linarith) hα0)
            (div_nonneg (le_max_right C 0) (Real.rpow_nonneg h1pos.le M))
      _ = B * (1 + ‖u‖) ^ (-(M - α)) := by
          rw [mul_div_left_comm, ← Real.rpow_sub h1pos, Real.norm_eq_abs,
            show α - M = -(M - α) by ring]
  exact (ENNReal.ofReal_le_ofReal hreal).trans
    ((ENNReal.ofReal_le_ofReal (le_abs_self (g u))).trans_eq (Real.eNorm_eq_ofReal_abs (g u)).symm)

private lemma lintegral_rpow_div_one_add_mul_abs_rpow_eq {C M α a : ℝ} (ha : 0 < a) :
    ∫⁻ η : ℝ, ENNReal.ofReal (|a * η| ^ α * (C / (1 + |a * η|) ^ M)) ∂volume =
      ENNReal.ofReal a⁻¹ * ∫⁻ u : ℝ, ENNReal.ofReal (|u| ^ α * (C / (1 + |u|) ^ M)) ∂volume := by
  let f : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (|u| ^ α * (C / (1 + |u|) ^ M))
  have hf : Measurable f := by fun_prop
  rw [← lintegral_map hf (measurable_const_mul a), Real.map_volume_mul_left ha.ne',
    abs_of_pos (inv_pos.mpr ha), lintegral_smul_measure, smul_eq_mul]

/-- Almost-sure absolute continuity with $L^2(\mathbb{R})$ Radon–Nikodym density on the bounded
perturbation cube: if $\mu$ satisfies `Dynamics.HasSymbolicLocalDimGt r K s' μ`, $\Theta$ is
supported in $[-B, B]$, and `Dynamics.HasFourierPowerDecay C M θLaw` holds with $1 < M$, then for
`Dynamics.boundedTreeMeasure`-almost every $\underline{\Theta}$ the projected measure
$\nu_{\underline{\Theta}}$ is absolutely continuous with respect to Lebesgue measure and has
Radon–Nikodym derivative in $L^2(\mathbb{R})$. -/
theorem ae_boundedTreeMeasure_absolutelyContinuous_and_memLp_rnDeriv_two {ι : Type*} [Finite ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    {B C M : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (hθ : HasFourierPowerDecay C M θLaw) (hM : 1 < M) :
    ∀ᵐ Θ ∂boundedTreeMeasure (B := B) ι θLaw,
      randomProjMeasure r t μ (coeBoundedPerturb Θ) ≪ volume ∧
        MemLp (fun x : ℝ ↦
          ((randomProjMeasure r t μ (coeBoundedPerturb Θ)).rnDeriv volume x).toReal) 2 volume := by
  classical
  let P := boundedTreeMeasure (B := B) ι θLaw
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_boundedTreeMeasure ι hsupp
  have hμ_fin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  let Μ2 : Measure (Fin 2 → (ℕ → ι)) := Measure.pi fun _ : Fin 2 ↦ μ
  let ν : BoundedPerturbSpace ι B → Measure ℝ := fun Θ ↦
    randomProjMeasure r t μ (coeBoundedPerturb Θ)
  have hν_fin (Θ : BoundedPerturbSpace ι B) : IsFiniteMeasure (ν Θ) := by
    dsimp only [ν]; rw [randomProjMeasure_def]; infer_instance
  let sqCF : BoundedPerturbSpace ι B × ℝ → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (‖charFun (ν q.1) q.2‖ ^ 2)
  have hsq_meas : Measurable sqCF :=
    (((measurable_charFun_randomProjMeasure hr0 hr1 μ).norm).pow_const 2).ennreal_ofReal
  have hpoint_η (η : ℝ) : ∫⁻ Θ, sqCF (Θ, η) ∂P ≤ ∫⁻ ω : Fin 2 → (ℕ → ι),
      ENNReal.ofReal (C / (1 + |wordProd r (splitWord ω 1) * η|) ^ M) ∂Μ2 := by
    have hsq_int : Integrable (fun Θ ↦ ‖charFun (ν Θ) η‖ ^ 2) P := by
      refine (integrable_const ((μ.real Set.univ) ^ 2)).mono'
        (((measurable_charFun_randomProjMeasure hr0 hr1 μ).comp
          (measurable_id.prodMk measurable_const)).norm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun Θ ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_charFun_le η).trans_eq ?_) 2
      dsimp only [ν]; rw [randomProjMeasure_def, map_measureReal_apply
        (measurable_randomCodingMap_of_bdd hr0 hr1 (abs_coeBoundedPerturb_le Θ))
        MeasurableSet.univ, Set.preimage_univ]
    have hprod_eq (Θ : BoundedPerturbSpace ι B) :
        (∏ k : Fin 2, charFun (ν Θ) (![η, -η] k)) = ((‖charFun (ν Θ) η‖ ^ 2 : ℝ) : ℂ) := by
      rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        charFun_neg, Complex.mul_conj', Complex.ofReal_pow]
    have hlhs : ∫⁻ Θ, sqCF (Θ, η) ∂P = ENNReal.ofReal
        (1 * ‖∫ Θ, (∏ k : Fin 2, charFun (ν Θ) (![η, -η] k)) ∂P‖) := by
      dsimp only [sqCF]; rw [one_mul, ← ofReal_integral_eq_lintegral_ofReal hsq_int
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
      simp_rw [hprod_eq]; rw [integral_complex_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hae_inj : ∀ᵐ ω ∂Μ2, Function.Injective ω := by
      rw [ae_iff]; exact hμ.measure_pi_not_injective_eq_zero hr0 hr1 2
    refine (hlhs ▸ ofReal_mul_norm_integral_prod_charFun_le hr0 hr1 μ hsupp ![η, -η]
      zero_le_one).trans (lintegral_mono_ae ?_)
    filter_upwards [hae_inj] with ω hω; rw [one_mul]; refine ENNReal.ofReal_le_ofReal ?_
    have hb := norm_integral_exp_sum_randomCodingMap_le_prod (t := t) hr0 hr1 hsupp ω ![η, -η]
      {splitWord ω 1}
    rw [Finset.prod_singleton, show Finset.univ.filter
        (fun k : Fin 2 ↦ seqRestrict (ω k) (splitWord ω 1).length = splitWord ω 1) = {1} by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, length_splitWord,
        Finset.mem_singleton]
      fin_cases k
      · simp only [Fin.zero_eta, zero_ne_one, iff_false]
        exact fun h0 ↦ notMem_splitCluster_of_lt hω Fin.zero_lt_one (mem_splitCluster_iff.mpr h0)
      · simp [splitWord_def],
      Finset.sum_singleton, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hb
    exact hb.trans ((hθ.norm_charFun_le _).trans_eq (by rw [mul_neg, abs_neg]))
  have hrhs_meas : Measurable (fun q : ℝ × (Fin 2 → (ℕ → ι)) ↦
      ENNReal.ofReal (C / (1 + |wordProd r (splitWord q.2 1) * q.1|) ^ M)) :=
    (measurable_const.div ((measurable_const.add (continuous_abs.measurable.comp
      (((measurable_wordProd_splitWord r 1).comp measurable_snd).mul measurable_fst))).pow_const
      M)).ennreal_ofReal
  have htot_lt_top : ∫⁻ Θ, (∫⁻ η : ℝ, sqCF (Θ, η) ∂volume) ∂P < ⊤ := by
    calc ∫⁻ Θ, (∫⁻ η : ℝ, sqCF (Θ, η) ∂volume) ∂P
        ≤ ∫⁻ η : ℝ, (∫⁻ ω,
            ENNReal.ofReal (C / (1 + |wordProd r (splitWord ω 1) * η|) ^ M) ∂Μ2) ∂volume :=
          (lintegral_lintegral_swap hsq_meas.aemeasurable).trans_le (lintegral_mono hpoint_η)
      _ = (∫⁻ ω, (∏ k ∈ Finset.univ.filter (fun k : Fin 2 ↦ 0 < k.1),
            ENNReal.ofReal ((wordProd r (splitWord ω k)) ^ (-(1 : ℝ)))) ∂Μ2) *
            ∫⁻ u : ℝ, ENNReal.ofReal (C / (1 + |u|) ^ M) ∂volume := by
          rw [lintegral_lintegral_swap hrhs_meas.aemeasurable]
          have h1 (ω : Fin 2 → (ℕ → ι)) :
              ∫⁻ η : ℝ, ENNReal.ofReal (C / (1 + |wordProd r (splitWord ω 1) * η|) ^ M) ∂volume =
                ENNReal.ofReal (wordProd r (splitWord ω 1))⁻¹ *
                  ∫⁻ u : ℝ, ENNReal.ofReal (C / (1 + |u|) ^ M) ∂volume := by
            simpa using lintegral_rpow_div_one_add_mul_abs_rpow_eq (C := C) (M := M) (α := 0)
              (wordProd_pos hr0 (splitWord ω 1))
          simp_rw [h1]
          have hinv_m : Measurable (fun ω : Fin 2 → (ℕ → ι) ↦
              ENNReal.ofReal (wordProd r (splitWord ω 1))⁻¹) :=
            ((measurable_wordProd_splitWord r 1).inv).ennreal_ofReal
          rw [lintegral_mul_const _ hinv_m]
          refine congrArg (· * _) (lintegral_congr fun ω ↦ ?_)
          have hfilt2 : Finset.univ.filter (fun k : Fin 2 ↦ 0 < k.1) = {1} := by
            ext k; fin_cases k <;> simp
          rw [hfilt2, Finset.prod_singleton, Real.rpow_neg_one]
      _ < ⊤ := by
          have h1d_lt := lintegral_rpow_mul_div_one_add_abs_rpow_lt_top (C := C) (M := M) (α := 0)
            le_rfl (by linarith)
          exact ENNReal.mul_lt_top
            (lintegral_prod_splitWord_rpow_neg_lt_top hr0 hr1 hμ 2 zero_le_one hμ.one_lt)
            (by simpa using h1d_lt)
  filter_upwards [ae_lt_top (Measurable.lintegral_prod_right hsq_meas) htot_lt_top.ne] with Θ hΘ_lt
  have hmemLp_cf : MemLp (charFun (ν Θ)) 2 volume :=
    memLp_charFun_two_iff_integrable_norm_sq.mpr
      ⟨(((measurable_charFun_randomProjMeasure hr0 hr1 μ).comp
        (measurable_const.prodMk measurable_id)).norm.pow_const 2).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).mpr hΘ_lt⟩
  exact ⟨absolutelyContinuous_of_memLp_charFun_two hmemLp_cf,
    memLp_rnDeriv_of_memLp_charFun_two hmemLp_cf⟩

/-- Almost-sure absolute continuity with $L^2(\mathbb{R})$ Radon–Nikodym density under
`Dynamics.treePerturbMeasure`: if $\mu$ satisfies `Dynamics.HasSymbolicLocalDimGt r K s' μ` and
$\Theta$ has compactly supported law with `Dynamics.HasFourierPowerDecay C M θLaw` for some
$1 < M$, then $\nu_{\underline{\Theta}}$ is almost surely absolutely continuous with respect to
Lebesgue measure with $L^2(\mathbb{R})$ Radon–Nikodym derivative. -/
theorem ae_treePerturbMeasure_absolutelyContinuous_and_memLp_rnDeriv_two {ι : Type*} [Finite ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    {C M : ℝ} {θLaw : Measure ℝ} (hcs : HasCompactSupportLaw θLaw)
    (hθ : HasFourierPowerDecay C M θLaw) (hM : 1 < M) :
    ∀ᵐ Θ ∂treePerturbMeasure ι θLaw,
      randomProjMeasure r t μ Θ ≪ volume ∧
        MemLp (fun x : ℝ ↦ ((randomProjMeasure r t μ Θ).rnDeriv volume x).toReal) 2 volume := by
  have hprob : IsProbabilityMeasure θLaw := hcs.isProbabilityMeasure
  obtain ⟨B, _, hsupp⟩ := hcs.exists_Icc_compl_eq_zero
  exact ae_treePerturbMeasure_of_ae_boundedTreeMeasure hsupp
    (ae_boundedTreeMeasure_absolutelyContinuous_and_memLp_rnDeriv_two hr0 hr1 hμ hsupp hθ hM)

/-- Specialization of `Dynamics.ae_treePerturbMeasure_absolutelyContinuous_and_memLp_rnDeriv_two`
under the standing inequality $s' \le M$ (since $1 < s'$ implies $1 < M$). -/
theorem ae_treePerturbMeasure_absolutelyContinuous_and_memLp_rnDeriv_two_of_le {ι : Type*}
    [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    {C M : ℝ} {θLaw : Measure ℝ} (hcs : HasCompactSupportLaw θLaw)
    (hθ : HasFourierPowerDecay C M θLaw) (hsM : s' ≤ M) :
    ∀ᵐ Θ ∂treePerturbMeasure ι θLaw,
      randomProjMeasure r t μ Θ ≪ volume ∧
        MemLp (fun x : ℝ ↦ ((randomProjMeasure r t μ Θ).rnDeriv volume x).toReal) 2 volume :=
  ae_treePerturbMeasure_absolutelyContinuous_and_memLp_rnDeriv_two hr0 hr1 hμ hcs hθ
    (hμ.one_lt.trans_le hsM)

end PropositionL2

/-! ### Section 4: Upper-Triangular Peeling and Master $p$-Point Weighted Fourier Moment Bound -/

section MasterMomentBound

/-- **Upper-triangular Lebesgue change of variables on $\mathbb{R}^p$**: if $c_k > 0$ and
$S_k \subseteq \mathrm{Fin}\,p$ satisfies $k \in S_k$ and $j \notin S_k$ for all $j < k$, then
pulling back any measurable $F : (\mathrm{Fin}\,p \to \mathbb{R}) \to \mathbb{R}_{\ge 0}^\infty$
along $\xi \mapsto (c_k \sum_{\ell \in S_k} \xi_\ell)_k$ scales the Lebesgue `lintegral` by
$\prod_k c_k^{-1}$. -/
theorem lintegral_comp_upperTriangular_fin {p : ℕ} {c : Fin p → ℝ} (hc : ∀ k, 0 < c k)
    {S : Fin p → Finset (Fin p)} (hS_diag : ∀ k, k ∈ S k) (hS_lt : ∀ k j, j < k → j ∉ S k)
    {F : (Fin p → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ξ : Fin p → ℝ, F (fun k ↦ c k * ∑ ℓ ∈ S k, ξ ℓ) ∂volume =
      (∏ k : Fin p, ENNReal.ofReal (c k)⁻¹) * ∫⁻ η : Fin p → ℝ, F η ∂volume := by
  let A : Matrix (Fin p) (Fin p) ℝ := fun k ℓ ↦ if ℓ ∈ S k then c k else 0
  have hdet : A.det = ∏ k : Fin p, c k :=
    (Matrix.det_of_isUpperTriangular fun k j hjk ↦ ite_eq_right (hS_lt k j hjk)).trans
      (Finset.prod_congr rfl fun k _ ↦ ite_eq_left (hS_diag k))
  have hdet_pos : 0 < A.det := hdet ▸ Finset.prod_pos fun k _ ↦ hc k
  have hlin (ξ : Fin p → ℝ) : (fun k ↦ c k * ∑ ℓ ∈ S k, ξ ℓ) = Matrix.toLin' A ξ := by
    ext k; rw [Matrix.toLin'_apply, Matrix.mulVec_apply_eq_sum]
    simp [A, Finset.mul_sum]
  simp_rw [hlin]
  rw [← lintegral_map hF (LinearMap.continuous_on_pi _).measurable,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_pos.ne', lintegral_smul_measure, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hdet_pos), hdet, ← Finset.prod_inv_distrib,
    ENNReal.ofReal_prod_of_nonneg fun k _ ↦ inv_nonneg.mpr (hc k).le]

private lemma lintegral_fintype_prod_ennreal {p : ℕ} {f : Fin p → ℝ → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) :
    ∫⁻ η : Fin p → ℝ, (∏ k : Fin p, f k (η k)) ∂volume =
      ∏ k : Fin p, ∫⁻ u : ℝ, f k u ∂volume := by
  induction p with
  | zero => simp [MeasureTheory.volume_pi, Measure.pi_empty_univ]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have he_mp : MeasurePreserving e (volume.prod (volume : Measure (Fin n → ℝ))) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    let gt : (Fin n → ℝ) → ℝ≥0∞ := fun y ↦ ∏ j : Fin n, f (Fin.succ j) (y j)
    have hgt : Measurable gt :=
      Finset.measurable_prod _ fun j _ ↦ (hf (Fin.succ j)).comp (measurable_pi_apply j)
    rw [← he_mp.lintegral_comp_emb e.measurableEmbedding, show (fun q : ℝ × (Fin n → ℝ) ↦
        ∏ k : Fin (n + 1), f k (e q k)) = fun q ↦ f 0 q.1 * gt q.2 by
      ext q; rw [Fin.prod_univ_succ]; simp [gt, e, MeasurableEquiv.piFinSuccAbove_symm_apply],
      lintegral_prod_mul (hf 0).aemeasurable hgt.aemeasurable,
      ih (fun j ↦ hf (Fin.succ j)), Fin.prod_univ_succ]

private lemma rpow_finset_sum_le {α : Type*} {J : Finset α} (hJ : J.Nonempty) {a : α → ℝ}
    (ha : ∀ i ∈ J, 0 ≤ a i) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (∑ i ∈ J, a i) ^ γ ≤ ∑ i ∈ J, (a i) ^ γ := by
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s his hs ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    refine (Real.rpow_add_le_add_rpow (ha i (Finset.mem_cons_self i s))
      (Finset.sum_nonneg fun j hj ↦ ha j (Finset.mem_cons.mpr (Or.inr hj))) hγ0 hγ1).trans ?_
    gcongr; exact ih fun j hj ↦ ha j (Finset.mem_cons.mpr (Or.inr hj))

private lemma prod_rpow_abs_le_sum_splitTree
    {ι : Type*} {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {p : ℕ} {ω : Fin p → (ℕ → ι)} (hω : Function.Injective ω)
    (ξ : Fin p → ℝ) :
    let c : Fin p → ℝ := fun m ↦ wordProd r (splitWord ω m)
    let T : (Fin p → ℝ) → (Fin p → ℝ) := fun ξ m ↦ c m * ∑ ℓ ∈ splitCluster ω m, ξ ℓ
    let J : Fin p → Finset (Fin p) := fun k ↦ insert k (splitChildren ω k)
    let mult : (Fin p → Fin p) → Fin p → ℕ := fun φ m ↦
      (Finset.univ.filter (fun k : Fin p ↦ φ k = m)).card
    (∏ k : Fin p, |ξ k| ^ γ) ≤ (∏ m : Fin p, (c m) ^ (-(2 * γ))) *
      ∑ φ ∈ Fintype.piFinset J, ∏ m : Fin p, |T ξ m| ^ (γ * (mult φ m : ℝ)) := by
  classical
  intro c T J mult
  have hc_pos (m : Fin p) : 0 < c m := wordProd_pos hr0 _
  have hwp_le1 (w : Word ι) : wordProd r w ≤ 1 := by
    induction w with
    | nil => simp
    | cons a u ih =>
      rw [wordProd_cons]
      exact (mul_le_mul (hr1 a).le ih (wordProd_pos hr0 u).le zero_le_one).trans_eq (one_mul 1)
  have hmult_le2 {φ : Fin p → Fin p} (hφ : φ ∈ Fintype.piFinset J) (m : Fin p) :
      mult φ m ≤ 2 := by
    have hsub : Finset.univ.filter (fun k : Fin p ↦ φ k = m) ⊆ {m, splitParent ω m} := by
      intro k hk; obtain ⟨-, rfl⟩ := Finset.mem_filter.mp hk
      rcases Finset.mem_insert.mp ((Fintype.mem_piFinset.mp hφ) k) with heq | hch
      · exact Finset.mem_insert.mpr (Or.inl heq.symm)
      · exact Finset.mem_insert.mpr (Or.inr
          (Finset.mem_singleton.mpr (mem_splitChildren_iff.mp hch).2.symm))
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  have hξ_le (k : Fin p) : |ξ k| ^ γ ≤ ∑ m ∈ J k, (c m) ^ (-γ) * |T ξ m| ^ γ := by
    have hinv (m : Fin p) : ∑ ℓ ∈ splitCluster ω m, ξ ℓ = (c m)⁻¹ * T ξ m := by
      dsimp only [T]; rw [← mul_assoc, inv_mul_cancel₀ (hc_pos m).ne', one_mul]
    have htel : ξ k = (c k)⁻¹ * T ξ k - ∑ m ∈ splitChildren ω k, (c m)⁻¹ * T ξ m := by
      have h1 := eq_sum_splitCluster_sub_sum_splitChildren hω ξ k; rw [hinv k] at h1
      exact h1.trans (congrArg _ (Finset.sum_congr rfl fun m _ ↦ hinv m))
    have habs_le : |ξ k| ≤ ∑ m ∈ J k, (c m)⁻¹ * |T ξ m| := by
      rw [htel]; refine (abs_sub _ _).trans ?_; dsimp only [J]
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hc_pos k)),
        Finset.sum_insert (notMem_splitChildren_self ω k)]
      refine add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) _
      exact Finset.sum_congr rfl fun m _ ↦ by rw [abs_mul, abs_of_pos (inv_pos.mpr (hc_pos m))]
    exact ((Real.rpow_le_rpow (abs_nonneg _) habs_le hγ0).trans
      (rpow_finset_sum_le (Finset.insert_nonempty k _)
        (fun m _ ↦ mul_nonneg (inv_nonneg.mpr (hc_pos m).le) (abs_nonneg _)) hγ0 hγ1)).trans_eq
      (Finset.sum_congr rfl fun m _ ↦ by
        rw [Real.mul_rpow (inv_nonneg.mpr (hc_pos m).le) (abs_nonneg _),
          Real.inv_rpow (hc_pos m).le, ← Real.rpow_neg (hc_pos m).le])
  refine ((Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    fun k _ ↦ hξ_le k).trans_eq (Finset.prod_univ_sum J _)).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun φ hφ ↦ ?_
  rw [← Finset.prod_fiberwise_of_maps_to (g := φ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hfib (m : Fin p) :
      (∏ k ∈ Finset.univ.filter (fun k : Fin p ↦ φ k = m),
        ((c (φ k)) ^ (-γ) * |T ξ (φ k)| ^ γ)) =
        ((c m) ^ (-γ)) ^ (mult φ m) * |T ξ m| ^ (γ * (mult φ m : ℝ)) := by
    rw [Finset.prod_congr rfl (fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2] :
      ∀ k ∈ Finset.univ.filter (fun k ↦ φ k = m),
        (c (φ k)) ^ (-γ) * |T ξ (φ k)| ^ γ = (c m) ^ (-γ) * |T ξ m| ^ γ),
      Finset.prod_const, show (Finset.univ.filter _).card = mult φ m from rfl,
      mul_pow, ← Real.rpow_natCast (|T ξ m| ^ γ), ← Real.rpow_mul (abs_nonneg _)]
  simp_rw [hfib, Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀
    (fun m _ ↦ pow_nonneg (Real.rpow_nonneg (hc_pos m).le _) _) fun m _ ↦ ?_)
    (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hc_pos m).le]
  have hd : (mult φ m : ℝ) ≤ 2 := by exact_mod_cast hmult_le2 hφ m
  exact Real.rpow_le_rpow_of_exponent_ge (hc_pos m) (hwp_le1 _) (by nlinarith)

private lemma lintegral_prod_rpow_mul_norm_exp_sum_le
    {ι : Type*} [Finite ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {B C M : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (hθ : HasFourierPowerDecay C M θLaw)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {p : ℕ} {ω : Fin p → (ℕ → ι)} (hω : Function.Injective ω) :
    let I1 : ℝ → ℝ≥0∞ := fun α ↦
      ∫⁻ u : ℝ, ENNReal.ofReal (|u| ^ α * (C / (1 + |u|) ^ M)) ∂volume
    ∫⁻ ξ : Fin p → ℝ,
        ENNReal.ofReal ((∏ k : Fin p, |ξ k| ^ γ) *
          ‖∫ Θ : BoundedPerturbSpace ι B,
            Complex.exp ((∑ k : Fin p,
              ξ k * randomCodingMap r t (coeBoundedPerturb Θ) (ω k) : ℝ) * Complex.I)
            ∂boundedTreeMeasure (B := B) ι θLaw‖) ∂volume ≤
      (∏ m : Fin p, ENNReal.ofReal ((wordProd r (splitWord ω m)) ^ (-(1 + 2 * γ)))) *
        ((p ^ p : ℕ) * (max (max (I1 0) (I1 γ)) (I1 (2 * γ))) ^ p) := by
  classical
  intro I1
  let P := boundedTreeMeasure (B := B) ι θLaw
  let Imax : ℝ≥0∞ := max (max (I1 0) (I1 γ)) (I1 (2 * γ))
  let K_freq : ℝ≥0∞ := (p ^ p : ℕ) * Imax ^ p
  let c : Fin p → ℝ := fun m ↦ wordProd r (splitWord ω m)
  have hc_pos (m : Fin p) : 0 < c m := wordProd_pos hr0 _
  let T : (Fin p → ℝ) → (Fin p → ℝ) := fun ξ m ↦ c m * ∑ ℓ ∈ splitCluster ω m, ξ ℓ
  let J : Fin p → Finset (Fin p) := fun k ↦ insert k (splitChildren ω k)
  let mult : (Fin p → Fin p) → Fin p → ℕ := fun φ m ↦
    (Finset.univ.filter (fun k : Fin p ↦ φ k = m)).card
  have hmult_le2 {φ : Fin p → Fin p} (hφ : φ ∈ Fintype.piFinset J) (m : Fin p) :
      mult φ m ≤ 2 := by
    have hsub : Finset.univ.filter (fun k : Fin p ↦ φ k = m) ⊆ {m, splitParent ω m} := by
      intro k hk; obtain ⟨-, rfl⟩ := Finset.mem_filter.mp hk
      rcases Finset.mem_insert.mp ((Fintype.mem_piFinset.mp hφ) k) with heq | hch
      · exact Finset.mem_insert.mpr (Or.inl heq.symm)
      · exact Finset.mem_insert.mpr (Or.inr
          (Finset.mem_singleton.mpr (mem_splitChildren_iff.mp hch).2.symm))
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  let f1 : (Fin p → Fin p) → Fin p → ℝ → ℝ≥0∞ := fun φ m u ↦
    ENNReal.ofReal (|u| ^ (γ * (mult φ m : ℝ)) * (C / (1 + |u|) ^ M))
  have hf1_meas (φ : Fin p → Fin p) (m : Fin p) : Measurable (f1 φ m) := by
    dsimp only [f1]; fun_prop
  let P_η : (Fin p → Fin p) → (Fin p → ℝ) → ℝ≥0∞ := fun φ η ↦ ∏ m : Fin p, f1 φ m (η m)
  have hP_meas (φ : Fin p → Fin p) : Measurable (P_η φ) :=
    Finset.measurable_prod _ fun m _ ↦ (hf1_meas φ m).comp (measurable_pi_apply m)
  let F_η : (Fin p → ℝ) → ℝ≥0∞ := fun η ↦ ∑ φ ∈ Fintype.piFinset J, P_η φ η
  have hF_meas : Measurable F_η := Finset.measurable_sum _ fun φ _ ↦ hP_meas φ
  have hpoint_ξ (ξ : Fin p → ℝ) :
      ENNReal.ofReal ((∏ k : Fin p, |ξ k| ^ γ) *
        ‖∫ Θ : BoundedPerturbSpace ι B,
          Complex.exp ((∑ k : Fin p,
            ξ k * randomCodingMap r t (coeBoundedPerturb Θ) (ω k) : ℝ) * Complex.I) ∂P‖) ≤
      (∏ m : Fin p, ENNReal.ofReal ((c m) ^ (-(2 * γ)))) * F_η (T ξ) := by
    have hg_le :
        ‖∫ Θ : BoundedPerturbSpace ι B,
          Complex.exp ((∑ k : Fin p,
            ξ k * randomCodingMap r t (coeBoundedPerturb Θ) (ω k) : ℝ) * Complex.I) ∂P‖ ≤
        ∏ m : Fin p, (C / (1 + |T ξ m|) ^ M) := by
      have hb := norm_integral_exp_sum_randomCodingMap_le_prod (t := t) hr0 hr1 hsupp ω ξ
        (Finset.univ.image (splitWord ω))
      rw [Finset.prod_image (fun _ _ _ _ h ↦ splitWord_injective hω h)] at hb
      refine hb.trans (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun m _ ↦ ?_)
      rw [show Finset.univ.filter
          (fun k : Fin p ↦ seqRestrict (ω k) (splitWord ω m).length = splitWord ω m) =
          splitCluster ω m by ext k; simp [length_splitWord]]
      exact hθ.norm_charFun_le (T ξ m)
    have hprod_ξ := prod_rpow_abs_le_sum_splitTree hr0 hr1 hγ0 hγ1 hω ξ
    have hcomb_real : (∏ k : Fin p, |ξ k| ^ γ) *
        ‖∫ Θ : BoundedPerturbSpace ι B,
          Complex.exp ((∑ k : Fin p,
            ξ k * randomCodingMap r t (coeBoundedPerturb Θ) (ω k) : ℝ) * Complex.I) ∂P‖ ≤
        (∏ m : Fin p, (c m) ^ (-(2 * γ))) *
        ∑ φ ∈ Fintype.piFinset J, ∏ m : Fin p,
          (|T ξ m| ^ (γ * (mult φ m : ℝ)) * (C / (1 + |T ξ m|) ^ M)) := by
      refine (mul_le_mul hprod_ξ hg_le (norm_nonneg _)
        (mul_nonneg (Finset.prod_nonneg fun m _ ↦ Real.rpow_nonneg (hc_pos m).le _)
          (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
            Real.rpow_nonneg (abs_nonneg _) _))).trans_eq ?_
      rw [mul_assoc, Finset.sum_mul]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib.symm)
    have hC_nn (m : Fin p) : 0 ≤ C / (1 + |T ξ m|) ^ M :=
      div_nonneg hθ.const_pos.le (Real.rpow_nonneg (by positivity) _)
    refine (ENNReal.ofReal_le_ofReal hcomb_real).trans_eq ?_
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun m _ ↦ Real.rpow_nonneg (hc_pos m).le _),
      ENNReal.ofReal_prod_of_nonneg (fun m _ ↦ Real.rpow_nonneg (hc_pos m).le _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.prod_nonneg fun m _ ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hC_nn m))]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦
      ENNReal.ofReal_prod_of_nonneg fun m _ ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hC_nn m))
  have hF_int_le : ∫⁻ η : Fin p → ℝ, F_η η ∂volume ≤ K_freq := by
    dsimp only [F_η]; rw [lintegral_finsetSum _ fun φ _ ↦ hP_meas φ]
    have hterm_le (φ : Fin p → Fin p) (hφ : φ ∈ Fintype.piFinset J) :
        ∫⁻ η : Fin p → ℝ, P_η φ η ∂volume ≤ Imax ^ p := by
      dsimp only [P_η]; rw [lintegral_fintype_prod_ennreal (hf1_meas φ)]
      refine (Finset.prod_le_prod fun m _ ↦ ?_).trans_eq
        (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
      dsimp only [f1]; have hd := hmult_le2 hφ m; interval_cases mult φ m
      · rw [Nat.cast_zero, mul_zero]; exact le_max_of_le_left (le_max_left (I1 0) (I1 γ))
      · rw [Nat.cast_one, mul_one]; exact le_max_of_le_left (le_max_right (I1 0) (I1 γ))
      · rw [Nat.cast_two, mul_comm]; exact le_max_right (max (I1 0) (I1 γ)) (I1 (2 * γ))
    refine (Finset.sum_le_sum hterm_le).trans (le_of_eq_of_le
      (by rw [Finset.sum_const, nsmul_eq_mul]) ?_)
    dsimp only [K_freq]; gcongr
    exact_mod_cast (Finset.card_le_card (Fintype.piFinset_subset _
      (fun _ : Fin p ↦ (Finset.univ : Finset (Fin p))) fun _ ↦ Finset.subset_univ _)).trans_eq
      (by simp)
  have hFT_meas : Measurable (fun ξ : Fin p → ℝ ↦ F_η (T ξ)) :=
    hF_meas.comp (Measurable.of_eval fun m ↦ measurable_const.mul
      (Finset.measurable_sum _ fun ℓ _ ↦ measurable_pi_apply ℓ))
  calc ∫⁻ ξ : Fin p → ℝ,
        ENNReal.ofReal ((∏ k : Fin p, |ξ k| ^ γ) *
          ‖∫ Θ : BoundedPerturbSpace ι B,
            Complex.exp ((∑ k : Fin p,
              ξ k * randomCodingMap r t (coeBoundedPerturb Θ) (ω k) : ℝ) * Complex.I) ∂P‖) ∂volume
      ≤ ∫⁻ ξ : Fin p → ℝ, (∏ m : Fin p, ENNReal.ofReal ((c m) ^ (-(2 * γ)))) * F_η (T ξ)
          ∂volume := lintegral_mono hpoint_ξ
    _ = (∏ m : Fin p, ENNReal.ofReal ((c m) ^ (-(2 * γ)))) *
        ((∏ m : Fin p, ENNReal.ofReal (c m)⁻¹) * ∫⁻ η : Fin p → ℝ, F_η η ∂volume) := by
        rw [lintegral_const_mul _ hFT_meas,
          lintegral_comp_upperTriangular_fin hc_pos (mem_splitCluster_self ω)
            (fun k j hjk ↦ notMem_splitCluster_of_lt hω hjk) hF_meas]
    _ ≤ (∏ m : Fin p, ENNReal.ofReal ((c m) ^ (-(1 + 2 * γ)))) * K_freq := by
        rw [← mul_assoc, ← Finset.prod_mul_distrib, show (∏ m : Fin p,
            ENNReal.ofReal ((c m) ^ (-(2 * γ))) * ENNReal.ofReal (c m)⁻¹) =
            ∏ m : Fin p, ENNReal.ofReal ((c m) ^ (-(1 + 2 * γ))) from
          Finset.prod_congr rfl fun m _ ↦ by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hc_pos m).le _),
              ← Real.rpow_neg_one (c m), ← Real.rpow_add (hc_pos m),
              show -(2 * γ) + -1 = -(1 + 2 * γ) by ring]]
        gcongr

/-- **Master $p$-point weighted Fourier moment bound**: for any finite-alphabet contracting 1D
similarity IFS, symbolic measure $\mu$ satisfying `Dynamics.HasSymbolicLocalDimGt r K s' μ`,
perturbation law $\Theta$ supported on $[-B, B]$ satisfying `Dynamics.HasFourierPowerDecay C M
θLaw`, exponent $0 \le \gamma \le 1$ with $1 + 2\gamma < s'$ and $1 + 2\gamma < M$, and arity
$1 \le p$, the weighted $p$-point Fourier correlation $\left(\prod_{k=1}^p |\xi_k|^\gamma\right)
\left\|\int \prod_{k=1}^p \widehat{\nu}_{\underline{\Theta}}(\xi_k)\,\mathrm{d}\mathbb{P}\right\|$
is Lebesgue integrable on $\mathbb{R}^p$. -/
theorem integrable_prod_rpow_mul_norm_integral_prod_charFun_randomProjMeasure
    {ι : Type*} [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    {K s' : ℝ} {μ : Measure (ℕ → ι)} (hμ : HasSymbolicLocalDimGt r K s' μ)
    {B C M : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (hθ : HasFourierPowerDecay C M θLaw)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hsγ : 1 + 2 * γ < s') (hMγ : 1 + 2 * γ < M)
    {p : ℕ} (hp : 1 ≤ p) :
    Integrable (fun ξ : Fin p → ℝ ↦
      (∏ k : Fin p, |ξ k| ^ γ) *
        ‖∫ Θ : BoundedPerturbSpace ι B,
            (∏ k : Fin p, charFun (randomProjMeasure r t μ (coeBoundedPerturb Θ)) (ξ k))
            ∂boundedTreeMeasure (B := B) ι θLaw‖) volume := by
  cases nonempty_fintype ι; classical
  let P := boundedTreeMeasure (B := B) ι θLaw
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_boundedTreeMeasure ι hsupp
  have hμ_fin : IsFiniteMeasure μ := hμ.isFiniteMeasure
  let Μ : Measure (Fin p → (ℕ → ι)) := Measure.pi fun _ : Fin p ↦ μ
  let Ψ : (Fin p → ℝ) → ℝ := fun ξ ↦ (∏ k : Fin p, |ξ k| ^ γ) *
    ‖∫ Θ : BoundedPerturbSpace ι B,
        (∏ k : Fin p, charFun (randomProjMeasure r t μ (coeBoundedPerturb Θ)) (ξ k)) ∂P‖
  have hpi_abs (k : Fin p) : Measurable (fun ξ : Fin p → ℝ ↦ |ξ k|) :=
    continuous_abs.measurable.comp (measurable_pi_apply k)
  have hcf : Measurable (fun q : BoundedPerturbSpace ι B × (Fin p → ℝ) ↦
      ∏ k : Fin p, charFun (randomProjMeasure r t μ (coeBoundedPerturb q.1)) (q.2 k)) :=
    Finset.measurable_prod _ fun k _ ↦ (measurable_charFun_randomProjMeasure hr0 hr1 μ).comp
      (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
  have hΨ_meas : Measurable Ψ := (Finset.measurable_prod _ fun k _ ↦ (hpi_abs k).pow_const γ).mul
    (hcf.stronglyMeasurable.integral_prod_left').measurable.norm
  refine ⟨hΨ_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (norm_nonneg _))]
  let g : (Fin p → ℝ) → (Fin p → (ℕ → ι)) → ℝ := fun ξ ω ↦
    ‖∫ Θ, Complex.exp ((∑ k : Fin p,
      ξ k * randomCodingMap r t (coeBoundedPerturb Θ) (ω k) : ℝ) * Complex.I) ∂P‖
  let I1 : ℝ → ℝ≥0∞ := fun α ↦
    ∫⁻ u : ℝ, ENNReal.ofReal (|u| ^ α * (C / (1 + |u|) ^ M)) ∂volume
  let Imax : ℝ≥0∞ := max (max (I1 0) (I1 γ)) (I1 (2 * γ))
  have hImax_lt : Imax < ⊤ := max_lt
    (max_lt (lintegral_rpow_mul_div_one_add_abs_rpow_lt_top le_rfl (by linarith))
      (lintegral_rpow_mul_div_one_add_abs_rpow_lt_top hγ0 (by linarith)))
    (lintegral_rpow_mul_div_one_add_abs_rpow_lt_top (by positivity) hMγ)
  let K_freq : ℝ≥0∞ := (p ^ p : ℕ) * Imax ^ p
  have hK_freq_lt : K_freq < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top (ENNReal.pow_lt_top hImax_lt)
  have hae_ω : ∀ᵐ ω ∂Μ,
      ∫⁻ ξ : Fin p → ℝ, ENNReal.ofReal ((∏ k : Fin p, |ξ k| ^ γ) * g ξ ω) ∂volume ≤
        (∏ m : Fin p, ENNReal.ofReal ((wordProd r (splitWord ω m)) ^ (-(1 + 2 * γ)))) * K_freq := by
    have hae_inj : ∀ᵐ ω ∂Μ, Function.Injective ω := by
      rw [ae_iff]; exact hμ.measure_pi_not_injective_eq_zero hr0 hr1 p
    filter_upwards [hae_inj] with ω hω
    exact lintegral_prod_rpow_mul_norm_exp_sum_le hr0 hr1 hsupp hθ hγ0 hγ1 hω
  have hjoint_meas : Measurable (fun q : (Fin p → ℝ) × (Fin p → (ℕ → ι)) ↦
      ENNReal.ofReal ((∏ k : Fin p, |q.1 k| ^ γ) * g q.1 q.2)) :=
    (((Finset.measurable_prod _ fun k _ ↦ ((hpi_abs k).comp measurable_fst).pow_const γ).mul
      (measurable_norm_integral_exp_sum hr0 hr1 hsupp))).ennreal_ofReal
  calc ∫⁻ ξ : Fin p → ℝ, ENNReal.ofReal (Ψ ξ) ∂volume
      ≤ ∫⁻ ξ : Fin p → ℝ, ∫⁻ ω, ENNReal.ofReal ((∏ k : Fin p, |ξ k| ^ γ) * g ξ ω) ∂Μ ∂volume :=
        lintegral_mono fun ξ ↦ ofReal_mul_norm_integral_prod_charFun_le hr0 hr1 μ hsupp ξ
          (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    _ = ∫⁻ ω, ∫⁻ ξ : Fin p → ℝ, ENNReal.ofReal ((∏ k : Fin p, |ξ k| ^ γ) * g ξ ω) ∂volume ∂Μ :=
        lintegral_lintegral_swap hjoint_meas.aemeasurable
    _ ≤ ∫⁻ ω, (∏ m ∈ Finset.univ.filter (fun m : Fin p ↦ 0 < m.1),
          ENNReal.ofReal ((wordProd r (splitWord ω m)) ^ (-(1 + 2 * γ)))) * K_freq ∂Μ := by
        refine lintegral_mono_ae (hae_ω.mono fun ω hle ↦ hle.trans_eq ?_)
        congr 1; rw [← Finset.prod_sdiff (Finset.subset_univ _), Finset.prod_eq_one fun m hm ↦ ?_,
          one_mul]
        have hm0 : m = ⟨0, hp⟩ := by
          ext; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_lt,
            Nat.le_zero] at hm; exact hm
        simp [hm0, splitWord_zero ω hp]
    _ = (∫⁻ ω, (∏ m ∈ Finset.univ.filter (fun m : Fin p ↦ 0 < m.1),
          ENNReal.ofReal ((wordProd r (splitWord ω m)) ^ (-(1 + 2 * γ)))) ∂Μ) * K_freq :=
        lintegral_mul_const K_freq (Finset.measurable_prod _ fun m _ ↦
          ((measurable_wordProd_splitWord r m).pow_const _).ennreal_ofReal)
    _ < ⊤ := ENNReal.mul_lt_top
        (lintegral_prod_splitWord_rpow_neg_lt_top hr0 hr1 hμ p (by positivity) hsγ) hK_freq_lt

end MasterMomentBound

/-! ### Section 5: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma five_div_four_lt_similarityDim_three_half :
    (5 / 4 : ℝ) < similarityDim (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) := by
  rw [similarityDim_const (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_inv : -Real.log (1 / 2 : ℝ) = Real.log 2 := by rw [one_div, Real.log_inv, neg_neg]
  rw [Fintype.card_fin, Nat.cast_ofNat, hlog_inv, lt_div_iff₀ hlog2]
  have h32_81 : Real.log ((2 : ℝ) ^ (5 : ℕ)) < Real.log ((3 : ℝ) ^ (4 : ℕ)) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h32_81; push_cast at h32_81; linarith

/-- **Active non-vacuity witness for almost-sure $L^2$ absolute continuity**: on `Fin 3` with
homogeneous contraction ratios $r_i = 1/2$, arbitrary translations $t : \mathrm{Fin}\,3 \to
\mathbb{R}$, natural Bernoulli measure $\mu$, and 2-fold cardinal B-spline perturbation
`Dynamics.uniformSumLaw 2`, the projected random measure $\nu_{\underline{\Theta}}$ is almost
surely absolutely continuous with $L^2$ Radon–Nikodym density. -/
theorem ae_treePerturbMeasure_threeBranch_uniformSumLaw_two (t : Fin 3 → ℝ) :
    let r : Fin 3 → ℝ := fun _ ↦ 1 / 2
    let μ := bernoulliSymMeasure (fun i : Fin 3 ↦ (r i) ^ similarityDim r)
    ∀ᵐ Θ ∂treePerturbMeasure (Fin 3) (uniformSumLaw 2),
      randomProjMeasure r t μ Θ ≪ volume ∧
        MemLp (fun x : ℝ ↦ ((randomProjMeasure r t μ Θ).rnDeriv volume x).toReal) 2 volume := by
  intro r μ
  have hr0 : ∀ i : Fin 3, 0 < r i := fun _ ↦ by norm_num [r]
  have hr1 : ∀ i : Fin 3, r i < 1 := fun _ ↦ by norm_num [r]
  obtain ⟨_, hμ⟩ := hasSymbolicLocalDimGt_bernoulliSymMeasure_similarityDim hr0 hr1
    (by linarith [five_div_four_lt_similarityDim_three_half])
  exact ae_treePerturbMeasure_absolutelyContinuous_and_memLp_rnDeriv_two hr0 hr1 hμ
    (hasCompactSupportLaw_uniformSumLaw 2)
    (hasFourierPowerDecay_uniformSumLaw (by decide : 1 ≤ 2)) (by norm_num)

/-- **Active non-vacuity witness for the master $p$-point moment bound**: on `Fin 3` with
$r_i = 1/2$, natural Bernoulli measure $\mu$, `Dynamics.uniformSumLaw 2` on $[-2, 2]$, and
$\gamma = 1/8$, the weighted $p$-point Fourier correlation is Lebesgue integrable on $\mathbb{R}^p$
for every $1 \le p$. -/
theorem integrable_threeBranch_uniformSumLaw_two (t : Fin 3 → ℝ) {p : ℕ} (hp : 1 ≤ p) :
    let r : Fin 3 → ℝ := fun _ ↦ 1 / 2
    let μ := bernoulliSymMeasure (fun i : Fin 3 ↦ (r i) ^ similarityDim r)
    Integrable (fun ξ : Fin p → ℝ ↦
      (∏ k : Fin p, |ξ k| ^ (1 / 8 : ℝ)) *
        ‖∫ Θ : BoundedPerturbSpace (Fin 3) 2,
            (∏ k : Fin p, charFun (randomProjMeasure r t μ (coeBoundedPerturb Θ)) (ξ k))
            ∂boundedTreeMeasure (B := 2) (Fin 3) (uniformSumLaw 2)‖) volume := by
  intro r μ
  have hr0 : ∀ i : Fin 3, 0 < r i := fun _ ↦ by norm_num [r]
  have hr1 : ∀ i : Fin 3, r i < 1 := fun _ ↦ by norm_num [r]
  have hs_gt := five_div_four_lt_similarityDim_three_half
  obtain ⟨_, hμ⟩ := hasSymbolicLocalDimGt_bernoulliSymMeasure_similarityDim hr0 hr1 (by linarith)
  exact integrable_prod_rpow_mul_norm_integral_prod_charFun_randomProjMeasure hr0 hr1 hμ
    (by simpa using uniformSumLaw_compl_Icc_eq_zero 2)
    (hasFourierPowerDecay_uniformSumLaw (by decide : 1 ≤ 2))
    (by norm_num) (by norm_num) (by linarith) (by norm_num) hp

/-- **Sharpness counterexample (dropping `Dynamics.HasSymbolicLocalDimGt`)**: for a Dirac symbolic
measure $\mu = \delta_{\omega_0}$ and any compactly supported perturbation law,
$\nu_{\underline{\Theta}}$ is almost surely singular with respect to Lebesgue measure. -/
theorem ae_not_absolutelyContinuous_randomProjMeasure_dirac_sym {ι : Type*} [Finite ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (ω₀ : ℕ → ι) {θLaw : Measure ℝ} (hcs : HasCompactSupportLaw θLaw) :
    ∀ᵐ Θ ∂treePerturbMeasure ι θLaw,
      ¬ (randomProjMeasure r t (Measure.dirac ω₀) Θ ≪ volume) := by
  have hprob : IsProbabilityMeasure θLaw := hcs.isProbabilityMeasure
  obtain ⟨B, _, hsupp⟩ := hcs.exists_Icc_compl_eq_zero
  refine ae_treePerturbMeasure_of_ae_boundedTreeMeasure hsupp (ae_of_all _ fun Θ hac ↦ ?_)
  let x₀ := randomCodingMap r t (coeBoundedPerturb Θ) ω₀
  have hdirac : randomProjMeasure r t (Measure.dirac ω₀) (coeBoundedPerturb Θ) =
      Measure.dirac x₀ := by
    rw [randomProjMeasure_def,
      Measure.map_dirac' (measurable_randomCodingMap_of_bdd hr0 hr1 (abs_coeBoundedPerturb_le Θ))]
  have hzero : Measure.dirac x₀ {x₀} = 0 := hdirac ▸ hac Real.volume_singleton
  simp at hzero

/-- **Sharpness counterexample (dropping `Dynamics.HasFourierPowerDecay`)**: on `Fin 3` with
$r_i = 1/2$, $t_i = 0$, and natural Bernoulli measure $\mu$ (satisfying
`Dynamics.HasSymbolicLocalDimGt`), taking $\Theta \sim \delta_0$ causes $\nu_{\underline{\Theta}}$
to collapse to $\delta_0$, failing Lebesgue absolute continuity almost surely. -/
theorem ae_not_absolutelyContinuous_threeBranch_dirac_perturb :
    let r : Fin 3 → ℝ := fun _ ↦ 1 / 2
    let μ := bernoulliSymMeasure (fun i : Fin 3 ↦ (r i) ^ similarityDim r)
    ∀ᵐ Θ ∂treePerturbMeasure (Fin 3) (Measure.dirac 0),
      ¬ (randomProjMeasure r 0 μ Θ ≪ volume) := by
  intro r μ
  have hr0 : ∀ i : Fin 3, 0 < r i := fun _ ↦ by norm_num [r]
  have hr1 : ∀ i : Fin 3, r i < 1 := fun _ ↦ by norm_num [r]
  obtain ⟨hμ_prob, _⟩ := hasSymbolicLocalDimGt_bernoulliSymMeasure_similarityDim hr0 hr1
    (by linarith [five_div_four_lt_similarityDim_three_half])
  have hsupp0 : (Measure.dirac (0 : ℝ)) (Set.Icc (-0) 0)ᶜ = 0 := by simp
  refine ae_treePerturbMeasure_of_ae_boundedTreeMeasure hsupp0 (ae_of_all _ fun Θ hac ↦ ?_)
  have hΘ0 : coeBoundedPerturb Θ = 0 := by
    ext w; have hmem := (Θ w).2; simp only [neg_zero, Set.mem_Icc] at hmem
    change (Θ w : ℝ) = 0; linarith
  have hrc0 : randomCodingMap r 0 (coeBoundedPerturb Θ) = fun _ ↦ 0 := by
    rw [hΘ0]; ext ω; simp [randomCodingMap_def, randomCodingTerm_def]
  have hzero_meas : randomProjMeasure r 0 μ (coeBoundedPerturb Θ) {(0 : ℝ)} = 0 :=
    hac Real.volume_singleton
  rw [randomProjMeasure_def, hrc0, Measure.map_const, measure_univ, one_smul,
    Measure.dirac_apply' 0 (measurableSet_singleton 0), Set.indicator_of_mem rfl] at hzero_meas
  exact one_ne_zero hzero_meas

end Witnesses

end Papers.arxiv_2412_06008
