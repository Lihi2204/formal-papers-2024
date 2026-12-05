module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hrad Ghoukasian, Shahab Asoodeh,
   "Differentially Private Fair Binary Classifications", arXiv:2402.15603 (v2),
   https://arxiv.org/abs/2402.15603v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import Papers.arxiv_2402_15603.Algorithm2Mechanism

import PaperLib.InformationTheory.DifferentialPrivacy.ApproxComposition
import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism

/-!
# Privacy Composition and Theorem 3 Part 1 for Algorithm 2

Formalizes the differential privacy analysis of Algorithm 2 and Theorem 3
Part 1 (`\label{alg2WHP}`, line 447, proof lines 1032–1034) of Hrad Ghoukasian and Shahab
Asoodeh, *Differentially Private Fair Binary Classifications* (`arXiv:2402.15603v2`,
`second_version_arXiv_new_template.tex`):

1. **Sensitivity and pure differential privacy of projected Laplace rate estimation**:
   - Global $\ell_1$-sensitivity $1 / n$ of `empiricalPosRate` (`abs_empiricalPosRate_sub_le`),
     $(\varepsilon, 0)$-DP of `noisyPosRateMeasure` (`isDifferentiallyPrivate_noisyPosRateMeasure`),
     preservation of adjacency under injective subgroup feature embeddings
     (`adjacentDatasets_subdatasetOfEmb`, `isDifferentiallyPrivate_noisyPosRateMeasure_emb`), and
     the attribute-filtered Algorithm 2 Line 1 analogs with publicly known subgroup size
     $n_{\mathrm{sub}}$ (`abs_empiricalPosRateByAttr_sub_le`,
     `isDifferentiallyPrivate_noisyPosRateByAttrMeasure`).
2. **Adaptive sequential and exact-1-record (`HammingDistOne`) composition**:
   - `Measure.compProd` sequential composition derived directly from
     `PaperLib.InformationTheory.DifferentialPrivacy.ApproxComposition`
     (`isApproxIndistinguishable_compProd`, `isDifferentiallyPrivate_compProd`).
   - Exact-one-record (`InformationTheory.HammingDistOne`) differential privacy equivalence
     matching Definition 1 (`isDifferentiallyPrivate_of_hammingDistOne`,
     `hammingDistOne_DP_of_isDifferentiallyPrivate`, `isDifferentiallyPrivate_iff_hammingDistOne`).
3. **Theorem 3 Part 1 on Algorithm 2 (`algorithm2ClassifierMeasure` and
   `algorithm2ByAttrClassifierMeasure`)**:
   - $(\varepsilon + \varepsilon_0 + \varepsilon_1, \delta)$-differential privacy of
     `algorithm2ParamMeasure`, `algorithm2ClassifierMeasure`, `algorithm2EvalMeasure`,
     `algorithm2ByAttrParamMeasure`, and `algorithm2ByAttrClassifierMeasure` from a single
     all-feature $(\varepsilon, \delta)$-DP classifier mechanism $M$
     (`isDifferentiallyPrivate_ratePairKernel`, `isDifferentiallyPrivate_algorithm2ParamMeasure`,
     `isDifferentiallyPrivate_algorithm2`, `isDifferentiallyPrivate_algorithm2_of_hammingDistOne`,
     `isDifferentiallyPrivate_algorithm2_eval`, `isDifferentiallyPrivate_ratePairByAttrKernel`,
     `isDifferentiallyPrivate_algorithm2ByAttrParamMeasure`,
     `isDifferentiallyPrivate_algorithm2ByAttr`,
     `isDifferentiallyPrivate_algorithm2ByAttr_of_hammingDistOne`).

## Main declarations

- `Papers.arxiv_2402_15603.abs_empiricalPosRate_sub_le`,
  `Papers.arxiv_2402_15603.isDifferentiallyPrivate_noisyPosRateMeasure`,
  `Papers.arxiv_2402_15603.adjacentDatasets_subdatasetOfEmb`,
  `Papers.arxiv_2402_15603.isDifferentiallyPrivate_noisyPosRateMeasure_emb`,
  `Papers.arxiv_2402_15603.abs_empiricalPosRateByAttr_sub_le`,
  `Papers.arxiv_2402_15603.isDifferentiallyPrivate_noisyPosRateByAttrMeasure`: sensitivity and
  $(\varepsilon, 0)$-DP of projected Laplace rate estimation.
- `Papers.arxiv_2402_15603.isApproxIndistinguishable_compProd`,
  `Papers.arxiv_2402_15603.isDifferentiallyPrivate_compProd`,
  `Papers.arxiv_2402_15603.isDifferentiallyPrivate_iff_hammingDistOne`: adaptive sequential and
  exact-one-record DP composition bridges.
- `Papers.arxiv_2402_15603.isDifferentiallyPrivate_algorithm2ParamMeasure`,
  `Papers.arxiv_2402_15603.isDifferentiallyPrivate_algorithm2`,
  `Papers.arxiv_2402_15603.isDifferentiallyPrivate_algorithm2_of_hammingDistOne`,
  `Papers.arxiv_2402_15603.isDifferentiallyPrivate_algorithm2_eval`,
  `Papers.arxiv_2402_15603.isDifferentiallyPrivate_algorithm2ByAttrParamMeasure`,
  `Papers.arxiv_2402_15603.isDifferentiallyPrivate_algorithm2ByAttr`,
  `Papers.arxiv_2402_15603.isDifferentiallyPrivate_algorithm2ByAttr_of_hammingDistOne`:
  Theorem 3 Part 1 on Algorithm 2.

## Source correspondence

- `second_version_arXiv_new_template.tex`:
  - Section II, Definition 1 (lines 241–246): `isDifferentiallyPrivate_iff_hammingDistOne`.
  - Section III-B, Algorithm 2 (`\label{algorithm2}`, lines 378–440) and Theorem 3 Part 1
    (`\label{alg2WHP}`, line 447, proof lines 1032–1034).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2402_15603

/-! ### Sensitivity and differential privacy of projected Laplace rate estimation -/

section LaplaceRatePrivacy

/-- Global $\ell_1$-sensitivity of `empiricalPosRate`: on adjacent $n$-sample datasets $D, D'$,
changing at most one record changes the empirical positive-prediction proportion $\bar{\alpha}$ by
at most $1 / n$. -/
theorem abs_empiricalPosRate_sub_le {X : Type*} {n : ℕ} (h : X → Bool)
    {D D' : Fin n → X} (hAdj : InformationTheory.AdjacentDatasets D D') :
    |empiricalPosRate D h - empiricalPosRate D' h| ≤ 1 / (n : ℝ) := by
  rw [InformationTheory.adjacentDatasets_iff] at hAdj
  rcases hAdj with ⟨i₀, hEq⟩
  rw [empiricalPosRate_def, empiricalPosRate_def, ← sub_div, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i₀]
  · rw [abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    cases h (D i₀) <;> cases h (D' i₀) <;> norm_num
  · intro i _ hi
    rw [hEq i hi, sub_self]
  · intro hi₀
    exact False.elim (hi₀ (Finset.mem_univ i₀))

/-- The projected Laplace empirical-rate mechanism $D \mapsto \tilde{\alpha}(D) =
[\bar{\alpha}(D) + L]_0^1$ with $L \sim \mathrm{Lap}\bigl(\frac{1}{n \varepsilon}\bigr)$ satisfies
$(\varepsilon, 0)$-differential privacy (Appendix A, proof of Theorem 3). -/
theorem isDifferentiallyPrivate_noisyPosRateMeasure {X : Type*} {n : ℕ} [NeZero n] (h : X → Bool)
    {ε : ℝ} (hε : 0 < ε) :
    InformationTheory.IsDifferentiallyPrivate (fun D : Fin n → X ↦ noisyPosRateMeasure D h ε)
      ε 0 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hΔ : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn
  have hLap :
      InformationTheory.IsDifferentiallyPrivate
        (fun D : Fin n → X ↦
          TauCeti.Probability.laplaceMeasure (empiricalPosRate D h) ((1 / (n : ℝ)) / ε))
        ε 0 :=
    InformationTheory.isDifferentiallyPrivate_laplaceScalar hΔ hε fun D D' hAdj ↦
      abs_empiricalPosRate_sub_le h hAdj
  have hscale : (1 / (n : ℝ)) / ε = 1 / ((n : ℝ) * ε) := div_div 1 (n : ℝ) ε
  simp_rw [hscale] at hLap
  simpa only [noisyPosRateMeasure_def] using hLap.map measurable_projUnit

/-- Injective subgroup feature extraction preserves dataset adjacency whenever the subgroup sample
size $m$ is nonzero. -/
theorem adjacentDatasets_subdatasetOfEmb {Z X : Type*} {n m : ℕ} [NeZero m]
    (feat : Z → X) (ι : Fin m ↪ Fin n) {D D' : Fin n → Z}
    (hAdj : InformationTheory.AdjacentDatasets D D') :
    InformationTheory.AdjacentDatasets
      (subdatasetOfEmb feat ι D) (subdatasetOfEmb feat ι D') := by
  rw [InformationTheory.adjacentDatasets_iff] at hAdj ⊢
  rcases hAdj with ⟨k₀, hk₀⟩
  by_cases hmem : ∃ i₀ : Fin m, ι i₀ = k₀
  · rcases hmem with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi ↦ ?_⟩
    simp only [subdatasetOfEmb_apply]
    rw [hk₀ (ι i) fun heq ↦ hi (ι.injective (heq.trans hi₀.symm))]
  · push Not at hmem
    refine ⟨0, fun i _ ↦ ?_⟩
    simp only [subdatasetOfEmb_apply]
    rw [hk₀ (ι i) (hmem i)]

/-- Embedded projected Laplace empirical-rate mechanism over full datasets $D : \mathrm{Fin}\,n
\to Z$ satisfies $(\varepsilon, 0)$-differential privacy. -/
theorem isDifferentiallyPrivate_noisyPosRateMeasure_emb {Z X : Type*} {n m : ℕ} [NeZero m]
    (feat : Z → X) (ι : Fin m ↪ Fin n) (h : X → Bool) {ε : ℝ} (hε : 0 < ε) :
    InformationTheory.IsDifferentiallyPrivate
      (fun D : Fin n → Z ↦ noisyPosRateMeasure (subdatasetOfEmb feat ι D) h ε) ε 0 := by
  rw [InformationTheory.isDifferentiallyPrivate_iff]
  intro D D' hAdj
  exact (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp
    (isDifferentiallyPrivate_noisyPosRateMeasure h hε) _ _
    (adjacentDatasets_subdatasetOfEmb feat ι hAdj)

/-- Global $\ell_1$-sensitivity of `empiricalPosRateByAttr`: because the subgroup sample size
$n_{\mathrm{sub}}$ is publicly known and fixed, changing at most one record in $D$ changes at most
one `{0, 1}` summand regardless of whether the record's sensitive attribute changes, so the
attribute-filtered empirical rate changes by at most $1 / n_{\mathrm{sub}}$. -/
theorem abs_empiricalPosRateByAttr_sub_le {Z X : Type*} {n : ℕ} (feat : Z → X)
    (attr : Z → Bool) (target : Bool) (nSub : ℕ) (h : X → Bool)
    {D D' : Fin n → Z} (hAdj : InformationTheory.AdjacentDatasets D D') :
    |empiricalPosRateByAttr feat attr target nSub D h -
      empiricalPosRateByAttr feat attr target nSub D' h| ≤ 1 / (nSub : ℝ) := by
  rw [InformationTheory.adjacentDatasets_iff] at hAdj
  rcases hAdj with ⟨i₀, hEq⟩
  rw [empiricalPosRateByAttr_def, empiricalPosRateByAttr_def, ← sub_div,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
  · rw [abs_div, Nat.abs_cast]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg nSub)
    cases (attr (D i₀) == target && h (feat (D i₀))) <;>
      cases (attr (D' i₀) == target && h (feat (D' i₀))) <;> norm_num
  · intro i _ hi
    rw [hEq i hi, sub_self]
  · intro hi₀
    exact False.elim (hi₀ (Finset.mem_univ i₀))

/-- The attribute-filtered projected Laplace empirical-rate mechanism from Algorithm 2 Line 1–2
with publicly known subgroup size $n_{\mathrm{sub}} > 0$ and Laplace scale
$1 / (n_{\mathrm{sub}} \varepsilon)$ satisfies $(\varepsilon, 0)$-differential privacy. -/
theorem isDifferentiallyPrivate_noisyPosRateByAttrMeasure {Z X : Type*} {n : ℕ}
    (feat : Z → X) (attr : Z → Bool) (target : Bool) (nSub : ℕ) [NeZero nSub]
    (h : X → Bool) {ε : ℝ} (hε : 0 < ε) :
    InformationTheory.IsDifferentiallyPrivate
      (fun D : Fin n → Z ↦ noisyPosRateByAttrMeasure feat attr target nSub D h ε) ε 0 := by
  have hn : (0 : ℝ) < nSub := Nat.cast_pos.mpr (NeZero.pos nSub)
  have hΔ : 0 < 1 / (nSub : ℝ) := one_div_pos.mpr hn
  have hLap :
      InformationTheory.IsDifferentiallyPrivate
        (fun D : Fin n → Z ↦
          TauCeti.Probability.laplaceMeasure
            (empiricalPosRateByAttr feat attr target nSub D h) ((1 / (nSub : ℝ)) / ε))
        ε 0 :=
    InformationTheory.isDifferentiallyPrivate_laplaceScalar hΔ hε fun D D' hAdj ↦
      abs_empiricalPosRateByAttr_sub_le feat attr target nSub h hAdj
  have hscale : (1 / (nSub : ℝ)) / ε = 1 / ((nSub : ℝ) * ε) := div_div 1 (nSub : ℝ) ε
  simp_rw [hscale] at hLap
  simpa only [noisyPosRateByAttrMeasure_def] using hLap.map measurable_projUnit

end LaplaceRatePrivacy

/-! ### Measure-theoretic adaptive sequential, product, and Hamming-1 DP bridges -/

section SequentialComposition

private lemma compProd_eq_bind_map {Θ Γ : Type*} [MeasurableSpace Θ] [MeasurableSpace Γ]
    (P : Measure Θ) [SFinite P] (κ : ProbabilityTheory.Kernel Θ Γ)
    [ProbabilityTheory.IsSFiniteKernel κ] :
    P ⊗ₘ κ = P.bind fun θ ↦ (κ θ).map (Prod.mk θ) := by
  have hmeas : Measurable (fun θ : Θ ↦ (κ θ).map (Prod.mk θ)) := by
    refine Measure.measurable_of_measurable_coe _ fun E hE ↦ ?_
    simp_rw [Measure.map_apply measurable_prodMk_left hE]
    exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hE
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.compProd_apply hE, Measure.bind_apply hE hmeas.aemeasurable]
  refine lintegral_congr fun θ ↦ ?_
  exact (Measure.map_apply measurable_prodMk_left hE).symm

/-- **Measure-theoretic adaptive sequential composition**: if $P \approx_{\varepsilon_1, \delta_1}
Q$ for probability measures $P, Q$ and $\kappa_1(\theta) \approx_{\varepsilon_2, \delta_2}
\kappa_2(\theta)$ uniformly across $\theta \in \Theta$ for Markov kernels $\kappa_1, \kappa_2$,
then their composition products satisfy
$P \otimes_m \kappa_1 \approx_{\varepsilon_1 + \varepsilon_2, \delta_1 + \delta_2}
Q \otimes_m \kappa_2$. -/
theorem isApproxIndistinguishable_compProd {Θ Γ : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Γ] {ε₁ ε₂ δ₁ δ₂ : ℝ}
    {P Q : Measure Θ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {κ₁ κ₂ : ProbabilityTheory.Kernel Θ Γ}
    [ProbabilityTheory.IsMarkovKernel κ₁] [ProbabilityTheory.IsMarkovKernel κ₂]
    (hPQ : InformationTheory.IsApproxIndistinguishable ε₁ δ₁ P Q)
    (hκ : ∀ θ : Θ, InformationTheory.IsApproxIndistinguishable ε₂ δ₂ (κ₁ θ) (κ₂ θ)) :
    InformationTheory.IsApproxIndistinguishable (ε₁ + ε₂) (δ₁ + δ₂) (P ⊗ₘ κ₁) (Q ⊗ₘ κ₂) := by
  rw [compProd_eq_bind_map P κ₁, compProd_eq_bind_map Q κ₂]
  exact hPQ.bindProd_of_isProbabilityMeasure κ₁.measurable.aemeasurable
    κ₂.measurable.aemeasurable (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) hκ

/-- **Adaptive sequential composition for differential privacy**: if $M(D)$ is
$(\varepsilon_1, \delta_1)$-DP and $D \mapsto \kappa(D)(\theta)$ is $(\varepsilon_2, \delta_2)$-DP
uniformly in $\theta$, then $D \mapsto M(D) \otimes_m \kappa(D)$ is
$(\varepsilon_1 + \varepsilon_2, \delta_1 + \delta_2)$-DP. -/
theorem isDifferentiallyPrivate_compProd {Z Θ Γ : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Γ] {n : ℕ}
    {M : (Fin n → Z) → Measure Θ}
    {κ : (Fin n → Z) → ProbabilityTheory.Kernel Θ Γ}
    [∀ D, IsProbabilityMeasure (M D)]
    [∀ D, ProbabilityTheory.IsMarkovKernel (κ D)]
    {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (hM : InformationTheory.IsDifferentiallyPrivate M ε₁ δ₁)
    (hκ : ∀ θ : Θ, InformationTheory.IsDifferentiallyPrivate (fun D ↦ κ D θ) ε₂ δ₂) :
    InformationTheory.IsDifferentiallyPrivate (fun D ↦ (M D) ⊗ₘ (κ D))
      (ε₁ + ε₂) (δ₁ + δ₂) := by
  have hEq : (fun D ↦ (M D) ⊗ₘ (κ D)) =
      fun D ↦ (M D).bind fun θ ↦ (κ D θ).map (Prod.mk θ) :=
    funext fun D ↦ compProd_eq_bind_map (M D) (κ D)
  rw [hEq]
  exact InformationTheory.IsDifferentiallyPrivate.bindProd_of_isProbabilityMeasure
    (fun _ ↦ inferInstance) (fun D ↦ (κ D).measurable.aemeasurable)
    (fun _ _ ↦ inferInstance) hM hκ

/-- **Basic composition for measure-theoretic differential privacy**: if $M_1$ is an
$(\varepsilon_1, \delta_1)$-differentially private probability-measure mechanism and $M_2$ is an
$(\varepsilon_2, \delta_2)$-differentially private probability-measure mechanism on $n$-sample
datasets, then $D \mapsto M_1(D) \otimes M_2(D)$ is
$(\varepsilon_1 + \varepsilon_2, \delta_1 + \delta_2)$-differentially private. -/
private lemma isDifferentiallyPrivate_prod_approx {Z Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {n : ℕ}
    {M₁ : (Fin n → Z) → Measure Θ₁} {M₂ : (Fin n → Z) → Measure Θ₂}
    [∀ D, IsProbabilityMeasure (M₁ D)] [∀ D, IsProbabilityMeasure (M₂ D)]
    {ε₁ ε₂ δ₁ δ₂ : ℝ}
    (h₁ : InformationTheory.IsDifferentiallyPrivate M₁ ε₁ δ₁)
    (h₂ : InformationTheory.IsDifferentiallyPrivate M₂ ε₂ δ₂) :
    InformationTheory.IsDifferentiallyPrivate (fun D ↦ (M₁ D).prod (M₂ D))
      (ε₁ + ε₂) (δ₁ + δ₂) :=
  InformationTheory.IsDifferentiallyPrivate.prod_of_isProbabilityMeasure
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) h₁ h₂

/-- Exact-one-record differential privacy (`HammingDistOne`, as phrased in Definition 1) implies
`InformationTheory.IsDifferentiallyPrivate` (`AdjacentDatasets`) whenever $\varepsilon \ge 0$,
$\delta \ge 0$, and $M(D)$ is finite for every $D$. -/
theorem isDifferentiallyPrivate_of_hammingDistOne {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    {M : (Fin n → Z) → Measure Y} [∀ D, IsFiniteMeasure (M D)]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hDP : ∀ D D' : Fin n → Z, InformationTheory.HammingDistOne D D' →
      InformationTheory.IsApproxIndistinguishable ε δ (M D) (M D')) :
    InformationTheory.IsDifferentiallyPrivate M ε δ := by
  rw [InformationTheory.isDifferentiallyPrivate_iff]
  intro D D' hAdj
  rcases hAdj.eq_or_hammingDistOne with rfl | hHam
  · exact InformationTheory.isApproxIndistinguishable_refl (M D) hε hδ
  · exact hDP D D' hHam

/-- `InformationTheory.IsDifferentiallyPrivate` implies exact-one-record differential privacy
(`HammingDistOne`). -/
theorem hammingDistOne_DP_of_isDifferentiallyPrivate {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    {M : (Fin n → Z) → Measure Y} {ε δ : ℝ}
    (hDP : InformationTheory.IsDifferentiallyPrivate M ε δ) :
    ∀ D D' : Fin n → Z, InformationTheory.HammingDistOne D D' →
      InformationTheory.IsApproxIndistinguishable ε δ (M D) (M D') :=
  fun D D' hHam ↦ (InformationTheory.isDifferentiallyPrivate_iff _ _ _).mp hDP D D'
    hHam.adjacentDatasets

/-- Equivalence between `InformationTheory.IsDifferentiallyPrivate` (at-most-one record adjacency)
and Definition 1's exact-one-record (`HammingDistOne`) privacy condition for $\varepsilon, \delta
\ge 0$. -/
theorem isDifferentiallyPrivate_iff_hammingDistOne {Z Y : Type*} [MeasurableSpace Y] {n : ℕ}
    (M : (Fin n → Z) → Measure Y) [∀ D, IsFiniteMeasure (M D)]
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    InformationTheory.IsDifferentiallyPrivate M ε δ ↔
      ∀ D D' : Fin n → Z, InformationTheory.HammingDistOne D D' →
        InformationTheory.IsApproxIndistinguishable ε δ (M D) (M D') :=
  ⟨hammingDistOne_DP_of_isDifferentiallyPrivate, isDifferentiallyPrivate_of_hammingDistOne hε hδ⟩

end SequentialComposition

/-! ### Theorem 3 Part 1 on Algorithm 2 (`algorithm2ClassifierMeasure` and `ByAttr`) -/

section Algorithm2Privacy

/-- Conditional $(\tilde{\alpha}, \tilde{\beta})$ rate kernel `ratePairKernel` satisfies
$(\varepsilon_0 + \varepsilon_1, 0)$-differential privacy for every fixed classifier parameter
$\theta \in \Theta$. -/
theorem isDifferentiallyPrivate_ratePairKernel {Z X Θ : Type*}
    [MeasurableSpace Θ] {n n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    (feat : Z → X) (ι₀ : Fin n₀ ↪ Fin n) (ι₁ : Fin n₁ ↪ Fin n)
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (θ : Θ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun D : Fin n → Z ↦
        ratePairKernel eval heval
          (subdatasetOfEmb feat ι₀ D) (subdatasetOfEmb feat ι₁ D) ε₀ ε₁ θ)
      (ε₀ + ε₁) 0 := by
  have h₀ := isDifferentiallyPrivate_noisyPosRateMeasure_emb feat ι₀
    (restrictGroup (eval θ) false) hε₀
  have h₁ := isDifferentiallyPrivate_noisyPosRateMeasure_emb feat ι₁
    (restrictGroup (eval θ) true) hε₁
  have _ : ∀ D : Fin n → Z,
      IsProbabilityMeasure
        (noisyPosRateMeasure (subdatasetOfEmb feat ι₀ D)
          (restrictGroup (eval θ) false) ε₀) :=
    fun D ↦ isProbabilityMeasure_noisyPosRateMeasure _ _ hε₀
  have _ : ∀ D : Fin n → Z,
      IsProbabilityMeasure
        (noisyPosRateMeasure (subdatasetOfEmb feat ι₁ D)
          (restrictGroup (eval θ) true) ε₁) :=
    fun D ↦ isProbabilityMeasure_noisyPosRateMeasure _ _ hε₁
  have hprod := isDifferentiallyPrivate_prod_approx h₀ h₁
  have hfun :
      (fun D : Fin n → Z ↦
        (noisyPosRateMeasure (subdatasetOfEmb feat ι₀ D)
            (restrictGroup (eval θ) false) ε₀).prod
          (noisyPosRateMeasure (subdatasetOfEmb feat ι₁ D)
            (restrictGroup (eval θ) true) ε₁)) =
      (fun D : Fin n → Z ↦
        ratePairKernel eval heval
          (subdatasetOfEmb feat ι₀ D) (subdatasetOfEmb feat ι₁ D) ε₀ ε₁ θ) :=
    funext fun D ↦ (ratePairKernel_apply eval heval _ _ hε₀ hε₁ θ).symm
  rwa [hfun, add_zero] at hprod

/-- **Theorem 3, Part 1 on Algorithm 2's parameter-and-rate mechanism**:
for a single all-feature $(\varepsilon, \delta)$-DP classifier mechanism $M$, the joint
composition `algorithm2ParamMeasure` over $(\theta, (\tilde{\alpha}, \tilde{\beta}))$ satisfies
$(\varepsilon + \varepsilon_0 + \varepsilon_1, \delta)$-DP. -/
theorem isDifferentiallyPrivate_algorithm2ParamMeasure {Z X Θ : Type*}
    [MeasurableSpace Θ] {n n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    {M : (Fin n → Z) → Measure Θ} [∀ D, IsProbabilityMeasure (M D)]
    (feat : Z → X) (ι₀ : Fin n₀ ↪ Fin n) (ι₁ : Fin n₁ ↪ Fin n)
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    {ε ε₀ ε₁ δ : ℝ}
    (hM : InformationTheory.IsDifferentiallyPrivate M ε δ)
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    InformationTheory.IsDifferentiallyPrivate
      (algorithm2ParamMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁)
      (ε + ε₀ + ε₁) δ := by
  have _ : ∀ D : Fin n → Z,
      ProbabilityTheory.IsMarkovKernel
        (ratePairKernel eval heval
          (subdatasetOfEmb feat ι₀ D) (subdatasetOfEmb feat ι₁ D) ε₀ ε₁) :=
    fun D ↦ isMarkovKernel_ratePairKernel eval heval _ _ hε₀ hε₁
  have hcomp := isDifferentiallyPrivate_compProd hM fun θ ↦
    isDifferentiallyPrivate_ratePairKernel feat ι₀ ι₁ eval heval hε₀ hε₁ θ
  have hfun :
      (fun D : Fin n → Z ↦
        (M D) ⊗ₘ
          ratePairKernel eval heval
            (subdatasetOfEmb feat ι₀ D) (subdatasetOfEmb feat ι₁ D) ε₀ ε₁) =
      algorithm2ParamMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁ :=
    funext fun D ↦
      (algorithm2ParamMeasure_def M feat ι₀ ι₁ eval heval ε₀ ε₁ D).symm
  rwa [hfun, ← add_assoc, add_zero] at hcomp

/-- **Theorem 3, Part 1 (Privacy guarantee of Algorithm 2)**: the
classifier-valued output mechanism `algorithm2ClassifierMeasure` producing
$h^*_{\varepsilon', \delta', \mathrm{Fair}} : \mathbb{R} \to \mathcal{X} \times \mathrm{Bool}
\to \mathrm{Bool}$ from a single $(\varepsilon, \delta)$-DP classifier mechanism $M$ is
$(\varepsilon + \varepsilon_0 + \varepsilon_1, \delta)$-differentially private. -/
theorem isDifferentiallyPrivate_algorithm2 {Z X Θ : Type*}
    [MeasurableSpace Θ] {n n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    {M : (Fin n → Z) → Measure Θ} [∀ D, IsProbabilityMeasure (M D)]
    (feat : Z → X) (ι₀ : Fin n₀ ↪ Fin n) (ι₁ : Fin n₁ ↪ Fin n)
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    {ε ε₀ ε₁ δ : ℝ}
    (hM : InformationTheory.IsDifferentiallyPrivate M ε δ)
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    InformationTheory.IsDifferentiallyPrivate
      (algorithm2ClassifierMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁)
      (ε + ε₀ + ε₁) δ := by
  have hParam :=
    isDifferentiallyPrivate_algorithm2ParamMeasure feat ι₀ ι₁ eval heval hM hε₀ hε₁
  have hPost := hParam.map (measurable_postProcessFair_single_pi eval heval)
  have hfun :
      (fun S : Fin n → Z ↦
        Measure.map
          (fun p ↦ postProcessFair (restrictGroup (eval p.1) false)
            (restrictGroup (eval p.1) true) p.2.1 p.2.2)
          (algorithm2ParamMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁ S)) =
      algorithm2ClassifierMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁ :=
    funext fun S ↦
      (algorithm2ClassifierMeasure_def M feat ι₀ ι₁ eval heval ε₀ ε₁ S).symm
  rwa [hfun] at hPost

/-- **Theorem 3, Part 1 under exact-one-record DP hypotheses** (`HammingDistOne`, Definition 1):
when $M$ satisfies exact-one-record $(\varepsilon, \delta)$-DP with nonnegative parameters,
`algorithm2ClassifierMeasure` satisfies $(\varepsilon + \varepsilon_0 + \varepsilon_1, \delta)$-DP
(over both `AdjacentDatasets` and `HammingDistOne`). -/
theorem isDifferentiallyPrivate_algorithm2_of_hammingDistOne {Z X Θ : Type*}
    [MeasurableSpace Θ] {n n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    {M : (Fin n → Z) → Measure Θ} [∀ D, IsProbabilityMeasure (M D)]
    (feat : Z → X) (ι₀ : Fin n₀ ↪ Fin n) (ι₁ : Fin n₁ ↪ Fin n)
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    {ε ε₀ ε₁ δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : ∀ D D' : Fin n → Z, InformationTheory.HammingDistOne D D' →
      InformationTheory.IsApproxIndistinguishable ε δ (M D) (M D'))
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    InformationTheory.IsDifferentiallyPrivate
      (algorithm2ClassifierMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁)
      (ε + ε₀ + ε₁) δ :=
  isDifferentiallyPrivate_algorithm2 feat ι₀ ι₁ eval heval
    (isDifferentiallyPrivate_of_hammingDistOne hε hδ hM) hε₀ hε₁

/-- **Theorem 3, Part 1 at query prediction $(x, a)$**: Algorithm 2's randomized prediction
distribution `algorithm2EvalMeasure` at any query $(x, a) \in \mathcal{X} \times \mathrm{Bool}$ is
$(\varepsilon + \varepsilon_0 + \varepsilon_1, \delta)$-DP. -/
theorem isDifferentiallyPrivate_algorithm2_eval {Z X Θ : Type*}
    [MeasurableSpace Θ] {n n₀ n₁ : ℕ} [NeZero n₀] [NeZero n₁]
    {M : (Fin n → Z) → Measure Θ} [∀ D, IsProbabilityMeasure (M D)]
    (feat : Z → X) (ι₀ : Fin n₀ ↪ Fin n) (ι₁ : Fin n₁ ↪ Fin n)
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    {ε ε₀ ε₁ δ : ℝ}
    (hM : InformationTheory.IsDifferentiallyPrivate M ε δ)
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (x : X) (a : Bool) :
    InformationTheory.IsDifferentiallyPrivate
      (algorithm2EvalMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁ x a)
      (ε + ε₀ + ε₁) δ := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have _ : ∀ D : Fin n → Z,
      IsProbabilityMeasure
        (algorithm2ParamMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁ D) := by
    intro D
    have _ : ProbabilityTheory.IsMarkovKernel
        (ratePairKernel eval heval
          (subdatasetOfEmb feat ι₀ D) (subdatasetOfEmb feat ι₁ D) ε₀ ε₁) :=
      isMarkovKernel_ratePairKernel eval heval _ _ hε₀ hε₁
    rw [algorithm2ParamMeasure_def]
    infer_instance
  have hParam :=
    isDifferentiallyPrivate_algorithm2ParamMeasure feat ι₀ ι₁ eval heval hM hε₀ hε₁
  have hProd := isDifferentiallyPrivate_prod_approx hParam
    (InformationTheory.isDifferentiallyPrivate_const
      (TauCeti.Probability.uniformMeasure 0 1))
  have hEval := hProd.map (measurable_postProcessFair_single_joint eval heval x a)
  have hfun :
      (fun S : Fin n → Z ↦
        Measure.map
          (fun q ↦ postProcessFair (restrictGroup (eval q.1.1) false)
            (restrictGroup (eval q.1.1) true) q.1.2.1 q.1.2.2 q.2 (x, a))
          ((algorithm2ParamMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁ S).prod
            (TauCeti.Probability.uniformMeasure 0 1))) =
      algorithm2EvalMeasure M feat ι₀ ι₁ eval heval ε₀ ε₁ x a :=
    funext fun S ↦
      (algorithm2EvalMeasure_def M feat ι₀ ι₁ eval heval ε₀ ε₁ x a S).symm
  rwa [hfun, add_zero, add_zero] at hEval

/-- Conditional attribute-filtered $(\tilde{\alpha}, \tilde{\beta})$ rate kernel
`ratePairByAttrKernel` satisfies $(\varepsilon_0 + \varepsilon_1, 0)$-differential privacy for
every fixed classifier parameter $\theta \in \Theta$. -/
theorem isDifferentiallyPrivate_ratePairByAttrKernel {Z X Θ : Type*}
    [MeasurableSpace Θ] {n : ℕ} (feat : Z → X) (attr : Z → Bool)
    (n₀ n₁ : ℕ) [NeZero n₀] [NeZero n₁]
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    {ε₀ ε₁ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (θ : Θ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun D : Fin n → Z ↦
        ratePairByAttrKernel feat attr n₀ n₁ eval heval D ε₀ ε₁ θ)
      (ε₀ + ε₁) 0 := by
  have h₀ := isDifferentiallyPrivate_noisyPosRateByAttrMeasure (n := n) feat attr false n₀
    (restrictGroup (eval θ) false) hε₀
  have h₁ := isDifferentiallyPrivate_noisyPosRateByAttrMeasure (n := n) feat attr true n₁
    (restrictGroup (eval θ) true) hε₁
  have _ : ∀ D : Fin n → Z,
      IsProbabilityMeasure
        (noisyPosRateByAttrMeasure feat attr false n₀ D
          (restrictGroup (eval θ) false) ε₀) :=
    fun D ↦ isProbabilityMeasure_noisyPosRateByAttrMeasure feat attr false n₀ D _ hε₀
  have _ : ∀ D : Fin n → Z,
      IsProbabilityMeasure
        (noisyPosRateByAttrMeasure feat attr true n₁ D
          (restrictGroup (eval θ) true) ε₁) :=
    fun D ↦ isProbabilityMeasure_noisyPosRateByAttrMeasure feat attr true n₁ D _ hε₁
  have hprod := isDifferentiallyPrivate_prod_approx h₀ h₁
  have hfun :
      (fun D : Fin n → Z ↦
        (noisyPosRateByAttrMeasure feat attr false n₀ D
            (restrictGroup (eval θ) false) ε₀).prod
          (noisyPosRateByAttrMeasure feat attr true n₁ D
            (restrictGroup (eval θ) true) ε₁)) =
      (fun D : Fin n → Z ↦
        ratePairByAttrKernel feat attr n₀ n₁ eval heval D ε₀ ε₁ θ) :=
    funext fun D ↦ (ratePairByAttrKernel_apply feat attr n₀ n₁ eval heval D hε₀ hε₁ θ).symm
  rwa [hfun, add_zero] at hprod

/-- **Theorem 3, Part 1 on the attribute-filtered parameter-and-rate mechanism**: for a single
all-feature $(\varepsilon, \delta)$-DP classifier mechanism $M$ and publicly known subgroup sizes
$(n_0, n_1)$, `algorithm2ByAttrParamMeasure` satisfies
$(\varepsilon + \varepsilon_0 + \varepsilon_1, \delta)$-DP. -/
theorem isDifferentiallyPrivate_algorithm2ByAttrParamMeasure {Z X Θ : Type*}
    [MeasurableSpace Θ] {n : ℕ}
    {M : (Fin n → Z) → Measure Θ} [∀ D, IsProbabilityMeasure (M D)]
    (feat : Z → X) (attr : Z → Bool) (n₀ n₁ : ℕ) [NeZero n₀] [NeZero n₁]
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    {ε ε₀ ε₁ δ : ℝ}
    (hM : InformationTheory.IsDifferentiallyPrivate M ε δ)
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    InformationTheory.IsDifferentiallyPrivate
      (algorithm2ByAttrParamMeasure M feat attr n₀ n₁ eval heval ε₀ ε₁)
      (ε + ε₀ + ε₁) δ := by
  have _ : ∀ D : Fin n → Z,
      ProbabilityTheory.IsMarkovKernel
        (ratePairByAttrKernel feat attr n₀ n₁ eval heval D ε₀ ε₁) :=
    fun D ↦ isMarkovKernel_ratePairByAttrKernel feat attr n₀ n₁ eval heval D hε₀ hε₁
  have hcomp := isDifferentiallyPrivate_compProd hM fun θ ↦
    isDifferentiallyPrivate_ratePairByAttrKernel feat attr n₀ n₁ eval heval hε₀ hε₁ θ
  have hfun :
      (fun D : Fin n → Z ↦
        (M D) ⊗ₘ ratePairByAttrKernel feat attr n₀ n₁ eval heval D ε₀ ε₁) =
      algorithm2ByAttrParamMeasure M feat attr n₀ n₁ eval heval ε₀ ε₁ :=
    funext fun D ↦
      (algorithm2ByAttrParamMeasure_def M feat attr n₀ n₁ eval heval ε₀ ε₁ D).symm
  rwa [hfun, ← add_assoc, add_zero] at hcomp

/-- **Theorem 3, Part 1 (attribute-filtered Algorithm 2 Line 1 formulation)**:
the classifier-valued output mechanism `algorithm2ByAttrClassifierMeasure` satisfies
$(\varepsilon + \varepsilon_0 + \varepsilon_1, \delta)$-differential privacy. -/
theorem isDifferentiallyPrivate_algorithm2ByAttr {Z X Θ : Type*}
    [MeasurableSpace Θ] {n : ℕ}
    {M : (Fin n → Z) → Measure Θ} [∀ D, IsProbabilityMeasure (M D)]
    (feat : Z → X) (attr : Z → Bool) (n₀ n₁ : ℕ) [NeZero n₀] [NeZero n₁]
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    {ε ε₀ ε₁ δ : ℝ}
    (hM : InformationTheory.IsDifferentiallyPrivate M ε δ)
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    InformationTheory.IsDifferentiallyPrivate
      (algorithm2ByAttrClassifierMeasure M feat attr n₀ n₁ eval heval ε₀ ε₁)
      (ε + ε₀ + ε₁) δ := by
  have hParam :=
    isDifferentiallyPrivate_algorithm2ByAttrParamMeasure feat attr n₀ n₁ eval heval hM hε₀ hε₁
  have hPost := hParam.map (measurable_postProcessFair_single_pi eval heval)
  have hfun :
      (fun S : Fin n → Z ↦
        Measure.map
          (fun p ↦ postProcessFair (restrictGroup (eval p.1) false)
            (restrictGroup (eval p.1) true) p.2.1 p.2.2)
          (algorithm2ByAttrParamMeasure M feat attr n₀ n₁ eval heval ε₀ ε₁ S)) =
      algorithm2ByAttrClassifierMeasure M feat attr n₀ n₁ eval heval ε₀ ε₁ :=
    funext fun S ↦
      (algorithm2ByAttrClassifierMeasure_def M feat attr n₀ n₁ eval heval ε₀ ε₁ S).symm
  rwa [hfun] at hPost

/-- **Theorem 3, Part 1 (attribute-filtered formulation) under exact-one-record DP hypotheses**
(`HammingDistOne`, Definition 1): when $M$ satisfies exact-one-record $(\varepsilon, \delta)$-DP
with nonnegative parameters, `algorithm2ByAttrClassifierMeasure` satisfies
$(\varepsilon + \varepsilon_0 + \varepsilon_1, \delta)$-DP. -/
theorem isDifferentiallyPrivate_algorithm2ByAttr_of_hammingDistOne {Z X Θ : Type*}
    [MeasurableSpace Θ] {n : ℕ}
    {M : (Fin n → Z) → Measure Θ} [∀ D, IsProbabilityMeasure (M D)]
    (feat : Z → X) (attr : Z → Bool) (n₀ n₁ : ℕ) [NeZero n₀] [NeZero n₁]
    (eval : Θ → X × Bool → Bool)
    (heval : ∀ (x : X) (a : Bool), Measurable (fun θ ↦ eval θ (x, a)))
    {ε ε₀ ε₁ δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hM : ∀ D D' : Fin n → Z, InformationTheory.HammingDistOne D D' →
      InformationTheory.IsApproxIndistinguishable ε δ (M D) (M D'))
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) :
    InformationTheory.IsDifferentiallyPrivate
      (algorithm2ByAttrClassifierMeasure M feat attr n₀ n₁ eval heval ε₀ ε₁)
      (ε + ε₀ + ε₁) δ :=
  isDifferentiallyPrivate_algorithm2ByAttr feat attr n₀ n₁ eval heval
    (isDifferentiallyPrivate_of_hammingDistOne hε hδ hM) hε₀ hε₁

end Algorithm2Privacy

end Papers.arxiv_2402_15603
