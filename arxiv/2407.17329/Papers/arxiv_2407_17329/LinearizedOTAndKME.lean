module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erell Gachon, Jérémie Bigot, Elsa Cazelles,
   Audrey Bidet, Jean-Philippe Vial, Pierre-Yves Dumas, Aguirre Mimoun, "Low dimensional
   representation of multi-patient flow cytometry datasets using optimal transport for minimal
   residual disease detection in leukemia", arXiv:2407.17329 (v1),
   https://arxiv.org/abs/2407.17329. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2407_17329.Defs
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding
public import TauCeti.MeasureTheory.OptimalTransport.Monge

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Linearized Optimal Transport, Silhouette Score, and Kernel Mean Embedding (`arXiv:2407.17329v1`)

This module formalizes the mathematical constructions and properties in Sections 2.4.3, 2.6, and
2.7 of E. Gachon, J. Bigot, E. Cazelles, A. Bidet, J.-P. Vial, P.-Y. Dumas, and A. Mimoun,
*Low dimensional representation of multi-patient flow cytometry datasets using optimal transport
for minimal residual disease detection in leukemia* (`arXiv:2407.17329v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2407_17329.lotLogMap`: the linearized optimal transport (LOT) logarithm map
  $\mathrm{Log}_\mu(T) = T - \mathrm{Id}$ in $L^2(\mu; \mathbb{R}^d)$ (Eq. `\eqref{logarithm_map}`),
  vanishing at the identity and preserving the $2$-Wasserstein distance for optimal Monge maps
  (`norm_lotLogMap_eq_wasserstein2Dist`).
- `Papers.arxiv_2407_17329.lotDist`: the linearized $2$-Wasserstein distance
  $d_{\mathrm{LOT}}$ on $L^2(\mu; \mathbb{R}^d)$ (Eq. `\eqref{linearizedW2}`), verified to be a
  metric dominating $W_2(\mu_1, \mu_2)$ (`wasserstein2Dist_map_le_lotDist`).
- `Papers.arxiv_2407_17329.barycentricMapping`: the discrete barycentric projection
  $T(x_k) = \bar{a}_k^{-1} \sum_{\ell=1}^K P_{k\ell} x_\ell$ associated to a discrete transport
  plan $P$ (Eq. `\eqref{barymapping}`), preserving expectations
  (`barycentricMapping_expectation_eq`) and contracting quadratic transport cost
  (`barycentricMapping_sq_cost_le`).
- `Papers.arxiv_2407_17329.silhouetteScore`: the pointwise clustering silhouette score
  $S(x) = (b(x) - a(x)) / \max(b(x), a(x))$ (Section 2.6), bounded in $[-1, 1]$
  (`silhouetteScore_mem_Icc`).
- `Papers.arxiv_2407_17329.rkhsKernelMeanEmbedding`, `Papers.arxiv_2407_17329.rkhsMMD`:
  reproducing kernel Hilbert space kernel mean embedding (Eq. `\eqref{kme}`) and Maximum Mean
  Discrepancy (MMD), separating finite Borel measures for universal kernels (`rkhsMMD_eq_zero_iff`).
- `Papers.arxiv_2407_17329.rffFeatureMap`, `Papers.arxiv_2407_17329.rffMeanEmbedding`:
  random Fourier feature map $\tilde{\varphi}(x) \in \mathbb{R}^{2m}$ and empirical Fourier mean
  embedding $\tilde{\Phi}(\mu)$ (Eq. `\eqref{kme_fourier}`), recovering the cosine kernel sum
  (`inner_rffFeatureMap_eq_sum_cos`) and reducing to a finite average on empirical point clouds
  (`rffMeanEmbedding_empiricalCloudMeasure`).

## Source correspondence (`main.tex`, `arXiv:2407.17329v1`)

- Section 2.4.3, Eq. `\eqref{logarithm_map}`: `lotLogMap`, `lotLogMap_self`,
  `norm_lotLogMap_eq_wasserstein2Dist`.
- Section 2.4.3, Eq. `\eqref{linearizedW2}`: `lotDist`, `lotDist_eq_norm_sub`, `lotDist_nonneg`,
  `lotDist_self`, `lotDist_comm`, `lotDist_triangle`, `lotDist_eq_zero_iff`,
  `wasserstein2Dist_map_le_lotDist`.
- Section 2.4.3, Eq. `\eqref{barymapping}`: `barycentricMapping`,
  `barycentricMapping_expectation_eq`, `barycentricMapping_sq_cost_le`.
- Section 2.6: `silhouetteScore`, `silhouetteScore_mem_Icc`, `silhouetteScore_zero_zero`.
- Section 2.7, Eq. `\eqref{kme}`: `rkhsKernelMeanEmbedding`, `rkhsMMD`, `rkhsMMD_nonneg`,
  `rkhsMMD_symm`, `rkhsMMD_triangle`, `rkhsMMD_eq_zero_iff`.
- Section 2.7, Eq. `\eqref{kme_fourier}`: `rffFeatureMap`, `rffMeanEmbedding`,
  `inner_rffFeatureMap_eq_sum_cos`, `rffMeanEmbedding_empiricalCloudMeasure`.
-/

@[expose] public section

noncomputable section

open Convexity MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2407_17329

section LinearizedOptimalTransport

/-- Linearized optimal transport (LOT) logarithm map $\mathrm{Log}_\mu(T) = T - \mathrm{Id}$ in
$L^2(\mu; \mathbb{R}^d)$ with respect to a reference measure $\mu$ (Eq. `\eqref{logarithm_map}`).
-/
def lotLogMap {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (T : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (hid : MemLp id 2 μ) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 μ :=
  T - hid.toLp id

/-- Definitional unfolding of `lotLogMap`. -/
theorem lotLogMap_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (T : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (hid : MemLp id 2 μ) :
    lotLogMap μ T hid = T - hid.toLp id :=
  rfl

/-- The LOT logarithm map vanishes at the identity transport map: $\mathrm{Log}_\mu(\mu) = 0$. -/
@[simp]
theorem lotLogMap_self {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (hid : MemLp id 2 μ) :
    lotLogMap μ (hid.toLp id) hid = 0 :=
  sub_self _

/-- If $T_0$ is an optimal $2$-Wasserstein Monge map transporting $\mu$ to $\nu$
($T_{0\#}\mu = \nu$), then the $L^2(\mu)$ norm of $\mathrm{Log}_\mu(T_0) = T_0 - \mathrm{Id}$ equals
$W_2(\mu, \nu)$ (Section 2.4.3). -/
theorem norm_lotLogMap_eq_wasserstein2Dist {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    {T₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT₀ : MemLp T₀ 2 μ)
    (hid : MemLp id 2 μ)
    (hopt : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal) μ ν T₀) :
    ‖lotLogMap μ (hT₀.toLp T₀) hid‖ = wasserstein2Dist μ ν := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hptop : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hpos : 0 < (2 : ℝ≥0∞).toReal := ENNReal.toReal_pos hp0 hptop
  have hm : AEMeasurable (fun x ↦ ‖(⇑(hT₀.toLp T₀ - hid.toLp id) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x‖ₑ) μ :=
    (Lp.aestronglyMeasurable (hT₀.toLp T₀ - hid.toLp id)).eNorm
  have hlp :
      eLpNorm (hT₀.toLp T₀ - hid.toLp id) 2 μ ^ (2 : ℝ≥0∞).toReal =
        ∫⁻ x, edist x (T₀ x) ^ (2 : ℝ≥0∞).toReal ∂μ := by
    rw [← eLpNorm_eNorm (⇑(hT₀.toLp T₀ - hid.toLp id)),
      TauCeti.eLpNorm_rpow_eq_lintegral hp0 hptop hm]
    · refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hT₀.toLp T₀) (hid.toLp id), hT₀.coeFn_toLp,
        hid.coeFn_toLp] with x hsub h1 h2
      simp only [hsub, Pi.sub_apply, h1, h2, id_eq, edist_comm x (T₀ x), eDist_eq_eNorm_sub]
    · exact Lp.aestronglyMeasurable (hT₀.toLp T₀ - hid.toLp id)
  have heq_pow :
      eLpNorm (hT₀.toLp T₀ - hid.toLp id) 2 μ ^ (2 : ℝ≥0∞).toReal =
        TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ≥0∞).toReal := by
    rw [hlp,
      ← TauCeti.transportMapCost_def
        (c := fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal) (μ := μ) (T := T₀),
      hopt.transportMapCost_eq,
      TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hptop]
  have heq : eLpNorm (hT₀.toLp T₀ - hid.toLp id) 2 μ = TauCeti.wassersteinEDist 2 μ ν :=
    le_antisymm
      ((ENNReal.rpow_le_rpow_iff hpos).1 heq_pow.le)
      ((ENNReal.rpow_le_rpow_iff hpos).1 heq_pow.ge)
  rw [lotLogMap_def, Lp.norm_def, wasserstein2Dist_def, heq]

/-- Linearized $2$-Wasserstein distance
$d_{\mathrm{LOT}}(T_1, T_2) = \|\mathrm{Log}_\mu(T_1) - \mathrm{Log}_\mu(T_2)\|_{L^2(\mu)}$
on $L^2(\mu; \mathbb{R}^d)$ (Eq. `\eqref{linearizedW2}`). -/
def lotDist {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (T₁ T₂ : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (hid : MemLp id 2 μ) : ℝ :=
  ‖lotLogMap μ T₁ hid - lotLogMap μ T₂ hid‖

/-- Definitional unfolding of `lotDist`. -/
theorem lotDist_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (T₁ T₂ : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (hid : MemLp id 2 μ) :
    lotDist μ T₁ T₂ hid = ‖lotLogMap μ T₁ hid - lotLogMap μ T₂ hid‖ :=
  rfl

/-- The reference identity offset cancels in `lotDist`, leaving the $L^2(\mu)$ distance
$\|T_1 - T_2\|_{L^2(\mu)}$. -/
theorem lotDist_eq_norm_sub {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (T₁ T₂ : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (hid : MemLp id 2 μ) :
    lotDist μ T₁ T₂ hid = ‖T₁ - T₂‖ := by
  rw [lotDist_def, lotLogMap_def, lotLogMap_def]
  congr 1
  abel

/-- Nonnegativity of `lotDist`. -/
theorem lotDist_nonneg {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (T₁ T₂ : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (hid : MemLp id 2 μ) :
    0 ≤ lotDist μ T₁ T₂ hid :=
  norm_nonneg _

/-- `lotDist` vanishes on identical transport maps. -/
@[simp]
theorem lotDist_self {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (T : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (hid : MemLp id 2 μ) :
    lotDist μ T T hid = 0 := by
  simp [lotDist_eq_norm_sub]

/-- Symmetry of `lotDist`. -/
theorem lotDist_comm {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (T₁ T₂ : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (hid : MemLp id 2 μ) :
    lotDist μ T₁ T₂ hid = lotDist μ T₂ T₁ hid := by
  simp only [lotDist_eq_norm_sub, norm_sub_rev]

/-- Triangle inequality for `lotDist`. -/
theorem lotDist_triangle {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (T₁ T₂ T₃ : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (hid : MemLp id 2 μ) :
    lotDist μ T₁ T₃ hid ≤ lotDist μ T₁ T₂ hid + lotDist μ T₂ T₃ hid := by
  simp only [lotDist_eq_norm_sub]
  exact norm_sub_le_norm_sub_add_norm_sub T₁ T₂ T₃

/-- Definiteness of `lotDist` on $L^2(\mu; \mathbb{R}^d)$: $d_{\mathrm{LOT}}(T_1, T_2) = 0$ if and
only if $T_1 = T_2$ in $L^2(\mu)$. -/
theorem lotDist_eq_zero_iff {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (T₁ T₂ : Lp (EuclideanSpace ℝ (Fin d)) 2 μ) (hid : MemLp id 2 μ) :
    lotDist μ T₁ T₂ hid = 0 ↔ T₁ = T₂ := by
  rw [lotDist_eq_norm_sub, norm_eq_zero, sub_eq_zero]

/-- The $2$-Wasserstein distance between pushforward measures $f_{1\#}\mu$ and $f_{2\#}\mu$ is
bounded above by the linearized OT distance $d_{\mathrm{LOT}}(f_1, f_2)$ via the joint pushforward
coupling $(f_1, f_2)_{\#}\mu$. -/
theorem wasserstein2Dist_map_le_lotDist {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf₁ : MemLp f₁ 2 μ) (hf₂ : MemLp f₂ 2 μ) (hid : MemLp id 2 μ) :
    wasserstein2Dist (μ.map f₁) (μ.map f₂) ≤ lotDist μ (hf₁.toLp f₁) (hf₂.toLp f₂) hid := by
  have hπ : TauCeti.IsCoupling (μ.map fun x ↦ (f₁ x, f₂ x)) (μ.map f₁) (μ.map f₂) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hf₁.aemeasurable hf₂.aemeasurable rfl rfl
  have hw_le : TauCeti.wassersteinEDist 2 (μ.map f₁) (μ.map f₂) ≤
      eLpNorm (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2) 2
        (μ.map fun x ↦ (f₁ x, f₂ x)) :=
    TauCeti.wassersteinEDist_le hπ 2
  have hmap_norm :
      eLpNorm (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2) 2
        (μ.map fun x ↦ (f₁ x, f₂ x)) =
      eLpNorm (hf₁.toLp f₁ - hf₂.toLp f₂) 2 μ := by
    have hmap := eLpNorm_map_measure (ε := ℝ≥0∞) (p := 2)
      (f := fun x ↦ (f₁ x, f₂ x))
      (g := fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2)
      measurable_edist.aestronglyMeasurable (hf₁.aemeasurable.prodMk hf₂.aemeasurable)
    rw [hmap]
    refine eLpNorm_congr_eNorm_ae (ε := ℝ≥0∞) (ε' := EuclideanSpace ℝ (Fin d))
      (measurable_edist.comp_aemeasurable
        (hf₁.aemeasurable.prodMk hf₂.aemeasurable)).aestronglyMeasurable
      (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Lp.coeFn_sub (hf₁.toLp f₁) (hf₂.toLp f₂), hf₁.coeFn_toLp,
      hf₂.coeFn_toLp] with x hsub h1 h2
    simp only [Function.comp_apply, eNorm_eq_self, eDist_eq_eNorm_sub, hsub, Pi.sub_apply, h1, h2]
  rw [wasserstein2Dist_def, lotDist_eq_norm_sub, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (hw_le.trans_eq hmap_norm)

/-- Barycentric projection $T(x_k) = \frac{1}{\bar{a}_k} \sum_{\ell=1}^K P_{k\ell} x_\ell$
induced by a discrete coupling matrix $P$ from reference weights $\bar{a} \in \Sigma_K$ on
support points $x_1, \dots, x_K \in \mathbb{R}^d$ (Eq. `\eqref{barymapping}`). -/
def barycentricMapping {d K : ℕ} (P : Matrix (Fin K) (Fin K) ℝ)
    (abar : StdSimplex ℝ (Fin K)) (x : Fin K → EuclideanSpace ℝ (Fin d))
    (k : Fin K) : EuclideanSpace ℝ (Fin d) :=
  (abar.weights k)⁻¹ • ∑ l : Fin K, P k l • x l

/-- Definitional unfolding of `barycentricMapping`. -/
theorem barycentricMapping_def {d K : ℕ} (P : Matrix (Fin K) (Fin K) ℝ)
    (abar : StdSimplex ℝ (Fin K)) (x : Fin K → EuclideanSpace ℝ (Fin d))
    (k : Fin K) :
    barycentricMapping P abar x k = (abar.weights k)⁻¹ • ∑ l : Fin K, P k l • x l :=
  rfl

/-- When $P$ couples $\bar{a}$ to $a$ and every $\bar{a}_k \neq 0$, the $\bar{a}$-weighted mean of
the barycentric projection $T(x_k)$ recovers the $a$-weighted mean $\sum_{\ell=1}^K a_\ell x_\ell$.
-/
theorem barycentricMapping_expectation_eq {d K : ℕ} {P : Matrix (Fin K) (Fin K) ℝ}
    {abar a : StdSimplex ℝ (Fin K)} (hP : IsDiscreteCouplingMatrix P abar a)
    (hk : ∀ k : Fin K, abar.weights k ≠ 0) (x : Fin K → EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin K, abar.weights k • barycentricMapping P abar x k =
      ∑ l : Fin K, a.weights l • x l := by
  have hcol : ∀ l : Fin K, ∑ k : Fin K, P k l = a.weights l :=
    ((isDiscreteCouplingMatrix_iff P abar a).1 hP).2.2
  have hterm : ∀ k : Fin K,
      abar.weights k • barycentricMapping P abar x k = ∑ l : Fin K, P k l • x l := by
    intro k
    rw [barycentricMapping_def, smul_smul, mul_inv_cancel₀ (hk k), one_smul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_smul, hcol l]

/-- By Jensen's inequality for the squared Euclidean norm, the Monge transport cost of the
barycentric projection $T$ under $\bar{a}$ is bounded above by the Kantorovich coupling cost
$\sum_{k,\ell} P_{k\ell} \|x_k - x_\ell\|^2$. -/
theorem barycentricMapping_sq_cost_le {d K : ℕ} {P : Matrix (Fin K) (Fin K) ℝ}
    {abar a : StdSimplex ℝ (Fin K)} (hP : IsDiscreteCouplingMatrix P abar a)
    (hk : ∀ k : Fin K, 0 < abar.weights k) (x : Fin K → EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin K, abar.weights k * ‖x k - barycentricMapping P abar x k‖ ^ 2 ≤
      kantorovichCouplingObj P x x := by
  obtain ⟨hP_nonneg, hrow, _⟩ := (isDiscreteCouplingMatrix_iff P abar a).1 hP
  rw [kantorovichCouplingObj_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk_pos : 0 < abar.weights k := hk k
  have hk_ne : abar.weights k ≠ 0 := hk_pos.ne'
  let w : Fin K → ℝ := fun l ↦ (abar.weights k)⁻¹ * P k l
  have hw_nonneg : ∀ l ∈ (Finset.univ : Finset (Fin K)), 0 ≤ w l := fun l _ ↦
    mul_nonneg (inv_nonneg.2 hk_pos.le) (hP_nonneg k l)
  have hw_sum : ∑ l ∈ (Finset.univ : Finset (Fin K)), w l = 1 := by
    simp only [w, ← Finset.mul_sum, hrow k, inv_mul_cancel₀ hk_ne]
  have hdiff : x k - barycentricMapping P abar x k = ∑ l : Fin K, w l • (x k - x l) := by
    have hxk : x k = ∑ l : Fin K, w l • x k := by
      rw [← Finset.sum_smul, hw_sum, one_smul]
    have hT : barycentricMapping P abar x k = ∑ l : Fin K, w l • x l := by
      rw [barycentricMapping_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [w, mul_smul]
    conv_lhs => rw [hxk, hT]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_sub]
  have hconv : ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) (fun v ↦ ‖v‖ ^ 2) :=
    (convexOn_univ_norm).pow (fun _ _ ↦ norm_nonneg _) 2
  have hjensen : ‖∑ l : Fin K, w l • (x k - x l)‖ ^ 2 ≤ ∑ l : Fin K, w l * ‖x k - x l‖ ^ 2 :=
    hconv.map_sum_le hw_nonneg hw_sum (fun _ _ ↦ Set.mem_univ _)
  calc
    abar.weights k * ‖x k - barycentricMapping P abar x k‖ ^ 2
      = abar.weights k * ‖∑ l : Fin K, w l • (x k - x l)‖ ^ 2 := by rw [hdiff]
    _ ≤ abar.weights k * ∑ l : Fin K, w l * ‖x k - x l‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hjensen hk_pos.le
    _ = ∑ l : Fin K, P k l * ‖x k - x l‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [w]
        rw [← mul_assoc, mul_inv_cancel_left₀ hk_ne]

end LinearizedOptimalTransport

section Silhouette

/-- Pointwise silhouette score $S(x) = \frac{b(x) - a(x)}{\max(b(x), a(x))}$ comparing
intra-cluster mean distance $a(x)$ to nearest-other-cluster mean distance $b(x)$
(Section 2.6). -/
def silhouetteScore (a b : ℝ) : ℝ :=
  (b - a) / max b a

/-- Definitional unfolding of `silhouetteScore`. -/
theorem silhouetteScore_def (a b : ℝ) :
    silhouetteScore a b = (b - a) / max b a :=
  rfl

/-- For nonnegative mean distances $a, b \ge 0$ not both zero, the silhouette score lies in
$[-1, 1]$ (Section 2.6). -/
theorem silhouetteScore_mem_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hmax : 0 < max b a) :
    silhouetteScore a b ∈ Set.Icc (-1) 1 := by
  rw [silhouetteScore_def, Set.mem_Icc]
  have ha_le : a ≤ max b a := le_max_right b a
  have hb_le : b ≤ max b a := le_max_left b a
  refine ⟨(le_div_iff₀ hmax).2 ?_, (div_le_iff₀ hmax).2 ?_⟩ <;> linarith

/-- At $a = 0$ and $b = 0$, the totalized silhouette score evaluates to $0$. -/
@[simp]
theorem silhouetteScore_zero_zero : silhouetteScore 0 0 = 0 := by
  simp [silhouetteScore_def]

end Silhouette

section KernelMeanEmbeddingAndRFF

/-- Reproducing kernel Hilbert space (RKHS) kernel mean embedding
$\Phi(\mu) = \int_{\mathcal{X}} k(x, \cdot)\,d\mu(x)$ in the Kolmogorov space of a positive
semidefinite kernel $k$ (Eq. `\eqref{kme}`). -/
def rkhsKernelMeanEmbedding {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (μ : Measure X) : hk.KolmogorovSpace :=
  hk.kernelMeanEmbedding μ

/-- Definitional unfolding of `rkhsKernelMeanEmbedding`. -/
theorem rkhsKernelMeanEmbedding_def {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (μ : Measure X) :
    rkhsKernelMeanEmbedding hk μ = hk.kernelMeanEmbedding μ :=
  rfl

/-- Maximum Mean Discrepancy $\mathrm{MMD}_k(\mu, \nu) = \|\Phi(\mu) - \Phi(\nu)\|_{\mathcal{H}}$
induced by the RKHS kernel mean embedding of a positive semidefinite kernel $k$
(Section 2.7). -/
def rkhsMMD {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (μ ν : Measure X) : ℝ :=
  ‖rkhsKernelMeanEmbedding hk μ - rkhsKernelMeanEmbedding hk ν‖

/-- Definitional unfolding of `rkhsMMD`. -/
theorem rkhsMMD_def {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (μ ν : Measure X) :
    rkhsMMD hk μ ν = ‖rkhsKernelMeanEmbedding hk μ - rkhsKernelMeanEmbedding hk ν‖ :=
  rfl

/-- Nonnegativity of `rkhsMMD`. -/
theorem rkhsMMD_nonneg {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (μ ν : Measure X) :
    0 ≤ rkhsMMD hk μ ν :=
  norm_nonneg _

/-- Symmetry of `rkhsMMD`. -/
theorem rkhsMMD_symm {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (μ ν : Measure X) :
    rkhsMMD hk μ ν = rkhsMMD hk ν μ := by
  rw [rkhsMMD_def, rkhsMMD_def, norm_sub_rev]

/-- Triangle inequality for `rkhsMMD`. -/
theorem rkhsMMD_triangle {X : Type*} [MeasurableSpace X] {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (μ₁ μ₂ μ₃ : Measure X) :
    rkhsMMD hk μ₁ μ₃ ≤ rkhsMMD hk μ₁ μ₂ + rkhsMMD hk μ₂ μ₃ := by
  rw [rkhsMMD_def, rkhsMMD_def, rkhsMMD_def]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- For a jointly continuous universal positive semidefinite kernel on a compact metrizable
space, `rkhsMMD` is a metric on finite Borel measures: $\mathrm{MMD}_k(\mu, \nu) = 0$ if and
only if $\mu = \nu$ (Section 2.7). -/
theorem rkhsMMD_eq_zero_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (hkc : Continuous (Function.uncurry k))
    (hku : TauCeti.IsUniversalKernel k) (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    rkhsMMD hk μ ν = 0 ↔ μ = ν := by
  rw [rkhsMMD_def, norm_eq_zero, sub_eq_zero, rkhsKernelMeanEmbedding_def,
    rkhsKernelMeanEmbedding_def]
  exact hk.kernelMeanEmbedding_inj hkc hku

/-- Random Fourier feature map
$\tilde{\varphi}(x) = (\sin(\omega_1^\top x), \dots, \sin(\omega_m^\top x),
\cos(\omega_1^\top x), \dots, \cos(\omega_m^\top x)) \in \mathbb{R}^{2m}$
associated to frequencies $\omega_1, \dots, \omega_m \in \mathbb{R}^d$ (Section 2.7). -/
def rffFeatureMap {d m : ℕ} (ω : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m ⊕ Fin m) :=
  WithLp.toLp 2 (Sum.elim (fun r ↦ Real.sin ⟪ω r, x⟫_ℝ) (fun r ↦ Real.cos ⟪ω r, x⟫_ℝ))

/-- Definitional unfolding of `rffFeatureMap`. -/
theorem rffFeatureMap_def {d m : ℕ} (ω : Fin m → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    rffFeatureMap ω x =
      WithLp.toLp 2 (Sum.elim (fun r ↦ Real.sin ⟪ω r, x⟫_ℝ) (fun r ↦ Real.cos ⟪ω r, x⟫_ℝ)) :=
  rfl

/-- Random Fourier feature mean embedding
$\tilde{\Phi}(\mu) = \int_{\mathbb{R}^d} \tilde{\varphi}(x)\,d\mu(x) \in \mathbb{R}^{2m}$
(Eq. `\eqref{kme_fourier}`). -/
def rffMeanEmbedding {d m : ℕ} (ω : Fin m → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin m ⊕ Fin m) :=
  ∫ x, rffFeatureMap ω x ∂μ

/-- Definitional unfolding of `rffMeanEmbedding`. -/
theorem rffMeanEmbedding_def {d m : ℕ} (ω : Fin m → EuclideanSpace ℝ (Fin d))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    rffMeanEmbedding ω μ = ∫ x, rffFeatureMap ω x ∂μ :=
  rfl

/-- The Euclidean inner product of two random Fourier feature vectors equals the cosine sum
$\langle \tilde{\varphi}(x), \tilde{\varphi}(y) \rangle = \sum_{r=1}^m \cos(\omega_r^\top(x - y))$
approximating a shift-invariant Bochner kernel (Eqs. `\eqref{bochner}`–`\eqref{kme_fourier}`). -/
theorem inner_rffFeatureMap_eq_sum_cos {d m : ℕ} (ω : Fin m → EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪rffFeatureMap ω x, rffFeatureMap ω y⟫_ℝ = ∑ r : Fin m, Real.cos ⟪ω r, x - y⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [rffFeatureMap_def, RCLike.inner_apply, conj_trivial, Sum.elim_inl, Sum.elim_inr]
  rw [add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_comm (Real.cos ⟪ω r, y⟫_ℝ), mul_comm (Real.sin ⟪ω r, y⟫_ℝ), ← Real.cos_sub,
    ← inner_sub_right]

private lemma integral_finset_sum_dirac {α Y E : Type*} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset α) (x : α → Y) (f : Y → E) :
    ∫ z, f z ∂(∑ j ∈ s, Measure.dirac (x j)) = ∑ j ∈ s, f (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a b ha ih =>
    have h_int_a : Integrable f (Measure.dirac (x a)) :=
      integrable_dirac (by simp)
    have h_int_b : Integrable f (∑ j ∈ b, Measure.dirac (x j)) := by
      clear ha ih
      induction b using Finset.induction_on with
      | empty => simp
      | @insert c t hc iht =>
        rw [Finset.sum_insert hc]
        exact (integrable_dirac (by simp)).add_measure iht
    rw [Finset.sum_insert ha, integral_add_measure h_int_a h_int_b, integral_dirac, ih,
      Finset.sum_insert ha]

/-- For an empirical point-cloud measure
$\mu = \frac{1}{N_{\mathrm{pts}}} \sum_{j=1}^{N_{\mathrm{pts}}} \delta_{X_j}$ (`1 ≤ N_pts`),
the random Fourier feature mean embedding reduces to the finite empirical average
$\tilde{\Phi}(\mu) = \frac{1}{N_{\mathrm{pts}}} \sum_{j=1}^{N_{\mathrm{pts}}} \tilde{\varphi}(X_j)$
(Section 2.7). -/
theorem rffMeanEmbedding_empiricalCloudMeasure {d m N_pts : ℕ} (hN : 1 ≤ N_pts)
    (ω : Fin m → EuclideanSpace ℝ (Fin d))
    (X : Fin N_pts → EuclideanSpace ℝ (Fin d)) :
    rffMeanEmbedding ω (empiricalCloudMeasure X) =
      ((N_pts : ℝ)⁻¹) • ∑ j : Fin N_pts, rffFeatureMap ω (X j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N_pts ≠ 0)
  rw [rffMeanEmbedding_def, empiricalCloudMeasure_def, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finset_sum_dirac Finset.univ X (rffFeatureMap ω)]

end KernelMeanEmbeddingAndRFF

end Papers.arxiv_2407_17329
