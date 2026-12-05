module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. Carvalho-Neto, Renato Fehlberg
   Júnior, "The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces III",
   arXiv:2408.10180, https://arxiv.org/abs/2408.10180, DOI:
   https://doi.org/10.1016/j.jmaa.2024.129023. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10180.BMOKRComparison
public import Papers.arxiv_2408_10180.CriticalEstimates
public import Papers.arxiv_2408_10180.RegularCase

import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2408_10180.CriticalLInfCounterexample
import Papers.arxiv_2408_10180.CriticalOscillation

/-!
# Critical-Order Boundedness into $BMO \cap K_\gamma$ and Infinite-Dimensional Non-Vacuity

Completes the critical-order theory ($\alpha = 1 / p$, $1 < p < \infty$) for the left-sided
Riemann–Liouville fractional integral $J_{t_0, t}^{1/p}$ on Bochner–Lebesgue spaces
$L^p(t_0, t_1; X)$:

1. **Operator-range $L^\infty$ non-inclusion**: complements the constructive witness of
   `Papers.«arxiv-2408.10180».CriticalLInfCounterexample` with the submodule/range non-inclusion
   $J_{t_0, t}^{1/p}(L^p(t_0, t_1; X)) \not\subseteq L^\infty(t_0, t_1; X)$ inside
   $\mathbb{R} \to_{\mathrm{volume}|_{(t_0, t_1)}} X$ on nontrivial Banach spaces for $t_0 < t_1$.
2. **Boundedness into $BMO(t_0, t_1; X)$ with exact constant $4 / \Gamma(1/p + 1)$**: proves
   $[J_{t_0, t}^{1/p} f]_{BMO(t_0, t_1; X)} \le \frac{4}{\Gamma(1/p + 1)} \|f\|_{L^p(t_0, t_1; X)}$
   for every $f \in L^p(t_0, t_1; X)$ and constructs the bundled $\mathbb{R}$-linear operator into
   `intervalBMOSubmodule X t₀ t₁`.
3. **Main boundedness theorem into $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$**: constructs the
   continuous $\mathbb{R}$-linear operator
   $J_{t_0, t}^{1/p} : L^p(t_0, t_1; X) \to BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$ for
   $p > 1$ and $\gamma \ge (p - 1) / p$ with explicit operator-norm bound.
4. **Joint intended-domain non-vacuity on an infinite-dimensional Banach space**: proves that
   $E = L^2(\mathbb{R}; \mathbb{R})$ is infinite-dimensional over $\mathbb{R}$ and simultaneously
   witnesses non-degenerate outputs for both the regular-case Sobolev operator ($\alpha = 3/2$) and
   the critical-case $BMO \cap K_{1/2}$ operator ($p = 2$, $\gamma = 1/2$) alongside strictness of
   the ambient inclusions $L^\infty \subsetneq BMO$ and $L^\infty \subsetneq K_{1/2}$.

## Main declarations

- `Papers.«arxiv-2408.10180».not_range_riemannLiouvilleLpCLM_inv_subset_lpSubmodule_top`:
  operator-range formulation of
  $J_{t_0, t}^{1/p}(L^p(t_0, t_1; X)) \not\subseteq L^\infty(t_0, t_1; X)$.
- `Papers.«arxiv-2408.10180».intervalBMOENorm_riemannLiouvilleIntegral_inv_le`,
  `Papers.«arxiv-2408.10180».intervalBMOENorm_riemannLiouvilleIntegral_inv_le_of_memLp`,
  `Papers.«arxiv-2408.10180».memIntervalBMO_riemannLiouvilleIntegral_inv`,
  `Papers.«arxiv-2408.10180».intervalBMOSeminorm_riemannLiouvilleIntegral_inv_le`,
  `Papers.«arxiv-2408.10180».criticalRLToIntervalBMOLinearMap`: $L^p \to BMO$ boundedness with exact
  constant $4 / \Gamma(1/p + 1)$ and bundled linear map into $BMO(t_0, t_1; X)$.
- `Papers.«arxiv-2408.10180».criticalRLToBMOInterKRCLM`,
  `Papers.«arxiv-2408.10180».norm_criticalRLToBMOInterKRCLM_apply_le`,
  `Papers.«arxiv-2408.10180».norm_criticalRLToBMOInterKRCLM_le`,
  `Papers.«arxiv-2408.10180».exists_pos_norm_criticalRLToBMOInterKRCLM_le`: bundled continuous
  linear operator
  $J_{t_0, t}^{1/p} : L^p(t_0, t_1; X) \to BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$ and norm
  estimates for $p > 1$, $\gamma \ge (p - 1) / p$.
- `Papers.«arxiv-2408.10180».not_finiteDimensional_lp_two_real`,
  `Papers.«arxiv-2408.10180».nontrivial_lp_two_real`,
  `Papers.«arxiv-2408.10180».infinite_dim_intended_domain_nonvacuity`: joint non-vacuity on the
  genuine infinite-dimensional Banach space $L^2(\mathbb{R})$.

## Source correspondence

* `main.tex` (Section 5, `\label{HL01}`, line 546):
  - `Papers.«arxiv-2408.10180».not_range_riemannLiouvilleLpCLM_inv_subset_lpSubmodule_top`.
* `main.tex` (Section 5, `\label{final011}`, lines 567–604):
  - `Papers.«arxiv-2408.10180».intervalBMOENorm_riemannLiouvilleIntegral_inv_le`,
    `Papers.«arxiv-2408.10180».intervalBMOENorm_riemannLiouvilleIntegral_inv_le_of_memLp`,
    `Papers.«arxiv-2408.10180».memIntervalBMO_riemannLiouvilleIntegral_inv`,
    `Papers.«arxiv-2408.10180».intervalBMOSeminorm_riemannLiouvilleIntegral_inv_le`,
    `Papers.«arxiv-2408.10180».intervalBMOSeminorm_riemannLiouvilleIntegral_inv_le_of_memLp`,
    `Papers.«arxiv-2408.10180».criticalRLToIntervalBMOLinearMap`.
* `main.tex` (Section 5, final theorem, lines 635–640):
  - `Papers.«arxiv-2408.10180».criticalRLToBMOInterKRCLM`,
    `Papers.«arxiv-2408.10180».criticalRLToBMOInterKRCLM_toKarapetyantsRubin`,
    `Papers.«arxiv-2408.10180».coeFn_criticalRLToBMOInterKRCLM_toAEEqFun`,
    `Papers.«arxiv-2408.10180».norm_criticalRLToBMOInterKRCLM_apply_le`,
    `Papers.«arxiv-2408.10180».norm_criticalRLToBMOInterKRCLM_le`,
    `Papers.«arxiv-2408.10180».exists_pos_norm_criticalRLToBMOInterKRCLM_le`.

## Formalization notes

* **Swapped norm subscripts in the final theorem (line 637)**: line 637 prints
  $\|J_{t_0, t}^{1/p} f\|_{K_\gamma(t_0, t_1; X)} \le K \|f\|_\gamma$ for $f \in L^p(t_0, t_1; X)$,
  interchanging the domain norm $\|\cdot\|_{L^p}$ and codomain norm $\|\cdot\|_\gamma$. The
  intended operator boundedness $\|J_{t_0, t}^{1/p} f\|_\gamma \le K \|f\|_{L^p}$ is formalized
  here in `Papers.«arxiv-2408.10180».exists_pos_norm_criticalRLToBMOInterKRCLM_le`, while the
  domain-mismatch witness for line 637 is formalized in
  `Papers.«arxiv-2408.10180».CriticalErratum`.
-/

public section

namespace Papers.arxiv_2408_10180

open Cardinal Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### Submodule Image Non-Inclusion into $L^\infty(t_0, t_1; X)$ -/

section RangeNonInclusion

/-- Operator-range formulation of $J_{t_0, t}^{1/p}(L^p(t_0, t_1; X)) \not\subseteq
L^\infty(t_0, t_1; X)$: on any nontrivial real Banach space $X$ with $p > 1$ and $t_0 < t_1$, the
range of $J_{t_0, t}^{1/p}$ on $L^p(t_0, t_1; X)$ inside
$\mathbb{R} \to_{\mathrm{volume}|_{(t_0, t_1)}} X$ is not contained in
$L^\infty(t_0, t_1; X)$. -/
theorem not_range_riemannLiouvilleLpCLM_inv_subset_lpSubmodule_top
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]
    {p t₀ t₁ : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)] (ht : t₀ < t₁) :
    ¬ Set.range (fun f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) ↦
        (riemannLiouvilleLpCLM X (1 / p) (ENNReal.ofReal p) t₀ t₁ f :
          ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X)) ⊆
      (Lp.LpSubmodule ℝ X ⊤ (volume.restrict (Ioo t₀ t₁)) : Set _) := by
  intro hsub
  obtain ⟨f, hf_not⟩ := exists_lp_not_memLp_top_riemannLiouvilleIntegral_inv (X := X) hp ht
  have hmem : (riemannLiouvilleLpCLM X (1 / p) (ENNReal.ofReal p) t₀ t₁ f :
      ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X) ∈
        Lp.LpSubmodule ℝ X ⊤ (volume.restrict (Ioo t₀ t₁)) := hsub ⟨f, rfl⟩
  have htop : MemLp (⇑(riemannLiouvilleLpCLM X (1 / p) (ENNReal.ofReal p) t₀ t₁ f)) ⊤
      (volume.restrict (Ioo t₀ t₁)) := Lp.mem_Lp_iff_memLp.mp hmem
  have hα : 0 < 1 / p := one_div_pos.mpr (zero_lt_one.trans hp)
  exact hf_not (htop.ae_eq (coeFn_riemannLiouvilleLpCLM_of_pos hα f))

end RangeNonInclusion

/-! ### Critical Boundedness into $BMO(t_0, t_1; X)$ with Exact Constant $4 / \Gamma(1/p + 1)$ -/

section CriticalBMO

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Extended-nonnegative interval BMO bound for the critical Riemann–Liouville fractional integral
on `Lp`: for $p > 1$ and $f \in L^p(t_0, t_1; X)$,
$$[J_{t_0, t}^{1/p} f]_{BMO(t_0, t_1; X)} \le
  \frac{4}{\Gamma(1/p + 1)} \|f\|_{L^p(t_0, t_1; X)}$$
in `ℝ≥0∞`. -/
theorem intervalBMOENorm_riemannLiouvilleIntegral_inv_le {p t₀ t₁ : ℝ} (hp : 1 < p)
    (f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    intervalBMOENorm t₀ t₁ (riemannLiouvilleIntegral (1 / p) t₀ (⇑f)) ≤
      ENNReal.ofReal ((4 / Real.Gamma (1 / p + 1)) * ‖f‖) :=
  intervalBMOENorm_le_iff.mpr fun _ _ ha hab hb ↦
    setLAverage_Icc_riemannLiouvilleIntegral_inv_le hp ha hab hb f

/-- Extended-nonnegative interval BMO bound for the critical Riemann–Liouville fractional integral
of a `MemLp` representative: for $p > 1$ and $f \in \mathcal{L}^p(t_0, t_1; X)$,
`intervalBMOENorm t₀ t₁ (riemannLiouvilleIntegral (1 / p) t₀ f)` is at most
`ENNReal.ofReal (4 / Real.Gamma (1 / p + 1)) * eLpNorm f (ENNReal.ofReal p) _`. -/
theorem intervalBMOENorm_riemannLiouvilleIntegral_inv_le_of_memLp {p t₀ t₁ : ℝ} {f : ℝ → X}
    (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    intervalBMOENorm t₀ t₁ (riemannLiouvilleIntegral (1 / p) t₀ f) ≤
      ENNReal.ofReal (4 / Real.Gamma (1 / p + 1)) *
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hG1 : 0 < Real.Gamma (1 / p + 1) :=
    Real.Gamma_pos_of_pos (add_pos (one_div_pos.mpr hp0) one_pos)
  let F : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) := hf.toLp f
  have hae : riemannLiouvilleIntegral (1 / p) t₀ f =ᵐ[volume.restrict (Ioo t₀ t₁)]
      riemannLiouvilleIntegral (1 / p) t₀ (⇑F) :=
    riemannLiouvilleIntegral_ae_eq_of_ae_eq hf.coeFn_toLp.symm
  rw [intervalBMOENorm_congr_ae hae]
  refine (intervalBMOENorm_riemannLiouvilleIntegral_inv_le hp F).trans_eq ?_
  rw [ENNReal.ofReal_mul (div_nonneg (by norm_num) hG1.le), Lp.norm_toLp,
    ENNReal.ofReal_toReal hf.eLpNorm_ne_top]

/-- For $p > 1$ and $f \in \mathcal{L}^p(t_0, t_1; X)$, the critical Riemann–Liouville fractional
integral $J_{t_0, t}^{1/p} f$ belongs to $BMO(t_0, t_1; X)$. -/
theorem memIntervalBMO_riemannLiouvilleIntegral_inv {p t₀ t₁ : ℝ} {f : ℝ → X}
    (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    MemIntervalBMO t₀ t₁ (riemannLiouvilleIntegral (1 / p) t₀ f) :=
  memIntervalBMO_iff.mpr
    ⟨(integrableOn_riemannLiouvilleIntegral_inv hp hf).locallyIntegrableOn,
      (intervalBMOENorm_riemannLiouvilleIntegral_inv_le_of_memLp hp hf).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)⟩

/-- Real-valued interval BMO seminorm bound for the critical Riemann–Liouville fractional integral:
for $p > 1$ and $f \in L^p(t_0, t_1; X)$,
$$[J_{t_0, t}^{1/p} f]_{BMO(t_0, t_1; X)} \le
  \frac{4}{\Gamma(1/p + 1)} \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem intervalBMOSeminorm_riemannLiouvilleIntegral_inv_le {p t₀ t₁ : ℝ} (hp : 1 < p)
    (f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    intervalBMOSeminorm t₀ t₁ (riemannLiouvilleIntegral (1 / p) t₀ (⇑f)) ≤
      (4 / Real.Gamma (1 / p + 1)) * ‖f‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hG1 : 0 < Real.Gamma (1 / p + 1) :=
    Real.Gamma_pos_of_pos (add_pos (one_div_pos.mpr hp0) one_pos)
  have hnorm_nn : 0 ≤ ‖f‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
  have hnn : 0 ≤ (4 / Real.Gamma (1 / p + 1)) * ‖f‖ :=
    mul_nonneg (div_nonneg (by norm_num) hG1.le) hnorm_nn
  rw [intervalBMOSeminorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (intervalBMOENorm_riemannLiouvilleIntegral_inv_le hp f)).trans_eq
    (ENNReal.toReal_ofReal hnn)

/-- `MemLp`-level real interval BMO seminorm bound for $J_{t_0, t}^{1/p} f$ ($p > 1$). -/
theorem intervalBMOSeminorm_riemannLiouvilleIntegral_inv_le_of_memLp {p t₀ t₁ : ℝ} {f : ℝ → X}
    (hp : 1 < p) (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    intervalBMOSeminorm t₀ t₁ (riemannLiouvilleIntegral (1 / p) t₀ f) ≤
      (4 / Real.Gamma (1 / p + 1)) *
        (eLpNorm f (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))).toReal := by
  let F : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) := hf.toLp f
  have hae : riemannLiouvilleIntegral (1 / p) t₀ f =ᵐ[volume.restrict (Ioo t₀ t₁)]
      riemannLiouvilleIntegral (1 / p) t₀ (⇑F) :=
    riemannLiouvilleIntegral_ae_eq_of_ae_eq hf.coeFn_toLp.symm
  rw [intervalBMOSeminorm_congr_ae hae, ← Lp.norm_toLp f hf]
  exact intervalBMOSeminorm_riemannLiouvilleIntegral_inv_le hp F

variable (X) in
/-- Bundled $\mathbb{R}$-linear operator
$J_{t_0, t}^{1/p} : L^p(t_0, t_1; X) \to BMO(t_0, t_1; X)$ for $p > 1$. -/
noncomputable def criticalRLToIntervalBMOLinearMap {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (t₀ t₁ : ℝ) :
    Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) →ₗ[ℝ]
      intervalBMOSubmodule X t₀ t₁ :=
  ((Lp.LpSubmodule ℝ X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))).subtype.comp
    (riemannLiouvilleLpCLM X (1 / p) (ENNReal.ofReal p) t₀ t₁).toLinearMap).codRestrict
    (intervalBMOSubmodule X t₀ t₁) fun f ↦ by
      rw [mem_intervalBMOSubmodule_iff]
      have hα : 0 < 1 / p := one_div_pos.mpr (zero_lt_one.trans hp)
      exact (memIntervalBMO_riemannLiouvilleIntegral_inv hp (Lp.memLp f)).congr_ae
        (coeFn_riemannLiouvilleLpCLM_of_pos hα f).symm

/-- Definitional equality between `criticalRLToIntervalBMOLinearMap` and `riemannLiouvilleLpCLM` in
$\mathbb{R} \to_{\mathrm{volume}|_{(t_0, t_1)}} X$. -/
lemma criticalRLToIntervalBMOLinearMap_def {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (t₀ t₁ : ℝ)
    (f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    (criticalRLToIntervalBMOLinearMap X hp t₀ t₁ f :
        ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X) =
      (riemannLiouvilleLpCLM X (1 / p) (ENNReal.ofReal p) t₀ t₁ f :
        ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X) := by
  rfl

@[simp, grind =]
theorem coe_criticalRLToIntervalBMOLinearMap {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (t₀ t₁ : ℝ)
    (f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    (criticalRLToIntervalBMOLinearMap X hp t₀ t₁ f :
        ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X) =
      (riemannLiouvilleLpCLM X (1 / p) (ENNReal.ofReal p) t₀ t₁ f :
        ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X) := by
  rfl

/-- Almost-everywhere evaluation of `criticalRLToIntervalBMOLinearMap` on $(t_0, t_1)$. -/
theorem coeFn_criticalRLToIntervalBMOLinearMap {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {t₀ t₁ : ℝ}
    (f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    ⇑(criticalRLToIntervalBMOLinearMap X hp t₀ t₁ f :
        ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X) =ᵐ[volume.restrict (Ioo t₀ t₁)]
      riemannLiouvilleIntegral (1 / p) t₀ (⇑f) :=
  coeFn_riemannLiouvilleLpCLM_of_pos (one_div_pos.mpr (zero_lt_one.trans hp)) f

end CriticalBMO

/-! ### Main Theorem: Boundedness into $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$ -/

section MainTheorem

/-- Bundled continuous $\mathbb{R}$-linear operator
$$J_{t_0, t}^{1/p} : L^p(t_0, t_1; X) \to BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$$
for $p > 1$ and $\gamma \ge (p - 1) / p$. -/
noncomputable def criticalRLToBMOInterKRCLM (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p γ : ℝ} (hp : 1 < p) (hγ : (p - 1) / p ≤ γ) [Fact (1 ≤ ENNReal.ofReal p)] (t₀ t₁ : ℝ) :
    Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) →L[ℝ]
      BMOInterKR X γ t₀ t₁ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨(criticalRLToKRCLM X hp hγ t₀ t₁ f).toAEEqFun,
          mem_bmoInterKRSubmodule_iff.mpr
            ⟨(memIntervalBMO_riemannLiouvilleIntegral_inv hp (Lp.memLp f)).congr_ae
                (coeFn_criticalRLToKRCLM_toAEEqFun (X := X) hp hγ t₀ t₁ f).symm,
              (criticalRLToKRCLM X hp hγ t₀ t₁ f).memKR⟩⟩
      map_add' := fun f g ↦ BMOInterKR.ext
        (congrArg KarapetyantsRubin.toAEEqFun (map_add (criticalRLToKRCLM X hp hγ t₀ t₁) f g))
      map_smul' := fun c f ↦ BMOInterKR.ext
        (congrArg KarapetyantsRubin.toAEEqFun (map_smul (criticalRLToKRCLM X hp hγ t₀ t₁) c f)) }
    (4 / Real.Gamma (1 / p + 1) + 2 * p ^ 2 * max 1 (t₁ - t₀) / Real.Gamma (1 / p))
    fun f ↦ by
      have hae := coeFn_criticalRLToKRCLM_toAEEqFun (X := X) hp hγ t₀ t₁ f
      change intervalBMOSeminorm t₀ t₁ (⇑(criticalRLToKRCLM X hp hγ t₀ t₁ f).toAEEqFun) +
          krNorm γ t₀ t₁ (⇑(criticalRLToKRCLM X hp hγ t₀ t₁ f).toAEEqFun) ≤ _
      rw [intervalBMOSeminorm_congr_ae hae, krNorm_congr_ae hae, add_mul]
      refine add_le_add (intervalBMOSeminorm_riemannLiouvilleIntegral_inv_le hp f) ?_
      rcases le_or_gt t₁ t₀ with hle | hlt
      · have h0 : volume.restrict (Ioo t₀ t₁) = 0 := by simp [Ioo_eq_empty_of_le hle]
        have hp0 : 0 < p := zero_lt_one.trans hp
        have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp0)
        simp only [krNorm_def, krENorm_def, h0, eLpNorm_measure_zero, mul_zero]
        rw [ENNReal.iSup_eq_zero.mpr (by simp), ENNReal.toReal_zero]
        positivity
      · exact krNorm_riemannLiouvilleIntegral_inv_le hp hγ hlt.le f

section MainTheoremAPI

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Underlying `AEEqFun` of `criticalRLToBMOInterKRCLM`. -/
lemma criticalRLToBMOInterKRCLM_toAEEqFun {p γ : ℝ} (hp : 1 < p) (hγ : (p - 1) / p ≤ γ)
    [Fact (1 ≤ ENNReal.ofReal p)] (t₀ t₁ : ℝ)
    (f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    (criticalRLToBMOInterKRCLM X hp hγ t₀ t₁ f).toAEEqFun =
      (criticalRLToKRCLM X hp hγ t₀ t₁ f).toAEEqFun := by
  rfl

@[simp, grind =]
theorem criticalRLToBMOInterKRCLM_toKarapetyantsRubin {p γ : ℝ} (hp : 1 < p)
    (hγ : (p - 1) / p ≤ γ) [Fact (1 ≤ ENNReal.ofReal p)] (t₀ t₁ : ℝ)
    (f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    (criticalRLToBMOInterKRCLM X hp hγ t₀ t₁ f).toKarapetyantsRubin =
      criticalRLToKRCLM X hp hγ t₀ t₁ f :=
  KarapetyantsRubin.ext ((BMOInterKR.toKarapetyantsRubin_toAEEqFun _).trans
    (criticalRLToBMOInterKRCLM_toAEEqFun hp hγ t₀ t₁ f))

/-- Almost-everywhere representation of `criticalRLToBMOInterKRCLM X hp hγ t₀ t₁ f` on
$(t_0, t_1)$ by `riemannLiouvilleIntegral (1 / p) t₀ (⇑f)`. -/
theorem coeFn_criticalRLToBMOInterKRCLM_toAEEqFun {p γ : ℝ} (hp : 1 < p)
    (hγ : (p - 1) / p ≤ γ) [Fact (1 ≤ ENNReal.ofReal p)] (t₀ t₁ : ℝ)
    (f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    ⇑(criticalRLToBMOInterKRCLM X hp hγ t₀ t₁ f).toAEEqFun =ᵐ[volume.restrict (Ioo t₀ t₁)]
      riemannLiouvilleIntegral (1 / p) t₀ (⇑f) :=
  coeFn_criticalRLToKRCLM_toAEEqFun (X := X) hp hγ t₀ t₁ f

/-- Quantitative pointwise $BMO \cap K_\gamma$ norm bound for `criticalRLToBMOInterKRCLM`: for
$p > 1$, $\gamma \ge (p - 1) / p$, and $t_0 \le t_1$,
$$\|J_{t_0, t}^{1/p} f\|_\gamma \le
  \left(\frac{4}{\Gamma(1/p + 1)} +
    \frac{2 p^2 \max(1, t_1 - t_0)}{\Gamma(1/p)}\right) \|f\|_{L^p(t_0, t_1; X)}.$$ -/
theorem norm_criticalRLToBMOInterKRCLM_apply_le {p γ t₀ t₁ : ℝ} (hp : 1 < p)
    (hγ : (p - 1) / p ≤ γ) [Fact (1 ≤ ENNReal.ofReal p)] (ht : t₀ ≤ t₁)
    (f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁))) :
    ‖criticalRLToBMOInterKRCLM X hp hγ t₀ t₁ f‖ ≤
      (4 / Real.Gamma (1 / p + 1) + 2 * p ^ 2 * max 1 (t₁ - t₀) / Real.Gamma (1 / p)) * ‖f‖ := by
  have hae := coeFn_criticalRLToBMOInterKRCLM_toAEEqFun (X := X) hp hγ t₀ t₁ f
  rw [BMOInterKR.norm_def, intervalBMOSeminorm_congr_ae hae, krNorm_congr_ae hae, add_mul]
  exact add_le_add (intervalBMOSeminorm_riemannLiouvilleIntegral_inv_le hp f)
    (krNorm_riemannLiouvilleIntegral_inv_le hp hγ ht f)

variable (X) in
/-- Operator-norm bound on
$J_{t_0, t}^{1/p} : L^p(t_0, t_1; X) \to BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$ for
$p > 1$, $\gamma \ge (p - 1) / p$, and $t_0 \le t_1$. -/
theorem norm_criticalRLToBMOInterKRCLM_le {p γ t₀ t₁ : ℝ} (hp : 1 < p)
    (hγ : (p - 1) / p ≤ γ) [Fact (1 ≤ ENNReal.ofReal p)] (ht : t₀ ≤ t₁) :
    ‖criticalRLToBMOInterKRCLM X hp hγ t₀ t₁‖ ≤
      4 / Real.Gamma (1 / p + 1) + 2 * p ^ 2 * max 1 (t₁ - t₀) / Real.Gamma (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hG1 : 0 < Real.Gamma (1 / p + 1) :=
    Real.Gamma_pos_of_pos (add_pos (one_div_pos.mpr hp0) one_pos)
  have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp0)
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_criticalRLToBMOInterKRCLM_apply_le hp hγ ht)

variable (X) in
/-- Existential operator boundedness of
$J_{t_0, t}^{1/p} : L^p(t_0, t_1; X) \to BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$: for
$p > 1$ and $\gamma \ge (p - 1) / p$, there exists $K > 0$ such that
$\|J_{t_0, t}^{1/p} f\|_\gamma \le K \|f\|_{L^p(t_0, t_1; X)}$ for every
$f \in L^p(t_0, t_1; X)$. -/
theorem exists_pos_norm_criticalRLToBMOInterKRCLM_le {p γ : ℝ} (hp : 1 < p)
    (hγ : (p - 1) / p ≤ γ) [Fact (1 ≤ ENNReal.ofReal p)] (t₀ t₁ : ℝ) :
    ∃ K > 0, ∀ f : Lp X (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)),
      ‖criticalRLToBMOInterKRCLM X hp hγ t₀ t₁ f‖ ≤ K * ‖f‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hG1 : 0 < Real.Gamma (1 / p + 1) :=
    Real.Gamma_pos_of_pos (add_pos (one_div_pos.mpr hp0) one_pos)
  have hG : 0 < Real.Gamma (1 / p) := Real.Gamma_pos_of_pos (one_div_pos.mpr hp0)
  let K := 4 / Real.Gamma (1 / p + 1) + 2 * p ^ 2 * max 1 (t₁ - t₀) / Real.Gamma (1 / p)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, fun f ↦ ?_⟩
  rcases le_or_gt t₁ t₀ with hle | hlt
  · have h0 : volume.restrict (Ioo t₀ t₁) = 0 := by simp [Ioo_eq_empty_of_le hle]
    have hae := coeFn_criticalRLToBMOInterKRCLM_toAEEqFun (X := X) hp hγ t₀ t₁ f
    have hnorm0 : ‖criticalRLToBMOInterKRCLM X hp hγ t₀ t₁ f‖ = 0 := by
      rw [BMOInterKR.norm_def, intervalBMOSeminorm_congr_ae hae, krNorm_congr_ae hae,
        intervalBMOSeminorm_def, intervalBMOENorm_of_ge hle, ENNReal.toReal_zero, zero_add,
        krNorm_def, krENorm_def]
      simp [h0]
    rw [hnorm0]
    exact mul_nonneg hK.le (norm_nonneg f)
  · exact norm_criticalRLToBMOInterKRCLM_apply_le hp hγ hlt.le f

end MainTheoremAPI

end MainTheorem

/-! ### Joint Intended-Domain Non-Vacuity on Infinite-Dimensional $L^2(\mathbb{R})$ -/

section InfiniteDimNonVacuity

/-- The real Hilbert/Banach space $L^2(\mathbb{R}; \mathbb{R})$ with respect to Lebesgue measure
is not finite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_lp_two_real :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume : Measure ℝ)) := by
  intro hfin
  let u : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun n ↦
    indicatorConstLp 2 measurableSet_Ioo
      (measure_Ioo_lt_top (a := (n : ℝ)) (b := (n : ℝ) + 1)).ne (1 : ℝ)
  have hon : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp [u]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioo measurableSet_Ioo
      measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne]
    split_ifs with hij
    · subst hij
      rw [inter_self, Measure.real, Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_one,
        ENNReal.toReal_one]
    · have hdisj : Ioo (i : ℝ) ((i : ℝ) + 1) ∩ Ioo (j : ℝ) ((j : ℝ) + 1) = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false]
        rintro ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hij_le : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith
        · have hji_le : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith
      rw [hdisj, measureReal_empty]
  have hcard := hon.linearIndependent.lt_aleph0_of_finiteDimensional
  rw [Cardinal.mk_nat] at hcard
  exact lt_irrefl ℵ₀ hcard

/-- The real Banach space $L^2(\mathbb{R}; \mathbb{R})$ is nontrivial. -/
theorem nontrivial_lp_two_real : Nontrivial (Lp ℝ 2 (volume : Measure ℝ)) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact not_finiteDimensional_lp_two_real inferInstance

/-- Scoped `Fact (1 ≤ ENNReal.ofReal 2)` instance enabling continuous linear operator instances on
$L^2(t_0, t_1; X)$ written with exponent `ENNReal.ofReal 2`. -/
scoped instance instFactOneLeOfRealTwo : Fact (1 ≤ ENNReal.ofReal 2) :=
  ⟨ENNReal.one_le_ofReal.mpr one_le_two⟩

/-- **Joint intended-domain non-vacuity**: on the genuine infinite-dimensional real Banach space
$E = L^2(\mathbb{R})$ over $(t_0, t_1) = (0, 1)$, there exist concrete Bochner-integrable inputs
$F_1 \in L^1(0, 1; L^2(\mathbb{R}))$ and $F_2 \in L^2(0, 1; L^2(\mathbb{R}))$ simultaneously
witnessing:
1. infinite-dimensionality $\neg \mathrm{FiniteDimensional}\,\mathbb{R}\,L^2(\mathbb{R})$,
2. non-degenerate output $\|J_{0, t}^{3/2} F_1\|_{W_{RL}^{3/2, 1}(0, 1; L^2(\mathbb{R}))} > 0$,
3. non-degenerate output
   $\|J_{0, t}^{1/2} F_2\|_{BMO(0, 1; L^2(\mathbb{R})) \cap K_{1/2}(0, 1; L^2(\mathbb{R}))} > 0$,
4. strictness of the ambient inclusions $L^\infty(0, 1; L^2(\mathbb{R})) \subsetneq
   BMO(0, 1; L^2(\mathbb{R}))$ and $L^\infty(0, 1; L^2(\mathbb{R})) \subsetneq
   K_{1/2}(0, 1; L^2(\mathbb{R}))$. -/
theorem infinite_dim_intended_domain_nonvacuity :
    let E := Lp ℝ 2 (volume : Measure ℝ)
    let μ := volume.restrict (Ioo (0 : ℝ) 1)
    ∃ (F₁ : Lp E 1 μ) (F₂ : Lp E (ENNReal.ofReal 2) μ),
      ¬ FiniteDimensional ℝ E ∧
        0 < ‖riemannLiouvilleRLSobolevCLM E (by norm_num : (1 : ℝ) ≤ 3 / 2) 0 1 F₁‖ ∧
        0 < ‖criticalRLToBMOInterKRCLM E one_lt_two
          (by norm_num : (2 - 1) / 2 ≤ (1 / 2 : ℝ)) 0 1 F₂‖ ∧
        Lp.LpSubmodule ℝ E ⊤ μ < intervalBMOSubmodule E 0 1 ∧
        Lp.LpSubmodule ℝ E ⊤ μ < krSubmodule E (1 / 2) 0 1 := by
  let E := Lp ℝ 2 (volume : Measure ℝ)
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have : Nontrivial E := nontrivial_lp_two_real
  let e₀ : E := indicatorConstLp 2 measurableSet_Ioo
    (measure_Ioo_lt_top (a := (0 : ℝ)) (b := 1)).ne (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq,
        L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioo
          measurableSet_Ioo measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne,
        inter_self, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
        ENNReal.toReal_one]
    nlinarith [norm_nonneg e₀]
  have hμ_univ : μ univ = 1 := by
    simp [μ, Real.volume_Ioo]
  let F₁ : Lp E 1 μ := (memLp_const e₀).toLp (fun _ ↦ e₀)
  let F₂ : Lp E (ENNReal.ofReal 2) μ := (memLp_const e₀).toLp (fun _ ↦ e₀)
  refine ⟨F₁, F₂, not_finiteDimensional_lp_two_real, ?_, ?_,
    lpSubmodule_top_lt_intervalBMOSubmodule E zero_lt_one,
    lpSubmodule_top_lt_krSubmodule E (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one⟩
  · have hμ_ne0 : μ ≠ 0 := fun h ↦ by simp [h] at hμ_univ
    have hF₁_norm : ‖F₁‖ = 1 := by
      rw [Lp.norm_toLp, eLpNorm_const e₀ one_ne_zero hμ_ne0, hμ_univ,
        ENNReal.one_rpow, mul_one, ← ofReal_norm, he₀_norm, ENNReal.ofReal_one,
        ENNReal.toReal_one]
    have hle := BochnerRLSobolev.norm_weakRLDerivLp_le
      (riemannLiouvilleRLSobolevCLM E (by norm_num : (1 : ℝ) ≤ 3 / 2) 0 1 F₁)
    rw [weakRLDerivLp_riemannLiouvilleRLSobolevCLM, hF₁_norm] at hle
    exact zero_lt_one.trans_le hle
  · have hγ : (2 - 1) / 2 ≤ (1 / 2 : ℝ) := by norm_num
    let φ := criticalRLToBMOInterKRCLM E one_lt_two hγ 0 1 F₂
    have hae₁ : ⇑φ.toAEEqFun =ᵐ[μ] riemannLiouvilleIntegral (1 / 2) 0 (⇑F₂) :=
      coeFn_criticalRLToBMOInterKRCLM_toAEEqFun (X := E) one_lt_two hγ 0 1 F₂
    have hae₂ : riemannLiouvilleIntegral (1 / 2) 0 (⇑F₂) =ᵐ[μ]
        riemannLiouvilleIntegral (1 / 2) 0 (fun _ ↦ e₀) :=
      riemannLiouvilleIntegral_ae_eq_of_ae_eq (MemLp.coeFn_toLp (memLp_const e₀))
    have hkr_const : MemKR (1 / 2) 0 1 (riemannLiouvilleIntegral (1 / 2) 0 (fun _ ↦ e₀)) :=
      φ.memKR.congr_ae (hae₁.trans hae₂)
    have hkr_le : ∫ x in Ioo (0 : ℝ) 1, ‖riemannLiouvilleIntegral (1 / 2) 0 (fun _ ↦ e₀) x‖ ≤
        ‖φ‖ := by
      refine (integral_norm_le_krNorm hkr_const).trans ?_
      rw [← krNorm_congr_ae (hae₁.trans hae₂)]
      exact BMOInterKR.krNorm_le_norm φ
    let c := (1 / 4 : ℝ) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 2 + 1)
    have hc_pos : 0 < c :=
      div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by norm_num))
    have hsub : Ioo (1 / 4 : ℝ) 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo (by norm_num) le_rfl
    have hlow : ∫ _ in Ioo (1 / 4 : ℝ) 1, c ≤
        ∫ x in Ioo (0 : ℝ) 1, ‖riemannLiouvilleIntegral (1 / 2) 0 (fun _ ↦ e₀) x‖ := by
      refine (setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne)
        ((hkr_const.integrableOn.mono_set hsub).norm) measurableSet_Ioo fun x hx ↦ ?_).trans
        (setIntegral_mono_set hkr_const.integrableOn.norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hsub))
      have hx0 : 0 ≤ x := by linarith [hx.1]
      rw [riemannLiouvilleIntegral_const (by norm_num : (0 : ℝ) < 1 / 2) hx0 e₀, sub_zero,
        norm_smul, he₀_norm, mul_one,
        Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg hx0 _)
          (Real.Gamma_pos_of_pos (by norm_num)).le)]
      dsimp [c]
      gcongr
      exact hx.1.le
    have hint_c : 0 < ∫ _ in Ioo (1 / 4 : ℝ) 1, c := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num),
        smul_eq_mul]
      linarith
    exact hint_c.trans_le (hlow.trans hkr_le)

end InfiniteDimNonVacuity

end Papers.arxiv_2408_10180
