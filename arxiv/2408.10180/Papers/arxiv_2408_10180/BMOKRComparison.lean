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

public import Papers.arxiv_2408_10180.BMOChenZhu
public import Papers.arxiv_2408_10180.BMOMosna

import TauCeti.MeasureTheory.Integral.Average

/-!
# Comparison of $BMO \cap L^1$ with $K_\gamma$ and the Intersection Banach Space $BMO \cap K_\gamma$

Establishes the complete inclusion and incomparability hierarchy relating $L^\infty(t_0, t_1; X)$,
$BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X)$, $K_\gamma(t_0, t_1; X)$, and
$\bigcap_{r \ge 1} L^r(t_0, t_1; X)$ on bounded intervals $(t_0, t_1)$, and constructs the bundled
Banach space $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$:

1. **Summary strict chain**: on any nontrivial Banach space with $t_0 < t_1$,
   $$L^\infty(t_0, t_1; X) \subsetneq BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X) \subsetneq
     \bigcap_{r \ge 1} L^r(t_0, t_1; X).$$
2. **Continuous and strict inclusion for $\gamma \ge 1$**: via the Chen–Zhu inequality, every
   $f \in BMO(t_0, t_1; X)$ satisfies $\|f\|_{K_\gamma} \le C \|f\|_{BMO}$ (as well as the product
   bound $C(1 + \|f\|_{L^1})(1 + \|f\|_{BMO})$), giving the strict inclusion
   $BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X) \subsetneq K_\gamma(t_0, t_1; X)$ when `[Nontrivial X]`
   and $t_0 < t_1$.
3. **Incomparability for $0 < \gamma < 1$**: constant functions belong to both spaces, while
   `intervalLogVec` witnesses $BMO \cap L^1 \not\subseteq K_\gamma$ and `halfIntervalLogInvPowVec`
   witnesses $K_\gamma \not\subseteq BMO \cap L^1$ when `[Nontrivial X]` and $t_0 < t_1$.
4. **Banach completeness of $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$**: bundles the
   intersection submodule with $\|\phi\|_\gamma = [\phi]_{BMO} + \|\phi\|_{K_\gamma}$ (equivalent
   within factor $2$ to $\|\phi\|_{BMO} + \|\phi\|_{K_\gamma}$) and proves completeness for every
   real Banach space $X$ and all $\gamma, t_0, t_1 \in \mathbb{R}$.

## Main declarations

- `Papers.«arxiv-2408.10180».lpSubmodule_top_lt_intervalBMOSubmodule_inf_lpSubmodule_one`,
  `Papers.«arxiv-2408.10180».lpSubmodule_top_lt_and_lt_interAllLpSubmodule`: strict chain
  $L^\infty \subsetneq BMO \cap L^1 \subsetneq \bigcap_{r \ge 1} L^r$.
- `Papers.«arxiv-2408.10180».krNorm_le_chenZhuConst_mul_intervalBMONorm`,
  `Papers.«arxiv-2408.10180».krNorm_le_chenZhuConst_mul_one_add_mul_one_add`,
  `Papers.«arxiv-2408.10180».MemIntervalBMO.memKR`,
  `Papers.«arxiv-2408.10180».intervalBMOSubmodule_inf_lpSubmodule_one_lt_krSubmodule`: quantitative
  bounds and strict inclusion $BMO \cap L^1 \subsetneq K_\gamma$ for $\gamma \ge 1$.
- `Papers.«arxiv-2408.10180».const_mem_krSubmodule_and_intervalBMOSubmodule_inf_lpSubmodule_one`,
  `Papers.«arxiv-2408.10180».not_intervalBMOSubmodule_inf_lpSubmodule_one_le_krSubmodule`,
  `Papers.«arxiv-2408.10180».not_krSubmodule_le_intervalBMOSubmodule_inf_lpSubmodule_one`,
  `Papers.«arxiv-2408.10180».incomparable_intervalBMOSubmodule_inf_lpSubmodule_one_krSubmodule`:
  constant-function membership and mutual non-inclusion for $0 < \gamma < 1$.
- `Papers.«arxiv-2408.10180».bmoInterKRSubmodule`, `Papers.«arxiv-2408.10180».BMOInterKR`,
  `Papers.«arxiv-2408.10180».completeSpace_bmoInterKR`: intersection submodule and Banach space
  $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$.

## Source correspondence

* `main.tex` (Section 4.1, Remark 18, `\label{coraux001}`,
  lines 363–367):
  - `Papers.«arxiv-2408.10180».lpSubmodule_top_lt_intervalBMOSubmodule_inf_lpSubmodule_one`,
    `Papers.«arxiv-2408.10180».lpSubmodule_top_lt_and_lt_interAllLpSubmodule`.
* `main.tex` (Section 4.2, Theorem 25, `\label{auxtheo001}`,
  lines 465–484):
  - `Papers.«arxiv-2408.10180».krNorm_le_chenZhuConst_mul_intervalBMONorm`,
    `Papers.«arxiv-2408.10180».krNorm_le_chenZhuConst_mul_one_add_mul_one_add`,
    `Papers.«arxiv-2408.10180».MemIntervalBMO.memKR`,
    `Papers.«arxiv-2408.10180».intervalBMOSubmodule_le_krSubmodule`,
    `Papers.«arxiv-2408.10180».intervalBMOSubmodule_inf_lpSubmodule_one_le_krSubmodule`,
    `Papers.«arxiv-2408.10180».intervalBMOSubmodule_lt_krSubmodule`,
    `Papers.«arxiv-2408.10180».intervalBMOSubmodule_inf_lpSubmodule_one_lt_krSubmodule`,
  `Papers.«arxiv-2408.10180».intervalBMOSubmodule_inf_lpSubmodule_one_eq_krSubmodule_subsingleton`.
* `main.tex` (Section 4.2, Corollary 26, lines 486–496):
  - `Papers.«arxiv-2408.10180».const_mem_krSubmodule_and_intervalBMOSubmodule_inf_lpSubmodule_one`,
    `Papers.«arxiv-2408.10180».not_intervalBMOSubmodule_inf_lpSubmodule_one_le_krSubmodule`,
    `Papers.«arxiv-2408.10180».not_krSubmodule_le_intervalBMOSubmodule_inf_lpSubmodule_one`,
    `Papers.«arxiv-2408.10180».incomparable_intervalBMOSubmodule_inf_lpSubmodule_one_krSubmodule`.
* `main.tex` (Section 4.2, Theorem 27, lines 498–521):
  - `Papers.«arxiv-2408.10180».bmoInterKRSubmodule`,
    `Papers.«arxiv-2408.10180».BMOInterKR`,
    `Papers.«arxiv-2408.10180».BMOInterKR.instNormedAddCommGroup`,
    `Papers.«arxiv-2408.10180».BMOInterKR.instNormedSpace`,
    `Papers.«arxiv-2408.10180».BMOInterKR.instCompleteSpace`,
    `Papers.«arxiv-2408.10180».BMOInterKR.norm_le_intervalBMONorm_add_krNorm`,
    `Papers.«arxiv-2408.10180».BMOInterKR.intervalBMONorm_add_krNorm_le_two_mul_norm`,
    `Papers.«arxiv-2408.10180».completeSpace_bmoInterKR`.

## Formalization notes

1. **Remark 18 (`\label{coraux001}`, line 365)**: writes $BMO(0, 1; X) \cap L^1(t_0, t_1; X)$ with
   $(0, 1)$ in place of $(t_0, t_1)$; formalized on $(t_0, t_1)$ in
   `Papers.«arxiv-2408.10180».lpSubmodule_top_lt_and_lt_interAllLpSubmodule` under `[Nontrivial X]`
   and $t_0 < t_1$.
2. **Theorem 25 (`\label{auxtheo001}`, lines 465, 481) and Corollary 26 (lines 486, 491, 493)**:
   strictness in Theorem 25 and mutual non-inclusion in Corollary 26 require `[Nontrivial X]` and
   $t_0 < t_1$, failing on `[Subsingleton X]` where both spaces reduce to $\{0\}$, as proved in
   `Papers.«arxiv-2408.10180».intervalBMOSubmodule_inf_lpSubmodule_one_eq_krSubmodule_subsingleton`;
   also lines 479 and 490 write $\psi_\gamma : [0, 1] \to \mathbb{R}$ for the $X$-valued witness and
   line 493 writes $BMO(0, 1; X) \cap L^1(t_0, t_1; X)$.
3. **Theorem 27 (line 500)**: writes $\|\phi\|_{BMO(t_0, t_1; X)}$ whereas Definition 12 defines
   only $[\phi]_{BMO(t_0, t_1; X)}$; since $\|\phi\|_{L^1} \le \|\phi\|_{K_\gamma}$, the seminorm
   sum $[\phi]_{BMO} + \|\phi\|_{K_\gamma}$ (`BMOInterKR` norm) is already a Banach-space norm for
   all $\gamma \in \mathbb{R}$ and satisfies
   $\|\phi\| \le \|\phi\|_{BMO} + \|\phi\|_{K_\gamma} \le 2\|\phi\|$
   (`Papers.«arxiv-2408.10180».BMOInterKR.norm_le_intervalBMONorm_add_krNorm`,
   `Papers.«arxiv-2408.10180».BMOInterKR.intervalBMONorm_add_krNorm_le_two_mul_norm`).
-/

public section

namespace Papers.arxiv_2408_10180

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Summary strict chain $L^\infty \subsetneq BMO \cap L^1 \subsetneq \bigcap_{r \ge 1} L^r$ -/

section SummaryChain

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- On any nontrivial Banach space $X$ with $t_0 < t_1$,
$L^\infty(t_0, t_1; X) \subsetneq BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X)$ is strict. -/
theorem lpSubmodule_top_lt_intervalBMOSubmodule_inf_lpSubmodule_one
    [CompleteSpace X] [Nontrivial X] {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    Lp.LpSubmodule ℝ X ⊤ (volume.restrict (Ioo t₀ t₁)) <
      intervalBMOSubmodule X t₀ t₁ ⊓ Lp.LpSubmodule ℝ X 1 (volume.restrict (Ioo t₀ t₁)) := by
  rw [intervalBMOSubmodule_inf_lpSubmodule_one_eq]
  exact lpSubmodule_top_lt_intervalBMOSubmodule X ht

/-- Summary strict inclusion chain on any nontrivial Banach space $X$ with $t_0 < t_1$:
$L^\infty(t_0, t_1; X) \subsetneq BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X) \subsetneq
\bigcap_{r \ge 1} L^r(t_0, t_1; X)$. -/
theorem lpSubmodule_top_lt_and_lt_interAllLpSubmodule
    [CompleteSpace X] [Nontrivial X] {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    Lp.LpSubmodule ℝ X ⊤ (volume.restrict (Ioo t₀ t₁)) <
        intervalBMOSubmodule X t₀ t₁ ⊓ Lp.LpSubmodule ℝ X 1 (volume.restrict (Ioo t₀ t₁)) ∧
      intervalBMOSubmodule X t₀ t₁ ⊓ Lp.LpSubmodule ℝ X 1 (volume.restrict (Ioo t₀ t₁)) <
        interAllLpSubmodule X t₀ t₁ :=
  ⟨lpSubmodule_top_lt_intervalBMOSubmodule_inf_lpSubmodule_one X ht,
    intervalBMOSubmodule_inf_lpSubmodule_one_lt_interAllLpSubmodule X ht⟩

end SummaryChain

/-! ### Continuous and strict inclusion $BMO \cap L^1 \subsetneq K_\gamma$ for $\gamma \ge 1$ -/

section InclusionGeOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

section Complete

variable [CompleteSpace X]

/-- Extended-nonnegative Karapetyants–Rubin norm bound for $f \in BMO(t_0, t_1; X)$ when
$\gamma \ge 1$: $\|f\|_{K_\gamma} \le \mathrm{chenZhuConst}(t_0, t_1)\, \|f\|_{BMO}$ in `ℝ≥0∞`. -/
theorem krENorm_le_chenZhuConst_mul_intervalBMONorm {γ t₀ t₁ : ℝ} {f : ℝ → X}
    (hγ : 1 ≤ γ) (hf : MemIntervalBMO t₀ t₁ f) :
    krENorm γ t₀ t₁ f ≤ ENNReal.ofReal (chenZhuConst t₀ t₁ * intervalBMONorm t₀ t₁ f) := by
  rw [krENorm_le_iff]
  intro r hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hC_pos : 0 < chenZhuConst t₀ t₁ := chenZhuConst_pos t₀ t₁
  let L := (eLpNorm f 1 (volume.restrict (Ioo t₀ t₁))).toReal
  let B := intervalBMONorm t₀ t₁ f
  have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
  have hB_nn : 0 ≤ B := intervalBMONorm_nonneg t₀ t₁ f
  have hLB : L ≤ B := eLpNorm_one_toReal_le_intervalBMONorm t₀ t₁ f
  have hpow_LB : L ^ (1 / r) * B ^ (1 - 1 / r) ≤ B := by
    rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
    · have hL0 : L = 0 := le_antisymm (hLB.trans_eq hB0.symm) hL_nn
      rw [hL0, ← hB0, Real.zero_rpow (one_div_pos.mpr hr_pos).ne', zero_mul]
    · calc
        L ^ (1 / r) * B ^ (1 - 1 / r)
          ≤ B ^ (1 / r) * B ^ (1 - 1 / r) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hL_nn hLB (one_div_nonneg.mpr hr_pos.le))
              (Real.rpow_nonneg hB_nn _)
        _ = B := by rw [← Real.rpow_add hB_pos, add_sub_cancel, Real.rpow_one]
  have hr_le_one : r ^ (-γ) * r ≤ 1 := by
    have hmul_r : r ^ (-γ) * r = r ^ (1 - γ) := by
      nth_rw 2 [← Real.rpow_one r]
      rw [← Real.rpow_add hr_pos]
      congr 1; ring
    rw [hmul_r]
    exact (Real.rpow_le_rpow_of_exponent_le hr (sub_nonpos.mpr hγ)).trans_eq (Real.rpow_zero r)
  have hcz := eLpNorm_toReal_le_chenZhu hf hr
  have hreal : r ^ (-γ) * (eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁))).toReal ≤
      chenZhuConst t₀ t₁ * B := by
    calc
      r ^ (-γ) * (eLpNorm f (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁))).toReal
        ≤ r ^ (-γ) * (chenZhuConst t₀ t₁ * r * L ^ (1 / r) * B ^ (1 - 1 / r)) :=
          mul_le_mul_of_nonneg_left hcz (Real.rpow_nonneg hr_pos.le _)
      _ = chenZhuConst t₀ t₁ * (r ^ (-γ) * r) * (L ^ (1 / r) * B ^ (1 - 1 / r)) := by ring
      _ ≤ chenZhuConst t₀ t₁ * 1 * B := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hr_le_one hC_pos.le) hpow_LB ?_
            (mul_nonneg hC_pos.le zero_le_one)
          exact mul_nonneg (Real.rpow_nonneg hL_nn _) (Real.rpow_nonneg hB_nn _)
      _ = chenZhuConst t₀ t₁ * B := by ring
  rw [← ENNReal.ofReal_toReal (memLp_iff.mp (hf.memLp hr)).ne,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- For $\gamma \ge 1$ on a Banach space $X$, every $f \in BMO(t_0, t_1; X)$ belongs to
$K_\gamma(t_0, t_1; X)$. -/
theorem MemIntervalBMO.memKR {γ t₀ t₁ : ℝ} {f : ℝ → X}
    (hγ : 1 ≤ γ) (hf : MemIntervalBMO t₀ t₁ f) : MemKR γ t₀ t₁ f :=
  MemKR.of_krENorm_lt_top <|
    (krENorm_le_chenZhuConst_mul_intervalBMONorm hγ hf).trans_lt ENNReal.ofReal_lt_top

/-- Quantitative linear bound on the Karapetyants–Rubin norm for $f \in BMO(t_0, t_1; X)$ when
$\gamma \ge 1$:
$\|f\|_{K_\gamma(t_0, t_1; X)} \le \mathrm{chenZhuConst}(t_0, t_1)\, \|f\|_{BMO}$. -/
theorem krNorm_le_chenZhuConst_mul_intervalBMONorm {γ t₀ t₁ : ℝ} {f : ℝ → X}
    (hγ : 1 ≤ γ) (hf : MemIntervalBMO t₀ t₁ f) :
    krNorm γ t₀ t₁ f ≤ chenZhuConst t₀ t₁ * intervalBMONorm t₀ t₁ f := by
  rw [krNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (krENorm_le_chenZhuConst_mul_intervalBMONorm hγ hf)).trans_eq <|
      ENNReal.toReal_ofReal
        (mul_nonneg (chenZhuConst_pos t₀ t₁).le (intervalBMONorm_nonneg t₀ t₁ f))

/-- Product-form Karapetyants–Rubin norm bound for $f \in BMO(t_0, t_1; X)$ when $\gamma \ge 1$:
$\|f\|_{K_\gamma} \le \mathrm{chenZhuConst}(t_0, t_1)\, (1 + \|f\|_{L^1})(1 + \|f\|_{BMO})$. -/
theorem krNorm_le_chenZhuConst_mul_one_add_mul_one_add {γ t₀ t₁ : ℝ} {f : ℝ → X}
    (hγ : 1 ≤ γ) (hf : MemIntervalBMO t₀ t₁ f) :
    krNorm γ t₀ t₁ f ≤
      chenZhuConst t₀ t₁ * (1 + (eLpNorm f 1 (volume.restrict (Ioo t₀ t₁))).toReal) *
        (1 + intervalBMONorm t₀ t₁ f) := by
  refine (krNorm_le_chenZhuConst_mul_intervalBMONorm hγ hf).trans ?_
  have hL : 0 ≤ (eLpNorm f 1 (volume.restrict (Ioo t₀ t₁))).toReal := ENNReal.toReal_nonneg
  have hB : 0 ≤ intervalBMONorm t₀ t₁ f := intervalBMONorm_nonneg t₀ t₁ f
  have hprod : intervalBMONorm t₀ t₁ f ≤
      (1 + (eLpNorm f 1 (volume.restrict (Ioo t₀ t₁))).toReal) * (1 + intervalBMONorm t₀ t₁ f) := by
    nlinarith
  exact (mul_le_mul_of_nonneg_left hprod (chenZhuConst_pos t₀ t₁).le).trans_eq
    (mul_assoc _ _ _).symm

variable (X) in
/-- For $\gamma \ge 1$ on a Banach space $X$, $BMO(t_0, t_1; X) \subseteq K_\gamma(t_0, t_1; X)$. -/
theorem intervalBMOSubmodule_le_krSubmodule {γ : ℝ} (hγ : 1 ≤ γ) (t₀ t₁ : ℝ) :
    intervalBMOSubmodule X t₀ t₁ ≤ krSubmodule X γ t₀ t₁ :=
  fun _ hf ↦ mem_krSubmodule_iff.mpr ((mem_intervalBMOSubmodule_iff.mp hf).memKR hγ)

variable (X) in
/-- For $\gamma \ge 1$ on a Banach space $X$,
$BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X) \subseteq K_\gamma(t_0, t_1; X)$. -/
theorem intervalBMOSubmodule_inf_lpSubmodule_one_le_krSubmodule {γ : ℝ} (hγ : 1 ≤ γ) (t₀ t₁ : ℝ) :
    intervalBMOSubmodule X t₀ t₁ ⊓ Lp.LpSubmodule ℝ X 1 (volume.restrict (Ioo t₀ t₁)) ≤
      krSubmodule X γ t₀ t₁ := by
  rw [intervalBMOSubmodule_inf_lpSubmodule_one_eq]
  exact intervalBMOSubmodule_le_krSubmodule X hγ t₀ t₁

variable (X) in
/-- For $\gamma \ge 1$, $t_0 < t_1$, and any nontrivial Banach space $X$, the inclusion
$BMO(t_0, t_1; X) \subsetneq K_\gamma(t_0, t_1; X)$ is strict. -/
theorem intervalBMOSubmodule_lt_krSubmodule [Nontrivial X] {γ t₀ t₁ : ℝ}
    (hγ : 1 ≤ γ) (ht : t₀ < t₁) :
    intervalBMOSubmodule X t₀ t₁ < krSubmodule X γ t₀ t₁ := by
  refine lt_of_le_not_ge (intervalBMOSubmodule_le_krSubmodule X hγ t₀ t₁) fun hge ↦ ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  let ψ : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X :=
    AEEqFun.mk (halfIntervalLogInvPowVec γ t₀ t₁ x)
      (stronglyMeasurable_halfIntervalLogInvPowVec γ t₀ t₁ x).aestronglyMeasurable
  have hψ_kr : ψ ∈ krSubmodule X γ t₀ t₁ :=
    mem_krSubmodule_iff.mpr <|
      (memKR_halfIntervalLogInvPowVec hγ_pos le_rfl t₀ t₁ x).congr_ae (AEEqFun.coeFn_mk _ _).symm
  exact not_memIntervalBMO_halfIntervalLogInvPowVec hγ_pos ht hx
    ((mem_intervalBMOSubmodule_iff.mp (hge hψ_kr)).congr_ae (AEEqFun.coeFn_mk _ _))

variable (X) in
/-- For $\gamma \ge 1$, $t_0 < t_1$, and any nontrivial Banach space $X$, the inclusion
$BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X) \subsetneq K_\gamma(t_0, t_1; X)$ is strict. -/
theorem intervalBMOSubmodule_inf_lpSubmodule_one_lt_krSubmodule [Nontrivial X] {γ t₀ t₁ : ℝ}
    (hγ : 1 ≤ γ) (ht : t₀ < t₁) :
    intervalBMOSubmodule X t₀ t₁ ⊓ Lp.LpSubmodule ℝ X 1 (volume.restrict (Ioo t₀ t₁)) <
      krSubmodule X γ t₀ t₁ := by
  rw [intervalBMOSubmodule_inf_lpSubmodule_one_eq]
  exact intervalBMOSubmodule_lt_krSubmodule X hγ ht

end Complete

variable (X) in
/-- Degenerate contrast: on a subsingleton normed space,
$BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X) = K_\gamma(t_0, t_1; X)$, showing `[Nontrivial X]` is
necessary for strictness and mutual non-inclusion. -/
theorem intervalBMOSubmodule_inf_lpSubmodule_one_eq_krSubmodule_subsingleton
    [Subsingleton X] (γ t₀ t₁ : ℝ) :
    intervalBMOSubmodule X t₀ t₁ ⊓ Lp.LpSubmodule ℝ X 1 (volume.restrict (Ioo t₀ t₁)) =
      krSubmodule X γ t₀ t₁ := by
  rw [intervalBMOSubmodule_inf_lpSubmodule_one_eq,
    ← lpSubmodule_top_eq_intervalBMOSubmodule_subsingleton,
    lpSubmodule_top_eq_krSubmodule_subsingleton]

end InclusionGeOne

/-! ### Constant membership and mutual non-inclusion for $0 < \gamma < 1$ -/

section IncomparabilityLtOne

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For $\gamma \ge 0$, every constant function equivalence class belongs to both
$K_\gamma(t_0, t_1; X)$ and $BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X)$. -/
theorem const_mem_krSubmodule_and_intervalBMOSubmodule_inf_lpSubmodule_one
    {γ : ℝ} (hγ : 0 ≤ γ) (t₀ t₁ : ℝ) (x : X) :
    let c : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X :=
      AEEqFun.mk (fun _ ↦ x) aestronglyMeasurable_const
    c ∈ krSubmodule X γ t₀ t₁ ∧
      c ∈ intervalBMOSubmodule X t₀ t₁ ⊓ Lp.LpSubmodule ℝ X 1 (volume.restrict (Ioo t₀ t₁)) := by
  intro c
  rw [intervalBMOSubmodule_inf_lpSubmodule_one_eq, mem_krSubmodule_iff,
    mem_intervalBMOSubmodule_iff]
  exact ⟨(memKR_const hγ t₀ t₁ x).congr_ae (AEEqFun.coeFn_mk _ _).symm,
    (memIntervalBMO_of_memLp_top (memLp_top_const x)).congr_ae (AEEqFun.coeFn_mk _ _).symm⟩

variable (X) [CompleteSpace X] [Nontrivial X]

/-- For $0 < \gamma < 1$, $t_0 < t_1$, and any nontrivial Banach space $X$,
$BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X) \not\subseteq K_\gamma(t_0, t_1; X)$, witnessed by
`intervalLogVec t₀ t₁ x`. -/
theorem not_intervalBMOSubmodule_inf_lpSubmodule_one_le_krSubmodule
    {γ t₀ t₁ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (ht : t₀ < t₁) :
    ¬ intervalBMOSubmodule X t₀ t₁ ⊓ Lp.LpSubmodule ℝ X 1 (volume.restrict (Ioo t₀ t₁)) ≤
        krSubmodule X γ t₀ t₁ := by
  intro hle
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let φ : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X :=
    AEEqFun.mk (intervalLogVec t₀ t₁ x)
      (stronglyMeasurable_intervalLogVec t₀ t₁ x).aestronglyMeasurable
  have hφ_bmo : φ ∈ intervalBMOSubmodule X t₀ t₁ ⊓
      Lp.LpSubmodule ℝ X 1 (volume.restrict (Ioo t₀ t₁)) := by
    rw [intervalBMOSubmodule_inf_lpSubmodule_one_eq, mem_intervalBMOSubmodule_iff]
    exact (memIntervalBMO_intervalLogVec t₀ t₁ x).congr_ae (AEEqFun.coeFn_mk _ _).symm
  have hkr : MemKR γ t₀ t₁ (intervalLogVec t₀ t₁ x) :=
    (mem_krSubmodule_iff.mp (hle hφ_bmo)).congr_ae (AEEqFun.coeFn_mk _ _)
  rw [intervalLogVec_eq_neg_intervalLogInvPowVec_one] at hkr
  exact not_memKR_intervalLogInvPowVec_of_lt hγ₀ hγ₁ ht hx (by simpa using hkr.neg)

/-- For $\gamma > 0$, $t_0 < t_1$, and any nontrivial Banach space $X$,
$K_\gamma(t_0, t_1; X) \not\subseteq BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X)$, witnessed by
`halfIntervalLogInvPowVec γ t₀ t₁ x`. -/
theorem not_krSubmodule_le_intervalBMOSubmodule_inf_lpSubmodule_one
    {γ t₀ t₁ : ℝ} (hγ₀ : 0 < γ) (ht : t₀ < t₁) :
    ¬ krSubmodule X γ t₀ t₁ ≤
        intervalBMOSubmodule X t₀ t₁ ⊓ Lp.LpSubmodule ℝ X 1 (volume.restrict (Ioo t₀ t₁)) := by
  intro hle
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let ψ : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X :=
    AEEqFun.mk (halfIntervalLogInvPowVec γ t₀ t₁ x)
      (stronglyMeasurable_halfIntervalLogInvPowVec γ t₀ t₁ x).aestronglyMeasurable
  have hψ_kr : ψ ∈ krSubmodule X γ t₀ t₁ :=
    mem_krSubmodule_iff.mpr <|
      (memKR_halfIntervalLogInvPowVec hγ₀ le_rfl t₀ t₁ x).congr_ae (AEEqFun.coeFn_mk _ _).symm
  have hψ_bmo : ψ ∈ intervalBMOSubmodule X t₀ t₁ := by
    have hmem := hle hψ_kr
    rwa [intervalBMOSubmodule_inf_lpSubmodule_one_eq] at hmem
  exact not_memIntervalBMO_halfIntervalLogInvPowVec hγ₀ ht hx
    ((mem_intervalBMOSubmodule_iff.mp hψ_bmo).congr_ae (AEEqFun.coeFn_mk _ _))

/-- For $0 < \gamma < 1$, $t_0 < t_1$, and any nontrivial Banach space $X$, constant functions
belong to both $K_\gamma(t_0, t_1; X)$ and $BMO(t_0, t_1; X) \cap L^1(t_0, t_1; X)$, while neither
space is contained in the other. -/
theorem incomparable_intervalBMOSubmodule_inf_lpSubmodule_one_krSubmodule
    {γ t₀ t₁ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (ht : t₀ < t₁) :
    (∀ x : X,
      let c : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X :=
        AEEqFun.mk (fun _ ↦ x) aestronglyMeasurable_const
      c ∈ krSubmodule X γ t₀ t₁ ∧
        c ∈ intervalBMOSubmodule X t₀ t₁ ⊓ Lp.LpSubmodule ℝ X 1 (volume.restrict (Ioo t₀ t₁))) ∧
      ¬ intervalBMOSubmodule X t₀ t₁ ⊓ Lp.LpSubmodule ℝ X 1 (volume.restrict (Ioo t₀ t₁)) ≤
          krSubmodule X γ t₀ t₁ ∧
      ¬ krSubmodule X γ t₀ t₁ ≤
          intervalBMOSubmodule X t₀ t₁ ⊓ Lp.LpSubmodule ℝ X 1 (volume.restrict (Ioo t₀ t₁)) :=
  ⟨const_mem_krSubmodule_and_intervalBMOSubmodule_inf_lpSubmodule_one hγ₀.le t₀ t₁,
    not_intervalBMOSubmodule_inf_lpSubmodule_one_le_krSubmodule X hγ₀ hγ₁ ht,
    not_krSubmodule_le_intervalBMOSubmodule_inf_lpSubmodule_one X hγ₀ ht⟩

end IncomparabilityLtOne

/-! ### The Banach space $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$ -/

section BMOInterKRSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable (X) in
/-- Intersection $\mathbb{R}$-submodule $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$ inside
$\mathbb{R} \to_{\mathrm{volume}|_{(t_0, t_1)}} X$. -/
noncomputable def bmoInterKRSubmodule (γ t₀ t₁ : ℝ) :
    Submodule ℝ (ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X) :=
  intervalBMOSubmodule X t₀ t₁ ⊓ krSubmodule X γ t₀ t₁

@[simp, grind =] theorem mem_bmoInterKRSubmodule_iff {γ t₀ t₁ : ℝ}
    {f : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X} :
    f ∈ bmoInterKRSubmodule X γ t₀ t₁ ↔ MemIntervalBMO t₀ t₁ (⇑f) ∧ MemKR γ t₀ t₁ (⇑f) := by
  rw [bmoInterKRSubmodule, Submodule.mem_inf, mem_intervalBMOSubmodule_iff, mem_krSubmodule_iff]

variable (X) in
/-- Bundled intersection space $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$ equipped with the sum
norm $\|\phi\|_\gamma = [\phi]_{BMO(t_0, t_1; X)} + \|\phi\|_{K_\gamma(t_0, t_1; X)}$. -/
@[ext]
structure BMOInterKR (γ t₀ t₁ : ℝ) where
  /-- Underlying almost-everywhere equivalence class in
  $\mathbb{R} \to_{\mathrm{volume}|_{(t_0, t_1)}} X$. -/
  toAEEqFun : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X
  /-- Proof that `toAEEqFun` belongs to `bmoInterKRSubmodule X γ t₀ t₁`. -/
  mem_bmoInterKR : toAEEqFun ∈ bmoInterKRSubmodule X γ t₀ t₁

namespace BMOInterKR

section BasicAPI

variable {γ t₀ t₁ : ℝ}

theorem memIntervalBMO (φ : BMOInterKR X γ t₀ t₁) : MemIntervalBMO t₀ t₁ (⇑φ.toAEEqFun) :=
  (mem_bmoInterKRSubmodule_iff.mp φ.mem_bmoInterKR).1

theorem memKR (φ : BMOInterKR X γ t₀ t₁) : MemKR γ t₀ t₁ (⇑φ.toAEEqFun) :=
  (mem_bmoInterKRSubmodule_iff.mp φ.mem_bmoInterKR).2

theorem toAEEqFun_injective : Function.Injective (toAEEqFun : BMOInterKR X γ t₀ t₁ → _) :=
  fun _ _ ↦ BMOInterKR.ext

/-- Canonical projection of `BMOInterKR X γ t₀ t₁` to `KarapetyantsRubin X γ t₀ t₁`. -/
noncomputable def toKarapetyantsRubin (φ : BMOInterKR X γ t₀ t₁) :
    KarapetyantsRubin X γ t₀ t₁ := ⟨φ.toAEEqFun, mem_krSubmodule_iff.mpr φ.memKR⟩

@[simp, grind =] theorem toKarapetyantsRubin_toAEEqFun (φ : BMOInterKR X γ t₀ t₁) :
    φ.toKarapetyantsRubin.toAEEqFun = φ.toAEEqFun := by rfl

/-- Zero element of $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$. -/
noncomputable instance instZero : Zero (BMOInterKR X γ t₀ t₁) :=
  ⟨⟨0, (bmoInterKRSubmodule X γ t₀ t₁).zero_mem⟩⟩

/-- Addition on $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$. -/
noncomputable instance instAdd : Add (BMOInterKR X γ t₀ t₁) :=
  ⟨fun φ ψ ↦ ⟨φ.1 + ψ.1, (bmoInterKRSubmodule X γ t₀ t₁).add_mem φ.2 ψ.2⟩⟩

/-- Negation on $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$. -/
noncomputable instance instNeg : Neg (BMOInterKR X γ t₀ t₁) :=
  ⟨fun φ ↦ ⟨-φ.1, (bmoInterKRSubmodule X γ t₀ t₁).neg_mem φ.2⟩⟩

/-- Subtraction on $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$. -/
noncomputable instance instSub : Sub (BMOInterKR X γ t₀ t₁) :=
  ⟨fun φ ψ ↦ ⟨φ.1 - ψ.1, (bmoInterKRSubmodule X γ t₀ t₁).sub_mem φ.2 ψ.2⟩⟩

/-- Natural-number scalar multiplication on $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$. -/
noncomputable instance instSMulNat : SMul ℕ (BMOInterKR X γ t₀ t₁) :=
  ⟨fun n φ ↦ ⟨n • φ.1, (bmoInterKRSubmodule X γ t₀ t₁).nsmul_mem φ.2 n⟩⟩

/-- Integer scalar multiplication on $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$. -/
noncomputable instance instSMulInt : SMul ℤ (BMOInterKR X γ t₀ t₁) :=
  ⟨fun n φ ↦ ⟨n • φ.1, (bmoInterKRSubmodule X γ t₀ t₁).toAddSubgroup.zsmul_mem φ.2 n⟩⟩

/-- Real scalar multiplication on $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$. -/
noncomputable instance instSMulReal : SMul ℝ (BMOInterKR X γ t₀ t₁) :=
  ⟨fun c φ ↦ ⟨c • φ.1, (bmoInterKRSubmodule X γ t₀ t₁).smul_mem c φ.2⟩⟩

@[simp, grind =] theorem zero_toAEEqFun : (0 : BMOInterKR X γ t₀ t₁).toAEEqFun = 0 := by rfl
@[simp, grind =] theorem add_toAEEqFun (φ ψ : BMOInterKR X γ t₀ t₁) : (φ + ψ).1 = φ.1 + ψ.1 := by
  rfl
@[simp, grind =] theorem neg_toAEEqFun (φ : BMOInterKR X γ t₀ t₁) : (-φ).1 = -φ.1 := by rfl
@[simp, grind =] theorem sub_toAEEqFun (φ ψ : BMOInterKR X γ t₀ t₁) : (φ - ψ).1 = φ.1 - ψ.1 := by
  rfl
@[simp, grind =] theorem smul_toAEEqFun (c : ℝ) (φ : BMOInterKR X γ t₀ t₁) :
    (c • φ).1 = c • φ.1 := by rfl

/-- Sum norm $\|\phi\|_\gamma = [\phi]_{BMO(t_0, t_1; X)} + \|\phi\|_{K_\gamma(t_0, t_1; X)}$. -/
noncomputable instance instNorm : Norm (BMOInterKR X γ t₀ t₁) :=
  ⟨fun φ ↦ intervalBMOSeminorm t₀ t₁ (⇑φ.toAEEqFun) + krNorm γ t₀ t₁ (⇑φ.toAEEqFun)⟩

theorem norm_def (φ : BMOInterKR X γ t₀ t₁) :
    ‖φ‖ = intervalBMOSeminorm t₀ t₁ (⇑φ.toAEEqFun) + krNorm γ t₀ t₁ (⇑φ.toAEEqFun) := by rfl

/-- Normed additive commutative group structure on $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BMOInterKR X γ t₀ t₁) := by
  let grp : AddCommGroup (BMOInterKR X γ t₀ t₁) :=
    toAEEqFun_injective.addCommGroup toAEEqFun (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
      (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)
  refine AddGroupNorm.toNormedAddCommGroup
    { toFun := Norm.norm
      map_zero' := by
        rw [norm_def, zero_toAEEqFun, intervalBMOSeminorm_congr_ae AEEqFun.coeFn_zero,
          krNorm_congr_ae AEEqFun.coeFn_zero, intervalBMOSeminorm_zero, krNorm_zero, add_zero]
      add_le' := fun φ ψ ↦ by
        rw [norm_def, norm_def, norm_def, add_toAEEqFun,
          intervalBMOSeminorm_congr_ae (AEEqFun.coeFn_add φ.1 ψ.1),
          krNorm_congr_ae (AEEqFun.coeFn_add φ.1 ψ.1)]
        linarith [intervalBMOSeminorm_add_le φ.memIntervalBMO ψ.memIntervalBMO,
          krNorm_add_le φ.memKR ψ.memKR]
      neg' := fun φ ↦ by
        rw [norm_def, norm_def, neg_toAEEqFun, intervalBMOSeminorm_congr_ae (AEEqFun.coeFn_neg φ.1),
          krNorm_congr_ae (AEEqFun.coeFn_neg φ.1), intervalBMOSeminorm_neg, krNorm_neg]
      eq_zero_of_map_eq_zero' := fun φ h0 ↦ by
        rw [norm_def] at h0
        have hkr0 : ‖φ.toKarapetyantsRubin‖ = 0 := by
          rw [KarapetyantsRubin.norm_def, toKarapetyantsRubin_toAEEqFun]
          linarith [intervalBMOSeminorm_nonneg t₀ t₁ (⇑φ.1), krNorm_nonneg γ t₀ t₁ (⇑φ.1)]
        exact BMOInterKR.ext (congrArg KarapetyantsRubin.toAEEqFun (norm_eq_zero.mp hkr0)) }

/-- Normed $\mathbb{R}$-vector space structure on $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (BMOInterKR X γ t₀ t₁) :=
  { toAEEqFun_injective.module ℝ
      { toFun := toAEEqFun, map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
      (fun _ _ ↦ by rfl) with
    norm_smul_le := fun c φ ↦ by
      rw [norm_def, smul_toAEEqFun, intervalBMOSeminorm_congr_ae (AEEqFun.coeFn_smul c φ.1),
        krNorm_congr_ae (AEEqFun.coeFn_smul c φ.1), intervalBMOSeminorm_const_smul,
        krNorm_const_smul, Real.norm_eq_abs, ← mul_add, ← norm_def] }

theorem intervalBMOSeminorm_le_norm (φ : BMOInterKR X γ t₀ t₁) :
    intervalBMOSeminorm t₀ t₁ (⇑φ.toAEEqFun) ≤ ‖φ‖ := by
  rw [norm_def]; linarith [krNorm_nonneg γ t₀ t₁ (⇑φ.toAEEqFun)]

theorem krNorm_le_norm (φ : BMOInterKR X γ t₀ t₁) :
    krNorm γ t₀ t₁ (⇑φ.toAEEqFun) ≤ ‖φ‖ := by
  rw [norm_def]; linarith [intervalBMOSeminorm_nonneg t₀ t₁ (⇑φ.toAEEqFun)]

/-- Lower norm-equivalence bound comparing `‖φ‖ = [φ]_{BMO} + ‖φ‖_{K_γ}` with the full-norm sum
`‖φ‖_{BMO} + ‖φ‖_{K_γ} = (‖φ‖_{L^1} + [φ]_{BMO}) + ‖φ‖_{K_γ}`. -/
theorem norm_le_intervalBMONorm_add_krNorm (φ : BMOInterKR X γ t₀ t₁) :
    ‖φ‖ ≤ intervalBMONorm t₀ t₁ (⇑φ.toAEEqFun) + krNorm γ t₀ t₁ (⇑φ.toAEEqFun) := by
  rw [norm_def]; linarith [intervalBMOSeminorm_le_intervalBMONorm t₀ t₁ (⇑φ.toAEEqFun)]

/-- Upper norm-equivalence bound showing `‖φ‖_{BMO} + ‖φ‖_{K_γ} ≤ 2 ‖φ‖`. -/
theorem intervalBMONorm_add_krNorm_le_two_mul_norm (φ : BMOInterKR X γ t₀ t₁) :
    intervalBMONorm t₀ t₁ (⇑φ.toAEEqFun) + krNorm γ t₀ t₁ (⇑φ.toAEEqFun) ≤ 2 * ‖φ‖ := by
  have hl1 : (eLpNorm (⇑φ.toAEEqFun) 1 (volume.restrict (Ioo t₀ t₁))).toReal ≤
      krNorm γ t₀ t₁ (⇑φ.toAEEqFun) := by
    rw [krNorm_def]
    exact ENNReal.toReal_mono φ.memKR.krENorm_ne_top (eLpNorm_one_le_krENorm γ t₀ t₁ _)
  rw [norm_def, intervalBMONorm_def]
  linarith [intervalBMOSeminorm_nonneg t₀ t₁ (⇑φ.toAEEqFun)]

end BasicAPI

variable (X) in
/-- Continuous linear projection from $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$ to
$K_\gamma(t_0, t_1; X)$, with operator norm at most $1$. -/
noncomputable def toKarapetyantsRubinCLM (γ t₀ t₁ : ℝ) :
    BMOInterKR X γ t₀ t₁ →L[ℝ] KarapetyantsRubin X γ t₀ t₁ :=
  LinearMap.mkContinuous
    { toFun := toKarapetyantsRubin, map_add' := fun _ _ ↦ by rfl, map_smul' := fun _ _ ↦ by rfl }
    1 fun φ ↦ by
      change krNorm γ t₀ t₁ (⇑φ.toAEEqFun) ≤ 1 * ‖φ‖; rw [one_mul]; exact krNorm_le_norm φ

@[simp, grind =] theorem toKarapetyantsRubinCLM_apply {γ t₀ t₁ : ℝ} (φ : BMOInterKR X γ t₀ t₁) :
    toKarapetyantsRubinCLM X γ t₀ t₁ φ = φ.toKarapetyantsRubin := by rfl

@[grind =] theorem toKarapetyantsRubinCLM_toAEEqFun {γ t₀ t₁ : ℝ}
    (φ : BMOInterKR X γ t₀ t₁) :
    (toKarapetyantsRubinCLM X γ t₀ t₁ φ).toAEEqFun = φ.toAEEqFun := by rfl

/-- The canonical projection $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X) \to K_\gamma(t_0, t_1; X)$
has operator norm at most $1$. -/
theorem norm_toKarapetyantsRubinCLM_le (γ t₀ t₁ : ℝ) : ‖toKarapetyantsRubinCLM X γ t₀ t₁‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- When $X$ is a Banach space, $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$ is complete. -/
noncomputable instance instCompleteSpace [CompleteSpace X] {γ t₀ t₁ : ℝ} :
    CompleteSpace (BMOInterKR X γ t₀ t₁) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let π := toKarapetyantsRubinCLM X γ t₀ t₁
  obtain ⟨gKR, hgKR⟩ := cauchySeq_tendsto_of_complete (π.uniformContinuous.comp_cauchySeq hu)
  let g₀ := gKR.toAEEqFun
  have hg₀_loc : LocallyIntegrableOn (⇑g₀) (Ioo t₀ t₁) :=
    gKR.memKR.integrableOn.locallyIntegrableOn
  have hkey (n : ℕ) (C : ℝ)
      (hbound : ∀ᶠ m in atTop, intervalBMOSeminorm t₀ t₁ (⇑((u n - u m).toAEEqFun)) ≤ C) :
      intervalBMOENorm t₀ t₁ (⇑((u n).toAEEqFun - g₀)) ≤ ENNReal.ofReal C := by
    rw [intervalBMOENorm_le_iff]
    intro a b ha hab hb
    have hba : 0 < b - a := sub_pos.mpr hab
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    obtain ⟨m, hm_bmo, hm_kr⟩ := (hbound.and ((tendsto_iff_norm_sub_tendsto_zero.mp hgKR).eventually
      (gt_mem_nhds (by positivity : 0 < (η : ℝ) * (b - a) / 2)))).exists
    have hdecomp_Icc : ⇑((u n).toAEEqFun - g₀) =ᵐ[volume.restrict (Icc a b)]
        ⇑((u n - u m).toAEEqFun) + ⇑((u m).toAEEqFun - g₀) := by
      have h1 : (u n).toAEEqFun - g₀ = (u n - u m).toAEEqFun + ((u m).toAEEqFun - g₀) := by
        rw [sub_toAEEqFun]; abel
      rw [restrict_Icc_eq_restrict_Ioo_of_subinterval ha hb]
      exact ae_restrict_of_ae (h1 ▸ AEEqFun.coeFn_add _ _)
    have hm1 : AEStronglyMeasurable (⇑((u n - u m).toAEEqFun)) (volume.restrict (Icc a b)) := by
      rw [restrict_Icc_eq_restrict_Ioo_of_subinterval ha hb]
      exact (u n - u m).toAEEqFun.aestronglyMeasurable.restrict
    have hdiff_kr : MemKR γ t₀ t₁ (⇑((u m).toAEEqFun - g₀)) := (π (u m) - gKR).memKR
    have hint_δ : IntegrableOn (⇑((u m).toAEEqFun - g₀)) (Icc a b) := by
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact hdiff_kr.integrableOn.mono_set (Ioo_subset_Ioo ha.le hb.le)
    have hterm1 : ⨍⁻ s in Icc a b,
        ‖(u n - u m).toAEEqFun s - ⨍ z in Icc a b, (u n - u m).toAEEqFun z‖ₑ ≤ ENNReal.ofReal C :=
      (setLAverage_Icc_le_intervalBMOENorm ha hab hb _).trans
        ((u n - u m).memIntervalBMO.ofReal_intervalBMOSeminorm ▸ ENNReal.ofReal_le_ofReal hm_bmo)
    have hterm2 : ⨍⁻ s in Icc a b,
        ‖((u m).toAEEqFun - g₀) s - ⨍ z in Icc a b, ((u m).toAEEqFun - g₀) z‖ₑ ≤ η := by
      have hl1 : ∫⁻ s in Icc a b, ‖((u m).toAEEqFun - g₀) s‖ₑ ≤ ENNReal.ofReal ‖π (u m) - gKR‖ := by
        rw [restrict_Icc_eq_restrict_Ioo_of_subinterval ha hb]
        exact (setLIntegral_le_lintegral _ _).trans <|
          (eLpNorm_one_eq_lintegral_eNorm hdiff_kr.aestronglyMeasurable).symm.trans_le <|
            (eLpNorm_one_le_krENorm γ t₀ t₁ _).trans_eq (π (u m) - gKR).ofReal_norm.symm
      calc ⨍⁻ s in Icc a b, ‖((u m).toAEEqFun - g₀) s - ⨍ z in Icc a b, ((u m).toAEEqFun - g₀) z‖ₑ
          ≤ 2 * ((∫⁻ s in Icc a b, ‖((u m).toAEEqFun - g₀) s‖ₑ) / ENNReal.ofReal (b - a)) := by
            simpa [setLAverage_eq, Real.volume_Icc] using
              TauCeti.setLAverage_enorm_sub_setAverage_le hint_δ 0
        _ ≤ 2 * (ENNReal.ofReal ((η : ℝ) * (b - a) / 2) / ENNReal.ofReal (b - a)) := by
            gcongr; exact hl1.trans (ENNReal.ofReal_le_ofReal hm_kr.le)
        _ = η := by
            rw [← ENNReal.ofReal_div_of_pos hba, ← ENNReal.ofReal_ofNat 2,
              ← ENNReal.ofReal_mul zero_le_two,
              show 2 * ((η : ℝ) * (b - a) / 2 / (b - a)) = (η : ℝ) by field_simp [hba.ne'],
              ENNReal.ofReal_coe_nnreal]
    have hcongr_osc : ⨍⁻ s in Icc a b,
        ‖((u n).toAEEqFun - g₀) s - ⨍ z in Icc a b, ((u n).toAEEqFun - g₀) z‖ₑ =
          ⨍⁻ s in Icc a b, ‖(⇑((u n - u m).toAEEqFun) + ⇑((u m).toAEEqFun - g₀)) s -
            ⨍ z in Icc a b, (⇑((u n - u m).toAEEqFun) + ⇑((u m).toAEEqFun - g₀)) z‖ₑ := by
      rw [average_congr hdecomp_Icc]
      exact laverage_congr (hdecomp_Icc.mono fun s hs ↦ by dsimp only; rw [hs])
    rw [hcongr_osc]
    exact (TauCeti.setLAverage_enorm_add_sub_le hm1 hint_δ.aestronglyMeasurable).trans
      (add_le_add hterm1 hterm2)
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  have hdiff_bmo : (u N₁).toAEEqFun - g₀ ∈ intervalBMOSubmodule X t₀ t₁ := by
    rw [mem_intervalBMOSubmodule_iff]
    refine memIntervalBMO_iff.mpr
      ⟨locallyMemLpOn_one_iff_locallyIntegrableOn_Ioo.mp
        (((locallyMemLpOn_one_iff_locallyIntegrableOn_Ioo.mpr
            (u N₁).memIntervalBMO.locallyIntegrableOn).sub
          (locallyMemLpOn_one_iff_locallyIntegrableOn_Ioo.mpr hg₀_loc)).congr_ae
          (AEEqFun.coeFn_sub _ _).symm),
        (hkey N₁ 1 ?_).trans_lt ENNReal.ofReal_lt_top⟩
    filter_upwards [eventually_ge_atTop N₁] with m hm
    exact (intervalBMOSeminorm_le_norm (u N₁ - u m)).trans
      (by rw [← dist_eq_norm]; exact (hN₁ N₁ le_rfl m hm).le)
  have hg₀_bmo : g₀ ∈ intervalBMOSubmodule X t₀ t₁ := by
    rw [show g₀ = (u N₁).toAEEqFun - ((u N₁).toAEEqFun - g₀) by abel]
    exact (intervalBMOSubmodule X t₀ t₁).sub_mem
      (mem_intervalBMOSubmodule_iff.mpr (u N₁).memIntervalBMO) hdiff_bmo
  refine ⟨⟨g₀, ⟨hg₀_bmo, gKR.mem_kr⟩⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hu (ε / 3) (by positivity)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hgKR (ε / 3) (by positivity)
  refine ⟨max N₂ N₃, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_def, sub_toAEEqFun]
  have hbmo_le : intervalBMOSeminorm t₀ t₁ (⇑((u n).toAEEqFun - g₀)) ≤ ε / 3 := by
    rw [intervalBMOSeminorm_def]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hkey n (ε / 3) ?_)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
    filter_upwards [eventually_ge_atTop N₂] with m hm
    exact (intervalBMOSeminorm_le_norm (u n - u m)).trans
      (by rw [← dist_eq_norm]; exact (hN₂ n ((le_max_left _ _).trans hn) m hm).le)
  have hkr_lt : krNorm γ t₀ t₁ (⇑((u n).toAEEqFun - g₀)) < ε / 3 := by
    change ‖π (u n) - gKR‖ < ε / 3
    rw [← dist_eq_norm]; exact hN₃ n ((le_max_right _ _).trans hn)
  linarith

end BMOInterKR

variable (X) in
/-- When $X$ is a Banach space, $BMO(t_0, t_1; X) \cap K_\gamma(t_0, t_1; X)$ equipped with the sum
norm $\|\phi\|_\gamma = [\phi]_{BMO} + \|\phi\|_{K_\gamma}$ is a Banach space. -/
theorem completeSpace_bmoInterKR [CompleteSpace X] (γ t₀ t₁ : ℝ) :
    CompleteSpace (BMOInterKR X γ t₀ t₁) := inferInstance

end BMOInterKRSpace

end Papers.arxiv_2408_10180
