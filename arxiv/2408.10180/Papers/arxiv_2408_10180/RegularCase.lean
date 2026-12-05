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

public import Papers.arxiv_2408_10180.RLSobolev

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Regular-Case Boundedness and Sharpness of the Riemann–Liouville Fractional Integral

Establishes the integer-order isometric identification
$W_{RL}^{k, p}(t_0, t_1; X) \simeq_{l i} W^{k, p}(t_0, t_1; X)$ ($k \ge 1$) for vector-valued
Riemann–Liouville fractional Sobolev spaces on bounded open intervals $(t_0, t_1)$, proves the
regular-case boundedness of the Riemann–Liouville fractional integral
$J_{t_0, t}^\alpha : L^1(t_0, t_1; X) \to W_{RL}^{\alpha, 1}(t_0, t_1; X)$ for $\alpha \ge 1$
with its explicit operator-norm bound, and proves the sharpness non-inclusion
$J_{t_0, t}^\alpha(L^1(t_0, t_1; X)) \not\subseteq W_{RL}^{\eta_1, \eta_2}(t_0, t_1; X)$ whenever
$\alpha \ge 1$, $\eta_1 \ge \alpha$, $\eta_2 \ge 1$, and $\eta_1 + \eta_2 > \alpha + 1$ on
nontrivial Banach spaces when $t_0 < t_1$.

## Main declarations

- `Papers.«arxiv-2408.10180».rlSobolevSubmodule_natCast_eq_bochnerSobolevSubmodule`,
  `Papers.«arxiv-2408.10180».BochnerRLSobolev.toBochnerWkpNat`,
  `Papers.«arxiv-2408.10180».bochnerRLSobolevNatLinearIsometryEquiv`: submodule equality and
  canonical linear isometric equivalence
  $W_{RL}^{k, p}(t_0, t_1; X) \simeq_{l i} W^{k, p}(t_0, t_1; X)$ ($k \ge 1$).
- `Papers.«arxiv-2408.10180».riemannLiouvilleRLSobolevCLM`,
  `Papers.«arxiv-2408.10180».norm_riemannLiouvilleRLSobolevCLM_apply_le`,
  `Papers.«arxiv-2408.10180».norm_riemannLiouvilleRLSobolevCLM_le`: bounded continuous linear
  operator $J_{t_0, t}^\alpha : L^1(t_0, t_1; X) \to W_{RL}^{\alpha, 1}(t_0, t_1; X)$ for
  $\alpha \ge 1$.
- `Papers.«arxiv-2408.10180».exists_lp_one_not_memRLSobolev_riemannLiouvilleIntegral`,
  `Papers.«arxiv-2408.10180».not_range_riemannLiouvilleLpCLM_subset_rlSobolevSubmodule`,
  `Papers.«arxiv-2408.10180».memRLSobolev_riemannLiouvilleIntegral_of_subsingleton`: sharpness of
  $W_{RL}^{\alpha, 1}(t_0, t_1; X)$ whenever $\eta_1 \ge \alpha \ge 1$, $\eta_2 \ge 1$, and
  $\eta_1 + \eta_2 > \alpha + 1$ on nontrivial Banach spaces for $t_0 < t_1$, together with the
  `[Subsingleton X]` contrast.

## Source correspondence

* `main.tex` (Section 3, Remark 9, lines 187–190):
  - `Papers.«arxiv-2408.10180».rlSobolevSubmodule_natCast_eq_bochnerSobolevSubmodule`,
    `Papers.«arxiv-2408.10180».BochnerRLSobolev.toBochnerWkpNat`,
    `Papers.«arxiv-2408.10180».bochnerRLSobolevNatLinearIsometryEquiv`,
    `Papers.«arxiv-2408.10180».riemannLiouvilleIntegralExt_floor_add_one_sub_ne_zero`,
    `Papers.«arxiv-2408.10180».bochnerRLSobolev_zero_norm_ne_bochnerWkp_zero_norm`.
* `main.tex` (Section 3, Theorem 10, lines 197–217):
  - `Papers.«arxiv-2408.10180».riemannLiouvilleRLSobolevCLM`,
    `Papers.«arxiv-2408.10180».riemannLiouvilleRLSobolevCLM_toAEEqFun`,
    `Papers.«arxiv-2408.10180».coeFn_riemannLiouvilleRLSobolevCLM`,
    `Papers.«arxiv-2408.10180».weakRLDerivLp_riemannLiouvilleRLSobolevCLM`,
    `Papers.«arxiv-2408.10180».iteratedWeakDerivLp_toBochnerWkp_riemannLiouvilleRLSobolevCLM`,
    `Papers.«arxiv-2408.10180».norm_riemannLiouvilleRLSobolevCLM_apply_le`,
    `Papers.«arxiv-2408.10180».norm_riemannLiouvilleRLSobolevCLM_le`.
* `main.tex` (Section 3, Theorem 11, lines 221–260):
  - `Papers.«arxiv-2408.10180».exists_lp_one_not_memRLSobolev_riemannLiouvilleIntegral`,
    `Papers.«arxiv-2408.10180».not_range_riemannLiouvilleLpCLM_subset_rlSobolevSubmodule`,
    `Papers.«arxiv-2408.10180».memRLSobolev_riemannLiouvilleIntegral_of_subsingleton`.

## Formalization notes

* **Ceiling $[\alpha]$ vs $\lfloor \alpha \rfloor + 1$ prose slip (Definition 5 line 149 vs
  Remark 6(i) line 158 & Remark 9 line 188)**: Interpreting $[\alpha]$ literally as
  $\lfloor \alpha \rfloor + 1$ makes $[1] - 1 = 1 \ne 0$, so $J_{0, t}^{[1] - 1} 1 \ne J_{0, t}^0 1$
  at $t = 1/2$ (`Papers.«arxiv-2408.10180».riemannLiouvilleIntegralExt_floor_add_one_sub_ne_zero`);
  all definitions use `⌈α⌉₊`.
* **$k = 0$ norm doubling in Remark 9 (line 188)**: Remark 9 writes $\alpha \in \mathbb{N}$ (whereas
  Definition 7 restricts to $\alpha > 0$ and Definition 2 writes $\mathbb{N}^* = \{1, 2, \ldots\}$).
  At $\alpha = 0$ on $(0, 1)$ with $X = \mathbb{R}$, $\|1\|_{W_{RL}^{0, 1}} = 2 \ne 1 =
  \|1\|_{W^{0, 1}}$
  (`Papers.«arxiv-2408.10180».bochnerRLSobolev_zero_norm_ne_bochnerWkp_zero_norm`).
* **Missing nontriviality hypothesis and $\alpha \ge 2$ case split in Theorem 11 (lines 221, 234,
  253)**: Theorem 11 omits $X \ne \{0\}$ (shown necessary for `[Subsingleton X]` by
  `Papers.«arxiv-2408.10180».memRLSobolev_riemannLiouvilleIntegral_of_subsingleton`), and splits on
  $\alpha < \eta_1 \le 2$ vs $\max\{\alpha, 2\} < \eta_1$: for $\alpha \ge 2$, $(\alpha, 2]$ is
  empty and $J_{0, t}^\alpha(L^1) \subseteq W_{RL}^{2, 1}$ holds by Theorem 10 rather than
  contradicting item (ii). Our proof gives a direct power-function witness valid for all
  $\eta_1 > \alpha \ge 1$.
-/

public section

namespace Papers.arxiv_2408_10180

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Integer-Order Isometric Identification and Discrepancy Witnesses -/

section IntegerOrderAndErrata

section NatIsometry

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

variable (X) in
/-- For every integer $k \ge 1$ and $1 \le p \le \infty$, the Riemann–Liouville fractional Sobolev
submodule $W_{RL}^{k, p}(t_0, t_1; X)$ coincides with the classical Bochner–Sobolev submodule
$W^{k, p}(t_0, t_1; X)$. -/
theorem rlSobolevSubmodule_natCast_eq_bochnerSobolevSubmodule {k : ℕ} (hk : 1 ≤ k)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (t₀ t₁ : ℝ) :
    rlSobolevSubmodule X (k : ℝ) p t₀ t₁ = bochnerSobolevSubmodule X k p t₀ t₁ := by
  ext f
  rw [mem_rlSobolevSubmodule_iff, mem_bochnerSobolevSubmodule_iff, mem_bochnerSobolevSubmodule_iff,
    Nat.ceil_natCast]
  simp_rw [hasWeakRLDerivOn_natCast_iff]
  refine ⟨fun ⟨⟨hf, hle⟩, hk_ex⟩ ↦ ⟨hf, fun j hj ↦ ?_⟩,
    fun ⟨hf, hall⟩ ↦ ⟨⟨hf, fun j hj ↦ hall j (hj.trans (Nat.sub_le k 1))⟩, hall k le_rfl⟩⟩
  rcases eq_or_lt_of_le hj with rfl | hlt
  · exact hk_ex
  · exact hle j (by omega)

/-- Canonical projection from `BochnerRLSobolev X (k : ℝ) p t₀ t₁` ($k \ge 1$) to
`BochnerWkp X k p t₀ t₁`. -/
noncomputable def BochnerRLSobolev.toBochnerWkpNat {k : ℕ} (hk : 1 ≤ k) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {t₀ t₁ : ℝ} (f : BochnerRLSobolev X (k : ℝ) p t₀ t₁) : BochnerWkp X k p t₀ t₁ :=
  ⟨f.toAEEqFun,
    rlSobolevSubmodule_natCast_eq_bochnerSobolevSubmodule X hk p t₀ t₁ ▸ f.mem_rlSobolev⟩

/-- Definitional unfolding of `BochnerRLSobolev.toBochnerWkpNat`. -/
lemma BochnerRLSobolev.toBochnerWkpNat_def {k : ℕ} (hk : 1 ≤ k) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {t₀ t₁ : ℝ} (f : BochnerRLSobolev X (k : ℝ) p t₀ t₁) :
    f.toBochnerWkpNat hk =
      ⟨f.toAEEqFun,
        rlSobolevSubmodule_natCast_eq_bochnerSobolevSubmodule X hk p t₀ t₁ ▸ f.mem_rlSobolev⟩ := by
  rw [BochnerRLSobolev.toBochnerWkpNat]

@[simp, grind =]
theorem BochnerRLSobolev.toBochnerWkpNat_toAEEqFun {k : ℕ} (hk : 1 ≤ k) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {t₀ t₁ : ℝ} (f : BochnerRLSobolev X (k : ℝ) p t₀ t₁) :
    (f.toBochnerWkpNat hk).toAEEqFun = f.toAEEqFun := by rw [BochnerRLSobolev.toBochnerWkpNat]

private lemma bochnerWkp_norm_eq_sum_range {m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {t₀ t₁ : ℝ}
    (W : BochnerWkp X m p t₀ t₁) :
    ‖W‖ = ∑ j ∈ Finset.range (m + 1),
      if hj : j ≤ m then ‖W.iteratedWeakDerivLp j hj‖ else 0 := by
  rw [BochnerWkp.norm_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.1 ≤ m := Nat.lt_succ_iff.mp i.2; simp only [hi, ↓reduceDIte]

variable (X) in
/-- Canonical linear isometric equivalence
$W_{RL}^{k, p}(t_0, t_1; X) \simeq_{l i} W^{k, p}(t_0, t_1; X)$ for integers $k \ge 1$ and
$1 \le p \le \infty$, proving both equality of spaces and exact equality of norms
$\|\cdot\|_{W_{RL}^{k, p}} = \|\cdot\|_{W^{k, p}}$. -/
noncomputable def bochnerRLSobolevNatLinearIsometryEquiv {k : ℕ} (hk : 1 ≤ k)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (t₀ t₁ : ℝ) :
    BochnerRLSobolev X (k : ℝ) p t₀ t₁ ≃ₗᵢ[ℝ] BochnerWkp X k p t₀ t₁ where
  toFun f := f.toBochnerWkpNat hk
  map_add' _ _ := BochnerWkp.ext rfl
  map_smul' _ _ := BochnerWkp.ext rfl
  invFun g := ⟨g.toAEEqFun,
    (rlSobolevSubmodule_natCast_eq_bochnerSobolevSubmodule X hk p t₀ t₁).symm ▸
      g.mem_bochnerSobolev⟩
  left_inv _ := BochnerRLSobolev.ext rfl
  right_inv _ := BochnerWkp.ext rfl
  norm_map' f := by
    let F := f.toBochnerWkpNat hk
    have hF : F.toAEEqFun = f.toAEEqFun := BochnerRLSobolev.toBochnerWkpNat_toAEEqFun hk f
    change ‖F‖ = ‖f‖
    have hiter_eq : ∀ (j : ℕ) (hj1 : j ≤ ⌈(k : ℝ)⌉₊ - 1) (hj2 : j ≤ k),
        f.toBochnerWkp.iteratedWeakDerivLp j hj1 = F.iteratedWeakDerivLp j hj2 :=
      fun j hj1 hj2 ↦ by
        have hspec : HasIteratedWeakDerivOn t₀ t₁ (⇑f.toBochnerWkp.toAEEqFun) j
            (⇑(F.iteratedWeakDerivLp j hj2)) := by
          rw [BochnerRLSobolev.toBochnerWkp_toAEEqFun, ← hF]; exact F.iteratedWeakDerivLp_spec j hj2
        rw [BochnerWkp.iteratedWeakDerivLp_eq_toLp hj1 f.toBochnerWkp hspec (Lp.memLp _),
          Lp.toLp_coeFn]
    have htop_eq : f.weakRLDerivLp = F.iteratedWeakDerivLp k le_rfl := by
      rw [BochnerRLSobolev.weakRLDerivLp_eq_toLp f F.hasWeakRLDerivOn_natCast (Lp.memLp _),
        Lp.toLp_coeFn]
    have hrange_eq : (⌈(k : ℝ)⌉₊ - 1) + 1 = k := by rw [Nat.ceil_natCast]; omega
    rw [BochnerRLSobolev.norm_def, bochnerWkp_norm_eq_sum_range F,
      bochnerWkp_norm_eq_sum_range f.toBochnerWkp, Finset.sum_range_succ, hrange_eq, htop_eq]
    simp only [le_rfl, ↓reduceDIte]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hj1 : j ≤ ⌈(k : ℝ)⌉₊ - 1 := by rw [Nat.ceil_natCast]; omega
    simp only [hj_lt.le, hj1, ↓reduceDIte, hiter_eq j hj1 hj_lt.le]

@[simp, grind =]
theorem bochnerRLSobolevNatLinearIsometryEquiv_apply {k : ℕ} (hk : 1 ≤ k) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {t₀ t₁ : ℝ} (f : BochnerRLSobolev X (k : ℝ) p t₀ t₁) :
    bochnerRLSobolevNatLinearIsometryEquiv X hk p t₀ t₁ f = f.toBochnerWkpNat hk := by
  rw [bochnerRLSobolevNatLinearIsometryEquiv]; rfl

@[simp, grind =]
theorem bochnerRLSobolevNatLinearIsometryEquiv_symm_toAEEqFun {k : ℕ} (hk : 1 ≤ k)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {t₀ t₁ : ℝ} (g : BochnerWkp X k p t₀ t₁) :
    ((bochnerRLSobolevNatLinearIsometryEquiv X hk p t₀ t₁).symm g).toAEEqFun = g.toAEEqFun := by
  rw [bochnerRLSobolevNatLinearIsometryEquiv]; rfl

end NatIsometry

/-- If the integer-part bracket in the weak Riemann–Liouville fractional derivative were
interpreted as $\lfloor \alpha \rfloor + 1$ rather than $\lceil \alpha \rceil$, then at
$\alpha = 1$ the exponent $\lfloor 1 \rfloor + 1 - 1 = 1 \ne 0$ makes
$J_{0, t}^{\lfloor 1 \rfloor + 1 - 1} 1$ evaluate to $1/2 \ne 1 = J_{0, t}^0 1$ at $t = 1/2$. -/
theorem riemannLiouvilleIntegralExt_floor_add_one_sub_ne_zero :
    riemannLiouvilleIntegralExt ((⌊(1 : ℝ)⌋₊ + 1 : ℝ) - 1) 0 (fun _ : ℝ ↦ (1 : ℝ)) (1 / 2) ≠
      riemannLiouvilleIntegralExt 0 0 (fun _ : ℝ ↦ (1 : ℝ)) (1 / 2) := by
  have hfloor : (⌊(1 : ℝ)⌋₊ : ℝ) + 1 - 1 = 1 := by norm_num
  rw [hfloor, riemannLiouvilleIntegralExt_of_pos zero_lt_one, riemannLiouvilleIntegralExt_zero,
    riemannLiouvilleIntegral_const zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 : ℝ),
    Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  norm_num

/-- At $\alpha = 0$ on $(0, 1)$ with $X = \mathbb{R}$ and $p = 1$, the constant-$1$ element
$f \in W_{RL}^{0, 1}(0, 1; \mathbb{R})$ satisfies $\|f\|_{W_{RL}^{0, 1}} = 2$ whereas its image
in $W^{0, 1}(0, 1; \mathbb{R})$ has norm $1$, showing that $1 \le k$ is necessary for norm
equality between $W_{RL}^{k, p}$ and $W^{k, p}$. -/
theorem bochnerRLSobolev_zero_norm_ne_bochnerWkp_zero_norm :
    ∃ f : BochnerRLSobolev ℝ 0 1 0 1,
      ‖f‖ = 2 ∧ ‖f.toBochnerWkp‖ = 1 ∧ ‖f‖ ≠ ‖f.toBochnerWkp‖ := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hc_mem : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 1 μ :=
    memLp_one_iff_integrable.mpr (integrableOn_const measure_Ioo_lt_top.ne)
  let cLp : Lp ℝ 1 μ := hc_mem.toLp (fun _ ↦ 1)
  have hc_norm : ‖cLp‖ = 1 := by
    rw [Lp.norm_toLp, eLpNorm_const (1 : ℝ) one_ne_zero (by simp [μ])]; simp [μ]
  have hc_iter0 : HasIteratedWeakDerivOn 0 1 (⇑cLp) 0 (⇑cLp) :=
    hasIteratedWeakDerivOn_zero_iff.mpr
      ⟨(integrableOn_Ioo_of_memLp le_rfl (Lp.memLp cLp)).locallyIntegrableOn, EventuallyEq.rfl⟩
  have hc_rl0 : HasWeakRLDerivOn 0 0 1 (⇑cLp) (⇑cLp) := by
    simpa using (hasWeakRLDerivOn_natCast_iff 0).mpr hc_iter0
  have hmem_W : (cLp : ℝ →ₘ[μ] ℝ) ∈ bochnerSobolevSubmodule ℝ (⌈(0 : ℝ)⌉₊ - 1) 1 0 1 := by
    rw [Nat.ceil_zero, Nat.zero_sub, mem_bochnerSobolevSubmodule_iff]
    exact ⟨Lp.memLp cLp, fun j hj ↦ Nat.eq_zero_of_le_zero hj ▸ ⟨⇑cLp, hc_iter0, Lp.memLp cLp⟩⟩
  let f : BochnerRLSobolev ℝ 0 1 0 1 :=
    ⟨(cLp : ℝ →ₘ[μ] ℝ), mem_rlSobolevSubmodule_iff.mpr ⟨hmem_W, ⟨⇑cLp, hc_rl0, Lp.memLp cLp⟩⟩⟩
  have hfW_norm : ‖f.toBochnerWkp‖ = 1 := by
    have hspec : HasIteratedWeakDerivOn 0 1 (⇑f.toBochnerWkp.toAEEqFun) 0 (⇑cLp) := by
      rw [BochnerRLSobolev.toBochnerWkp_toAEEqFun]; exact hc_iter0
    have h0 : f.toBochnerWkp.iteratedWeakDerivLp 0 (Nat.zero_le _) = cLp := by
      rw [BochnerWkp.iteratedWeakDerivLp_eq_toLp _ f.toBochnerWkp hspec (Lp.memLp cLp),
        Lp.toLp_coeFn]
    have hceil0 : (⌈(0 : ℝ)⌉₊ - 1) + 1 = 1 := by simp
    rw [bochnerWkp_norm_eq_sum_range f.toBochnerWkp, hceil0, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.zero_le, ↓reduceDIte, h0, hc_norm]
  have hfD : f.weakRLDerivLp = cLp := by
    rw [BochnerRLSobolev.weakRLDerivLp_eq_toLp f hc_rl0 (Lp.memLp cLp), Lp.toLp_coeFn]
  have hf_norm : ‖f‖ = 2 := by rw [BochnerRLSobolev.norm_def, hfW_norm, hfD, hc_norm]; norm_num
  exact ⟨f, hf_norm, hfW_norm, by linarith⟩

end IntegerOrderAndErrata

/-! ### Regular-Case Boundedness $J_{t_0, t}^\alpha : L^1 \to W_{RL}^{\alpha, 1}$ -/

section RegularBoundedness

section Helpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma hasWeakRLDerivOn_riemannLiouvilleLpCLM {α : ℝ} (hα : 1 ≤ α) {t₀ t₁ : ℝ}
    (f : Lp X 1 (volume.restrict (Ioo t₀ t₁))) :
    HasWeakRLDerivOn α t₀ t₁ (⇑(riemannLiouvilleLpCLM X α 1 t₀ t₁ f)) (⇑f) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hrl := hasWeakRLDerivOn_riemannLiouvilleIntegral hα_pos le_rfl
    (integrableOn_Ioo_of_memLp le_rfl (Lp.memLp f))
  rw [sub_self, riemannLiouvilleIntegralExt_zero] at hrl
  exact hrl.congr_ae (coeFn_riemannLiouvilleLpCLM_of_pos hα_pos f).symm

private lemma hasIteratedWeakDerivOn_riemannLiouvilleLpCLM {α : ℝ} (hα : 1 ≤ α) {t₀ t₁ : ℝ}
    (j : ℕ) (hj : j ≤ ⌈α⌉₊ - 1) (f : Lp X 1 (volume.restrict (Ioo t₀ t₁))) :
    HasIteratedWeakDerivOn t₀ t₁ (⇑(riemannLiouvilleLpCLM X α 1 t₀ t₁ f)) j
      (⇑(riemannLiouvilleLpCLM X (α - (j : ℝ)) 1 t₀ t₁ f)) := by
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  have hceil_pos : 1 ≤ ⌈α⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hα_pos).ne'
  have hαj_pos : 0 < α - (j : ℝ) := sub_pos.mpr (Nat.lt_ceil.mp (by omega))
  have hiter := hasIteratedWeakDerivOn_riemannLiouvilleIntegral (k := j) hαj_pos.le
    (by linarith) (integrableOn_Ioo_of_memLp le_rfl (Lp.memLp f))
  rw [add_sub_cancel, riemannLiouvilleIntegralExt_of_pos hαj_pos] at hiter
  exact (hiter.congr_ae (coeFn_riemannLiouvilleLpCLM_of_pos hα_pos f).symm).congr_ae_deriv
    (coeFn_riemannLiouvilleLpCLM_of_pos hαj_pos f).symm

private lemma mem_rlSobolevSubmodule_riemannLiouvilleLpCLM {α : ℝ} (hα : 1 ≤ α) {t₀ t₁ : ℝ}
    (f : Lp X 1 (volume.restrict (Ioo t₀ t₁))) :
    (riemannLiouvilleLpCLM X α 1 t₀ t₁ f : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X) ∈
      rlSobolevSubmodule X α 1 t₀ t₁ := by
  rw [mem_rlSobolevSubmodule_iff, mem_bochnerSobolevSubmodule_iff]
  exact ⟨⟨Lp.memLp _, fun j hj ↦ ⟨_, hasIteratedWeakDerivOn_riemannLiouvilleLpCLM hα j hj f,
    Lp.memLp _⟩⟩, ⟨⇑f, hasWeakRLDerivOn_riemannLiouvilleLpCLM hα f, Lp.memLp f⟩⟩

private noncomputable def riemannLiouvilleRLSobolevFun {α : ℝ} (hα : 1 ≤ α) (t₀ t₁ : ℝ)
    (f : Lp X 1 (volume.restrict (Ioo t₀ t₁))) : BochnerRLSobolev X α 1 t₀ t₁ :=
  ⟨(riemannLiouvilleLpCLM X α 1 t₀ t₁ f).1, mem_rlSobolevSubmodule_riemannLiouvilleLpCLM hα f⟩

private lemma weakRLDerivLp_riemannLiouvilleRLSobolevFun {α : ℝ} (hα : 1 ≤ α) {t₀ t₁ : ℝ}
    (f : Lp X 1 (volume.restrict (Ioo t₀ t₁))) :
    (riemannLiouvilleRLSobolevFun hα t₀ t₁ f).weakRLDerivLp = f := by
  rw [BochnerRLSobolev.weakRLDerivLp_eq_toLp _
    (hasWeakRLDerivOn_riemannLiouvilleLpCLM hα f) (Lp.memLp f), Lp.toLp_coeFn]

private lemma iteratedWeakDerivLp_riemannLiouvilleRLSobolevFun {α : ℝ} (hα : 1 ≤ α) {t₀ t₁ : ℝ}
    (j : ℕ) (hj : j ≤ ⌈α⌉₊ - 1) (f : Lp X 1 (volume.restrict (Ioo t₀ t₁))) :
    (riemannLiouvilleRLSobolevFun hα t₀ t₁ f).toBochnerWkp.iteratedWeakDerivLp j hj =
      riemannLiouvilleLpCLM X (α - (j : ℝ)) 1 t₀ t₁ f := by
  have hspec : HasIteratedWeakDerivOn t₀ t₁
      (⇑(riemannLiouvilleRLSobolevFun hα t₀ t₁ f).toBochnerWkp.toAEEqFun) j
      (⇑(riemannLiouvilleLpCLM X (α - (j : ℝ)) 1 t₀ t₁ f)) := by
    rw [BochnerRLSobolev.toBochnerWkp_toAEEqFun]
    exact hasIteratedWeakDerivOn_riemannLiouvilleLpCLM hα j hj f
  rw [BochnerWkp.iteratedWeakDerivLp_eq_toLp hj _ hspec (Lp.memLp _), Lp.toLp_coeFn]

private lemma norm_riemannLiouvilleRLSobolevFun_eq {α : ℝ} (hα : 1 ≤ α) {t₀ t₁ : ℝ}
    (f : Lp X 1 (volume.restrict (Ioo t₀ t₁))) :
    ‖riemannLiouvilleRLSobolevFun hα t₀ t₁ f‖ =
      (∑ k ∈ Finset.range ⌈α⌉₊, ‖riemannLiouvilleLpCLM X (α - (k : ℝ)) 1 t₀ t₁ f‖) + ‖f‖ := by
  have hceil_pos : 1 ≤ ⌈α⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (zero_lt_one.trans_le hα)).ne'
  have hrange_eq : (⌈α⌉₊ - 1) + 1 = ⌈α⌉₊ := by omega
  rw [BochnerRLSobolev.norm_def, weakRLDerivLp_riemannLiouvilleRLSobolevFun hα f,
    bochnerWkp_norm_eq_sum_range (riemannLiouvilleRLSobolevFun hα t₀ t₁ f).toBochnerWkp, hrange_eq]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ ⌈α⌉₊ - 1 := by have := Finset.mem_range.mp hk; omega
  simp only [hk_le, ↓reduceDIte, iteratedWeakDerivLp_riemannLiouvilleRLSobolevFun hα k hk_le f]

private lemma norm_riemannLiouvilleRLSobolevFun_le_max {α : ℝ} (hα : 1 ≤ α) (t₀ t₁ : ℝ)
    (f : Lp X 1 (volume.restrict (Ioo t₀ t₁))) :
    ‖riemannLiouvilleRLSobolevFun hα t₀ t₁ f‖ ≤
      (1 + ∑ k ∈ Finset.range ⌈α⌉₊,
        (max 0 (t₁ - t₀)) ^ (α - (k : ℝ)) / Real.Gamma (α - (k : ℝ) + 1)) * ‖f‖ := by
  have hC_nn : 0 ≤ 1 + ∑ k ∈ Finset.range ⌈α⌉₊,
      (max 0 (t₁ - t₀)) ^ (α - (k : ℝ)) / Real.Gamma (α - (k : ℝ) + 1) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun k hk ↦
      have hk_lt : (k : ℝ) < α := Nat.lt_ceil.mp (Finset.mem_range.mp hk)
      div_nonneg (Real.rpow_nonneg (le_max_left 0 _) _) (Real.Gamma_pos_of_pos (by linarith)).le)
  rcases le_or_gt t₁ t₀ with hle | hlt
  · have hμ0 : volume.restrict (Ioo t₀ t₁) = 0 := by simp [Ioo_eq_empty_of_le hle]
    have hf0 : riemannLiouvilleRLSobolevFun hα t₀ t₁ f = 0 :=
      BochnerRLSobolev.ext (AEEqFun.ext (by simp [hμ0, EventuallyEq]))
    rw [hf0, norm_zero]; exact mul_nonneg hC_nn (norm_nonneg f)
  · rw [max_eq_right (sub_nonneg.mpr hlt.le), norm_riemannLiouvilleRLSobolevFun_eq hα f,
      add_mul, one_mul, Finset.sum_mul, add_comm]
    gcongr with k hk
    exact norm_riemannLiouvilleLpCLM_apply_le
      (sub_pos.mpr (Nat.lt_ceil.mp (Finset.mem_range.mp hk))) hlt.le f

end Helpers

/-- Bundled continuous $\mathbb{R}$-linear Riemann–Liouville fractional integral operator
$J_{t_0, t}^\alpha : L^1(t_0, t_1; X) \to W_{RL}^{\alpha, 1}(t_0, t_1; X)$ for $\alpha \ge 1$. -/
noncomputable def riemannLiouvilleRLSobolevCLM
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {α : ℝ} (hα : 1 ≤ α) (t₀ t₁ : ℝ) :
    Lp X 1 (volume.restrict (Ioo t₀ t₁)) →L[ℝ] BochnerRLSobolev X α 1 t₀ t₁ :=
  LinearMap.mkContinuous
    { toFun := riemannLiouvilleRLSobolevFun hα t₀ t₁
      map_add' := fun f g ↦ BochnerRLSobolev.ext (by
        dsimp only [riemannLiouvilleRLSobolevFun, BochnerRLSobolev.toAEEqFun_add]
        rw [map_add]; rfl)
      map_smul' := fun c f ↦ BochnerRLSobolev.ext (by
        dsimp only [riemannLiouvilleRLSobolevFun, BochnerRLSobolev.toAEEqFun_smul, RingHom.id_apply]
        rw [map_smul]; rfl) }
    (1 + ∑ k ∈ Finset.range ⌈α⌉₊,
      (max 0 (t₁ - t₀)) ^ (α - (k : ℝ)) / Real.Gamma (α - (k : ℝ) + 1))
    (norm_riemannLiouvilleRLSobolevFun_le_max hα t₀ t₁)

section API

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

@[simp, grind =]
theorem riemannLiouvilleRLSobolevCLM_toAEEqFun {α : ℝ} (hα : 1 ≤ α) {t₀ t₁ : ℝ}
    (f : Lp X 1 (volume.restrict (Ioo t₀ t₁))) :
    (riemannLiouvilleRLSobolevCLM X hα t₀ t₁ f).toAEEqFun =
      (riemannLiouvilleLpCLM X α 1 t₀ t₁ f : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X) := by
  rw [riemannLiouvilleRLSobolevCLM]; rfl

/-- Almost-everywhere evaluation formula for `riemannLiouvilleRLSobolevCLM`: for $\alpha \ge 1$,
`riemannLiouvilleRLSobolevCLM X hα t₀ t₁ f` is represented almost everywhere on $(t_0, t_1)$ by
`MeasureTheory.riemannLiouvilleIntegral α t₀ (⇑f)`. -/
theorem coeFn_riemannLiouvilleRLSobolevCLM {α : ℝ} (hα : 1 ≤ α) {t₀ t₁ : ℝ}
    (f : Lp X 1 (volume.restrict (Ioo t₀ t₁))) :
    ⇑(riemannLiouvilleRLSobolevCLM X hα t₀ t₁ f).toAEEqFun =ᵐ[volume.restrict (Ioo t₀ t₁)]
      riemannLiouvilleIntegral α t₀ (⇑f) := by
  rw [riemannLiouvilleRLSobolevCLM_toAEEqFun]
  exact coeFn_riemannLiouvilleLpCLM_of_pos (zero_lt_one.trans_le hα) f

/-- Fractional fundamental theorem identity $D_{t_0, t}^\alpha [J_{t_0, t}^\alpha f] = f$ in
$L^1(t_0, t_1; X)$ for $\alpha \ge 1$. -/
@[simp, grind =]
theorem weakRLDerivLp_riemannLiouvilleRLSobolevCLM {α : ℝ} (hα : 1 ≤ α) {t₀ t₁ : ℝ}
    (f : Lp X 1 (volume.restrict (Ioo t₀ t₁))) :
    (riemannLiouvilleRLSobolevCLM X hα t₀ t₁ f).weakRLDerivLp = f :=
  weakRLDerivLp_riemannLiouvilleRLSobolevFun hα f

/-- Iterated weak derivative identity $\frac{\mathrm{d}^j}{\mathrm{d}t^j} [J_{t_0, t}^\alpha f] =
J_{t_0, t}^{\alpha - j} f$ in $L^1(t_0, t_1; X)$ for $\alpha \ge 1$ and
$j \le \lceil \alpha \rceil - 1$. -/
@[simp, grind =]
theorem iteratedWeakDerivLp_toBochnerWkp_riemannLiouvilleRLSobolevCLM {α : ℝ} (hα : 1 ≤ α)
    {t₀ t₁ : ℝ} (j : ℕ) (hj : j ≤ ⌈α⌉₊ - 1) (f : Lp X 1 (volume.restrict (Ioo t₀ t₁))) :
    (riemannLiouvilleRLSobolevCLM X hα t₀ t₁ f).toBochnerWkp.iteratedWeakDerivLp j hj =
      riemannLiouvilleLpCLM X (α - (j : ℝ)) 1 t₀ t₁ f :=
  iteratedWeakDerivLp_riemannLiouvilleRLSobolevFun hα j hj f

/-- Quantitative $W_{RL}^{\alpha, 1}$ norm bound for $J_{t_0, t}^\alpha f$ ($\alpha \ge 1$,
$t_0 \le t_1$): $\|J_{t_0, t}^\alpha f\|_{W_{RL}^{\alpha, 1}} \le
\left(1 + \sum_{k = 0}^{\lceil \alpha \rceil - 1}
\frac{(t_1 - t_0)^{\alpha - k}}{\Gamma(\alpha - k + 1)}\right) \|f\|_{L^1}$. -/
theorem norm_riemannLiouvilleRLSobolevCLM_apply_le {α : ℝ} (hα : 1 ≤ α) {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (f : Lp X 1 (volume.restrict (Ioo t₀ t₁))) :
    ‖riemannLiouvilleRLSobolevCLM X hα t₀ t₁ f‖ ≤
      (1 + ∑ k ∈ Finset.range ⌈α⌉₊,
        (t₁ - t₀) ^ (α - (k : ℝ)) / Real.Gamma (α - (k : ℝ) + 1)) * ‖f‖ := by
  have hb := norm_riemannLiouvilleRLSobolevFun_le_max hα t₀ t₁ f
  rwa [max_eq_right (sub_nonneg.mpr ht)] at hb

/-- Operator-norm bound on
$J_{t_0, t}^\alpha : L^1(t_0, t_1; X) \to W_{RL}^{\alpha, 1}(t_0, t_1; X)$ for $\alpha \ge 1$ and
$t_0 \le t_1$. -/
theorem norm_riemannLiouvilleRLSobolevCLM_le {α : ℝ} (hα : 1 ≤ α) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    ‖riemannLiouvilleRLSobolevCLM X hα t₀ t₁‖ ≤
      1 + ∑ k ∈ Finset.range ⌈α⌉₊,
        (t₁ - t₀) ^ (α - (k : ℝ)) / Real.Gamma (α - (k : ℝ) + 1) :=
  ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg zero_le_one (Finset.sum_nonneg fun k hk ↦
      have hk_lt : (k : ℝ) < α := Nat.lt_ceil.mp (Finset.mem_range.mp hk)
      div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht) _) (Real.Gamma_pos_of_pos (by linarith)).le))
    (norm_riemannLiouvilleRLSobolevCLM_apply_le hα ht)

end API

end RegularBoundedness

/-! ### Sharpness of $W_{RL}^{\alpha, 1}(t_0, t_1; X)$ -/

section Sharpness

section PowerHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma integrableOn_sub_rpow_smul_Ioo {t₀ t₁ γ : ℝ} (ht : t₀ < t₁) (hγ : -1 < γ) (v : X) :
    IntegrableOn (fun s : ℝ ↦ (s - t₀) ^ γ • v) (Ioo t₀ t₁) := by
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (s - t₀) ^ γ) volume t₀ t₁ := by
    simpa only [zero_add, sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t₁ - t₀) hγ).comp_sub_right t₀
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp h1).smul_const v

private lemma not_memLp_sub_rpow_smul_of_mul_le_neg_one {t₀ t₁ γ r : ℝ} {w : X}
    (ht : t₀ < t₁) (hw : w ≠ 0) (hr : 1 ≤ r) (hγr : γ * r ≤ -1) :
    ¬ MemLp (fun s : ℝ ↦ (s - t₀) ^ γ • w) (ENNReal.ofReal r)
        (volume.restrict (Ioo t₀ t₁)) := by
  intro hm
  have hp0 : ENNReal.ofReal r ≠ 0 := by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
  have hint : IntegrableOn (fun s ↦ ‖(s - t₀) ^ γ • w‖ ^ r) (Ioo t₀ t₁) := by
    have hi := hm.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (by linarith : 0 ≤ r)] at hi
  have hw_pos : 0 < ‖w‖ ^ r := Real.rpow_pos_of_pos (norm_pos_iff.mpr hw) r
  have hcongr : IntegrableOn (fun s : ℝ ↦ ‖w‖ ^ r * (s - t₀) ^ (γ * r)) (Ioo t₀ t₁) := by
    refine hint.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    have hs0 : 0 < s - t₀ := sub_pos.mpr hs.1
    dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hs0 γ),
      Real.mul_rpow (Real.rpow_nonneg hs0.le γ) (norm_nonneg w), ← Real.rpow_mul hs0.le, mul_comm]
  have hrpow_t₀ : IntegrableOn (fun s : ℝ ↦ (s - t₀) ^ (γ * r)) (Ioo t₀ t₁) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hw_pos.ne') _).mp hcongr
  have hI0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (γ * r)) volume 0 (t₁ - t₀) := by
    simpa only [sub_self, add_sub_cancel_right] using
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mpr hrpow_t₀).comp_add_right t₀
  have hlt_neg1 : -1 < γ * r := (intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr ht)).mp
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr ht).le).mp hI0)
  linarith

private lemma continuousOn_sub_rpow_smul_Ioo (t₀ t₁ s : ℝ) (w : X) :
    ContinuousOn (fun x : ℝ ↦ (x - t₀) ^ s • w) (Ioo t₀ t₁) :=
  ((continuousOn_id.sub continuousOn_const).rpow_const fun _ hx ↦
    Or.inl (sub_pos.mpr (mem_Ioo.mp hx).1).ne').smul continuousOn_const

private lemma hasIteratedWeakDerivOn_sub_rpow_smul [CompleteSpace X]
    (t₀ t₁ β : ℝ) (w : X) (m : ℕ) :
    HasIteratedWeakDerivOn t₀ t₁ (fun x : ℝ ↦ (x - t₀) ^ β • w) m
      (fun x : ℝ ↦ (∏ j ∈ Finset.range m, (β - (j : ℝ))) • (x - t₀) ^ (β - (m : ℝ)) • w) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, Nat.cast_zero, sub_zero, one_smul]
    exact hasIteratedWeakDerivOn_zero_iff.mpr
      ⟨(continuousOn_sub_rpow_smul_Ioo t₀ t₁ β w).locallyIntegrableOn measurableSet_Ioo,
        EventuallyEq.rfl⟩
  | succ k ih =>
    rw [hasIteratedWeakDerivOn_succ_iff]
    let P : ℝ := ∏ j ∈ Finset.range k, (β - (j : ℝ))
    refine ⟨fun x ↦ P • (x - t₀) ^ (β - (k : ℝ)) • w, ih,
      TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
        (((continuousOn_sub_rpow_smul_Ioo t₀ t₁ (β - (k : ℝ)) (P • w)).congr fun _ _ ↦
          smul_comm _ _ _).locallyIntegrableOn measurableSet_Ioo)
        (((continuousOn_sub_rpow_smul_Ioo t₀ t₁ (β - ((k + 1 : ℕ) : ℝ))
          ((∏ j ∈ Finset.range (k + 1), (β - (j : ℝ))) • w)).congr fun _ _ ↦
            smul_comm _ _ _).locallyIntegrableOn measurableSet_Ioo)
        fun x hx ↦ ?_⟩
    have hd1 := (((hasDerivAt_id' x).sub_const t₀).rpow_const (p := β - (k : ℝ))
      (Or.inl (sub_pos.mpr hx.1).ne')).smul_const w |>.const_smul P
    have hd2 : HasDerivAt (fun y : ℝ ↦ P • (y - t₀) ^ (β - (k : ℝ)) • w)
        ((∏ j ∈ Finset.range (k + 1), (β - (j : ℝ))) •
          (x - t₀) ^ (β - ((k + 1 : ℕ) : ℝ)) • w) x := by
      convert hd1 using 1
      rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one,
        show β - ((k : ℝ) + 1) = β - (k : ℝ) - 1 by ring, one_mul, mul_smul, mul_smul]
    simpa using hd2.hasFDerivAt.hasLineDerivAt (1 : ℝ)

private lemma riemannLiouvilleIntegral_sub_rpow_smul [CompleteSpace X] {α β a x : ℝ}
    (hα : 0 < α) (hβ : -1 < β) (hax : a < x) (w : X) :
    riemannLiouvilleIntegral α a (fun s : ℝ ↦ (s - a) ^ β • w) x =
      (Real.Gamma (β + 1) / Real.Gamma (α + β + 1)) • (x - a) ^ (α + β) • w := by
  have heq : riemannLiouvilleIntegral α a (fun s : ℝ ↦ (s - a) ^ β • w) x =
      (riemannLiouvilleIntegral α a (fun s : ℝ ↦ (s - a) ^ β) x) • w := by
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def, ← integral_smul_const]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (smul_assoc _ _ _).symm
  rw [heq, riemannLiouvilleIntegral_sub_rpow hα hβ hax, mul_smul]

private lemma exists_exponent_not_int_shift {α η₁ : ℝ} (hη₁ : α < η₁) (m : ℕ) :
    ∃ γ : ℝ, -1 < γ ∧ γ < 0 ∧ γ + α - η₁ < -1 ∧
      ∀ z : ℤ, γ + α + (m : ℝ) - η₁ ≠ (z : ℝ) := by
  let ε : ℝ := min (1 / 3) ((η₁ - α) / 3)
  have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
  have hε_le1 : ε ≤ 1 / 3 := min_le_left _ _
  have hε_le2 : ε ≤ (η₁ - α) / 3 := min_le_right _ _
  by_cases hz₁ : ∃ z : ℤ, (-1 + ε) + α + (m : ℝ) - η₁ = (z : ℝ)
  · refine ⟨-1 + 2 * ε, by linarith, by linarith, by linarith, fun z₂ hz₂ ↦ ?_⟩
    obtain ⟨z₁, hz₁⟩ := hz₁
    have hdiff : ((z₂ - z₁ : ℤ) : ℝ) = ε := by push_cast; linarith
    have hge1 : (1 : ℝ) ≤ ((z₂ - z₁ : ℤ) : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr (Int.cast_pos.mp (hdiff ▸ hε_pos))
    linarith
  · push Not at hz₁; exact ⟨-1 + ε, by linarith, by linarith, by linarith, hz₁⟩

end PowerHelpers

/-- **Sharpness of the regular-case target space**: on any nontrivial Banach space $X$ with
$t_0 < t_1$, if $\alpha \ge 1$, $\eta_1 \ge \alpha$, $\eta_2 \ge 1$, and $\eta_1 + \eta_2 >
\alpha + 1$, there exists $f \in L^1(t_0, t_1; X)$ whose fractional integral $J_{t_0, t}^\alpha f$
fails to belong to $W_{RL}^{\eta_1, \eta_2}(t_0, t_1; X)$. -/
theorem exists_lp_one_not_memRLSobolev_riemannLiouvilleIntegral
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]
    {α η₁ η₂ t₀ t₁ : ℝ} (ht : t₀ < t₁) (hα : 1 ≤ α) (hη₁ : α ≤ η₁) (hη₂ : 1 ≤ η₂)
    (hsum : α + 1 < η₁ + η₂) :
    ∃ f : Lp X 1 (volume.restrict (Ioo t₀ t₁)),
      ¬ MemRLSobolev X η₁ (ENNReal.ofReal η₂) t₀ t₁ (riemannLiouvilleIntegral α t₀ (⇑f)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  let μ := volume.restrict (Ioo t₀ t₁)
  have hα_pos : 0 < α := zero_lt_one.trans_le hα
  rcases eq_or_lt_of_le hη₁ with rfl | hη₁_gt
  · have hη₂_gt : 1 < η₂ := by linarith
    let γ : ℝ := -(η₂ + 1) / (2 * η₂)
    have hγ_gt : -1 < γ := by dsimp only [γ]; rw [lt_div_iff₀ (by positivity)]; linarith
    have hγη₂ : γ * η₂ ≤ -1 := by
      have heq : γ * η₂ = -(η₂ + 1) / 2 := by dsimp only [γ]; field_simp [(by positivity : η₂ ≠ 0)]
      linarith
    let f₀ : ℝ → X := fun s ↦ (s - t₀) ^ γ • v
    have hf₀_int : IntegrableOn f₀ (Ioo t₀ t₁) := integrableOn_sub_rpow_smul_Ioo ht hγ_gt v
    refine ⟨(memLp_one_iff_integrable.mpr hf₀_int).toLp f₀, fun hmem ↦ ?_⟩
    obtain ⟨_, _, g, hg_deriv, hg_lp⟩ := memRLSobolev_iff.mp
      (hmem.congr_ae (riemannLiouvilleIntegral_ae_eq_of_ae_eq (MemLp.coeFn_toLp _)))
    have hf₀_deriv : HasWeakRLDerivOn α t₀ t₁ (riemannLiouvilleIntegral α t₀ f₀) f₀ := by
      simpa using hasWeakRLDerivOn_riemannLiouvilleIntegral hα_pos le_rfl hf₀_int
    exact not_memLp_sub_rpow_smul_of_mul_le_neg_one ht hv hη₂ hγη₂
      (hg_lp.ae_eq (hf₀_deriv.ae_eq hg_deriv).symm)
  · let m : ℕ := ⌈η₁⌉₊
    obtain ⟨γ, hγ_gt, _, hγ_lt_η, hγ_nint⟩ := exists_exponent_not_int_shift hη₁_gt m
    let f₀ : ℝ → X := fun s ↦ (s - t₀) ^ γ • v
    have hf₀_int : IntegrableOn f₀ (Ioo t₀ t₁) := integrableOn_sub_rpow_smul_Ioo ht hγ_gt v
    refine ⟨(memLp_one_iff_integrable.mpr hf₀_int).toLp f₀, fun hmem ↦ ?_⟩
    obtain ⟨_, _, g, hg_deriv, hg_lp⟩ := memRLSobolev_iff.mp
      (hmem.congr_ae (riemannLiouvilleIntegral_ae_eq_of_ae_eq (MemLp.coeFn_toLp _)))
    let δ : ℝ := (m : ℝ) - η₁
    have hδ_nn : 0 ≤ δ := sub_nonneg.mpr (Nat.le_ceil η₁)
    let β : ℝ := δ + (α + γ)
    let C₁ : ℝ := Real.Gamma (γ + 1) / Real.Gamma (α + γ + 1)
    have hC₁_ne : C₁ ≠ 0 := div_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hJ₁_ae : riemannLiouvilleIntegral α t₀ f₀ =ᵐ[μ]
        fun x ↦ C₁ • (x - t₀) ^ (α + γ) • v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact riemannLiouvilleIntegral_sub_rpow_smul hα_pos hγ_gt hx.1 v
    have hJ₂_ex : ∃ C₂ : ℝ, C₂ ≠ 0 ∧
        riemannLiouvilleIntegralExt δ t₀ (riemannLiouvilleIntegral α t₀ f₀) =ᵐ[μ]
          fun x ↦ (x - t₀) ^ β • (C₂ • v) := by
      rcases eq_or_lt_of_le hδ_nn with hδ0 | hδ_pos
      · refine ⟨C₁, hC₁_ne, ?_⟩
        rw [← hδ0, riemannLiouvilleIntegralExt_zero, show β = α + γ by dsimp only [β]; linarith]
        exact hJ₁_ae.mono fun _ hx ↦ hx.trans (smul_comm _ _ _)
      · let C₂ : ℝ := C₁ * (Real.Gamma (α + γ + 1) / Real.Gamma (β + 1))
        have hC₂_ne : C₂ ≠ 0 := mul_ne_zero hC₁_ne
          (div_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
            (Real.Gamma_pos_of_pos (by dsimp only [β]; linarith)).ne')
        refine ⟨C₂, hC₂_ne, (riemannLiouvilleIntegralExt_ae_eq_of_ae_eq hJ₁_ae).trans ?_⟩
        rw [riemannLiouvilleIntegralExt_of_pos hδ_pos]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        change riemannLiouvilleIntegral δ t₀ (C₁ • fun s ↦ (s - t₀) ^ (α + γ) • v) x = _
        rw [riemannLiouvilleIntegral_const_smul,
          riemannLiouvilleIntegral_sub_rpow_smul hδ_pos (by linarith) hx.1 v,
          smul_smul, show δ + (α + γ) + 1 = β + 1 by rfl, smul_comm C₂]
    obtain ⟨C₂, hC₂_ne, hJ₂_ae⟩ := hJ₂_ex
    let P : ℝ := ∏ j ∈ Finset.range m, (β - (j : ℝ))
    have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ hsub ↦
      hγ_nint j (by have : β = γ + α + (m : ℝ) - η₁ := by dsimp only [β, δ]; ring
                    push_cast; linarith)
    have hiter_f₀ : HasWeakRLDerivOn η₁ t₀ t₁ (riemannLiouvilleIntegral α t₀ f₀)
        (fun x ↦ (x - t₀) ^ (γ + α - η₁) • ((P * C₂) • v)) := by
      rw [hasWeakRLDerivOn_iff]
      refine ((hasIteratedWeakDerivOn_sub_rpow_smul t₀ t₁ β (C₂ • v) m).congr_ae
        hJ₂_ae.symm).congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
      have hexp : β - (m : ℝ) = γ + α - η₁ := by dsimp only [β, δ]; ring
      change P • (x - t₀) ^ (β - (m : ℝ)) • (C₂ • v) =
        (x - t₀) ^ (γ + α - η₁) • ((P * C₂) • v)
      rw [hexp, smul_smul, smul_smul, smul_smul]; congr 1; ring
    exact not_memLp_sub_rpow_smul_of_mul_le_neg_one ht
      (smul_ne_zero (mul_ne_zero hP_ne hC₂_ne) hv) hη₂ (by nlinarith)
      (hg_lp.ae_eq (hiter_f₀.ae_eq hg_deriv).symm)

/-- Submodule formulation of the sharpness non-inclusion: on a nontrivial Banach space $X$ with
$t_0 < t_1$, $1 \le p < \infty$, $\alpha \ge 1$, $\eta_1 \ge \alpha$, and $\alpha + 1 < \eta_1 + p$,
the image of $L^1(t_0, t_1; X)$ under $J_{t_0, t}^\alpha$ is not contained in
$W_{RL}^{\eta_1, p}(t_0, t_1; X)$. -/
theorem not_range_riemannLiouvilleLpCLM_subset_rlSobolevSubmodule
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]
    {α η₁ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {t₀ t₁ : ℝ} (hp : p ≠ ⊤)
    (ht : t₀ < t₁) (hα : 1 ≤ α) (hη₁ : α ≤ η₁) (hsum : α + 1 < η₁ + p.toReal) :
    ¬ Set.range (fun f : Lp X 1 (volume.restrict (Ioo t₀ t₁)) ↦
        (riemannLiouvilleLpCLM X α 1 t₀ t₁ f : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X)) ⊆
      (rlSobolevSubmodule X η₁ p t₀ t₁ : Set _) := by
  intro hsub
  have hp_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  obtain ⟨f, hf_not⟩ := exists_lp_one_not_memRLSobolev_riemannLiouvilleIntegral X ht hα hη₁
    hp_ge1 hsum
  have hmem : (riemannLiouvilleLpCLM X α 1 t₀ t₁ f : ℝ →ₘ[_] X) ∈
      rlSobolevSubmodule X η₁ p t₀ t₁ := hsub ⟨f, rfl⟩
  rw [mem_rlSobolevSubmodule_iff_memRLSobolev, ← ENNReal.ofReal_toReal hp] at hmem
  exact hf_not (hmem.congr_ae (coeFn_riemannLiouvilleLpCLM_of_pos (zero_lt_one.trans_le hα) f))

/-- **Necessity of `[Nontrivial X]` in the sharpness non-inclusion**: when $X$ is a subsingleton,
every fractional integral $J_{t_0, t}^\alpha f$ trivially belongs to
$W_{RL}^{\eta_1, p}(t_0, t_1; X)$ for all parameters. -/
theorem memRLSobolev_riemannLiouvilleIntegral_of_subsingleton
    (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Subsingleton X]
    (α η₁ : ℝ) (p : ℝ≥0∞) (t₀ t₁ : ℝ) (f : ℝ → X) :
    MemRLSobolev X η₁ p t₀ t₁ (riemannLiouvilleIntegral α t₀ f) := by
  rw [show riemannLiouvilleIntegral α t₀ f = 0 from funext fun _ ↦ Subsingleton.elim _ _]
  exact memRLSobolev_zero η₁ p t₀ t₁

end Sharpness

end Papers.arxiv_2408_10180
