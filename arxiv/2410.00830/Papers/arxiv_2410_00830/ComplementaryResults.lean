module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. Carvalho Neto, Renato Fehlberg
   Júnior, "The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces IV",
   arXiv:2410.00830, https://arxiv.org/abs/2410.00830v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2410_00830.Defs
public import Papers.arxiv_2410_00830.FractionalCalculus
public import Papers.arxiv_2410_00830.SupercriticalContinuity

/-!
# Complementary Results: RL Fractional Bochner-Sobolev Spaces and $L^\infty$ Regularity

Formalizes Subsections 3.2 and 3.3 (lines 527–651) of Paulo M. Carvalho Neto and Renato Fehlberg
Júnior, *The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces IV*
(`arXiv:2410.00830v1`):

1. **Subsection 3.2 (`\label{sub02}`, lines 527–567) — RL Fractional Bochner-Sobolev Spaces and
   Theorem 8**:
   - Action of the Riemann-Liouville fractional derivative $D_{t_0, t}^\gamma$ on
     $J_{t_0, \cdot}^\alpha f$ for $\alpha \ge 1$, $\gamma \in (0, \alpha]$, and
     $f \in L^1(t_0, t_1; X)$ (`hasRLFractionalDeriv_rlFractionalIntegral`,
     `rlFractionalDeriv_rlFractionalIntegral_ae_eq`), together with the $L^1$ estimate on line 554
     (`bochnerLpNorm_one_rlFractionalDeriv_rlFractionalIntegral_le`).
   - Bochner-Sobolev membership and norm bound in $W^{[\gamma] - 1, 1}(t_0, t_1; X)$ and
     $W^{m, 1}(t_0, t_1; X)$ (`memBochnerSobolev_one_rlFractionalIntegral`,
     `bochnerSobolevNorm_one_rlFractionalIntegral_le`, `consobfrac_integer_sobolev_bound`).
   - **Theorem 8** (`\label{consobfrac}`, lines 540–546): Boundedness of
     $J_{t_0, t}^\alpha : L^1(t_0, t_1; X) \to W_{RL}^{\gamma, 1}(t_0, t_1; X)$ with the explicit
     norm inequality on line 543 (`memRLFractionalSobolev_rlFractionalIntegral`, `consobfrac`).
2. **Subsection 3.3 (`\label{sub03}`, lines 569–635) — Theorem 9**:
   - Uniform $C([t_0, t_1]; X)$ bound `\eqref{novaeq03112}`
     (`cZeroNorm_rlFractionalIntegral_top_le`), initial-point bound `\eqref{novaeq0311222}`
     (`norm_rlFractionalIntegral_sub_t0_top_le`), and two-point increment bounds
     `\eqref{novaeq0312121}` and `\eqref{novaeq031}`
     (`norm_rlFractionalIntegral_sub_le_novaeq0312121`,
     `norm_rlFractionalIntegral_sub_le_two_div_gamma`).
   - **Theorem 9** (`\label{infcase1}`, lines 573–576): Boundedness of
     $J_{t_0, t}^\alpha : L^\infty(t_0, t_1; X) \to H^{0, \alpha}([t_0, t_1]; X)$ (and into
     $H^{0, q}([t_0, t_1]; X)$ for $q \in (0, \alpha]$) and non-inclusion in
     $H^{0, r}([t_0, t_1]; X)$ for $r \in (\alpha, 1)$ (`infcase1_not_subset`, `infcase1`).
3. **Subsection 3.3 (`\label{sub03}`, lines 639–651) — Theorem 10**:
   - Classical $C^{[\alpha] - 1}([t_0, t_1]; X)$ differentiability and iterated derivative formula
     for $J_{t_0, t}^\alpha f$ when $\alpha \ge 1$, $\alpha \notin \mathbb{N}$, and
     $f \in L^\infty(t_0, t_1; X)$ (`contDiffOn_rlFractionalIntegral_top`,
     `iteratedDerivWithin_rlFractionalIntegral_top`).
   - **Theorem 10(i)** (`\label{infcase2}`, lines 643–644): Boundedness of
     $J_{t_0, t}^\alpha : L^\infty(t_0, t_1; X) \to H^{[\alpha] - 1, q}([t_0, t_1]; X)$ for
     $q \in (0, \alpha + 1 - [\alpha]]$ and non-inclusion in
     $H^{[\alpha] - 1, r}([t_0, t_1]; X)$ for $r \in (\alpha + 1 - [\alpha], 1)$
     (`infcase2_i_bounded`, `infcase2_i_not_subset`, `infcase2_i`).
   - **Theorem 10(ii)** (`\label{infcase2}`, lines 645–646): Boundedness of
     $J_{t_0, t}^n : L^\infty(t_0, t_1; X) \to W^{n, \infty}(t_0, t_1; X)$ for integer $n \ge 1$
     (`infcase2_ii`).
-/

@[expose] public section

namespace Papers.arxiv_2410_00830

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

variable {X : Type*} [NormedAddCommGroup X]

/-! ## Section 1: Subsection 3.2 — RL Fractional Bochner-Sobolev Spaces and Theorem 8 -/

section Theorem8

variable [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- If $u_1$ has a weak iterated derivative chain $D$ of order $n$ on $(t_0, t_1)$ and
$u_1 = u_2$ a.e. on $[t_0, t_1]$, then replacing $D_0$ by $u_2$ yields a weak iterated derivative
chain of order $n$ for $u_2$. -/
theorem HasWeakIteratedDeriv.congr_zero_ae {t₀ t₁ : ℝ} {n : ℕ}
    {u₁ u₂ : ℝ → X} {D : ℕ → ℝ → X}
    (hD : HasWeakIteratedDeriv t₀ t₁ n u₁ D)
    (hu : u₁ =ᵐ[volume.restrict (Icc t₀ t₁)] u₂) :
    HasWeakIteratedDeriv t₀ t₁ n u₂ (fun j ↦ if j = 0 then u₂ else D j) := by
  refine ⟨by simp, fun j hj ↦ ?_⟩
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte, Nat.zero_add, one_ne_zero]
    have h0 := hD.2 0 hj
    rw [hD.1] at h0
    exact h0.congr_ae hu EventuallyEq.rfl
  · have hsucc : j + 1 ≠ 0 := Nat.succ_ne_zero j
    simp only [hj0, hsucc, ↓reduceIte]
    exact hD.2 j hj

omit [CompleteSpace X] in
/-- If $u_1$ has $n$-th weak derivative $g$ on $(t_0, t_1)$ with $n \ge 1$ and $u_1 = u_2$ a.e. on
$[t_0, t_1]$, then $u_2$ also has $n$-th weak derivative $g$ on $(t_0, t_1)$. -/
theorem HasNthWeakDeriv.congr_ae_left {t₀ t₁ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {u₁ u₂ g : ℝ → X} (h : HasNthWeakDeriv t₀ t₁ n u₁ g)
    (hu : u₁ =ᵐ[volume.restrict (Icc t₀ t₁)] u₂) :
    HasNthWeakDeriv t₀ t₁ n u₂ g := by
  rcases h with ⟨D, hD, hDn⟩
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  refine ⟨fun j ↦ if j = 0 then u₂ else D j, hD.congr_zero_ae hu, ?_⟩
  simp [hn0, hDn]

omit [CompleteSpace X] in
theorem rlIteratedChain_def (α t₀ : ℝ) (f : ℝ → X) (j : ℕ) :
    rlIteratedChain α t₀ f j =
      if (j : ℝ) = α then f else rlFractionalIntegral (α - j) t₀ f :=
  rfl

/-- For $\alpha > 0$, $\gamma \in (0, \alpha]$, and $f \in L^1(t_0, t_1; X)$, the Riemann-Liouville
fractional derivative $D_{t_0, t}^\gamma [J_{t_0, \cdot}^\alpha f]$ exists in the weak sense on
$(t_0, t_1)$ and is given by $J_{t_0, \cdot}^{\alpha - \gamma} f$ when $\gamma < \alpha$ and by $f$
when $\gamma = \alpha$ (proof of Theorem 8, lines 552–563). -/
theorem hasRLFractionalDeriv_rlFractionalIntegral {α γ t₀ t₁ : ℝ}
    (hγ0 : 0 < γ) (hγα : γ ≤ α) {f : ℝ → X} (hf : MemBochnerLp 1 t₀ t₁ f) :
    HasRLFractionalDeriv γ t₀ t₁ (rlFractionalIntegral α t₀ f)
      (if γ = α then f else rlFractionalIntegral (α - γ) t₀ f) := by
  have hα0 : 0 < α := hγ0.trans_le hγα
  let β : ℝ := ((leastIntGt γ : ℝ) - γ) + α
  have hsub_pos : 0 < (leastIntGt γ : ℝ) - γ := leastIntGt_sub_pos γ
  have hβ_pos : 0 < β := add_pos hsub_pos hα0
  have hle_β : (leastIntGt γ : ℝ) ≤ β := by
    dsimp [β]
    linarith
  have hae : rlFractionalIntegral β t₀ f =ᵐ[volume.restrict (Icc t₀ t₁)]
      rlFractionalIntegral ((leastIntGt γ : ℝ) - γ) t₀ (rlFractionalIntegral α t₀ f) :=
    (rlFractionalIntegral_comp_ae hsub_pos hα0 hf).symm
  have hchain := hasWeakIteratedDeriv_rlFractionalIntegral hβ_pos hle_β hf
  have hnth : HasNthWeakDeriv t₀ t₁ (leastIntGt γ) (rlFractionalIntegral β t₀ f)
      (if γ = α then f else rlFractionalIntegral (α - γ) t₀ f) := by
    refine ⟨rlIteratedChain β t₀ f, hchain, ?_⟩
    rw [rlIteratedChain_def]
    dsimp [β]
    have hiff : ((leastIntGt γ : ℝ) = (leastIntGt γ : ℝ) - γ + α) ↔ γ = α := by
      constructor <;> intro h <;> linarith
    have hdiff : (leastIntGt γ : ℝ) - γ + α - (leastIntGt γ : ℝ) = α - γ := by ring
    rw [if_congr hiff rfl rfl, hdiff]
  exact hnth.congr_ae_left (one_le_leastIntGt γ) hae

/-- Almost-everywhere evaluation of $D_{t_0, t}^\gamma [J_{t_0, \cdot}^\alpha f]$ on $[t_0, t_1]$
for $\gamma \in (0, \alpha]$ and $f \in L^1(t_0, t_1; X)$ (lines 552, 560). -/
theorem rlFractionalDeriv_rlFractionalIntegral_ae_eq {α γ t₀ t₁ : ℝ}
    (hγ0 : 0 < γ) (hγα : γ ≤ α) {f : ℝ → X} (hf : MemBochnerLp 1 t₀ t₁ f) :
    rlFractionalDeriv γ t₀ t₁ (rlFractionalIntegral α t₀ f)
      =ᵐ[volume.restrict (Icc t₀ t₁)]
        if γ = α then f else rlFractionalIntegral (α - γ) t₀ f :=
  (hasRLFractionalDeriv_rlFractionalIntegral hγ0 hγα hf).rlFractionalDeriv_ae_eq

/-- For $0 < \gamma < \alpha$ and $f \in L^1(t_0, t_1; X)$,
$D_{t_0, t}^\gamma [J_{t_0, \cdot}^\alpha f] = J_{t_0, \cdot}^{\alpha - \gamma} f$ a.e. on
$[t_0, t_1]$ (proof of Theorem 8, item (i), line 552). -/
theorem rlFractionalDeriv_rlFractionalIntegral_ae_eq_of_lt {α γ t₀ t₁ : ℝ}
    (hγ0 : 0 < γ) (hγα : γ < α) {f : ℝ → X} (hf : MemBochnerLp 1 t₀ t₁ f) :
    rlFractionalDeriv γ t₀ t₁ (rlFractionalIntegral α t₀ f)
      =ᵐ[volume.restrict (Icc t₀ t₁)] rlFractionalIntegral (α - γ) t₀ f := by
  simpa [hγα.ne] using rlFractionalDeriv_rlFractionalIntegral_ae_eq hγ0 hγα.le hf

/-- For $\alpha > 0$ and $f \in L^1(t_0, t_1; X)$,
$D_{t_0, t}^\alpha [J_{t_0, \cdot}^\alpha f] = f$ a.e. on $[t_0, t_1]$. -/
theorem rlFractionalDeriv_rlFractionalIntegral_self_ae_eq {α t₀ t₁ : ℝ}
    (hα : 0 < α) {f : ℝ → X} (hf : MemBochnerLp 1 t₀ t₁ f) :
    rlFractionalDeriv α t₀ t₁ (rlFractionalIntegral α t₀ f)
      =ᵐ[volume.restrict (Icc t₀ t₁)] f := by
  simpa using rlFractionalDeriv_rlFractionalIntegral_ae_eq hα le_rfl hf

/-- For $\gamma \in (0, \alpha]$ and $f \in L^1(t_0, t_1; X)$, the fractional derivative
$D_{t_0, t}^\gamma [J_{t_0, \cdot}^\alpha f]$ belongs to $L^1(t_0, t_1; X)$. -/
theorem memBochnerLp_one_rlFractionalDeriv_rlFractionalIntegral {α γ t₀ t₁ : ℝ}
    (hγ0 : 0 < γ) (hγα : γ ≤ α) {f : ℝ → X} (hf : MemBochnerLp 1 t₀ t₁ f) :
    MemBochnerLp 1 t₀ t₁ (rlFractionalDeriv γ t₀ t₁ (rlFractionalIntegral α t₀ f)) := by
  have htarget : MemBochnerLp 1 t₀ t₁
      (if γ = α then f else rlFractionalIntegral (α - γ) t₀ f) := by
    split_ifs with h
    · exact hf
    · exact memBochnerLp_one_rlFractionalIntegral
        (sub_pos.mpr (lt_of_le_of_ne hγα h)) hf
  exact htarget.congr_ae (rlFractionalDeriv_rlFractionalIntegral_ae_eq hγ0 hγα hf).symm

/-- **$L^1$ bound on $D_{t_0, t}^\gamma [J_{t_0, \cdot}^\alpha f]$** (proof of Theorem 8, line 554):
For $\gamma \in (0, \alpha]$, $t_0 \le t_1$, and $f \in L^1(t_0, t_1; X)$,
$$\big\|D_{t_0, t}^\gamma [J_{t_0, \cdot}^\alpha f]\big\|_{L^1(t_0, t_1; X)}
  \le \frac{(t_1 - t_0)^{\alpha - \gamma}}{\Gamma(\alpha - \gamma + 1)}
      \|f\|_{L^1(t_0, t_1; X)}.$$ -/
theorem bochnerLpNorm_one_rlFractionalDeriv_rlFractionalIntegral_le {α γ t₀ t₁ : ℝ}
    (hγ0 : 0 < γ) (hγα : γ ≤ α) (ht : t₀ ≤ t₁) {f : ℝ → X} (hf : MemBochnerLp 1 t₀ t₁ f) :
    bochnerLpNorm 1 t₀ t₁ (rlFractionalDeriv γ t₀ t₁ (rlFractionalIntegral α t₀ f)) ≤
      (t₁ - t₀) ^ (α - γ) / Real.Gamma (α - γ + 1) * bochnerLpNorm 1 t₀ t₁ f := by
  rw [bochnerLpNorm_congr_ae (rlFractionalDeriv_rlFractionalIntegral_ae_eq hγ0 hγα hf)]
  split_ifs with h
  · subst h
    simp [Real.Gamma_one]
  · exact bochnerLpNorm_one_rlFractionalIntegral_le
      (sub_pos.mpr (lt_of_le_of_ne hγα h)) ht hf

omit [CompleteSpace X] in
/-- For $j \in \mathbb{N}$ with $(j : \mathbb{R}) \le \alpha$ and $f \in L^1(t_0, t_1; X)$,
the $j$-th link `rlIteratedChain α t₀ f j` belongs to $L^1(t_0, t_1; X)$. -/
theorem memBochnerLp_one_rlIteratedChain {α t₀ t₁ : ℝ} {j : ℕ}
    (hj : (j : ℝ) ≤ α) {f : ℝ → X} (hf : MemBochnerLp 1 t₀ t₁ f) :
    MemBochnerLp 1 t₀ t₁ (rlIteratedChain α t₀ f j) := by
  rw [rlIteratedChain_def]
  split_ifs with h
  · exact hf
  · exact memBochnerLp_one_rlFractionalIntegral (sub_pos.mpr (lt_of_le_of_ne hj h)) hf

omit [CompleteSpace X] in
/-- For $j \in \mathbb{N}$ with $(j : \mathbb{R}) \le \alpha$, $t_0 \le t_1$, and
$f \in L^1(t_0, t_1; X)$,
$$\|\mathrm{rlIteratedChain}\ \alpha\ t_0\ f\ j\|_{L^1(t_0, t_1; X)}
  \le \frac{(t_1 - t_0)^{\alpha - j}}{\Gamma(\alpha - j + 1)} \|f\|_{L^1(t_0, t_1; X)}.$$ -/
theorem bochnerLpNorm_one_rlIteratedChain_le {α t₀ t₁ : ℝ} {j : ℕ}
    (hj : (j : ℝ) ≤ α) (ht : t₀ ≤ t₁) {f : ℝ → X} (hf : MemBochnerLp 1 t₀ t₁ f) :
    bochnerLpNorm 1 t₀ t₁ (rlIteratedChain α t₀ f j) ≤
      (t₁ - t₀) ^ (α - j) / Real.Gamma (α - j + 1) * bochnerLpNorm 1 t₀ t₁ f := by
  rw [rlIteratedChain_def]
  split_ifs with h
  · rw [h]
    simp [Real.Gamma_one]
  · exact bochnerLpNorm_one_rlFractionalIntegral_le
      (sub_pos.mpr (lt_of_le_of_ne hj h)) ht hf

/-- For $m \in \mathbb{N}$ with $(m : \mathbb{R}) \le \alpha$, $\alpha > 0$, and
$f \in L^1(t_0, t_1; X)$, $J_{t_0, \cdot}^\alpha f$ belongs to the Bochner-Sobolev space
$W^{m, 1}(t_0, t_1; X)$. -/
theorem memBochnerSobolev_one_rlFractionalIntegral {α t₀ t₁ : ℝ} {m : ℕ}
    (hα : 0 < α) (hm : (m : ℝ) ≤ α) {f : ℝ → X} (hf : MemBochnerLp 1 t₀ t₁ f) :
    MemBochnerSobolev m 1 t₀ t₁ (rlFractionalIntegral α t₀ f) := by
  refine ⟨rlIteratedChain α t₀ f, hasWeakIteratedDeriv_rlFractionalIntegral hα hm hf,
    fun j hj ↦ ?_⟩
  exact memBochnerLp_one_rlIteratedChain ((Nat.cast_le.mpr hj).trans hm) hf

/-- **Integer-order $W^{m, 1}(t_0, t_1; X)$ norm bound for $J_{t_0, \cdot}^\alpha f$**
(proof of Theorem 8, item (ii), lines 560–563):
For $m \in \mathbb{N}$ with $(m : \mathbb{R}) \le \alpha$, $\alpha > 0$, $t_0 \le t_1$, and
$f \in L^1(t_0, t_1; X)$,
$$\|J_{t_0, \cdot}^\alpha f\|_{W^{m, 1}(t_0, t_1; X)}
  \le \left(\sum_{j=0}^m \frac{(t_1 - t_0)^{\alpha - j}}{\Gamma(\alpha - j + 1)}\right)
      \|f\|_{L^1(t_0, t_1; X)}.$$ -/
theorem bochnerSobolevNorm_one_rlFractionalIntegral_le {α t₀ t₁ : ℝ} {m : ℕ}
    (hα : 0 < α) (hm : (m : ℝ) ≤ α) (ht : t₀ ≤ t₁) {f : ℝ → X}
    (hf : MemBochnerLp 1 t₀ t₁ f) :
    bochnerSobolevNorm m 1 t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
      (∑ j ∈ Finset.range (m + 1),
        (t₁ - t₀) ^ (α - j) / Real.Gamma (α - j + 1)) * bochnerLpNorm 1 t₀ t₁ f := by
  have hchain := hasWeakIteratedDeriv_rlFractionalIntegral hα hm hf
  rw [hchain.bochnerSobolevNorm_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hj
  exact bochnerLpNorm_one_rlIteratedChain_le ((Nat.cast_le.mpr hj).trans hm) ht hf

/-- **Proof of Theorem 8, item (ii) (`\label{consobfrac}`, lines 560–563)**:
For $m \in \mathbb{N}$ ($1 \le m$) with $(m : \mathbb{R}) \le \alpha$, $t_0 \le t_1$, and
$f \in L^1(t_0, t_1; X)$, the classical integer-order Bochner-Sobolev norm
$\|J_{t_0, \cdot}^\alpha f\|_{W^{m, 1}(t_0, t_1; X)}$ (displayed on line 562 of `main.tex`)
satisfies
$$\|J_{t_0, \cdot}^\alpha f\|_{W^{m, 1}(t_0, t_1; X)}
  \le \left(\sum_{j=0}^m \frac{(t_1 - t_0)^{\alpha - j}}{\Gamma(\alpha - j + 1)}\right)
      \|f\|_{L^1(t_0, t_1; X)}.$$
Note that under Definitions 4 and 10 (`leastIntGt m = m + 1`), `rlFractionalSobolevNorm m`
includes an additional $\|D_{t_0, t}^m J_{t_0, \cdot}^\alpha f\|_{L^1}$ summand and is
bounded by the main display of Theorem 8 (`consobfrac`, `main.tex:543`). -/
theorem consobfrac_integer_sobolev_bound {α t₀ t₁ : ℝ} {m : ℕ}
    (hm1 : 1 ≤ m) (hmα : (m : ℝ) ≤ α) (ht : t₀ ≤ t₁) {f : ℝ → X}
    (hf : MemBochnerLp 1 t₀ t₁ f) :
    bochnerSobolevNorm m 1 t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
      (∑ j ∈ Finset.range (m + 1),
        (t₁ - t₀) ^ (α - j) / Real.Gamma (α - j + 1)) * bochnerLpNorm 1 t₀ t₁ f := by
  have hα : 0 < α := (Nat.cast_pos.mpr (zero_lt_one.trans_le hm1)).trans_le hmα
  exact bochnerSobolevNorm_one_rlFractionalIntegral_le hα hmα ht hf

/-- **Theorem 8 — Membership in $W_{RL}^{\gamma, 1}(t_0, t_1; X)$**
(`\label{consobfrac}`, lines 540–546):
For $\alpha \ge 1$, $\gamma \in (0, \alpha]$, and $f \in L^1(t_0, t_1; X)$,
$J_{t_0, \cdot}^\alpha f \in W_{RL}^{\gamma, 1}(t_0, t_1; X)$. -/
theorem memRLFractionalSobolev_rlFractionalIntegral {α γ t₀ t₁ : ℝ}
    (hα : 1 ≤ α) (hγ0 : 0 < γ) (hγα : γ ≤ α) {f : ℝ → X}
    (hf : MemBochnerLp 1 t₀ t₁ f) :
    MemRLFractionalSobolev γ t₀ t₁ (rlFractionalIntegral α t₀ f) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have hm : ((leastIntGt γ - 1 : ℕ) : ℝ) ≤ α :=
    (leastIntGt_sub_one_le hγ0.le).trans hγα
  refine ⟨memBochnerSobolev_one_rlFractionalIntegral hα0 hm hf, ?_⟩
  refine ⟨if γ = α then f else rlFractionalIntegral (α - γ) t₀ f,
    hasRLFractionalDeriv_rlFractionalIntegral hγ0 hγα hf, ?_⟩
  split_ifs with h
  · exact hf
  · exact memBochnerLp_one_rlFractionalIntegral
      (sub_pos.mpr (lt_of_le_of_ne hγα h)) hf

/-- **Theorem 8** (`\label{consobfrac}`, lines 540–546):
For $\alpha \in [1, \infty)$, $\gamma \in (0, \alpha]$, $t_0 \le t_1$, and
$f \in L^1(t_0, t_1; X)$, we have $J_{t_0, \cdot}^\alpha f \in W_{RL}^{\gamma, 1}(t_0, t_1; X)$ and
$$\|J_{t_0, \cdot}^\alpha f\|_{W_{RL}^{\gamma, 1}(t_0, t_1; X)}
  \le \left[\sum_{j=0}^{[\gamma] - 1} \frac{(t_1 - t_0)^{\alpha - j}}{\Gamma(\alpha - j + 1)}
      + \frac{(t_1 - t_0)^{\alpha - \gamma}}{\Gamma(\alpha - \gamma + 1)}\right]
      \|f\|_{L^1(t_0, t_1; X)}.$$ -/
theorem consobfrac {α γ t₀ t₁ : ℝ}
    (hα : 1 ≤ α) (hγ0 : 0 < γ) (hγα : γ ≤ α) (ht : t₀ ≤ t₁) {f : ℝ → X}
    (hf : MemBochnerLp 1 t₀ t₁ f) :
    MemRLFractionalSobolev γ t₀ t₁ (rlFractionalIntegral α t₀ f) ∧
      rlFractionalSobolevNorm γ t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
        ((∑ j ∈ Finset.range (leastIntGt γ),
            (t₁ - t₀) ^ (α - j) / Real.Gamma (α - j + 1)) +
          (t₁ - t₀) ^ (α - γ) / Real.Gamma (α - γ + 1)) *
        bochnerLpNorm 1 t₀ t₁ f := by
  refine ⟨memRLFractionalSobolev_rlFractionalIntegral hα hγ0 hγα hf, ?_⟩
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have hm : ((leastIntGt γ - 1 : ℕ) : ℝ) ≤ α :=
    (leastIntGt_sub_one_le hγ0.le).trans hγα
  have hrange : leastIntGt γ - 1 + 1 = leastIntGt γ :=
    Nat.sub_add_cancel (one_le_leastIntGt γ)
  have hsob := bochnerSobolevNorm_one_rlFractionalIntegral_le hα0 hm ht hf
  rw [hrange] at hsob
  have hderiv := bochnerLpNorm_one_rlFractionalDeriv_rlFractionalIntegral_le hγ0 hγα ht hf
  rw [rlFractionalSobolevNorm_def, add_mul]
  exact add_le_add hsob hderiv

end Theorem8

/-! ## Section 2: Subsection 3.3 — Theorem 9 -/

section Theorem9

variable [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
/-- Every $f \in L^\infty(t_0, t_1; X)$ belongs to $L^p(t_0, t_1; X)$ for any
$p \in [0, \infty]$. -/
theorem MemBochnerLp.of_top {t₀ t₁ : ℝ} {f : ℝ → X}
    (hf : MemBochnerLp ∞ t₀ t₁ f) (p : ℝ≥0∞) :
    MemBochnerLp p t₀ t₁ f :=
  hf.mono_exponent le_top

/-- For $\alpha > 0$ and $f \in L^\infty(t_0, t_1; X)$, the fractional integral
$J_{t_0, \cdot}^\alpha f$ is continuous on $[t_0, t_1]$ (proof of Theorem 9, line 578). -/
theorem continuousOn_rlFractionalIntegral_of_memBochnerLp_top {α t₀ t₁ : ℝ}
    (hα : 0 < α) {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    ContinuousOn (rlFractionalIntegral α t₀ f) (Icc t₀ t₁) := by
  let p : ℝ := 1 / α + 2
  have hp1 : 1 < p := by
    dsimp [p]
    have : 0 < 1 / α := one_div_pos.mpr hα
    linarith
  have hαp : 1 / p < α := by
    have hp_gt : 1 / α < p := by dsimp [p]; linarith
    have h1 : 1 / p < 1 / (1 / α) := one_div_lt_one_div_of_lt (one_div_pos.mpr hα) hp_gt
    simpa using h1
  exact continuousOn_rlFractionalIntegral hp1 hαp (hf.of_top (ENNReal.ofReal p))

/-- **Estimate `\eqref{novaeq03112}`** (line 581):
For $\alpha > 0$, $t_0 \le t_1$, and $f \in L^\infty(t_0, t_1; X)$,
$$\sup_{s \in [t_0, t_1]} \|J_{t_0, s}^\alpha f(s)\|_X
  \le \frac{(t_1 - t_0)^\alpha}{\Gamma(\alpha + 1)} \|f\|_{L^\infty(t_0, t_1; X)}.$$ -/
theorem cZeroNorm_rlFractionalIntegral_top_le {α t₀ t₁ : ℝ}
    (hα : 0 < α) (ht : t₀ ≤ t₁) {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    cZeroNorm t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
      (t₁ - t₀) ^ α / Real.Gamma (α + 1) * bochnerLpNorm ∞ t₀ t₁ f := by
  refine cZeroNorm_le_of_forall_le ht fun t ht_mem ↦ ?_
  refine (norm_rlFractionalIntegral_le_of_memBochnerLp_top hα ht_mem hf).trans ?_
  have hΓ : 0 ≤ Real.Gamma (α + 1) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hnorm : 0 ≤ bochnerLpNorm ∞ t₀ t₁ f := bochnerLpNorm_nonneg ∞ t₀ t₁ f
  gcongr
  · exact sub_nonneg.mpr ht_mem.1
  · exact ht_mem.2

/-- **Estimate `\eqref{novaeq0311222}`** (lines 586–587):
For $\alpha > 0$, $t \in [t_0, t_1]$, and $f \in L^\infty(t_0, t_1; X)$,
$$\big\|J_{t_0, t}^\alpha f(t) - J_{t_0, t_0}^\alpha f(t_0)\big\|_X
  \le \frac{(t - t_0)^\alpha}{\Gamma(\alpha + 1)} \|f\|_{L^\infty(t_0, t_1; X)}.$$ -/
theorem norm_rlFractionalIntegral_sub_t0_top_le {α t₀ t₁ t : ℝ}
    (hα : 0 < α) (ht : t ∈ Icc t₀ t₁) {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    ‖rlFractionalIntegral α t₀ f t - rlFractionalIntegral α t₀ f t₀‖ ≤
      (t - t₀) ^ α / Real.Gamma (α + 1) * bochnerLpNorm ∞ t₀ t₁ f := by
  rw [rlFractionalIntegral_self, sub_zero]
  exact norm_rlFractionalIntegral_le_of_memBochnerLp_top hα ht hf

omit [NormedSpace ℝ X] in
/-- Upper bound on the increment term $\mathcal{H}$ (`rlRightTermI α w f t`) from line 602:
for $\alpha > 0$, $t_0 \le w \le t \le t_1$, and $f \in L^\infty(t_0, t_1; X)$,
$$\frac{1}{\Gamma(\alpha)} \int_w^t (t - s)^{\alpha - 1} \|f(s)\|_X \, ds
  \le \frac{(t - w)^\alpha}{\Gamma(\alpha + 1)} \|f\|_{L^\infty(t_0, t_1; X)}.$$ -/
theorem rlRightTermI_le_of_memBochnerLp_top {α t₀ t₁ w t : ℝ}
    (hα : 0 < α) (hw : t₀ ≤ w) (hwt : w ≤ t) (ht : t ≤ t₁)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    rlRightTermI α w f t ≤
      (t - w) ^ α / Real.Gamma (α + 1) * bochnerLpNorm ∞ t₀ t₁ f := by
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hr : -1 < α - 1 := by linarith
  have hsub : Ioo w t ⊆ Icc t₀ t₁ :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc hw ht)
  have hae : ∀ᵐ s ∂volume.restrict (Ioo w t), ‖f s‖ ≤ bochnerLpNorm ∞ t₀ t₁ f :=
    ae_restrict_of_ae_restrict_of_subset hsub (ae_le_lpNorm_exponent_top hf)
  have hint_f : IntegrableOn (fun s ↦ (t - s) ^ (α - 1) * ‖f s‖) (Ioo w t) volume := by
    let p : ℝ := 1 / α + 2
    have hp1 : 1 < p := by
      dsimp [p]; linarith [one_div_pos.mpr hα]
    have hαp : 1 / p < α := by
      have hp_gt : 1 / α < p := by dsimp [p]; linarith
      simpa using one_div_lt_one_div_of_lt (one_div_pos.mpr hα) hp_gt
    exact integrableOn_sub_rpow_mul_norm_Ioo hp1 hαp (hf.of_top (ENNReal.ofReal p)) hw hwt ht
  have hint_c : IntegrableOn (fun s ↦ (t - s) ^ (α - 1) * bochnerLpNorm ∞ t₀ t₁ f)
      (Ioo w t) volume :=
    (integrableOn_Ioo_sub_rpow hr).mul_const (bochnerLpNorm ∞ t₀ t₁ f)
  have hle : ∫ s in Ioo w t, (t - s) ^ (α - 1) * ‖f s‖ ≤
      ∫ s in Ioo w t, (t - s) ^ (α - 1) * bochnerLpNorm ∞ t₀ t₁ f := by
    refine integral_mono_ae hint_f hint_c ?_
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with s hs hs_mem
    exact mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (sub_pos.mpr hs_mem.2).le _)
  rw [rlRightTermI_def]
  calc
    (Real.Gamma α)⁻¹ * ∫ s in Ioo w t, (t - s) ^ (α - 1) * ‖f s‖
      ≤ (Real.Gamma α)⁻¹ * ∫ s in Ioo w t, (t - s) ^ (α - 1) * bochnerLpNorm ∞ t₀ t₁ f :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hΓ.le)
    _ = (Real.Gamma α)⁻¹ * (((t - w) ^ α / α) * bochnerLpNorm ∞ t₀ t₁ f) := by
        rw [integral_mul_const, integral_Ioo_sub_rpow hwt hr, sub_add_cancel]
    _ = (t - w) ^ α / Real.Gamma (α + 1) * bochnerLpNorm ∞ t₀ t₁ f := by
        rw [Real.Gamma_add_one hα.ne']
        ring

omit [NormedSpace ℝ X] in
/-- For $\alpha > 0$ and $t_0 \le w \le t$,
$$\int_{t_0}^w \big((w - s)^{\alpha - 1} - (t - s)^{\alpha - 1}\big) \, ds
  = \frac{(t - w)^\alpha + (w - t_0)^\alpha - (t - t_0)^\alpha}{\alpha}$$
(proof of Theorem 9, lines 608–609). -/
theorem integral_Ioo_sub_rpow_sub_sub_rpow {α t₀ w t : ℝ}
    (hα : 0 < α) (hw : t₀ ≤ w) (hwt : w ≤ t) :
    ∫ s in Ioo t₀ w, ((w - s) ^ (α - 1) - (t - s) ^ (α - 1)) =
      ((t - w) ^ α + (w - t₀) ^ α - (t - t₀) ^ α) / α := by
  have hr : -1 < α - 1 := by linarith
  have hint_w : IntegrableOn (fun s ↦ (w - s) ^ (α - 1)) (Ioo t₀ w) volume :=
    integrableOn_Ioo_sub_rpow hr
  have hint_t_all : IntegrableOn (fun s ↦ (t - s) ^ (α - 1)) (Ioo t₀ t) volume :=
    integrableOn_Ioo_sub_rpow hr
  have hint_t : IntegrableOn (fun s ↦ (t - s) ^ (α - 1)) (Ioo t₀ w) volume :=
    hint_t_all.mono_set (Ioo_subset_Ioo_right hwt)
  have hsplit := setIntegral_Ioo_split hw hwt hint_t_all
  rw [integral_Ioo_sub_rpow (hw.trans hwt) hr, integral_Ioo_sub_rpow hwt hr,
    sub_add_cancel] at hsplit
  have hint_tw : ∫ s in Ioo t₀ w, (t - s) ^ (α - 1) =
      (t - t₀) ^ α / α - (t - w) ^ α / α := by
    linarith
  rw [integral_sub hint_w hint_t, integral_Ioo_sub_rpow hw hr, sub_add_cancel, hint_tw]
  ring

omit [NormedSpace ℝ X] in
/-- Upper bound on the increment term $\mathcal{I}$ (`rlRightTermH α t₀ w f t`) from lines 608–609:
for $\alpha \in (0, 1]$, $t_0 \le w \le t \le t_1$, and $f \in L^\infty(t_0, t_1; X)$,
$$\frac{1}{\Gamma(\alpha)} \int_{t_0}^w
    \big|(w - s)^{\alpha - 1} - (t - s)^{\alpha - 1}\big| \|f(s)\|_X \, ds
  \le \frac{(t - w)^\alpha + (w - t_0)^\alpha - (t - t_0)^\alpha}{\Gamma(\alpha + 1)}
      \|f\|_{L^\infty(t_0, t_1; X)}.$$ -/
theorem rlRightTermH_le_of_memBochnerLp_top {α t₀ t₁ w t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hw : t₀ ≤ w) (hwt : w ≤ t) (ht : t ≤ t₁)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    rlRightTermH α t₀ w f t ≤
      ((t - w) ^ α + (w - t₀) ^ α - (t - t₀) ^ α) / Real.Gamma (α + 1) *
        bochnerLpNorm ∞ t₀ t₁ f := by
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hr : -1 < α - 1 := by linarith
  have hsub : Ioo t₀ w ⊆ Icc t₀ t₁ :=
    Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (hwt.trans ht))
  have hae : ∀ᵐ s ∂volume.restrict (Ioo t₀ w), ‖f s‖ ≤ bochnerLpNorm ∞ t₀ t₁ f :=
    ae_restrict_of_ae_restrict_of_subset hsub (ae_le_lpNorm_exponent_top hf)
  have hint_w : IntegrableOn (fun s ↦ (w - s) ^ (α - 1)) (Ioo t₀ w) volume :=
    integrableOn_Ioo_sub_rpow hr
  have hint_t : IntegrableOn (fun s ↦ (t - s) ^ (α - 1)) (Ioo t₀ w) volume :=
    (integrableOn_Ioo_sub_rpow hr).mono_set (Ioo_subset_Ioo_right hwt)
  have hint_c : IntegrableOn
      (fun s ↦ ((w - s) ^ (α - 1) - (t - s) ^ (α - 1)) * bochnerLpNorm ∞ t₀ t₁ f)
      (Ioo t₀ w) volume :=
    (hint_w.sub hint_t).mul_const (bochnerLpNorm ∞ t₀ t₁ f)
  have hint_f : IntegrableOn
      (fun s ↦ |(w - s) ^ (α - 1) - (t - s) ^ (α - 1)| * ‖f s‖)
      (Ioo t₀ w) volume := by
    let p : ℝ := 1 / α + 2
    have hp1 : 1 < p := by dsimp [p]; linarith [one_div_pos.mpr hα0]
    have hαp : 1 / p < α := by
      have hp_gt : 1 / α < p := by dsimp [p]; linarith
      simpa using one_div_lt_one_div_of_lt (one_div_pos.mpr hα0) hp_gt
    have hint_dom : IntegrableOn (fun s ↦ (w - s) ^ (α - 1) * ‖f s‖) (Ioo t₀ w) volume :=
      integrableOn_sub_rpow_mul_norm_Ioo hp1 hαp (hf.of_top (ENNReal.ofReal p))
        le_rfl hw (hwt.trans ht)
    have hm1 : Measurable fun s : ℝ ↦ |(w - s) ^ (α - 1) - (t - s) ^ (α - 1)| :=
      (((measurable_const.sub measurable_id).pow_const (α - 1)).sub
        ((measurable_const.sub measurable_id).pow_const (α - 1))).norm
    have hfm : AEStronglyMeasurable f (volume.restrict (Ioo t₀ w)) :=
      hf.aestronglyMeasurable.mono_set hsub
    refine hint_dom.mono' (hm1.aestronglyMeasurable.mul hfm.norm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    exact abs_sub_rpow_mul_norm_le_of_le_one hα1 hs.2 hwt f
  have hle : ∫ s in Ioo t₀ w, |(w - s) ^ (α - 1) - (t - s) ^ (α - 1)| * ‖f s‖ ≤
      ∫ s in Ioo t₀ w, ((w - s) ^ (α - 1) - (t - s) ^ (α - 1)) * bochnerLpNorm ∞ t₀ t₁ f := by
    refine integral_mono_ae hint_f hint_c ?_
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with s hs hs_mem
    have hws : 0 < w - s := sub_pos.mpr hs_mem.2
    have hle_pow : (t - s) ^ (α - 1) ≤ (w - s) ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hws (sub_le_sub_right hwt s) (sub_nonpos.mpr hα1)
    rw [abs_of_nonneg (sub_nonneg.mpr hle_pow)]
    exact mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hle_pow)
  rw [rlRightTermH_def]
  calc
    (Real.Gamma α)⁻¹ * ∫ s in Ioo t₀ w, |(w - s) ^ (α - 1) - (t - s) ^ (α - 1)| * ‖f s‖
      ≤ (Real.Gamma α)⁻¹ *
          ∫ s in Ioo t₀ w, ((w - s) ^ (α - 1) - (t - s) ^ (α - 1)) * bochnerLpNorm ∞ t₀ t₁ f :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hΓ.le)
    _ = (Real.Gamma α)⁻¹ *
          ((((t - w) ^ α + (w - t₀) ^ α - (t - t₀) ^ α) / α) * bochnerLpNorm ∞ t₀ t₁ f) := by
        rw [integral_mul_const, integral_Ioo_sub_rpow_sub_sub_rpow hα0 hw hwt]
    _ = ((t - w) ^ α + (w - t₀) ^ α - (t - t₀) ^ α) / Real.Gamma (α + 1) *
          bochnerLpNorm ∞ t₀ t₁ f := by
        rw [Real.Gamma_add_one hα0.ne']
        ring

/-- **Estimate `\eqref{novaeq0312121}`** (lines 616–617):
For $\alpha \in (0, 1)$, $t_0 \le w \le t \le t_1$, and $f \in L^\infty(t_0, t_1; X)$,
$$\big\|J_{t_0, t}^\alpha f(t) - J_{t_0, w}^\alpha f(w)\big\|_X
  \le \left[\frac{2(t - w)^\alpha + (w - t_0)^\alpha - (t - t_0)^\alpha}{\Gamma(\alpha + 1)}\right]
      \|f\|_{L^\infty(t_0, t_1; X)}.$$ -/
theorem norm_rlFractionalIntegral_sub_le_novaeq0312121 {α t₀ t₁ w t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hw : t₀ ≤ w) (hwt : w ≤ t) (ht : t ≤ t₁)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    ‖rlFractionalIntegral α t₀ f t - rlFractionalIntegral α t₀ f w‖ ≤
      (2 * (t - w) ^ α + (w - t₀) ^ α - (t - t₀) ^ α) / Real.Gamma (α + 1) *
        bochnerLpNorm ∞ t₀ t₁ f := by
  let p : ℝ := 1 / α + 2
  have hp1 : 1 < p := by dsimp [p]; linarith [one_div_pos.mpr hα0]
  have hαp : 1 / p < α := by
    have hp_gt : 1 / α < p := by dsimp [p]; linarith
    simpa using one_div_lt_one_div_of_lt (one_div_pos.mpr hα0) hp_gt
  have h00 := norm_rlFractionalIntegral_sub_le_cont00 hp1 hαp
    (hf.of_top (ENNReal.ofReal p)) hw hwt ht
  have hH := rlRightTermH_le_of_memBochnerLp_top hα0 hα1.le hw hwt ht hf
  have hI := rlRightTermI_le_of_memBochnerLp_top hα0 hw hwt ht hf
  refine h00.trans ((add_le_add hH hI).trans_eq ?_)
  ring

/-- **Estimate `\eqref{novaeq031}`** (lines 622–623) with explicit constant
$M = 2 / \Gamma(\alpha + 1) > 0$:
for $\alpha > 0$ and $t_0 \le w \le t$,
$$\frac{2(t - w)^\alpha + (w - t_0)^\alpha - (t - t_0)^\alpha}{\Gamma(\alpha + 1)}
  \le \frac{2}{\Gamma(\alpha + 1)} (t - w)^\alpha.$$ -/
theorem novaeq031_bound {α t₀ w t : ℝ} (hα : 0 < α) (hw : t₀ ≤ w) (hwt : w ≤ t) :
    (2 * (t - w) ^ α + (w - t₀) ^ α - (t - t₀) ^ α) / Real.Gamma (α + 1) ≤
      2 / Real.Gamma (α + 1) * (t - w) ^ α := by
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hpow : (w - t₀) ^ α ≤ (t - t₀) ^ α :=
    Real.rpow_le_rpow (sub_nonneg.mpr hw) (sub_le_sub_right hwt t₀) hα.le
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) hΓ.le

/-- Ordered two-point Hölder increment bound on $[t_0, t_1]$ combining `\eqref{novaeq0312121}` and
`\eqref{novaeq031}` (lines 616–623): for $\alpha \in (0, 1)$, $t_0 \le w \le t \le t_1$, and
$f \in L^\infty(t_0, t_1; X)$,
$$\big\|J_{t_0, t}^\alpha f(t) - J_{t_0, w}^\alpha f(w)\big\|_X
  \le \frac{2(t - w)^\alpha}{\Gamma(\alpha + 1)} \|f\|_{L^\infty(t_0, t_1; X)}.$$ -/
theorem norm_rlFractionalIntegral_sub_le_two_div_gamma {α t₀ t₁ w t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hw : t₀ ≤ w) (hwt : w ≤ t) (ht : t ≤ t₁)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    ‖rlFractionalIntegral α t₀ f t - rlFractionalIntegral α t₀ f w‖ ≤
      2 * (t - w) ^ α / Real.Gamma (α + 1) * bochnerLpNorm ∞ t₀ t₁ f := by
  refine (norm_rlFractionalIntegral_sub_le_novaeq0312121 hα0 hα1 hw hwt ht hf).trans ?_
  have h1 := mul_le_mul_of_nonneg_right (novaeq031_bound hα0 hw hwt)
    (bochnerLpNorm_nonneg ∞ t₀ t₁ f)
  simpa [div_mul_eq_mul_div] using h1

/-- Symmetric two-point $\alpha$-Hölder increment bound on $[t_0, t_1]$ for $\alpha \in (0, 1)$
and $f \in L^\infty(t_0, t_1; X)$: for all $t, s \in [t_0, t_1]$,
$$\big\|J_{t_0, t}^\alpha f(t) - J_{t_0, s}^\alpha f(s)\big\|_X
  \le \frac{2}{\Gamma(\alpha + 1)} \|f\|_{L^\infty(t_0, t_1; X)} |t - s|^\alpha.$$ -/
theorem norm_rlFractionalIntegral_sub_le_abs_rpow {α t₀ t₁ t s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : t ∈ Icc t₀ t₁) (hs : s ∈ Icc t₀ t₁)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    ‖rlFractionalIntegral α t₀ f t - rlFractionalIntegral α t₀ f s‖ ≤
      (2 / Real.Gamma (α + 1) * bochnerLpNorm ∞ t₀ t₁ f) * |t - s| ^ α := by
  rcases le_total s t with hst | hts
  · have h := norm_rlFractionalIntegral_sub_le_two_div_gamma hα0 hα1 hs.1 hst ht.2 hf
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    refine h.trans_eq ?_
    ring
  · have h := norm_rlFractionalIntegral_sub_le_two_div_gamma hα0 hα1 ht.1 hts hs.2 hf
    rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    refine h.trans_eq ?_
    ring

/-- For $q \in (0, \alpha]$ and $t, s \in [t_0, t_1]$,
$|t - s|^\alpha \le (t_1 - t_0)^{\alpha - q} |t - s|^q$. -/
theorem abs_sub_rpow_le_rpow_mul_abs_sub_rpow {α q t₀ t₁ t s : ℝ}
    (hq0 : 0 < q) (hqα : q ≤ α) (ht : t ∈ Icc t₀ t₁) (hs : s ∈ Icc t₀ t₁) :
    |t - s| ^ α ≤ (t₁ - t₀) ^ (α - q) * |t - s| ^ q := by
  have hα0 : 0 < α := hq0.trans_le hqα
  by_cases hts : t = s
  · subst hts
    simp [Real.zero_rpow hα0.ne', Real.zero_rpow hq0.ne']
  · have hpos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hts)
    have hle : |t - s| ≤ t₁ - t₀ := by
      rw [abs_sub_le_iff]
      exact ⟨by linarith [ht.1, ht.2, hs.1, hs.2], by linarith [ht.1, ht.2, hs.1, hs.2]⟩
    have hsplit : α = (α - q) + q := by ring
    conv_lhs => rw [hsplit, Real.rpow_add hpos]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hpos.le hle (sub_nonneg.mpr hqα))
      (Real.rpow_nonneg hpos.le q)

/-- Symmetric two-point $q$-Hölder increment bound on $[t_0, t_1]$ for $\alpha \in (0, 1)$,
$q \in (0, \alpha]$, and $f \in L^\infty(t_0, t_1; X)$. -/
theorem norm_rlFractionalIntegral_sub_le_abs_rpow_of_le {α q t₀ t₁ t s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q) (hqα : q ≤ α)
    (ht : t ∈ Icc t₀ t₁) (hs : s ∈ Icc t₀ t₁)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    ‖rlFractionalIntegral α t₀ f t - rlFractionalIntegral α t₀ f s‖ ≤
      (2 * (t₁ - t₀) ^ (α - q) / Real.Gamma (α + 1) * bochnerLpNorm ∞ t₀ t₁ f) *
        |t - s| ^ q := by
  have hΓ : 0 ≤ Real.Gamma (α + 1) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hnorm : 0 ≤ bochnerLpNorm ∞ t₀ t₁ f := bochnerLpNorm_nonneg ∞ t₀ t₁ f
  refine (norm_rlFractionalIntegral_sub_le_abs_rpow hα0 hα1 ht hs hf).trans ?_
  have hpow := abs_sub_rpow_le_rpow_mul_abs_sub_rpow hq0 hqα ht hs
  calc
    (2 / Real.Gamma (α + 1) * bochnerLpNorm ∞ t₀ t₁ f) * |t - s| ^ α
      ≤ (2 / Real.Gamma (α + 1) * bochnerLpNorm ∞ t₀ t₁ f) *
          ((t₁ - t₀) ^ (α - q) * |t - s| ^ q) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (2 * (t₁ - t₀) ^ (α - q) / Real.Gamma (α + 1) * bochnerLpNorm ∞ t₀ t₁ f) *
          |t - s| ^ q := by
        ring

/-- For $\alpha \in (0, 1)$, $q \in (0, \alpha]$, $t_0 < t_1$, and $f \in L^\infty(t_0, t_1; X)$,
$$[J_{t_0, \cdot}^\alpha f]_{H^{0, q}([t_0, t_1]; X)}
  \le \frac{2 (t_1 - t_0)^{\alpha - q}}{\Gamma(\alpha + 1)} \|f\|_{L^\infty(t_0, t_1; X)}.$$ -/
theorem holderSeminorm_rlFractionalIntegral_top_le_of_le {α q t₀ t₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q) (hqα : q ≤ α) (ht : t₀ < t₁)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    holderSeminorm q t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
      2 * (t₁ - t₀) ^ (α - q) / Real.Gamma (α + 1) * bochnerLpNorm ∞ t₀ t₁ f :=
  holderSeminorm_le_of_forall_le ht fun _ ht_mem _ hs_mem ↦
    norm_rlFractionalIntegral_sub_le_abs_rpow_of_le hα0 hα1 hq0 hqα ht_mem hs_mem hf

/-- For $\alpha \in (0, 1)$, $t_0 < t_1$, and $f \in L^\infty(t_0, t_1; X)$,
$$[J_{t_0, \cdot}^\alpha f]_{H^{0, \alpha}([t_0, t_1]; X)}
  \le \frac{2}{\Gamma(\alpha + 1)} \|f\|_{L^\infty(t_0, t_1; X)}.$$ -/
theorem holderSeminorm_rlFractionalIntegral_top_le {α t₀ t₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : t₀ < t₁)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    holderSeminorm α t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
      2 / Real.Gamma (α + 1) * bochnerLpNorm ∞ t₀ t₁ f :=
  holderSeminorm_le_of_forall_le ht fun _ ht_mem _ hs_mem ↦
    norm_rlFractionalIntegral_sub_le_abs_rpow hα0 hα1 ht_mem hs_mem hf

/-- For $\alpha \in (0, 1)$, $q \in (0, \alpha]$, and $f \in L^\infty(t_0, t_1; X)$,
$J_{t_0, \cdot}^\alpha f \in H^{0, q}([t_0, t_1]; X)$. -/
theorem memHolderSpace_zero_rlFractionalIntegral_top_of_le {α q t₀ t₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q) (hqα : q ≤ α)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    MemHolderSpace 0 q t₀ t₁ (rlFractionalIntegral α t₀ f) := by
  rw [memHolderSpace_zero_iff]
  refine ⟨continuousOn_rlFractionalIntegral_of_memBochnerLp_top hα0 hf, ?_⟩
  let M : ℝ := 2 * |t₁ - t₀| ^ (α - q) / Real.Gamma (α + 1) * bochnerLpNorm ∞ t₀ t₁ f + 1
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hnorm : 0 ≤ bochnerLpNorm ∞ t₀ t₁ f := bochnerLpNorm_nonneg ∞ t₀ t₁ f
  have hM : 0 < M := by
    dsimp [M]
    positivity
  refine ⟨M, hM, fun t ht_mem s hs_mem ↦ ?_⟩
  have hle : t₀ ≤ t₁ := ht_mem.1.trans ht_mem.2
  have habs : |t₁ - t₀| = t₁ - t₀ := abs_of_nonneg (sub_nonneg.mpr hle)
  refine (norm_rlFractionalIntegral_sub_le_abs_rpow_of_le hα0 hα1 hq0 hqα ht_mem hs_mem hf).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) q)
  dsimp [M]
  rw [habs]
  linarith

/-- For $\alpha \in (0, 1)$ and $f \in L^\infty(t_0, t_1; X)$,
$J_{t_0, \cdot}^\alpha f \in H^{0, \alpha}([t_0, t_1]; X)$ (Theorem 9, line 574). -/
theorem memHolderSpace_zero_rlFractionalIntegral_top {α t₀ t₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    MemHolderSpace 0 α t₀ t₁ (rlFractionalIntegral α t₀ f) :=
  memHolderSpace_zero_rlFractionalIntegral_top_of_le hα0 hα1 hα0 le_rfl hf

/-- Explicit $H^{0, q}([t_0, t_1]; X)$ norm bound on $J_{t_0, \cdot}^\alpha f$ for
$\alpha \in (0, 1)$, $q \in (0, \alpha]$, $t_0 < t_1$, and $f \in L^\infty(t_0, t_1; X)$. -/
theorem holderNorm_zero_rlFractionalIntegral_top_le_of_le {α q t₀ t₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq0 : 0 < q) (hqα : q ≤ α) (ht : t₀ < t₁)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    holderNorm 0 q t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
      ((t₁ - t₀) ^ α + 2 * (t₁ - t₀) ^ (α - q)) / Real.Gamma (α + 1) *
        bochnerLpNorm ∞ t₀ t₁ f := by
  rw [holderNorm_zero]
  have hc := cZeroNorm_rlFractionalIntegral_top_le hα0 ht.le hf
  have hh := holderSeminorm_rlFractionalIntegral_top_le_of_le hα0 hα1 hq0 hqα ht hf
  refine (add_le_add hc hh).trans_eq ?_
  ring

/-- Explicit $H^{0, \alpha}([t_0, t_1]; X)$ norm bound on $J_{t_0, \cdot}^\alpha f$ (line 628):
for $\alpha \in (0, 1)$, $t_0 < t_1$, and $f \in L^\infty(t_0, t_1; X)$,
$$\|J_{t_0, \cdot}^\alpha f\|_{H^{0, \alpha}([t_0, t_1]; X)}
  \le \frac{(t_1 - t_0)^\alpha + 2}{\Gamma(\alpha + 1)} \|f\|_{L^\infty(t_0, t_1; X)}.$$ -/
theorem holderNorm_zero_rlFractionalIntegral_top_le {α t₀ t₁ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : t₀ < t₁)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    holderNorm 0 α t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
      ((t₁ - t₀) ^ α + 2) / Real.Gamma (α + 1) * bochnerLpNorm ∞ t₀ t₁ f := by
  rw [holderNorm_zero]
  have hc := cZeroNorm_rlFractionalIntegral_top_le hα0 ht.le hf
  have hh := holderSeminorm_rlFractionalIntegral_top_le hα0 hα1 ht hf
  refine (add_le_add hc hh).trans_eq ?_
  ring

/-- For $\alpha > 0$, $r > \alpha$, $t_0 < t_1$, and any nonzero $v \in X$, the fractional integral
of the constant function $s \mapsto v$, namely
$J_{t_0, t}^\alpha (s \mapsto v)(t) = \frac{(t - t_0)^\alpha}{\Gamma(\alpha + 1)} v$, does not
belong to $H^{0, r}([t_0, t_1]; X)$ (proof of Theorem 9, line 632). -/
theorem not_memHolderSpace_zero_rlFractionalIntegral_const [CompleteSpace X]
    {α r t₀ t₁ : ℝ} (hα : 0 < α) (hαr : α < r) (ht : t₀ < t₁) {v : X} (hv : v ≠ 0) :
    ¬ MemHolderSpace 0 r t₀ t₁ (rlFractionalIntegral α t₀ (fun _ ↦ v)) := by
  rw [memHolderSpace_zero_iff]
  rintro ⟨_, M, _, hM_bound⟩
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h_le : ∀ᶠ t in 𝓝[>] t₀, ‖v‖ / Real.Gamma (α + 1) ≤ M * (t - t₀) ^ (r - α) := by
    filter_upwards [Ioc_mem_nhdsGT ht] with t ht_mem
    have ht_icc : t ∈ Icc t₀ t₁ := Ioc_subset_Icc_self ht_mem
    have ht₀_icc : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.mpr ht.le
    have h1 := hM_bound t ht_icc t₀ ht₀_icc
    rw [rlFractionalIntegral_self, sub_zero, rlFractionalIntegral_const hα ht_icc.1 v,
      norm_smul] at h1
    have hdt : 0 < t - t₀ := sub_pos.mpr ht_mem.1
    have hpow_pos : 0 < (t - t₀) ^ α := Real.rpow_pos_of_pos hdt α
    rw [Real.norm_of_nonneg (div_nonneg hpow_pos.le hΓ.le),
      abs_of_pos hdt] at h1
    have hsplit : (t - t₀) ^ r = (t - t₀) ^ α * (t - t₀) ^ (r - α) := by
      rw [← Real.rpow_add hdt]
      ring_nf
    rw [hsplit] at h1
    have h2 : (t - t₀) ^ α * (‖v‖ / Real.Gamma (α + 1)) ≤
        (t - t₀) ^ α * (M * (t - t₀) ^ (r - α)) := by
      calc (t - t₀) ^ α * (‖v‖ / Real.Gamma (α + 1))
          = (t - t₀) ^ α / Real.Gamma (α + 1) * ‖v‖ := by ring
        _ ≤ M * ((t - t₀) ^ α * (t - t₀) ^ (r - α)) := h1
        _ = (t - t₀) ^ α * (M * (t - t₀) ^ (r - α)) := by ring
    exact le_of_mul_le_mul_left h2 hpow_pos
  have hrα : 0 < r - α := sub_pos.mpr hαr
  have hlim : Tendsto (fun t : ℝ ↦ M * (t - t₀) ^ (r - α)) (𝓝[>] t₀) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ M * (t - t₀) ^ (r - α)) t₀ :=
      continuousAt_const.mul
        (((continuousAt_id (x := t₀)).sub continuousAt_const).rpow_const (Or.inr hrα.le))
    have h0 : M * (t₀ - t₀) ^ (r - α) = 0 := by
      simp [Real.zero_rpow hrα.ne']
    exact (h0 ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
  have hle0 : ‖v‖ / Real.Gamma (α + 1) ≤ 0 :=
    ge_of_tendsto hlim h_le
  exact not_lt_of_ge hle0 (div_pos hv_pos hΓ)

/-- **Theorem 9 — Non-inclusion for $r \in (\alpha, 1)$** (`\label{infcase1}`, lines 574, 632):
For $\alpha \in (0, 1)$, $r \in (\alpha, 1)$, $t_0 < t_1$, and nontrivial $X$,
$J_{t_0, t}^\alpha(L^\infty(t_0, t_1; X)) \not\subset H^{0, r}([t_0, t_1]; X)$. -/
theorem infcase1_not_subset [CompleteSpace X] [Nontrivial X]
    {α r t₀ t₁ : ℝ} (hα0 : 0 < α) (hαr : α < r) (ht : t₀ < t₁) :
    ∃ f : ℝ → X, MemBochnerLp ∞ t₀ t₁ f ∧
      ¬ MemHolderSpace 0 r t₀ t₁ (rlFractionalIntegral α t₀ f) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  exact ⟨fun _ ↦ v, memLp_top_const v,
    not_memHolderSpace_zero_rlFractionalIntegral_const hα0 hαr ht hv⟩

/-- **Theorem 9** (`\label{infcase1}`, lines 573–576):
If $\alpha \in (0, 1)$ and $t_0 < t_1$, then
$J_{t_0, t}^\alpha : L^\infty(t_0, t_1; X) \to H^{0, \alpha}([t_0, t_1]; X)$ is a bounded linear
operator, and for every $r \in (\alpha, 1)$ (when $X$ is nontrivial),
$J_{t_0, t}^\alpha(L^\infty(t_0, t_1; X)) \not\subset H^{0, r}([t_0, t_1]; X)$. -/
theorem infcase1 [CompleteSpace X] [Nontrivial X]
    {α t₀ t₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : t₀ < t₁) :
    (∃ N > 0, ∀ f : ℝ → X, MemBochnerLp ∞ t₀ t₁ f →
      MemHolderSpace 0 α t₀ t₁ (rlFractionalIntegral α t₀ f) ∧
        holderNorm 0 α t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
          N * bochnerLpNorm ∞ t₀ t₁ f) ∧
    (∀ r ∈ Ioo α 1, ∃ f : ℝ → X, MemBochnerLp ∞ t₀ t₁ f ∧
      ¬ MemHolderSpace 0 r t₀ t₁ (rlFractionalIntegral α t₀ f)) := by
  refine ⟨⟨((t₁ - t₀) ^ α + 2) / Real.Gamma (α + 1), ?_, fun f hf ↦
    ⟨memHolderSpace_zero_rlFractionalIntegral_top hα0 hα1 hf,
      holderNorm_zero_rlFractionalIntegral_top_le hα0 hα1 ht hf⟩⟩,
    fun r hr ↦ infcase1_not_subset hα0 hr.1 ht⟩
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hpow : 0 < (t₁ - t₀) ^ α := Real.rpow_pos_of_pos (sub_pos.mpr ht) α
  positivity

end Theorem9

/-! ## Section 3: Subsection 3.3 — Theorem 10 -/

section Theorem10

variable [NormedSpace ℝ X] [CompleteSpace X]

/-- Fundamental Theorem of Calculus on $[t_0, t_1]$ for
$J_{t_0, t}^1 g(t) = \int_{t_0}^t g(s) \, ds$ when $g$ is continuous on $[t_0, t_1]$: at every
$t \in [t_0, t_1]$, $J_{t_0, \cdot}^1 g$ has derivative $g(t)$ within $[t_0, t_1]$. -/
theorem hasDerivWithinAt_rlFractionalIntegral_one_of_continuousOn {t₀ t₁ t : ℝ}
    {g : ℝ → X} (hg : ContinuousOn g (Icc t₀ t₁)) (ht : t ∈ Icc t₀ t₁) :
    HasDerivWithinAt (rlFractionalIntegral 1 t₀ g) (g t) (Icc t₀ t₁) t := by
  have : Fact (t ∈ Icc t₀ t₁) := ⟨ht⟩
  have hg_int : IntervalIntegrable g volume t₀ t :=
    (hg.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hmeas : StronglyMeasurableAtFilter g (𝓝[Icc t₀ t₁] t) volume :=
    hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  have hftc : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, g s) (g t) (Icc t₀ t₁) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hg_int hmeas (hg t ht)
  exact hftc.congr (fun u hu ↦ rlFractionalIntegral_one_eq_intervalIntegral g hu.1)
    (rlFractionalIntegral_one_eq_intervalIntegral g ht.1)

/-- For $\beta > 1$ and $f \in L^\infty(t_0, t_1; X)$, $J_{t_0, \cdot}^\beta f$ has derivative
$J_{t_0, \cdot}^{\beta - 1} f(t)$ within $[t_0, t_1]$ at every $t \in [t_0, t_1]$. -/
theorem hasDerivWithinAt_rlFractionalIntegral_of_one_lt_top {β t₀ t₁ t : ℝ}
    (hβ : 1 < β) {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) (ht : t ∈ Icc t₀ t₁) :
    HasDerivWithinAt (rlFractionalIntegral β t₀ f)
      (rlFractionalIntegral (β - 1) t₀ f t) (Icc t₀ t₁) t := by
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hg_cont : ContinuousOn (rlFractionalIntegral (β - 1) t₀ f) (Icc t₀ t₁) :=
    continuousOn_rlFractionalIntegral_of_memBochnerLp_top hβ1 hf
  have hderiv := hasDerivWithinAt_rlFractionalIntegral_one_of_continuousOn hg_cont ht
  have hf1 : MemBochnerLp 1 t₀ t₁ f := hf.of_top 1
  have heq : ∀ u ∈ Icc t₀ t₁,
      rlFractionalIntegral β t₀ f u =
        rlFractionalIntegral 1 t₀ (rlFractionalIntegral (β - 1) t₀ f) u := by
    intro u hu
    have hcomp := rlFractionalIntegral_comp_apply_of_one_le zero_lt_one hβ1
      (by linarith) hu.2 hf1
    simpa [add_sub_cancel] using hcomp.symm
  exact hderiv.congr heq (heq t ht)

/-- For $\beta > 1$ and $f \in L^\infty(t_0, t_1; X)$, $J_{t_0, \cdot}^\beta f$ is differentiable
on $[t_0, t_1]$ and its `derivWithin` on $[t_0, t_1]$ equals $J_{t_0, \cdot}^{\beta - 1} f$
at every point of $[t_0, t_1]$ when $t_0 < t_1$. -/
theorem derivWithin_rlFractionalIntegral_of_one_lt_top {β t₀ t₁ : ℝ}
    (hβ : 1 < β) (ht₀₁ : t₀ < t₁) {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    DifferentiableOn ℝ (rlFractionalIntegral β t₀ f) (Icc t₀ t₁) ∧
      EqOn (derivWithin (rlFractionalIntegral β t₀ f) (Icc t₀ t₁))
        (rlFractionalIntegral (β - 1) t₀ f) (Icc t₀ t₁) := by
  have hud : UniqueDiffOn ℝ (Icc t₀ t₁) := uniqueDiffOn_Icc ht₀₁
  refine ⟨fun t ht ↦ (hasDerivWithinAt_rlFractionalIntegral_of_one_lt_top hβ hf ht)
    |>.differentiableWithinAt, fun t ht ↦ ?_⟩
  exact (hasDerivWithinAt_rlFractionalIntegral_of_one_lt_top hβ hf ht).derivWithin (hud t ht)

/-- For $k \in \mathbb{N}$, $\beta > k$, $t_0 < t_1$, and $f \in L^\infty(t_0, t_1; X)$,
$J_{t_0, \cdot}^\beta f$ belongs to $C^k([t_0, t_1]; X)$ and for every $j \le k$ and
$t \in [t_0, t_1]$,
$$\mathrm{iteratedDerivWithin}\ j\ (J_{t_0, \cdot}^\beta f)\ [t_0, t_1]\ t
  = J_{t_0, t}^{\beta - j} f(t).$$ -/
theorem contDiffOn_and_iteratedDerivWithin_rlFractionalIntegral_top
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ < t₁) {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    ∀ (k : ℕ) {β : ℝ}, (k : ℝ) < β →
      ContDiffOn ℝ k (rlFractionalIntegral β t₀ f) (Icc t₀ t₁) ∧
        ∀ j ≤ k, ∀ t ∈ Icc t₀ t₁,
          iteratedDerivWithin j (rlFractionalIntegral β t₀ f) (Icc t₀ t₁) t =
            rlFractionalIntegral (β - j) t₀ f t
  | 0, β, hβ => by
    simp only [Nat.cast_zero] at hβ
    refine ⟨contDiffOn_zero.mpr (continuousOn_rlFractionalIntegral_of_memBochnerLp_top hβ hf),
      fun j hj t _ ↦ ?_⟩
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    simp
  | k + 1, β, hβ => by
    have hud : UniqueDiffOn ℝ (Icc t₀ t₁) := uniqueDiffOn_Icc ht₀₁
    have hβ1 : 1 < β := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast at hβ
      linarith
    have hβ_sub : (k : ℝ) < β - 1 := by
      push_cast at hβ
      linarith
    obtain ⟨hdiff, hderiv_eq⟩ := derivWithin_rlFractionalIntegral_of_one_lt_top hβ1 ht₀₁ hf
    obtain ⟨hcd_sub, hiter_sub⟩ :=
      contDiffOn_and_iteratedDerivWithin_rlFractionalIntegral_top ht₀₁ hf k hβ_sub
    have hcd : ContDiffOn ℝ (k + 1 : ℕ) (rlFractionalIntegral β t₀ f) (Icc t₀ t₁) := by
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin hud]
      refine ⟨hdiff, by simp, hcd_sub.congr fun t ht ↦ hderiv_eq ht⟩
    refine ⟨hcd, fun j hj t ht ↦ ?_⟩
    cases j with
    | zero =>
      simp
    | succ i =>
      have hi : i ≤ k := Nat.le_of_succ_le_succ hj
      rw [iteratedDerivWithin_succ',
        iteratedDerivWithin_congr hderiv_eq ht,
        hiter_sub i hi t ht]
      congr 1
      push_cast
      ring

/-- For $\alpha \ge 1$ with $\alpha \notin \mathbb{N}$, we have $[\alpha] - 1 < \alpha$. -/
theorem leastIntGt_sub_one_lt_of_not_nat {α : ℝ} (hα : 1 ≤ α)
    (hnot_nat : ∀ n : ℕ, α ≠ (n : ℝ)) :
    ((leastIntGt α - 1 : ℕ) : ℝ) < α :=
  lt_of_le_of_ne (leastIntGt_sub_one_le (zero_le_one.trans hα))
    (hnot_nat (leastIntGt α - 1)).symm

/-- For $\alpha \ge 1$ with $\alpha \notin \mathbb{N}$, the fractional remainder
$\alpha + 1 - [\alpha]$ satisfies $\alpha + 1 - [\alpha] \in (0, 1)$. -/
theorem fract_leastIntGt_mem_Ioo {α : ℝ} (hα : 1 ≤ α)
    (hnot_nat : ∀ n : ℕ, α ≠ (n : ℝ)) :
    0 < α + 1 - (leastIntGt α : ℝ) ∧ α + 1 - (leastIntGt α : ℝ) < 1 := by
  have hlt := leastIntGt_sub_one_lt_of_not_nat hα hnot_nat
  have hcast : ((leastIntGt α - 1 : ℕ) : ℝ) = (leastIntGt α : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (one_le_leastIntGt α)
  rw [hcast] at hlt
  have hgt := lt_leastIntGt α
  exact ⟨by linarith, by linarith⟩

/-- For $\alpha \ge 1$ with $\alpha \notin \mathbb{N}$, $t_0 < t_1$, and
$f \in L^\infty(t_0, t_1; X)$, $J_{t_0, \cdot}^\alpha f \in C^{[\alpha] - 1}([t_0, t_1]; X)$
(Theorem 10(i), line 643). -/
theorem contDiffOn_rlFractionalIntegral_top {α t₀ t₁ : ℝ}
    (hα : 1 ≤ α) (hnot_nat : ∀ n : ℕ, α ≠ (n : ℝ)) (ht₀₁ : t₀ < t₁)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    ContDiffOn ℝ (leastIntGt α - 1) (rlFractionalIntegral α t₀ f) (Icc t₀ t₁) :=
  (contDiffOn_and_iteratedDerivWithin_rlFractionalIntegral_top ht₀₁ hf (leastIntGt α - 1)
    (leastIntGt_sub_one_lt_of_not_nat hα hnot_nat)).1

/-- For $\alpha \ge 1$ with $\alpha \notin \mathbb{N}$, $t_0 < t_1$,
$f \in L^\infty(t_0, t_1; X)$, $j \le [\alpha] - 1$, and $t \in [t_0, t_1]$,
$$\mathrm{iteratedDerivWithin}\ j\ (J_{t_0, \cdot}^\alpha f)\ [t_0, t_1]\ t
  = J_{t_0, t}^{\alpha - j} f(t).$$ -/
theorem iteratedDerivWithin_rlFractionalIntegral_top {α t₀ t₁ : ℝ}
    (hα : 1 ≤ α) (hnot_nat : ∀ n : ℕ, α ≠ (n : ℝ)) (ht₀₁ : t₀ < t₁)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) {j : ℕ} (hj : j ≤ leastIntGt α - 1)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    iteratedDerivWithin j (rlFractionalIntegral α t₀ f) (Icc t₀ t₁) t =
      rlFractionalIntegral (α - j) t₀ f t :=
  (contDiffOn_and_iteratedDerivWithin_rlFractionalIntegral_top ht₀₁ hf (leastIntGt α - 1)
    (leastIntGt_sub_one_lt_of_not_nat hα hnot_nat)).2 j hj t ht

/-- At order $j = [\alpha] - 1$, the iterated derivative of $J_{t_0, \cdot}^\alpha f$ on
$[t_0, t_1]$ is $J_{t_0, \cdot}^{\alpha + 1 - [\alpha]} f$. -/
theorem iteratedDerivWithin_top_order_rlFractionalIntegral_top {α t₀ t₁ : ℝ}
    (hα : 1 ≤ α) (hnot_nat : ∀ n : ℕ, α ≠ (n : ℝ)) (ht₀₁ : t₀ < t₁)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    iteratedDerivWithin (leastIntGt α - 1) (rlFractionalIntegral α t₀ f) (Icc t₀ t₁) t =
      rlFractionalIntegral (α + 1 - (leastIntGt α : ℝ)) t₀ f t := by
  rw [iteratedDerivWithin_rlFractionalIntegral_top hα hnot_nat ht₀₁ hf le_rfl ht]
  have hcast : ((leastIntGt α - 1 : ℕ) : ℝ) = (leastIntGt α : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (one_le_leastIntGt α)
  congr 1
  linarith

/-- $C^{[\alpha] - 1}([t_0, t_1]; X)$ norm bound on $J_{t_0, \cdot}^\alpha f$ for
$\alpha \ge 1$ with $\alpha \notin \mathbb{N}$, $t_0 < t_1$, and $f \in L^\infty(t_0, t_1; X)$. -/
theorem cnNorm_rlFractionalIntegral_top_le {α t₀ t₁ : ℝ}
    (hα : 1 ≤ α) (hnot_nat : ∀ n : ℕ, α ≠ (n : ℝ)) (ht₀₁ : t₀ < t₁)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    cnNorm (leastIntGt α - 1) t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
      (∑ j ∈ Finset.range (leastIntGt α),
        (t₁ - t₀) ^ (α - j) / Real.Gamma (α - j + 1)) * bochnerLpNorm ∞ t₀ t₁ f := by
  have hrange : leastIntGt α - 1 + 1 = leastIntGt α :=
    Nat.sub_add_cancel (one_le_leastIntGt α)
  rw [cnNorm_def, hrange, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  have hj_le : j ≤ leastIntGt α - 1 := Nat.le_sub_one_of_lt hj
  have hαj : 0 < α - (j : ℝ) := by
    have hlt := leastIntGt_sub_one_lt_of_not_nat hα hnot_nat
    have hj_cast : (j : ℝ) ≤ ((leastIntGt α - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hj_le
    linarith
  refine cZeroNorm_le_of_forall_le ht₀₁.le fun t ht_mem ↦ ?_
  rw [iteratedDerivWithin_rlFractionalIntegral_top hα hnot_nat ht₀₁ hf hj_le ht_mem]
  refine (norm_rlFractionalIntegral_le_of_memBochnerLp_top hαj ht_mem hf).trans ?_
  have hΓ : 0 ≤ Real.Gamma (α - j + 1) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hnorm : 0 ≤ bochnerLpNorm ∞ t₀ t₁ f := bochnerLpNorm_nonneg ∞ t₀ t₁ f
  gcongr
  · exact sub_nonneg.mpr ht_mem.1
  · exact ht_mem.2

/-- **Theorem 10(i) — Membership in $H^{[\alpha] - 1, q}([t_0, t_1]; X)$**
(`\label{infcase2}`, lines 643–644):
For $\alpha \ge 1$ with $\alpha \notin \mathbb{N}$, $q \in (0, \alpha + 1 - [\alpha]]$,
$t_0 < t_1$, and $f \in L^\infty(t_0, t_1; X)$,
$J_{t_0, \cdot}^\alpha f \in H^{[\alpha] - 1, q}([t_0, t_1]; X)$. -/
theorem memHolderSpace_rlFractionalIntegral_top {α q t₀ t₁ : ℝ}
    (hα : 1 ≤ α) (hnot_nat : ∀ n : ℕ, α ≠ (n : ℝ))
    (hq0 : 0 < q) (hq : q ≤ α + 1 - (leastIntGt α : ℝ)) (ht₀₁ : t₀ < t₁)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    MemHolderSpace (leastIntGt α - 1) q t₀ t₁ (rlFractionalIntegral α t₀ f) := by
  obtain ⟨hβ0, hβ1⟩ := fract_leastIntGt_mem_Ioo hα hnot_nat
  refine ⟨contDiffOn_rlFractionalIntegral_top hα hnot_nat ht₀₁ hf, ?_⟩
  obtain ⟨_, M, hM, hM_bound⟩ :=
    (memHolderSpace_zero_iff.mp
      (memHolderSpace_zero_rlFractionalIntegral_top_of_le hβ0 hβ1 hq0 hq hf))
  refine ⟨M, hM, fun t ht_mem s hs_mem ↦ ?_⟩
  rw [iteratedDerivWithin_top_order_rlFractionalIntegral_top hα hnot_nat ht₀₁ hf ht_mem,
    iteratedDerivWithin_top_order_rlFractionalIntegral_top hα hnot_nat ht₀₁ hf hs_mem]
  exact hM_bound t ht_mem s hs_mem

/-- **Theorem 10(i) — Explicit $H^{[\alpha] - 1, q}([t_0, t_1]; X)$ norm bound**
(`\label{infcase2}`, lines 643–644):
For $\alpha \ge 1$ with $\alpha \notin \mathbb{N}$, $q \in (0, \alpha + 1 - [\alpha]]$,
$t_0 < t_1$, and $f \in L^\infty(t_0, t_1; X)$,
$$\|J_{t_0, \cdot}^\alpha f\|_{H^{[\alpha] - 1, q}([t_0, t_1]; X)}
  \le \left[\sum_{j=0}^{[\alpha] - 1} \frac{(t_1 - t_0)^{\alpha - j}}{\Gamma(\alpha - j + 1)}
      + \frac{2 (t_1 - t_0)^{\alpha + 1 - [\alpha] - q}}{\Gamma(\alpha + 2 - [\alpha])}\right]
      \|f\|_{L^\infty(t_0, t_1; X)}.$$ -/
theorem holderNorm_rlFractionalIntegral_top_le {α q t₀ t₁ : ℝ}
    (hα : 1 ≤ α) (hnot_nat : ∀ n : ℕ, α ≠ (n : ℝ))
    (hq0 : 0 < q) (hq : q ≤ α + 1 - (leastIntGt α : ℝ)) (ht₀₁ : t₀ < t₁)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    holderNorm (leastIntGt α - 1) q t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
      ((∑ j ∈ Finset.range (leastIntGt α),
          (t₁ - t₀) ^ (α - j) / Real.Gamma (α - j + 1)) +
        2 * (t₁ - t₀) ^ (α + 1 - (leastIntGt α : ℝ) - q) /
          Real.Gamma (α + 1 - (leastIntGt α : ℝ) + 1)) *
        bochnerLpNorm ∞ t₀ t₁ f := by
  obtain ⟨hβ0, hβ1⟩ := fract_leastIntGt_mem_Ioo hα hnot_nat
  rw [holderNorm_def, add_mul]
  refine add_le_add (cnNorm_rlFractionalIntegral_top_le hα hnot_nat ht₀₁ hf) ?_
  refine holderSeminorm_le_of_forall_le ht₀₁ fun t ht_mem s hs_mem ↦ ?_
  rw [iteratedDerivWithin_top_order_rlFractionalIntegral_top hα hnot_nat ht₀₁ hf ht_mem,
    iteratedDerivWithin_top_order_rlFractionalIntegral_top hα hnot_nat ht₀₁ hf hs_mem]
  exact norm_rlFractionalIntegral_sub_le_abs_rpow_of_le hβ0 hβ1 hq0 hq ht_mem hs_mem hf

/-- **Theorem 10(i) — Boundedness in $H^{[\alpha] - 1, q}([t_0, t_1]; X)$**
(`\label{infcase2}`, lines 643–644). -/
theorem infcase2_i_bounded {α q t₀ t₁ : ℝ}
    (hα : 1 ≤ α) (hnot_nat : ∀ n : ℕ, α ≠ (n : ℝ))
    (hq0 : 0 < q) (hq : q ≤ α + 1 - (leastIntGt α : ℝ)) (ht₀₁ : t₀ < t₁) :
    ∃ N > 0, ∀ f : ℝ → X, MemBochnerLp ∞ t₀ t₁ f →
      MemHolderSpace (leastIntGt α - 1) q t₀ t₁ (rlFractionalIntegral α t₀ f) ∧
        holderNorm (leastIntGt α - 1) q t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
          N * bochnerLpNorm ∞ t₀ t₁ f := by
  obtain ⟨hβ0, _⟩ := fract_leastIntGt_mem_Ioo hα hnot_nat
  let N : ℝ := (∑ j ∈ Finset.range (leastIntGt α),
      (t₁ - t₀) ^ (α - j) / Real.Gamma (α - j + 1)) +
    2 * (t₁ - t₀) ^ (α + 1 - (leastIntGt α : ℝ) - q) /
      Real.Gamma (α + 1 - (leastIntGt α : ℝ) + 1)
  have hN_pos : 0 < N := by
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (leastIntGt α),
        (t₁ - t₀) ^ (α - j) / Real.Gamma (α - j + 1) := by
      refine Finset.sum_nonneg fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hj_le : j ≤ leastIntGt α - 1 := Nat.le_sub_one_of_lt hj
      have hαj : 0 < α - (j : ℝ) := by
        have hlt := leastIntGt_sub_one_lt_of_not_nat hα hnot_nat
        have hj_cast : (j : ℝ) ≤ ((leastIntGt α - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hj_le
        linarith
      exact div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht₀₁.le) _)
        (Real.Gamma_pos_of_pos (by linarith)).le
    have hterm_pos : 0 < 2 * (t₁ - t₀) ^ (α + 1 - (leastIntGt α : ℝ) - q) /
        Real.Gamma (α + 1 - (leastIntGt α : ℝ) + 1) :=
      div_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos (sub_pos.mpr ht₀₁) _))
        (Real.Gamma_pos_of_pos (by linarith))
    dsimp [N]
    linarith
  exact ⟨N, hN_pos, fun f hf ↦
    ⟨memHolderSpace_rlFractionalIntegral_top hα hnot_nat hq0 hq ht₀₁ hf,
      holderNorm_rlFractionalIntegral_top_le hα hnot_nat hq0 hq ht₀₁ hf⟩⟩

/-- **Theorem 10(i) — Non-inclusion for $r \in (\alpha + 1 - [\alpha], 1)$**
(`\label{infcase2}`, lines 643–644):
For $\alpha \ge 1$ with $\alpha \notin \mathbb{N}$, $r > \alpha + 1 - [\alpha]$, $t_0 < t_1$, and
nontrivial $X$,
$J_{t_0, t}^\alpha(L^\infty(t_0, t_1; X)) \not\subset H^{[\alpha] - 1, r}([t_0, t_1]; X)$. -/
theorem infcase2_i_not_subset [Nontrivial X] {α r t₀ t₁ : ℝ}
    (hα : 1 ≤ α) (hnot_nat : ∀ n : ℕ, α ≠ (n : ℝ))
    (hr : α + 1 - (leastIntGt α : ℝ) < r) (ht₀₁ : t₀ < t₁) :
    ∃ f : ℝ → X, MemBochnerLp ∞ t₀ t₁ f ∧
      ¬ MemHolderSpace (leastIntGt α - 1) r t₀ t₁ (rlFractionalIntegral α t₀ f) := by
  obtain ⟨hβ0, _⟩ := fract_leastIntGt_mem_Ioo hα hnot_nat
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hf : MemBochnerLp ∞ t₀ t₁ (fun _ : ℝ ↦ v) := memLp_top_const v
  refine ⟨fun _ ↦ v, hf, fun hmem ↦ ?_⟩
  rcases hmem with ⟨_, M, hM, hM_bound⟩
  have hmem0 : MemHolderSpace 0 r t₀ t₁
      (rlFractionalIntegral (α + 1 - (leastIntGt α : ℝ)) t₀ (fun _ ↦ v)) := by
    rw [memHolderSpace_zero_iff]
    refine ⟨continuousOn_rlFractionalIntegral_of_memBochnerLp_top hβ0 hf,
      ⟨M, hM, fun t ht_mem s hs_mem ↦ ?_⟩⟩
    have h := hM_bound t ht_mem s hs_mem
    rwa [iteratedDerivWithin_top_order_rlFractionalIntegral_top hα hnot_nat ht₀₁ hf ht_mem,
      iteratedDerivWithin_top_order_rlFractionalIntegral_top hα hnot_nat ht₀₁ hf hs_mem] at h
  exact not_memHolderSpace_zero_rlFractionalIntegral_const hβ0 hr ht₀₁ hv hmem0

/-- **Theorem 10(i)** (`\label{infcase2}`, lines 643–644):
If $\alpha \ge 1$ with $\alpha \notin \mathbb{N}$, $q \in (0, \alpha + 1 - [\alpha]]$, and
$t_0 < t_1$, then
$J_{t_0, t}^\alpha : L^\infty(t_0, t_1; X) \to H^{[\alpha] - 1, q}([t_0, t_1]; X)$ is a bounded
linear operator, and for every $r \in (\alpha + 1 - [\alpha], 1)$ (when $X$ is nontrivial),
$J_{t_0, t}^\alpha(L^\infty(t_0, t_1; X)) \not\subset H^{[\alpha] - 1, r}([t_0, t_1]; X)$. -/
theorem infcase2_i [Nontrivial X] {α q t₀ t₁ : ℝ}
    (hα : 1 ≤ α) (hnot_nat : ∀ n : ℕ, α ≠ (n : ℝ))
    (hq0 : 0 < q) (hq : q ≤ α + 1 - (leastIntGt α : ℝ)) (ht₀₁ : t₀ < t₁) :
    (∃ N > 0, ∀ f : ℝ → X, MemBochnerLp ∞ t₀ t₁ f →
      MemHolderSpace (leastIntGt α - 1) q t₀ t₁ (rlFractionalIntegral α t₀ f) ∧
        holderNorm (leastIntGt α - 1) q t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
          N * bochnerLpNorm ∞ t₀ t₁ f) ∧
    (∀ r ∈ Ioo (α + 1 - (leastIntGt α : ℝ)) 1,
      ∃ f : ℝ → X, MemBochnerLp ∞ t₀ t₁ f ∧
        ¬ MemHolderSpace (leastIntGt α - 1) r t₀ t₁ (rlFractionalIntegral α t₀ f)) :=
  ⟨infcase2_i_bounded hα hnot_nat hq0 hq ht₀₁,
    fun _ hr ↦ infcase2_i_not_subset hα hnot_nat hr.1 ht₀₁⟩

omit [CompleteSpace X] in
/-- For $j \le n$ and $f \in L^\infty(t_0, t_1; X)$, the $j$-th link
`rlIteratedChain (n : ℝ) t₀ f j` belongs to $L^\infty(t_0, t_1; X)$. -/
theorem memBochnerLp_top_rlIteratedChain {n j : ℕ} {t₀ t₁ : ℝ}
    (hj : j ≤ n) {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    MemBochnerLp ∞ t₀ t₁ (rlIteratedChain (n : ℝ) t₀ f j) := by
  rw [rlIteratedChain_def]
  split_ifs with h
  · exact hf
  · have hlt : (j : ℝ) < (n : ℝ) := lt_of_le_of_ne (Nat.cast_le.mpr hj) h
    exact memBochnerLp_rlFractionalIntegral_top (sub_pos.mpr hlt) hf

omit [CompleteSpace X] in
/-- For $j \le n$, $t_0 \le t_1$, and $f \in L^\infty(t_0, t_1; X)$,
$$\|\mathrm{rlIteratedChain}\ n\ t_0\ f\ j\|_{L^\infty(t_0, t_1; X)}
  \le \frac{(t_1 - t_0)^{n - j}}{\Gamma(n - j + 1)} \|f\|_{L^\infty(t_0, t_1; X)}.$$ -/
theorem bochnerLpNorm_top_rlIteratedChain_le {n j : ℕ} {t₀ t₁ : ℝ}
    (hj : j ≤ n) (ht : t₀ ≤ t₁) {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    bochnerLpNorm ∞ t₀ t₁ (rlIteratedChain (n : ℝ) t₀ f j) ≤
      (t₁ - t₀) ^ ((n : ℝ) - j) / Real.Gamma ((n : ℝ) - j + 1) *
        bochnerLpNorm ∞ t₀ t₁ f := by
  rw [rlIteratedChain_def]
  split_ifs with h
  · rw [h]
    simp [Real.Gamma_one]
  · have hlt : (j : ℝ) < (n : ℝ) := lt_of_le_of_ne (Nat.cast_le.mpr hj) h
    exact bochnerLpNorm_rlFractionalIntegral_top_le (sub_pos.mpr hlt) ht hf

/-- **Theorem 10(ii)** (`\label{infcase2}`, lines 645–646):
For $n \in \mathbb{N}$ ($1 \le n$), $t_0 \le t_1$, and $f \in L^\infty(t_0, t_1; X)$,
$J_{t_0, \cdot}^n f$ belongs to $W^{n, \infty}(t_0, t_1; X)$ and satisfies
$$\|J_{t_0, \cdot}^n f\|_{W^{n, \infty}(t_0, t_1; X)}
  \le \left(\sum_{j=0}^n \frac{(t_1 - t_0)^{n - j}}{\Gamma(n - j + 1)}\right)
      \|f\|_{L^\infty(t_0, t_1; X)}.$$ -/
theorem infcase2_ii {n : ℕ} {t₀ t₁ : ℝ} (hn : 1 ≤ n) (ht : t₀ ≤ t₁)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    MemBochnerSobolev n ∞ t₀ t₁ (rlFractionalIntegral (n : ℝ) t₀ f) ∧
      bochnerSobolevNorm n ∞ t₀ t₁ (rlFractionalIntegral (n : ℝ) t₀ f) ≤
        (∑ j ∈ Finset.range (n + 1),
          (t₁ - t₀) ^ ((n : ℝ) - j) / Real.Gamma ((n : ℝ) - j + 1)) *
        bochnerLpNorm ∞ t₀ t₁ f := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le hn)
  have hchain : HasWeakIteratedDeriv t₀ t₁ n (rlFractionalIntegral (n : ℝ) t₀ f)
      (rlIteratedChain (n : ℝ) t₀ f) :=
    hasWeakIteratedDeriv_rlFractionalIntegral hn_pos le_rfl (hf.of_top 1)
  refine ⟨⟨rlIteratedChain (n : ℝ) t₀ f, hchain,
    fun j hj ↦ memBochnerLp_top_rlIteratedChain hj hf⟩, ?_⟩
  rw [hchain.bochnerSobolevNorm_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hj
  exact bochnerLpNorm_top_rlIteratedChain_le hj ht hf

end Theorem10

end Papers.arxiv_2410_00830

end
