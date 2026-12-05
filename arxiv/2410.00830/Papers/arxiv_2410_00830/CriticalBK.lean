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

public import Papers.arxiv_2410_00830.CriticalBMOKR

/-!
# Critical Case $\alpha = n + 1/p$: Theorem 5 and Literal Display Counterexample

Formalizes Theorem 5 (`\label{lebsguecontinuity5}`, Section 2 Part 3, lines 456–475, and Section 1
item (ii)(e), line 178) of Paulo M. Carvalho Neto and Renato Fehlberg Júnior,
*The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces IV* (`arXiv:2410.00830v1`):

1. **Theorem 5** (`memBochnerBK_rlFractionalIntegral`,
   `bochnerBKNorm_rlFractionalIntegral_le_explicit`,
   `bochnerBKNorm_rlFractionalIntegral_le_proof_display`, `lebsguecontinuity5`):
   boundedness of $J_{t_0, \cdot}^\alpha : L^p(t_0, t_1; X) \to BK_\gamma^{n, p}(t_0, t_1; X)$
   for $\alpha = n + 1/p$, $p \in (1, \infty)$, and $\gamma \ge 1/p'$.
2. **Counterexample to the literal $J_{t_0, t}^{1/p}$ display in `main.tex:459, 471`**
   (`lebsguecontinuity5_literal_one_div_p_counterexample`,
   `not_lebsguecontinuity5_literal_one_div_p`):
   shows that for every $p > 1$, $n \ge 1$, $\gamma \in \mathbb{R}$, $t_0 < t_1$, and nontrivial
   Banach space $X$, there exists $f \in L^p(t_0, t_1; X)$ such that
   $J_{t_0, \cdot}^{1/p} f \notin BK_\gamma^{n, p}(t_0, t_1; X)$ (see
   `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2410_00830

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {X : Type*} [NormedAddCommGroup X]

section Theorem5

variable [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- For $p > 0$ and $j \le n$, the $j$-th entry of `rlIteratedChain (n + 1 / p) t₀ f` is
$J_{t_0, \cdot}^{n - j + 1/p} f$ (proof of Theorem 5, line 467). -/
theorem rlIteratedChain_nat_add_one_div {p t₀ : ℝ} (hp : 0 < p) {n j : ℕ} (hj : j ≤ n)
    (f : ℝ → X) :
    rlIteratedChain ((n : ℝ) + 1 / p) t₀ f j =
      rlFractionalIntegral ((n : ℝ) - j + 1 / p) t₀ f := by
  have hj_le : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj
  have h1p : 0 < 1 / p := one_div_pos.mpr hp
  have hj_ne : (j : ℝ) ≠ (n : ℝ) + 1 / p := by linarith
  have hsub : (n : ℝ) + 1 / p - (j : ℝ) = (n : ℝ) - j + 1 / p := by ring
  change (if (j : ℝ) = (n : ℝ) + 1 / p then f
    else rlFractionalIntegral ((n : ℝ) + 1 / p - j) t₀ f) = _
  simp only [hj_ne, ↓reduceIte, hsub]

omit [CompleteSpace X] in
/-- At $j = n$, the $n$-th entry of `rlIteratedChain (n + 1 / p) t₀ f` is
$J_{t_0, \cdot}^{1/p} f$. -/
theorem rlIteratedChain_nat_add_one_div_self {p t₀ : ℝ} (hp : 0 < p) (n : ℕ) (f : ℝ → X) :
    rlIteratedChain ((n : ℝ) + 1 / p) t₀ f n = rlFractionalIntegral (1 / p) t₀ f := by
  rw [rlIteratedChain_nat_add_one_div hp le_rfl, sub_self, zero_add]

/-- **Iterated Weak Derivative Formula for $J_{t_0, t}^{n + 1/p} f$** (line 467). -/
theorem weakIteratedDeriv_rlFractionalIntegral_critical_ae_eq
    {p t₀ t₁ : ℝ} {n j : ℕ} (hp : 1 < p) (hj : j ≤ n) {f : ℝ → X}
    (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    weakIteratedDeriv t₀ t₁ j (rlFractionalIntegral ((n : ℝ) + 1 / p) t₀ f)
      =ᵐ[volume.restrict (Icc t₀ t₁)]
        rlFractionalIntegral ((n : ℝ) - j + 1 / p) t₀ f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1p : 0 < 1 / p := one_div_pos.mpr hp0
  have hα0 : 0 < (n : ℝ) + 1 / p := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) h1p
  have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 / p := le_add_of_nonneg_right h1p.le
  have hD := hasWeakIteratedDeriv_rlFractionalIntegral hα0 hn_le (hf.to_one hp.le)
  have hae := hD.weakIteratedDeriv_ae_eq j hj
  rwa [rlIteratedChain_nat_add_one_div hp0 hj] at hae

/-- **Membership of $J_{t_0, \cdot}^{n + 1/p} f$ in $BK_\gamma^{n, p}(t_0, t_1; X)$**
(Theorem 5, line 457 & Section 1 item (ii)(e)). -/
theorem memBochnerBK_rlFractionalIntegral
    {p γ t₀ t₁ : ℝ} {n : ℕ} (hp : 1 < p) (hγ : 1 / holderConjugate p ≤ γ) (ht : t₀ < t₁)
    {f : ℝ → X} (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    MemBochnerBK n p γ t₀ t₁ (rlFractionalIntegral ((n : ℝ) + 1 / p) t₀ f) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1p : 0 < 1 / p := one_div_pos.mpr hp0
  have hα0 : 0 < (n : ℝ) + 1 / p := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) h1p
  have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 / p := le_add_of_nonneg_right h1p.le
  refine ⟨rlIteratedChain ((n : ℝ) + 1 / p) t₀ f,
    hasWeakIteratedDeriv_rlFractionalIntegral hα0 hn_le (hf.to_one hp.le), ?_, ?_⟩
  · intro j hj
    rw [rlIteratedChain_nat_add_one_div hp0 hj]
    have h_order : 0 < (n : ℝ) - j + 1 / p :=
      add_pos_of_nonneg_of_pos (sub_nonneg.mpr (Nat.cast_le.mpr hj)) h1p
    exact memBochnerLp_rlFractionalIntegral_ofReal h_order hp.le hf
  · rw [rlIteratedChain_nat_add_one_div_self hp0 n]
    exact memBMOKR_rlFractionalIntegral_critical hp hγ ht hf

/-- **Explicit Proof Estimate of Theorem 5** (lines 471–473, repaired to $J_{t_0, \cdot}^\alpha f$
with $\alpha = n + 1/p$; see `README.md#formalization-notes`). -/
theorem bochnerBKNorm_rlFractionalIntegral_le_explicit
    {p γ t₀ t₁ : ℝ} {n : ℕ} (hp : 1 < p) (hγ : 1 / holderConjugate p ≤ γ) (ht : t₀ < t₁)
    {f : ℝ → X} (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    bochnerBKNorm n p γ t₀ t₁ (rlFractionalIntegral ((n : ℝ) + 1 / p) t₀ f) ≤
      ((∑ j ∈ Finset.range (n + 1),
          (t₁ - t₀) ^ ((n : ℝ) - j + 1 / p) / Real.Gamma ((n : ℝ) - j + 1 / p + 1)) +
        bmoKrBoundConst p t₀ t₁) *
        bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1p : 0 < 1 / p := one_div_pos.mpr hp0
  have hα0 : 0 < (n : ℝ) + 1 / p := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) h1p
  have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 / p := le_add_of_nonneg_right h1p.le
  have hD := hasWeakIteratedDeriv_rlFractionalIntegral hα0 hn_le (hf.to_one hp.le)
  rw [hD.bochnerBKNorm_eq, rlIteratedChain_nat_add_one_div_self hp0 n, add_mul, Finset.sum_mul]
  refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_)
    (bmoKrNorm_rlFractionalIntegral_critical_le hp hγ ht hf)
  rw [Finset.mem_range, Nat.lt_succ_iff] at hj
  rw [rlIteratedChain_nat_add_one_div hp0 hj]
  have h_order : 0 < (n : ℝ) - j + 1 / p :=
    add_pos_of_nonneg_of_pos (sub_nonneg.mpr (Nat.cast_le.mpr hj)) h1p
  exact bochnerLpNorm_rlFractionalIntegral_ofReal_le h_order hp.le ht.le hf

/-- **Displayed Proof Bound of Theorem 5** (lines 471–474, repaired to $J_{t_0, \cdot}^\alpha f$
with $\alpha = n + 1/p$; see `README.md#formalization-notes`). -/
theorem bochnerBKNorm_rlFractionalIntegral_le_proof_display
    {p γ t₀ t₁ : ℝ} {n : ℕ} (hp : 1 < p) (hγ : 1 / holderConjugate p ≤ γ) (ht : t₀ < t₁) :
    ∃ K > 0, ∀ f : ℝ → X, MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f →
      bochnerBKNorm n p γ t₀ t₁ (rlFractionalIntegral ((n : ℝ) + 1 / p) t₀ f) ≤
        ((∑ j ∈ Finset.range (n + 1),
            (t₁ - t₀) ^ ((n : ℝ) - j + 1 / p) / Real.Gamma ((n : ℝ) - j + 1 / p + 1)) +
          K * ((t₁ - t₀) ^ (1 / p) / Real.Gamma (1 / p + 1))) *
          bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hdt : 0 < t₁ - t₀ := sub_pos.mpr ht
  have hΓ1 : 0 < Real.Gamma (1 / p + 1) := Real.Gamma_pos_of_pos (by positivity)
  let c0 := (t₁ - t₀) ^ (1 / p) / Real.Gamma (1 / p + 1)
  have hc0 : 0 < c0 := div_pos (Real.rpow_pos_of_pos hdt _) hΓ1
  refine ⟨bmoKrBoundConst p t₀ t₁ / c0, div_pos (bmoKrBoundConst_pos hp t₀ t₁) hc0, fun f hf ↦ ?_⟩
  rw [div_mul_cancel₀ _ hc0.ne']
  exact bochnerBKNorm_rlFractionalIntegral_le_explicit hp hγ ht hf

/-- **Theorem 5 (`\label{lebsguecontinuity5}`, lines 456–462 & Section 1 item (ii)(e))**:
Let $p \in (1, \infty)$, $n \in \mathbb{N}$ (in particular $n \in \mathbb{N}^\ast$),
$\alpha = n + 1/p$, $\gamma \ge 1 / p'$, and $t_0 < t_1$. Then there exists $M > 0$ such that
for every $f \in L^p(t_0, t_1; X)$, $J_{t_0, \cdot}^\alpha f \in BK_\gamma^{n, p}(t_0, t_1; X)$
and $\|J_{t_0, \cdot}^\alpha f\|_{BK_\gamma^{n, p}(t_0, t_1; X)} \le M \|f\|_{L^p(t_0, t_1; X)}$.

*Erratum repair*: lines 459 and 471 of `main.tex` (`arXiv:2410.00830v1`) print
$\|J_{t_0, t}^{1/p} f\|_{BK_\gamma^{n, p}}$ instead of
$\|J_{t_0, t}^\alpha f\|_{BK_\gamma^{n, p}}$; see `README.md#formalization-notes` and
`lebsguecontinuity5_literal_one_div_p_counterexample`. -/
theorem lebsguecontinuity5
    {p α γ t₀ t₁ : ℝ} {n : ℕ} (hp : 1 < p) (hα : α = (n : ℝ) + 1 / p)
    (hγ : 1 / holderConjugate p ≤ γ) (ht : t₀ < t₁) :
    ∃ M > 0, ∀ f : ℝ → X, MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f →
      MemBochnerBK n p γ t₀ t₁ (rlFractionalIntegral α t₀ f) ∧
        bochnerBKNorm n p γ t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
          M * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  subst hα
  let M := (∑ j ∈ Finset.range (n + 1),
      (t₁ - t₀) ^ ((n : ℝ) - j + 1 / p) / Real.Gamma ((n : ℝ) - j + 1 / p + 1)) +
    bmoKrBoundConst p t₀ t₁
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (n + 1),
      (t₁ - t₀) ^ ((n : ℝ) - j + 1 / p) / Real.Gamma ((n : ℝ) - j + 1 / p + 1) := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hj
    have hj_le : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj
    have hp0 : 0 < p := zero_lt_one.trans hp
    have h_pos : 0 < (n : ℝ) - j + 1 / p + 1 := by
      have : 0 ≤ (n : ℝ) - j := sub_nonneg.mpr hj_le
      positivity
    exact div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.le) _)
      (Real.Gamma_pos_of_pos h_pos).le
  have hM : 0 < M := add_pos_of_nonneg_of_pos hsum_nn (bmoKrBoundConst_pos hp t₀ t₁)
  exact ⟨M, hM, fun f hf ↦ ⟨memBochnerBK_rlFractionalIntegral hp hγ ht hf,
    bochnerBKNorm_rlFractionalIntegral_le_explicit hp hγ ht hf⟩⟩

/-- **Counterexample to the literal $J_{t_0, t}^{1/p}$ display in Theorem 5**
(`main.tex:459, 471`, `arXiv:2410.00830v1`; see
`README.md#formalization-notes`):
For every $p > 1$, $n \ge 1$, $\gamma \in \mathbb{R}$, $t_0 < t_1$, and nontrivial Banach space
$X$, choosing $\beta = (1 - 3 / p) / 2 \in (-1/p, 1 - 2/p)$ and $v \ne 0$, the power profile
$f(s) = (s - t_0)^\beta v$ belongs to $L^p(t_0, t_1; X)$, whereas
$J_{t_0, \cdot}^{1/p} f \notin BK_\gamma^{n, p}(t_0, t_1; X)$ because its weak derivative is
proportional to $(s - t_0)^{-(p + 1)/(2p)} v \notin L^p(t_0, t_1; X)$. -/
theorem lebsguecontinuity5_literal_one_div_p_counterexample [Nontrivial X]
    {p γ t₀ t₁ : ℝ} {n : ℕ} (hp : 1 < p) (hn : 1 ≤ n) (ht : t₀ < t₁) :
    ∃ f : ℝ → X,
      MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f ∧
        ¬ MemBochnerBK n p γ t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1p : 0 < 1 / p := one_div_pos.mpr hp0
  set β : ℝ := (1 - 3 / p) / 2
  have hβp : -1 < β * p := by
    have hmul : β * p = (p - 3) / 2 := by
      dsimp [β]
      field_simp [hp0.ne']
    linarith
  have hβ_gt_neg_one : -1 < β := by
    have h1 : 3 / p < 3 := by
      rw [div_lt_iff₀ hp0]
      linarith
    dsimp [β]
    linarith
  have hβ_add_1p : β + 1 / p = (p - 1) / (2 * p) := by
    dsimp [β]
    field_simp [hp0.ne']
    ring
  have hβ_add_1p_pos : 0 < β + 1 / p := by
    rw [hβ_add_1p]
    exact div_pos (sub_pos.mpr hp) (by positivity)
  have hderiv_exp : β + 1 / p - 1 = -(p + 1) / (2 * p) := by
    rw [hβ_add_1p]
    field_simp [hp0.ne']
    ring
  have hderiv_exp_gt : -1 < β + 1 / p - 1 := by
    rw [hderiv_exp]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hderiv_exp_mul_p : (β + 1 / p - 1) * p = -(p + 1) / 2 := by
    rw [hderiv_exp]
    field_simp [hp0.ne']
  have hderiv_exp_mul_p_le : (β + 1 / p - 1) * p ≤ -1 := by
    rw [hderiv_exp_mul_p]
    linarith
  let f : ℝ → X := powerProfile t₀ β v
  have hf_lp : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f :=
    memBochnerLp_powerProfile (t₀ := t₀) (t₁ := t₁) hp0 (by rw [mul_comm]; exact hβp) v
  refine ⟨f, hf_lp, ?_⟩
  rintro ⟨D, hD, hDLp, _⟩
  have hD0_deriv : HasWeakDerivOnInterval t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f) (D 1) := by
    simpa [hD.1] using hD.2 0 hn
  have hD1_lp : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ (D 1) := hDLp 1 hn
  set c : ℝ := Real.Gamma (β + 1) / Real.Gamma (β + 1 / p)
  have hc_pos : 0 < c := div_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos hβ_add_1p_pos)
  let g' : ℝ → X := fun s ↦ (c * (s - t₀) ^ (β + 1 / p - 1)) • v
  have hg'_int : IntegrableOn g' (Ioo t₀ t₁) volume := by
    have hscalar : IntegrableOn (fun s : ℝ ↦ c * (s - t₀) ^ (β + 1 / p - 1)) (Ioo t₀ t₁) volume :=
      (integrableOn_Ioo_rpow_sub hderiv_exp_gt).const_mul c
    exact hscalar.smul_const v
  have hg'_weak_int :
      HasWeakDerivOnInterval t₀ t₁ (fun t ↦ ∫ s in t₀..t, g' s) g' :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left hg'_int
  have hint_eq : (fun t ↦ ∫ s in t₀..t, g' s) =ᵐ[volume.restrict (Icc t₀ t₁)]
      rlFractionalIntegral (1 / p) t₀ f := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht_mem
    have ht0 : t₀ < t := ht_mem.1
    rw [rlFractionalIntegral_powerProfile_of_lt h1p hβ_gt_neg_one ht0 v]
    have hconv : ∫ s in t₀..t, g' s =
        (∫ s in Ioo t₀ t, c * (s - t₀) ^ (β + 1 / p - 1)) • v := by
      rw [intervalIntegral.integral_of_le ht0.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← integral_smul_const]
    rw [hconv, integral_const_mul, integral_Ioo_rpow_sub ht0.le hderiv_exp_gt, sub_add_cancel]
    have hΓ_eq : Real.Gamma (1 / p + β + 1) = (β + 1 / p) * Real.Gamma (β + 1 / p) := by
      have hadd : 1 / p + β + 1 = (β + 1 / p) + 1 := by ring
      rw [hadd, Real.Gamma_add_one hβ_add_1p_pos.ne']
    have hcoeff : c * ((t - t₀) ^ (β + 1 / p) / (β + 1 / p)) =
        Real.Gamma (β + 1) / Real.Gamma (1 / p + β + 1) * (t - t₀) ^ (1 / p + β) := by
      rw [hΓ_eq, add_comm (1 / p) β]
      dsimp [c]
      field_simp [hβ_add_1p_pos.ne', (Real.Gamma_pos_of_pos hβ_add_1p_pos).ne']
    rw [hcoeff, add_comm (1 / p) β]
  have hg'_weak : HasWeakDerivOnInterval t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f) g' :=
    hg'_weak_int.congr_ae hint_eq EventuallyEq.rfl
  have hD1_eq : D 1 =ᵐ[volume.restrict (Icc t₀ t₁)] g' := hD0_deriv.ae_eq hg'_weak
  have hg'_lp : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ g' := hD1_lp.congr_ae hD1_eq
  have hnorm_int : IntegrableOn (fun s ↦ ‖g' s‖ ^ p) (Ioo t₀ t₁) volume := by
    have hmem : MemLp g' (ENNReal.ofReal p) (volume.restrict (Ioo t₀ t₁)) :=
      memBochnerLp_iff_Ioo.mp hg'_lp
    have hint := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    simpa [IntegrableOn, ENNReal.toReal_ofReal hp0.le] using hint
  have hpow_int : IntegrableOn (fun s ↦ (s - t₀) ^ ((β + 1 / p - 1) * p)) (Ioo t₀ t₁) volume := by
    have hK_pos : 0 < (c * ‖v‖) ^ p := Real.rpow_pos_of_pos (mul_pos hc_pos hv_pos) p
    have hscale : IntegrableOn (fun s ↦ ((c * ‖v‖) ^ p)⁻¹ * ‖g' s‖ ^ p) (Ioo t₀ t₁) volume :=
      hnorm_int.const_mul _
    refine hscale.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    have hs0 : 0 < s - t₀ := sub_pos.mpr hs.1
    have hrpow_pos : 0 < (s - t₀) ^ (β + 1 / p - 1) := Real.rpow_pos_of_pos hs0 _
    have hng : ‖g' s‖ = (c * ‖v‖) * (s - t₀) ^ (β + 1 / p - 1) := by
      dsimp [g']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hc_pos hrpow_pos)]
      ring
    dsimp only
    rw [hng, Real.mul_rpow (mul_pos hc_pos hv_pos).le hrpow_pos.le,
      ← Real.rpow_mul hs0.le, ← mul_assoc, inv_mul_cancel₀ hK_pos.ne', one_mul]
  have hgt : -1 < (β + 1 / p - 1) * p := (integrableOn_Ioo_rpow_sub_iff ht).mp hpow_int
  linarith

/-- Negation of the literal $J_{t_0, t}^{1/p}$ boundedness display in Theorem 5
(`main.tex:459, 471`, `arXiv:2410.00830v1`) for every $n \ge 1$
and $p > 1$. -/
theorem not_lebsguecontinuity5_literal_one_div_p [Nontrivial X]
    {p γ t₀ t₁ : ℝ} {n : ℕ} (hp : 1 < p) (hn : 1 ≤ n) (ht : t₀ < t₁) :
    ¬ ∃ M > 0, ∀ f : ℝ → X, MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f →
      MemBochnerBK n p γ t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f) ∧
        bochnerBKNorm n p γ t₀ t₁ (rlFractionalIntegral (1 / p) t₀ f) ≤
          M * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  rintro ⟨_, _, hbound⟩
  obtain ⟨f, hf, hnot⟩ := lebsguecontinuity5_literal_one_div_p_counterexample (X := X) (γ := γ)
    hp hn ht
  exact hnot (hbound f hf).1

end Theorem5

end Papers.arxiv_2410_00830

end
