module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mounir Bensalem, Admela Jukan, "Outage
   Probability Analysis of Wireless Paths with Faulty Reconfigurable Intelligent Surfaces",
   arXiv:2404.15074 (v1), https://arxiv.org/abs/2404.15074. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_15074.OutageProbability

/-!
# Element-Failure Outage and Section V Properties (`arXiv:2404.15074v1`, Sections IV.B & V)

This module formalizes Sections IV.B and V of Mounir Bensalem and Admela Jukan,
*"Outage Probability Analysis of Wireless Paths with Faulty Reconfigurable Intelligent Surfaces"*
(`arXiv:2404.15074v1`):

1. **Active-element path gain parameter $\Upsilon_{U,k,j}^{(q)}$** (Section IV.B, lines 478–484):
   sets of operating RIS elements `activeElements M' q` of cardinality $M' - q$, active-element
   path gain `upsilonParamActive`, coincidence with `upsilonParam` at $q = 0$, nonnegativity, and
   vanishing at $q = M'$ when all elements fail.
2. **Law of total probability under binomial element failures** (Section IV.B, Eq. (27)):
   defines `totalOutageProb` and the boundary-guarded instantiations `totalDisplayedOutageProb`
   and `totalRepairedOutageProb` using `conditionalDisplayedOutageProb` and
   `conditionalRepairedOutageProb`, so that the all-failed boundary $q = M'$ ($\Upsilon^{(M')} = 0$,
   where outage occurs with probability $1$ for $\gamma_T > 0$ and $0$ for $\gamma_T \le 0$) is
   handled by an explicit piecewise branch without relying on division-by-zero conventions. Proves
   equality with the expectation over $\mathrm{Bin}(M', p)$, boundary reductions at
   $p \in \{0, 1\}$, `[0, 1]` probability bounds, and the probability-space connection
   `totalRepairedOutageProb_eq_expectation_prob`.
3. **Analytical monotonicity properties and Section V non-vacuity** (Section V, lines 488–543):
   monotonicity of `outageIntegral` in threshold $\gamma_T$, antitonicity in effective path gain
   $\Upsilon$, and joint non-vacuity on the Section V numerical benchmark (`N = 4, J = 4, M' = 30,
   P = 1000, N_0 = 10, \rho_1 = \rho_2 = 0.1, d_{UR} = d_{RB} = 4, \delta = 2, \nu = 1`).

## Main declarations

- `Papers.arxiv_2404_15074.activeElements`,
  `Papers.arxiv_2404_15074.upsilonParamActive`,
  `Papers.arxiv_2404_15074.upsilonParamActive_zero_eq_upsilonParam`,
  `Papers.arxiv_2404_15074.upsilonParamActive_self_eq_zero`:
  active RIS elements and effective gain with $q$ failed elements.
- `Papers.arxiv_2404_15074.totalOutageProb`,
  `Papers.arxiv_2404_15074.totalDisplayedOutageProb`,
  `Papers.arxiv_2404_15074.totalRepairedOutageProb`,
  `Papers.arxiv_2404_15074.totalOutageProb_eq_integral_binomial`,
  `Papers.arxiv_2404_15074.totalRepairedOutageProb_eq_expectation_prob`:
  Eq. (27) total outage probability under `Bin(M', p)` element failures.
- `Papers.arxiv_2404_15074.outageIntegral_mono_threshold`,
  `Papers.arxiv_2404_15074.outageIntegral_anti_upsilon`,
  `Papers.arxiv_2404_15074.sectionFiveBenchmark_nonvacuous`:
  Section V analytical properties and joint non-vacuity witness.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ProbabilityTheory Real unitInterval

namespace Papers.arxiv_2404_15074

/-! ### Section IV.B: Outage Considering Element Failure (Eq. (27)) and Section V Properties -/

/-- Set of active (non-failed) element indices $\{e \in \mathrm{Fin}\ M' \mid q \le e\}$ when the
first $q$ elements of RIS block $R_{k,j}$ fail (`outage24.tex`, Section IV.B, line 478:
"$M' - q$ operating elements in RIS block $R_{k,j}$ starting from element index $q + 1$"). -/
@[nolint defsWithUnderscore]
def activeElements (M' q : ℕ) : Finset (Fin M') :=
  Finset.univ.filter fun e : Fin M' ↦ q ≤ (e : ℕ)

/-- Cardinality of `activeElements M' q` is $M' - q$ (`outage24.tex`, line 478). -/
@[simp]
theorem card_activeElements (M' q : ℕ) : (activeElements M' q).card = M' - q := by
  unfold activeElements
  have hbij :
      (Finset.univ.filter fun e : Fin M' ↦ q ≤ (e : ℕ)).card =
        (Finset.Ico q M').card := by
    refine Finset.card_bij (fun e _ ↦ (e : ℕ)) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at he ⊢
      exact ⟨he, e.isLt⟩
    · intro e₁ _ e₂ _ h; exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      exact ⟨⟨k, hk.2⟩, by simp [hk.1], rfl⟩
  rw [hbij, Nat.card_Ico]

/-- Deterministic path gain parameter $\Upsilon_{U,k,j}^{(q)}$ when the first $q$ elements out of
$M'$ fail, summing over the remaining $M' - q$ active elements (`outage24.tex`, Section IV.B,
lines 478–484). -/
@[nolint defsWithUnderscore]
def upsilonParamActive {M' : ℕ} (q : ℕ) (P ν N0 : ℝ) (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ)
    (Ψ θ Φ : Fin M' → ℝ) : ℝ :=
  snrScale P ν N0 *
    ‖∑ l ∈ activeElements M' q, ∑ s ∈ activeElements M' q, ∑ m ∈ activeElements M' q,
      zetaTerm a dUR dRB δ Ψ θ Φ l s m‖ ^ 2

/-- Nonnegativity of `upsilonParamActive` whenever $P \ge 0$, $\nu \ge 0$, and $N_0 > 0$. -/
theorem upsilonParamActive_nonneg {M' : ℕ} (q : ℕ) {P ν N0 : ℝ} (hP : 0 ≤ P) (hν : 0 ≤ ν)
    (hN0 : 0 < N0) (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ) (Ψ θ Φ : Fin M' → ℝ) :
    0 ≤ upsilonParamActive q P ν N0 a dUR dRB δ Ψ θ Φ := by
  unfold upsilonParamActive
  rw [snrScale_def]
  exact mul_nonneg (div_nonneg (mul_nonneg hP hν) hN0.le) (sq_nonneg _)

/-- When $q = 0$ (no failed elements), `upsilonParamActive 0` coincides with the full-block gain
parameter `upsilonParam` (`outage24.tex`, lines 478–484). -/
theorem upsilonParamActive_zero_eq_upsilonParam {M' : ℕ} (P ν N0 : ℝ)
    {a : Fin M' → Fin M' → ℝ} (ha : ∀ l s : Fin M', 0 ≤ a l s) {dUR dRB : ℝ} (hdUR : 0 < dUR)
    (hdRB : 0 < dRB) (δ : ℝ) (Ψ θ Φ : Fin M' → ℝ) :
    upsilonParamActive 0 P ν N0 a dUR dRB δ Ψ θ Φ = upsilonParam P ν N0 a dUR dRB δ Ψ θ Φ := by
  have hact : activeElements M' 0 = Finset.univ := by ext e; simp [activeElements]
  rw [upsilonParamActive, hact, upsilonParam_eq_normSq P ν N0 ha hdUR hdRB δ Ψ θ Φ]

/-- When $q = M'$ (all elements failed), `upsilonParamActive M'` vanishes. -/
@[simp]
theorem upsilonParamActive_self_eq_zero {M' : ℕ} (P ν N0 : ℝ) (a : Fin M' → Fin M' → ℝ)
    (dUR dRB δ : ℝ) (Ψ θ Φ : Fin M' → ℝ) :
    upsilonParamActive M' P ν N0 a dUR dRB δ Ψ θ Φ = 0 := by
  have hact : activeElements M' M' = ∅ := by
    ext e; simp [activeElements, not_le_of_gt e.isLt]
  simp [upsilonParamActive, hact]

/-- **Law of total probability for RIS outage with element failures (`outage24.tex`, Eq. (27),
line 482)**:
$F_{\overline{\iota}_{U(R_{k,j})}}(\gamma_T) =
\sum_{q=0}^{M'} P(Q = q) F_{\overline{\iota}_{U(R_{k,j})}}^q(\gamma_T)$. -/
@[nolint defsWithUnderscore]
def totalOutageProb (M' : ℕ) (p : ℝ) (outageGivenFailures : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Finset.range (M' + 1), elementFailurePMF M' p q * outageGivenFailures q

theorem totalOutageProb_def (M' : ℕ) (p : ℝ) (outageGivenFailures : ℕ → ℝ) :
    totalOutageProb M' p outageGivenFailures =
      ∑ q ∈ Finset.range (M' + 1), elementFailurePMF M' p q * outageGivenFailures q := by rfl

/-- Total outage probability specialized to the paper's displayed outage formula via the piecewise
boundary-guarded `conditionalDisplayedOutageProb` (`outage24.tex`, Eqs. (17) and (27)), avoiding
division-by-zero conventions at the all-failed term $q = M'$ ($\Upsilon^{(M')} = 0$). -/
@[nolint defsWithUnderscore]
def totalDisplayedOutageProb {M' : ℕ} (N J : ℕ) (p lamU lamB ρ1 ρ2 P ν N0 : ℝ)
    (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ) (Ψ θ Φ : Fin M' → ℝ) (γT : ℝ) : ℝ :=
  totalOutageProb M' p fun q ↦
    conditionalDisplayedOutageProb N J lamU lamB ρ1 ρ2
      (upsilonParamActive q P ν N0 a dUR dRB δ Ψ θ Φ) γT

/-- Total outage probability specialized to the repaired normalized outage formula via the piecewise
boundary-guarded `conditionalRepairedOutageProb` (`outage24.tex`, repaired Eqs. (17) and (27)),
avoiding division-by-zero conventions at the all-failed term $q = M'$ ($\Upsilon^{(M')} = 0$). -/
@[nolint defsWithUnderscore]
def totalRepairedOutageProb {M' : ℕ} (N J : ℕ) (p lamU lamB ρ1 ρ2 P ν N0 : ℝ)
    (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ) (Ψ θ Φ : Fin M' → ℝ) (γT : ℝ) : ℝ :=
  totalOutageProb M' p fun q ↦
    conditionalRepairedOutageProb N J lamU lamB ρ1 ρ2
      (upsilonParamActive q P ν N0 a dUR dRB δ Ψ θ Φ) γT

/-- **Theorem of total probability on the binomial probability space $\mathrm{Bin}(M', p)$
(`outage24.tex`, lines 479–484)**:
`totalOutageProb M' p Fq` equals the expectation $\int q, F^q(\gamma_T)\,d\mathrm{Bin}(M', p)$ of
the conditional outage probability $F^Q(\gamma_T)$ with respect to the binomial distribution
$\mathrm{Bin}(M', p)$ of Proposition 1. -/
theorem totalOutageProb_eq_integral_binomial (M' : ℕ) (p : unitInterval)
    (outageGivenFailures : ℕ → ℝ) :
    totalOutageProb M' (p : ℝ) outageGivenFailures =
      ∫ q : ℕ, outageGivenFailures q ∂(Bin(M', p)) := by
  rw [integral_binomial, ← M'.range_succ_eq_Iic, totalOutageProb_def]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Finset.mem_range, Nat.lt_add_one_iff] at hq
  simp [elementFailurePMF_def, smul_eq_mul]

/-- At $p = 0$ (no element failures), the total outage probability reduces to the fault-free outage
probability $F^0(\gamma_T)$. -/
@[simp]
theorem totalOutageProb_zero_prob (M' : ℕ) (outageGivenFailures : ℕ → ℝ) :
    totalOutageProb M' 0 outageGivenFailures = outageGivenFailures 0 := by
  unfold totalOutageProb; simp [elementFailurePMF_zero_prob]

/-- At $p = 1$ (all elements fail with certainty), the total outage probability reduces to the
all-failed outage probability $F^{M'}(\gamma_T)$. -/
@[simp]
theorem totalOutageProb_one_prob (M' : ℕ) (outageGivenFailures : ℕ → ℝ) :
    totalOutageProb M' 1 outageGivenFailures = outageGivenFailures M' := by
  unfold totalOutageProb
  have hcongr :
      ∀ q ∈ Finset.range (M' + 1),
        elementFailurePMF M' 1 q * outageGivenFailures q =
          if q = M' then outageGivenFailures M' else 0 := by
    intro q hq
    rw [Finset.mem_range, Nat.lt_add_one_iff] at hq
    rw [elementFailurePMF_one_prob hq]
    split_ifs with h
    · rw [h, one_mul]
    · rw [zero_mul]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self M'))]

/-- If every conditional outage probability $F^q(\gamma_T)$ lies in $[0, 1]$, then the total outage
probability `totalOutageProb M' p Fq` lies in $[0, 1]$ for all $p \in [0, 1]$. -/
theorem totalOutageProb_mem_Icc (M' : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {outageGivenFailures : ℕ → ℝ}
    (h0 : ∀ q ≤ M', 0 ≤ outageGivenFailures q)
    (h1 : ∀ q ≤ M', outageGivenFailures q ≤ 1) :
    0 ≤ totalOutageProb M' p outageGivenFailures ∧
      totalOutageProb M' p outageGivenFailures ≤ 1 := by
  unfold totalOutageProb
  constructor
  · refine Finset.sum_nonneg fun q hq ↦ ?_
    rw [Finset.mem_range, Nat.lt_add_one_iff] at hq
    exact mul_nonneg (elementFailurePMF_nonneg M' hp0 hp1 q) (h0 q hq)
  · calc
      ∑ q ∈ Finset.range (M' + 1), elementFailurePMF M' p q * outageGivenFailures q ≤
          ∑ q ∈ Finset.range (M' + 1), elementFailurePMF M' p q * 1 := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        rw [Finset.mem_range, Nat.lt_add_one_iff] at hq
        exact mul_le_mul_of_nonneg_left (h1 q hq) (elementFailurePMF_nonneg M' hp0 hp1 q)
      _ = 1 := by simp [sum_elementFailurePMF_eq_one]

/-- At $p = 0$ (no element failures), `totalRepairedOutageProb` reduces to the fault-free
conditional outage probability at `upsilonParam`. -/
theorem totalRepairedOutageProb_zero_prob {M' : ℕ} (N J : ℕ) (lamU lamB ρ1 ρ2 P ν N0 : ℝ)
    {a : Fin M' → Fin M' → ℝ} (ha : ∀ l s : Fin M', 0 ≤ a l s) {dUR dRB : ℝ} (hdUR : 0 < dUR)
    (hdRB : 0 < dRB) (δ : ℝ) (Ψ θ Φ : Fin M' → ℝ) (γT : ℝ) :
    totalRepairedOutageProb N J 0 lamU lamB ρ1 ρ2 P ν N0 a dUR dRB δ Ψ θ Φ γT =
      conditionalRepairedOutageProb N J lamU lamB ρ1 ρ2
        (upsilonParam P ν N0 a dUR dRB δ Ψ θ Φ) γT := by
  unfold totalRepairedOutageProb
  rw [totalOutageProb_zero_prob, upsilonParamActive_zero_eq_upsilonParam P ν N0 ha hdUR hdRB]

/-- At $p = 1$ (all elements fail with certainty), `totalRepairedOutageProb` evaluates cleanly to
`1` for $\gamma_T > 0$ and `0` for $\gamma_T \le 0$ without invoking division by zero. -/
@[simp]
theorem totalRepairedOutageProb_one_prob {M' : ℕ} (N J : ℕ) (lamU lamB ρ1 ρ2 P ν N0 : ℝ)
    (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ) (Ψ θ Φ : Fin M' → ℝ) (γT : ℝ) :
    totalRepairedOutageProb N J 1 lamU lamB ρ1 ρ2 P ν N0 a dUR dRB δ Ψ θ Φ γT =
      if 0 < γT then 1 else 0 := by
  unfold totalRepairedOutageProb
  rw [totalOutageProb_one_prob, upsilonParamActive_self_eq_zero,
    conditionalRepairedOutageProb_zero_upsilon]

/-- On the valid parameter domain, `totalRepairedOutageProb` always lies in `[0, 1]`, including at
the $q = M'$ all-failed boundary. -/
theorem totalRepairedOutageProb_mem_Icc {M' : ℕ} {N J : ℕ} (hN : 1 ≤ N) (hJ : 1 ≤ J) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {lamU lamB ρ1 ρ2 : ℝ} (hlamU : 0 < lamU) (hlamB : 0 < lamB)
    (hρ1 : ρ1 ^ 2 < 1) (hρ2 : ρ2 ^ 2 < 1) (P ν N0 : ℝ) (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ)
    (Ψ θ Φ : Fin M' → ℝ) (γT : ℝ) :
    0 ≤ totalRepairedOutageProb N J p lamU lamB ρ1 ρ2 P ν N0 a dUR dRB δ Ψ θ Φ γT ∧
      totalRepairedOutageProb N J p lamU lamB ρ1 ρ2 P ν N0 a dUR dRB δ Ψ θ Φ γT ≤ 1 :=
  totalOutageProb_mem_Icc M' hp0 hp1
    (fun _ _ ↦ (conditionalRepairedOutageProb_mem_Icc hN hJ hlamU hlamB hρ1 hρ2 γT).1)
    (fun _ _ ↦ (conditionalRepairedOutageProb_mem_Icc hN hJ hlamU hlamB hρ1 hρ2 γT).2)

/-- **Expectation / probability-space identity for Eq. (27)**:
`totalRepairedOutageProb` equals the binomial expectation of the actual outage event probability
$P_{\mathrm{meas}}(X \cdot Y \cdot \Upsilon^{(q)} < \gamma_T)$ across all failure counts
$q \in \{0, \dots, M'\}$ (including $q = M'$ where $\Upsilon^{(M')} = 0$). -/
theorem totalRepairedOutageProb_eq_expectation_prob {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] {M' N J : ℕ} (hN : 1 ≤ N) (hJ : 1 ≤ J)
    (p : unitInterval) {lamU lamB ρ1 ρ2 P ν N0 : ℝ} (hlamU : 0 < lamU) (hlamB : 0 < lamB)
    (hρ1 : ρ1 ^ 2 < 1) (hρ2 : ρ2 ^ 2 < 1) (hP : 0 ≤ P) (hν : 0 ≤ ν) (hN0 : 0 < N0)
    (a : Fin M' → Fin M' → ℝ) (dUR dRB δ : ℝ) (Ψ θ Φ : Fin M' → ℝ) (γT : ℝ) {X Y : Ω → ℝ}
    (hIndep : X ⟂ᵢ[P_meas] Y) (hX : HasLaw X (repairedInstantMeasure (N * J) lamU ρ1) P_meas)
    (hY : HasLaw Y (repairedInstantMeasure (N * J) lamB ρ2) P_meas) :
    totalRepairedOutageProb N J (p : ℝ) lamU lamB ρ1 ρ2 P ν N0 a dUR dRB δ Ψ θ Φ γT =
      ∫ q : ℕ, P_meas.real {ω | X ω * Y ω * upsilonParamActive q P ν N0 a dUR dRB δ Ψ θ Φ < γT}
        ∂(Bin(M', p)) := by
  unfold totalRepairedOutageProb
  rw [totalOutageProb_eq_integral_binomial]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  exact (prop_two_repaired_outage_eq_prob_of_nonneg hN hJ hlamU hlamB hρ1 hρ2
    (upsilonParamActive_nonneg q hP hν hN0 a dUR dRB δ Ψ θ Φ) γT hIndep hX hY).symm

/-- **Monotonicity of outage integral in SNR threshold $\gamma_T$ (`outage24.tex`, Section IV)**:
for any monotone CDF $F_X$ and nonnegative PDF $f_Y$, the outage probability integral
`outageIntegral F_X f_Y Υ γT` is monotone increasing in $\gamma_T$ when $\Upsilon > 0$. -/
theorem outageIntegral_mono_threshold {cdfUR pdfRB : ℝ → ℝ} (hcdf : Monotone cdfUR)
    (hpdf : ∀ y > 0, 0 ≤ pdfRB y) {Υ γT₁ γT₂ : ℝ} (hΥ : 0 < Υ) (hγ : γT₁ ≤ γT₂)
    (hint₁ : IntegrableOn (fun y ↦ cdfUR (γT₁ / (y * Υ)) * pdfRB y) (Ioi 0))
    (hint₂ : IntegrableOn (fun y ↦ cdfUR (γT₂ / (y * Υ)) * pdfRB y) (Ioi 0)) :
    outageIntegral cdfUR pdfRB Υ γT₁ ≤ outageIntegral cdfUR pdfRB Υ γT₂ := by
  rw [outageIntegral_def, outageIntegral_def]
  refine setIntegral_mono_on hint₁ hint₂ measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  refine mul_le_mul_of_nonneg_right (hcdf ?_) (hpdf y hy)
  exact div_le_div_of_nonneg_right hγ (mul_pos hy hΥ).le

/-- **Antitonicity of outage integral in effective path gain $\Upsilon_{U,k,j}$
(`outage24.tex`, Section V, lines 491–543)**:
for any monotone CDF $F_X$, nonnegative PDF $f_Y$, and threshold $\gamma_T \ge 0$, increasing the
effective path gain parameter from $\Upsilon_1 > 0$ to $\Upsilon_2 \ge \Upsilon_1$ (e.g. by
increasing transmit power $P$, removing obstacle attenuation $\nu$, decreasing link distance
$d_{UR_{k,j}}$, or increasing the number of active aligned RIS elements $M' - q$) decreases the
outage probability. -/
theorem outageIntegral_anti_upsilon {cdfUR pdfRB : ℝ → ℝ} (hcdf : Monotone cdfUR)
    (hpdf : ∀ y > 0, 0 ≤ pdfRB y) {Υ₁ Υ₂ γT : ℝ} (hΥ₁ : 0 < Υ₁) (hΥ : Υ₁ ≤ Υ₂) (hγT : 0 ≤ γT)
    (hint₁ : IntegrableOn (fun y ↦ cdfUR (γT / (y * Υ₁)) * pdfRB y) (Ioi 0))
    (hint₂ : IntegrableOn (fun y ↦ cdfUR (γT / (y * Υ₂)) * pdfRB y) (Ioi 0)) :
    outageIntegral cdfUR pdfRB Υ₂ γT ≤ outageIntegral cdfUR pdfRB Υ₁ γT := by
  rw [outageIntegral_def, outageIntegral_def]
  refine setIntegral_mono_on hint₂ hint₁ measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  refine mul_le_mul_of_nonneg_right (hcdf ?_) (hpdf y hy)
  exact div_le_div_of_nonneg_left hγT (mul_pos hy hΥ₁) (mul_le_mul_of_nonneg_left hΥ hy.le)

/-! ### Section V Numerical Evaluation Benchmark and Intended-Domain Non-Vacuity -/

/-- **Intended-domain non-vacuity on the Section V RIS wireless benchmark (`outage24.tex`,
Section V, line 489)**:
on the paper's benchmark configuration with $N = 4$ RISs, $J = 4$ partitions, $M' = 30$ elements
per block, transmit power $P = 1000$, noise power $N_0 = 10$, correlation coefficients
$\rho_1 = \rho_2 = 1/10$, distances $d_{UR} = d_{RB} = 4$ m, path-loss exponent $\delta = 2$,
obstacle factor $\nu = 1$, average link SNRs $\lambda_U = \lambda_B = 1/20$, element failure
probability $p = 1/10$, and threshold $\gamma_T = 3$, all hypotheses of Propositions 1 and 2 and
Eq. (27) hold jointly, the effective path gain $\Upsilon_{U,k,j}$ is strictly positive, the
product-space probability $\mathbb{P}(X \cdot Y \cdot \Upsilon < 3)$ matches `repairedOutageProb`,
and `totalRepairedOutageProb` lies in `[0, 1]`. -/
theorem sectionFiveBenchmark_nonvacuous :
    let a : Fin 30 → Fin 30 → ℝ := fun _ _ ↦ 1
    let zeroPhase : Fin 30 → ℝ := fun _ ↦ 0
    let Υ := upsilonParam 1000 1 10 a 4 4 2 zeroPhase zeroPhase zeroPhase
    let μX := repairedInstantMeasure (4 * 4) (1 / 20) (1 / 10)
    let μY := repairedInstantMeasure (4 * 4) (1 / 20) (1 / 10)
    IsCorrelationMatrix a ∧
      0 < Υ ∧
      outageIntegral (displayedInstantCDF (4 * 4) (1 / 20) (1 / 10))
        (displayedInstantPDF (4 * 4) (1 / 20) (1 / 10)) Υ 3 =
        displayedOutageProb 4 4 (1 / 20) (1 / 20) (1 / 10) (1 / 10) Υ 3 ∧
      outageIntegral (repairedInstantCDF (4 * 4) (1 / 20) (1 / 10))
        (repairedInstantPDF (4 * 4) (1 / 20) (1 / 10)) Υ 3 =
        repairedOutageProb 4 4 (1 / 20) (1 / 20) (1 / 10) (1 / 10) Υ 3 ∧
      (μX.prod μY).real {p : ℝ × ℝ | p.1 * p.2 * Υ < 3} =
        repairedOutageProb 4 4 (1 / 20) (1 / 20) (1 / 10) (1 / 10) Υ 3 ∧
      (0 ≤ totalRepairedOutageProb 4 4 (1 / 10) (1 / 20) (1 / 20) (1 / 10) (1 / 10)
          1000 1 10 a 4 4 2 zeroPhase zeroPhase zeroPhase 3 ∧
        totalRepairedOutageProb 4 4 (1 / 10) (1 / 20) (1 / 20) (1 / 10) (1 / 10)
          1000 1 10 a 4 4 2 zeroPhase zeroPhase zeroPhase 3 ≤ 1) := by
  intro a zeroPhase Υ μX μY
  have hcorr : IsCorrelationMatrix a := isCorrelationMatrix_const_one 30
  have hΥ_pos : 0 < Υ := by
    change 0 < upsilonParam 1000 1 10 a 4 4 2 zeroPhase zeroPhase zeroPhase
    rw [upsilonParam_eq_normSq 1000 1 10 hcorr.nonneg (by norm_num) (by norm_num) 2
      zeroPhase zeroPhase zeroPhase]
    have hzeta : ∀ l s m : Fin 30,
        zetaTerm a 4 4 2 zeroPhase zeroPhase zeroPhase l s m = ((1 / 16 : ℝ) : ℂ) := by
      intro l s m
      rw [zetaTerm_def]
      unfold a zeroPhase
      simp only [mul_one, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      congr 1
      rw [show (1 : ℝ) * (4 * 4) ^ (-2 : ℝ) = (1 / 16 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    simp only [snrScale_def, hzeta, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    rw [show (30 : ℂ) * ((30 : ℂ) * ((30 : ℂ) * ((1 / 16 : ℝ) : ℂ))) =
        ((27000 / 16 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    positivity
  refine ⟨hcorr, hΥ_pos, ?_, ?_, ?_, ?_⟩
  · exact prop_two_displayed_outage_eq_integral 4 4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hΥ_pos (by norm_num)
  · exact prop_two_repaired_outage_eq_integral 4 4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hΥ_pos (by norm_num)
  · exact (prop_two_repaired_outage_prod_measure (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (0 : ℝ) < 1 / 20)
      (by norm_num : (1 / 10 : ℝ) ^ 2 < 1) (by norm_num : (1 / 10 : ℝ) ^ 2 < 1)
      hΥ_pos (by norm_num : (0 : ℝ) < 3)).2.2
  · exact totalRepairedOutageProb_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1000 1 10 a 4 4 2
      zeroPhase zeroPhase zeroPhase 3

end Papers.arxiv_2404_15074
