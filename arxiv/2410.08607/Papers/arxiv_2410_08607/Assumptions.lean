module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Xiang, Haifeng Wang, Jiayi Lv, Yujie
   Wang, Yuxue Wang, Yuxuan Ma, Jinchi Chen, "Riemannian Gradient Descent Method to Joint Blind
   Super-Resolution and Demixing in ISAC", arXiv:2410.08607 (v1),
   https://arxiv.org/abs/2410.08607. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08607.Algorithm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Incoherence Assumptions and Measurement Operator Norm Bounds

This module formalizes the theoretical assumptions of Section IV of `arXiv:2410.08607v1`
(`iccFIHT.tex`, lines 484–502) and their deterministic and
probabilistic consequences:

1. **Assumption IV.1 ($\mu_0$-incoherence, lines 486–494)**:
   - `IsMu0IncoherentDist F μ₀`: distributional $\mu_0$-incoherence condition
     $\mathbb{E}[\bm{b}] = \bm{0}$, $\mathbb{E}[\bm{b}\bm{b}^{\mathsf{H}}] = \bm{I}_s$, and
     $\max_{1 \le p \le s} |\bm{b}[p]| \le \sqrt{\mu_0}$ a.e. for $\bm{b} \sim F$, together with
     `IsMu0IncoherentDist.one_le_mu0` ($1 \le \mu_0$ whenever $s \ge 1$).
   - `HasMu0IncoherentColumns B μ₀`: realization-level entrywise bound
     $\|\bm{b}_{k,j}[p]\| \le \sqrt{\mu_0}$, implying the operator norm bounds
     $\|\mathcal{A}(\bm{X})\|_2 \le \sqrt{K \mu_0 s}\,\|\bm{X}\|_{\mathsf{F}}$,
     $\|\mathcal{A}\widetilde{\mathcal{G}}^*(\bm{Y})\|_2 \le
     \sqrt{K \mu_0 s}\,\|\bm{Y}\|_{\mathsf{F}}$, and
     $\|\widetilde{\mathcal{G}}\mathcal{A}^*(\bm{y})\|_{\mathsf{F}} \le
     \sqrt{K \mu_0 s}\,\|\bm{y}\|_2$.
   - `IsIIDMu0Codebook ℙ B F μ₀`: the full i.i.d. random codebook ensemble model in which the
     columns $\bm{b}_{k,j}$ of $\bm{B}_k^{\mathsf{H}}$ are independent and identically distributed
     with law $F$ satisfying `IsMu0IncoherentDist F μ₀`, together with almost-sure incoherence,
     slicewise and userwise independence, zero mean, and second-moment orthonormality.
2. **Assumption IV.2 ($\mu_1$-incoherence, lines 495–502)**:
   - `svdLeftBlock`, `HasMu1Incoherence`, and `HasMu1Incoherence.one_le_mu1`: blockwise and
     rowwise incoherence of the ground-truth singular vectors $\bm{U}_{k,\natural}$ and
     $\bm{V}_{k,\natural}$, and the lower bound $1 \le \mu_1$.
-/

public section

namespace Papers.arxiv_2410_08607

open scoped BigOperators Matrix ComplexConjugate

/-! ### 1. Assumption IV.1 ($\mu_0$-Incoherence) and Measurement Operator Norm Bounds -/

section Mu0Incoherence

/-- **Assumption IV.1 ($\mu_0$-incoherence distribution, `iccFIHT.tex`,
lines 486–494).**
A probability measure $F$ on $\mathbb{C}^s$ is $\mu_0$-incoherent if for $\bm{b} \sim F$:
$$\mathbb{E}[\bm{b}] = \bm{0}, \qquad \mathbb{E}[\bm{b}\bm{b}^{\mathsf{H}}] = \bm{I}_s, \qquad
\max_{1 \le p \le s} |\bm{b}[p]| \le \sqrt{\mu_0} \quad \text{a.e.}$$ -/
structure IsMu0IncoherentDist {s : ℕ}
    (F : MeasureTheory.Measure (Fin s → ℂ)) (μ₀ : ℝ) : Prop where
  isProb : MeasureTheory.IsProbabilityMeasure F
  mu0_nonneg : 0 ≤ μ₀
  mean_zero : ∀ p : Fin s, ∫ b, b p ∂F = 0
  cov_id : ∀ p q : Fin s, ∫ b, b p * star (b q) ∂F = if p = q then 1 else 0
  entry_le : ∀ᵐ b ∂F, ∀ p : Fin s, ‖b p‖ ≤ Real.sqrt μ₀

/-- Under Assumption IV.1, whenever $s \ge 1$ (`Nonempty (Fin s)`), the incoherence constant
satisfies $1 \le \mu_0$ because $1 = \mathbb{E}[|\bm{b}[p]|^2] \le \mu_0$. -/
theorem IsMu0IncoherentDist.one_le_mu0 {s : ℕ} [Nonempty (Fin s)]
    {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (hF : IsMu0IncoherentDist F μ₀) : 1 ≤ μ₀ := by
  have : MeasureTheory.IsProbabilityMeasure F := hF.isProb
  obtain ⟨p⟩ := ‹Nonempty (Fin s)›
  have hcov : ∫ b, b p * star (b p) ∂F = 1 := by
    simpa using hF.cov_id p p
  have hae : ∀ᵐ b ∂F, ‖b p * star (b p)‖ ≤ μ₀ := by
    filter_upwards [hF.entry_le] with b hb
    rw [norm_mul, norm_star, ← sq, ← Real.sq_sqrt hF.mu0_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb p) 2
  have hint := MeasureTheory.norm_integral_le_of_norm_le_const hae
  rw [hcov] at hint
  simpa using hint

/-- Realization-level $\mu_0$-incoherence of the codebook matrices
$\{\bm{B}_k\}_{k=1}^K \subset \mathbb{C}^{n \times s}$ (`iccFIHT.tex`, lines 486–494):
$\mu_0 \ge 0$ and every entry of every column $\bm{b}_{k,j}$ of $\bm{B}_k^{\mathsf{H}}$ satisfies
$|\bm{b}_{k,j}[p]| \le \sqrt{\mu_0}$. -/
@[expose] def HasMu0IncoherentColumns {K n s : ℕ}
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ) (μ₀ : ℝ) : Prop :=
  0 ≤ μ₀ ∧ ∀ (k : Fin K) (j : Fin n) (p : Fin s), ‖codebookVec (B k) j p‖ ≤ Real.sqrt μ₀

theorem hasMu0IncoherentColumns_def {K n s : ℕ}
    (B : Fin K → Matrix (Fin n) (Fin s) ℂ) (μ₀ : ℝ) :
    HasMu0IncoherentColumns B μ₀ ↔
      0 ≤ μ₀ ∧ ∀ (k : Fin K) (j : Fin n) (p : Fin s),
        ‖codebookVec (B k) j p‖ ≤ Real.sqrt μ₀ := Iff.rfl

@[simp, grind =]
theorem hasMu0IncoherentColumns_iff {K n s : ℕ}
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ} :
    HasMu0IncoherentColumns B μ₀ ↔
      0 ≤ μ₀ ∧ ∀ (k : Fin K) (j : Fin n) (p : Fin s),
        ‖codebookVec (B k) j p‖ ≤ Real.sqrt μ₀ := Iff.rfl

theorem HasMu0IncoherentColumns.mu0_nonneg {K n s : ℕ}
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hB : HasMu0IncoherentColumns B μ₀) : 0 ≤ μ₀ := hB.1

theorem HasMu0IncoherentColumns.norm_entry_le {K n s : ℕ}
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hB : HasMu0IncoherentColumns B μ₀) (k : Fin K) (j : Fin n) (p : Fin s) :
    ‖B k j p‖ ≤ Real.sqrt μ₀ := by
  have h := hB.2 k j p
  simpa [codebookVec_def] using h

theorem HasMu0IncoherentColumns.sum_norm_sq_le {K n s : ℕ}
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hB : HasMu0IncoherentColumns B μ₀) (k : Fin K) (j : Fin n) :
    ∑ p : Fin s, ‖B k j p‖ ^ 2 ≤ μ₀ * s := by
  calc ∑ p : Fin s, ‖B k j p‖ ^ 2
      ≤ ∑ _p : Fin s, (Real.sqrt μ₀) ^ 2 := by
        refine Finset.sum_le_sum fun p _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (hB.norm_entry_le k j p) 2
    _ = μ₀ * s := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sq_sqrt hB.mu0_nonneg, mul_comm]

/-- **Assumption IV.1 i.i.d. random codebook ensemble (`iccFIHT.tex`,
lines 486–494).**
The columns $\bm{b}_{k,j} = \mathrm{codebookVec}(\bm{B}_k(\omega), j)$ of
$\bm{B}_k(\omega)^{\mathsf{H}}$ for $k \in \{1, \dots, K\}$ and $j \in \{0, \dots, n - 1\}$ are
independent and identically distributed with law $F$, where $F$ satisfies
`IsMu0IncoherentDist F μ₀`. -/
structure IsIIDMu0Codebook {Ω : Type*} [MeasurableSpace Ω] (ℙ : MeasureTheory.Measure Ω)
    {K n s : ℕ} (B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ)
    (F : MeasureTheory.Measure (Fin s → ℂ)) (μ₀ : ℝ) : Prop where
  isProb : MeasureTheory.IsProbabilityMeasure ℙ
  dist : IsMu0IncoherentDist F μ₀
  measurable : ∀ (k : Fin K) (j : Fin n), Measurable (fun ω ↦ codebookVec (B ω k) j)
  indep : ProbabilityTheory.iIndepFun
    (fun (kj : Fin K × Fin n) ω ↦ codebookVec (B ω kj.1) kj.2) ℙ
  ident : ∀ (k : Fin K) (j : Fin n),
    MeasureTheory.Measure.map (fun ω ↦ codebookVec (B ω k) j) ℙ = F

/-- Almost-everywhere entrywise bound $|\bm{b}_{k,j}[p]| \le \sqrt{\mu_0}$ for each column
$(k, j)$ of an i.i.d. $\mu_0$-incoherent codebook. -/
theorem IsIIDMu0Codebook.ae_entry_le {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {K n s : ℕ}
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ}
    {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (h : IsIIDMu0Codebook ℙ B F μ₀) (k : Fin K) (j : Fin n) :
    ∀ᵐ ω ∂ℙ, ∀ p : Fin s, ‖codebookVec (B ω k) j p‖ ≤ Real.sqrt μ₀ := by
  have hmap : ∀ᵐ b ∂(MeasureTheory.Measure.map (fun ω ↦ codebookVec (B ω k) j) ℙ),
      ∀ p : Fin s, ‖b p‖ ≤ Real.sqrt μ₀ := by
    rw [h.ident k j]
    exact h.dist.entry_le
  exact MeasureTheory.ae_of_ae_map (h.measurable k j).aemeasurable hmap

/-- Almost surely, a realization of an i.i.d. $\mu_0$-incoherent codebook satisfies
`HasMu0IncoherentColumns (B ω) μ₀`. -/
theorem IsIIDMu0Codebook.ae_hasMu0IncoherentColumns {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {K n s : ℕ}
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ}
    {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (h : IsIIDMu0Codebook ℙ B F μ₀) :
    ∀ᵐ ω ∂ℙ, HasMu0IncoherentColumns (B ω) μ₀ := by
  have hall : ∀ᵐ ω ∂ℙ, ∀ (k : Fin K) (j : Fin n) (p : Fin s),
      ‖codebookVec (B ω k) j p‖ ≤ Real.sqrt μ₀ := by
    rw [Filter.eventually_all]
    intro k
    rw [Filter.eventually_all]
    intro j
    exact h.ae_entry_le k j
  filter_upwards [hall] with ω hω
  exact hasMu0IncoherentColumns_iff.mpr ⟨h.dist.mu0_nonneg, hω⟩

/-- Slicewise mutual independence across sample indices $j \in \{0, \dots, n - 1\}$: the
$K$-tuples of codebook vectors $(\bm{b}_{k,j})_{k=1}^K$ are mutually independent in $j$. -/
theorem IsIIDMu0Codebook.indep_slice {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {K n s : ℕ}
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ}
    {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (h : IsIIDMu0Codebook ℙ B F μ₀) :
    ProbabilityTheory.iIndepFun
      (fun (j : Fin n) ω ↦ fun (k : Fin K) ↦ codebookVec (B ω k) j) ℙ := by
  have : MeasureTheory.IsProbabilityMeasure ℙ := h.isProb
  let S : Fin n → Finset (Fin K × Fin n) := fun j ↦ Finset.univ.image (fun k : Fin K ↦ (k, j))
  have hS_disj : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → Disjoint (S j₁) (S j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hx₁ hx₂
    obtain ⟨k₁, rfl⟩ := hx₁
    obtain ⟨k₂, hk₂⟩ := hx₂
    exact hne (Prod.mk.inj hk₂).2.symm
  refine ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun T sets hsets ↦ ?_
  induction T using Finset.induction with
  | empty => simp
  | insert j₀ T' hj₀ ih =>
    have hdisj : Disjoint (S j₀) (T'.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun j hj ↦ hS_disj j₀ j fun heq ↦ hj₀ (heq ▸ hj)
    have hind_two := h.indep.indepFun_finset (S j₀) (T'.biUnion S) hdisj
      fun kj ↦ h.measurable kj.1 kj.2
    let Φ₀ : ((u : S j₀) → Fin s → ℂ) → (Fin K → Fin s → ℂ) :=
      fun f k ↦ f ⟨(k, j₀), Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
    have hΦ₀ : Measurable Φ₀ :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    let Φ₁ : ((v : T'.biUnion S) → Fin s → ℂ) → ((j : T') → Fin K → Fin s → ℂ) :=
      fun g j k ↦ g ⟨(k, j.1), Finset.mem_biUnion.mpr
        ⟨j.1, j.2, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩⟩
    have hΦ₁ : Measurable Φ₁ :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    let E : Set ((j : T') → Fin K → Fin s → ℂ) := Set.univ.pi fun j : T' ↦ sets j.1
    have hE : MeasurableSet E :=
      MeasurableSet.univ_pi fun j ↦ hsets j.1 (Finset.mem_insert_of_mem j.2)
    have hmul := (hind_two.comp hΦ₀ hΦ₁).measure_inter_preimage_eq_mul (sets j₀) E
      (hsets j₀ (Finset.mem_insert_self j₀ T')) hE
    have hpre0 : (Φ₀ ∘ fun ω (u : S j₀) ↦ codebookVec (B ω u.1.1) u.1.2) ⁻¹' sets j₀ =
        (fun ω k ↦ codebookVec (B ω k) j₀) ⁻¹' sets j₀ := rfl
    have hpre1 : (Φ₁ ∘ fun ω (v : T'.biUnion S) ↦ codebookVec (B ω v.1.1) v.1.2) ⁻¹' E =
        ⋂ j ∈ T', (fun ω k ↦ codebookVec (B ω k) j) ⁻¹' sets j := by
      ext ω
      simp [E, Φ₁]
    rw [hpre0, hpre1] at hmul
    rw [Finset.set_biInter_insert, Finset.prod_insert hj₀, hmul,
      ih (fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj))]

/-- Userwise mutual independence at a fixed sample index $j \in \{0, \dots, n - 1\}$: the
codebook vectors $(\bm{b}_{k,j})_{k=1}^K$ are mutually independent in $k$. -/
theorem IsIIDMu0Codebook.indep_user {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {K n s : ℕ}
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ}
    {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (h : IsIIDMu0Codebook ℙ B F μ₀) (j : Fin n) :
    ProbabilityTheory.iIndepFun (fun (k : Fin K) ω ↦ codebookVec (B ω k) j) ℙ :=
  h.indep.precomp fun _ _ hkk ↦ (Prod.mk.inj hkk).1

/-- Zero-mean identity for every entry of every codebook column:
$\mathbb{E}[\bm{b}_{k,j}[p]] = 0$. -/
theorem IsIIDMu0Codebook.integral_codebookVec {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {K n s : ℕ}
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ}
    {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (h : IsIIDMu0Codebook ℙ B F μ₀) (k : Fin K) (j : Fin n) (p : Fin s) :
    ∫ ω, codebookVec (B ω k) j p ∂ℙ = 0 := by
  have hmap := MeasureTheory.integral_map (μ := ℙ) (h.measurable k j).aemeasurable
    (f := fun b : Fin s → ℂ ↦ b p) (measurable_pi_apply p).aestronglyMeasurable
  rw [h.ident k j, h.dist.mean_zero p] at hmap
  exact hmap.symm

/-- Second-moment orthonormality for codebook columns at the same sample index $j$:
$\mathbb{E}[\bm{b}_{k,j}[p]\,\overline{\bm{b}_{l,j}[q]}] = \delta_{k,l}\,\delta_{p,q}$. -/
theorem IsIIDMu0Codebook.integral_codebookVec_mul_star {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {K n s : ℕ}
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ}
    {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (h : IsIIDMu0Codebook ℙ B F μ₀) (k l : Fin K) (j : Fin n) (p q : Fin s) :
    ∫ ω, codebookVec (B ω k) j p * star (codebookVec (B ω l) j q) ∂ℙ =
      if k = l ∧ p = q then 1 else 0 := by
  by_cases hkl : k = l
  · subst hkl
    have hcont : Continuous (fun b : Fin s → ℂ ↦ b p * star (b q)) :=
      (continuous_apply p).mul (continuous_star.comp (continuous_apply q))
    have hmap := MeasureTheory.integral_map (μ := ℙ) (h.measurable k j).aemeasurable
      (f := fun b : Fin s → ℂ ↦ b p * star (b q)) hcont.aestronglyMeasurable
    rw [h.ident k j, h.dist.cov_id p q] at hmap
    simpa using hmap.symm
  · have hind : ProbabilityTheory.IndepFun (fun ω ↦ codebookVec (B ω k) j p)
        (fun ω ↦ star (codebookVec (B ω l) j q)) ℙ :=
      ((h.indep_user j).indepFun hkl).comp
        (measurable_pi_apply p) (continuous_star.measurable.comp (measurable_pi_apply q))
    have hX : MeasureTheory.AEStronglyMeasurable (fun ω ↦ codebookVec (B ω k) j p) ℙ :=
      ((measurable_pi_apply p).comp (h.measurable k j)).aestronglyMeasurable
    have hY : MeasureTheory.AEStronglyMeasurable (fun ω ↦ star (codebookVec (B ω l) j q)) ℙ :=
      ((continuous_star.measurable.comp (measurable_pi_apply q)).comp
        (h.measurable l j)).aestronglyMeasurable
    rw [hind.integral_fun_mul_eq_mul_integral hX hY, h.integral_codebookVec k j p, zero_mul]
    simp [hkl]

/-- Second-moment orthonormality for matrix entries at the same sample index $j$:
$\mathbb{E}[B_k[j, p]\,\overline{B_l[j, q]}] = \delta_{k,l}\,\delta_{p,q}$. -/
theorem IsIIDMu0Codebook.integral_entry_mul_star {Ω : Type*} [MeasurableSpace Ω]
    {ℙ : MeasureTheory.Measure Ω} {K n s : ℕ}
    {B : Ω → Fin K → Matrix (Fin n) (Fin s) ℂ}
    {F : MeasureTheory.Measure (Fin s → ℂ)} {μ₀ : ℝ}
    (h : IsIIDMu0Codebook ℙ B F μ₀) (k l : Fin K) (j : Fin n) (p q : Fin s) :
    ∫ ω, B ω k j p * star (B ω l j q) ∂ℙ = if k = l ∧ p = q then 1 else 0 := by
  have heq : (fun ω ↦ B ω k j p * star (B ω l j q)) =
      fun ω ↦ starRingEnd ℂ (codebookVec (B ω k) j p * star (codebookVec (B ω l) j q)) := by
    funext ω
    rw [← Complex.star_def, codebookVec_apply, codebookVec_apply, star_mul', star_star, star_star,
      mul_comm]
  rw [heq, integral_conj, h.integral_codebookVec_mul_star k l j p q]
  split_ifs <;> simp

open scoped Matrix.Norms.Frobenius in
/-- Expansion of the squared Frobenius norm as the sum of squared entry norms. -/
theorem frobenius_norm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_two,
    ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)]
  norm_num

open scoped Matrix.Norms.Frobenius in
/-- Under $\mu_0$-incoherence, each single-user measurement operator $\mathcal{A}_k$ satisfies
$\|\mathcal{A}_k(\bm{X}_k)\|_2^2 \le \mu_0 s \|\bm{X}_k\|_{\mathsf{F}}^2$. -/
theorem vecL2NormSq_measOp_le {K n s : ℕ}
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hB : HasMu0IncoherentColumns B μ₀) (k : Fin K) (X_k : Matrix (Fin s) (Fin n) ℂ) :
    vecL2NormSq (measOp (B k) X_k) ≤ μ₀ * s * ‖X_k‖ ^ 2 := by
  rw [vecL2NormSq_def, frobenius_norm_sq_eq_sum]
  calc ∑ j : Fin n, ‖measOp (B k) X_k j‖ ^ 2
      ≤ ∑ j : Fin n, (μ₀ * s) * ∑ p : Fin s, ‖X_k p j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [measOp_apply]
        have h1 : ‖∑ p : Fin s, B k j p * X_k p j‖ ≤ ∑ p : Fin s, ‖B k j p‖ * ‖X_k p j‖ := by
          refine (norm_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun p _ ↦ by rw [norm_mul]
        have h2 : (∑ p : Fin s, ‖B k j p‖ * ‖X_k p j‖) ^ 2 ≤
            (∑ p : Fin s, ‖B k j p‖ ^ 2) * ∑ p : Fin s, ‖X_k p j‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p ↦ ‖B k j p‖) (fun p ↦ ‖X_k p j‖)
        calc ‖∑ p : Fin s, B k j p * X_k p j‖ ^ 2
            ≤ (∑ p : Fin s, ‖B k j p‖ * ‖X_k p j‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ ≤ (∑ p : Fin s, ‖B k j p‖ ^ 2) * ∑ p : Fin s, ‖X_k p j‖ ^ 2 := h2
          _ ≤ (μ₀ * s) * ∑ p : Fin s, ‖X_k p j‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (hB.sum_norm_sq_le k j)
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = μ₀ * s * ∑ p : Fin s, ∑ j : Fin n, ‖X_k p j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]

/-- Under $\mu_0$-incoherence, the joint measurement operator $\mathcal{A}$ satisfies
$\|\mathcal{A}(\bm{X})\|_2^2 \le K \mu_0 s \|\bm{X}\|_{\mathsf{F}}^2$. -/
theorem vecL2NormSq_jointMeasOp_le {K n s : ℕ}
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hB : HasMu0IncoherentColumns B μ₀)
    (X : Fin K → Matrix (Fin s) (Fin n) ℂ) :
    vecL2NormSq (jointMeasOp B X) ≤ K * μ₀ * s * prodFrobNormSq X := by
  open scoped Matrix.Norms.Frobenius in
  rw [vecL2NormSq_def, prodFrobNormSq_def]
  calc ∑ j : Fin n, ‖jointMeasOp B X j‖ ^ 2
      ≤ ∑ j : Fin n, (K : ℝ) * ∑ k : Fin K, ‖measOp (B k) (X k) j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [jointMeasOp_apply]
        have h1 : ‖∑ k : Fin K, measOp (B k) (X k) j‖ ≤
            ∑ k : Fin K, 1 * ‖measOp (B k) (X k) j‖ := by
          simpa using norm_sum_le Finset.univ (fun k ↦ measOp (B k) (X k) j)
        have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin K ↦ (1 : ℝ))
          (fun k : Fin K ↦ ‖measOp (B k) (X k) j‖)
        have hcard : ∑ _k : Fin K, (1 : ℝ) ^ 2 = (K : ℝ) := by simp
        rw [hcard] at h2
        exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    _ = (K : ℝ) * ∑ k : Fin K, vecL2NormSq (measOp (B k) (X k)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        rfl
    _ ≤ (K : ℝ) * ∑ k : Fin K, (μ₀ * s * ‖X k‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ ↦ vecL2NormSq_measOp_le hB k (X k)) (Nat.cast_nonneg K)
    _ = K * μ₀ * s * ∑ k : Fin K, ‖X k‖ ^ 2 := by
        rw [← Finset.mul_sum]
        ring

/-- Under $\mu_0$-incoherence,
$\|\mathcal{A}(\bm{X})\|_2 \le \sqrt{K \mu_0 s}\,\|\bm{X}\|_{\mathsf{F}}$
(`iccFIHT.tex`, line 750). -/
theorem vecL2Norm_jointMeasOp_le {K n s : ℕ}
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hB : HasMu0IncoherentColumns B μ₀)
    (X : Fin K → Matrix (Fin s) (Fin n) ℂ) :
    vecL2Norm (jointMeasOp B X) ≤ Real.sqrt (K * μ₀ * s) * prodFrobNorm X := by
  have hKμs : 0 ≤ (K : ℝ) * μ₀ * s := by
    positivity [hB.mu0_nonneg]
  refine (sq_le_sq₀ (vecL2Norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (prodFrobNorm_nonneg _))).mp ?_
  rw [vecL2Norm_sq, mul_pow, Real.sq_sqrt hKμs, prodFrobNorm_sq]
  exact vecL2NormSq_jointMeasOp_le hB X

/-- Operator norm bound for $\mathcal{A}\widetilde{\mathcal{G}}^*$ (`iccFIHT.tex`, lines 657, 728):
under $\mu_0$-incoherence,
$$\|\mathcal{A}\widetilde{\mathcal{G}}^*(\bm{Y})\|_2 \le
\sqrt{K \mu_0 s}\,\|\bm{Y}\|_{\mathsf{F}}.$$ -/
theorem vecL2Norm_jointMeasOp_normHankelAdjoint_le {K n s n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hB : HasMu0IncoherentColumns B μ₀)
    (Y : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ) :
    vecL2Norm (jointMeasOp B (fun k ↦ normHankelAdjoint n (Y k))) ≤
      Real.sqrt (K * μ₀ * s) * prodFrobNorm Y := by
  open scoped Matrix.Norms.Frobenius in
  refine (vecL2Norm_jointMeasOp_le hB _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine (sq_le_sq₀ (prodFrobNorm_nonneg _) (prodFrobNorm_nonneg _)).mp ?_
  rw [prodFrobNorm_sq, prodFrobNorm_sq, prodFrobNormSq_def, prodFrobNormSq_def]
  refine Finset.sum_le_sum fun k _ ↦
    pow_le_pow_left₀ (norm_nonneg _)
      (frobenius_norm_normHankelAdjoint_le hn₁ hn₂ hn (Y k)) 2

/-- Adjoint operator norm bound for $\mathcal{A}^*$ under $\mu_0$-incoherence:
$\|\mathcal{A}^*(\bm{y})\|_{\mathsf{F}} \le \sqrt{K \mu_0 s}\,\|\bm{y}\|_2$. -/
theorem prodFrobNorm_jointMeasAdjoint_le {K n s : ℕ}
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hB : HasMu0IncoherentColumns B μ₀) (y : Fin n → ℂ) :
    prodFrobNorm (jointMeasAdjoint B y) ≤ Real.sqrt (K * μ₀ * s) * vecL2Norm y := by
  open scoped Matrix.Norms.Frobenius in
  have hKμs : 0 ≤ (K : ℝ) * μ₀ * s := by positivity [hB.mu0_nonneg]
  refine (sq_le_sq₀ (prodFrobNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (vecL2Norm_nonneg _))).mp ?_
  rw [prodFrobNorm_sq, mul_pow, Real.sq_sqrt hKμs, vecL2Norm_sq, prodFrobNormSq_def,
    vecL2NormSq_def]
  calc ∑ k : Fin K, ‖jointMeasAdjoint B y k‖ ^ 2
      ≤ ∑ _k : Fin K, (μ₀ * s * ∑ j : Fin n, ‖y j‖ ^ 2) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [jointMeasAdjoint_apply, frobenius_norm_sq_eq_sum, Finset.sum_comm]
        calc ∑ j : Fin n, ∑ p : Fin s, ‖measAdjoint (B k) y p j‖ ^ 2
            = ∑ j : Fin n, (∑ p : Fin s, ‖B k j p‖ ^ 2) * ‖y j‖ ^ 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [measAdjoint_apply, norm_mul, norm_star, mul_pow, mul_comm]
          _ ≤ ∑ j : Fin n, (μ₀ * s) * ‖y j‖ ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_right (hB.sum_norm_sq_le k j) (sq_nonneg _)
          _ = μ₀ * s * ∑ j : Fin n, ‖y j‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = K * μ₀ * s * ∑ j : Fin n, ‖y j‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Adjoint operator norm bound for $\widetilde{\mathcal{G}}\mathcal{A}^*$ under
$\mu_0$-incoherence:
$\|\widetilde{\mathcal{G}}\mathcal{A}^*(\bm{y})\|_{\mathsf{F}} \le
\sqrt{K \mu_0 s}\,\|\bm{y}\|_2$. -/
theorem prodFrobNorm_normHankelLift_jointMeasAdjoint_le {K n s n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1)
    {B : Fin K → Matrix (Fin n) (Fin s) ℂ} {μ₀ : ℝ}
    (hB : HasMu0IncoherentColumns B μ₀) (y : Fin n → ℂ) :
    prodFrobNorm (fun k ↦ normHankelLift hn (jointMeasAdjoint B y k)) ≤
      Real.sqrt (K * μ₀ * s) * vecL2Norm y := by
  open scoped Matrix.Norms.Frobenius in
  have heq : prodFrobNorm (fun k ↦ normHankelLift hn (jointMeasAdjoint B y k)) =
      prodFrobNorm (jointMeasAdjoint B y) := by
    simp only [prodFrobNorm_def, prodFrobNormSq_def, frobenius_norm_normHankelLift hn₁ hn₂ hn]
  rw [heq]
  exact prodFrobNorm_jointMeasAdjoint_le hB y

end Mu0Incoherence

/-! ### 2. Assumption IV.2 ($\mu_1$-Incoherence of Target Hankel Matrices) -/

section Mu1Incoherence

/-- The $j$-th $s \times r$ block $\bm{U}_{k,\natural,j} = \bm{U}_{k,\natural}[j s : (j+1)s - 1, :]$
of the left singular factor $\bm{U}_{k,\natural} \in \mathbb{C}^{s n_1 \times r}$
(`iccFIHT.tex`, line 497). -/
def svdLeftBlock {n₁ s r : ℕ} (U : Matrix (Fin n₁ × Fin s) (Fin r) ℂ) (j : Fin n₁) :
    Matrix (Fin s) (Fin r) ℂ :=
  fun p q ↦ U (j, p) q

theorem svdLeftBlock_def {n₁ s r : ℕ} (U : Matrix (Fin n₁ × Fin s) (Fin r) ℂ) (j : Fin n₁) :
    svdLeftBlock U j = fun p q ↦ U (j, p) q := by rfl

@[simp, grind =]
theorem svdLeftBlock_apply {n₁ s r : ℕ} (U : Matrix (Fin n₁ × Fin s) (Fin r) ℂ)
    (j : Fin n₁) (p : Fin s) (q : Fin r) :
    svdLeftBlock U j p q = U (j, p) q := by rfl

open scoped Matrix.Norms.Frobenius in
/-- **Assumption IV.2 ($\mu_1$-incoherence, `iccFIHT.tex`, lines 495–502).**
For each $k \in \{1, \dots, K\}$, the positive compact SVD
$\bm{Z}_{k,\natural} = \bm{U}_{k,\natural}\bm{\Sigma}_{k,\natural}\bm{V}_{k,\natural}^{\mathsf{H}}$
satisfies
$$\max_{0 \le j \le n_1 - 1} \|\bm{U}_{k,\natural,j}\|_{\mathsf{F}}^2 \le \frac{\mu_1 r}{n}
\quad \text{and} \quad
\max_{0 \le \ell \le n_2 - 1} \|\bm{e}_\ell^{\mathsf{T}} \bm{V}_{k,\natural}\|_2^2 \le
\frac{\mu_1 r}{n}$$
for some positive constant $\mu_1 > 0$. -/
structure HasMu1Incoherence {K s n₁ n₂ r : ℕ} (n : ℕ)
    (U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ)
    (σ : Fin K → Fin r → ℝ)
    (V : Fin K → Matrix (Fin n₂) (Fin r) ℂ)
    (Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ)
    (μ₁ : ℝ) : Prop where
  mu1_pos : 0 < μ₁
  isSVD : ∀ k : Fin K, IsPosCompactSVD (U k) (σ k) (V k) (Z_nat k)
  left_block_le : ∀ (k : Fin K) (j : Fin n₁),
    ‖svdLeftBlock (U k) j‖ ^ 2 ≤ μ₁ * r / n
  right_row_le : ∀ (k : Fin K) (ℓ : Fin n₂),
    vecL2NormSq (fun q : Fin r ↦ V k ℓ q) ≤ μ₁ * r / n

open scoped Matrix.Norms.Frobenius in
/-- Under Assumption IV.2, whenever $n_1, n_2 > 0$, $n_1 + n_2 = n + 1$, $K \ge 1$, and $r \ge 1$,
the incoherence constant satisfies $1 \le \mu_1$. -/
theorem HasMu1Incoherence.one_le_mu1 {K s n₁ n₂ r n : ℕ}
    [Nonempty (Fin K)] [Nonempty (Fin r)]
    {U : Fin K → Matrix (Fin n₁ × Fin s) (Fin r) ℂ}
    {σ : Fin K → Fin r → ℝ}
    {V : Fin K → Matrix (Fin n₂) (Fin r) ℂ}
    {Z_nat : Fin K → Matrix (Fin n₁ × Fin s) (Fin n₂) ℂ}
    {μ₁ : ℝ}
    (h : HasMu1Incoherence n U σ V Z_nat μ₁)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ + n₂ = n + 1) :
    1 ≤ μ₁ := by
  obtain ⟨k⟩ := ‹Nonempty (Fin K)›
  have hU_iso : (U k)ᴴ * U k = 1 := (isPosCompactSVD_iff _ _ _ _).mp (h.isSVD k) |>.1
  have hnorm_U : ‖U k‖ ^ 2 = (r : ℝ) := by
    rw [← frobInner_self_re, frobInner_def, hU_iso, Matrix.trace_one, Fintype.card_fin,
      Complex.natCast_re]
  have hsum_eq : ∑ j : Fin n₁, ‖svdLeftBlock (U k) j‖ ^ 2 = ‖U k‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [frobenius_norm_sq_eq_sum]
    simp only [svdLeftBlock_apply]
  have hsum_le : ∑ j : Fin n₁, ‖svdLeftBlock (U k) j‖ ^ 2 ≤ (n₁ : ℝ) * (μ₁ * r / n) := by
    calc ∑ j : Fin n₁, ‖svdLeftBlock (U k) j‖ ^ 2
        ≤ ∑ _j : Fin n₁, (μ₁ * r / n) :=
          Finset.sum_le_sum fun j _ ↦ h.left_block_le k j
      _ = (n₁ : ℝ) * (μ₁ * r / n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr_pos_nat : 0 < r := by
    have hcard : 0 < Fintype.card (Fin r) := Fintype.card_pos_iff.mpr ‹Nonempty (Fin r)›
    rwa [Fintype.card_fin] at hcard
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr_pos_nat
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos_nat
  have hn₁_le_n : (n₁ : ℝ) ≤ n := by exact_mod_cast (show n₁ ≤ n by omega)
  have hbound : (r : ℝ) ≤ (n₁ : ℝ) * (μ₁ * r / n) := by
    linarith [hnorm_U, hsum_eq, hsum_le]
  have hmul : (r : ℝ) * n ≤ (n₁ : ℝ) * (μ₁ * r) := by
    have h1 := mul_le_mul_of_nonneg_right hbound hn_pos.le
    have h2 : (n₁ : ℝ) * (μ₁ * r / n) * n = (n₁ : ℝ) * (μ₁ * r) := by
      field_simp [hn_pos.ne']
    linarith
  have hn_le : (n : ℝ) ≤ (n₁ : ℝ) * μ₁ := by
    have h3 : (r : ℝ) * n ≤ (r : ℝ) * ((n₁ : ℝ) * μ₁) := by linarith
    exact le_of_mul_le_mul_left h3 hr_pos
  have hn_le_nμ : (n : ℝ) ≤ n * μ₁ :=
    hn_le.trans (mul_le_mul_of_nonneg_right hn₁_le_n h.mu1_pos.le)
  have h4 : (n : ℝ) * 1 ≤ n * μ₁ := by linarith
  exact le_of_mul_le_mul_left h4 hn_pos

end Mu1Incoherence

end Papers.arxiv_2410_08607
