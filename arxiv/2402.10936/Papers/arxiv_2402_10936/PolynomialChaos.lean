module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Calos García-Marino, Carmen
   Calvo-Jurado, Enrique García-Macías, "Sparse Polynomial Chaos Expansion for Universal
   Stochastic Kriging", arXiv:2402.10936 (v1), https://arxiv.org/abs/2402.10936, DOI:
   https://doi.org/10.1016/j.cam.2024.115794. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Parseval

/-!
# Polynomial Chaos Expansion and Hyperbolic Truncation (`arXiv:2402.10936v1`)

Formalizes the polynomial chaos expansion (PCE) foundations from Section 3.1
of J. C. García-Merino, C. Calvo-Jurado, and E. García-Macías, *Sparse Polynomial Chaos Expansion
for Universal Stochastic Kriging* (`arXiv:2402.10936v1`,
`aa_R_manuscript_clean.tex`, lines 202–217): multi-index total
degree and hyperbolic truncation index sets, the exact stars-and-bars basis cardinality formula,
monotonicity and univariate collapse of hyperbolic truncation for small $q$, multivariate
orthonormal Hermite and Legendre chaos bases, $L^2(\gamma^M)$ Parseval and expansion bridges,
$L^2([-1, 1]^M)$ orthonormality, and concrete multidimensional witnesses.

## Main declarations (`namespace Papers.arxiv_2402_10936`)

* **Multi-index degree & truncation sets**: `multiDeg`, `multiDeg_def`, `multiDeg_zero`,
  `totalDegreeIndexSet`, `totalDegreeIndexSet_def`, `mem_totalDegreeIndexSet_iff`, `qQuasiNorm`,
  `qQuasiNorm_def`, `qQuasiNorm_nonneg`, `qQuasiNorm_zero`, `qQuasiNorm_one`,
  `hyperbolicIndexSet`, `hyperbolicIndexSet_def`, `mem_hyperbolicIndexSet_iff`,
  `hyperbolicIndexSet_one_eq_totalDegreeIndexSet`.
* **Cardinality & hyperbolic sparsity**: `card_totalDegreeIndexSet`, `qQuasiNorm_antitone`,
  `hyperbolicIndexSet_mono_q`, `hyperbolicIndexSet_subset_totalDegreeIndexSet`,
  `card_filter_ne_zero_le_one_of_mem_hyperbolicIndexSet`,
  `card_filter_ne_zero_le_one_of_mem_hyperbolicIndexSet_of_lt_log`.
* **Multivariate PCE bases & expansions**: `hermitePCEBasis`, `hermitePCEBasis_def`,
  `hermitePCEBasis_zero`, `continuous_hermitePCEBasis`, `legendrePCEBasis`, `legendrePCEBasis_def`,
  `legendrePCEBasis_zero`, `continuous_legendrePCEBasis`, `abs_legendrePCEBasis_le`,
  `pceExpansion`, `pceExpansion_def`, `pceExpansion_empty`, `pceExpansion_insert`,
  `memLp_hermitePCEBasis`, `integrable_hermitePCEBasis_mul`, `integral_hermitePCEBasis_mul`,
  `integral_pceExpansion_hermite`, `integral_sq_pceExpansion_hermite`,
  `gaussianHermitePiBasis_repr_eq_integral_hermitePCE`, `hasSum_hermitePCE_expansion`,
  `tsum_hermitePCE_norm_sq`, `tendsto_totalDegree_hermitePCE`, `coeFn_sum_gaussianHermitePiBasis`,
  `integrable_legendrePCEBasis_mul`, `integral_legendrePCEBasis_mul`,
  `integral_pceExpansion_legendre`, `integral_sq_pceExpansion_legendre`.
* **Witnesses**: `card_totalDegreeIndexSet_two_five`, `card_totalDegreeIndexSet_three_four`,
  `mem_totalDegreeIndexSet_two_five_three_two`, `notMem_hyperbolicIndexSet_two_five_four_fifths`,
  `notMem_hyperbolicIndexSet_two_two_half`, `mem_hyperbolicIndexSet_two_two_half_two_zero`.

## Source correspondence

* `aa_R_manuscript_clean.tex`, Section 3.1 (`\label{PCE_sec}`,
  lines 202–217):
  - `\label{expansion}`: `hermitePCEBasis`, `legendrePCEBasis`, `integral_hermitePCEBasis_mul`,
    `gaussianHermitePiBasis_repr_eq_integral_hermitePCE`, `hasSum_hermitePCE_expansion`,
    `tsum_hermitePCE_norm_sq`, `integral_legendrePCEBasis_mul`.
  - `\label{stability}`: `multiDeg`, `totalDegreeIndexSet`, `card_totalDegreeIndexSet`.
  - Hyperbolic truncation `\mathcal{A}^{M,p,q}` (line 216): `qQuasiNorm`, `hyperbolicIndexSet`,
    `hyperbolicIndexSet_mono_q`, `hyperbolicIndexSet_subset_totalDegreeIndexSet`,
    `card_filter_ne_zero_le_one_of_mem_hyperbolicIndexSet`,
    `card_filter_ne_zero_le_one_of_mem_hyperbolicIndexSet_of_lt_log`.
  - `\label{PCE}` (line 231): `pceExpansion`, `tendsto_totalDegree_hermitePCE`.

## Formalization Notes

None.

## Formalization notes

* Line 216 writes `$\mathcal{A}^{M,p,q} = \{\boldsymbol{\alpha} \in \mathbb{N} : \dots\}$` with
  $\mathbb{N}$ in place of $\mathbb{N}^M$; for $q \in (0, 1)$, $\|\boldsymbol{\alpha}\|_q$ is a
  quasi-norm (`qQuasiNorm`), and univariate collapse holds sharply when $0 < q$ and $p^q < 2$
  (`card_filter_ne_zero_le_one_of_mem_hyperbolicIndexSet`).
* Line 208 discusses infinite PCE expansions on deterministic simulators; in the Hilbert-space
  setting formalized here, unconditional $L^2(\gamma^M)$ expansion holds for all
  $f \in L^2(\gamma^M)$ (`hasSum_hermitePCE_expansion`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2402_10936

/-! ### 1. Multi-Index Total Degree and Hyperbolic Truncation Sets -/

section TruncationSets
/-- Total degree $|\alpha| = \sum_{i=1}^M \alpha_i$ of a multi-index
$\alpha : \mathrm{Fin}\, M \to \mathbb{N}$. -/
def multiDeg {M : ℕ} (α : Fin M → ℕ) : ℕ := ∑ i : Fin M, α i
theorem multiDeg_def {M : ℕ} (α : Fin M → ℕ) : multiDeg α = ∑ i : Fin M, α i := rfl
/-- The zero multi-index has total degree `0`. -/
@[simp, grind =]
theorem multiDeg_zero {M : ℕ} : multiDeg (0 : Fin M → ℕ) = 0 := by simp [multiDeg_def]

/-- Total-degree polynomial chaos truncation index set
$\mathcal{A}^{M, p} = \{\alpha \in \mathbb{N}^M : |\alpha| \le p\}$. -/
def totalDegreeIndexSet (M p : ℕ) : Finset (Fin M → ℕ) :=
  (Fintype.piFinset fun _ : Fin M ↦ Finset.range (p + 1)).filter (fun α ↦ multiDeg α ≤ p)
theorem totalDegreeIndexSet_def (M p : ℕ) :
    totalDegreeIndexSet M p =
      (Fintype.piFinset fun _ : Fin M ↦ Finset.range (p + 1)).filter (fun α ↦ multiDeg α ≤ p) :=
  rfl
/-- Membership characterization for `totalDegreeIndexSet`:
$\alpha \in \mathcal{A}^{M, p} \iff |\alpha| \le p$. -/
@[simp, grind =]
theorem mem_totalDegreeIndexSet_iff {M p : ℕ} {α : Fin M → ℕ} :
    α ∈ totalDegreeIndexSet M p ↔ multiDeg α ≤ p := by
  rw [totalDegreeIndexSet_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hi : α i ≤ multiDeg α := by
    rw [multiDeg_def]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- The $q$-quasi-norm $\|\alpha\|_q = \left(\sum_{i=1}^M \alpha_i^q\right)^{1/q}$ on
nonnegative integer multi-indices $\alpha : \mathrm{Fin}\, M \to \mathbb{N}$, guarding zero
coordinates explicitly so every zero term contributes `0` regardless of `q`. -/
noncomputable def qQuasiNorm {M : ℕ} (q : ℝ) (α : Fin M → ℕ) : ℝ :=
  (∑ i : Fin M, if α i = 0 then (0 : ℝ) else (α i : ℝ) ^ q) ^ (1 / q)
theorem qQuasiNorm_def {M : ℕ} (q : ℝ) (α : Fin M → ℕ) :
    qQuasiNorm q α = (∑ i : Fin M, if α i = 0 then (0 : ℝ) else (α i : ℝ) ^ q) ^ (1 / q) := rfl
private lemma qQuasiNorm_eq_sum_rpow {M : ℕ} {q : ℝ} (hq : 0 < q) (α : Fin M → ℕ) :
    qQuasiNorm q α = (∑ i : Fin M, (α i : ℝ) ^ q) ^ (1 / q) := by
  rw [qQuasiNorm_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hn <;> [simp [hn, Real.zero_rpow hq.ne']; rfl]
/-- Every $q$-quasi-norm value is nonnegative. -/
theorem qQuasiNorm_nonneg {M : ℕ} (q : ℝ) (α : Fin M → ℕ) : 0 ≤ qQuasiNorm q α := by
  rw [qQuasiNorm_def]; refine Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) _
  split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (Nat.cast_nonneg _) _]
/-- For `0 < q`, the zero multi-index has `qQuasiNorm q 0 = 0`. -/
@[simp, grind =]
theorem qQuasiNorm_zero {M : ℕ} {q : ℝ} (hq : 0 < q) : qQuasiNorm q (0 : Fin M → ℕ) = 0 := by
  rw [qQuasiNorm_eq_sum_rpow hq]
  simp [Real.zero_rpow hq.ne', Real.zero_rpow (inv_ne_zero hq.ne')]
/-- At `q = 1`, `qQuasiNorm 1 α` agrees with `(multiDeg α : ℝ)`. -/
@[simp, grind =]
theorem qQuasiNorm_one {M : ℕ} (α : Fin M → ℕ) : qQuasiNorm 1 α = (multiDeg α : ℝ) := by
  rw [qQuasiNorm_eq_sum_rpow one_pos, multiDeg_def]; simp

/-- Hyperbolic truncation multi-index set
$\mathcal{A}^{M, p, q} = \{\alpha \in \mathbb{N}^M : \|\alpha\|_q \le p\}$. -/
noncomputable def hyperbolicIndexSet (M p : ℕ) (q : ℝ) : Finset (Fin M → ℕ) :=
  (Fintype.piFinset fun _ : Fin M ↦ Finset.range (p + 1)).filter (fun α ↦ qQuasiNorm q α ≤ p)
theorem hyperbolicIndexSet_def (M p : ℕ) (q : ℝ) :
    hyperbolicIndexSet M p q =
      (Fintype.piFinset fun _ : Fin M ↦ Finset.range (p + 1)).filter
        (fun α ↦ qQuasiNorm q α ≤ p) := rfl
/-- Membership characterization for `hyperbolicIndexSet` when `0 < q`:
$\alpha \in \mathcal{A}^{M, p, q} \iff \|\alpha\|_q \le p$. -/
@[simp, grind =]
theorem mem_hyperbolicIndexSet_iff {M p : ℕ} {q : ℝ} (hq : 0 < q) {α : Fin M → ℕ} :
    α ∈ hyperbolicIndexSet M p q ↔ qQuasiNorm q α ≤ p := by
  rw [hyperbolicIndexSet_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, h⟩⟩
  have hsum : (α i : ℝ) ^ q ≤ ∑ j : Fin M, (α j : ℝ) ^ q :=
    Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (Finset.mem_univ i)
  have hpow : ((α i : ℝ) ^ q) ^ (1 / q) ≤ (∑ j : Fin M, (α j : ℝ) ^ q) ^ (1 / q) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hsum (one_div_pos.mpr hq).le
  rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one,
    ← qQuasiNorm_eq_sum_rpow hq] at hpow
  exact Nat.lt_succ_of_le (Nat.cast_le.mp (hpow.trans h))
/-- At `q = 1`, hyperbolic truncation coincides with total-degree truncation. -/
@[simp]
theorem hyperbolicIndexSet_one_eq_totalDegreeIndexSet (M p : ℕ) :
    hyperbolicIndexSet M p 1 = totalDegreeIndexSet M p := by
  ext α; rw [mem_hyperbolicIndexSet_iff one_pos, mem_totalDegreeIndexSet_iff, qQuasiNorm_one]
  exact Nat.cast_le
end TruncationSets

/-! ### 2. Exact Cardinality Formula and Hyperbolic Sparsity -/

section CardinalityAndSparsity

private lemma totalDegreeIndexSet_succ_eq_biUnion (M p : ℕ) :
    totalDegreeIndexSet (M + 1) p =
      (Finset.range (p + 1)).biUnion
        (fun k ↦ (totalDegreeIndexSet M (p - k)).image (Fin.cons (α := fun _ ↦ ℕ) k)) := by
  classical
  ext α
  rw [mem_totalDegreeIndexSet_iff, Finset.mem_biUnion]
  constructor
  · intro hα
    refine ⟨α 0, Finset.mem_range.mpr ?_, Finset.mem_image.mpr ⟨Fin.tail α, ?_, ?_⟩⟩
    · have h0 : α 0 ≤ multiDeg α := by
        rw [multiDeg_def, Fin.sum_univ_succ]
        exact Nat.le_add_right _ _
      exact Nat.lt_succ_of_le (h0.trans hα)
    · rw [mem_totalDegreeIndexSet_iff, multiDeg_def]
      rw [multiDeg_def, Fin.sum_univ_succ] at hα
      simp only [Fin.tail]
      omega
    · exact Fin.cons_self_tail α
  · rintro ⟨k, hk, hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨β, hβ, rfl⟩
    rw [mem_totalDegreeIndexSet_iff, multiDeg_def] at hβ
    rw [multiDeg_def, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have hk' : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    omega

private lemma sum_range_choose_add (M p : ℕ) :
    ∑ j ∈ Finset.range (p + 1), Nat.choose (M + j) j = Nat.choose (M + 1 + p) p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih, add_assoc M 1 p, add_comm 1 p, ← add_assoc M p 1,
      add_assoc M 1 (p + 1), add_comm 1 (p + 1), ← add_assoc M (p + 1) 1,
      ← add_assoc M p 1, Nat.choose_succ_succ (M + p + 1) p]

/-- **Stars-and-bars cardinality of $\mathcal{A}^{M, p}$**:
$\mathrm{card}(\mathcal{A}^{M, p}) = \binom{M + p}{p}$. -/
theorem card_totalDegreeIndexSet (M p : ℕ) :
    (totalDegreeIndexSet M p).card = Nat.choose (M + p) p := by
  classical
  induction M generalizing p with
  | zero =>
    have huniv : totalDegreeIndexSet 0 p = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun α ↦ by simp [mem_totalDegreeIndexSet_iff, multiDeg_def]
    rw [huniv, Finset.card_univ, Fintype.card_unique, zero_add, Nat.choose_self]
  | succ M ih =>
    rw [totalDegreeIndexSet_succ_eq_biUnion, Finset.card_biUnion]
    · have hcard : ∀ k ∈ Finset.range (p + 1),
          ((totalDegreeIndexSet M (p - k)).image (Fin.cons (α := fun _ ↦ ℕ) k)).card =
            Nat.choose (M + (p - k)) (p - k) := fun k _ ↦ by
        rw [Finset.card_image_of_injective _ (fun β₁ β₂ hβ ↦ by
          ext i; simpa using congr_fun hβ i.succ), ih (p - k)]
      rw [Finset.sum_congr rfl hcard]
      have href : ∑ k ∈ Finset.range (p + 1), Nat.choose (M + (p - k)) (p - k) =
          ∑ j ∈ Finset.range (p + 1), Nat.choose (M + j) j := by
        simpa [Nat.add_sub_cancel] using
          (Finset.sum_range_reflect (fun j ↦ Nat.choose (M + j) j) (p + 1))
      rw [href, sum_range_choose_add, add_right_comm]
    · intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro α h₁ h₂
      rcases Finset.mem_image.mp h₁ with ⟨β₁, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨β₂, _, hcons⟩
      have h0 := congr_fun hcons 0
      simp only [Fin.cons_zero] at h0
      exact hne h0.symm

/-- Monotonicity of `qQuasiNorm`: for `0 < q₁ ≤ q₂`, $\|\alpha\|_{q_2} \le \|\alpha\|_{q_1}$. -/
theorem qQuasiNorm_antitone {M : ℕ} {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂)
    (α : Fin M → ℕ) : qQuasiNorm q₂ α ≤ qQuasiNorm q₁ α := by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq
  rw [qQuasiNorm_eq_sum_rpow hq₂, qQuasiNorm_eq_sum_rpow hq₁]
  set S₁ : ℝ := ∑ i : Fin M, (α i : ℝ) ^ q₁
  set S₂ : ℝ := ∑ i : Fin M, (α i : ℝ) ^ q₂
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases hS₁ : S₁ = 0
  · have hα0 : ∀ i : Fin M, α i = 0 := fun i ↦ by
      have hi : (α i : ℝ) ^ q₁ = 0 := le_antisymm
        ((Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Finset.mem_univ i)).trans_eq hS₁) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      rcases eq_or_ne (α i) 0 with h0 | hne
      · exact h0
      · linarith [Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) q₁]
    have hS₂ : S₂ = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hα0 i, Real.zero_rpow hq₂.ne']
    rw [hS₁, hS₂, Real.zero_rpow (one_div_pos.mpr hq₂).ne',
      Real.zero_rpow (one_div_pos.mpr hq₁).ne']
  · have hS₁_pos : 0 < S₁ := lt_of_le_of_ne hS₁_nn (Ne.symm hS₁)
    have hr : 1 ≤ q₂ / q₁ := (one_le_div hq₁).mpr hq
    have hterm : ∀ i : Fin M, (α i : ℝ) ^ q₂ / S₁ ^ (q₂ / q₁) ≤ (α i : ℝ) ^ q₁ / S₁ := fun i ↦ by
      have hu_nn : 0 ≤ (α i : ℝ) ^ q₁ / S₁ :=
        div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hS₁_nn
      have hu_le : (α i : ℝ) ^ q₁ / S₁ ≤ 1 := (div_le_one hS₁_pos).mpr <|
        Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Finset.mem_univ i)
      have hpow := Real.rpow_le_self_of_le_one hu_nn hu_le hr
      rwa [Real.div_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hS₁_nn,
        ← Real.rpow_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ hq₁.ne'] at hpow
    have hsum : S₂ / S₁ ^ (q₂ / q₁) ≤ 1 := by
      calc S₂ / S₁ ^ (q₂ / q₁)
          = ∑ i : Fin M, (α i : ℝ) ^ q₂ / S₁ ^ (q₂ / q₁) := Finset.sum_div _ _ _
        _ ≤ ∑ i : Fin M, (α i : ℝ) ^ q₁ / S₁ := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = S₁ / S₁ := by rw [← Finset.sum_div]
        _ = 1 := div_self hS₁_pos.ne'
    have hS₂_le : S₂ ≤ S₁ ^ (q₂ / q₁) := (div_le_one (Real.rpow_pos_of_pos hS₁_pos _)).mp hsum
    calc S₂ ^ (1 / q₂)
        ≤ (S₁ ^ (q₂ / q₁)) ^ (1 / q₂) :=
          Real.rpow_le_rpow hS₂_nn hS₂_le (one_div_pos.mpr hq₂).le
      _ = S₁ ^ (1 / q₁) := by
          rw [← Real.rpow_mul hS₁_nn]; congr 1; field_simp [hq₁.ne', hq₂.ne']

/-- Monotonicity of hyperbolic truncation in the exponent `q`: for `0 < q₁ ≤ q₂`,
$\mathcal{A}^{M, p, q_1} \subseteq \mathcal{A}^{M, p, q_2}$. -/
theorem hyperbolicIndexSet_mono_q {M p : ℕ} {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq : q₁ ≤ q₂) :
    hyperbolicIndexSet M p q₁ ⊆ hyperbolicIndexSet M p q₂ := fun α hα ↦ by
  have hq₂ : 0 < q₂ := lt_of_lt_of_le hq₁ hq
  rw [mem_hyperbolicIndexSet_iff hq₁] at hα
  rw [mem_hyperbolicIndexSet_iff hq₂]
  exact (qQuasiNorm_antitone hq₁ hq α).trans hα

/-- For `0 < q ≤ 1`, hyperbolic truncation is a subset of total-degree truncation:
$\mathcal{A}^{M, p, q} \subseteq \mathcal{A}^{M, p}$. -/
theorem hyperbolicIndexSet_subset_totalDegreeIndexSet {M p : ℕ} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    hyperbolicIndexSet M p q ⊆ totalDegreeIndexSet M p := by
  rw [← hyperbolicIndexSet_one_eq_totalDegreeIndexSet]
  exact hyperbolicIndexSet_mono_q hq0 hq1

/-- **Univariate collapse under small $q$**: when `0 < q` and `(p : ℝ) ^ q < 2`, every
multi-index $\alpha \in \mathcal{A}^{M, p, q}$ has at most one nonzero coordinate. -/
theorem card_filter_ne_zero_le_one_of_mem_hyperbolicIndexSet {M p : ℕ} {q : ℝ}
    (hq : 0 < q) (hpq : (p : ℝ) ^ q < 2) {α : Fin M → ℕ}
    (hα : α ∈ hyperbolicIndexSet M p q) :
    (Finset.univ.filter fun i ↦ α i ≠ 0).card ≤ 1 := by
  classical
  by_contra hlt
  rcases Finset.one_lt_card.mp (Nat.lt_of_not_le hlt) with ⟨i, hi, j, hj, hij⟩
  have hi1 : (1 : ℝ) ≤ (α i : ℝ) ^ q := Real.one_le_rpow
    (by exact_mod_cast Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2) hq.le
  have hj1 : (1 : ℝ) ≤ (α j : ℝ) ^ q := Real.one_le_rpow
    (by exact_mod_cast Nat.pos_of_ne_zero (Finset.mem_filter.mp hj).2) hq.le
  have hsum_ge : (2 : ℝ) ≤ ∑ k : Fin M, (α k : ℝ) ^ q := by
    have hpair : ∑ k ∈ ({i, j} : Finset (Fin M)), (α k : ℝ) ^ q =
        (α i : ℝ) ^ q + (α j : ℝ) ^ q := Finset.sum_pair hij
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Fin M ↦ (α k : ℝ) ^ q)
      (Finset.subset_univ {i, j}) fun k _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
    linarith
  have hqnorm : qQuasiNorm q α ≤ (p : ℝ) := (mem_hyperbolicIndexSet_iff hq).mp hα
  rw [qQuasiNorm_eq_sum_rpow hq] at hqnorm
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg
    fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) _) hqnorm hq.le
  rw [← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _),
    one_div_mul_cancel hq.ne', Real.rpow_one] at hpow
  linarith

/-- **Univariate collapse under logarithmic threshold**: when `2 ≤ p`, `0 < q`, and
`q < Real.log 2 / Real.log (p : ℝ)`, every $\alpha \in \mathcal{A}^{M, p, q}$ has at most one
nonzero coordinate. -/
theorem card_filter_ne_zero_le_one_of_mem_hyperbolicIndexSet_of_lt_log {M p : ℕ} {q : ℝ}
    (hp : 2 ≤ p) (hq : 0 < q) (hqlog : q < Real.log 2 / Real.log (p : ℝ)) {α : Fin M → ℕ}
    (hα : α ∈ hyperbolicIndexSet M p q) :
    (Finset.univ.filter fun i ↦ α i ≠ 0).card ≤ 1 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hp0 : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hpq : (p : ℝ) ^ q < 2 := by
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hp0 _) two_pos, Real.log_rpow hp0]
    exact (lt_div_iff₀ (Real.log_pos hp1)).mp hqlog
  exact card_filter_ne_zero_le_one_of_mem_hyperbolicIndexSet hq hpq hα

end CardinalityAndSparsity

/-! ### 3. Orthonormal Multivariate Polynomial Chaos Bases and Expansions -/

section OrthonormalBases

/-- Multivariate orthonormal probabilists' Hermite Polynomial Chaos basis function
$\Psi_\alpha(x) = \prod_{i=1}^M \frac{\mathrm{He}_{\alpha_i}(x_i)}{\sqrt{\alpha_i!}}$ on
`Fin M → ℝ`. -/
noncomputable def hermitePCEBasis {M : ℕ} (α : Fin M → ℕ) (x : Fin M → ℝ) : ℝ :=
  ∏ i : Fin M, Polynomial.aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)
theorem hermitePCEBasis_def {M : ℕ} (α : Fin M → ℕ) (x : Fin M → ℝ) :
    hermitePCEBasis α x = ∏ i : Fin M,
      Polynomial.aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ) :=
  rfl
/-- The constant mode `α = 0` of `hermitePCEBasis` is identically `1`. -/
@[simp, grind =]
theorem hermitePCEBasis_zero {M : ℕ} (x : Fin M → ℝ) :
    hermitePCEBasis (0 : Fin M → ℕ) x = 1 := by simp [hermitePCEBasis_def]

/-- Every multivariate Hermite PCE basis function is continuous on `Fin M → ℝ`. -/
@[fun_prop]
theorem continuous_hermitePCEBasis {M : ℕ} (α : Fin M → ℕ) :
    Continuous (hermitePCEBasis α) := by
  have hcont : ∀ i : Fin M, Continuous (fun x : Fin M → ℝ ↦
      Polynomial.aeval (x i) (Polynomial.hermite (α i)) /
        Real.sqrt ((α i).factorial : ℝ)) := fun i ↦ by
    have hpoly : Continuous fun t : ℝ ↦ Polynomial.aeval t (Polynomial.hermite (α i)) := by
      simp_rw [← TauCeti.eval_hermiteℝ]
      exact (TauCeti.hermiteℝ (α i)).continuous
    exact (hpoly.comp (continuous_apply i)).div_const _
  exact continuous_finsetProd _ fun i _ ↦ hcont i

/-- Multivariate orthonormal Legendre Polynomial Chaos basis function on `[-1, 1]^M`:
$\Psi_\alpha(x) = \prod_{i=1}^M \sqrt{2\alpha_i + 1}\, P_{\alpha_i}(x_i)$. -/
noncomputable def legendrePCEBasis {M : ℕ} (α : Fin M → ℕ) (x : Fin M → ℝ) : ℝ :=
  ∏ i : Fin M, Real.sqrt (2 * (α i : ℝ) + 1) * (Polynomial.legendre (α i)).eval (x i)
theorem legendrePCEBasis_def {M : ℕ} (α : Fin M → ℕ) (x : Fin M → ℝ) :
    legendrePCEBasis α x =
      ∏ i : Fin M, Real.sqrt (2 * (α i : ℝ) + 1) * (Polynomial.legendre (α i)).eval (x i) :=
  rfl
/-- The constant mode `α = 0` of `legendrePCEBasis` is identically `1`. -/
@[simp, grind =]
theorem legendrePCEBasis_zero {M : ℕ} (x : Fin M → ℝ) :
    legendrePCEBasis (0 : Fin M → ℕ) x = 1 := by simp [legendrePCEBasis_def]

/-- Every multivariate Legendre PCE basis function is continuous on `Fin M → ℝ`. -/
@[fun_prop]
theorem continuous_legendrePCEBasis {M : ℕ} (α : Fin M → ℕ) :
    Continuous (legendrePCEBasis α) := by
  rw [show legendrePCEBasis α = fun x : Fin M → ℝ ↦
      ∏ i : Fin M, Real.sqrt (2 * (α i : ℝ) + 1) * (Polynomial.legendre (α i)).eval (x i) from rfl]
  exact continuous_finsetProd _ fun i _ ↦
    continuous_const.mul ((Polynomial.legendre (α i)).continuous.comp (continuous_apply i))

/-- Uniform supremum bound $|\Psi_\alpha(x)| \le \prod_{i=1}^M \sqrt{2\alpha_i + 1}$ on
`[-1, 1]^M` for the multivariate Legendre PCE basis. -/
theorem abs_legendrePCEBasis_le {M : ℕ} (α : Fin M → ℕ) {x : Fin M → ℝ}
    (hx : ∀ i : Fin M, x i ∈ Set.Icc (-1 : ℝ) 1) :
    |legendrePCEBasis α x| ≤ ∏ i : Fin M, Real.sqrt (2 * (α i : ℝ) + 1) := by
  rw [legendrePCEBasis_def, Finset.abs_prod]
  gcongr with i _
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left
    (Polynomial.abs_legendre_eval_le_one (α i) (hx i)) (Real.sqrt_nonneg _)).trans_eq (mul_one _)

/-- Finite truncated Polynomial Chaos Expansion $\sum_{\alpha \in A} a_\alpha \Psi_\alpha(x)$. -/
def pceExpansion {M : ℕ} (A : Finset (Fin M → ℕ)) (Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ)
    (a : (Fin M → ℕ) → ℝ) (x : Fin M → ℝ) : ℝ :=
  ∑ α ∈ A, a α * Ψ α x
theorem pceExpansion_def {M : ℕ} (A : Finset (Fin M → ℕ))
    (Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ) (a : (Fin M → ℕ) → ℝ) (x : Fin M → ℝ) :
    pceExpansion A Ψ a x = ∑ α ∈ A, a α * Ψ α x := rfl
/-- Evaluating a PCE expansion over the empty index set gives `0`. -/
@[simp, grind =]
theorem pceExpansion_empty {M : ℕ} (Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ)
    (a : (Fin M → ℕ) → ℝ) (x : Fin M → ℝ) : pceExpansion ∅ Ψ a x = 0 := by
  simp [pceExpansion_def]
/-- Inserting a fresh multi-index adds one basis term to `pceExpansion`. -/
@[simp]
theorem pceExpansion_insert {M : ℕ} [DecidableEq (Fin M → ℕ)] {α : Fin M → ℕ}
    {A : Finset (Fin M → ℕ)} (hα : α ∉ A) (Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ)
    (a : (Fin M → ℕ) → ℝ) (x : Fin M → ℝ) :
    pceExpansion (insert α A) Ψ a x = a α * Ψ α x + pceExpansion A Ψ a x := by
  simp [pceExpansion_def, Finset.sum_insert hα]

private lemma coeFn_gaussianHermitePiBasis_real {M : ℕ} (α : Fin M → ℕ) :
    ⇑(TauCeti.gaussianHermitePiBasis ℝ (Fin M) α)
      =ᵐ[Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ)] hermitePCEBasis α := by
  filter_upwards [TauCeti.coeFn_gaussianHermitePiBasis ℝ (Fin M) α] with x hx
  simpa [hermitePCEBasis_def] using hx

/-- Every `hermitePCEBasis α` belongs to $L^2(\gamma^M)$. -/
theorem memLp_hermitePCEBasis {M : ℕ} (α : Fin M → ℕ) :
    MemLp (hermitePCEBasis α) 2 (Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ)) :=
  (Lp.memLp (TauCeti.gaussianHermitePiBasis ℝ (Fin M) α)).ae_eq
    (coeFn_gaussianHermitePiBasis_real α)

/-- Every pairwise product `hermitePCEBasis α * hermitePCEBasis β` is integrable against
$\gamma^M$. -/
theorem integrable_hermitePCEBasis_mul {M : ℕ} (α β : Fin M → ℕ) :
    Integrable (fun x ↦ hermitePCEBasis α x * hermitePCEBasis β x)
      (Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ)) :=
  (memLp_hermitePCEBasis α).integrable_mul (memLp_hermitePCEBasis β)

/-- **Orthonormality of the multivariate Hermite PCE basis** under the standard Gaussian product
measure $\gamma^M = \bigotimes_{i=1}^M \mathcal{N}(0, 1)$. -/
theorem integral_hermitePCEBasis_mul {M : ℕ} (α β : Fin M → ℕ) :
    ∫ x, hermitePCEBasis α x * hermitePCEBasis β x
      ∂(Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ)) =
      if α = β then 1 else 0 := by
  have hcongr : ∫ x, hermitePCEBasis α x * hermitePCEBasis β x
        ∂(Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ)) =
      inner ℝ (TauCeti.gaussianHermitePiBasis ℝ (Fin M) α)
        (TauCeti.gaussianHermitePiBasis ℝ (Fin M) β) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_gaussianHermitePiBasis_real α,
      coeFn_gaussianHermitePiBasis_real β] with x hα hβ
    rw [hα, hβ, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hcongr]
  exact (orthonormal_iff_ite.mp (TauCeti.gaussianHermitePiBasis ℝ (Fin M)).orthonormal) α β

private lemma integral_pceExpansion_of_orthonormal {M : ℕ} {μ : Measure (Fin M → ℝ)}
    {Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ} (hzero : ∀ x, Ψ 0 x = 1)
    (hint : ∀ α β, Integrable (fun x ↦ Ψ α x * Ψ β x) μ)
    (horth : ∀ α β, ∫ x, Ψ α x * Ψ β x ∂μ = if α = β then 1 else 0)
    (A : Finset (Fin M → ℕ)) (a : (Fin M → ℕ) → ℝ) :
    ∫ x, pceExpansion A Ψ a x ∂μ = if 0 ∈ A then a 0 else 0 := by
  classical
  have hint1 : ∀ α : Fin M → ℕ, Integrable (Ψ α) μ := fun α ↦ by
    simpa [hzero] using hint α 0
  simp_rw [pceExpansion_def]
  rw [integral_finsetSum A fun α _ ↦ (hint1 α).const_mul (a α)]
  have horth0 : ∀ α, ∫ x, Ψ α x ∂μ = if α = 0 then 1 else 0 := fun α ↦ by
    simpa [hzero] using horth α 0
  simp_rw [integral_const_mul, horth0]
  simp [Finset.sum_ite_eq']

private lemma integral_sq_pceExpansion_of_orthonormal {M : ℕ} {μ : Measure (Fin M → ℝ)}
    {Ψ : (Fin M → ℕ) → (Fin M → ℝ) → ℝ}
    (hint : ∀ α β, Integrable (fun x ↦ Ψ α x * Ψ β x) μ)
    (horth : ∀ α β, ∫ x, Ψ α x * Ψ β x ∂μ = if α = β then 1 else 0)
    (A : Finset (Fin M → ℕ)) (a : (Fin M → ℕ) → ℝ) :
    ∫ x, (pceExpansion A Ψ a x) ^ 2 ∂μ = ∑ α ∈ A, a α ^ 2 := by
  classical
  have hexp : (fun x : Fin M → ℝ ↦ (pceExpansion A Ψ a x) ^ 2) =
      fun x ↦ ∑ α ∈ A, ∑ β ∈ A, (a α * a β) * (Ψ α x * Ψ β x) := by
    ext x
    rw [pceExpansion_def, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hexp, integral_finsetSum A fun α _ ↦ integrable_finsetSum A fun β _ ↦
    (hint α β).const_mul (a α * a β)]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [integral_finsetSum A fun β _ ↦ (hint α β).const_mul (a α * a β)]
  simp_rw [integral_const_mul, horth]
  rw [Finset.sum_eq_single α]
  · simp [sq]
  · intro β _ hβα; simp [Ne.symm hβα]
  · intro hna; exact absurd hα hna

/-- Mean of a finite Hermite PCE expansion under $\gamma^M$. -/
theorem integral_pceExpansion_hermite {M : ℕ} (A : Finset (Fin M → ℕ)) (a : (Fin M → ℕ) → ℝ) :
    ∫ x, pceExpansion A hermitePCEBasis a x
      ∂(Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ)) =
      if 0 ∈ A then a 0 else 0 :=
  integral_pceExpansion_of_orthonormal hermitePCEBasis_zero integrable_hermitePCEBasis_mul
    integral_hermitePCEBasis_mul A a

/-- Parseval second moment of a finite Hermite PCE expansion under $\gamma^M$. -/
theorem integral_sq_pceExpansion_hermite {M : ℕ} (A : Finset (Fin M → ℕ))
    (a : (Fin M → ℕ) → ℝ) :
    ∫ x, (pceExpansion A hermitePCEBasis a x) ^ 2
      ∂(Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ)) = ∑ α ∈ A, a α ^ 2 :=
  integral_sq_pceExpansion_of_orthonormal integrable_hermitePCEBasis_mul
    integral_hermitePCEBasis_mul A a

/-- Coordinate identification for `TauCeti.gaussianHermitePiBasis`: the `α`-th Hilbert-basis
coordinate of $f \in L^2(\gamma^M)$ is $\int \Psi_\alpha(x)\, f(x)\, d\gamma^M(x)$. -/
theorem gaussianHermitePiBasis_repr_eq_integral_hermitePCE {M : ℕ}
    (f : Lp ℝ 2 (Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ))) (α : Fin M → ℕ) :
    (TauCeti.gaussianHermitePiBasis ℝ (Fin M)).repr f α =
      ∫ x : Fin M → ℝ, hermitePCEBasis α x * f x
        ∂(Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ)) := by
  simpa only [hermitePCEBasis_def, Algebra.algebraMap_self, RingHom.id_apply] using
    TauCeti.gaussianHermitePiBasis_repr_apply (𝕜 := ℝ) (ι := Fin M) f α

/-- **Hermite PCE expansion in $L^2(\gamma^M)$**: every $f \in L^2(\gamma^M)$ is the
unconditional $L^2(\gamma^M)$ sum of its multivariate Hermite series. -/
theorem hasSum_hermitePCE_expansion {M : ℕ}
    (f : Lp ℝ 2 (Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ))) :
    HasSum (fun α : Fin M → ℕ ↦
      (∫ x : Fin M → ℝ, hermitePCEBasis α x * f x
        ∂(Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ))) •
          TauCeti.gaussianHermitePiBasis ℝ (Fin M) α) f := by
  simpa only [hermitePCEBasis_def, Algebra.algebraMap_self, RingHom.id_apply,
    ← TauCeti.gaussianHermitePiBasis_apply]
    using TauCeti.hasSum_gaussianHermitePi_expansion (𝕜 := ℝ) (ι := Fin M) f

/-- **Parseval identity for Hermite PCE in $L^2(\gamma^M)$**: the squared PCE coefficients of
$f \in L^2(\gamma^M)$ sum to $\|f\|_{L^2(\gamma^M)}^2$. -/
theorem tsum_hermitePCE_norm_sq {M : ℕ}
    (f : Lp ℝ 2 (Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ))) :
    ∑' α : Fin M → ℕ,
      (∫ x : Fin M → ℝ, hermitePCEBasis α x * f x
        ∂(Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ))) ^ 2 = ‖f‖ ^ 2 := by
  simpa only [hermitePCEBasis_def, Algebra.algebraMap_self, RingHom.id_apply,
    Real.norm_eq_abs, sq_abs] using
    TauCeti.tsum_norm_sq_integral_prod_hermite_mul_pi_gaussianReal (𝕜 := ℝ) (ι := Fin M) f

/-- Total-degree Hermite PCE truncations over $\mathcal{A}^{M, p}$ converge to $f$ in
$L^2(\gamma^M)$ as $p \to \infty$. -/
theorem tendsto_totalDegree_hermitePCE {M : ℕ}
    (f : Lp ℝ 2 (Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ))) :
    Filter.Tendsto
      (fun p : ℕ ↦ ∑ α ∈ totalDegreeIndexSet M p,
        (∫ x : Fin M → ℝ, hermitePCEBasis α x * f x
          ∂(Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ))) •
            TauCeti.gaussianHermitePiBasis ℝ (Fin M) α)
      Filter.atTop (nhds f) := by
  refine (hasSum_hermitePCE_expansion f).comp ?_
  change Filter.Tendsto (totalDegreeIndexSet M) Filter.atTop Filter.atTop
  rw [Filter.tendsto_atTop_atTop]
  intro S
  refine ⟨S.sup multiDeg, fun p hp α hα ↦ ?_⟩
  rw [mem_totalDegreeIndexSet_iff]
  exact (Finset.le_sup hα).trans hp

/-- Pointwise $\gamma^M$-a.e. identification of a finite Hermite PCE linear combination in
$L^2(\gamma^M)$ with `pceExpansion A hermitePCEBasis a`. -/
theorem coeFn_sum_gaussianHermitePiBasis {M : ℕ} (A : Finset (Fin M → ℕ))
    (a : (Fin M → ℕ) → ℝ) :
    ⇑(∑ α ∈ A, a α • TauCeti.gaussianHermitePiBasis ℝ (Fin M) α)
      =ᵐ[Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ)]
        pceExpansion A hermitePCEBasis a := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2
      (Measure.pi fun _ : Fin M ↦ (gaussianReal 0 1 : Measure ℝ))] with x hx
    rw [Finset.sum_empty, hx, Pi.zero_apply, pceExpansion_empty]
  | @insert α A hα ih =>
    rw [Finset.sum_insert hα]
    filter_upwards [Lp.coeFn_add (a α • TauCeti.gaussianHermitePiBasis ℝ (Fin M) α)
        (∑ β ∈ A, a β • TauCeti.gaussianHermitePiBasis ℝ (Fin M) β),
      Lp.coeFn_smul (a α) (TauCeti.gaussianHermitePiBasis ℝ (Fin M) α),
      coeFn_gaussianHermitePiBasis_real α, ih] with x hadd hsmul hbasis hih
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hbasis, hih,
      pceExpansion_insert hα]

private lemma integrable_legendre_one_dim_mul (m n : ℕ) :
    Integrable
      (fun t : ℝ ↦ (Real.sqrt (2 * (m : ℝ) + 1) * (Polynomial.legendre m).eval t) *
        (Real.sqrt (2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval t))
      ((1 / 2 : ℝ≥0∞) • (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))) := by
  have hcont : Continuous fun t : ℝ ↦
      (Real.sqrt (2 * (m : ℝ) + 1) * (Polynomial.legendre m).eval t) *
        (Real.sqrt (2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval t) :=
    (continuous_const.mul (Polynomial.legendre m).continuous).mul
      (continuous_const.mul (Polynomial.legendre n).continuous)
  exact hcont.continuousOn.integrableOn_Icc.smul_measure (by simp)

private lemma isProbabilityMeasure_uniform_neg_one_one :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma legendrePCEBasis_mul_eq_prod {M : ℕ} (α β : Fin M → ℕ) :
    (fun x : Fin M → ℝ ↦ legendrePCEBasis α x * legendrePCEBasis β x) =
      fun x ↦ ∏ i : Fin M,
        (Real.sqrt (2 * (α i : ℝ) + 1) * (Polynomial.legendre (α i)).eval (x i)) *
          (Real.sqrt (2 * (β i : ℝ) + 1) * (Polynomial.legendre (β i)).eval (x i)) := by
  ext x; simp only [legendrePCEBasis_def, Finset.prod_mul_distrib]

/-- Every pairwise product `legendrePCEBasis α * legendrePCEBasis β` is integrable against the
uniform probability measure on `[-1, 1]^M`. -/
theorem integrable_legendrePCEBasis_mul {M : ℕ} (α β : Fin M → ℕ) :
    Integrable (fun x ↦ legendrePCEBasis α x * legendrePCEBasis β x)
      (Measure.pi fun _ : Fin M ↦
        ((1 / 2 : ℝ≥0∞) • (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)))) := by
  have hprob := isProbabilityMeasure_uniform_neg_one_one
  have hsf : ∀ _ : Fin M, SigmaFinite
      ((1 / 2 : ℝ≥0∞) • (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))) :=
    fun _ ↦ inferInstance
  rw [legendrePCEBasis_mul_eq_prod]
  exact Integrable.fintype_prod fun i ↦ integrable_legendre_one_dim_mul (α i) (β i)

private lemma integral_legendre_one_dim_mul (m n : ℕ) :
    ∫ t : ℝ, (Real.sqrt (2 * (m : ℝ) + 1) * (Polynomial.legendre m).eval t) *
        (Real.sqrt (2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval t)
      ∂((1 / 2 : ℝ≥0∞) • (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))) =
      if m = n then 1 else 0 := by
  rw [integral_smul_measure, show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num, smul_eq_mul,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  rw [show (fun t : ℝ ↦
        (Real.sqrt (2 * (m : ℝ) + 1) * (Polynomial.legendre m).eval t) *
          (Real.sqrt (2 * (n : ℝ) + 1) * (Polynomial.legendre n).eval t)) =
      fun t ↦ (Real.sqrt (2 * (m : ℝ) + 1) * Real.sqrt (2 * (n : ℝ) + 1)) *
        ((Polynomial.legendre m).eval t * (Polynomial.legendre n).eval t) by ext t; ring,
    intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
  split_ifs with hmn
  · subst hmn
    have hpos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    rw [Real.mul_self_sqrt hpos.le]; field_simp [hpos.ne']
  · simp

/-- **Orthonormality of the multivariate Legendre PCE basis** under the uniform probability
measure on `[-1, 1]^M`. -/
theorem integral_legendrePCEBasis_mul {M : ℕ} (α β : Fin M → ℕ) :
    ∫ x, legendrePCEBasis α x * legendrePCEBasis β x
      ∂(Measure.pi fun _ : Fin M ↦
        ((1 / 2 : ℝ≥0∞) • (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)))) =
      if α = β then 1 else 0 := by
  classical
  have hprob := isProbabilityMeasure_uniform_neg_one_one
  have hsf : ∀ _ : Fin M, SigmaFinite
      ((1 / 2 : ℝ≥0∞) • (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1))) :=
    fun _ ↦ inferInstance
  rw [legendrePCEBasis_mul_eq_prod, integral_fintype_prod_eq_prod
    (f := fun i t ↦
      (Real.sqrt (2 * (α i : ℝ) + 1) * (Polynomial.legendre (α i)).eval t) *
        (Real.sqrt (2 * (β i : ℝ) + 1) * (Polynomial.legendre (β i)).eval t))]
  simp_rw [integral_legendre_one_dim_mul, Fintype.prod_boole]
  by_cases h : α = β <;> [simp [h]; simp [h, Function.ne_iff.mp h]]

/-- Mean of a finite Legendre PCE expansion under the uniform probability measure on `[-1, 1]^M`. -/
theorem integral_pceExpansion_legendre {M : ℕ} (A : Finset (Fin M → ℕ))
    (a : (Fin M → ℕ) → ℝ) :
    ∫ x, pceExpansion A legendrePCEBasis a x
      ∂(Measure.pi fun _ : Fin M ↦
        ((1 / 2 : ℝ≥0∞) • (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)))) =
      if 0 ∈ A then a 0 else 0 :=
  integral_pceExpansion_of_orthonormal legendrePCEBasis_zero integrable_legendrePCEBasis_mul
    integral_legendrePCEBasis_mul A a

/-- Parseval second moment of a finite Legendre PCE expansion under the uniform probability measure
on `[-1, 1]^M`. -/
theorem integral_sq_pceExpansion_legendre {M : ℕ} (A : Finset (Fin M → ℕ))
    (a : (Fin M → ℕ) → ℝ) :
    ∫ x, (pceExpansion A legendrePCEBasis a x) ^ 2
      ∂(Measure.pi fun _ : Fin M ↦
        ((1 / 2 : ℝ≥0∞) • (MeasureTheory.volume.restrict (Set.Icc (-1 : ℝ) 1)))) =
      ∑ α ∈ A, a α ^ 2 :=
  integral_sq_pceExpansion_of_orthonormal integrable_legendrePCEBasis_mul
    integral_legendrePCEBasis_mul A a

end OrthonormalBases

/-! ### 4. Concrete Multidimensional Witnesses -/

section Witnesses

/-- In dimension `M = 2` and total degree `p = 5`, $\mathrm{card}(\mathcal{A}^{2, 5}) = 21$. -/
theorem card_totalDegreeIndexSet_two_five : (totalDegreeIndexSet 2 5).card = 21 := by
  rw [card_totalDegreeIndexSet]; decide

/-- In dimension `M = 3` and total degree `p = 4`, $\mathrm{card}(\mathcal{A}^{3, 4}) = 35$. -/
theorem card_totalDegreeIndexSet_three_four : (totalDegreeIndexSet 3 4).card = 35 := by
  rw [card_totalDegreeIndexSet]; decide

/-- The mixed-order multi-index `![3, 2]` belongs to $\mathcal{A}^{2, 5}$. -/
theorem mem_totalDegreeIndexSet_two_five_three_two :
    ![3, 2] ∈ totalDegreeIndexSet 2 5 := by
  rw [mem_totalDegreeIndexSet_iff, multiDeg_def, Fin.sum_univ_two]; norm_num

private lemma pow_five_rpow_four_fifths {c : ℝ} (hc : 0 ≤ c) :
    (c ^ (4 / 5 : ℝ)) ^ (5 : ℕ) = c ^ (4 : ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc, show (4 / 5 : ℝ) * (5 : ℕ) = (4 : ℕ) by norm_num,
    Real.rpow_natCast]

/-- **Strict hyperbolic sparsity witness**: `![3, 2] ∉ \mathcal{A}^{2, 5, 4/5}` even though
`![3, 2] ∈ \mathcal{A}^{2, 5}`. -/
theorem notMem_hyperbolicIndexSet_two_five_four_fifths :
    ![3, 2] ∉ hyperbolicIndexSet 2 5 (4 / 5) := by
  have hq : (0 : ℝ) < 4 / 5 := by norm_num
  rw [mem_hyperbolicIndexSet_iff hq, not_le, qQuasiNorm_eq_sum_rpow hq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h3 : (7 / 3 : ℝ) < (3 : ℝ) ^ (4 / 5 : ℝ) :=
    (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : (5 : ℕ) ≠ 0)).mp <| by
      rw [pow_five_rpow_four_fifths (by norm_num)]; norm_num
  have h2 : (3 / 2 : ℝ) < (2 : ℝ) ^ (4 / 5 : ℝ) :=
    (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : (5 : ℕ) ≠ 0)).mp <| by
      rw [pow_five_rpow_four_fifths (by norm_num)]; norm_num
  have h5 : (5 : ℝ) ^ (4 / 5 : ℝ) < 23 / 6 :=
    (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (5 : ℕ) ≠ 0)).mp <| by
      rw [pow_five_rpow_four_fifths (by norm_num)]; norm_num
  have hsum : (5 : ℝ) ^ (4 / 5 : ℝ) < (3 : ℝ) ^ (4 / 5 : ℝ) + (2 : ℝ) ^ (4 / 5 : ℝ) := by
    linarith
  have hfinal := Real.rpow_lt_rpow (by positivity) hsum (by norm_num : (0 : ℝ) < 1 / (4 / 5))
  rwa [← Real.rpow_mul (by norm_num), mul_one_div_cancel hq.ne', Real.rpow_one] at hfinal

/-- **Univariate collapse witness**: for `M = 2, p = 2, q = 1/2`, the mixed index `![1, 1]` is
excluded from $\mathcal{A}^{2, 2, 1/2}$. -/
theorem notMem_hyperbolicIndexSet_two_two_half :
    ![1, 1] ∉ hyperbolicIndexSet 2 2 (1 / 2) := by
  have hq : (0 : ℝ) < 1 / 2 := by norm_num
  rw [mem_hyperbolicIndexSet_iff hq, not_le, qQuasiNorm_eq_sum_rpow hq, Fin.sum_univ_two]; norm_num

/-- Non-vacuity of the collapsed hyperbolic set $\mathcal{A}^{2, 2, 1/2}$: univariate mode
`![2, 0]` remains present while mixed mode `![1, 1]` is removed. -/
theorem mem_hyperbolicIndexSet_two_two_half_two_zero :
    ![2, 0] ∈ hyperbolicIndexSet 2 2 (1 / 2) := by
  have hq : (0 : ℝ) < 1 / 2 := by norm_num
  rw [mem_hyperbolicIndexSet_iff hq, qQuasiNorm_eq_sum_rpow hq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, Nat.cast_zero,
    Real.zero_rpow hq.ne', add_zero]
  rw [← Real.rpow_mul (by norm_num)]; norm_num

end Witnesses
end Papers.arxiv_2402_10936
