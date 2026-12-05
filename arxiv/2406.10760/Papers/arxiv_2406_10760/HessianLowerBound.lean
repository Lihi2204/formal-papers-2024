module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Kuo Chen, Arnab Sen, Qiang Wu, "Joint
   parameter estimations for spin glasses", arXiv:2406.10760, https://arxiv.org/abs/2406.10760.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10760.Defs
public import Papers.arxiv_2406_10760.GraphPartition
public import Papers.arxiv_2406_10760.SmallBallBound

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Probability.Independence.Integration

/-!
# Bounded Local-Field Fractions and Exponential Lower Bound for the Hessian Dispersion

This module formalizes Section 4.3 and Theorem 1.5 of `arXiv:2406.10760`, establishing:

- **Proposition 4.8 (`prop:mi-bound`)**: by splitting the $T$-row submatrix $J_T = J_T^+ + J_T^-$
  into strictly upper-plus-cross and strictly lower triangular blocks with independent rows,
  applying Chebyshev's inequality to each coordinate and multiplicative Chernoff concentration
  (`ProbabilityTheory.iIndepFun.measureReal_sum_ge_one_add_mul_le_exp_bennettRate`) to the
  indicator counts of large local fields, at least $|T| / 2$ coordinates in a good subset
  $T \subseteq V$ satisfy $|m_i(\sigma)| \le M$ simultaneously for all $\sigma \in \{-1, +1\}^V$
  with probability at least $1 - 2 \cdot 10^{-|V|}$:
  - `prob_exists_spin_few_bounded_localFields_le_of_good` (single-$N$ bound for a given good $T$);
  - `prob_exists_spin_few_bounded_localFields_le_single` (single-$N$ bound);
  - `prop_mi_bound` (sequential form).
- **Theorem 1.5 (`thm:TN-check`)**: combining Proposition 4.8 with Proposition 4.4
  (`prob_min_subvector_localField_le_of_good`) over a finite $(\delta / 2)$-net of $[-M, M]$
  yields an exponential tail bound for $\min_\sigma \widetilde{T}_V(\beta, h \mid \sigma) \le c_0$:
  - `prob_min_tildeTN_le_single` (non-asymptotic single-$N$ bound under $\mathbb{E}[G_{ij}^2] \ge 1$
    and $\mathbb{E}[|G_{ij}|^3] \le B$);
  - `thm_TN_check` (sequential form under `IsThirdMomentSymmMatrix`, $d_{\max} \le C d$,
    $d \to \infty$, and $|V_n| \to \infty$);
  - `prob_min_tildeTN_le_of_var_ge` (rescaled single-$N$ corollary under
    $\sigma_0^2 \le \mathbb{E}[G_{ij}^2]$ and $\mathbb{E}[|G_{ij}|^3] \le B$ for $\sigma_0 > 0$).

## Main declarations

- `Papers.arxiv_2406_10760.prob_exists_spin_few_bounded_localFields_le_of_good`
- `Papers.arxiv_2406_10760.prob_exists_spin_few_bounded_localFields_le_single`
- `Papers.arxiv_2406_10760.prop_mi_bound`
- `Papers.arxiv_2406_10760.prob_min_tildeTN_le_single`
- `Papers.arxiv_2406_10760.thm_TN_check`
- `Papers.arxiv_2406_10760.prob_min_tildeTN_le_of_var_ge`

## Source correspondence

In `main.tex` (`arXiv:2406.10760`, lines 372–385 and 1813–1934):
- Proposition 4.8 (`\label{prop:mi-bound}`, lines 1822–1886):
  `prob_exists_spin_few_bounded_localFields_le_of_good`,
  `prob_exists_spin_few_bounded_localFields_le_single`, `prop_mi_bound`.
- Theorem 1.5 (`\label{thm:TN-check}`, lines 372–382, proved in Section 4.3, lines 1888–1934):
  `prob_min_tildeTN_le_single`, `thm_TN_check`, `prob_min_tildeTN_le_of_var_ge`.

## Formalization Notes

1. In `main.tex` line 378 (`thm:TN-check`), the statement refers to "Assumption `ass:graph` $(i)$"
   ($d / \log N \to \infty$), whereas its proof in Section 4 uses `ass:graph` $(ii)$
   ($d_{\max} \le C d$) together with $d \to \infty$; `thm_TN_check` states the exact hypotheses
   used in the proof ($d_{\max} \le C d$ eventually, $d \to \infty$, and $|V_n| \to \infty$).
2. In `main.tex` line 1906, expanding $\frac{(c'')^2}{N^2} \sum_{i, j \in B_\sigma} (m_i - m_j)^2$
   gives $\frac{2 (c'')^2 |B_\sigma|}{N^2} \sum_{i \in B_\sigma} (m_i - \bar{m}_{B_\sigma})^2$
   rather than $\frac{2 (c'')^2}{N} \sum_{i \in B_\sigma} (m_i - \bar{m}_{B_\sigma})^2$. Because
   $|B_\sigma| \ge |T| / 2 \ge N / (32 C)$, the valid lower factor is
   $\frac{(c'')^2}{16 C N}$, which changes only the positive constant $c_0$ and leaves Theorem 1.5
   intact.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2406_10760

/-! ### 1. Triangular Decomposition and Bounded Local-Field Fraction (Proposition 4.8) -/

section PropMiBound

private noncomputable def upperPairOf' {V : Type*} [LinearOrder V] (i j : V) (hij : i ≠ j) :
    {p : V × V // p.1 < p.2} :=
  if h : i < j then ⟨(i, j), h⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp h) hij.symm⟩

private lemma upperPairOf'_symm_entry {Ω V : Type*} [LinearOrder V]
    {G : Ω → Matrix V V ℝ} (hGsymm : ∀ ω, (G ω).IsSymm)
    {i j : V} (hij : i ≠ j) (ω : Ω) :
    G ω i j = G ω (upperPairOf' i j hij).1.1 (upperPairOf' i j hij).1.2 := by
  dsimp only [upperPairOf']
  split_ifs with h
  · rfl
  · exact (hGsymm ω).apply j i

private lemma integrable_sum_real' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using integrable_const (0 : ℝ)
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_real' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_sum_real' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [heq, integral_add hfa hfs, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sq_le_one_add_abs_cube (x : ℝ) : x ^ 2 ≤ 1 + |x| ^ 3 := by
  rw [← sq_abs]
  by_cases hx : |x| ≤ 1
  · nlinarith [abs_nonneg x, pow_nonneg (abs_nonneg x) 3]
  · push Not at hx
    have h1 : |x| ^ 2 ≤ |x| ^ 3 := by nlinarith [sq_nonneg |x|]
    linarith

private lemma integrable_sq_of_integrable_abs_cube {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_cube : Integrable (fun ω ↦ |f ω| ^ 3) μ) :
    Integrable (fun ω ↦ f ω ^ 2) μ := by
  refine ((integrable_const (1 : ℝ)).add hf_cube).mono' (hf_meas.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  change |f ω ^ 2| ≤ 1 + |f ω| ^ 3
  rw [abs_of_nonneg (sq_nonneg _)]
  exact sq_le_one_add_abs_cube (f ω)

private lemma integrable_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf_meas : AEMeasurable f μ) (hf_sq : Integrable (fun ω ↦ f ω ^ 2) μ) :
    Integrable f μ := by
  refine ((integrable_const (1 : ℝ)).add hf_sq).mono' hf_meas.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  change |f ω| ≤ 1 + f ω ^ 2
  rw [← sq_abs]
  nlinarith [sq_nonneg (|f ω| - 1)]

private lemma integral_sq_sum_indep_centered {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) {X : ι → Ω → ℝ}
    (hmeas : ∀ i ∈ s, Measurable (X i)) (hind : iIndepFun X P)
    (hsq : ∀ i ∈ s, Integrable (fun ω ↦ X i ω ^ 2) P)
    (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂P = 0) :
    Integrable (fun ω ↦ (∑ i ∈ s, X i ω) ^ 2) P ∧
      ∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂P = ∑ i ∈ s, ∫ ω, X i ω ^ 2 ∂P := by
  classical
  have hlin : ∀ i ∈ s, Integrable (X i) P := fun i hi ↦
    integrable_of_integrable_sq (hmeas i hi).aemeasurable (hsq i hi)
  have hprod_int : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ X i ω * X j ω) P := fun i hi j hj ↦ by
    by_cases hij : i = j
    · subst hij; simpa only [sq] using hsq i hi
    · exact (hind.indepFun hij).integrable_mul (hlin i hi) (hlin j hj)
  have hexpand : ∀ ω, (∑ i ∈ s, X i ω) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, X i ω * X j ω := fun ω ↦ by
    rw [sq, Finset.sum_mul_sum]
  have hint_sq : Integrable (fun ω ↦ (∑ i ∈ s, X i ω) ^ 2) P := by
    simp_rw [hexpand]
    exact integrable_sum_real' s fun i hi ↦ integrable_sum_real' s fun j hj ↦ hprod_int i hi j hj
  refine ⟨hint_sq, ?_⟩
  simp_rw [hexpand]
  rw [integral_sum_real' s fun i hi ↦ integrable_sum_real' s fun j hj ↦ hprod_int i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_sum_real' s fun j hj ↦ hprod_int i hi j hj]
  rw [Finset.sum_eq_single i]
  · simp_rw [sq]
  · intro j hj hji
    have hmul := (hind.indepFun hji.symm).integral_fun_mul_eq_mul_integral
      (hmeas i hi).aestronglyMeasurable (hmeas j hj).aestronglyMeasurable
    rw [hmul, hmean i hi, zero_mul]
  · intro hni; exact absurd hi hni

private lemma chebyshev_row_sum_le {Ω V : Type*} [MeasurableSpace Ω] [Fintype V]
    [LinearOrder V] {P : Measure Ω} [IsProbabilityMeasure P]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {G : Ω → Matrix V V ℝ} {V₂ C : ℝ}
    (hd_pos : 0 < Γ.averageDegree) (hV₂ : 0 ≤ V₂)
    (hdeg : ∀ i : V, (Γ.degree i : ℝ) ≤ C * Γ.averageDegree)
    (hGsymm : ∀ ω, (G ω).IsSymm) (hGmeas : ∀ i j, Measurable (fun ω ↦ G ω i j))
    (hGind : iIndepFun (fun (p : {p : V × V // p.1 < p.2}) ω ↦ G ω p.1.1 p.1.2) P)
    (hGint2 : ∀ p : {p : V × V // p.1 < p.2}, Integrable (fun ω ↦ G ω p.1.1 p.1.2 ^ 2) P)
    (hGmean : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, G ω p.1.1 p.1.2 ∂P = 0)
    (hGvar : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, G ω p.1.1 p.1.2 ^ 2 ∂P ≤ V₂)
    (i : V) (S : Finset V) (σ : V → Bool) {t : ℝ} (ht : 0 < t) :
    P.real {ω | t < |∑ j ∈ S, disorderCouplingMatrix Γ (G ω) i j * isingSpin (σ j)|} ≤
      V₂ * C / t ^ 2 := by
  let R : Finset V := S.filter fun j ↦ Γ.Adj i j
  let e : R ≃ Fin R.card := R.equivFin
  let X : Fin R.card → Ω → ℝ := fun k ω ↦
    let p := upperPairOf' i (e.symm k).1 (Γ.ne_of_adj (Finset.mem_filter.mp (e.symm k).2).2)
    (1 / √Γ.averageDegree * isingSpin (σ (e.symm k).1)) * G ω p.1.1 p.1.2
  have hinj : Function.Injective (fun k : Fin R.card ↦
      upperPairOf' i (e.symm k).1 (Γ.ne_of_adj (Finset.mem_filter.mp (e.symm k).2).2)) := by
    intro k₁ k₂ heq
    dsimp only [upperPairOf'] at heq
    have hne₁ : i ≠ (e.symm k₁).1 := Γ.ne_of_adj (Finset.mem_filter.mp (e.symm k₁).2).2
    have hne₂ : i ≠ (e.symm k₂).1 := Γ.ne_of_adj (Finset.mem_filter.mp (e.symm k₂).2).2
    split_ifs at heq with h₁ h₂ h₂ <;>
      obtain ⟨hf, hs⟩ := Prod.ext_iff.mp (congrArg Subtype.val heq) <;> dsimp only at hf hs
    · exact e.symm.injective (Subtype.ext hs)
    · exact absurd hf hne₂
    · exact absurd hf.symm hne₁
    · exact e.symm.injective (Subtype.ext hf)
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ measurable_const.mul (hGmeas _ _)
  have hX_ind : iIndepFun X P :=
    (hGind.precomp hinj).comp (fun k x ↦ (1 / √Γ.averageDegree * isingSpin (σ (e.symm k).1)) * x)
      (fun _ ↦ measurable_const.mul measurable_id)
  have hX_sq_int : ∀ k, Integrable (fun ω ↦ X k ω ^ 2) P := fun k ↦ by
    have heq : (fun ω ↦ X k ω ^ 2) = fun ω ↦
        (1 / Γ.averageDegree) *
          G ω (upperPairOf' i (e.symm k).1 (Γ.ne_of_adj (Finset.mem_filter.mp (e.symm k).2).2)).1.1
            (upperPairOf' i (e.symm k).1 (Γ.ne_of_adj (Finset.mem_filter.mp (e.symm k).2).2)).1.2
            ^ 2 := by
      ext ω; dsimp only [X]
      rw [mul_pow, mul_pow, isingSpin_sq, mul_one, one_div_pow, Real.sq_sqrt hd_pos.le]
    rw [heq]; exact (hGint2 _).const_mul _
  have hX_mean : ∀ k, ∫ ω, X k ω ∂P = 0 := fun k ↦ by
    dsimp only [X]; rw [integral_const_mul, hGmean, mul_zero]
  obtain ⟨hsum_sq_int, hsum_sq_eq⟩ := integral_sq_sum_indep_centered Finset.univ
    (fun k _ ↦ hX_meas k) hX_ind (fun k _ ↦ hX_sq_int k) (fun k _ ↦ hX_mean k)
  have hsum_eq : ∀ ω, ∑ j ∈ S, disorderCouplingMatrix Γ (G ω) i j * isingSpin (σ j) =
      ∑ k : Fin R.card, X k ω := fun ω ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun j ↦ Γ.Adj i j)]
    have hzero : ∑ j ∈ S.filter (fun j ↦ ¬ Γ.Adj i j),
        disorderCouplingMatrix Γ (G ω) i j * isingSpin (σ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [disorderCouplingMatrix_apply, (Finset.mem_filter.mp hj).2]
    rw [hzero, add_zero, ← Finset.sum_coe_sort R]
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    have hadj := (Finset.mem_filter.mp x.2).2
    simp only [X, Equiv.symm_apply_apply, disorderCouplingMatrix_apply, ite_eq_left hadj]
    rw [← upperPairOf'_symm_entry hGsymm (Γ.ne_of_adj hadj) ω]; ring
  have hsub : {ω | t < |∑ j ∈ S, disorderCouplingMatrix Γ (G ω) i j * isingSpin (σ j)|} ⊆
      {ω | t ^ 2 ≤ (∑ k : Fin R.card, X k ω) ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← hsum_eq ω, ← sq_abs (∑ j ∈ S, disorderCouplingMatrix Γ (G ω) i j * isingSpin (σ j))]
    exact pow_le_pow_left₀ ht.le hω.le 2
  have hmarkov : t ^ 2 * P.real {ω | t ^ 2 ≤ (∑ k : Fin R.card, X k ω) ^ 2} ≤
      ∫ ω, (∑ k : Fin R.card, X k ω) ^ 2 ∂P :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hsum_sq_int (t ^ 2)
  have hvar_le : ∫ ω, (∑ k : Fin R.card, X k ω) ^ 2 ∂P ≤ V₂ * C := by
    rw [hsum_sq_eq]
    have hterm : ∀ k : Fin R.card, ∫ ω, X k ω ^ 2 ∂P ≤ V₂ / Γ.averageDegree := fun k ↦ by
      let pk := upperPairOf' i (e.symm k).1 (Γ.ne_of_adj (Finset.mem_filter.mp (e.symm k).2).2)
      have heq : (fun ω ↦ X k ω ^ 2) = fun ω ↦
          (1 / Γ.averageDegree) * G ω pk.1.1 pk.1.2 ^ 2 := by
        ext ω; dsimp only [X, pk]
        rw [mul_pow, mul_pow, isingSpin_sq, mul_one, one_div_pow, Real.sq_sqrt hd_pos.le]
      rw [heq, integral_const_mul, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (hGvar _) hd_pos.le
    have hR_le_deg : (R.card : ℝ) ≤ (Γ.degree i : ℝ) := by
      have hsub_n : R ⊆ Γ.neighborFinset i := fun j hj ↦
        (Γ.mem_neighborFinset i j).mpr (Finset.mem_filter.mp hj).2
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact_mod_cast Finset.card_le_card hsub_n
    calc ∑ k : Fin R.card, ∫ ω, X k ω ^ 2 ∂P
        ≤ ∑ _k : Fin R.card, (V₂ / Γ.averageDegree) := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (R.card : ℝ) * (V₂ / Γ.averageDegree) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C * Γ.averageDegree) * (V₂ / Γ.averageDegree) :=
          mul_le_mul_of_nonneg_right (hR_le_deg.trans (hdeg i)) (by positivity)
      _ = V₂ * C := by field_simp [hd_pos.ne']
  have hprob_le : P.real {ω | t ^ 2 ≤ (∑ k : Fin R.card, X k ω) ^ 2} ≤ V₂ * C / t ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos ht)).mpr (by linarith)
  exact (measureReal_mono hsub).trans hprob_le

private lemma chernoff_tail_one_fifth_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) {f : ι → Ω → ℝ}
    (hf_meas : ∀ i ∈ s, Measurable (f i)) (hf_ind : iIndepFun f P)
    {M p : ℝ} (hp_pos : 0 < p) (hp_le : p ≤ 1 / 5)
    (hprob : ∀ i ∈ s, P.real {ω | M / 2 < |f i ω|} ≤ p) :
    P.real {ω | (s.card : ℝ) / 5 ≤
        ∑ i ∈ s, Set.indicator {ω | M / 2 < |f i ω|} (fun _ ↦ (1 : ℝ)) ω} ≤
      Real.exp (-(s.card : ℝ) * ((1 / 5 : ℝ) * Real.log (1 / (5 * p)) - (1 / 5 : ℝ))) := by
  let I : ι → Ω → ℝ := fun i ω ↦ Set.indicator {ω | M / 2 < |f i ω|} (fun _ ↦ (1 : ℝ)) ω
  have hset_meas : ∀ i ∈ s, MeasurableSet {ω | M / 2 < |f i ω|} := fun i hi ↦
    isOpen_lt continuous_const continuous_abs |>.measurableSet.preimage (hf_meas i hi)
  have hI_meas : ∀ i ∈ s, Measurable (I i) := fun i hi ↦
    measurable_const.indicator (hset_meas i hi)
  have hI_ind : iIndepFun I P :=
    hf_ind.comp (fun _ x ↦ Set.indicator {y : ℝ | M / 2 < |y|} (fun _ ↦ (1 : ℝ)) x)
      (fun _ ↦ measurable_const.indicator
        ((isOpen_lt continuous_const continuous_abs).measurableSet))
  have hI_01 : ∀ i ∈ s, ∀ᵐ ω ∂P, I i ω ∈ Set.Icc (0 : ℝ) 1 := fun i _ ↦ ae_of_all _ fun ω ↦ by
    dsimp only [I]
    by_cases hω : M / 2 < |f i ω|
    · simp [Set.indicator, hω]
    · simp [Set.indicator, hω]
  have hI_int : ∀ i ∈ s, ∫ ω, I i ω ∂P = P.real {ω | M / 2 < |f i ω|} := fun i hi ↦ by
    dsimp only [I]
    rw [integral_indicator_const (1 : ℝ) (hset_meas i hi), smul_eq_mul, mul_one]
  let m : ℝ := ∑ i ∈ s, ∫ ω, I i ω ∂P
  have hm_nn : 0 ≤ m := Finset.sum_nonneg fun i hi ↦ by
    rw [hI_int i hi]; exact measureReal_nonneg
  have hm_le : m ≤ (s.card : ℝ) * p := by
    calc m = ∑ i ∈ s, P.real {ω | M / 2 < |f i ω|} := Finset.sum_congr rfl hI_int
      _ ≤ ∑ _i ∈ s, p := Finset.sum_le_sum hprob
      _ = (s.card : ℝ) * p := by simp [Finset.sum_const, nsmul_eq_mul]
  rcases eq_or_lt_of_le hm_nn with hm0 | hm_pos
  · by_cases hs : s.card = 0
    · simp [hs]
    · have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
      have hae0 : ∀ i ∈ s, ∀ᵐ ω ∂P, I i ω = 0 := fun i hi ↦ by
        have hPi0 : P.real {ω | M / 2 < |f i ω|} = 0 := by
          have hle0 : ∑ j ∈ s, P.real {ω | M / 2 < |f j ω|} = 0 := by
            rw [← Finset.sum_congr rfl hI_int]; exact hm0.symm
          exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ measureReal_nonneg).mp hle0 i hi
        have hP0 : P {ω | M / 2 < |f i ω|} = 0 := by
          rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hPi0
          exact hPi0.resolve_right (measure_ne_top P _)
        filter_upwards [compl_mem_ae_iff.mpr hP0] with ω hω
        exact Set.indicator_of_notMem hω _
      have hae_sum : ∀ᵐ ω ∂P, ∑ i ∈ s, I i ω = 0 := by
        filter_upwards [(Filter.eventually_all_finset s).mpr hae0] with ω hω
        exact Finset.sum_eq_zero hω
      have hnull : P {ω | (s.card : ℝ) / 5 ≤ ∑ i ∈ s, I i ω} = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_sum)
        simp only [Set.mem_ofPred_eq] at hω ⊢
        linarith
      rw [measureReal_def, hnull, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  · have hq_ge : m ≤ (s.card : ℝ) / 5 := hm_le.trans (by
      calc (s.card : ℝ) * p ≤ (s.card : ℝ) * (1 / 5) :=
            mul_le_mul_of_nonneg_left hp_le (Nat.cast_nonneg _)
        _ = (s.card : ℝ) / 5 := by ring)
    let δ : ℝ := ((s.card : ℝ) / 5) / m - 1
    have hδ_nn : 0 ≤ δ := by
      dsimp only [δ]; rw [sub_nonneg, one_le_div hm_pos]; exact hq_ge
    have h1d : 1 + δ = ((s.card : ℝ) / 5) / m := by dsimp only [δ]; ring
    have h1dm : (1 + δ) * m = (s.card : ℝ) / 5 := by rw [h1d, div_mul_cancel₀ _ hm_pos.ne']
    have hchern := hI_ind.measureReal_sum_ge_one_add_mul_le_exp_bennettRate
      (fun i hi ↦ (hI_meas i hi).aemeasurable) hI_01 hδ_nn
    rw [show ∑ i ∈ s, P[I i] = m from rfl, h1dm] at hchern
    refine hchern.trans (Real.exp_le_exp.mpr ?_)
    have hlog_ge : Real.log (1 / (5 * p)) ≤ Real.log (((s.card : ℝ) / 5) / m) := by
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ (by positivity) hm_pos]
      have : 1 * m ≤ (s.card : ℝ) / 5 * (5 * p) := by linarith
      exact this
    have hben : m * bennettRate δ = ((s.card : ℝ) / 5) * Real.log (((s.card : ℝ) / 5) / m) -
        ((s.card : ℝ) / 5) + m := by
      rw [bennettRate_def, h1d]
      dsimp only [δ]
      field_simp [hm_pos.ne']; ring
    have hsc_nn : 0 ≤ (s.card : ℝ) / 5 := by positivity
    have hmul_log : ((s.card : ℝ) / 5) * Real.log (1 / (5 * p)) ≤
        ((s.card : ℝ) / 5) * Real.log (((s.card : ℝ) / 5) / m) :=
      mul_le_mul_of_nonneg_left hlog_ge hsc_nn
    nlinarith

/-- Non-asymptotic single-$N$ form of **Proposition 4.8 (`prop:mi-bound`)** for any given
$(1 / (16 C), d / 4)$-good subset $T \subseteq V$: under centered independent strictly
upper-triangular disorder with $\mathbb{E}[G_{ij}^2] \le V_2$ and $d_{\max} \le C d$, there exists
$M > 0$ depending only on $V_2$ and $C$ such that
$$\mathbb{P}\Bigl(\exists \sigma \in \{-1, +1\}^V,\;
|\{i \in T : |m_i(\sigma)| \le M\}| < |T| / 2\Bigr) \le 2 \cdot 10^{-|V|}.$$ -/
theorem prob_exists_spin_few_bounded_localFields_le_of_good {V₂ C : ℝ} (hV₂ : 0 < V₂) (hC : 0 < C) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V] [LinearOrder V]
        {P : Measure Ω} [IsProbabilityMeasure P]
        (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {G : Ω → Matrix V V ℝ}
        (_hd_pos : 0 < Γ.averageDegree)
        (_hdeg : ∀ i : V, (Γ.degree i : ℝ) ≤ C * Γ.averageDegree)
        {T : Finset V} (_hT_good : IsGoodVertexSubset Γ (1 / (16 * C)) (Γ.averageDegree / 4) T)
        (_hGsymm : ∀ ω, (G ω).IsSymm) (_hGmeas : ∀ i j, Measurable (fun ω ↦ G ω i j))
        (_hGind : iIndepFun (fun (p : {p : V × V // p.1 < p.2}) ω ↦ G ω p.1.1 p.1.2) P)
        (_hGint2 : ∀ p : {p : V × V // p.1 < p.2}, Integrable (fun ω ↦ G ω p.1.1 p.1.2 ^ 2) P)
        (_hGmean : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, G ω p.1.1 p.1.2 ∂P = 0)
        (_hGvar : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, G ω p.1.1 p.1.2 ^ 2 ∂P ≤ V₂),
        P.real {ω | ∃ σ : V → Bool,
          ((T.filter fun i ↦ |localField (disorderCouplingMatrix Γ (G ω)) σ i| ≤ M).card : ℝ) <
            (T.card : ℝ) / 2} ≤ 2 * (10 : ℝ)⁻¹ ^ Fintype.card V := by
  let α : ℝ := 80 * C * Real.log 20 + 1
  have hα_pos : 0 < α := by
    have hlog20 : 0 < Real.log 20 := Real.log_pos (by norm_num)
    dsimp only [α]; positivity
  let M : ℝ := √(20 * V₂ * C * Real.exp α)
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hM_sq : M ^ 2 = 20 * V₂ * C * Real.exp α := Real.sq_sqrt (by positivity)
  let p : ℝ := 4 * V₂ * C / M ^ 2
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_eq : 5 * p = Real.exp (-α) := by
    dsimp only [p]
    rw [hM_sq, Real.exp_neg]
    have hvc : V₂ * C ≠ 0 := by positivity
    have hexp : Real.exp α ≠ 0 := (Real.exp_pos α).ne'
    field_simp [hvc, hexp]; ring
  have hp_le : p ≤ 1 / 5 := by
    have h1 : Real.exp (-α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith [hp_eq]
  have hrate_ge : (1 / 5 : ℝ) * Real.log (1 / (5 * p)) - (1 / 5 : ℝ) ≥ 16 * C * Real.log 20 := by
    rw [hp_eq, Real.exp_neg, div_inv_eq_mul, one_mul, Real.log_exp]
    dsimp only [α]; linarith
  refine ⟨M, hM_pos, fun {Ω V} _ _ _ _ {P} _ Γ _ {G} hd_pos hdeg {T} hT_good hGsymm hGmeas hGind
      hGint2 hGmean hGvar ↦ ?_⟩
  have hT_good' := (isGoodVertexSubset_iff Γ).mp hT_good
  let N : ℕ := Fintype.card V
  have hT_card_ge : (N : ℝ) / (16 * C) ≤ (T.card : ℝ) := by
    simpa only [N, one_div, inv_mul_eq_div] using hT_good'.1
  have hsingle_σ : ∀ σ : V → Bool,
      P.real {ω | ((T.filter fun i ↦
        |localField (disorderCouplingMatrix Γ (G ω)) σ i| ≤ M).card : ℝ) < (T.card : ℝ) / 2} ≤
        2 * (20 : ℝ)⁻¹ ^ N := fun σ ↦ by
    let Spos : V → Finset V := fun i ↦ Finset.univ.filter fun j ↦ i < j ∨ j ∉ T
    let Sneg : V → Finset V := fun i ↦ Finset.univ.filter fun j ↦ j < i ∧ j ∈ T
    let mpos : V → Ω → ℝ := fun i ω ↦
      ∑ j ∈ Spos i, disorderCouplingMatrix Γ (G ω) i j * isingSpin (σ j)
    let mneg : V → Ω → ℝ := fun i ω ↦
      ∑ j ∈ Sneg i, disorderCouplingMatrix Γ (G ω) i j * isingSpin (σ j)
    have hm_split : ∀ (ω : Ω) (i : V), localField (disorderCouplingMatrix Γ (G ω)) σ i =
        mpos i ω + mneg i ω := fun ω i ↦ by
      rw [localField_apply]
      have hdisj : Disjoint (Spos i) (Sneg i) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with hlt | hnt
        · exact lt_asymm hlt h2.1
        · exact hnt h2.2
      have hcompl : ∀ j ∈ (Spos i ∪ Sneg i)ᶜ,
          disorderCouplingMatrix Γ (G ω) i j * isingSpin (σ j) = 0 := fun j hj ↦ by
        simp only [Finset.mem_compl, Finset.mem_union, Spos, Sneg, Finset.mem_filter,
          Finset.mem_univ, true_and, not_or, not_and] at hj
        have hji : j = i := by
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · exact absurd hlt hj.1.1
          · rfl
          · exact absurd (by_contra fun hnt ↦ hj.1.2 hnt) (fun hmem ↦ hj.2 hgt hmem)
        subst hji; rw [disorderCouplingMatrix_diag, zero_mul]
      rw [← Finset.sum_add_sum_compl (Spos i ∪ Sneg i), Finset.sum_eq_zero hcompl, add_zero,
        Finset.sum_union hdisj]
    have hentry_meas : ∀ i j : V, Measurable (fun ω ↦ disorderCouplingMatrix Γ (G ω) i j) :=
      fun i j ↦ by
        by_cases hadj : Γ.Adj i j
        · have heq : (fun ω ↦ disorderCouplingMatrix Γ (G ω) i j) =
              fun ω ↦ (1 / √Γ.averageDegree) * G ω i j := by
            ext ω; simp [disorderCouplingMatrix_apply, hadj]
          rw [heq]; exact measurable_const.mul (hGmeas i j)
        · have heq : (fun ω ↦ disorderCouplingMatrix Γ (G ω) i j) = fun _ ↦ 0 := by
            ext ω; simp [disorderCouplingMatrix_apply, hadj]
          rw [heq]; exact measurable_const
    have hmpos_meas : ∀ i : T, Measurable (mpos i.1) := fun i ↦
      Finset.measurable_sum (Spos i.1) fun j _ ↦ (hentry_meas i.1 j).mul measurable_const
    have hmneg_meas : ∀ i : T, Measurable (mneg i.1) := fun i ↦
      Finset.measurable_sum (Sneg i.1) fun j _ ↦ (hentry_meas i.1 j).mul measurable_const
    have hmpos_ind : iIndepFun (fun i : T ↦ mpos i.1) P := by
      let P_row : T → Finset {p : V × V // p.1 < p.2} := fun i ↦
        Finset.univ.filter fun p ↦ p.1.1 = i.1 ∨ (p.1.2 = i.1 ∧ p.1.1 ∉ T)
      have hdisj : Pairwise (Function.onFun Disjoint P_row) := by
        intro i₁ i₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro q hq₁ hq₂
        simp only [P_row, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
        have hval : i₁.1 ≠ i₂.1 := fun h ↦ hne (Subtype.ext h)
        rcases hq₁ with h1 | ⟨h1, hnt₁⟩ <;> rcases hq₂ with h2 | ⟨h2, hnt₂⟩
        · exact hval (h1.symm.trans h2)
        · exact hnt₂ (h1 ▸ i₁.2)
        · exact hnt₁ (h2 ▸ i₂.2)
        · exact hval (h1.symm.trans h2)
      have hblocks := ProbabilityTheory.iIndepFun.finsets_comp
        (fun q ↦ (hGmeas q.1.1 q.1.2).aemeasurable) hGind P_row hdisj
      let ψ : ∀ i : T, (P_row i → ℝ) → ℝ := fun i u ↦
        ∑ j : Spos i.1,
          if h : i.1 = j.1 then 0
          else if Γ.Adj i.1 j.1 then
            (1 / √Γ.averageDegree) *
              u ⟨upperPairOf' i.1 j.1 h, by
                have hj := (Finset.mem_filter.mp j.2).2
                simp only [P_row, Finset.mem_filter, Finset.mem_univ, true_and]
                dsimp only [upperPairOf']
                split_ifs with hlt
                · exact Or.inl rfl
                · rcases hj with hlt' | hnt
                  · exact absurd hlt' hlt
                  · exact Or.inr ⟨rfl, hnt⟩⟩ * isingSpin (σ j.1)
          else 0
      have hψ_meas : ∀ i : T, Measurable (ψ i) := fun i ↦
        Finset.measurable_sum Finset.univ fun j _ ↦ by
          by_cases h : i.1 = j.1
          · simp only [dite_eq_left h]; exact measurable_const
          · by_cases hadj : Γ.Adj i.1 j.1
            · simp only [dite_eq_right h, ite_eq_left hadj]
              exact (measurable_const.mul (measurable_pi_apply _)).mul measurable_const
            · simp only [dite_eq_right h, ite_eq_right hadj]; exact measurable_const
      have hcomp : (fun i : T ↦ mpos i.1) = fun i ω ↦ ψ i (fun q ↦ G ω q.1.1.1 q.1.1.2) := by
        ext i ω; simp only [mpos, ψ]; rw [← Finset.sum_coe_sort (Spos i.1)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : i.1 = j.1
        · rw [dite_eq_left h, ← h, disorderCouplingMatrix_diag, zero_mul]
        · by_cases hadj : Γ.Adj i.1 j.1
          · rw [dite_eq_right h, ite_eq_left hadj, disorderCouplingMatrix_apply, ite_eq_left hadj,
              ← upperPairOf'_symm_entry hGsymm h ω]
          · simp [h, hadj, disorderCouplingMatrix_apply]
      rw [hcomp]; exact hblocks.comp ψ hψ_meas
    have hmneg_ind : iIndepFun (fun i : T ↦ mneg i.1) P := by
      let P_row : T → Finset {p : V × V // p.1 < p.2} := fun i ↦
        Finset.univ.filter fun p ↦ p.1.2 = i.1 ∧ p.1.1 ∈ T
      have hdisj : Pairwise (Function.onFun Disjoint P_row) := by
        intro i₁ i₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro q hq₁ hq₂
        simp only [P_row, Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
        exact hne (Subtype.ext (hq₁.1.symm.trans hq₂.1))
      have hblocks := ProbabilityTheory.iIndepFun.finsets_comp
        (fun q ↦ (hGmeas q.1.1 q.1.2).aemeasurable) hGind P_row hdisj
      let ψ : ∀ i : T, (P_row i → ℝ) → ℝ := fun i u ↦
        ∑ j : Sneg i.1,
          if Γ.Adj i.1 j.1 then
            (1 / √Γ.averageDegree) *
              u ⟨⟨(j.1, i.1), (Finset.mem_filter.mp j.2).2.1⟩, by
                simp only [P_row, Finset.mem_filter, Finset.mem_univ, true_and]
                exact (Finset.mem_filter.mp j.2).2.2⟩ * isingSpin (σ j.1)
          else 0
      have hψ_meas : ∀ i : T, Measurable (ψ i) := fun i ↦
        Finset.measurable_sum Finset.univ fun j _ ↦ by
          by_cases hadj : Γ.Adj i.1 j.1
          · simp only [ite_eq_left hadj]
            exact (measurable_const.mul (measurable_pi_apply _)).mul measurable_const
          · simp only [ite_eq_right hadj]; exact measurable_const
      have hcomp : (fun i : T ↦ mneg i.1) = fun i ω ↦ ψ i (fun q ↦ G ω q.1.1.1 q.1.1.2) := by
        ext i ω; simp only [mneg, ψ]; rw [← Finset.sum_coe_sort (Sneg i.1)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hadj : Γ.Adj i.1 j.1
        · rw [ite_eq_left hadj, disorderCouplingMatrix_apply, ite_eq_left hadj,
            (hGsymm ω).apply j.1 i.1]
        · simp [hadj, disorderCouplingMatrix_apply]
      rw [hcomp]; exact hblocks.comp ψ hψ_meas
    have hcheb_pos : ∀ i : T, P.real {ω | M / 2 < |mpos i.1 ω|} ≤ p := fun i ↦ by
      have h1 := chebyshev_row_sum_le Γ hd_pos hV₂.le hdeg hGsymm hGmeas hGind hGint2 hGmean hGvar
        i.1 (Spos i.1) σ (half_pos hM_pos)
      exact h1.trans_eq (by dsimp only [p]; ring)
    have hcheb_neg : ∀ i : T, P.real {ω | M / 2 < |mneg i.1 ω|} ≤ p := fun i ↦ by
      have h1 := chebyshev_row_sum_le Γ hd_pos hV₂.le hdeg hGsymm hGmeas hGind hGint2 hGmean hGvar
        i.1 (Sneg i.1) σ (half_pos hM_pos)
      exact h1.trans_eq (by dsimp only [p]; ring)
    let Epos : Set Ω := {ω | ((Finset.univ : Finset T).card : ℝ) / 5 ≤
      ∑ i : T, Set.indicator {ω | M / 2 < |mpos i.1 ω|} (fun _ ↦ (1 : ℝ)) ω}
    let Eneg : Set Ω := {ω | ((Finset.univ : Finset T).card : ℝ) / 5 ≤
      ∑ i : T, Set.indicator {ω | M / 2 < |mneg i.1 ω|} (fun _ ↦ (1 : ℝ)) ω}
    have hsub_ev : {ω | ((T.filter fun i ↦
        |localField (disorderCouplingMatrix Γ (G ω)) σ i| ≤ M).card : ℝ) < (T.card : ℝ) / 2} ⊆
        Epos ∪ Eneg := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Epos, Eneg, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have hcard_univ : ((Finset.univ : Finset T).card : ℝ) = (T.card : ℝ) := by
        simp
      have hbad_pos : ((T.filter fun i ↦ M / 2 < |mpos i ω|).card : ℝ) < (T.card : ℝ) / 5 := by
        have hsum_eq : ∑ i : T,
            Set.indicator {ω | M / 2 < |mpos i.1 ω|} (fun _ ↦ (1 : ℝ)) ω =
            ((T.filter fun i ↦ M / 2 < |mpos i ω|).card : ℝ) := by
          rw [Finset.sum_coe_sort T (fun i ↦
            Set.indicator {ω | M / 2 < |mpos i ω|} (fun _ ↦ (1 : ℝ)) ω)]
          simp [Set.indicator_apply]
        linarith [hnot.1]
      have hbad_neg : ((T.filter fun i ↦ M / 2 < |mneg i ω|).card : ℝ) < (T.card : ℝ) / 5 := by
        have hsum_eq : ∑ i : T,
            Set.indicator {ω | M / 2 < |mneg i.1 ω|} (fun _ ↦ (1 : ℝ)) ω =
            ((T.filter fun i ↦ M / 2 < |mneg i ω|).card : ℝ) := by
          rw [Finset.sum_coe_sort T (fun i ↦
            Set.indicator {ω | M / 2 < |mneg i ω|} (fun _ ↦ (1 : ℝ)) ω)]
          simp [Set.indicator_apply]
        linarith [hnot.2]
      have hbad_tot : (T.filter fun i ↦
          M < |localField (disorderCouplingMatrix Γ (G ω)) σ i|).card ≤
          (T.filter fun i ↦ M / 2 < |mpos i ω|).card +
          (T.filter fun i ↦ M / 2 < |mneg i ω|).card := by
        have hsub_f : (T.filter fun i ↦ M < |localField (disorderCouplingMatrix Γ (G ω)) σ i|) ⊆
            (T.filter fun i ↦ M / 2 < |mpos i ω|) ∪ (T.filter fun i ↦ M / 2 < |mneg i ω|) := by
          intro i hi
          obtain ⟨hiT, hgt⟩ := Finset.mem_filter.mp hi
          rw [hm_split ω i] at hgt
          have htri := abs_add_le (mpos i ω) (mneg i ω)
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_cases h1 : M / 2 < |mpos i ω|
          · exact Or.inl ⟨hiT, h1⟩
          · exact Or.inr ⟨hiT, by linarith⟩
        exact (Finset.card_le_card hsub_f).trans (Finset.card_union_le _ _)
      have hsplit_T :
          (T.filter fun i ↦ |localField (disorderCouplingMatrix Γ (G ω)) σ i| ≤ M).card +
          (T.filter fun i ↦ M < |localField (disorderCouplingMatrix Γ (G ω)) σ i|).card =
          T.card := by
        have hnot_le : (T.filter fun i ↦ M < |localField (disorderCouplingMatrix Γ (G ω)) σ i|) =
            T.filter fun i ↦ ¬ (|localField (disorderCouplingMatrix Γ (G ω)) σ i| ≤ M) := by
          ext i; simp [not_le]
        rw [hnot_le]; exact Finset.card_filter_add_card_filter_not _
      have hbad_tot_r : ((T.filter fun i ↦
          M < |localField (disorderCouplingMatrix Γ (G ω)) σ i|).card : ℝ) <
          (2 / 5 : ℝ) * (T.card : ℝ) := by
        have hcast : ((T.filter fun i ↦
            M < |localField (disorderCouplingMatrix Γ (G ω)) σ i|).card : ℝ) ≤
            ((T.filter fun i ↦ M / 2 < |mpos i ω|).card : ℝ) +
            ((T.filter fun i ↦ M / 2 < |mneg i ω|).card : ℝ) := by exact_mod_cast hbad_tot
        linarith
      have hsplit_r : ((T.filter fun i ↦
          |localField (disorderCouplingMatrix Γ (G ω)) σ i| ≤ M).card : ℝ) +
          ((T.filter fun i ↦ M < |localField (disorderCouplingMatrix Γ (G ω)) σ i|).card : ℝ) =
          (T.card : ℝ) := by exact_mod_cast hsplit_T
      simp only [Set.mem_ofPred_eq] at hω
      linarith
    have hexp_le : Real.exp (-((Finset.univ : Finset T).card : ℝ) *
        ((1 / 5 : ℝ) * Real.log (1 / (5 * p)) - (1 / 5 : ℝ))) ≤ (20 : ℝ)⁻¹ ^ N := by
      have hcard_eq : ((Finset.univ : Finset T).card : ℝ) = (T.card : ℝ) := by
        simp
      rw [hcard_eq]
      have hprod : (N : ℝ) * Real.log 20 ≤
          (T.card : ℝ) * ((1 / 5 : ℝ) * Real.log (1 / (5 * p)) - (1 / 5 : ℝ)) := by
        calc (N : ℝ) * Real.log 20
            = ((N : ℝ) / (16 * C)) * (16 * C * Real.log 20) := by field_simp [hC.ne']
          _ ≤ (T.card : ℝ) * ((1 / 5 : ℝ) * Real.log (1 / (5 * p)) - (1 / 5 : ℝ)) := by
              have hlog20 : 0 ≤ 16 * C * Real.log 20 := by
                have : 0 < Real.log 20 := Real.log_pos (by norm_num); positivity
              exact mul_le_mul hT_card_ge hrate_ge hlog20 (Nat.cast_nonneg _)
      have h20 : Real.exp (-((N : ℝ) * Real.log 20)) = (20 : ℝ)⁻¹ ^ N := by
        rw [show -((N : ℝ) * Real.log 20) = (N : ℝ) * Real.log (20 : ℝ)⁻¹ by
          rw [Real.log_inv]; ring, mul_comm, Real.exp_mul, Real.exp_log (by norm_num),
          Real.rpow_natCast]
      rw [← h20]
      exact Real.exp_le_exp.mpr (by linarith)
    have hP_pos := (chernoff_tail_one_fifth_le Finset.univ (fun i _ ↦ hmpos_meas i) hmpos_ind
      hp_pos hp_le (fun i _ ↦ hcheb_pos i)).trans hexp_le
    have hP_neg := (chernoff_tail_one_fifth_le Finset.univ (fun i _ ↦ hmneg_meas i) hmneg_ind
      hp_pos hp_le (fun i _ ↦ hcheb_neg i)).trans hexp_le
    calc P.real _
        ≤ P.real (Epos ∪ Eneg) := measureReal_mono hsub_ev
      _ ≤ P.real Epos + P.real Eneg := measureReal_union_le Epos Eneg
      _ ≤ (20 : ℝ)⁻¹ ^ N + (20 : ℝ)⁻¹ ^ N := add_le_add hP_pos hP_neg
      _ = 2 * (20 : ℝ)⁻¹ ^ N := by ring
  have hsub_u : {ω | ∃ σ : V → Bool, ((T.filter fun i ↦
      |localField (disorderCouplingMatrix Γ (G ω)) σ i| ≤ M).card : ℝ) < (T.card : ℝ) / 2} ⊆
      ⋃ σ ∈ (Finset.univ : Finset (V → Bool)), {ω | ((T.filter fun i ↦
        |localField (disorderCouplingMatrix Γ (G ω)) σ i| ≤ M).card : ℝ) < (T.card : ℝ) / 2} := by
    intro ω ⟨σ, hσ⟩; exact Set.mem_biUnion (Finset.mem_univ σ) hσ
  have hcard_spin : (Fintype.card (V → Bool) : ℝ) = (2 : ℝ) ^ N := by
    rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  calc P.real _
      ≤ ∑ σ ∈ (Finset.univ : Finset (V → Bool)), P.real {ω | ((T.filter fun i ↦
          |localField (disorderCouplingMatrix Γ (G ω)) σ i| ≤ M).card : ℝ) < (T.card : ℝ) / 2} :=
        (measureReal_mono hsub_u (measure_ne_top P _)).trans
          (measureReal_biUnion_finset_le Finset.univ _)
    _ ≤ ∑ _σ ∈ (Finset.univ : Finset (V → Bool)), (2 * (20 : ℝ)⁻¹ ^ N) :=
        Finset.sum_le_sum fun σ _ ↦ hsingle_σ σ
    _ = (2 : ℝ) ^ N * (2 * (20 : ℝ)⁻¹ ^ N) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_spin]
    _ = 2 * ((2 : ℝ) * (20 : ℝ)⁻¹) ^ N := by rw [mul_pow]; ring
    _ = 2 * (10 : ℝ)⁻¹ ^ N := by norm_num

/-- Non-asymptotic single-$N$ form of **Proposition 4.8 (`prop:mi-bound`)**: for any $V_2, C > 0$,
there exists $M > 0$ such that for any graph on $|V| \ge 2$ vertices with $0 < d$ and
$d_{\max} \le C d$ and centered independent upper-triangular disorder with
$\mathbb{E}[G_{ij}^2] \le V_2$, there is a good subset $T \subseteq V$ satisfying the bounded
local-field fraction event with failure probability at most $2 \cdot 10^{-|V|}$. -/
theorem prob_exists_spin_few_bounded_localFields_le_single {V₂ C : ℝ}
    (hV₂ : 0 < V₂) (hC : 0 < C) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V] [LinearOrder V]
        {P : Measure Ω} [IsProbabilityMeasure P]
        (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {G : Ω → Matrix V V ℝ}
        (_hN : 2 ≤ Fintype.card V) (_hd_pos : 0 < Γ.averageDegree)
        (_hdeg : ∀ i : V, (Γ.degree i : ℝ) ≤ C * Γ.averageDegree)
        (_hGsymm : ∀ ω, (G ω).IsSymm) (_hGmeas : ∀ i j, Measurable (fun ω ↦ G ω i j))
        (_hGind : iIndepFun (fun (p : {p : V × V // p.1 < p.2}) ω ↦ G ω p.1.1 p.1.2) P)
        (_hGint2 : ∀ p : {p : V × V // p.1 < p.2}, Integrable (fun ω ↦ G ω p.1.1 p.1.2 ^ 2) P)
        (_hGmean : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, G ω p.1.1 p.1.2 ∂P = 0)
        (_hGvar : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, G ω p.1.1 p.1.2 ^ 2 ∂P ≤ V₂),
        ∃ T : Finset V, T.card ≤ Fintype.card V / 2 ∧
          IsGoodVertexSubset Γ (1 / (16 * C)) (Γ.averageDegree / 4) T ∧
          P.real {ω | ∃ σ : V → Bool,
            ((T.filter fun i ↦ |localField (disorderCouplingMatrix Γ (G ω)) σ i| ≤ M).card : ℝ) <
              (T.card : ℝ) / 2} ≤ 2 * (10 : ℝ)⁻¹ ^ Fintype.card V := by
  obtain ⟨M, hM_pos, hgood⟩ := prob_exists_spin_few_bounded_localFields_le_of_good hV₂ hC
  refine ⟨M, hM_pos, fun {Ω V} _ _ _ _ {P} _ Γ _ {G} hN hd_pos hdeg hGsymm hGmeas hGind hGint2
      hGmean hGvar ↦ ?_⟩
  obtain ⟨T, hT_card, hT_good⟩ := exists_good_vertex_subset Γ hN hd_pos hdeg
  exact ⟨T, hT_card, hT_good,
    hgood Γ hd_pos hdeg hT_good hGsymm hGmeas hGind hGint2 hGmean hGvar⟩

/-- **Proposition 4.8 (`prop:mi-bound`, sequential form)**: under `IsThirdMomentSymmMatrix`,
$d_{\max} \le C d$ eventually along `atTop`, $d > 0$ eventually, and $|V_n| \to \infty$, there exist
constants $M, K > 0$ such that for every $n \in \mathbb{N}$ (with a good subset $T_n \subseteq V_n$
whenever $|V_n| \ge 2$, $d_n > 0$, and $d_{\max, n} \le C d_n$),
$$\mathbb{P}_n\Bigl(\exists \sigma \in \{-1, +1\}^{V_n},\;
|\{i \in T_n : |m_i(\sigma)| \le M\}| < |T_n| / 2\Bigr) \le K / 10^{|V_n|}.$$ -/
theorem prop_mi_bound {B C : ℝ} (hC : 0 < C)
    {Ω V : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (V n)]
    [∀ n, DecidableEq (V n)] [∀ n, LinearOrder (V n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Γ : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (Γ n).Adj]
    (G : ∀ n, Ω n → Matrix (V n) (V n) ℝ)
    (hG : ∀ n, IsThirdMomentSymmMatrix (P n) (G n) B)
    (hdeg : ∀ᶠ n in atTop, ∀ i : V n, ((Γ n).degree i : ℝ) ≤ C * (Γ n).averageDegree)
    (hd_pos : ∀ᶠ n in atTop, 0 < (Γ n).averageDegree)
    (hN_top : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop) :
    ∃ M : ℝ, 0 < M ∧ ∃ K : ℝ, 0 < K ∧
      ∀ n : ℕ, ∃ T : Finset (V n),
        ((2 ≤ Fintype.card (V n) ∧ 0 < (Γ n).averageDegree ∧
          ∀ i : V n, ((Γ n).degree i : ℝ) ≤ C * (Γ n).averageDegree) →
            T.card ≤ Fintype.card (V n) / 2 ∧
            IsGoodVertexSubset (Γ n) (1 / (16 * C)) ((Γ n).averageDegree / 4) T) ∧
        (P n).real {ω | ∃ σ : V n → Bool,
          ((T.filter fun i ↦
            |localField (disorderCouplingMatrix (Γ n) (G n ω)) σ i| ≤ M).card : ℝ) <
            (T.card : ℝ) / 2} ≤ K / (10 : ℝ) ^ Fintype.card (V n) := by
  classical
  obtain ⟨M, hM_pos, hsingle⟩ := prob_exists_spin_few_bounded_localFields_le_single zero_lt_one hC
  have hev : ∀ᶠ n : ℕ in atTop,
      2 ≤ Fintype.card (V n) ∧ 0 < (Γ n).averageDegree ∧
      ∀ i : V n, ((Γ n).degree i : ℝ) ≤ C * (Γ n).averageDegree := by
    filter_upwards [hN_top.eventually (eventually_ge_atTop 2), hd_pos, hdeg] with n hNn hdn hdegn
    exact ⟨by exact_mod_cast hNn, hdn, hdegn⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  have hne_range : (Finset.range (N₀ + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let K : ℝ := max 2 ((Finset.range (N₀ + 1)).sup' hne_range fun n ↦ (10 : ℝ) ^ Fintype.card (V n))
  have hK_pos : 0 < K := lt_of_lt_of_le two_pos (le_max_left _ _)
  refine ⟨M, hM_pos, K, hK_pos, fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · obtain ⟨hN2, hdn, hdeg_n⟩ := hN₀ n hn
    obtain ⟨_, hsymm, _, hmeas, hind, hmom⟩ := isThirdMomentSymmMatrix_iff.mp (hG n)
    have hint2 : ∀ p : {p : V n × V n // p.1 < p.2},
        Integrable (fun ω ↦ G n ω p.1.1 p.1.2 ^ 2) (P n) := fun p ↦
      integrable_sq_of_integrable_abs_cube (hmeas _ _).aemeasurable (hmom p).1
    obtain ⟨T, hT_card, hT_good, hprob⟩ := hsingle (Γ n) hN2 hdn hdeg_n hsymm hmeas hind hint2
      (fun p ↦ (hmom p).2.1) (fun p ↦ le_of_eq (hmom p).2.2.1)
    refine ⟨T, fun _ ↦ ⟨hT_card, hT_good⟩, ?_⟩
    have h1 : 2 * (10 : ℝ)⁻¹ ^ Fintype.card (V n) = 2 / (10 : ℝ) ^ Fintype.card (V n) := by
      rw [inv_pow, div_eq_mul_inv]
    rw [h1] at hprob
    exact hprob.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hn
    have hpow_le_K : (10 : ℝ) ^ Fintype.card (V n) ≤ K :=
      (Finset.le_sup' (fun k ↦ (10 : ℝ) ^ Fintype.card (V k))
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    have hdiv_ge_one : 1 ≤ K / (10 : ℝ) ^ Fintype.card (V n) :=
      (one_le_div (by positivity)).mpr hpow_le_K
    by_cases hcond : 2 ≤ Fintype.card (V n) ∧ 0 < (Γ n).averageDegree ∧
        ∀ i : V n, ((Γ n).degree i : ℝ) ≤ C * (Γ n).averageDegree
    · obtain ⟨T, hT_card, hT_good⟩ := exists_good_vertex_subset (Γ n) hcond.1 hcond.2.1 hcond.2.2
      exact ⟨T, fun _ ↦ ⟨hT_card, hT_good⟩, measureReal_le_one.trans hdiv_ge_one⟩
    · exact ⟨∅, fun h ↦ absurd h hcond, measureReal_le_one.trans hdiv_ge_one⟩

end PropMiBound

/-! ### 2. Exponential Lower Bound for `tildeTN` (Theorem 1.5 and Rescaled Corollary) -/

section ThmTNCheck

private lemma exists_interval_eps_net' {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) :
    ∃ D : Finset ℝ,
      (∀ γ ∈ Set.Icc (-M) M, ∃ e ∈ D, |γ - e| ≤ ε) ∧
      (D.card : ℝ) ≤ 2 * M / ε + 2 := by
  let m : ℕ := Nat.ceil (2 * M / ε)
  let D : Finset ℝ := (Finset.range (m + 1)).image fun k : ℕ ↦ -M + (k : ℝ) * ε
  refine ⟨D, ?_, ?_⟩
  · intro γ hγ
    have hpos : 0 ≤ (γ + M) / ε := div_nonneg (by linarith [hγ.1]) hε.le
    let k : ℕ := Nat.floor ((γ + M) / ε)
    have hk_le_real : (k : ℝ) ≤ (γ + M) / ε := Nat.floor_le hpos
    have hdiv_le : (γ + M) / ε ≤ 2 * M / ε :=
      div_le_div_of_nonneg_right (by linarith [hγ.2]) hε.le
    have hk_mem : k ∈ Finset.range (m + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le (hdiv_le.trans (Nat.le_ceil _))))
    refine ⟨-M + (k : ℝ) * ε, Finset.mem_image_of_mem _ hk_mem, ?_⟩
    have h1 : (k : ℝ) * ε ≤ γ + M := (le_div_iff₀ hε).mp hk_le_real
    have h2 : γ + M < ((k : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hcard : D.card ≤ m + 1 :=
      Finset.card_image_le.trans (by simp only [Finset.card_range, le_refl])
    have hceil_lt : (m : ℝ) < 2 * M / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have hcard_r : (D.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hcard
    linarith

private lemma sum_sq_sub_eq_two_card_mul_sum_sq_sub_mean {V : Type*} (A : Finset V) (f : V → ℝ)
    (hA : A.Nonempty) :
    let mA : ℝ := (∑ i ∈ A, f i) / (A.card : ℝ)
    ∑ i ∈ A, ∑ j ∈ A, (f i - f j) ^ 2 = 2 * (A.card : ℝ) * ∑ i ∈ A, (f i - mA) ^ 2 := by
  intro mA
  have hA_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne'
  have hsum_mA : ∑ i ∈ A, (f i - mA) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp only [mA]; field_simp [hA_ne]; ring
  calc ∑ i ∈ A, ∑ j ∈ A, (f i - f j) ^ 2
      = ∑ i ∈ A, ∑ j ∈ A, (((f i - mA) - (f j - mA)) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
    _ = ∑ i ∈ A, ∑ j ∈ A, ((f i - mA) ^ 2 - 2 * (f i - mA) * (f j - mA) + (f j - mA) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
    _ = ∑ i ∈ A, ((A.card : ℝ) * (f i - mA) ^ 2 - 2 * (f i - mA) * (∑ j ∈ A, (f j - mA)) +
          ∑ j ∈ A, (f j - mA) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
    _ = ∑ i ∈ A, ((A.card : ℝ) * (f i - mA) ^ 2 + ∑ j ∈ A, (f j - mA) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hsum_mA, mul_zero, sub_zero]
    _ = 2 * (A.card : ℝ) * ∑ i ∈ A, (f i - mA) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring

private lemma sechSq_ge_of_abs_le {V : Type*} [Fintype V] (J : Matrix V V ℝ) (σ : V → Bool)
    {β h M : ℝ} (hβ : 0 < β) {i : V} (hi : |localField J σ i| ≤ M) :
    (Real.cosh (β * M + |h|))⁻¹ ^ 2 ≤ sechSq J σ β h i := by
  rw [sechSq_apply]
  have habs : |β * localField J σ i + h| ≤ β * M + |h| := by
    calc |β * localField J σ i + h|
        ≤ |β * localField J σ i| + |h| := abs_add_le _ _
      _ = β * |localField J σ i| + |h| := by rw [abs_mul, abs_of_pos hβ]
      _ ≤ β * M + |h| := by nlinarith
  have hcosh : Real.cosh (β * localField J σ i + h) ≤ Real.cosh (β * M + |h|) := by
    rw [Real.cosh_le_cosh,
      abs_of_nonneg (show 0 ≤ β * M + |h| by linarith [abs_nonneg (β * localField J σ i + h)])]
    exact habs
  have hinv : (Real.cosh (β * M + |h|))⁻¹ ≤ (Real.cosh (β * localField J σ i + h))⁻¹ :=
    inv_anti₀ (Real.cosh_pos _) hcosh
  exact pow_le_pow_left₀ (inv_nonneg.mpr (Real.cosh_pos _).le) hinv 2

/-- Non-asymptotic single-$N$ form of **Theorem 1.5 (`thm:TN-check`)**: for any $\beta > 0$,
$h \in \mathbb{R}$, and $B, C > 0$, there exist explicit constants $c_0, c, K, d_0 > 0$ depending
only on $(\beta, h, B, C)$ such that for every finite graph $\mathcal{G}$ on $|V| \ge 2$ vertices
with $d \ge d_0$ and $d_{\max} \le C d$ and every symmetric random matrix $G$ whose strictly
upper-triangular entries are independent, centered, with $\mathbb{E}[G_{ij}^2] \ge 1$ and
$\mathbb{E}[|G_{ij}|^3] \le B$,
$$\mathbb{P}\Bigl(\min_{\sigma \in \{-1, +1\}^V} \widetilde{T}_V(\beta, h \mid \sigma) \le c_0\Bigr)
\le K \exp(-c |V|).$$ -/
theorem prob_min_tildeTN_le_single {β h B C : ℝ} (hβ : 0 < β) (hB : 0 < B) (hC : 0 < C) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∃ d₀ : ℝ, 0 < d₀ ∧
      ∀ {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V] [LinearOrder V]
        {P : Measure Ω} [IsProbabilityMeasure P]
        (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {G : Ω → Matrix V V ℝ}
        (_hN : 2 ≤ Fintype.card V) (_hd₀ : d₀ ≤ Γ.averageDegree)
        (_hdeg : ∀ i : V, (Γ.degree i : ℝ) ≤ C * Γ.averageDegree)
        (_hGsymm : ∀ ω, (G ω).IsSymm) (_hGmeas : ∀ i j, Measurable (fun ω ↦ G ω i j))
        (_hGind : iIndepFun (fun (p : {p : V × V // p.1 < p.2}) ω ↦ G ω p.1.1 p.1.2) P)
        (_hGint3 : ∀ p : {p : V × V // p.1 < p.2}, Integrable (fun ω ↦ |G ω p.1.1 p.1.2| ^ 3) P)
        (_hGmean : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, G ω p.1.1 p.1.2 ∂P = 0)
        (_hGvar : ∀ p : {p : V × V // p.1 < p.2}, 1 ≤ ∫ ω, G ω p.1.1 p.1.2 ^ 2 ∂P)
        (_hGmom3 : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, |G ω p.1.1 p.1.2| ^ 3 ∂P ≤ B),
        P.real {ω | ∃ σ : V → Bool,
          tildeTN (disorderCouplingMatrix Γ (G ω)) σ β h ≤ c₀} ≤
            K * Real.exp (-c * (Fintype.card V : ℝ)) := by
  classical
  obtain ⟨δ, hδ_pos, d₀, hd₀_pos, hsb⟩ := prob_min_subvector_localField_le_of_good hB hC
  obtain ⟨M, hM_pos, hmi⟩ := prob_exists_spin_few_bounded_localFields_le_of_good
    (by linarith : 0 < 1 + B) hC
  obtain ⟨D, hD_cov, hD_card⟩ := exists_interval_eps_net' hM_pos (half_pos hδ_pos)
  let c'' : ℝ := (Real.cosh (β * M + |h|))⁻¹ ^ 2
  have hc''_pos : 0 < c'' := pow_pos (inv_pos.mpr (Real.cosh_pos _)) 2
  let c₀ : ℝ := c'' ^ 2 * δ ^ 2 / (64 * C)
  let c : ℝ := Real.log 5
  let K : ℝ := 2 + (4 * M / δ + 2)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hc_pos : 0 < c := Real.log_pos (by norm_num)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨c₀, hc₀_pos, c, hc_pos, K, hK_pos, d₀, hd₀_pos,
    fun {Ω V} _ _ _ _ {P} _ Γ _ {G} hN hd₀ hdeg hGsymm hGmeas hGind hGint3 hGmean hGvar hGmom3 ↦ ?_⟩
  have hd_pos : 0 < Γ.averageDegree := hd₀_pos.trans_le hd₀
  let N : ℕ := Fintype.card V
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨T, _, hT_good⟩ := exists_good_vertex_subset Γ hN hd_pos hdeg
  have hT_good' := (isGoodVertexSubset_iff Γ).mp hT_good
  have hGint2 : ∀ p : {p : V × V // p.1 < p.2}, Integrable (fun ω ↦ G ω p.1.1 p.1.2 ^ 2) P :=
    fun p ↦ integrable_sq_of_integrable_abs_cube (hGmeas _ _).aemeasurable (hGint3 p)
  have hGvar_ub : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, G ω p.1.1 p.1.2 ^ 2 ∂P ≤ 1 + B := fun p ↦ by
    have h1 : ∫ ω, G ω p.1.1 p.1.2 ^ 2 ∂P ≤ ∫ ω, ((1 : ℝ) + |G ω p.1.1 p.1.2| ^ 3) ∂P :=
      integral_mono (hGint2 p) ((integrable_const (1 : ℝ)).add (hGint3 p))
        (fun ω ↦ sq_le_one_add_abs_cube (G ω p.1.1 p.1.2))
    rw [integral_add (integrable_const (1 : ℝ)) (hGint3 p), integral_const, probReal_univ,
      smul_eq_mul, mul_one] at h1
    linarith [hGmom3 p]
  let E_bdd : Set Ω := {ω | ∃ σ : V → Bool,
    ((T.filter fun i ↦ |localField (disorderCouplingMatrix Γ (G ω)) σ i| ≤ M).card : ℝ) <
      (T.card : ℝ) / 2}
  let E_sb : Set Ω := ⋃ σ : V → Bool, ⋃ e ∈ D,
    {ω | ∃ A ⊆ T, (T.card : ℝ) / 2 ≤ (A.card : ℝ) ∧
      √(∑ i ∈ A, (localField (disorderCouplingMatrix Γ (G ω)) σ i - e) ^ 2) ≤ δ * √(N : ℝ)}
  have hsub_tot :
      {ω | ∃ σ : V → Bool, tildeTN (disorderCouplingMatrix Γ (G ω)) σ β h ≤ c₀} ⊆
        E_bdd ∪ E_sb := by
    intro ω ⟨σ, hTN⟩
    let J := disorderCouplingMatrix Γ (G ω)
    let Bσ : Finset V := T.filter fun i ↦ |localField J σ i| ≤ M
    by_cases hBcard : (Bσ.card : ℝ) < (T.card : ℝ) / 2
    · exact Or.inl ⟨σ, hBcard⟩
    · right
      push Not at hBcard
      have hB_ge_N : (N : ℝ) / (32 * C) ≤ (Bσ.card : ℝ) := by
        have h1 : (N : ℝ) / (32 * C) = (1 / (16 * C) * (N : ℝ)) / 2 := by ring
        linarith [hT_good'.1]
      have hB_pos : 0 < (Bσ.card : ℝ) := lt_of_lt_of_le (by positivity) hB_ge_N
      have hB_ne : Bσ.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hB_pos)
      let mB : ℝ := (∑ i ∈ Bσ, localField J σ i) / (Bσ.card : ℝ)
      have hmB_mem : mB ∈ Set.Icc (-M) M := by
        have habs_mB : |mB| ≤ M := by
          dsimp only [mB]
          rw [abs_div, abs_of_pos hB_pos, div_le_iff₀ hB_pos]
          calc |∑ i ∈ Bσ, localField J σ i|
              ≤ ∑ i ∈ Bσ, |localField J σ i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i ∈ Bσ, M := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
            _ = M * (Bσ.card : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
        exact abs_le.mp habs_mB
      obtain ⟨e, heD, hdist⟩ := hD_cov mB hmB_mem
      have hTN_ge : (c'' ^ 2 / (16 * C * (N : ℝ))) * ∑ i ∈ Bσ, (localField J σ i - mB) ^ 2 ≤
          tildeTN J σ β h := by
        rw [tildeTN_def]
        have hterm_nn : ∀ i j : V,
            0 ≤ sechSq J σ β h i * sechSq J σ β h j *
              (localField J σ i - localField J σ j) ^ 2 := fun i j ↦
          mul_nonneg (mul_nonneg (sechSq_pos J σ β h i).le (sechSq_pos J σ β h j).le)
            (sq_nonneg _)
        have hsum_sub : ∑ i ∈ Bσ, ∑ j ∈ Bσ,
            sechSq J σ β h i * sechSq J σ β h j * (localField J σ i - localField J σ j) ^ 2 ≤
            ∑ i : V, ∑ j : V,
              sechSq J σ β h i * sechSq J σ β h j * (localField J σ i - localField J σ j) ^ 2 := by
          refine (Finset.sum_le_univ_sum_of_nonneg (s := Bσ) fun i ↦
            Finset.sum_nonneg fun j _ ↦ hterm_nn i j).trans' ?_
          exact Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_univ_sum_of_nonneg (s := Bσ) fun j ↦ hterm_nn i j
        have hsum_c : c'' ^ 2 * ∑ i ∈ Bσ, ∑ j ∈ Bσ, (localField J σ i - localField J σ j) ^ 2 ≤
            ∑ i ∈ Bσ, ∑ j ∈ Bσ,
              sechSq J σ β h i * sechSq J σ β h j * (localField J σ i - localField J σ j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hsi := sechSq_ge_of_abs_le (h := h) J σ hβ (Finset.mem_filter.mp hi).2
          have hsj := sechSq_ge_of_abs_le (h := h) J σ hβ (Finset.mem_filter.mp hj).2
          have hprod : c'' ^ 2 ≤ sechSq J σ β h i * sechSq J σ β h j := by
            rw [sq]; exact mul_le_mul hsi hsj hc''_pos.le (sechSq_pos J σ β h i).le
          exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
        have hvar_id := sum_sq_sub_eq_two_card_mul_sum_sq_sub_mean Bσ (localField J σ) hB_ne
        have hfac : c'' ^ 2 / (16 * C * (N : ℝ)) ≤
            (1 / (N : ℝ) ^ 2) * (c'' ^ 2 * (2 * (Bσ.card : ℝ))) := by
          have h1 : (N : ℝ) / (16 * C) ≤ 2 * (Bσ.card : ℝ) := by
            calc (N : ℝ) / (16 * C) = 2 * ((N : ℝ) / (32 * C)) := by ring
              _ ≤ 2 * (Bσ.card : ℝ) := by linarith
          have h2 : (1 / (N : ℝ) ^ 2) * (c'' ^ 2 * ((N : ℝ) / (16 * C))) =
              c'' ^ 2 / (16 * C * (N : ℝ)) := by field_simp [hN_pos.ne', hC.ne']
          rw [← h2]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg c''))
            (by positivity)
        calc (c'' ^ 2 / (16 * C * (N : ℝ))) * ∑ i ∈ Bσ, (localField J σ i - mB) ^ 2
            ≤ ((1 / (N : ℝ) ^ 2) * (c'' ^ 2 * (2 * (Bσ.card : ℝ)))) *
                ∑ i ∈ Bσ, (localField J σ i - mB) ^ 2 :=
              mul_le_mul_of_nonneg_right hfac (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          _ = (1 / (N : ℝ) ^ 2) * (c'' ^ 2 * ∑ i ∈ Bσ, ∑ j ∈ Bσ,
                (localField J σ i - localField J σ j) ^ 2) := by rw [hvar_id]; ring
          _ ≤ (1 / (N : ℝ) ^ 2) * ∑ i : V, ∑ j : V,
                sechSq J σ β h i * sechSq J σ β h j * (localField J σ i - localField J σ j) ^ 2 :=
              mul_le_mul_of_nonneg_left (hsum_c.trans hsum_sub) (by positivity)
      have hsum_mB : ∑ i ∈ Bσ, (localField J σ i - mB) ^ 2 ≤ (δ / 2) ^ 2 * (N : ℝ) := by
        have h1 : (c'' ^ 2 / (16 * C * (N : ℝ))) * ∑ i ∈ Bσ, (localField J σ i - mB) ^ 2 ≤ c₀ :=
          hTN_ge.trans hTN
        have hfac_pos : 0 < c'' ^ 2 / (16 * C * (N : ℝ)) := by positivity
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hfac_pos.le)
        rw [inv_mul_cancel_left₀ hfac_pos.ne'] at h2
        refine h2.trans_eq ?_
        dsimp only [c₀]; field_simp [hc''_pos.ne', hC.ne', hN_pos.ne']; ring
      have hsum_e : ∑ i ∈ Bσ, (localField J σ i - e) ^ 2 ≤ δ ^ 2 * (N : ℝ) := by
        have hdist_sq : (mB - e) ^ 2 ≤ (δ / 2) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
        have hB_le_N : (Bσ.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast Finset.card_le_univ Bσ
        calc ∑ i ∈ Bσ, (localField J σ i - e) ^ 2
            ≤ ∑ i ∈ Bσ, (2 * (localField J σ i - mB) ^ 2 + 2 * (mB - e) ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ by
                nlinarith [sq_nonneg ((localField J σ i - mB) - (mB - e))]
          _ = 2 * ∑ i ∈ Bσ, (localField J σ i - mB) ^ 2 + 2 * (Bσ.card : ℝ) * (mB - e) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 2 * ((δ / 2) ^ 2 * (N : ℝ)) + 2 * (N : ℝ) * (δ / 2) ^ 2 := by gcongr
          _ = δ ^ 2 * (N : ℝ) := by ring
      have hsqrt_B : √(∑ i ∈ Bσ, (localField J σ i - e) ^ 2) ≤ δ * √(N : ℝ) := by
        calc √(∑ i ∈ Bσ, (localField J σ i - e) ^ 2)
            ≤ √(δ ^ 2 * (N : ℝ)) := Real.sqrt_le_sqrt hsum_e
          _ = δ * √(N : ℝ) := by rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ_pos.le]
      exact Set.mem_iUnion.mpr ⟨σ, Set.mem_biUnion heD
        ⟨Bσ, Finset.filter_subset _ T, hBcard, hsqrt_B⟩⟩
  have hexp5 : (5 : ℝ)⁻¹ ^ N = Real.exp (-c * (N : ℝ)) := by
    dsimp only [c]
    rw [show -Real.log 5 * (N : ℝ) = (N : ℝ) * Real.log (5 : ℝ)⁻¹ by rw [Real.log_inv]; ring,
      mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
  have hP_bdd : P.real E_bdd ≤ 2 * Real.exp (-c * (N : ℝ)) := by
    have h1 := hmi Γ hd_pos hdeg hT_good hGsymm hGmeas hGind hGint2 hGmean hGvar_ub
    have hpow : (10 : ℝ)⁻¹ ^ N ≤ (5 : ℝ)⁻¹ ^ N := pow_le_pow_left₀ (by positivity) (by norm_num) N
    calc P.real E_bdd ≤ 2 * (10 : ℝ)⁻¹ ^ N := h1
      _ ≤ 2 * (5 : ℝ)⁻¹ ^ N := mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = 2 * Real.exp (-c * (N : ℝ)) := by rw [hexp5]
  have hP_sb : P.real E_sb ≤ (4 * M / δ + 2) * Real.exp (-c * (N : ℝ)) := by
    have hunion1 : P.real E_sb ≤ ∑ σ : V → Bool, P.real (⋃ e ∈ D,
        {ω | ∃ A ⊆ T, (T.card : ℝ) / 2 ≤ (A.card : ℝ) ∧
          √(∑ i ∈ A, (localField (disorderCouplingMatrix Γ (G ω)) σ i - e) ^ 2) ≤
            δ * √(N : ℝ)}) := by
      have hEq : E_sb = ⋃ σ ∈ (Finset.univ : Finset (V → Bool)), ⋃ e ∈ D,
          {ω | ∃ A ⊆ T, (T.card : ℝ) / 2 ≤ (A.card : ℝ) ∧
            √(∑ i ∈ A, (localField (disorderCouplingMatrix Γ (G ω)) σ i - e) ^ 2) ≤
              δ * √(N : ℝ)} := by ext ω; simp [E_sb]
      rw [hEq]; exact measureReal_biUnion_finset_le Finset.univ _
    have hinner : ∀ σ : V → Bool,
        P.real (⋃ e ∈ D, {ω | ∃ A ⊆ T, (T.card : ℝ) / 2 ≤ (A.card : ℝ) ∧
          √(∑ i ∈ A, (localField (disorderCouplingMatrix Γ (G ω)) σ i - e) ^ 2) ≤
            δ * √(N : ℝ)}) ≤ (D.card : ℝ) * (10 : ℝ)⁻¹ ^ N := fun σ ↦ by
      calc P.real _
          ≤ ∑ e ∈ D, P.real {ω | ∃ A ⊆ T, (T.card : ℝ) / 2 ≤ (A.card : ℝ) ∧
              √(∑ i ∈ A, (localField (disorderCouplingMatrix Γ (G ω)) σ i - e) ^ 2) ≤
                δ * √(N : ℝ)} := measureReal_biUnion_finset_le D _
        _ ≤ ∑ _e ∈ D, (10 : ℝ)⁻¹ ^ N := Finset.sum_le_sum fun e _ ↦
            hsb Γ hd₀ hT_good hGsymm hGmeas hGind hGint3 hGmean hGvar hGmom3 σ e
        _ = (D.card : ℝ) * (10 : ℝ)⁻¹ ^ N := by simp [Finset.sum_const, nsmul_eq_mul]
    have hcard_spin : (Fintype.card (V → Bool) : ℝ) = (2 : ℝ) ^ N := by
      rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    have hD_eq : 2 * M / (δ / 2) + 2 = 4 * M / δ + 2 := by field_simp [hδ_pos.ne']; ring
    calc P.real E_sb
        ≤ ∑ _σ : V → Bool, ((D.card : ℝ) * (10 : ℝ)⁻¹ ^ N) :=
          hunion1.trans (Finset.sum_le_sum fun σ _ ↦ hinner σ)
      _ = (D.card : ℝ) * ((2 : ℝ) * (10 : ℝ)⁻¹) ^ N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_spin, mul_pow]; ring
      _ = (D.card : ℝ) * (5 : ℝ)⁻¹ ^ N := by norm_num
      _ ≤ (4 * M / δ + 2) * (5 : ℝ)⁻¹ ^ N :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (4 * M / δ + 2) * Real.exp (-c * (N : ℝ)) := by rw [hexp5]
  calc P.real {ω | ∃ σ : V → Bool, tildeTN (disorderCouplingMatrix Γ (G ω)) σ β h ≤ c₀}
      ≤ P.real (E_bdd ∪ E_sb) := measureReal_mono hsub_tot
    _ ≤ P.real E_bdd + P.real E_sb := measureReal_union_le E_bdd E_sb
    _ ≤ 2 * Real.exp (-c * (N : ℝ)) + (4 * M / δ + 2) * Real.exp (-c * (N : ℝ)) :=
        add_le_add hP_bdd hP_sb
    _ = K * Real.exp (-c * (N : ℝ)) := by dsimp only [K]; ring

/-- **Theorem 1.5 (`thm:TN-check`, sequential form)**: under `IsThirdMomentSymmMatrix`,
$d_{\max} \le C d$ eventually along `atTop`, $d \to \infty$, and $|V_n| \to \infty$, for any
$\beta > 0$ and $h \in \mathbb{R}$, there exist positive constants $c_0, c, K$ such that for all
$n \in \mathbb{N}$,
$$\mathbb{P}_n\Bigl(\min_{\sigma \in \{-1, +1\}^{V_n}}
\widetilde{T}_{V_n}(\beta, h \mid \sigma) \le c_0\Bigr) \le K \exp(-c |V_n|).$$ -/
theorem thm_TN_check {β h B C : ℝ} (hβ : 0 < β) (hB : 0 < B) (hC : 0 < C)
    {Ω V : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (V n)]
    [∀ n, LinearOrder (V n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Γ : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (Γ n).Adj]
    (G : ∀ n, Ω n → Matrix (V n) (V n) ℝ)
    (hG : ∀ n, IsThirdMomentSymmMatrix (P n) (G n) B)
    (hdeg : ∀ᶠ n in atTop, ∀ i : V n, ((Γ n).degree i : ℝ) ≤ C * (Γ n).averageDegree)
    (hd_top : Tendsto (fun n ↦ (Γ n).averageDegree) atTop atTop)
    (hN_top : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧
      ∀ n : ℕ,
        (P n).real {ω | ∃ σ : V n → Bool,
          tildeTN (disorderCouplingMatrix (Γ n) (G n ω)) σ β h ≤ c₀} ≤
            K * Real.exp (-c * (Fintype.card (V n) : ℝ)) := by
  obtain ⟨c₀, hc₀_pos, c, hc_pos, K₀, hK₀_pos, d₀, _, hsingle⟩ :=
    prob_min_tildeTN_le_single (h := h) hβ hB hC
  have hev : ∀ᶠ n : ℕ in atTop,
      2 ≤ Fintype.card (V n) ∧ d₀ ≤ (Γ n).averageDegree ∧
      ∀ i : V n, ((Γ n).degree i : ℝ) ≤ C * (Γ n).averageDegree := by
    filter_upwards [hN_top.eventually (eventually_ge_atTop 2),
      hd_top.eventually (eventually_ge_atTop d₀), hdeg] with n hNn hdn hdegn
    exact ⟨by exact_mod_cast hNn, hdn, hdegn⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  have hne_range : (Finset.range (N₀ + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let K : ℝ := max K₀ ((Finset.range (N₀ + 1)).sup' hne_range
    fun n ↦ Real.exp (c * (Fintype.card (V n) : ℝ)))
  have hK_pos : 0 < K := lt_of_lt_of_le hK₀_pos (le_max_left _ _)
  refine ⟨c₀, hc₀_pos, c, hc_pos, K, hK_pos, fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · obtain ⟨hN2, hd_ge, hdeg_n⟩ := hN₀ n hn
    obtain ⟨_, hsymm, _, hmeas, hind, hmom⟩ := isThirdMomentSymmMatrix_iff.mp (hG n)
    have h1 := hsingle (Γ n) hN2 hd_ge hdeg_n hsymm hmeas hind
      (fun p ↦ (hmom p).1) (fun p ↦ (hmom p).2.1)
      (fun p ↦ le_of_eq (hmom p).2.2.1.symm) (fun p ↦ (hmom p).2.2.2)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · push Not at hn
    have hexp_le_K : Real.exp (c * (Fintype.card (V n) : ℝ)) ≤ K :=
      (Finset.le_sup' (fun k ↦ Real.exp (c * (Fintype.card (V k) : ℝ)))
        (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    have hprod_ge : 1 ≤ K * Real.exp (-c * (Fintype.card (V n) : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hexp_le_K
        (Real.exp_pos (-c * (Fintype.card (V n) : ℝ))).le
      rw [← Real.exp_add, show c * (Fintype.card (V n) : ℝ) + -c * (Fintype.card (V n) : ℝ) = 0
        by ring, Real.exp_zero] at hmul
      exact hmul
    exact measureReal_le_one.trans hprod_ge

/-- Rescaled single-$N$ corollary of **Theorem 1.5 (`thm:TN-check`)** for centered independent
upper-triangular disorder with arbitrary positive variance lower bound
$\sigma_0^2 \le \mathbb{E}[G_{ij}^2]$ and third-moment bound $\mathbb{E}[|G_{ij}|^3] \le B$:
scaling $\tilde{G} = \sigma_0^{-1} G$ and $\tilde{\beta} = \beta \sigma_0$ gives
$\widetilde{T}_V(\beta, h; J) = \sigma_0^2 \widetilde{T}_V(\beta \sigma_0, h; \tilde{J})$. -/
theorem prob_min_tildeTN_le_of_var_ge {β h σ₀ B C : ℝ}
    (hβ : 0 < β) (hσ₀ : 0 < σ₀) (hB : 0 < B) (hC : 0 < C) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧ ∃ d₀ : ℝ, 0 < d₀ ∧
      ∀ {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] [DecidableEq V] [LinearOrder V]
        {P : Measure Ω} [IsProbabilityMeasure P]
        (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {G : Ω → Matrix V V ℝ}
        (_hN : 2 ≤ Fintype.card V) (_hd₀ : d₀ ≤ Γ.averageDegree)
        (_hdeg : ∀ i : V, (Γ.degree i : ℝ) ≤ C * Γ.averageDegree)
        (_hGsymm : ∀ ω, (G ω).IsSymm) (_hGmeas : ∀ i j, Measurable (fun ω ↦ G ω i j))
        (_hGind : iIndepFun (fun (p : {p : V × V // p.1 < p.2}) ω ↦ G ω p.1.1 p.1.2) P)
        (_hGint3 : ∀ p : {p : V × V // p.1 < p.2}, Integrable (fun ω ↦ |G ω p.1.1 p.1.2| ^ 3) P)
        (_hGmean : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, G ω p.1.1 p.1.2 ∂P = 0)
        (_hGvar : ∀ p : {p : V × V // p.1 < p.2}, σ₀ ^ 2 ≤ ∫ ω, G ω p.1.1 p.1.2 ^ 2 ∂P)
        (_hGmom3 : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, |G ω p.1.1 p.1.2| ^ 3 ∂P ≤ B),
        P.real {ω | ∃ σ : V → Bool,
          tildeTN (disorderCouplingMatrix Γ (G ω)) σ β h ≤ c₀} ≤
            K * Real.exp (-c * (Fintype.card V : ℝ)) := by
  obtain ⟨c₁, hc₁_pos, c, hc_pos, K, hK_pos, d₀, hd₀_pos, hsingle⟩ :=
    prob_min_tildeTN_le_single (β := β * σ₀) (h := h) (B := B / σ₀ ^ 3) (C := C)
      (mul_pos hβ hσ₀) (div_pos hB (pow_pos hσ₀ 3)) hC
  refine ⟨σ₀ ^ 2 * c₁, mul_pos (sq_pos_of_pos hσ₀) hc₁_pos, c, hc_pos, K, hK_pos, d₀, hd₀_pos,
    fun {Ω V} _ _ _ _ {P} _ Γ _ {G} hN hd₀ hdeg hGsymm hGmeas hGind hGint3 hGmean hGvar hGmom3 ↦ ?_⟩
  let G' : Ω → Matrix V V ℝ := fun ω ↦ σ₀⁻¹ • G ω
  have hG'symm : ∀ ω, (G' ω).IsSymm := fun ω ↦ by
    ext i j; simp [G', (hGsymm ω).apply i j]
  have hG'meas : ∀ i j, Measurable (fun ω ↦ G' ω i j) := fun i j ↦
    measurable_const.mul (hGmeas i j)
  have hG'ind : iIndepFun (fun (p : {p : V × V // p.1 < p.2}) ω ↦ G' ω p.1.1 p.1.2) P :=
    hGind.comp (fun _ x ↦ σ₀⁻¹ * x) (fun _ ↦ measurable_const.mul measurable_id)
  have hG'int3 : ∀ p : {p : V × V // p.1 < p.2}, Integrable (fun ω ↦ |G' ω p.1.1 p.1.2| ^ 3) P :=
    fun p ↦ by
      have heq : (fun ω ↦ |G' ω p.1.1 p.1.2| ^ 3) =
          fun ω ↦ (σ₀⁻¹ ^ 3) * |G ω p.1.1 p.1.2| ^ 3 := by
        ext ω; simp [G', abs_mul, abs_of_pos (inv_pos.mpr hσ₀), mul_pow]
      rw [heq]; exact (hGint3 p).const_mul _
  have hG'mean : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, G' ω p.1.1 p.1.2 ∂P = 0 := fun p ↦ by
    change ∫ ω, σ₀⁻¹ * G ω p.1.1 p.1.2 ∂P = 0
    rw [integral_const_mul, hGmean p, mul_zero]
  have hG'var : ∀ p : {p : V × V // p.1 < p.2}, 1 ≤ ∫ ω, G' ω p.1.1 p.1.2 ^ 2 ∂P := fun p ↦ by
    have heq : (fun ω ↦ G' ω p.1.1 p.1.2 ^ 2) = fun ω ↦ (σ₀⁻¹ ^ 2) * G ω p.1.1 p.1.2 ^ 2 := by
      ext ω; simp [G', mul_pow]
    rw [heq, integral_const_mul]
    calc (1 : ℝ) = σ₀⁻¹ ^ 2 * σ₀ ^ 2 := by field_simp [hσ₀.ne']
      _ ≤ σ₀⁻¹ ^ 2 * ∫ ω, G ω p.1.1 p.1.2 ^ 2 ∂P :=
          mul_le_mul_of_nonneg_left (hGvar p) (sq_nonneg _)
  have hG'mom3 : ∀ p : {p : V × V // p.1 < p.2}, ∫ ω, |G' ω p.1.1 p.1.2| ^ 3 ∂P ≤ B / σ₀ ^ 3 :=
    fun p ↦ by
      have heq : (fun ω ↦ |G' ω p.1.1 p.1.2| ^ 3) =
          fun ω ↦ (σ₀⁻¹ ^ 3) * |G ω p.1.1 p.1.2| ^ 3 := by
        ext ω; simp [G', abs_mul, abs_of_pos (inv_pos.mpr hσ₀), mul_pow]
      rw [heq, integral_const_mul, inv_pow, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (hGmom3 p) (pow_pos hσ₀ 3).le
  have hscale : ∀ (ω : Ω) (σ : V → Bool),
      tildeTN (disorderCouplingMatrix Γ (G ω)) σ β h =
        σ₀ ^ 2 * tildeTN (disorderCouplingMatrix Γ (G' ω)) σ (β * σ₀) h := fun ω σ ↦ by
    have hlf : ∀ i : V, localField (disorderCouplingMatrix Γ (G ω)) σ i =
        σ₀ * localField (disorderCouplingMatrix Γ (G' ω)) σ i := fun i ↦ by
      simp only [localField_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hadj : Γ.Adj i j
      · simp only [disorderCouplingMatrix_apply, ite_eq_left hadj, G', Matrix.smul_apply,
          smul_eq_mul]
        field_simp [hσ₀.ne']
      · simp [disorderCouplingMatrix_apply, hadj]
    have hsech : ∀ i : V, sechSq (disorderCouplingMatrix Γ (G ω)) σ β h i =
        sechSq (disorderCouplingMatrix Γ (G' ω)) σ (β * σ₀) h i := fun i ↦ by
      rw [sechSq_apply, sechSq_apply, hlf i]; ring_nf
    simp only [tildeTN_def]
    have hsum : ∑ i : V, ∑ j : V,
        sechSq (disorderCouplingMatrix Γ (G ω)) σ β h i *
        sechSq (disorderCouplingMatrix Γ (G ω)) σ β h j *
        (localField (disorderCouplingMatrix Γ (G ω)) σ i -
          localField (disorderCouplingMatrix Γ (G ω)) σ j) ^ 2 =
        σ₀ ^ 2 * ∑ i : V, ∑ j : V,
          sechSq (disorderCouplingMatrix Γ (G' ω)) σ (β * σ₀) h i *
          sechSq (disorderCouplingMatrix Γ (G' ω)) σ (β * σ₀) h j *
          (localField (disorderCouplingMatrix Γ (G' ω)) σ i -
            localField (disorderCouplingMatrix Γ (G' ω)) σ j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsech i, hsech j, hlf i, hlf j]; ring
    rw [hsum]; ring
  have hev_eq : {ω | ∃ σ : V → Bool, tildeTN (disorderCouplingMatrix Γ (G ω)) σ β h ≤ σ₀ ^ 2 * c₁} =
      {ω | ∃ σ : V → Bool, tildeTN (disorderCouplingMatrix Γ (G' ω)) σ (β * σ₀) h ≤ c₁} := by
    ext ω; simp only [Set.mem_ofPred_eq, hscale]
    exact exists_congr fun σ ↦ mul_le_mul_iff_right₀ (sq_pos_of_pos hσ₀)
  rw [hev_eq]
  exact hsingle Γ hN hd₀ hdeg hG'symm hG'meas hG'ind hG'int3 hG'mean hG'var hG'mom3

end ThmTNCheck

end Papers.arxiv_2406_10760
