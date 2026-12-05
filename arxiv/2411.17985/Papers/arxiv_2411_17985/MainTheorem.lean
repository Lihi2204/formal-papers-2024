module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjing Shan, Junling Zhou, "$d$-Degree
   Erd\H{o}s-Ko-Rado theorem for finite vector spaces", arXiv:2411.17985 (v1),
   https://arxiv.org/abs/2411.17985v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17985.MatrixIdentities
public import Papers.arxiv_2411_17985.SubspaceBackground

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Main $d$-Degree Erdős–Ko–Rado Theorem for Finite Vector Spaces

Unconditional formalization in Lean under standard Lean axioms of Section 3 (Lemmas `\ref{l1}` and
`\ref{l2}`, Theorem `\ref{4}`, and the point-star sharpness observation) from Shan–Zhou,
*"$d$-Degree Erdős–Ko–Rado theorem for finite vector spaces"* (`arXiv:2411.17985v1`):

1. **Hoffman-type spectral inequality (`\ref{l1}`)**: `hoffman_subspace_le` and
   `hoffman_subspace_explicit_le` establish the non-strict spectral inequality for all intersecting
   families `ℱ`, `hoffman_subspace_lt_iff` and `hoffman_subspace_lt_of_ne_zero` characterize when
   strict inequality holds, `hoffman_subspace_pointStar_eq_zero` proves exact equality for every
   point star, and `hoffman_subspace_counterexample_pointStar` gives a concrete `Fin 7 → ZMod 2`
   nonempty point-star counterexample to the unguarded strict `<` claim in `\ref{l1}`.
2. **Degree-squared disjointness inequality (`\ref{l2}`)**: `grassmann_disj_quad_expand`,
   `deg_sq_subspace_gt`, and `deg_sq_subspace_explicit_gt` formalize the corrected quadratic
   inequality under `1 ≤ d < k` and `2 * k ≤ Module.finrank F V` with the summation index typo
   `\|\vec{h}_r\|^2 → \|\vec{h}_i\|^2` fixed, while `deg_sq_subspace_counterexample_fin_five`
   exhibits a concrete `Fin 5 → ZMod 2` counterexample (`k = 4`, `d = 3`, `n = 5 < 2d`) to the
   statement without the omitted ambient-dimension hypothesis.
3. **Main $d$-degree Erdős–Ko–Rado theorem (`\ref{4}`) and sharpness**:
   `main_d_deg_subspace_ekr_le`, `main_d_deg_subspace_ekr_le_not_disjoint`, and
   `main_d_deg_subspace_ekr_qBinomReal_le` prove $\delta_d(\mathcal{F}) \le \binom{n-d-1}{k-d-1}_q$
   for $k > d \ge 2$ and $n \ge 2k + 1$; `pointStar_k_uniform_intersecting` and
   `pointStar_minDegreeAt_eq` establish sharpness via point stars; and
   `main_d_deg_subspace_ekr_witness_fin_seven_zmod_two` verifies joint hypothesis satisfiability and
   bound attainment on `Fin 7 → ZMod 2`.

## Main declarations

- `Papers.arxiv_2411_17985.hoffman_subspace_le`
- `Papers.arxiv_2411_17985.hoffman_subspace_explicit_le`
- `Papers.arxiv_2411_17985.hoffman_subspace_lt_iff`
- `Papers.arxiv_2411_17985.hoffman_subspace_lt_of_ne_zero`
- `Papers.arxiv_2411_17985.hoffman_subspace_pointStar_eq_zero`
- `Papers.arxiv_2411_17985.hoffman_subspace_counterexample_pointStar`
- `Papers.arxiv_2411_17985.grassmann_disj_quad_expand`
- `Papers.arxiv_2411_17985.deg_sq_subspace_gt`
- `Papers.arxiv_2411_17985.deg_sq_subspace_explicit_gt`
- `Papers.arxiv_2411_17985.deg_sq_subspace_counterexample_fin_five`
- `Papers.arxiv_2411_17985.main_d_deg_subspace_ekr_le`
- `Papers.arxiv_2411_17985.main_d_deg_subspace_ekr_le_not_disjoint`
- `Papers.arxiv_2411_17985.main_d_deg_subspace_ekr_qBinomReal_le`
- `Papers.arxiv_2411_17985.pointStar_k_uniform_intersecting`
- `Papers.arxiv_2411_17985.pointStar_minDegreeAt_eq`
- `Papers.arxiv_2411_17985.main_d_deg_subspace_ekr_witness_fin_seven_zmod_two`

## Source correspondence

From `main.tex` (`arXiv:2411.17985v1`):
- Section 1, `\ref{4}` (`main.tex:135–140`) & Section 3 proof (`main.tex:496–551`):
  `main_d_deg_subspace_ekr_le`, `main_d_deg_subspace_ekr_le_not_disjoint`,
  `main_d_deg_subspace_ekr_qBinomReal_le`.
- Section 1, sharpness remark (`main.tex:141`): `pointStar_k_uniform_intersecting`,
  `pointStar_minDegreeAt_eq`.
- Section 3, `\ref{l1}` (`main.tex:402–430`): `hoffman_subspace_le`,
  `hoffman_subspace_explicit_le`, `hoffman_subspace_lt_iff`, `hoffman_subspace_lt_of_ne_zero`,
  `hoffman_subspace_pointStar_eq_zero`, `hoffman_subspace_counterexample_pointStar`.
- Section 3, `\ref{l2}` (`main.tex:436–494`): `grassmann_disj_quad_expand`, `deg_sq_subspace_gt`,
  `deg_sq_subspace_explicit_gt`, `deg_sq_subspace_counterexample_fin_five`.

## Formalization Notes

1. In `\ref{l1}` (`main.tex:402–407`), the strict inequality `0 > ...` fails whenever
   $\vec{h}_i = 0$ for all $i \ge d + 1$, including for $\mathcal{F} = \emptyset$ and for every
   nonempty point star $\mathcal{F} = \{F \in [V \atop k]_q : E \le F\}$ (which satisfies
   $\vec{h} \in U_0 \oplus U_1$ and yields exact equality `0 = 0`; witnessed on `Fin 7 → ZMod 2`
   at `k = 3, d = 2` in `hoffman_subspace_counterexample_pointStar`). Repairing `0 > ...` to
   `0 ≥ ...` leaves `\eqref{e12}` and the proof of `\ref{4}` intact because `\eqref{e13}` provides
   strict inequality.
2. In `\ref{l2}` (`main.tex:436–444`), the displayed summation writes `\|\vec{h}_r\|^2` instead of
   `\|\vec{h}_i\|^2` (index typo), and the statement omits the dimension/parameter hypotheses
   `1 ≤ d < k` and `2 * k ≤ n` (or `2 * d ≤ n`). On `Fin 5 → ZMod 2` (`n = 5`, `k = 4`, `d = 3`,
   so `n < 2d`), the complete `4`-slice satisfies `δ_3(ℱ) = 3 > 1 = \binom{5-3-1}{4-3-1}_2` while
   every term on the right-hand side vanishes (`deg_sq_subspace_counterexample_fin_five`). Adding
   `1 ≤ d`, `d < k`, and `2 * k ≤ n` restores the lemma (`deg_sq_subspace_gt`).
-/

public section

namespace Papers.arxiv_2411_17985

open Finset
open scoped RealInnerProductSpace

private lemma card_ring_ge_two (F : Type*) [DivisionRing F] [Finite F] : 2 ≤ Nat.card F := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

private lemma qBinom_step_eq_real {q a b : ℕ} (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (qBinom q a b : ℝ) * ((q : ℝ) ^ b - 1) =
      (qBinom q (a - 1) (b - 1) : ℝ) * ((q : ℝ) ^ a - 1) := by
  have h := qBinom_succ_succ_mul_pow_sub_one q (a - 1) (b - 1)
  rw [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega] at h
  have hnat : ((qBinom q a b * (q ^ b - 1) : ℕ) : ℝ) =
      ((qBinom q (a - 1) (b - 1) * (q ^ a - 1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast [Nat.one_le_pow _ q (by omega)] at hnat
  simpa only [qBinom_natCast] using hnat

private lemma disjoint_of_finrank_one_not_le {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {E S : Submodule F V}
    (hE : Module.finrank F E = 1) (hnot : ¬ E ≤ S) : Disjoint E S := by
  rw [disjoint_iff, Submodule.eq_bot_iff]
  intro x ⟨hxE, hxS⟩
  by_contra hx0
  have hspan : F ∙ x = E := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxE))
    (by rw [finrank_span_singleton hx0, hE])
  exact hnot (hspan ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxS))

private lemma exists_finrank_disjoint {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {E : Submodule F V} {d : ℕ}
    (hE : Module.finrank F E = 1) (hd : d + 1 ≤ Module.finrank F V) :
    ∃ S : Submodule F V, Module.finrank F S = d ∧ Disjoint E S := by
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl E
  have hdimD : Module.finrank F D = Module.finrank F V - 1 := by
    have h := Submodule.finrank_add_eq_of_isCompl hD
    omega
  obtain ⟨S, hSD, hS⟩ := Submodule.exists_le_and_finrank_eq D (h := d) (by omega)
  exact ⟨S, hS, hD.disjoint.mono_right hSD⟩

/-! ### 1. Hoffman-type spectral inequality (`\ref{l1}`) -/

section HoffmanSubspace

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

private lemma shanA_tail_pos {q n k d i : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (hdi : d + 1 ≤ i)
    (hik : i ≤ k) (hkn : 2 * k + 1 ≤ n) : 0 < shanA q n k d i := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨hle1, hlt2⟩ := lemma_l200_chain hq hd hdi hik hkn
  have hlt := hle1.trans_lt hlt2
  have hmag_nonneg : 0 ≤ (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) *
      (qBinom q (n - k - i) (k - i) : ℝ) :=
    mul_nonneg (zpow_nonneg hqpos.le _) (by rw [← qBinom_natCast]; exact Nat.cast_nonneg _)
  rw [shanA_def]
  rcases neg_one_pow_eq_or ℝ i with hpos | hneg
  · rw [hpos, one_mul]; linarith
  · rw [hneg, neg_one_mul]; linarith

private lemma hoffman_subspace_eq_neg_tail {ℱ : Set (Submodule F V)} {k d : ℕ}
    (hdk : d < k) (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k)
    (hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, 1 ≤ Module.finrank F ↥(A₁ ⊓ A₂)) :
    let q := Nat.card F;
    let n := Module.finrank F V;
    let h := Grassmann.sliceIndicator k ℱ;
    -shanC q n k d * (Nat.card ℱ : ℝ) +
        ∑ i ∈ range (d + 1), shanA q n k d i * ‖Grassmann.harmonicProj k i h‖ ^ 2 =
      -(∑ i ∈ Ico (d + 1) (k + 1), shanA q n k d i * ‖Grassmann.harmonicProj k i h‖ ^ 2) := by
  intro q n h
  have hnorm : ∑ i ∈ range (k + 1), ‖Grassmann.harmonicProj k i h‖ ^ 2 = (Nat.card ℱ : ℝ) := by
    rw [← Grassmann.norm_sq_eq_sum_harmonicProj, Grassmann.norm_sq_sliceIndicator hℱ]
  have hIntDisj : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, ¬ Disjoint A₁ A₂ := fun A₁ h₁ A₂ h₂ ↦
    (one_le_finrank_inf_iff_not_disjoint A₁ A₂).mp (hInt A₁ h₁ A₂ h₂)
  have hquad : ∑ i ∈ range (k + 1),
      qKneserEigenval q n k i * ‖Grassmann.harmonicProj k i h‖ ^ 2 = 0 := by
    rw [← inner_qKneserNormOp_eq_sum_harmonicProj, qKneserNormOp_apply, real_inner_smul_right,
      Grassmann.inner_sliceIndicator_kneserOp_eq_zero hIntDisj, mul_zero]
  have hfull : ∑ i ∈ range (k + 1), shanA q n k d i * ‖Grassmann.harmonicProj k i h‖ ^ 2 =
      shanC q n k d * (Nat.card ℱ : ℝ) := by
    have hsplit : ∑ i ∈ range (k + 1), shanA q n k d i * ‖Grassmann.harmonicProj k i h‖ ^ 2 =
        shanC q n k d * (∑ i ∈ range (k + 1), ‖Grassmann.harmonicProj k i h‖ ^ 2) +
          ∑ i ∈ range (k + 1), qKneserEigenval q n k i * ‖Grassmann.harmonicProj k i h‖ ^ 2 := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [shanA_eq_shanC_add_qKneserEigenval]; ring
    rw [hsplit, hnorm, hquad, add_zero]
  rw [← sum_range_add_sum_Ico (fun i ↦ shanA q n k d i * ‖Grassmann.harmonicProj k i h‖ ^ 2)
    (by omega : d + 1 ≤ k + 1)] at hfull
  linarith only [hfull]

/-- **Hoffman-type spectral inequality (repaired non-strict form)**: for $1 \le d < k$,
$2k + 1 \le \dim_F V$, and any intersecting $k$-uniform subspace family $\mathcal{F}$,
$-c |\mathcal{F}| + \sum_{i=0}^d a_i \|\vec{h}_i\|^2 \le 0$. -/
theorem hoffman_subspace_le {ℱ : Set (Submodule F V)} {k d : ℕ}
    (hd : 1 ≤ d) (hdk : d < k) (hkn : 2 * k + 1 ≤ Module.finrank F V)
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k)
    (hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, 1 ≤ Module.finrank F ↥(A₁ ⊓ A₂)) :
    let q := Nat.card F;
    let n := Module.finrank F V;
    let h := Grassmann.sliceIndicator k ℱ;
    -shanC q n k d * (Nat.card ℱ : ℝ) +
      ∑ i ∈ range (d + 1), shanA q n k d i * ‖Grassmann.harmonicProj k i h‖ ^ 2 ≤ 0 := by
  intro q n h
  rw [hoffman_subspace_eq_neg_tail hdk hℱ hInt, neg_nonpos]
  refine sum_nonneg fun i hi ↦ mul_nonneg ?_ (sq_nonneg _)
  have hi_mem := mem_Ico.mp hi
  exact (shanA_tail_pos (card_ring_ge_two F) hd hi_mem.1 (Nat.lt_succ_iff.mp hi_mem.2) hkn).le

/-- Explicit $q$-binomial form of the repaired Hoffman-type spectral inequality. -/
theorem hoffman_subspace_explicit_le {ℱ : Set (Submodule F V)} {k d : ℕ}
    (hd : 1 ≤ d) (hdk : d < k) (hkn : 2 * k + 1 ≤ Module.finrank F V)
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k)
    (hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, 1 ≤ Module.finrank F ↥(A₁ ⊓ A₂)) :
    let q := Nat.card F;
    let n := Module.finrank F V;
    let h := Grassmann.sliceIndicator k ℱ;
    -(((q : ℝ) ^ k - (q : ℝ) ^ d) / ((q : ℝ) ^ n - (q : ℝ) ^ k) *
        (qBinom q (n - k) k : ℝ)) * (Nat.card ℱ : ℝ) +
      ∑ i ∈ range (d + 1),
        ((((q : ℝ) ^ k - (q : ℝ) ^ d) / ((q : ℝ) ^ n - (q : ℝ) ^ k) *
            (qBinom q (n - k) k : ℝ)) +
          (-1 : ℝ) ^ i * (q : ℝ) ^ ((i.choose 2 : ℤ) - (k : ℤ) * i) *
            (qBinom q (n - k - i) (k - i) : ℝ)) *
          ‖Grassmann.harmonicProj k i h‖ ^ 2 ≤ 0 := by
  simpa only [shanC_def, shanA_def] using hoffman_subspace_le hd hdk hkn hℱ hInt

/-- Exact characterization of strict inequality in the Hoffman-type spectral inequality: strict
inequality holds if and only if $\vec{h}_i \neq 0$ for some $i \in \{d+1, \dots, k\}$. -/
theorem hoffman_subspace_lt_iff {ℱ : Set (Submodule F V)} {k d : ℕ}
    (hd : 1 ≤ d) (hdk : d < k) (hkn : 2 * k + 1 ≤ Module.finrank F V)
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k)
    (hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, 1 ≤ Module.finrank F ↥(A₁ ⊓ A₂)) :
    let q := Nat.card F;
    let n := Module.finrank F V;
    let h := Grassmann.sliceIndicator k ℱ;
    -shanC q n k d * (Nat.card ℱ : ℝ) +
        ∑ i ∈ range (d + 1), shanA q n k d i * ‖Grassmann.harmonicProj k i h‖ ^ 2 < 0 ↔
      ∃ i ∈ Ico (d + 1) (k + 1), Grassmann.harmonicProj k i h ≠ 0 := by
  intro q n h
  rw [hoffman_subspace_eq_neg_tail hdk hℱ hInt, neg_lt_zero]
  have hterm_nonneg : ∀ i ∈ Ico (d + 1) (k + 1),
      0 ≤ shanA q n k d i * ‖Grassmann.harmonicProj k i h‖ ^ 2 := fun i hi ↦ by
    have hi_mem := mem_Ico.mp hi
    exact mul_nonneg (shanA_tail_pos (card_ring_ge_two F) hd hi_mem.1
      (Nat.lt_succ_iff.mp hi_mem.2) hkn).le (sq_nonneg _)
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : ∑ i ∈ Ico (d + 1) (k + 1),
        shanA q n k d i * ‖Grassmann.harmonicProj k i h‖ ^ 2 = 0 :=
      sum_eq_zero fun i hi ↦ by rw [hnone i hi, norm_zero, sq, mul_zero, mul_zero]
    linarith only [hpos, hzero]
  · rintro ⟨i, hi, hne⟩
    have hi_mem := mem_Ico.mp hi
    have hterm_pos : 0 < shanA q n k d i * ‖Grassmann.harmonicProj k i h‖ ^ 2 :=
      mul_pos (shanA_tail_pos (card_ring_ge_two F) hd hi_mem.1 (Nat.lt_succ_iff.mp hi_mem.2) hkn)
        (sq_pos_of_pos (norm_pos_iff.mpr hne))
    exact hterm_pos.trans_le (single_le_sum hterm_nonneg hi)

/-- Sufficient condition for strict inequality in the Hoffman-type spectral bound: if some
harmonic projection $\vec{h}_i$ ($d + 1 \le i \le k$) is nonzero, the inequality is strict. -/
theorem hoffman_subspace_lt_of_ne_zero {ℱ : Set (Submodule F V)} {k d : ℕ}
    (hd : 1 ≤ d) (hdk : d < k) (hkn : 2 * k + 1 ≤ Module.finrank F V)
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k)
    (hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, 1 ≤ Module.finrank F ↥(A₁ ⊓ A₂))
    (hne : ∃ i ∈ Ico (d + 1) (k + 1),
      Grassmann.harmonicProj k i (Grassmann.sliceIndicator k ℱ) ≠ 0) :
    let q := Nat.card F;
    let n := Module.finrank F V;
    let h := Grassmann.sliceIndicator k ℱ;
    -shanC q n k d * (Nat.card ℱ : ℝ) +
      ∑ i ∈ range (d + 1), shanA q n k d i * ‖Grassmann.harmonicProj k i h‖ ^ 2 < 0 :=
  (hoffman_subspace_lt_iff hd hdk hkn hℱ hInt).mpr hne

private lemma sliceIndicator_pointStar_mem_inclSubspace_one {E : Submodule F V} {k : ℕ}
    (hE : Module.finrank F E = 1) :
    Grassmann.sliceIndicator k {A : Submodule F V | Module.finrank F A = k ∧ E ≤ A} ∈
      Grassmann.inclSubspace F V k 1 := by
  classical
  let E' : Grassmann.Slice F V 1 := ⟨E, hE⟩
  refine ⟨WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) E' (1 : ℝ)), ?_⟩
  ext A
  rw [Grassmann.inclOp_one_apply, Grassmann.sliceIndicator_apply, sum_eq_single E']
  · simp only [Pi.single_eq_same, Set.mem_ofPred, A.2, true_and]; rfl
  · intro L _ hLE
    have hL0 : WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) E' (1 : ℝ)) L = 0 := by
      simp [Pi.single_eq_of_ne hLE]
    change @ite ℝ (L.1 ≤ A.1) (Classical.propDecidable _)
      (WithLp.toLp 2 (Pi.single (M := fun _ ↦ ℝ) E' (1 : ℝ)) L) 0 = 0
    rw [hL0]; split_ifs <;> rfl
  · intro hmem; exact absurd (mem_univ E') hmem

private lemma harmonicProj_eq_zero_of_mem_inclSubspace {k j i : ℕ} (hji : j < i) (hik : i ≤ k)
    {v : Grassmann.Space F V k} (hv : v ∈ Grassmann.inclSubspace F V k j) :
    Grassmann.harmonicProj k i v = 0 := by
  have hv_sub : v ∈ Grassmann.inclSubspace F V k (i - 1) :=
    Grassmann.inclSubspace_mono (by omega : j ≤ i - 1) (by omega : i - 1 ≤ k) hv
  have hmem : Grassmann.harmonicProj k i v ∈ Grassmann.harmonicSubspace F V k i :=
    Grassmann.harmonicProj_mem k i v
  have horth_proj : ⟪v, Grassmann.harmonicProj k i v⟫ = 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    subst hm
    rw [Grassmann.harmonicSubspace_succ] at hmem
    exact hmem.2 v hv_sub
  have hsub_orth : ⟪Grassmann.harmonicProj k i v, v - Grassmann.harmonicProj k i v⟫ = 0 := by
    rw [Grassmann.harmonicProj_def, ContinuousLinearMap.coe_coe]
    exact Submodule.sub_starProjection_mem_orthogonal v (Grassmann.harmonicProj k i v) hmem
  rw [inner_sub_right, real_inner_comm v (Grassmann.harmonicProj k i v), horth_proj, zero_sub,
    neg_eq_zero, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hsub_orth
  exact hsub_orth

/-- Exact equality `0 = 0` in the Hoffman-type spectral sum for every point star
$\mathcal{F} = \{A \in [V \atop k]_q : E \le A\}$ ($\dim_F E = 1$). -/
theorem hoffman_subspace_pointStar_eq_zero {E : Submodule F V} {k d : ℕ}
    (hE : Module.finrank F E = 1) (_hd : 1 ≤ d) (hdk : d < k) :
    let ℱ : Set (Submodule F V) := {A : Submodule F V | Module.finrank F A = k ∧ E ≤ A};
    let q := Nat.card F;
    let n := Module.finrank F V;
    let h := Grassmann.sliceIndicator k ℱ;
    -shanC q n k d * (Nat.card ℱ : ℝ) +
      ∑ i ∈ range (d + 1), shanA q n k d i * ‖Grassmann.harmonicProj k i h‖ ^ 2 = 0 := by
  intro ℱ q n h
  have hℱ : ∀ A ∈ ℱ, Module.finrank F A = k := fun _ hA ↦ hA.1
  have hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, 1 ≤ Module.finrank F ↥(A₁ ⊓ A₂) := fun A₁ h₁ A₂ h₂ ↦ by
    have hle : E ≤ A₁ ⊓ A₂ := le_inf h₁.2 h₂.2
    have hfr := Submodule.finrank_mono hle
    rw [hE] at hfr; exact hfr
  rw [hoffman_subspace_eq_neg_tail hdk hℱ hInt, neg_eq_zero]
  refine sum_eq_zero fun i hi ↦ ?_
  have hi_mem := mem_Ico.mp hi
  have hzero : Grassmann.harmonicProj k i h = 0 := harmonicProj_eq_zero_of_mem_inclSubspace
    (by omega : 1 < i) (Nat.lt_succ_iff.mp hi_mem.2)
    (sliceIndicator_pointStar_mem_inclSubspace_one hE)
  rw [hzero, norm_zero, sq, mul_zero, mul_zero]

end HoffmanSubspace

/-- Counterexample on `Fin 7 → ZMod 2` (`k = 3`, `d = 2`) showing that strict `0 > ...` fails even
for a nonempty $3$-uniform intersecting family attaining the $d$-degree bound: the point star of a
coordinate line satisfies all spectral-inequality hypotheses yet gives exact equality `0 = 0`. -/
theorem hoffman_subspace_counterexample_pointStar :
    ∃ (E : Submodule (ZMod 2) (Fin 7 → ZMod 2))
      (ℱ : Set (Submodule (ZMod 2) (Fin 7 → ZMod 2))),
      Module.finrank (ZMod 2) E = 1 ∧
      ℱ = {A : Submodule (ZMod 2) (Fin 7 → ZMod 2) | Module.finrank (ZMod 2) A = 3 ∧ E ≤ A} ∧
      1 ≤ 2 ∧ 2 < 3 ∧ 2 * 3 + 1 ≤ Module.finrank (ZMod 2) (Fin 7 → ZMod 2) ∧
      ℱ.Nonempty ∧
      (∀ A ∈ ℱ, Module.finrank (ZMod 2) A = 3) ∧
      (∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, 1 ≤ Module.finrank (ZMod 2) ↥(A₁ ⊓ A₂)) ∧
      -shanC (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 7 → ZMod 2)) 3 2 *
          (Nat.card ℱ : ℝ) +
        ∑ i ∈ range (2 + 1),
          shanA (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 7 → ZMod 2)) 3 2 i *
            ‖Grassmann.harmonicProj 3 i (Grassmann.sliceIndicator 3 ℱ)‖ ^ 2 = 0 := by
  let e0 : Fin 7 → ZMod 2 := Pi.single 0 1
  let E : Submodule (ZMod 2) (Fin 7 → ZMod 2) := ZMod 2 ∙ e0
  let ℱ : Set (Submodule (ZMod 2) (Fin 7 → ZMod 2)) :=
    {A : Submodule (ZMod 2) (Fin 7 → ZMod 2) | Module.finrank (ZMod 2) A = 3 ∧ E ≤ A}
  have he0_nz : e0 ≠ 0 := fun h ↦ by simpa [e0] using congr_fun h 0
  have hE : Module.finrank (ZMod 2) E = 1 := finrank_span_singleton he0_nz
  have hfin7 : Module.finrank (ZMod 2) (Fin 7 → ZMod 2) = 7 := Module.finrank_fin_fun (ZMod 2)
  have hne : ℱ.Nonempty := by
    obtain ⟨D, hD, hdisj⟩ := exists_finrank_disjoint hE (d := 2) (by rw [hfin7]; decide)
    have hdimA : Module.finrank (ZMod 2) ↥(E ⊔ D) = 3 := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq E D
      rw [disjoint_iff.mp hdisj, finrank_bot, hE, hD] at hgrass; omega
    exact ⟨E ⊔ D, hdimA, le_sup_left⟩
  refine ⟨E, ℱ, hE, rfl, by decide, by decide, by rw [hfin7], hne, fun _ hA ↦ hA.1, ?_, ?_⟩
  · intro A₁ h₁ A₂ h₂
    have hfr := Submodule.finrank_mono (le_inf h₁.2 h₂.2)
    rwa [hE] at hfr
  · exact hoffman_subspace_pointStar_eq_zero hE (by decide) (by decide)

/-! ### 2. Degree-squared disjointness inequality (`\ref{l2}`) -/

section DegreeSquaredSubspace

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Algebraic expansion of the degree-squared disjointness quadratic sum, valid for all
`d ≤ k`, `2 * k ≤ Module.finrank F V`, and any parameter `M : ℕ`. -/
theorem grassmann_disj_quad_expand {ℱ : Set (Submodule F V)} {k d : ℕ}
    (hdk : d ≤ k) (h2k : 2 * k ≤ Module.finrank F V)
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k) (M : ℕ) :
    let q := Nat.card F;
    let n := Module.finrank F V;
    let h := Grassmann.sliceIndicator k ℱ;
    let u := Grassmann.inclOpAdj F V d k h;
    ∑ S : Grassmann.Slice F V d, ∑ T : Grassmann.Slice F V d,
      @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _)
        ((u S - (M : ℝ)) * (u T - (M : ℝ))) 0 =
      ∑ i ∈ range (d + 1),
          shanB q n k d i * ‖Grassmann.harmonicProj k i h‖ ^ 2 -
        2 * (q : ℝ) ^ (d ^ 2) * (qBinom q k d : ℝ) * (qBinom q (n - d) d : ℝ) *
          (M : ℝ) * (Nat.card ℱ : ℝ) +
        (q : ℝ) ^ (d ^ 2) * (qBinom q n d : ℝ) * (qBinom q (n - d) d : ℝ) * (M : ℝ) ^ 2 := by
  classical
  intro q n h u
  have hsum_u : ∑ S : Grassmann.Slice F V d, u S =
      (qBinom q k d : ℝ) * (Nat.card ℱ : ℝ) := by
    have h1 : ∑ S : Grassmann.Slice F V d, u S =
        ∑ S : Grassmann.Slice F V d, (Submodule.subspaceDeg ℱ S.1 : ℝ) :=
      sum_congr rfl fun S _ ↦ Grassmann.inclOpAdj_sliceIndicator_apply hℱ S
    rw [h1, ← qBinom_natCast]; exact_mod_cast Submodule.sum_subspaceDeg_slice (d := d) hℱ
  have hcard_d : ∀ S : Grassmann.Slice F V d,
      ∑ T : Grassmann.Slice F V d,
        @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 =
        (q : ℝ) ^ (d ^ 2) * (qBinom q (n - d) d : ℝ) := fun S ↦ by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    have hbij : {T : Grassmann.Slice F V d // Disjoint S.1 T.1} ≃
        {W : Submodule F V // Module.finrank F W = d ∧ Disjoint S.1 W} :=
      { toFun := fun T ↦ ⟨T.1.1, T.1.2, T.2⟩
        invFun := fun W ↦ ⟨⟨W.1, W.2.1⟩, W.2.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr hbij, natCard_subspace_disjoint S.2 d, ← sq d, Nat.cast_mul, Nat.cast_pow,
      qBinom_natCast]
  have hsplit : ∀ S T : Grassmann.Slice F V d,
      @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _)
        ((u S - (M : ℝ)) * (u T - (M : ℝ))) 0 =
      (u S * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (u T) 0) -
        (M : ℝ) * u S * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 -
        (M : ℝ) * u T * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 +
        (M : ℝ) ^ 2 * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 :=
    fun S T ↦ by by_cases hd' : Disjoint S.1 T.1 <;> simp [hd']; ring
  simp_rw [hsplit, sum_add_distrib, sum_sub_distrib]
  have ht1 : ∑ S : Grassmann.Slice F V d, ∑ T : Grassmann.Slice F V d,
      u S * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (u T) 0 =
      ∑ i ∈ range (d + 1), shanB q n k d i * ‖Grassmann.harmonicProj k i h‖ ^ 2 := by
    have hinner : ∑ S : Grassmann.Slice F V d, ∑ T : Grassmann.Slice F V d,
        u S * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (u T) 0 =
        ⟪u, Grassmann.disjOp F V d d u⟫ := by
      rw [Grassmann.inner_space_eq]
      exact sum_congr rfl fun S _ ↦ by rw [Grassmann.disjOp_apply, ← mul_sum]
    rw [hinner]
    exact quadForm_disjOp_inclOpAdj hdk h2k h
  have ht2 : ∑ S : Grassmann.Slice F V d, ∑ T : Grassmann.Slice F V d,
      (M : ℝ) * u S * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 =
      (q : ℝ) ^ (d ^ 2) * (qBinom q k d : ℝ) * (qBinom q (n - d) d : ℝ) *
        (M : ℝ) * (Nat.card ℱ : ℝ) := by
    have hrow : ∀ S : Grassmann.Slice F V d, ∑ T : Grassmann.Slice F V d,
        (M : ℝ) * u S * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 =
        (q : ℝ) ^ (d ^ 2) * (qBinom q (n - d) d : ℝ) * (M : ℝ) * u S := fun S ↦ by
      rw [← mul_sum, hcard_d S]; ring
    rw [sum_congr rfl fun S _ ↦ hrow S, ← mul_sum, hsum_u]; ring
  have ht3 : ∑ S : Grassmann.Slice F V d, ∑ T : Grassmann.Slice F V d,
      (M : ℝ) * u T * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 =
      (q : ℝ) ^ (d ^ 2) * (qBinom q k d : ℝ) * (qBinom q (n - d) d : ℝ) *
        (M : ℝ) * (Nat.card ℱ : ℝ) := by
    rw [sum_comm]
    have hsymm : ∀ T S : Grassmann.Slice F V d,
        @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 =
          @ite ℝ (Disjoint T.1 S.1) (Classical.propDecidable _) (1 : ℝ) 0 := fun T S ↦ by
      by_cases hd' : Disjoint S.1 T.1
      · simp [hd', hd'.symm]
      · have hnd : ¬ Disjoint T.1 S.1 := fun h0 ↦ hd' h0.symm
        simp [hd', hnd]
    simp_rw [hsymm]; exact ht2
  have ht4 : ∑ S : Grassmann.Slice F V d, ∑ T : Grassmann.Slice F V d,
      (M : ℝ) ^ 2 * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 =
      (q : ℝ) ^ (d ^ 2) * (qBinom q n d : ℝ) * (qBinom q (n - d) d : ℝ) * (M : ℝ) ^ 2 := by
    have hrow : ∀ S : Grassmann.Slice F V d, ∑ T : Grassmann.Slice F V d,
        (M : ℝ) ^ 2 * @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _) (1 : ℝ) 0 =
        (q : ℝ) ^ (d ^ 2) * (qBinom q (n - d) d : ℝ) * (M : ℝ) ^ 2 := fun S ↦ by
      rw [← mul_sum, hcard_d S]; ring
    rw [sum_congr rfl fun S _ ↦ hrow S, sum_const, card_univ, Grassmann.card_slice, nsmul_eq_mul,
      qBinom_natCast]; ring
  rw [ht1, ht2, ht3, ht4]; ring

/-- **Degree-squared disjointness inequality (repaired statement)**: under `1 ≤ d < k` and
`2 * k ≤ Module.finrank F V`, if $\delta_d(\mathcal{F}) > \binom{n - d - 1}{k - d - 1}_q$,
then $0 < \sum_{i=0}^d b_i \|\vec{h}_i\|^2 - f |\mathcal{F}| + g$. -/
theorem deg_sq_subspace_gt {ℱ : Set (Submodule F V)} {k d : ℕ}
    (_hd : 1 ≤ d) (hdk : d < k) (h2k : 2 * k ≤ Module.finrank F V)
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k)
    (hdeg : qBinom (Nat.card F) (Module.finrank F V - d - 1) (k - d - 1) <
      Submodule.minDegreeAt F ℱ d) :
    let q := Nat.card F;
    let n := Module.finrank F V;
    let h := Grassmann.sliceIndicator k ℱ;
    0 < ∑ i ∈ range (d + 1),
        shanB q n k d i * ‖Grassmann.harmonicProj k i h‖ ^ 2 -
      shanF q n k d * (Nat.card ℱ : ℝ) + shanG q n k d := by
  intro q n h
  set M := qBinom q (n - d - 1) (k - d - 1)
  set u := Grassmann.inclOpAdj F V d k h
  have hu_gt : ∀ S : Grassmann.Slice F V d, (M : ℝ) + 1 ≤ u S := fun S ↦ by
    dsimp only [u]; rw [Grassmann.inclOpAdj_sliceIndicator_apply hℱ S]
    exact_mod_cast Nat.succ_le_of_lt (hdeg.trans_le (Submodule.minDegreeAt_le_subspaceDeg ℱ S.2))
  obtain ⟨S₀, -, hS₀⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F V)
    (h := d) (by simpa using (by omega : d ≤ n))
  obtain ⟨D, hD⟩ := Submodule.exists_isCompl S₀
  have hdimD : Module.finrank F D = n - d := by
    have := Submodule.finrank_add_eq_of_isCompl hD; omega
  obtain ⟨T₀, hT₀D, hT₀⟩ := Submodule.exists_le_and_finrank_eq D (h := d) (by omega)
  have hST : Disjoint S₀ T₀ := hD.disjoint.mono_right hT₀D
  let S₀' : Grassmann.Slice F V d := ⟨S₀, hS₀⟩
  let T₀' : Grassmann.Slice F V d := ⟨T₀, hT₀⟩
  have hrow_nonneg : ∀ S T : Grassmann.Slice F V d,
      0 ≤ @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _)
        ((u S - (M : ℝ)) * (u T - (M : ℝ))) 0 := fun S T ↦ by
    by_cases hd' : Disjoint S.1 T.1
    · rw [ite_eq_left hd']
      exact mul_nonneg (by linarith only [hu_gt S]) (by linarith only [hu_gt T])
    · rw [ite_eq_right hd']
  have hterm_ge : (1 : ℝ) ≤ @ite ℝ (Disjoint S₀'.1 T₀'.1) (Classical.propDecidable _)
      ((u S₀' - (M : ℝ)) * (u T₀' - (M : ℝ))) 0 := by
    rw [ite_eq_left hST]; nlinarith only [hu_gt S₀', hu_gt T₀']
  have hsum_pos : 0 < ∑ S : Grassmann.Slice F V d, ∑ T : Grassmann.Slice F V d,
      @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _)
        ((u S - (M : ℝ)) * (u T - (M : ℝ))) 0 := by
    have h1 : (1 : ℝ) ≤ ∑ T : Grassmann.Slice F V d,
        @ite ℝ (Disjoint S₀'.1 T.1) (Classical.propDecidable _)
          ((u S₀' - (M : ℝ)) * (u T - (M : ℝ))) 0 :=
      hterm_ge.trans (single_le_sum (fun T _ ↦ hrow_nonneg S₀' T) (mem_univ T₀'))
    have h2 : (1 : ℝ) ≤ ∑ S : Grassmann.Slice F V d, ∑ T : Grassmann.Slice F V d,
        @ite ℝ (Disjoint S.1 T.1) (Classical.propDecidable _)
          ((u S - (M : ℝ)) * (u T - (M : ℝ))) 0 :=
      h1.trans (single_le_sum (fun S _ ↦ sum_nonneg fun T _ ↦ hrow_nonneg S T) (mem_univ S₀'))
    linarith only [h2]
  have hexp := grassmann_disj_quad_expand hdk.le h2k hℱ M
  dsimp only at hexp
  have hM_eq : (M : ℝ) = (qBinom q (n - d - 1) (k - d - 1) : ℝ) := qBinom_natCast _ _ _
  have hrw : ∑ i ∈ range (d + 1), shanB q n k d i * ‖Grassmann.harmonicProj k i h‖ ^ 2 -
        2 * (q : ℝ) ^ (d ^ 2) * (qBinom q k d : ℝ) * (qBinom q (n - d) d : ℝ) *
          (M : ℝ) * (Nat.card ℱ : ℝ) +
        (q : ℝ) ^ (d ^ 2) * (qBinom q n d : ℝ) * (qBinom q (n - d) d : ℝ) * (M : ℝ) ^ 2 =
      ∑ i ∈ range (d + 1), shanB q n k d i * ‖Grassmann.harmonicProj k i h‖ ^ 2 -
        shanF q n k d * (Nat.card ℱ : ℝ) + shanG q n k d := by
    rw [hM_eq, shanF_def, shanG_def]
  rw [hexp, hrw] at hsum_pos
  exact hsum_pos

/-- Explicit $q$-binomial form of the repaired degree-squared disjointness inequality, using the
corrected harmonic-projection index `‖Grassmann.harmonicProj k i h‖ ^ 2`. -/
theorem deg_sq_subspace_explicit_gt {ℱ : Set (Submodule F V)} {k d : ℕ}
    (hd : 1 ≤ d) (hdk : d < k) (h2k : 2 * k ≤ Module.finrank F V)
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k)
    (hdeg : qBinom (Nat.card F) (Module.finrank F V - d - 1) (k - d - 1) <
      Submodule.minDegreeAt F ℱ d) :
    let q := Nat.card F;
    let n := Module.finrank F V;
    let h := Grassmann.sliceIndicator k ℱ;
    0 < ∑ i ∈ range (d + 1),
        (-1 : ℝ) ^ i *
          (q : ℝ) ^ ((k : ℤ) * i + ((d : ℤ) - i) ^ 2 - ((i + 1).choose 2 : ℤ)) *
          (qBinom q (k - i) (d - i) : ℝ) * (qBinom q (n - d - i) (d - i) : ℝ) *
          (qBinom q (n - d - i) (k - d) : ℝ) * ‖Grassmann.harmonicProj k i h‖ ^ 2 -
      2 * (q : ℝ) ^ (d ^ 2) * (qBinom q k d : ℝ) * (qBinom q (n - d) d : ℝ) *
        (qBinom q (n - d - 1) (k - d - 1) : ℝ) * (Nat.card ℱ : ℝ) +
      (q : ℝ) ^ (d ^ 2) * (qBinom q n d : ℝ) * (qBinom q (n - d) d : ℝ) *
        (qBinom q (n - d - 1) (k - d - 1) : ℝ) ^ 2 := by
  have hgt := deg_sq_subspace_gt hd hdk h2k hℱ hdeg
  dsimp only at hgt ⊢
  have hB : ∀ i, shanB (Nat.card F) (Module.finrank F V) k d i =
      (-1 : ℝ) ^ i * (Nat.card F : ℝ) ^
          ((k : ℤ) * i + ((d : ℤ) - i) ^ 2 - ((i + 1).choose 2 : ℤ)) *
        (qBinom (Nat.card F) (k - i) (d - i) : ℝ) *
        (qBinom (Nat.card F) (Module.finrank F V - d - i) (d - i) : ℝ) *
        (qBinom (Nat.card F) (Module.finrank F V - d - i) (k - d) : ℝ) := fun i ↦ by
    rw [shanB_def]
  have hF : shanF (Nat.card F) (Module.finrank F V) k d =
      2 * (Nat.card F : ℝ) ^ (d ^ 2) * (qBinom (Nat.card F) k d : ℝ) *
        (qBinom (Nat.card F) (Module.finrank F V - d) d : ℝ) *
        (qBinom (Nat.card F) (Module.finrank F V - d - 1) (k - d - 1) : ℝ) := by
    rw [shanF_def]
  have hG : shanG (Nat.card F) (Module.finrank F V) k d =
      (Nat.card F : ℝ) ^ (d ^ 2) * (qBinom (Nat.card F) (Module.finrank F V) d : ℝ) *
        (qBinom (Nat.card F) (Module.finrank F V - d) d : ℝ) *
        (qBinom (Nat.card F) (Module.finrank F V - d - 1) (k - d - 1) : ℝ) ^ 2 := by
    rw [shanG_def]
  simpa only [← hB, ← hF, ← hG] using hgt

end DegreeSquaredSubspace

/-- Counterexample on `Fin 5 → ZMod 2` (`n = 5`, `k = 4`, `d = 3`, so `n < 2 * d`) showing that
without the omitted ambient-dimension hypothesis, the complete `4`-slice $\mathcal{F}$ is a
$4$-uniform intersecting family with $\delta_3(\mathcal{F}) = 3 > 1 = \binom{5-3-1}{4-3-1}_2$, yet
every term on the right-hand side of the degree-squared quadratic inequality vanishes (`rhs = 0`,
contradicting `0 < rhs`). -/
theorem deg_sq_subspace_counterexample_fin_five :
    let V := Fin 5 → ZMod 2;
    let ℱ : Set (Submodule (ZMod 2) V) :=
      {A : Submodule (ZMod 2) V | Module.finrank (ZMod 2) A = 4};
    1 ≤ 3 ∧ 3 < 4 ∧
      (∀ A ∈ ℱ, Module.finrank (ZMod 2) A = 4) ∧
      (∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, 1 ≤ Module.finrank (ZMod 2) ↥(A₁ ⊓ A₂)) ∧
      qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) V - 3 - 1) (4 - 3 - 1) <
        Submodule.minDegreeAt (ZMod 2) ℱ 3 ∧
      (∑ i ∈ range (3 + 1),
          shanB (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) V) 4 3 i *
            ‖Grassmann.harmonicProj 4 i (Grassmann.sliceIndicator 4 ℱ)‖ ^ 2 -
        shanF (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) V) 4 3 * (Nat.card ℱ : ℝ) +
        shanG (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) V) 4 3) = 0 := by
  intro V ℱ
  have hfin5 : Module.finrank (ZMod 2) V = 5 := Module.finrank_fin_fun (ZMod 2)
  have hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, 1 ≤ Module.finrank (ZMod 2) ↥(A₁ ⊓ A₂) := fun A₁ h₁ A₂ h₂ ↦ by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A₁ A₂
    have hsup : Module.finrank (ZMod 2) ↥(A₁ ⊔ A₂) ≤ 5 :=
      (Submodule.finrank_le (A₁ ⊔ A₂)).trans_eq hfin5
    rw [show Module.finrank (ZMod 2) A₁ = 4 from h₁,
      show Module.finrank (ZMod 2) A₂ = 4 from h₂] at hgrass
    omega
  have hdeg : qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) V - 3 - 1) (4 - 3 - 1) <
      Submodule.minDegreeAt (ZMod 2) ℱ 3 := by
    rw [Nat.card_zmod, hfin5, show 5 - 3 - 1 = 1 by rfl, show 4 - 3 - 1 = 0 by rfl,
      qBinom_zero_right]
    suffices h3 : 3 ≤ Submodule.minDegreeAt (ZMod 2) ℱ 3 by omega
    rw [Submodule.le_minDegreeAt_iff (by rw [hfin5]; decide)]
    intro S hS
    have hbij : {A : Submodule (ZMod 2) V // A ∈ ℱ ∧ S ≤ A} ≃
        {A : Submodule (ZMod 2) V // S ≤ A ∧ A ≤ (⊤ : Submodule (ZMod 2) V) ∧
          Module.finrank (ZMod 2) A = Module.finrank (ZMod 2) S + (4 - 3)} :=
      Equiv.subtypeEquivRight fun A ↦ by
        simp only [ℱ, Set.mem_ofPred, le_top, true_and, hS]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by omega⟩, fun ⟨h2, h1⟩ ↦ ⟨by omega, h2⟩⟩
    rw [Submodule.subspaceDeg_def, Nat.card_congr hbij,
      Submodule.natCard_le_and_le_and_finrank_eq (le_top : S ≤ ⊤) (4 - 3),
      finrank_top, hfin5, hS, Nat.card_zmod]
    decide
  have hB0 : ∀ i ∈ range (3 + 1), shanB (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) V) 4 3 i = 0 :=
    fun i hi ↦ by
    have hi_le : i ≤ 3 := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [shanB_def, hfin5]
    rcases lt_or_eq_of_le hi_le with hi_lt | rfl
    · have hqb : qBinom (Nat.card (ZMod 2) : ℝ) (5 - 3 - i) (3 - i) = 0 :=
        qBinom_eq_zero_of_lt _ (by omega)
      rw [hqb]; ring
    · have hqb : qBinom (Nat.card (ZMod 2) : ℝ) (5 - 3 - 3) (4 - 3) = 0 :=
        qBinom_eq_zero_of_lt _ (by omega)
      rw [hqb]; ring
  have hqb_nd : qBinom (Nat.card (ZMod 2) : ℝ) (Module.finrank (ZMod 2) V - 3) 3 = 0 :=
    qBinom_eq_zero_of_lt _ (by rw [hfin5]; omega)
  have hF0 : shanF (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) V) 4 3 = 0 := by
    rw [shanF_def, hqb_nd]; ring
  have hG0 : shanG (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) V) 4 3 = 0 := by
    rw [shanG_def, hqb_nd]; ring
  refine ⟨by decide, by decide, fun _ hA ↦ hA, hInt, hdeg, ?_⟩
  rw [sum_eq_zero fun i hi ↦ by rw [hB0 i hi, zero_mul], hF0, hG0, zero_mul, sub_zero, add_zero]

/-! ### 3. Main $d$-degree Erdős–Ko–Rado theorem (`\ref{4}`) and sharpness -/

section MainTheorem

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- **Main $d$-Degree Vector-Space Erdős–Ko–Rado Theorem**: for $2 \le d < k$ and
$2k + 1 \le \dim_F V$, any $k$-uniform intersecting family $\mathcal{F}$ of subspaces of $V$
satisfies $\delta_d(\mathcal{F}) \le \binom{\dim_F V - d - 1}{k - d - 1}_q$. -/
theorem main_d_deg_subspace_ekr_le {ℱ : Set (Submodule F V)} {k d : ℕ}
    (hd : 2 ≤ d) (hdk : d < k) (hkn : 2 * k + 1 ≤ Module.finrank F V)
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k)
    (hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, 1 ≤ Module.finrank F ↥(A₁ ⊓ A₂)) :
    Submodule.minDegreeAt F ℱ d ≤
      qBinom (Nat.card F) (Module.finrank F V - d - 1) (k - d - 1) := by
  by_contra! hlt
  set q := Nat.card F
  set n := Module.finrank F V
  set M := qBinom q (n - d - 1) (k - d - 1)
  set B := qBinom q (n - 1) (k - 1)
  set N := qBinom q n k
  have hM_real : (M : ℝ) = (qBinom q (n - d - 1) (k - d - 1) : ℝ) := qBinom_natCast _ _ _
  have hB_real : (B : ℝ) = (qBinom q (n - 1) (k - 1) : ℝ) := qBinom_natCast _ _ _
  have hN_real : (N : ℝ) = (qBinom q n k : ℝ) := qBinom_natCast _ _ _
  have hq : 2 ≤ q := card_ring_ge_two F
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  have hqb_pos : ∀ a b, b ≤ a → (0 : ℝ) < (qBinom q a b : ℝ) := fun a b hab ↦ by
    rw [← qBinom_natCast]; exact_mod_cast Nat.qBinom_pos q hab
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.qBinom_pos q (by omega : k ≤ n)
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast Nat.qBinom_pos q (by omega : k - 1 ≤ n - 1)
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast Nat.qBinom_pos q (by omega : k - d - 1 ≤ n - d - 1)
  have hkdC_pos : (0 : ℝ) < (qBinom q k d : ℝ) := hqb_pos k d hdk.le
  have hnddC_pos : (0 : ℝ) < (qBinom q (n - d) d : ℝ) := hqb_pos (n - d) d (by omega)
  have hqk_ne : (q : ℝ) ^ k - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hq1 (by omega))).ne'
  have hqnd_ne : (q : ℝ) ^ (n - d) - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hq1 (by omega))).ne'
  have hqn_ne : (q : ℝ) ^ n - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hq1 (by omega))).ne'
  have hqkd_ne : (q : ℝ) ^ (k - d) - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hq1 (by omega))).ne'
  let h := Grassmann.sliceIndicator k ℱ
  let p : ℕ → Grassmann.Space F V k := fun i ↦ Grassmann.harmonicProj k i h
  have hp0 : ‖p 0‖ ^ 2 = (Nat.card ℱ : ℝ) ^ 2 / (N : ℝ) := by
    rw [Grassmann.norm_sq_harmonicProj_zero (by omega), Grassmann.sum_sliceIndicator hℱ,
      qBinom_natCast]
  have hl1 := hoffman_subspace_le (by omega : 1 ≤ d) hdk hkn hℱ hInt
  dsimp only at hl1
  have hl2 := deg_sq_subspace_gt (by omega : 1 ≤ d) hdk (by omega : 2 * k ≤ n) hℱ hlt
  dsimp only at hl2
  have ha1_neg : shanA q n k d 1 < 0 := shanA_one_neg hq (by omega) hdk (by omega)
  have hb1_neg : shanB q n k d 1 < 0 := shanB_one_neg hq (by omega) hdk (by omega)
  have hr_nonneg : 0 ≤ shanB q n k d 1 / shanA q n k d 1 :=
    (div_pos_of_neg_of_neg hb1_neg ha1_neg).le
  have hlin : ∑ i ∈ range (d + 1),
      (shanA q n k d i * shanB q n k d 1 / shanA q n k d 1) * ‖p i‖ ^ 2 ≤
      (shanC q n k d * shanB q n k d 1 / shanA q n k d 1) * (Nat.card ℱ : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith only [hl1] : ∑ i ∈ range (d + 1), shanA q n k d i * ‖p i‖ ^ 2 ≤
        shanC q n k d * (Nat.card ℱ : ℝ)) hr_nonneg
    rw [sum_mul] at hmul
    calc ∑ i ∈ range (d + 1), (shanA q n k d i * shanB q n k d 1 / shanA q n k d 1) * ‖p i‖ ^ 2
        = ∑ i ∈ range (d + 1), shanA q n k d i * ‖p i‖ ^ 2 *
            (shanB q n k d 1 / shanA q n k d 1) := sum_congr rfl fun _ _ ↦ by ring
      _ ≤ shanC q n k d * (Nat.card ℱ : ℝ) * (shanB q n k d 1 / shanA q n k d 1) := hmul
      _ = (shanC q n k d * shanB q n k d 1 / shanA q n k d 1) * (Nat.card ℱ : ℝ) := by ring
  have hsub : 0 < ∑ i ∈ range (d + 1),
      (shanB q n k d i - shanA q n k d i * shanB q n k d 1 / shanA q n k d 1) * ‖p i‖ ^ 2 -
      (shanF q n k d - shanC q n k d * shanB q n k d 1 / shanA q n k d 1) * (Nat.card ℱ : ℝ) +
      shanG q n k d := by
    have hsplit_s : ∑ i ∈ range (d + 1),
        (shanB q n k d i - shanA q n k d i * shanB q n k d 1 / shanA q n k d 1) * ‖p i‖ ^ 2 =
        ∑ i ∈ range (d + 1), shanB q n k d i * ‖p i‖ ^ 2 -
          ∑ i ∈ range (d + 1),
            (shanA q n k d i * shanB q n k d 1 / shanA q n k d 1) * ‖p i‖ ^ 2 := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
    linarith only [hl2, hlin, hsplit_s]
  have he14 : 0 < (shanB q n k d 0 - shanA q n k d 0 * shanB q n k d 1 / shanA q n k d 1) *
        ((Nat.card ℱ : ℝ) ^ 2 / (N : ℝ)) -
      (shanF q n k d - shanC q n k d * shanB q n k d 1 / shanA q n k d 1) * (Nat.card ℱ : ℝ) +
      shanG q n k d := by
    have hsplit_r : ∑ i ∈ range (d + 1),
        (shanB q n k d i - shanA q n k d i * shanB q n k d 1 / shanA q n k d 1) * ‖p i‖ ^ 2 =
        (shanB q n k d 0 - shanA q n k d 0 * shanB q n k d 1 / shanA q n k d 1) * ‖p 0‖ ^ 2 +
          (shanB q n k d 1 - shanA q n k d 1 * shanB q n k d 1 / shanA q n k d 1) * ‖p 1‖ ^ 2 +
          ∑ i ∈ Ico 2 (d + 1),
            (shanB q n k d i - shanA q n k d i * shanB q n k d 1 / shanA q n k d 1) * ‖p i‖ ^ 2 :=
      by rw [← sum_range_add_sum_Ico _ (by omega : 2 ≤ d + 1), sum_range_succ, sum_range_one]
    have h1_zero : (shanB q n k d 1 -
        shanA q n k d 1 * shanB q n k d 1 / shanA q n k d 1) * ‖p 1‖ ^ 2 = 0 := by
      rw [mul_div_cancel_left₀ _ ha1_neg.ne, sub_self, zero_mul]
    have htail_le : ∑ i ∈ Ico 2 (d + 1),
        (shanB q n k d i - shanA q n k d i * shanB q n k d 1 / shanA q n k d 1) * ‖p i‖ ^ 2 ≤ 0 :=
      sum_nonpos fun i hi ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        (lemma_c4_ineq hq (mem_Ico.mp hi).1 (Nat.lt_succ_iff.mp (mem_Ico.mp hi).2) hdk
          (by omega)).le) (sq_nonneg _)
    rw [hsplit_r, hp0, h1_zero, add_zero] at hsub
    linarith only [hsub, htail_le]
  have hstep_nk : (N : ℝ) * ((q : ℝ) ^ k - 1) = (B : ℝ) * ((q : ℝ) ^ n - 1) := by
    rw [hN_real, hB_real]
    exact qBinom_step_eq_real hq (by omega) (by omega)
  have hstep_ndk : (qBinom q (n - d) (k - d) : ℝ) * ((q : ℝ) ^ (k - d) - 1) =
      (M : ℝ) * ((q : ℝ) ^ (n - d) - 1) := by
    rw [hM_real]
    exact qBinom_step_eq_real hq (by omega) (by omega)
  have hprod_sub : (N : ℝ) * (qBinom q k d : ℝ) =
      (qBinom q n d : ℝ) * (qBinom q (n - d) (k - d) : ℝ) := by
    have hsym1 : qBinom q n (n - k) = qBinom q n k :=
      qBinom_symm q (by omega : k ≤ n)
    have hsym4 : qBinom q (n - d) (n - k) = qBinom q (n - d) (k - d) := by
      rw [← qBinom_symm q (by omega : k - d ≤ n - d),
        show n - d - (k - d) = n - k by omega]
    have hsub' : qBinom q n k * qBinom q k d = qBinom q n d * qBinom q (n - d) (k - d) := by
      have hsub0 := qBinom_mul_qBinom_sub (q := q) (m := n) (r := n - k) (s := d) hq (by omega)
      rw [hsym1, show n - (n - k) = k by omega] at hsub0
      rwa [hsym4] at hsub0
    have hcast : ((qBinom q n k * qBinom q k d : ℕ) : ℝ) =
        ((qBinom q n d * qBinom q (n - d) (k - d) : ℕ) : ℝ) := by exact_mod_cast hsub'
    rw [hN_real]
    simpa only [Nat.cast_mul, qBinom_natCast] using hcast
  let Q : ℝ := (q : ℝ) ^ (d ^ 2) * (qBinom q k d : ℝ) * (M : ℝ) *
    (qBinom q (n - d) d : ℝ) / (B : ℝ)
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hc1_eq : (shanB q n k d 0 - shanA q n k d 0 * shanB q n k d 1 / shanA q n k d 1) /
      (N : ℝ) = Q := by
    rw [lemma_c1_elim hq (by omega) hdk (by omega)]
    dsimp only [Q]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_div,
      div_eq_div_iff (mul_pos (mul_pos (sub_pos.mpr (one_lt_pow₀ hq1 (by omega)))
        (sub_pos.mpr (one_lt_pow₀ hq1 (by omega)))) hNpos).ne' hBpos.ne']
    calc (q : ℝ) ^ (d ^ 2) * (((q : ℝ) ^ (k - d) - 1) * ((q : ℝ) ^ n - 1)) *
          (qBinom q k d : ℝ) * (qBinom q (n - d) (k - d) : ℝ) * (qBinom q (n - d) d : ℝ) * (B : ℝ)
        = (q : ℝ) ^ (d ^ 2) * (qBinom q k d : ℝ) * (qBinom q (n - d) d : ℝ) *
            ((qBinom q (n - d) (k - d) : ℝ) * ((q : ℝ) ^ (k - d) - 1)) *
            ((B : ℝ) * ((q : ℝ) ^ n - 1)) := by ring
      _ = (q : ℝ) ^ (d ^ 2) * (qBinom q k d : ℝ) * (qBinom q (n - d) d : ℝ) *
            ((M : ℝ) * ((q : ℝ) ^ (n - d) - 1)) * ((N : ℝ) * ((q : ℝ) ^ k - 1)) := by
          rw [hstep_ndk, hstep_nk]
      _ = (q : ℝ) ^ (d ^ 2) * (qBinom q k d : ℝ) * (M : ℝ) * (qBinom q (n - d) d : ℝ) *
            (((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - d) - 1) * (N : ℝ)) := by ring
  have hnum_split : 2 * (q : ℝ) ^ (k + n - d) - (q : ℝ) ^ n - (q : ℝ) ^ (n - d) -
      (q : ℝ) ^ k - (q : ℝ) ^ (k - d) + 2 =
      ((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - d) - 1) +
        ((q : ℝ) ^ (k - d) - 1) * ((q : ℝ) ^ n - 1) := by
    have hp1 : (q : ℝ) ^ k * (q : ℝ) ^ (n - d) = (q : ℝ) ^ (k + n - d) := by
      rw [← pow_add, show k + (n - d) = k + n - d by omega]
    have hp2 : (q : ℝ) ^ (k - d) * (q : ℝ) ^ n = (q : ℝ) ^ (k + n - d) := by
      rw [← pow_add, show k - d + n = k + n - d by omega]
    linear_combination -hp1 - hp2
  have hBM_cross : (B : ℝ) * (((q : ℝ) ^ (k - d) - 1) * ((q : ℝ) ^ n - 1)) *
      (qBinom q k d : ℝ) =
      (((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - d) - 1)) * ((qBinom q n d : ℝ) * (M : ℝ)) := calc
    _ = ((B : ℝ) * ((q : ℝ) ^ n - 1)) * (qBinom q k d : ℝ) * ((q : ℝ) ^ (k - d) - 1) := by ring
    _ = ((N : ℝ) * ((q : ℝ) ^ k - 1)) * (qBinom q k d : ℝ) * ((q : ℝ) ^ (k - d) - 1) := by
        rw [hstep_nk]
    _ = ((q : ℝ) ^ k - 1) * ((N : ℝ) * (qBinom q k d : ℝ)) * ((q : ℝ) ^ (k - d) - 1) := by ring
    _ = ((q : ℝ) ^ k - 1) * ((qBinom q n d : ℝ) * (qBinom q (n - d) (k - d) : ℝ)) *
          ((q : ℝ) ^ (k - d) - 1) := by rw [hprod_sub]
    _ = ((q : ℝ) ^ k - 1) * (qBinom q n d : ℝ) *
          ((qBinom q (n - d) (k - d) : ℝ) * ((q : ℝ) ^ (k - d) - 1)) := by ring
    _ = ((q : ℝ) ^ k - 1) * (qBinom q n d : ℝ) * ((M : ℝ) * ((q : ℝ) ^ (n - d) - 1)) := by
        rw [hstep_ndk]
    _ = _ := by ring
  have hc2_eq : shanF q n k d - shanC q n k d * shanB q n k d 1 / shanA q n k d 1 =
      Q * ((B : ℝ) + (qBinom q n d : ℝ) * (M : ℝ) / (qBinom q k d : ℝ)) := by
    rw [lemma_c2_elim hq (by omega) hdk (by omega), hnum_split, ← hM_real]
    dsimp only [Q]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      add_div' _ _ _ hkdC_pos.ne', div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hqk_ne hqnd_ne) (mul_pos hBpos hkdC_pos).ne']
    calc (q : ℝ) ^ (d ^ 2) * (((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - d) - 1) +
            ((q : ℝ) ^ (k - d) - 1) * ((q : ℝ) ^ n - 1)) *
          (qBinom q k d : ℝ) * (M : ℝ) * (qBinom q (n - d) d : ℝ) * ((B : ℝ) * (qBinom q k d : ℝ))
        = (q : ℝ) ^ (d ^ 2) * (qBinom q k d : ℝ) * (M : ℝ) * (qBinom q (n - d) d : ℝ) *
            (((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - d) - 1) * (B : ℝ) * (qBinom q k d : ℝ) +
              (B : ℝ) * (((q : ℝ) ^ (k - d) - 1) * ((q : ℝ) ^ n - 1)) *
                (qBinom q k d : ℝ)) := by ring
      _ = (q : ℝ) ^ (d ^ 2) * (qBinom q k d : ℝ) * (M : ℝ) * (qBinom q (n - d) d : ℝ) *
            (((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - d) - 1) *
              ((B : ℝ) * (qBinom q k d : ℝ) + (qBinom q n d : ℝ) * (M : ℝ))) := by
          rw [hBM_cross]; ring
      _ = (q : ℝ) ^ (d ^ 2) * (qBinom q k d : ℝ) * (M : ℝ) * (qBinom q (n - d) d : ℝ) *
            ((B : ℝ) * (qBinom q k d : ℝ) + (qBinom q n d : ℝ) * (M : ℝ)) *
            (((q : ℝ) ^ k - 1) * ((q : ℝ) ^ (n - d) - 1)) := by ring
  have hg_eq : shanG q n k d =
      Q * (B : ℝ) * ((qBinom q n d : ℝ) * (M : ℝ) / (qBinom q k d : ℝ)) := by
    rw [shanG_def, ← hM_real]
    dsimp only [Q]
    field_simp [hBpos.ne', hkdC_pos.ne']
  have hfac_eq : (shanB q n k d 0 - shanA q n k d 0 * shanB q n k d 1 / shanA q n k d 1) *
        ((Nat.card ℱ : ℝ) ^ 2 / (N : ℝ)) -
      (shanF q n k d - shanC q n k d * shanB q n k d 1 / shanA q n k d 1) * (Nat.card ℱ : ℝ) +
      shanG q n k d =
      Q * ((Nat.card ℱ : ℝ) - (B : ℝ)) *
        ((Nat.card ℱ : ℝ) - (qBinom q n d : ℝ) * (M : ℝ) / (qBinom q k d : ℝ)) := by
    have hquad_term : (shanB q n k d 0 - shanA q n k d 0 * shanB q n k d 1 / shanA q n k d 1) *
          ((Nat.card ℱ : ℝ) ^ 2 / (N : ℝ)) = Q * (Nat.card ℱ : ℝ) ^ 2 := by
      rw [← hc1_eq]; ring
    rw [hquad_term, hc2_eq, hg_eq]; ring
  have hIntDisj : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, ¬ Disjoint A₁ A₂ := fun A₁ h₁ A₂ h₂ ↦
    (one_le_finrank_inf_iff_not_disjoint A₁ A₂).mp (hInt A₁ h₁ A₂ h₂)
  have hEKR : (Nat.card ℱ : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast hsieh_subspace_ekr_le (by omega : 1 ≤ k) hkn hℱ hIntDisj
  have hDC : (qBinom q n d : ℝ) * (M : ℝ) / (qBinom q k d : ℝ) < (Nat.card ℱ : ℝ) := by
    rw [div_lt_iff₀ hkdC_pos]
    have hnat := Submodule.lt_natCard_mul_qBinom_of_lt_minDegreeAt hℱ hlt
    rw [mul_comm M, mul_comm (qBinom q k d)] at hnat
    rw [← qBinom_natCast, ← qBinom_natCast]; exact_mod_cast hnat
  have hnonpos : Q * ((Nat.card ℱ : ℝ) - (B : ℝ)) *
      ((Nat.card ℱ : ℝ) - (qBinom q n d : ℝ) * (M : ℝ) / (qBinom q k d : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hQ_pos.le (sub_nonpos.mpr hEKR))
      (sub_pos.mpr hDC).le
  rw [← hfac_eq] at hnonpos
  linarith only [he14, hnonpos]

/-- Disjointness-form formulation of the $d$-degree vector-space Erdős–Ko–Rado bound: for
$2 \le d < k$ and $2k + 1 \le \dim_F V$, any $k$-uniform pairwise non-disjoint family
$\mathcal{F}$ satisfies $\delta_d(\mathcal{F}) \le \binom{\dim_F V - d - 1}{k - d - 1}_q$. -/
theorem main_d_deg_subspace_ekr_le_not_disjoint {ℱ : Set (Submodule F V)} {k d : ℕ}
    (hd : 2 ≤ d) (hdk : d < k) (hkn : 2 * k + 1 ≤ Module.finrank F V)
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k)
    (hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, ¬ Disjoint A₁ A₂) :
    Submodule.minDegreeAt F ℱ d ≤
      qBinom (Nat.card F) (Module.finrank F V - d - 1) (k - d - 1) :=
  main_d_deg_subspace_ekr_le hd hdk hkn hℱ fun A₁ h₁ A₂ h₂ ↦
    (one_le_finrank_inf_iff_not_disjoint A₁ A₂).mpr (hInt A₁ h₁ A₂ h₂)

/-- Real Gaussian binomial formulation of `main_d_deg_subspace_ekr_le` using `qBinomReal`. -/
theorem main_d_deg_subspace_ekr_qBinomReal_le {ℱ : Set (Submodule F V)} {k d : ℕ}
    (hd : 2 ≤ d) (hdk : d < k) (hkn : 2 * k + 1 ≤ Module.finrank F V)
    (hℱ : ∀ A ∈ ℱ, Module.finrank F A = k)
    (hInt : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, 1 ≤ Module.finrank F ↥(A₁ ⊓ A₂)) :
    (Submodule.minDegreeAt F ℱ d : ℝ) ≤
      qBinomReal (Nat.card F : ℝ) ((Module.finrank F V : ℝ) - d - 1) ((k : ℤ) - d - 1) := by
  have hle := main_d_deg_subspace_ekr_le hd hdk hkn hℱ hInt
  have hq : 2 ≤ Nat.card F := card_ring_ge_two F
  rw [show (Module.finrank F V : ℝ) - d - 1 = ((Module.finrank F V - d - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ Module.finrank F V - d),
        Nat.cast_sub (by omega : d ≤ Module.finrank F V), Nat.cast_one],
    show (k : ℤ) - d - 1 = ((k - d - 1 : ℕ) : ℤ) by omega,
    qBinomReal_nat hq, ← qBinom_natCast]
  exact_mod_cast hle

omit [Finite F] in
/-- Every point star $\mathcal{F} = \{A \in [V \atop k]_q : E \le A\}$ of a `1`-dimensional
subspace $E \le V$ is $k$-uniform and intersecting. -/
theorem pointStar_k_uniform_intersecting (E : Submodule F V) (hE : Module.finrank F E = 1)
    (k : ℕ) :
    let ℱ : Set (Submodule F V) := {A : Submodule F V | Module.finrank F A = k ∧ E ≤ A};
    (∀ A ∈ ℱ, Module.finrank F A = k) ∧
      (∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, 1 ≤ Module.finrank F ↥(A₁ ⊓ A₂)) := by
  refine ⟨fun _ hA ↦ hA.1, fun A₁ h₁ A₂ h₂ ↦ ?_⟩
  have hfr := Submodule.finrank_mono (le_inf h₁.2 h₂.2)
  rwa [hE] at hfr

/-- Exact minimum $d$-degree of a point star: for any `1`-dimensional subspace $E \le V$ and
$d < k \le \dim_F V$, the point star $\mathcal{F} = \{A \in [V \atop k]_q : E \le A\}$ attains
$\delta_d(\mathcal{F}) = \binom{\dim_F V - d - 1}{k - d - 1}_q$. -/
theorem pointStar_minDegreeAt_eq {E : Submodule F V} {k d : ℕ}
    (hE : Module.finrank F E = 1) (hdk : d < k) (hkn : k ≤ Module.finrank F V) :
    Submodule.minDegreeAt F {A : Submodule F V | Module.finrank F A = k ∧ E ≤ A} d =
      qBinom (Nat.card F) (Module.finrank F V - d - 1) (k - d - 1) := by
  set ℱ : Set (Submodule F V) := {A : Submodule F V | Module.finrank F A = k ∧ E ≤ A}
  have hdeg_disj : ∀ S : Submodule F V, Module.finrank F S = d → Disjoint E S →
      Submodule.subspaceDeg ℱ S =
        qBinom (Nat.card F) (Module.finrank F V - d - 1) (k - d - 1) := fun S hS hdisj ↦ by
    have hdimES : Module.finrank F ↥(E ⊔ S) = d + 1 := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq E S
      rw [disjoint_iff.mp hdisj, finrank_bot, hE, hS] at hgrass; omega
    have hbij : {A : Submodule F V // A ∈ ℱ ∧ S ≤ A} ≃
        {A : Submodule F V // E ⊔ S ≤ A ∧ A ≤ (⊤ : Submodule F V) ∧
          Module.finrank F A = Module.finrank F ↥(E ⊔ S) + (k - d - 1)} :=
      Equiv.subtypeEquivRight fun A ↦ by
        simp only [ℱ, Set.mem_ofPred, le_top, true_and, hdimES, sup_le_iff]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h2, h3⟩, by omega⟩,
          fun ⟨⟨h2, h3⟩, h1⟩ ↦ ⟨⟨by omega, h2⟩, h3⟩⟩
    rw [Submodule.subspaceDeg_def, Nat.card_congr hbij,
      Submodule.natCard_le_and_le_and_finrank_eq (le_top : E ⊔ S ≤ ⊤) (k - d - 1),
      finrank_top, hdimES, show Module.finrank F V - (d + 1) = Module.finrank F V - d - 1 by omega]
  obtain ⟨S₀, hS₀, hdisj₀⟩ := exists_finrank_disjoint hE (by omega : d + 1 ≤ Module.finrank F V)
  apply le_antisymm
  · exact (Submodule.minDegreeAt_le_subspaceDeg ℱ hS₀).trans_eq (hdeg_disj S₀ hS₀ hdisj₀)
  · rw [Submodule.le_minDegreeAt_iff (by omega : d ≤ Module.finrank F V)]
    intro S hS
    rcases Nat.eq_zero_or_pos d with rfl | _hdpos
    · have hSbot : S = ⊥ := Submodule.finrank_eq_zero.mp hS
      exact (hdeg_disj S hS (hSbot ▸ disjoint_bot_right)).ge
    · by_cases hES : E ≤ S
      · have hbij : {A : Submodule F V // A ∈ ℱ ∧ S ≤ A} ≃
            {A : Submodule F V // S ≤ A ∧ A ≤ (⊤ : Submodule F V) ∧
              Module.finrank F A = Module.finrank F S + (k - d)} :=
          Equiv.subtypeEquivRight fun A ↦ by
            simp only [ℱ, Set.mem_ofPred, le_top, true_and, hS]
            exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h3, by omega⟩,
              fun ⟨h3, h1⟩ ↦ ⟨⟨by omega, hES.trans h3⟩, h3⟩⟩
        rw [Submodule.subspaceDeg_def, Nat.card_congr hbij,
          Submodule.natCard_le_and_le_and_finrank_eq (le_top : S ≤ ⊤) (k - d), finrank_top, hS]
        have hle := qBinom_le_succ_succ (Nat.card F) (Module.finrank F V - d - 1) (k - d - 1)
        rwa [show Module.finrank F V - d - 1 + 1 = Module.finrank F V - d by omega,
          show k - d - 1 + 1 = k - d by omega] at hle
      · exact (hdeg_disj S hS (disjoint_of_finrank_one_not_le hE hES)).ge

end MainTheorem

/-- Joint non-vacuity and sharpness witness for `main_d_deg_subspace_ekr_le` on `Fin 7 → ZMod 2`
at `k = 3`, `d = 2`: all hypotheses hold jointly on the point star $\mathcal{F}$ of a
`1`-dimensional subspace (`Nat.card ℱ = 651`), and $\delta_2(\mathcal{F})$ attains
$\binom{7 - 2 - 1}{3 - 2 - 1}_2 = 1$. -/
theorem main_d_deg_subspace_ekr_witness_fin_seven_zmod_two :
    ∃ (E : Submodule (ZMod 2) (Fin 7 → ZMod 2))
      (ℱ : Set (Submodule (ZMod 2) (Fin 7 → ZMod 2))),
      Module.finrank (ZMod 2) E = 1 ∧
      ℱ = {A : Submodule (ZMod 2) (Fin 7 → ZMod 2) | Module.finrank (ZMod 2) A = 3 ∧ E ≤ A} ∧
      2 ≤ 2 ∧ 2 < 3 ∧ 2 * 3 + 1 ≤ Module.finrank (ZMod 2) (Fin 7 → ZMod 2) ∧
      (∀ A ∈ ℱ, Module.finrank (ZMod 2) A = 3) ∧
      (∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, 1 ≤ Module.finrank (ZMod 2) ↥(A₁ ⊓ A₂)) ∧
      Nat.card ℱ = 651 ∧
      Submodule.minDegreeAt (ZMod 2) ℱ 2 =
        qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 7 → ZMod 2) - 2 - 1) (3 - 2 - 1) ∧
      Submodule.minDegreeAt (ZMod 2) ℱ 2 = 1 := by
  let E : Submodule (ZMod 2) (Fin 7 → ZMod 2) := ZMod 2 ∙ (Pi.single 0 1)
  let ℱ : Set (Submodule (ZMod 2) (Fin 7 → ZMod 2)) :=
    {A : Submodule (ZMod 2) (Fin 7 → ZMod 2) | Module.finrank (ZMod 2) A = 3 ∧ E ≤ A}
  have he0_nz : (Pi.single 0 (1 : ZMod 2) : Fin 7 → ZMod 2) ≠ 0 := fun h ↦ by
    simpa using congr_fun h 0
  have hE : Module.finrank (ZMod 2) E = 1 := finrank_span_singleton he0_nz
  have hfin7 : Module.finrank (ZMod 2) (Fin 7 → ZMod 2) = 7 := Module.finrank_fin_fun (ZMod 2)
  obtain ⟨hUni, hInt⟩ := pointStar_k_uniform_intersecting E hE 3
  have hIntDisj : ∀ A₁ ∈ ℱ, ∀ A₂ ∈ ℱ, ¬ Disjoint A₁ A₂ := fun A₁ h₁ A₂ h₂ ↦
    (one_le_finrank_inf_iff_not_disjoint A₁ A₂).mp (hInt A₁ h₁ A₂ h₂)
  have hCard : Nat.card ℱ = 651 := by
    have h := (hsieh_subspace_ekr_eq_iff (F := ZMod 2) (V := Fin 7 → ZMod 2) (k := 3)
      (by decide) (by rw [hfin7]) hUni hIntDisj).mpr ⟨E, hE, rfl⟩
    rw [Nat.card_zmod, hfin7] at h
    exact h.trans (by decide)
  have hMin : Submodule.minDegreeAt (ZMod 2) ℱ 2 =
      qBinom (Nat.card (ZMod 2)) (Module.finrank (ZMod 2) (Fin 7 → ZMod 2) - 2 - 1) (3 - 2 - 1) :=
    pointStar_minDegreeAt_eq hE (by decide) (by rw [hfin7]; decide)
  have hMinOne : Submodule.minDegreeAt (ZMod 2) ℱ 2 = 1 := by
    rw [hMin, Nat.card_zmod, hfin7, show 7 - 2 - 1 = 4 by rfl, show 3 - 2 - 1 = 0 by rfl,
      qBinom_zero_right]
  exact ⟨E, ℱ, hE, rfl, le_rfl, by decide, by rw [hfin7], hUni, hInt, hCard, hMin, hMinOne⟩

end Papers.arxiv_2411_17985

end
