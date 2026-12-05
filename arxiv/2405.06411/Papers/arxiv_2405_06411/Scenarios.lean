module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Rodrigues Ferreira, Artur Nicolau,
   "Mixing and ergodicity of compositions of inner functions", arXiv:2405.06411,
   https://arxiv.org/abs/2405.06411, DOI: https://doi.org/10.3934/dcds.2024157. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06411.BlockCriterion

/-!
# Ergodicity and Mixing in Specific Dynamical Scenarios

Formalizes Theorem 1.3 (`\label{thm:easieriff}`, proved in Section 4 `\label{sec:further}`) of
*Mixing and ergodicity of compositions of inner functions* (`arXiv:2405.06411`):

- **Theorem 1.3(i) (`\label{thm:easieriff}`)**: when `g_k'(0) > 0` for all `k`, `{\hat{G}_n}` is
  ergodic if and only if `∏_{k = ⌊N(1 - ε)⌋}^{N - 1} g_k'(0) → 0` for every `0 < ε < 1`
  (`isErgodicSeq_innerBoundarySeq_iff_of_deriv_pos`).
- **Theorem 1.3(ii) (`\label{thm:easieriff}`)**: when `g_k'(0) > 0` for all `k`, `{\hat{G}_n}` is
  mixing if and only if for every `ε > 0` there exists `M₀` such that
  `∏_{k = N - M}^{N - 1} g_k'(0) < ε` for all `N > M > M₀`
  (`isMixingSeq_innerBoundarySeq_iff_of_deriv_pos`).
- **Theorem 1.3(iii) (`\label{thm:easieriff}`)**: when `{g_k}` is not contracting (and
  `g_k'(0) ≠ 0`), `{\hat{G}_n}` is ergodic if and only if `{G_n'(0) / |G_n'(0)|}` is
  equidistributed on `∂𝔻` (`isErgodicSeq_innerBoundarySeq_iff_of_not_contracting`).

## Main declarations

- `Papers.«arxiv-2405.06411».isErgodicSeq_innerBoundarySeq_iff_of_deriv_pos`
- `Papers.«arxiv-2405.06411».isMixingSeq_innerBoundarySeq_iff_of_deriv_pos`
- `Papers.«arxiv-2405.06411».isErgodicSeq_innerBoundarySeq_iff_of_not_contracting`

## Source correspondence

- `\label{thm:easieriff}`: `isErgodicSeq_innerBoundarySeq_iff_of_deriv_pos`,
  `isMixingSeq_innerBoundarySeq_iff_of_deriv_pos`,
  `isErgodicSeq_innerBoundarySeq_iff_of_not_contracting`.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2405_06411

section SpecificScenarios

private lemma prod_le_one_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (mul_le_mul (h1 a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)) zero_le_one).trans_eq
        (mul_one 1)

/-- **Theorem 1.3(i) (`\label{thm:easieriff}`)**: if `g_k'(0) > 0` for all `k`, then
`{\hat{G}_n}` is ergodic on `(∂𝔻, m)` if and only if
`∏_{k = ⌊N(1 - ε)⌋}^{N - 1} g_k'(0) → 0` as `N → ∞` for every `0 < ε < 1`. -/
theorem isErgodicSeq_innerBoundarySeq_iff_of_deriv_pos {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    (hpos : ∀ n, 0 < (deriv (g n) 0).re ∧ (deriv (g n) 0).im = 0) :
    IsErgodicSeq Complex.unitCircleMeasure (innerBoundarySeq g) ↔
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.Ico ⌊(N : ℝ) * (1 - ε)⌋₊ N, (deriv (g k) 0).re)
          atTop (𝓝 0) := by
  have hd_eq_re : ∀ k : ℕ, deriv (g k) 0 = ((deriv (g k) 0).re : ℂ) := fun k ↦
    Complex.ext rfl (hpos k).2
  have hd_norm : ∀ k : ℕ, ‖deriv (g k) 0‖ = (deriv (g k) 0).re := fun k ↦ by
    conv_lhs => rw [hd_eq_re k]
    exact Complex.norm_of_nonneg (hpos k).1.le
  have hd_le1 : ∀ k : ℕ, (deriv (g k) 0).re ≤ 1 := fun k ↦ by
    rw [← hd_norm k]
    exact norm_deriv_zero_le_one_of_mapsTo_closedBall (hg k).differentiableOn (hg0 k)
      (fun w hw ↦ ((hg k).norm_lt_one hw).le)
  have hblock_re : ∀ {m n : ℕ}, m ≤ n →
      (deriv (innerCompBlock g m n) 0).re = ∏ k ∈ Finset.Ico m n, (deriv (g k) 0).re := by
    intro m n hmn
    rw [deriv_innerCompBlock_zero hg hg0 hmn]
    have hprod : ∏ k ∈ Finset.Ico m n, deriv (g k) 0 =
        ((∏ k ∈ Finset.Ico m n, (deriv (g k) 0).re : ℝ) : ℂ) := by
      have hc : ∏ k ∈ Finset.Ico m n, deriv (g k) 0 =
          ∏ k ∈ Finset.Ico m n, ((deriv (g k) 0).re : ℂ) :=
        Finset.prod_congr rfl fun k _ ↦ hd_eq_re k
      rw [hc]; push_cast; rfl
    rw [hprod, Complex.ofReal_re]
  constructor
  · intro herg ε hε0 hε1
    rw [isErgodicSeq_innerBoundarySeq_iff hg hg0] at herg
    have herg1 := herg 1 le_rfl
    simp only [pow_one] at herg1
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨c, hc0, hfreq⟩ := hnot
    let seqN : ℕ → ℕ := Nat.rec (hfreq 4).choose fun _ prev ↦ (hfreq (prev + 1)).choose
    have hseqN_mono : StrictMono seqN := strictMono_nat_of_lt_succ fun k ↦ by
      change seqN k < (hfreq (seqN k + 1)).choose
      have h := (hfreq (seqN k + 1)).choose_spec.1
      omega
    have hseqN_ge4 : ∀ k : ℕ, 4 ≤ seqN k := by
      intro k
      induction k with
      | zero => exact (hfreq 4).choose_spec.1
      | succ k ih =>
          change 4 ≤ (hfreq (seqN k + 1)).choose
          have h := (hfreq (seqN k + 1)).choose_spec.1
          omega
    have hseqN_prod : ∀ k : ℕ,
        c ≤ ∏ j ∈ Finset.Ico ⌊(Nat.cast (seqN k) : ℝ) * (1 - ε)⌋₊ (seqN k), (deriv (g j) 0).re := by
      intro k
      cases k with
      | zero =>
          have h := (hfreq 4).choose_spec.2
          rw [Real.dist_eq, sub_zero,
            abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ (hpos j).1.le)] at h
          exact h
      | succ k =>
          have h := (hfreq (seqN k + 1)).choose_spec.2
          rw [Real.dist_eq, sub_zero,
            abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ (hpos j).1.le)] at h
          exact h
    have hlower : ∀ k : ℕ,
        (c / 2) * (ε / 2) ^ 2 ≤
          ((Nat.cast (seqN k) : ℝ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 (seqN k - 1),
            ∑ n ∈ Finset.Icc (m + 1) (seqN k), (deriv (innerCompBlock g m n) 0).re := by
      intro k
      have hN4 : 4 ≤ seqN k := hseqN_ge4 k
      have hseq_prod := hseqN_prod k
      generalize seqN k = N at hN4 hseq_prod ⊢
      have hN4_real : (4 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN4
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      let m₀ : ℕ := ⌊(N : ℝ) * (1 - ε)⌋₊
      have hm₀_lt : m₀ < N :=
        Nat.floor_lt (mul_nonneg hNpos.le (by linarith)) |>.mpr (by nlinarith)
      have hm₀_ge : (N : ℝ) * (1 - ε) - 1 < (m₀ : ℝ) :=
        Nat.sub_one_lt_floor ((N : ℝ) * (1 - ε))
      have hblock_ge_c : ∀ {m n : ℕ}, m₀ ≤ m → m < n → n ≤ N →
          c ≤ (deriv (innerCompBlock g m n) 0).re := by
        intro m n hmm₀ hmn hnN
        rw [hblock_re hmn.le]
        have hIco : Finset.Ico m₀ N =
            (Finset.Ico m₀ m ∪ Finset.Ico m n) ∪ Finset.Ico n N := by
          rw [Finset.Ico_union_Ico_eq_Ico hmm₀ hmn.le,
            Finset.Ico_union_Ico_eq_Ico (hmm₀.trans hmn.le) hnN]
        have hprod_split : ∏ j ∈ Finset.Ico m₀ N, (deriv (g j) 0).re =
            ((∏ j ∈ Finset.Ico m₀ m, (deriv (g j) 0).re) *
              (∏ j ∈ Finset.Ico m n, (deriv (g j) 0).re)) *
                (∏ j ∈ Finset.Ico n N, (deriv (g j) 0).re) := by
          have hdisj1 : Disjoint (Finset.Ico m₀ m ∪ Finset.Ico m n) (Finset.Ico n N) := by
            rw [Finset.Ico_union_Ico_eq_Ico hmm₀ hmn.le]
            exact Finset.Ico_disjoint_Ico_consecutive m₀ n N
          rw [hIco, Finset.prod_union hdisj1,
            Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive m₀ m n)]
        have hp1 : ∏ j ∈ Finset.Ico m₀ m, (deriv (g j) 0).re ≤ 1 :=
          prod_le_one_real _ (fun j _ ↦ (hpos j).1.le) (fun j _ ↦ hd_le1 j)
        have hp3 : ∏ j ∈ Finset.Ico n N, (deriv (g j) 0).re ≤ 1 :=
          prod_le_one_real _ (fun j _ ↦ (hpos j).1.le) (fun j _ ↦ hd_le1 j)
        have hp2_nn : 0 ≤ ∏ j ∈ Finset.Ico m n, (deriv (g j) 0).re :=
          Finset.prod_nonneg fun j _ ↦ (hpos j).1.le
        have h1 : c ≤ ∏ j ∈ Finset.Ico m₀ N, (deriv (g j) 0).re := hseq_prod
        rw [hprod_split] at h1
        have h12 : (∏ j ∈ Finset.Ico m₀ m, (deriv (g j) 0).re) *
            (∏ j ∈ Finset.Ico m n, (deriv (g j) 0).re) ≤
            ∏ j ∈ Finset.Ico m n, (deriv (g j) 0).re :=
          mul_le_of_le_one_left hp2_nn hp1
        have h123 : ((∏ j ∈ Finset.Ico m₀ m, (deriv (g j) 0).re) *
            (∏ j ∈ Finset.Ico m n, (deriv (g j) 0).re)) *
            (∏ j ∈ Finset.Ico n N, (deriv (g j) 0).re) ≤
            ∏ j ∈ Finset.Ico m n, (deriv (g j) 0).re :=
          (mul_le_mul h12 hp3 (Finset.prod_nonneg fun j _ ↦ (hpos j).1.le) hp2_nn).trans_eq
            (mul_one _)
        exact h1.trans h123
      let lo : ℕ := max 1 m₀
      have hsub_outer : Finset.Icc lo (N - 1) ⊆ Finset.Icc 1 (N - 1) := fun m hm ↦ by
        simp only [Finset.mem_Icc, lo] at hm ⊢; omega
      have hsum_ge :
          ∑ m ∈ Finset.Icc lo (N - 1), ((N - m : ℕ) : ℝ) * c ≤
            ∑ m ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc (m + 1) N,
              (deriv (innerCompBlock g m n) 0).re := by
        calc ∑ m ∈ Finset.Icc lo (N - 1), ((N - m : ℕ) : ℝ) * c
            ≤ ∑ m ∈ Finset.Icc lo (N - 1), ∑ n ∈ Finset.Icc (m + 1) N,
                (deriv (innerCompBlock g m n) 0).re := by
              refine Finset.sum_le_sum fun m hm ↦ ?_
              have hmlo : lo ≤ m := (Finset.mem_Icc.mp hm).1
              have hmN : m ≤ N - 1 := (Finset.mem_Icc.mp hm).2
              have hmm₀ : m₀ ≤ m := (le_max_right 1 m₀).trans hmlo
              have hcard : (Finset.Icc (m + 1) N).card = N - m := by
                simp only [Nat.card_Icc]; omega
              calc ((N - m : ℕ) : ℝ) * c
                  = ∑ _n ∈ Finset.Icc (m + 1) N, c := by simp [hcard]
                _ ≤ ∑ n ∈ Finset.Icc (m + 1) N, (deriv (innerCompBlock g m n) 0).re := by
                    refine Finset.sum_le_sum fun n hn ↦ ?_
                    have hmn : m < n := by have := (Finset.mem_Icc.mp hn).1; omega
                    exact hblock_ge_c hmm₀ hmn (Finset.mem_Icc.mp hn).2
          _ ≤ ∑ m ∈ Finset.Icc 1 (N - 1), ∑ n ∈ Finset.Icc (m + 1) N,
                (deriv (innerCompBlock g m n) 0).re := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub_outer fun m _ _ ↦ ?_
              refine Finset.sum_nonneg fun n hn ↦ ?_
              have hmn : m ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
              rw [hblock_re hmn]
              exact Finset.prod_nonneg fun j _ ↦ (hpos j).1.le
      by_cases hsmall : (N : ℝ) * ε ≤ 2
      · have hmem : N - 1 ∈ Finset.Icc lo (N - 1) := by
          simp only [Finset.mem_Icc, lo]; omega
        have hsingle : c ≤ ∑ m ∈ Finset.Icc lo (N - 1), ((N - m : ℕ) : ℝ) * c := by
          have h1 : ((N - (N - 1) : ℕ) : ℝ) * c ≤
              ∑ m ∈ Finset.Icc lo (N - 1), ((N - m : ℕ) : ℝ) * c :=
            Finset.single_le_sum (fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) hc0.le) hmem
          have hsub1 : N - (N - 1) = 1 := by omega
          rw [hsub1, Nat.cast_one, one_mul] at h1
          exact h1
        have hNle : (N : ℝ) ≤ 2 / ε := (le_div_iff₀ hε0).mpr hsmall
        have hNsq_le : (N : ℝ) ^ 2 ≤ 4 / ε ^ 2 := by
          calc (N : ℝ) ^ 2 ≤ (2 / ε) ^ 2 := pow_le_pow_left₀ hNpos.le hNle 2
            _ = 4 / ε ^ 2 := by ring
        rw [inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hNpos)]
        have hprod_le : (c / 2) * (ε / 2) ^ 2 * (N : ℝ) ^ 2 ≤ c / 2 := by
          calc (c / 2) * (ε / 2) ^ 2 * (N : ℝ) ^ 2
              ≤ (c / 2) * (ε / 2) ^ 2 * (4 / ε ^ 2) :=
                mul_le_mul_of_nonneg_left hNsq_le (by positivity)
            _ = c / 2 := by field_simp [hε0.ne']; ring
        linarith
      · push Not at hsmall
        let mid : ℕ := ⌊(N : ℝ) * (1 - ε / 2)⌋₊
        have hmid_le : mid ≤ N - 1 := by
          have hlt : (N : ℝ) * (1 - ε / 2) < (N : ℝ) := by nlinarith
          have hnat : mid < N := Nat.floor_lt (mul_nonneg hNpos.le (by linarith)) |>.mpr hlt
          omega
        have hmid_ge : (N : ℝ) * (1 - ε / 2) - 1 < (mid : ℝ) :=
          Nat.sub_one_lt_floor ((N : ℝ) * (1 - ε / 2))
        have hmid_le_real : (mid : ℝ) ≤ (N : ℝ) * (1 - ε / 2) :=
          Nat.floor_le (mul_nonneg hNpos.le (by linarith))
        have hm₀_le_real : (m₀ : ℝ) ≤ (N : ℝ) * (1 - ε) :=
          Nat.floor_le (mul_nonneg hNpos.le (by linarith))
        have hlo_le_mid : lo ≤ mid := by
          have h1 : (lo : ℝ) ≤ max 1 ((N : ℝ) * (1 - ε)) := by
            dsimp [lo]; rw [Nat.cast_max, Nat.cast_one]; exact max_le_max_left 1 hm₀_le_real
          have h2 : max 1 ((N : ℝ) * (1 - ε)) ≤ (mid : ℝ) :=
            max_le (by linarith) (by linarith)
          exact Nat.cast_le.mp (h1.trans h2)
        have hsub_mid : Finset.Icc lo mid ⊆ Finset.Icc lo (N - 1) := fun m hm ↦ by
          simp only [Finset.mem_Icc] at hm ⊢; omega
        have hsum_mid :
            ((mid + 1 - lo : ℕ) : ℝ) * (((N : ℝ) * (ε / 2)) * c) ≤
              ∑ m ∈ Finset.Icc lo (N - 1), ((N - m : ℕ) : ℝ) * c := by
          have hcard : (Finset.Icc lo mid).card = mid + 1 - lo := by simp only [Nat.card_Icc]
          calc ((mid + 1 - lo : ℕ) : ℝ) * (((N : ℝ) * (ε / 2)) * c)
              = ∑ _m ∈ Finset.Icc lo mid, ((N : ℝ) * (ε / 2)) * c := by simp [hcard]
            _ ≤ ∑ m ∈ Finset.Icc lo mid, ((N - m : ℕ) : ℝ) * c := by
                refine Finset.sum_le_sum fun m hm ↦ ?_
                have hmmid : m ≤ mid := (Finset.mem_Icc.mp hm).2
                have hmN : m ≤ N := hmmid.trans (by omega)
                refine mul_le_mul_of_nonneg_right ?_ hc0.le
                rw [Nat.cast_sub hmN]
                have hm_le : (m : ℝ) ≤ (N : ℝ) * (1 - ε / 2) :=
                  (Nat.cast_le.mpr hmmid).trans hmid_le_real
                linarith
            _ ≤ ∑ m ∈ Finset.Icc lo (N - 1), ((N - m : ℕ) : ℝ) * c :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_mid fun m _ _ ↦
                  mul_nonneg (Nat.cast_nonneg _) hc0.le
        have hcnt_ge : (N : ℝ) * (ε / 2) / 2 ≤ ((mid + 1 - lo : ℕ) : ℝ) := by
          have hsub_c : ((mid + 1 - lo : ℕ) : ℝ) = (mid : ℝ) + 1 - (lo : ℝ) := by
            rw [Nat.cast_sub (by omega : lo ≤ mid + 1), Nat.cast_add, Nat.cast_one]
          rw [hsub_c]
          have hlo_le : (lo : ℝ) ≤ max 1 ((N : ℝ) * (1 - ε)) := by
            dsimp [lo]; rw [Nat.cast_max, Nat.cast_one]; exact max_le_max_left 1 hm₀_le_real
          rcases le_max_iff.mp hlo_le with hlo1 | hlo_m <;> linarith
        rw [inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hNpos)]
        have hprod_le : (c / 2) * (ε / 2) ^ 2 * (N : ℝ) ^ 2 ≤
            ((mid + 1 - lo : ℕ) : ℝ) * (((N : ℝ) * (ε / 2)) * c) := by
          calc (c / 2) * (ε / 2) ^ 2 * (N : ℝ) ^ 2
              = ((N : ℝ) * (ε / 2) / 2) * (((N : ℝ) * (ε / 2)) * c) := by ring
            _ ≤ ((mid + 1 - lo : ℕ) : ℝ) * (((N : ℝ) * (ε / 2)) * c) :=
                mul_le_mul_of_nonneg_right hcnt_ge (by positivity)
        linarith
    have hlim_sub := herg1.comp hseqN_mono.tendsto_atTop
    have hge_lim := ge_of_tendsto' hlim_sub hlower
    have hpos_rhs : 0 < (c / 2) * (ε / 2) ^ 2 := by positivity
    linarith
  · intro hprod
    refine isErgodicSeq_innerBoundarySeq_of_tendsto_tail_prod hg hg0 fun ε hε0 hε1 ↦ ?_
    simpa [hd_norm] using hprod ε hε0 hε1

/-- **Theorem 1.3(ii) (`\label{thm:easieriff}`)**: if `g_k'(0) > 0` for all `k`, then
`{\hat{G}_n}` is mixing on `(∂𝔻, m)` if and only if for every `ε > 0` there exists `M₀` such that
`∏_{k = N - M}^{N - 1} g_k'(0) < ε` for all `N > M > M₀`. -/
theorem isMixingSeq_innerBoundarySeq_iff_of_deriv_pos {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    (hpos : ∀ n, 0 < (deriv (g n) 0).re ∧ (deriv (g n) 0).im = 0) :
    IsMixingSeq Complex.unitCircleMeasure (innerBoundarySeq g) ↔
      ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ N M : ℕ, M₀ < M → M < N →
        ∏ k ∈ Finset.Ico (N - M) N, (deriv (g k) 0).re < ε := by
  have hd_eq_re : ∀ k : ℕ, deriv (g k) 0 = ((deriv (g k) 0).re : ℂ) := fun k ↦
    Complex.ext rfl (hpos k).2
  have hd_norm : ∀ k : ℕ, ‖deriv (g k) 0‖ = (deriv (g k) 0).re := fun k ↦ by
    conv_lhs => rw [hd_eq_re k]
    exact Complex.norm_of_nonneg (hpos k).1.le
  have hd_le1 : ∀ k : ℕ, (deriv (g k) 0).re ≤ 1 := fun k ↦ by
    rw [← hd_norm k]
    exact norm_deriv_zero_le_one_of_mapsTo_closedBall (hg k).differentiableOn (hg0 k)
      (fun w hw ↦ ((hg k).norm_lt_one hw).le)
  constructor
  · intro hmix
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hε, hfail⟩ := hnot
    let step : ℕ → ℕ × ℕ := fun B ↦
      ⟨max B ((hfail (2 * B)).choose - (hfail (2 * B)).choose_spec.choose),
       (hfail (2 * B)).choose⟩
    have hstep_prop : ∀ B : ℕ,
        B ≤ (step B).1 ∧ (step B).1 < (step B).2 ∧
        B < (step B).2 - (step B).1 ∧
        ε ≤ ∏ k ∈ Finset.Ico (step B).1 (step B).2, (deriv (g k) 0).re := by
      intro B
      have hM := (hfail (2 * B)).choose_spec.choose_spec.1
      have hMN := (hfail (2 * B)).choose_spec.choose_spec.2.1
      have hp := (hfail (2 * B)).choose_spec.choose_spec.2.2
      set N := (hfail (2 * B)).choose
      set M := (hfail (2 * B)).choose_spec.choose
      have h1 : B ≤ max B (N - M) := le_max_left _ _
      have h2 : max B (N - M) < N := max_lt (by omega) (by omega)
      have h3 : B < N - max B (N - M) := by
        rcases le_max_iff.mp (le_rfl : max B (N - M) ≤ max B (N - M)) with _ | _ <;> omega
      have hIco : Finset.Ico (N - M) N =
          Finset.Ico (N - M) (max B (N - M)) ∪ Finset.Ico (max B (N - M)) N :=
        (Finset.Ico_union_Ico_eq_Ico (le_max_right B (N - M)) h2.le).symm
      have hp1 : ∏ k ∈ Finset.Ico (N - M) (max B (N - M)), (deriv (g k) 0).re ≤ 1 :=
        prod_le_one_real _ (fun k _ ↦ (hpos k).1.le) (fun k _ ↦ hd_le1 k)
      have hp_sub : ∏ k ∈ Finset.Ico (N - M) N, (deriv (g k) 0).re ≤
          ∏ k ∈ Finset.Ico (max B (N - M)) N, (deriv (g k) 0).re := by
        rw [hIco, Finset.prod_union
          (Finset.Ico_disjoint_Ico_consecutive (N - M) (max B (N - M)) N)]
        exact mul_le_of_le_one_left (Finset.prod_nonneg fun k _ ↦ (hpos k).1.le) hp1
      exact ⟨h1, h2, h3, hp.trans hp_sub⟩
    let pair : ℕ → ℕ × ℕ := Nat.rec (step 4) fun _ prev ↦ step (2 * prev.2 + 4)
    have hpair_prop : ∀ j : ℕ,
        (pair j).1 < (pair j).2 ∧
        ε ≤ ∏ k ∈ Finset.Ico (pair j).1 (pair j).2, (deriv (g k) 0).re ∧
        (∀ i, i < j → (pair i).2 + 2 ≤ (pair j).1 ∧
          2 * (pair i).2 + 4 < (pair j).2 - (pair j).1) := by
      intro j
      induction j with
      | zero =>
          obtain ⟨_, h2, _, h4⟩ := hstep_prop 4
          exact ⟨h2, h4, fun i hi ↦ by omega⟩
      | succ j ih =>
          obtain ⟨h1, h2, h3, h4⟩ := hstep_prop (2 * (pair j).2 + 4)
          refine ⟨h2, h4, fun i hi ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hilt | heq
          · obtain ⟨ha, hb⟩ := ih.2.2 i hilt
            have hlt := ih.1
            change 2 * (pair j).2 + 4 ≤ (pair (j + 1)).1 at h1
            change 2 * (pair j).2 + 4 < (pair (j + 1)).2 - (pair (j + 1)).1 at h3
            omega
          · subst heq
            change 2 * (pair i).2 + 4 ≤ (pair (i + 1)).1 at h1
            change 2 * (pair i).2 + 4 < (pair (i + 1)).2 - (pair (i + 1)).1 at h3
            exact ⟨by omega, h3⟩
    let s : ℕ → ℕ := Nat.rec 0 fun j prev ↦ prev + ((pair j).2 - (pair j).1) + 1
    have hs_lt : ∀ j : ℕ, s j < s (j + 1) := fun j ↦ by
      have h1 := (hpair_prop j).1
      change s j < s j + ((pair j).2 - (pair j).1) + 1; omega
    have hs_mono : StrictMono s := strictMono_nat_of_lt_succ hs_lt
    have hs_le_end : ∀ j : ℕ, s j + ((pair j).2 - (pair j).1) ≤ (pair j).2 := by
      intro j
      induction j with
      | zero => change 0 + ((pair 0).2 - (pair 0).1) ≤ (pair 0).2; omega
      | succ j ih =>
          have hdisj := ((hpair_prop (j + 1)).2.2 j (Nat.lt_succ_self j)).1
          have h1 := (hpair_prop j).1
          have h2 := (hpair_prop (j + 1)).1
          change s j + ((pair j).2 - (pair j).1) + 1 + ((pair (j + 1)).2 - (pair (j + 1)).1) ≤
            (pair (j + 1)).2
          omega
    have hblk_exists : ∀ r : ℕ, ∃ j : ℕ, s j ≤ r ∧ r < s (j + 1) := by
      intro r
      induction r with
      | zero => exact ⟨0, le_rfl, hs_lt 0⟩
      | succ r ih =>
          obtain ⟨j, hj1, hj2⟩ := ih
          by_cases hlt : r + 1 < s (j + 1)
          · exact ⟨j, by omega, hlt⟩
          · exact ⟨j + 1, by omega, Nat.lt_of_le_of_lt (by omega) (hs_lt (j + 1))⟩
    let blk : ℕ → ℕ := fun r ↦ (hblk_exists r).choose
    have hblk_spec : ∀ r : ℕ, s (blk r) ≤ r ∧ r < s (blk r + 1) := fun r ↦
      (hblk_exists r).choose_spec
    have hblk_eq_of : ∀ {r j : ℕ}, s j ≤ r → r < s (j + 1) → blk r = j := by
      intro r j hj1 hj2
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hle : s (blk r + 1) ≤ s j := hs_mono.monotone (Nat.succ_le_of_lt hlt)
        have hlt2 := (hblk_spec r).2; omega
      · have hle : s (j + 1) ≤ s (blk r) := hs_mono.monotone (Nat.succ_le_of_lt hgt)
        have hle2 := (hblk_spec r).1; omega
    let sub : ℕ → ℕ := fun r ↦ (pair (blk r)).1 + (r - s (blk r))
    have hsub_on_blk : ∀ j t : ℕ, t ≤ (pair j).2 - (pair j).1 →
        sub (s j + t) = (pair j).1 + t := by
      intro j t ht
      have hb : blk (s j + t) = j := hblk_eq_of (Nat.le_add_right _ _)
        (by change s j + t < s j + ((pair j).2 - (pair j).1) + 1; omega)
      dsimp [sub]; rw [hb, Nat.add_sub_cancel_left]
    have hsub_mono : StrictMono sub := strictMono_nat_of_lt_succ fun r ↦ by
      obtain ⟨hj1, hj2⟩ := hblk_spec r
      have hs_succ : s (blk r + 1) = s (blk r) + ((pair (blk r)).2 - (pair (blk r)).1) + 1 := rfl
      by_cases hlast : r + 1 < s (blk r + 1)
      · have hb1 : blk (r + 1) = blk r := hblk_eq_of (by omega) hlast
        dsimp [sub]; rw [hb1]; omega
      · have hr_eq : r = s (blk r) + ((pair (blk r)).2 - (pair (blk r)).1) := by omega
        have hb1 : blk (r + 1) = blk r + 1 :=
          hblk_eq_of (by omega) (Nat.lt_of_le_of_lt (by omega) (hs_lt (blk r + 1)))
        dsimp [sub]; rw [hb1]
        have hdisj := ((hpair_prop (blk r + 1)).2.2 (blk r) (Nat.lt_succ_self _)).1
        have hp_lt := (hpair_prop (blk r)).1
        omega
    let sub1 : ℕ → ℕ := fun r ↦ sub (r + 1)
    have hsub1_mono : StrictMono sub1 := fun a b hab ↦ hsub_mono (Nat.add_lt_add_right hab 1)
    have herg_sub := hmix sub1 hsub1_mono fun k ↦ by
      have h0 : 0 < sub (k + 1) :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) (hsub_mono (Nat.zero_lt_succ _))
      dsimp [sub1]; omega
    let gtilde : ℕ → ℂ → ℂ := fun k ↦ innerCompBlock g (sub k) (sub (k + 1))
    have hgtilde_inner : ∀ k, Complex.IsInnerFunction (gtilde k) := fun k ↦
      isInnerFunction_innerCompBlock hg (sub k) (sub (k + 1))
    have hgtilde_zero : ∀ k, gtilde k 0 = 0 := fun k ↦
      innerCompBlock_apply_zero hg0 (sub k) (sub (k + 1))
    have hgtilde_pos : ∀ k, 0 < (deriv (gtilde k) 0).re ∧ (deriv (gtilde k) 0).im = 0 := by
      intro k
      dsimp [gtilde]
      rw [deriv_innerCompBlock_zero hg hg0 (hsub_mono.monotone (Nat.le_succ k))]
      have hprod : ∏ j ∈ Finset.Ico (sub k) (sub (k + 1)), deriv (g j) 0 =
          ((∏ j ∈ Finset.Ico (sub k) (sub (k + 1)), (deriv (g j) 0).re : ℝ) : ℂ) := by
        have hc : ∏ j ∈ Finset.Ico (sub k) (sub (k + 1)), deriv (g j) 0 =
            ∏ j ∈ Finset.Ico (sub k) (sub (k + 1)), ((deriv (g j) 0).re : ℂ) :=
          Finset.prod_congr rfl fun j _ ↦ hd_eq_re j
        rw [hc]; push_cast; rfl
      rw [hprod, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨Finset.prod_pos fun j _ ↦ (hpos j).1, rfl⟩
    have hcomp_eq : ∀ k : ℕ, innerCompSeq gtilde k = innerCompBlock g (sub 0) (sub k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [innerCompSeq_succ, ih]
          exact innerCompBlock_comp_innerCompBlock g (hsub_mono.monotone (Nat.zero_le k))
            (hsub_mono.monotone (Nat.le_succ k))
    have herg_gtilde : IsErgodicSeq Complex.unitCircleMeasure (innerBoundarySeq gtilde) := by
      intro φ hφ
      have hmp0 := measurePreserving_innerBoundarySeq hg hg0 (sub 0)
      have herg_φ := herg_sub φ hφ
      have hsub_ae : ∀ k : ℕ,
          innerBoundarySeq g (sub (k + 1)) =ᵐ[Complex.unitCircleMeasure]
            innerBoundarySeq gtilde (k + 1) ∘ innerBoundarySeq g (sub 0) := by
        intro k
        have hfac : innerCompSeq g (sub (k + 1)) =
            innerCompSeq gtilde (k + 1) ∘ innerCompSeq g (sub 0) := by
          rw [hcomp_eq (k + 1)]
          exact (innerCompBlock_comp_innerCompSeq g (hsub_mono.monotone (Nat.zero_le (k + 1)))).symm
        rw [innerBoundarySeq_def, innerBoundarySeq_def, hfac]
        exact (isInnerFunction_innerCompSeq hg (sub 0)).ae_innerRadialMap_comp
          (isInnerFunction_innerCompSeq hgtilde_inner (k + 1)).isBoundedHolomorphicOn
      refine herg_φ.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have hae_sum :
          (fun ξ ↦ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
              φ (innerBoundarySeq g (sub1 (n - 1)) ξ) -
            ∫ η, φ η ∂Complex.unitCircleMeasure‖ ^ 2) =ᵐ[Complex.unitCircleMeasure]
          fun ξ ↦ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            φ (innerBoundarySeq gtilde n (innerBoundarySeq g (sub 0) ξ)) -
            ∫ η, φ η ∂Complex.unitCircleMeasure‖ ^ 2 := by
        have hall : ∀ᵐ ξ ∂Complex.unitCircleMeasure, ∀ n ∈ Finset.Icc 1 N,
            innerBoundarySeq g (sub1 (n - 1)) ξ =
              innerBoundarySeq gtilde n (innerBoundarySeq g (sub 0) ξ) := by
          refine (ae_ball_iff (Finset.countable_toSet _)).mpr fun n hn ↦ ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          have hidx : sub1 (k + 1 - 1) = sub (k + 1) := rfl
          rw [hidx]; exact hsub_ae k
        filter_upwards [hall] with ξ hξ
        congr 1; congr 1; congr 1; congr 1
        exact Finset.sum_congr rfl fun n hn ↦ by rw [hξ n hn]
      rw [integral_congr_ae hae_sum]
      have haesm_sq : AEStronglyMeasurable
          (fun η ↦ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, φ (innerBoundarySeq gtilde n η) -
            ∫ ζ, φ ζ ∂Complex.unitCircleMeasure‖ ^ 2) Complex.unitCircleMeasure := by
        have hmeas_sum : AEStronglyMeasurable
            (fun η ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, φ (innerBoundarySeq gtilde n η) -
              ∫ ζ, φ ζ ∂Complex.unitCircleMeasure) Complex.unitCircleMeasure := by
          refine (AEStronglyMeasurable.const_mul ?_ _).sub aestronglyMeasurable_const
          clear hae_sum
          induction (Finset.Icc 1 N) using Finset.induction_on with
          | empty => simpa using aestronglyMeasurable_const
          | @insert a S ha ih =>
              simp only [Finset.sum_insert ha]
              exact (hφ.comp_measurePreserving
                (measurePreserving_innerBoundarySeq
                  hgtilde_inner hgtilde_zero a)).aestronglyMeasurable.add ih
        exact (continuous_pow 2).comp_aestronglyMeasurable hmeas_sum.norm
      have hint_eq : ∫ η, φ η ∂Complex.unitCircleMeasure =
          ∫ η, φ η ∂Measure.map (innerBoundarySeq g (sub 0)) Complex.unitCircleMeasure := by
        rw [hmp0.map_eq]
      conv_lhs => simp only [hint_eq]
      conv_rhs => rw [← hmp0.map_eq]
      exact (integral_map hmp0.measurable.aemeasurable (hmp0.map_eq.symm ▸ haesm_sq)).symm
    have hcond := (isErgodicSeq_innerBoundarySeq_iff_of_deriv_pos
      hgtilde_inner hgtilde_zero hgtilde_pos).mp herg_gtilde (1 / 2) (by norm_num) (by norm_num)
    let seqN : ℕ → ℕ := fun k ↦ s (k + 1) + ((pair (k + 1)).2 - (pair (k + 1)).1)
    have hseqN_mono : StrictMono seqN := strictMono_nat_of_lt_succ fun k ↦ by
      have h1 : s (k + 1) < s (k + 2) := hs_lt (k + 1)
      have h2 := (hpair_prop (k + 2)).1
      have hdisj := ((hpair_prop (k + 2)).2.2 (k + 1) (Nat.lt_succ_self _)).1
      have h3 : s (k + 2) = s (k + 1) + ((pair (k + 1)).2 - (pair (k + 1)).1) + 1 := rfl
      change s (k + 1) + ((pair (k + 1)).2 - (pair (k + 1)).1) <
        s (k + 2) + ((pair (k + 2)).2 - (pair (k + 2)).1)
      omega
    have hlim0 := hcond.comp hseqN_mono.tendsto_atTop
    have hge_eps : ∀ k : ℕ,
        ε ≤ ∏ j ∈ Finset.Ico ⌊((seqN k : ℕ) : ℝ) * (1 - 1 / 2)⌋₊ (seqN k),
          (deriv (gtilde j) 0).re := by
      intro k
      have hgap := ((hpair_prop (k + 1)).2.2 k (Nat.lt_succ_self k)).2
      have hsk_le : s (k + 1) ≤ (pair k).2 + 1 := by
        have := hs_le_end k
        change s k + ((pair k).2 - (pair k).1) + 1 ≤ (pair k).2 + 1; omega
      let fl : ℕ := ⌊((seqN k : ℕ) : ℝ) * (1 - 1 / 2)⌋₊
      have hfl_ge : s (k + 1) ≤ fl := by
        refine Nat.le_floor ?_
        have h1 : (s (k + 1) : ℝ) ≤ ((pair (k + 1)).2 - (pair (k + 1)).1 : ℕ) := by
          exact_mod_cast (by omega : s (k + 1) ≤ (pair (k + 1)).2 - (pair (k + 1)).1)
        have h2 : ((seqN k : ℕ) : ℝ) =
            (s (k + 1) : ℝ) + ((pair (k + 1)).2 - (pair (k + 1)).1 : ℕ) := by
          dsimp [seqN]; push_cast; rfl
        linarith
      have hfl_le : fl ≤ seqN k :=
        Nat.floor_le_of_le (by have : (0 : ℝ) ≤ (seqN k : ℝ) := Nat.cast_nonneg _; linarith)
      have hIco : Finset.Ico (s (k + 1)) (seqN k) =
          Finset.Ico (s (k + 1)) fl ∪ Finset.Ico fl (seqN k) :=
        (Finset.Ico_union_Ico_eq_Ico hfl_ge hfl_le).symm
      have hp_left : ∏ j ∈ Finset.Ico (s (k + 1)) fl, (deriv (gtilde j) 0).re ≤ 1 :=
        prod_le_one_real _ (fun j _ ↦ (hgtilde_pos j).1.le) fun j _ ↦ by
          have hj_eq : deriv (gtilde j) 0 = ((deriv (gtilde j) 0).re : ℂ) :=
            Complex.ext rfl (hgtilde_pos j).2
          have hj_norm : ‖deriv (gtilde j) 0‖ = (deriv (gtilde j) 0).re := by
            conv_lhs => rw [hj_eq]
            exact Complex.norm_of_nonneg (hgtilde_pos j).1.le
          rw [← hj_norm]
          exact norm_deriv_zero_le_one_of_mapsTo_closedBall (hgtilde_inner j).differentiableOn
            (hgtilde_zero j) (fun w hw ↦ ((hgtilde_inner j).norm_lt_one hw).le)
      have hprod_ge : ∏ j ∈ Finset.Ico (s (k + 1)) (seqN k), (deriv (gtilde j) 0).re ≤
          ∏ j ∈ Finset.Ico fl (seqN k), (deriv (gtilde j) 0).re := by
        rw [hIco, Finset.prod_union (Finset.Ico_disjoint_Ico_consecutive _ fl (seqN k))]
        exact mul_le_of_le_one_left (Finset.prod_nonneg fun j _ ↦ (hgtilde_pos j).1.le) hp_left
      have hblk_prod : ∏ j ∈ Finset.Ico (s (k + 1)) (seqN k), (deriv (gtilde j) 0).re =
          ∏ i ∈ Finset.Ico (pair (k + 1)).1 (pair (k + 1)).2, (deriv (g i) 0).re := by
        have h1 : ∏ j ∈ Finset.Ico (s (k + 1)) (seqN k), ((deriv (gtilde j) 0).re : ℂ) =
            deriv (innerCompBlock gtilde (s (k + 1)) (seqN k)) 0 := by
          rw [deriv_innerCompBlock_zero hgtilde_inner hgtilde_zero (Nat.le_add_right _ _)]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          exact Complex.ext rfl (hgtilde_pos j).2.symm
        have hblk_id : innerCompBlock gtilde (s (k + 1)) (seqN k) =
            innerCompBlock g (pair (k + 1)).1 (pair (k + 1)).2 := by
          have hgen : ∀ t : ℕ, t ≤ (pair (k + 1)).2 - (pair (k + 1)).1 →
              innerCompBlock gtilde (s (k + 1)) (s (k + 1) + t) =
                innerCompBlock g (pair (k + 1)).1 ((pair (k + 1)).1 + t) := by
            intro t ht
            induction t with
            | zero => simp only [add_zero, innerCompBlock_self]
            | succ t ih =>
                have ht0 : t ≤ (pair (k + 1)).2 - (pair (k + 1)).1 := by omega
                have hgt : gtilde (s (k + 1) + t) = g ((pair (k + 1)).1 + t) := by
                  dsimp [gtilde]
                  rw [hsub_on_blk (k + 1) t ht0,
                    show s (k + 1) + t + 1 = s (k + 1) + (t + 1) by omega,
                    hsub_on_blk (k + 1) (t + 1) ht]
                  have h1 : (pair (k + 1)).1 + (t + 1) = ((pair (k + 1)).1 + t) + 1 := by omega
                  rw [h1, innerCompBlock_succ_self]
                rw [show s (k + 1) + (t + 1) = (s (k + 1) + t) + 1 by omega,
                  innerCompBlock_succ_right gtilde (Nat.le_add_right _ _), ih ht0, hgt,
                  show (pair (k + 1)).1 + (t + 1) = ((pair (k + 1)).1 + t) + 1 by omega,
                  innerCompBlock_succ_right g (Nat.le_add_right _ _)]
          have hres := hgen ((pair (k + 1)).2 - (pair (k + 1)).1) le_rfl
          have hsub_add : (pair (k + 1)).1 + ((pair (k + 1)).2 - (pair (k + 1)).1) =
              (pair (k + 1)).2 := Nat.add_sub_of_le (hpair_prop (k + 1)).1.le
          rw [hsub_add] at hres
          exact hres
        have h2 : ∏ i ∈ Finset.Ico (pair (k + 1)).1 (pair (k + 1)).2, ((deriv (g i) 0).re : ℂ) =
            deriv (innerCompBlock g (pair (k + 1)).1 (pair (k + 1)).2) 0 := by
          rw [deriv_innerCompBlock_zero hg hg0 (hpair_prop (k + 1)).1.le]
          exact Finset.prod_congr rfl fun i _ ↦ (hd_eq_re i).symm
        have heq_c : (∏ j ∈ Finset.Ico (s (k + 1)) (seqN k), ((deriv (gtilde j) 0).re : ℂ)) =
            ∏ i ∈ Finset.Ico (pair (k + 1)).1 (pair (k + 1)).2, ((deriv (g i) 0).re : ℂ) := by
          rw [h1, hblk_id, ← h2]
        rw [← Complex.ofReal_prod, ← Complex.ofReal_prod] at heq_c
        exact Complex.ofReal_inj.mp heq_c
      exact (hpair_prop (k + 1)).2.1.trans (hblk_prod.symm.trans_le hprod_ge)
    have hge_lim : ε ≤ 0 := ge_of_tendsto hlim0 (Eventually.of_forall hge_eps)
    linarith
  · intro hcond
    refine isMixingSeq_innerBoundarySeq_of_forall_tail_prod_lt hg hg0 fun ε hε ↦ ?_
    obtain ⟨M₀, hM₀⟩ := hcond ε hε
    exact ⟨M₀, fun N M hM hMN ↦ by simpa [hd_norm] using hM₀ N M hM hMN⟩

private lemma exp_neg_two_mul_le_of_half_le {x : ℝ} (hx_half : 1 / 2 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-2 * (1 - x)) ≤ x := by
  have hx_pos : 0 < x := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos hx_pos
  have h2 : -2 * (1 - x) ≤ 1 - x⁻¹ := by rw [← one_div]; field_simp [hx_pos.ne']; nlinarith
  exact (Real.exp_le_exp.mpr (h2.trans h1)).trans_eq (Real.exp_log hx_pos)

/-- **Theorem 1.3(iii) (`\label{thm:easieriff}`)**: if `{g_n}` is a non-contracting sequence of
inner functions fixing `0` with `g_n'(0) ≠ 0` for all `n`, then `{\hat{G}_n}` is ergodic on
`(∂𝔻, m)` if and only if `{G_n'(0) / |G_n'(0)|}_{n ≥ 1}` is equidistributed on `∂𝔻`. -/
theorem isErgodicSeq_innerBoundarySeq_iff_of_not_contracting {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0)
    (hg_deriv : ∀ n, deriv (g n) 0 ≠ 0) (hncont : ¬ IsContractingInnerSeq g) :
    IsErgodicSeq Complex.unitCircleMeasure (innerBoundarySeq g) ↔
      IsEquidistributedOnCircle
        (fun n : ℕ ↦ deriv (innerCompSeq g n) 0 / (‖deriv (innerCompSeq g n) 0‖ : ℂ)) := by
  let d : ℕ → ℂ := fun n ↦ deriv (innerCompSeq g n) 0
  let r : ℕ → ℝ := fun n ↦ ‖d n‖
  let u : ℕ → ℂ := fun n ↦ d n / (r n : ℂ)
  have hd_ne : ∀ n : ℕ, d n ≠ 0 := fun n ↦ by
    dsimp [d]; rw [deriv_innerCompSeq_zero hg hg0 n]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hg_deriv k
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ norm_pos_iff.mpr (hd_ne n)
  have hu_norm : ∀ n : ℕ, ‖u n‖ = 1 := fun n ↦ by
    dsimp [u, r]; rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hd_ne n))]
  have hd_split : ∀ n : ℕ, d n = (r n : ℂ) * u n := fun n ↦ by
    dsimp [u, r]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hr_pos n).ne')]
  have hr_le_one : ∀ n : ℕ, r n ≤ 1 := fun n ↦
    norm_deriv_zero_le_one_of_mapsTo_closedBall (isInnerFunction_innerCompSeq hg n).differentiableOn
      (innerCompSeq_apply_zero hg0 n)
      (fun w hw ↦ ((isInnerFunction_innerCompSeq hg n).norm_lt_one hw).le)
  have hr_anti : Antitone r := fun m n hmn ↦ by
    dsimp [r, d]; rw [← deriv_innerCompBlock_mul_deriv_innerCompSeq_zero hg hg0 hmn, norm_mul]
    have hb_le : ‖deriv (innerCompBlock g m n) 0‖ ≤ 1 :=
      norm_deriv_zero_le_one_of_mapsTo_closedBall
        (isInnerFunction_innerCompBlock hg m n).differentiableOn
        (innerCompBlock_apply_zero hg0 m n)
        (fun w hw ↦ ((isInnerFunction_innerCompBlock hg m n).norm_lt_one hw).le)
    calc ‖deriv (innerCompBlock g m n) 0‖ * ‖deriv (innerCompSeq g m) 0‖
        ≤ 1 * ‖deriv (innerCompSeq g m) 0‖ := mul_le_mul_of_nonneg_right hb_le (norm_nonneg _)
      _ = ‖deriv (innerCompSeq g m) 0‖ := one_mul _
  have hsum : Summable (fun n : ℕ ↦ 1 - ‖deriv (g n) 0‖) := by
    by_contra hnsum
    exact hncont ((isContractingInnerSeq_iff_not_summable_one_sub_norm_deriv hg hg0).mpr hnsum)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero (1 / 2) (by norm_num)
  let c₀ : ℝ := r M * Real.exp (-2 * ∑' j : ℕ, (1 - ‖deriv (g (j + M)) 0‖))
  have hc₀_pos : 0 < c₀ := mul_pos (hr_pos M) (Real.exp_pos _)
  have hc₀_le : ∀ n : ℕ, c₀ ≤ r n := by
    intro n
    have htsum_nn : 0 ≤ ∑' j : ℕ, (1 - ‖deriv (g (j + M)) 0‖) :=
      tsum_nonneg fun j ↦ sub_nonneg.mpr (norm_deriv_zero_le_one_of_mapsTo_closedBall
        (hg (j + M)).differentiableOn (hg0 (j + M))
        (fun w hw ↦ ((hg (j + M)).norm_lt_one hw).le))
    by_cases hmn : M ≤ n
    · have hblk_ge : Real.exp (-2 * ∑' j : ℕ, (1 - ‖deriv (g (j + M)) 0‖)) ≤
          ‖deriv (innerCompBlock g M n) 0‖ := by
        rw [deriv_innerCompBlock_zero hg hg0 hmn, norm_prod]
        have hsum_Ico : ∑ k ∈ Finset.Ico M n, (1 - ‖deriv (g k) 0‖) ≤
            ∑' j : ℕ, (1 - ‖deriv (g (j + M)) 0‖) := by
          have h1 := Finset.sum_Ico_add' (fun j ↦ 1 - ‖deriv (g j) 0‖) 0 (n - M) M
          rw [zero_add, Nat.sub_add_cancel hmn] at h1
          rw [← h1, Nat.Ico_zero_eq_range]
          exact ((summable_nat_add_iff M).mpr hsum).sum_le_tsum (Finset.range (n - M)) fun j _ ↦
            sub_nonneg.mpr (norm_deriv_zero_le_one_of_mapsTo_closedBall
              (hg (j + M)).differentiableOn (hg0 (j + M))
              (fun w hw ↦ ((hg (j + M)).norm_lt_one hw).le))
        calc Real.exp (-2 * ∑' j : ℕ, (1 - ‖deriv (g (j + M)) 0‖))
            ≤ Real.exp (-2 * ∑ k ∈ Finset.Ico M n, (1 - ‖deriv (g k) 0‖)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = ∏ k ∈ Finset.Ico M n, Real.exp (-2 * (1 - ‖deriv (g k) 0‖)) := by
              rw [Finset.mul_sum, Real.exp_sum]
          _ ≤ ∏ k ∈ Finset.Ico M n, ‖deriv (g k) 0‖ := by
              have hterm : ∀ k ∈ Finset.Ico M n,
                  Real.exp (-2 * (1 - ‖deriv (g k) 0‖)) ≤ ‖deriv (g k) 0‖ := by
                intro k hk
                have hk1 : ‖deriv (g k) 0‖ ≤ 1 := norm_deriv_zero_le_one_of_mapsTo_closedBall
                  (hg k).differentiableOn (hg0 k) (fun w hw ↦ ((hg k).norm_lt_one hw).le)
                have hdist := hM k (Finset.mem_Ico.mp hk).1
                rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hk1)] at hdist
                exact exp_neg_two_mul_le_of_half_le (by linarith) hk1
              generalize Finset.Ico M n = S at hterm ⊢
              induction S using Finset.induction_on with
              | empty => simp
              | @insert a S ha ih =>
                  rw [Finset.prod_insert ha, Finset.prod_insert ha]
                  exact mul_le_mul (hterm a (Finset.mem_insert_self a S))
                    (ih fun k hk ↦ hterm k (Finset.mem_insert_of_mem hk))
                    (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _) (norm_nonneg _)
      have hr_split : r n = r M * ‖deriv (innerCompBlock g M n) 0‖ := by
        dsimp [r, d]
        rw [← deriv_innerCompBlock_mul_deriv_innerCompSeq_zero hg hg0 hmn, norm_mul, mul_comm]
      rw [hr_split]; exact mul_le_mul_of_nonneg_left hblk_ge (hr_pos M).le
    · have hexp1 : Real.exp (-2 * ∑' j : ℕ, (1 - ‖deriv (g (j + M)) 0‖)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      calc c₀ ≤ r M * 1 := mul_le_mul_of_nonneg_left hexp1 (hr_pos M).le
        _ = r M := mul_one _
        _ ≤ r n := hr_anti (Nat.le_of_not_ge hmn)
  let c : ℝ := ⨅ n : ℕ, r n
  have hc_pos : 0 < c := hc₀_pos.trans_le (le_ciInf hc₀_le)
  have hr_tend : Tendsto r atTop (𝓝 c) :=
    tendsto_atTop_ciInf hr_anti ⟨0, by rintro _ ⟨n, rfl⟩; exact (hr_pos n).le⟩
  rw [isEquidistributedOnCircle_iff_tendsto_pow_avg (fun n _ ↦ hu_norm n)]
  constructor
  · intro herg ℓ hℓ
    have hnec := tendsto_block_deriv_avg_of_isErgodicSeq hg hg0 herg 0 hℓ
    simp only [zero_add, innerCompBlock_zero] at hnec
    have hrew : (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (d n) ^ ℓ) =
        fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (u n) ^ ℓ * ((r n : ℂ) ^ ℓ) := by
      ext N; congr 1; exact Finset.sum_congr rfl fun n _ ↦ by rw [hd_split n, mul_pow, mul_comm]
    rw [hrew] at hnec
    have hw_tend : Tendsto (fun n : ℕ ↦ (r n : ℂ) ^ ℓ) atTop (𝓝 ((c : ℂ) ^ ℓ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend).pow ℓ
    have hw0 : (c : ℂ) ^ ℓ ≠ 0 := pow_ne_zero ℓ (Complex.ofReal_ne_zero.mpr hc_pos.ne')
    rw [show (0 : ℂ) = (c : ℂ) ^ ℓ * 0 by ring] at hnec
    exact (tendsto_cesaro_iff_of_tendsto_mul (M := 1)
      (fun n ↦ by simp [hu_norm n]) hw0 hw_tend 0).mp hnec
  · intro heq
    refine isErgodicSeq_innerBoundarySeq_of_tendsto_block_avg hg hg0 fun ℓ hℓ ↦ ?_
    have hconj_eq : Tendsto (fun N : ℕ ↦
        (N : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N, (star (u m)) ^ ℓ) atTop (𝓝 0) := by
      have hs := (Complex.conjCLE : ℂ →L[ℝ] ℂ).continuous.continuousAt.tendsto.comp (heq ℓ hℓ)
      simp only [Function.comp_def, map_zero] at hs
      refine hs.congr fun N ↦ ?_
      change star ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (u n) ^ ℓ) = _
      rw [star_mul', star_inv₀, star_natCast, star_sum]
      exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ star_pow (u m) ℓ)
    have hw_tend : Tendsto (fun m : ℕ ↦ ((r m : ℂ)⁻¹) ^ ℓ) atTop (𝓝 (((c : ℂ)⁻¹) ^ ℓ)) :=
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend).inv₀
        (Complex.ofReal_ne_zero.mpr hc_pos.ne')).pow ℓ
    have hces := tendsto_cesaro_mul_of_tendsto (M := 1)
      (fun m ↦ by simp [hu_norm m]) hw_tend hconj_eq
    rw [mul_zero] at hces
    have hterm_tend : Tendsto (fun N : ℕ ↦
        (N : ℂ)⁻¹ * ((star (u N)) ^ ℓ * ((r N : ℂ)⁻¹) ^ ℓ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using tendsto_one_div_atTop_nhds_zero_nat.mul_const ((c⁻¹) ^ ℓ))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun N ↦ ?_)
      have hcr : c ≤ r N := ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact (hr_pos k).le⟩ N
      rw [norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_pow, norm_star, hu_norm N,
        one_pow, one_mul, norm_pow, norm_inv, Complex.norm_of_nonneg (hr_pos N).le, ← inv_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (inv_anti₀ hc_pos hcr) ℓ) (by positivity)
    have hsub_sum : Tendsto (fun N : ℕ ↦
        (N : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 (N - 1), (star (u m)) ^ ℓ * ((r m : ℂ)⁻¹) ^ ℓ)
        atTop (𝓝 0) := by
      have hdiff := hces.sub hterm_tend; rw [sub_zero] at hdiff
      refine hdiff.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N ∉ Finset.Icc 1 (N - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hnot]; ring
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_zero_iff_norm_tendsto_zero.mp hsub_sum)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hfactor : ∑ m ∈ Finset.Icc 1 (N - 1), (deriv (innerCompBlock g m N) 0) ^ ℓ =
        (d N) ^ ℓ * ∑ m ∈ Finset.Icc 1 (N - 1), (star (u m)) ^ ℓ * ((r m : ℂ)⁻¹) ^ ℓ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmN : m ≤ N := by have := (Finset.mem_Icc.mp hm).2; omega
      have hblk_eq : deriv (innerCompBlock g m N) 0 = d N * (star (u m) * (r m : ℂ)⁻¹) := by
        have hmul := deriv_innerCompBlock_mul_deriv_innerCompSeq_zero hg hg0 hmN
        change deriv (innerCompBlock g m N) 0 * d m = d N at hmul
        have hum_ne : u m ≠ 0 := fun h0 ↦ by
          have h1 := hu_norm m; rw [h0, norm_zero] at h1; exact zero_ne_one h1
        have hum_inv : (u m)⁻¹ = star (u m) := by
          rw [← mul_left_inj' hum_ne, inv_mul_cancel₀ hum_ne, mul_comm, star_def,
            Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm m, one_pow, Complex.ofReal_one]
        calc deriv (innerCompBlock g m N) 0
            = (deriv (innerCompBlock g m N) 0 * d m) * (d m)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ (hd_ne m), mul_one]
          _ = d N * (star (u m) * (r m : ℂ)⁻¹) := by
                rw [hmul, hd_split m, mul_inv, hum_inv]; ring
      rw [hblk_eq, mul_pow, mul_pow]
    rw [hfactor, norm_mul, norm_mul, norm_pow]
    have hdN_pow : ‖d N‖ ^ ℓ ≤ 1 := pow_le_one₀ (norm_nonneg _) (hr_le_one N)
    calc ‖(N : ℂ)⁻¹‖ *
          (‖d N‖ ^ ℓ * ‖∑ m ∈ Finset.Icc 1 (N - 1), (star (u m)) ^ ℓ * ((r m : ℂ)⁻¹) ^ ℓ‖)
        ≤ ‖(N : ℂ)⁻¹‖ *
            (1 * ‖∑ m ∈ Finset.Icc 1 (N - 1), (star (u m)) ^ ℓ * ((r m : ℂ)⁻¹) ^ ℓ‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdN_pow (norm_nonneg _)) (norm_nonneg _)
      _ = ‖(N : ℂ)⁻¹ *
            ∑ m ∈ Finset.Icc 1 (N - 1), (star (u m)) ^ ℓ * ((r m : ℂ)⁻¹) ^ ℓ‖ := by
          rw [one_mul, norm_mul]

end SpecificScenarios

end Papers.arxiv_2405_06411
