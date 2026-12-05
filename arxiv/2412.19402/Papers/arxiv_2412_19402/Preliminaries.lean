module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiong Hu, Xuebing Hao, Baode Li, "Endpoint
   estimates of discrete fractional operators on discrete weighted Lebesgue spaces",
   arXiv:2412.19402, https://arxiv.org/abs/2412.19402. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteHarmonic.FractionalBoundedness
public import PaperLib.Analysis.DiscreteHarmonic.FractionalOperators
public import PaperLib.Analysis.DiscreteHarmonic.Muckenhoupt
public import PaperLib.Analysis.DiscreteHarmonic.ReverseHolder
public import PaperLib.Analysis.DiscreteHarmonic.RieszBoundedness
public import PaperLib.Analysis.DiscreteHarmonic.SymmCube
public import PaperLib.Analysis.DiscreteHarmonic.TwoWeightMuckenhoupt

/-!
# Preliminaries and Background Results (`arXiv:2412.19402`, Sections 1–2)

This module formalizes the foundational definitions and background propositions from Sections 1
and 2 (plus Definition 3.1) of Xiong Hu, Xuebing Hao, and Baode Li, *Endpoint estimates of
discrete fractional operators on discrete weighted Lebesgue spaces* (`arXiv:2412.19402`), on
canonical `MeasureTheory` carriers from `PaperLib/Analysis/DiscreteHarmonic/`:

- **Definition 1.1** (`definition_1_1_discreteFractionalMaximal`): centered discrete fractional
  maximal operator $M_\alpha x(m) = \sup_{N \in \mathbb{N}} |S_{m,N}|^{\alpha - 1}
  \sum_{k \in S_{m,N}} |x(k)|$.
- **Definition 1.2** (`definition_1_2_discreteRieszPotential`): discrete Riesz potential
  $I_\alpha x(k) = \sum_{i \in \mathbb{Z} \setminus \{k\}} x(i) |k - i|^{\alpha - 1}$.
- **Theorem 1.3** (`theorem_1_3_discreteFractionalMaximal_strong_iff`): characterization of
  $M_\alpha : \ell^p_{\omega^p}(\mathbb{Z}) \to \ell^q_{\omega^q}(\mathbb{Z})$ by
  $\omega \in \mathcal{A}(p, q)(\mathbb{Z})$ ($1 < p < 1/\alpha$, $1/q = 1/p - \alpha$).
- **Theorem 1.4** (`theorem_1_4_i_discreteRieszPotential_strong`,
  `theorem_1_4_ii_discreteRieszPotential_strong_converse`): sufficiency of
  $\omega \in \mathcal{A}(p, q)(\mathbb{Z})$ for $I_\alpha : \ell^p_{\omega^p}(\mathbb{Z}) \to
  \ell^q_{\omega^q}(\mathbb{Z})$, and necessity when $\omega$ is monotone on $\mathbb{Z}$
  (incorporating the authors' corrected proof from Section 4).
- **Definitions 2.1, 2.2, 2.4, 3.1**: discrete Muckenhoupt classes $\mathcal{A}_1$,
  $\mathcal{A}_p$, $\mathcal{A}_\infty$, two-weight classes $\mathcal{A}(p, q)$,
  $\mathcal{A}(1, q)$, $\mathcal{A}(p, \infty)$, discrete weighted weak Lebesgue spaces
  $\ell^{p, \mathrm{weak}}_\omega(\mathbb{Z})$, and the noncentral discrete fractional
  maximal operator $\overline{M}_\alpha$.
- **Proposition 2.3(i)–(v)** (`proposition_2_3_i` through `proposition_2_3_v`): power-weight
  identifications, discrete reverse Hölder inequality, open-endedness of $\mathcal{A}(p, q)$,
  and endpoint interpolation stability for $\mathcal{A}(1, q_0)$ and $\mathcal{A}(p_0, \infty)$.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2412_19402

public section

/-! ### Section 1: Operators and Strong-Type Theorems -/

/-- **Definition 1.1** (`main.tex:104-109`): for $0 \le \alpha < 1$, the centered
discrete fractional maximal operator $M_\alpha$ coincides with
`discreteIntFractionalMaximal α`. -/
theorem definition_1_1_discreteFractionalMaximal (α : ℝ) (x : ℤ → ℝ) (m : ℤ) :
    discreteIntFractionalMaximalENorm α x m =
      ⨆ N : ℕ, ENNReal.ofReal
        ((∑ k ∈ discreteSymmInterval m N, |x k|) /
          ((discreteSymmInterval m N).card : ℝ) ^ (1 - α)) :=
  discreteIntFractionalMaximalENorm_def α x m

/-- **Definition 1.2** (`main.tex:111-116`): for $0 < \alpha < 1$, the discrete
Riesz potential $I_\alpha$ coincides with `discreteIntRieszPotential α`. -/
theorem definition_1_2_discreteRieszPotential (α : ℝ) (x : ℤ → ℝ) (k : ℤ) :
    discreteIntRieszPotential α x k =
      ∑' i : ℤ, if i = k then (0 : ℝ) else x i / ((k - i).natAbs : ℝ) ^ (1 - α) :=
  discreteIntRieszPotential_def α x k

/-- Lower bound for `discreteIntFractionalMaximal` on a symmetric interval $S_{m, N}$ for every
point $k \in S_{m, N}$, using $S_{m, N} \subseteq S_{k, 2N}$. -/
lemma sum_abs_div_rpow_le_two_rpow_mul_discreteFractionalMaximal
    {α : ℝ} (hα1 : α ≤ 1) {x : ℤ → ℝ} (hx : Summable (fun j ↦ |x j|))
    {m k : ℤ} {N : ℕ} (hk : k ∈ discreteSymmInterval m N) :
    (∑ i ∈ discreteSymmInterval m N, |x i|) /
        ((discreteSymmInterval m N).card : ℝ) ^ (1 - α) ≤
      (2 : ℝ) ^ (1 - α) * discreteIntFractionalMaximal α x k := by
  have hfin := discreteIntFractionalMaximalENorm_lt_top_of_summable hα1 hx k
  have hfin_nc : noncentralDiscreteIntFractionalMaximalENorm α x k < ⊤ :=
    lt_of_le_of_lt (noncentralDiscreteIntFractionalMaximalENorm_le_two_rpow_mul hα1 x k)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  have hsup : ENNReal.ofReal
      ((∑ i ∈ discreteSymmInterval m N, |x i|) /
        ((discreteSymmInterval m N).card : ℝ) ^ (1 - α)) ≤
      noncentralDiscreteIntFractionalMaximalENorm α x k := by
    rw [noncentralDiscreteIntFractionalMaximalENorm_def]
    exact le_iSup₂_of_le (discreteSymmInterval m N)
      (isDiscreteInterval_discreteSymmInterval m N) (le_iSup_of_le hk le_rfl)
  have hnonneg : 0 ≤ (∑ i ∈ discreteSymmInterval m N, |x i|) /
      ((discreteSymmInterval m N).card : ℝ) ^ (1 - α) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hle_nc : (∑ i ∈ discreteSymmInterval m N, |x i|) /
      ((discreteSymmInterval m N).card : ℝ) ^ (1 - α) ≤
      noncentralDiscreteIntFractionalMaximal α x k := by
    rw [noncentralDiscreteIntFractionalMaximal_def]
    have htr := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin_nc.ne).mpr hsup
    rwa [ENNReal.toReal_ofReal hnonneg] at htr
  exact hle_nc.trans ((discreteIntFractionalMaximal_comparable hα1 hx k).2)

/-- **Theorem 1.3** (`main.tex:120-125`): for $0 < \alpha < 1$,
$1 < p < 1/\alpha$, and $1/q = 1/p - \alpha$, $M_\alpha$ is bounded from
$\ell^p_{\omega^p}(\mathbb{Z})$ to $\ell^q_{\omega^q}(\mathbb{Z})$ if and only if
$\omega \in \mathcal{A}(p, q)(\mathbb{Z})$. -/
theorem theorem_1_3_discreteFractionalMaximal_strong_iff
    {α p q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp1 : 1 < p) (hpα : p < 1 / α)
    (hq : 1 / q = 1 / p - α) {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) :
    IsDiscreteApq p q ω ↔
      ∃ C > 0, ∀ x : ℤ → ℝ,
        Summable (fun k ↦ |x k| ^ p * (ω k) ^ p) →
        (∀ m : ℤ, discreteIntFractionalMaximalENorm α x m < ⊤) ∧
        Summable (fun k ↦ |discreteIntFractionalMaximal α x k| ^ q * (ω k) ^ q) ∧
          (∑' k : ℤ, |discreteIntFractionalMaximal α x k| ^ q * (ω k) ^ q) ^ (1 / q) ≤
            C * (∑' k : ℤ, |x k| ^ p * (ω k) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp' : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp1)
  have hq_pos : 0 < q := by
    have hdiff : 0 < 1 / p - α := by
      have : α < 1 / p := (lt_div_iff₀ hp0).mpr (by rwa [lt_div_iff₀ hα0, mul_comm] at hpα)
      linarith
    exact one_div_pos.mp (hq ▸ hdiff)
  have hq1 : 1 < q := by
    have hdiff : 1 / q < 1 := by
      have : 1 / p < 1 := (div_lt_one hp0).mpr hp1
      linarith
    simpa only [one_div_one_div] using one_lt_one_div (one_div_pos.mpr hq_pos) hdiff
  constructor
  · intro hA
    obtain ⟨C, hC0, hC⟩ := discreteIntFractionalMaximal_real_strong_pq hα0 hp1 hpα hq hω hA
    refine ⟨C, hC0, fun x hx ↦ ?_⟩
    obtain ⟨hfin, hsummM, hnorm⟩ := hC x hx
    have habs_eq : (fun k ↦ |discreteIntFractionalMaximal α x k| ^ q * (ω k) ^ q) =
        (fun k ↦ (discreteIntFractionalMaximal α x k) ^ q * (ω k) ^ q) := by
      ext k; rw [abs_of_nonneg (discreteIntFractionalMaximal_nonneg α x k)]
    rw [habs_eq]
    exact ⟨hfin, hsummM, hnorm⟩
  · rintro ⟨C, hC0, hbound⟩
    rw [isDiscreteApq_iff_symmInterval hp1 hq1 hω]
    refine ⟨(2 : ℝ) ^ (1 - α) * C, mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hC0,
      fun m N ↦ ?_⟩
    let S : Finset ℤ := discreteSymmInterval m N
    let x : ℤ → ℝ := fun i ↦ if i ∈ S then (ω i) ^ (-(p / (p - 1))) else 0
    have hx_nonneg : ∀ i, 0 ≤ x i := fun i ↦ by
      dsimp [x]; split_ifs
      · exact Real.rpow_nonneg (hω.nonneg i) _
      · exact le_rfl
    have hx_supp : ∀ i, i ∉ S → x i = 0 := fun i hi ↦ by dsimp [x]; simp [hi]
    have hx_summ_abs : Summable (fun i ↦ |x i|) :=
      summable_of_ne_finset_zero (s := S) fun i hi ↦ by simp [hx_supp i hi]
    have hx_lp_summ : Summable (fun i ↦ |x i| ^ p * (ω i) ^ p) :=
      summable_of_ne_finset_zero (s := S) fun i hi ↦ by
        simp [hx_supp i hi, Real.zero_rpow hp0.ne']
    obtain ⟨_, hsummM, hnorm⟩ := hbound x hx_lp_summ
    let A : ℝ := ∑ i ∈ S, (ω i) ^ (-(p / (p - 1)))
    let B : ℝ := ∑ k ∈ S, (ω k) ^ q
    have hA_pos : 0 < A := Finset.sum_pos
      (fun i _ ↦ Real.rpow_pos_of_pos (hω.pos i) _) (discreteSymmInterval_nonempty m N)
    have hB_pos : 0 < B := Finset.sum_pos
      (fun k _ ↦ Real.rpow_pos_of_pos (hω.pos k) _) (discreteSymmInterval_nonempty m N)
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) :=
      Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
    have hx_tsum : ∑' i : ℤ, |x i| ^ p * (ω i) ^ p = A := by
      rw [tsum_eq_sum (s := S) fun i hi ↦ by simp [hx_supp i hi, Real.zero_rpow hp0.ne']]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      dsimp [x]; rw [ite_eq_left hi, abs_of_nonneg (Real.rpow_nonneg (hω.nonneg i) _),
        ← Real.rpow_mul (hω.nonneg i), ← Real.rpow_add (hω.pos i)]
      congr 1; field_simp [(sub_pos.mpr hp1).ne']; ring
    have hM_pt : ∀ k ∈ S,
        ((2 : ℝ) ^ (-(1 - α)) * (A / (S.card : ℝ) ^ (1 - α))) ^ q * (ω k) ^ q ≤
          |discreteIntFractionalMaximal α x k| ^ q * (ω k) ^ q := by
      intro k hk
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hω.nonneg k) _)
      refine Real.rpow_le_rpow (by positivity) ?_ hq_pos.le
      rw [abs_of_nonneg (discreteIntFractionalMaximal_nonneg α x k)]
      have h1 := sum_abs_div_rpow_le_two_rpow_mul_discreteFractionalMaximal
        hα1.le hx_summ_abs hk
      have hsum_eq : ∑ i ∈ S, |x i| = A := Finset.sum_congr rfl fun i hi ↦ by
        dsimp [x]; rw [ite_eq_left hi, abs_of_nonneg (Real.rpow_nonneg (hω.nonneg i) _)]
      rw [hsum_eq] at h1
      calc (2 : ℝ) ^ (-(1 - α)) * (A / (S.card : ℝ) ^ (1 - α))
          = (2 : ℝ) ^ (-(1 - α)) * ((A / (S.card : ℝ) ^ (1 - α))) := rfl
        _ ≤ (2 : ℝ) ^ (-(1 - α)) * ((2 : ℝ) ^ (1 - α) * discreteIntFractionalMaximal α x k) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg zero_le_two _)
        _ = discreteIntFractionalMaximal α x k := by
            rw [← mul_assoc, ← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero, one_mul]
    have hLHS : (2 : ℝ) ^ (-(1 - α)) * (A / (S.card : ℝ) ^ (1 - α)) * B ^ (1 / q) ≤
        C * A ^ (1 / p) := by
      have hsum_le : ((2 : ℝ) ^ (-(1 - α)) * (A / (S.card : ℝ) ^ (1 - α))) ^ q * B ≤
          ∑' k : ℤ, |discreteIntFractionalMaximal α x k| ^ q * (ω k) ^ q := by
        calc ((2 : ℝ) ^ (-(1 - α)) * (A / (S.card : ℝ) ^ (1 - α))) ^ q * B
            = ∑ k ∈ S, ((2 : ℝ) ^ (-(1 - α)) * (A / (S.card : ℝ) ^ (1 - α))) ^ q * (ω k) ^ q := by
              rw [Finset.mul_sum]
          _ ≤ ∑ k ∈ S, |discreteIntFractionalMaximal α x k| ^ q * (ω k) ^ q :=
              Finset.sum_le_sum hM_pt
          _ ≤ ∑' k : ℤ, |discreteIntFractionalMaximal α x k| ^ q * (ω k) ^ q :=
              hsummM.sum_le_tsum S fun k _ ↦
                mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hω.nonneg k) _)
      have hpow := Real.rpow_le_rpow (by positivity) hsum_le (one_div_nonneg.mpr hq_pos.le)
      rw [Real.mul_rpow (by positivity) hB_pos.le, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hpow
      exact hpow.trans (hnorm.trans_eq (by rw [hx_tsum]))
    have hexp_split : A / (S.card : ℝ) ^ (1 - α) * B ^ (1 / q) =
        ((B / (S.card : ℝ)) ^ (1 / q) * (A / (S.card : ℝ)) ^ (1 / (p / (p - 1)))) *
          A ^ (1 / p) := by
      have hp_conj : 1 / (p / (p - 1)) + 1 / p = 1 := by
        field_simp [hp0.ne', (sub_pos.mpr hp1).ne']; ring
      have hcard_exp : (S.card : ℝ) ^ (-(1 - α)) =
          (S.card : ℝ) ^ (-(1 / q)) * (S.card : ℝ) ^ (-(1 / (p / (p - 1)))) := by
        rw [← Real.rpow_add hcard_pos]
        congr 1
        have : 1 / (p / (p - 1)) = 1 - 1 / p := by
          field_simp [hp0.ne', (sub_pos.mpr hp1).ne']
        linarith
      calc A / (S.card : ℝ) ^ (1 - α) * B ^ (1 / q)
          = (A ^ (1 / (p / (p - 1))) * A ^ (1 / p)) *
              ((S.card : ℝ) ^ (-(1 / q)) * (S.card : ℝ) ^ (-(1 / (p / (p - 1))))) *
              B ^ (1 / q) := by
            rw [← Real.rpow_add hA_pos, hp_conj, Real.rpow_one, ← hcard_exp,
              div_eq_mul_inv, Real.rpow_neg hcard_pos.le]
        _ = (B ^ (1 / q) * (S.card : ℝ) ^ (-(1 / q))) *
              (A ^ (1 / (p / (p - 1))) * (S.card : ℝ) ^ (-(1 / (p / (p - 1))))) *
              A ^ (1 / p) := by ring
        _ = ((B / (S.card : ℝ)) ^ (1 / q) * (A / (S.card : ℝ)) ^ (1 / (p / (p - 1)))) *
              A ^ (1 / p) := by
            rw [Real.div_rpow hB_pos.le hcard_pos.le, Real.div_rpow hA_pos.le hcard_pos.le,
              Real.rpow_neg hcard_pos.le, Real.rpow_neg hcard_pos.le]
            simp only [div_eq_mul_inv]
    rw [mul_assoc, hexp_split, ← mul_assoc] at hLHS
    have hdiv := le_of_mul_le_mul_right hLHS (Real.rpow_pos_of_pos hA_pos _)
    have hmul2 := mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg zero_le_two (1 - α))
    rwa [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul] at hmul2

/-- **Theorem 1.4(i)** (`main.tex:127-130`): if $\omega \in \mathcal{A}(p, q)$,
then $I_\alpha$ is bounded from $\ell^p_{\omega^p}(\mathbb{Z})$ to
$\ell^q_{\omega^q}(\mathbb{Z})$. -/
theorem theorem_1_4_i_discreteRieszPotential_strong
    {α p q : ℝ} (hα0 : 0 < α) (hp1 : 1 < p) (hpα : p < 1 / α)
    (hq : 1 / q = 1 / p - α) {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω)
    (hA : IsDiscreteApq p q ω) :
    ∃ C > 0, ∀ x : ℤ → ℝ,
      MemDiscreteWeightedLp p (fun k ↦ (ω k) ^ p) x →
      (∀ k : ℤ, Summable
          (fun i : ℤ ↦
            if i = k then (0 : ℝ) else x i / ((k - i).natAbs : ℝ) ^ (1 - α))) ∧
        MemDiscreteWeightedLp q (fun k ↦ (ω k) ^ q) (discreteIntRieszPotential α x) ∧
        discreteWeightedLpNorm q (fun k ↦ (ω k) ^ q) (discreteIntRieszPotential α x) ≤
          C * discreteWeightedLpNorm p (fun k ↦ (ω k) ^ p) x :=
  discreteIntRieszPotential_real_strong_pq hα0 hp1 hpα hq hω hA

/-- **Theorem 1.4(ii)** (`main.tex:131`): if $\omega$ is a discrete weight that is
monotonic on $\mathbb{Z}$ and $I_\alpha$ is bounded from $\ell^p_{\omega^p}(\mathbb{Z})$ to
$\ell^q_{\omega^q}(\mathbb{Z})$, then $\omega \in \mathcal{A}(p, q)(\mathbb{Z})$. -/
theorem theorem_1_4_ii_discreteRieszPotential_strong_converse
    {α p q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp1 : 1 < p) (hpα : p < 1 / α)
    (hq : 1 / q = 1 / p - α) {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω)
    (hmono : Monotone ω ∨ Antitone ω)
    {C : ℝ} (hC0 : 0 < C)
    (hbound : ∀ x : ℤ → ℝ,
      Summable (fun k ↦ |x k| ^ p * (ω k) ^ p) →
      Summable (fun k ↦ |discreteIntRieszPotential α x k| ^ q * (ω k) ^ q) ∧
        (∑' k : ℤ, |discreteIntRieszPotential α x k| ^ q * (ω k) ^ q) ^ (1 / q) ≤
          C * (∑' k : ℤ, |x k| ^ p * (ω k) ^ p) ^ (1 / p)) :
    IsDiscreteApq p q ω := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp' : 0 < p / (p - 1) := div_pos hp0 (sub_pos.mpr hp1)
  have hq_pos : 0 < q := by
    have : α < 1 / p := (lt_div_iff₀ hp0).mpr (by rwa [lt_div_iff₀ hα0, mul_comm] at hpα)
    exact one_div_pos.mp (hq ▸ sub_pos.mpr this)
  have hq1 : 1 < q := by
    have hdiff : 1 / q < 1 := by
      have : 1 / p < 1 := (div_lt_one hp0).mpr hp1
      linarith
    simpa only [one_div_one_div] using one_lt_one_div (one_div_pos.mpr hq_pos) hdiff
  rw [isDiscreteApq_iff_symmInterval hp1 hq1 hω]
  refine ⟨max 1 (8 * C), zero_lt_one.trans_le (le_max_left _ _), fun m N ↦ ?_⟩
  let S : Finset ℤ := discreteSymmInterval m N
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) :=
    Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [discreteSymmInterval_zero, Finset.sum_singleton, Finset.card_singleton,
      Nat.cast_one, div_one]
    rw [← Real.rpow_mul (hω.nonneg m), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
      ← Real.rpow_mul (hω.nonneg m), neg_mul, mul_one_div_cancel hp'.ne', Real.rpow_neg_one,
      mul_inv_cancel₀ (hω.pos m).ne']
    exact le_max_left 1 (8 * C)
  · -- For `N ≥ 1`, evaluate `I_α(ω^{-p'} 1_S)` on the dominant half of `S`
    let x : ℤ → ℝ := fun i ↦ if i ∈ S then (ω i) ^ (-(p / (p - 1))) else 0
    have hx_supp : ∀ i, i ∉ S → x i = 0 := fun i hi ↦ by dsimp [x]; simp [hi]
    have hx_lp_summ : Summable (fun i ↦ |x i| ^ p * (ω i) ^ p) :=
      summable_of_ne_finset_zero (s := S) fun i hi ↦ by
        simp [hx_supp i hi, Real.zero_rpow hp0.ne']
    obtain ⟨hsummI, hnorm⟩ := hbound x hx_lp_summ
    let A : ℝ := ∑ i ∈ S, (ω i) ^ (-(p / (p - 1)))
    let B : ℝ := ∑ k ∈ S, (ω k) ^ q
    have hA_pos : 0 < A := Finset.sum_pos
      (fun i _ ↦ Real.rpow_pos_of_pos (hω.pos i) _) (discreteSymmInterval_nonempty m N)
    have hB_pos : 0 < B := Finset.sum_pos
      (fun k _ ↦ Real.rpow_pos_of_pos (hω.pos k) _) (discreteSymmInterval_nonempty m N)
    have hx_tsum : ∑' i : ℤ, |x i| ^ p * (ω i) ^ p = A := by
      rw [tsum_eq_sum (s := S) fun i hi ↦ by simp [hx_supp i hi, Real.zero_rpow hp0.ne']]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      dsimp [x]; rw [ite_eq_left hi, abs_of_nonneg (Real.rpow_nonneg (hω.nonneg i) _),
        ← Real.rpow_mul (hω.nonneg i), ← Real.rpow_add (hω.pos i)]
      congr 1; field_simp [(sub_pos.mpr hp1).ne']; ring
    -- Split `S` into left half `S_L = Icc (m - N) m` and right half `S_R = Icc m (m + N)`
    have hhalf : ∃ H : Finset ℤ, H ⊆ S ∧
        B / 2 ≤ ∑ k ∈ H, (ω k) ^ q ∧
        ∀ k ∈ H, A / (4 * (S.card : ℝ) ^ (1 - α)) ≤ discreteIntRieszPotential α x k := by
      rcases hmono with hmon | hant
      · -- `ω` nondecreasing ⇒ `ω^q` larger on right half, `ω^{-p'}` larger on left half
        refine ⟨Finset.Icc m (m + (N : ℤ)), fun k hk ↦ ?_, ?_, fun k hk ↦ ?_⟩
        · rw [Finset.mem_Icc] at hk; rw [mem_discreteSymmInterval]; omega
        · have hsplit : S = Finset.Icc (m - (N : ℤ)) (m - 1) ∪ Finset.Icc m (m + (N : ℤ)) := by
            ext z; simp only [S, mem_discreteSymmInterval, Finset.mem_union, Finset.mem_Icc]; omega
          have hdisj : Disjoint (Finset.Icc (m - (N : ℤ)) (m - 1)) (Finset.Icc m (m + (N : ℤ))) :=
            Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
              rw [Finset.mem_Icc] at hz1 hz2; omega
          have hB_eq : B = (∑ k ∈ Finset.Icc (m - (N : ℤ)) (m - 1), (ω k) ^ q) +
              (∑ k ∈ Finset.Icc m (m + (N : ℤ)), (ω k) ^ q) := by
            dsimp [B]; rw [hsplit, Finset.sum_union hdisj]
          have hcomp : ∑ k ∈ Finset.Icc (m - (N : ℤ)) (m - 1), (ω k) ^ q ≤
              ∑ k ∈ Finset.Icc m (m + (N : ℤ)), (ω k) ^ q := by
            have hsub : ∑ k ∈ Finset.Icc (m - (N : ℤ)) (m - 1), (ω k) ^ q ≤
                ∑ k ∈ Finset.Icc (m + 1) (m + (N : ℤ)), (ω k) ^ q := by
              have himg : Finset.Icc (m + 1) (m + (N : ℤ)) =
                  (Finset.Icc (m - (N : ℤ)) (m - 1)).map
                    ⟨fun z ↦ z + ((N : ℤ) + 1), add_left_injective _⟩ := by
                ext z; simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
                constructor
                · intro hz; refine ⟨z - ((N : ℤ) + 1), by omega, by omega⟩
                · rintro ⟨w, hw, rfl⟩; omega
              rw [himg, Finset.sum_map]
              refine Finset.sum_le_sum fun z _ ↦ ?_
              dsimp only [Function.Embedding.coeFn_mk]
              exact Real.rpow_le_rpow (hω.nonneg z) (hmon (by omega)) hq_pos.le
            exact hsub.trans (Finset.sum_le_sum_of_subset_of_nonneg
              (fun z hz ↦ by rw [Finset.mem_Icc] at hz ⊢; omega)
              fun _ _ _ ↦ Real.rpow_nonneg (hω.nonneg _) _)
          linarith
        · rw [Finset.mem_Icc] at hk
          let Lset : Finset ℤ := Finset.Icc (m - (N : ℤ)) (m - 1)
          have hL_sub : Lset ⊆ S.erase k := fun i hi ↦ by
            rw [Finset.mem_Icc] at hi
            rw [Finset.mem_erase, mem_discreteSymmInterval]; omega
          have hL_sum : A / 4 ≤ ∑ i ∈ Lset, (ω i) ^ (-(p / (p - 1))) := by
            have hsplit : S = Lset ∪ (Finset.Icc m (m + (N : ℤ))) := by
              ext z; simp only [S, Lset, mem_discreteSymmInterval, Finset.mem_union,
                Finset.mem_Icc]; omega
            have hdisj : Disjoint Lset (Finset.Icc m (m + (N : ℤ))) :=
              Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
                simp only [Lset, Finset.mem_Icc] at hz1 hz2; omega
            have hA_eq : A = (∑ i ∈ Lset, (ω i) ^ (-(p / (p - 1)))) +
                (∑ i ∈ Finset.Icc m (m + (N : ℤ)), (ω i) ^ (-(p / (p - 1)))) := by
              dsimp [A]; rw [hsplit, Finset.sum_union hdisj]
            have hR_le : ∑ i ∈ Finset.Icc m (m + (N : ℤ)), (ω i) ^ (-(p / (p - 1))) ≤
                2 * ∑ i ∈ Lset, (ω i) ^ (-(p / (p - 1))) := by
              have hsplitR : Finset.Icc m (m + (N : ℤ)) =
                  {m} ∪ Finset.Icc (m + 1) (m + (N : ℤ)) := by
                ext z; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
              have hdisjR : Disjoint ({m} : Finset ℤ) (Finset.Icc (m + 1) (m + (N : ℤ))) :=
                Finset.disjoint_singleton_left.mpr (by rw [Finset.mem_Icc]; omega)
              rw [hsplitR, Finset.sum_union hdisjR, Finset.sum_singleton]
              have hm_le : (ω m) ^ (-(p / (p - 1))) ≤
                  ∑ i ∈ Lset, (ω i) ^ (-(p / (p - 1))) := by
                have hm1 : m - 1 ∈ Lset := by rw [Finset.mem_Icc]; omega
                calc (ω m) ^ (-(p / (p - 1)))
                    ≤ (ω (m - 1)) ^ (-(p / (p - 1))) :=
                      Real.rpow_le_rpow_of_nonpos (hω.pos (m - 1)) (hmon (by omega))
                        (neg_nonpos.mpr hp'.le)
                  _ ≤ ∑ i ∈ Lset, (ω i) ^ (-(p / (p - 1))) :=
                      Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (hω.nonneg i) _) hm1
              have hR2_le : ∑ i ∈ Finset.Icc (m + 1) (m + (N : ℤ)), (ω i) ^ (-(p / (p - 1))) ≤
                  ∑ i ∈ Lset, (ω i) ^ (-(p / (p - 1))) := by
                have himg : Finset.Icc (m + 1) (m + (N : ℤ)) =
                    Lset.map ⟨fun z ↦ z + ((N : ℤ) + 1), add_left_injective _⟩ := by
                  ext z; simp only [Lset, Finset.mem_Icc, Finset.mem_map,
                    Function.Embedding.coeFn_mk]
                  constructor
                  · intro hz; refine ⟨z - ((N : ℤ) + 1), by omega, by omega⟩
                  · rintro ⟨w, hw, rfl⟩; omega
                rw [himg, Finset.sum_map]
                refine Finset.sum_le_sum fun z _ ↦ ?_
                dsimp only [Function.Embedding.coeFn_mk]
                exact Real.rpow_le_rpow_of_nonpos (hω.pos z) (hmon (by omega))
                  (neg_nonpos.mpr hp'.le)
              linarith
            linarith
          rw [discreteIntRieszPotential_eq_sum_of_support hx_supp k]
          calc A / (4 * (S.card : ℝ) ^ (1 - α))
              = (A / 4) / (S.card : ℝ) ^ (1 - α) := by ring
            _ ≤ (∑ i ∈ Lset, (ω i) ^ (-(p / (p - 1)))) / (S.card : ℝ) ^ (1 - α) :=
                div_le_div_of_nonneg_right hL_sum (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            _ = ∑ i ∈ Lset, (ω i) ^ (-(p / (p - 1))) / (S.card : ℝ) ^ (1 - α) :=
                Finset.sum_div _ _ _
            _ ≤ ∑ i ∈ Lset, x i / ((k - i).natAbs : ℝ) ^ (1 - α) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hiS : i ∈ S := (Finset.mem_erase.mp (hL_sub hi)).2
                dsimp [x]; rw [ite_eq_left hiS]
                refine div_le_div_of_nonneg_left (Real.rpow_nonneg (hω.nonneg i) _) ?_ ?_
                · exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr
                    (Int.natAbs_pos.mpr
                      (sub_ne_zero.mpr (Finset.mem_erase.mp (hL_sub hi)).1.symm))) _
                · refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (sub_pos.mpr hα1).le
                  rw [card_discreteSymmInterval]; push_cast
                  have hiL := Finset.mem_Icc.mp hi
                  have habs : ((k - i).natAbs : ℤ) ≤ 2 * (N : ℤ) + 1 := by
                    have : ((k - i).natAbs : ℤ) = |k - i| := (Int.abs_eq_natAbs _).symm
                    omega
                  exact_mod_cast habs
            _ ≤ ∑ i ∈ S.erase k, x i / ((k - i).natAbs : ℝ) ^ (1 - α) :=
                Finset.sum_le_sum_of_subset_of_nonneg hL_sub fun i hi _ ↦ by
                  have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
                  dsimp [x]; rw [ite_eq_left hiS]
                  exact div_nonneg (Real.rpow_nonneg (hω.nonneg i) _)
                    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · -- `ω` nonincreasing ⇒ `ω^q` larger on left half, `ω^{-p'}` larger on right half
        refine ⟨Finset.Icc (m - (N : ℤ)) m, fun k hk ↦ ?_, ?_, fun k hk ↦ ?_⟩
        · rw [Finset.mem_Icc] at hk; rw [mem_discreteSymmInterval]; omega
        · have hsplit : S = Finset.Icc (m - (N : ℤ)) m ∪ Finset.Icc (m + 1) (m + (N : ℤ)) := by
            ext z; simp only [S, mem_discreteSymmInterval, Finset.mem_union, Finset.mem_Icc]; omega
          have hdisj : Disjoint (Finset.Icc (m - (N : ℤ)) m) (Finset.Icc (m + 1) (m + (N : ℤ))) :=
            Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
              rw [Finset.mem_Icc] at hz1 hz2; omega
          have hB_eq : B = (∑ k ∈ Finset.Icc (m - (N : ℤ)) m, (ω k) ^ q) +
              (∑ k ∈ Finset.Icc (m + 1) (m + (N : ℤ)), (ω k) ^ q) := by
            dsimp [B]; rw [hsplit, Finset.sum_union hdisj]
          have hcomp : ∑ k ∈ Finset.Icc (m + 1) (m + (N : ℤ)), (ω k) ^ q ≤
              ∑ k ∈ Finset.Icc (m - (N : ℤ)) m, (ω k) ^ q := by
            have hsub : ∑ k ∈ Finset.Icc (m + 1) (m + (N : ℤ)), (ω k) ^ q ≤
                ∑ k ∈ Finset.Icc (m - (N : ℤ)) (m - 1), (ω k) ^ q := by
              have himg : Finset.Icc (m + 1) (m + (N : ℤ)) =
                  (Finset.Icc (m - (N : ℤ)) (m - 1)).map
                    ⟨fun z ↦ z + ((N : ℤ) + 1), add_left_injective _⟩ := by
                ext z; simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
                constructor
                · intro hz; refine ⟨z - ((N : ℤ) + 1), by omega, by omega⟩
                · rintro ⟨w, hw, rfl⟩; omega
              rw [himg, Finset.sum_map]
              refine Finset.sum_le_sum fun z _ ↦ ?_
              dsimp only [Function.Embedding.coeFn_mk]
              exact Real.rpow_le_rpow (hω.nonneg _) (hant (by omega)) hq_pos.le
            exact hsub.trans (Finset.sum_le_sum_of_subset_of_nonneg
              (fun z hz ↦ by rw [Finset.mem_Icc] at hz ⊢; omega)
              fun _ _ _ ↦ Real.rpow_nonneg (hω.nonneg _) _)
          linarith
        · rw [Finset.mem_Icc] at hk
          let Rset : Finset ℤ := Finset.Icc (m + 1) (m + (N : ℤ))
          have hR_sub : Rset ⊆ S.erase k := fun i hi ↦ by
            rw [Finset.mem_Icc] at hi
            rw [Finset.mem_erase, mem_discreteSymmInterval]; omega
          have hR_sum : A / 4 ≤ ∑ i ∈ Rset, (ω i) ^ (-(p / (p - 1))) := by
            have hsplit : S = Finset.Icc (m - (N : ℤ)) m ∪ Rset := by
              ext z; simp only [S, Rset, mem_discreteSymmInterval, Finset.mem_union,
                Finset.mem_Icc]; omega
            have hdisj : Disjoint (Finset.Icc (m - (N : ℤ)) m) Rset :=
              Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
                simp only [Rset, Finset.mem_Icc] at hz1 hz2; omega
            have hA_eq : A = (∑ i ∈ Finset.Icc (m - (N : ℤ)) m, (ω i) ^ (-(p / (p - 1)))) +
                (∑ i ∈ Rset, (ω i) ^ (-(p / (p - 1)))) := by
              dsimp [A]; rw [hsplit, Finset.sum_union hdisj]
            have hL_le : ∑ i ∈ Finset.Icc (m - (N : ℤ)) m, (ω i) ^ (-(p / (p - 1))) ≤
                2 * ∑ i ∈ Rset, (ω i) ^ (-(p / (p - 1))) := by
              have hsplitL : Finset.Icc (m - (N : ℤ)) m =
                  Finset.Icc (m - (N : ℤ)) (m - 1) ∪ {m} := by
                ext z; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
              have hdisjL : Disjoint (Finset.Icc (m - (N : ℤ)) (m - 1)) ({m} : Finset ℤ) :=
                Finset.disjoint_singleton_right.mpr (by rw [Finset.mem_Icc]; omega)
              rw [hsplitL, Finset.sum_union hdisjL, Finset.sum_singleton]
              have hm_le : (ω m) ^ (-(p / (p - 1))) ≤
                  ∑ i ∈ Rset, (ω i) ^ (-(p / (p - 1))) := by
                have hm1 : m + 1 ∈ Rset := by rw [Finset.mem_Icc]; omega
                calc (ω m) ^ (-(p / (p - 1)))
                    ≤ (ω (m + 1)) ^ (-(p / (p - 1))) :=
                      Real.rpow_le_rpow_of_nonpos (hω.pos (m + 1)) (hant (by omega))
                        (neg_nonpos.mpr hp'.le)
                  _ ≤ ∑ i ∈ Rset, (ω i) ^ (-(p / (p - 1))) :=
                      Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (hω.nonneg i) _) hm1
              have hL2_le : ∑ i ∈ Finset.Icc (m - (N : ℤ)) (m - 1), (ω i) ^ (-(p / (p - 1))) ≤
                  ∑ i ∈ Rset, (ω i) ^ (-(p / (p - 1))) := by
                have himg : Rset =
                    (Finset.Icc (m - (N : ℤ)) (m - 1)).map
                      ⟨fun z ↦ z + ((N : ℤ) + 1), add_left_injective _⟩ := by
                  ext z; simp only [Rset, Finset.mem_Icc, Finset.mem_map,
                    Function.Embedding.coeFn_mk]
                  constructor
                  · intro hz; refine ⟨z - ((N : ℤ) + 1), by omega, by omega⟩
                  · rintro ⟨w, hw, rfl⟩; omega
                rw [himg, Finset.sum_map]
                refine Finset.sum_le_sum fun z _ ↦ ?_
                dsimp only [Function.Embedding.coeFn_mk]
                exact Real.rpow_le_rpow_of_nonpos (hω.pos (z + ((N : ℤ) + 1))) (hant (by omega))
                  (neg_nonpos.mpr hp'.le)
              linarith
            linarith
          rw [discreteIntRieszPotential_eq_sum_of_support hx_supp k]
          calc A / (4 * (S.card : ℝ) ^ (1 - α))
              = (A / 4) / (S.card : ℝ) ^ (1 - α) := by ring
            _ ≤ (∑ i ∈ Rset, (ω i) ^ (-(p / (p - 1)))) / (S.card : ℝ) ^ (1 - α) :=
                div_le_div_of_nonneg_right hR_sum (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            _ = ∑ i ∈ Rset, (ω i) ^ (-(p / (p - 1))) / (S.card : ℝ) ^ (1 - α) :=
                Finset.sum_div _ _ _
            _ ≤ ∑ i ∈ Rset, x i / ((k - i).natAbs : ℝ) ^ (1 - α) := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hiS : i ∈ S := (Finset.mem_erase.mp (hR_sub hi)).2
                dsimp [x]; rw [ite_eq_left hiS]
                refine div_le_div_of_nonneg_left (Real.rpow_nonneg (hω.nonneg i) _) ?_ ?_
                · exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr
                    (Int.natAbs_pos.mpr
                      (sub_ne_zero.mpr (Finset.mem_erase.mp (hR_sub hi)).1.symm))) _
                · refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (sub_pos.mpr hα1).le
                  rw [card_discreteSymmInterval]; push_cast
                  have hiR := Finset.mem_Icc.mp hi
                  have habs : ((k - i).natAbs : ℤ) ≤ 2 * (N : ℤ) + 1 := by
                    have : ((k - i).natAbs : ℤ) = |k - i| := (Int.abs_eq_natAbs _).symm
                    omega
                  exact_mod_cast habs
            _ ≤ ∑ i ∈ S.erase k, x i / ((k - i).natAbs : ℝ) ^ (1 - α) :=
                Finset.sum_le_sum_of_subset_of_nonneg hR_sub fun i hi _ ↦ by
                  have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
                  dsimp [x]; rw [ite_eq_left hiS]
                  exact div_nonneg (Real.rpow_nonneg (hω.nonneg i) _)
                    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    obtain ⟨H, hH_sub, hH_B, hH_I⟩ := hhalf
    have hLHS : (A / (4 * (S.card : ℝ) ^ (1 - α))) * (B / 2) ^ (1 / q) ≤ C * A ^ (1 / p) := by
      have hsum_le : (A / (4 * (S.card : ℝ) ^ (1 - α))) ^ q * (B / 2) ≤
          ∑' k : ℤ, |discreteIntRieszPotential α x k| ^ q * (ω k) ^ q := by
        calc (A / (4 * (S.card : ℝ) ^ (1 - α))) ^ q * (B / 2)
            ≤ (A / (4 * (S.card : ℝ) ^ (1 - α))) ^ q * ∑ k ∈ H, (ω k) ^ q :=
              mul_le_mul_of_nonneg_left hH_B (by positivity)
          _ = ∑ k ∈ H, (A / (4 * (S.card : ℝ) ^ (1 - α))) ^ q * (ω k) ^ q :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ k ∈ H, |discreteIntRieszPotential α x k| ^ q * (ω k) ^ q := by
              refine Finset.sum_le_sum fun k hk ↦
                mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hω.nonneg k) _)
              refine Real.rpow_le_rpow (by positivity) ?_ hq_pos.le
              exact (hH_I k hk).trans (le_abs_self _)
          _ ≤ ∑' k : ℤ, |discreteIntRieszPotential α x k| ^ q * (ω k) ^ q :=
              hsummI.sum_le_tsum H fun k _ ↦
                mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hω.nonneg k) _)
      have hpow := Real.rpow_le_rpow (by positivity) hsum_le (one_div_nonneg.mpr hq_pos.le)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hpow
      exact hpow.trans (hnorm.trans_eq (by rw [hx_tsum]))
    have h42 : (4 * (2 : ℝ) ^ (1 / q))⁻¹ *
        (A / (S.card : ℝ) ^ (1 - α) * B ^ (1 / q)) ≤ C * A ^ (1 / p) := by
      have hrewrite : (4 * (2 : ℝ) ^ (1 / q))⁻¹ *
          (A / (S.card : ℝ) ^ (1 - α) * B ^ (1 / q)) =
          (A / (4 * (S.card : ℝ) ^ (1 - α))) * (B / 2) ^ (1 / q) := by
        rw [Real.div_rpow hB_pos.le zero_le_two]
        ring
      rwa [hrewrite]
    have hp_conj : 1 / (p / (p - 1)) + 1 / p = 1 := by
      field_simp [hp0.ne', (sub_pos.mpr hp1).ne']; ring
    have hcard_exp : (S.card : ℝ) ^ (-(1 - α)) =
        (S.card : ℝ) ^ (-(1 / q)) * (S.card : ℝ) ^ (-(1 / (p / (p - 1)))) := by
      rw [← Real.rpow_add hcard_pos]
      congr 1
      have : 1 / (p / (p - 1)) = 1 - 1 / p := by
        field_simp [hp0.ne', (sub_pos.mpr hp1).ne']
      linarith
    have hexp_split : A / (S.card : ℝ) ^ (1 - α) * B ^ (1 / q) =
        ((B / (S.card : ℝ)) ^ (1 / q) * (A / (S.card : ℝ)) ^ (1 / (p / (p - 1)))) *
          A ^ (1 / p) := by
      calc A / (S.card : ℝ) ^ (1 - α) * B ^ (1 / q)
          = (A ^ (1 / (p / (p - 1))) * A ^ (1 / p)) *
              ((S.card : ℝ) ^ (-(1 / q)) * (S.card : ℝ) ^ (-(1 / (p / (p - 1))))) *
              B ^ (1 / q) := by
            rw [← Real.rpow_add hA_pos, hp_conj, Real.rpow_one, ← hcard_exp,
              div_eq_mul_inv, Real.rpow_neg hcard_pos.le]
        _ = (B ^ (1 / q) * (S.card : ℝ) ^ (-(1 / q))) *
              (A ^ (1 / (p / (p - 1))) * (S.card : ℝ) ^ (-(1 / (p / (p - 1))))) *
              A ^ (1 / p) := by ring
        _ = ((B / (S.card : ℝ)) ^ (1 / q) * (A / (S.card : ℝ)) ^ (1 / (p / (p - 1)))) *
              A ^ (1 / p) := by
            rw [Real.div_rpow hB_pos.le hcard_pos.le, Real.div_rpow hA_pos.le hcard_pos.le,
              Real.rpow_neg hcard_pos.le, Real.rpow_neg hcard_pos.le]
            simp only [div_eq_mul_inv]
    rw [hexp_split, ← mul_assoc] at h42
    have hdiv := le_of_mul_le_mul_right h42 (Real.rpow_pos_of_pos hA_pos _)
    have hmul42 := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ (1 / q))
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul42
    have h42_le : 4 * (2 : ℝ) ^ (1 / q) ≤ 8 := by
      have h2le : (2 : ℝ) ^ (1 / q) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / q) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two
                (by rw [one_div]; exact inv_le_one_of_one_le₀ hq1.le)
          _ = 2 := Real.rpow_one 2
      linarith
    calc ((B / (S.card : ℝ)) ^ (1 / q) * (A / (S.card : ℝ)) ^ (1 / (p / (p - 1))))
        ≤ (4 * (2 : ℝ) ^ (1 / q)) * C := hmul42
      _ ≤ 8 * C := mul_le_mul_of_nonneg_right h42_le hC0.le
      _ ≤ max 1 (8 * C) := le_max_right _ _

/-! ### Section 2 & Definition 3.1: Weight Classes, Weak Spaces, and Proposition 2.3 -/

/-- **Definition 2.1** (`main.tex:179-189`): discrete Muckenhoupt classes
$\mathcal{A}_1(\mathbb{Z})$, $\mathcal{A}_p(\mathbb{Z})$ ($1 < p < \infty$), and
$\mathcal{A}_\infty(\mathbb{Z}) = \bigcup_{1 \le p < \infty} \mathcal{A}_p(\mathbb{Z})$. -/
theorem definition_2_1_discreteAp (p : ℝ) (ω : ℤ → ℝ) :
    (IsDiscreteA1 ω ↔ IsDiscreteWeight ω ∧ discreteA1Char ω < ⊤) ∧
      (IsDiscreteAp p ω ↔ IsDiscreteWeight ω ∧ 1 ≤ p ∧ discreteApChar p ω < ⊤) ∧
      (IsDiscreteAInfty ω ↔ ∃ r : ℝ, 1 ≤ r ∧ IsDiscreteAp r ω) :=
  ⟨isDiscreteA1_iff, isDiscreteAp_iff, isDiscreteAInfty_iff⟩

/-- **Definition 2.2** (`main.tex:193-206`): two-weight discrete Muckenhoupt
classes $\mathcal{A}(p, q)(\mathbb{Z})$, $\mathcal{A}(1, q)(\mathbb{Z})$, and
$\mathcal{A}(p, \infty)(\mathbb{Z})$. -/
theorem definition_2_2_discreteApq (p q : ℝ) (ω : ℤ → ℝ) :
    (IsDiscreteApq p q ω ↔ IsDiscreteWeight ω ∧ 1 < p ∧ 1 < q ∧ discreteApqChar p q ω < ⊤) ∧
      (IsDiscreteA1q q ω ↔ IsDiscreteWeight ω ∧ 1 < q ∧ discreteA1qChar q ω < ⊤) ∧
      (IsDiscreteApInfty p ω ↔ IsDiscreteWeight ω ∧ 1 < p ∧ discreteApInftyChar p ω < ⊤) :=
  ⟨isDiscreteApq_iff, isDiscreteA1q_iff, isDiscreteApInfty_iff⟩

/-- **Proposition 2.3(i)** (`main.tex:211-212`): power-weight identifications
for $\mathcal{A}(p, q)$, $\mathcal{A}(1, q)$, and $\mathcal{A}(p, \infty)$. -/
theorem proposition_2_3_i {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {ω : ℤ → ℝ}
    (hω : IsDiscreteWeight ω) :
    (IsDiscreteApq p q ω ↔
      IsDiscreteAp (1 + q / (p / (p - 1))) (fun k ↦ (ω k) ^ q)) ∧
    (IsDiscreteApq p q ω ↔
      IsDiscreteAp (1 + (p / (p - 1)) / q) (fun k ↦ (ω k) ^ (-(p / (p - 1))))) ∧
    (IsDiscreteA1q q ω ↔ IsDiscreteA1 (fun k ↦ (ω k) ^ q)) ∧
    (IsDiscreteApInfty p ω ↔ IsDiscreteA1 (fun k ↦ (ω k) ^ (-(p / (p - 1))))) :=
  ⟨isDiscreteApq_iff_rpow_right hp hq hω,
   isDiscreteApq_iff_rpow_left hp hq hω,
   isDiscreteA1q_iff_rpow hq hω,
   isDiscreteApInfty_iff_rpow hp hω⟩

/-- **Proposition 2.3(ii)** (`main.tex:213-217`): discrete reverse Hölder
inequality for $\mathcal{A}_p(\mathbb{Z})$ weights ($1 \le p < \infty$). -/
theorem proposition_2_3_ii {p : ℝ} {ω : ℤ → ℝ} (hω : IsDiscreteAp p ω) :
    ∃ r : ℝ, 1 < r ∧ IsDiscreteRH r ω :=
  hω.isDiscreteAInfty.exists_isDiscreteRH

/-- **Proposition 2.3(iii)** (`main.tex:218-219`): open-endedness of
$\mathcal{A}(p, q)(\mathbb{Z})$ along the Sobolev line $1/q = 1/p - \alpha$. -/
theorem proposition_2_3_iii {α p q : ℝ} (hα0 : 0 < α) (hp1 : 1 < p)
    (hpα : p < 1 / α) (hq : 1 / q = 1 / p - α) {ω : ℤ → ℝ} (hω : IsDiscreteApq p q ω) :
    ∃ (p₁ p₂ q₁ q₂ : ℝ),
      1 < p₁ ∧ p₁ < p ∧ p < p₂ ∧ p₂ < 1 / α ∧
      1 / q₁ = 1 / p₁ - α ∧ 1 / q₂ = 1 / p₂ - α ∧
      IsDiscreteApq p₁ q₁ ω ∧ IsDiscreteApq p₂ q₂ ω :=
  hω.exists_open_neighbors hα0 hp1 hpα hq

/-- **Proposition 2.3(iv)** (`main.tex:220-221`): endpoint interpolation stability
for $\omega \in \mathcal{A}(1, q_0)(\mathbb{Z})$ ($1/q_0 = 1 - \alpha$) on $t \in [0, 1)$
(the $t = 1$ endpoint $(p, q) = (1, q_0)$ is the hypothesis `IsDiscreteA1q q₀ ω`). -/
theorem proposition_2_3_iv {α q₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq₀ : 1 / q₀ = 1 - α)
    {ω : ℤ → ℝ} (hω : IsDiscreteA1q q₀ ω) :
    ∃ (p₁ q₁ : ℝ),
      1 < p₁ ∧ p₁ < 1 / α ∧ q₀ < q₁ ∧ 1 / q₁ = 1 / p₁ - α ∧
      ∀ {t p q : ℝ}, 0 ≤ t → t < 1 →
        1 / p = t + (1 - t) / p₁ → 1 / q = t / q₀ + (1 - t) / q₁ →
        IsDiscreteApq p q ω :=
  hω.exists_interp_apq hα0 hα1 hq₀

/-- **Proposition 2.3(v)** (`main.tex:222-223`): endpoint interpolation stability
for $\omega \in \mathcal{A}(p_0, \infty)(\mathbb{Z})$ ($p_0 = 1/\alpha$) on $t \in [0, 1)$
(the $t = 1$ endpoint $(p, q) = (p_0, \infty)$ is the hypothesis `IsDiscreteApInfty p₀ ω`). -/
theorem proposition_2_3_v {α p₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp₀ : p₀ = 1 / α)
    {ω : ℤ → ℝ} (hω : IsDiscreteApInfty p₀ ω) :
    ∃ (p₂ q₂ : ℝ),
      1 < p₂ ∧ p₂ < p₀ ∧ 1 < q₂ ∧ 1 / q₂ = 1 / p₂ - α ∧
      ∀ {t p q : ℝ}, 0 ≤ t → t < 1 →
        1 / p = t / p₀ + (1 - t) / p₂ → 1 / q = (1 - t) / q₂ →
        IsDiscreteApq p q ω :=
  hω.exists_interp_apq hα0 hα1 hp₀

/-- **Definition 2.4** (`main.tex:267-272`): discrete weighted weak Lebesgue
space $\ell^{p, \mathrm{weak}}_\omega(\mathbb{Z})$. -/
theorem definition_2_4_discreteWeakLp (p : ℝ) (ω x : ℤ → ℝ) :
    discreteWeakLpENorm p ω x =
      ⨆ (lam : ℝ) (_ : 0 < lam),
        ENNReal.ofReal lam * discreteWeightMeasure ω {k : ℤ | lam < |x k|} ^ (1 / p) :=
  discreteWeakLpENorm_def p ω x

/-- **Definition 3.1** (`main.tex:277-283`): noncentral discrete fractional
maximal operator $\overline{M}_\alpha x(m) = \sup_{J \ni m} |J|^{\alpha - 1}
\sum_{k \in J} |x(k)|$. -/
theorem definition_3_1_noncentralDiscreteFractionalMaximal (α : ℝ) (x : ℤ → ℝ) (m : ℤ) :
    noncentralDiscreteIntFractionalMaximalENorm α x m =
      ⨆ (J : Finset ℤ) (_ : IsDiscreteInterval J) (_ : m ∈ J),
        ENNReal.ofReal ((∑ k ∈ J, |x k|) / (J.card : ℝ) ^ (1 - α)) :=
  noncentralDiscreteIntFractionalMaximalENorm_def α x m

end

end Papers.arxiv_2412_19402
