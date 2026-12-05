module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "Solutions to a Romanoff type
   problem", arXiv:2403.12874, https://arxiv.org/abs/2403.12874, DOI:
   https://doi.org/10.4064/aa240319-3-6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12874.Defs

import PaperLib.NumberTheory.SelbergDelange.PrimePowerSums
import PaperLib.NumberTheory.Sieve.ShiftedPrime
import Mathlib.Tactic

/-!
# Lower Bound on the Romanoff Sumset and Resolution of Problem 1

Formalization of Section 2 of Yuchen Ding, *Solutions to a Romanoff type problem*
(`arXiv:2403.12874`, `main.tex`), establishing the lower bound
$\mathcal{S}(x) \gg x / \log\log\log x$ and negatively resolving Problem 1 of Yang and Chen.

## Main declarations

* `Papers.arxiv_2403_12874.truncatedRepCount`,
  `Papers.arxiv_2403_12874.truncatedRepCount_def`,
  `Papers.arxiv_2403_12874.truncatedRepCount_zero`,
  `Papers.arxiv_2403_12874.truncatedRepCount_one`,
  `Papers.arxiv_2403_12874.truncatedSumsetCount`,
  `Papers.arxiv_2403_12874.truncatedSumsetCount_def`,
  `Papers.arxiv_2403_12874.truncatedSumsetCount_zero`,
  `Papers.arxiv_2403_12874.truncatedSumsetCount_le_countingFn_sumset`: truncated representation
  function $f_\alpha(n)$ and truncated sumset count $\mathcal{S}_\alpha(x)$ together with basic
  API and domination $\mathcal{S}_\alpha(x) \le \mathcal{S}(x)$.
* `Papers.arxiv_2403_12874.sq_sum_truncatedRepCount_le_sum_sq_mul_truncatedSumsetCount`:
  Cauchy--Schwarz inequality $(\sum_{n \le x} f_\alpha(n))^2 \le (\sum_{n \le x} f_\alpha(n)^2)
  \mathcal{S}_\alpha(x)$.
* `Papers.arxiv_2403_12874.exists_sum_truncatedRepCount_ge`: first moment lower bound
  $\sum_{n \le x} f_\alpha(n) \gg (x / \log x) \mathcal{B}((\log x)^{1 / \alpha})$.
* `Papers.arxiv_2403_12874.exists_sum_truncatedRepCount_sq_le`: asymptotic second moment upper
  bound $\sum_{n \le x} f_\alpha(n)^2 \ll (x \log\log\log x / (\log x)^2)
  \mathcal{B}((\log x)^{1 / \alpha})^2$.
* `Papers.arxiv_2403_12874.theorem_1`, `Papers.arxiv_2403_12874.not_yangChenProblem1`,
  `Papers.arxiv_2403_12874.theorem_1_even_witness`: Theorem 1 ($\mathcal{S}(x) \gg
  x / \log\log\log x$), negative resolution of Problem 1 of Yang and Chen, and concrete
  intended-domain instantiation on the even integers.

## Source correspondence

`main.tex` (`arXiv:2403.12874`, Section 2):
* `\label{eq18-1}`: `Papers.arxiv_2403_12874.truncatedRepCount`,
  `Papers.arxiv_2403_12874.truncatedSumsetCount`.
* `\label{eq18-2}`:
  `Papers.arxiv_2403_12874.sq_sum_truncatedRepCount_le_sum_sq_mul_truncatedSumsetCount`.
* `\label{eq18-3}`: `Papers.arxiv_2403_12874.exists_sum_truncatedRepCount_ge`.
* `\label{equation-18-1}`–`\label{equation-18-4}`:
  `Papers.arxiv_2403_12874.exists_sum_truncatedRepCount_sq_le`.
* `\label{th1}` (Theorem 1): `Papers.arxiv_2403_12874.theorem_1`.
* `\label{p1}` (Negative resolution of Problem 1):
  `Papers.arxiv_2403_12874.not_yangChenProblem1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_12874

/-! ### Truncated representation function and sumset -/

/-- The truncated Romanoff representation function $f_\alpha(n)$ counting representations
$n = p + b$ with $p$ prime, $b \in B$, $1 \le b \le n$, and $b < (\log n)^{1 / \alpha}$. -/
noncomputable def truncatedRepCount (α : ℝ) (B : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).filter fun b ↦
    b ∈ B ∧ (b : ℝ) < (Real.log (n : ℝ)) ^ (1 / α) ∧ ∃ p : ℕ, p.Prime ∧ n = p + b).card

/-- Unfolding characterization of `truncatedRepCount`. -/
lemma truncatedRepCount_def (α : ℝ) (B : Set ℕ) (n : ℕ)
    [DecidablePred fun b : ℕ ↦
      b ∈ B ∧ (b : ℝ) < (Real.log (n : ℝ)) ^ (1 / α) ∧ ∃ p : ℕ, p.Prime ∧ n = p + b] :
    truncatedRepCount α B n =
      ((Finset.Icc 1 n).filter fun b ↦
        b ∈ B ∧ (b : ℝ) < (Real.log (n : ℝ)) ^ (1 / α) ∧
          ∃ p : ℕ, p.Prime ∧ n = p + b).card := by
  unfold truncatedRepCount
  congr!

/-- At $n = 0$, the interval $[1, 0]$ is empty so `truncatedRepCount α B 0 = 0`. -/
@[simp, grind =]
lemma truncatedRepCount_zero (α : ℝ) (B : Set ℕ) : truncatedRepCount α B 0 = 0 := by
  classical
  simp [truncatedRepCount_def]

/-- At $n = 1$, no $b \ge 1$ satisfies $1 = p + b$ with $p$ prime, so
`truncatedRepCount α B 1 = 0`. -/
@[simp, grind =]
lemma truncatedRepCount_one (α : ℝ) (B : Set ℕ) : truncatedRepCount α B 1 = 0 := by
  classical
  rw [truncatedRepCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro b hb ⟨_, _, p, hp, hsum⟩
  rw [Finset.mem_Icc] at hb
  have hp2 := hp.two_le
  omega

/-- The truncated sumset counting function $\mathcal{S}_\alpha(x)$ counting positive integers
$1 \le n \le \lfloor x \rfloor_+$ with $f_\alpha(n) > 0$. -/
noncomputable def truncatedSumsetCount (α : ℝ) (B : Set ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 0 < truncatedRepCount α B n)).card

/-- Unfolding characterization of `truncatedSumsetCount`. -/
lemma truncatedSumsetCount_def (α : ℝ) (B : Set ℕ) (x : ℝ) :
    truncatedSumsetCount α B x =
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 0 < truncatedRepCount α B n)).card :=
  rfl

/-- At $x = 0$, `truncatedSumsetCount α B 0 = 0`. -/
@[simp, grind =]
lemma truncatedSumsetCount_zero (α : ℝ) (B : Set ℕ) : truncatedSumsetCount α B 0 = 0 := by
  simp [truncatedSumsetCount_def]

/-- Every integer counted by $\mathcal{S}_\alpha(x)$ lies in $\mathcal{S} \cap [1, x]$, so
$\mathcal{S}_\alpha(x) \le \mathcal{S}(x)$. -/
lemma truncatedSumsetCount_le_countingFn_sumset (α : ℝ) (B : Set ℕ) (x : ℝ) :
    truncatedSumsetCount α B x ≤ countingFn (sumset B) x := by
  classical
  rw [truncatedSumsetCount_def, countingFn_def]
  refine Finset.card_le_card fun n hn ↦ ?_
  rw [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, ?_⟩
  have hpos := hn.2
  rw [truncatedRepCount_def, Finset.card_pos] at hpos
  obtain ⟨b, hb⟩ := hpos
  rw [Finset.mem_filter] at hb
  rcases hb.2 with ⟨hbB, _, p, hp, hsum⟩
  exact mem_sumset_iff.mpr ⟨p, b, hp, hbB, hsum⟩

/-! ### Cauchy--Schwarz inequality -/

/-- **Cauchy--Schwarz inequality** (`\label{eq18-2}` in `arXiv:2403.12874`):
$(\sum_{n \le x} f_\alpha(n))^2 \le (\sum_{n \le x} f_\alpha(n)^2) \mathcal{S}_\alpha(x)$. -/
theorem sq_sum_truncatedRepCount_le_sum_sq_mul_truncatedSumsetCount
    (α : ℝ) (B : Set ℕ) (x : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (truncatedRepCount α B n : ℝ)) ^ 2 ≤
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (truncatedRepCount α B n : ℝ) ^ 2) *
        (truncatedSumsetCount α B x : ℝ) := by
  let I := Finset.Icc 1 ⌊x⌋₊
  let S := I.filter (fun n ↦ 0 < truncatedRepCount α B n)
  have hsum1 : ∑ n ∈ I, (truncatedRepCount α B n : ℝ) =
      ∑ n ∈ S, (truncatedRepCount α B n : ℝ) * (1 : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not I (fun n ↦ 0 < truncatedRepCount α B n)]
    have hzero : ∑ n ∈ I.filter (fun n ↦ ¬ 0 < truncatedRepCount α B n),
        (truncatedRepCount α B n : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hle : truncatedRepCount α B n = 0 := by
        have hnot := (Finset.mem_filter.mp hn).2
        omega
      simp [hle]
    rw [hzero, add_zero]
    simp [S]
  have hsum2 : ∑ n ∈ I, (truncatedRepCount α B n : ℝ) ^ 2 =
      ∑ n ∈ S, (truncatedRepCount α B n : ℝ) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not I (fun n ↦ 0 < truncatedRepCount α B n)]
    have hzero : ∑ n ∈ I.filter (fun n ↦ ¬ 0 < truncatedRepCount α B n),
        (truncatedRepCount α B n : ℝ) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hle : truncatedRepCount α B n = 0 := by
        have hnot := (Finset.mem_filter.mp hn).2
        omega
      simp [hle]
    rw [hzero, add_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun n ↦ (truncatedRepCount α B n : ℝ)) (fun _ ↦ (1 : ℝ))
  have hcard : ∑ _n ∈ S, (1 : ℝ) ^ 2 = (truncatedSumsetCount α B x : ℝ) := by
    simp [S, I, truncatedSumsetCount_def]
  rw [hsum1, hsum2, ← hcard]
  exact hcs

/-! ### First moment lower bound -/

private lemma card_filter_Ioc_prime_eq {a b : ℕ} (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a := by
  have hcard (n : ℕ) : Nat.primeCounting n = ((Finset.range (n + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [hcard b, hcard a]
  have hsub : (Finset.range (a + 1)).filter Nat.Prime ⊆
      (Finset.range (b + 1)).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  rw [← Finset.card_sdiff_of_subset hsub]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]
  by_cases hp : p.Prime
  · simp [hp]; omega
  · simp [hp]

private lemma primeCounting_le_self (n : ℕ) : Nat.primeCounting n ≤ n := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (n + 1)).filter Nat.Prime ⊆ Finset.Icc 1 n := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact Finset.mem_Icc.mpr ⟨hp.2.one_le, by omega⟩
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma sum_truncatedRepCount_ge_of_bounds {α : ℝ} (hα : 0 < α) (B : Set ℕ)
    {c δ x : ℝ} (hc0 : 0 ≤ c) (hcδ : c < δ ^ (1 / α)) (hδ0 : 0 < δ)
    (hx1 : 1 < x) (hxδ : 1 < x ^ δ)
    (hupper : c * (Real.log x) ^ (1 / α) ≤ x / 2)
    (hδ_half : ⌊x ^ δ⌋₊ ≤ ⌊x / 2⌋₊) :
    (((Nat.primeCounting ⌊x / 2⌋₊ - Nat.primeCounting ⌊x ^ δ⌋₊ : ℕ) : ℝ) *
      (countingFn B (c * (Real.log x) ^ (1 / α)) : ℝ)) ≤
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (truncatedRepCount α B n : ℝ) := by
  classical
  have hx0 : 0 ≤ x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hinvα_pos : 0 < 1 / α := one_div_pos.mpr hα
  have hlogx_rpow_pos : 0 < (Real.log x) ^ (1 / α) := Real.rpow_pos_of_pos hlogx_pos (1 / α)
  let P := (Finset.Ioc ⌊x ^ δ⌋₊ ⌊x / 2⌋₊).filter Nat.Prime
  let B₀ := (Finset.Icc 1 ⌊c * (Real.log x) ^ (1 / α)⌋₊).filter (· ∈ B)
  let T : ℕ → Finset ℕ := fun n ↦
    (Finset.Icc 1 n).filter fun b ↦
      b ∈ B ∧ (b : ℝ) < (Real.log (n : ℝ)) ^ (1 / α) ∧ ∃ p : ℕ, p.Prime ∧ n = p + b
  have hmaps : ∀ pb ∈ P ×ˢ B₀,
      (⟨pb.1 + pb.2, pb.2⟩ : Σ n : ℕ, ℕ) ∈ (Finset.Icc 1 ⌊x⌋₊).sigma T := by
    rintro ⟨p, b⟩ hpb
    rw [Finset.mem_product] at hpb
    rcases hpb with ⟨hpP, hbB₀⟩
    rw [Finset.mem_filter, Finset.mem_Ioc] at hpP
    rw [Finset.mem_filter, Finset.mem_Icc] at hbB₀
    rcases hpP with ⟨⟨hp_gt, hp_le⟩, hp_pr⟩
    rcases hbB₀ with ⟨⟨hb1, hb_le⟩, hbB⟩
    have hp_real : (p : ℝ) ≤ x / 2 :=
      (Nat.cast_le.mpr hp_le).trans (Nat.floor_le (by linarith))
    have hb_real : (b : ℝ) ≤ c * (Real.log x) ^ (1 / α) :=
      (Nat.cast_le.mpr hb_le).trans (Nat.floor_le (mul_nonneg hc0 hlogx_rpow_pos.le))
    have hpb_le_x : ((p + b : ℕ) : ℝ) ≤ x := by
      push_cast
      linarith
    have hpb_Icc : p + b ∈ Finset.Icc 1 ⌊x⌋₊ :=
      Finset.mem_Icc.mpr ⟨by omega, (Nat.le_floor_iff hx0).mpr hpb_le_x⟩
    have hxδ_lt_p : x ^ δ < (p : ℝ) := by
      have hfl_lt : x ^ δ < (⌊x ^ δ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (x ^ δ)
      have hsucc : (⌊x ^ δ⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : ⌊x ^ δ⌋₊ + 1 ≤ p)
      exact hfl_lt.trans_le hsucc
    have hxδ_lt_pb : x ^ δ < ((p + b : ℕ) : ℝ) := by
      have hp_lt_pb : (p : ℝ) < ((p + b : ℕ) : ℝ) := by
        exact_mod_cast (by omega : p < p + b)
      exact hxδ_lt_p.trans hp_lt_pb
    have hlogδ_pos : 0 < Real.log (x ^ δ) := Real.log_pos hxδ
    have hlogδ_lt : Real.log (x ^ δ) < Real.log ((p + b : ℕ) : ℝ) :=
      Real.log_lt_log (by linarith) hxδ_lt_pb
    have hrpow_lt : (Real.log (x ^ δ)) ^ (1 / α) < (Real.log ((p + b : ℕ) : ℝ)) ^ (1 / α) :=
      Real.rpow_lt_rpow hlogδ_pos.le hlogδ_lt hinvα_pos
    have hrpow_eq : (Real.log (x ^ δ)) ^ (1 / α) = δ ^ (1 / α) * (Real.log x) ^ (1 / α) := by
      rw [Real.log_rpow (by linarith), Real.mul_rpow hδ0.le hlogx_pos.le]
    have hb_lt_log : (b : ℝ) < (Real.log ((p + b : ℕ) : ℝ)) ^ (1 / α) := by
      calc (b : ℝ) ≤ c * (Real.log x) ^ (1 / α) := hb_real
        _ < δ ^ (1 / α) * (Real.log x) ^ (1 / α) :=
            mul_lt_mul_of_pos_right hcδ hlogx_rpow_pos
        _ = (Real.log (x ^ δ)) ^ (1 / α) := hrpow_eq.symm
        _ < (Real.log ((p + b : ℕ) : ℝ)) ^ (1 / α) := hrpow_lt
    refine Finset.mem_sigma.mpr ⟨hpb_Icc, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hb1, Nat.le_add_left b p⟩, hbB, hb_lt_log, p, hp_pr, rfl⟩⟩
  have hinj : Set.InjOn (fun pb : ℕ × ℕ ↦ (⟨pb.1 + pb.2, pb.2⟩ : Σ n : ℕ, ℕ))
      (P ×ˢ B₀ : Finset (ℕ × ℕ)) := by
    rintro ⟨p₁, b₁⟩ _ ⟨p₂, b₂⟩ _ heq
    simp only [Sigma.mk.inj_iff] at heq
    obtain ⟨hsum_eq, hb_eq⟩ := heq
    have hb_eq' : b₁ = b₂ := by simpa using hb_eq
    subst hb_eq'
    have hsum_eq' : p₁ + b₁ = p₂ + b₁ := by simpa using hsum_eq
    exact Prod.ext (by omega) rfl
  have hcard_le : P.card * B₀.card ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, truncatedRepCount α B n := by
    have h1 : (P ×ˢ B₀).card ≤ ((Finset.Icc 1 ⌊x⌋₊).sigma T).card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    rw [Finset.card_product, Finset.card_sigma] at h1
    refine h1.trans_eq ?_
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact (truncatedRepCount_def α B n).symm
  have hP_eq : P.card = Nat.primeCounting ⌊x / 2⌋₊ - Nat.primeCounting ⌊x ^ δ⌋₊ :=
    card_filter_Ioc_prime_eq hδ_half
  have hB₀_eq : B₀.card = countingFn B (c * (Real.log x) ^ (1 / α)) :=
    (countingFn_def B _).symm
  have hcast : ((P.card * B₀.card : ℕ) : ℝ) ≤
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, truncatedRepCount α B n : ℕ) : ℝ) := by
    exact_mod_cast hcard_le
  rw [hP_eq, hB₀_eq, Nat.cast_mul, Nat.cast_sum] at hcast
  exact hcast

private lemma eventually_primeCounting_bounds :
    ∀ᶠ y : ℝ in Filter.atTop,
      (3 / 4) * (y / Real.log y) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) ∧
        (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ 2 * (y / Real.log y) := by
  have heqv := ArithmeticFunction.primeCounting_floor_isEquivalent_div_log
  have hnz : ∀ᶠ y : ℝ in Filter.atTop, y / Real.log y ≠ 0 := by
    filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with y hy
    exact (div_pos (by linarith) (Real.log_pos (by linarith))).ne'
  have htend1 : Filter.Tendsto
      (fun y : ℝ ↦ (Nat.primeCounting ⌊y⌋₊ : ℝ) / (y / Real.log y))
      Filter.atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp heqv
  have hmem_lo : Set.Ici (3 / 4 : ℝ) ∈ nhds (1 : ℝ) := Ici_mem_nhds (by norm_num)
  have hmem_hi : Set.Iic (2 : ℝ) ∈ nhds (1 : ℝ) := Iic_mem_nhds (by norm_num)
  filter_upwards [htend1.eventually hmem_lo, htend1.eventually hmem_hi,
    Filter.eventually_gt_atTop (2 : ℝ)] with y hy_lo hy_hi hy2
  have hpos : 0 < y / Real.log y := div_pos (by linarith) (Real.log_pos (by linarith))
  exact ⟨(le_div_iff₀ hpos).mp hy_lo, (div_le_iff₀ hpos).mp hy_hi⟩

private lemma eventually_mul_rpow_log_le_half (α c : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, c * (Real.log x) ^ (1 / α) ≤ x / 2 := by
  let m : ℕ := Nat.ceil (1 / α) + 1
  have hlim := Real.tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero
  have hlim_le : ∀ᶠ x : ℝ in Filter.atTop,
      Real.log x ^ m / (1 * x + 0) ≤ 1 / (2 * (|c| + 1)) := by
    have hbound : Set.Iic ((1 : ℝ) / (2 * (|c| + 1))) ∈ nhds (0 : ℝ) :=
      Iic_mem_nhds (by positivity)
    exact hlim.eventually hbound
  filter_upwards [hlim_le, Filter.eventually_ge_atTop (Real.exp 1)] with x hx_rat hx_exp
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_exp
  have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx_exp
  have hm_ge : 1 / α ≤ (m : ℝ) := by
    have hceil := Nat.le_ceil (1 / α)
    have hsucc : (Nat.ceil (1 / α) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.le_succ (Nat.ceil (1 / α))
    exact hceil.trans hsucc
  have hrpow_le : (Real.log x) ^ (1 / α) ≤ Real.log x ^ m := by
    calc (Real.log x) ^ (1 / α) ≤ (Real.log x) ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hlog1 hm_ge
      _ = Real.log x ^ m := Real.rpow_natCast (Real.log x) m
  have hx_div : Real.log x ^ m ≤ x / (2 * (|c| + 1)) := by
    rw [one_mul, add_zero] at hx_rat
    exact (div_le_iff₀ hx_pos).mp hx_rat |>.trans_eq (by ring)
  calc c * (Real.log x) ^ (1 / α) ≤ (|c| + 1) * Real.log x ^ m := by
        have hc1_ge : c ≤ |c| + 1 := by linarith [le_abs_self c]
        exact mul_le_mul hc1_ge hrpow_le (Real.rpow_nonneg (by linarith) _) (by positivity)
    _ ≤ (|c| + 1) * (x / (2 * (|c| + 1))) :=
        mul_le_mul_of_nonneg_left hx_div (by positivity)
    _ = x / 2 := by
        have hc1_ne : |c| + 1 ≠ 0 := by positivity
        field_simp [hc1_ne]

private lemma eventually_rpow_le_div_log {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ x : ℝ in Filter.atTop,
      1 < x ^ δ ∧ x ^ δ ≤ (1 / 8) * (x / Real.log x) ∧ ⌊x ^ δ⌋₊ ≤ ⌊x / 2⌋₊ := by
  have hlt_o : Real.log =o[Filter.atTop] fun x : ℝ ↦ x ^ (1 - δ) :=
    isLittleO_log_rpow_atTop (sub_pos.mpr hδ1)
  have hratio : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 - δ))
      Filter.atTop (nhds 0) := hlt_o.tendsto_div_nhds_zero
  have hle_ev : ∀ᶠ x : ℝ in Filter.atTop, Real.log x / x ^ (1 - δ) ≤ 1 / 8 :=
    hratio.eventually (Iic_mem_nhds (by norm_num))
  have hxδ_gt1 : ∀ᶠ x : ℝ in Filter.atTop, 1 < x ^ δ :=
    (tendsto_rpow_atTop hδ0).eventually (Filter.eventually_gt_atTop 1)
  filter_upwards [hle_ev, hxδ_gt1, Filter.eventually_ge_atTop (Real.exp 1)] with
    x hx_rat hx1 hxe
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hxe
  have hrpow_pos : 0 < x ^ (1 - δ) := Real.rpow_pos_of_pos hx_pos (1 - δ)
  have hlog_le : Real.log x ≤ (1 / 8) * x ^ (1 - δ) :=
    (div_le_iff₀ hrpow_pos).mp hx_rat
  have hmul : x ^ δ * Real.log x ≤ (1 / 8) * x := by
    calc x ^ δ * Real.log x ≤ x ^ δ * ((1 / 8) * x ^ (1 - δ)) :=
          mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hx_pos.le δ)
      _ = (1 / 8) * (x ^ δ * x ^ (1 - δ)) := by ring
      _ = (1 / 8) * x := by
          rw [← Real.rpow_add hx_pos]
          simp
  have hxδ_div : x ^ δ ≤ (1 / 8) * (x / Real.log x) := by
    rw [mul_div_assoc', le_div_iff₀ (by linarith)]
    exact hmul
  have hxδ_half : x ^ δ ≤ x / 2 := by
    have hdiv_le : x / Real.log x ≤ x := div_le_self hx_pos.le hlog1
    linarith
  exact ⟨hx1, hxδ_div, Nat.floor_mono hxδ_half⟩

/-- **First moment lower bound** (`\label{eq18-3}` in `arXiv:2403.12874`):
under `0 < α` and `SatisfiesCCondition B`,
$\sum_{n \le x} f_\alpha(n) \gg_{c,\alpha} \frac{x}{\log x} \mathcal{B}((\log x)^{1 / \alpha})$. -/
theorem exists_sum_truncatedRepCount_ge {α : ℝ} (hα : 0 < α) {B : Set ℕ}
    (hC : SatisfiesCCondition B) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ x : ℝ in Filter.atTop,
      C₁ * (x / Real.log x) * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (truncatedRepCount α B n : ℝ) := by
  obtain ⟨c, hc0, hc1, C_c, hCc_pos, hCc_ev⟩ := satisfiesCCondition_iff B |>.mp hC
  let δ : ℝ := (c ^ α + 1) / 2
  have hca_pos : 0 < c ^ α := Real.rpow_pos_of_pos hc0 α
  have hca_lt1 : c ^ α < 1 := Real.rpow_lt_one hc0.le hc1 hα
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have hca_lt_δ : c ^ α < δ := by dsimp [δ]; linarith
  have hinvα_pos : 0 < 1 / α := one_div_pos.mpr hα
  have hc_lt_δ_rpow : c < δ ^ (1 / α) := by
    have hpow := Real.rpow_lt_rpow hca_pos.le hca_lt_δ hinvα_pos
    rwa [← Real.rpow_mul hc0.le, mul_one_div_cancel hα.ne', Real.rpow_one] at hpow
  have htend_log_rpow :
      Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ (1 / α)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hinvα_pos).comp Real.tendsto_log_atTop
  have hCc_ev' : ∀ᶠ x : ℝ in Filter.atTop,
      C_c * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ≤
        (countingFn B (c * (Real.log x) ^ (1 / α)) : ℝ) :=
    htend_log_rpow.eventually hCc_ev
  have hpnt_ev : ∀ᶠ x : ℝ in Filter.atTop,
      (3 / 8) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x / 2⌋₊ : ℝ) := by
    have hhalf_tend : Filter.Tendsto (fun x : ℝ ↦ x / 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    filter_upwards [hhalf_tend.eventually eventually_primeCounting_bounds,
      Filter.eventually_gt_atTop (2 : ℝ)] with x hx_bounds hx2
    have hlog_half_pos : 0 < Real.log (x / 2) := Real.log_pos (by linarith)
    have hlog_half_le : Real.log (x / 2) ≤ Real.log x :=
      Real.log_le_log (by linarith) (by linarith)
    have hdiv_ge : (1 / 2) * (x / Real.log x) ≤ (x / 2) / Real.log (x / 2) := by
      calc (1 / 2) * (x / Real.log x) = (x / 2) / Real.log x := by ring
        _ ≤ (x / 2) / Real.log (x / 2) :=
            div_le_div_of_nonneg_left (by linarith) hlog_half_pos hlog_half_le
    calc (3 / 8) * (x / Real.log x) = (3 / 4) * ((1 / 2) * (x / Real.log x)) := by ring
      _ ≤ (3 / 4) * ((x / 2) / Real.log (x / 2)) :=
          mul_le_mul_of_nonneg_left hdiv_ge (by norm_num)
      _ ≤ (Nat.primeCounting ⌊x / 2⌋₊ : ℝ) := hx_bounds.1
  refine ⟨(1 / 4) * C_c, by positivity, ?_⟩
  filter_upwards [hCc_ev', eventually_mul_rpow_log_le_half α c,
    eventually_rpow_le_div_log hδ0 hδ1, hpnt_ev, Filter.eventually_gt_atTop (2 : ℝ)] with
    x hCc_x hup_x ⟨hxδ1, hxδ_div, hfl_le⟩ hpnt_x hx2
  have hcomb := sum_truncatedRepCount_ge_of_bounds hα B hc0.le hc_lt_δ_rpow hδ0
    (by linarith) hxδ1 hup_x hfl_le
  have hpc_sub : (1 / 4) * (x / Real.log x) ≤
      ((Nat.primeCounting ⌊x / 2⌋₊ - Nat.primeCounting ⌊x ^ δ⌋₊ : ℕ) : ℝ) := by
    have hpc_mono : Nat.primeCounting ⌊x ^ δ⌋₊ ≤ Nat.primeCounting ⌊x / 2⌋₊ :=
      Nat.monotone_primeCounting hfl_le
    rw [Nat.cast_sub hpc_mono]
    have hpc_lo : ((Nat.primeCounting ⌊x ^ δ⌋₊ : ℕ) : ℝ) ≤ (1 / 8) * (x / Real.log x) :=
      (Nat.cast_le.mpr (primeCounting_le_self _)).trans
        ((Nat.floor_le (by linarith)).trans hxδ_div)
    linarith
  have hlog_x_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hdiv_nonneg : 0 ≤ x / Real.log x := div_nonneg (by linarith) hlog_x_pos.le
  calc (1 / 4 * C_c) * (x / Real.log x) * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ)
      = ((1 / 4) * (x / Real.log x)) * (C_c * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ)) := by
          ring
    _ ≤ ((Nat.primeCounting ⌊x / 2⌋₊ - Nat.primeCounting ⌊x ^ δ⌋₊ : ℕ) : ℝ) *
          (countingFn B (c * (Real.log x) ^ (1 / α)) : ℝ) :=
        mul_le_mul hpc_sub hCc_x (by positivity) (by positivity)
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (truncatedRepCount α B n : ℝ) := hcomb

/-! ### Second moment upper bound -/

private lemma sum_pair_prime_filter_card_le (S : Finset ℕ) (x : ℝ) :
    ∑ p ∈ S ×ˢ S,
      ((Finset.Icc 1 ⌊x⌋₊).filter fun n ↦
        p.1 ≤ n ∧ p.2 ≤ n ∧ (n - p.1).Prime ∧ (n - p.2).Prime).card ≤
      S.card * Nat.primeCounting ⌊x⌋₊ +
        2 * ∑ p ∈ (S ×ˢ S).filter (fun p ↦ p.1 < p.2),
            Nat.shiftedPrimePairCount x (p.2 - p.1) := by
  let I := Finset.Icc 1 ⌊x⌋₊
  let F : ℕ × ℕ → Finset ℕ := fun p ↦
    I.filter fun n ↦ p.1 ≤ n ∧ p.2 ≤ n ∧ (n - p.1).Prime ∧ (n - p.2).Prime
  let D := (S ×ˢ S).filter (fun p ↦ p.1 = p.2)
  let U := (S ×ˢ S).filter (fun p ↦ p.1 < p.2)
  let L := (S ×ˢ S).filter (fun p ↦ p.2 < p.1)
  have hsplit : ∑ p ∈ S ×ˢ S, (F p).card =
      (∑ p ∈ D, (F p).card) + (∑ p ∈ U, (F p).card) + (∑ p ∈ L, (F p).card) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun p ↦ p.1 = p.2)
      (fun p ↦ (F p).card)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not
      ((S ×ˢ S).filter (fun p ↦ ¬ p.1 = p.2)) (fun p ↦ p.1 < p.2)
      (fun p ↦ (F p).card)).symm
    have hU_eq : ((S ×ˢ S).filter (fun p ↦ ¬ p.1 = p.2)).filter (fun p ↦ p.1 < p.2) = U := by
      ext p
      simp only [U, Finset.mem_filter]
      exact ⟨fun ⟨⟨hp, _⟩, hlt⟩ ↦ ⟨hp, hlt⟩, fun ⟨hp, hlt⟩ ↦ ⟨⟨hp, by omega⟩, hlt⟩⟩
    have hL_eq : ((S ×ˢ S).filter (fun p ↦ ¬ p.1 = p.2)).filter (fun p ↦ ¬ p.1 < p.2) = L := by
      ext p
      simp only [L, Finset.mem_filter]
      exact ⟨fun ⟨⟨hp, _⟩, _⟩ ↦ ⟨hp, by omega⟩, fun ⟨hp, _⟩ ↦ ⟨⟨hp, by omega⟩, by omega⟩⟩
    rw [hU_eq, hL_eq] at h2
    change ∑ p ∈ S ×ˢ S, (F p).card =
        (∑ p ∈ D, (F p).card) +
          ∑ p ∈ (S ×ˢ S).filter (fun p ↦ ¬ p.1 = p.2), (F p).card at h1
    linarith
  have hdiag : ∑ p ∈ D, (F p).card ≤ S.card * Nat.primeCounting ⌊x⌋₊ := by
    have hfiber : ∀ p ∈ D, (F p).card ≤ Nat.primeCounting ⌊x⌋₊ := by
      intro p _
      rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      refine Finset.card_le_card_of_injOn (fun n ↦ n - p.1) ?_ ?_
      · intro n hn
        simp only [F, I, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
        have hlt : n - p.1 < ⌊x⌋₊ + 1 := by omega
        exact Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hn.2.2.2.1⟩)
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [F, Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
        dsimp only at heq
        have h1 : p.1 ≤ n₁ := hn₁.2.1
        have h2 : p.1 ≤ n₂ := hn₂.2.1
        omega
    have hD_card : D.card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun p ↦ p.1) ?_ ?_
      · intro p hp
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        have heq₁ : a₁ = b₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
        have heq₂ : a₂ = b₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
        dsimp only at heq
        exact Prod.ext heq (by omega)
    calc ∑ p ∈ D, (F p).card ≤ ∑ _p ∈ D, Nat.primeCounting ⌊x⌋₊ := Finset.sum_le_sum hfiber
      _ = D.card * Nat.primeCounting ⌊x⌋₊ := by simp
      _ ≤ S.card * Nat.primeCounting ⌊x⌋₊ := Nat.mul_le_mul_right _ hD_card
  have hU_bound : ∑ p ∈ U, (F p).card ≤ ∑ p ∈ U, Nat.shiftedPrimePairCount x (p.2 - p.1) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    rw [Nat.shiftedPrimePairCount_def]
    refine Finset.card_le_card_of_injOn (fun n ↦ n - p.2) ?_ ?_
    · intro n hn
      simp only [F, I, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      rcases hn with ⟨⟨_, hnx⟩, hp1n, hp2n, hpr1, hpr2⟩
      have heq_sub : n - p.2 + (p.2 - p.1) = n - p.1 := by omega
      have hle_sub : n - p.2 ≤ ⌊x⌋₊ := by omega
      have hle_add : n - p.2 + (p.2 - p.1) ≤ ⌊x⌋₊ := by omega
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hpr2.one_le, hle_sub⟩, hpr2, hle_add, heq_sub ▸ hpr1⟩)
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [F, Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
      dsimp only at heq
      have h1 : p.2 ≤ n₁ := hn₁.2.2.1
      have h2 : p.2 ≤ n₂ := hn₂.2.2.1
      omega
  have hL_eq : ∑ p ∈ L, (F p).card = ∑ p ∈ U, (F p).card := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · rintro ⟨a, b⟩ hmem
      rw [Finset.mem_filter, Finset.mem_product] at hmem
      exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem.1.2, hmem.1.1⟩, hmem.2⟩,
        rfl⟩
    · intro p _
      congr 1; ext n; simp only [F, Finset.mem_filter]; tauto
  calc ∑ p ∈ S ×ˢ S, (F p).card
      = (∑ p ∈ D, (F p).card) + (∑ p ∈ U, (F p).card) + (∑ p ∈ L, (F p).card) := hsplit
    _ = (∑ p ∈ D, (F p).card) + 2 * (∑ p ∈ U, (F p).card) := by rw [hL_eq]; ring
    _ ≤ S.card * Nat.primeCounting ⌊x⌋₊ +
          2 * ∑ p ∈ U, Nat.shiftedPrimePairCount x (p.2 - p.1) := by gcongr

private lemma sum_truncatedRepCount_sq_le_add_shiftedPrimePairCount
    {α : ℝ} (hα : 0 < α) (B : Set ℕ) [DecidablePred (· ∈ B)] {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (truncatedRepCount α B n : ℝ) ^ 2 ≤
      (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) * (Nat.primeCounting ⌊x⌋₊ : ℝ) +
        2 * ∑ b ∈ ((Finset.Icc 1 ⌊(Real.log x) ^ (1 / α)⌋₊).filter (· ∈ B) ×ˢ
              (Finset.Icc 1 ⌊(Real.log x) ^ (1 / α)⌋₊).filter (· ∈ B)).filter
              (fun p ↦ p.1 < p.2),
            (Nat.shiftedPrimePairCount x (b.2 - b.1) : ℝ) := by
  classical
  have hx0 : 0 ≤ x := by linarith
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hinvα0 : 0 ≤ 1 / α := (one_div_pos.mpr hα).le
  have hrpow0 : 0 ≤ (Real.log x) ^ (1 / α) := Real.rpow_nonneg hlogx0 (1 / α)
  let I := Finset.Icc 1 ⌊x⌋₊
  let B_x := (Finset.Icc 1 ⌊(Real.log x) ^ (1 / α)⌋₊).filter (· ∈ B)
  let T : ℕ → Finset ℕ := fun n ↦
    (Finset.Icc 1 n).filter fun b ↦
      b ∈ B ∧ (b : ℝ) < (Real.log (n : ℝ)) ^ (1 / α) ∧ ∃ p : ℕ, p.Prime ∧ n = p + b
  let F : ℕ × ℕ → Finset ℕ := fun p ↦
    I.filter fun n ↦ p.1 ≤ n ∧ p.2 ≤ n ∧ (n - p.1).Prime ∧ (n - p.2).Prime
  have hmaps : ∀ np ∈ I.sigma (fun n ↦ T n ×ˢ T n),
      (⟨np.2, np.1⟩ : Σ p : ℕ × ℕ, ℕ) ∈ (B_x ×ˢ B_x).sigma F := by
    rintro ⟨n, ⟨b₁, b₂⟩⟩ hmem
    rw [Finset.mem_sigma, Finset.mem_product] at hmem
    rcases hmem with ⟨hnI, hb₁T, hb₂T⟩
    have hn_le_x : (n : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hnI).2).trans (Nat.floor_le hx0)
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnI).1
    have hlogn0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hlogn_le : Real.log (n : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast hn1) hn_le_x
    have hrpow_le : (Real.log (n : ℝ)) ^ (1 / α) ≤ (Real.log x) ^ (1 / α) :=
      Real.rpow_le_rpow hlogn0 hlogn_le hinvα0
    have hmem_Bx : ∀ {b : ℕ}, b ∈ T n → b ∈ B_x ∧ b ≤ n ∧ (n - b).Prime := by
      intro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb
      rcases hb with ⟨⟨hb1, hbn⟩, hbB, hblog, p, hp, hsum⟩
      have hb_le_x : (b : ℝ) ≤ (Real.log x) ^ (1 / α) := hblog.le.trans hrpow_le
      have hb_Bx : b ∈ B_x := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hb1, (Nat.le_floor_iff hrpow0).mpr hb_le_x⟩, hbB⟩
      have hsub : n - b = p := by omega
      exact ⟨hb_Bx, hbn, hsub ▸ hp⟩
    obtain ⟨hb₁_Bx, hb₁_n, hp₁⟩ := hmem_Bx hb₁T
    obtain ⟨hb₂_Bx, hb₂_n, hp₂⟩ := hmem_Bx hb₂T
    exact Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hb₁_Bx, hb₂_Bx⟩,
      Finset.mem_filter.mpr ⟨hnI, hb₁_n, hb₂_n, hp₁, hp₂⟩⟩
  have hinj : Set.InjOn (fun np : (Σ _ : ℕ, ℕ × ℕ) ↦ (⟨np.2, np.1⟩ : Σ _ : ℕ × ℕ, ℕ))
      (I.sigma (fun n ↦ T n ×ˢ T n) : Finset (Σ _ : ℕ, ℕ × ℕ)) := by
    rintro ⟨n₁, p₁⟩ _ ⟨n₂, p₂⟩ _ heq
    simp only [Sigma.mk.inj_iff] at heq
    obtain ⟨hp_eq, hn_eq⟩ := heq
    have hp_eq' : p₁ = p₂ := by simpa using hp_eq
    subst hp_eq'
    have hn_eq' : n₁ = n₂ := by simpa using hn_eq
    subst hn_eq'
    rfl
  have hsum_K : ∑ n ∈ I, truncatedRepCount α B n ^ 2 ≤
      ∑ p ∈ B_x ×ˢ B_x, (F p).card := by
    have h1 : (I.sigma (fun n ↦ T n ×ˢ T n)).card ≤ ((B_x ×ˢ B_x).sigma F).card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    rw [Finset.card_sigma, Finset.card_sigma] at h1
    refine le_trans ?_ h1
    refine le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
    rw [truncatedRepCount_def, sq, Finset.card_product]
  have hnat := hsum_K.trans (sum_pair_prime_filter_card_le B_x x)
  have hcast : ((∑ n ∈ I, truncatedRepCount α B n ^ 2 : ℕ) : ℝ) ≤
      ((B_x.card * Nat.primeCounting ⌊x⌋₊ +
        2 * ∑ p ∈ (B_x ×ˢ B_x).filter (fun p ↦ p.1 < p.2),
          Nat.shiftedPrimePairCount x (p.2 - p.1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hBx_eq : B_x.card = countingFn B ((Real.log x) ^ (1 / α)) := (countingFn_def B _).symm
  have hU_eq : (B_x ×ˢ B_x).filter (fun p ↦ p.1 < p.2) =
      ((Finset.Icc 1 ⌊(Real.log x) ^ (1 / α)⌋₊).filter (· ∈ B) ×ˢ
        (Finset.Icc 1 ⌊(Real.log x) ^ (1 / α)⌋₊).filter (· ∈ B)).filter (fun p ↦ p.1 < p.2) := by
    congr 1
  push_cast [hBx_eq] at hcast
  simpa only [← hU_eq] using hcast

private lemma eventually_countingFn_rpow_ge_mul_log {α : ℝ} (hα : 0 < α) {B : Set ℕ}
    (hB : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop, C * x ^ α ≤ (countingFn B x : ℝ)) :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ᶠ x : ℝ in Filter.atTop,
      C_B * Real.log x ≤ (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) := by
  obtain ⟨C_B, hCB_pos, hCB_ev⟩ := hB
  have htend_log_rpow :
      Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ (1 / α)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hα)).comp Real.tendsto_log_atTop
  refine ⟨C_B, hCB_pos, ?_⟩
  filter_upwards [htend_log_rpow.eventually hCB_ev,
    Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hrpow_id : ((Real.log x) ^ (1 / α)) ^ α = Real.log x := by
    rw [← Real.rpow_mul hlog0, one_div_mul_cancel hα.ne', Real.rpow_one]
  rwa [hrpow_id] at hx

private lemma log_log_add_two_le_two_mul_log_log_log {α x : ℝ} {h : ℕ}
    (hh1 : 1 ≤ h) (hh_le : (h : ℝ) ≤ (Real.log x) ^ (1 / α))
    (hlogx_pos : 0 < Real.log x) (hrpow2 : 2 ≤ (Real.log x) ^ (1 / α))
    (hquad : Real.log 2 + (1 / α) * Real.log (Real.log x) ≤ (Real.log (Real.log x)) ^ 2) :
    Real.log (Real.log ((h : ℝ) + 2)) ≤ 2 * Real.log (Real.log (Real.log x)) := by
  have hh_ge3 : (3 : ℝ) ≤ (h : ℝ) + 2 := by
    have h1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    linarith
  have hlog_h2_pos : 0 < Real.log ((h : ℝ) + 2) := Real.log_pos (by linarith)
  have hh2_le : (h : ℝ) + 2 ≤ 2 * (Real.log x) ^ (1 / α) := by linarith
  have hlog_h2_le : Real.log ((h : ℝ) + 2) ≤ (Real.log (Real.log x)) ^ 2 := by
    calc Real.log ((h : ℝ) + 2)
        ≤ Real.log (2 * (Real.log x) ^ (1 / α)) :=
          Real.log_le_log (by linarith) hh2_le
      _ = Real.log 2 + (1 / α) * Real.log (Real.log x) := by
          rw [Real.log_mul (by norm_num) (by linarith), Real.log_rpow hlogx_pos]
      _ ≤ (Real.log (Real.log x)) ^ 2 := hquad
  have h1 := Real.log_le_log hlog_h2_pos hlog_h2_le
  rwa [Real.log_pow, Nat.cast_ofNat] at h1

/-- **Second moment upper bound** (`\label{equation-18-4}` in `arXiv:2403.12874`):
under `0 < α` and $\mathcal{B}(x) \gg x^\alpha$,
$\sum_{n \le x} f_\alpha(n)^2 \ll \frac{x \log\log\log x}{(\log x)^2}
\mathcal{B}((\log x)^{1 / \alpha})^2$. -/
theorem exists_sum_truncatedRepCount_sq_le {α : ℝ} (hα : 0 < α) {B : Set ℕ}
    (hB : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop, C * x ^ α ≤ (countingFn B x : ℝ)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ x : ℝ in Filter.atTop,
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (truncatedRepCount α B n : ℝ) ^ 2 ≤
        C₂ * (x * Real.log (Real.log (Real.log x)) / (Real.log x) ^ 2) *
          (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ^ 2 := by
  classical
  obtain ⟨C_B, hCB_pos, hCB_log_ev⟩ := eventually_countingFn_rpow_ge_mul_log hα hB
  obtain ⟨C_sieve, hCs_pos, hCs_ev⟩ := Nat.exists_shiftedPrimePairCount_le_mul_log_log
  have htend_log_rpow :
      Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ (1 / α)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hα)).comp Real.tendsto_log_atTop
  have htend_ll : Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have htend_lll :
      Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp htend_ll
  refine ⟨2 / C_B + 4 * C_sieve, by positivity, ?_⟩
  filter_upwards [hCB_log_ev, eventually_primeCounting_bounds,
    htend_log_rpow.eventually (Filter.eventually_ge_atTop 2),
    htend_ll.eventually (Filter.eventually_ge_atTop (max (2 / α) 2)),
    htend_lll.eventually (Filter.eventually_ge_atTop 1),
    Filter.eventually_ge_atTop (3 : ℝ)] with
    x hCB_x hpnt_bounds hrpow2 hll_big hlll1 hx3
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hll_ge2 : 2 ≤ Real.log (Real.log x) := (le_max_right _ _).trans hll_big
  have hll_ge_a : 2 / α ≤ Real.log (Real.log x) := (le_max_left _ _).trans hll_big
  have hlogx_gt1 : 1 < Real.log x := by
    by_contra hle
    push Not at hle
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hll_nonpos : Real.log (Real.log x) ≤ 0 := Real.log_nonpos hlogx_pos.le hle
    linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hcomb := sum_truncatedRepCount_sq_le_add_shiftedPrimePairCount hα B hx1
  let B_x := (Finset.Icc 1 ⌊(Real.log x) ^ (1 / α)⌋₊).filter (· ∈ B)
  let U := (B_x ×ˢ B_x).filter (fun p ↦ p.1 < p.2)
  have hquad_bound : Real.log 2 + (1 / α) * Real.log (Real.log x) ≤
      (Real.log (Real.log x)) ^ 2 := by
    have hexp2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have h1 : Real.log 2 < 2 := by
      have hlt : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp2
      linarith
    have h2 : (1 / 2 : ℝ) * (Real.log (Real.log x)) ^ 2 ≥ 2 := by nlinarith
    have hmul : (2 / α) * Real.log (Real.log x) ≤ (Real.log (Real.log x)) ^ 2 := by nlinarith
    have hhalf : (1 / α) * Real.log (Real.log x) =
        (1 / 2 : ℝ) * ((2 / α) * Real.log (Real.log x)) := by ring
    linarith
  let factor : ℝ := x * Real.log (Real.log (Real.log x)) / (Real.log x) ^ 2
  have hfactor_nn : 0 ≤ factor := by dsimp [factor]; positivity
  have hpair_bound : ∀ p ∈ U,
      (Nat.shiftedPrimePairCount x (p.2 - p.1) : ℝ) ≤ 2 * C_sieve * factor := by
    intro p hp
    have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hp2_mem : p.2 ∈ B_x := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    have hp2_le : p.2 ≤ ⌊(Real.log x) ^ (1 / α)⌋₊ :=
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2_mem).1).2
    have hh1 : 1 ≤ p.2 - p.1 := by omega
    have hh_le_rpow : ((p.2 - p.1 : ℕ) : ℝ) ≤ (Real.log x) ^ (1 / α) :=
      (Nat.cast_le.mpr (Nat.sub_le p.2 p.1)).trans
        ((Nat.cast_le.mpr hp2_le).trans (Nat.floor_le (by linarith)))
    have hll_h2_le := log_log_add_two_le_two_mul_log_log_log
      hh1 hh_le_rpow hlogx_pos hrpow2 hquad_bound
    have hsieve := hCs_ev hh1 hx3
    have hratio_nn : 0 ≤ C_sieve * (x / (Real.log x) ^ 2) := by positivity
    calc (Nat.shiftedPrimePairCount x (p.2 - p.1) : ℝ)
        ≤ C_sieve * (x / (Real.log x) ^ 2) *
            Real.log (Real.log (((p.2 - p.1 : ℕ) : ℝ) + 2)) := hsieve
      _ ≤ C_sieve * (x / (Real.log x) ^ 2) * (2 * Real.log (Real.log (Real.log x))) :=
          mul_le_mul_of_nonneg_left hll_h2_le hratio_nn
      _ = 2 * C_sieve * factor := by dsimp [factor]; ring
  have hU_card : (U.card : ℝ) ≤ (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ^ 2 := by
    have hsub : U.card ≤ (B_x ×ˢ B_x).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_product, ← sq] at hsub
    have hBx_eq : B_x.card = countingFn B ((Real.log x) ^ (1 / α)) := (countingFn_def B _).symm
    rw [hBx_eq] at hsub
    exact_mod_cast hsub
  have hoff_diag : 2 * ∑ p ∈ U, (Nat.shiftedPrimePairCount x (p.2 - p.1) : ℝ) ≤
      4 * C_sieve * factor * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ^ 2 := by
    have hsum_le : ∑ p ∈ U, (Nat.shiftedPrimePairCount x (p.2 - p.1) : ℝ) ≤
        (U.card : ℝ) * (2 * C_sieve * factor) := by
      calc ∑ p ∈ U, (Nat.shiftedPrimePairCount x (p.2 - p.1) : ℝ)
          ≤ ∑ _p ∈ U, (2 * C_sieve * factor) := Finset.sum_le_sum hpair_bound
        _ = (U.card : ℝ) * (2 * C_sieve * factor) := by simp
    have hcoef_nn : 0 ≤ 2 * C_sieve * factor := by positivity
    calc 2 * ∑ p ∈ U, (Nat.shiftedPrimePairCount x (p.2 - p.1) : ℝ)
        ≤ 2 * ((U.card : ℝ) * (2 * C_sieve * factor)) := by gcongr
      _ ≤ 2 * ((countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ^ 2 * (2 * C_sieve * factor)) := by
          gcongr
      _ = 4 * C_sieve * factor * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ^ 2 := by ring
  have hdiag : (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) * (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
      (2 / C_B) * factor * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ^ 2 := by
    have hlog_le_B : Real.log x ≤ (1 / C_B) * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) := by
      calc Real.log x = (1 / C_B) * (C_B * Real.log x) := by field_simp [hCB_pos.ne']
        _ ≤ (1 / C_B) * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) :=
            mul_le_mul_of_nonneg_left hCB_x (by positivity)
    have hBx_nn : 0 ≤ (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) := Nat.cast_nonneg _
    have h1 : (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) * (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
        (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) * (2 * (x / Real.log x)) :=
      mul_le_mul_of_nonneg_left hpnt_bounds.2 hBx_nn
    have h2 : (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) * (2 * (x / Real.log x)) =
        2 * (x / (Real.log x) ^ 2) *
          (Real.log x * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ)) := by
      field_simp [hlogx_pos.ne']
    have h3 : 2 * (x / (Real.log x) ^ 2) *
          (Real.log x * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ)) ≤
        2 * factor * ((1 / C_B) * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ^ 2) := by
      have hmul1 : x / (Real.log x) ^ 2 ≤ factor := by
        dsimp [factor]
        gcongr
        exact le_mul_of_one_le_right hx0 hlll1
      have hmul2 : Real.log x * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ≤
          (1 / C_B) * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ^ 2 := by
        calc Real.log x * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ)
            ≤ ((1 / C_B) * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ)) *
                (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) :=
              mul_le_mul_of_nonneg_right hlog_le_B hBx_nn
          _ = (1 / C_B) * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ^ 2 := by ring
      refine mul_le_mul (mul_le_mul_of_nonneg_left hmul1 (by norm_num)) hmul2 ?_ ?_
      · exact mul_nonneg hlogx_pos.le hBx_nn
      · positivity
    have h4 : 2 * factor * ((1 / C_B) * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ^ 2) =
        (2 / C_B) * factor * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ^ 2 := by
      ring
    exact h1.trans (h2 ▸ h3.trans_eq h4)
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (truncatedRepCount α B n : ℝ) ^ 2
      ≤ (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) * (Nat.primeCounting ⌊x⌋₊ : ℝ) +
          2 * ∑ p ∈ U, (Nat.shiftedPrimePairCount x (p.2 - p.1) : ℝ) := hcomb
    _ ≤ (2 / C_B) * factor * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ^ 2 +
        4 * C_sieve * factor * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ^ 2 :=
        add_le_add hdiag hoff_diag
    _ = (2 / C_B + 4 * C_sieve) * factor *
          (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ^ 2 := by ring

/-! ### Theorem 1 and negative resolution of Problem 1 -/

/-- **Theorem 1** (`\label{th1}` in `arXiv:2403.12874`): for any $\alpha > 0$ and any subset
$B \subseteq \mathbb{N}$ satisfying the $c$-condition and $\mathcal{B}(x) \gg x^\alpha$, the
Romanoff sumset satisfies $\mathcal{S}(x) \gg x / \log\log\log x$. -/
theorem theorem_1 {α : ℝ} (hα : 0 < α) {B : Set ℕ} (hC : SatisfiesCCondition B)
    (hB : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop, C * x ^ α ≤ (countingFn B x : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
      C * (x / Real.log (Real.log (Real.log x))) ≤ (countingFn (sumset B) x : ℝ) := by
  obtain ⟨C₁, hC₁_pos, h1_ev⟩ := exists_sum_truncatedRepCount_ge hα hC
  obtain ⟨C₂, hC₂_pos, h2_ev⟩ := exists_sum_truncatedRepCount_sq_le hα hB
  obtain ⟨C_B, hCB_pos, hCB_log_ev⟩ := eventually_countingFn_rpow_ge_mul_log hα hB
  have htend_lll :
      Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  refine ⟨C₁ ^ 2 / C₂, by positivity, ?_⟩
  filter_upwards [h1_ev, h2_ev, hCB_log_ev,
    htend_lll.eventually (Filter.eventually_gt_atTop (0 : ℝ)),
    Filter.eventually_gt_atTop (2 : ℝ)] with x h1 h2 hCB_x hlll_pos hx2
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hBx_pos : 0 < (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) :=
    lt_of_lt_of_le (mul_pos hCB_pos hlog_pos) hCB_x
  have hcs := sq_sum_truncatedRepCount_le_sum_sq_mul_truncatedSumsetCount α B x
  have hsq_lo : (C₁ * (x / Real.log x) * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ)) ^ 2 ≤
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (truncatedRepCount α B n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have hS_nn : 0 ≤ (truncatedSumsetCount α B x : ℝ) := Nat.cast_nonneg _
  have hchain :
      (C₁ * (x / Real.log x) * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ)) ^ 2 ≤
        (C₂ * (x * Real.log (Real.log (Real.log x)) / (Real.log x) ^ 2) *
          (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ^ 2) *
          (truncatedSumsetCount α B x : ℝ) :=
    hsq_lo.trans (hcs.trans (mul_le_mul_of_nonneg_right h2 hS_nn))
  have hden_pos : 0 < C₂ * (x * Real.log (Real.log (Real.log x)) / (Real.log x) ^ 2) *
      (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ^ 2 := by
    positivity
  have hSα_ge : (C₁ ^ 2 / C₂) * (x / Real.log (Real.log (Real.log x))) ≤
      (truncatedSumsetCount α B x : ℝ) := by
    calc (C₁ ^ 2 / C₂) * (x / Real.log (Real.log (Real.log x)))
        = (C₁ * (x / Real.log x) * (countingFn B ((Real.log x) ^ (1 / α)) : ℝ)) ^ 2 /
            (C₂ * (x * Real.log (Real.log (Real.log x)) / (Real.log x) ^ 2) *
              (countingFn B ((Real.log x) ^ (1 / α)) : ℝ) ^ 2) := by
          field_simp [hC₂_pos.ne', hx_pos.ne', hlog_pos.ne', hlll_pos.ne', hBx_pos.ne']
      _ ≤ (truncatedSumsetCount α B x : ℝ) := (div_le_iff₀' hden_pos).mpr hchain
  have hdom : (truncatedSumsetCount α B x : ℝ) ≤ (countingFn (sumset B) x : ℝ) :=
    Nat.cast_le.mpr (truncatedSumsetCount_le_countingFn_sumset α B x)
  exact hSα_ge.trans hdom

/-- **Negative resolution of Problem 1** (`\label{p1}` in `arXiv:2403.12874`): there do not
exist $\alpha > 0$ and $B \subseteq \mathbb{N}$ satisfying the $c$-condition with
$\mathcal{B}(x) \gg x^\alpha$ and $\mathcal{S}(x) \ll x / \log\log x$. -/
theorem not_yangChenProblem1 : ¬ YangChenProblem1 := by
  rw [yangChenProblem1_iff]
  rintro ⟨α, hα, B, hC, hB, C', hC'_pos, hS_ev⟩
  obtain ⟨C, hC_pos, hlo_ev⟩ := theorem_1 hα hC hB
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp hlo_ev
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp hS_ev
  let t : ℝ := max 4 (max (max M₁ M₂) ((2 * C' / C + 1) ^ 2))
  let x : ℝ := Real.exp (Real.exp t)
  have ht4 : 4 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := by linarith
  have hexpt : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hx_ge_t : t ≤ x := by
    have : Real.exp t ≤ Real.exp (Real.exp t) := by linarith [Real.add_one_le_exp (Real.exp t)]
    exact hexpt.trans this
  have hx_ge_M₁ : M₁ ≤ x := (le_trans (le_max_left _ _) (le_max_left _ _)).trans
    ((le_max_right 4 _).trans hx_ge_t)
  have hx_ge_M₂ : M₂ ≤ x := (le_trans (le_max_right _ _) (le_max_left _ _)).trans
    ((le_max_right 4 _).trans hx_ge_t)
  have hlo := hM₁ x hx_ge_M₁
  have hhi := hM₂ x hx_ge_M₂
  have hllx : Real.log (Real.log x) = t := by
    simp [x]
  have hlllx : Real.log (Real.log (Real.log x)) = Real.log t := by
    rw [hllx]
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hx_pos : 0 < x := Real.exp_pos _
  rw [hlllx] at hlo
  rw [hllx] at hhi
  have hineq : C * (x / Real.log t) ≤ C' * (x / t) := hlo.trans hhi
  have hmul : C * t ≤ C' * Real.log t := by
    have h1 : C * (x / Real.log t) * (t * Real.log t) ≤ C' * (x / t) * (t * Real.log t) :=
      mul_le_mul_of_nonneg_right hineq (mul_pos ht_pos hlogt_pos).le
    have h2 : C * (x / Real.log t) * (t * Real.log t) = x * (C * t) := by
      field_simp [hlogt_pos.ne']
    have h3 : C' * (x / t) * (t * Real.log t) = x * (C' * Real.log t) := by
      field_simp [ht_pos.ne']
    rw [h2, h3] at h1
    exact le_of_mul_le_mul_left h1 hx_pos
  have hlogt_sqrt : Real.log t ≤ 2 * Real.sqrt t := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)
    have h2 : Real.log (Real.sqrt t) = Real.log t / 2 := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow ht_pos]
      ring
    linarith
  have hsqrt_gt : 2 * C' / C < Real.sqrt t := by
    have hsq : (2 * C' / C + 1) ^ 2 ≤ t := (le_max_right _ _).trans (le_max_right 4 _)
    have h1 : 2 * C' / C + 1 ≤ Real.sqrt t := by
      calc 2 * C' / C + 1 = Real.sqrt ((2 * C' / C + 1) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt hsq
    linarith
  have hsqrt_mul : 2 * C' * Real.sqrt t < C * t := by
    have h1 : 2 * C' < C * Real.sqrt t := (div_lt_iff₀' hC_pos).mp hsqrt_gt
    have h2 : 2 * C' * Real.sqrt t < C * (Real.sqrt t * Real.sqrt t) := by
      have := mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr ht_pos)
      linarith
    rwa [Real.mul_self_sqrt ht_pos.le] at h2
  have hcontra : C * t ≤ 2 * C' * Real.sqrt t := by
    linarith [mul_le_mul_of_nonneg_left hlogt_sqrt hC'_pos.le]
  linarith

/-- Intended-domain joint-satisfiability witness instantiating `theorem_1` at
$\alpha = 1/2$ and $B = \{n \in \mathbb{N} : \mathrm{Even}(n)\}$. -/
theorem theorem_1_even_witness :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
      C * (x / Real.log (Real.log (Real.log x))) ≤
        (countingFn (sumset {n : ℕ | Even n}) x : ℝ) := by
  have hB : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
      C * x ^ (1 / 2 : ℝ) ≤ (countingFn {n : ℕ | Even n} x : ℝ) := by
    obtain ⟨c, hc0, hev⟩ := hasPositiveLowerDensity_iff _ |>.mp hasPositiveLowerDensity_even
    refine ⟨c, hc0, ?_⟩
    filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hrpow : x ^ (1 / 2 : ℝ) ≤ x := by
      calc x ^ (1 / 2 : ℝ) ≤ x ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x := Real.rpow_one x
    exact (mul_le_mul_of_nonneg_left hrpow hc0.le).trans hx
  exact theorem_1 (by norm_num : (0 : ℝ) < 1 / 2) satisfiesCCondition_even hB

end Papers.arxiv_2403_12874
