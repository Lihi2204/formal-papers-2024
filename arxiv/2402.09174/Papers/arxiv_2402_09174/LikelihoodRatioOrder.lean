module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amarjit Kundu, Shovan Chowdhury, Bidhan
   Modok, "Stochastic Comparisons of Random Extremes from non-identical Random Variables",
   arXiv:2402.09174, https://arxiv.org/abs/2402.09174. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09174.Defs
public import Papers.arxiv_2402_09174.VariationDiminishing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 3.2 (Part 2): Likelihood Ratio Comparisons of Random Extremes

Formalizes the likelihood-ratio comparison theorems and illustrative examples of Section 3.2
(lines 377–480) of Amarjit Kundu, Shovan Chowdhury, and Bidhan Modok, *"Stochastic Comparisons of
Random Extremes from Non-Identical Random Variables"* (`arXiv:2402.09174`):

- **Theorem 3.5 (`\label{th5}`, `theorem3_5_randomMin_likelihoodRatioGe_on`,
  `theorem3_5_randomMin_likelihoodRatioGe`)**: Preservation of reverse likelihood ratio dominance
  $X_{1:n} \ge_{lr} Y_{1:n} \implies X_{1:N} \ge_{lr} Y_{1:N}$ for sample minima of random sample
  size $N$ when $g_{1:n}(x) / f_{1:n}(x)$ is increasing in $n$ and $X_{1:n_1} \ge_{lr} X_{1:n_2}$
  for $n_1 \le n_2$.
- **Example 6 (`\label{figure2.1}`, lines 401–440)**:
  Complete analytical verification of the location-shifted Weibull minimum example with
  $\bar F(x) = e^{-0.2 x^{0.6}}$, $\alpha_i = 0.1 i - 0.05$, $\beta_i = 0.1 i$ ($i = 1, \dots, 5$),
  and $p(3) = 1/5$, $p(4) = 2/5$, $p(5) = 2/5$.
- **Theorem 3.6 (`\label{th6}`, `theorem3_6_randomMin_likelihoodRatioLe_on`,
  `theorem3_6_randomMin_likelihoodRatioLe`)**: Preservation of $X_{1:n} \le_{lr} Y_{1:n} \implies
  X_{1:N} \le_{lr} Y_{1:N}$ for sample minima when $g_{1:n}(x) / f_{1:n}(x)$ is decreasing in $n$.
- **Theorem 3.7 (`\label{th7}`, `theorem3_7_randomMax_likelihoodRatioLe_on`,
  `theorem3_7_randomMax_likelihoodRatioLe`)**: Preservation of $X_{n:n} \le_{lr} Y_{n:n} \implies
  X_{N:N} \le_{lr} Y_{N:N}$ for sample maxima when $g_{n:n}(x) / f_{n:n}(x)$ is increasing in $n$
  and $X_{n_1:n_1} \le_{lr} X_{n_2:n_2}$ for $n_1 \le n_2$.
- **Theorem 3.8 (`\label{th8}`, `theorem3_8_randomMax_likelihoodRatioGe_on`,
  `theorem3_8_randomMax_likelihoodRatioGe`, and `counterexample_theorem3_8_literal`)**:
  Preservation of $X_{n:n} \ge_{lr} Y_{n:n} \implies X_{N:N} \ge_{lr} Y_{N:N}$ for sample maxima
  when $g_{n:n}(x) / f_{n:n}(x)$ is decreasing in $n$ and $X_{n_1:n_1} \le_{lr} X_{n_2:n_2}$ for
  $n_1 \le n_2$, together with a genuine-carrier order-statistic counterexample to the literal
  printed typos ($X_{n_1:n_1} \le_{lr} Y_{n_2:n_2}$ and $X_{n:n} \ge_{lr} X_{n:n}$) in line 477.
-/

public section

namespace Papers.arxiv_2402_09174

open MeasureTheory ProbabilityTheory Set Filter Real

/-! ## Auxiliary Mixture Lemmas and Nonnegative-Weight Series Sign-Change Properties -/

/-- Dual ratio characterization of `LikelihoodRatioLeOn fY fX S` ($X \ge_{lr} Y$) when $f_X > 0$
and $f_Y \ge 0$ on $S$: $Y \le_{lr} X$ holds if and only if $t \mapsto f_Y(t) / f_X(t)$ is
decreasing (`AntitoneOn`) on $S$. -/
theorem likelihoodRatioGeOn_iff_antitoneOn_div_of_nonneg {fX fY : ℝ → ℝ} {S : Set ℝ}
    (hfX : ∀ x ∈ S, 0 < fX x) (hfY : ∀ x ∈ S, 0 ≤ fY x) :
    LikelihoodRatioLeOn fY fX S ↔ AntitoneOn (fun t ↦ fY t / fX t) S := by
  rw [likelihoodRatioLeOn_iff]
  refine ⟨fun ⟨_, _, hmul⟩ s hs t ht hst ↦ ?_, fun hanti ↦ ?_⟩
  · rw [div_le_div_iff₀ (hfX t ht) (hfX s hs)]
    linarith [hmul hs ht hst]
  · refine ⟨hfY, fun x hx ↦ le_of_lt (hfX x hx), fun s hs t ht hst ↦ ?_⟩
    have hdiv := hanti hs ht hst
    rw [div_le_div_iff₀ (hfX t ht) (hfX s hs)] at hdiv
    linarith

/-- Nonnegativity of `randomMixtureFun H p x` when $H_n(x) \ge 0$ and $p(n) \ge 0$ on
$\mathcal{N}^+$. -/
theorem randomMixtureFun_nonneg {H : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {x : ℝ}
    (hH : ∀ n ∈ posNatSet, 0 ≤ H n x) (hp : ∀ n ∈ posNatSet, 0 ≤ p n) :
    0 ≤ randomMixtureFun H p x := by
  rw [randomMixtureFun_apply]
  refine tsum_nonneg fun n ↦ ?_
  split_ifs with hn
  · exact mul_nonneg (hH n (mem_posNatSet.mpr hn)) (hp n (mem_posNatSet.mpr hn))
  · exact le_rfl

/-- Strict positivity of `randomMixtureFun H p x` when $H_n(x) > 0$ and $p(n) \ge 0$ on
$\mathcal{N}^+$, $p(n_0) > 0$ for at least one $n_0 \in \mathcal{N}^+$, and the mixture series is
summable. -/
theorem randomMixtureFun_pos {H : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {x : ℝ}
    (hH : ∀ n ∈ posNatSet, 0 < H n x) (hp : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hsum : Summable (fun n : ℕ ↦ if 1 ≤ n then H n x * p n else 0)) :
    0 < randomMixtureFun H p x := by
  rcases hp_pos with ⟨n₀, hn₀, hpn₀⟩
  rw [randomMixtureFun_apply]
  have hn₀_le : 1 ≤ n₀ := mem_posNatSet.mp hn₀
  have hterm_pos : 0 < (if 1 ≤ n₀ then H n₀ x * p n₀ else 0) := by
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn₀_le h)]
    exact mul_pos (hH n₀ hn₀) hpn₀
  have hterm_le : (if 1 ≤ n₀ then H n₀ x * p n₀ else 0) ≤
      ∑' n : ℕ, if 1 ≤ n then H n x * p n else 0 := by
    refine hsum.le_tsum n₀ fun n _ ↦ ?_
    split_ifs with hn
    · exact mul_nonneg (le_of_lt (hH n (mem_posNatSet.mpr hn))) (hp n (mem_posNatSet.mpr hn))
    · exact le_rfl
  exact lt_of_lt_of_le hterm_pos hterm_le

/-- Series decomposition of the auxiliary function
$w_4(x) = g_{1:N}(x) - \lambda f_{1:N}(x) =
\sum_{n=1}^\infty (g_n(x) / f_n(x) - \lambda) f_n(x) p(n)$
(`manuscript_revised__1_.tex`, lines 387–391). -/
theorem randomMixtureFun_sub_mul_eq_tsum {f g : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {x : ℝ} (c : ℝ)
    (hf_pos : ∀ n ∈ posNatSet, 0 < f n x)
    (hsum_f : Summable (fun n : ℕ ↦ if 1 ≤ n then f n x * p n else 0))
    (hsum_g : Summable (fun n : ℕ ↦ if 1 ≤ n then g n x * p n else 0)) :
    randomMixtureFun g p x - c * randomMixtureFun f p x =
      ∑' n : ℕ, if 1 ≤ n then (g n x / f n x - c) * (f n x * p n) else 0 := by
  rw [randomMixtureFun_apply, randomMixtureFun_apply, ← hsum_f.tsum_mul_left c,
    ← hsum_g.tsum_sub (hsum_f.mul_left c)]
  congr 1
  ext n
  split_ifs with hn
  · have hfn_ne : f n x ≠ 0 := ne_of_gt (hf_pos n (mem_posNatSet.mpr hn))
    calc g n x * p n - c * (f n x * p n)
        = (g n x / f n x * f n x - c * f n x) * p n := by
          rw [div_mul_cancel₀ _ hfn_ne]
          ring
      _ = (g n x / f n x - c) * (f n x * p n) := by ring
  · ring

/-- Summability of the auxiliary series
$\sum_{n=1}^\infty (g_n(x) / f_n(x) - \lambda) f_n(x) p(n)$ (`manuscript_revised__1_.tex`,
lines 387–391). -/
theorem summable_aux_ratio_sub_mul {f g : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {x : ℝ} (c : ℝ)
    (hf_pos : ∀ n ∈ posNatSet, 0 < f n x)
    (hsum_f : Summable (fun n : ℕ ↦ if 1 ≤ n then f n x * p n else 0))
    (hsum_g : Summable (fun n : ℕ ↦ if 1 ≤ n then g n x * p n else 0)) :
    Summable (fun n : ℕ ↦ if 1 ≤ n then (g n x / f n x - c) * (f n x * p n) else 0) := by
  refine (hsum_g.sub (hsum_f.mul_left c)).congr fun n ↦ ?_
  split_ifs with hn
  · have hfn_ne : f n x ≠ 0 := ne_of_gt (hf_pos n (mem_posNatSet.mpr hn))
    calc g n x * p n - c * (f n x * p n)
        = (g n x / f n x * f n x - c * f n x) * p n := by
          rw [div_mul_cancel₀ _ hfn_ne]
          ring
      _ = (g n x / f n x - c) * (f n x * p n) := by ring
  · ring

/-- Discrete threshold splitting on an arbitrary subset $M \subseteq \mathbb{N}$ for a sequence
changing sign at most once from negative to positive on $M$. -/
private theorem exists_split_of_changesSignNegToPosOn_set {M : Set ℕ} {h : ℕ → ℝ}
    (hsign : ChangesSignNegToPosOn h M) :
    (∀ n ∈ M, h n ≤ 0) ∨
      ∃ n₀ ∈ M,
        (∀ n ∈ M, n < n₀ → h n ≤ 0) ∧
        (∀ n ∈ M, n₀ ≤ n → 0 ≤ h n) := by
  classical
  rw [changesSignNegToPosOn_iff] at hsign
  by_cases hex : ∃ n, n ∈ M ∧ 0 < h n
  · right
    let n₀ := Nat.find hex
    have hn₀_spec : n₀ ∈ M ∧ 0 < h n₀ := Nat.find_spec hex
    refine ⟨n₀, hn₀_spec.1, fun n hn hlt ↦ ?_, fun n hn hge ↦ ?_⟩
    · have hnot := Nat.find_min hex hlt
      by_contra hpos
      exact hnot ⟨hn, lt_of_not_ge hpos⟩
    · by_contra hneg
      exact hsign hn₀_spec.1 hn hge ⟨hn₀_spec.2, lt_of_not_ge hneg⟩
  · left
    intro n hn
    by_contra hpos
    exact hex ⟨n, hn, lt_of_not_ge hpos⟩

/-- Weighted form of Proposition 3.1 on a support subset $M \subseteq
\mathcal{N}^+$ containing the support of $p(n) \ge 0$. -/
theorem proposition3_1_weighted_on_set {K f : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {M : Set ℕ} {I : Set ℝ}
    (hK_pos : ∀ n ∈ M, ∀ x ∈ I, 0 < K n x)
    (hK_rr2 : IsRR2KernelOn K M I)
    (hp : ∀ n ∈ M, 0 ≤ p n)
    (hp_supp : ∀ n ∈ posNatSet, n ∉ M → p n = 0)
    (hf_sign : ∀ x ∈ I, ChangesSignNegToPosOn (fun n ↦ f n x) M)
    (hf_anti : ∀ n ∈ M, AntitoneOn (fun x ↦ f n x) I)
    (hsum : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then f n x * (K n x * p n) else 0)) :
    ChangesSignPosToNegOn
      (fun x ↦ ∑' n : ℕ, if 1 ≤ n then f n x * (K n x * p n) else 0) I := by
  rw [changesSignPosToNegOn_iff]
  rw [isRR2KernelOn_iff] at hK_rr2
  intro x hx x₀ hx₀ hle ⟨hwx_neg, hwx₀_pos⟩
  rcases exists_split_of_changesSignNegToPosOn_set (hf_sign x₀ hx₀) with
    hall | ⟨n₀, hn₀, hlt, hge⟩
  · have h_nonpos : (∑' n : ℕ, if 1 ≤ n then f n x₀ * (K n x₀ * p n) else 0) ≤ 0 := by
      refine tsum_nonpos fun n ↦ ?_
      split_ifs with hn
      · by_cases hnM : n ∈ M
        · exact mul_nonpos_of_nonpos_of_nonneg (hall n hnM)
            (mul_nonneg (le_of_lt (hK_pos n hnM x₀ hx₀)) (hp n hnM))
        · simp [hp_supp n (mem_posNatSet.mpr hn) hnM]
      · exact le_rfl
    linarith
  · have h_term : ∀ n : ℕ,
        K n₀ x * (if 1 ≤ n then f n x₀ * (K n x₀ * p n) else 0) ≤
          K n₀ x₀ * (if 1 ≤ n then f n x * (K n x * p n) else 0) := by
      intro n
      split_ifs with hn
      · by_cases hnM : n ∈ M
        · have h_diff_fn : 0 ≤ f n x - f n x₀ := sub_nonneg.mpr (hf_anti n hnM hx hx₀ hle)
          have h_second : 0 ≤ (f n x - f n x₀) * K n x * K n₀ x₀ :=
            mul_nonneg (mul_nonneg h_diff_fn (le_of_lt (hK_pos n hnM x hx)))
              (le_of_lt (hK_pos n₀ hn₀ x₀ hx₀))
          have h_first : 0 ≤ f n x₀ * (K n₀ x₀ * K n x - K n₀ x * K n x₀) := by
            rcases lt_or_ge n n₀ with h_lt | h_ge
            · have hfn_nonpos : f n x₀ ≤ 0 := hlt n hnM h_lt
              have hrr := hK_rr2 hnM hn₀ (le_of_lt h_lt) hx hx₀ hle
              have hK_nonpos : K n₀ x₀ * K n x - K n₀ x * K n x₀ ≤ 0 := by linarith
              exact mul_nonneg_of_nonpos_of_nonpos hfn_nonpos hK_nonpos
            · have hfn_nonneg : 0 ≤ f n x₀ := hge n hnM h_ge
              have hrr := hK_rr2 hn₀ hnM h_ge hx hx₀ hle
              have hK_nonneg : 0 ≤ K n₀ x₀ * K n x - K n₀ x * K n x₀ := by linarith
              exact mul_nonneg hfn_nonneg hK_nonneg
          have h_comb : 0 ≤
              ((f n x - f n x₀) * K n x * K n₀ x₀ +
                f n x₀ * (K n₀ x₀ * K n x - K n₀ x * K n x₀)) * p n :=
            mul_nonneg (add_nonneg h_second h_first) (hp n hnM)
          linarith
        · simp [hp_supp n (mem_posNatSet.mpr hn) hnM]
      · simp
    have h_tsum_le :
        K n₀ x * (∑' n : ℕ, if 1 ≤ n then f n x₀ * (K n x₀ * p n) else 0) ≤
          K n₀ x₀ * (∑' n : ℕ, if 1 ≤ n then f n x * (K n x * p n) else 0) := by
      rw [← Summable.tsum_mul_left (K n₀ x) (hsum x₀ hx₀),
        ← Summable.tsum_mul_left (K n₀ x₀) (hsum x hx)]
      exact ((hsum x₀ hx₀).mul_left (K n₀ x)).tsum_le_tsum h_term
        ((hsum x hx).mul_left (K n₀ x₀))
    have h_lhs_pos :
        0 < K n₀ x * (∑' n : ℕ, if 1 ≤ n then f n x₀ * (K n x₀ * p n) else 0) :=
      mul_pos (hK_pos n₀ hn₀ x hx) hwx₀_pos
    have h_rhs_neg :
        K n₀ x₀ * (∑' n : ℕ, if 1 ≤ n then f n x * (K n x * p n) else 0) < 0 :=
      mul_neg_of_pos_of_neg (hK_pos n₀ hn₀ x₀ hx₀) hwx_neg
    linarith

/-- Weighted form of Proposition 3.1 for a strictly positive $RR_2$ kernel
$K_n(x) > 0$ and a nonnegative probability mass function $p(n) \ge 0$ on $\mathcal{N}^+$. When
$p(n) > 0$ for all $n \in \mathcal{N}^+$, this coincides with `proposition3_1_on` applied to
$K_n(x) p(n)$. -/
theorem proposition3_1_weighted_on {K f : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {I : Set ℝ}
    (hK_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < K n x)
    (hK_rr2 : IsRR2KernelOn K posNatSet I)
    (hp : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hf_sign : ∀ x ∈ I, ChangesSignNegToPosOn (fun n ↦ f n x) posNatSet)
    (hf_anti : ∀ n ∈ posNatSet, AntitoneOn (fun x ↦ f n x) I)
    (hsum : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then f n x * (K n x * p n) else 0)) :
    ChangesSignPosToNegOn
      (fun x ↦ ∑' n : ℕ, if 1 ≤ n then f n x * (K n x * p n) else 0) I :=
  proposition3_1_weighted_on_set hK_pos hK_rr2 hp (fun _ _ hnot ↦ absurd ‹_› hnot)
    hf_sign hf_anti hsum

/-- Weighted form of Proposition 3.2 for a strictly positive $RR_2$ kernel
$K_n(x) > 0$ and a nonnegative probability mass function $p(n) \ge 0$ on $\mathcal{N}^+$. -/
theorem proposition3_2_weighted_on {K f : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {I : Set ℝ}
    (hK_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < K n x)
    (hK_rr2 : IsRR2KernelOn K posNatSet I)
    (hp : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hf_sign : ∀ x ∈ I, ChangesSignPosToNegOn (fun n ↦ f n x) posNatSet)
    (hf_mono : ∀ n ∈ posNatSet, MonotoneOn (fun x ↦ f n x) I)
    (hsum : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then f n x * (K n x * p n) else 0)) :
    ChangesSignNegToPosOn
      (fun x ↦ ∑' n : ℕ, if 1 ≤ n then f n x * (K n x * p n) else 0) I := by
  have h_neg : ChangesSignPosToNegOn
      (fun x ↦ ∑' n : ℕ, if 1 ≤ n then (-f n x) * (K n x * p n) else 0) I := by
    refine proposition3_1_weighted_on hK_pos hK_rr2 hp
      (fun x hx ↦ changesSignNegToPosOn_neg_iff.mpr (hf_sign x hx))
      (fun n hn ↦ (hf_mono n hn).neg) (fun x hx ↦ ?_)
    convert (hsum x hx).neg using 1
    ext n
    split_ifs <;> ring
  rw [← changesSignPosToNegOn_neg_iff]
  convert h_neg using 1
  ext x
  rw [← tsum_neg]
  congr 1
  ext n
  split_ifs <;> ring

/-- Weighted form of Proposition 3.3 for a strictly positive $TP_2$ kernel
$K_n(x) > 0$ and a nonnegative probability mass function $p(n) \ge 0$ on $\mathcal{N}^+$. -/
theorem proposition3_3_weighted_on {K f : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {I : Set ℝ}
    (hK_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < K n x)
    (hK_tp2 : IsTP2KernelOn K posNatSet I)
    (hp : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hf_sign : ∀ x ∈ I, ChangesSignPosToNegOn (fun n ↦ f n x) posNatSet)
    (hf_anti : ∀ n ∈ posNatSet, AntitoneOn (fun x ↦ f n x) I)
    (hsum : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then f n x * (K n x * p n) else 0)) :
    ChangesSignPosToNegOn
      (fun x ↦ ∑' n : ℕ, if 1 ≤ n then f n x * (K n x * p n) else 0) I := by
  rw [changesSignPosToNegOn_iff]
  rw [isTP2KernelOn_iff] at hK_tp2
  intro x hx x₀ hx₀ hle ⟨hwx_neg, hwx₀_pos⟩
  rcases exists_split_of_changesSignPosToNegOn (hf_sign x₀ hx₀) with hall | ⟨n₀, hn₀, hlt, hge⟩
  · have h_nonneg : 0 ≤ (∑' n : ℕ, if 1 ≤ n then f n x * (K n x * p n) else 0) := by
      refine tsum_nonneg fun n ↦ ?_
      split_ifs with hn
      · have hn_mem : n ∈ posNatSet := mem_posNatSet.mpr hn
        have hfn_nonneg : 0 ≤ f n x := le_trans (hall n hn_mem) (hf_anti n hn_mem hx hx₀ hle)
        exact mul_nonneg hfn_nonneg
          (mul_nonneg (le_of_lt (hK_pos n hn_mem x hx)) (hp n hn_mem))
      · exact le_rfl
    linarith
  · have h_term : ∀ n : ℕ,
        K n₀ x * (if 1 ≤ n then f n x₀ * (K n x₀ * p n) else 0) ≤
          K n₀ x₀ * (if 1 ≤ n then f n x * (K n x * p n) else 0) := by
      intro n
      split_ifs with hn
      · have hn_mem : n ∈ posNatSet := mem_posNatSet.mpr hn
        have h_diff_fn : 0 ≤ f n x - f n x₀ := sub_nonneg.mpr (hf_anti n hn_mem hx hx₀ hle)
        have h_second : 0 ≤ (f n x - f n x₀) * K n x * K n₀ x₀ :=
          mul_nonneg (mul_nonneg h_diff_fn (le_of_lt (hK_pos n hn_mem x hx)))
            (le_of_lt (hK_pos n₀ hn₀ x₀ hx₀))
        have h_first : 0 ≤ f n x₀ * (K n₀ x₀ * K n x - K n₀ x * K n x₀) := by
          rcases lt_or_ge n n₀ with h_lt | h_ge
          · have hfn_nonneg : 0 ≤ f n x₀ := hlt n hn_mem h_lt
            have htp := hK_tp2 hn_mem hn₀ (le_of_lt h_lt) hx hx₀ hle
            have hK_nonneg : 0 ≤ K n₀ x₀ * K n x - K n₀ x * K n x₀ := by linarith
            exact mul_nonneg hfn_nonneg hK_nonneg
          · have hfn_nonpos : f n x₀ ≤ 0 := hge n hn_mem h_ge
            have htp := hK_tp2 hn₀ hn_mem h_ge hx hx₀ hle
            have hK_nonpos : K n₀ x₀ * K n x - K n₀ x * K n x₀ ≤ 0 := by linarith
            exact mul_nonneg_of_nonpos_of_nonpos hfn_nonpos hK_nonpos
        have h_comb : 0 ≤
            ((f n x - f n x₀) * K n x * K n₀ x₀ +
              f n x₀ * (K n₀ x₀ * K n x - K n₀ x * K n x₀)) * p n :=
          mul_nonneg (add_nonneg h_second h_first) (hp n hn_mem)
        linarith
      · simp
    have h_tsum_le :
        K n₀ x * (∑' n : ℕ, if 1 ≤ n then f n x₀ * (K n x₀ * p n) else 0) ≤
          K n₀ x₀ * (∑' n : ℕ, if 1 ≤ n then f n x * (K n x * p n) else 0) := by
      rw [← Summable.tsum_mul_left (K n₀ x) (hsum x₀ hx₀),
        ← Summable.tsum_mul_left (K n₀ x₀) (hsum x hx)]
      exact ((hsum x₀ hx₀).mul_left (K n₀ x)).tsum_le_tsum h_term
        ((hsum x hx).mul_left (K n₀ x₀))
    have h_lhs_pos :
        0 < K n₀ x * (∑' n : ℕ, if 1 ≤ n then f n x₀ * (K n x₀ * p n) else 0) :=
      mul_pos (hK_pos n₀ hn₀ x hx) hwx₀_pos
    have h_rhs_neg :
        K n₀ x₀ * (∑' n : ℕ, if 1 ≤ n then f n x * (K n x * p n) else 0) < 0 :=
      mul_neg_of_pos_of_neg (hK_pos n₀ hn₀ x₀ hx₀) hwx_neg
    linarith

/-- Weighted form of Proposition 3.4 for a strictly positive $TP_2$ kernel
$K_n(x) > 0$ and a nonnegative probability mass function $p(n) \ge 0$ on $\mathcal{N}^+$. -/
theorem proposition3_4_weighted_on {K f : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {I : Set ℝ}
    (hK_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < K n x)
    (hK_tp2 : IsTP2KernelOn K posNatSet I)
    (hp : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hf_sign : ∀ x ∈ I, ChangesSignNegToPosOn (fun n ↦ f n x) posNatSet)
    (hf_mono : ∀ n ∈ posNatSet, MonotoneOn (fun x ↦ f n x) I)
    (hsum : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then f n x * (K n x * p n) else 0)) :
    ChangesSignNegToPosOn
      (fun x ↦ ∑' n : ℕ, if 1 ≤ n then f n x * (K n x * p n) else 0) I := by
  have h_neg : ChangesSignPosToNegOn
      (fun x ↦ ∑' n : ℕ, if 1 ≤ n then (-f n x) * (K n x * p n) else 0) I := by
    refine proposition3_3_weighted_on hK_pos hK_tp2 hp
      (fun x hx ↦ changesSignPosToNegOn_neg_iff.mpr (hf_sign x hx))
      (fun n hn ↦ (hf_mono n hn).neg) (fun x hx ↦ ?_)
    convert (hsum x hx).neg using 1
    ext n
    split_ifs <;> ring
  rw [← changesSignPosToNegOn_neg_iff]
  convert h_neg using 1
  ext x
  rw [← tsum_neg]
  congr 1
  ext n
  split_ifs <;> ring

/-! ## Theorem 3.5: Reverse Likelihood Ratio Dominance for Random Minima -/

/-- **Theorem 3.5 on a support subset $M \subseteq \mathcal{N}^+$ and domain $I \subseteq
\mathbb{R}$ (`\label{th5}`, `manuscript_revised__1_.tex`, lines 380–395)**:
General form allowing the PMF $p(n)$ of $N$ to be supported on a subset $M \subseteq \mathcal{N}^+$
(for example $M = \mathcal{N}^+$ or $M = \{1, \dots, 5\}$ in Example 6). -/
theorem theorem3_5_randomMin_likelihoodRatioGe_on_set {f₁ g₁ : ℕ → ℝ → ℝ} {p : ℕ → ℝ}
    {M : Set ℕ} {I : Set ℝ} (hM : M ⊆ posNatSet)
    (hf₁_pos : ∀ n ∈ M, ∀ x ∈ I, 0 < f₁ n x)
    (hg₁_nonneg : ∀ n ∈ M, ∀ x ∈ I, 0 ≤ g₁ n x)
    (hp_nonneg : ∀ n ∈ M, 0 ≤ p n)
    (hp_supp : ∀ n ∈ posNatSet, n ∉ M → p n = 0)
    (hp_pos : ∃ n ∈ M, 0 < p n)
    (hsum_f : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then f₁ n x * p n else 0))
    (hsum_g : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then g₁ n x * p n else 0))
    (h_ratio_inc_n : ∀ x ∈ I, MonotoneOn (fun n ↦ g₁ n x / f₁ n x) M)
    (h_self_lr : ∀ ⦃n₁ : ℕ⦄, n₁ ∈ M → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ M → n₁ ≤ n₂ →
      LikelihoodRatioLeOn (f₁ n₂) (f₁ n₁) I)
    (h_lr : ∀ n ∈ M, LikelihoodRatioLeOn (g₁ n) (f₁ n) I) :
    LikelihoodRatioLeOn (randomMixtureFun g₁ p) (randomMixtureFun f₁ p) I := by
  have hF_pos : ∀ x ∈ I, 0 < randomMixtureFun f₁ p x := by
    intro x hx
    rcases hp_pos with ⟨n₀, hn₀M, hpn₀⟩
    rw [randomMixtureFun_apply]
    have hn₀_le : 1 ≤ n₀ := mem_posNatSet.mp (hM hn₀M)
    have hterm_pos : 0 < (if 1 ≤ n₀ then f₁ n₀ x * p n₀ else 0) := by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn₀_le h)]
      exact mul_pos (hf₁_pos n₀ hn₀M x hx) hpn₀
    have hterm_le : (if 1 ≤ n₀ then f₁ n₀ x * p n₀ else 0) ≤
        ∑' n : ℕ, if 1 ≤ n then f₁ n x * p n else 0 := by
      refine (hsum_f x hx).le_tsum n₀ fun n _ ↦ ?_
      split_ifs with hn
      · by_cases hnM : n ∈ M
        · exact mul_nonneg (le_of_lt (hf₁_pos n hnM x hx)) (hp_nonneg n hnM)
        · simp [hp_supp n (mem_posNatSet.mpr hn) hnM]
      · exact le_rfl
    exact lt_of_lt_of_le hterm_pos hterm_le
  have hG_nonneg : ∀ x ∈ I, 0 ≤ randomMixtureFun g₁ p x := by
    intro x hx
    rw [randomMixtureFun_apply]
    refine tsum_nonneg fun n ↦ ?_
    split_ifs with hn
    · by_cases hnM : n ∈ M
      · exact mul_nonneg (hg₁_nonneg n hnM x hx) (hp_nonneg n hnM)
      · simp [hp_supp n (mem_posNatSet.mpr hn) hnM]
    · exact le_rfl
  rw [likelihoodRatioGeOn_iff_antitoneOn_div_of_nonneg hF_pos hG_nonneg,
    ← forall_changesSignPosToNegOn_sub_mul_iff_antitoneOn_div hG_nonneg hF_pos]
  intro c _hc
  have hf₁_rr2 : IsRR2KernelOn f₁ M I := by
    rw [isRR2KernelOn_iff_monotoneOn_first_div hf₁_pos]
    intro n₁ hn₁ n₂ hn₂ hn
    exact (likelihoodRatioLeOn_iff_monotoneOn_div (hf₁_pos n₂ hn₂)
      (fun x hx ↦ le_of_lt (hf₁_pos n₁ hn₁ x hx))).mp (h_self_lr hn₁ hn₂ hn)
  have h_aux_anti : ∀ n ∈ M, AntitoneOn (fun x ↦ g₁ n x / f₁ n x - c) I := by
    intro n hn
    have h_div_anti : AntitoneOn (fun x ↦ g₁ n x / f₁ n x) I :=
      (likelihoodRatioGeOn_iff_antitoneOn_div_of_nonneg (hf₁_pos n hn) (hg₁_nonneg n hn)).mp
        (h_lr n hn)
    intro x₁ hx₁ x₂ hx₂ hx
    linarith [h_div_anti hx₁ hx₂ hx]
  have h_aux_sign : ∀ x ∈ I, ChangesSignNegToPosOn (fun n ↦ g₁ n x / f₁ n x - c) M :=
    fun x hx ↦ changesSignNegToPosOn_sub_of_monotoneOn (h_ratio_inc_n x hx) c
  have h_term_eq : ∀ x ∈ I, ∀ n : ℕ,
      (if 1 ≤ n then g₁ n x * p n else 0) - c * (if 1 ≤ n then f₁ n x * p n else 0) =
        if 1 ≤ n then (g₁ n x / f₁ n x - c) * (f₁ n x * p n) else 0 := by
    intro x hx n
    split_ifs with hn
    · by_cases hnM : n ∈ M
      · have hfn_ne : f₁ n x ≠ 0 := ne_of_gt (hf₁_pos n hnM x hx)
        calc g₁ n x * p n - c * (f₁ n x * p n)
            = (g₁ n x / f₁ n x * f₁ n x - c * f₁ n x) * p n := by
              rw [div_mul_cancel₀ _ hfn_ne]
              ring
          _ = (g₁ n x / f₁ n x - c) * (f₁ n x * p n) := by ring
      · simp [hp_supp n (mem_posNatSet.mpr hn) hnM]
    · ring
  have h_sum_aux : ∀ x ∈ I,
      Summable (fun n : ℕ ↦ if 1 ≤ n then (g₁ n x / f₁ n x - c) * (f₁ n x * p n) else 0) :=
    fun x hx ↦ ((hsum_g x hx).sub ((hsum_f x hx).mul_left c)).congr (h_term_eq x hx)
  have h_tsum_aux : ∀ x ∈ I,
      randomMixtureFun g₁ p x - c * randomMixtureFun f₁ p x =
        ∑' n : ℕ, if 1 ≤ n then (g₁ n x / f₁ n x - c) * (f₁ n x * p n) else 0 := by
    intro x hx
    rw [randomMixtureFun_apply, randomMixtureFun_apply, ← (hsum_f x hx).tsum_mul_left c,
      ← (hsum_g x hx).tsum_sub ((hsum_f x hx).mul_left c)]
    exact tsum_congr (h_term_eq x hx)
  have h_prop1 := proposition3_1_weighted_on_set hf₁_pos hf₁_rr2 hp_nonneg hp_supp
    h_aux_sign h_aux_anti h_sum_aux
  rw [changesSignPosToNegOn_iff] at h_prop1 ⊢
  intro x₁ hx₁ x₂ hx₂ hx
  rw [h_tsum_aux x₁ hx₁, h_tsum_aux x₂ hx₂]
  exact h_prop1 hx₁ hx₂ hx

/-- **Theorem 3.5 on a general support domain $I \subseteq \mathbb{R}$ (`\label{th5}`,
`manuscript_revised__1_.tex`, lines 380–395)**:
Let $X_{1:n}$ and $Y_{1:n}$ have minimum order statistic density functions $f_{1:n}(x) > 0$ and
$g_{1:n}(x) \ge 0$ on $I$, and let $N$ have probability mass function $p(n) \ge 0$ supported on
$\mathcal{N}^+$ with $\exists n \in \mathcal{N}^+, p(n) > 0$. If:
1. $n \mapsto g_{1:n}(x) / f_{1:n}(x)$ is increasing (`MonotoneOn`) on $\mathcal{N}^+$ for each
   $x \in I$;
2. $n_1 \le n_2$ in $\mathcal{N}^+$ implies $X_{1:n_1} \ge_{lr} X_{1:n_2}$ on $I$
   (`LikelihoodRatioLeOn (f₁ n₂) (f₁ n₁) I`);
3. $X_{1:n} \ge_{lr} Y_{1:n}$ on $I$ (`LikelihoodRatioLeOn (g₁ n) (f₁ n) I`) for all
   $n \in \mathcal{N}^+$;
then $X_{1:N} \ge_{lr} Y_{1:N}$ on $I$
(`LikelihoodRatioLeOn (randomMixtureFun g₁ p) (randomMixtureFun f₁ p) I`). -/
theorem theorem3_5_randomMin_likelihoodRatioGe_on {f₁ g₁ : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {I : Set ℝ}
    (hf₁_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < f₁ n x)
    (hg₁_nonneg : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 ≤ g₁ n x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hsum_f : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then f₁ n x * p n else 0))
    (hsum_g : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then g₁ n x * p n else 0))
    (h_ratio_inc_n : ∀ x ∈ I, MonotoneOn (fun n ↦ g₁ n x / f₁ n x) posNatSet)
    (h_self_lr : ∀ ⦃n₁ : ℕ⦄, n₁ ∈ posNatSet → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ posNatSet → n₁ ≤ n₂ →
      LikelihoodRatioLeOn (f₁ n₂) (f₁ n₁) I)
    (h_lr : ∀ n ∈ posNatSet, LikelihoodRatioLeOn (g₁ n) (f₁ n) I) :
    LikelihoodRatioLeOn (randomMixtureFun g₁ p) (randomMixtureFun f₁ p) I :=
  theorem3_5_randomMin_likelihoodRatioGe_on_set Subset.rfl hf₁_pos hg₁_nonneg hp_nonneg
    (fun _ hn hnot ↦ absurd hn hnot) hp_pos hsum_f hsum_g h_ratio_inc_n h_self_lr h_lr

/-- **Theorem 3.5 on $[0, \infty)$ (`\label{th5}`, `manuscript_revised__1_.tex`,
lines 380–383)**. -/
theorem theorem3_5_randomMin_likelihoodRatioGe {f₁ g₁ : ℕ → ℝ → ℝ} {p : ℕ → ℝ}
    (hf₁_pos : ∀ n ∈ posNatSet, ∀ x ∈ Set.Ici 0, 0 < f₁ n x)
    (hg₁_nonneg : ∀ n ∈ posNatSet, ∀ x ∈ Set.Ici 0, 0 ≤ g₁ n x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hsum_f : ∀ x ∈ Set.Ici 0, Summable (fun n : ℕ ↦ if 1 ≤ n then f₁ n x * p n else 0))
    (hsum_g : ∀ x ∈ Set.Ici 0, Summable (fun n : ℕ ↦ if 1 ≤ n then g₁ n x * p n else 0))
    (h_ratio_inc_n : ∀ x ∈ Set.Ici 0, MonotoneOn (fun n ↦ g₁ n x / f₁ n x) posNatSet)
    (h_self_lr : ∀ ⦃n₁ : ℕ⦄, n₁ ∈ posNatSet → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ posNatSet → n₁ ≤ n₂ →
      LikelihoodRatioLeOn (f₁ n₂) (f₁ n₁) (Set.Ici 0))
    (h_lr : ∀ n ∈ posNatSet, LikelihoodRatioLeOn (g₁ n) (f₁ n) (Set.Ici 0)) :
    LikelihoodRatioLeOn (randomMixtureFun g₁ p) (randomMixtureFun f₁ p) (Set.Ici 0) :=
  theorem3_5_randomMin_likelihoodRatioGe_on hf₁_pos hg₁_nonneg hp_nonneg hp_pos hsum_f hsum_g
    h_ratio_inc_n h_self_lr h_lr

/-! ## Theorems 3.6, 3.7, and 3.8 -/

/-- **Theorem 3.6 on a general support domain $I \subseteq \mathbb{R}$ (`\label{th6}`,
`manuscript_revised__1_.tex`, lines 465–469)**:
Let $X_{1:n}$ and $Y_{1:n}$ have minimum order statistic density functions $f_{1:n}(x) > 0$ and
$g_{1:n}(x) \ge 0$ on $I$, and let $N$ have probability mass function $p(n) \ge 0$ supported on
$\mathcal{N}^+$ with $\exists n \in \mathcal{N}^+, p(n) > 0$. If:
1. $n \mapsto g_{1:n}(x) / f_{1:n}(x)$ is decreasing (`AntitoneOn`) on $\mathcal{N}^+$ for each
   $x \in I$;
2. $n_1 \le n_2$ in $\mathcal{N}^+$ implies $X_{1:n_1} \ge_{lr} X_{1:n_2}$ on $I$
   (`LikelihoodRatioLeOn (f₁ n₂) (f₁ n₁) I`);
3. $X_{1:n} \le_{lr} Y_{1:n}$ on $I$ (`LikelihoodRatioLeOn (f₁ n) (g₁ n) I`) for all
   $n \in \mathcal{N}^+$;
then $X_{1:N} \le_{lr} Y_{1:N}$ on $I$
(`LikelihoodRatioLeOn (randomMixtureFun f₁ p) (randomMixtureFun g₁ p) I`). -/
theorem theorem3_6_randomMin_likelihoodRatioLe_on {f₁ g₁ : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {I : Set ℝ}
    (hf₁_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < f₁ n x)
    (hg₁_nonneg : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 ≤ g₁ n x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hsum_f : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then f₁ n x * p n else 0))
    (hsum_g : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then g₁ n x * p n else 0))
    (h_ratio_dec_n : ∀ x ∈ I, AntitoneOn (fun n ↦ g₁ n x / f₁ n x) posNatSet)
    (h_self_lr : ∀ ⦃n₁ : ℕ⦄, n₁ ∈ posNatSet → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ posNatSet → n₁ ≤ n₂ →
      LikelihoodRatioLeOn (f₁ n₂) (f₁ n₁) I)
    (h_lr : ∀ n ∈ posNatSet, LikelihoodRatioLeOn (f₁ n) (g₁ n) I) :
    LikelihoodRatioLeOn (randomMixtureFun f₁ p) (randomMixtureFun g₁ p) I := by
  have hF_pos : ∀ x ∈ I, 0 < randomMixtureFun f₁ p x := fun x hx ↦
    randomMixtureFun_pos (fun n hn ↦ hf₁_pos n hn x hx) hp_nonneg hp_pos (hsum_f x hx)
  have hG_nonneg : ∀ x ∈ I, 0 ≤ randomMixtureFun g₁ p x := fun x hx ↦
    randomMixtureFun_nonneg (fun n hn ↦ hg₁_nonneg n hn x hx) hp_nonneg
  rw [likelihoodRatioLeOn_iff_monotoneOn_div hF_pos hG_nonneg,
    ← forall_changesSignNegToPosOn_sub_mul_iff_monotoneOn_div hG_nonneg hF_pos]
  intro c _hc
  have hf₁_rr2 : IsRR2KernelOn f₁ posNatSet I := by
    rw [isRR2KernelOn_iff_monotoneOn_first_div hf₁_pos]
    intro n₁ hn₁ n₂ hn₂ hn
    exact (likelihoodRatioLeOn_iff_monotoneOn_div (hf₁_pos n₂ hn₂)
      (fun x hx ↦ le_of_lt (hf₁_pos n₁ hn₁ x hx))).mp (h_self_lr hn₁ hn₂ hn)
  have h_aux_mono : ∀ n ∈ posNatSet, MonotoneOn (fun x ↦ g₁ n x / f₁ n x - c) I := by
    intro n hn
    have h_div_mono : MonotoneOn (fun x ↦ g₁ n x / f₁ n x) I :=
      (likelihoodRatioLeOn_iff_monotoneOn_div (hf₁_pos n hn) (hg₁_nonneg n hn)).mp (h_lr n hn)
    intro x₁ hx₁ x₂ hx₂ hx
    linarith [h_div_mono hx₁ hx₂ hx]
  have h_aux_sign : ∀ x ∈ I, ChangesSignPosToNegOn (fun n ↦ g₁ n x / f₁ n x - c) posNatSet :=
    fun x hx ↦ changesSignPosToNegOn_sub_of_antitoneOn (h_ratio_dec_n x hx) c
  have h_prop2 := proposition3_2_weighted_on hf₁_pos hf₁_rr2 hp_nonneg h_aux_sign h_aux_mono
    (fun x hx ↦ summable_aux_ratio_sub_mul c (fun n hn ↦ hf₁_pos n hn x hx)
      (hsum_f x hx) (hsum_g x hx))
  rw [changesSignNegToPosOn_iff] at h_prop2 ⊢
  intro x₁ hx₁ x₂ hx₂ hx
  rw [randomMixtureFun_sub_mul_eq_tsum c (fun n hn ↦ hf₁_pos n hn x₁ hx₁)
      (hsum_f x₁ hx₁) (hsum_g x₁ hx₁),
    randomMixtureFun_sub_mul_eq_tsum c (fun n hn ↦ hf₁_pos n hn x₂ hx₂)
      (hsum_f x₂ hx₂) (hsum_g x₂ hx₂)]
  exact h_prop2 hx₁ hx₂ hx

/-- **Theorem 3.6 on $[0, \infty)$ (`\label{th6}`, `manuscript_revised__1_.tex`,
lines 465–469)**. -/
theorem theorem3_6_randomMin_likelihoodRatioLe {f₁ g₁ : ℕ → ℝ → ℝ} {p : ℕ → ℝ}
    (hf₁_pos : ∀ n ∈ posNatSet, ∀ x ∈ Set.Ici 0, 0 < f₁ n x)
    (hg₁_nonneg : ∀ n ∈ posNatSet, ∀ x ∈ Set.Ici 0, 0 ≤ g₁ n x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hsum_f : ∀ x ∈ Set.Ici 0, Summable (fun n : ℕ ↦ if 1 ≤ n then f₁ n x * p n else 0))
    (hsum_g : ∀ x ∈ Set.Ici 0, Summable (fun n : ℕ ↦ if 1 ≤ n then g₁ n x * p n else 0))
    (h_ratio_dec_n : ∀ x ∈ Set.Ici 0, AntitoneOn (fun n ↦ g₁ n x / f₁ n x) posNatSet)
    (h_self_lr : ∀ ⦃n₁ : ℕ⦄, n₁ ∈ posNatSet → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ posNatSet → n₁ ≤ n₂ →
      LikelihoodRatioLeOn (f₁ n₂) (f₁ n₁) (Set.Ici 0))
    (h_lr : ∀ n ∈ posNatSet, LikelihoodRatioLeOn (f₁ n) (g₁ n) (Set.Ici 0)) :
    LikelihoodRatioLeOn (randomMixtureFun f₁ p) (randomMixtureFun g₁ p) (Set.Ici 0) :=
  theorem3_6_randomMin_likelihoodRatioLe_on hf₁_pos hg₁_nonneg hp_nonneg hp_pos hsum_f hsum_g
    h_ratio_dec_n h_self_lr h_lr

/-- **Theorem 3.7 on a general support domain $I \subseteq \mathbb{R}$ (`\label{th7}`,
`manuscript_revised__1_.tex`, lines 470–474)**:
Let $X_{n:n}$ and $Y_{n:n}$ have maximum order statistic density functions $f_{n:n}(x) > 0$ and
$g_{n:n}(x) \ge 0$ on $I$, and let $N$ have probability mass function $p(n) \ge 0$ supported on
$\mathcal{N}^+$ with $\exists n \in \mathcal{N}^+, p(n) > 0$. If:
1. $n \mapsto g_{n:n}(x) / f_{n:n}(x)$ is increasing (`MonotoneOn`) on $\mathcal{N}^+$ for each
   $x \in I$;
2. $n_1 \le n_2$ in $\mathcal{N}^+$ implies $X_{n_1:n_1} \le_{lr} X_{n_2:n_2}$ on $I$
   (`LikelihoodRatioLeOn (fₙ n₁) (fₙ n₂) I`);
3. $X_{n:n} \le_{lr} Y_{n:n}$ on $I$ (`LikelihoodRatioLeOn (fₙ n) (gₙ n) I`) for all
   $n \in \mathcal{N}^+$;
then $X_{N:N} \le_{lr} Y_{N:N}$ on $I$
(`LikelihoodRatioLeOn (randomMixtureFun fₙ p) (randomMixtureFun gₙ p) I`). -/
theorem theorem3_7_randomMax_likelihoodRatioLe_on {fₙ gₙ : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {I : Set ℝ}
    (hfₙ_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < fₙ n x)
    (hgₙ_nonneg : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 ≤ gₙ n x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hsum_f : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then fₙ n x * p n else 0))
    (hsum_g : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then gₙ n x * p n else 0))
    (h_ratio_inc_n : ∀ x ∈ I, MonotoneOn (fun n ↦ gₙ n x / fₙ n x) posNatSet)
    (h_self_lr : ∀ ⦃n₁ : ℕ⦄, n₁ ∈ posNatSet → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ posNatSet → n₁ ≤ n₂ →
      LikelihoodRatioLeOn (fₙ n₁) (fₙ n₂) I)
    (h_lr : ∀ n ∈ posNatSet, LikelihoodRatioLeOn (fₙ n) (gₙ n) I) :
    LikelihoodRatioLeOn (randomMixtureFun fₙ p) (randomMixtureFun gₙ p) I := by
  have hF_pos : ∀ x ∈ I, 0 < randomMixtureFun fₙ p x := fun x hx ↦
    randomMixtureFun_pos (fun n hn ↦ hfₙ_pos n hn x hx) hp_nonneg hp_pos (hsum_f x hx)
  have hG_nonneg : ∀ x ∈ I, 0 ≤ randomMixtureFun gₙ p x := fun x hx ↦
    randomMixtureFun_nonneg (fun n hn ↦ hgₙ_nonneg n hn x hx) hp_nonneg
  rw [likelihoodRatioLeOn_iff_monotoneOn_div hF_pos hG_nonneg,
    ← forall_changesSignNegToPosOn_sub_mul_iff_monotoneOn_div hG_nonneg hF_pos]
  intro c _hc
  have hfₙ_tp2 : IsTP2KernelOn fₙ posNatSet I := by
    rw [isTP2KernelOn_iff_antitoneOn_first_div hfₙ_pos]
    intro n₁ hn₁ n₂ hn₂ hn
    exact (likelihoodRatioGeOn_iff_antitoneOn_div (hfₙ_pos n₂ hn₂) (hfₙ_pos n₁ hn₁)).mp
      (h_self_lr hn₁ hn₂ hn)
  have h_aux_mono : ∀ n ∈ posNatSet, MonotoneOn (fun x ↦ gₙ n x / fₙ n x - c) I := by
    intro n hn
    have h_div_mono : MonotoneOn (fun x ↦ gₙ n x / fₙ n x) I :=
      (likelihoodRatioLeOn_iff_monotoneOn_div (hfₙ_pos n hn) (hgₙ_nonneg n hn)).mp (h_lr n hn)
    intro x₁ hx₁ x₂ hx₂ hx
    linarith [h_div_mono hx₁ hx₂ hx]
  have h_aux_sign : ∀ x ∈ I, ChangesSignNegToPosOn (fun n ↦ gₙ n x / fₙ n x - c) posNatSet :=
    fun x hx ↦ changesSignNegToPosOn_sub_of_monotoneOn (h_ratio_inc_n x hx) c
  have h_prop4 := proposition3_4_weighted_on hfₙ_pos hfₙ_tp2 hp_nonneg h_aux_sign h_aux_mono
    (fun x hx ↦ summable_aux_ratio_sub_mul c (fun n hn ↦ hfₙ_pos n hn x hx)
      (hsum_f x hx) (hsum_g x hx))
  rw [changesSignNegToPosOn_iff] at h_prop4 ⊢
  intro x₁ hx₁ x₂ hx₂ hx
  rw [randomMixtureFun_sub_mul_eq_tsum c (fun n hn ↦ hfₙ_pos n hn x₁ hx₁)
      (hsum_f x₁ hx₁) (hsum_g x₁ hx₁),
    randomMixtureFun_sub_mul_eq_tsum c (fun n hn ↦ hfₙ_pos n hn x₂ hx₂)
      (hsum_f x₂ hx₂) (hsum_g x₂ hx₂)]
  exact h_prop4 hx₁ hx₂ hx

/-- **Theorem 3.7 on $[0, \infty)$ (`\label{th7}`, `manuscript_revised__1_.tex`,
lines 470–474)**. -/
theorem theorem3_7_randomMax_likelihoodRatioLe {fₙ gₙ : ℕ → ℝ → ℝ} {p : ℕ → ℝ}
    (hfₙ_pos : ∀ n ∈ posNatSet, ∀ x ∈ Set.Ici 0, 0 < fₙ n x)
    (hgₙ_nonneg : ∀ n ∈ posNatSet, ∀ x ∈ Set.Ici 0, 0 ≤ gₙ n x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hsum_f : ∀ x ∈ Set.Ici 0, Summable (fun n : ℕ ↦ if 1 ≤ n then fₙ n x * p n else 0))
    (hsum_g : ∀ x ∈ Set.Ici 0, Summable (fun n : ℕ ↦ if 1 ≤ n then gₙ n x * p n else 0))
    (h_ratio_inc_n : ∀ x ∈ Set.Ici 0, MonotoneOn (fun n ↦ gₙ n x / fₙ n x) posNatSet)
    (h_self_lr : ∀ ⦃n₁ : ℕ⦄, n₁ ∈ posNatSet → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ posNatSet → n₁ ≤ n₂ →
      LikelihoodRatioLeOn (fₙ n₁) (fₙ n₂) (Set.Ici 0))
    (h_lr : ∀ n ∈ posNatSet, LikelihoodRatioLeOn (fₙ n) (gₙ n) (Set.Ici 0)) :
    LikelihoodRatioLeOn (randomMixtureFun fₙ p) (randomMixtureFun gₙ p) (Set.Ici 0) :=
  theorem3_7_randomMax_likelihoodRatioLe_on hfₙ_pos hgₙ_nonneg hp_nonneg hp_pos hsum_f hsum_g
    h_ratio_inc_n h_self_lr h_lr

/-- **Theorem 3.8 on a general support domain $I \subseteq \mathbb{R}$ (`\label{th8}`,
`manuscript_revised__1_.tex`, lines 475–480; repaired statement)**:
Let $X_{n:n}$ and $Y_{n:n}$ have maximum order statistic density functions $f_{n:n}(x) > 0$ and
$g_{n:n}(x) \ge 0$ on $I$, and let $N$ have probability mass function $p(n) \ge 0$ supported on
$\mathcal{N}^+$ with $\exists n \in \mathcal{N}^+, p(n) > 0$. If:
1. $n \mapsto g_{n:n}(x) / f_{n:n}(x)$ is decreasing (`AntitoneOn`) on $\mathcal{N}^+$ for each
   $x \in I$;
2. $n_1 \le n_2$ in $\mathcal{N}^+$ implies $X_{n_1:n_1} \le_{lr} X_{n_2:n_2}$ on $I$
   (`LikelihoodRatioLeOn (fₙ n₁) (fₙ n₂) I`);
3. $X_{n:n} \ge_{lr} Y_{n:n}$ on $I$ (`LikelihoodRatioLeOn (gₙ n) (fₙ n) I`) for all
   $n \in \mathcal{N}^+$;
then $X_{N:N} \ge_{lr} Y_{N:N}$ on $I$
(`LikelihoodRatioLeOn (randomMixtureFun gₙ p) (randomMixtureFun fₙ p) I`). -/
theorem theorem3_8_randomMax_likelihoodRatioGe_on {fₙ gₙ : ℕ → ℝ → ℝ} {p : ℕ → ℝ} {I : Set ℝ}
    (hfₙ_pos : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 < fₙ n x)
    (hgₙ_nonneg : ∀ n ∈ posNatSet, ∀ x ∈ I, 0 ≤ gₙ n x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hsum_f : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then fₙ n x * p n else 0))
    (hsum_g : ∀ x ∈ I, Summable (fun n : ℕ ↦ if 1 ≤ n then gₙ n x * p n else 0))
    (h_ratio_dec_n : ∀ x ∈ I, AntitoneOn (fun n ↦ gₙ n x / fₙ n x) posNatSet)
    (h_self_lr : ∀ ⦃n₁ : ℕ⦄, n₁ ∈ posNatSet → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ posNatSet → n₁ ≤ n₂ →
      LikelihoodRatioLeOn (fₙ n₁) (fₙ n₂) I)
    (h_lr : ∀ n ∈ posNatSet, LikelihoodRatioLeOn (gₙ n) (fₙ n) I) :
    LikelihoodRatioLeOn (randomMixtureFun gₙ p) (randomMixtureFun fₙ p) I := by
  have hF_pos : ∀ x ∈ I, 0 < randomMixtureFun fₙ p x := fun x hx ↦
    randomMixtureFun_pos (fun n hn ↦ hfₙ_pos n hn x hx) hp_nonneg hp_pos (hsum_f x hx)
  have hG_nonneg : ∀ x ∈ I, 0 ≤ randomMixtureFun gₙ p x := fun x hx ↦
    randomMixtureFun_nonneg (fun n hn ↦ hgₙ_nonneg n hn x hx) hp_nonneg
  rw [likelihoodRatioGeOn_iff_antitoneOn_div_of_nonneg hF_pos hG_nonneg,
    ← forall_changesSignPosToNegOn_sub_mul_iff_antitoneOn_div hG_nonneg hF_pos]
  intro c _hc
  have hfₙ_tp2 : IsTP2KernelOn fₙ posNatSet I := by
    rw [isTP2KernelOn_iff_antitoneOn_first_div hfₙ_pos]
    intro n₁ hn₁ n₂ hn₂ hn
    exact (likelihoodRatioGeOn_iff_antitoneOn_div (hfₙ_pos n₂ hn₂) (hfₙ_pos n₁ hn₁)).mp
      (h_self_lr hn₁ hn₂ hn)
  have h_aux_anti : ∀ n ∈ posNatSet, AntitoneOn (fun x ↦ gₙ n x / fₙ n x - c) I := by
    intro n hn
    have h_div_anti : AntitoneOn (fun x ↦ gₙ n x / fₙ n x) I :=
      (likelihoodRatioGeOn_iff_antitoneOn_div_of_nonneg (hfₙ_pos n hn) (hgₙ_nonneg n hn)).mp
        (h_lr n hn)
    intro x₁ hx₁ x₂ hx₂ hx
    linarith [h_div_anti hx₁ hx₂ hx]
  have h_aux_sign : ∀ x ∈ I, ChangesSignPosToNegOn (fun n ↦ gₙ n x / fₙ n x - c) posNatSet :=
    fun x hx ↦ changesSignPosToNegOn_sub_of_antitoneOn (h_ratio_dec_n x hx) c
  have h_prop3 := proposition3_3_weighted_on hfₙ_pos hfₙ_tp2 hp_nonneg h_aux_sign h_aux_anti
    (fun x hx ↦ summable_aux_ratio_sub_mul c (fun n hn ↦ hfₙ_pos n hn x hx)
      (hsum_f x hx) (hsum_g x hx))
  rw [changesSignPosToNegOn_iff] at h_prop3 ⊢
  intro x₁ hx₁ x₂ hx₂ hx
  rw [randomMixtureFun_sub_mul_eq_tsum c (fun n hn ↦ hfₙ_pos n hn x₁ hx₁)
      (hsum_f x₁ hx₁) (hsum_g x₁ hx₁),
    randomMixtureFun_sub_mul_eq_tsum c (fun n hn ↦ hfₙ_pos n hn x₂ hx₂)
      (hsum_f x₂ hx₂) (hsum_g x₂ hx₂)]
  exact h_prop3 hx₁ hx₂ hx

/-- **Theorem 3.8 on $[0, \infty)$ (`\label{th8}`, `manuscript_revised__1_.tex`,
lines 475–480; repaired statement)**. -/
theorem theorem3_8_randomMax_likelihoodRatioGe {fₙ gₙ : ℕ → ℝ → ℝ} {p : ℕ → ℝ}
    (hfₙ_pos : ∀ n ∈ posNatSet, ∀ x ∈ Set.Ici 0, 0 < fₙ n x)
    (hgₙ_nonneg : ∀ n ∈ posNatSet, ∀ x ∈ Set.Ici 0, 0 ≤ gₙ n x)
    (hp_nonneg : ∀ n ∈ posNatSet, 0 ≤ p n)
    (hp_pos : ∃ n ∈ posNatSet, 0 < p n)
    (hsum_f : ∀ x ∈ Set.Ici 0, Summable (fun n : ℕ ↦ if 1 ≤ n then fₙ n x * p n else 0))
    (hsum_g : ∀ x ∈ Set.Ici 0, Summable (fun n : ℕ ↦ if 1 ≤ n then gₙ n x * p n else 0))
    (h_ratio_dec_n : ∀ x ∈ Set.Ici 0, AntitoneOn (fun n ↦ gₙ n x / fₙ n x) posNatSet)
    (h_self_lr : ∀ ⦃n₁ : ℕ⦄, n₁ ∈ posNatSet → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ posNatSet → n₁ ≤ n₂ →
      LikelihoodRatioLeOn (fₙ n₁) (fₙ n₂) (Set.Ici 0))
    (h_lr : ∀ n ∈ posNatSet, LikelihoodRatioLeOn (gₙ n) (fₙ n) (Set.Ici 0)) :
    LikelihoodRatioLeOn (randomMixtureFun gₙ p) (randomMixtureFun fₙ p) (Set.Ici 0) :=
  theorem3_8_randomMax_likelihoodRatioGe_on hfₙ_pos hgₙ_nonneg hp_nonneg hp_pos hsum_f hsum_g
    h_ratio_dec_n h_self_lr h_lr

/-! ## Genuine-Carrier Counterexample to the Literal Printed Statement of Theorem 3.8 -/

/-- The density $f_{n:n}(x) = n (1 - e^{-x})^{n-1} e^{-x}$ of the sample maximum
$X_{n:n} = \max(X_1, \dots, X_n)$ of i.i.d. $\mathrm{Exp}(1)$ random variables on $(0, \infty)$
(used in `counterexample_theorem3_8_literal`). -/
noncomputable def errataMaxDensityF (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) * (1 - Real.exp (-x)) ^ (n - 1) * Real.exp (-x)

theorem errataMaxDensityF_def (n : ℕ) (x : ℝ) :
    errataMaxDensityF n x = (n : ℝ) * (1 - Real.exp (-x)) ^ (n - 1) * Real.exp (-x) := by rfl

@[simp]
theorem errataMaxDensityF_apply (n : ℕ) (x : ℝ) :
    errataMaxDensityF n x = (n : ℝ) * (1 - Real.exp (-x)) ^ (n - 1) * Real.exp (-x) := by rfl

/-- The density $g_{n:n}(x) = (n + 1) (1 - e^{-x})^n e^{-x}$ of the sample maximum
$Y_{n:n} = \max(Y_1, \dots, Y_n)$ of independent components with $Y_1 \sim (1 - e^{-x})^2$ and
$Y_i \sim 1 - e^{-x}$ ($i \ge 2$) on $(0, \infty)$ (used in
`counterexample_theorem3_8_literal`). -/
noncomputable def errataMaxDensityG (n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) + 1) * (1 - Real.exp (-x)) ^ n * Real.exp (-x)

theorem errataMaxDensityG_def (n : ℕ) (x : ℝ) :
    errataMaxDensityG n x = ((n : ℝ) + 1) * (1 - Real.exp (-x)) ^ n * Real.exp (-x) := by rfl

@[simp]
theorem errataMaxDensityG_apply (n : ℕ) (x : ℝ) :
    errataMaxDensityG n x = ((n : ℝ) + 1) * (1 - Real.exp (-x)) ^ n * Real.exp (-x) := by rfl

/-- The point-mass probability mass function $p(1) = 1$, $p(n) = 0$ ($n \ne 1$) on $\mathcal{N}^+$
(used in `counterexample_theorem3_8_literal`). -/
def errataPMF (n : ℕ) : ℝ :=
  if n = 1 then 1 else 0

theorem errataPMF_def (n : ℕ) :
    errataPMF n = if n = 1 then 1 else 0 := by rfl

@[simp]
theorem errataPMF_apply (n : ℕ) :
    errataPMF n = if n = 1 then 1 else 0 := by rfl

/-- `errataMaxDensityF n` is the derivative of the maximum order statistic cumulative distribution
function $F_{n:n}(x) = \prod_{i=1}^n (1 - e^{-x}) = (1 - e^{-x})^n$ for $n \in \mathcal{N}^+$. -/
theorem hasDerivAt_errataMaxCdfF {n : ℕ} (_hn : n ∈ posNatSet) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ n) (errataMaxDensityF n x) x := by
  have h_inner : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-x)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
    have h2 := (hasDerivAt_const x (1 : ℝ)).sub h1.exp
    convert h2 using 1
    ring
  have h_pow := h_inner.pow n
  rw [errataMaxDensityF_apply]
  convert h_pow using 1

/-- `errataMaxDensityG n` is the derivative of the maximum order statistic cumulative distribution
function $G_{n:n}(x) = (1 - e^{-x})^2 \prod_{i=2}^n (1 - e^{-x}) = (1 - e^{-x})^{n+1}$. -/
theorem hasDerivAt_errataMaxCdfG (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ (n + 1)) (errataMaxDensityG n x) x := by
  have h := hasDerivAt_errataMaxCdfF (n := n + 1) (mem_posNatSet.mpr (by omega)) x
  convert h using 1
  simp [errataMaxDensityF_apply, errataMaxDensityG_apply]

private theorem one_sub_exp_neg_pos {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    0 < 1 - Real.exp (-x) := by
  rw [Set.mem_Ioi] at hx
  have : Real.exp (-x) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
  rw [Real.exp_zero] at this
  linarith

private theorem one_sub_exp_neg_mono :
    MonotoneOn (fun x : ℝ ↦ 1 - Real.exp (-x)) (Set.Ioi (0 : ℝ)) := by
  intro x₁ _ x₂ _ hx
  have : Real.exp (-x₂) ≤ Real.exp (-x₁) := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- **Counterexample to the literal unedited statement of Theorem 3.8 (`\label{th8}`,
`manuscript_revised__1_.tex`, line 477)**:
In line 477, the compiled text prints $n_1 \le n_2 \implies X_{n_1:n_1} \le_{lr} Y_{n_2:n_2}$ and
$X_{n:n} \ge_{lr} X_{n:n}$ instead of $X_{n_1:n_1} \le_{lr} X_{n_2:n_2}$ and
$X_{n:n} \ge_{lr} Y_{n:n}$. The genuine maximum order statistic densities `errataMaxDensityF` and
`errataMaxDensityG` on $(0, \infty)$ satisfy:
1. strict positivity on $\mathcal{N}^+ \times (0, \infty)$;
2. $n \mapsto g_{n:n}(x) / f_{n:n}(x)$ is decreasing (`AntitoneOn`) on $\mathcal{N}^+$ for every
   $x > 0$;
3. both the literal hypothesis $X_{n_1:n_1} \le_{lr} Y_{n_2:n_2}$ and the repaired hypothesis
   $X_{n_1:n_1} \le_{lr} X_{n_2:n_2}$ for all $n_1 \le n_2$ in $\mathcal{N}^+$;
4. the literal tautological hypothesis $X_{n:n} \ge_{lr} X_{n:n}$ for all $n \in \mathcal{N}^+$;
5. yet the conclusion $X_{N:N} \ge_{lr} Y_{N:N}$ fails on $(0, \infty)$. -/
theorem counterexample_theorem3_8_literal :
    (∀ n ∈ posNatSet, ∀ x ∈ Set.Ioi (0 : ℝ),
      0 < errataMaxDensityF n x ∧ 0 < errataMaxDensityG n x) ∧
    (∀ x ∈ Set.Ioi (0 : ℝ),
      AntitoneOn (fun n ↦ errataMaxDensityG n x / errataMaxDensityF n x) posNatSet) ∧
    (∀ ⦃n₁ : ℕ⦄, n₁ ∈ posNatSet → ∀ ⦃n₂ : ℕ⦄, n₂ ∈ posNatSet → n₁ ≤ n₂ →
      LikelihoodRatioLeOn (errataMaxDensityF n₁) (errataMaxDensityG n₂) (Set.Ioi (0 : ℝ)) ∧
        LikelihoodRatioLeOn (errataMaxDensityF n₁) (errataMaxDensityF n₂) (Set.Ioi (0 : ℝ))) ∧
    (∀ n ∈ posNatSet,
      LikelihoodRatioLeOn (errataMaxDensityF n) (errataMaxDensityF n) (Set.Ioi (0 : ℝ))) ∧
    ¬ LikelihoodRatioLeOn
      (randomMixtureFun errataMaxDensityG errataPMF)
      (randomMixtureFun errataMaxDensityF errataPMF)
      (Set.Ioi (0 : ℝ)) := by
  have hF_pos : ∀ n ∈ posNatSet, ∀ x ∈ Set.Ioi (0 : ℝ), 0 < errataMaxDensityF n x := by
    intro n hn x hx
    rw [mem_posNatSet] at hn
    rw [errataMaxDensityF_apply]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := one_sub_exp_neg_pos hx
    positivity
  have hG_pos : ∀ n ∈ posNatSet, ∀ x ∈ Set.Ioi (0 : ℝ), 0 < errataMaxDensityG n x := by
    intro n hn x hx
    rw [mem_posNatSet] at hn
    rw [errataMaxDensityG_apply]
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 := one_sub_exp_neg_pos hx
    positivity
  refine ⟨fun n hn x hx ↦ ⟨hF_pos n hn x hx, hG_pos n hn x hx⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx n₁ hn₁ n₂ hn₂ hn
    have hn₁' : 1 ≤ n₁ := mem_posNatSet.mp hn₁
    have hn₂' : 1 ≤ n₂ := mem_posNatSet.mp hn₂
    have h_ratio_eq : ∀ n : ℕ, 1 ≤ n →
        errataMaxDensityG n x / errataMaxDensityF n x =
          (((n : ℝ) + 1) / (n : ℝ)) * (1 - Real.exp (-x)) := by
      intro n hn'
      rw [errataMaxDensityG_apply, errataMaxDensityF_apply]
      have h_pow : (1 - Real.exp (-x)) ^ n =
          (1 - Real.exp (-x)) ^ (n - 1) * (1 - Real.exp (-x)) := by
        rw [← pow_succ, Nat.sub_add_cancel hn']
      rw [h_pow]
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by omega))
      have h1_ne : (1 - Real.exp (-x)) ^ (n - 1) ≠ 0 :=
        ne_of_gt (pow_pos (one_sub_exp_neg_pos hx) _)
      have hexp_ne : Real.exp (-x) ≠ 0 := ne_of_gt (Real.exp_pos _)
      field_simp
    dsimp only
    rw [h_ratio_eq n₁ hn₁', h_ratio_eq n₂ hn₂']
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (one_sub_exp_neg_pos hx))
    have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hn₂_pos hn₁_pos]
    have hn_r : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr hn
    linarith
  · intro n₁ hn₁ n₂ hn₂ hn
    have hn₁' : 1 ≤ n₁ := mem_posNatSet.mp hn₁
    have hn₂' : 1 ≤ n₂ := mem_posNatSet.mp hn₂
    constructor
    · rw [likelihoodRatioLeOn_iff]
      refine ⟨fun x hx ↦ le_of_lt (hF_pos n₁ hn₁ x hx),
        fun x hx ↦ le_of_lt (hG_pos n₂ hn₂ x hx), fun x₁ hx₁ x₂ hx₂ hx ↦ ?_⟩
      simp only [errataMaxDensityF_apply, errataMaxDensityG_apply]
      have h_pow_le :
          (1 - Real.exp (-x₁)) ^ (n₂ - (n₁ - 1)) ≤
            (1 - Real.exp (-x₂)) ^ (n₂ - (n₁ - 1)) :=
        pow_le_pow_left₀ (le_of_lt (one_sub_exp_neg_pos hx₁))
          (one_sub_exp_neg_mono hx₁ hx₂ hx) _
      have h_eq1 : (1 - Real.exp (-x₁)) ^ n₂ =
          (1 - Real.exp (-x₁)) ^ (n₁ - 1) * (1 - Real.exp (-x₁)) ^ (n₂ - (n₁ - 1)) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have h_eq2 : (1 - Real.exp (-x₂)) ^ n₂ =
          (1 - Real.exp (-x₂)) ^ (n₁ - 1) * (1 - Real.exp (-x₂)) ^ (n₂ - (n₁ - 1)) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have h_fac : 0 ≤ (n₁ : ℝ) * ((n₂ : ℝ) + 1) *
          (1 - Real.exp (-x₁)) ^ (n₁ - 1) * (1 - Real.exp (-x₂)) ^ (n₁ - 1) *
          Real.exp (-x₁) * Real.exp (-x₂) := by
        have := one_sub_exp_neg_pos hx₁
        have := one_sub_exp_neg_pos hx₂
        positivity
      calc (n₁ : ℝ) * (1 - Real.exp (-x₂)) ^ (n₁ - 1) * Real.exp (-x₂) *
            (((n₂ : ℝ) + 1) * (1 - Real.exp (-x₁)) ^ n₂ * Real.exp (-x₁))
          = ((n₁ : ℝ) * ((n₂ : ℝ) + 1) *
              (1 - Real.exp (-x₁)) ^ (n₁ - 1) * (1 - Real.exp (-x₂)) ^ (n₁ - 1) *
              Real.exp (-x₁) * Real.exp (-x₂)) *
              (1 - Real.exp (-x₁)) ^ (n₂ - (n₁ - 1)) := by
            rw [h_eq1]; ring
        _ ≤ ((n₁ : ℝ) * ((n₂ : ℝ) + 1) *
              (1 - Real.exp (-x₁)) ^ (n₁ - 1) * (1 - Real.exp (-x₂)) ^ (n₁ - 1) *
              Real.exp (-x₁) * Real.exp (-x₂)) *
              (1 - Real.exp (-x₂)) ^ (n₂ - (n₁ - 1)) :=
            mul_le_mul_of_nonneg_left h_pow_le h_fac
        _ = (n₁ : ℝ) * (1 - Real.exp (-x₁)) ^ (n₁ - 1) * Real.exp (-x₁) *
            (((n₂ : ℝ) + 1) * (1 - Real.exp (-x₂)) ^ n₂ * Real.exp (-x₂)) := by
            rw [h_eq2]; ring
    · rw [likelihoodRatioLeOn_iff]
      refine ⟨fun x hx ↦ le_of_lt (hF_pos n₁ hn₁ x hx),
        fun x hx ↦ le_of_lt (hF_pos n₂ hn₂ x hx), fun x₁ hx₁ x₂ hx₂ hx ↦ ?_⟩
      simp only [errataMaxDensityF_apply]
      have h_pow_le :
          (1 - Real.exp (-x₁)) ^ (n₂ - n₁) ≤
            (1 - Real.exp (-x₂)) ^ (n₂ - n₁) :=
        pow_le_pow_left₀ (le_of_lt (one_sub_exp_neg_pos hx₁))
          (one_sub_exp_neg_mono hx₁ hx₂ hx) _
      have h_eq1 : (1 - Real.exp (-x₁)) ^ (n₂ - 1) =
          (1 - Real.exp (-x₁)) ^ (n₁ - 1) * (1 - Real.exp (-x₁)) ^ (n₂ - n₁) := by
        rw [← pow_add, show n₁ - 1 + (n₂ - n₁) = n₂ - 1 by omega]
      have h_eq2 : (1 - Real.exp (-x₂)) ^ (n₂ - 1) =
          (1 - Real.exp (-x₂)) ^ (n₁ - 1) * (1 - Real.exp (-x₂)) ^ (n₂ - n₁) := by
        rw [← pow_add, show n₁ - 1 + (n₂ - n₁) = n₂ - 1 by omega]
      have h_fac : 0 ≤ (n₁ : ℝ) * (n₂ : ℝ) *
          (1 - Real.exp (-x₁)) ^ (n₁ - 1) * (1 - Real.exp (-x₂)) ^ (n₁ - 1) *
          Real.exp (-x₁) * Real.exp (-x₂) := by
        have := one_sub_exp_neg_pos hx₁
        have := one_sub_exp_neg_pos hx₂
        positivity
      calc (n₁ : ℝ) * (1 - Real.exp (-x₂)) ^ (n₁ - 1) * Real.exp (-x₂) *
            ((n₂ : ℝ) * (1 - Real.exp (-x₁)) ^ (n₂ - 1) * Real.exp (-x₁))
          = ((n₁ : ℝ) * (n₂ : ℝ) *
              (1 - Real.exp (-x₁)) ^ (n₁ - 1) * (1 - Real.exp (-x₂)) ^ (n₁ - 1) *
              Real.exp (-x₁) * Real.exp (-x₂)) *
              (1 - Real.exp (-x₁)) ^ (n₂ - n₁) := by
            rw [h_eq1]; ring
        _ ≤ ((n₁ : ℝ) * (n₂ : ℝ) *
              (1 - Real.exp (-x₁)) ^ (n₁ - 1) * (1 - Real.exp (-x₂)) ^ (n₁ - 1) *
              Real.exp (-x₁) * Real.exp (-x₂)) *
              (1 - Real.exp (-x₂)) ^ (n₂ - n₁) :=
            mul_le_mul_of_nonneg_left h_pow_le h_fac
        _ = (n₁ : ℝ) * (1 - Real.exp (-x₁)) ^ (n₁ - 1) * Real.exp (-x₁) *
            ((n₂ : ℝ) * (1 - Real.exp (-x₂)) ^ (n₂ - 1) * Real.exp (-x₂)) := by
            rw [h_eq2]; ring
  · intro n hn
    rw [likelihoodRatioLeOn_iff]
    refine ⟨fun x hx ↦ le_of_lt (hF_pos n hn x hx),
      fun x hx ↦ le_of_lt (hF_pos n hn x hx), fun x₁ _ x₂ _ _ ↦ by linarith⟩
  · rw [likelihoodRatioLeOn_iff]
    intro ⟨_, _, hmul⟩
    have h_mix : ∀ H : ℕ → ℝ → ℝ, ∀ x : ℝ,
        randomMixtureFun H errataPMF x = H 1 x := by
      intro H x
      rw [randomMixtureFun_apply]
      have h_eq : (fun n : ℕ ↦ if 1 ≤ n then H n x * errataPMF n else 0) =
          (fun n : ℕ ↦ if n = 1 then H 1 x else 0) := by
        ext n
        by_cases hn1 : n = 1
        · subst hn1; simp [errataPMF_apply]
        · simp [errataPMF_apply, hn1]
      rw [h_eq, tsum_ite_eq]
    have hineq := hmul (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num)
      (show (2 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num) (by norm_num)
    rw [h_mix, h_mix, h_mix, h_mix] at hineq
    simp only [errataMaxDensityF_apply, errataMaxDensityG_apply, Nat.cast_one,
      Nat.sub_self, pow_zero, pow_one, mul_one, one_mul] at hineq
    have hexp_pos : 0 < Real.exp (-1 : ℝ) * Real.exp (-2 : ℝ) :=
      mul_pos (Real.exp_pos _) (Real.exp_pos _)
    have hexp_lt : Real.exp (-2 : ℝ) < Real.exp (-1 : ℝ) :=
      Real.exp_lt_exp.mpr (by norm_num)
    nlinarith

end Papers.arxiv_2402_09174
