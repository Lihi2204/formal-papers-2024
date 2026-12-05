module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayle Sigarreta, Hugo Cruz-Suarez, "Zagreb
   Connection indices on polyomino chains and random polyomino chains", arXiv:2405.12389 (v1),
   https://arxiv.org/abs/2405.12389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12389.RandomChain
public import Mathlib.Probability.Moments.Variance

/-!
# Moments and Strong Laws of Zagreb Connection Indices on Random Polyomino Chains

Building on the canonical random polyomino chain model $RPC_n = RPC(n, p)$ and homogeneous
$8$-state triple Markov chain formalized in `Papers.arxiv_2405_12389.RandomChain`, this module
derives the exact expectations, sharp variances, window autocovariance sums, and strong laws of
large numbers for $ZC_1(RPC_n)$ and $ZC_2(RPC_n)$, and proves concrete counterexamples to the
misprinted variance and expectation polynomials in the source paper.

## Main declarations

* `Papers.arxiv_2405_12389.zc1MeanSlope`, `Papers.arxiv_2405_12389.zc1AsymptoticVar`,
  `Papers.arxiv_2405_12389.integral_g1_window`,
  `Papers.arxiv_2405_12389.integral_centered_g1_asymptoticVar`,
  `Papers.arxiv_2405_12389.integral_randomZC1`, `Papers.arxiv_2405_12389.variance_randomZC1`,
  `Papers.arxiv_2405_12389.ae_tendsto_randomZC1_div_n`: exact expectation, sharp variance,
  window autocovariance identity, and strong law for $ZC_1(RPC_n)$.
* `Papers.arxiv_2405_12389.zc2MeanSlope`, `Papers.arxiv_2405_12389.zc2AsymptoticVar`,
  `Papers.arxiv_2405_12389.integral_g2_window`,
  `Papers.arxiv_2405_12389.integral_centered_g2_asymptoticVar`,
  `Papers.arxiv_2405_12389.integral_randomZC2`, `Papers.arxiv_2405_12389.variance_randomZC2`,
  `Papers.arxiv_2405_12389.ae_tendsto_randomZC2_div_n`: repaired expectation, sharp variance,
  window autocovariance identity, and strong law for $ZC_2(RPC_n)$.
* `Papers.arxiv_2405_12389.printedZC1Variance`,
  `Papers.arxiv_2405_12389.variance_randomZC1_ne_printed_at_six_half`,
  `Papers.arxiv_2405_12389.printedZC2Expectation`, `Papers.arxiv_2405_12389.printedZC2Variance`,
  `Papers.arxiv_2405_12389.printedZC2MeanSlope`,
  `Papers.arxiv_2405_12389.integral_randomZC2_ne_printed_at_five_half`,
  `Papers.arxiv_2405_12389.integral_randomZC2_ne_printed_typo_corrected_at_six_third`,
  `Papers.arxiv_2405_12389.variance_randomZC2_ne_printed_at_eight_half`,
  `Papers.arxiv_2405_12389.not_ae_tendsto_randomZC2_div_n_printed`: explicit counterexamples
  to the misprinted formulas in Section `\label{s2}`.

## Source correspondence

* `template.tex` (`arXiv:2405.12389v1`):
  * Random chain model and $8$-state triple Markov chain:
    formalized in `Papers.arxiv_2405_12389.RandomChain`.
  * Section `\label{s2}`, Proposition `\label{p1}` (`L1022–1047`): `integral_randomZC1`,
    `variance_randomZC1`, `ae_tendsto_randomZC1_div_n`,
    `variance_randomZC1_ne_printed_at_six_half`.
  * Section `\label{s2}`, Proposition `\label{p2}` (`L1050–1074`): `integral_randomZC2`,
    `variance_randomZC2`, `ae_tendsto_randomZC2_div_n`,
    `integral_randomZC2_ne_printed_at_five_half`,
    `integral_randomZC2_ne_printed_typo_corrected_at_six_third`,
    `variance_randomZC2_ne_printed_at_eight_half`, `not_ae_tendsto_randomZC2_div_n_printed`.

## Formalization Notes

* In `arXiv:2405.12389v1`, Section `\label{s2}`, Proposition `\label{p1}` (`L1029–1030`), the
  printed variance formula for $ZC1_n$ ($n \ge 6$) has misprinted constant-in-$n$ coefficients on
  $1, p, p^2$ (`-6972`, `+2680p`, `+1360p^2` instead of `0`, `-1040p`, `+1648p^2`), giving a
  negative value at $n = 6, p = 1/2$.
* In `arXiv:2405.12389v1`, Section `\label{s2}`, Proposition `\label{p2}` (`L1053–1063`), the
  printed expectation, variance, and almost-sure limit for $ZC2_n$ list incorrect polynomial
  coefficients (including `-134n` for `-13n` and `-23p + 4p^2 - 13p^3 + 5p^4` instead of
  `-20p - 8p^2 + 2p^3 - p^4`), giving wrong values at $n = 8, p = 1/2$ (`20906153/256` vs.
  `202831/256`) and negative variance at $p = 1$, plus a false almost-sure limit.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_12389

/-! ### Helper Machinery for Finite-Window Polynomials and Stationary Variance -/

private def evalLinkSum : (d : ℕ) → ((Fin d → LinkType) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | d + 1, f =>
    evalLinkSum d (fun v ↦ f (Fin.cons .one v)) + evalLinkSum d (fun v ↦ f (Fin.cons .two v))

private lemma sum_pi_linkType_eq_evalLinkSum (d : ℕ) (f : (Fin d → LinkType) → ℝ) :
    ∑ u : Fin d → LinkType, f u = evalLinkSum d f := by
  induction d with
  | zero =>
    rw [evalLinkSum, Fintype.sum_unique]
    congr 1
  | succ d ih =>
    rw [evalLinkSum, ← (Fin.consEquiv (fun _ : Fin (d + 1) ↦ LinkType)).sum_comp,
      Fintype.sum_prod_type]
    have hlink (g : LinkType → ℝ) : ∑ x : LinkType, g x = g .one + g .two := by
      change Finset.univ.sum g = g .one + g .two
      have huniv : (Finset.univ : Finset LinkType) = {.one, .two} := rfl
      rw [huniv, Finset.sum_pair (by decide)]
    rw [hlink]
    dsimp only [Fin.consEquiv_apply]
    rw [ih, ih]

private lemma pairwise_disjoint_ico_two {a₀ b₀ a₁ b₁ : ℕ} (h : b₀ ≤ a₁ ∨ b₁ ≤ a₀) :
    let a : Fin 2 → ℕ := fun k ↦ match k with | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁
    let b : Fin 2 → ℕ := fun k ↦ match k with | ⟨0, _⟩ => b₀ | ⟨1, _⟩ => b₁
    Pairwise fun k₁ k₂ : Fin 2 ↦
      Disjoint (Finset.Ico (a k₁) (b k₁)) (Finset.Ico (a k₂) (b k₂)) := by
  intro a b k₁ k₂ hne
  fin_cases k₁ <;> fin_cases k₂
  · exact absurd rfl hne
  · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [a, b, Finset.mem_Ico] at hx1 hx2; omega
  · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [a, b, Finset.mem_Ico] at hx1 hx2; omega
  · exact absurd rfl hne

private lemma indep_ico_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℕ → Ω → LinkType}
    (hL : iIndepFun L P) (hL_meas : ∀ w, Measurable (L w))
    {a₀ k₀ a₁ k₁ : ℕ} (hdisj : a₀ + k₀ ≤ a₁ ∨ a₁ + k₁ ≤ a₀)
    (f₀ : (Fin k₀ → LinkType) → ℝ) (f₁ : (Fin k₁ → LinkType) → ℝ) :
    IndepFun (fun ω ↦ f₀ (fun i : Fin k₀ ↦ L (a₀ + i) ω))
      (fun ω ↦ f₁ (fun i : Fin k₁ ↦ L (a₁ + i) ω)) P := by
  let a : Fin 2 → ℕ := fun k ↦ match k with | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁
  let b : Fin 2 → ℕ := fun k ↦ match k with | ⟨0, _⟩ => a₀ + k₀ | ⟨1, _⟩ => a₁ + k₁
  let g : ∀ k : Fin 2, (Fin (b k - a k) → LinkType) → ℝ := fun k ↦
    match k with
    | ⟨0, _⟩ => fun u ↦ f₀ (fun i : Fin k₀ ↦ u ⟨i.1, by dsimp only [a, b]; omega⟩)
    | ⟨1, _⟩ => fun u ↦ f₁ (fun i : Fin k₁ ↦ u ⟨i.1, by dsimp only [a, b]; omega⟩)
  have hind := iIndepFun_of_comp_ico hL hL_meas (a := a) (b := b)
    (pairwise_disjoint_ico_two hdisj) (f := g) (fun _ ↦ Measurable.of_discrete)
  have hind01 := hind.indepFun (show (0 : Fin 2) ≠ 1 by decide)
  refine hind01.congr ?_ ?_
  · exact .of_forall fun ω ↦ by
      change f₀ (fun i : Fin k₀ ↦ L (a 0 + i.1) ω) = f₀ (fun i : Fin k₀ ↦ L (a₀ + i) ω)
      rfl
  · exact .of_forall fun ω ↦ by
      change f₁ (fun i : Fin k₁ ↦ L (a 1 + i.1) ω) = f₁ (fun i : Fin k₁ ↦ L (a₁ + i) ω)
      rfl

private lemma g2_1111 : g2 .one .one .one .one = 48 := by rw [g2_def]; decide
private lemma g2_1112 : g2 .one .one .one .two = 68 := by rw [g2_def]; decide
private lemma g2_1121 : g2 .one .one .two .one = 58 := by rw [g2_def]; decide
private lemma g2_1122 : g2 .one .one .two .two = 72 := by rw [g2_def]; decide
private lemma g2_1211 : g2 .one .two .one .one = 51 := by rw [g2_def]; decide
private lemma g2_1212 : g2 .one .two .one .two = 71 := by rw [g2_def]; decide
private lemma g2_1221 : g2 .one .two .two .one = 59 := by rw [g2_def]; decide
private lemma g2_1222 : g2 .one .two .two .two = 74 := by rw [g2_def]; decide
private lemma g2_2111 : g2 .two .one .one .one = 49 := by rw [g2_def]; decide
private lemma g2_2112 : g2 .two .one .one .two = 70 := by rw [g2_def]; decide
private lemma g2_2121 : g2 .two .one .two .one = 59 := by rw [g2_def]; decide
private lemma g2_2122 : g2 .two .one .two .two = 74 := by rw [g2_def]; decide
private lemma g2_2211 : g2 .two .two .one .one = 51 := by rw [g2_def]; decide
private lemma g2_2212 : g2 .two .two .one .two = 72 := by rw [g2_def]; decide
private lemma g2_2221 : g2 .two .two .two .one = 60 := by rw [g2_def]; decide
private lemma g2_2222 : g2 .two .two .two .two = 75 := by rw [g2_def]; decide

private lemma zc1_4_11 : zc1ChainReal [.one, .one] = 84 := by
  rw [← natCast_zc1Chain, zc1Chain_four_11]; norm_num
private lemma zc1_4_12 : zc1ChainReal [.one, .two] = 96 := by
  rw [← natCast_zc1Chain, zc1Chain_four_12]; norm_num
private lemma zc1_4_21 : zc1ChainReal [.two, .one] = 96 := by
  rw [← natCast_zc1Chain, zc1Chain_four_21]; norm_num
private lemma zc1_4_22 : zc1ChainReal [.two, .two] = 108 := by
  rw [← natCast_zc1Chain, zc1Chain_four_22]; norm_num

private lemma zc2_5_111 : zc2ChainReal [.one, .one, .one] = 162 := by
  rw [← natCast_zc2Chain, zc2Chain_five_111]; norm_num
private lemma zc2_5_112 : zc2ChainReal [.one, .one, .two] = 181 := by
  rw [← natCast_zc2Chain, zc2Chain_five_112]; norm_num
private lemma zc2_5_121 : zc2ChainReal [.one, .two, .one] = 188 := by
  rw [← natCast_zc2Chain, zc2Chain_five_121]; norm_num
private lemma zc2_5_122 : zc2ChainReal [.one, .two, .two] = 202 := by
  rw [← natCast_zc2Chain, zc2Chain_five_122]; norm_num
private lemma zc2_5_211 : zc2ChainReal [.two, .one, .one] = 181 := by
  rw [← natCast_zc2Chain, zc2Chain_five_211]; norm_num
private lemma zc2_5_212 : zc2ChainReal [.two, .one, .two] = 200 := by
  rw [← natCast_zc2Chain, zc2Chain_five_212]; norm_num
private lemma zc2_5_221 : zc2ChainReal [.two, .two, .one] = 202 := by
  rw [← natCast_zc2Chain, zc2Chain_five_221]; norm_num
private lemma zc2_5_222 : zc2ChainReal [.two, .two, .two] = 216 := by
  rw [← natCast_zc2Chain, zc2Chain_five_222]; norm_num

/-! ### Proposition 5: Exact Mean, Variance, Strong Law, and Variance Erratum for $ZC_1(RPC_n)$ -/

/-- Asymptotic per-step mean slope $\mu_1(p) = 50 - 18p + 2p^2 - 2p^3$ for $ZC_1(RPC_n)$. -/
def zc1MeanSlope (p : ℝ) : ℝ :=
  50 - 18 * p + 2 * p ^ 2 - 2 * p ^ 3

theorem zc1MeanSlope_def (p : ℝ) :
    zc1MeanSlope p = 50 - 18 * p + 2 * p ^ 2 - 2 * p ^ 3 := by
  unfold zc1MeanSlope; rfl

/-- Asymptotic variance $\sigma_1^2(p) = 4p(1-p)(5p^4 - 7p^3 + 56p^2 - 35p + 81)$ for
$ZC_1(RPC_n)$. -/
def zc1AsymptoticVar (p : ℝ) : ℝ :=
  4 * p * (1 - p) * (5 * p ^ 4 - 7 * p ^ 3 + 56 * p ^ 2 - 35 * p + 81)

theorem zc1AsymptoticVar_def (p : ℝ) :
    zc1AsymptoticVar p =
      4 * p * (1 - p) * (5 * p ^ 4 - 7 * p ^ 3 + 56 * p ^ 2 - 35 * p + 81) := by
  unfold zc1AsymptoticVar; rfl

private lemma fin_cons_1 {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 1) → α) :
    @Fin.cons (n + 1) (fun _ ↦ α) a f 1 = f 0 := rfl

private lemma fin_cons_2 {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 2) → α) :
    @Fin.cons (n + 2) (fun _ ↦ α) a f 2 = f 1 := rfl

private lemma fin_cons_3 {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 3) → α) :
    @Fin.cons (n + 3) (fun _ ↦ α) a f 3 = f 2 := rfl

private lemma fin_cons_4 {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 4) → α) :
    @Fin.cons (n + 4) (fun _ ↦ α) a f 4 = f 3 := rfl

private lemma fin_cons_5 {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 5) → α) :
    @Fin.cons (n + 5) (fun _ ↦ α) a f 5 = f 4 := rfl

private lemma fin_cons_6 {α : Type*} {n : ℕ} (a : α) (f : Fin (n + 6) → α) :
    @Fin.cons (n + 6) (fun _ ↦ α) a f 6 = f 5 := rfl

section ZC1Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : ℝ} {L : ℕ → Ω → LinkType}

/-- Single-window expectation $\mathbb{E}[g_1(L_0, L_1, L_2)] = \mu_1(p)$. -/
theorem integral_g1_window (hL : IsRandomPolyominoLinks P p L) :
    ∫ ω, (g1 (L 0 ω) (L 1 ω) (L 2 ω) : ℝ) ∂P = zc1MeanSlope p := by
  let ψ : (Fin 3 → LinkType) → ℝ := fun u ↦ (g1 (u 0) (u 1) (u 2) : ℝ)
  have hrew : (fun ω ↦ (g1 (L 0 ω) (L 1 ω) (L 2 ω) : ℝ)) =
      fun ω ↦ ψ (fun r : Fin 3 ↦ L (0 + r) ω) := by
    ext ω; dsimp only [ψ]; simp
  rw [hrew, hL.integral_window_eq_sum 3 0 ψ, sum_pi_linkType_eq_evalLinkSum]
  dsimp only [evalLinkSum, ψ]
  simp only [Fin.prod_univ_three, Fin.cons_zero, fin_cons_1, fin_cons_2,
    linkProb_one, linkProb_two,
    g1_111, g1_112, g1_121, g1_122, g1_211, g1_212, g1_221, g1_222]
  rw [zc1MeanSlope_def]
  ring

private lemma integral_zc1_four (hL : IsRandomPolyominoLinks P p L) :
    ∫ ω, zc1ChainReal [L 0 ω, L 1 ω] ∂P = 108 - 24 * p := by
  let ψ : (Fin 2 → LinkType) → ℝ := fun u ↦ zc1ChainReal [u 0, u 1]
  have hrew : (fun ω ↦ zc1ChainReal [L 0 ω, L 1 ω]) =
      fun ω ↦ ψ (fun r : Fin 2 ↦ L (0 + r) ω) := by
    ext ω; dsimp only [ψ]; simp
  rw [hrew, hL.integral_window_eq_sum 2 0 ψ, sum_pi_linkType_eq_evalLinkSum]
  dsimp only [evalLinkSum, ψ]
  simp only [Fin.prod_univ_two, Fin.cons_zero, fin_cons_1, linkProb_one, linkProb_two,
    zc1_4_11, zc1_4_12, zc1_4_21, zc1_4_22]
  ring

/-- Centered $2$-dependent window autocovariance identity for $g_1$:
$$\mathbb{E}\!\left[Y_0\left(Y_0 + 2(Y_1 + Y_2)\right)\right] = \sigma_1^2(p).$$ -/
theorem integral_centered_g1_asymptoticVar (hL : IsRandomPolyominoLinks P p L) :
    ∫ ω, ((g1 (L 0 ω) (L 1 ω) (L 2 ω) : ℝ) - zc1MeanSlope p) *
        (((g1 (L 0 ω) (L 1 ω) (L 2 ω) : ℝ) - zc1MeanSlope p) +
          2 * ∑ r ∈ Finset.Icc 1 2,
            ((g1 (L r ω) (L (r + 1) ω) (L (r + 2) ω) : ℝ) - zc1MeanSlope p)) ∂P =
      zc1AsymptoticVar p := by
  let ψ : (Fin 5 → LinkType) → ℝ := fun u ↦
    ((g1 (u 0) (u 1) (u 2) : ℝ) - zc1MeanSlope p) *
      (((g1 (u 0) (u 1) (u 2) : ℝ) - zc1MeanSlope p) +
        2 * (((g1 (u 1) (u 2) (u 3) : ℝ) - zc1MeanSlope p) +
          ((g1 (u 2) (u 3) (u 4) : ℝ) - zc1MeanSlope p)))
  have hrew :
      (fun ω ↦ ((g1 (L 0 ω) (L 1 ω) (L 2 ω) : ℝ) - zc1MeanSlope p) *
        (((g1 (L 0 ω) (L 1 ω) (L 2 ω) : ℝ) - zc1MeanSlope p) +
          2 * ∑ r ∈ Finset.Icc 1 2,
            ((g1 (L r ω) (L (r + 1) ω) (L (r + 2) ω) : ℝ) - zc1MeanSlope p))) =
      fun ω ↦ ψ (fun r : Fin 5 ↦ L (0 + r) ω) := by
    ext ω
    have hicc : Finset.Icc 1 2 = {1, 2} := rfl
    dsimp only [ψ]
    rw [hicc, Finset.sum_pair (by decide)]
    simp only [Fin.coe_ofNat_eq_mod, Nat.mod_succ, zero_add]
  rw [hrew, hL.integral_window_eq_sum 5 0 ψ, sum_pi_linkType_eq_evalLinkSum]
  dsimp only [evalLinkSum, ψ]
  simp only [Fin.prod_univ_five, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
    linkProb_one, linkProb_two,
    g1_111, g1_112, g1_121, g1_122, g1_211, g1_212, g1_221, g1_222]
  rw [zc1MeanSlope_def, zc1AsymptoticVar_def]
  ring

/-- **Proposition 5 (expectation)**: for every $n \ge 4$,
$$\mathbb{E}(ZC_1(RPC_n)) = 50n - 92 - 6(3n - 8)p + 2(n - 4)p^2(1 - p).$$ -/
theorem integral_randomZC1 (hL : IsRandomPolyominoLinks P p L) {n : ℕ} (hn : 4 ≤ n) :
    ∫ ω, randomZC1 L n ω ∂P =
      50 * (n : ℝ) - 92 - 6 * (3 * (n : ℝ) - 8) * p +
        2 * ((n : ℝ) - 4) * p ^ 2 * (1 - p) := by
  have hdecomp : randomZC1 L n =
      fun ω ↦ zc1ChainReal [L 0 ω, L 1 ω] +
        ∑ j ∈ Finset.range (n - 4), (g1 (L j ω) (L (j + 1) ω) (L (j + 2) ω) : ℝ) :=
    funext (randomZC1_eq_sum_g1 L hn)
  have hinit_int : Integrable (fun ω ↦ zc1ChainReal [L 0 ω, L 1 ω]) P :=
    Integrable.of_bound
      ((Measurable.of_discrete (f := fun u : Fin 2 → LinkType ↦ zc1ChainReal [u 0, u 1])).comp
        (measurable_pi_iff.mpr fun r : Fin 2 ↦ hL.measurable_link r)).aestronglyMeasurable
      108 (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        cases L 0 ω <;> cases L 1 ω <;>
          simp only [zc1_4_11, zc1_4_12, zc1_4_21, zc1_4_22] <;> norm_num)
  have hg1_int : ∀ j, Integrable (fun ω ↦ (g1 (L j ω) (L (j + 1) ω) (L (j + 2) ω) : ℝ)) P :=
    fun j ↦ Integrable.of_bound
      ((Measurable.of_discrete (f := fun u : Fin 3 → LinkType ↦
        (g1 (u 0) (u 1) (u 2) : ℝ))).comp
        (measurable_pi_iff.mpr fun r : Fin 3 ↦ hL.measurable_link (j + r))).aestronglyMeasurable
      50 (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        have hle : g1 (L j ω) (L (j + 1) ω) (L (j + 2) ω) ≤ 50 :=
          (g1_bounds (L j ω) (L (j + 1) ω) (L (j + 2) ω)).2
        exact_mod_cast hle)
  have hg1_shift : ∀ j,
      ∫ ω, (g1 (L j ω) (L (j + 1) ω) (L (j + 2) ω) : ℝ) ∂P = zc1MeanSlope p := by
    intro j
    have hid := identDistrib_window hL.indep hL.identDistrib hL.measurable_link
      (Measurable.of_discrete (f := fun u : Fin 3 → LinkType ↦ (g1 (u 0) (u 1) (u 2) : ℝ))) j
    have hrew : (fun ω ↦ (g1 (L j ω) (L (j + 1) ω) (L (j + 2) ω) : ℝ)) =
        fun ω ↦ (fun u : Fin 3 → LinkType ↦ (g1 (u 0) (u 1) (u 2) : ℝ))
          (fun r : Fin 3 ↦ L (j + r) ω) := by
      ext ω; simp
    rw [hrew, hid.integral_eq]
    have hrew0 : (fun ω ↦ (g1 (L (0 + (0 : Fin 3).1) ω) (L (0 + (1 : Fin 3).1) ω)
          (L (0 + (2 : Fin 3).1) ω) : ℝ)) =
        fun ω ↦ (g1 (L 0 ω) (L 1 ω) (L 2 ω) : ℝ) := by
      ext ω; simp
    change ∫ ω, (g1 (L (0 + (0 : Fin 3).1) ω) (L (0 + (1 : Fin 3).1) ω)
        (L (0 + (2 : Fin 3).1) ω) : ℝ) ∂P = zc1MeanSlope p
    rw [hrew0, integral_g1_window hL]
  rw [hdecomp, integral_add hinit_int (integrable_finsetSum _ fun j _ ↦ hg1_int j),
    integral_zc1_four hL, integral_finsetSum _ fun j _ ↦ hg1_int j]
  simp_rw [hg1_shift]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_ofNat]
  rw [zc1MeanSlope_def]
  ring

/-- **Proposition 5 (repaired variance)**: for every $n \ge 6$,
$$\mathbb{V}(ZC_1(RPC_n)) = 4\bigl((81n - 260)p + (-116n + 412)p^2 + (91n - 396)p^3
  + (-63n + 282)p^4 + (12n - 64)p^5 + (-5n + 26)p^6\bigr).$$ -/
theorem variance_randomZC1 (hL : IsRandomPolyominoLinks P p L) {n : ℕ} (hn : 6 ≤ n) :
    ProbabilityTheory.variance (randomZC1 L n) P =
      4 * ((81 * (n : ℝ) - 260) * p + (-116 * (n : ℝ) + 412) * p ^ 2 +
        (91 * (n : ℝ) - 396) * p ^ 3 + (-63 * (n : ℝ) + 282) * p ^ 4 +
        (12 * (n : ℝ) - 64) * p ^ 5 + (-5 * (n : ℝ) + 26) * p ^ 6) := by
  let Z₀ : Ω → ℝ := fun ω ↦ zc1ChainReal [L 0 ω, L 1 ω]
  let W₀ : Ω → ℝ := fun ω ↦ Z₀ ω - (108 - 24 * p)
  let Y₁ : ℕ → Ω → ℝ := fun j ω ↦
    (g1 (L j ω) (L (j + 1) ω) (L (j + 2) ω) : ℝ) - zc1MeanSlope p
  have hZ₀_meas : Measurable Z₀ :=
    (Measurable.of_discrete (f := fun u : Fin 2 → LinkType ↦ zc1ChainReal [u 0, u 1])).comp
      (measurable_pi_iff.mpr fun r : Fin 2 ↦ hL.measurable_link r)
  have hW₀_meas : Measurable W₀ := hZ₀_meas.sub measurable_const
  have hZ₀_bd : ∀ ω, |Z₀ ω| ≤ 108 := fun ω ↦ by
    dsimp only [Z₀]
    cases L 0 ω <;> cases L 1 ω <;>
      simp only [zc1_4_11, zc1_4_12, zc1_4_21, zc1_4_22] <;> norm_num
  have hW₀_bd : ∃ B, ∀ ω, |W₀ ω| ≤ B := by
    refine ⟨108 + |108 - 24 * p|, fun ω ↦ ?_⟩
    calc |W₀ ω| ≤ |Z₀ ω| + |108 - 24 * p| := abs_sub _ _
      _ ≤ 108 + |108 - 24 * p| := by linarith [hZ₀_bd ω]
  have hW₀_mean : ∫ ω, W₀ ω ∂P = 0 := by
    have hZ₀_int : Integrable Z₀ P :=
      Integrable.of_bound hZ₀_meas.aestronglyMeasurable 108
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hZ₀_bd ω)
    simp only [W₀]
    rw [integral_sub hZ₀_int (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_zc1_four hL, sub_self]
  have hY₁_meas : ∀ j, Measurable (Y₁ j) := fun j ↦
    ((Measurable.of_discrete (f := fun u : Fin 3 → LinkType ↦
      (g1 (u 0) (u 1) (u 2) : ℝ) - zc1MeanSlope p)).comp
      (measurable_pi_iff.mpr fun r : Fin 3 ↦ hL.measurable_link (j + r)))
  have hY₁_bd : ∃ B, ∀ j ω, |Y₁ j ω| ≤ B := by
    refine ⟨50 + |zc1MeanSlope p|, fun j ω ↦ ?_⟩
    have hg_bd : |(g1 (L j ω) (L (j + 1) ω) (L (j + 2) ω) : ℝ)| ≤ 50 := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      have hle : g1 (L j ω) (L (j + 1) ω) (L (j + 2) ω) ≤ 50 :=
        (g1_bounds (L j ω) (L (j + 1) ω) (L (j + 2) ω)).2
      exact_mod_cast hle
    calc |Y₁ j ω| ≤ |(g1 (L j ω) (L (j + 1) ω) (L (j + 2) ω) : ℝ)| + |zc1MeanSlope p| :=
          abs_sub _ _
      _ ≤ 50 + |zc1MeanSlope p| := by linarith
  have hY₁_mean : ∀ j, ∫ ω, Y₁ j ω ∂P = 0 := fun j ↦ by
    have hid := identDistrib_window hL.indep hL.identDistrib hL.measurable_link
      (Measurable.of_discrete (f := fun u : Fin 3 → LinkType ↦
        (g1 (u 0) (u 1) (u 2) : ℝ) - zc1MeanSlope p)) j
    have h0 : ∫ ω, Y₁ 0 ω ∂P = 0 := by
      have hg0_int : Integrable (fun ω ↦ (g1 (L 0 ω) (L 1 ω) (L 2 ω) : ℝ)) P :=
        Integrable.of_bound
          ((Measurable.of_discrete (f := fun u : Fin 3 → LinkType ↦
            (g1 (u 0) (u 1) (u 2) : ℝ))).comp
            (measurable_pi_iff.mpr fun r : Fin 3 ↦ hL.measurable_link r)).aestronglyMeasurable
          50 (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            have hle : g1 (L 0 ω) (L 1 ω) (L 2 ω) ≤ 50 :=
              (g1_bounds (L 0 ω) (L 1 ω) (L 2 ω)).2
            exact_mod_cast hle)
      simp only [Y₁]
      rw [integral_sub hg0_int (integrable_const _), integral_const, probReal_univ, one_smul,
        integral_g1_window hL, sub_self]
    have hj_eq : ∫ ω, Y₁ j ω ∂P = ∫ ω, Y₁ 0 ω ∂P := by
      simpa [Y₁] using hid.integral_eq
    rw [hj_eq, h0]
  have hWY_indep : ∀ j, 2 ≤ j → IndepFun W₀ (Y₁ j) P := fun j hj ↦ by
    simpa [W₀, Z₀, Y₁, Fin.add_def] using indep_ico_two hL.indep hL.measurable_link
      (a₀ := 0) (k₀ := 2) (a₁ := j) (k₁ := 3) (Or.inl hj)
      (fun u ↦ zc1ChainReal [u 0, u 1] - (108 - 24 * p))
      (fun u ↦ (g1 (u 0) (u 1) (u 2) : ℝ) - zc1MeanSlope p)
  have hYY_indep : ∀ j k, 3 ≤ j - k ∨ 3 ≤ k - j → IndepFun (Y₁ j) (Y₁ k) P := fun j k hjk ↦ by
    simpa [Y₁, Fin.add_def] using indep_ico_two hL.indep hL.measurable_link
      (a₀ := j) (k₀ := 3) (a₁ := k) (k₁ := 3) (by omega)
      (fun u ↦ (g1 (u 0) (u 1) (u 2) : ℝ) - zc1MeanSlope p)
      (fun u ↦ (g1 (u 0) (u 1) (u 2) : ℝ) - zc1MeanSlope p)
  have hcenter : ∀ ω, randomZC1 L n ω - ∫ ω', randomZC1 L n ω' ∂P =
      W₀ ω + ∑ j ∈ Finset.range (n - 4), Y₁ j ω := by
    intro ω
    rw [randomZC1_eq_sum_g1 L (by omega) ω, integral_randomZC1 hL (by omega)]
    simp only [W₀, Z₀, Y₁, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_sub (show 4 ≤ n by omega), Nat.cast_ofNat, zc1MeanSlope_def]
    ring
  rw [variance_eq_integral (measurable_randomZC1 hL.measurable_link n).aemeasurable]
  simp_rw [hcenter]
  rw [integral_sq_init_add_range_zero_mean hW₀_meas hW₀_bd hW₀_mean hY₁_meas hY₁_bd hY₁_mean
    hWY_indep hYY_indep (show 2 ≤ n - 4 by omega)]
  have hshift_sq : ∀ j, ∫ ω, Y₁ j ω ^ 2 ∂P = ∫ ω, Y₁ 0 ω ^ 2 ∂P := fun j ↦ by
    have hid := identDistrib_window hL.indep hL.identDistrib hL.measurable_link
      (Measurable.of_discrete (f := fun u : Fin 3 → LinkType ↦
        ((g1 (u 0) (u 1) (u 2) : ℝ) - zc1MeanSlope p) ^ 2)) j
    simpa [Y₁] using hid.integral_eq
  have hshift_cov1 : ∀ j, ∫ ω, Y₁ j ω * Y₁ (j + 1) ω ∂P = ∫ ω, Y₁ 0 ω * Y₁ 1 ω ∂P := fun j ↦ by
    have hid := identDistrib_window hL.indep hL.identDistrib hL.measurable_link
      (Measurable.of_discrete (f := fun u : Fin 4 → LinkType ↦
        ((g1 (u 0) (u 1) (u 2) : ℝ) - zc1MeanSlope p) *
          ((g1 (u 1) (u 2) (u 3) : ℝ) - zc1MeanSlope p))) j
    simpa [Y₁, Nat.add_assoc] using hid.integral_eq
  have hshift_cov2 : ∀ j, ∫ ω, Y₁ j ω * Y₁ (j + 2) ω ∂P = ∫ ω, Y₁ 0 ω * Y₁ 2 ω ∂P := fun j ↦ by
    have hid := identDistrib_window hL.indep hL.identDistrib hL.measurable_link
      (Measurable.of_discrete (f := fun u : Fin 5 → LinkType ↦
        ((g1 (u 0) (u 1) (u 2) : ℝ) - zc1MeanSlope p) *
          ((g1 (u 2) (u 3) (u 4) : ℝ) - zc1MeanSlope p))) j
    simpa [Y₁, Nat.add_assoc] using hid.integral_eq
  have hicc12 : Finset.Icc 1 2 = {1, 2} := rfl
  rw [Finset.sum_range_succ, Finset.sum_range_one, hicc12,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp_rw [hshift_sq, hshift_cov1, hshift_cov2]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_sub (show 4 ≤ n by omega), Nat.cast_sub (show 1 ≤ n - 4 by omega),
    Nat.cast_sub (show 2 ≤ n - 4 by omega), Nat.cast_ofNat]
  have hterm_W₀_sq : ∫ ω, W₀ ω ^ 2 ∂P = 288 * p * (1 - p) := by
    let ψ : (Fin 2 → LinkType) → ℝ := fun u ↦ (zc1ChainReal [u 0, u 1] - (108 - 24 * p)) ^ 2
    have hrew : (fun ω ↦ W₀ ω ^ 2) = fun ω ↦ ψ (fun r : Fin 2 ↦ L (0 + r) ω) := by
      ext ω; dsimp only [W₀, Z₀, ψ]; simp
    rw [hrew, hL.integral_window_eq_sum 2 0 ψ, sum_pi_linkType_eq_evalLinkSum]
    dsimp only [evalLinkSum, ψ]
    simp only [Fin.prod_univ_two, Fin.cons_zero, fin_cons_1, linkProb_one, linkProb_two,
      zc1_4_11, zc1_4_12, zc1_4_21, zc1_4_22]
    ring
  have hterm_WY0 : ∫ ω, W₀ ω * Y₁ 0 ω ∂P =
      24 * p * (1 - p) * (2 * p ^ 2 - p + 2) := by
    let ψ : (Fin 3 → LinkType) → ℝ := fun u ↦
      (zc1ChainReal [u 0, u 1] - (108 - 24 * p)) * ((g1 (u 0) (u 1) (u 2) : ℝ) - zc1MeanSlope p)
    have hrew : (fun ω ↦ W₀ ω * Y₁ 0 ω) = fun ω ↦ ψ (fun r : Fin 3 ↦ L (0 + r) ω) := by
      ext ω; dsimp only [W₀, Z₀, Y₁, ψ]; simp
    rw [hrew, hL.integral_window_eq_sum 3 0 ψ, sum_pi_linkType_eq_evalLinkSum]
    dsimp only [evalLinkSum, ψ]
    simp only [Fin.prod_univ_three, Fin.cons_zero, fin_cons_1, fin_cons_2,
      linkProb_one, linkProb_two,
      zc1_4_11, zc1_4_12, zc1_4_21, zc1_4_22,
      g1_111, g1_112, g1_121, g1_122, g1_211, g1_212, g1_221, g1_222]
    rw [zc1MeanSlope_def]
    ring
  have hterm_WY1 : ∫ ω, W₀ ω * Y₁ 1 ω ∂P =
      24 * p * (1 - p) * (p ^ 2 - p + 1) := by
    let ψ : (Fin 4 → LinkType) → ℝ := fun u ↦
      (zc1ChainReal [u 0, u 1] - (108 - 24 * p)) * ((g1 (u 1) (u 2) (u 3) : ℝ) - zc1MeanSlope p)
    have hrew : (fun ω ↦ W₀ ω * Y₁ 1 ω) = fun ω ↦ ψ (fun r : Fin 4 ↦ L (0 + r) ω) := by
      ext ω; dsimp only [W₀, Z₀, Y₁, ψ]; simp
    rw [hrew, hL.integral_window_eq_sum 4 0 ψ, sum_pi_linkType_eq_evalLinkSum]
    dsimp only [evalLinkSum, ψ]
    simp only [Fin.prod_univ_four, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3,
      linkProb_one, linkProb_two,
      zc1_4_11, zc1_4_12, zc1_4_21, zc1_4_22,
      g1_111, g1_112, g1_121, g1_122, g1_211, g1_212, g1_221, g1_222]
    rw [zc1MeanSlope_def]
    ring
  have hterm_Y0_sq : ∫ ω, Y₁ 0 ω ^ 2 ∂P =
      4 * p * (1 - p) * (p ^ 4 - p ^ 3 + 18 * p ^ 2 - 15 * p + 51) := by
    let ψ : (Fin 3 → LinkType) → ℝ := fun u ↦ ((g1 (u 0) (u 1) (u 2) : ℝ) - zc1MeanSlope p) ^ 2
    have hrew : (fun ω ↦ Y₁ 0 ω ^ 2) = fun ω ↦ ψ (fun r : Fin 3 ↦ L (0 + r) ω) := by
      ext ω; dsimp only [Y₁, ψ]; simp
    rw [hrew, hL.integral_window_eq_sum 3 0 ψ, sum_pi_linkType_eq_evalLinkSum]
    dsimp only [evalLinkSum, ψ]
    simp only [Fin.prod_univ_three, Fin.cons_zero, fin_cons_1, fin_cons_2,
      linkProb_one, linkProb_two,
      g1_111, g1_112, g1_121, g1_122, g1_211, g1_212, g1_221, g1_222]
    rw [zc1MeanSlope_def]
    ring
  have hterm_Y01 : ∫ ω, Y₁ 0 ω * Y₁ 1 ω ∂P =
      4 * p * (1 - p) * (p ^ 4 - p ^ 3 + 10 * p ^ 2 - 2 * p + 8) := by
    let ψ : (Fin 4 → LinkType) → ℝ := fun u ↦
      ((g1 (u 0) (u 1) (u 2) : ℝ) - zc1MeanSlope p) *
        ((g1 (u 1) (u 2) (u 3) : ℝ) - zc1MeanSlope p)
    have hrew : (fun ω ↦ Y₁ 0 ω * Y₁ 1 ω) = fun ω ↦ ψ (fun r : Fin 4 ↦ L (0 + r) ω) := by
      ext ω; dsimp only [Y₁, ψ]; simp
    rw [hrew, hL.integral_window_eq_sum 4 0 ψ, sum_pi_linkType_eq_evalLinkSum]
    dsimp only [evalLinkSum, ψ]
    simp only [Fin.prod_univ_four, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3,
      linkProb_one, linkProb_two,
      g1_111, g1_112, g1_121, g1_122, g1_211, g1_212, g1_221, g1_222]
    rw [zc1MeanSlope_def]
    ring
  have hterm_Y02 : ∫ ω, Y₁ 0 ω * Y₁ 2 ω ∂P =
      4 * p * (1 - p) * (p ^ 2 - p + 1) * (p ^ 2 - p + 7) := by
    let ψ : (Fin 5 → LinkType) → ℝ := fun u ↦
      ((g1 (u 0) (u 1) (u 2) : ℝ) - zc1MeanSlope p) *
        ((g1 (u 2) (u 3) (u 4) : ℝ) - zc1MeanSlope p)
    have hrew : (fun ω ↦ Y₁ 0 ω * Y₁ 2 ω) = fun ω ↦ ψ (fun r : Fin 5 ↦ L (0 + r) ω) := by
      ext ω; dsimp only [Y₁, ψ]; simp
    rw [hrew, hL.integral_window_eq_sum 5 0 ψ, sum_pi_linkType_eq_evalLinkSum]
    dsimp only [evalLinkSum, ψ]
    simp only [Fin.prod_univ_five, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
      linkProb_one, linkProb_two,
      g1_111, g1_112, g1_121, g1_122, g1_211, g1_212, g1_221, g1_222]
    rw [zc1MeanSlope_def]
    ring
  rw [hterm_W₀_sq, hterm_WY0, hterm_WY1, hterm_Y0_sq, hterm_Y01, hterm_Y02]
  ring

/-- **Proposition 5 (strong law of large numbers)**:
$$\frac{ZC_1(RPC_n)}{n} \xrightarrow{\text{a.s.}} 50 - 18p + 2p^2 - 2p^3.$$ -/
theorem ae_tendsto_randomZC1_div_n (hL : IsRandomPolyominoLinks P p L) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ randomZC1 L n ω / (n : ℝ)) atTop (𝓝 (zc1MeanSlope p)) := by
  let φ : (Fin 3 → LinkType) → ℝ := fun u ↦ (g1 (u 0) (u 1) (u 2) : ℝ)
  have hslln := ae_tendsto_window_avg (m := 2) (φ := φ) (C := 50)
    hL.indep hL.identDistrib hL.measurable_link Measurable.of_discrete
    (fun u ↦ by
      dsimp only [φ]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      have hle : g1 (u 0) (u 1) (u 2) ≤ 50 := (g1_bounds (u 0) (u 1) (u 2)).2
      exact_mod_cast hle)
  have hmean : ∫ ω, φ (fun r : Fin 3 ↦ L (0 + r) ω) ∂P = zc1MeanSlope p := by
    simpa [φ] using integral_g1_window hL
  rw [hmean] at hslln
  filter_upwards [hslln] with ω hω
  exact tendsto_shifted_window_div_self 4 (zc1ChainReal [L 0 ω, L 1 ω]) (zc1MeanSlope p)
    (fun N ↦ ∑ j ∈ Finset.range N, φ (fun r : Fin 3 ↦ L (j + r) ω))
    hω (fun n ↦ randomZC1 L n ω) (fun n hn ↦ randomZC1_eq_sum_g1 L hn ω)

end ZC1Moments

/-- Verbatim printed variance formula for $ZC_1(RPC_n)$ in Proposition `\label{p1}`
(`arXiv:2405.12389v1`, `L1029–1030`). -/
def printedZC1Variance (n : ℕ) (p : ℝ) : ℝ :=
  4 * (-6972 + (324 * (n : ℝ) + 2680) * p + (-464 * (n : ℝ) + 1360) * p ^ 2 +
    (364 * (n : ℝ) - 1584) * p ^ 3 + (-252 * (n : ℝ) + 1128) * p ^ 4 +
    (48 * (n : ℝ) - 256) * p ^ 5 + (-20 * (n : ℝ) + 104) * p ^ 6)

theorem printedZC1Variance_def (n : ℕ) (p : ℝ) :
    printedZC1Variance n p =
      4 * (-6972 + (324 * (n : ℝ) + 2680) * p + (-464 * (n : ℝ) + 1360) * p ^ 2 +
        (364 * (n : ℝ) - 1584) * p ^ 3 + (-252 * (n : ℝ) + 1128) * p ^ 4 +
        (48 * (n : ℝ) - 256) * p ^ 5 + (-20 * (n : ℝ) + 104) * p ^ 6) := by
  unfold printedZC1Variance; rfl

/-- Erratum counterexample for Proposition `\label{p1}`: at $n = 6, p = 1/2$ on the canonical
random polyomino chain, $\mathbb{V}(ZC_1(RPC_6)) = 879/4 > 0$, whereas the printed formula
evaluates to $-19857 < 0$. -/
theorem variance_randomZC1_ne_printed_at_six_half :
    ProbabilityTheory.variance (randomZC1 canonicalLinkSeq 6)
        (canonicalRandomPolyominoMeasure (1 / 2) (by norm_num) (by norm_num)) ≠
      printedZC1Variance 6 (1 / 2) := by
  have hL := isRandomPolyominoLinks_canonical (p := 1 / 2) (by norm_num) (by norm_num)
  rw [variance_randomZC1 hL (le_refl 6)]
  norm_num [printedZC1Variance_def]

/-! ### Proposition 6: Repaired Mean, Variance, Strong Law, and Errata for $ZC_2(RPC_n)$ -/

/-- Repaired asymptotic per-step mean slope $\mu_2(p) = 75 - 20p - 8p^2 + 2p^3 - p^4$ for
$ZC_2(RPC_n)$. -/
def zc2MeanSlope (p : ℝ) : ℝ :=
  75 - 20 * p - 8 * p ^ 2 + 2 * p ^ 3 - p ^ 4

theorem zc2MeanSlope_def (p : ℝ) :
    zc2MeanSlope p = 75 - 20 * p - 8 * p ^ 2 + 2 * p ^ 3 - p ^ 4 := by
  unfold zc2MeanSlope; rfl

/-- Repaired asymptotic variance
$\sigma_2^2(p) = p(1-p)(400 + 704p - 78p^2 + 53p^3 + 93p^4 - 23p^5 + 7p^6)$ for $ZC_2(RPC_n)$. -/
def zc2AsymptoticVar (p : ℝ) : ℝ :=
  p * (1 - p) * (400 + 704 * p - 78 * p ^ 2 + 53 * p ^ 3 + 93 * p ^ 4 - 23 * p ^ 5 + 7 * p ^ 6)

theorem zc2AsymptoticVar_def (p : ℝ) :
    zc2AsymptoticVar p =
      p * (1 - p) * (400 + 704 * p - 78 * p ^ 2 + 53 * p ^ 3 + 93 * p ^ 4 -
        23 * p ^ 5 + 7 * p ^ 6) := by
  unfold zc2AsymptoticVar; rfl

section ZC2Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : ℝ} {L : ℕ → Ω → LinkType}

private lemma g2_window_integral_split313
    (hL : IsRandomPolyominoLinks P p L) (f g : LinkType → LinkType → LinkType → LinkType → ℝ) :
    ∫ ω, f (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) *
        g (L 3 ω) (L 4 ω) (L 5 ω) (L 6 ω) ∂P =
      ∑ x : LinkType, linkProb p x *
        (∫ ω, f (L 0 ω) (L 1 ω) (L 2 ω) x ∂P) *
        (∫ ω, g x (L 0 ω) (L 1 ω) (L 2 ω) ∂P) := by
  let ψ : (Fin 7 → LinkType) → ℝ := fun u ↦ f (u 0) (u 1) (u 2) (u 3) * g (u 3) (u 4) (u 5) (u 6)
  have hrew : (fun ω ↦ f (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) * g (L 3 ω) (L 4 ω) (L 5 ω) (L 6 ω)) =
      fun ω ↦ ψ (fun r : Fin 7 ↦ L (0 + r) ω) := by
    ext ω; dsimp only [ψ]; simp
  rw [hrew, hL.integral_window_eq_sum 7 0 ψ]
  have hf_int (x : LinkType) :
      ∫ ω, f (L 0 ω) (L 1 ω) (L 2 ω) x ∂P =
        ∑ a : Fin 3 → LinkType, (∏ r : Fin 3, linkProb p (a r)) * f (a 0) (a 1) (a 2) x := by
    let ψa : (Fin 3 → LinkType) → ℝ := fun a ↦ f (a 0) (a 1) (a 2) x
    have ha : (fun ω ↦ f (L 0 ω) (L 1 ω) (L 2 ω) x) =
        fun ω ↦ ψa (fun r : Fin 3 ↦ L (0 + r) ω) := by
      ext ω; dsimp only [ψa]; simp
    rw [ha, hL.integral_window_eq_sum 3 0 ψa]
  have hg_int (x : LinkType) :
      ∫ ω, g x (L 0 ω) (L 1 ω) (L 2 ω) ∂P =
        ∑ b : Fin 3 → LinkType, (∏ r : Fin 3, linkProb p (b r)) * g x (b 0) (b 1) (b 2) := by
    let ψb : (Fin 3 → LinkType) → ℝ := fun b ↦ g x (b 0) (b 1) (b 2)
    have hb : (fun ω ↦ g x (L 0 ω) (L 1 ω) (L 2 ω)) =
        fun ω ↦ ψb (fun r : Fin 3 ↦ L (0 + r) ω) := by
      ext ω; dsimp only [ψb]; simp
    rw [hb, hL.integral_window_eq_sum 3 0 ψb]
  simp_rw [hf_int, hg_int]
  let e : (Fin 3 → LinkType) × LinkType × (Fin 3 → LinkType) ≃ (Fin 7 → LinkType) :=
    { toFun := fun ⟨a, x, b⟩ r ↦
        if hr : r.1 < 3 then a ⟨r.1, hr⟩
        else if r.1 = 3 then x
        else b ⟨r.1 - 4, by omega⟩
      invFun := fun u ↦
        (fun i ↦ u ⟨i.1, by omega⟩, u 3, fun i ↦ u ⟨i.1 + 4, by omega⟩)
      left_inv := fun ⟨a, x, b⟩ ↦ by
        ext i <;> simp
      right_inv := fun u ↦ by
        ext r
        dsimp only
        split_ifs with h1 h2
        · rfl
        · congr 1; exact Fin.ext (by omega)
        · congr 1; exact Fin.ext (by dsimp only; omega) }
  rw [← e.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  have hsum_swap :
      (∑ a : Fin 3 → LinkType, ∑ x : LinkType, ∑ b : Fin 3 → LinkType,
          (∏ r : Fin 7, linkProb p (e (a, x, b) r)) * ψ (e (a, x, b))) =
        ∑ x : LinkType, ∑ a : Fin 3 → LinkType, ∑ b : Fin 3 → LinkType,
          (∏ r : Fin 7, linkProb p (e (a, x, b) r)) * ψ (e (a, x, b)) :=
    Finset.sum_comm
  rw [hsum_swap]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hrhs :
      linkProb p x *
          (∑ a : Fin 3 → LinkType, (∏ r : Fin 3, linkProb p (a r)) * f (a 0) (a 1) (a 2) x) *
          (∑ b : Fin 3 → LinkType, (∏ r : Fin 3, linkProb p (b r)) * g x (b 0) (b 1) (b 2)) =
        ∑ a : Fin 3 → LinkType, ∑ b : Fin 3 → LinkType,
          (linkProb p x * (∏ r : Fin 3, linkProb p (a r)) *
            (∏ r : Fin 3, linkProb p (b r))) *
            (f (a 0) (a 1) (a 2) x * g x (b 0) (b 1) (b 2)) := by
    have h1 : linkProb p x *
        (∑ a : Fin 3 → LinkType, (∏ r : Fin 3, linkProb p (a r)) * f (a 0) (a 1) (a 2) x) =
        ∑ a : Fin 3 → LinkType,
          linkProb p x * ((∏ r : Fin 3, linkProb p (a r)) * f (a 0) (a 1) (a 2) x) :=
      Finset.mul_sum _ _ _
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have he0 : e (a, x, b) 0 = a 0 := rfl
  have he1 : e (a, x, b) 1 = a 1 := rfl
  have he2 : e (a, x, b) 2 = a 2 := rfl
  have he3 : e (a, x, b) 3 = x := rfl
  have he4 : e (a, x, b) 4 = b 0 := rfl
  have he5 : e (a, x, b) 5 = b 1 := rfl
  have he6 : e (a, x, b) 6 = b 2 := rfl
  have hprod :
      (∏ r : Fin 7, linkProb p (e (a, x, b) r)) =
        linkProb p x * (∏ r : Fin 3, linkProb p (a r)) * (∏ r : Fin 3, linkProb p (b r)) := by
    rw [Fin.prod_univ_seven, Fin.prod_univ_three, Fin.prod_univ_three,
      he0, he1, he2, he3, he4, he5, he6]
    ring
  have hpsi : ψ (e (a, x, b)) = f (a 0) (a 1) (a 2) x * g x (b 0) (b 1) (b 2) := by
    dsimp only [ψ]
    rw [he0, he1, he2, he3, he4, he5, he6]
  rw [hprod, hpsi]

/-- Single-window expectation $\mathbb{E}[g_2(L_0, L_1, L_2, L_3)] = \mu_2(p)$. -/
theorem integral_g2_window (hL : IsRandomPolyominoLinks P p L) :
    ∫ ω, (g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) ∂P = zc2MeanSlope p := by
  let ψ : (Fin 4 → LinkType) → ℝ := fun u ↦ (g2 (u 0) (u 1) (u 2) (u 3) : ℝ)
  have hrew : (fun ω ↦ (g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ)) =
      fun ω ↦ ψ (fun r : Fin 4 ↦ L (0 + r) ω) := by
    ext ω; dsimp only [ψ]; simp
  rw [hrew, hL.integral_window_eq_sum 4 0 ψ, sum_pi_linkType_eq_evalLinkSum]
  dsimp only [evalLinkSum, ψ]
  simp only [Fin.prod_univ_four, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3,
    linkProb_one, linkProb_two, g2_1111, g2_1112, g2_1121, g2_1122, g2_1211, g2_1212, g2_1221,
    g2_1222, g2_2111, g2_2112, g2_2121, g2_2122, g2_2211, g2_2212, g2_2221, g2_2222]
  rw [zc2MeanSlope_def]
  ring

private lemma integral_zc2_five (hL : IsRandomPolyominoLinks P p L) :
    ∫ ω, zc2ChainReal [L 0 ω, L 1 ω, L 2 ω] ∂P = 216 - 44 * p - 10 * p ^ 2 := by
  let ψ : (Fin 3 → LinkType) → ℝ := fun u ↦ zc2ChainReal [u 0, u 1, u 2]
  have hrew : (fun ω ↦ zc2ChainReal [L 0 ω, L 1 ω, L 2 ω]) =
      fun ω ↦ ψ (fun r : Fin 3 ↦ L (0 + r) ω) := by
    ext ω; dsimp only [ψ]; simp
  rw [hrew, hL.integral_window_eq_sum 3 0 ψ, sum_pi_linkType_eq_evalLinkSum]
  dsimp only [evalLinkSum, ψ]
  simp only [Fin.prod_univ_three, Fin.cons_zero, fin_cons_1, fin_cons_2,
    linkProb_one, linkProb_two,
    zc2_5_111, zc2_5_112, zc2_5_121, zc2_5_122, zc2_5_211, zc2_5_212, zc2_5_221, zc2_5_222]
  ring

private lemma integral_y2_zero_sq (hL : IsRandomPolyominoLinks P p L) :
    ∫ ω, ((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) ^ 2 ∂P =
      p * (1 - p) *
        (p ^ 6 - 3 * p ^ 5 + 17 * p ^ 4 + 25 * p ^ 3 - 32 * p ^ 2 + 266 * p + 236) := by
  let ψ : (Fin 4 → LinkType) → ℝ := fun u ↦
    ((g2 (u 0) (u 1) (u 2) (u 3) : ℝ) - zc2MeanSlope p) ^ 2
  have hrew : (fun ω ↦ ((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) ^ 2) =
      fun ω ↦ ψ (fun r : Fin 4 ↦ L (0 + r) ω) := by
    ext ω; dsimp only [ψ]; simp
  rw [hrew, hL.integral_window_eq_sum 4 0 ψ, sum_pi_linkType_eq_evalLinkSum]
  dsimp only [evalLinkSum, ψ]
  simp only [Fin.prod_univ_four, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3,
    linkProb_one, linkProb_two,
    g2_1111, g2_1112, g2_1121, g2_1122, g2_1211, g2_1212, g2_1221, g2_1222, g2_2111, g2_2112,
    g2_2121, g2_2122, g2_2211, g2_2212, g2_2221, g2_2222]
  rw [zc2MeanSlope_def]
  ring

private lemma integral_y2_zero_one (hL : IsRandomPolyominoLinks P p L) :
    ∫ ω, ((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) *
        ((g2 (L 1 ω) (L 2 ω) (L 3 ω) (L 4 ω) : ℝ) - zc2MeanSlope p) ∂P =
      p * (1 - p) *
        (p ^ 6 - 3 * p ^ 5 + 17 * p ^ 4 + 2 * p ^ 3 + 21 * p ^ 2 + 146 * p + 49) := by
  let ψ : (Fin 5 → LinkType) → ℝ := fun u ↦
    ((g2 (u 0) (u 1) (u 2) (u 3) : ℝ) - zc2MeanSlope p) *
      ((g2 (u 1) (u 2) (u 3) (u 4) : ℝ) - zc2MeanSlope p)
  have hrew :
      (fun ω ↦ ((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) *
        ((g2 (L 1 ω) (L 2 ω) (L 3 ω) (L 4 ω) : ℝ) - zc2MeanSlope p)) =
      fun ω ↦ ψ (fun r : Fin 5 ↦ L (0 + r) ω) := by
    ext ω; dsimp only [ψ]; simp
  rw [hrew, hL.integral_window_eq_sum 5 0 ψ, sum_pi_linkType_eq_evalLinkSum]
  dsimp only [evalLinkSum, ψ]
  simp only [Fin.prod_univ_five, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
    linkProb_one, linkProb_two,
    g2_1111, g2_1112, g2_1121, g2_1122, g2_1211, g2_1212, g2_1221, g2_1222, g2_2111, g2_2112,
    g2_2121, g2_2122, g2_2211, g2_2212, g2_2221, g2_2222]
  rw [zc2MeanSlope_def]
  ring

private lemma integral_y2_zero_two (hL : IsRandomPolyominoLinks P p L) :
    ∫ ω, ((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) *
        ((g2 (L 2 ω) (L 3 ω) (L 4 ω) (L 5 ω) : ℝ) - zc2MeanSlope p) ∂P =
      p * (1 - p) *
        (p ^ 6 - 3 * p ^ 5 + 10 * p ^ 4 + 10 * p ^ 3 - 18 * p ^ 2 + 52 * p + 18) := by
  let ψ : (Fin 6 → LinkType) → ℝ := fun u ↦
    ((g2 (u 0) (u 1) (u 2) (u 3) : ℝ) - zc2MeanSlope p) *
      ((g2 (u 2) (u 3) (u 4) (u 5) : ℝ) - zc2MeanSlope p)
  have hrew :
      (fun ω ↦ ((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) *
        ((g2 (L 2 ω) (L 3 ω) (L 4 ω) (L 5 ω) : ℝ) - zc2MeanSlope p)) =
      fun ω ↦ ψ (fun r : Fin 6 ↦ L (0 + r) ω) := by
    ext ω; dsimp only [ψ]; simp
  rw [hrew, hL.integral_window_eq_sum 6 0 ψ, sum_pi_linkType_eq_evalLinkSum]
  dsimp only [evalLinkSum, ψ]
  simp only [Fin.prod_univ_six, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
    fin_cons_5, linkProb_one, linkProb_two,
    g2_1111, g2_1112, g2_1121, g2_1122, g2_1211, g2_1212, g2_1221, g2_1222, g2_2111, g2_2112,
    g2_2121, g2_2122, g2_2211, g2_2212, g2_2221, g2_2222]
  rw [zc2MeanSlope_def]
  ring

private lemma integral_y2_zero_three (hL : IsRandomPolyominoLinks P p L) :
    ∫ ω, ((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) *
        ((g2 (L 3 ω) (L 4 ω) (L 5 ω) (L 6 ω) : ℝ) - zc2MeanSlope p) ∂P =
      p * (1 - p) * (p ^ 3 - 2 * p ^ 2 + p + 1) * (p ^ 3 - 2 * p ^ 2 + 6 * p + 15) := by
  rw [g2_window_integral_split313 hL
    (fun a b c d ↦ (g2 a b c d : ℝ) - zc2MeanSlope p)
    (fun a b c d ↦ (g2 a b c d : ℝ) - zc2MeanSlope p)]
  have hlink : ∀ x : LinkType,
      ∫ ω, ((g2 (L 0 ω) (L 1 ω) (L 2 ω) x : ℝ) - zc2MeanSlope p) ∂P =
        ∑ a : Fin 3 → LinkType, (∏ r : Fin 3, linkProb p (a r)) *
          ((g2 (a 0) (a 1) (a 2) x : ℝ) - zc2MeanSlope p) := fun x ↦ by
    let ψ : (Fin 3 → LinkType) → ℝ := fun a ↦ (g2 (a 0) (a 1) (a 2) x : ℝ) - zc2MeanSlope p
    have h : (fun ω ↦ ((g2 (L 0 ω) (L 1 ω) (L 2 ω) x : ℝ) - zc2MeanSlope p)) =
        fun ω ↦ ψ (fun r : Fin 3 ↦ L (0 + r) ω) := by
      ext ω; dsimp only [ψ]; simp
    rw [h, hL.integral_window_eq_sum 3 0 ψ]
  have hlink2 : ∀ x : LinkType,
      ∫ ω, ((g2 x (L 0 ω) (L 1 ω) (L 2 ω) : ℝ) - zc2MeanSlope p) ∂P =
        ∑ b : Fin 3 → LinkType, (∏ r : Fin 3, linkProb p (b r)) *
          ((g2 x (b 0) (b 1) (b 2) : ℝ) - zc2MeanSlope p) := fun x ↦ by
    let ψ : (Fin 3 → LinkType) → ℝ := fun b ↦ (g2 x (b 0) (b 1) (b 2) : ℝ) - zc2MeanSlope p
    have h : (fun ω ↦ ((g2 x (L 0 ω) (L 1 ω) (L 2 ω) : ℝ) - zc2MeanSlope p)) =
        fun ω ↦ ψ (fun r : Fin 3 ↦ L (0 + r) ω) := by
      ext ω; dsimp only [ψ]; simp
    rw [h, hL.integral_window_eq_sum 3 0 ψ]
  have hsum_link (F : LinkType → ℝ) : ∑ x : LinkType, F x = F .one + F .two := by
    change Finset.univ.sum F = F .one + F .two
    have huniv : (Finset.univ : Finset LinkType) = {.one, .two} := rfl
    rw [huniv, Finset.sum_pair (by decide)]
  rw [hsum_link]
  simp only [hlink, hlink2, sum_pi_linkType_eq_evalLinkSum, evalLinkSum,
    Fin.prod_univ_three, Fin.cons_zero, fin_cons_1, fin_cons_2, linkProb_one, linkProb_two,
    g2_1111, g2_1112, g2_1121, g2_1122, g2_1211, g2_1212, g2_1221, g2_1222,
    g2_2111, g2_2112, g2_2121, g2_2122, g2_2211, g2_2212, g2_2221, g2_2222]
  rw [zc2MeanSlope_def]
  ring

/-- Centered $3$-dependent window autocovariance identity for $g_2$:
$$\mathbb{E}\!\left[Y_0\left(Y_0 + 2(Y_1 + Y_2 + Y_3)\right)\right] = \sigma_2^2(p).$$ -/
theorem integral_centered_g2_asymptoticVar (hL : IsRandomPolyominoLinks P p L) :
    ∫ ω, ((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) *
        (((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) +
          2 * ∑ r ∈ Finset.Icc 1 3,
            ((g2 (L r ω) (L (r + 1) ω) (L (r + 2) ω) (L (r + 3) ω) : ℝ) -
              zc2MeanSlope p)) ∂P =
      zc2AsymptoticVar p := by
  have hint_prod : ∀ j k,
      Integrable (fun ω ↦
        ((g2 (L j ω) (L (j + 1) ω) (L (j + 2) ω) (L (j + 3) ω) : ℝ) - zc2MeanSlope p) *
        ((g2 (L k ω) (L (k + 1) ω) (L (k + 2) ω) (L (k + 3) ω) : ℝ) - zc2MeanSlope p)) P := by
    intro j k
    refine Integrable.of_bound
      ((Measurable.of_discrete (f := fun u : Fin 4 → LinkType ↦
        (g2 (u 0) (u 1) (u 2) (u 3) : ℝ) - zc2MeanSlope p)).comp
        (measurable_pi_iff.mpr fun r : Fin 4 ↦ hL.measurable_link (j + r)) |>.mul
       ((Measurable.of_discrete (f := fun u : Fin 4 → LinkType ↦
        (g2 (u 0) (u 1) (u 2) (u 3) : ℝ) - zc2MeanSlope p)).comp
        (measurable_pi_iff.mpr fun r : Fin 4 ↦ hL.measurable_link (k + r)))).aestronglyMeasurable
      ((75 + |zc2MeanSlope p|) * (75 + |zc2MeanSlope p|)) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        have bd (m : ℕ) :
            |(g2 (L m ω) (L (m + 1) ω) (L (m + 2) ω) (L (m + 3) ω) : ℝ) - zc2MeanSlope p| ≤
              75 + |zc2MeanSlope p| := by
          have hg : |(g2 (L m ω) (L (m + 1) ω) (L (m + 2) ω) (L (m + 3) ω) : ℝ)| ≤ 75 := by
            rw [abs_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast (g2_bounds (L m ω) (L (m + 1) ω) (L (m + 2) ω) (L (m + 3) ω)).2
          exact (abs_sub _ _).trans (by linarith)
        exact mul_le_mul (bd j) (bd k) (abs_nonneg _) (by positivity))
  have hicc : Finset.Icc 1 3 = {1, 2, 3} := rfl
  have hexp :
      (fun ω ↦ ((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) *
        (((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) +
          2 * ∑ r ∈ Finset.Icc 1 3,
            ((g2 (L r ω) (L (r + 1) ω) (L (r + 2) ω) (L (r + 3) ω) : ℝ) - zc2MeanSlope p))) =
      fun ω ↦
        (((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) ^ 2 +
          2 * (((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) *
            ((g2 (L 1 ω) (L 2 ω) (L 3 ω) (L 4 ω) : ℝ) - zc2MeanSlope p))) +
          (2 * (((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) *
            ((g2 (L 2 ω) (L 3 ω) (L 4 ω) (L 5 ω) : ℝ) - zc2MeanSlope p)) +
           2 * (((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) *
            ((g2 (L 3 ω) (L 4 ω) (L 5 ω) (L 6 ω) : ℝ) - zc2MeanSlope p))) := by
    ext ω
    rw [hicc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
    ring
  have hint00 : Integrable (fun ω ↦
      ((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) ^ 2) P := by
    simpa [sq] using hint_prod 0 0
  have hint01 : Integrable (fun ω ↦
      2 * (((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) *
        ((g2 (L 1 ω) (L 2 ω) (L 3 ω) (L 4 ω) : ℝ) - zc2MeanSlope p))) P := by
    simpa using (hint_prod 0 1).const_mul 2
  have hint02 : Integrable (fun ω ↦
      2 * (((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) *
        ((g2 (L 2 ω) (L 3 ω) (L 4 ω) (L 5 ω) : ℝ) - zc2MeanSlope p))) P := by
    simpa using (hint_prod 0 2).const_mul 2
  have hint03 : Integrable (fun ω ↦
      2 * (((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) *
        ((g2 (L 3 ω) (L 4 ω) (L 5 ω) (L 6 ω) : ℝ) - zc2MeanSlope p))) P := by
    simpa using (hint_prod 0 3).const_mul 2
  have h01 : Integrable (fun ω ↦
      ((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) ^ 2 +
        2 * (((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) *
          ((g2 (L 1 ω) (L 2 ω) (L 3 ω) (L 4 ω) : ℝ) - zc2MeanSlope p))) P :=
    hint00.add hint01
  have h23 : Integrable (fun ω ↦
      2 * (((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) *
        ((g2 (L 2 ω) (L 3 ω) (L 4 ω) (L 5 ω) : ℝ) - zc2MeanSlope p)) +
      2 * (((g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) - zc2MeanSlope p) *
        ((g2 (L 3 ω) (L 4 ω) (L 5 ω) (L 6 ω) : ℝ) - zc2MeanSlope p))) P :=
    hint02.add hint03
  rw [hexp, integral_add h01 h23,
    integral_add hint00 hint01, integral_add hint02 hint03,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_y2_zero_sq hL, integral_y2_zero_one hL, integral_y2_zero_two hL,
    integral_y2_zero_three hL, zc2AsymptoticVar_def]
  ring

/-- **Proposition 6 (repaired expectation)**: for every $n \ge 5$,
$$\mathbb{E}(ZC_2(RPC_n)) =
  75n - 159 + (-20n + 56)p + (-8n + 30)p^2 + (2n - 10)p^3 + (-n + 5)p^4.$$ -/
theorem integral_randomZC2 (hL : IsRandomPolyominoLinks P p L) {n : ℕ} (hn : 5 ≤ n) :
    ∫ ω, randomZC2 L n ω ∂P =
      75 * (n : ℝ) - 159 + (-20 * (n : ℝ) + 56) * p + (-8 * (n : ℝ) + 30) * p ^ 2 +
        (2 * (n : ℝ) - 10) * p ^ 3 + (-(n : ℝ) + 5) * p ^ 4 := by
  have hdecomp : randomZC2 L n =
      fun ω ↦ zc2ChainReal [L 0 ω, L 1 ω, L 2 ω] +
        ∑ j ∈ Finset.range (n - 5), (g2 (L j ω) (L (j + 1) ω) (L (j + 2) ω) (L (j + 3) ω) : ℝ) :=
    funext (randomZC2_eq_sum_g2 L hn)
  have hinit_int : Integrable (fun ω ↦ zc2ChainReal [L 0 ω, L 1 ω, L 2 ω]) P :=
    Integrable.of_bound
      ((Measurable.of_discrete (f := fun u : Fin 3 → LinkType ↦
        zc2ChainReal [u 0, u 1, u 2])).comp
        (measurable_pi_iff.mpr fun r : Fin 3 ↦ hL.measurable_link r)).aestronglyMeasurable
      216 (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        cases L 0 ω <;> cases L 1 ω <;> cases L 2 ω <;>
          simp only [zc2_5_111, zc2_5_112, zc2_5_121, zc2_5_122,
            zc2_5_211, zc2_5_212, zc2_5_221, zc2_5_222] <;> norm_num)
  have hg2_int : ∀ j,
      Integrable (fun ω ↦ (g2 (L j ω) (L (j + 1) ω) (L (j + 2) ω) (L (j + 3) ω) : ℝ)) P :=
    fun j ↦ Integrable.of_bound
      ((Measurable.of_discrete (f := fun u : Fin 4 → LinkType ↦
        (g2 (u 0) (u 1) (u 2) (u 3) : ℝ))).comp
        (measurable_pi_iff.mpr fun r : Fin 4 ↦ hL.measurable_link (j + r))).aestronglyMeasurable
      75 (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        have hle : g2 (L j ω) (L (j + 1) ω) (L (j + 2) ω) (L (j + 3) ω) ≤ 75 :=
          (g2_bounds (L j ω) (L (j + 1) ω) (L (j + 2) ω) (L (j + 3) ω)).2
        exact_mod_cast hle)
  have hg2_shift : ∀ j,
      ∫ ω, (g2 (L j ω) (L (j + 1) ω) (L (j + 2) ω) (L (j + 3) ω) : ℝ) ∂P = zc2MeanSlope p := by
    intro j
    have hid := identDistrib_window hL.indep hL.identDistrib hL.measurable_link
      (Measurable.of_discrete (f := fun u : Fin 4 → LinkType ↦
        (g2 (u 0) (u 1) (u 2) (u 3) : ℝ))) j
    have hrew : (fun ω ↦ (g2 (L j ω) (L (j + 1) ω) (L (j + 2) ω) (L (j + 3) ω) : ℝ)) =
        fun ω ↦ (fun u : Fin 4 → LinkType ↦ (g2 (u 0) (u 1) (u 2) (u 3) : ℝ))
          (fun r : Fin 4 ↦ L (j + r) ω) := by
      ext ω; simp
    rw [hrew, hid.integral_eq]
    have hrew0 : (fun ω ↦ (g2 (L (0 + (0 : Fin 4).1) ω) (L (0 + (1 : Fin 4).1) ω)
          (L (0 + (2 : Fin 4).1) ω) (L (0 + (3 : Fin 4).1) ω) : ℝ)) =
        fun ω ↦ (g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ) := by
      ext ω; simp
    change ∫ ω, (g2 (L (0 + (0 : Fin 4).1) ω) (L (0 + (1 : Fin 4).1) ω)
        (L (0 + (2 : Fin 4).1) ω) (L (0 + (3 : Fin 4).1) ω) : ℝ) ∂P = zc2MeanSlope p
    rw [hrew0, integral_g2_window hL]
  rw [hdecomp, integral_add hinit_int (integrable_finsetSum _ fun j _ ↦ hg2_int j),
    integral_zc2_five hL, integral_finsetSum _ fun j _ ↦ hg2_int j]
  simp_rw [hg2_shift]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_ofNat]
  rw [zc2MeanSlope_def]
  ring

/-- **Proposition 6 (repaired variance)**: for every $n \ge 8$,
$$\mathbb{V}(ZC_2(RPC_n)) = (400n - 1380)p + (304n - 1582)p^2 + (-782n + 3494)p^3
  + (131n - 747)p^4 + (40n - 340)p^5 + (-116n + 712)p^6 + (30n - 204)p^7 + (-7n + 47)p^8.$$ -/
theorem variance_randomZC2 (hL : IsRandomPolyominoLinks P p L) {n : ℕ} (hn : 8 ≤ n) :
    ProbabilityTheory.variance (randomZC2 L n) P =
      (400 * (n : ℝ) - 1380) * p + (304 * (n : ℝ) - 1582) * p ^ 2 +
        (-782 * (n : ℝ) + 3494) * p ^ 3 + (131 * (n : ℝ) - 747) * p ^ 4 +
        (40 * (n : ℝ) - 340) * p ^ 5 + (-116 * (n : ℝ) + 712) * p ^ 6 +
        (30 * (n : ℝ) - 204) * p ^ 7 + (-7 * (n : ℝ) + 47) * p ^ 8 := by
  let μ₀ := 216 - 44 * p - 10 * p ^ 2
  let Z₀ : Ω → ℝ := fun ω ↦ zc2ChainReal [L 0 ω, L 1 ω, L 2 ω]
  let W₀ : Ω → ℝ := fun ω ↦ Z₀ ω - μ₀
  let Y₂ : ℕ → Ω → ℝ := fun j ω ↦
    (g2 (L j ω) (L (j + 1) ω) (L (j + 2) ω) (L (j + 3) ω) : ℝ) - zc2MeanSlope p
  have hZ₀_meas : Measurable Z₀ :=
    (Measurable.of_discrete (f := fun u : Fin 3 → LinkType ↦ zc2ChainReal [u 0, u 1, u 2])).comp
      (measurable_pi_iff.mpr fun r : Fin 3 ↦ hL.measurable_link r)
  have hW₀_meas : Measurable W₀ := hZ₀_meas.sub measurable_const
  have hZ₀_bd : ∀ ω, |Z₀ ω| ≤ 216 := fun ω ↦ by
    dsimp only [Z₀]
    cases L 0 ω <;> cases L 1 ω <;> cases L 2 ω <;>
      simp only [zc2_5_111, zc2_5_112, zc2_5_121, zc2_5_122,
        zc2_5_211, zc2_5_212, zc2_5_221, zc2_5_222] <;> norm_num
  have hW₀_bd : ∃ B, ∀ ω, |W₀ ω| ≤ B := by
    refine ⟨216 + |μ₀|, fun ω ↦ ?_⟩
    calc |W₀ ω| ≤ |Z₀ ω| + |μ₀| := abs_sub _ _
      _ ≤ 216 + |μ₀| := by linarith [hZ₀_bd ω]
  have hW₀_mean : ∫ ω, W₀ ω ∂P = 0 := by
    have hZ₀_int : Integrable Z₀ P :=
      Integrable.of_bound hZ₀_meas.aestronglyMeasurable 216
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hZ₀_bd ω)
    simp only [W₀]
    rw [integral_sub hZ₀_int (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_zc2_five hL]
    simp [μ₀]
  have hY₂_meas : ∀ j, Measurable (Y₂ j) := fun j ↦
    ((Measurable.of_discrete (f := fun u : Fin 4 → LinkType ↦
      (g2 (u 0) (u 1) (u 2) (u 3) : ℝ) - zc2MeanSlope p)).comp
      (measurable_pi_iff.mpr fun r : Fin 4 ↦ hL.measurable_link (j + r)))
  have hY₂_bd : ∃ B, ∀ j ω, |Y₂ j ω| ≤ B := by
    refine ⟨75 + |zc2MeanSlope p|, fun j ω ↦ ?_⟩
    have hg_bd : |(g2 (L j ω) (L (j + 1) ω) (L (j + 2) ω) (L (j + 3) ω) : ℝ)| ≤ 75 := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      have hle : g2 (L j ω) (L (j + 1) ω) (L (j + 2) ω) (L (j + 3) ω) ≤ 75 :=
        (g2_bounds (L j ω) (L (j + 1) ω) (L (j + 2) ω) (L (j + 3) ω)).2
      exact_mod_cast hle
    calc |Y₂ j ω| ≤ |(g2 (L j ω) (L (j + 1) ω) (L (j + 2) ω) (L (j + 3) ω) : ℝ)| +
          |zc2MeanSlope p| := abs_sub _ _
      _ ≤ 75 + |zc2MeanSlope p| := by linarith
  have hY₂_mean : ∀ j, ∫ ω, Y₂ j ω ∂P = 0 := fun j ↦ by
    have hid := identDistrib_window hL.indep hL.identDistrib hL.measurable_link
      (Measurable.of_discrete (f := fun u : Fin 4 → LinkType ↦
        (g2 (u 0) (u 1) (u 2) (u 3) : ℝ) - zc2MeanSlope p)) j
    have h0 : ∫ ω, Y₂ 0 ω ∂P = 0 := by
      have hg0_int : Integrable (fun ω ↦ (g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) : ℝ)) P :=
        Integrable.of_bound
          ((Measurable.of_discrete (f := fun u : Fin 4 → LinkType ↦
            (g2 (u 0) (u 1) (u 2) (u 3) : ℝ))).comp
            (measurable_pi_iff.mpr fun r : Fin 4 ↦ hL.measurable_link r)).aestronglyMeasurable
          75 (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            have hle : g2 (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω) ≤ 75 :=
              (g2_bounds (L 0 ω) (L 1 ω) (L 2 ω) (L 3 ω)).2
            exact_mod_cast hle)
      simp only [Y₂]
      rw [integral_sub hg0_int (integrable_const _), integral_const, probReal_univ, one_smul,
        integral_g2_window hL, sub_self]
    have hj_eq : ∫ ω, Y₂ j ω ∂P = ∫ ω, Y₂ 0 ω ∂P := by
      simpa [Y₂] using hid.integral_eq
    rw [hj_eq, h0]
  have hWY_indep : ∀ j, 3 ≤ j → IndepFun W₀ (Y₂ j) P := fun j hj ↦ by
    simpa [W₀, Z₀, Y₂, Fin.add_def] using indep_ico_two hL.indep hL.measurable_link
      (a₀ := 0) (k₀ := 3) (a₁ := j) (k₁ := 4) (Or.inl hj)
      (fun u ↦ zc2ChainReal [u 0, u 1, u 2] - μ₀)
      (fun u ↦ (g2 (u 0) (u 1) (u 2) (u 3) : ℝ) - zc2MeanSlope p)
  have hYY_indep : ∀ j k, 4 ≤ j - k ∨ 4 ≤ k - j → IndepFun (Y₂ j) (Y₂ k) P := fun j k hjk ↦ by
    simpa [Y₂, Fin.add_def] using indep_ico_two hL.indep hL.measurable_link
      (a₀ := j) (k₀ := 4) (a₁ := k) (k₁ := 4) (by omega)
      (fun u ↦ (g2 (u 0) (u 1) (u 2) (u 3) : ℝ) - zc2MeanSlope p)
      (fun u ↦ (g2 (u 0) (u 1) (u 2) (u 3) : ℝ) - zc2MeanSlope p)
  have hcenter : ∀ ω, randomZC2 L n ω - ∫ ω', randomZC2 L n ω' ∂P =
      W₀ ω + ∑ j ∈ Finset.range (n - 5), Y₂ j ω := by
    intro ω
    rw [randomZC2_eq_sum_g2 L (by omega) ω, integral_randomZC2 hL (by omega)]
    simp only [W₀, Z₀, μ₀, Y₂, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_sub (show 5 ≤ n by omega), Nat.cast_ofNat, zc2MeanSlope_def]
    ring
  rw [variance_eq_integral (measurable_randomZC2 hL.measurable_link n).aemeasurable]
  simp_rw [hcenter]
  rw [integral_sq_init_add_range_zero_mean hW₀_meas hW₀_bd hW₀_mean hY₂_meas hY₂_bd hY₂_mean
    hWY_indep hYY_indep (show 3 ≤ n - 5 by omega)]
  have hshift_sq : ∀ j, ∫ ω, Y₂ j ω ^ 2 ∂P = ∫ ω, Y₂ 0 ω ^ 2 ∂P := fun j ↦ by
    have hid := identDistrib_window hL.indep hL.identDistrib hL.measurable_link
      (Measurable.of_discrete (f := fun u : Fin 4 → LinkType ↦
        ((g2 (u 0) (u 1) (u 2) (u 3) : ℝ) - zc2MeanSlope p) ^ 2)) j
    simpa [Y₂] using hid.integral_eq
  have hshift_cov1 : ∀ j, ∫ ω, Y₂ j ω * Y₂ (j + 1) ω ∂P = ∫ ω, Y₂ 0 ω * Y₂ 1 ω ∂P := fun j ↦ by
    have hid := identDistrib_window hL.indep hL.identDistrib hL.measurable_link
      (Measurable.of_discrete (f := fun u : Fin 5 → LinkType ↦
        ((g2 (u 0) (u 1) (u 2) (u 3) : ℝ) - zc2MeanSlope p) *
          ((g2 (u 1) (u 2) (u 3) (u 4) : ℝ) - zc2MeanSlope p))) j
    simpa [Y₂, Nat.add_assoc] using hid.integral_eq
  have hshift_cov2 : ∀ j, ∫ ω, Y₂ j ω * Y₂ (j + 2) ω ∂P = ∫ ω, Y₂ 0 ω * Y₂ 2 ω ∂P := fun j ↦ by
    have hid := identDistrib_window hL.indep hL.identDistrib hL.measurable_link
      (Measurable.of_discrete (f := fun u : Fin 6 → LinkType ↦
        ((g2 (u 0) (u 1) (u 2) (u 3) : ℝ) - zc2MeanSlope p) *
          ((g2 (u 2) (u 3) (u 4) (u 5) : ℝ) - zc2MeanSlope p))) j
    simpa [Y₂, Nat.add_assoc] using hid.integral_eq
  have hshift_cov3 : ∀ j, ∫ ω, Y₂ j ω * Y₂ (j + 3) ω ∂P = ∫ ω, Y₂ 0 ω * Y₂ 3 ω ∂P := fun j ↦ by
    have hid := identDistrib_window hL.indep hL.identDistrib hL.measurable_link
      (Measurable.of_discrete (f := fun u : Fin 7 → LinkType ↦
        ((g2 (u 0) (u 1) (u 2) (u 3) : ℝ) - zc2MeanSlope p) *
          ((g2 (u 3) (u 4) (u 5) (u 6) : ℝ) - zc2MeanSlope p))) j
    simpa [Y₂, Nat.add_assoc] using hid.integral_eq
  have hicc13 : Finset.Icc 1 3 = {1, 2, 3} := rfl
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hicc13,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  simp_rw [hshift_sq, hshift_cov1, hshift_cov2, hshift_cov3]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_sub (show 5 ≤ n by omega), Nat.cast_sub (show 1 ≤ n - 5 by omega),
    Nat.cast_sub (show 2 ≤ n - 5 by omega), Nat.cast_sub (show 3 ≤ n - 5 by omega),
    Nat.cast_ofNat]
  have hterm_W₀_sq : ∫ ω, W₀ ω ^ 2 ∂P = 2 * p * (1 - p) * (50 * p ^ 2 + 325 * p + 324) := by
    let ψ : (Fin 3 → LinkType) → ℝ := fun u ↦ (zc2ChainReal [u 0, u 1, u 2] - μ₀) ^ 2
    have hrew : (fun ω ↦ W₀ ω ^ 2) = fun ω ↦ ψ (fun r : Fin 3 ↦ L (0 + r) ω) := by
      ext ω; dsimp only [W₀, Z₀, ψ]; simp
    rw [hrew, hL.integral_window_eq_sum 3 0 ψ, sum_pi_linkType_eq_evalLinkSum]
    dsimp only [evalLinkSum, ψ, μ₀]
    simp only [Fin.prod_univ_three, Fin.cons_zero, fin_cons_1, fin_cons_2,
      linkProb_one, linkProb_two,
      zc2_5_111, zc2_5_112, zc2_5_121, zc2_5_122, zc2_5_211, zc2_5_212, zc2_5_221, zc2_5_222]
    ring
  have hterm_WY0 : ∫ ω, W₀ ω * Y₂ 0 ω ∂P =
      p * (1 - p) * (10 * p ^ 4 + 34 * p ^ 3 - 13 * p ^ 2 + 184 * p + 72) := by
    let ψ : (Fin 4 → LinkType) → ℝ := fun u ↦
      (zc2ChainReal [u 0, u 1, u 2] - μ₀) *
        ((g2 (u 0) (u 1) (u 2) (u 3) : ℝ) - zc2MeanSlope p)
    have hrew : (fun ω ↦ W₀ ω * Y₂ 0 ω) = fun ω ↦ ψ (fun r : Fin 4 ↦ L (0 + r) ω) := by
      ext ω; dsimp only [W₀, Z₀, Y₂, ψ]; simp
    rw [hrew, hL.integral_window_eq_sum 4 0 ψ, sum_pi_linkType_eq_evalLinkSum]
    dsimp only [evalLinkSum, ψ, μ₀]
    simp only [Fin.prod_univ_four, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3,
      linkProb_one, linkProb_two,
      zc2_5_111, zc2_5_112, zc2_5_121, zc2_5_122, zc2_5_211, zc2_5_212, zc2_5_221, zc2_5_222,
      g2_1111, g2_1112, g2_1121, g2_1122, g2_1211, g2_1212, g2_1221, g2_1222, g2_2111, g2_2112,
      g2_2121, g2_2122, g2_2211, g2_2212, g2_2221, g2_2222]
    rw [zc2MeanSlope_def]
    ring
  have hterm_WY1 : ∫ ω, W₀ ω * Y₂ 1 ω ∂P =
      p * (1 - p) * (10 * p ^ 4 + 15 * p ^ 3 - 36 * p ^ 2 + 64 * p + 30) := by
    let ψ : (Fin 5 → LinkType) → ℝ := fun u ↦
      (zc2ChainReal [u 0, u 1, u 2] - μ₀) *
        ((g2 (u 1) (u 2) (u 3) (u 4) : ℝ) - zc2MeanSlope p)
    have hrew : (fun ω ↦ W₀ ω * Y₂ 1 ω) = fun ω ↦ ψ (fun r : Fin 5 ↦ L (0 + r) ω) := by
      ext ω; dsimp only [W₀, Z₀, Y₂, ψ]; simp
    rw [hrew, hL.integral_window_eq_sum 5 0 ψ, sum_pi_linkType_eq_evalLinkSum]
    dsimp only [evalLinkSum, ψ, μ₀]
    simp only [Fin.prod_univ_five, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
      linkProb_one, linkProb_two,
      zc2_5_111, zc2_5_112, zc2_5_121, zc2_5_122, zc2_5_211, zc2_5_212, zc2_5_221, zc2_5_222,
      g2_1111, g2_1112, g2_1121, g2_1122, g2_1211, g2_1212, g2_1221, g2_1222, g2_2111, g2_2112,
      g2_2121, g2_2122, g2_2211, g2_2212, g2_2221, g2_2222]
    rw [zc2MeanSlope_def]
    ring
  have hterm_WY2 : ∫ ω, W₀ ω * Y₂ 2 ω ∂P =
      p * (1 - p) * (5 * p + 14) * (p ^ 3 - 2 * p ^ 2 + p + 1) := by
    let ψ : (Fin 6 → LinkType) → ℝ := fun u ↦
      (zc2ChainReal [u 0, u 1, u 2] - μ₀) *
        ((g2 (u 2) (u 3) (u 4) (u 5) : ℝ) - zc2MeanSlope p)
    have hrew : (fun ω ↦ W₀ ω * Y₂ 2 ω) = fun ω ↦ ψ (fun r : Fin 6 ↦ L (0 + r) ω) := by
      ext ω; dsimp only [W₀, Z₀, Y₂, ψ]; simp
    rw [hrew, hL.integral_window_eq_sum 6 0 ψ, sum_pi_linkType_eq_evalLinkSum]
    dsimp only [evalLinkSum, ψ, μ₀]
    simp only [Fin.prod_univ_six, Fin.cons_zero, fin_cons_1, fin_cons_2, fin_cons_3, fin_cons_4,
      fin_cons_5, linkProb_one, linkProb_two,
      zc2_5_111, zc2_5_112, zc2_5_121, zc2_5_122, zc2_5_211, zc2_5_212, zc2_5_221, zc2_5_222,
      g2_1111, g2_1112, g2_1121, g2_1122, g2_1211, g2_1212, g2_1221, g2_1222, g2_2111, g2_2112,
      g2_2121, g2_2122, g2_2211, g2_2212, g2_2221, g2_2222]
    rw [zc2MeanSlope_def]
    ring
  rw [hterm_W₀_sq, hterm_WY0, hterm_WY1, hterm_WY2,
    integral_y2_zero_sq hL, integral_y2_zero_one hL, integral_y2_zero_two hL,
    integral_y2_zero_three hL]
  ring

/-- **Proposition 6 (repaired strong law of large numbers)**:
$$\frac{ZC_2(RPC_n)}{n} \xrightarrow{\text{a.s.}} 75 - 20p - 8p^2 + 2p^3 - p^4.$$ -/
theorem ae_tendsto_randomZC2_div_n (hL : IsRandomPolyominoLinks P p L) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ randomZC2 L n ω / (n : ℝ)) atTop (𝓝 (zc2MeanSlope p)) := by
  let φ : (Fin 4 → LinkType) → ℝ := fun u ↦ (g2 (u 0) (u 1) (u 2) (u 3) : ℝ)
  have hslln := ae_tendsto_window_avg (m := 3) (φ := φ) (C := 75)
    hL.indep hL.identDistrib hL.measurable_link Measurable.of_discrete
    (fun u ↦ by
      dsimp only [φ]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      have hle : g2 (u 0) (u 1) (u 2) (u 3) ≤ 75 := (g2_bounds (u 0) (u 1) (u 2) (u 3)).2
      exact_mod_cast hle)
  have hmean : ∫ ω, φ (fun r : Fin 4 ↦ L (0 + r) ω) ∂P = zc2MeanSlope p := by
    simpa [φ] using integral_g2_window hL
  rw [hmean] at hslln
  filter_upwards [hslln] with ω hω
  exact tendsto_shifted_window_div_self 5 (zc2ChainReal [L 0 ω, L 1 ω, L 2 ω]) (zc2MeanSlope p)
    (fun N ↦ ∑ j ∈ Finset.range N, φ (fun r : Fin 4 ↦ L (j + r) ω))
    hω (fun n ↦ randomZC2 L n ω) (fun n hn ↦ randomZC2_eq_sum_g2 L hn ω)

end ZC2Moments

/-- Verbatim printed expectation formula for $ZC_2(RPC_n)$ in Proposition `\label{p2}`
(`arXiv:2405.12389v1`, `L1053`). -/
def printedZC2Expectation (n : ℕ) (p : ℝ) : ℝ :=
  75 * (n : ℝ) - 159 + (-23 * (n : ℝ) + 71) * p + (4 * (n : ℝ) - 30) * p ^ 2 +
    (-134 * (n : ℝ) + 65) * p ^ 3 + 5 * ((n : ℝ) - 5) * p ^ 4

theorem printedZC2Expectation_def (n : ℕ) (p : ℝ) :
    printedZC2Expectation n p =
      75 * (n : ℝ) - 159 + (-23 * (n : ℝ) + 71) * p + (4 * (n : ℝ) - 30) * p ^ 2 +
        (-134 * (n : ℝ) + 65) * p ^ 3 + 5 * ((n : ℝ) - 5) * p ^ 4 := by
  unfold printedZC2Expectation; rfl

/-- Verbatim printed variance formula for $ZC_2(RPC_n)$ in Proposition `\label{p2}`
(`arXiv:2405.12389v1`, `L1057–1061`). -/
def printedZC2Variance (n : ℕ) (p : ℝ) : ℝ :=
  33750 * (n : ℝ) - 115200 + (-19893 * (n : ℝ) + 91222) * p +
    (5279 * (n : ℝ) - 93671) * p ^ 2 + (-8799 * (n : ℝ) - 127136) * p ^ 3 +
    (2593 * (n : ℝ) - 48519) * p ^ 4 + (1930 * (n : ℝ) - 11394) * p ^ 5 +
    (-1751 * (n : ℝ) + 12579) * p ^ 6 + (890 * (n : ℝ) - 5954) * p ^ 7 +
    (-175 * (n : ℝ) + 1177) * p ^ 8

theorem printedZC2Variance_def (n : ℕ) (p : ℝ) :
    printedZC2Variance n p =
      33750 * (n : ℝ) - 115200 + (-19893 * (n : ℝ) + 91222) * p +
        (5279 * (n : ℝ) - 93671) * p ^ 2 + (-8799 * (n : ℝ) - 127136) * p ^ 3 +
        (2593 * (n : ℝ) - 48519) * p ^ 4 + (1930 * (n : ℝ) - 11394) * p ^ 5 +
        (-1751 * (n : ℝ) + 12579) * p ^ 6 + (890 * (n : ℝ) - 5954) * p ^ 7 +
        (-175 * (n : ℝ) + 1177) * p ^ 8 := by
  unfold printedZC2Variance; rfl

/-- Verbatim printed almost-sure slope for $ZC_2(RPC_n)/n$ in Proposition `\label{p2}`
(`arXiv:2405.12389v1`, `L1063`). -/
def printedZC2MeanSlope (p : ℝ) : ℝ :=
  75 - 23 * p + 4 * p ^ 2 - 13 * p ^ 3 + 5 * p ^ 4

theorem printedZC2MeanSlope_def (p : ℝ) :
    printedZC2MeanSlope p = 75 - 23 * p + 4 * p ^ 2 - 13 * p ^ 3 + 5 * p ^ 4 := by
  unfold printedZC2MeanSlope; rfl

/-- Erratum counterexample for Proposition `\label{p2}` (expectation): at $n = 5, p = 1/2$,
$\mathbb{E}(ZC_2(RPC_5)) = 383/2$, whereas the printed formula evaluates to $927/8$. -/
theorem integral_randomZC2_ne_printed_at_five_half :
    ∫ ω, randomZC2 canonicalLinkSeq 5 ω
        ∂(canonicalRandomPolyominoMeasure (1 / 2) (by norm_num) (by norm_num)) ≠
      printedZC2Expectation 5 (1 / 2) := by
  have hL := isRandomPolyominoLinks_canonical (p := 1 / 2) (by norm_num) (by norm_num)
  rw [integral_randomZC2 hL (le_refl 5)]
  norm_num [printedZC2Expectation_def]

/-- Erratum counterexample for Proposition `\label{p2}` (expectation even after replacing `-134`
by `-13`): at $n = 6, p = 1/3$, $\mathbb{E}(ZC_2(RPC_6)) = 21686/81 \neq 21674/81$. -/
theorem integral_randomZC2_ne_printed_typo_corrected_at_six_third :
    ∫ ω, randomZC2 canonicalLinkSeq 6 ω
        ∂(canonicalRandomPolyominoMeasure (1 / 3) (by norm_num) (by norm_num)) ≠
      75 * (6 : ℝ) - 159 + (-23 * (6 : ℝ) + 71) * (1 / 3) +
        (4 * (6 : ℝ) - 30) * (1 / 3) ^ 2 + (-13 * (6 : ℝ) + 65) * (1 / 3) ^ 3 +
        5 * ((6 : ℝ) - 5) * (1 / 3) ^ 4 := by
  have hL := isRandomPolyominoLinks_canonical (p := 1 / 3) (by norm_num) (by norm_num)
  rw [integral_randomZC2 hL (by decide)]
  norm_num

/-- Erratum counterexample for Proposition `\label{p2}` (variance): at $n = 8, p = 1/2$,
$\mathbb{V}(ZC_2(RPC_8)) = 202831/256$, whereas the printed formula evaluates to `20906153/256`
(and fails to vanish at $p = 0, 1$, giving `-186304` at $p = 1$). -/
theorem variance_randomZC2_ne_printed_at_eight_half :
    ProbabilityTheory.variance (randomZC2 canonicalLinkSeq 8)
        (canonicalRandomPolyominoMeasure (1 / 2) (by norm_num) (by norm_num)) ≠
      printedZC2Variance 8 (1 / 2) := by
  have hL := isRandomPolyominoLinks_canonical (p := 1 / 2) (by norm_num) (by norm_num)
  rw [variance_randomZC2 hL (le_refl 8)]
  norm_num [printedZC2Variance_def]

/-- Erratum counterexample for Proposition `\label{p2}` (SLLN): at $p = 1/3$, $ZC_2(RPC_n)/n$
converges almost surely to $\mu_2(1/3) = 5468/81$, not `printedZC2MeanSlope (1/3) = 5456/81`. -/
theorem not_ae_tendsto_randomZC2_div_n_printed :
    ¬ (∀ᵐ ω ∂(canonicalRandomPolyominoMeasure (1 / 3) (by norm_num) (by norm_num)),
        Tendsto (fun n : ℕ ↦ randomZC2 canonicalLinkSeq n ω / (n : ℝ)) atTop
          (𝓝 (printedZC2MeanSlope (1 / 3)))) := by
  intro hfalse
  let P := canonicalRandomPolyominoMeasure (1 / 3) (by norm_num) (by norm_num)
  have hL := isRandomPolyominoLinks_canonical (p := 1 / 3) (by norm_num) (by norm_num)
  have htrue := ae_tendsto_randomZC2_div_n hL
  have hboth : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ randomZC2 canonicalLinkSeq n ω / (n : ℝ)) atTop
        (𝓝 (zc2MeanSlope (1 / 3))) ∧
      Tendsto (fun n : ℕ ↦ randomZC2 canonicalLinkSeq n ω / (n : ℝ)) atTop
        (𝓝 (printedZC2MeanSlope (1 / 3))) :=
    htrue.and hfalse
  obtain ⟨ω, h1, h2⟩ := hboth.exists
  have heq := tendsto_nhds_unique h1 h2
  norm_num [zc2MeanSlope_def, printedZC2MeanSlope_def] at heq

end Papers.arxiv_2405_12389
