module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "Drawing with Distance",
   arXiv:2405.18182, https://arxiv.org/abs/2405.18182, DOI:
   https://doi.org/10.46298/lmcs-21(2:11)2025. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2405_18182.KantorovichAndMzip
public import Papers.arxiv_2405_18182.MultinomialAndHypergeometric
public import Papers.arxiv_2405_18182.PolyaIsometry
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Dirichlet.MixedMoments

/-!
# Laws of Large Urns and Large Draws

This module formalizes Sections 10 and 11 of Bart Jacobs, *Drawing with Distance*
(`arXiv:2405.18182`), establishing the asymptotic equivalence of hypergeometric and Pólya draws to
multinomial draws as urn multiplicities tend to infinity (the Law of Large Urns), the metric Law of
Large Numbers for multinomial draws as draw size tends to infinity (the Law of Large Draws), the
Dirichlet–multinomial integral representation of Pólya draws, and the limiting expected Kantorovich
distance for large Pólya draws under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_18182.coefficientLimitEqn_falling`,
  `Papers.arxiv_2405_18182.coefficientLimitEqn_rising`,
  `Papers.arxiv_2405_18182.coefficientLimitLem_choose`,
  `Papers.arxiv_2405_18182.coefficientLimitLem_multichoose`: falling-factorial,
  rising-factorial, binomial, and multichoose asymptotic limits (Lemma 10.1).
- `Papers.arxiv_2405_18182.urnOfCounts`, `Papers.arxiv_2405_18182.LargeUrnCounts`,
  `Papers.arxiv_2405_18182.drawLimitProp_hyp`, `Papers.arxiv_2405_18182.drawLimitProp_pol`,
  `Papers.arxiv_2405_18182.drawDistanceLimitThm_hyp`,
  `Papers.arxiv_2405_18182.drawDistanceLimitThm_pol`,
  `Papers.arxiv_2405_18182.lawOfLargeUrns_hyp`,
  `Papers.arxiv_2405_18182.lawOfLargeUrns_pol`: urn construction from color counts, pointwise
  probability-ratio limits (Proposition 10.2), and Kantorovich-over-Kantorovich convergence of
  hypergeometric and Pólya draws to multinomial draws (Theorem 10.3).
- `Papers.arxiv_2405_18182.varEqn`, `Papers.arxiv_2405_18182.varLem_eq`,
  `Papers.arxiv_2405_18182.varLem_sq_le`, `Papers.arxiv_2405_18182.varLem_abs_le`,
  `Papers.arxiv_2405_18182.largeDrawThm`, `Papers.arxiv_2405_18182.largeDrawCor`: finite
  distribution variance identities (Lemma 11.1), expected Kantorovich convergence of frequentist
  multinomial draws to the urn distribution (Theorem 11.2), and expected distance convergence to
  any reference distribution (Corollary 11.3).
- `Papers.arxiv_2405_18182.dirichletUrnMeasure`,
  `Papers.arxiv_2405_18182.probOfUrnSimplex`,
  `Papers.arxiv_2405_18182.dirichletFullMeasure`,
  `Papers.arxiv_2405_18182.probOfSimplex`,
  `Papers.arxiv_2405_18182.polyaViaMulnomEqn_urn`,
  `Papers.arxiv_2405_18182.polyaViaMulnomEqn`,
  `Papers.arxiv_2405_18182.largePolyaDrawProp`,
  `Papers.arxiv_2405_18182.largePolyaDrawProp_full`: continuous Dirichlet mixture representation
  of Pólya draws and limiting expected Kantorovich distance for large Pólya draws
  (Proposition 11.4).

## Source correspondence

Source file: `draw-isometries-journal.tex` (`arXiv:2405.18182`):
- `\label{LargeUrnSec}`, Lemma 10.1 (`\label{CoefficientLimitLem}`, `\eqref{CoefficientLimitEqn}`,
  L4446–4507): `coefficientLimitEqn_falling`, `coefficientLimitEqn_rising`, `coefficientLimitEqn`,
  `coefficientLimitLem_choose`, `coefficientLimitLem_multichoose`, `coefficientLimitLem`.
- Proposition 10.2 (`\label{DrawLimitProp}`, L4510–4606): `urnOfCounts`, `LargeUrnCounts`,
  `drawLimitProp_hyp`, `drawLimitProp_hyp_atTop`, `drawLimitProp_pol`,
  `drawLimitProp_pol_atTop`.
- Theorem 10.3 (`\label{DrawDistanceLimitThm}`, L4613–4736): `drawDistanceLimitThm_hyp`,
  `drawDistanceLimitThm_hyp_atTop`, `drawDistanceLimitThm_pol`, `drawDistanceLimitThm_pol_atTop`,
  `lawOfLargeUrns_hyp`, `lawOfLargeUrns_pol`.
- `\label{LargeDrawSec}`, Lemma 11.1 (`\label{VarLem}`, `\eqref{VarEqn}`, L4750–4837): `varEqn`,
  `varLem_eq`, `varLem_sq_le`, `varLem_abs_le`.
- Theorem 11.2 (`\label{LargeDrawThm}`, L4852–4916): `expect_tvDist_multinomial_le`,
  `largeDrawThm_tvDist`, `largeDrawThm`, `largeDrawThm_succ`.
- Corollary 11.3 (`\label{LargeDrawCor}`, L4919–4974): `largeDrawCor`, `largeDrawCor_succ`.
- `\eqref{PolyaViaMulnomEqn}` and Proposition 11.4 (`\label{LargePolyaDrawProp}`,
  `\eqref{LargePolyaDrawEqn}`, L4998–5079): `dirichletUrnParams`, `dirichletUrnMeasure`,
  `probOfUrnSimplex`, `dirichletFullMeasure`, `probOfSimplex`,
  `integrable_multinomial_dirichletUrnMeasure`, `polyaViaMulnomEqn_urn`,
  `integrable_multinomial_dirichletFullMeasure`, `polyaViaMulnomEqn`,
  `integrable_dist_probOfUrnSimplex`, `largePolyaDrawProp`, `largePolyaDrawProp_succ`,
  `integrable_dist_probOfSimplex`, `largePolyaDrawProp_full`, `largePolyaDrawProp_full_succ`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_18182

public section

open MeasureTheory OptimalTransport
open scoped BigOperators NNReal ENNReal Topology

/-! ### Section 10: The Law of Large Urns -/

private lemma tendsto_const_div_natCast_atTop (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ c / (n : ℝ)) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Falling-factorial asymptotic limit: for every $m \in \mathbb{N}$, $\lim_{n \to \infty}
\frac{n!}{(n - m)! \cdot n^m} = 1$. -/
theorem coefficientLimitEqn_falling (m : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (n.factorial : ℝ) / (((n - m).factorial : ℝ) * (n : ℝ) ^ m))
      Filter.atTop (nhds 1) := by
  induction m with
  | zero =>
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    simp [hfac]
  | succ m ih =>
    have hstep : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - (m : ℝ) / (n : ℝ))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_natCast_atTop (m : ℝ))
    refine ((ih.mul hstep).congr' ?_).trans (by rw [mul_one])
    filter_upwards [Filter.eventually_ge_atTop (m + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hsub_eq : n - m = (n - (m + 1)) + 1 := by omega
    have hfac_step : ((n - m).factorial : ℝ) =
        ((n : ℝ) - (m : ℝ)) * ((n - (m + 1)).factorial : ℝ) := by
      rw [hsub_eq, Nat.factorial_succ, Nat.cast_mul, ← hsub_eq, Nat.cast_sub (by omega)]
    have hdiff_ne : (n : ℝ) - (m : ℝ) ≠ 0 := by
      have : (m : ℝ) < (n : ℝ) := by exact_mod_cast (show m < n by omega)
      linarith
    have hfac_ne : ((n - (m + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [hfac_step, pow_succ]
    field_simp

/-- Rising-factorial asymptotic limit: for every $m \in \mathbb{N}$, $\lim_{n \to \infty} \frac{(n +
m - 1)!}{(n - 1)! \cdot n^m} = 1$. -/
theorem coefficientLimitEqn_rising (m : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ((n + m - 1).factorial : ℝ) / (((n - 1).factorial : ℝ) * (n : ℝ) ^ m))
      Filter.atTop (nhds 1) := by
  induction m with
  | zero =>
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hfac : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    simp [hfac]
  | succ m ih =>
    have hstep : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + (m : ℝ) / (n : ℝ))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_natCast_atTop (m : ℝ))
    refine ((ih.mul hstep).congr' ?_).trans (by rw [mul_one])
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hadd_eq : n + (m + 1) - 1 = (n + m - 1) + 1 := by omega
    have hnm_eq : (n + m - 1) + 1 = n + m := by omega
    have hfac_step : ((n + (m + 1) - 1).factorial : ℝ) =
        ((n : ℝ) + (m : ℝ)) * ((n + m - 1).factorial : ℝ) := by
      rw [hadd_eq, Nat.factorial_succ, hnm_eq, Nat.cast_mul, Nat.cast_add]
    have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [hfac_step, pow_succ]
    field_simp

/-- Combined falling and rising factorial asymptotic limits. -/
theorem coefficientLimitEqn (m : ℕ) :
    Filter.Tendsto
        (fun n : ℕ ↦ (n.factorial : ℝ) / (((n - m).factorial : ℝ) * (n : ℝ) ^ m))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ ((n + m - 1).factorial : ℝ) / (((n - 1).factorial : ℝ) * (n : ℝ) ^ m))
        Filter.atTop (nhds 1) :=
  ⟨coefficientLimitEqn_falling m, coefficientLimitEqn_rising m⟩

/-- Binomial power-ratio limit: for every $m \in \mathbb{N}$, $\lim_{n \to \infty}
\frac{\binom{n}{m}}{n^m} = \frac{1}{m!}$. -/
theorem coefficientLimitLem_choose (m : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (n.choose m : ℝ) / (n : ℝ) ^ m)
      Filter.atTop (nhds (1 / (m.factorial : ℝ))) := by
  have hmul := tendsto_const_nhds (x := 1 / (m.factorial : ℝ)).mul (coefficientLimitEqn_falling m)
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop m] with n hn
  have hchoose : (n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hn
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hnm_ne : ((n - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [← hchoose]
  field_simp

/-- Multichoose power-ratio limit: for every $m \in \mathbb{N}$, $\lim_{n \to \infty}
\frac{\left(\!\binom{n}{m}\!\right)}{n^m} = \frac{1}{m!}$. -/
theorem coefficientLimitLem_multichoose (m : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (n.multichoose m : ℝ) / (n : ℝ) ^ m)
      Filter.atTop (nhds (1 / (m.factorial : ℝ))) := by
  have hmul := tendsto_const_nhds (x := 1 / (m.factorial : ℝ)).mul (coefficientLimitEqn_rising m)
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hle : m ≤ n + m - 1 := by omega
  have hsub : n + m - 1 - m = n - 1 := by omega
  have hmc : (n.multichoose m : ℝ) * (m.factorial : ℝ) * ((n - 1).factorial : ℝ) =
      ((n + m - 1).factorial : ℝ) := by
    rw [Nat.multichoose_eq, ← hsub]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hn1_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [← hmc]
  field_simp

/-- Both $\binom{n}{m} / n^m$ and $\left(\!\binom{n}{m}\!\right) / n^m$ converge to $1 / m!$ as $n
\to \infty$. -/
theorem coefficientLimitLem (m : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ (n.choose m : ℝ) / (n : ℝ) ^ m)
        Filter.atTop (nhds (1 / (m.factorial : ℝ))) ∧
      Filter.Tendsto (fun n : ℕ ↦ (n.multichoose m : ℝ) / (n : ℝ) ^ m)
        Filter.atTop (nhds (1 / (m.factorial : ℝ))) :=
  ⟨coefficientLimitLem_choose m, coefficientLimitLem_multichoose m⟩

/-- Urn $\sum_{x \in X} n(x)|x\rangle : \mathrm{KantorovichSym}\,(\sum_{x \in X} n(x))\,X$
constructed from a color-multiplicity function $n : X \to \mathbb{N}$ on a finite type $X$. -/
noncomputable def urnOfCounts {X : Type*} [Fintype X] (n : X → ℕ) :
    KantorovichSym (∑ x : X, n x) X :=
  KantorovichSym.ofSym (Sym.mk (Finsupp.equivFunOnFinite.symm n).toMultiset (by
    rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    rfl))

lemma urnOfCounts_def {X : Type*} [Fintype X] (n : X → ℕ) :
    urnOfCounts n = KantorovichSym.ofSym (Sym.mk (Finsupp.equivFunOnFinite.symm n).toMultiset (by
      rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      rfl)) := by rfl

/-- Multiplicity of color $x$ in `urnOfCounts n` equals $n(x)$. -/
@[simp, grind =]
theorem count_urnOfCounts {X : Type*} [Fintype X] (n : X → ℕ) (x : X) :
    (urnOfCounts n).count x = n x := by
  classical
  rw [KantorovichSym.count_def, KantorovichSym.toFinsupp_eq_multiset_toFinsupp, urnOfCounts_def,
    KantorovichSym.toSym_ofSym, Sym.coe_mk, Finsupp.toMultiset_toFinsupp]
  rfl

/-- Color $x$ lies in `(urnOfCounts n).supp` if and only if $0 < n(x)$. -/
theorem mem_supp_urnOfCounts_iff {X : Type*} [Fintype X] (n : X → ℕ) (x : X) :
    x ∈ (urnOfCounts n).supp ↔ 0 < n x := by
  rw [KantorovichSym.mem_supp_iff, count_urnOfCounts]

/-- When every color has positive multiplicity, `(urnOfCounts n).supp = Finset.univ`. -/
theorem supp_urnOfCounts_eq_univ {X : Type*} [Fintype X] {n : X → ℕ} (hn : ∀ x, 0 < n x) :
    (urnOfCounts n).supp = Finset.univ := by
  ext x; simp [hn x]

/-- Domain of color-count vectors $n : X \to \mathbb{N}$ with $n(x) \ge \max(1, K)$ for all $x$,
on which `flrn`, `hypergeometric`, and `polya` are simultaneously defined without case splits. -/
abbrev LargeUrnCounts (K : ℕ) (X : Type*) : Type _ :=
  {n : X → ℕ // ∀ x : X, max 1 K ≤ n x}

instance instNonemptyLargeUrnCounts (K : ℕ) (X : Type*) : Nonempty (LargeUrnCounts K X) :=
  ⟨⟨fun _ ↦ max 1 K, fun _ ↦ le_rfl⟩⟩

instance instIsDirectedOrderLargeUrnCounts (K : ℕ) (X : Type*) :
    IsDirectedOrder (LargeUrnCounts K X) where
  directed a b := ⟨⟨a.1 ⊔ b.1, fun x ↦ (a.2 x).trans (le_sup_left (a := a.1 x))⟩,
    fun x ↦ le_sup_left (a := a.1 x), fun x ↦ le_sup_right (a := a.1 x)⟩

instance instNeBotAtTopLargeUrnCounts (K : ℕ) (X : Type*) :
    (Filter.atTop : Filter (LargeUrnCounts K X)).NeBot :=
  Filter.atTop_neBot

/-- On a finite color set with $N \ge 2$ elements, every $n \in \mathrm{LargeUrnCounts}\,K\,X$ has
strictly positive total ball count $\sum_{x \in X} n(x) > 0$. -/
theorem sum_pos_largeUrnCounts {K : ℕ} {X : Type*} [Fintype X] (hN : 2 ≤ Fintype.card X)
    (n : LargeUrnCounts K X) : 0 < ∑ x : X, n.1 x := by
  obtain ⟨x₀⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  have hx₀ : 1 ≤ n.1 x₀ := (le_max_left 1 K).trans (n.2 x₀)
  exact lt_of_lt_of_le Nat.zero_lt_one
    (hx₀.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x₀)))

/-- On a finite color set with $N \ge 2$ elements, every $n \in \mathrm{LargeUrnCounts}\,K\,X$ has
total ball count $\sum_{x \in X} n(x) \ge K$. -/
theorem le_sum_largeUrnCounts {K : ℕ} {X : Type*} [Fintype X] (hN : 2 ≤ Fintype.card X)
    (n : LargeUrnCounts K X) : K ≤ ∑ x : X, n.1 x := by
  obtain ⟨x₀⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  exact ((le_max_right 1 K).trans (n.2 x₀)).trans
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x₀))

private lemma eventually_largeUrnCounts (K : ℕ) (X : Type*) [Finite X] :
    ∀ᶠ n : X → ℕ in Filter.atTop, ∀ x : X, max 1 K ≤ n x :=
  Filter.eventually_all.2 fun x ↦
    Filter.mem_atTop_sets.2 ⟨fun _ ↦ max 1 K, fun _ hn ↦ hn x⟩

/-- Inclusion `Subtype.val : LargeUrnCounts K X → (X → ℕ)` tends to `Filter.atTop` along
`Filter.atTop`. -/
theorem tendsto_val_largeUrnCounts_atTop (K : ℕ) (X : Type*) :
    Filter.Tendsto (Subtype.val : LargeUrnCounts K X → (X → ℕ)) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.2 fun b ↦
    ⟨⟨fun x ↦ max (max 1 K) (b x), fun _ ↦ le_max_left _ _⟩,
      fun _ hn x ↦ (le_max_right _ _).trans (hn x)⟩

/-- `Filter.atTop` on `LargeUrnCounts K X` is the exact subspace pullback of
`Filter.atTop : Filter (X → ℕ)`. -/
theorem comap_val_atTop_largeUrnCounts (K : ℕ) (X : Type*) :
    Filter.comap (Subtype.val : LargeUrnCounts K X → (X → ℕ)) Filter.atTop = Filter.atTop := by
  apply le_antisymm
  · rw [Filter.le_def]
    intro s hs
    rcases Filter.mem_atTop_sets.1 hs with ⟨a, ha⟩
    exact ⟨{m : X → ℕ | a.1 ≤ m}, Filter.eventually_ge_atTop a.1, fun n hn ↦ ha n hn⟩
  · exact (tendsto_val_largeUrnCounts_atTop K X).le_comap

private lemma tendsto_eval_largeUrnCounts (K : ℕ) {X : Type*} (x : X) :
    Filter.Tendsto (fun n : LargeUrnCounts K X ↦ n.1 x) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.2 fun b ↦
    ⟨⟨fun _ ↦ max (max 1 K) b, fun _ ↦ le_max_left _ _⟩,
      fun _ hn ↦ (le_max_right _ _).trans (hn x)⟩

private lemma tendsto_sum_largeUrnCounts (K : ℕ) {X : Type*} [Fintype X]
    (hN : 2 ≤ Fintype.card X) :
    Filter.Tendsto (fun n : LargeUrnCounts K X ↦ ∑ x : X, n.1 x) Filter.atTop Filter.atTop := by
  obtain ⟨x₀⟩ : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  exact Filter.tendsto_atTop_mono
    (fun _ ↦ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x₀))
    (tendsto_eval_largeUrnCounts K x₀)

private lemma multinomial_flrn_urnOfCounts_eq {K : ℕ} {X : Type*} [Fintype X]
    (hN : 2 ≤ Fintype.card X) (n : LargeUrnCounts K X) (φ : KantorovichSym K X) :
    (have : NeZero (∑ x : X, n.1 x) := ⟨(sum_pos_largeUrnCounts hN n).ne'⟩
     (multinomial K (flrn (urnOfCounts n.1))).toFun φ) =
      ((K.factorial : ℝ) / ((∑ x : X, n.1 x : ℕ) : ℝ) ^ K) *
        ∏ x ∈ φ.supp, ((n.1 x : ℝ) ^ φ.count x / ((φ.count x).factorial : ℝ)) := by
  let L : ℕ := ∑ x : X, n.1 x
  let : NeZero L := ⟨(sum_pos_largeUrnCounts hN n).ne'⟩
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hcoefm : ((∏ x ∈ φ.supp, (φ.count x).factorial : ℕ) : ℝ) * (φ.coefm : ℝ) =
      (K.factorial : ℝ) := by exact_mod_cast φ.prod_factorial_mul_coefm
  have hprod_fac_ne : ((∏ x ∈ φ.supp, (φ.count x).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun x _ ↦ Nat.factorial_ne_zero _)
  change (multinomial K (flrn (urnOfCounts n.1))).toFun φ =
    ((K.factorial : ℝ) / (L : ℝ) ^ K) *
      ∏ x ∈ φ.supp, ((n.1 x : ℝ) ^ φ.count x / ((φ.count x).factorial : ℝ))
  rw [multinomial_apply]
  have hflrn_prod : ∏ x ∈ φ.supp, ((flrn (urnOfCounts n.1)).toFun x) ^ φ.count x =
      (∏ x ∈ φ.supp, (n.1 x : ℝ) ^ φ.count x) / (L : ℝ) ^ K := by
    simp_rw [flrn_apply, count_urnOfCounts, div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, φ.sum_count_supp]
  have hrhs_prod : ∏ x ∈ φ.supp, ((n.1 x : ℝ) ^ φ.count x / ((φ.count x).factorial : ℝ)) =
      (∏ x ∈ φ.supp, (n.1 x : ℝ) ^ φ.count x) /
        ((∏ x ∈ φ.supp, (φ.count x).factorial : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib, Nat.cast_prod]
  rw [hflrn_prod, hrhs_prod, ← hcoefm]
  field_simp

private lemma tendsto_finset_prod_one {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds 1)) :
    Filter.Tendsto (fun a ↦ ∏ i ∈ s, f i a) l (nhds 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s his ih =>
    have hprod : (fun a ↦ ∏ j ∈ insert i s, f j a) =
        fun a ↦ f i a * ∏ j ∈ s, f j a := funext fun _ ↦ Finset.prod_insert his
    rw [hprod, ← mul_one (1 : ℝ)]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_sum_zero {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds 0)) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s his ih =>
    have hsum : (fun a ↦ ∑ j ∈ insert i s, f j a) =
        fun a ↦ f i a + ∑ j ∈ s, f j a := funext fun _ ↦ Finset.sum_insert his
    rw [hsum, ← add_zero (0 : ℝ)]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- For any finite color set $X$ of size $N \ge 2$ and draw $\varphi \in \mathcal{M}[K](X)$ ($K >
0$), the ratio of multinomial to hypergeometric draw probabilities converges to $1$ as all color
counts tend to infinity. -/
theorem drawLimitProp_hyp {X : Type*} [Fintype X] (hN : 2 ≤ Fintype.card X)
    (K : ℕ) (φ : KantorovichSym K X) :
    Filter.Tendsto
      (fun n : LargeUrnCounts K X ↦
        have : NeZero (∑ x : X, n.1 x) := ⟨(sum_pos_largeUrnCounts hN n).ne'⟩
        (multinomial K (flrn (urnOfCounts n.1))).toFun φ /
          (hypergeometric (le_sum_largeUrnCounts hN n) (urnOfCounts n.1)).toFun φ)
      Filter.atTop (nhds 1) := by
  have hlead := (coefficientLimitEqn_falling K).comp (tendsto_sum_largeUrnCounts K hN)
  have hprod : Filter.Tendsto
      (fun n : LargeUrnCounts K X ↦ ∏ x ∈ φ.supp,
        ((((n.1 x - φ.count x).factorial : ℝ) * (n.1 x : ℝ) ^ φ.count x) /
          ((n.1 x).factorial : ℝ)))
      Filter.atTop (nhds 1) :=
    tendsto_finset_prod_one φ.supp fun x _ ↦ by
      simpa only [Function.comp_def, inv_div, inv_one] using
        ((coefficientLimitEqn_falling (φ.count x)).comp (tendsto_eval_largeUrnCounts K x)).inv₀
          one_ne_zero
  refine ((hlead.mul hprod).congr fun n ↦ ?_).trans (by rw [mul_one])
  let L : ℕ := ∑ x : X, n.1 x
  have hKL : K ≤ L := le_sum_largeUrnCounts hN n
  have hle : ∀ x, φ.count x ≤ (urnOfCounts n.1).count x := fun x ↦ by
    rw [count_urnOfCounts]
    exact (φ.count_le x).trans ((le_max_right 1 K).trans (n.2 x))
  have hhyp : (hypergeometric hKL (urnOfCounts n.1)).toFun φ =
      ((∏ x ∈ φ.supp, (n.1 x).choose (φ.count x) : ℕ) : ℝ) / (L.choose K : ℝ) := by
    rw [hypergeometric_apply_of_le hKL hle]
    congr 2
    have hsub : φ.supp ⊆ (urnOfCounts n.1).supp := fun x _ ↦
      (mem_supp_urnOfCounts_iff n.1 x).2 (lt_of_lt_of_le Nat.zero_lt_one
        ((le_max_left 1 K).trans (n.2 x)))
    rw [← Finset.prod_subset hsub fun x _ hx ↦ by
      rw [(φ.notMem_supp_iff x).1 hx, Nat.choose_zero_right]]
    exact Finset.prod_congr rfl fun x _ ↦ by rw [count_urnOfCounts]
  have hchoose_L : (L.choose K : ℝ) * (K.factorial : ℝ) * ((L - K).factorial : ℝ) =
      (L.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hKL
  have hchoose_x : ∀ x ∈ φ.supp,
      (((n.1 x - φ.count x).factorial : ℝ) * (n.1 x : ℝ) ^ φ.count x /
          ((n.1 x).factorial : ℝ)) * ((n.1 x).choose (φ.count x) : ℝ) =
        (n.1 x : ℝ) ^ φ.count x / ((φ.count x).factorial : ℝ) := fun x _ ↦ by
    have hxle : φ.count x ≤ n.1 x := (φ.count_le x).trans ((le_max_right 1 K).trans (n.2 x))
    have hcx : ((n.1 x).choose (φ.count x) : ℝ) * ((φ.count x).factorial : ℝ) *
        ((n.1 x - φ.count x).factorial : ℝ) = ((n.1 x).factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hxle
    have hnx_ne : ((n.1 x).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hφx_ne : ((φ.count x).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hch_ne : ((n.1 x).choose (φ.count x) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos hxle).ne'
    rw [← hcx]
    field_simp
  have hhyp_pos : 0 < (hypergeometric hKL (urnOfCounts n.1)).toFun φ := by
    rw [hhyp]
    refine div_pos (Nat.cast_pos.2 (Finset.prod_pos fun x _ ↦ Nat.choose_pos ?_))
      (Nat.cast_pos.2 (Nat.choose_pos hKL))
    exact (φ.count_le x).trans ((le_max_right 1 K).trans (n.2 x))
  symm
  rw [div_eq_iff hhyp_pos.ne']
  symm
  rw [multinomial_flrn_urnOfCounts_eq hN n φ, hhyp]
  change ((L.factorial : ℝ) / (((L - K).factorial : ℝ) * (L : ℝ) ^ K) *
      ∏ x ∈ φ.supp,
        (((n.1 x - φ.count x).factorial : ℝ) * (n.1 x : ℝ) ^ φ.count x /
          ((n.1 x).factorial : ℝ))) *
      (((∏ x ∈ φ.supp, (n.1 x).choose (φ.count x) : ℕ) : ℝ) / (L.choose K : ℝ)) =
    (K.factorial : ℝ) / (L : ℝ) ^ K *
      ∏ x ∈ φ.supp, ((n.1 x : ℝ) ^ φ.count x / ((φ.count x).factorial : ℝ))
  rw [Nat.cast_prod, mul_div_assoc', mul_assoc, ← mul_div_right_comm, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl hchoose_x]
  have hLK_ne : ((L - K).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hLcK_ne : (L.choose K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hKL).ne'
  have hLpow_ne : (L : ℝ) ^ K ≠ 0 :=
    pow_ne_zero K (Nat.cast_ne_zero.2 (sum_pos_largeUrnCounts hN n).ne')
  rw [← hchoose_L]
  field_simp

/-- Unbundled `Filter.atTop : Filter (X → ℕ)` convergence of the multinomial-to-hypergeometric draw
probability ratio to $1$. -/
theorem drawLimitProp_hyp_atTop {X : Type*} [Fintype X] (hN : 2 ≤ Fintype.card X)
    (K : ℕ) (φ : KantorovichSym K X) :
    ∀ U ∈ nhds (1 : ℝ), ∀ᶠ n : X → ℕ in Filter.atTop,
      ∃ (hpos : 0 < ∑ x : X, n x) (hKL : K ≤ ∑ x : X, n x),
        (have : NeZero (∑ x : X, n x) := ⟨hpos.ne'⟩
         (multinomial K (flrn (urnOfCounts n))).toFun φ /
           (hypergeometric hKL (urnOfCounts n)).toFun φ) ∈ U := by
  intro U hU
  have hlim := (drawLimitProp_hyp hN K φ).eventually hU
  rw [← comap_val_atTop_largeUrnCounts K X, Filter.eventually_comap] at hlim
  filter_upwards [eventually_largeUrnCounts K X, hlim] with n hn hmem
  exact ⟨sum_pos_largeUrnCounts hN ⟨n, hn⟩, le_sum_largeUrnCounts hN ⟨n, hn⟩,
    hmem ⟨n, hn⟩ rfl⟩

/-- For any finite color set $X$ of size $N \ge 2$ and draw $\varphi \in \mathcal{M}[K](X)$ ($K >
0$), the ratio of multinomial to Pólya draw probabilities converges to $1$ as all color counts
tend to infinity. -/
theorem drawLimitProp_pol {X : Type*} [Fintype X] (hN : 2 ≤ Fintype.card X)
    (K : ℕ) (φ : KantorovichSym K X) :
    Filter.Tendsto
      (fun n : LargeUrnCounts K X ↦
        have : NeZero (∑ x : X, n.1 x) := ⟨(sum_pos_largeUrnCounts hN n).ne'⟩
        (multinomial K (flrn (urnOfCounts n.1))).toFun φ /
          (polya K (urnOfCounts n.1)).toFun φ)
      Filter.atTop (nhds 1) := by
  have hlead := (coefficientLimitEqn_rising K).comp (tendsto_sum_largeUrnCounts K hN)
  have hprod : Filter.Tendsto
      (fun n : LargeUrnCounts K X ↦ ∏ x ∈ φ.supp,
        ((((n.1 x - 1).factorial : ℝ) * (n.1 x : ℝ) ^ φ.count x) /
          ((n.1 x + φ.count x - 1).factorial : ℝ)))
      Filter.atTop (nhds 1) :=
    tendsto_finset_prod_one φ.supp fun x _ ↦ by
      simpa only [Function.comp_def, inv_div, inv_one] using
        ((coefficientLimitEqn_rising (φ.count x)).comp (tendsto_eval_largeUrnCounts K x)).inv₀
          one_ne_zero
  refine ((hlead.mul hprod).congr fun n ↦ ?_).trans (by rw [mul_one])
  let L : ℕ := ∑ x : X, n.1 x
  have hLpos : 0 < L := sum_pos_largeUrnCounts hN n
  let : NeZero L := ⟨hLpos.ne'⟩
  have hsub : φ.supp ⊆ (urnOfCounts n.1).supp := fun x _ ↦
    (mem_supp_urnOfCounts_iff n.1 x).2 (lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_left 1 K).trans (n.2 x)))
  have hpol : (polya K (urnOfCounts n.1)).toFun φ =
      ((∏ x ∈ φ.supp, (n.1 x).multichoose (φ.count x) : ℕ) : ℝ) / (L.multichoose K : ℝ) := by
    rw [polya_apply_of_supp_subset hsub]
    congr 2
    rw [← Finset.prod_subset hsub fun x _ hx ↦ by
      rw [(φ.notMem_supp_iff x).1 hx, Nat.multichoose_zero_right]]
    exact Finset.prod_congr rfl fun x _ ↦ by rw [count_urnOfCounts]
  have hmc_L : (L.multichoose K : ℝ) * (K.factorial : ℝ) * ((L - 1).factorial : ℝ) =
      ((L + K - 1).factorial : ℝ) := by
    have hle : K ≤ L + K - 1 := by omega
    have hsubL : L + K - 1 - K = L - 1 := by omega
    rw [Nat.multichoose_eq, ← hsubL]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hmc_x : ∀ x ∈ φ.supp,
      ((((n.1 x - 1).factorial : ℝ) * (n.1 x : ℝ) ^ φ.count x) /
          ((n.1 x + φ.count x - 1).factorial : ℝ)) *
          ((n.1 x).multichoose (φ.count x) : ℝ) =
        (n.1 x : ℝ) ^ φ.count x / ((φ.count x).factorial : ℝ) := fun x _ ↦ by
    have hx1 : 1 ≤ n.1 x := (le_max_left 1 K).trans (n.2 x)
    have hle : φ.count x ≤ n.1 x + φ.count x - 1 := by omega
    have hsubx : n.1 x + φ.count x - 1 - φ.count x = n.1 x - 1 := by omega
    have hcx : ((n.1 x).multichoose (φ.count x) : ℝ) * ((φ.count x).factorial : ℝ) *
        ((n.1 x - 1).factorial : ℝ) = ((n.1 x + φ.count x - 1).factorial : ℝ) := by
      rw [Nat.multichoose_eq, ← hsubx]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hnx_ne : ((n.1 x + φ.count x - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hφx_ne : ((φ.count x).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    let : NeZero (n.1 x) := ⟨by omega⟩
    have hmcx_ne : ((n.1 x).multichoose (φ.count x) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (multichoose_pos (φ.count x)).ne'
    rw [← hcx]
    field_simp
  have hpol_pos : 0 < (polya K (urnOfCounts n.1)).toFun φ := by
    rw [hpol]
    refine div_pos (Nat.cast_pos.2 (Finset.prod_pos fun x _ ↦ ?_))
      (Nat.cast_pos.2 (multichoose_pos (L := L) K))
    have hx1 : 0 < n.1 x := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 K).trans (n.2 x))
    let : NeZero (n.1 x) := ⟨hx1.ne'⟩
    exact multichoose_pos (φ.count x)
  symm
  rw [div_eq_iff hpol_pos.ne']
  symm
  rw [multinomial_flrn_urnOfCounts_eq hN n φ, hpol]
  change (((L + K - 1).factorial : ℝ) / (((L - 1).factorial : ℝ) * (L : ℝ) ^ K) *
      ∏ x ∈ φ.supp,
        ((((n.1 x - 1).factorial : ℝ) * (n.1 x : ℝ) ^ φ.count x) /
          ((n.1 x + φ.count x - 1).factorial : ℝ))) *
      (((∏ x ∈ φ.supp, (n.1 x).multichoose (φ.count x) : ℕ) : ℝ) / (L.multichoose K : ℝ)) =
    (K.factorial : ℝ) / (L : ℝ) ^ K *
      ∏ x ∈ φ.supp, ((n.1 x : ℝ) ^ φ.count x / ((φ.count x).factorial : ℝ))
  rw [Nat.cast_prod, mul_div_assoc', mul_assoc, ← mul_div_right_comm, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl hmc_x]
  have hL1_ne : ((L - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hLmc_ne : (L.multichoose K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (multichoose_pos (L := L) K).ne'
  have hLpow_ne : (L : ℝ) ^ K ≠ 0 := pow_ne_zero K (Nat.cast_ne_zero.2 hLpos.ne')
  rw [← hmc_L]
  field_simp

/-- Unbundled `Filter.atTop : Filter (X → ℕ)` convergence of the multinomial-to-Pólya draw
probability ratio to $1$. -/
theorem drawLimitProp_pol_atTop {X : Type*} [Fintype X] (hN : 2 ≤ Fintype.card X)
    (K : ℕ) (φ : KantorovichSym K X) :
    ∀ U ∈ nhds (1 : ℝ), ∀ᶠ n : X → ℕ in Filter.atTop,
      ∃ hpos : 0 < ∑ x : X, n x,
        (have : NeZero (∑ x : X, n x) := ⟨hpos.ne'⟩
         (multinomial K (flrn (urnOfCounts n))).toFun φ /
           (polya K (urnOfCounts n)).toFun φ) ∈ U := by
  intro U hU
  have hlim := (drawLimitProp_pol hN K φ).eventually hU
  rw [← comap_val_atTop_largeUrnCounts K X, Filter.eventually_comap] at hlim
  filter_upwards [eventually_largeUrnCounts K X, hlim] with n hn hmem
  exact ⟨sum_pos_largeUrnCounts hN ⟨n, hn⟩, hmem ⟨n, hn⟩ rfl⟩

private lemma tendsto_dist_zero_of_ratio_tendsto_one {α β : Type*} [MetricSpace β]
    [Finite β] [Nonempty β] {l : Filter α} {μ ν : α → FiniteProbMeasure β}
    (hpos : ∀ a φ, 0 < (μ a).toFun φ)
    (hratio : ∀ φ, Filter.Tendsto (fun a ↦ (ν a).toFun φ / (μ a).toFun φ) l (nhds 1)) :
    Filter.Tendsto (fun a ↦ dist (μ a) (ν a)) l (nhds 0) := by
  classical
  let := Fintype.ofFinite β
  let D : ℝ := (Finset.univ ×ˢ (Finset.univ : Finset β)).sup'
    (Finset.univ_nonempty.product Finset.univ_nonempty) (fun p ↦ dist p.1 p.2)
  have hD_le : ∀ φ ψ : β, dist φ ψ ≤ D := fun φ ψ ↦
    Finset.le_sup' (s := Finset.univ ×ˢ (Finset.univ : Finset β))
      (f := fun p : β × β ↦ dist p.1 p.2) (b := (φ, ψ))
      (Finset.mem_product.2 ⟨Finset.mem_univ φ, Finset.mem_univ ψ⟩)
  have htv : Filter.Tendsto (fun a ↦ (μ a).tvDist (ν a)) l (nhds 0) := by
    have hterm : ∀ φ : β,
        Filter.Tendsto (fun a ↦ |(μ a).toFun φ - (ν a).toFun φ|) l (nhds 0) := fun φ ↦ by
      have hub : Filter.Tendsto (fun a ↦ |(ν a).toFun φ / (μ a).toFun φ - 1|) l (nhds 0) := by
        simpa using ((hratio φ).sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
        (fun a ↦ abs_nonneg _) fun a ↦ ?_
      have hm0 : 0 < (μ a).toFun φ := hpos a φ
      have hm1 : (μ a).toFun φ ≤ 1 := (μ a).le_one φ
      have hsub_eq : (ν a).toFun φ - (μ a).toFun φ =
          (μ a).toFun φ * ((ν a).toFun φ / (μ a).toFun φ - 1) := by
        rw [mul_sub, mul_div_cancel₀ _ hm0.ne', mul_one]
      rw [abs_sub_comm, hsub_eq, abs_mul, abs_of_pos hm0]
      exact mul_le_of_le_one_left (abs_nonneg _) hm1
    have hsum : Filter.Tendsto
        (fun a ↦ (∑ φ : β, |(μ a).toFun φ - (ν a).toFun φ|) / 2) l (nhds 0) := by
      simpa using (tendsto_finset_sum_zero Finset.univ fun φ _ ↦ hterm φ).div_const 2
    exact hsum.congr fun a ↦
      ((μ a).tvDist_eq_sum_of_support_subset (Finset.subset_univ _) (Finset.subset_univ _)).symm
  have hmul : Filter.Tendsto (fun a ↦ D * (μ a).tvDist (ν a)) l (nhds 0) := by
    simpa using tendsto_const_nhds.mul htv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun _ ↦ dist_nonneg)
    (fun a ↦ FiniteProbMeasure.dist_le_of_forall_dist_le_mul_tvDist (μ a) (ν a) D
      (fun φ _ ψ _ ↦ hD_le φ ψ))

/-- Over a finite metric color space $X$ with $N \ge 2$ elements and any draw size $K \in
\mathbb{N}$, the Kantorovich distance between `hypergeometric` and `multinomial K (flrn ...)`
converges to $0$ as all color counts tend to infinity. -/
theorem drawDistanceLimitThm_hyp {X : Type*} [MetricSpace X] [Fintype X]
    (hN : 2 ≤ Fintype.card X) (K : ℕ) :
    Filter.Tendsto
      (fun n : LargeUrnCounts K X ↦
        have : NeZero (∑ x : X, n.1 x) := ⟨(sum_pos_largeUrnCounts hN n).ne'⟩
        dist (hypergeometric (le_sum_largeUrnCounts hN n) (urnOfCounts n.1))
          (multinomial K (flrn (urnOfCounts n.1))))
      Filter.atTop (nhds 0) := by
  classical
  have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  refine tendsto_dist_zero_of_ratio_tendsto_one (fun n φ ↦ ?_) (fun φ ↦ drawLimitProp_hyp hN K φ)
  have hKL : K ≤ ∑ x : X, n.1 x := le_sum_largeUrnCounts hN n
  have hle : ∀ x, φ.count x ≤ (urnOfCounts n.1).count x := fun x ↦ by
    rw [count_urnOfCounts]
    exact (φ.count_le x).trans ((le_max_right 1 K).trans (n.2 x))
  rw [hypergeometric_apply_of_le hKL hle]
  exact div_pos (Nat.cast_pos.2 (Finset.prod_pos fun x _ ↦ Nat.choose_pos (hle x)))
    (Nat.cast_pos.2 (Nat.choose_pos hKL))

/-- Unbundled `Filter.atTop : Filter (X → ℕ)` Kantorovich convergence of hypergeometric draws to
multinomial draws. -/
theorem drawDistanceLimitThm_hyp_atTop {X : Type*} [MetricSpace X] [Fintype X]
    (hN : 2 ≤ Fintype.card X) (K : ℕ) :
    ∀ U ∈ nhds (0 : ℝ), ∀ᶠ n : X → ℕ in Filter.atTop,
      ∃ (hpos : 0 < ∑ x : X, n x) (hKL : K ≤ ∑ x : X, n x),
        (have : NeZero (∑ x : X, n x) := ⟨hpos.ne'⟩
         dist (hypergeometric hKL (urnOfCounts n))
           (multinomial K (flrn (urnOfCounts n)))) ∈ U := by
  intro U hU
  have hlim := (drawDistanceLimitThm_hyp hN K).eventually hU
  rw [← comap_val_atTop_largeUrnCounts K X, Filter.eventually_comap] at hlim
  filter_upwards [eventually_largeUrnCounts K X, hlim] with n hn hmem
  exact ⟨sum_pos_largeUrnCounts hN ⟨n, hn⟩, le_sum_largeUrnCounts hN ⟨n, hn⟩,
    hmem ⟨n, hn⟩ rfl⟩

/-- Over a finite metric color space $X$ with $N \ge 2$ elements and any draw size $K \in
\mathbb{N}$, the Kantorovich distance between `polya K` and `multinomial K (flrn ...)` converges
to $0$ as all color counts tend to infinity. -/
theorem drawDistanceLimitThm_pol {X : Type*} [MetricSpace X] [Fintype X]
    (hN : 2 ≤ Fintype.card X) (K : ℕ) :
    Filter.Tendsto
      (fun n : LargeUrnCounts K X ↦
        have : NeZero (∑ x : X, n.1 x) := ⟨(sum_pos_largeUrnCounts hN n).ne'⟩
        dist (polya K (urnOfCounts n.1)) (multinomial K (flrn (urnOfCounts n.1))))
      Filter.atTop (nhds 0) := by
  classical
  have : Nonempty X := Fintype.card_pos_iff.1 (by omega)
  refine tendsto_dist_zero_of_ratio_tendsto_one (fun n φ ↦ ?_) (fun φ ↦ drawLimitProp_pol hN K φ)
  let : NeZero (∑ x : X, n.1 x) := ⟨(sum_pos_largeUrnCounts hN n).ne'⟩
  have hsub : φ.supp ⊆ (urnOfCounts n.1).supp := fun x _ ↦
    (mem_supp_urnOfCounts_iff n.1 x).2 (lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_left 1 K).trans (n.2 x)))
  exact (polya K (urnOfCounts n.1)).pos_of_mem_support ((mem_supp_polya_iff _ _).2 hsub)

/-- Unbundled `Filter.atTop : Filter (X → ℕ)` Kantorovich convergence of Pólya draws to multinomial
draws. -/
theorem drawDistanceLimitThm_pol_atTop {X : Type*} [MetricSpace X] [Fintype X]
    (hN : 2 ≤ Fintype.card X) (K : ℕ) :
    ∀ U ∈ nhds (0 : ℝ), ∀ᶠ n : X → ℕ in Filter.atTop,
      ∃ hpos : 0 < ∑ x : X, n x,
        (have : NeZero (∑ x : X, n x) := ⟨hpos.ne'⟩
         dist (polya K (urnOfCounts n)) (multinomial K (flrn (urnOfCounts n)))) ∈ U := by
  intro U hU
  have hlim := (drawDistanceLimitThm_pol hN K).eventually hU
  rw [← comap_val_atTop_largeUrnCounts K X, Filter.eventually_comap] at hlim
  filter_upwards [eventually_largeUrnCounts K X, hlim] with n hn hmem
  exact ⟨sum_pos_largeUrnCounts hN ⟨n, hn⟩, hmem ⟨n, hn⟩ rfl⟩

/-- Non-triviality of the multiset urn-limit filter $\upsilon \to \infty$ (where each color
multiplicity $\upsilon(x) \to \infty$) over a finite color set with $N \ge 2$ elements. -/
theorem neBot_comap_urnCount_atTop {X : Type*} [Fintype X] (hN : 2 ≤ Fintype.card X) (K : ℕ) :
    (Filter.comap
      (fun υ : {υ : Σ L : ℕ, KantorovichSym L X // 0 < υ.1 ∧ K ≤ υ.1} ↦ υ.1.2.count)
      Filter.atTop).NeBot := by
  refine Filter.comap_neBot fun s hs ↦ ?_
  obtain ⟨n, hns, hnl⟩ := Filter.atTop_neBot.nonempty_of_mem
    (Filter.inter_mem hs (eventually_largeUrnCounts K X))
  exact ⟨⟨⟨∑ x : X, n x, urnOfCounts n⟩,
    sum_pos_largeUrnCounts hN ⟨n, hnl⟩, le_sum_largeUrnCounts hN ⟨n, hnl⟩⟩,
    by simpa [funext (count_urnOfCounts n)] using hns⟩

private lemma hypergeometric_cast_urn {K L₁ L₂ : ℕ} (h : L₁ = L₂) (h₁ : K ≤ L₁) (h₂ : K ≤ L₂)
    {X : Type*} (υ : KantorovichSym L₁ X) :
    hypergeometric h₂ (υ.cast h) = hypergeometric h₁ υ := by
  subst h; rw [KantorovichSym.cast_rfl]

private lemma polya_cast_urn {K L₁ L₂ : ℕ} [i₁ : NeZero L₁] [i₂ : NeZero L₂] (h : L₁ = L₂)
    {X : Type*} (υ : KantorovichSym L₁ X) : polya K (υ.cast h) = polya K υ := by
  subst h
  obtain rfl := Subsingleton.elim i₁ i₂
  rw [KantorovichSym.cast_rfl]

/-- Law of Large Urns for hypergeometric draws ($\lim_{\upsilon \to \infty}$): as every color
multiplicity $\upsilon(x)$ tends to infinity, $d(\mathrm{hypergeometric}[K](\upsilon),
\mathrm{multinomial}[K](\mathrm{flrn}(\upsilon))) \to 0$. -/
theorem lawOfLargeUrns_hyp {X : Type*} [MetricSpace X] [Fintype X]
    (hN : 2 ≤ Fintype.card X) (K : ℕ) :
    Filter.Tendsto
      (fun υ : {υ : Σ L : ℕ, KantorovichSym L X // 0 < υ.1 ∧ K ≤ υ.1} ↦
        have : NeZero υ.1.1 := ⟨υ.2.1.ne'⟩
        dist (hypergeometric υ.2.2 υ.1.2) (multinomial K (flrn υ.1.2)))
      (Filter.comap (fun υ ↦ υ.1.2.count) Filter.atTop) (nhds 0) := by
  rw [Filter.tendsto_iff_forall_eventually_mem]
  intro U hU
  rw [Filter.eventually_comap]
  filter_upwards [drawDistanceLimitThm_hyp_atTop hN K U hU] with n ⟨hpos, hKL, hnU⟩ υ hυ
  have hsum : ∑ x : X, n x = υ.1.1 := by
    rw [← hυ]
    exact υ.1.2.sum_count_of_supp_subset (Finset.subset_univ _)
  have hcast : (urnOfCounts n).cast hsum = υ.1.2 :=
    KantorovichSym.ext_count fun x ↦ by
      rw [KantorovichSym.count_cast, count_urnOfCounts, ← hυ]
  let : NeZero (∑ x : X, n x) := ⟨hpos.ne'⟩
  let : NeZero υ.1.1 := ⟨υ.2.1.ne'⟩
  have heq : dist (hypergeometric υ.2.2 υ.1.2) (multinomial K (flrn υ.1.2)) =
      dist (hypergeometric hKL (urnOfCounts n)) (multinomial K (flrn (urnOfCounts n))) := by
    rw [← hcast, hypergeometric_cast_urn hsum hKL υ.2.2, flrn_cast hsum]
  rwa [heq]

/-- Law of Large Urns for Pólya draws ($\lim_{\upsilon \to \infty}$): as every color multiplicity
$\upsilon(x)$ tends to infinity, $d(\mathrm{polya}[K](\upsilon),
\mathrm{multinomial}[K](\mathrm{flrn}(\upsilon))) \to 0$. -/
theorem lawOfLargeUrns_pol {X : Type*} [MetricSpace X] [Fintype X]
    (hN : 2 ≤ Fintype.card X) (K : ℕ) :
    Filter.Tendsto
      (fun υ : {υ : Σ L : ℕ, KantorovichSym L X // 0 < υ.1 ∧ K ≤ υ.1} ↦
        have : NeZero υ.1.1 := ⟨υ.2.1.ne'⟩
        dist (polya K υ.1.2) (multinomial K (flrn υ.1.2)))
      (Filter.comap (fun υ ↦ υ.1.2.count) Filter.atTop) (nhds 0) := by
  rw [Filter.tendsto_iff_forall_eventually_mem]
  intro U hU
  rw [Filter.eventually_comap]
  filter_upwards [drawDistanceLimitThm_pol_atTop hN K U hU] with n ⟨hpos, hnU⟩ υ hυ
  have hsum : ∑ x : X, n x = υ.1.1 := by
    rw [← hυ]
    exact υ.1.2.sum_count_of_supp_subset (Finset.subset_univ _)
  have hcast : (urnOfCounts n).cast hsum = υ.1.2 :=
    KantorovichSym.ext_count fun x ↦ by
      rw [KantorovichSym.count_cast, count_urnOfCounts, ← hυ]
  let : NeZero (∑ x : X, n x) := ⟨hpos.ne'⟩
  let : NeZero υ.1.1 := ⟨υ.2.1.ne'⟩
  have heq : dist (polya K υ.1.2) (multinomial K (flrn υ.1.2)) =
      dist (polya K (urnOfCounts n)) (multinomial K (flrn (urnOfCounts n))) := by
    rw [← hcast, polya_cast_urn hsum, flrn_cast hsum]
  rwa [heq]

/-! ### Section 11: The Law of Large Draws -/

/-- Defining formula for the variance $\mathrm{Var}(\omega, p) = \mathbb{E}_\omega[(p -
\mathbb{E}_\omega[p])^2]$. -/
theorem varEqn {X : Type*} (ω : FiniteProbMeasure X) (p : X → ℝ) :
    ω.variance p = ω.integral (fun x ↦ (p x - ω.integral p) ^ 2) :=
  ω.variance_def p

/-- Second-moment identity $\mathrm{Var}(\omega, p) = \mathbb{E}_\omega[p^2] -
(\mathbb{E}_\omega[p])^2$. -/
theorem varLem_eq {X : Type*} (ω : FiniteProbMeasure X) (p : X → ℝ) :
    ω.variance p = ω.integral (fun x ↦ p x ^ 2) - (ω.integral p) ^ 2 :=
  ω.variance_eq_integral_sq_sub p

/-- Cauchy–Schwarz / Jensen second-moment inequality $(\mathbb{E}_\omega[p])^2 \le
\mathbb{E}_\omega[p^2]$. -/
theorem varLem_sq_le {X : Type*} (ω : FiniteProbMeasure X) (p : X → ℝ) :
    (ω.integral p) ^ 2 ≤ ω.integral (fun x ↦ p x ^ 2) :=
  ω.sq_integral_le_integral_sq p

/-- Mean-absolute-deviation bound $\mathbb{E}_\omega[|p - \mathbb{E}_\omega[p]|] \le
\sqrt{\mathrm{Var}(\omega, p)}$. -/
theorem varLem_abs_le {X : Type*} (ω : FiniteProbMeasure X) (p : X → ℝ) :
    ω.integral (fun x ↦ |p x - ω.integral p|) ≤ Real.sqrt (ω.variance p) :=
  ω.integral_abs_sub_le_sqrt_variance p

/-- Quantitative expected total-variation bound for multinomial frequentist learning: for every
$K > 0$, $\mathbb{E}_{\mathrm{multinomial}[K](\omega)}[\mathrm{tvd}(\omega, \mathrm{flrn}(-))] \le
\frac{1}{2\sqrt{K}} \sum_{y \in \mathrm{supp}(\omega)} \sqrt{\omega(y)(1 - \omega(y))}$. -/
theorem expect_tvDist_multinomial_le (K : ℕ) [NeZero K] {X : Type*} (ω : FiniteProbMeasure X) :
    (multinomial K ω).integral (fun φ ↦ ω.tvDist (flrn φ)) ≤
      ((1 / 2 : ℝ) * ∑ y ∈ ω.support, Real.sqrt (ω.toFun y * (1 - ω.toFun y))) /
        Real.sqrt (K : ℝ) := by
  have htv_eq : ∀ φ ∈ (multinomial K ω).support,
      ω.tvDist (flrn φ) =
        (1 / 2 : ℝ) * ∑ y ∈ ω.support, |(flrn φ).toFun y - ω.toFun y| := fun φ hφ ↦ by
    have hsub : (flrn φ).support ⊆ ω.support := by
      rw [supp_flrn]
      exact (mem_supp_multinomial_iff ω φ).1 hφ
    rw [ω.tvDist_eq_sum_of_support_subset subset_rfl hsub, div_eq_inv_mul, one_div]
    congr 1
    exact Finset.sum_congr rfl fun y _ ↦ abs_sub_comm (ω.toFun y) ((flrn φ).toFun y)
  have hexp_eq : (multinomial K ω).integral (fun φ ↦ ω.tvDist (flrn φ)) =
      (1 / 2 : ℝ) *
        ∑ y ∈ ω.support, (multinomial K ω).integral (fun φ ↦ |(flrn φ).toFun y - ω.toFun y|) := by
    have hcongr : ∑ φ ∈ (multinomial K ω).support, (multinomial K ω).toFun φ * ω.tvDist (flrn φ) =
        ∑ φ ∈ (multinomial K ω).support,
          (1 / 2 : ℝ) *
            ((multinomial K ω).toFun φ * ∑ y ∈ ω.support, |(flrn φ).toFun y - ω.toFun y|) :=
      Finset.sum_congr rfl fun φ hφ ↦ by rw [htv_eq φ hφ]; ring
    rw [FiniteProbMeasure.integral_eq_sum_support, hcongr, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    rfl
  rw [hexp_eq, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hmean := flrnMulnomProp_flrn_expect K ω y
  have hvar : (multinomial K ω).variance (fun φ ↦ (flrn φ).toFun y) =
      ω.toFun y * (1 - ω.toFun y) / (K : ℝ) := by
    rw [varLem_eq, hmean, flrnMulnomProp_flrn_sq_expect]
    have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne K)
    field_simp
    ring
  calc (multinomial K ω).integral (fun φ ↦ |(flrn φ).toFun y - ω.toFun y|)
      = (multinomial K ω).integral
          (fun φ ↦ |(flrn φ).toFun y - (multinomial K ω).integral (fun ψ ↦ (flrn ψ).toFun y)|) := by
        simp_rw [hmean]
    _ ≤ Real.sqrt ((multinomial K ω).variance (fun φ ↦ (flrn φ).toFun y)) :=
        varLem_abs_le (multinomial K ω) (fun φ ↦ (flrn φ).toFun y)
    _ = Real.sqrt (ω.toFun y * (1 - ω.toFun y)) / Real.sqrt (K : ℝ) := by
        rw [hvar, Real.sqrt_div (mul_nonneg (ω.nonneg y) (sub_nonneg.2 (ω.le_one y)))]

private lemma tendsto_sqrt_natCast_atTop :
    Filter.Tendsto (fun K : ℕ ↦ Real.sqrt (K : ℝ)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_ge (max 0 b ^ 2)
  refine ⟨N, fun K hK ↦ ?_⟩
  have hle : max 0 b ^ 2 ≤ (K : ℝ) := hN.trans (by exact_mod_cast hK)
  calc b ≤ max 0 b := le_max_right 0 b
    _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
    _ ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt hle

private lemma tendsto_pnat_val_atTop :
    Filter.Tendsto (fun K : ℕ+ ↦ (K : ℕ)) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.2 fun b ↦
    ⟨⟨max 1 b, by positivity⟩, fun K hK ↦ (le_max_right 1 b).trans hK⟩

/-- Total-variation Law of Large Draws: $\lim_{K \to \infty}
\mathbb{E}_{\mathrm{multinomial}[K](\omega)}[\mathrm{tvd}(\omega, \mathrm{flrn}(-))] = 0$. -/
theorem largeDrawThm_tvDist {X : Type*} (ω : FiniteProbMeasure X) :
    Filter.Tendsto
      (fun K : ℕ+ ↦ (multinomial (K : ℕ) ω).integral (fun φ ↦ ω.tvDist (flrn φ)))
      Filter.atTop (nhds 0) := by
  let C : ℝ := (1 / 2 : ℝ) * ∑ y ∈ ω.support, Real.sqrt (ω.toFun y * (1 - ω.toFun y))
  have hub : Filter.Tendsto (fun K : ℕ+ ↦ C / Real.sqrt ((K : ℕ) : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_natCast_atTop.comp tendsto_pnat_val_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
    (fun K ↦ (multinomial (K : ℕ) ω).integral_nonneg fun φ _ ↦ ω.tvDist_nonneg (flrn φ))
    (fun K ↦ expect_tvDist_multinomial_le (K : ℕ) ω)

/-- Law of Large Draws: for every finitely supported distribution $\omega \in \mathcal{D}(X)$ on a
metric space $X$, $\lim_{K \to \infty}
\mathbb{E}_{\mathrm{multinomial}[K](\omega)}[d(\omega, \mathrm{flrn}(-))] = 0$. -/
theorem largeDrawThm {X : Type*} [MetricSpace X] (ω : FiniteProbMeasure X) :
    Filter.Tendsto
      (fun K : ℕ+ ↦ (multinomial (K : ℕ) ω).integral (fun φ ↦ dist ω (flrn φ)))
      Filter.atTop (nhds 0) := by
  let D : ℝ := (ω.support ×ˢ ω.support).sup' (ω.support_nonempty.product ω.support_nonempty)
    (fun q ↦ dist q.1 q.2)
  have hmul : Filter.Tendsto
      (fun K : ℕ+ ↦ D * (multinomial (K : ℕ) ω).integral (fun φ ↦ ω.tvDist (flrn φ)))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (largeDrawThm_tvDist ω)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun K ↦ (multinomial (K : ℕ) ω).integral_nonneg fun _ _ ↦ dist_nonneg) fun K ↦ ?_
  rw [← (multinomial (K : ℕ) ω).integral_smul]
  refine (multinomial (K : ℕ) ω).integral_mono_of_mem_support fun φ hφ ↦ ?_
  have hsub : (flrn φ).support ⊆ ω.support := by
    rw [supp_flrn]
    exact (mem_supp_multinomial_iff ω φ).1 hφ
  exact FiniteProbMeasure.dist_le_of_forall_dist_le_mul_tvDist ω (flrn φ) D fun x hx y hy ↦
    Finset.le_sup' (s := ω.support ×ˢ ω.support) (f := fun q : X × X ↦ dist q.1 q.2)
      (b := (x, y)) (Finset.mem_product.2 ⟨hx, hsub hy⟩)

/-- Shifted natural-number ($K + 1$, $K \to \infty$) form of the Law of Large Draws. -/
theorem largeDrawThm_succ {X : Type*} [MetricSpace X] (ω : FiniteProbMeasure X) :
    Filter.Tendsto
      (fun K : ℕ ↦ (multinomial (K + 1) ω).integral (fun φ ↦ dist ω (flrn φ)))
      Filter.atTop (nhds 0) := by
  have hcomp : Filter.Tendsto (fun K : ℕ ↦ (⟨K + 1, Nat.succ_pos K⟩ : ℕ+))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b.1, fun K hK ↦ Nat.le_succ_of_le hK⟩
  exact (largeDrawThm ω).comp hcomp

/-- For any two finitely supported distributions $\omega, \rho \in \mathcal{D}(X)$ on a metric
space $X$, $\lim_{K \to \infty} \mathbb{E}_{\mathrm{multinomial}[K](\omega)}[d(\mathrm{flrn}(-),
\rho)] = d(\omega, \rho)$. -/
theorem largeDrawCor {X : Type*} [MetricSpace X] (ω ρ : FiniteProbMeasure X) :
    Filter.Tendsto
      (fun K : ℕ+ ↦ (multinomial (K : ℕ) ω).integral (fun φ ↦ dist (flrn φ) ρ))
      Filter.atTop (nhds (dist ω ρ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (largeDrawThm ω)
    (fun _ ↦ norm_nonneg _) fun K ↦ ?_
  rw [Real.norm_eq_abs, ← (multinomial (K : ℕ) ω).integral_const (dist ω ρ),
    ← (multinomial (K : ℕ) ω).integral_sub]
  refine ((multinomial (K : ℕ) ω).abs_integral_le _).trans
    ((multinomial (K : ℕ) ω).integral_mono fun φ ↦ ?_)
  rw [abs_le]
  exact ⟨by linarith [dist_triangle ω (flrn φ) ρ],
    by linarith [dist_triangle (flrn φ) ω ρ, dist_comm (flrn φ) ω]⟩

/-- Shifted natural-number ($K + 1$, $K \to \infty$) convergence of expected empirical distance to
$d(\omega, \rho)$. -/
theorem largeDrawCor_succ {X : Type*} [MetricSpace X] (ω ρ : FiniteProbMeasure X) :
    Filter.Tendsto
      (fun K : ℕ ↦ (multinomial (K + 1) ω).integral (fun φ ↦ dist (flrn φ) ρ))
      Filter.atTop (nhds (dist ω ρ)) := by
  have hcomp : Filter.Tendsto (fun K : ℕ ↦ (⟨K + 1, Nat.succ_pos K⟩ : ℕ+))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b.1, fun K hK ↦ Nat.le_succ_of_le hK⟩
  exact (largeDrawCor ω ρ).comp hcomp

/-! ### Dirichlet–multinomial representation and asymptotic limit of Pólya draws -/

private noncomputable def probOfSimplexWeights {ι : Type*} [Fintype ι]
    (w : EuclideanSpace ℝ ι) (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) : FiniteProbMeasure ι where
  toFun := Finsupp.equivFunOnFinite.symm (fun i ↦ w i)
  nonneg i := by simpa using hw₀ i
  sum_eq_one := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simpa using hw₁

@[simp] private lemma probOfSimplexWeights_apply {ι : Type*} [Fintype ι]
    (w : EuclideanSpace ℝ ι) (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (i : ι) :
    (probOfSimplexWeights w hw₀ hw₁).toFun i = w i := rfl

/-- Strictly positive Dirichlet concentration parameters $x \mapsto \upsilon(x)$ on `υ.supp`. -/
noncomputable def dirichletUrnParams {L : ℕ} {X : Type*} (υ : KantorovichSym L X) :
    υ.supp → ℝ := fun x ↦ (υ.count x.1 : ℝ)

lemma dirichletUrnParams_def {L : ℕ} {X : Type*} (υ : KantorovichSym L X) :
    dirichletUrnParams υ = fun x ↦ (υ.count x.1 : ℝ) := by rfl

@[simp, grind =] theorem dirichletUrnParams_apply {L : ℕ} {X : Type*}
    (υ : KantorovichSym L X) (x : υ.supp) : dirichletUrnParams υ x = (υ.count x.1 : ℝ) := by rfl

theorem dirichletUrnParams_pos {L : ℕ} {X : Type*} (υ : KantorovichSym L X) (x : υ.supp) :
    0 < dirichletUrnParams υ x :=
  Nat.cast_pos.2 ((υ.mem_supp_iff x.1).1 x.2)

/-- Continuous Dirichlet measure $\mathrm{Dirichlet}(\upsilon)$ on `EuclideanSpace ℝ υ.supp`
associated with a nonempty urn $\upsilon : \mathrm{KantorovichSym}\,L\,X$. -/
noncomputable def dirichletUrnMeasure {L : ℕ} {X : Type*} (υ : KantorovichSym L X) :
    Measure (EuclideanSpace ℝ υ.supp) :=
  TauCeti.Probability.dirichletMeasure (dirichletUrnParams υ)

lemma dirichletUrnMeasure_def {L : ℕ} {X : Type*} (υ : KantorovichSym L X) :
    dirichletUrnMeasure υ = TauCeti.Probability.dirichletMeasure (dirichletUrnParams υ) := by rfl

instance instIsProbabilityMeasureDirichletUrnMeasure {L : ℕ} [NeZero L] {X : Type*}
    (υ : KantorovichSym L X) : IsProbabilityMeasure (dirichletUrnMeasure υ) :=
  let : Nonempty υ.supp := υ.supp_nonempty.to_subtype
  TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (dirichletUrnParams_pos υ)

/-- Finitely supported distribution on $X$ induced by a simplex vector
$w \in \mathrm{EuclideanSpace}\,\mathbb{R}\,\upsilon.\mathrm{supp}$ (returning `flrn υ` off the
simplex, a `dirichletUrnMeasure υ`-null set). -/
noncomputable def probOfUrnSimplex {L : ℕ} [NeZero L] {X : Type*}
    (υ : KantorovichSym L X) (w : EuclideanSpace ℝ υ.supp) : FiniteProbMeasure X :=
  if hw : (∀ i : υ.supp, 0 ≤ w i) ∧ ∑ i : υ.supp, w i = 1 then
    (probOfSimplexWeights w hw.1 hw.2).map Subtype.val
  else
    flrn υ

theorem probOfUrnSimplex_apply_of_mem {L : ℕ} [NeZero L] {X : Type*}
    (υ : KantorovichSym L X) {w : EuclideanSpace ℝ υ.supp}
    (hw₀ : ∀ i : υ.supp, 0 ≤ w i) (hw₁ : ∑ i : υ.supp, w i = 1) {x : X} (hx : x ∈ υ.supp) :
    (probOfUrnSimplex υ w).toFun x = w ⟨x, hx⟩ := by
  rw [probOfUrnSimplex, dite_eq_left ⟨hw₀, hw₁⟩]
  exact FiniteProbMeasure.map_apply_of_injective
    (probOfSimplexWeights w hw₀ hw₁) Subtype.val_injective ⟨x, hx⟩

theorem supp_probOfUrnSimplex_subset {L : ℕ} [NeZero L] {X : Type*}
    (υ : KantorovichSym L X) (w : EuclideanSpace ℝ υ.supp) :
    (probOfUrnSimplex υ w).support ⊆ υ.supp := by
  classical
  unfold probOfUrnSimplex
  split_ifs with hw
  · rw [FiniteProbMeasure.support_map]
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
    exact i.2
  · rw [supp_flrn]

/-- Full-space Dirichlet measure $\mathrm{Dirichlet}(\upsilon)$ on `EuclideanSpace ℝ X` over a
finite type $X$. -/
noncomputable def dirichletFullMeasure {L : ℕ} {X : Type*} [Fintype X]
    (υ : KantorovichSym L X) : Measure (EuclideanSpace ℝ X) :=
  TauCeti.Probability.dirichletMeasure (fun x : X ↦ (υ.count x : ℝ))

lemma dirichletFullMeasure_def {L : ℕ} {X : Type*} [Fintype X] (υ : KantorovichSym L X) :
    dirichletFullMeasure υ = TauCeti.Probability.dirichletMeasure (fun x : X ↦ (υ.count x : ℝ)) :=
  by rfl

theorem isProbabilityMeasure_dirichletFullMeasure {L : ℕ} [NeZero L] {X : Type*} [Fintype X]
    {υ : KantorovichSym L X} (hsupp : υ.supp = Finset.univ) :
    IsProbabilityMeasure (dirichletFullMeasure υ) := by
  let : Nonempty X := (flrn υ).nonempty
  refine TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun x ↦ Nat.cast_pos.2 ?_
  exact (υ.mem_supp_iff x).1 (hsupp ▸ Finset.mem_univ x)

/-- Finitely supported distribution on a finite nonempty type $X$ induced by a simplex vector
$w \in \mathrm{EuclideanSpace}\,\mathbb{R}\,X$ (returning the uniform distribution off the
simplex). -/
noncomputable def probOfSimplex {X : Type*} [Fintype X] [Nonempty X]
    (w : EuclideanSpace ℝ X) : FiniteProbMeasure X :=
  if hw : (∀ x : X, 0 ≤ w x) ∧ ∑ x : X, w x = 1 then
    probOfSimplexWeights w hw.1 hw.2
  else
    FiniteProbMeasure.uniformOfFinset Finset.univ Finset.univ_nonempty

theorem probOfSimplex_apply_of_mem_simplex {X : Type*} [Fintype X] [Nonempty X]
    {w : EuclideanSpace ℝ X} (hw₀ : ∀ x : X, 0 ≤ w x) (hw₁ : ∑ x : X, w x = 1) (x : X) :
    (probOfSimplex w).toFun x = w x := by
  rw [probOfSimplex, dite_eq_left ⟨hw₀, hw₁⟩, probOfSimplexWeights_apply]

private lemma gamma_add_nat_div_gamma {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Real.Gamma ((n : ℝ) + (k : ℝ)) / Real.Gamma (n : ℝ) =
      (k.factorial : ℝ) * (n.multichoose k : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hGamma_ne : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
  induction k with
  | zero => simp [div_self hGamma_ne]
  | succ k ih =>
    have hnk_ne : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
    have hadd : (n : ℝ) + ((k + 1 : ℕ) : ℝ) = ((n : ℝ) + (k : ℝ)) + 1 := by push_cast; ring
    have habs : ((n : ℝ) + (k : ℝ)) * (n.multichoose k : ℝ) =
        ((k + 1 : ℕ) : ℝ) * (n.multichoose (k + 1) : ℝ) := by
      exact_mod_cast add_mul_multichoose n k
    rw [hadd, Real.Gamma_add_one hnk_ne, mul_div_assoc, ih, ← mul_assoc,
      mul_right_comm ((n : ℝ) + (k : ℝ)), habs, Nat.factorial_succ, Nat.cast_mul]
    ring

private lemma univ_map_subtype_finset {X : Type*} (s : Finset X) :
    (Finset.univ : Finset s).map (Function.Embedding.subtype (· ∈ s)) = s := by
  ext x; simp

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hsum : (fun a ↦ ∑ j ∈ insert i s, f j a) =
        fun a ↦ f i a + ∑ j ∈ s, f j a := funext fun a ↦ Finset.sum_insert his
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma bochner_integral_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hsum : (fun a ↦ ∑ j ∈ insert i s, f j a) =
        fun a ↦ f i a + ∑ j ∈ s, f j a := funext fun a ↦ Finset.sum_insert his
    have hs_int : ∀ j ∈ s, Integrable (f j) μ := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [hsum, integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_real s hs_int), Finset.sum_insert his, ih hs_int]

private lemma polya_eq_integral_dirichlet_of_embedding {K L : ℕ} [NeZero L] {X ι : Type*}
    [Fintype ι] (υ : KantorovichSym L X) (e : ι ↪ X) (he : Finset.univ.map e = υ.supp)
    (ωOf : EuclideanSpace ℝ ι → FiniteProbMeasure X)
    (hω_supp : ∀ w, (ωOf w).support ⊆ υ.supp)
    (hω_apply : ∀ w : EuclideanSpace ℝ ι, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ i : ι, (ωOf w).toFun (e i) = w i)
    (φ : KantorovichSym K X) :
    Integrable (fun w ↦ (multinomial K (ωOf w)).toFun φ)
        (TauCeti.Probability.dirichletMeasure (fun i : ι ↦ (υ.count (e i) : ℝ))) ∧
      (polya K υ).toFun φ =
        ∫ w, (multinomial K (ωOf w)).toFun φ
          ∂TauCeti.Probability.dirichletMeasure (fun i : ι ↦ (υ.count (e i) : ℝ)) := by
  let a : ι → ℝ := fun i ↦ (υ.count (e i) : ℝ)
  let μ := TauCeti.Probability.dirichletMeasure a
  have ha : ∀ i : ι, 0 < a i := fun i ↦
    Nat.cast_pos.2 ((υ.mem_supp_iff (e i)).1 (he ▸ Finset.mem_map_of_mem e (Finset.mem_univ i)))
  have hι_ne : Nonempty ι := by
    obtain ⟨x, hx⟩ := υ.supp_nonempty
    rw [← he] at hx
    rcases Finset.mem_map.1 hx with ⟨i, _, _⟩
    exact ⟨i⟩
  let : Nonempty ι := hι_ne
  by_cases hφ : φ.supp ⊆ υ.supp
  · let k : ι → ℕ := fun i ↦ φ.count (e i)
    have hae : (fun w ↦ (multinomial K (ωOf w)).toFun φ) =ᵐ[μ]
        fun w ↦ (φ.coefm : ℝ) * ∏ i : ι, w i ^ k i := by
      filter_upwards [TauCeti.Probability.ae_pos_dirichletMeasure (a := a),
        TauCeti.Probability.ae_sum_eq_one_dirichletMeasure (a := a)] with w hw_pos hw_sum
      rw [multinomial_apply_of_supp_subset K (ωOf w) φ hφ, ← he, Finset.prod_map]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hω_apply w hw_pos hw_sum i]
    have hint : Integrable (fun w ↦ (multinomial K (ωOf w)).toFun φ) μ :=
      ((TauCeti.Probability.integrable_prod_pow_dirichletMeasure a k).const_mul
        (φ.coefm : ℝ)).congr hae.symm
    refine ⟨hint, ?_⟩
    rw [integral_congr_ae hae, integral_const_mul,
      TauCeti.Probability.integral_prod_pow_dirichletMeasure ha k]
    have hsum_a : ∑ i : ι, a i = (L : ℝ) := by
      calc ∑ i : ι, (υ.count (e i) : ℝ)
          = ∑ x ∈ Finset.univ.map e, (υ.count x : ℝ) :=
              (Finset.sum_map Finset.univ e (fun x ↦ (υ.count x : ℝ))).symm
        _ = (L : ℝ) := by rw [he, ← Nat.cast_sum, υ.sum_count_supp]
    have hsum_k : ∑ i : ι, (k i : ℝ) = (K : ℝ) := by
      calc ∑ i : ι, (φ.count (e i) : ℝ)
          = ∑ x ∈ Finset.univ.map e, (φ.count x : ℝ) :=
              (Finset.sum_map Finset.univ e (fun x ↦ (φ.count x : ℝ))).symm
        _ = (K : ℝ) := by rw [he, ← Nat.cast_sum, φ.sum_count_of_supp_subset hφ]
    have hL1 : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
    have hG_L : Real.Gamma (L : ℝ) / Real.Gamma ((L : ℝ) + (K : ℝ)) =
        1 / ((K.factorial : ℝ) * (L.multichoose K : ℝ)) := by
      rw [← gamma_add_nat_div_gamma hL1 K, one_div_div]
    have hG_i : ∏ i : ι, (Real.Gamma (a i + (k i : ℝ)) / Real.Gamma (a i)) =
        (∏ x ∈ φ.supp, ((φ.count x).factorial : ℝ)) *
          ((∏ x ∈ υ.supp, (υ.count x).multichoose (φ.count x) : ℕ) : ℝ) := by
      have hterm : ∀ i : ι, Real.Gamma (a i + (k i : ℝ)) / Real.Gamma (a i) =
          ((φ.count (e i)).factorial : ℝ) * ((υ.count (e i)).multichoose (φ.count (e i)) : ℝ) :=
        fun i ↦ gamma_add_nat_div_gamma
          ((υ.mem_supp_iff (e i)).1 (he ▸ Finset.mem_map_of_mem e (Finset.mem_univ i))) (k i)
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib]
      congr 1
      · calc ∏ i : ι, ((φ.count (e i)).factorial : ℝ)
            = ∏ x ∈ Finset.univ.map e, ((φ.count x).factorial : ℝ) :=
                (Finset.prod_map Finset.univ e (fun x ↦ ((φ.count x).factorial : ℝ))).symm
          _ = ∏ x ∈ υ.supp, ((φ.count x).factorial : ℝ) := by rw [he]
          _ = ∏ x ∈ φ.supp, ((φ.count x).factorial : ℝ) :=
              (Finset.prod_subset hφ fun x _ hx ↦ by rw [(φ.notMem_supp_iff x).1 hx]; simp).symm
      · calc ∏ i : ι, ((υ.count (e i)).multichoose (φ.count (e i)) : ℝ)
            = ∏ x ∈ Finset.univ.map e, ((υ.count x).multichoose (φ.count x) : ℝ) :=
                (Finset.prod_map Finset.univ e
                  (fun x ↦ ((υ.count x).multichoose (φ.count x) : ℝ))).symm
          _ = ((∏ x ∈ υ.supp, (υ.count x).multichoose (φ.count x) : ℕ) : ℝ) := by
              rw [he, Nat.cast_prod]
    rw [hsum_a, hsum_k, hG_L, hG_i, polya_apply_of_supp_subset hφ]
    have hcoefm : ((∏ x ∈ φ.supp, (φ.count x).factorial : ℕ) : ℝ) * (φ.coefm : ℝ) =
        (K.factorial : ℝ) := by exact_mod_cast φ.prod_factorial_mul_coefm
    rw [Nat.cast_prod] at hcoefm
    have hKfac_ne : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero K)
    symm
    calc (φ.coefm : ℝ) * (1 / ((K.factorial : ℝ) * (L.multichoose K : ℝ)) *
            ((∏ x ∈ φ.supp, ((φ.count x).factorial : ℝ)) *
              ((∏ x ∈ υ.supp, (υ.count x).multichoose (φ.count x) : ℕ) : ℝ)))
        = (((∏ x ∈ φ.supp, ((φ.count x).factorial : ℝ)) * (φ.coefm : ℝ)) / (K.factorial : ℝ)) *
            (((∏ x ∈ υ.supp, (υ.count x).multichoose (φ.count x) : ℕ) : ℝ) /
              (L.multichoose K : ℝ)) := by ring
      _ = ((∏ x ∈ υ.supp, (υ.count x).multichoose (φ.count x) : ℕ) : ℝ) /
            (L.multichoose K : ℝ) := by rw [hcoefm, div_self hKfac_ne, one_mul]
  · have hzero : ∀ w, (multinomial K (ωOf w)).toFun φ = 0 := fun w ↦
      (multinomial K (ωOf w)).notMem_support_iff φ |>.1 fun hmem ↦
        hφ (((mem_supp_multinomial_iff (ωOf w) φ).1 hmem).trans (hω_supp w))
    simp_rw [hzero]
    exact ⟨integrable_zero _ _ _, by rw [polya_apply_of_not_supp_subset hφ, integral_zero]⟩

private lemma largePolya_of_embedding {L : ℕ} [NeZero L] {X ι : Type*} [MetricSpace X]
    [Fintype ι] (υ : KantorovichSym L X) (e : ι ↪ X) (he : Finset.univ.map e = υ.supp)
    (ωOf : EuclideanSpace ℝ ι → FiniteProbMeasure X)
    (hω_supp : ∀ w, (ωOf w).support ⊆ υ.supp)
    (hω_apply : ∀ w : EuclideanSpace ℝ ι, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ i : ι, (ωOf w).toFun (e i) = w i) :
    Integrable (fun w ↦ dist (ωOf w) (flrn υ))
        (TauCeti.Probability.dirichletMeasure (fun i : ι ↦ (υ.count (e i) : ℝ))) ∧
      Filter.Tendsto
        (fun K : ℕ ↦ (polya (K + 1) υ).integral (fun φ ↦ dist (flrn φ) (flrn υ)))
        Filter.atTop
        (nhds (∫ w, dist (ωOf w) (flrn υ)
          ∂TauCeti.Probability.dirichletMeasure (fun i : ι ↦ (υ.count (e i) : ℝ)))) := by
  classical
  let a : ι → ℝ := fun i ↦ (υ.count (e i) : ℝ)
  let μ := TauCeti.Probability.dirichletMeasure a
  have ha : ∀ i : ι, 0 < a i := fun i ↦
    Nat.cast_pos.2 ((υ.mem_supp_iff (e i)).1 (he ▸ Finset.mem_map_of_mem e (Finset.mem_univ i)))
  have hι_ne : Nonempty ι := by
    obtain ⟨x, hx⟩ := υ.supp_nonempty
    rw [← he] at hx
    rcases Finset.mem_map.1 hx with ⟨i, _, _⟩
    exact ⟨i⟩
  let : Nonempty ι := hι_ne
  let : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure ha
  let D : ℝ := (υ.supp ×ˢ υ.supp).sup' (υ.supp_nonempty.product υ.supp_nonempty)
    (fun q ↦ dist q.1 q.2)
  have hD_nonneg : 0 ≤ D := by
    obtain ⟨x₀, hx₀⟩ := υ.supp_nonempty
    exact (dist_self x₀).symm.trans_le
      (Finset.le_sup' (s := υ.supp ×ˢ υ.supp) (f := fun q : X × X ↦ dist q.1 q.2)
        (b := (x₀, x₀)) (Finset.mem_product.2 ⟨hx₀, hx₀⟩))
  have hdist_le_D : ∀ ν : FiniteProbMeasure X, ν.support ⊆ υ.supp → dist ν (flrn υ) ≤ D :=
    fun ν hν ↦ by
      have h1 := FiniteProbMeasure.dist_le_of_forall_dist_le_mul_tvDist ν (flrn υ) D
        fun x hx y hy ↦
          Finset.le_sup' (s := υ.supp ×ˢ υ.supp) (f := fun q : X × X ↦ dist q.1 q.2)
            (b := (x, y)) (Finset.mem_product.2 ⟨hν hx, by rwa [supp_flrn] at hy⟩)
      exact h1.trans (mul_le_of_le_one_right hD_nonneg (ν.tvDist_le_one (flrn υ)))
  let F : ℕ → EuclideanSpace ℝ ι → ℝ := fun n w ↦
    (multinomial (n + 1) (ωOf w)).integral (fun φ ↦ dist (flrn φ) (flrn υ))
  have hsub_supp : ∀ (n : ℕ) (w : EuclideanSpace ℝ ι),
      (multinomial (n + 1) (ωOf w)).support ⊆ KantorovichSym.finsetSym (n + 1) υ.supp :=
    fun n w φ hφ ↦ KantorovichSym.mem_finsetSym_iff.2
      (((mem_supp_multinomial_iff (ωOf w) φ).1 hφ).trans (hω_supp w))
  have hF_sum : ∀ (n : ℕ) (w : EuclideanSpace ℝ ι),
      F n w = ∑ φ ∈ KantorovichSym.finsetSym (n + 1) υ.supp,
        (multinomial (n + 1) (ωOf w)).toFun φ * dist (flrn φ) (flrn υ) := fun n w ↦
    (multinomial (n + 1) (ωOf w)).integral_eq_sum_of_support_subset (hsub_supp n w) _
  have hterm_int : ∀ (n : ℕ) (φ : KantorovichSym (n + 1) X),
      Integrable (fun w ↦ (multinomial (n + 1) (ωOf w)).toFun φ * dist (flrn φ) (flrn υ)) μ :=
    fun n φ ↦
      ((polya_eq_integral_dirichlet_of_embedding υ e he ωOf hω_supp hω_apply φ).1).mul_const _
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦ by
    have hsum_int : Integrable (fun w ↦ ∑ φ ∈ KantorovichSym.finsetSym (n + 1) υ.supp,
        (multinomial (n + 1) (ωOf w)).toFun φ * dist (flrn φ) (flrn υ)) μ :=
      integrable_finset_sum_real _ fun φ _ ↦ hterm_int n φ
    simpa only [← hF_sum n] using hsum_int.aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ w : EuclideanSpace ℝ ι, ‖F n w‖ ≤ D := fun n w ↦ by
    have hnn : 0 ≤ F n w := (multinomial (n + 1) (ωOf w)).integral_nonneg fun _ _ ↦ dist_nonneg
    have hle : F n w ≤ D := by
      calc F n w ≤ (multinomial (n + 1) (ωOf w)).integral (fun _ ↦ D) :=
            (multinomial (n + 1) (ωOf w)).integral_mono_of_mem_support fun φ hφ ↦
              hdist_le_D (flrn φ)
                ((supp_flrn φ).trans_subset
                  (((mem_supp_multinomial_iff (ωOf w) φ).1 hφ).trans (hω_supp w)))
        _ = D := (multinomial (n + 1) (ωOf w)).integral_const D
    rw [Real.norm_of_nonneg hnn]
    exact hle
  have hF_tendsto : ∀ w : EuclideanSpace ℝ ι,
      Filter.Tendsto (fun n ↦ F n w) Filter.atTop (nhds (dist (ωOf w) (flrn υ))) :=
    fun w ↦ largeDrawCor_succ (ωOf w) (flrn υ)
  have hf_meas : AEStronglyMeasurable (fun w ↦ dist (ωOf w) (flrn υ)) μ :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop hF_meas
      (Filter.Eventually.of_forall hF_tendsto)
  have hf_int : Integrable (fun w ↦ dist (ωOf w) (flrn υ)) μ :=
    (integrable_const D).mono' hf_meas
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg dist_nonneg]
        exact hdist_le_D (ωOf w) (hω_supp w))
  have hF_int_eq : ∀ n : ℕ,
      ∫ w, F n w ∂μ = (polya (n + 1) υ).integral (fun φ ↦ dist (flrn φ) (flrn υ)) := fun n ↦ by
    simp_rw [hF_sum n]
    rw [bochner_integral_finset_sum _ fun φ _ ↦ hterm_int n φ,
      FiniteProbMeasure.integral_eq_sum_support, supp_polya]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [integral_mul_const,
      (polya_eq_integral_dirichlet_of_embedding υ e he ωOf hω_supp hω_apply φ).2]
  have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ D) hF_meas
    (integrable_const D) (fun n ↦ Filter.Eventually.of_forall (hF_bound n))
    (Filter.Eventually.of_forall hF_tendsto)
  simp_rw [hF_int_eq] at hdct
  exact ⟨hf_int, hdct⟩

private lemma expect_polya_dist_congr {L m₁ m₂ : ℕ} [NeZero L]
    (hm : m₁ = m₂) [NeZero m₁] [NeZero m₂] {X : Type*} [MetricSpace X]
    (υ : KantorovichSym L X) :
    (polya m₁ υ).integral (fun φ ↦ dist (flrn φ) (flrn υ)) =
      (polya m₂ υ).integral (fun φ ↦ dist (flrn φ) (flrn υ)) := by
  subst hm; rfl

private lemma tendsto_pnat_pred_atTop :
    Filter.Tendsto (fun K : ℕ+ ↦ (K : ℕ) - 1) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.2 fun b ↦
    ⟨⟨b + 1, Nat.succ_pos b⟩,
      fun _ hK ↦ Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self b) hK)⟩

/-- Integrability of `w ↦ (multinomial K (probOfUrnSimplex υ w)).toFun φ` with respect to
`dirichletUrnMeasure υ`. -/
theorem integrable_multinomial_dirichletUrnMeasure (K : ℕ) {L : ℕ} [NeZero L] {X : Type*}
    (υ : KantorovichSym L X) (φ : KantorovichSym K X) :
    Integrable (fun w ↦ (multinomial K (probOfUrnSimplex υ w)).toFun φ) (dirichletUrnMeasure υ) :=
  (polya_eq_integral_dirichlet_of_embedding υ (Function.Embedding.subtype _)
    (univ_map_subtype_finset υ.supp) (probOfUrnSimplex υ)
    (supp_probOfUrnSimplex_subset υ)
    (fun _ hw_pos hw_sum i ↦
      probOfUrnSimplex_apply_of_mem υ (fun j ↦ (hw_pos j).le) hw_sum i.2) φ).1

/-- Dirichlet–multinomial mixture representation of `(polya K υ).toFun φ` for any nonempty urn
$\upsilon : \mathrm{KantorovichSym}\,L\,X$ over an arbitrary type $X$. -/
theorem polyaViaMulnomEqn_urn (K : ℕ) {L : ℕ} [NeZero L] {X : Type*}
    (υ : KantorovichSym L X) (φ : KantorovichSym K X) :
    (polya K υ).toFun φ =
      ∫ w, (multinomial K (probOfUrnSimplex υ w)).toFun φ ∂dirichletUrnMeasure υ :=
  (polya_eq_integral_dirichlet_of_embedding υ (Function.Embedding.subtype _)
    (univ_map_subtype_finset υ.supp) (probOfUrnSimplex υ)
    (supp_probOfUrnSimplex_subset υ)
    (fun _ hw_pos hw_sum i ↦
      probOfUrnSimplex_apply_of_mem υ (fun j ↦ (hw_pos j).le) hw_sum i.2) φ).2

/-- Integrability of `w ↦ (multinomial K (probOfSimplex w)).toFun φ` with respect to
`dirichletFullMeasure υ` for a full-support urn $\upsilon$ on a finite set $X$. -/
theorem integrable_multinomial_dirichletFullMeasure (K : ℕ) {L : ℕ} [NeZero L] {X : Type*}
    [Fintype X] {υ : KantorovichSym L X} (hsupp : υ.supp = Finset.univ)
    (φ : KantorovichSym K X) :
    have : Nonempty X := (flrn υ).nonempty
    Integrable (fun w ↦ (multinomial K (probOfSimplex w)).toFun φ) (dirichletFullMeasure υ) := by
  let : Nonempty X := (flrn υ).nonempty
  exact (polya_eq_integral_dirichlet_of_embedding υ (Function.Embedding.refl X)
    (by simp [hsupp]) probOfSimplex
    (fun _ ↦ by rw [hsupp]; exact Finset.subset_univ _)
    (fun _ hw_pos hw_sum x ↦
      probOfSimplex_apply_of_mem_simplex (fun y ↦ (hw_pos y).le) hw_sum x) φ).1

/-- Dirichlet–multinomial mixture representation of `(polya K υ).toFun φ` on `EuclideanSpace ℝ X`
for a finite set $X$ and full-support urn $\upsilon \in \mathcal{M}[L](X)$. -/
theorem polyaViaMulnomEqn (K : ℕ) {L : ℕ} [NeZero L] {X : Type*} [Fintype X]
    {υ : KantorovichSym L X} (hsupp : υ.supp = Finset.univ) (φ : KantorovichSym K X) :
    have : Nonempty X := (flrn υ).nonempty
    (polya K υ).toFun φ =
      ∫ w, (multinomial K (probOfSimplex w)).toFun φ ∂dirichletFullMeasure υ := by
  let : Nonempty X := (flrn υ).nonempty
  exact (polya_eq_integral_dirichlet_of_embedding υ (Function.Embedding.refl X)
    (by simp [hsupp]) probOfSimplex
    (fun _ ↦ by rw [hsupp]; exact Finset.subset_univ _)
    (fun _ hw_pos hw_sum x ↦
      probOfSimplex_apply_of_mem_simplex (fun y ↦ (hw_pos y).le) hw_sum x) φ).2

/-- Integrability of `w ↦ dist (probOfUrnSimplex υ w) (flrn υ)` with respect to
`dirichletUrnMeasure υ`. -/
theorem integrable_dist_probOfUrnSimplex {L : ℕ} [NeZero L] {X : Type*} [MetricSpace X]
    (υ : KantorovichSym L X) :
    Integrable (fun w ↦ dist (probOfUrnSimplex υ w) (flrn υ)) (dirichletUrnMeasure υ) :=
  (largePolya_of_embedding υ (Function.Embedding.subtype _)
    (univ_map_subtype_finset υ.supp) (probOfUrnSimplex υ)
    (supp_probOfUrnSimplex_subset υ)
    (fun _ hw_pos hw_sum i ↦
      probOfUrnSimplex_apply_of_mem υ (fun j ↦ (hw_pos j).le) hw_sum i.2)).1

/-- Shifted natural-number ($K + 1$, $K \to \infty$) convergence of expected empirical Pólya
Kantorovich distance to its Dirichlet integral. -/
theorem largePolyaDrawProp_succ {L : ℕ} [NeZero L] {X : Type*} [MetricSpace X]
    (υ : KantorovichSym L X) :
    Filter.Tendsto
      (fun K : ℕ ↦ (polya (K + 1) υ).integral (fun φ ↦ dist (flrn φ) (flrn υ)))
      Filter.atTop
      (nhds (∫ w, dist (probOfUrnSimplex υ w) (flrn υ) ∂dirichletUrnMeasure υ)) :=
  (largePolya_of_embedding υ (Function.Embedding.subtype _)
    (univ_map_subtype_finset υ.supp) (probOfUrnSimplex υ)
    (supp_probOfUrnSimplex_subset υ)
    (fun _ hw_pos hw_sum i ↦
      probOfUrnSimplex_apply_of_mem υ (fun j ↦ (hw_pos j).le) hw_sum i.2)).2

/-- For any nonempty urn $\upsilon \in \mathcal{M}[L](X)$ on a metric space $X$, $\lim_{K \to
\infty} \mathbb{E}_{\mathrm{polya}[K](\upsilon)}[d(\mathrm{flrn}(-), \mathrm{flrn}(\upsilon))] =
\int_\omega d(\omega, \mathrm{flrn}(\upsilon))\,d\mathrm{Dirichlet}(\upsilon)(\omega)$. -/
theorem largePolyaDrawProp {L : ℕ} [NeZero L] {X : Type*} [MetricSpace X]
    (υ : KantorovichSym L X) :
    Filter.Tendsto
      (fun K : ℕ+ ↦ (polya (K : ℕ) υ).integral (fun φ ↦ dist (flrn φ) (flrn υ)))
      Filter.atTop
      (nhds (∫ w, dist (probOfUrnSimplex υ w) (flrn υ) ∂dirichletUrnMeasure υ)) :=
  ((largePolyaDrawProp_succ υ).comp tendsto_pnat_pred_atTop).congr fun K ↦
    @expect_polya_dist_congr L ((K : ℕ) - 1 + 1) (K : ℕ) _ (Nat.sub_add_cancel K.2)
      inferInstance ⟨K.ne_zero⟩ X _ υ

/-- Integrability of `w ↦ dist (probOfSimplex w) (flrn υ)` with respect to
`dirichletFullMeasure υ` for a full-support urn $\upsilon$ on a finite metric space $X$. -/
theorem integrable_dist_probOfSimplex {L : ℕ} [NeZero L] {X : Type*} [MetricSpace X]
    [Fintype X] {υ : KantorovichSym L X} (hsupp : υ.supp = Finset.univ) :
    have : Nonempty X := (flrn υ).nonempty
    Integrable (fun w ↦ dist (probOfSimplex w) (flrn υ)) (dirichletFullMeasure υ) := by
  let : Nonempty X := (flrn υ).nonempty
  exact (largePolya_of_embedding υ (Function.Embedding.refl X)
    (by simp [hsupp]) probOfSimplex
    (fun _ ↦ by rw [hsupp]; exact Finset.subset_univ _)
    (fun _ hw_pos hw_sum x ↦
      probOfSimplex_apply_of_mem_simplex (fun y ↦ (hw_pos y).le) hw_sum x)).1

/-- Shifted natural-number ($K + 1$, $K \to \infty$) large-Pólya-draw limit on `EuclideanSpace ℝ X`
for a full-support urn. -/
theorem largePolyaDrawProp_full_succ {L : ℕ} [NeZero L] {X : Type*} [MetricSpace X]
    [Fintype X] {υ : KantorovichSym L X} (hsupp : υ.supp = Finset.univ) :
    have : Nonempty X := (flrn υ).nonempty
    Filter.Tendsto
      (fun K : ℕ ↦ (polya (K + 1) υ).integral (fun φ ↦ dist (flrn φ) (flrn υ)))
      Filter.atTop
      (nhds (∫ w, dist (probOfSimplex w) (flrn υ) ∂dirichletFullMeasure υ)) := by
  let : Nonempty X := (flrn υ).nonempty
  exact (largePolya_of_embedding υ (Function.Embedding.refl X)
    (by simp [hsupp]) probOfSimplex
    (fun _ ↦ by rw [hsupp]; exact Finset.subset_univ _)
    (fun _ hw_pos hw_sum x ↦
      probOfSimplex_apply_of_mem_simplex (fun y ↦ (hw_pos y).le) hw_sum x)).2

/-- Full-support `EuclideanSpace ℝ X` form of the large-Pólya-draw Kantorovich limit for a finite
metric space $X$ and urn $\upsilon \in \mathcal{M}[L](X)$ with $\mathrm{supp}(\upsilon) = X$. -/
theorem largePolyaDrawProp_full {L : ℕ} [NeZero L] {X : Type*} [MetricSpace X]
    [Fintype X] {υ : KantorovichSym L X} (hsupp : υ.supp = Finset.univ) :
    have : Nonempty X := (flrn υ).nonempty
    Filter.Tendsto
      (fun K : ℕ+ ↦ (polya (K : ℕ) υ).integral (fun φ ↦ dist (flrn φ) (flrn υ)))
      Filter.atTop
      (nhds (∫ w, dist (probOfSimplex w) (flrn υ) ∂dirichletFullMeasure υ)) := by
  let : Nonempty X := (flrn υ).nonempty
  exact ((largePolyaDrawProp_full_succ hsupp).comp tendsto_pnat_pred_atTop).congr fun K ↦
    @expect_polya_dist_congr L ((K : ℕ) - 1 + 1) (K : ℕ) _ (Nat.sub_add_cancel K.2)
      inferInstance ⟨K.ne_zero⟩ X _ υ

end

end Papers.arxiv_2405_18182
