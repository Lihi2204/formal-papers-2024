module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rose, "Gaussian upper heat kernel
   bounds and Faber-Krahn inequalities on graphs", arXiv:2410.11715,
   https://arxiv.org/abs/2410.11715v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11715.Defs

/-!
# Faber-Krahn Inequalities, Local Regularity, and Volume Doubling

This module proves that relative Faber-Krahn inequalities on large intrinsic balls of a locally
finite weighted graph imply the local regularity property `(L)` and both large-scale and
full-scale volume doubling `(V)` with degree-dependent correction factors that decay to `1` at
large radii, together with the constant-constant specializations to the normalizing vertex
measure (`arXiv:2410.11715v1`, Section 2), under standard Lean axioms.

## Main declarations

- **Local regularity from Faber-Krahn**: `Papers.arxiv_2410_11715.localRegConst`,
  `Papers.arxiv_2410_11715.localRegularity_single_of_faberKrahn`,
  `Papers.arxiv_2410_11715.localRegularity_of_faberKrahn`,
  `Papers.arxiv_2410_11715.localRegularity_of_faberKrahn_fn`,
  `Papers.arxiv_2410_11715.localRegularity_normalizing_of_faberKrahn`.
- **Intrinsic distance-cutoff estimates**:
  `Papers.arxiv_2410_11715.setSup_pointwiseGradSq_intrinsicCutoff_le`,
  `Papers.arxiv_2410_11715.sq_setSup_sqrt_pointwiseGradSq_intrinsicCutoff_le`,
  `Papers.arxiv_2410_11715.intrinsicCutoff_spec`.
- **Large-scale volume doubling**: `Papers.arxiv_2410_11715.asympDoublingConst`,
  `Papers.arxiv_2410_11715.volumeDoubling_single_of_faberKrahn`,
  `Papers.arxiv_2410_11715.volumeDoubling_of_faberKrahn`,
  `Papers.arxiv_2410_11715.volumeDoubling_of_faberKrahn_fn`.
- **Full-scale volume doubling**: `Papers.arxiv_2410_11715.fullDoublingConst`,
  `Papers.arxiv_2410_11715.volumeDoublingUpTo_of_volumeDoubling_localRegularity`,
  `Papers.arxiv_2410_11715.volumeDoublingUpTo_of_faberKrahn`,
  `Papers.arxiv_2410_11715.volumeDoublingUpTo_normalizing_of_faberKrahn`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.11715v1`), Section 2
(`main.tex:592–820`):
- Lemma 2.1 (`\label{lem:localreg}`, `main.tex:604–616`).
- Corollary 2.2 (`\label{cor:localregnormalized}`, `main.tex:620–627`).
- Proposition 2.3 (`\label{prop:cutoff}`, `main.tex:631–639`).
- Theorem 2.4 (`\label{thm:asympdoubling}`, `main.tex:653–780`).
- Lemma 2.5 (`\label{lem:fulldoubling}`, `main.tex:784–806`).
- Theorem 2.6 (`\label{thm:fulldoubling}`, `main.tex:807–811`).
- Corollary 2.7 (`\label{cor:asympdoublingnormalized}`, `main.tex:814–819`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_11715

open WeightedGraph

/-! ### Local Regularity from Relative Faber-Krahn Inequalities -/

section LocalRegularity

variable {X : Type*}

/-- Explicit prefactor $(4 / a)^{n / 2}$ in the local regularity bound derived from a relative
Faber-Krahn inequality with constant $a$ and dimension $n$. -/
noncomputable def localRegConst (a n : ℝ) : ℝ := (4 / a) ^ (n / 2)

lemma localRegConst_def (a n : ℝ) : localRegConst a n = (4 / a) ^ (n / 2) := rfl

/-- Strict positivity of `localRegConst a n` whenever $a > 0$. -/
theorem localRegConst_pos {a : ℝ} (ha : 0 < a) (n : ℝ) : 0 < localRegConst a n :=
  Real.rpow_pos_of_pos (div_pos (by norm_num) ha) (n / 2)

/-- Single-scale local regularity from a relative Faber-Krahn inequality at radius $R > 0$: if
$FK(R, R, a, n)$ holds at $o \in X$ with $a, n > 0$, then $L(R, R, (4 / a)^{n / 2} \nu, n)$ holds
at $o$. -/
theorem localRegularity_single_of_faberKrahn_pos {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) {a n R : ℝ} (ha : 0 < a) (hn : 0 < n)
    (hRpos : 0 < R) (hFK : FaberKrahn b m ρ R R (fun _ _ ↦ a) (fun _ _ ↦ n) {o}) :
    LocalRegularity m ρ R R (fun z _ ↦ (4 / a) ^ (n / 2) * nuTerm b m z n) (fun _ _ ↦ n) {o} := by
  intro x hx r hr
  rcases Set.mem_singleton_iff.mp hx with rfl
  have hrR : r = R := le_antisymm hr.2 hr.1
  subst hrR
  have hsub : ({x} : Set X) ⊆ intrinsicBall ρ x r :=
    Set.singleton_subset_iff.mpr (self_mem_intrinsicBall hG.isPseudometric x hRpos.le)
  have hfk := hFK x (Set.mem_singleton x) r ⟨le_rfl, le_rfl⟩ {x} (Set.singleton_nonempty x) hsub
  rw [subsetMeasure_singleton, dirichletEigenvalue_singleton hG.hb hG.hm,
    ← normWeightedDegree_apply] at hfk
  set Q := subsetMeasure m (intrinsicBall ρ x r) / m x
  set D := max 1 (normWeightedDegree b m x)
  have hQ : 0 < Q := div_pos (subsetMeasure_intrinsicBall_pos hG x hRpos.le) (hG.hm x)
  have hD_pos : 0 < D := zero_lt_one.trans_le (le_max_left 1 _)
  have hdeg_le : normWeightedDegree b m x ≤ 4 * D := by
    linarith [le_max_right 1 (normWeightedDegree b m x)]
  have hmul : (a / r ^ 2) * Q ^ (2 / n) ≤ 4 * D := hfk.trans hdeg_le
  have har : 0 < a / r ^ 2 := div_pos ha (sq_pos_of_pos hRpos)
  have hpow_le : Q ^ (2 / n) ≤ (4 / a) * D * r ^ 2 :=
    ((le_div_iff₀' har).mpr hmul).trans_eq (by field_simp [ha.ne', hRpos.ne'])
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hQ.le _) hpow_le (by positivity : 0 ≤ n / 2)
  have hlhs : (Q ^ (2 / n)) ^ (n / 2) = Q := by
    rw [← Real.rpow_mul hQ.le, show (2 / n) * (n / 2) = 1 by field_simp [hn.ne'], Real.rpow_one]
  have hrhs : ((4 / a) * D * r ^ 2) ^ (n / 2) = (4 / a) ^ (n / 2) * nuTerm b m x n * r ^ n := by
    have h4a : 0 ≤ 4 / a := div_nonneg (by norm_num) ha.le
    rw [Real.mul_rpow (mul_nonneg h4a hD_pos.le) (sq_nonneg r), Real.mul_rpow h4a hD_pos.le,
      ← nuTerm_def, ← Real.rpow_natCast r 2, ← Real.rpow_mul hRpos.le]
    push_cast; rw [show 2 * (n / 2) = n by ring]
  rwa [hlhs, hrhs] at hrpow

/-- Single-scale local regularity from a relative Faber-Krahn inequality on a nontrivial graph:
if $R \ge S$ and $FK(R, R, a, n)$ holds at $o \in X$ with $a, n > 0$, then
$L(R, R, (4 / a)^{n / 2} \nu, n)$ holds at $o$. -/
theorem localRegularity_single_of_faberKrahn [Nontrivial X] {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {a n R : ℝ} (ha : 0 < a)
    (hn : 0 < n) (hR : jumpSize b ρ ≤ R)
    (hFK : FaberKrahn b m ρ R R (fun _ _ ↦ a) (fun _ _ ↦ n) {o}) :
    LocalRegularity m ρ R R (fun z _ ↦ (4 / a) ^ (n / 2) * nuTerm b m z n) (fun _ _ ↦ n) {o} :=
  localRegularity_single_of_faberKrahn_pos hG o ha hn
    ((jumpSize_pos_of_nontrivial hG).trans_le hR) hFK

/-- Existential form of single-scale local regularity from $FK(R, R, a, n)$ on a nontrivial
graph. -/
theorem exists_localRegularity_single_of_faberKrahn [Nontrivial X] {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {a n R : ℝ} (ha : 0 < a)
    (hn : 0 < n) (hR : jumpSize b ρ ≤ R)
    (hFK : FaberKrahn b m ρ R R (fun _ _ ↦ a) (fun _ _ ↦ n) {o}) :
    ∃ C > 0, LocalRegularity m ρ R R (fun z _ ↦ C * nuTerm b m z n) (fun _ _ ↦ n) {o} :=
  ⟨localRegConst a n, localRegConst_pos ha n,
    localRegularity_single_of_faberKrahn hG o ha hn hR hFK⟩

/-- Variable-parameter local regularity from $FK(R_1, R_2, a, n)$ at $o \in X$ for $R_1 > 0$. -/
theorem localRegularity_of_faberKrahn_pos {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) {R₁ R₂ : ℝ} (hR₁pos : 0 < R₁) {a n : X → ℝ → ℝ}
    (ha : ∀ r ∈ Set.Icc R₁ R₂, 0 < a o r) (hn : ∀ r ∈ Set.Icc R₁ R₂, 0 < n o r)
    (hFK : FaberKrahn b m ρ R₁ R₂ a n {o}) :
    LocalRegularity m ρ R₁ R₂ (fun z r ↦ (4 / a o r) ^ (n o r / 2) * nuTerm b m z (n z r)) n
      {o} := by
  intro x hx r hr
  rcases Set.mem_singleton_iff.mp hx with rfl
  have hFK_r : FaberKrahn b m ρ r r (fun _ _ ↦ a x r) (fun _ _ ↦ n x r) {x} := by
    intro y hy s hs U hU hUsub
    rcases Set.mem_singleton_iff.mp hy with rfl
    obtain rfl := le_antisymm hs.2 hs.1
    exact hFK y (Set.mem_singleton y) s hr U hU hUsub
  exact localRegularity_single_of_faberKrahn_pos hG x (ha r hr) (hn r hr)
    (hR₁pos.trans_le hr.1) hFK_r x (Set.mem_singleton x) r ⟨le_rfl, le_rfl⟩

/-- Variable-parameter local regularity from $FK(R_1, R_2, a, n)$ on a nontrivial graph with
$R_1 \ge S$. -/
theorem localRegularity_of_faberKrahn [Nontrivial X] {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) {R₁ R₂ : ℝ} (hR₁ : jumpSize b ρ ≤ R₁)
    {a n : X → ℝ → ℝ} (ha : ∀ r ∈ Set.Icc R₁ R₂, 0 < a o r)
    (hn : ∀ r ∈ Set.Icc R₁ R₂, 0 < n o r) (hFK : FaberKrahn b m ρ R₁ R₂ a n {o}) :
    LocalRegularity m ρ R₁ R₂ (fun z r ↦ (4 / a o r) ^ (n o r / 2) * nuTerm b m z (n z r)) n
      {o} :=
  localRegularity_of_faberKrahn_pos hG o ((jumpSize_pos_of_nontrivial hG).trans_le hR₁) ha hn hFK

/-- Existential variable-parameter local regularity from $FK(R_1, R_2, a, n)$ on a nontrivial
graph with $R_1 \ge S$. -/
theorem exists_localRegularity_of_faberKrahn [Nontrivial X] {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {R₁ R₂ : ℝ}
    (hR₁ : jumpSize b ρ ≤ R₁) {a n : X → ℝ → ℝ} (ha : ∀ r ∈ Set.Icc R₁ R₂, 0 < a o r)
    (hn : ∀ r ∈ Set.Icc R₁ R₂, 0 < n o r) (hFK : FaberKrahn b m ρ R₁ R₂ a n {o}) :
    ∃ C : ℝ → ℝ, (∀ r ∈ Set.Icc R₁ R₂, 0 < C r) ∧
      LocalRegularity m ρ R₁ R₂ (fun z r ↦ C r * nuTerm b m z (n z r)) n {o} :=
  ⟨fun r ↦ localRegConst (a o r) (n o r), fun r hr ↦ localRegConst_pos (ha r hr) (n o r),
    localRegularity_of_faberKrahn hG o hR₁ ha hn hFK⟩

/-- Scale-only function version (`a, n : ℝ → ℝ`) of local regularity from $FK(R_1, R_2, a, n)$ on
a nontrivial graph with $R_1 \ge S$. -/
theorem localRegularity_of_faberKrahn_fn [Nontrivial X] {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {R₁ R₂ : ℝ}
    (hR₁ : jumpSize b ρ ≤ R₁) {a n : ℝ → ℝ} (ha : ∀ r ∈ Set.Icc R₁ R₂, 0 < a r)
    (hn : ∀ r ∈ Set.Icc R₁ R₂, 0 < n r)
    (hFK : FaberKrahn b m ρ R₁ R₂ (fun _ r ↦ a r) (fun _ r ↦ n r) {o}) :
    LocalRegularity m ρ R₁ R₂ (fun z r ↦ (4 / a r) ^ (n r / 2) * nuTerm b m z (n r))
      (fun _ r ↦ n r) {o} :=
  localRegularity_of_faberKrahn hG o hR₁ ha hn hFK

/-- Existential scale-only function version (`a, n : ℝ → ℝ`) of local regularity from
$FK(R_1, R_2, a, n)$ on a nontrivial graph with $R_1 \ge S$. -/
theorem exists_localRegularity_of_faberKrahn_fn [Nontrivial X] {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {R₁ R₂ : ℝ}
    (hR₁ : jumpSize b ρ ≤ R₁) {a n : ℝ → ℝ} (ha : ∀ r ∈ Set.Icc R₁ R₂, 0 < a r)
    (hn : ∀ r ∈ Set.Icc R₁ R₂, 0 < n r)
    (hFK : FaberKrahn b m ρ R₁ R₂ (fun _ r ↦ a r) (fun _ r ↦ n r) {o}) :
    ∃ C : ℝ → ℝ, (∀ r ∈ Set.Icc R₁ R₂, 0 < C r) ∧
      LocalRegularity m ρ R₁ R₂ (fun z r ↦ C r * nuTerm b m z (n r)) (fun _ r ↦ n r) {o} :=
  exists_localRegularity_of_faberKrahn hG o hR₁ ha hn hFK

/-- Local regularity for the normalizing measure $m = \mathrm{weightedDegree}(b)$ and
combinatorial walk metric: if $1 \le R_1$ and $FK(R_1, R_2, a, n)$ holds at $o \in X$ with
constants $a, n > 0$, then $L(R_1, R_2, (4 / a)^{n / 2}, n)$ holds at $o$. -/
theorem localRegularity_normalizing_of_faberKrahn [Nontrivial X] {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (o : X) {a n R₁ R₂ : ℝ} (ha : 0 < a) (hn : 0 < n)
    (hR₁ : 1 ≤ R₁)
    (hFK : FaberKrahn b (weightedDegree b) (combinatorialDist b hb) R₁ R₂ (fun _ _ ↦ a)
      (fun _ _ ↦ n) {o}) :
    LocalRegularity (weightedDegree b) (combinatorialDist b hb) R₁ R₂
      (fun _ _ ↦ (4 / a) ^ (n / 2)) (fun _ _ ↦ n) {o} := by
  have hG := isIntrinsicPathMetric_normalizing hb hfin hconn
  have hS : jumpSize b (combinatorialDist b hb) ≤ R₁ := by
    rwa [jumpSize_combinatorialDist_eq_one hb hconn]
  have hLR := localRegularity_of_faberKrahn hG o hS (fun _ _ ↦ ha) (fun _ _ ↦ hn) hFK
  simpa [nuTerm_weightedDegree] using hLR

/-- Existential form of local regularity for the normalizing measure
$m = \mathrm{weightedDegree}(b)$ from $FK(R_1, R_2, a, n)$ with constant parameters $a, n > 0$ and
$1 \le R_1$. -/
theorem exists_localRegularity_normalizing_of_faberKrahn [Nontrivial X] {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (o : X) {a n R₁ R₂ : ℝ} (ha : 0 < a) (hn : 0 < n)
    (hR₁ : 1 ≤ R₁)
    (hFK : FaberKrahn b (weightedDegree b) (combinatorialDist b hb) R₁ R₂ (fun _ _ ↦ a)
      (fun _ _ ↦ n) {o}) :
    ∃ C > 0, LocalRegularity (weightedDegree b) (combinatorialDist b hb) R₁ R₂ (fun _ _ ↦ C)
      (fun _ _ ↦ n) {o} :=
  ⟨localRegConst a n, localRegConst_pos ha n,
    localRegularity_normalizing_of_faberKrahn hb hfin hconn o ha hn hR₁ hFK⟩

end LocalRegularity

/-! ### Intrinsic Distance-Cutoff Function Estimates -/

section CutoffProperties

variable {X : Type*}

/-- Uniform $\ell^\infty$ bound $\sup_{x \in X} |\nabla \phi_{A, R}|^2(x) \le 1 / R^2$ for the
intrinsic distance-cutoff function associated to a nonempty subset $A \subseteq X$ and scale
$R > 0$. -/
theorem setSup_pointwiseGradSq_intrinsicCutoff_le {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : IsVertexMeasure m) {ρ : X → X → ℝ} (hρ : IsIntrinsicPseudometric b m ρ)
    {A : Set X} (hA : A.Nonempty) {R : ℝ} (hR : 0 < R) :
    setSup (pointwiseGradSq b m (intrinsicCutoff ρ A R)) Set.univ ≤ 1 / R ^ 2 := by
  have ⟨x₀, _⟩ := hA
  rw [setSup_def]
  refine csSup_le ⟨|pointwiseGradSq b m (intrinsicCutoff ρ A R) x₀|, x₀, trivial, rfl⟩ ?_
  rintro _ ⟨x, _, rfl⟩
  dsimp only
  rw [abs_of_nonneg (pointwiseGradSq_nonneg hb hm.nonneg _ x)]
  exact pointwiseGradSq_intrinsicCutoff_le hb hm hρ hA hR x

/-- Squared $\ell^\infty$ gradient norm bound $\||\nabla \phi_{A, R}|\|_\infty^2 \le 1 / R^2$ for
the intrinsic distance-cutoff function associated to a nonempty subset $A \subseteq X$ and scale
$R > 0$. -/
theorem sq_setSup_sqrt_pointwiseGradSq_intrinsicCutoff_le {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : IsVertexMeasure m) {ρ : X → X → ℝ} (hρ : IsIntrinsicPseudometric b m ρ)
    {A : Set X} (hA : A.Nonempty) {R : ℝ} (hR : 0 < R) :
    (setSup (fun x ↦ Real.sqrt (pointwiseGradSq b m (intrinsicCutoff ρ A R) x)) Set.univ) ^ 2 ≤
      1 / R ^ 2 := by
  have ⟨x₀, _⟩ := hA
  have hsup :
      setSup (fun x ↦ Real.sqrt (pointwiseGradSq b m (intrinsicCutoff ρ A R) x)) Set.univ ≤
        1 / R := by
    rw [setSup_def]
    refine csSup_le
      ⟨|Real.sqrt (pointwiseGradSq b m (intrinsicCutoff ρ A R) x₀)|, x₀, trivial, rfl⟩ ?_
    rintro _ ⟨x, _, rfl⟩
    dsimp only
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (Real.sqrt_le_sqrt (pointwiseGradSq_intrinsicCutoff_le hb hm hρ hA hR x)).trans_eq ?_
    rw [one_div, Real.sqrt_inv, Real.sqrt_sq hR.le, ← one_div]
  exact (pow_le_pow_left₀ (setSup_nonneg _ _) hsup 2).trans_eq (by ring)

/-- Complete cutoff package for $\phi_{A, R} = \mathrm{intrinsicCutoff}\,\rho\,A\,R$: sandwich
bounds $\mathbf{1}_A \le \phi_{A, R} \le \mathbf{1}_{B_A(R)}$ together with pointwise and uniform
squared-gradient bounds $\le 1 / R^2$. -/
theorem intrinsicCutoff_spec {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : IsVertexMeasure m) {ρ : X → X → ℝ} (hρ : IsIntrinsicPseudometric b m ρ) {A : Set X}
    (hA : A.Nonempty) {R : ℝ} (hR : 0 < R) :
    (∀ x, Set.indicator A (1 : X → ℝ) x ≤ intrinsicCutoff ρ A R x) ∧
      (∀ x, intrinsicCutoff ρ A R x ≤
        Set.indicator (intrinsicNeighborhood ρ A R) (1 : X → ℝ) x) ∧
      (∀ x, pointwiseGradSq b m (intrinsicCutoff ρ A R) x ≤ 1 / R ^ 2) ∧
      setSup (pointwiseGradSq b m (intrinsicCutoff ρ A R)) Set.univ ≤ 1 / R ^ 2 ∧
      (setSup (fun x ↦ Real.sqrt (pointwiseGradSq b m (intrinsicCutoff ρ A R) x)) Set.univ) ^ 2 ≤
        1 / R ^ 2 :=
  ⟨indicator_le_intrinsicCutoff hρ.isPseudometric A R,
    intrinsicCutoff_le_indicator_intrinsicNeighborhood hρ.isPseudometric A hR,
    pointwiseGradSq_intrinsicCutoff_le hb hm hρ hA hR,
    setSup_pointwiseGradSq_intrinsicCutoff_le hb hm hρ hA hR,
    sq_setSup_sqrt_pointwiseGradSq_intrinsicCutoff_le hb hm hρ hA hR⟩

end CutoffProperties

/-! ### Large-Scale Volume Doubling from Relative Faber-Krahn Inequalities -/

section AsymptoticDoubling

variable {X : Type*}

/-- Explicit prefactor $(1 \vee S)^{n + 2} (2 / a)^{n^2 + 7 n + 4}$ in the large-scale volume
doubling estimate derived from $FK(R, R, a, n)$. -/
noncomputable def asympDoublingConst (S a n : ℝ) : ℝ :=
  (max 1 S) ^ (n + 2) * (2 / a) ^ (n ^ 2 + 7 * n + 4)

lemma asympDoublingConst_def (S a n : ℝ) :
    asympDoublingConst S a n = (max 1 S) ^ (n + 2) * (2 / a) ^ (n ^ 2 + 7 * n + 4) := rfl

/-- Strict positivity of `asympDoublingConst S a n` whenever $a > 0$. -/
theorem asympDoublingConst_pos {a : ℝ} (ha : 0 < a) (S n : ℝ) :
    0 < asympDoublingConst S a n :=
  mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left 1 S)) _)
    (Real.rpow_pos_of_pos (div_pos two_pos ha) _)

/-- Lower bound $1 \le \mathrm{asympDoublingConst}\,S\,a\,n$ for $a \in (0, 1]$ and $n > 0$. -/
theorem one_le_asympDoublingConst (S : ℝ) {a n : ℝ} (ha : a ∈ Set.Ioc 0 1) (hn : 0 < n) :
    1 ≤ asympDoublingConst S a n := by
  rw [asympDoublingConst_def]
  have h2a : 1 ≤ 2 / a := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) ha.1 ha.2
    linarith
  exact one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (le_max_left 1 S) (by linarith))
    (Real.one_le_rpow h2a (by nlinarith))

private lemma dirichletEigenvalue_intrinsicBall_le {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) {s : ℝ} (hSpos : 0 < jumpSize b ρ)
    (hsS : 4 * jumpSize b ρ ≤ s) :
    dirichletEigenvalue b m (intrinsicBall ρ o s) ≤
      (8 / s ^ 2) *
        (subsetMeasure m (intrinsicBall ρ o s) /
          subsetMeasure m (intrinsicBall ρ o (s / 2))) := by
  set S := jumpSize b ρ
  have hs_pos : 0 < s := by linarith
  let A : Set X := intrinsicBall ρ o (s / 2)
  have hA : A.Nonempty := ⟨o, self_mem_intrinsicBall hG.isPseudometric o (by linarith)⟩
  let W : ℝ := s / 2 - S
  have hW_ge : s / 4 ≤ W := by dsimp only [W]; linarith
  have hW_pos : 0 < W := lt_of_lt_of_le (by linarith) hW_ge
  let η : X → ℝ := intrinsicCutoff ρ A W
  have hsupp_sub : {x : X | η x ≠ 0} ⊆ intrinsicBall ρ o (s - S) := by
    intro x hx
    have hxN := mem_intrinsicNeighborhood_of_intrinsicCutoff_ne_zero hW_pos hx
    rw [mem_intrinsicNeighborhood, infDistToSet_def] at hxN
    have hlow : ρ o x - s / 2 ≤ sInf (ρ x '' A) := by
      refine le_csInf (hA.image (ρ x)) ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_intrinsicBall] at hy
      linarith [hG.isPseudometric.triangle o y x, hG.isPseudometric.symm y x]
    rw [mem_intrinsicBall]
    linarith [show W = s / 2 - S from rfl]
  let φ : X →₀ ℝ := Finsupp.ofSupportFinite η ((hG.hballs o (s - S)).subset hsupp_sub)
  have hφ_apply : ∀ x : X, φ x = η x := fun x ↦ rfl
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have ho : φ o = 0 := by simp [h0]
    have ho1 : η o = 1 := intrinsicCutoff_eq_one_of_mem hG.isPseudometric W
      (self_mem_intrinsicBall hG.isPseudometric o (by linarith))
    linarith [hφ_apply o]
  have hφ_supp_sS : φ.support ⊆ ballFinset hG o (s - S) := fun x hx ↦
    (mem_ballFinset hG).mpr (hsupp_sub (by simpa [Finsupp.mem_support_iff, hφ_apply] using hx))
  have hφ_supp_s : (φ.support : Set X) ⊆ intrinsicBall ρ o s := fun x hx ↦
    intrinsicBall_mono (by linarith : s - S ≤ s)
      (hsupp_sub (by simpa [Finsupp.mem_support_iff, hφ_apply] using hx))
  have hpair_zero : ∀ x y : X, (x ∉ ballFinset hG o s ∨ y ∉ ballFinset hG o s) →
      b x y * (η x - η y) ^ 2 = 0 := by
    intro x y hout
    by_cases h0 : b x y * (η x - η y) ^ 2 = 0
    · exact h0
    · exfalso
      have hb_pos : 0 < b x y :=
        lt_of_le_of_ne (hG.hb.nonneg x y) (left_ne_zero_of_mul h0).symm
      have hxy : ρ x y ≤ S := le_jumpSize_of_pos_weight hG.hjump hb_pos
      have hη_ne : η x ≠ 0 ∨ η y ≠ 0 := by
        by_contra hboth; push Not at hboth; exact h0 (by simp [hboth.1, hboth.2])
      have hmem : ρ o x ≤ s ∧ ρ o y ≤ s := by
        rcases hη_ne with hηx | hηy
        · have hx1 : ρ o x ≤ s - S := hsupp_sub hηx
          exact ⟨by linarith, by linarith [hG.isPseudometric.triangle o x y]⟩
        · have hy1 : ρ o y ≤ s - S := hsupp_sub hηy
          exact ⟨by linarith [hG.isPseudometric.triangle o y x, hG.isPseudometric.symm y x],
            by linarith⟩
      rcases hout with hx_out | hy_out
      · exact hx_out ((mem_ballFinset hG).mpr hmem.1)
      · exact hy_out ((mem_ballFinset hG).mpr hmem.2)
  have hform_eq : schrodingerForm b 0 φ =
      (1 / 2) * ∑ x ∈ ballFinset hG o s, m x * pointwiseGradSq b m η x := by
    rw [schrodingerForm_zero_pot_eq]
    congr 1
    have htsum : (∑' p : X × X, b p.1 p.2 * (φ p.1 - φ p.2) ^ 2) =
        ∑ p ∈ ballFinset hG o s ×ˢ ballFinset hG o s, b p.1 p.2 * (η p.1 - η p.2) ^ 2 := by
      simp_rw [hφ_apply]
      refine tsum_eq_sum fun p hp ↦ hpair_zero p.1 p.2 ?_
      rwa [Finset.mem_product, not_and_or] at hp
    rw [htsum, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hrow : (∑ y ∈ ballFinset hG o s, b x y * (η x - η y) ^ 2) =
        ∑' y : X, b x y * (η x - η y) ^ 2 :=
      (tsum_eq_sum fun y hy ↦ hpair_zero x y (Or.inr hy)).symm
    rw [hrow, pointwiseGradSq_apply, mul_inv_cancel_left₀ (hG.hm.ne_zero x)]
  have hform_le :
      schrodingerForm b 0 φ ≤ (8 / s ^ 2) * subsetMeasure m (intrinsicBall ρ o s) := by
    have hW_inv : 1 / W ^ 2 ≤ 16 / s ^ 2 := by
      have hsq : (s / 4) ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (by linarith) hW_ge 2
      exact (one_div_le_one_div_of_le (sq_pos_of_pos (by linarith)) hsq).trans_eq (by ring)
    rw [hform_eq]
    calc (1 / 2) * ∑ x ∈ ballFinset hG o s, m x * pointwiseGradSq b m η x
        ≤ (1 / 2) * ∑ x ∈ ballFinset hG o s, m x * (16 / s ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_left
            ((pointwiseGradSq_intrinsicCutoff_le hG.hb hG.hm hG.hintr hA hW_pos x).trans hW_inv)
            (hG.hm.nonneg x)
      _ = (8 / s ^ 2) * subsetMeasure m (intrinsicBall ρ o s) := by
          rw [← Finset.sum_mul, ← subsetMeasure_intrinsicBall_eq_sum hG o s]
          ring
  have hnorm_ge : subsetMeasure m (intrinsicBall ρ o (s / 2)) ≤ weightedNormSq m φ := by
    rw [weightedNormSq_eq_sum_of_support_subset hφ_supp_sS,
      subsetMeasure_intrinsicBall_eq_sum hG o (s / 2)]
    have hsub_fin : ballFinset hG o (s / 2) ⊆ ballFinset hG o (s - S) :=
      ballFinset_mono hG o (by linarith)
    calc ∑ y ∈ ballFinset hG o (s / 2), m y
        = ∑ y ∈ ballFinset hG o (s / 2), m y * (φ y) ^ 2 := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hη1 : η y = 1 :=
            intrinsicCutoff_eq_one_of_mem hG.isPseudometric W ((mem_ballFinset hG).mp hy)
          rw [hφ_apply, hη1, one_pow, mul_one]
      _ ≤ ∑ y ∈ ballFinset hG o (s - S), m y * (φ y) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_fin
            fun y _ _ ↦ mul_nonneg (hG.hm.nonneg y) (sq_nonneg _)
  have hm_half_pos : 0 < subsetMeasure m (intrinsicBall ρ o (s / 2)) :=
    subsetMeasure_intrinsicBall_pos hG o (by linarith)
  calc dirichletEigenvalue b m (intrinsicBall ρ o s)
      ≤ schrodingerForm b 0 φ / weightedNormSq m φ :=
        dirichletEigenvalue_le_div hG.hb hG.hm hφ_ne hφ_supp_s
    _ ≤ ((8 / s ^ 2) * subsetMeasure m (intrinsicBall ρ o s)) /
          subsetMeasure m (intrinsicBall ρ o (s / 2)) :=
        div_le_div₀
          (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg s))
            (subsetMeasure_nonneg hG.hm.nonneg _))
          hform_le hm_half_pos hnorm_ge
    _ = (8 / s ^ 2) *
          (subsetMeasure m (intrinsicBall ρ o s) /
            subsetMeasure m (intrinsicBall ρ o (s / 2))) := mul_div_assoc _ _ _

private lemma faberKrahn_dyadic_step {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) {a n R s : ℝ} (ha : 0 < a) (hn : 0 < n)
    (hSpos : 0 < jumpSize b ρ) (hsS : 4 * jumpSize b ρ ≤ s) (hsR : s ≤ R)
    (hFK : FaberKrahn b m ρ R R (fun _ _ ↦ a) (fun _ _ ↦ n) {o}) :
    (a / 8) ^ (n / (n + 2)) * (s / R) ^ (2 * (n / (n + 2))) *
      (subsetMeasure m (intrinsicBall ρ o R)) ^ ((2 / n) * (n / (n + 2))) *
      (subsetMeasure m (intrinsicBall ρ o (s / 2))) ^ (n / (n + 2)) ≤
      subsetMeasure m (intrinsicBall ρ o s) := by
  set q := n / (n + 2)
  have hs_pos : 0 < s := by linarith
  have hR_pos : 0 < R := hs_pos.trans_le hsR
  have hq_pos : 0 < q := div_pos hn (by linarith)
  set mR := subsetMeasure m (intrinsicBall ρ o R)
  set ms := subsetMeasure m (intrinsicBall ρ o s)
  set ms2 := subsetMeasure m (intrinsicBall ρ o (s / 2))
  have hmR : 0 < mR := subsetMeasure_intrinsicBall_pos hG o hR_pos.le
  have hms : 0 < ms := subsetMeasure_intrinsicBall_pos hG o hs_pos.le
  have hms2 : 0 < ms2 := subsetMeasure_intrinsicBall_pos hG o (by linarith)
  have hfk := hFK o (Set.mem_singleton o) R ⟨le_rfl, le_rfl⟩ (intrinsicBall ρ o s)
    ⟨o, self_mem_intrinsicBall hG.isPseudometric o hs_pos.le⟩ (intrinsicBall_mono hsR)
  have hcomb : (a / R ^ 2) * (mR / ms) ^ (2 / n) ≤ (8 / s ^ 2) * (ms / ms2) :=
    hfk.trans (dirichletEigenvalue_intrinsicBall_le hG o hSpos hsS)
  have hstep1 : (a / 8) * (s / R) ^ 2 * mR ^ (2 / n) * ms2 ≤ ms ^ (1 + 2 / n) := by
    have hmul1 : (s ^ 2 / 8) * ms2 * ((a / R ^ 2) * (mR / ms) ^ (2 / n)) ≤ ms :=
      (mul_le_mul_of_nonneg_left hcomb (by positivity)).trans_eq
        (by field_simp [hs_pos.ne', hms2.ne'])
    have hmul2 := mul_le_mul_of_nonneg_right hmul1 (Real.rpow_nonneg hms.le (2 / n))
    have hlhs2 : (s ^ 2 / 8) * ms2 * ((a / R ^ 2) * (mR / ms) ^ (2 / n)) * ms ^ (2 / n) =
        (a / 8) * (s / R) ^ 2 * mR ^ (2 / n) * ms2 := by
      rw [Real.div_rpow hmR.le hms.le]
      have hne : ms ^ (2 / n) ≠ 0 := (Real.rpow_pos_of_pos hms _).ne'
      field_simp [hne, hR_pos.ne']
    have hrhs2 : ms * ms ^ (2 / n) = ms ^ (1 + 2 / n) := by
      rw [Real.rpow_add hms 1 (2 / n), Real.rpow_one]
    rwa [hlhs2, hrhs2] at hmul2
  have ha8 : 0 < a / 8 := by linarith
  have hsR_div : 0 < s / R := div_pos hs_pos hR_pos
  have hrpow := Real.rpow_le_rpow (by positivity) hstep1 hq_pos.le
  have hrhs_eq : (ms ^ (1 + 2 / n)) ^ q = ms := by
    rw [← Real.rpow_mul hms.le,
      show (1 + 2 / n) * q = 1 by dsimp only [q]; field_simp [hn.ne'], Real.rpow_one]
  have hlhs_eq : ((a / 8) * (s / R) ^ 2 * mR ^ (2 / n) * ms2) ^ q =
      (a / 8) ^ q * (s / R) ^ (2 * q) * mR ^ ((2 / n) * q) * ms2 ^ q := by
    rw [Real.mul_rpow (by positivity) hms2.le, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow ha8.le (sq_nonneg _), ← Real.rpow_natCast (s / R) 2,
      ← Real.rpow_mul hsR_div.le, ← Real.rpow_mul hmR.le]
    push_cast; rfl
  rwa [hlhs_eq, hrhs_eq] at hrpow

private lemma sum_geom_Icc (q : ℝ) (k : ℕ) :
    (1 - q) * (∑ i ∈ Finset.Icc 1 k, q ^ i) = q * (1 - q ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k) (fun i ↦ q ^ i), mul_add, ih]; ring

private lemma sum_arith_geom_Icc_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    (∑ i ∈ Finset.Icc 1 k, ((i : ℝ) - 1) * q ^ i) ≤ (q / (1 - q)) ^ 2 := by
  have hid : ∀ m : ℕ, (1 - q) ^ 2 * (∑ i ∈ Finset.Icc 1 m, ((i : ℝ) - 1) * q ^ i) =
      q ^ 2 - (m : ℝ) * q ^ (m + 1) + ((m : ℝ) - 1) * q ^ (m + 2) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m) (fun i ↦ ((i : ℝ) - 1) * q ^ i),
        mul_add, ih]
      push_cast; ring
  rw [div_pow, le_div_iff₀' (sq_pos_of_pos (sub_pos.mpr hq1)), hid k]
  cases k with
  | zero => simp [sq_nonneg q]
  | succ m =>
    push_cast
    have hfac : q ^ 2 - ((m : ℝ) + 1) * q ^ (m + 1 + 1) + ((m : ℝ) + 1 - 1) * q ^ (m + 1 + 2) =
        q ^ 2 - ((m : ℝ) + 1 - (m : ℝ) * q) * q ^ (m + 2) := by ring
    rw [hfac]
    exact sub_le_self _ (mul_nonneg (by nlinarith) (pow_nonneg hq0 (m + 2)))

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma log_inv_q_ge {n : ℝ} (hn : 0 < n) : 2 / (n + 2) ≤ Real.log ((n + 2) / n) := by
  have hle := Real.log_le_sub_one_of_pos (div_pos hn (by linarith : 0 < n + 2))
  have hsub : n / (n + 2) - 1 = -(2 / (n + 2)) := by field_simp; ring
  have hinv : Real.log ((n + 2) / n) = -Real.log (n / (n + 2)) := by rw [← Real.log_inv, inv_div]
  linarith

private lemma rpow_iter_error_bounds {S n r : ℝ} (hSpos : 0 < S) (hn : 0 < n) (hr : 4 * S ≤ r) :
    let q := n / (n + 2)
    let k₁ := Nat.floor (Real.log (r / (2 * S)) / Real.log 2)
    q ^ k₁ ≤ theta S n r ∧
      r ^ (n * q ^ k₁) ≤ (max 1 S) ^ (n + 2) * (2 : ℝ) ^ (n ^ 2 / 4 + 5 * n / 2) := by
  intro q k₁
  have hr_pos : 0 < r := by linarith
  have hq_pos : 0 < q := div_pos hn (by linarith)
  have hq_lt1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set u := r / (4 * S)
  have hu1 : 1 ≤ u := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  set α := Real.log ((n + 2) / n) / Real.log 2
  have hlog_inv_q : 2 / (n + 2) ≤ Real.log ((n + 2) / n) := log_inv_q_ge hn
  have hα_ge : 2 / (n + 2) ≤ α := by
    have hlog_pos : 0 < Real.log ((n + 2) / n) :=
      lt_of_lt_of_le (div_pos two_pos (by linarith)) hlog_inv_q
    exact hlog_inv_q.trans ((le_div_iff₀ hlog2_pos).mpr
      (mul_le_of_le_one_right hlog_pos.le log_two_le_one))
  have hα_pos : 0 < α := lt_of_lt_of_le (div_pos two_pos (by linarith)) hα_ge
  have hqk_le_u : q ^ k₁ ≤ u ^ (-α) := by
    have hL_eq : Real.log (r / (2 * S)) / Real.log 2 = 1 + Real.log u / Real.log 2 := by
      have hru : r / (2 * S) = 2 * u := by dsimp only [u]; field_simp [hSpos.ne']; norm_num
      rw [hru, Real.log_mul two_ne_zero hu_pos.ne', add_div, div_self hlog2_pos.ne']
    have hk_gt : Real.log u / Real.log 2 < (k₁ : ℝ) := by
      have hlt := Nat.lt_floor_add_one (Real.log (r / (2 * S)) / Real.log 2)
      change Real.log (r / (2 * S)) / Real.log 2 < (k₁ : ℝ) + 1 at hlt
      linarith
    have hlogq_eq : Real.log q = -Real.log ((n + 2) / n) := by
      dsimp only [q]; rw [← Real.log_inv, inv_div]
    have hexp_lt : Real.log q * (k₁ : ℝ) < Real.log u * (-α) :=
      (mul_lt_mul_of_neg_left hk_gt (Real.log_neg hq_pos hq_lt1)).trans_eq
        (by rw [hlogq_eq]; dsimp only [α]; ring)
    have hlhs : Real.exp (Real.log q * (k₁ : ℝ)) = q ^ k₁ := by
      rw [← Real.rpow_def_of_pos hq_pos, Real.rpow_natCast]
    have hrhs : Real.exp (Real.log u * (-α)) = u ^ (-α) := (Real.rpow_def_of_pos hu_pos (-α)).symm
    exact hlhs ▸ hrhs ▸ (Real.exp_lt_exp.mpr hexp_lt).le
  have hu_neg_le1 : u ^ (-α) ≤ 1 := by
    rw [Real.rpow_neg hu_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hu1 hα_pos.le)
  refine ⟨?_, ?_⟩
  · rw [theta_def]
    have hu_inv : u ^ (-α) = (4 * S / r) ^ α := by
      have h4Sr : 4 * S / r = u⁻¹ := by dsimp only [u]; field_simp [hSpos.ne', hr_pos.ne']
      rw [h4Sr, Real.inv_rpow hu_pos.le, Real.rpow_neg hu_pos.le]
    have h4Sr_le1 : 4 * S / r ≤ 1 := (div_le_one hr_pos).mpr hr
    have h4Sr_pos : 0 < 4 * S / r := div_pos (by positivity) hr_pos
    have h12_α : 1 / (n + 2) ≤ α :=
      (div_le_div_of_nonneg_right one_le_two (by linarith)).trans hα_ge
    have hexp_le : (4 * S / r) ^ α ≤ (288 * S / r) ^ (1 / (n + 2)) :=
      (Real.rpow_le_rpow_of_exponent_ge h4Sr_pos h4Sr_le1 h12_α).trans
        (Real.rpow_le_rpow h4Sr_pos.le (div_le_div_of_nonneg_right (by linarith) hr_pos.le)
          (div_nonneg zero_le_one (by linarith)))
    have hmin : q ^ k₁ ≤ min 1 ((288 * S / r) ^ (1 / (n + 2))) :=
      le_min (hqk_le_u.trans hu_neg_le1) (hqk_le_u.trans (hu_inv ▸ hexp_le))
    exact hmin.trans (le_mul_of_one_le_left (le_min zero_le_one (by positivity))
      ((one_le_div hn).mpr (by linarith)))
  · have hr_le_M : r ≤ 4 * max 1 S * u := by
      have hr_eq : r = 4 * S * u := by dsimp only [u]; field_simp [hSpos.ne']
      rw [hr_eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right 1 S) (by norm_num)) hu_pos.le
    have hM_ge1 : 1 ≤ 4 * max 1 S * u := by nlinarith [le_max_left (1 : ℝ) S]
    have hu_self_bound : u ^ (n * u ^ (-α)) ≤ (2 : ℝ) ^ (n ^ 2 / 4 + n / 2) := by
      set v := u ^ α
      have hv_pos : 0 < v := Real.rpow_pos_of_pos hu_pos α
      have hlogv_le : Real.log v / v ≤ 1 / Real.exp 1 := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hv_pos (Real.exp_pos 1))
        rw [Real.log_div hv_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
        have h2 : Real.log v * Real.exp 1 ≤ v :=
          (le_div_iff₀ (Real.exp_pos 1)).mp (by linarith)
        exact (div_le_div_iff₀ hv_pos (Real.exp_pos 1)).mpr (by linarith)
      have hlog_lhs : Real.log u * (n * u ^ (-α)) = (n / α) * (Real.log v / v) := by
        have hlogv : Real.log v = α * Real.log u := by
          dsimp only [v]; rw [Real.log_rpow hu_pos, mul_comm]
        have huv : u ^ (-α) = v⁻¹ := by dsimp only [v]; rw [Real.rpow_neg hu_pos.le]
        rw [huv, hlogv]; field_simp [hα_pos.ne', hv_pos.ne']
      have hprod_le : Real.log u * (n * u ^ (-α)) ≤ Real.log 2 * (n ^ 2 / 4 + n / 2) := by
        rw [hlog_lhs]
        refine (mul_le_mul_of_nonneg_left hlogv_le (div_nonneg hn.le hα_pos.le)).trans ?_
        have hden : 4 ≤ Real.exp 1 * Real.log ((n + 2) / n) * (n + 2) := by
          have hmul1 : 2 * (2 / (n + 2)) ≤ Real.exp 1 * Real.log ((n + 2) / n) :=
            mul_le_mul two_le_exp_one hlog_inv_q (by positivity) (Real.exp_pos 1).le
          have hmul2 := mul_le_mul_of_nonneg_right hmul1 (by linarith : 0 ≤ n + 2)
          have h4 : 2 * (2 / (n + 2)) * (n + 2) = 4 := by field_simp; norm_num
          linarith
        dsimp only [α]
        have hlog_ne : Real.log ((n + 2) / n) ≠ 0 :=
          (lt_of_lt_of_le (div_pos two_pos (by linarith)) hlog_inv_q).ne'
        have hrew : (n / (Real.log ((n + 2) / n) / Real.log 2)) * (1 / Real.exp 1) =
            Real.log 2 * (n * (n + 2) / (Real.exp 1 * Real.log ((n + 2) / n) * (n + 2))) := by
          field_simp [hlog_ne, hlog2_pos.ne', (Real.exp_pos 1).ne']
        rw [hrew]
        exact mul_le_mul_of_nonneg_left
          ((div_le_div_of_nonneg_left (by positivity) (by norm_num) hden).trans_eq (by ring))
          hlog2_pos.le
      rw [Real.rpow_def_of_pos hu_pos, Real.rpow_def_of_pos two_pos]
      exact Real.exp_le_exp.mpr hprod_le
    have hnu_le_n : n * u ^ (-α) ≤ n := mul_le_of_le_one_right hn.le hu_neg_le1
    calc r ^ (n * q ^ k₁)
        ≤ (4 * max 1 S * u) ^ (n * q ^ k₁) :=
          Real.rpow_le_rpow hr_pos.le hr_le_M (mul_nonneg hn.le (pow_nonneg hq_pos.le _))
      _ ≤ (4 * max 1 S * u) ^ (n * u ^ (-α)) :=
          Real.rpow_le_rpow_of_exponent_le hM_ge1 (mul_le_mul_of_nonneg_left hqk_le_u hn.le)
      _ = (4 : ℝ) ^ (n * u ^ (-α)) * (max 1 S) ^ (n * u ^ (-α)) * u ^ (n * u ^ (-α)) := by
          rw [Real.mul_rpow (by positivity) hu_pos.le,
            Real.mul_rpow (by norm_num) (zero_lt_one.trans_le (le_max_left 1 S)).le]
      _ ≤ (4 : ℝ) ^ n * (max 1 S) ^ (n + 2) * (2 : ℝ) ^ (n ^ 2 / 4 + n / 2) :=
          mul_le_mul
            (mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hnu_le_n)
              (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 S) (by linarith))
              (by positivity) (by positivity))
            hu_self_bound (by positivity) (by positivity)
      _ = (max 1 S) ^ (n + 2) * (2 : ℝ) ^ (n ^ 2 / 4 + 5 * n / 2) := by
          have h4_eq : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
              ← Real.rpow_mul zero_le_two]
            push_cast; rfl
          rw [h4_eq, mul_comm ((2 : ℝ) ^ (2 * n)), mul_assoc, ← Real.rpow_add two_pos]
          congr 2; ring

/-- Single-scale volume doubling from $FK(R, R, a, n)$ for positive radii $0 < r \le R$. -/
theorem volumeDoubling_single_of_faberKrahn_pos {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) {a n r R : ℝ} (hn : 0 < n) (ha : a ∈ Set.Ioc 0 1)
    (hrpos : 0 < r) (hrR : r ≤ R)
    (hFK : FaberKrahn b m ρ R R (fun _ _ ↦ a) (fun _ _ ↦ n) {o}) :
    subsetMeasure m (intrinsicBall ρ o R) / subsetMeasure m (intrinsicBall ρ o r) ≤
      asympDoublingConst (jumpSize b ρ) a n *
        phiLarge b m (jumpSize b ρ) (fun _ _ ↦ n) o r R * (R / r) ^ n := by
  set S := jumpSize b ρ
  have hRpos : 0 < R := hrpos.trans_le hrR
  rcases eq_or_lt_of_le (jumpSize_nonneg b ρ) with hS0 | hSpos
  · have hsub_all : ∀ x : X, x = o := by
      intro x
      obtain ⟨p⟩ := hG.hpath.1 o x
      induction p with
      | nil => rfl
      | @cons u v w hadj _ ih =>
        have huv : ρ u v ≤ 0 := hS0 ▸ le_jumpSize_of_pos_weight hG.hjump hadj
        exact False.elim (hadj.ne ((ρ_eq_zero_iff hG).mp
          (le_antisymm huv (hG.isPseudometric.nonneg u v))))
    have hball_eq : ∀ s : ℝ, 0 ≤ s → intrinsicBall ρ o s = {o} := fun s hs ↦ by
      ext x
      simp only [mem_intrinsicBall, Set.mem_singleton_iff]
      exact ⟨fun _ ↦ hsub_all x, fun hxo ↦ hxo ▸ (hG.isPseudometric.self o).trans_le hs⟩
    rw [hball_eq R hRpos.le, hball_eq r hrpos.le, div_self (by rw [subsetMeasure_singleton]; exact
      (hG.hm o).ne')]
    have hC1 : 1 ≤ asympDoublingConst S a n := one_le_asympDoublingConst S ha hn
    have hphi1 : 1 ≤ phiLarge b m S (fun _ _ ↦ n) o r R :=
      one_le_phiLarge (jumpSize_nonneg b ρ) hn hrpos.le
    have hRr1 : 1 ≤ (R / r) ^ n := Real.one_le_rpow ((one_le_div hrpos).mpr hrR) hn.le
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC1 hphi1) hRr1
  · have ha_pos : 0 < a := ha.1
    have ha8_pos : 0 < a / 8 := by linarith
    have h2a_pos : 0 < 2 / a := div_pos two_pos ha_pos
    have h4a_pos : 0 < 4 / a := div_pos (by norm_num) ha_pos
    have hm_o_pos : 0 < m o := hG.hm o
    have hnu_pos : 0 < nuTerm b m o n := nuTerm_pos b m o n
    have hrR_pos : 0 < r / R := div_pos hrpos hRpos
    have hRr_pos : 0 < R / r := div_pos hRpos hrpos
    have hLR := localRegularity_single_of_faberKrahn_pos hG o ha_pos hn hRpos hFK
      o (Set.mem_singleton o) R ⟨le_rfl, le_rfl⟩
    have hm_o_le : ∀ s : ℝ, 0 ≤ s → m o ≤ subsetMeasure m (intrinsicBall ρ o s) := fun s hs ↦ by
      rw [← subsetMeasure_singleton m o]
      exact subsetMeasure_mono_of_finite hG.hm.nonneg (hG.hballs o s)
        (Set.singleton_subset_iff.mpr (self_mem_intrinsicBall hG.isPseudometric o hs))
    have h4a_le : 4 / a ≤ (2 / a) ^ 2 :=
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ha_pos)
        (by nlinarith [ha.1, ha.2] : a ^ 2 ≤ a)).trans_eq (by ring)
    have h4a_rpow : (4 / a) ^ (n / 2) ≤ (2 / a) ^ n := by
      calc (4 / a) ^ (n / 2)
          ≤ ((2 / a) ^ 2) ^ (n / 2) := Real.rpow_le_rpow h4a_pos.le h4a_le (by positivity)
        _ = (2 / a) ^ n := by
            rw [← Real.rpow_natCast (2 / a) 2, ← Real.rpow_mul h2a_pos.le]
            push_cast; rw [show 2 * (n / 2) = n by ring]
    have h2a_ge1 : 1 ≤ 2 / a := by
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) ha_pos ha.2]
    by_cases hr4S : r < 4 * S
    · have htheta_ge1 : 1 ≤ theta S n r := by
        rw [theta_def]
        have h288 : 1 ≤ (288 * S / r) ^ (1 / (n + 2)) :=
          Real.one_le_rpow ((one_le_div hrpos).mpr (by linarith))
            (div_nonneg zero_le_one (by linarith))
        rw [min_eq_left h288, mul_one]
        exact (one_le_div hn).mpr (by linarith)
      have hnu_le_phi : nuTerm b m o n ≤ phiLarge b m S (fun _ _ ↦ n) o r R := by
        rw [phiLarge_def]
        simpa using Real.rpow_le_rpow_of_exponent_le (one_le_nuTerm o hn.le) htheta_ge1
      have hrn_le : r ^ n ≤ (2 : ℝ) ^ (2 * n) * (max 1 S) ^ (n + 2) := by
        calc r ^ n
            ≤ (4 * max 1 S) ^ n :=
              Real.rpow_le_rpow hrpos.le (by linarith [le_max_right (1 : ℝ) S]) hn.le
          _ = (4 : ℝ) ^ n * (max 1 S) ^ n :=
              Real.mul_rpow (by norm_num) (zero_lt_one.trans_le (le_max_left 1 S)).le
          _ ≤ (2 : ℝ) ^ (2 * n) * (max 1 S) ^ (n + 2) := by
              have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
                rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
                  ← Real.rpow_mul zero_le_two]
                push_cast; rfl
              rw [h4]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (le_max_left 1 S) (by linarith)) (by positivity)
      have hC_bound : (4 / a) ^ (n / 2) * ((2 : ℝ) ^ (2 * n) * (max 1 S) ^ (n + 2)) ≤
          asympDoublingConst S a n := by
        rw [asympDoublingConst_def]
        have h2_le_2a : (2 : ℝ) ^ (2 * n) ≤ (2 / a) ^ (2 * n) :=
          Real.rpow_le_rpow zero_le_two
            (by simpa using div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) ha_pos ha.2)
            (by positivity)
        have hprod : (4 / a) ^ (n / 2) * (2 : ℝ) ^ (2 * n) ≤ (2 / a) ^ (n ^ 2 + 7 * n + 4) :=
          (mul_le_mul h4a_rpow h2_le_2a (by positivity) (by positivity)).trans
            (by
              rw [← Real.rpow_add h2a_pos, show n + 2 * n = 3 * n by ring]
              exact Real.rpow_le_rpow_of_exponent_le h2a_ge1 (by nlinarith))
        calc (4 / a) ^ (n / 2) * ((2 : ℝ) ^ (2 * n) * (max 1 S) ^ (n + 2))
            = (max 1 S) ^ (n + 2) * ((4 / a) ^ (n / 2) * (2 : ℝ) ^ (2 * n)) := by ring
          _ ≤ (max 1 S) ^ (n + 2) * (2 / a) ^ (n ^ 2 + 7 * n + 4) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
      calc subsetMeasure m (intrinsicBall ρ o R) / subsetMeasure m (intrinsicBall ρ o r)
          ≤ subsetMeasure m (intrinsicBall ρ o R) / m o :=
            div_le_div_of_nonneg_left (subsetMeasure_nonneg hG.hm.nonneg _) hm_o_pos
              (hm_o_le r hrpos.le)
        _ ≤ (4 / a) ^ (n / 2) * nuTerm b m o n * R ^ n := hLR
        _ = ((4 / a) ^ (n / 2) * r ^ n) * nuTerm b m o n * (R / r) ^ n := by
            rw [Real.div_rpow hRpos.le hrpos.le]
            have hrn_ne : r ^ n ≠ 0 := (Real.rpow_pos_of_pos hrpos n).ne'
            field_simp [hrn_ne]
        _ ≤ asympDoublingConst S a n * phiLarge b m S (fun _ _ ↦ n) o r R * (R / r) ^ n := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul ((mul_le_mul_of_nonneg_left hrn_le (by positivity)).trans hC_bound)
              hnu_le_phi hnu_pos.le (asympDoublingConst_pos ha_pos S n).le
    · push Not at hr4S
      set q := n / (n + 2)
      have hq_pos : 0 < q := div_pos hn (by linarith)
      have hq_lt1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      let L := Real.log (r / (2 * S)) / Real.log 2
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hL_nonneg : 0 ≤ L := div_nonneg
        (Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))) hlog2_pos.le
      let k₁ : ℕ := Nat.floor L
      set mR := subsetMeasure m (intrinsicBall ρ o R)
      have hmR_pos : 0 < mR := subsetMeasure_intrinsicBall_pos hG o hRpos.le
      have hiter : ∀ k : ℕ, k ≤ k₁ →
          (a / 8) ^ (∑ i ∈ Finset.Icc 1 k, q ^ i) *
            (2 : ℝ) ^ (-2 * ∑ i ∈ Finset.Icc 1 k, ((i : ℝ) - 1) * q ^ i) *
            (r / R) ^ (2 * ∑ i ∈ Finset.Icc 1 k, q ^ i) *
            mR ^ ((2 / n) * ∑ i ∈ Finset.Icc 1 k, q ^ i) *
            (subsetMeasure m (intrinsicBall ρ o (r / (2 : ℝ) ^ k))) ^ (q ^ k) ≤
            subsetMeasure m (intrinsicBall ρ o r) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have ih' := ih (Nat.le_of_succ_le hk)
          set sk := r / (2 : ℝ) ^ k
          have hsk_4S : 4 * S ≤ sk := by
            have hkL : ((k + 1 : ℕ) : ℝ) ≤ L :=
              (Nat.cast_le.mpr hk).trans (Nat.floor_le hL_nonneg)
            have hmul_log : Real.log 2 * ((k + 1 : ℕ) : ℝ) ≤ Real.log (r / (2 * S)) := by
              linarith [(le_div_iff₀ hlog2_pos).mp hkL]
            have hexp_le := Real.exp_le_exp.mpr hmul_log
            rw [← Real.rpow_def_of_pos two_pos, Real.rpow_natCast,
              Real.exp_log (div_pos hrpos (by positivity))] at hexp_le
            dsimp only [sk]
            rw [le_div_iff₀ (pow_pos two_pos k)]
            linarith [(le_div_iff₀ (by positivity : 0 < 2 * S)).mp hexp_le,
              show 4 * S * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1) * (2 * S) by ring]
          have hsk_R : sk ≤ R :=
            (div_le_self hrpos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans hrR
          have hstep :
              (a / 8) ^ q * (sk / R) ^ (2 * q) * mR ^ ((2 / n) * q) *
                (subsetMeasure m (intrinsicBall ρ o (sk / 2))) ^ q ≤
                subsetMeasure m (intrinsicBall ρ o sk) :=
            faberKrahn_dyadic_step hG o ha_pos hn hSpos hsk_4S hsk_R hFK
          have hsk2 : sk / 2 = r / (2 : ℝ) ^ (k + 1) := by dsimp only [sk]; ring
          have hskR_pow :
              (sk / R) ^ (2 * q) = (2 : ℝ) ^ (-2 * (k : ℝ) * q) * (r / R) ^ (2 * q) := by
            have hskR : sk / R = ((2 : ℝ) ^ k)⁻¹ * (r / R) := by dsimp only [sk]; ring
            rw [hskR, Real.mul_rpow (by positivity) hrR_pos.le, Real.inv_rpow (by positivity),
              ← Real.rpow_natCast 2 k, ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two]
            congr 2; ring
          rw [hsk2, hskR_pow] at hstep
          set mk1 := subsetMeasure m (intrinsicBall ρ o (r / (2 : ℝ) ^ (k + 1)))
          have hmk1_pos : 0 < mk1 := subsetMeasure_intrinsicBall_pos hG o (by positivity)
          have hstep_pow := Real.rpow_le_rpow (by positivity) hstep (pow_nonneg hq_pos.le k)
          set S1 := ∑ i ∈ Finset.Icc 1 k, q ^ i
          set S2 := ∑ i ∈ Finset.Icc 1 k, ((i : ℝ) - 1) * q ^ i
          have hS1_succ : (∑ i ∈ Finset.Icc 1 (k + 1), q ^ i) = S1 + q ^ (k + 1) :=
            Finset.sum_Icc_succ_top (Nat.le_add_left 1 k) (fun i ↦ q ^ i)
          have hS2_succ : (∑ i ∈ Finset.Icc 1 (k + 1), ((i : ℝ) - 1) * q ^ i) =
              S2 + (k : ℝ) * q ^ (k + 1) := by
            rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k) (fun i ↦ ((i : ℝ) - 1) * q ^ i)]
            push_cast; ring
          have hlhs_pow :
              ((a / 8) ^ q * ((2 : ℝ) ^ (-2 * (k : ℝ) * q) * (r / R) ^ (2 * q)) *
                mR ^ ((2 / n) * q) * mk1 ^ q) ^ (q ^ k) =
              (a / 8) ^ (q ^ (k + 1)) * (2 : ℝ) ^ (-2 * (k : ℝ) * q ^ (k + 1)) *
                (r / R) ^ (2 * q ^ (k + 1)) * mR ^ ((2 / n) * q ^ (k + 1)) *
                mk1 ^ (q ^ (k + 1)) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul ha8_pos.le, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_mul hrR_pos.le, ← Real.rpow_mul hmR_pos.le,
              ← Real.rpow_mul hmk1_pos.le]
            rw [show q * q ^ k = q ^ (k + 1) by ring,
              show -2 * (k : ℝ) * q * q ^ k = -2 * (k : ℝ) * q ^ (k + 1) by ring,
              show 2 * q * q ^ k = 2 * q ^ (k + 1) by ring,
              show 2 / n * q * q ^ k = 2 / n * q ^ (k + 1) by ring]
            ring
          rw [hlhs_pow] at hstep_pow
          refine le_trans ?_ ih'
          refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hstep_pow (by positivity))
          rw [hS1_succ, hS2_succ, Real.rpow_add ha8_pos,
            show -2 * (S2 + (k : ℝ) * q ^ (k + 1)) = -2 * S2 + (-2 * (k : ℝ) * q ^ (k + 1))
              by ring,
            Real.rpow_add two_pos,
            show 2 * (S1 + q ^ (k + 1)) = 2 * S1 + 2 * q ^ (k + 1) by ring,
            Real.rpow_add hrR_pos,
            show (2 / n) * (S1 + q ^ (k + 1)) = (2 / n) * S1 + (2 / n) * q ^ (k + 1) by ring,
            Real.rpow_add hmR_pos]
          ring
      have hk1_bound := hiter k₁ le_rfl
      have h1q : 0 < 1 - q := sub_pos.mpr hq_lt1
      have hq_ratio : q / (1 - q) = n / 2 := by dsimp only [q]; field_simp [hn.ne']; ring
      have hsum1 : (∑ i ∈ Finset.Icc 1 k₁, q ^ i) = (n / 2) * (1 - q ^ k₁) := by
        have h := sum_geom_Icc q k₁
        have hdiv : ∑ i ∈ Finset.Icc 1 k₁, q ^ i = (q / (1 - q)) * (1 - q ^ k₁) := by
          field_simp [h1q.ne']; linarith
        rwa [hq_ratio] at hdiv
      have hsum2_le : (∑ i ∈ Finset.Icc 1 k₁, ((i : ℝ) - 1) * q ^ i) ≤ n ^ 2 / 4 :=
        (sum_arith_geom_Icc_le hq_pos.le hq_lt1 k₁).trans_eq (by rw [hq_ratio]; ring)
      have hqk_le1 : q ^ k₁ ≤ 1 := pow_le_one₀ hq_pos.le hq_lt1.le
      have ha8_low : a ^ (n / 2) * (2 : ℝ) ^ (-(3 * n / 2)) ≤
          (a / 8) ^ ((n / 2) * (1 - q ^ k₁)) := by
        have ha8_le1 : a / 8 ≤ 1 := by linarith [ha.2]
        have hexp_le : (n / 2) * (1 - q ^ k₁) ≤ n / 2 :=
          mul_le_of_le_one_right (by positivity) (by linarith [pow_nonneg hq_pos.le k₁])
        have h8_eq : (a / 8) ^ (n / 2) = a ^ (n / 2) * (2 : ℝ) ^ (-(3 * n / 2)) := by
          rw [Real.div_rpow ha_pos.le (by norm_num),
            show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast 2 3,
            ← Real.rpow_mul zero_le_two, div_eq_mul_inv (a ^ (n / 2)),
            ← Real.rpow_neg zero_le_two]
          congr 2; push_cast; ring
        exact h8_eq ▸ Real.rpow_le_rpow_of_exponent_ge ha8_pos ha8_le1 hexp_le
      have h2_low : (2 : ℝ) ^ (-(n ^ 2 / 2)) ≤
          (2 : ℝ) ^ (-2 * ∑ i ∈ Finset.Icc 1 k₁, ((i : ℝ) - 1) * q ^ i) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have hm_bot : (m o) ^ (q ^ k₁) ≤
          (subsetMeasure m (intrinsicBall ρ o (r / (2 : ℝ) ^ k₁))) ^ (q ^ k₁) :=
        Real.rpow_le_rpow hm_o_pos.le (hm_o_le _ (by positivity)) (pow_nonneg hq_pos.le k₁)
      rw [hsum1, show 2 * ((n / 2) * (1 - q ^ k₁)) = n * (1 - q ^ k₁) by ring,
        show (2 / n) * ((n / 2) * (1 - q ^ k₁)) = 1 - q ^ k₁ by field_simp [hn.ne']] at hk1_bound
      set mr := subsetMeasure m (intrinsicBall ρ o r)
      have hmr_pos : 0 < mr := subsetMeasure_intrinsicBall_pos hG o hrpos.le
      have hlow_comb :
          (a ^ (n / 2) * (2 : ℝ) ^ (-(3 * n / 2))) * (2 : ℝ) ^ (-(n ^ 2 / 2)) *
            (r / R) ^ (n * (1 - q ^ k₁)) * mR ^ (1 - q ^ k₁) * (m o) ^ (q ^ k₁) ≤ mr :=
        (mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul ha8_low h2_low (by positivity) (by positivity)) (by positivity))
            (by positivity))
          hm_bot (by positivity) (by positivity)).trans hk1_bound
      have hratio_step :
          mR / mr ≤ (2 : ℝ) ^ (n ^ 2 / 2 + 3 * n / 2) * a ^ (-(n / 2)) *
            (r ^ n * (mR / (m o * R ^ n))) ^ (q ^ k₁) * (R / r) ^ n := by
        set P := r ^ n * (mR / (m o * R ^ n))
        set K := (2 : ℝ) ^ (n ^ 2 / 2 + 3 * n / 2) * a ^ (-(n / 2)) * P ^ (q ^ k₁) * (R / r) ^ n
        have hK_pos : 0 < K := by positivity
        have hlhs_rew :
            (a ^ (n / 2) * (2 : ℝ) ^ (-(3 * n / 2))) * (2 : ℝ) ^ (-(n ^ 2 / 2)) *
              (r / R) ^ (n * (1 - q ^ k₁)) * mR ^ (1 - q ^ k₁) * (m o) ^ (q ^ k₁) = mR / K := by
          refine (eq_div_iff hK_pos.ne').mpr ?_
          have hp1 : (a ^ (n / 2) * (2 : ℝ) ^ (-(3 * n / 2))) * (2 : ℝ) ^ (-(n ^ 2 / 2)) *
              ((2 : ℝ) ^ (n ^ 2 / 2 + 3 * n / 2) * a ^ (-(n / 2))) = 1 := by
            calc (a ^ (n / 2) * (2 : ℝ) ^ (-(3 * n / 2))) * (2 : ℝ) ^ (-(n ^ 2 / 2)) *
                  ((2 : ℝ) ^ (n ^ 2 / 2 + 3 * n / 2) * a ^ (-(n / 2)))
                = (a ^ (n / 2) * a ^ (-(n / 2))) *
                    ((2 : ℝ) ^ (-(3 * n / 2)) * (2 : ℝ) ^ (-(n ^ 2 / 2)) *
                      (2 : ℝ) ^ (n ^ 2 / 2 + 3 * n / 2)) := by ring
              _ = 1 := by
                  rw [← Real.rpow_add ha_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
                    show n / 2 + -(n / 2) = 0 by ring,
                    show -(3 * n / 2) + -(n ^ 2 / 2) + (n ^ 2 / 2 + 3 * n / 2) = 0 by ring,
                    Real.rpow_zero, Real.rpow_zero, mul_one]
          have hp2 : P ^ (q ^ k₁) =
              (r / R) ^ (n * q ^ k₁) * (mR ^ (q ^ k₁) / (m o) ^ (q ^ k₁)) := by
            have hP_eq : P = (r / R) ^ n * (mR / m o) := by
              dsimp only [P]; rw [Real.div_rpow hrpos.le hRpos.le]; ring
            rw [hP_eq, Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hrR_pos.le, Real.div_rpow hmR_pos.le hm_o_pos.le]
          have hp3 : (r / R) ^ (n * (1 - q ^ k₁)) * (R / r) ^ n * (r / R) ^ (n * q ^ k₁) = 1 := by
            have hRr_inv : (R / r) ^ n = (r / R) ^ (-n) := by
              rw [show R / r = (r / R)⁻¹ from (inv_div r R).symm, Real.inv_rpow hrR_pos.le,
                Real.rpow_neg hrR_pos.le]
            rw [hRr_inv, ← Real.rpow_add hrR_pos, ← Real.rpow_add hrR_pos,
              show n * (1 - q ^ k₁) + -n + n * q ^ k₁ = 0 by ring, Real.rpow_zero]
          have hp4 : mR ^ (1 - q ^ k₁) * (m o) ^ (q ^ k₁) *
              (mR ^ (q ^ k₁) / (m o) ^ (q ^ k₁)) = mR := by
            have hmo_ne : (m o) ^ (q ^ k₁) ≠ 0 := (Real.rpow_pos_of_pos hm_o_pos _).ne'
            rw [mul_assoc, mul_div_cancel₀ _ hmo_ne, ← Real.rpow_add hmR_pos,
              show 1 - q ^ k₁ + q ^ k₁ = 1 by ring, Real.rpow_one]
          dsimp only [K]; rw [hp2]
          calc (a ^ (n / 2) * (2 : ℝ) ^ (-(3 * n / 2))) * (2 : ℝ) ^ (-(n ^ 2 / 2)) *
                (r / R) ^ (n * (1 - q ^ k₁)) * mR ^ (1 - q ^ k₁) * (m o) ^ (q ^ k₁) *
                ((2 : ℝ) ^ (n ^ 2 / 2 + 3 * n / 2) * a ^ (-(n / 2)) *
                  ((r / R) ^ (n * q ^ k₁) * (mR ^ (q ^ k₁) / (m o) ^ (q ^ k₁))) * (R / r) ^ n)
              = ((a ^ (n / 2) * (2 : ℝ) ^ (-(3 * n / 2))) * (2 : ℝ) ^ (-(n ^ 2 / 2)) *
                  ((2 : ℝ) ^ (n ^ 2 / 2 + 3 * n / 2) * a ^ (-(n / 2)))) *
                ((r / R) ^ (n * (1 - q ^ k₁)) * (R / r) ^ n * (r / R) ^ (n * q ^ k₁)) *
                (mR ^ (1 - q ^ k₁) * (m o) ^ (q ^ k₁) *
                  (mR ^ (q ^ k₁) / (m o) ^ (q ^ k₁))) := by ring
            _ = mR := by rw [hp1, hp3, hp4]; ring
        rw [hlhs_rew] at hlow_comb
        exact (div_le_iff₀ hmr_pos).mpr
          (((div_le_iff₀ hK_pos).mp hlow_comb).trans_eq (mul_comm mr K))
      have hLR_div : mR / (m o * R ^ n) ≤ (2 / a) ^ n * nuTerm b m o n := by
        have h1 : mR / (m o * R ^ n) ≤ (4 / a) ^ (n / 2) * nuTerm b m o n := by
          rw [div_mul_eq_div_div, div_le_iff₀ (Real.rpow_pos_of_pos hRpos n)]
          exact hLR
        exact h1.trans (mul_le_mul_of_nonneg_right h4a_rpow hnu_pos.le)
      obtain ⟨hqk_theta, hr_err⟩ := rpow_iter_error_bounds hSpos hn hr4S
      have hnu_pow : (nuTerm b m o n) ^ (q ^ k₁) ≤ phiLarge b m S (fun _ _ ↦ n) o r R :=
        Real.rpow_le_rpow_of_exponent_le (one_le_nuTerm o hn.le) hqk_theta
      have hmid_le :
          (r ^ n * (mR / (m o * R ^ n))) ^ (q ^ k₁) ≤
            r ^ (n * q ^ k₁) * (2 / a) ^ (n * q ^ k₁) *
              phiLarge b m S (fun _ _ ↦ n) o r R := by
        calc (r ^ n * (mR / (m o * R ^ n))) ^ (q ^ k₁)
            ≤ (r ^ n * ((2 / a) ^ n * nuTerm b m o n)) ^ (q ^ k₁) :=
              Real.rpow_le_rpow (by positivity)
                (mul_le_mul_of_nonneg_left hLR_div (by positivity)) (pow_nonneg hq_pos.le k₁)
          _ = r ^ (n * q ^ k₁) * (2 / a) ^ (n * q ^ k₁) * (nuTerm b m o n) ^ (q ^ k₁) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) hnu_pos.le,
                ← Real.rpow_mul hrpos.le, ← Real.rpow_mul h2a_pos.le]
              ring
          _ ≤ r ^ (n * q ^ k₁) * (2 / a) ^ (n * q ^ k₁) *
                phiLarge b m S (fun _ _ ↦ n) o r R :=
              mul_le_mul_of_nonneg_left hnu_pow (by positivity)
      have hconst_comb :
          (2 : ℝ) ^ (n ^ 2 / 2 + 3 * n / 2) * a ^ (-(n / 2)) *
            ((max 1 S) ^ (n + 2) * (2 : ℝ) ^ (n ^ 2 / 4 + 5 * n / 2)) *
            (2 / a) ^ (n * q ^ k₁) ≤ asympDoublingConst S a n := by
        rw [asympDoublingConst_def]
        have ha_inv_ge1 : 1 ≤ a⁻¹ := (one_le_inv₀ ha_pos).mpr ha.2
        have ha_le_2a : a ^ (-(n / 2)) ≤ (2 / a) ^ (n / 2) := by
          rw [Real.rpow_neg ha_pos.le, ← Real.inv_rpow ha_pos.le]
          exact Real.rpow_le_rpow (inv_nonneg.mpr ha_pos.le)
            (by rw [div_eq_mul_inv 2 a]; linarith) (by positivity)
        have h2_tot : (2 : ℝ) ^ (n ^ 2 / 2 + 3 * n / 2) * (2 : ℝ) ^ (n ^ 2 / 4 + 5 * n / 2) ≤
            (2 / a) ^ (3 * n ^ 2 / 4 + 4 * n) := by
          rw [← Real.rpow_add two_pos,
            show (n ^ 2 / 2 + 3 * n / 2) + (n ^ 2 / 4 + 5 * n / 2) = 3 * n ^ 2 / 4 + 4 * n
              by ring]
          exact Real.rpow_le_rpow zero_le_two
            (by simpa [div_eq_mul_inv 2 a] using le_mul_of_one_le_right zero_le_two ha_inv_ge1)
            (by positivity)
        have h2a_prod :
            (2 / a) ^ (3 * n ^ 2 / 4 + 4 * n) * (2 / a) ^ (n / 2) * (2 / a) ^ (n * q ^ k₁) ≤
              (2 / a) ^ (n ^ 2 + 7 * n + 4) := by
          rw [← Real.rpow_add h2a_pos, ← Real.rpow_add h2a_pos]
          exact Real.rpow_le_rpow_of_exponent_le h2a_ge1
            (by nlinarith [mul_le_of_le_one_right hn.le hqk_le1])
        calc (2 : ℝ) ^ (n ^ 2 / 2 + 3 * n / 2) * a ^ (-(n / 2)) *
              ((max 1 S) ^ (n + 2) * (2 : ℝ) ^ (n ^ 2 / 4 + 5 * n / 2)) *
              (2 / a) ^ (n * q ^ k₁)
            = (max 1 S) ^ (n + 2) *
                (((2 : ℝ) ^ (n ^ 2 / 2 + 3 * n / 2) * (2 : ℝ) ^ (n ^ 2 / 4 + 5 * n / 2)) *
                  a ^ (-(n / 2)) * (2 / a) ^ (n * q ^ k₁)) := by ring
          _ ≤ (max 1 S) ^ (n + 2) *
                ((2 / a) ^ (3 * n ^ 2 / 4 + 4 * n) * (2 / a) ^ (n / 2) *
                  (2 / a) ^ (n * q ^ k₁)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul h2_tot ha_le_2a (by positivity) (by positivity)) (by positivity))
                (by positivity)
          _ ≤ (max 1 S) ^ (n + 2) * (2 / a) ^ (n ^ 2 + 7 * n + 4) :=
              mul_le_mul_of_nonneg_left h2a_prod (by positivity)
      calc mR / mr
          ≤ (2 : ℝ) ^ (n ^ 2 / 2 + 3 * n / 2) * a ^ (-(n / 2)) *
              (r ^ n * (mR / (m o * R ^ n))) ^ (q ^ k₁) * (R / r) ^ n := hratio_step
        _ ≤ (2 : ℝ) ^ (n ^ 2 / 2 + 3 * n / 2) * a ^ (-(n / 2)) *
              (r ^ (n * q ^ k₁) * (2 / a) ^ (n * q ^ k₁) *
                phiLarge b m S (fun _ _ ↦ n) o r R) * (R / r) ^ n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid_le (by positivity))
              (by positivity)
        _ ≤ asympDoublingConst S a n * phiLarge b m S (fun _ _ ↦ n) o r R * (R / r) ^ n := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (2 : ℝ) ^ (n ^ 2 / 2 + 3 * n / 2) * a ^ (-(n / 2)) *
                  (r ^ (n * q ^ k₁) * (2 / a) ^ (n * q ^ k₁) *
                    phiLarge b m S (fun _ _ ↦ n) o r R)
                = ((2 : ℝ) ^ (n ^ 2 / 2 + 3 * n / 2) * a ^ (-(n / 2)) *
                    r ^ (n * q ^ k₁) * (2 / a) ^ (n * q ^ k₁)) *
                    phiLarge b m S (fun _ _ ↦ n) o r R := by ring
              _ ≤ asympDoublingConst S a n * phiLarge b m S (fun _ _ ↦ n) o r R :=
                  mul_le_mul_of_nonneg_right
                    ((mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hr_err (by positivity)) (by positivity)).trans
                      hconst_comb)
                    (phiLarge_pos b m S (fun _ _ ↦ n) o r R).le

/-- Single-scale large-radius volume doubling from $FK(R, R, a, n)$ on a nontrivial graph: for
$a \in (0, 1]$, $n > 0$, and every $r \in [2 S, R]$, $m(B_o(R)) / m(B_o(r))$ is bounded by
$\mathrm{asympDoublingConst}(S, a, n)\, \Phi_o^n(r)\, (R / r)^n$. -/
theorem volumeDoubling_single_of_faberKrahn [Nontrivial X] {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {a n r R : ℝ} (hn : 0 < n)
    (ha : a ∈ Set.Ioc 0 1) (hr : r ∈ Set.Icc (2 * jumpSize b ρ) R)
    (hFK : FaberKrahn b m ρ R R (fun _ _ ↦ a) (fun _ _ ↦ n) {o}) :
    subsetMeasure m (intrinsicBall ρ o R) / subsetMeasure m (intrinsicBall ρ o r) ≤
      asympDoublingConst (jumpSize b ρ) a n *
        phiLarge b m (jumpSize b ρ) (fun _ _ ↦ n) o r R * (R / r) ^ n :=
  volumeDoubling_single_of_faberKrahn_pos hG o hn ha
    (by linarith [jumpSize_pos_of_nontrivial hG, hr.1]) hr.2 hFK

/-- Existential single-scale large-radius volume doubling from $FK(R, R, a, n)$ on a nontrivial
graph. -/
theorem exists_volumeDoubling_single_of_faberKrahn [Nontrivial X] {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {a n R : ℝ} (hn : 0 < n)
    (ha : a ∈ Set.Ioc 0 1) (hFK : FaberKrahn b m ρ R R (fun _ _ ↦ a) (fun _ _ ↦ n) {o}) :
    ∃ C > 0, ∀ r ∈ Set.Icc (2 * jumpSize b ρ) R,
      subsetMeasure m (intrinsicBall ρ o R) / subsetMeasure m (intrinsicBall ρ o r) ≤
        C * phiLarge b m (jumpSize b ρ) (fun _ _ ↦ n) o r R * (R / r) ^ n :=
  ⟨asympDoublingConst (jumpSize b ρ) a n, asympDoublingConst_pos ha.1 (jumpSize b ρ) n,
    fun _ hr ↦ volumeDoubling_single_of_faberKrahn hG o hn ha hr hFK⟩

/-- Variable-parameter large-scale volume doubling $V(R_1, R_2, C \Phi, n)$ from
$FK(R_1, R_2, a, n)$ at $o \in X$ for $R_1 > 0$. -/
theorem volumeDoubling_of_faberKrahn_pos {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) {R₁ R₂ : ℝ} (hR₁pos : 0 < R₁) {a n : X → ℝ → ℝ}
    (ha : ∀ R ∈ Set.Icc R₁ R₂, a o R ∈ Set.Ioc 0 1) (hn : ∀ R ∈ Set.Icc R₁ R₂, 0 < n o R)
    (hFK : FaberKrahn b m ρ R₁ R₂ a n {o}) :
    VolumeDoubling m ρ R₁ R₂
      (fun z r R ↦ asympDoublingConst (jumpSize b ρ) (a o R) (n o R) *
        phiLarge b m (jumpSize b ρ) n z r R) n {o} := by
  intro x hx r R hR₁r hrR hRR₂
  rcases Set.mem_singleton_iff.mp hx with rfl
  have hRIcc : R ∈ Set.Icc R₁ R₂ := ⟨hR₁r.trans hrR, hRR₂⟩
  have hFK_R : FaberKrahn b m ρ R R (fun _ _ ↦ a x R) (fun _ _ ↦ n x R) {x} := by
    intro y hy s hs U hU hUsub
    rcases Set.mem_singleton_iff.mp hy with rfl
    obtain rfl := le_antisymm hs.2 hs.1
    exact hFK y (Set.mem_singleton y) s hRIcc U hU hUsub
  simpa [phiLarge_def] using volumeDoubling_single_of_faberKrahn_pos hG x (hn R hRIcc)
    (ha R hRIcc) (hR₁pos.trans_le hR₁r) hrR hFK_R

/-- Variable-parameter large-scale volume doubling $V(R_1, R_2, C \Phi, n)$ from
$FK(R_1, R_2, a, n)$ on a nontrivial graph with $R_1 \ge 2 S$. -/
theorem volumeDoubling_of_faberKrahn [Nontrivial X] {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) {R₁ R₂ : ℝ} (hR₁S : 2 * jumpSize b ρ ≤ R₁)
    {a n : X → ℝ → ℝ} (ha : ∀ R ∈ Set.Icc R₁ R₂, a o R ∈ Set.Ioc 0 1)
    (hn : ∀ R ∈ Set.Icc R₁ R₂, 0 < n o R) (hFK : FaberKrahn b m ρ R₁ R₂ a n {o}) :
    VolumeDoubling m ρ R₁ R₂
      (fun z r R ↦ asympDoublingConst (jumpSize b ρ) (a o R) (n o R) *
        phiLarge b m (jumpSize b ρ) n z r R) n {o} :=
  volumeDoubling_of_faberKrahn_pos hG o (by linarith [jumpSize_pos_of_nontrivial hG]) ha hn hFK

/-- Existential variable-parameter large-scale volume doubling $V(R_1, R_2, C \Phi, n)$ from
$FK(R_1, R_2, a, n)$ on a nontrivial graph with $R_1 \ge 2 S$. -/
theorem exists_volumeDoubling_of_faberKrahn [Nontrivial X] {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {R₁ R₂ : ℝ}
    (hR₁S : 2 * jumpSize b ρ ≤ R₁) {a n : X → ℝ → ℝ}
    (ha : ∀ R ∈ Set.Icc R₁ R₂, a o R ∈ Set.Ioc 0 1) (hn : ∀ R ∈ Set.Icc R₁ R₂, 0 < n o R)
    (hFK : FaberKrahn b m ρ R₁ R₂ a n {o}) :
    ∃ C : ℝ → ℝ, (∀ R ∈ Set.Icc R₁ R₂, 0 < C R) ∧
      VolumeDoubling m ρ R₁ R₂ (fun z r R ↦ C R * phiLarge b m (jumpSize b ρ) n z r R) n {o} :=
  ⟨fun R ↦ asympDoublingConst (jumpSize b ρ) (a o R) (n o R),
    fun R hR ↦ asympDoublingConst_pos (ha R hR).1 (jumpSize b ρ) (n o R),
    volumeDoubling_of_faberKrahn hG o hR₁S ha hn hFK⟩

/-- Scale-only function version (`a, n : ℝ → ℝ`) of large-scale volume doubling from
$FK(R_1, R_2, a, n)$ on a nontrivial graph with $R_1 \ge 2 S$. -/
theorem volumeDoubling_of_faberKrahn_fn [Nontrivial X] {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {R₁ R₂ : ℝ}
    (hR₁S : 2 * jumpSize b ρ ≤ R₁) {a n : ℝ → ℝ} (ha : ∀ R ∈ Set.Icc R₁ R₂, a R ∈ Set.Ioc 0 1)
    (hn : ∀ R ∈ Set.Icc R₁ R₂, 0 < n R)
    (hFK : FaberKrahn b m ρ R₁ R₂ (fun _ R ↦ a R) (fun _ R ↦ n R) {o}) :
    VolumeDoubling m ρ R₁ R₂
      (fun z r R ↦ asympDoublingConst (jumpSize b ρ) (a R) (n R) *
        phiLarge b m (jumpSize b ρ) (fun _ s ↦ n s) z r R) (fun _ s ↦ n s) {o} :=
  volumeDoubling_of_faberKrahn hG o hR₁S ha hn hFK

/-- Existential scale-only function version (`a, n : ℝ → ℝ`) of large-scale volume doubling from
$FK(R_1, R_2, a, n)$ on a nontrivial graph with $R_1 \ge 2 S$. -/
theorem exists_volumeDoubling_of_faberKrahn_fn [Nontrivial X] {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {R₁ R₂ : ℝ}
    (hR₁S : 2 * jumpSize b ρ ≤ R₁) {a n : ℝ → ℝ} (ha : ∀ R ∈ Set.Icc R₁ R₂, a R ∈ Set.Ioc 0 1)
    (hn : ∀ R ∈ Set.Icc R₁ R₂, 0 < n R)
    (hFK : FaberKrahn b m ρ R₁ R₂ (fun _ R ↦ a R) (fun _ R ↦ n R) {o}) :
    ∃ C : ℝ → ℝ, (∀ R ∈ Set.Icc R₁ R₂, 0 < C R) ∧
      VolumeDoubling m ρ R₁ R₂
        (fun z r R ↦ C R * phiLarge b m (jumpSize b ρ) (fun _ s ↦ n s) z r R)
        (fun _ s ↦ n s) {o} :=
  exists_volumeDoubling_of_faberKrahn hG o hR₁S ha hn hFK

end AsymptoticDoubling

/-! ### Full-Scale Volume Doubling and Normalizing-Measure Specialization -/

section FullDoubling

variable {X : Type*}

/-- Glued volume-doubling constant combining a large-scale doubling factor $C_1$ and a local
regularity factor $C_2$ across threshold scale $R_1$. -/
noncomputable def fullDoublingConst (R₁ : ℝ) (C₁ C₂ : ℝ → ℝ) (R : ℝ) : ℝ :=
  if R < R₁ then C₂ R₁ else max (C₁ R) (max (C₂ R₁) (C₁ R * C₂ R₁))

lemma fullDoublingConst_def (R₁ : ℝ) (C₁ C₂ : ℝ → ℝ) (R : ℝ) :
    fullDoublingConst R₁ C₁ C₂ R =
      if R < R₁ then C₂ R₁ else max (C₁ R) (max (C₂ R₁) (C₁ R * C₂ R₁)) := rfl

/-- Strict positivity of `fullDoublingConst R₁ C₁ C₂ R` whenever $C_2(R_1) > 0$. -/
theorem fullDoublingConst_pos {R₁ : ℝ} {C₁ C₂ : ℝ → ℝ} (hC₂ : 0 < C₂ R₁) (R : ℝ) :
    0 < fullDoublingConst R₁ C₁ C₂ R := by
  rw [fullDoublingConst_def]; split_ifs
  · exact hC₂
  · exact hC₂.trans_le ((le_max_left _ _).trans (le_max_right _ _))

/-- Gluing large-scale volume doubling $V(R_1, R_2, C_1 \Phi, n)$ and local regularity
$L(R_1, R_2, C_2 \nu, n)$ at $o \in X$ ($0 < R_1 \le R_2$) into full-scale volume doubling
$V(R_2, C' \Phi, n)$ on $(0, R_2]$. -/
theorem volumeDoublingUpTo_of_volumeDoubling_localRegularity_pos {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {R₁ R₂ : ℝ} (hR₁pos : 0 < R₁)
    (hR₁₂ : R₁ ≤ R₂) {n : X → ℝ → ℝ} (hn : ∀ R ∈ Set.Ioc 0 R₂, 0 < n o R) {C₁ C₂ : ℝ → ℝ}
    (hC₁ : ∀ R ∈ Set.Icc R₁ R₂, 0 < C₁ R) (hC₂ : ∀ R ∈ Set.Icc R₁ R₂, 0 < C₂ R)
    (hVD : VolumeDoubling m ρ R₁ R₂
      (fun z r R ↦ C₁ R * phiLarge b m (jumpSize b ρ) n z r R) n {o})
    (hLR : LocalRegularity m ρ R₁ R₂ (fun z r ↦ C₂ r * nuTerm b m z (n z r)) n {o}) :
    VolumeDoublingUpTo m ρ R₂
      (fun z r R ↦ fullDoublingConst R₁ C₁ C₂ R * phiFull b m (jumpSize b ρ) R₁ n z r R) n
      {o} := by
  intro x hx r R hr hrR hRR₂
  rcases Set.mem_singleton_iff.mp hx with rfl
  set S := jumpSize b ρ
  have hS0 : 0 ≤ S := jumpSize_nonneg b ρ
  have hR_pos : 0 < R := hr.trans_le hrR
  have hnR : 0 < n x R := hn R ⟨hR_pos, hRR₂⟩
  have hR₁_Icc : R₁ ∈ Set.Icc R₁ R₂ := ⟨le_rfl, hR₁₂⟩
  have hC₂R₁ : 0 < C₂ R₁ := hC₂ R₁ hR₁_Icc
  have hfc_pos : 0 < fullDoublingConst R₁ C₁ C₂ R := fullDoublingConst_pos hC₂R₁ R
  have hnu_R_pos : 0 < (nuTerm b m x (n x R)) ^ (theta S (n x R) R₁) :=
    Real.rpow_pos_of_pos (nuTerm_pos b m x _) _
  have hnu_R₁_pos : 0 < nuTerm b m x (n x R₁) := nuTerm_pos b m x _
  have hLR_R₁ := hLR x (Set.mem_singleton x) R₁ hR₁_Icc
  dsimp only at hLR_R₁ ⊢
  have hm_x_le : m x ≤ subsetMeasure m (intrinsicBall ρ x r) := by
    rw [← subsetMeasure_singleton m x]
    exact subsetMeasure_mono_of_finite hG.hm.nonneg (hG.hballs x r)
      (Set.singleton_subset_iff.mpr (self_mem_intrinsicBall hG.isPseudometric x hr.le))
  by_cases hr_lt : r < R₁
  · rw [phiFull_of_lt hr_lt]
    set Φ₁ := (nuTerm b m x (n x R)) ^ (theta S (n x R) R₁) * R₁ ^ (n x R₁) *
      nuTerm b m x (n x R₁)
    have hΦ₁_pos : 0 < Φ₁ :=
      mul_pos (mul_pos hnu_R_pos (Real.rpow_pos_of_pos hR₁pos _)) hnu_R₁_pos
    by_cases hRR₁ : R ≤ R₁
    · have hm_R_le : subsetMeasure m (intrinsicBall ρ x R) ≤
          subsetMeasure m (intrinsicBall ρ x R₁) :=
        subsetMeasure_mono_of_finite hG.hm.nonneg (hG.hballs x R₁) (intrinsicBall_mono hRR₁)
      have hC₂_le : C₂ R₁ ≤ fullDoublingConst R₁ C₁ C₂ R := by
        rw [fullDoublingConst_def]; split_ifs
        · exact le_rfl
        · exact (le_max_left _ _).trans (le_max_right _ _)
      have hnu_ge1 : 1 ≤ (nuTerm b m x (n x R)) ^ (theta S (n x R) R₁) :=
        Real.one_le_rpow (one_le_nuTerm x hnR.le) (theta_nonneg hS0 hnR hR₁pos.le)
      have hRr_ge1 : 1 ≤ (R / r) ^ (n x R) := Real.one_le_rpow ((one_le_div hr).mpr hrR) hnR.le
      calc subsetMeasure m (intrinsicBall ρ x R) / subsetMeasure m (intrinsicBall ρ x r)
          ≤ subsetMeasure m (intrinsicBall ρ x R₁) / m x :=
            div_le_div₀ (subsetMeasure_nonneg hG.hm.nonneg _) hm_R_le (hG.hm x) hm_x_le
        _ ≤ C₂ R₁ * nuTerm b m x (n x R₁) * R₁ ^ (n x R₁) := hLR_R₁
        _ = (C₂ R₁ * 1 * 1) * (R₁ ^ (n x R₁) * nuTerm b m x (n x R₁)) := by ring
        _ ≤ (fullDoublingConst R₁ C₁ C₂ R *
              (nuTerm b m x (n x R)) ^ (theta S (n x R) R₁) * (R / r) ^ (n x R)) *
              (R₁ ^ (n x R₁) * nuTerm b m x (n x R₁)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul hC₂_le hnu_ge1 zero_le_one hfc_pos.le)
                hRr_ge1 zero_le_one (mul_nonneg hfc_pos.le hnu_R_pos.le))
              (mul_nonneg (Real.rpow_nonneg hR₁pos.le _) hnu_R₁_pos.le)
        _ = fullDoublingConst R₁ C₁ C₂ R * Φ₁ * (R / r) ^ (n x R) := by dsimp only [Φ₁]; ring
    · push Not at hRR₁
      have hC₁R : 0 < C₁ R := hC₁ R ⟨hRR₁.le, hRR₂⟩
      have hVD_R := hVD x (Set.mem_singleton x) R₁ R le_rfl hRR₁.le hRR₂
      dsimp only at hVD_R
      have hmR₁_pos : 0 < subsetMeasure m (intrinsicBall ρ x R₁) :=
        subsetMeasure_intrinsicBall_pos hG x hR₁pos.le
      have hprod_C : C₁ R * C₂ R₁ ≤ fullDoublingConst R₁ C₁ C₂ R := by
        rw [fullDoublingConst_def]; split_ifs with hlt
        · linarith
        · exact (le_max_right _ _).trans (le_max_right _ _)
      have hratio_pow : (R / R₁) ^ (n x R) ≤ (R / r) ^ (n x R) :=
        Real.rpow_le_rpow (div_nonneg hR_pos.le hR₁pos.le)
          (div_le_div_of_nonneg_left hR_pos.le hr hr_lt.le) hnR.le
      calc subsetMeasure m (intrinsicBall ρ x R) / subsetMeasure m (intrinsicBall ρ x r)
          ≤ subsetMeasure m (intrinsicBall ρ x R) / m x :=
            div_le_div_of_nonneg_left (subsetMeasure_nonneg hG.hm.nonneg _) (hG.hm x) hm_x_le
        _ = (subsetMeasure m (intrinsicBall ρ x R) / subsetMeasure m (intrinsicBall ρ x R₁)) *
              (subsetMeasure m (intrinsicBall ρ x R₁) / m x) := by
            field_simp [hmR₁_pos.ne', (hG.hm x).ne']
        _ ≤ (C₁ R * phiLarge b m S n x R₁ R * (R / R₁) ^ (n x R)) *
              (C₂ R₁ * nuTerm b m x (n x R₁) * R₁ ^ (n x R₁)) :=
            mul_le_mul hVD_R hLR_R₁
              (div_nonneg (subsetMeasure_nonneg hG.hm.nonneg _) (hG.hm.nonneg x))
              (mul_nonneg (mul_nonneg hC₁R.le (phiLarge_pos b m S n x R₁ R).le) (by positivity))
        _ = (C₁ R * C₂ R₁) * Φ₁ * (R / R₁) ^ (n x R) := by
            rw [phiLarge_def]; dsimp only [Φ₁]; ring
        _ ≤ fullDoublingConst R₁ C₁ C₂ R * Φ₁ * (R / r) ^ (n x R) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hprod_C hΦ₁_pos.le)
              hratio_pow (by positivity) (mul_nonneg hfc_pos.le hΦ₁_pos.le)
  · push Not at hr_lt
    rw [phiFull_of_ge hr_lt]
    have hC₁_le : C₁ R ≤ fullDoublingConst R₁ C₁ C₂ R := by
      rw [fullDoublingConst_def]; split_ifs with hlt
      · linarith
      · exact le_max_left _ _
    exact (hVD x (Set.mem_singleton x) r R hr_lt hrR hRR₂).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₁_le (phiLarge_pos b m S n x r R).le) (by positivity))

/-- Gluing large-scale volume doubling $V(R_1, R_2, C_1 \Phi, n)$ and local regularity
$L(R_1, R_2, C_2 \nu, n)$ on a nontrivial graph with $2 S \le R_1 \le R_2$ into full-scale volume
doubling $V(R_2, C' \Phi, n)$. -/
theorem volumeDoublingUpTo_of_volumeDoubling_localRegularity [Nontrivial X] {b : X → X → ℝ}
    {m : X → ℝ} {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {R₁ R₂ : ℝ}
    (hR₁S : 2 * jumpSize b ρ ≤ R₁) (hR₁₂ : R₁ ≤ R₂) {n : X → ℝ → ℝ}
    (hn : ∀ R ∈ Set.Ioc 0 R₂, 0 < n o R) {C₁ C₂ : ℝ → ℝ}
    (hC₁ : ∀ R ∈ Set.Icc R₁ R₂, 0 < C₁ R) (hC₂ : ∀ R ∈ Set.Icc R₁ R₂, 0 < C₂ R)
    (hVD : VolumeDoubling m ρ R₁ R₂
      (fun z r R ↦ C₁ R * phiLarge b m (jumpSize b ρ) n z r R) n {o})
    (hLR : LocalRegularity m ρ R₁ R₂ (fun z r ↦ C₂ r * nuTerm b m z (n z r)) n {o}) :
    VolumeDoublingUpTo m ρ R₂
      (fun z r R ↦ fullDoublingConst R₁ C₁ C₂ R * phiFull b m (jumpSize b ρ) R₁ n z r R) n
      {o} :=
  volumeDoublingUpTo_of_volumeDoubling_localRegularity_pos hG o
    (by linarith [jumpSize_pos_of_nontrivial hG]) hR₁₂ hn hC₁ hC₂ hVD hLR

/-- Existential form of full-scale volume doubling glued from $V(R_1, R_2, C_1 \Phi, n)$ and
$L(R_1, R_2, C_2 \nu, n)$ on a nontrivial graph with $2 S \le R_1 \le R_2$. -/
theorem exists_volumeDoublingUpTo_of_volumeDoubling_localRegularity [Nontrivial X]
    {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X)
    {R₁ R₂ : ℝ} (hR₁S : 2 * jumpSize b ρ ≤ R₁) (hR₁₂ : R₁ ≤ R₂) {n : X → ℝ → ℝ}
    (hn : ∀ R ∈ Set.Ioc 0 R₂, 0 < n o R) {C₁ C₂ : ℝ → ℝ}
    (hC₁ : ∀ R ∈ Set.Icc R₁ R₂, 0 < C₁ R) (hC₂ : ∀ R ∈ Set.Icc R₁ R₂, 0 < C₂ R)
    (hVD : VolumeDoubling m ρ R₁ R₂
      (fun z r R ↦ C₁ R * phiLarge b m (jumpSize b ρ) n z r R) n {o})
    (hLR : LocalRegularity m ρ R₁ R₂ (fun z r ↦ C₂ r * nuTerm b m z (n z r)) n {o}) :
    ∃ C' : ℝ → ℝ, (∀ R, 0 < C' R) ∧
      VolumeDoublingUpTo m ρ R₂
        (fun z r R ↦ C' R * phiFull b m (jumpSize b ρ) R₁ n z r R) n {o} :=
  ⟨fullDoublingConst R₁ C₁ C₂, fullDoublingConst_pos (hC₂ R₁ ⟨le_rfl, hR₁₂⟩),
    volumeDoublingUpTo_of_volumeDoubling_localRegularity hG o hR₁S hR₁₂ hn hC₁ hC₂ hVD hLR⟩

/-- Scale-only dimension version (`n : ℝ → ℝ`) of gluing $V(R_1, R_2, C_1 \Phi, n)$ and
$L(R_1, R_2, C_2 \nu, n)$ into $V(R_2, C' \Phi, n)$ on a nontrivial graph. -/
theorem volumeDoublingUpTo_of_volumeDoubling_localRegularity_fn [Nontrivial X] {b : X → X → ℝ}
    {m : X → ℝ} {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {R₁ R₂ : ℝ}
    (hR₁S : 2 * jumpSize b ρ ≤ R₁) (hR₁₂ : R₁ ≤ R₂) {n C₁ C₂ : ℝ → ℝ}
    (hn : ∀ R ∈ Set.Ioc 0 R₂, 0 < n R) (hC₁ : ∀ R ∈ Set.Icc R₁ R₂, 0 < C₁ R)
    (hC₂ : ∀ R ∈ Set.Icc R₁ R₂, 0 < C₂ R)
    (hVD : VolumeDoubling m ρ R₁ R₂
      (fun z r R ↦ C₁ R * phiLarge b m (jumpSize b ρ) (fun _ s ↦ n s) z r R)
      (fun _ s ↦ n s) {o})
    (hLR : LocalRegularity m ρ R₁ R₂ (fun z r ↦ C₂ r * nuTerm b m z (n r)) (fun _ s ↦ n s) {o}) :
    VolumeDoublingUpTo m ρ R₂
      (fun z r R ↦ fullDoublingConst R₁ C₁ C₂ R *
        phiFull b m (jumpSize b ρ) R₁ (fun _ s ↦ n s) z r R) (fun _ s ↦ n s) {o} :=
  volumeDoublingUpTo_of_volumeDoubling_localRegularity hG o hR₁S hR₁₂ hn hC₁ hC₂ hVD hLR

/-- Existential scale-only dimension version (`n : ℝ → ℝ`) of gluing $V(R_1, R_2, C_1 \Phi, n)$
and $L(R_1, R_2, C_2 \nu, n)$ into $V(R_2, C' \Phi, n)$ on a nontrivial graph. -/
theorem exists_volumeDoublingUpTo_of_volumeDoubling_localRegularity_fn [Nontrivial X]
    {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X)
    {R₁ R₂ : ℝ} (hR₁S : 2 * jumpSize b ρ ≤ R₁) (hR₁₂ : R₁ ≤ R₂) {n C₁ C₂ : ℝ → ℝ}
    (hn : ∀ R ∈ Set.Ioc 0 R₂, 0 < n R) (hC₁ : ∀ R ∈ Set.Icc R₁ R₂, 0 < C₁ R)
    (hC₂ : ∀ R ∈ Set.Icc R₁ R₂, 0 < C₂ R)
    (hVD : VolumeDoubling m ρ R₁ R₂
      (fun z r R ↦ C₁ R * phiLarge b m (jumpSize b ρ) (fun _ s ↦ n s) z r R)
      (fun _ s ↦ n s) {o})
    (hLR : LocalRegularity m ρ R₁ R₂ (fun z r ↦ C₂ r * nuTerm b m z (n r)) (fun _ s ↦ n s) {o}) :
    ∃ C' : ℝ → ℝ, (∀ R, 0 < C' R) ∧
      VolumeDoublingUpTo m ρ R₂
        (fun z r R ↦ C' R * phiFull b m (jumpSize b ρ) R₁ (fun _ s ↦ n s) z r R)
        (fun _ s ↦ n s) {o} :=
  exists_volumeDoublingUpTo_of_volumeDoubling_localRegularity hG o hR₁S hR₁₂ hn hC₁ hC₂ hVD hLR

/-- Full-scale volume doubling $V(R_2, C \Phi, n)$ directly from $FK(R_1, R_2, a, n)$ at $o \in X$
when $0 < R_1 \le R_2$. -/
theorem volumeDoublingUpTo_of_faberKrahn_pos {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b m ρ) (o : X) {R₁ R₂ : ℝ} (hR₁pos : 0 < R₁) (hR₁₂ : R₁ ≤ R₂)
    {a n : X → ℝ → ℝ} (ha : ∀ R ∈ Set.Icc R₁ R₂, a o R ∈ Set.Ioc 0 1)
    (hn : ∀ R ∈ Set.Ioc 0 R₂, 0 < n o R) (hFK : FaberKrahn b m ρ R₁ R₂ a n {o}) :
    let C₁ := fun R ↦ asympDoublingConst (jumpSize b ρ) (a o R) (n o R)
    let C₂ := fun r ↦ localRegConst (a o r) (n o r)
    VolumeDoublingUpTo m ρ R₂
      (fun z r R ↦ fullDoublingConst R₁ C₁ C₂ R * phiFull b m (jumpSize b ρ) R₁ n z r R) n
      {o} := by
  intro C₁ C₂
  have hn_Icc : ∀ R ∈ Set.Icc R₁ R₂, 0 < n o R := fun R hR ↦ hn R ⟨hR₁pos.trans_le hR.1, hR.2⟩
  exact volumeDoublingUpTo_of_volumeDoubling_localRegularity_pos hG o hR₁pos hR₁₂ hn
    (fun R hR ↦ asympDoublingConst_pos (ha R hR).1 (jumpSize b ρ) (n o R))
    (fun r hr ↦ localRegConst_pos (ha r hr).1 (n o r))
    (volumeDoubling_of_faberKrahn_pos hG o hR₁pos ha hn_Icc hFK)
    (localRegularity_of_faberKrahn_pos hG o hR₁pos (fun r hr ↦ (ha r hr).1) hn_Icc hFK)

/-- Full-scale volume doubling $V(R_2, C \Phi, n)$ directly from $FK(R_1, R_2, a, n)$ on a
nontrivial graph with $2 S \le R_1 \le R_2$. -/
theorem volumeDoublingUpTo_of_faberKrahn [Nontrivial X] {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {R₁ R₂ : ℝ}
    (hR₁S : 2 * jumpSize b ρ ≤ R₁) (hR₁₂ : R₁ ≤ R₂) {a n : X → ℝ → ℝ}
    (ha : ∀ R ∈ Set.Icc R₁ R₂, a o R ∈ Set.Ioc 0 1) (hn : ∀ R ∈ Set.Ioc 0 R₂, 0 < n o R)
    (hFK : FaberKrahn b m ρ R₁ R₂ a n {o}) :
    let C₁ := fun R ↦ asympDoublingConst (jumpSize b ρ) (a o R) (n o R)
    let C₂ := fun r ↦ localRegConst (a o r) (n o r)
    VolumeDoublingUpTo m ρ R₂
      (fun z r R ↦ fullDoublingConst R₁ C₁ C₂ R * phiFull b m (jumpSize b ρ) R₁ n z r R) n
      {o} :=
  volumeDoublingUpTo_of_faberKrahn_pos hG o
    (by linarith [jumpSize_pos_of_nontrivial hG]) hR₁₂ ha hn hFK

/-- Existential form of full-scale volume doubling $V(R_2, C \Phi, n)$ from $FK(R_1, R_2, a, n)$
on a nontrivial graph with $2 S \le R_1 \le R_2$. -/
theorem exists_volumeDoublingUpTo_of_faberKrahn [Nontrivial X] {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {R₁ R₂ : ℝ}
    (hR₁S : 2 * jumpSize b ρ ≤ R₁) (hR₁₂ : R₁ ≤ R₂) {a n : X → ℝ → ℝ}
    (ha : ∀ R ∈ Set.Icc R₁ R₂, a o R ∈ Set.Ioc 0 1) (hn : ∀ R ∈ Set.Ioc 0 R₂, 0 < n o R)
    (hFK : FaberKrahn b m ρ R₁ R₂ a n {o}) :
    ∃ C : ℝ → ℝ, (∀ R, 0 < C R) ∧
      VolumeDoublingUpTo m ρ R₂
        (fun z r R ↦ C R * phiFull b m (jumpSize b ρ) R₁ n z r R) n {o} :=
  ⟨fullDoublingConst R₁ (fun R ↦ asympDoublingConst (jumpSize b ρ) (a o R) (n o R))
      (fun r ↦ localRegConst (a o r) (n o r)),
    fullDoublingConst_pos (localRegConst_pos (ha R₁ ⟨le_rfl, hR₁₂⟩).1 (n o R₁)),
    volumeDoublingUpTo_of_faberKrahn hG o hR₁S hR₁₂ ha hn hFK⟩

/-- Existential scale-only function version (`a, n : ℝ → ℝ`) of full-scale volume doubling
$V(R_2, C \Phi, n)$ from $FK(R_1, R_2, a, n)$ on a nontrivial graph with $2 S \le R_1 \le R_2$. -/
theorem exists_volumeDoublingUpTo_of_faberKrahn_fn [Nontrivial X] {b : X → X → ℝ} {m : X → ℝ}
    {ρ : X → X → ℝ} (hG : IsIntrinsicPathMetric b m ρ) (o : X) {R₁ R₂ : ℝ}
    (hR₁S : 2 * jumpSize b ρ ≤ R₁) (hR₁₂ : R₁ ≤ R₂) {a n : ℝ → ℝ}
    (ha : ∀ R ∈ Set.Icc R₁ R₂, a R ∈ Set.Ioc 0 1) (hn : ∀ R ∈ Set.Ioc 0 R₂, 0 < n R)
    (hFK : FaberKrahn b m ρ R₁ R₂ (fun _ s ↦ a s) (fun _ s ↦ n s) {o}) :
    ∃ C : ℝ → ℝ, (∀ R, 0 < C R) ∧
      VolumeDoublingUpTo m ρ R₂
        (fun z r R ↦ C R * phiFull b m (jumpSize b ρ) R₁ (fun _ s ↦ n s) z r R)
        (fun _ s ↦ n s) {o} :=
  exists_volumeDoublingUpTo_of_faberKrahn hG o hR₁S hR₁₂ ha hn hFK

/-- Full-scale volume doubling $V(R_2, C, n)$ for the normalizing measure
$m = \mathrm{weightedDegree}(b)$ and combinatorial distance from $FK(R_1, R_2, a, n)$ with
constant parameters $n > 0$, $a \in (0, 1]$, and $2 \le R_1 \le R_2$, achieving the explicit
constant $C = (2 / a)^{n^2 + 7 n + 4} (1 \vee R_1^n)$. -/
theorem volumeDoublingUpTo_normalizing_of_faberKrahn [Nontrivial X] {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (o : X) {a n R₁ R₂ : ℝ} (hn : 0 < n)
    (ha : a ∈ Set.Ioc 0 1) (hR₁ : 2 ≤ R₁) (hR₁₂ : R₁ ≤ R₂)
    (hFK : FaberKrahn b (weightedDegree b) (combinatorialDist b hb) R₁ R₂ (fun _ _ ↦ a)
      (fun _ _ ↦ n) {o}) :
    VolumeDoublingUpTo (weightedDegree b) (combinatorialDist b hb) R₂
      (fun _ _ _ ↦ (2 / a) ^ (n ^ 2 + 7 * n + 4) * max 1 (R₁ ^ n)) (fun _ _ ↦ n) {o} := by
  have ha_pos : 0 < a := ha.1
  have h2a_pos : 0 < 2 / a := div_pos two_pos ha_pos
  have h4a_pos : 0 < 4 / a := div_pos (by norm_num) ha_pos
  have hG := isIntrinsicPathMetric_normalizing hb hfin hconn
  have hS : jumpSize b (combinatorialDist b hb) = 1 := jumpSize_combinatorialDist_eq_one hb hconn
  have hVD := volumeDoubling_of_faberKrahn hG o (by linarith : 2 * jumpSize b _ ≤ R₁)
    (fun _ _ ↦ ha) (fun _ _ ↦ hn) hFK
  have hLR :=
    localRegularity_normalizing_of_faberKrahn hb hfin hconn o ha_pos hn (by linarith) hFK
  have h4a_le : (4 / a) ^ (n / 2) ≤ (2 / a) ^ (n ^ 2 + 7 * n + 4) := by
    have h4a : 4 / a ≤ (2 / a) ^ 2 :=
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ha_pos)
        (by nlinarith [ha.1, ha.2] : a ^ 2 ≤ a)).trans_eq (by ring)
    have h2a_ge1 : 1 ≤ 2 / a := by
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) ha_pos ha.2]
    calc (4 / a) ^ (n / 2)
        ≤ ((2 / a) ^ 2) ^ (n / 2) := Real.rpow_le_rpow h4a_pos.le h4a (by positivity)
      _ = (2 / a) ^ n := by
          rw [← Real.rpow_natCast (2 / a) 2, ← Real.rpow_mul h2a_pos.le]
          push_cast; rw [show 2 * (n / 2) = n by ring]
      _ ≤ (2 / a) ^ (n ^ 2 + 7 * n + 4) := Real.rpow_le_rpow_of_exponent_le h2a_ge1 (by nlinarith)
  intro x hx r R hr hrR hRR₂
  rcases Set.mem_singleton_iff.mp hx with rfl
  have hR_pos : 0 < R := hr.trans_le hrR
  have hm_x_le : weightedDegree b x ≤
      subsetMeasure (weightedDegree b) (intrinsicBall (combinatorialDist b hb) x r) := by
    rw [← subsetMeasure_singleton (weightedDegree b) x]
    exact subsetMeasure_mono_of_finite hG.hm.nonneg (hG.hballs x r)
      (Set.singleton_subset_iff.mpr (self_mem_intrinsicBall hG.isPseudometric x hr.le))
  by_cases hr_lt : r < R₁
  · by_cases hRR₁ : R ≤ R₁
    · have hm_R_le : subsetMeasure (weightedDegree b)
          (intrinsicBall (combinatorialDist b hb) x R) ≤
          subsetMeasure (weightedDegree b) (intrinsicBall (combinatorialDist b hb) x R₁) :=
        subsetMeasure_mono_of_finite hG.hm.nonneg (hG.hballs x R₁) (intrinsicBall_mono hRR₁)
      have hLR_R₁ := hLR x (Set.mem_singleton x) R₁ ⟨le_rfl, hR₁₂⟩
      have hRr_ge1 : 1 ≤ (R / r) ^ n := Real.one_le_rpow ((one_le_div hr).mpr hrR) hn.le
      calc subsetMeasure (weightedDegree b) (intrinsicBall (combinatorialDist b hb) x R) /
            subsetMeasure (weightedDegree b) (intrinsicBall (combinatorialDist b hb) x r)
          ≤ subsetMeasure (weightedDegree b) (intrinsicBall (combinatorialDist b hb) x R₁) /
              weightedDegree b x :=
            div_le_div₀ (subsetMeasure_nonneg hG.hm.nonneg _) hm_R_le (hG.hm x) hm_x_le
        _ ≤ (4 / a) ^ (n / 2) * R₁ ^ n := hLR_R₁
        _ ≤ (2 / a) ^ (n ^ 2 + 7 * n + 4) * max 1 (R₁ ^ n) * (R / r) ^ n :=
            (mul_le_mul h4a_le (le_max_right 1 _) (Real.rpow_nonneg (by linarith) n)
              (by positivity)).trans (le_mul_of_one_le_right (by positivity) hRr_ge1)
    · push Not at hRR₁
      have hLR_R := hLR x (Set.mem_singleton x) R ⟨hRR₁.le, hRR₂⟩
      have hr_pow : r ^ n ≤ max 1 (R₁ ^ n) :=
        (Real.rpow_le_rpow hr.le hr_lt.le hn.le).trans (le_max_right 1 _)
      calc subsetMeasure (weightedDegree b) (intrinsicBall (combinatorialDist b hb) x R) /
            subsetMeasure (weightedDegree b) (intrinsicBall (combinatorialDist b hb) x r)
          ≤ subsetMeasure (weightedDegree b) (intrinsicBall (combinatorialDist b hb) x R) /
              weightedDegree b x :=
            div_le_div_of_nonneg_left (subsetMeasure_nonneg hG.hm.nonneg _) (hG.hm x) hm_x_le
        _ ≤ (4 / a) ^ (n / 2) * R ^ n := hLR_R
        _ = (4 / a) ^ (n / 2) * r ^ n * (R / r) ^ n := by
            rw [Real.div_rpow hR_pos.le hr.le]
            field_simp [(Real.rpow_pos_of_pos hr n).ne']
        _ ≤ (2 / a) ^ (n ^ 2 + 7 * n + 4) * max 1 (R₁ ^ n) * (R / r) ^ n :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul h4a_le hr_pow (by positivity) (by positivity)) (by positivity)
  · push Not at hr_lt
    have hVD_rR := hVD x (Set.mem_singleton x) r R hr_lt hrR hRR₂
    dsimp only at hVD_rR ⊢
    have hconst_eq : asympDoublingConst (jumpSize b (combinatorialDist b hb)) a n *
        phiLarge b (weightedDegree b) (jumpSize b (combinatorialDist b hb)) (fun _ _ ↦ n) x r R =
        (2 / a) ^ (n ^ 2 + 7 * n + 4) := by
      rw [hS, asympDoublingConst_def, phiLarge_weightedDegree, max_self, Real.one_rpow,
        one_mul, mul_one]
    rw [hconst_eq] at hVD_rR
    exact hVD_rR.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (le_max_left 1 _)) (by positivity))

/-- Existential form of full-scale volume doubling $V(R_2, C, n)$ for the normalizing measure
$m = \mathrm{weightedDegree}(b)$ and combinatorial distance from $FK(R_1, R_2, a, n)$ with
constant parameters $n > 0$, $a \in (0, 1]$, and $2 \le R_1 \le R_2$. -/
theorem exists_volumeDoublingUpTo_normalizing_of_faberKrahn [Nontrivial X] {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (o : X) {a n R₁ R₂ : ℝ} (hn : 0 < n)
    (ha : a ∈ Set.Ioc 0 1) (hR₁ : 2 ≤ R₁) (hR₁₂ : R₁ ≤ R₂)
    (hFK : FaberKrahn b (weightedDegree b) (combinatorialDist b hb) R₁ R₂ (fun _ _ ↦ a)
      (fun _ _ ↦ n) {o}) :
    ∃ C > 0, VolumeDoublingUpTo (weightedDegree b) (combinatorialDist b hb) R₂
      (fun _ _ _ ↦ C) (fun _ _ ↦ n) {o} :=
  ⟨(2 / a) ^ (n ^ 2 + 7 * n + 4) * max 1 (R₁ ^ n),
    mul_pos (Real.rpow_pos_of_pos (div_pos two_pos ha.1) _)
      (zero_lt_one.trans_le (le_max_left 1 _)),
    volumeDoublingUpTo_normalizing_of_faberKrahn hb hfin hconn o hn ha hR₁ hR₁₂ hFK⟩

end FullDoubling

end Papers.arxiv_2410_11715
