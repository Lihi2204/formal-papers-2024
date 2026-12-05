module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiong Hu, Xuebing Hao, Baode Li, "Endpoint
   estimates of discrete fractional operators on discrete weighted Lebesgue spaces",
   arXiv:2412.19402v1, https://arxiv.org/abs/2412.19402. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteHarmonic.FractionalOperators
public import PaperLib.Analysis.DiscreteHarmonic.SymmCube
public import PaperLib.Analysis.DiscreteHarmonic.TwoWeightMuckenhoupt
public import Mathlib.MeasureTheory.Covering.Besicovitch
import PaperLib.Analysis.DiscreteHarmonic.FractionalBoundedness
import PaperLib.Analysis.DiscreteHarmonic.Muckenhoupt
import PaperLib.Analysis.DiscreteHarmonic.RieszGoodLambda
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Endpoint Estimates at $\mathcal{A}(1, q)(\mathbb{Z})$ (`arXiv:2412.19402v1`, Section 3 Part 1)

This module formalizes the lower-endpoint results of Section 3 of Xiong Hu, Xuebing Hao, and
Baode Li, *Endpoint estimates of discrete fractional operators on discrete weighted Lebesgue
spaces* (`arXiv:2412.19402v1`):

- **Lemma 3.3** (`lemma_3_3_discreteFractionalMaximal_comparable`): pointwise comparability
  $M_\alpha x(m) \le \overline{M}_\alpha x(m) \le 2^{1 - \alpha} M_\alpha x(m)$ for
  $0 \le \alpha < 1$.
- **Lemma 3.4** (`lemma_3_4_besicovitch_euclidean`, `lemma_3_4_besicovitch_cubes`,
  `lemma_3_4_besicovitch_discrete_1d`): Besicovitch covering lemma on $\mathbb{R}^n$
  (`Besicovitch.BallPackage`) with dimension-only overlap constant and its 1D discrete interval
  specialization on $\mathbb{Z}$ with overlap multiplicity $\le 2$.
- **Theorem 3.2** (`theorem_3_2_discreteA1q_iff_maximal_weak`): characterization
  $\omega \in \mathcal{A}(1, q)(\mathbb{Z}) \iff M_\alpha : \ell^1_\omega(\mathbb{Z}) \to
  \ell^{q, \mathrm{weak}}_{\omega^q}(\mathbb{Z})$ ($0 < \alpha < 1$, $1/q = 1 - \alpha$).
- **Lemma 3.6** (`lemma_3_6_counterexample_singleton`, `lemma_3_6_repair_nondecreasing`,
  `lemma_3_6_repair_nonincreasing`): formal counterexample showing that the global bound
  $M_\alpha x(k) \le 2 I_\alpha(|x|)(k)$ fails at $x = \delta_0, k = 0$ ($1 > 0$), together
  with the sharp repaired bound holding on every discrete interval $J = [a, b]$ of length
  $\ge 2$ away from the maximal endpoint ($k \in [a, b - 1]$ when $|x|$ is nondecreasing on
  $J$, and $k \in [a + 1, b]$ when $|x|$ is nonincreasing on $J$).
- **Theorem 3.5** (`theorem_3_5_discreteA1q_iff_riesz_weak`): characterization
  $\omega \in \mathcal{A}(1, q)(\mathbb{Z}) \iff I_\alpha : \ell^1_\omega(\mathbb{Z}) \to
  \ell^{q, \mathrm{weak}}_{\omega^q}(\mathbb{Z})$ ($0 < \alpha < 1$, $1/q = 1 - \alpha$).
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2412_19402

public section

/-! ### Lemma 3.3 and Lemma 3.4 -/

/-- **Lemma 3.3** (`main.tex:296-298`): for $\alpha < 1$ (in particular
$0 \le \alpha < 1$) and any sequence $x : \mathbb{Z} \to \mathbb{R}$, the centered and noncentral
discrete fractional maximal operators are comparable in $\mathbb{R}_{\ge 0\infty}$:
$M_\alpha x(m) \le \overline{M}_\alpha x(m) \le 2^{1 - \alpha} M_\alpha x(m)$. -/
theorem lemma_3_3_discreteFractionalMaximal_comparable
    {α : ℝ} (hα1 : α < 1) (x : ℤ → ℝ) (m : ℤ) :
    discreteIntFractionalMaximalENorm α x m ≤
      noncentralDiscreteIntFractionalMaximalENorm α x m ∧
      noncentralDiscreteIntFractionalMaximalENorm α x m ≤
        ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) * discreteIntFractionalMaximalENorm α x m :=
  ⟨discreteIntFractionalMaximalENorm_le_noncentral α x m,
    noncentralDiscreteIntFractionalMaximalENorm_le_two_rpow_mul hα1.le x m⟩

/-- Real-valued form of **Lemma 3.3** (`main.tex:296-298`) when
$x \in \ell^1(\mathbb{Z})$. -/
theorem lemma_3_3_discreteFractionalMaximal_comparable_real
    {α : ℝ} (hα1 : α < 1) {x : ℤ → ℝ} (hx : Summable (fun k ↦ |x k|)) (m : ℤ) :
    discreteIntFractionalMaximal α x m ≤ noncentralDiscreteIntFractionalMaximal α x m ∧
      noncentralDiscreteIntFractionalMaximal α x m ≤
        (2 : ℝ) ^ (1 - α) * discreteIntFractionalMaximal α x m :=
  discreteIntFractionalMaximal_comparable hα1.le hx m

/-- **Lemma 3.4 (Euclidean/normed Besicovitch covering)** (`main.tex:300-306`):
for any finite-dimensional real normed space $E$ (including $\mathbb{R}^n$ with the $\ell^\infty$
sup-norm whose closed balls are closed cubes, as well as Euclidean $\ell^2$ balls), there exists
a constant $N \in \mathbb{N}$ depending only on $E$ such that for any family of closed balls
$\{ \bar{B}(c(\beta), r(\beta)) \}_{\beta \in \iota}$ with uniformly bounded radii, there exist
$N$ subcollections $s_1, \dots, s_N$ whose closed balls are pairwise disjoint within each $s_i$
and whose open balls cover all centers $\{c(\beta)\}_{\beta \in \iota}$ (so overlap multiplicity is
at most $N$). -/
theorem lemma_3_4_besicovitch_euclidean
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ N : ℕ, ∀ {ι : Type*} (p : Besicovitch.BallPackage ι E),
      ∃ s : Fin N → Set ι,
        (∀ i : Fin N, (s i).PairwiseDisjoint fun j ↦ Metric.closedBall (p.c j) (p.r j)) ∧
        Set.range p.c ⊆ ⋃ i : Fin N, ⋃ j ∈ s i, Metric.ball (p.c j) (p.r j) := by
  obtain ⟨N, τ, hτ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := E)
  exact ⟨N, fun p ↦ Besicovitch.exist_disjoint_covering_families hτ hN p⟩

/-- **Lemma 3.4 (Closed-cube Besicovitch covering in $\mathbb{R}^n$)** (`main.tex:300-306`):
specialization of `lemma_3_4_besicovitch_euclidean` to `Fin n → ℝ` (sup-norm),
yielding an overlap constant $N$ depending only on $n$ where `Metric.closedBall c r` is the closed
cube `∏ d, [c d - r, c d + r]`. -/
theorem lemma_3_4_besicovitch_cubes (n : ℕ) :
    ∃ N : ℕ, ∀ {ι : Type*} (p : Besicovitch.BallPackage ι (Fin n → ℝ)),
      ∃ s : Fin N → Set ι,
        (∀ i : Fin N, (s i).PairwiseDisjoint fun j ↦
          Set.pi Set.univ fun d ↦ Set.Icc (p.c j d - p.r j) (p.c j d + p.r j)) ∧
        Set.range p.c ⊆ ⋃ i : Fin N, ⋃ j ∈ s i,
          Set.pi Set.univ fun d ↦ Set.Icc (p.c j d - p.r j) (p.c j d + p.r j) := by
  obtain ⟨N, hE⟩ := lemma_3_4_besicovitch_euclidean (E := Fin n → ℝ)
  refine ⟨N, fun {ι} p ↦ ?_⟩
  obtain ⟨s, hdisj, hcov⟩ := hE p
  have hcube : ∀ j : ι, Metric.closedBall (p.c j) (p.r j) =
      Set.pi Set.univ fun d ↦ Set.Icc (p.c j d - p.r j) (p.c j d + p.r j) := fun j ↦ by
    ext y
    simp only [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (p.rpos j).le,
      Pi.sub_apply, Real.norm_eq_abs, abs_sub_le_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_Icc]
    exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith only [h2], by linarith only [h1]⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith only [h2], by linarith only [h1]⟩⟩
  refine ⟨s, fun i ↦ ?_, ?_⟩
  · simpa only [← hcube] using hdisj i
  · intro x hx
    rcases Set.mem_iUnion.mp (hcov hx) with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨j, hj⟩
    rcases Set.mem_iUnion.mp hj with ⟨hjs, hxj⟩
    refine Set.mem_iUnion.mpr
      ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjs, ?_⟩⟩⟩
    rw [← hcube]
    exact Metric.ball_subset_closedBall hxj

/-- **Lemma 3.4 (1D discrete Besicovitch covering)** (`main.tex:321-327`): for any finite set
$E \subset \mathbb{Z}$ and radius map $N : \mathbb{Z} \to \mathbb{N}$, there exists a subcollection
$F \subseteq E$ whose symmetric intervals $S_{k, N(k)}$ cover $E$ with overlap multiplicity $\le 2$
at every integer $m \in \mathbb{Z}$. -/
theorem lemma_3_4_besicovitch_discrete_1d (E : Finset ℤ) (N : ℤ → ℕ) :
    ∃ F ⊆ E, E ⊆ F.biUnion (fun k ↦ discreteSymmInterval k (N k)) ∧
      ∀ m : ℤ, (F.filter (fun k ↦ m ∈ discreteSymmInterval k (N k))).card ≤ 2 :=
  exists_besicovitch_overlap_two_int E N

private lemma one_le_discreteA1qNorm {q : ℝ} {ω : ℤ → ℝ} (hA : IsDiscreteA1q q ω) :
    1 ≤ discreteA1qNorm q ω := by
  have h0 := hA.term_le_norm (isDiscreteInterval_discreteSymmInterval 0 0)
    (self_mem_discreteSymmInterval 0 0)
  simp only [discreteSymmInterval_zero, Finset.sum_singleton, Finset.card_singleton,
    Nat.cast_one, div_one] at h0
  have hq0 : 0 < q := zero_lt_one.trans hA.one_lt
  rwa [← Real.rpow_mul (hA.1.nonneg 0), mul_one_div_cancel hq0.ne', Real.rpow_one,
    mul_inv_cancel₀ (hA.1.pos 0).ne'] at h0

/-! ### Theorem 3.2: Endpoint Characterization for $M_\alpha$ -/

/-- **Theorem 3.2** (`main.tex:287-292`): let $0 < \alpha < 1$ and
$1/q = 1 - \alpha$. Then $\omega \in \mathcal{A}(1, q)(\mathbb{Z})$ if and only if $M_\alpha$ is
bounded from $\ell^1_\omega(\mathbb{Z})$ to $\ell^{q, \mathrm{weak}}_{\omega^q}(\mathbb{Z})$. -/
theorem theorem_3_2_discreteA1q_iff_maximal_weak
    {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : 1 / q = 1 - α)
    {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) :
    IsDiscreteA1q q ω ↔
      ∃ C > 0, ∀ x : ℤ → ℝ,
        Summable (fun k ↦ |x k| * ω k) →
        ∀ lam > 0,
          discreteWeightMeasure (fun k ↦ (ω k) ^ q)
              {k : ℤ | ENNReal.ofReal lam < discreteIntFractionalMaximalENorm α x k} ^ (1 / q) ≤
            ENNReal.ofReal (C / lam * ∑' k : ℤ, |x k| * ω k) := by
  have hq_pos : 0 < q := one_div_pos.mp (hq ▸ sub_pos.mpr hα1)
  have hq1 : 1 < q := by
    have hdiff : 1 / q < 1 := by linarith
    simpa only [one_div_one_div] using one_lt_one_div (one_div_pos.mpr hq_pos) hdiff
  constructor
  · intro hA
    let C : ℝ := 2 * discreteA1qNorm q ω
    have hC0 : 0 < C := by
      dsimp [C]; linarith [one_le_discreteA1qNorm hA]
    refine ⟨C, hC0, fun x hx lam hlam ↦ ?_⟩
    have hpt := discreteIntFractionalMaximal_weak_one_q hα0 hα1 hq hω hA hx hlam
    have hlam_cancel : ENNReal.ofReal lam *
        discreteWeightMeasure (fun k ↦ (ω k) ^ q)
          {k : ℤ | ENNReal.ofReal lam < discreteIntFractionalMaximalENorm α x k} ^ (1 / q) ≤
        ENNReal.ofReal lam * ENNReal.ofReal (C / lam * ∑' k : ℤ, |x k| * ω k) := by
      refine hpt.trans_eq ?_
      rw [← ENNReal.ofReal_mul hlam.le]
      congr 1
      dsimp [C]
      calc 2 * discreteA1qNorm q ω * ∑' k : ℤ, |x k| * ω k
          = (lam * (2 * discreteA1qNorm q ω / lam)) * ∑' k : ℤ, |x k| * ω k := by
            rw [mul_div_cancel₀ _ hlam.ne']
        _ = lam * (2 * discreteA1qNorm q ω / lam * ∑' k : ℤ, |x k| * ω k) := by ring
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hlam).ne'
      ENNReal.ofReal_ne_top).mp hlam_cancel
  · rintro ⟨C, hC0, hweak⟩
    rw [isDiscreteA1q_iff_symmInterval hq1 hω]
    refine ⟨4 * C, by positivity, fun m N k₀ hk₀ ↦ ?_⟩
    let S : Finset ℤ := discreteSymmInterval m N
    let x : ℤ → ℝ := fun k ↦ if k = k₀ then 1 else 0
    have hx_summ : Summable (fun k ↦ |x k| * ω k) :=
      summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ by
        simp only [Finset.mem_singleton] at hk; simp [x, hk]
    have hx_tsum : ∑' k : ℤ, |x k| * ω k = ω k₀ := by
      rw [tsum_eq_sum (s := {k₀}) fun k hk ↦ by
        simp only [Finset.mem_singleton] at hk; simp [x, hk]]
      simp [x]
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) :=
      Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
    let lam : ℝ := (2 : ℝ) ^ (-(1 - α)) * (1 / 2 : ℝ) * ((S.card : ℝ) ^ (-(1 - α)))
    have hlam : 0 < lam := by positivity
    have hsub : (S : Set ℤ) ⊆
        {k : ℤ | ENNReal.ofReal lam < discreteIntFractionalMaximalENorm α x k} := by
      intro k hk
      rw [Finset.mem_coe] at hk
      rw [Set.mem_ofPred_eq]
      have hS_le : ENNReal.ofReal ((1 : ℝ) / (S.card : ℝ) ^ (1 - α)) ≤
          noncentralDiscreteIntFractionalMaximalENorm α x k := by
        rw [noncentralDiscreteIntFractionalMaximalENorm_def]
        refine le_iSup₂_of_le S (isDiscreteInterval_discreteSymmInterval m N)
          (le_iSup_of_le hk (ENNReal.ofReal_le_ofReal ?_))
        have hsum1 : ∑ i ∈ S, |x i| = 1 := by
          rw [Finset.sum_eq_single k₀]
          · simp [x]
          · intro b _ hne; simp [x, hne]
          · intro hnot; exact False.elim (hnot hk₀)
        rw [hsum1]
      have hcomp := noncentralDiscreteIntFractionalMaximalENorm_le_two_rpow_mul hα1.le x k
      have h2lam : (2 : ℝ) ^ (1 - α) * lam = (1 / 2 : ℝ) * ((S.card : ℝ) ^ (-(1 - α))) := by
        dsimp [lam]
        calc (2 : ℝ) ^ (1 - α) *
              ((2 : ℝ) ^ (-(1 - α)) * (1 / 2 : ℝ) * (S.card : ℝ) ^ (-(1 - α)))
            = ((2 : ℝ) ^ (1 - α) * (2 : ℝ) ^ (-(1 - α))) *
                ((1 / 2 : ℝ) * (S.card : ℝ) ^ (-(1 - α))) := by ring
          _ = (1 / 2 : ℝ) * (S.card : ℝ) ^ (-(1 - α)) := by
              rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul]
      have hlt : ENNReal.ofReal ((2 : ℝ) ^ (1 - α) * lam) <
          ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) * discreteIntFractionalMaximalENorm α x k := by
        have hlt_real : (2 : ℝ) ^ (1 - α) * lam < (1 : ℝ) / (S.card : ℝ) ^ (1 - α) := by
          rw [h2lam, Real.rpow_neg hcard_pos.le, one_div ((S.card : ℝ) ^ (1 - α))]
          linarith [inv_pos.mpr (Real.rpow_pos_of_pos hcard_pos (1 - α))]
        exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_real).trans_le
          (hS_le.trans hcomp)
      by_contra hnot
      push Not at hnot
      have hmul := mul_le_mul_right hnot (ENNReal.ofReal ((2 : ℝ) ^ (1 - α)))
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)] at hmul
      exact not_lt_of_ge hmul hlt
    have hmeas : discreteWeightMeasure (fun k ↦ (ω k) ^ q) (S : Set ℤ) =
        ENNReal.ofReal (∑ k ∈ S, (ω k) ^ q) :=
      discreteWeightMeasure_coe_finset fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _
    have h1 := (ENNReal.rpow_le_rpow (measure_mono hsub) (one_div_nonneg.mpr hq_pos.le)).trans
      (hweak x hx_summ lam hlam)
    rw [hmeas, ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _)
      (one_div_nonneg.mpr hq_pos.le), hx_tsum,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (div_nonneg hC0.le hlam.le) (hω.nonneg k₀))] at h1
    have hratio : C / lam * ω k₀ ≤ 4 * C * (S.card : ℝ) ^ (1 / q) * ω k₀ := by
      have h2_le : (2 : ℝ) ^ (1 - α) ≤ 2 := by
        calc (2 : ℝ) ^ (1 - α) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          _ = 2 := Real.rpow_one 2
      have heq : C / lam * ω k₀ =
          2 * (2 : ℝ) ^ (1 - α) * C * (S.card : ℝ) ^ (1 / q) * ω k₀ := by
        dsimp [lam]
        rw [hq, div_eq_mul_inv, mul_inv, mul_inv, Real.rpow_neg zero_le_two,
          Real.rpow_neg hcard_pos.le, inv_inv, inv_inv]
        ring
      rw [heq]
      have hnn : 0 ≤ C * (S.card : ℝ) ^ (1 / q) * ω k₀ := by positivity [hω.pos k₀]
      nlinarith
    have h1' := h1.trans hratio
    calc ((∑ j ∈ S, (ω j) ^ q) / (S.card : ℝ)) ^ (1 / q) * (ω k₀)⁻¹
        = ((∑ j ∈ S, (ω j) ^ q) ^ (1 / q) / (S.card : ℝ) ^ (1 / q)) * (ω k₀)⁻¹ := by
          rw [Real.div_rpow (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hω.nonneg j) _)
            hcard_pos.le]
      _ ≤ ((4 * C * (S.card : ℝ) ^ (1 / q) * ω k₀) / (S.card : ℝ) ^ (1 / q)) * (ω k₀)⁻¹ := by
          gcongr
          exact inv_nonneg.mpr (hω.nonneg k₀)
      _ = 4 * C := by
          field_simp [(Real.rpow_pos_of_pos hcard_pos (1 / q)).ne', (hω.pos k₀).ne']

/-! ### Lemma 3.6: Counterexample at Singleton Support and Sharp Interval Repair -/

/-- **Counterexample to Lemma 3.6** (`main.tex:368-370`): for the Kronecker delta
sequence $x = \delta_0$, $|x|$ is trivially monotone on $\mathrm{supp}\,x = \{0\}$, yet at $k = 0$,
$M_\alpha x(0) = 1 > 0 = 2 I_\alpha(|x|)(0)$. -/
theorem lemma_3_6_counterexample_singleton {α : ℝ} (hα1 : α < 1) :
    let x : ℤ → ℝ := fun k ↦ if k = 0 then 1 else 0
    (∀ i j : ℤ, x i ≠ 0 → x j ≠ 0 → i ≤ j → |x i| ≤ |x j|) ∧
      2 * discreteIntRieszPotential α (fun i ↦ |x i|) 0 <
        discreteIntFractionalMaximal α x 0 := by
  intro x
  refine ⟨fun i j hi hj _ ↦ ?_, ?_⟩
  · have hi0 : i = 0 := by by_contra h; exact hi (ite_eq_right h)
    have hj0 : j = 0 := by by_contra h; exact hj (ite_eq_right h)
    subst hi0; subst hj0; exact le_rfl
  · have hI0 : discreteIntRieszPotential α (fun i ↦ |x i|) 0 = 0 := by
      rw [discreteIntRieszPotential_def, tsum_eq_sum (s := {0}) fun i hi ↦ by
        simp only [Finset.mem_singleton] at hi; split_ifs; simp [x, hi]]
      simp
    have hM0 : 1 ≤ discreteIntFractionalMaximal α x 0 := by
      have hx_summ : Summable (fun k ↦ |x k|) :=
        summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
          simp only [Finset.mem_singleton] at hk; simp [x, hk]
      have hfin := discreteIntFractionalMaximalENorm_lt_top_of_summable hα1.le hx_summ 0
      have h0 := sum_abs_div_rpow_le_discreteIntFractionalMaximal (α := α) hfin 0
      simp only [discreteSymmInterval_zero, Finset.sum_singleton, Finset.card_singleton,
        Nat.cast_one, Real.one_rpow, div_one, x, ↓reduceIte, abs_one] at h0
      exact h0
    linarith

/-- Literal negation of **Lemma 3.6** (`main.tex:368-370`): monotonicity of
$|x|$ on $\mathrm{supp}\,x$ does not imply $M_\alpha x(k) \le 2 I_\alpha(|x|)(k)$ for all
$k \in \mathbb{Z}$. -/
theorem lemma_3_6_literal_false {α : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) :
    ¬ ∀ x : ℤ → ℝ,
      ((∀ i j : ℤ, x i ≠ 0 → x j ≠ 0 → i ≤ j → |x i| ≤ |x j|) ∨
       (∀ i j : ℤ, x i ≠ 0 → x j ≠ 0 → i ≤ j → |x j| ≤ |x i|)) →
      ∀ k : ℤ,
        discreteIntFractionalMaximal α x k ≤
          2 * discreteIntRieszPotential α (fun i ↦ |x i|) k := by
  intro hall
  obtain ⟨hmono, hlt⟩ := lemma_3_6_counterexample_singleton hα1
  exact not_le_of_gt hlt (hall _ (Or.inl hmono) 0)

/-- **Sharp repair of Lemma 3.6 (nondecreasing case)**: if $J = [a, b] \subset \mathbb{Z}$ has
$a < b$ and $x$ is supported in $J$ with $|x|$ nondecreasing on $J$, then $[a, b - 1]$ is
nonempty and $M_\alpha x(k) \le 2 I_\alpha(|x|)(k)$ holds for every $k \in [a, b - 1]$ (every
point of $J$ except the maximal endpoint $b$). -/
theorem lemma_3_6_repair_nondecreasing {α : ℝ} (hα1 : α < 1)
    {a b : ℤ} (hab : a < b) {x : ℤ → ℝ}
    (hsupp : ∀ i, i ∉ Finset.Icc a b → x i = 0)
    (hmono : ∀ i ∈ Finset.Icc a b, ∀ j ∈ Finset.Icc a b, i ≤ j → |x i| ≤ |x j|) :
    (Finset.Icc a (b - 1)).Nonempty ∧
      ∀ k ∈ Finset.Icc a (b - 1),
        discreteIntFractionalMaximal α x k ≤
          2 * discreteIntRieszPotential α (fun i ↦ |x i|) k := by
  refine ⟨⟨a, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩, fun k hk ↦ ?_⟩
  rw [Finset.mem_Icc] at hk
  have hx_summ : Summable (fun i ↦ |x i|) :=
    summable_of_ne_finset_zero (s := Finset.Icc a b) fun i hi ↦ by simp [hsupp i hi]
  have hfin := discreteIntFractionalMaximalENorm_lt_top_of_summable hα1.le hx_summ k
  rw [discreteIntFractionalMaximal_def]
  have hle_enn : discreteIntFractionalMaximalENorm α x k ≤
      ENNReal.ofReal (2 * discreteIntRieszPotential α (fun i ↦ |x i|) k) := by
    rw [discreteIntFractionalMaximalENorm_def]
    refine iSup_le fun N ↦ ENNReal.ofReal_le_ofReal ?_
    let S : Finset ℤ := discreteSymmInterval k N
    let I' : Finset ℤ := Finset.Icc (max a (k - (N : ℤ))) (min b (k + (N : ℤ)))
    have hI'_sub_J : I' ⊆ Finset.Icc a b := fun i hi ↦ by
      simp only [I', Finset.mem_Icc] at hi ⊢; omega
    have hI'_sub_S : I' ⊆ S := fun i hi ↦ by
      simp only [I', S, Finset.mem_Icc, mem_discreteSymmInterval] at hi ⊢; omega
    have hk_I' : k ∈ I' := by simp only [I', Finset.mem_Icc]; omega
    have hI'_card_le : I'.card ≤ S.card := Finset.card_le_card hI'_sub_S
    have hsum_eq : ∑ i ∈ S, |x i| = ∑ i ∈ I', |x i| := by
      refine (Finset.sum_subset hI'_sub_S fun i hiS hiI' ↦ ?_).symm
      rw [mem_discreteSymmInterval] at hiS
      have hiJ : i ∉ Finset.Icc a b := by
        simp only [I', Finset.mem_Icc] at hiI' ⊢; omega
      simp [hsupp i hiJ]
    have hcard_I'_pos : (0 : ℝ) < (I'.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨k, hk_I'⟩)
    have h1 : (∑ i ∈ S, |x i|) / (S.card : ℝ) ^ (1 - α) ≤
        (∑ i ∈ I', |x i|) / (I'.card : ℝ) ^ (1 - α) := by
      rw [hsum_eq]
      refine div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Real.rpow_pos_of_pos hcard_I'_pos _) ?_
      exact Real.rpow_le_rpow hcard_I'_pos.le (by exact_mod_cast hI'_card_le) (sub_pos.mpr hα1).le
    let u : ℤ := max a (k - (N : ℤ))
    let v : ℤ := min b (k + (N : ℤ))
    have huv : u ≤ v := by dsimp [u, v]; omega
    have hI'_eq : I' = Finset.Icc u v := rfl
    have h2 : (∑ i ∈ I', |x i|) / (I'.card : ℝ) ^ (1 - α) ≤
        2 * discreteIntRieszPotential α (fun i ↦ |x i|) k := by
      by_cases hkv : k < v
      · -- `v ∈ I' \ {k}` satisfies `|x k| ≤ |x v|`
        have hv_I' : v ∈ I'.erase k := Finset.mem_erase.mpr ⟨by omega, Finset.right_mem_Icc.mpr huv⟩
        have hx_k_le : |x k| ≤ ∑ i ∈ I'.erase k, |x i| :=
          (hmono k (hI'_sub_J hk_I') v (hI'_sub_J (Finset.right_mem_Icc.mpr huv)) (by omega)).trans
            (Finset.single_le_sum (f := fun i ↦ |x i|) (fun _ _ ↦ abs_nonneg _) hv_I')
        have hsum2 : ∑ i ∈ I', |x i| ≤ 2 * ∑ i ∈ I'.erase k, |x i| := by
          rw [← Finset.add_sum_erase I' _ hk_I']; linarith
        have hsub_J : I'.erase k ⊆ (Finset.Icc a b).erase k :=
          Finset.erase_subset_erase k hI'_sub_J
        rw [discreteIntRieszPotential_eq_sum_of_support
          (fun i hi ↦ by simp [hsupp i hi]) k]
        calc (∑ i ∈ I', |x i|) / (I'.card : ℝ) ^ (1 - α)
            ≤ (2 * ∑ i ∈ I'.erase k, |x i|) / (I'.card : ℝ) ^ (1 - α) :=
              div_le_div_of_nonneg_right hsum2 (Real.rpow_nonneg hcard_I'_pos.le _)
          _ = 2 * ∑ i ∈ I'.erase k, |x i| / (I'.card : ℝ) ^ (1 - α) := by
              rw [mul_div_assoc, Finset.sum_div]
          _ ≤ 2 * ∑ i ∈ I'.erase k, |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) zero_le_two
              have hi_ne : i ≠ k := (Finset.mem_erase.mp hi).1
              have hi_I' := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)
              refine div_le_div_of_nonneg_left (abs_nonneg _)
                (Real.rpow_pos_of_pos (Nat.cast_pos.mpr
                  (Int.natAbs_pos.mpr (sub_ne_zero.mpr hi_ne.symm))) _)
                (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (sub_pos.mpr hα1).le)
              rw [hI'_eq, Int.card_Icc]
              have habs : ((k - i).natAbs : ℤ) ≤ v + 1 - u := by
                have : ((k - i).natAbs : ℤ) = |k - i| := (Int.abs_eq_natAbs _).symm
                omega
              have htoNat : ((v + 1 - u).toNat : ℤ) = v + 1 - u := Int.toNat_of_nonneg (by omega)
              have habs_nat : (k - i).natAbs ≤ (v + 1 - u).toNat := by omega
              exact Nat.cast_le.mpr habs_nat
          _ ≤ 2 * ∑ i ∈ (Finset.Icc a b).erase k, |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_J fun _ _ _ ↦
                  div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) zero_le_two
      · -- `k = v ≤ b - 1`, so `k + 1 ∈ J \ {k}` satisfies `|x k| ≤ |x (k + 1)|`
        have hkv_eq : v = k := by omega
        let Kset : Finset ℤ := insert (k + 1) (I'.erase k)
        have hk1_not : k + 1 ∉ I'.erase k := by
          simp only [Finset.mem_erase, hI'_eq, Finset.mem_Icc]; omega
        have hK_sub : Kset ⊆ (Finset.Icc a b).erase k := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · rw [Finset.mem_erase, Finset.mem_Icc]; omega
          · exact Finset.erase_subset_erase k hI'_sub_J hi'
        have hk1_J : k + 1 ∈ Finset.Icc a b := by rw [Finset.mem_Icc]; omega
        have hx_k_le : |x k| ≤ |x (k + 1)| := hmono k (hI'_sub_J hk_I') (k + 1) hk1_J (by omega)
        have hsum_le : ∑ i ∈ I', |x i| ≤ ∑ i ∈ Kset, |x i| := by
          rw [← Finset.add_sum_erase I' _ hk_I', Finset.sum_insert hk1_not]
          linarith
        rw [discreteIntRieszPotential_eq_sum_of_support
          (fun i hi ↦ by simp [hsupp i hi]) k]
        calc (∑ i ∈ I', |x i|) / (I'.card : ℝ) ^ (1 - α)
            ≤ (∑ i ∈ Kset, |x i|) / (I'.card : ℝ) ^ (1 - α) :=
              div_le_div_of_nonneg_right hsum_le (Real.rpow_nonneg hcard_I'_pos.le _)
          _ = ∑ i ∈ Kset, |x i| / (I'.card : ℝ) ^ (1 - α) := Finset.sum_div _ _ _
          _ ≤ ∑ i ∈ Kset, |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi_ne : i ≠ k := (Finset.mem_erase.mp (hK_sub hi)).1
              refine div_le_div_of_nonneg_left (abs_nonneg _)
                (Real.rpow_pos_of_pos (Nat.cast_pos.mpr
                  (Int.natAbs_pos.mpr (sub_ne_zero.mpr hi_ne.symm))) _)
                (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (sub_pos.mpr hα1).le)
              rw [hI'_eq, Int.card_Icc]
              have habs : ((k - i).natAbs : ℤ) ≤ v + 1 - u := by
                have : ((k - i).natAbs : ℤ) = |k - i| := (Int.abs_eq_natAbs _).symm
                rcases Finset.mem_insert.mp hi with rfl | hi'
                · omega
                · have := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi')
                  omega
              have htoNat : ((v + 1 - u).toNat : ℤ) = v + 1 - u := Int.toNat_of_nonneg (by omega)
              have habs_nat : (k - i).natAbs ≤ (v + 1 - u).toNat := by omega
              exact Nat.cast_le.mpr habs_nat
          _ ≤ ∑ i ∈ (Finset.Icc a b).erase k, |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) :=
              Finset.sum_le_sum_of_subset_of_nonneg hK_sub fun _ _ _ ↦
                div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          _ ≤ 2 * ∑ i ∈ (Finset.Icc a b).erase k, |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) := by
              have hnn : 0 ≤ ∑ i ∈ (Finset.Icc a b).erase k,
                  |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) :=
                Finset.sum_nonneg fun _ _ ↦
                  div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              linarith
    exact h1.trans h2
  exact ((ENNReal.toReal_le_toReal hfin.ne ENNReal.ofReal_ne_top).mpr hle_enn).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg zero_le_two
      (discreteIntRieszPotential_nonneg (fun _ ↦ abs_nonneg _) k)))

/-- **Sharp repair of Lemma 3.6 (nonincreasing case)**: by reflection $j \mapsto -j$, if
$J = [a, b] \subset \mathbb{Z}$ has $a < b$ and $x$ is supported in $J$ with $|x|$ nonincreasing
on $J$, then $[a + 1, b]$ is nonempty and $M_\alpha x(k) \le 2 I_\alpha(|x|)(k)$ holds for every
$k \in [a + 1, b]$ (every point of $J$ except the minimal endpoint $a$). -/
theorem lemma_3_6_repair_nonincreasing {α : ℝ} (hα1 : α < 1)
    {a b : ℤ} (hab : a < b) {x : ℤ → ℝ}
    (hsupp : ∀ i, i ∉ Finset.Icc a b → x i = 0)
    (hmono : ∀ i ∈ Finset.Icc a b, ∀ j ∈ Finset.Icc a b, i ≤ j → |x j| ≤ |x i|) :
    (Finset.Icc (a + 1) b).Nonempty ∧
      ∀ k ∈ Finset.Icc (a + 1) b,
        discreteIntFractionalMaximal α x k ≤
          2 * discreteIntRieszPotential α (fun i ↦ |x i|) k := by
  refine ⟨⟨b, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩, fun k hk ↦ ?_⟩
  let y : ℤ → ℝ := fun j ↦ x (-j)
  have hsupp_y : ∀ i, i ∉ Finset.Icc (-b) (-a) → y i = 0 := fun i hi ↦ by
    dsimp [y]; apply hsupp
    rw [Finset.mem_Icc] at hi ⊢; omega
  have hmono_y : ∀ i ∈ Finset.Icc (-b) (-a), ∀ j ∈ Finset.Icc (-b) (-a), i ≤ j → |y i| ≤ |y j| := by
    intro i hi j hj hij
    rw [Finset.mem_Icc] at hi hj
    exact hmono (-j) (by rw [Finset.mem_Icc]; omega) (-i) (by rw [Finset.mem_Icc]; omega) (by omega)
  have hk_y : -k ∈ Finset.Icc (-b) (-a - 1) := by
    rw [Finset.mem_Icc] at hk ⊢; omega
  have hrep := (lemma_3_6_repair_nondecreasing hα1 (by omega : -b < -a) hsupp_y hmono_y).2
    (-k) hk_y
  have hMy : discreteIntFractionalMaximal α y (-k) = discreteIntFractionalMaximal α x k := by
    simp only [discreteIntFractionalMaximal_def, discreteIntFractionalMaximalENorm_def]
    congr 1
    refine iSup_congr fun N ↦ ?_
    have himg : discreteSymmInterval (-k) N =
        (discreteSymmInterval k N).map ⟨fun z ↦ -z, neg_injective⟩ := by
      ext z; simp only [mem_discreteSymmInterval, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hz; refine ⟨-z, by omega, by omega⟩
      · rintro ⟨w, hw, rfl⟩; omega
    rw [himg, Finset.card_map, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hsum_eq : ∑ z ∈ discreteSymmInterval k N, |y (-z)| =
        ∑ z ∈ discreteSymmInterval k N, |x z| :=
      Finset.sum_congr rfl fun z _ ↦ by simp [y]
    rw [hsum_eq]
  have hIy : discreteIntRieszPotential α (fun i ↦ |y i|) (-k) =
      discreteIntRieszPotential α (fun i ↦ |x i|) k := by
    simp only [discreteIntRieszPotential_def]
    let e : ℤ ≃ ℤ := Equiv.neg ℤ
    rw [← e.tsum_eq]
    refine tsum_congr fun i ↦ ?_
    simp only [e, Equiv.neg_apply, y, neg_inj, neg_neg]
    split_ifs with hik
    · rfl
    · have habs : ((-k - -i).natAbs : ℝ) = ((k - i).natAbs : ℝ) := by
        have h1 : ((-k - -i).natAbs : ℤ) = ((k - i).natAbs : ℤ) := by
          rw [← Int.abs_eq_natAbs, ← Int.abs_eq_natAbs, neg_sub_neg, abs_sub_comm]
        exact_mod_cast h1
      rw [habs]
  rwa [hMy, hIy] at hrep

/-! ### Theorem 3.5: Endpoint Characterization for $I_\alpha$ -/

private lemma riesz_kernel_summable_of_discreteA1q
    {α q : ℝ} (hα1 : α < 1) (hq : 1 / q = 1 - α)
    {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) (hA : IsDiscreteA1q q ω)
    {x : ℤ → ℝ} (hx : Summable (fun k ↦ |x k| * ω k)) (k : ℤ) :
    Summable
      (fun i : ℤ ↦ if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) := by
  have hq_pos : 0 < q := one_div_pos.mp (hq ▸ sub_pos.mpr hα1)
  have hterm_le : ∀ i : ℤ,
      (if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) ≤
        ((3 : ℝ) ^ (1 - α) * discreteA1qNorm q ω / ω k) * (|x i| * ω i) := by
    intro i
    split_ifs with hik
    · exact mul_nonneg (by positivity [one_le_discreteA1qNorm hA, hω.pos k])
        (mul_nonneg (abs_nonneg _) (hω.nonneg i))
    · let R : ℕ := (k - i).natAbs
      have hR_pos : 1 ≤ R := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hik))
      let S : Finset ℤ := discreteSymmInterval k R
      have hkS : k ∈ S := self_mem_discreteSymmInterval k R
      have hiS : i ∈ S := by
        rw [mem_discreteSymmInterval_iff_abs, abs_sub_comm, Int.abs_eq_natAbs]
      have hA1q := hA.term_le_norm (isDiscreteInterval_discreteSymmInterval k R) hiS
      have hS_ge : (ω k) ^ q ≤ ∑ j ∈ S, (ω j) ^ q :=
        Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (hω.nonneg j) _) hkS
      have hcard_le : (S.card : ℝ) ≤ 3 * (R : ℝ) := by
        rw [card_discreteSymmInterval]; push_cast
        have : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR_pos
        linarith
      have hcard_pos : (0 : ℝ) < (S.card : ℝ) :=
        Nat.cast_pos.mpr (discreteSymmInterval_nonempty k R).card_pos
      have hw_le : ω k / (S.card : ℝ) ^ (1 / q) ≤
          ((∑ j ∈ S, (ω j) ^ q) / (S.card : ℝ)) ^ (1 / q) := by
        rw [Real.div_rpow (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hω.nonneg j) _)
          hcard_pos.le]
        refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hcard_pos.le _)
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hω.nonneg k) _) hS_ge
          (one_div_nonneg.mpr hq_pos.le)
        rwa [← Real.rpow_mul (hω.nonneg k), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
          at hpow
      have hinv_le : (ω i)⁻¹ ≤ discreteA1qNorm q ω * (3 * (R : ℝ)) ^ (1 - α) / ω k := by
        have h1 : (ω k / (S.card : ℝ) ^ (1 / q)) * (ω i)⁻¹ ≤ discreteA1qNorm q ω :=
          (mul_le_mul_of_nonneg_right hw_le (inv_nonneg.mpr (hω.nonneg i))).trans hA1q
        have hcard_rpow : (S.card : ℝ) ^ (1 / q) ≤ (3 * (R : ℝ)) ^ (1 - α) := by
          rw [hq]; exact Real.rpow_le_rpow hcard_pos.le hcard_le (sub_pos.mpr hα1).le
        rw [div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos hcard_pos _)] at h1
        rw [le_div_iff₀ (hω.pos k), mul_comm]
        calc ω k * (ω i)⁻¹ ≤ discreteA1qNorm q ω * (S.card : ℝ) ^ (1 / q) := h1
          _ ≤ discreteA1qNorm q ω * (3 * (R : ℝ)) ^ (1 - α) :=
              mul_le_mul_of_nonneg_left hcard_rpow
                (zero_le_one.trans (one_le_discreteA1qNorm hA))
      calc |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)
          = (|x i| * ω i) * ((ω i)⁻¹ / (R : ℝ) ^ (1 - α)) := by
            dsimp [R]; field_simp [(hω.pos i).ne']
        _ ≤ (|x i| * ω i) * ((discreteA1qNorm q ω * (3 * (R : ℝ)) ^ (1 - α) / ω k) /
              (R : ℝ) ^ (1 - α)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hinv_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
              (mul_nonneg (abs_nonneg _) (hω.nonneg i))
        _ = ((3 : ℝ) ^ (1 - α) * discreteA1qNorm q ω / ω k) * (|x i| * ω i) := by
            rw [Real.mul_rpow zero_le_three (Nat.cast_nonneg _)]
            field_simp [(Real.rpow_pos_of_pos (Nat.cast_pos.mpr hR_pos) (1 - α)).ne',
              (hω.pos k).ne']
  exact Summable.of_nonneg_of_le (fun i ↦ by
    split_ifs <;> [exact le_rfl; exact div_nonneg (abs_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)]) hterm_le (hx.mul_left _)

private lemma abs_discreteIntRieszPotential_le (α : ℝ) (x : ℤ → ℝ) (k : ℤ)
    (hsum : Summable
      (fun i : ℤ ↦ if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α))) :
    |discreteIntRieszPotential α x k| ≤
      ∑' i : ℤ, if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) := by
  have hnorm : Summable
      (fun i : ℤ ↦ ‖if i = k then (0 : ℝ) else x i / ((k - i).natAbs : ℝ) ^ (1 - α)‖) := by
    refine hsum.congr fun i ↦ ?_
    split_ifs
    · simp
    · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  rw [discreteIntRieszPotential_def]
  refine (norm_tsum_le_tsum_norm hnorm).trans_eq (tsum_congr fun i ↦ ?_)
  split_ifs
  · simp
  · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

/-- **Theorem 3.5** (`main.tex:360-365`): let $0 < \alpha < 1$ and
$1/q = 1 - \alpha$. Then $\omega \in \mathcal{A}(1, q)(\mathbb{Z})$ if and only if $I_\alpha$ is
bounded from $\ell^1_\omega(\mathbb{Z})$ to $\ell^{q, \mathrm{weak}}_{\omega^q}(\mathbb{Z})$. -/
theorem theorem_3_5_discreteA1q_iff_riesz_weak
    {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : 1 / q = 1 - α)
    {ω : ℤ → ℝ} (hω : IsDiscreteWeight ω) :
    IsDiscreteA1q q ω ↔
      ∃ C > 0, ∀ x : ℤ → ℝ,
        Summable (fun k ↦ |x k| * ω k) →
        (∀ k : ℤ, Summable
          (fun i : ℤ ↦ if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α))) ∧
        ∀ a > 0,
          discreteWeightMeasure (fun k ↦ (ω k) ^ q)
              {k : ℤ | a < |discreteIntRieszPotential α x k|} ^ (1 / q) ≤
            ENNReal.ofReal (C / a * ∑' k : ℤ, |x k| * ω k) := by
  have hq_pos : 0 < q := one_div_pos.mp (hq ▸ sub_pos.mpr hα1)
  have hq1 : 1 < q := by
    have hdiff : 1 / q < 1 := by linarith
    simpa only [one_div_one_div] using one_lt_one_div (one_div_pos.mpr hq_pos) hdiff
  constructor
  · intro hA
    have hv : IsDiscreteA1 (fun k ↦ (ω k) ^ q) := (isDiscreteA1q_iff_rpow hq1 hω).mp hA
    obtain ⟨C₁, hC₁0, hC₁⟩ :=
      discreteIntRieszPotential_weak_le_maximal hα0 hα1 hq_pos hv.isDiscreteAInfty
    let C₂ : ℝ := 2 * discreteA1qNorm q ω
    have hC₂0 : 0 < C₂ := by
      dsimp [C₂]; linarith [one_le_discreteA1qNorm hA]
    have hC₂ : ∀ {x : ℤ → ℝ}, Summable (fun k ↦ |x k| * ω k) → ∀ (t : ℝ), 0 < t →
        ENNReal.ofReal t * (discreteWeightMeasure (fun k ↦ (ω k) ^ q)
          {k : ℤ | ENNReal.ofReal t < discreteIntFractionalMaximalENorm α x k}) ^ (1 / q) ≤
          ENNReal.ofReal (C₂ * ∑' k : ℤ, |x k| * ω k) :=
      fun hx t ht ↦ discreteIntFractionalMaximal_weak_one_q hα0 hα1 hq hω hA hx ht
    refine ⟨C₁ * C₂, mul_pos hC₁0 hC₂0, fun x hx ↦
      ⟨riesz_kernel_summable_of_discreteA1q hα1 hq hω hA hx, fun a ha ↦ ?_⟩⟩
    · -- Weak `(1, q)` bound via truncation `y_N = |x| 1_{S_{0, N}}` and monotone convergence
      let v : ℤ → ℝ := fun k ↦ (ω k) ^ q
      let y : ℕ → ℤ → ℝ := fun N i ↦ if i ∈ discreteSymmInterval 0 N then |x i| else 0
      have hy_supp : ∀ N i, i ∉ discreteSymmInterval 0 N → y N i = 0 := fun N i hi ↦ by
        dsimp [y]; simp [hi]
      have hy_summ_abs : ∀ N, Summable (fun i ↦ |y N i|) := fun N ↦
        summable_of_ne_finset_zero (s := discreteSymmInterval 0 N) fun i hi ↦ by
          simp [hy_supp N i hi]
      have hy_summ_w : ∀ N, Summable (fun i ↦ |y N i| * ω i) := fun N ↦
        summable_of_ne_finset_zero (s := discreteSymmInterval 0 N) fun i hi ↦ by
          simp [hy_supp N i hi]
      have htrunc : ∀ N : ℕ,
          discreteWeightMeasure v
              {k : ℤ | a < |discreteIntRieszPotential α (y N) k|} ^ (1 / q) ≤
            ENNReal.ofReal (C₁ * C₂ / a * ∑' k : ℤ, |x k| * ω k) := by
        intro N
        have h1 : ENNReal.ofReal a *
            discreteWeightMeasure v
              {k : ℤ | a < |discreteIntRieszPotential α (y N) k|} ^ (1 / q) ≤
            discreteWeakLpENorm q v (discreteIntRieszPotential α (y N)) := by
          rw [discreteWeakLpENorm_def]
          exact le_iSup₂_of_le a ha le_rfl
        have h2 := hC₁ (y N) (hy_summ_abs N)
        have hM_weak : discreteWeakLpENorm q v (discreteIntFractionalMaximal α (y N)) ≤
            ENNReal.ofReal (C₂ * ∑' k : ℤ, |y N k| * ω k) := by
          rw [discreteWeakLpENorm_def]
          refine iSup₂_le fun lam hlam ↦ ?_
          have hsub_M : {k : ℤ | lam < |discreteIntFractionalMaximal α (y N) k|} ⊆
              {k : ℤ | ENNReal.ofReal lam < discreteIntFractionalMaximalENorm α (y N) k} := by
            intro k hk
            rw [Set.mem_ofPred_eq, abs_of_nonneg (discreteIntFractionalMaximal_nonneg α (y N) k),
              discreteIntFractionalMaximal_def] at hk
            have hfin :=
              discreteIntFractionalMaximalENorm_lt_top_of_summable hα1.le (hy_summ_abs N) k
            exact (ENNReal.ofReal_lt_iff_lt_toReal hlam.le hfin.ne).mpr hk
          have hmeas_le := ENNReal.rpow_le_rpow
            (measure_mono (μ := discreteWeightMeasure v) hsub_M) (one_div_nonneg.mpr hq_pos.le)
          exact (mul_le_mul_right hmeas_le _).trans (hC₂ (hy_summ_w N) lam hlam)
        have hy_tsum_le : ∑' k : ℤ, |y N k| * ω k ≤ ∑' k : ℤ, |x k| * ω k := by
          refine (hy_summ_w N).tsum_le_tsum (fun k ↦ ?_) hx
          dsimp [y]; split_ifs
          · rw [abs_abs]
          · rw [abs_zero, zero_mul]; exact mul_nonneg (abs_nonneg _) (hω.nonneg k)
        have hcomb : ENNReal.ofReal a *
            discreteWeightMeasure v
              {k : ℤ | a < |discreteIntRieszPotential α (y N) k|} ^ (1 / q) ≤
            ENNReal.ofReal a * ENNReal.ofReal (C₁ * C₂ / a * ∑' k : ℤ, |x k| * ω k) := by
          refine (h1.trans (h2.trans (mul_le_mul_right hM_weak _))).trans ?_
          rw [← ENNReal.ofReal_mul hC₁0.le, ← ENNReal.ofReal_mul ha.le]
          refine ENNReal.ofReal_le_ofReal ?_
          calc C₁ * (C₂ * ∑' k : ℤ, |y N k| * ω k)
              ≤ C₁ * (C₂ * ∑' k : ℤ, |x k| * ω k) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_tsum_le hC₂0.le) hC₁0.le
            _ = a * (C₁ * C₂ / a * ∑' k : ℤ, |x k| * ω k) := by field_simp [ha.ne']
        exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ha).ne'
          ENNReal.ofReal_ne_top).mp hcomb
      let E_N : ℕ → Set ℤ := fun N ↦ {k : ℤ | a < |discreteIntRieszPotential α (y N) k|}
      have hE_mono : Monotone E_N := by
        intro M N hMN k hk
        rw [Set.mem_ofPred_eq] at hk ⊢
        have hnn_M : 0 ≤ discreteIntRieszPotential α (y M) k :=
          discreteIntRieszPotential_nonneg (fun i ↦ by dsimp [y]; split_ifs <;> positivity) k
        have hnn_N : 0 ≤ discreteIntRieszPotential α (y N) k :=
          discreteIntRieszPotential_nonneg (fun i ↦ by dsimp [y]; split_ifs <;> positivity) k
        rw [abs_of_nonneg hnn_M] at hk
        rw [abs_of_nonneg hnn_N]
        have hsummM : Summable
            (fun i : ℤ ↦ if i = k then (0 : ℝ) else y M i / ((k - i).natAbs : ℝ) ^ (1 - α)) :=
          summable_of_ne_finset_zero (s := discreteSymmInterval 0 M) fun i hi ↦ by
            simp [hy_supp M i hi]
        have hsummN : Summable
            (fun i : ℤ ↦ if i = k then (0 : ℝ) else y N i / ((k - i).natAbs : ℝ) ^ (1 - α)) :=
          summable_of_ne_finset_zero (s := discreteSymmInterval 0 N) fun i hi ↦ by
            simp [hy_supp N i hi]
        refine hk.trans_le (hsummM.tsum_le_tsum (fun i ↦ ?_) hsummN)
        split_ifs with hik
        · exact le_rfl
        · refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          dsimp [y]; split_ifs with hM hN
          · exact le_rfl
          · exact False.elim (hN (discreteSymmInterval_mono 0 hMN hM))
          · exact abs_nonneg _
          · exact le_rfl
      have hE_cov : {k : ℤ | a < |discreteIntRieszPotential α x k|} ⊆ ⋃ N : ℕ, E_N N := by
        intro k hk
        rw [Set.mem_ofPred_eq] at hk
        have hsum_k := riesz_kernel_summable_of_discreteA1q hα1 hq hω hA hx k
        have hle_tsum := abs_discreteIntRieszPotential_le α x k hsum_k
        let L : ℝ := ∑' i : ℤ, if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)
        have hδ : 0 < L - a := by dsimp [L]; linarith
        obtain ⟨G, hG⟩ := (Metric.tendsto_nhds.1 hsum_k.hasSum (L - a) hδ).exists
        let N : ℕ := G.sup (fun i ↦ i.natAbs)
        rw [Set.mem_iUnion]
        refine ⟨N, ?_⟩
        rw [Set.mem_ofPred_eq]
        have hnn_N : 0 ≤ discreteIntRieszPotential α (y N) k :=
          discreteIntRieszPotential_nonneg (fun i ↦ by dsimp [y]; split_ifs <;> positivity) k
        rw [abs_of_nonneg hnn_N]
        have hG_sub : G ⊆ discreteSymmInterval 0 N := fun i hiG ↦ by
          rw [mem_discreteSymmInterval_iff_abs, sub_zero]
          have h1 : i.natAbs ≤ N := Finset.le_sup (f := fun j ↦ j.natAbs) hiG
          have habs : ((i.natAbs : ℤ)) = |i| := (Int.abs_eq_natAbs i).symm
          omega
        have hS_eq : discreteIntRieszPotential α (y N) k =
            ∑ i ∈ discreteSymmInterval 0 N,
              if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α) := by
          rw [discreteIntRieszPotential_def,
            tsum_eq_sum (s := discreteSymmInterval 0 N) fun i hi ↦ by simp [hy_supp N i hi]]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hyi : y N i = |x i| := by dsimp [y]; split_ifs; rfl
          split_ifs <;> simp [hyi]
        have hG_le : ∑ i ∈ G, (if i = k then (0 : ℝ) else |x i| / ((k - i).natAbs : ℝ) ^ (1 - α)) ≤
            discreteIntRieszPotential α (y N) k := by
          rw [hS_eq]
          exact Finset.sum_le_sum_of_subset_of_nonneg hG_sub fun i _ _ ↦ by
            split_ifs
            · exact le_rfl
            · exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        rw [Real.dist_eq, abs_lt] at hG
        change -(L - a) < _ - L ∧ _ - L < L - a at hG
        dsimp only at hG
        calc a = L - (L - a) := by ring
          _ < ∑ b ∈ G, if b = k then (0 : ℝ) else |x b| / ((k - b).natAbs : ℝ) ^ (1 - α) := by
              linarith [hG.1]
          _ ≤ discreteIntRieszPotential α (y N) k := hG_le
      have hsup_meas : discreteWeightMeasure v {k : ℤ | a < |discreteIntRieszPotential α x k|} ≤
          ⨆ N : ℕ, discreteWeightMeasure v (E_N N) :=
        (measure_mono hE_cov).trans_eq (hE_mono.measure_iUnion (μ := discreteWeightMeasure v))
      have hmon : Monotone (fun z : ℝ≥0∞ ↦ z ^ (1 / q)) :=
        fun _ _ hab ↦ ENNReal.rpow_le_rpow hab (one_div_nonneg.mpr hq_pos.le)
      exact (ENNReal.rpow_le_rpow hsup_meas (one_div_nonneg.mpr hq_pos.le)).trans
        ((hmon.map_iSup_of_continuousAt ENNReal.continuous_rpow_const.continuousAt
          (ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq_pos))).le.trans (iSup_le htrunc))
  · -- Sufficiency: test `x = δ_{k₀}` on `S = S_{m, N}`
    rintro ⟨C, hC0, hweak⟩
    rw [isDiscreteA1q_iff_symmInterval hq1 hω]
    refine ⟨1 + 2 * C, by positivity, fun m N k₀ hk₀ ↦ ?_⟩
    let S : Finset ℤ := discreteSymmInterval m N
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) :=
      Nat.cast_pos.mpr (discreteSymmInterval_nonempty m N).card_pos
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hk₀_eq : k₀ = m := by simpa [S] using hk₀
      subst hk₀_eq
      simp only [discreteSymmInterval_zero, Finset.sum_singleton, Finset.card_singleton,
        Nat.cast_one, div_one]
      rw [← Real.rpow_mul (hω.nonneg k₀), mul_one_div_cancel hq_pos.ne', Real.rpow_one,
        mul_inv_cancel₀ (hω.pos k₀).ne']
      linarith
    · let x : ℤ → ℝ := fun k ↦ if k = k₀ then 1 else 0
      have hx_summ : Summable (fun k ↦ |x k| * ω k) :=
        summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ by
          simp only [Finset.mem_singleton] at hk; simp [x, hk]
      have hx_tsum : ∑' k : ℤ, |x k| * ω k = ω k₀ := by
        rw [tsum_eq_sum (s := {k₀}) fun k hk ↦ by
          simp only [Finset.mem_singleton] at hk; simp [x, hk]]
        simp [x]
      let a : ℝ := (1 / 2 : ℝ) * ((S.card : ℝ) ^ (-(1 - α)))
      have ha : 0 < a := by positivity
      have hsub : ((S.erase k₀ : Finset ℤ) : Set ℤ) ⊆
          {k : ℤ | a < |discreteIntRieszPotential α x k|} := by
        intro k hk
        rw [Finset.mem_coe, Finset.mem_erase] at hk
        rw [Set.mem_ofPred_eq]
        have hIk : discreteIntRieszPotential α x k = 1 / ((k - k₀).natAbs : ℝ) ^ (1 - α) := by
          rw [discreteIntRieszPotential_def, tsum_eq_sum (s := {k₀}) fun i hi ↦ by
            simp only [Finset.mem_singleton] at hi; split_ifs with hik
            · rfl
            · simp [x, hi]]
          simp [x, hk.1.symm]
        rw [hIk, abs_of_nonneg (by positivity)]
        have hdist_le : ((k - k₀).natAbs : ℝ) ≤ (S.card : ℝ) := by
          rw [card_discreteSymmInterval]; push_cast
          have hk' := mem_discreteSymmInterval.mp hk.2
          have hk₀' := mem_discreteSymmInterval.mp hk₀
          have habs : ((k - k₀).natAbs : ℤ) ≤ 2 * (N : ℤ) + 1 := by
            have : ((k - k₀).natAbs : ℤ) = |k - k₀| := (Int.abs_eq_natAbs _).symm
            omega
          exact_mod_cast habs
        have hdist_pos : (0 : ℝ) < ((k - k₀).natAbs : ℝ) :=
          Nat.cast_pos.mpr (Int.natAbs_pos.mpr (sub_ne_zero.mpr hk.1))
        have hpow_le : ((k - k₀).natAbs : ℝ) ^ (1 - α) ≤ (S.card : ℝ) ^ (1 - α) :=
          Real.rpow_le_rpow hdist_pos.le hdist_le (sub_pos.mpr hα1).le
        have hge : (1 : ℝ) / (S.card : ℝ) ^ (1 - α) ≤ 1 / ((k - k₀).natAbs : ℝ) ^ (1 - α) :=
          div_le_div_of_nonneg_left zero_le_one
            (Real.rpow_pos_of_pos hdist_pos _) hpow_le
        have hlt : a < (1 : ℝ) / (S.card : ℝ) ^ (1 - α) := by
          dsimp [a]; rw [Real.rpow_neg hcard_pos.le, one_div ((S.card : ℝ) ^ (1 - α))]
          linarith [inv_pos.mpr (Real.rpow_pos_of_pos hcard_pos (1 - α))]
        exact hlt.trans_le hge
      have hmeas_erase : discreteWeightMeasure (fun k ↦ (ω k) ^ q)
          ((S.erase k₀ : Finset ℤ) : Set ℤ) =
          ENNReal.ofReal (∑ k ∈ S.erase k₀, (ω k) ^ q) :=
        discreteWeightMeasure_coe_finset fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _
      have h1 := (ENNReal.rpow_le_rpow (measure_mono hsub) (one_div_nonneg.mpr hq_pos.le)).trans
        ((hweak x hx_summ).2 a ha)
      rw [hmeas_erase, ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _)
        (one_div_nonneg.mpr hq_pos.le), hx_tsum,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (div_nonneg hC0.le ha.le) (hω.nonneg k₀))] at h1
      have hratio : C / a * ω k₀ = 2 * C * (S.card : ℝ) ^ (1 / q) * ω k₀ := by
        dsimp [a]; rw [hq, div_eq_mul_inv, mul_inv, Real.rpow_neg hcard_pos.le, inv_inv]; ring
      rw [hratio] at h1
      have hsplit_sum : ∑ k ∈ S, (ω k) ^ q = (ω k₀) ^ q + ∑ k ∈ S.erase k₀, (ω k) ^ q :=
        (Finset.add_sum_erase S (fun k ↦ (ω k) ^ q) hk₀).symm
      have h1_le_card : (1 : ℝ) ≤ (S.card : ℝ) := by
        rw [card_discreteSymmInterval]; push_cast
        linarith [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN]
      have hfull_le : (∑ k ∈ S, (ω k) ^ q) ^ (1 / q) ≤
          (1 + 2 * C) * (S.card : ℝ) ^ (1 / q) * ω k₀ := by
        have hsum_bound : ∑ k ∈ S, (ω k) ^ q ≤
            ((1 + 2 * C) * (S.card : ℝ) ^ (1 / q) * ω k₀) ^ q := by
          have herase_q : ∑ k ∈ S.erase k₀, (ω k) ^ q ≤
              (2 * C * (S.card : ℝ) ^ (1 / q) * ω k₀) ^ q := by
            have hp := Real.rpow_le_rpow
              (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _) _)
              h1 hq_pos.le
            rwa [← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _),
              one_div_mul_cancel hq_pos.ne', Real.rpow_one] at hp
          have hk₀_q : (ω k₀) ^ q ≤ (1 * (S.card : ℝ) ^ (1 / q) * ω k₀) ^ q := by
            rw [one_mul, Real.mul_rpow (Real.rpow_nonneg hcard_pos.le _) (hω.nonneg k₀),
              ← Real.rpow_mul hcard_pos.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
            exact le_mul_of_one_le_left (Real.rpow_nonneg (hω.nonneg k₀) _) h1_le_card
          have hadd_rpow : (1 * (S.card : ℝ) ^ (1 / q) * ω k₀) ^ q +
              (2 * C * (S.card : ℝ) ^ (1 / q) * ω k₀) ^ q ≤
              ((1 + 2 * C) * (S.card : ℝ) ^ (1 / q) * ω k₀) ^ q := by
            rw [Real.mul_rpow (by positivity) (hω.nonneg k₀),
              Real.mul_rpow (by positivity) (hω.nonneg k₀),
              Real.mul_rpow (by positivity) (hω.nonneg k₀),
              Real.mul_rpow zero_le_one (Real.rpow_nonneg hcard_pos.le _),
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hcard_pos.le _),
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hcard_pos.le _)]
            have hrpow_add : (1 : ℝ) ^ q + (2 * C) ^ q ≤ (1 + 2 * C) ^ q :=
              Real.add_rpow_le_rpow_add zero_le_one (by positivity) hq1.le
            calc (1 : ℝ) ^ q * ((S.card : ℝ) ^ (1 / q)) ^ q * (ω k₀) ^ q +
                  (2 * C) ^ q * ((S.card : ℝ) ^ (1 / q)) ^ q * (ω k₀) ^ q
                = ((1 : ℝ) ^ q + (2 * C) ^ q) * ((S.card : ℝ) ^ (1 / q)) ^ q * (ω k₀) ^ q := by
                    ring
              _ ≤ (1 + 2 * C) ^ q * ((S.card : ℝ) ^ (1 / q)) ^ q * (ω k₀) ^ q := by
                    gcongr
                    exact Real.rpow_nonneg (hω.nonneg k₀) q
          linarith
        have hpow := Real.rpow_le_rpow
          (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.nonneg k) _)
          hsum_bound (one_div_nonneg.mpr hq_pos.le)
        rwa [← Real.rpow_mul (by positivity [hω.nonneg k₀]),
          mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hpow
      calc ((∑ j ∈ S, (ω j) ^ q) / (S.card : ℝ)) ^ (1 / q) * (ω k₀)⁻¹
          = ((∑ j ∈ S, (ω j) ^ q) ^ (1 / q) / (S.card : ℝ) ^ (1 / q)) * (ω k₀)⁻¹ := by
            rw [Real.div_rpow (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (hω.nonneg j) _)
              hcard_pos.le]
        _ ≤ (((1 + 2 * C) * (S.card : ℝ) ^ (1 / q) * ω k₀) / (S.card : ℝ) ^ (1 / q)) *
              (ω k₀)⁻¹ := by
            gcongr
            exact inv_nonneg.mpr (hω.nonneg k₀)
        _ = 1 + 2 * C := by
            field_simp [(Real.rpow_pos_of_pos hcard_pos (1 / q)).ne', (hω.pos k₀).ne']

end

end Papers.arxiv_2412_19402
