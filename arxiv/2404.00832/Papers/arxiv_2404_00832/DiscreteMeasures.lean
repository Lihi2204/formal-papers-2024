module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Weis, "A note on faces of convex
   sets", arXiv:2404.00832 (v1), https://arxiv.org/abs/2404.00832. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00832.Defs
public import Papers.arxiv_2404_00832.FaceGenerated
public import Papers.arxiv_2404_00832.FacePartition
public import Papers.arxiv_2404_00832.ProbabilityMeasures
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Data.PNat.Interval
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith

/-!
# Faces of Spaces of Discrete Probability Measures on $\ell^1(\mathbb{N}^+, \mathbb{R})$

Formalizes Section 11 (`\label{sec:example-countable}`, lines 1563–1746) of Stephan Weis,
*A note on faces of convex sets* (`arXiv:2404.00832v1`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), indexing $\mathbb{N} = \{1, 2, \dots\}$
by `ℕ+`.
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology Convex

namespace Papers.arxiv_2404_00832

/-- Discrete measurable space on positive natural numbers `ℕ+`. -/
scoped instance instMeasurableSpacePNat : MeasurableSpace ℕ+ := ⊤
scoped instance instMeasurableSingletonClassPNat : MeasurableSingletonClass ℕ+ := ⟨fun _ ↦ trivial⟩
open scoped Papers.arxiv_2404_00832

section DiscreteMeasures

local notation "Seq1" => lp (fun _ : ℕ+ ↦ ℝ) 1

private lemma lp1_norm_eq_tsum_abs (p : Seq1) : ‖p‖ = ∑' n : ℕ+, |p n| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num)]; simp [Real.norm_eq_abs]

private lemma lp1_summable (p : Seq1) : Summable (⇑p) := (lp.memℓp p).summable_of_one

private lemma lp1_norm_eq_tsum_of_nonneg {p : Seq1} (hp : ∀ n : ℕ+, 0 ≤ p n) :
    ‖p‖ = ∑' n : ℕ+, p n := by
  rw [lp1_norm_eq_tsum_abs]; exact tsum_congr fun n ↦ abs_of_nonneg (hp n)

private lemma pnat_succ_le_iff (n m : ℕ+) : n + 1 ≤ m ↔ n < m := by
  rw [← PNat.coe_le_coe, ← PNat.coe_lt_coe, PNat.add_coe, PNat.one_coe]; omega

/-- The simplex $\Delta_{\mathbb{N}^+} \subset \ell^1(\mathbb{N}^+, \mathbb{R})$ of nonnegative
sequences summing to $1$, with positive integers $\mathbb{N} = \{1, 2, \dots\}$ indexed by `ℕ+`. -/
@[expose] def pmfSimplex : Set Seq1 := {p | (∀ n : ℕ+, 0 ≤ p n) ∧ ‖p‖ = 1}
theorem pmfSimplex_def : pmfSimplex = {p : Seq1 | (∀ n : ℕ+, 0 ≤ p n) ∧ ‖p‖ = 1} := rfl
@[simp] theorem mem_pmfSimplex {p : Seq1} :
    p ∈ pmfSimplex ↔ (∀ n : ℕ+, 0 ≤ p n) ∧ ‖p‖ = 1 := Iff.rfl

theorem tsum_eq_one_of_mem_pmfSimplex {p : Seq1} (hp : p ∈ pmfSimplex) : ∑' n : ℕ+, p n = 1 := by
  rw [← lp1_norm_eq_tsum_of_nonneg hp.1, hp.2]

theorem mem_pmfSimplex_iff_tsum {p : Seq1} :
    p ∈ pmfSimplex ↔ (∀ n : ℕ+, 0 ≤ p n) ∧ ∑' n : ℕ+, p n = 1 :=
  ⟨fun hp ↦ ⟨hp.1, tsum_eq_one_of_mem_pmfSimplex hp⟩,
   fun ⟨h0, hsum⟩ ↦ ⟨h0, by rwa [lp1_norm_eq_tsum_of_nonneg h0]⟩⟩

/-- $\Delta_{\mathbb{N}^+}$ is convex in $\ell^1(\mathbb{N}^+, \mathbb{R})$. -/
theorem convex_pmfSimplex : Convex ℝ pmfSimplex := by
  intro p hp q hq a b ha hb hab; rw [mem_pmfSimplex_iff_tsum] at hp hq ⊢
  refine ⟨fun n ↦ add_nonneg (mul_nonneg ha (hp.1 n)) (mul_nonneg hb (hq.1 n)), ?_⟩
  change ∑' n : ℕ+, (a * p n + b * q n) = 1
  rw [Summable.tsum_add ((lp1_summable p).mul_left a) ((lp1_summable q).mul_left b),
    tsum_mul_left, tsum_mul_left, hp.2, hq.2]; linarith

/-- $\Delta_{\mathbb{N}^+}$ is norm-closed in $\ell^1(\mathbb{N}^+, \mathbb{R})$. -/
theorem isClosed_pmfSimplex : IsClosed pmfSimplex := by
  have heq : pmfSimplex = (⋂ n : ℕ+, {p : Seq1 | 0 ≤ p n}) ∩ {p | ‖p‖ = 1} := by
    ext p; simp [mem_pmfSimplex]
  rw [heq]; exact (isClosed_iInter fun n ↦ isClosed_le continuous_const
    (lp.evalCLM ℝ (fun _ : ℕ+ ↦ ℝ) 1 n).continuous).inter
    (isClosed_eq continuous_norm continuous_const)

/-- The support $\mathrm{spt}(p) = \{n \in \mathbb{N}^+ \mid p(n) > 0\}$. -/
@[expose] def pmfSupport (p : Seq1) : Set ℕ+ := {n | 0 < p n}
theorem pmfSupport_def (p : Seq1) : pmfSupport p = {n | 0 < p n} := rfl
@[simp] theorem mem_pmfSupport {p : Seq1} {n : ℕ+} : n ∈ pmfSupport p ↔ 0 < p n := Iff.rfl

private lemma pmfSupport_subset_iff_eq_zero {p : Seq1} (hp : ∀ n : ℕ+, 0 ≤ p n) (I : Set ℕ+) :
    pmfSupport p ⊆ I ↔ ∀ n ∉ I, p n = 0 :=
  ⟨fun h n hnI ↦ le_antisymm (not_lt.mp fun hpos ↦ hnI (h hpos)) (hp n),
   fun h n hn ↦ by by_contra hnI; have := h n hnI; change 0 < p n at hn; linarith⟩

/-! ### Canonical affine isometric bijection with `ProbabilityMeasure ℕ+` -/

private lemma measureReal_eq_tsum_indicator (μ : ProbabilityMeasure ℕ+) (A : Set ℕ+) :
    Summable (A.indicator fun n : ℕ+ ↦ (μ : Measure ℕ+).real {n}) ∧
      ∑' n : ℕ+, A.indicator (fun n : ℕ+ ↦ (μ : Measure ℕ+).real {n}) n =
        (μ : Measure ℕ+).real A := by
  let m : Measure ℕ+ := (μ : Measure ℕ+).restrict A
  have htsum : ∑' n : ℕ+, m {n} = (μ : Measure ℕ+) A := by
    have h1 : ∑' n : ℕ+, m {n} = m Set.univ := by
      rw [← Set.iUnion_of_singleton ℕ+,
        measure_iUnion (fun _ _ hij ↦ Set.disjoint_singleton.mpr hij)
          (fun _ ↦ measurableSet_singleton _)]
    rw [h1]; simp [m, Measure.restrict_apply MeasurableSet.univ]
  have hreal_eq : (fun n : ℕ+ ↦ m.real {n}) =
      A.indicator (fun n : ℕ+ ↦ (μ : Measure ℕ+).real {n}) := by
    ext n; by_cases hnA : n ∈ A
    · simp [m, measureReal_def, Measure.restrict_apply (measurableSet_singleton n), hnA]
    · simp [m, measureReal_def, Measure.restrict_apply (measurableSet_singleton n),
        (Set.disjoint_singleton_left.mpr hnA).inter_eq, hnA]
  refine ⟨hreal_eq ▸ ENNReal.summable_toReal (htsum ▸ measure_ne_top _ A), ?_⟩
  rw [← hreal_eq]; simp only [measureReal_def]
  rw [← ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top m {n}), htsum]

/-- Canonical bijection sending `μ : ProbabilityMeasure ℕ+` to `n ↦ (μ : Measure ℕ+).real {n}`
in $\Delta_{\mathbb{N}^+}$. -/
@[expose] def probMeasureToPmf (μ : ProbabilityMeasure ℕ+) : pmfSimplex :=
  ⟨⟨fun n : ℕ+ ↦ (μ : Measure ℕ+).real {n}, by
    change Memℓp (fun n : ℕ+ ↦ (μ : Measure ℕ+).real {n}) 1; rw [memℓp_gen_iff (by norm_num)]
    simpa [Real.norm_eq_abs, abs_of_nonneg (measureReal_nonneg (μ := (μ : Measure ℕ+)))] using
      (measureReal_eq_tsum_indicator μ Set.univ).1⟩,
   mem_pmfSimplex_iff_tsum.mpr ⟨fun _ ↦ measureReal_nonneg, by
     simpa [measureReal_def] using (measureReal_eq_tsum_indicator μ Set.univ).2⟩⟩

@[simp] theorem probMeasureToPmf_apply (μ : ProbabilityMeasure ℕ+) (n : ℕ+) :
    (probMeasureToPmf μ : Seq1) n = (μ : Measure ℕ+).real {n} := rfl

/-- `probMeasureToPmf` is a bijection from `ProbabilityMeasure ℕ+` onto $\Delta_{\mathbb{N}^+}$. -/
theorem probMeasureToPmf_bijective : Function.Bijective probMeasureToPmf := by
  refine ⟨fun μ ν h ↦ ProbabilityMeasure.toMeasure_injective (Measure.ext fun A _ ↦ ?_), fun p ↦ ?_⟩
  · have hpt : ∀ n : ℕ+, (μ : Measure ℕ+).real {n} = (ν : Measure ℕ+).real {n} := fun n ↦
      congrArg (fun x : pmfSimplex ↦ (x : Seq1) n) h
    have hreal : (μ : Measure ℕ+).real A = (ν : Measure ℕ+).real A := by
      rw [← (measureReal_eq_tsum_indicator μ A).2, ← (measureReal_eq_tsum_indicator ν A).2]
      congr 1 with n; simp [Set.indicator, hpt n]
    simpa [measureReal_def, ENNReal.toReal_eq_toReal_iff, measure_ne_top] using hreal
  · let m : Measure ℕ+ := Measure.sum fun n : ℕ+ ↦ ENNReal.ofReal (p.1 n) • Measure.dirac n
    have hm_apply : ∀ A : Set ℕ+,
        m A = ∑' n : ℕ+, A.indicator (fun k ↦ ENNReal.ofReal (p.1 k)) n := fun A ↦ by
      rw [Measure.sum_apply_of_countable]; congr 1 with n; by_cases hnA : n ∈ A <;> simp [hnA]
    have hm_univ : m Set.univ = 1 := by
      rw [hm_apply Set.univ]; simp only [Set.indicator_univ]
      rw [← ENNReal.ofReal_tsum_of_nonneg p.2.1 (lp1_summable p.1),
        tsum_eq_one_of_mem_pmfSimplex p.2, ENNReal.ofReal_one]
    refine ⟨⟨m, ⟨hm_univ⟩⟩, Subtype.ext (lp.ext (funext fun k ↦ ?_))⟩
    change (m {k}).toReal = p.1 k
    rw [hm_apply {k}, tsum_eq_single k (fun n hnk ↦
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hnk) _),
      Set.indicator_of_mem (Set.mem_singleton k), ENNReal.toReal_ofReal (p.2.1 k)]

/-- `probMeasureToPmf` preserves convex combinations. -/
theorem probMeasureToPmf_affine (μ ν : ProbabilityMeasure ℕ+) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (probMeasureToPmf ⟨a.toNNReal • (μ : Measure ℕ+) + b.toNNReal • (ν : Measure ℕ+),
      isProbabilityMeasure_convexCombo μ ν ha hb hab⟩ : Seq1) =
      a • (probMeasureToPmf μ : Seq1) + b • (probMeasureToPmf ν : Seq1) := by
  ext n
  have hf1 : (a.toNNReal • (μ : Measure ℕ+)) {n} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ {n})
  have hf2 : (b.toNNReal • (ν : Measure ℕ+)) {n} ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ {n})
  change ((a.toNNReal • (μ : Measure ℕ+) + b.toNNReal • (ν : Measure ℕ+)) {n}).toReal =
    a * ((μ : Measure ℕ+) {n}).toReal + b * ((ν : Measure ℕ+) {n}).toReal
  rw [add_apply, ENNReal.toReal_add hf1 hf2, smul_apply, smul_apply, ENNReal.smul_def,
    ENNReal.smul_def, smul_eq_mul, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.coe_toReal, Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb]

/-- `probMeasureToPmf` is an isometry between total variation distance and the $\ell^1$-norm. -/
theorem tvDist_eq_norm_probMeasureToPmf_sub (μ ν : ProbabilityMeasure ℕ+) :
    2 * sSup {|(μ : Measure ℕ+).real A - (ν : Measure ℕ+).real A| | A : Set ℕ+} =
      ‖(probMeasureToPmf μ : Seq1) - (probMeasureToPmf ν : Seq1)‖ := by
  let p : Seq1 := probMeasureToPmf μ; let q : Seq1 := probMeasureToPmf ν
  let d : ℕ+ → ℝ := fun n ↦ p n - q n
  have hd_sum : Summable d := (lp1_summable p).sub (lp1_summable q)
  have hnorm : ‖p - q‖ = ∑' n : ℕ+, |d n| := lp1_norm_eq_tsum_abs (p - q)
  have hdiff_A : ∀ A : Set ℕ+,
      (μ : Measure ℕ+).real A - (ν : Measure ℕ+).real A = ∑' n : ℕ+, A.indicator d n := fun A ↦ by
    obtain ⟨hsμ, heqμ⟩ := measureReal_eq_tsum_indicator μ A
    obtain ⟨hsν, heqν⟩ := measureReal_eq_tsum_indicator ν A
    rw [← heqμ, ← heqν, ← Summable.tsum_sub hsμ hsν]
    congr 1 with n; by_cases hnA : n ∈ A <;> simp [d, p, q, hnA]
  have hcomp_sum : ∀ A : Set ℕ+,
      (∑' n : ℕ+, A.indicator d n) + (∑' n : ℕ+, Aᶜ.indicator d n) = 0 := fun A ↦ by
    rw [← Summable.tsum_add (hd_sum.indicator A) (hd_sum.indicator Aᶜ)]
    simp_rw [fun n : ℕ+ ↦ show A.indicator d n + Aᶜ.indicator d n = d n by
      by_cases hnA : n ∈ A <;> simp [hnA]]
    rw [Summable.tsum_sub (lp1_summable p) (lp1_summable q),
      tsum_eq_one_of_mem_pmfSimplex (probMeasureToPmf μ).2,
      tsum_eq_one_of_mem_pmfSimplex (probMeasureToPmf ν).2, sub_self]
  let S : Set ℝ := {|(μ : Measure ℕ+).real A - (ν : Measure ℕ+).real A| | A : Set ℕ+}
  have hS_ne : S.Nonempty := ⟨|(μ : Measure ℕ+).real ∅ - (ν : Measure ℕ+).real ∅|, ∅, rfl⟩
  have hS_ub : ∀ x ∈ S, x ≤ ‖p - q‖ / 2 := by
    rintro _ ⟨A, rfl⟩; rw [le_div_iff₀ (by norm_num), mul_comm, hnorm, hdiff_A A]
    have hcomp_abs : |∑' n : ℕ+, Aᶜ.indicator d n| = |∑' n : ℕ+, A.indicator d n| := by
      rw [show (∑' n : ℕ+, Aᶜ.indicator d n) = -(∑' n : ℕ+, A.indicator d n) by
        linarith [hcomp_sum A], abs_neg]
    have h1 : |∑' n : ℕ+, A.indicator d n| ≤ ∑' n : ℕ+, |A.indicator d n| := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hd_sum.indicator A).norm
    have h2 : |∑' n : ℕ+, Aᶜ.indicator d n| ≤ ∑' n : ℕ+, |Aᶜ.indicator d n| := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hd_sum.indicator Aᶜ).norm
    have hsum_abs : (∑' n : ℕ+, |A.indicator d n|) + (∑' n : ℕ+, |Aᶜ.indicator d n|) =
        ∑' n : ℕ+, |d n| := by
      rw [← Summable.tsum_add (hd_sum.indicator A).abs (hd_sum.indicator Aᶜ).abs]
      congr 1 with n; by_cases hnA : n ∈ A <;> simp [hnA]
    linarith
  refine le_antisymm (by linarith [csSup_le hS_ne hS_ub]) ?_
  let A₀ : Set ℕ+ := {n : ℕ+ | 0 ≤ d n}
  have hA₀_val : |(μ : Measure ℕ+).real A₀ - (ν : Measure ℕ+).real A₀| =
      ∑' n : ℕ+, A₀.indicator d n := by
    rw [hdiff_A A₀, abs_of_nonneg (tsum_nonneg fun n ↦ by by_cases hn : 0 ≤ d n <;> simp [A₀, hn])]
  have hnorm_eq : ‖p - q‖ = 2 * ∑' n : ℕ+, A₀.indicator d n := by
    rw [hnorm]; have hsplit : (∑' n : ℕ+, |d n|) =
        (∑' n : ℕ+, A₀.indicator d n) - (∑' n : ℕ+, A₀ᶜ.indicator d n) := by
      rw [← Summable.tsum_sub (hd_sum.indicator A₀) (hd_sum.indicator A₀ᶜ)]
      congr 1 with n; by_cases hn : 0 ≤ d n
      · simp [A₀, hn, abs_of_nonneg hn]
      · push Not at hn; simp [A₀, not_le.mpr hn, abs_of_neg hn]
    linarith [hcomp_sum A₀]
  linarith [le_csSup ⟨‖p - q‖ / 2, hS_ub⟩ ⟨A₀, rfl⟩]

/-! ### Support-restricted faces $\Delta_I$ and $\Delta_{I,\mathrm{fin}}$ -/

/-- The face $\Delta_I = \{p \in \Delta_{\mathbb{N}^+} \mid \mathrm{spt}(p) \subseteq I\}$. -/
@[expose] def pmfFaceOfSupport (I : Set ℕ+) : Set Seq1 := {p ∈ pmfSimplex | pmfSupport p ⊆ I}
theorem pmfFaceOfSupport_def (I : Set ℕ+) :
    pmfFaceOfSupport I = {p ∈ pmfSimplex | pmfSupport p ⊆ I} := rfl
@[simp] theorem mem_pmfFaceOfSupport {I : Set ℕ+} {p : Seq1} :
    p ∈ pmfFaceOfSupport I ↔ p ∈ pmfSimplex ∧ pmfSupport p ⊆ I := Iff.rfl

/-- The face $\Delta_{I,\mathrm{fin}} = \{p \in \Delta_I \mid \mathrm{spt}(p)\text{ finite}\}$. -/
@[expose] def pmfFinFaceOfSupport (I : Set ℕ+) : Set Seq1 :=
  {p ∈ pmfFaceOfSupport I | (pmfSupport p).Finite}
theorem pmfFinFaceOfSupport_def (I : Set ℕ+) :
    pmfFinFaceOfSupport I = {p ∈ pmfFaceOfSupport I | (pmfSupport p).Finite} := rfl
@[simp] theorem mem_pmfFinFaceOfSupport {I : Set ℕ+} {p : Seq1} :
    p ∈ pmfFinFaceOfSupport I ↔ p ∈ pmfFaceOfSupport I ∧ (pmfSupport p).Finite := Iff.rfl

lemma single_mem_pmfFaceOfSupport {I : Set ℕ+} {n : ℕ+} (hnI : n ∈ I) :
    lp.single 1 n (1 : ℝ) ∈ pmfFaceOfSupport I := by
  refine ⟨⟨fun m ↦ ?_, by simp [lp.norm_single]⟩, fun m hm ↦ ?_⟩
  · rcases eq_or_ne m n with rfl | hmn <;> simp [lp.single_apply, Pi.single_eq_of_ne, *]
  · simp only [mem_pmfSupport, lp.single_apply] at hm
    rcases eq_or_ne m n with rfl | hmn
    · exact hnI
    · simp [Pi.single_eq_of_ne hmn] at hm

/-- $\Delta_I$ is norm-closed in $\ell^1(\mathbb{N}^+, \mathbb{R})$ for every
$I \subseteq \mathbb{N}^+$. -/
theorem isClosed_pmfFaceOfSupport (I : Set ℕ+) : IsClosed (pmfFaceOfSupport I) := by
  have heq : pmfFaceOfSupport I = pmfSimplex ∩ ⋂ n ∈ Iᶜ, {p : Seq1 | p n = 0} := by
    ext p; simp only [mem_pmfFaceOfSupport, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_ofPred_eq, and_congr_right_iff]
    exact fun hp ↦ pmfSupport_subset_iff_eq_zero hp.1 I
  rw [heq]; exact isClosed_pmfSimplex.inter (isClosed_biInter fun n _ ↦
    isClosed_eq (lp.evalCLM ℝ (fun _ : ℕ+ ↦ ℝ) 1 n).continuous continuous_const)

/-! ### Lemma `\label{lem:faces-pmf}`: faces generated by a point in $\Delta_{\mathbb{N}^+}$ -/

/-- **Lemma (`\label{lem:faces-pmf}`, part 1)**: for $p \in \Delta_{\mathbb{N}^+}$,
$F_{\Delta_{\mathbb{N}^+}}(p) = \{q \in \Delta_{\mathrm{spt}(p)} \mid \exists c \ge 0,\;
\forall n \in \mathrm{spt}(p),\; q(n)/p(n) \le c\}$. -/
theorem faceGen_pmfSimplex_eq {p : Seq1} (hp : p ∈ pmfSimplex) :
    faceGen pmfSimplex p =
      {q ∈ pmfFaceOfSupport (pmfSupport p) |
        ∃ c : ℝ, 0 ≤ c ∧ ∀ n ∈ pmfSupport p, q n / p n ≤ c} := by
  rw [faceGen_eq_radialSet convex_pmfSimplex hp]
  ext q; simp only [mem_radialSet, Set.mem_ofPred_eq, mem_pmfFaceOfSupport]; refine ⟨?_, ?_⟩
  · rintro ⟨hq, ε, hε, hr⟩
    refine ⟨⟨hq, ?_⟩, (1 + ε) / ε, div_nonneg (by linarith) hε.le, fun n hn ↦ ?_⟩
    · rw [pmfSupport_subset_iff_eq_zero hq.1]; intro n hnp
      have hrn : 0 ≤ p n + ε * (p n - q n) := hr.1 n
      rw [le_antisymm (not_lt.mp hnp) (hp.1 n)] at hrn; exact le_antisymm (by nlinarith) (hq.1 n)
    · have hrn : 0 ≤ p n + ε * (p n - q n) := hr.1 n; rw [div_le_div_iff₀ hn hε]; nlinarith
  · rintro ⟨⟨hq, hsupp⟩, c, _, hbd⟩
    have hc1 : 0 < c + 1 := by linarith
    set ε : ℝ := 1 / (c + 1); have hε : 0 < ε := div_pos zero_lt_one hc1
    refine ⟨hq, ε, hε, mem_pmfSimplex_iff_tsum.mpr ⟨fun n ↦ ?_, ?_⟩⟩
    · change 0 ≤ p n + ε * (p n - q n); by_cases hn : n ∈ pmfSupport p
      · have hqn : q n ≤ c * p n := (div_le_iff₀ hn).mp (hbd n hn)
        have hεq : ε * q n ≤ p n := by rw [div_mul_eq_mul_div, div_le_iff₀ hc1]; nlinarith [hp.1 n]
        linarith [hp.1 n, mul_nonneg hε.le (hp.1 n)]
      · simp [le_antisymm (not_lt.mp hn) (hp.1 n),
          (pmfSupport_subset_iff_eq_zero hq.1 (pmfSupport p)).mp hsupp n hn]
    · change ∑' n : ℕ+, (p n + ε * (p n - q n)) = 1
      rw [Summable.tsum_add (lp1_summable p) (((lp1_summable p).sub (lp1_summable q)).mul_left ε),
        tsum_mul_left, Summable.tsum_sub (lp1_summable p) (lp1_summable q),
        tsum_eq_one_of_mem_pmfSimplex hp, tsum_eq_one_of_mem_pmfSimplex hq]; ring

/-- `BddAbove` phrasing of `faceGen_pmfSimplex_eq` (Lemma `\label{lem:faces-pmf}`, part 1). -/
theorem faceGen_pmfSimplex_eq_bddAbove {p : Seq1} (hp : p ∈ pmfSimplex) :
    faceGen pmfSimplex p =
      {q ∈ pmfFaceOfSupport (pmfSupport p) |
        BddAbove ((fun n : ℕ+ ↦ q n / p n) '' pmfSupport p)} := by
  rw [faceGen_pmfSimplex_eq hp]; ext q; simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  exact fun _ ↦ ⟨fun ⟨c, _, hc⟩ ↦ ⟨c, by rintro _ ⟨n, hn, rfl⟩; exact hc n hn⟩,
    fun ⟨c₀, hc₀⟩ ↦ ⟨max c₀ 0, le_max_right _ _,
      fun n hn ↦ (hc₀ ⟨n, hn, rfl⟩).trans (le_max_left _ _)⟩⟩

/-- **Lemma (`\label{lem:faces-pmf}`, part 2)**: for $p \in \Delta_{\mathbb{N}^+}$,
$\mathrm{rai}(F_{\Delta_{\mathbb{N}^+}}(p)) = \{q \in F_{\Delta_{\mathbb{N}^+}}(p) \mid
\exists c > 0,\; \forall n \in \mathrm{spt}(p),\; c \le q(n)/p(n)\}$. -/
theorem rai_faceGen_pmfSimplex_eq {p : Seq1} (hp : p ∈ pmfSimplex) :
    rai (faceGen pmfSimplex p) =
      {q ∈ faceGen pmfSimplex p | ∃ c : ℝ, 0 < c ∧ ∀ n ∈ pmfSupport p, c ≤ q n / p n} := by
  ext q; simp only [Set.mem_ofPred_eq]
  refine ⟨fun hqrai ↦ ⟨rai_subset _ hqrai, ?_⟩, fun ⟨hqF, c, hcpos, hlow⟩ ↦ ?_⟩
  · have hq : q ∈ pmfSimplex := faceGen_subset convex_pmfSimplex hp (rai_subset _ hqrai)
    have hpFq : p ∈ faceGen pmfSimplex q :=
      (faceGen_eq_of_mem_rai convex_pmfSimplex
        (isConvexFace_faceGen convex_pmfSimplex hp) hqrai) ▸ mem_faceGen_self pmfSimplex p
    rw [faceGen_pmfSimplex_eq hq] at hpFq; obtain ⟨⟨_, hpsupp⟩, C, _, hC⟩ := hpFq
    have hne_supp : (pmfSupport p).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hp0 : ∀ n : ℕ+, p n = 0 := fun n ↦ le_antisymm
        (not_lt.mp fun hpos ↦ by have : n ∈ pmfSupport p := hpos; simp [hempty] at this) (hp.1 n)
      have h1 := tsum_eq_one_of_mem_pmfSimplex hp; simp [hp0] at h1
    obtain ⟨n₀, hn₀⟩ := hne_supp; have hq₀ : 0 < q n₀ := hpsupp hn₀
    have hCpos : 0 < C := by linarith [hC n₀ hq₀, div_pos hn₀ hq₀]
    refine ⟨1 / C, div_pos zero_lt_one hCpos, fun n hn ↦ ?_⟩
    rw [div_le_div_iff₀ hCpos hn, one_mul, mul_comm]
    exact (div_le_iff₀ (hpsupp hn)).mp (hC n (hpsupp hn))
  · have hq : q ∈ pmfSimplex := faceGen_subset convex_pmfSimplex hp hqF
    have hpFq : p ∈ faceGen pmfSimplex q := by
      rw [faceGen_pmfSimplex_eq hq]
      refine ⟨⟨hp, fun n hn ↦ lt_of_lt_of_le (mul_pos hcpos hn)
        ((le_div_iff₀ hn).mp (hlow n hn))⟩, 1 / c, div_nonneg zero_le_one hcpos.le, fun n hnq ↦ ?_⟩
      by_cases hnp : n ∈ pmfSupport p
      · have hle : c * p n ≤ q n := (le_div_iff₀ hnp).mp (hlow n hnp)
        rw [div_le_div_iff₀ hnq hcpos, one_mul]; linarith
      · rw [le_antisymm (not_lt.mp hnp) (hp.1 n), zero_div]; exact div_nonneg zero_le_one hcpos.le
    rw [Subset.antisymm (faceGen_subset_of_mem (isConvexFace_faceGen convex_pmfSimplex hq) hpFq)
      (faceGen_subset_of_mem (isConvexFace_faceGen convex_pmfSimplex hp) hqF)]
    exact mem_rai_faceGen convex_pmfSimplex hq

/-! ### Example `\label{ex:faceI}`: faces $\Delta_I$ and $\Delta_{I,\mathrm{fin}}$ -/

/-- **Example (`\label{ex:faceI}`, part 1)**: $\Delta_I$ is a convex face of
$\Delta_{\mathbb{N}^+}$. -/
theorem isConvexFace_pmfFaceOfSupport (I : Set ℕ+) :
    Set.IsConvexFace pmfSimplex (pmfFaceOfSupport I) := by
  refine Set.isConvexFace_iff.mpr ⟨?_, ⟨fun _ h ↦ h.1, ?_⟩⟩
  · intro p hp q hq a b ha hb hab
    refine ⟨convex_pmfSimplex hp.1 hq.1 ha hb hab, ?_⟩
    rw [pmfSupport_subset_iff_eq_zero (convex_pmfSimplex hp.1 hq.1 ha hb hab).1]
    intro n hnI; change a * p n + b * q n = 0
    simp [(pmfSupport_subset_iff_eq_zero hp.1.1 I).mp hp.2 n hnI,
      (pmfSupport_subset_iff_eq_zero hq.1.1 I).mp hq.2 n hnI]
  · intro p hp q hq r hr hrseg; obtain ⟨a, b, ha, hb, _, rfl⟩ := hrseg
    refine ⟨hp, ?_⟩; rw [pmfSupport_subset_iff_eq_zero hp.1]; intro n hnI
    have hrn : (a • p + b • q) n = 0 := (pmfSupport_subset_iff_eq_zero hr.1.1 I).mp hr.2 n hnI
    change a * p n + b * q n = 0 at hrn
    have ha_p : a * p n = 0 := by linarith [mul_nonneg ha.le (hp.1 n), mul_nonneg hb.le (hq.1 n)]
    exact (mul_eq_zero.mp ha_p).resolve_left ha.ne'

/-- **Example (`\label{ex:faceI}`, part 2)**: $\Delta_{I,\mathrm{fin}}$ is a convex face of
$\Delta_{\mathbb{N}^+}$. -/
theorem isConvexFace_pmfFinFaceOfSupport (I : Set ℕ+) :
    Set.IsConvexFace pmfSimplex (pmfFinFaceOfSupport I) := by
  refine Set.isConvexFace_iff.mpr ⟨?_, ⟨fun _ h ↦ h.1.1, ?_⟩⟩
  · intro p hp q hq a b ha hb hab
    refine ⟨(isConvexFace_pmfFaceOfSupport I).convex hp.1 hq.1 ha hb hab,
      (hp.2.union hq.2).subset fun n hn ↦ ?_⟩
    change 0 < a * p n + b * q n at hn; by_contra hnot; rw [Set.mem_union, not_or] at hnot
    simp [le_antisymm (not_lt.mp hnot.1) (hp.1.1.1 n),
      le_antisymm (not_lt.mp hnot.2) (hq.1.1.1 n)] at hn
  · intro p hp q hq r hr hrseg; obtain ⟨a, b, ha, hb, _, rfl⟩ := hrseg
    refine ⟨(isConvexFace_pmfFaceOfSupport I).isExtreme.left_mem_of_mem_openSegment
      hp hq hr.1 ⟨a, b, ha, hb, by linarith, rfl⟩, hr.2.subset fun n hn ↦ ?_⟩
    change 0 < a * p n + b * q n; linarith [mul_pos ha hn, mul_nonneg hb.le (hq.1 n)]

private def pnatTailSum (p : Seq1) (n : ℕ+) : ℝ :=
  ∑' m : ℕ+, (Set.Ici n).indicator (fun k ↦ |p k|) m

private lemma pnatTailSum_eq_tsum_of_nonneg {p : Seq1} (hp : ∀ n : ℕ+, 0 ≤ p n) (n : ℕ+) :
    pnatTailSum p n = ∑' m : ℕ+, (Set.Ici n).indicator (⇑p) m := by
  simp only [pnatTailSum]; congr 1 with m; by_cases hnm : n ≤ m <;> simp [hnm, abs_of_nonneg (hp m)]

private lemma pnatTailSum_pos_of_infinite {p : Seq1} (hp : ∀ n : ℕ+, 0 ≤ p n)
    (hinf : (pmfSupport p).Infinite) (n : ℕ+) : 0 < pnatTailSum p n := by
  have hex : ∃ m ∈ pmfSupport p, n ≤ m := by
    by_contra! hlt; exact hinf ((Set.finite_Iio n).subset fun m hm ↦ hlt m hm)
  obtain ⟨m, hm, hnm⟩ := hex; rw [pnatTailSum_eq_tsum_of_nonneg hp]
  exact lt_of_lt_of_le (by simpa [Set.indicator_of_mem (Set.mem_Ici.mpr hnm)] using hm)
    (((lp1_summable p).indicator _).le_tsum m fun k _ ↦ Set.indicator_nonneg (fun j _ ↦ hp j) k)

private lemma tendsto_pnatTailSum_zero {p : Seq1} (hp : p ∈ pmfSimplex) :
    Tendsto (pnatTailSum p) atTop (𝓝 0) := by
  have hs_nat : Summable (fun k : ℕ ↦ p (Nat.succPNat k)) :=
    ((Equiv.summable_iff OrderIso.pnatIsoNat.symm.toEquiv).mpr (lp1_summable p)).congr fun _ ↦ rfl
  have hsum_nat : (∑' k : ℕ, p (Nat.succPNat k)) = 1 := by
    simpa [OrderIso.pnatIsoNat_symm_apply] using
      (Equiv.tsum_eq OrderIso.pnatIsoNat.symm.toEquiv (⇑p)).trans
        (tsum_eq_one_of_mem_pmfSimplex hp)
  have hsub1 : Tendsto (fun N : ℕ ↦ 1 - ∑ k ∈ Finset.range N, p (Nat.succPNat k)) atTop (𝓝 0) := by
    simpa [hsum_nat] using (tendsto_const_nhds (x := (1 : ℝ))).sub hs_nat.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_nhds] at hsub1 ⊢; intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hsub1 ε hε)
  refine Filter.eventually_atTop.mpr ⟨Nat.succPNat N, fun n hn ↦ ?_⟩
  have hNle : N ≤ (n : ℕ) - 1 := by have : N + 1 ≤ (n : ℕ) := hn; omega
  have hfin : (∑ k ∈ Finset.range ((n : ℕ) - 1), p (Nat.succPNat k)) =
      ∑' m : ℕ+, (Set.Iio n).indicator (⇑p) m := by
    rw [← Equiv.tsum_eq OrderIso.pnatIsoNat.symm.toEquiv (fun m ↦ (Set.Iio n).indicator (⇑p) m),
      tsum_eq_sum (s := Finset.range ((n : ℕ) - 1))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < (n : ℕ) - 1 := Finset.mem_range.mp hk
      have hlt : Nat.succPNat k < n := by rw [← PNat.coe_lt_coe]; dsimp [Nat.succPNat]; omega
      exact (Set.indicator_of_mem (Set.mem_Iio.mpr hlt) (⇑p)).symm
    · intro k hk; have hge : (n : ℕ) - 1 ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
      have hnot : ¬(Nat.succPNat k < n) := by rw [← PNat.coe_lt_coe]; dsimp [Nat.succPNat]; omega
      exact Set.indicator_of_notMem (Set.mem_Iio.not.mpr hnot) (⇑p)
  have hsplit : (∑ k ∈ Finset.range ((n : ℕ) - 1), p (Nat.succPNat k)) + pnatTailSum p n = 1 := by
    rw [hfin, pnatTailSum_eq_tsum_of_nonneg hp.1,
      ← Summable.tsum_add ((lp1_summable p).indicator _) ((lp1_summable p).indicator _)]
    have hind : ∀ m : ℕ+, (Set.Iio n).indicator (⇑p) m + (Set.Ici n).indicator (⇑p) m = p m := by
      intro m; by_cases hm : m < n
      · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hm),
          Set.indicator_of_notMem (Set.mem_Ici.not.mpr (not_le.mpr hm)), add_zero]
      · rw [Set.indicator_of_notMem (Set.mem_Iio.not.mpr hm),
          Set.indicator_of_mem (Set.mem_Ici.mpr (not_lt.mp hm)), zero_add]
    simp_rw [hind]; exact tsum_eq_one_of_mem_pmfSimplex hp
  rw [show pnatTailSum p n = 1 - ∑ k ∈ Finset.range ((n : ℕ) - 1), p (Nat.succPNat k) by linarith]
  exact hN ((n : ℕ) - 1) hNle

private lemma sum_range_abs_div_sqrt_tail (p : Seq1) (N : ℕ) :
    (∑ k ∈ Finset.range N, |p (Nat.succPNat k)| /
      |Real.sqrt (pnatTailSum p (Nat.succPNat k)) +
        Real.sqrt (pnatTailSum p (Nat.succPNat k + 1))|) =
      Real.sqrt (pnatTailSum p 1) - Real.sqrt (pnatTailSum p (Nat.succPNat N)) := by
  induction N with
  | zero => simp [Nat.succPNat]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]; set n : ℕ+ := Nat.succPNat N
    have hsucc : n + 1 = Nat.succPNat (N + 1) := Subtype.ext (by dsimp [n, Nat.succPNat]; rfl)
    rw [← hsucc]; suffices hstep : |p n| / |Real.sqrt (pnatTailSum p n) +
        Real.sqrt (pnatTailSum p (n + 1))| =
        Real.sqrt (pnatTailSum p n) - Real.sqrt (pnatTailSum p (n + 1)) by rw [hstep]; ring
    by_cases hden : Real.sqrt (pnatTailSum p n) + Real.sqrt (pnatTailSum p (n + 1)) = 0
    · have hs1 : Real.sqrt (pnatTailSum p n) = 0 := by
        linarith [Real.sqrt_nonneg (pnatTailSum p n), Real.sqrt_nonneg (pnatTailSum p (n + 1))]
      have hs2 : Real.sqrt (pnatTailSum p (n + 1)) = 0 := by linarith
      rw [hs1, hs2, add_zero, abs_zero, div_zero, sub_self]
    · have hpos : 0 < Real.sqrt (pnatTailSum p n) + Real.sqrt (pnatTailSum p (n + 1)) :=
        lt_of_le_of_ne (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hden)
      have hsub : pnatTailSum p n - pnatTailSum p (n + 1) = |p n| := by
        simp only [pnatTailSum]
        rw [← Summable.tsum_sub ((lp1_summable p).abs.indicator _)
          ((lp1_summable p).abs.indicator _), tsum_eq_single n]
        · simp [Set.mem_Ici.mpr le_rfl, (pnat_succ_le_iff n n).not.mpr (lt_irrefl n)]
        · intro m hmn; by_cases hnm : n ≤ m
          · have hlt : n < m := lt_of_le_of_ne hnm (Ne.symm hmn)
            simp [Set.mem_Ici.mpr hnm, Set.mem_Ici.mpr ((pnat_succ_le_iff n m).mpr hlt)]
          · have hnot2 : ¬(n + 1 ≤ m) := (pnat_succ_le_iff n m).not.mpr fun hlt ↦ hnm hlt.le
            simp [hnm, hnot2]
      have hr1 : 0 ≤ pnatTailSum p n :=
        tsum_nonneg fun m ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) m
      have hr2 : 0 ≤ pnatTailSum p (n + 1) :=
        tsum_nonneg fun m ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) m
      rw [abs_of_pos hpos, ← hsub,
        show pnatTailSum p n - pnatTailSum p (n + 1) =
          (Real.sqrt (pnatTailSum p n) - Real.sqrt (pnatTailSum p (n + 1))) *
            (Real.sqrt (pnatTailSum p n) + Real.sqrt (pnatTailSum p (n + 1))) by
          nlinarith [Real.sq_sqrt hr1, Real.sq_sqrt hr2],
        mul_div_cancel_right₀ _ hpos.ne']

/-- The explicit tail-sum construction $p_H(n) = p(n)/(\sqrt{r_n} + \sqrt{r_{n+1}})$ from
Example `\label{ex:faceI}`. -/
def tailSplitPmf (p : Seq1) : Seq1 :=
  ⟨fun n : ℕ+ ↦ p n / (Real.sqrt (pnatTailSum p n) + Real.sqrt (pnatTailSum p (n + 1))), by
    change Memℓp (fun n : ℕ+ ↦
      p n / (Real.sqrt (pnatTailSum p n) + Real.sqrt (pnatTailSum p (n + 1)))) 1
    rw [memℓp_gen_iff (by norm_num), ← Equiv.summable_iff OrderIso.pnatIsoNat.symm.toEquiv]
    let f : ℕ → ℝ := fun k ↦ |p (Nat.succPNat k)| /
      |Real.sqrt (pnatTailSum p (Nat.succPNat k)) +
        Real.sqrt (pnatTailSum p (Nat.succPNat k + 1))|
    refine (summable_of_sum_range_le (f := f) (fun _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _))
      (c := Real.sqrt (pnatTailSum p 1)) fun N ↦ ?_).congr fun k ↦ ?_
    · dsimp [f]; rw [sum_range_abs_div_sqrt_tail p N]
      linarith [Real.sqrt_nonneg (pnatTailSum p (Nat.succPNat N))]
    · simp [f, Function.comp_apply, OrderIso.pnatIsoNat_symm_apply, Real.norm_eq_abs,
        ENNReal.toReal_one]⟩

/-- For $p \in \Delta_{\mathbb{N}^+}$ with infinite support, `tailSplitPmf p` belongs to
$\Delta_{\mathbb{N}^+}$ and has the same support as $p$. -/
theorem tailSplitPmf_mem_pmfSimplex {p : Seq1} (hp : p ∈ pmfSimplex)
    (hinf : (pmfSupport p).Infinite) :
    tailSplitPmf p ∈ pmfSimplex ∧ pmfSupport (tailSplitPmf p) = pmfSupport p := by
  have hr_pos := pnatTailSum_pos_of_infinite hp.1 hinf
  have hden_pos : ∀ n : ℕ+, 0 < Real.sqrt (pnatTailSum p n) + Real.sqrt (pnatTailSum p (n + 1)) :=
    fun n ↦ add_pos (Real.sqrt_pos.mpr (hr_pos n)) (Real.sqrt_pos.mpr (hr_pos (n + 1)))
  have hnonneg : ∀ n : ℕ+, 0 ≤ tailSplitPmf p n := fun n ↦ div_nonneg (hp.1 n) (hden_pos n).le
  have hpart : ∀ N : ℕ, (∑ k ∈ Finset.range N, tailSplitPmf p (Nat.succPNat k)) =
      1 - Real.sqrt (pnatTailSum p (Nat.succPNat N)) := fun N ↦ by
    have h1 : pnatTailSum p 1 = 1 := by
      rw [pnatTailSum_eq_tsum_of_nonneg hp.1, show Set.Ici (1 : ℕ+) = Set.univ from
        Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_Ici.mpr one_le⟩]
      simp [tsum_eq_one_of_mem_pmfSimplex hp]
    have htele := sum_range_abs_div_sqrt_tail p N
    simp only [abs_of_nonneg (hp.1 _), abs_of_pos (hden_pos _), h1, Real.sqrt_one] at htele
    exact htele
  have hsqrt_tend : Tendsto (fun N : ℕ ↦ Real.sqrt (pnatTailSum p (Nat.succPNat N)))
      atTop (𝓝 0) := by
    have ht1 : Tendsto Nat.succPNat atTop atTop := tendsto_atTop_atTop.mpr fun b ↦ ⟨(b : ℕ),
      fun N hN ↦ by rw [← PNat.coe_le_coe]; dsimp [Nat.succPNat]; omega⟩
    simpa using ((tendsto_pnatTailSum_zero hp).comp ht1).sqrt
  have hsum_nat : HasSum (fun k : ℕ ↦ tailSplitPmf p (Nat.succPNat k)) 1 :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ hnonneg _) 1).mpr
      (by simp_rw [hpart]; simpa using tendsto_const_nhds.sub hsqrt_tend)
  have hsum_pnat : ∑' n : ℕ+, tailSplitPmf p n = 1 := by
    rw [← Equiv.tsum_eq OrderIso.pnatIsoNat.symm.toEquiv (⇑(tailSplitPmf p))]
    exact hsum_nat.tsum_eq
  refine ⟨mem_pmfSimplex_iff_tsum.mpr ⟨hnonneg, hsum_pnat⟩, ?_⟩
  ext n; change 0 < p n / _ ↔ 0 < p n; exact div_pos_iff_of_pos_right (hden_pos n)

/-- For $p \in \Delta_{\mathbb{N}^+}$ with infinite support, `tailSplitPmf p` does not belong to
$F_{\Delta_{\mathbb{N}^+}}(p)$. -/
theorem tailSplitPmf_notMem_faceGen {p : Seq1} (hp : p ∈ pmfSimplex)
    (hinf : (pmfSupport p).Infinite) :
    tailSplitPmf p ∉ faceGen pmfSimplex p := by
  rw [faceGen_pmfSimplex_eq hp]; rintro ⟨_, c, _, hbd⟩
  have hr_pos := pnatTailSum_pos_of_infinite hp.1 hinf
  have hden_pos : ∀ n : ℕ+, 0 < Real.sqrt (pnatTailSum p n) + Real.sqrt (pnatTailSum p (n + 1)) :=
    fun n ↦ add_pos (Real.sqrt_pos.mpr (hr_pos n)) (Real.sqrt_pos.mpr (hr_pos (n + 1)))
  have hden_tend : Tendsto (fun n : ℕ+ ↦
      Real.sqrt (pnatTailSum p n) + Real.sqrt (pnatTailSum p (n + 1))) atTop (𝓝 0) := by
    have hsucc : Tendsto (fun n : ℕ+ ↦ n + 1) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦ ⟨b,
      fun n hn ↦ by rw [← PNat.coe_le_coe] at hn ⊢; simp only [PNat.add_coe, PNat.one_coe]; omega⟩
    simpa using
      (tendsto_pnatTailSum_zero hp).sqrt.add ((tendsto_pnatTailSum_zero hp |>.comp hsucc).sqrt)
  have hinv_tend : Tendsto (fun n : ℕ+ ↦
      (Real.sqrt (pnatTailSum p n) + Real.sqrt (pnatTailSum p (n + 1)))⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hden_tend (Eventually.of_forall hden_pos))
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hinv_tend (c + 1)
  have hex : ∃ n ∈ pmfSupport p, N ≤ n := by
    by_contra! hlt; exact hinf ((Set.finite_Iio N).subset fun m hm ↦ hlt m hm)
  obtain ⟨n, hn, hNn⟩ := hex
  have hratio : tailSplitPmf p n / p n =
      (Real.sqrt (pnatTailSum p n) + Real.sqrt (pnatTailSum p (n + 1)))⁻¹ := by
    change (p n / (Real.sqrt (pnatTailSum p n) + Real.sqrt (pnatTailSum p (n + 1)))) / p n = _
    exact div_div_cancel_left₀ hn.ne'
  linarith [hbd n hn, hN n hNn]

/-- **Example (`\label{ex:faceI}`, part 3)**: when $I \subseteq \mathbb{N}^+$ is infinite,
$\mathrm{rai}(\Delta_I) = \emptyset$. -/
theorem rai_pmfFaceOfSupport_eq_empty {I : Set ℕ+} (hI : I.Infinite) :
    rai (pmfFaceOfSupport I) = ∅ := by
  ext p; simp only [Set.mem_empty_iff_false, iff_false]; intro hprai
  have hpF : p ∈ pmfFaceOfSupport I := rai_subset _ hprai
  have hEq : faceGen pmfSimplex p = pmfFaceOfSupport I :=
    faceGen_eq_of_mem_rai convex_pmfSimplex (isConvexFace_pmfFaceOfSupport I) hprai
  by_cases hfin : (pmfSupport p).Finite
  · obtain ⟨n₀, hn₀I, hn₀p⟩ := (hI.sdiff hfin).nonempty
    have he_mem : lp.single 1 n₀ (1 : ℝ) ∈ faceGen pmfSimplex p :=
      hEq ▸ single_mem_pmfFaceOfSupport hn₀I
    rw [faceGen_pmfSimplex_eq hpF.1] at he_mem
    exact hn₀p (he_mem.1.2 (by simp [mem_pmfSupport, lp.single_apply]))
  · obtain ⟨hpH, hsuppH⟩ := tailSplitPmf_mem_pmfSimplex hpF.1 hfin
    exact tailSplitPmf_notMem_faceGen hpF.1 hfin (hEq ▸ ⟨hpH, hsuppH.symm ▸ hpF.2⟩)

/-- **Example (`\label{ex:faceI}`, part 4)**: when $I \subseteq \mathbb{N}^+$ is infinite,
$\mathrm{rai}(\Delta_{I,\mathrm{fin}}) = \emptyset$. -/
theorem rai_pmfFinFaceOfSupport_eq_empty {I : Set ℕ+} (hI : I.Infinite) :
    rai (pmfFinFaceOfSupport I) = ∅ := by
  ext p; simp only [Set.mem_empty_iff_false, iff_false]; intro hprai
  have hpF : p ∈ pmfFinFaceOfSupport I := rai_subset _ hprai
  have hEq : faceGen pmfSimplex p = pmfFinFaceOfSupport I :=
    faceGen_eq_of_mem_rai convex_pmfSimplex (isConvexFace_pmfFinFaceOfSupport I) hprai
  obtain ⟨n₀, hn₀I, hn₀p⟩ := (hI.sdiff hpF.2).nonempty
  have he_mem : lp.single 1 n₀ (1 : ℝ) ∈ faceGen pmfSimplex p := by
    rw [hEq]
    refine ⟨single_mem_pmfFaceOfSupport hn₀I, (Set.finite_singleton n₀).subset fun m hm ↦ ?_⟩
    simp only [mem_pmfSupport, lp.single_apply] at hm
    by_contra hmn; simp [Pi.single_eq_of_ne hmn] at hm
  rw [faceGen_pmfSimplex_eq hpF.1.1] at he_mem
  exact hn₀p (he_mem.1.2 (by simp [mem_pmfSupport, lp.single_apply]))

/-! ### Lemma `\label{lem:infinite-chain}`: strictly increasing chains of generated faces -/

/-- **Lemma (`\label{lem:infinite-chain}`, part 1)**: the union of an order-isomorphic chain of
generated faces indexed by a linear order is a convex face. -/
theorem isConvexFace_iUnion_chain {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : Type*} [LinearOrder A]
    {K : Set V} (hK : Convex ℝ K) {x : A → V} (hxK : Set.range x ⊆ K)
    (hchain : ∀ α β : A, α ≤ β ↔ faceGen K (x α) ⊆ faceGen K (x β)) :
    Set.IsConvexFace K (⋃ α : A, faceGen K (x α)) := by
  refine Set.isConvexFace_iff.mpr ⟨?_, isExtreme_iUnion fun α ↦ isExtreme_faceGen hK (hxK ⟨α, rfl⟩)⟩
  intro a ha b hb u v hu hv huv
  obtain ⟨α, haα⟩ := Set.mem_iUnion.mp ha; obtain ⟨β, hbβ⟩ := Set.mem_iUnion.mp hb
  exact Set.mem_iUnion.mpr ⟨max α β, convex_faceGen hK (hxK ⟨max α β, rfl⟩)
    ((hchain α (max α β)).mp (le_max_left α β) haα)
    ((hchain β (max α β)).mp (le_max_right α β) hbβ) hu hv huv⟩

/-- **Lemma (`\label{lem:infinite-chain}`, part 2)**: the union of an order-isomorphic chain of
generated faces indexed by a linear order without a greatest element has empty relative
algebraic interior. -/
theorem rai_iUnion_chain_eq_empty {V : Type*} [AddCommGroup V] [Module ℝ V]
    {A : Type*} [LinearOrder A] [NoMaxOrder A]
    {K : Set V} (hK : Convex ℝ K) {x : A → V} (hxK : Set.range x ⊆ K)
    (hchain : ∀ α β : A, α ≤ β ↔ faceGen K (x α) ⊆ faceGen K (x β)) :
    rai (⋃ α : A, faceGen K (x α)) = ∅ := by
  ext a; simp only [Set.mem_empty_iff_false, iff_false]; intro harai
  obtain ⟨α, haα⟩ := Set.mem_iUnion.mp (rai_subset _ harai)
  have hF := isConvexFace_iUnion_chain hK hxK hchain
  have hsub : (⋃ δ : A, faceGen K (x δ)) ⊆ faceGen K (x α) :=
    subset_isExtreme_of_rai_inter_nonempty hF.convex hF.isExtreme.subset
      (isExtreme_faceGen hK (hxK ⟨α, rfl⟩)) ⟨a, harai, haα⟩
  obtain ⟨β, hαβ⟩ := exists_gt α
  exact not_le_of_gt hαβ ((hchain β α).mpr
    ((Set.subset_iUnion (fun δ : A ↦ faceGen K (x δ)) β).trans hsub))

/-! ### Example `\label{exa:infinite-chain}`: Riemann zeta chain in $\Delta_{\mathbb{N}^+}$ -/

private lemma summable_pnat_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ+ ↦ (n : ℝ) ^ (-s)) := by
  rw [← Equiv.summable_iff OrderIso.pnatIsoNat.symm.toEquiv]
  refine ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs)).congr fun k ↦ ?_
  simp only [Function.comp_apply]; dsimp [Nat.succPNat]
  rw [one_div, ← Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one]

private lemma riemannZeta_re_eq_tsum_pnat {s : ℝ} (hs : 1 < s) :
    (riemannZeta (s : ℂ)).re = ∑' n : ℕ+, (n : ℝ) ^ (-s) := by
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow (s := (s : ℂ)) (by simpa using hs)
  have hterm : ∀ k : ℕ, (1 : ℂ) / ((k : ℂ) + 1) ^ (s : ℂ) = (((k : ℝ) + 1) ^ (-s) : ℝ) := by
    intro k; have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_cpow hk_pos.le, ← Complex.ofReal_div, one_div, ← Real.rpow_neg hk_pos.le]
  simp_rw [hterm] at hz
  rw [hz, ← Complex.ofReal_tsum, Complex.ofReal_re,
    ← Equiv.tsum_eq OrderIso.pnatIsoNat.symm.toEquiv (fun n : ℕ+ ↦ (n : ℝ) ^ (-s))]
  simp [OrderIso.pnatIsoNat_symm_apply, Nat.succPNat, Nat.cast_add, Nat.cast_one]

private lemma riemannZeta_re_pos {s : ℝ} (hs : 1 < s) : 0 < (riemannZeta (s : ℂ)).re := by
  rw [riemannZeta_re_eq_tsum_pnat hs]
  exact lt_of_lt_of_le zero_lt_one (by simpa using
    (summable_pnat_rpow_neg hs).le_tsum (1 : ℕ+) fun _ _ ↦ Real.rpow_nonneg (by positivity) _)

lemma memℓp_zetaSeq {s : ℝ} (hs : 1 < s) :
    Memℓp (fun n : ℕ+ ↦ (riemannZeta (s : ℂ)).re⁻¹ * (n : ℝ) ^ (-s)) 1 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hnonneg : ∀ n : ℕ+, 0 ≤ (riemannZeta (s : ℂ)).re⁻¹ * (n : ℝ) ^ (-s) := fun n ↦
    mul_nonneg (inv_nonneg.mpr (riemannZeta_re_pos hs).le) (Real.rpow_nonneg (by positivity) _)
  refine ((summable_pnat_rpow_neg hs).mul_left (riemannZeta (s : ℂ)).re⁻¹).congr fun n ↦ ?_
  rw [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (hnonneg n)]

/-- The zeta probability mass function $p_s(n) = \zeta(s)^{-1} n^{-s}$ for $s > 1$ (and $0$ for
$s \le 1$) in $\ell^1(\mathbb{N}^+, \mathbb{R})$. -/
@[expose] def zetaPmf (s : ℝ) : Seq1 :=
  if hs : 1 < s then
    ⟨fun n : ℕ+ ↦ (riemannZeta (s : ℂ)).re⁻¹ * (n : ℝ) ^ (-s), memℓp_zetaSeq hs⟩
  else 0

@[simp] theorem zetaPmf_apply {s : ℝ} (hs : 1 < s) (n : ℕ+) :
    zetaPmf s n = (riemannZeta (s : ℂ)).re⁻¹ * (n : ℝ) ^ (-s) := by simp [zetaPmf, hs]

/-- For every $s > 1$, `zetaPmf s` belongs to $\Delta_{\mathbb{N}^+}$. -/
theorem zetaPmf_mem_pmfSimplex {s : ℝ} (hs : 1 < s) : zetaPmf s ∈ pmfSimplex := by
  rw [mem_pmfSimplex_iff_tsum]; refine ⟨fun n ↦ ?_, ?_⟩
  · rw [zetaPmf_apply hs n]; exact mul_nonneg (inv_nonneg.mpr (riemannZeta_re_pos hs).le)
      (Real.rpow_nonneg (by positivity) _)
  · simp_rw [zetaPmf_apply hs]; rw [tsum_mul_left, ← riemannZeta_re_eq_tsum_pnat hs,
      inv_mul_cancel₀ (riemannZeta_re_pos hs).ne']

/-- For every $s > 1$, `zetaPmf s` has full support $\mathbb{N}^+$. -/
theorem pmfSupport_zetaPmf {s : ℝ} (hs : 1 < s) : pmfSupport (zetaPmf s) = Set.univ := by
  ext n; simp only [mem_pmfSupport, Set.mem_univ, iff_true, zetaPmf_apply hs n]
  exact mul_pos (inv_pos.mpr (riemannZeta_re_pos hs)) (Real.rpow_pos_of_pos (by positivity) _)

/-- **Example (`\label{exa:infinite-chain}`, part 1)**: for $s, t > 1$,
$F_{\Delta_{\mathbb{N}^+}}(p_s) \subseteq F_{\Delta_{\mathbb{N}^+}}(p_t) \iff t \le s$. -/
theorem faceGen_zetaPmf_subset_iff {s t : ℝ} (hs : 1 < s) (ht : 1 < t) :
    faceGen pmfSimplex (zetaPmf s) ⊆ faceGen pmfSimplex (zetaPmf t) ↔ t ≤ s := by
  rw [faceGen_subset_iff_mem (isConvexFace_faceGen convex_pmfSimplex (zetaPmf_mem_pmfSimplex ht)),
    faceGen_pmfSimplex_eq (zetaPmf_mem_pmfSimplex ht), pmfSupport_zetaPmf ht]
  simp only [Set.mem_ofPred_eq, mem_pmfFaceOfSupport, Set.subset_univ,
    zetaPmf_mem_pmfSimplex hs, and_self, Set.mem_univ, forall_true_left, true_and]
  let K₀ : ℝ := (riemannZeta (s : ℂ)).re⁻¹ / (riemannZeta (t : ℂ)).re⁻¹
  have hK₀ : 0 < K₀ :=
    div_pos (inv_pos.mpr (riemannZeta_re_pos hs)) (inv_pos.mpr (riemannZeta_re_pos ht))
  have hratio : ∀ n : ℕ+, zetaPmf s n / zetaPmf t n = K₀ * (n : ℝ) ^ (t - s) := fun n ↦ by
    rw [zetaPmf_apply hs n, zetaPmf_apply ht n, mul_div_mul_comm]
    congr 1; rw [← Real.rpow_sub (by positivity)]; ring_nf
  simp_rw [hratio]; refine ⟨fun ⟨c, _, hc⟩ ↦ ?_, fun hts ↦ ⟨K₀, hK₀.le, fun n ↦ ?_⟩⟩
  · by_contra! hst
    have htend : Tendsto (fun k : ℕ ↦ K₀ * ((k : ℝ) + 1) ^ (t - s)) atTop atTop :=
      Tendsto.const_mul_atTop hK₀ ((tendsto_rpow_atTop (by linarith)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    obtain ⟨k, hk⟩ := tendsto_atTop_atTop.mp htend (c + 1)
    have hle := hc (Nat.succPNat k); dsimp [Nat.succPNat] at hle
    rw [Nat.cast_add, Nat.cast_one] at hle; linarith [hk k le_rfl]
  · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.2
    have hrpow : (n : ℝ) ^ (t - s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    nlinarith

/-- The union face $F_t = \bigcup_{s > t} F_{\Delta_{\mathbb{N}^+}}(p_s)$ from
Example `\label{exa:infinite-chain}`. -/
@[expose] def zetaChainFace (t : ℝ) : Set Seq1 :=
  ⋃ s : Set.Ioi t, faceGen pmfSimplex (zetaPmf s.1)
theorem zetaChainFace_def (t : ℝ) :
    zetaChainFace t = ⋃ s : Set.Ioi t, faceGen pmfSimplex (zetaPmf s.1) := rfl

private lemma zetaChainFace_eq_iUnion_dual (t : ℝ) :
    zetaChainFace t =
      ⋃ α : OrderDual (Set.Ioi t), faceGen pmfSimplex (zetaPmf (OrderDual.ofDual α).1) :=
  (OrderDual.toDual.surjective.iUnion_comp
    (fun α : OrderDual (Set.Ioi t) ↦ faceGen pmfSimplex (zetaPmf (OrderDual.ofDual α).1))).symm

private lemma zetaChainFace_chain_hyp {t : ℝ} (ht : 1 ≤ t) :
    (Set.range fun α : OrderDual (Set.Ioi t) ↦ zetaPmf (OrderDual.ofDual α).1) ⊆ pmfSimplex ∧
      ∀ α β : OrderDual (Set.Ioi t),
        α ≤ β ↔ faceGen pmfSimplex (zetaPmf (OrderDual.ofDual α).1) ⊆
          faceGen pmfSimplex (zetaPmf (OrderDual.ofDual β).1) := by
  refine ⟨?_, fun α β ↦ ?_⟩
  · rintro _ ⟨α, rfl⟩
    exact zetaPmf_mem_pmfSimplex (lt_of_le_of_lt ht (OrderDual.ofDual α).2)
  · rw [faceGen_zetaPmf_subset_iff (lt_of_le_of_lt ht (OrderDual.ofDual α).2)
      (lt_of_le_of_lt ht (OrderDual.ofDual β).2)]; rfl

private instance instNonemptyIoiReal (t : ℝ) : Nonempty (OrderDual (Set.Ioi t)) :=
  ⟨OrderDual.toDual ⟨t + 1, by simp⟩⟩

private instance instNoMaxOrderDualIoiReal (t : ℝ) : NoMaxOrder (OrderDual (Set.Ioi t)) where
  exists_gt α := by
    let s := OrderDual.ofDual α; have hs_gt : t < (s : ℝ) := s.2
    exact ⟨OrderDual.toDual ⟨(t + (s : ℝ)) / 2, by simp only [Set.mem_Ioi]; linarith⟩,
      by change (t + (s : ℝ)) / 2 < (s : ℝ); linarith⟩

/-- **Example (`\label{exa:infinite-chain}`, part 2)**: for every $t \ge 1$, $F_t$ is a convex
face of $\Delta_{\mathbb{N}^+}$. -/
theorem isConvexFace_zetaChainFace {t : ℝ} (ht : 1 ≤ t) :
    Set.IsConvexFace pmfSimplex (zetaChainFace t) := by
  rw [zetaChainFace_eq_iUnion_dual]
  obtain ⟨hrange, hchain⟩ := zetaChainFace_chain_hyp ht
  exact isConvexFace_iUnion_chain convex_pmfSimplex hrange hchain

/-- **Example (`\label{exa:infinite-chain}`, part 3)**: for every $t \ge 1$,
$\mathrm{rai}(F_t) = \emptyset$. -/
theorem rai_zetaChainFace_eq_empty {t : ℝ} (ht : 1 ≤ t) :
    rai (zetaChainFace t) = ∅ := by
  rw [zetaChainFace_eq_iUnion_dual]
  obtain ⟨hrange, hchain⟩ := zetaChainFace_chain_hyp ht
  exact rai_iUnion_chain_eq_empty convex_pmfSimplex hrange hchain

/-- **Example (`\label{exa:infinite-chain}`, part 4)**: for every $t > 1$, $F_t$ is properly
included in $F_{\Delta_{\mathbb{N}^+}}(p_t)$. -/
theorem zetaChainFace_ssubset_faceGen {t : ℝ} (ht : 1 < t) :
    zetaChainFace t ⊂ faceGen pmfSimplex (zetaPmf t) := by
  have hsub : zetaChainFace t ⊆ faceGen pmfSimplex (zetaPmf t) :=
    Set.iUnion_subset fun s ↦ (faceGen_zetaPmf_subset_iff (lt_trans ht s.2) ht).mpr s.2.le
  refine ⟨hsub, fun hsup ↦ ?_⟩
  have hrai : rai (zetaChainFace t) = rai (faceGen pmfSimplex (zetaPmf t)) :=
    congrArg rai (Subset.antisymm hsub hsup)
  rw [rai_zetaChainFace_eq_empty ht.le] at hrai
  have hmem := mem_rai_faceGen convex_pmfSimplex (zetaPmf_mem_pmfSimplex ht)
  rw [← hrai] at hmem; exact hmem

private def dyadicPowPnat (k : ℕ) : ℕ+ := ⟨2 ^ (k + 1), by positivity⟩

private lemma dyadicPowPnat_injective : Function.Injective dyadicPowPnat := fun j k hjk ↦ by
  have hexp : j + 1 = k + 1 := Nat.pow_right_injective (by norm_num) (congrArg Subtype.val hjk)
  omega

private def dyadicSeq (n : ℕ+) : ℝ := by
  classical
  exact if h : ∃ k : ℕ, dyadicPowPnat k = n then (1 / 2 : ℝ) ^ (Classical.choose h + 1) else 0

private lemma dyadicSeq_apply_pow (k : ℕ) :
    dyadicSeq (dyadicPowPnat k) = (1 / 2 : ℝ) ^ (k + 1) := by
  classical
  have hex : ∃ j : ℕ, dyadicPowPnat j = dyadicPowPnat k := ⟨k, rfl⟩
  simp only [dyadicSeq, dite_eq_left hex]; rw [dyadicPowPnat_injective (Classical.choose_spec hex)]

private def dyadicPmf : Seq1 :=
  ⟨dyadicSeq, by
    classical
    change Memℓp dyadicSeq 1; rw [memℓp_gen_iff (by norm_num)]
    have hgeo : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (add_left_injective 1)
    rw [← dyadicPowPnat_injective.summable_iff]
    · refine hgeo.congr fun k ↦ ?_
      simp [Function.comp_apply, dyadicSeq_apply_pow, Real.norm_eq_abs, ENNReal.toReal_one]
    · intro n hn; change ‖dyadicSeq n‖ ^ ENNReal.toReal 1 = 0
      have hzero : dyadicSeq n = 0 := by dsimp [dyadicSeq]; exact dite_eq_right hn
      simp [hzero, ENNReal.toReal_one]⟩

private lemma dyadicPmf_mem_pmfSimplex : dyadicPmf ∈ pmfSimplex := by
  classical
  rw [mem_pmfSimplex_iff_tsum]
  refine ⟨fun n ↦ by change 0 ≤ dyadicSeq n; dsimp [dyadicSeq]; split_ifs <;> positivity, ?_⟩
  have hsupp : Function.support (⇑dyadicPmf) ⊆ Set.range dyadicPowPnat := by
    intro n hn; rw [Function.mem_support] at hn; by_contra hnot
    change dyadicSeq n ≠ 0 at hn; dsimp [dyadicSeq] at hn; exact hn (dite_eq_right hnot)
  rw [← dyadicPowPnat_injective.tsum_eq hsupp]; change ∑' k : ℕ, dyadicSeq (dyadicPowPnat k) = 1
  simp_rw [fun k : ℕ ↦ show dyadicSeq (dyadicPowPnat k) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k by
    rw [dyadicSeq_apply_pow, pow_succ']]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- **Example (`\label{exa:infinite-chain}`, part 5)**: for every $t \ge 1$ and
$I \subseteq \mathbb{N}^+$, $F_t \ne \Delta_I$. -/
theorem zetaChainFace_ne_pmfFaceOfSupport {t : ℝ} (ht : 1 ≤ t) (I : Set ℕ+) :
    zetaChainFace t ≠ pmfFaceOfSupport I := by
  intro hEq
  have hp1 : zetaPmf (t + 1) ∈ zetaChainFace t :=
    Set.mem_iUnion.mpr ⟨⟨t + 1, by simp⟩, mem_faceGen_self _ _⟩
  rw [hEq, mem_pmfFaceOfSupport, pmfSupport_zetaPmf (by linarith)] at hp1
  have hdy_mem : dyadicPmf ∈ zetaChainFace t := by
    rw [hEq, Set.univ_subset_iff.mp hp1.2]; exact ⟨dyadicPmf_mem_pmfSimplex, Set.subset_univ _⟩
  obtain ⟨⟨s, hts⟩, hmem_s⟩ := Set.mem_iUnion.mp hdy_mem
  have hs1 : 1 < s := lt_of_le_of_lt ht hts
  rw [faceGen_pmfSimplex_eq (zetaPmf_mem_pmfSimplex hs1), pmfSupport_zetaPmf hs1] at hmem_s
  obtain ⟨_, c, _, hbd⟩ := hmem_s
  have hb_gt : 1 < (2 : ℝ) ^ (s - 1) := Real.one_lt_rpow (by norm_num) (by linarith)
  have htend : Tendsto (fun k : ℕ ↦ (riemannZeta (s : ℂ)).re * ((2 : ℝ) ^ (s - 1)) ^ (k + 1))
      atTop atTop := Tendsto.const_mul_atTop (riemannZeta_re_pos hs1)
    ((tendsto_pow_atTop_atTop_of_one_lt hb_gt).comp (tendsto_add_atTop_nat 1))
  obtain ⟨k, hk⟩ := tendsto_atTop_atTop.mp htend (c + 1)
  have hle := hbd (dyadicPowPnat k) (Set.mem_univ _)
  change dyadicSeq (dyadicPowPnat k) / zetaPmf s (dyadicPowPnat k) ≤ c at hle
  rw [dyadicSeq_apply_pow, zetaPmf_apply hs1] at hle
  have hcast : (((dyadicPowPnat k : ℕ+) : ℝ)) = (2 : ℝ) ^ (k + 1) := by
    dsimp [dyadicPowPnat]; norm_num
  have hratio : ((1 / 2 : ℝ) ^ (k + 1)) /
      ((riemannZeta (s : ℂ)).re⁻¹ * ((dyadicPowPnat k : ℕ+) : ℝ) ^ (-s)) =
      (riemannZeta (s : ℂ)).re * ((2 : ℝ) ^ (s - 1)) ^ (k + 1) := by
    rw [hcast, div_mul_eq_div_div, div_inv_eq_mul, mul_comm _ (riemannZeta (s : ℂ)).re,
      one_div, inv_pow, div_eq_mul_inv, ← Real.rpow_natCast (2 : ℝ) (k + 1),
      ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_neg (by positivity), mul_assoc, ← Real.rpow_add (by positivity),
      ← Real.rpow_natCast ((2 : ℝ) ^ (s - 1)) (k + 1), ← Real.rpow_mul (by positivity)]
    exact congrArg (fun x : ℝ ↦ (riemannZeta (s : ℂ)).re * (2 : ℝ) ^ x) (by ring)
  rw [hratio] at hle; linarith [hk k le_rfl]

/-- **Example (`\label{exa:infinite-chain}`, part 6)**: for every $t \ge 1$ and
$I \subseteq \mathbb{N}^+$, $F_t \ne \Delta_{I,\mathrm{fin}}$. -/
theorem zetaChainFace_ne_pmfFinFaceOfSupport {t : ℝ} (ht : 1 ≤ t) (I : Set ℕ+) :
    zetaChainFace t ≠ pmfFinFaceOfSupport I := by
  intro hEq
  have hp1 : zetaPmf (t + 1) ∈ zetaChainFace t :=
    Set.mem_iUnion.mpr ⟨⟨t + 1, by simp⟩, mem_faceGen_self _ _⟩
  rw [hEq, mem_pmfFinFaceOfSupport, pmfSupport_zetaPmf (by linarith)] at hp1
  exact Set.infinite_univ hp1.2

/-! ### Lemma `\label{lem:norm-closed-faces}`: norm-closed faces of $\Delta_{\mathbb{N}^+}$ -/

private def truncPmfAt (p : Seq1) (n₀ k : ℕ+) : Seq1 :=
  ⟨fun n : ℕ+ ↦ if n = n₀ then p n₀ + pnatTailSum p (k + 1) else if n ≤ k then p n else 0, by
    refine (memℓp_zero ((Finset.Iic (max n₀ k)).finite_toSet.subset fun n hn ↦ ?_)).of_exponent_ge
      zero_le
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Iic] at hn ⊢
    by_contra hnot; push Not at hnot
    simp [show n ≠ n₀ from (lt_of_le_of_lt (le_max_left n₀ k) hnot).ne',
      not_le.mpr (lt_of_le_of_lt (le_max_right n₀ k) hnot)] at hn⟩

private lemma summable_pi_single_pnat (n₀ : ℕ+) (c : ℝ) :
    Summable (Pi.single (M := fun _ : ℕ+ ↦ ℝ) n₀ c) := by
  simpa [lp.coeFn_single] using lp1_summable (lp.single 1 n₀ c)

private lemma truncPmfAt_mem_pmfFinFaceOfSupport {I : Set ℕ+} {p : Seq1}
    (hp : p ∈ pmfFaceOfSupport I) {n₀ k : ℕ+} (hn₀ : n₀ ∈ pmfSupport p) (hn₀k : n₀ ≤ k) :
    truncPmfAt p n₀ k ∈ pmfFinFaceOfSupport I := by
  have hnonneg : ∀ n : ℕ+, 0 ≤ truncPmfAt p n₀ k n := fun n ↦ by
    change 0 ≤ if n = n₀ then p n₀ + pnatTailSum p (k + 1) else if n ≤ k then p n else 0
    split_ifs
    · exact add_nonneg (hp.1.1 n₀)
        (tsum_nonneg fun m ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) m)
    · exact hp.1.1 n
    · exact le_rfl
  have hsupp_fin : (pmfSupport (truncPmfAt p n₀ k)).Finite := by
    refine (Finset.Iic k).finite_toSet.subset fun n hn ↦ ?_
    simp only [mem_pmfSupport, Finset.mem_coe, Finset.mem_Iic] at hn ⊢
    change 0 < if n = n₀ then p n₀ + pnatTailSum p (k + 1) else if n ≤ k then p n else 0 at hn
    by_contra hnk; simp [show n ≠ n₀ from fun h ↦ hnk (h ▸ hn₀k), hnk] at hn
  have hsupp_sub : pmfSupport (truncPmfAt p n₀ k) ⊆ I := by
    intro n hn; simp only [mem_pmfSupport] at hn
    change 0 < if n = n₀ then p n₀ + pnatTailSum p (k + 1) else if n ≤ k then p n else 0 at hn
    split_ifs at hn with h1 h2
    · subst h1; exact hp.2 hn₀
    · exact hp.2 hn
    · linarith
  have hsplit : (fun n : ℕ+ ↦ truncPmfAt p n₀ k n) = fun n : ℕ+ ↦
      (Set.Iic k).indicator (⇑p) n +
        Pi.single (M := fun _ : ℕ+ ↦ ℝ) n₀ (pnatTailSum p (k + 1)) n := by
    ext n; change (if n = n₀ then p n₀ + pnatTailSum p (k + 1) else if n ≤ k then p n else 0) = _
    rcases eq_or_ne n n₀ with rfl | h1
    · rw [ite_eq_left rfl, Set.indicator_of_mem (Set.mem_Iic.mpr hn₀k), Pi.single_eq_same]
    · rw [ite_eq_right h1, Pi.single_eq_of_ne h1, add_zero]
      by_cases h2 : n ≤ k
      · rw [ite_eq_left h2, Set.indicator_of_mem (Set.mem_Iic.mpr h2)]
      · rw [ite_eq_right h2, Set.indicator_of_notMem (by simpa using h2)]
  have hsum : ∑' n : ℕ+, truncPmfAt p n₀ k n = 1 := by
    rw [hsplit, Summable.tsum_add ((lp1_summable p).indicator _) (summable_pi_single_pnat _ _),
      tsum_pi_single, pnatTailSum_eq_tsum_of_nonneg hp.1.1,
      ← Summable.tsum_add ((lp1_summable p).indicator _) ((lp1_summable p).indicator _)]
    have hind : ∀ m : ℕ+, (Set.Iic k).indicator (⇑p) m +
        (Set.Ici (k + 1)).indicator (⇑p) m = p m := fun m ↦ by
      by_cases hmk : m ≤ k
      · rw [Set.indicator_of_mem (Set.mem_Iic.mpr hmk),
          Set.indicator_of_notMem (by simpa [pnat_succ_le_iff] using not_lt_of_ge hmk), add_zero]
      · rw [Set.indicator_of_notMem (by simpa using hmk),
          Set.indicator_of_mem (Set.mem_Ici.mpr ((pnat_succ_le_iff k m).mpr (not_le.mp hmk))),
          zero_add]
    simp_rw [hind]; exact tsum_eq_one_of_mem_pmfSimplex hp.1
  exact ⟨⟨mem_pmfSimplex_iff_tsum.mpr ⟨hnonneg, hsum⟩, hsupp_sub⟩, hsupp_fin⟩

private lemma tendsto_truncPmfAt {p : Seq1} (hp : p ∈ pmfSimplex) {n₀ : ℕ+} :
    Tendsto (truncPmfAt p n₀) atTop (𝓝 p) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  have hsucc : Tendsto (fun k : ℕ+ ↦ k + 1) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦ ⟨b,
    fun k hk ↦ by rw [← PNat.coe_le_coe] at hk ⊢; simp only [PNat.add_coe, PNat.one_coe]; omega⟩
  have h2tail : Tendsto (fun k : ℕ+ ↦ 2 * pnatTailSum p (k + 1)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul ((tendsto_pnatTailSum_zero hp).comp hsucc)
  filter_upwards [eventually_ge_atTop n₀, (tendsto_order.mp h2tail).2 ε hε] with k hn₀k hk_small
  rw [dist_eq_norm, lp1_norm_eq_tsum_abs]
  have hdiff : ∀ n : ℕ+, |(truncPmfAt p n₀ k - p) n| =
      Pi.single (M := fun _ : ℕ+ ↦ ℝ) n₀ (pnatTailSum p (k + 1)) n +
        (Set.Ici (k + 1)).indicator (⇑p) n := fun n ↦ by
    change |(if n = n₀ then p n₀ + pnatTailSum p (k + 1) else if n ≤ k then p n else 0) - p n| = _
    have htail_nonneg : 0 ≤ pnatTailSum p (k + 1) :=
      tsum_nonneg fun m ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) m
    rcases eq_or_ne n n₀ with rfl | h1
    · rw [ite_eq_left rfl, add_sub_cancel_left, abs_of_nonneg htail_nonneg, Pi.single_eq_same,
        Set.indicator_of_notMem (by simpa [pnat_succ_le_iff] using not_lt_of_ge hn₀k), add_zero]
    · rw [ite_eq_right h1, Pi.single_eq_of_ne h1, zero_add]
      by_cases h2 : n ≤ k
      · rw [ite_eq_left h2, sub_self, abs_zero,
          Set.indicator_of_notMem (by simpa [pnat_succ_le_iff] using not_lt_of_ge h2)]
      · rw [ite_eq_right h2, zero_sub, abs_neg, abs_of_nonneg (hp.1 n),
          Set.indicator_of_mem (Set.mem_Ici.mpr ((pnat_succ_le_iff k n).mpr (not_le.mp h2)))]
  simp_rw [hdiff]
  rw [Summable.tsum_add (summable_pi_single_pnat _ _) ((lp1_summable p).indicator _),
    tsum_pi_single, ← pnatTailSum_eq_tsum_of_nonneg hp.1]
  linarith

private lemma pmfFaceOfSupport_subset_closure_pmfFinFaceOfSupport (I : Set ℕ+) :
    pmfFaceOfSupport I ⊆ closure (pmfFinFaceOfSupport I) := by
  intro p hp; by_cases hfin : (pmfSupport p).Finite
  · exact subset_closure ⟨hp, hfin⟩
  · obtain ⟨n₀, hn₀⟩ := Set.Infinite.nonempty hfin
    refine mem_closure_of_tendsto (tendsto_truncPmfAt hp.1 (n₀ := n₀)) ?_
    filter_upwards [eventually_ge_atTop n₀] with k hk
    exact truncPmfAt_mem_pmfFinFaceOfSupport hp hn₀ hk

private lemma pmfFinFaceOfSupport_subset_of_isConvexFace
    {F : Set Seq1} (hF : Set.IsConvexFace pmfSimplex F) :
    pmfFinFaceOfSupport (⋃ p ∈ F, pmfSupport p) ⊆ F := by
  let I := ⋃ p ∈ F, pmfSupport p
  have he_mem : ∀ n ∈ I, lp.single 1 n (1 : ℝ) ∈ F := by
    intro n hnI; obtain ⟨p, hpF, hnp⟩ := Set.mem_iUnion₂.mp hnI
    have hnp_pos : 0 < p n := hnp
    have he_face : lp.single 1 n (1 : ℝ) ∈ faceGen pmfSimplex p := by
      rw [faceGen_pmfSimplex_eq (hF.isExtreme.subset hpF)]
      refine ⟨single_mem_pmfFaceOfSupport hnp, 1 / p n, div_nonneg zero_le_one hnp_pos.le,
        fun m _ ↦ ?_⟩
      rcases eq_or_ne m n with rfl | hmn
      · simp [lp.single_apply]
      · rw [lp.single_apply, Pi.single_eq_of_ne hmn, zero_div]
        exact div_nonneg zero_le_one hnp_pos.le
    exact faceGen_subset_of_mem hF hpF he_face
  intro q ⟨⟨hq_sim, hq_sub⟩, hq_fin⟩
  let S : Finset ℕ+ := hq_fin.toFinset
  have hq_sum1 : ∑ n ∈ S, q n = 1 := by
    rw [← tsum_eq_sum (L := SummationFilter.unconditional ℕ+) (f := ⇑q)]
    · exact tsum_eq_one_of_mem_pmfSimplex hq_sim
    · intro n hnS
      exact le_antisymm (not_lt.mp fun h ↦ hnS (hq_fin.mem_toFinset.mpr h)) (hq_sim.1 n)
  have hq_comb : ∑ n ∈ S, q n • lp.single 1 n (1 : ℝ) = q := by
    ext m; simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      lp.single_apply]
    by_cases hmS : m ∈ S
    · rw [Finset.sum_eq_single m (fun _ _ hnm ↦ by simp [Pi.single_eq_of_ne (Ne.symm hnm)])
        (fun h ↦ absurd hmS h), Pi.single_eq_same, mul_one]
    · have hqm : q m = 0 :=
        le_antisymm (not_lt.mp fun h ↦ hmS (hq_fin.mem_toFinset.mpr h)) (hq_sim.1 m)
      rw [hqm]; exact Finset.sum_eq_zero fun n hnS ↦ by
        simp [Pi.single_eq_of_ne (show m ≠ n from fun h ↦ hmS (h ▸ hnS))]
  rw [← hq_comb]
  exact hF.convex.sum_mem (fun n _ ↦ hq_sim.1 n) hq_sum1
    (fun n hnS ↦ he_mem n (hq_sub (hq_fin.mem_toFinset.mp hnS)))

/-- **Lemma (`\label{lem:norm-closed-faces}`, part 1)**: the norm closure of any convex face $F$
of $\Delta_{\mathbb{N}^+}$ equals $\Delta_{I(F)}$, where
$I(F) = \bigcup_{p \in F} \mathrm{spt}(p)$. -/
theorem closure_face_pmfSimplex_eq {F : Set Seq1} (hF : Set.IsConvexFace pmfSimplex F) :
    closure F = pmfFaceOfSupport (⋃ p ∈ F, pmfSupport p) := by
  let I := ⋃ p ∈ F, pmfSupport p
  exact Subset.antisymm ((isClosed_pmfFaceOfSupport I).closure_subset_iff.mpr
    fun p hpF ↦ ⟨hF.isExtreme.subset hpF, Set.subset_iUnion₂_of_subset p hpF Subset.rfl⟩)
    ((pmfFaceOfSupport_subset_closure_pmfFinFaceOfSupport I).trans
      (closure_mono (pmfFinFaceOfSupport_subset_of_isConvexFace hF)))

/-- **Lemma (`\label{lem:norm-closed-faces}`, part 2)**: for every $p \in \Delta_{\mathbb{N}^+}$,
$I(F_{\Delta_{\mathbb{N}^+}}(p)) = \mathrm{spt}(p)$. -/
theorem iUnion_pmfSupport_faceGen_eq {p : Seq1} (hp : p ∈ pmfSimplex) :
    (⋃ q ∈ faceGen pmfSimplex p, pmfSupport q) = pmfSupport p :=
  Subset.antisymm (Set.iUnion₂_subset fun _ hq ↦ (faceGen_pmfSimplex_eq hp ▸ hq).1.2)
    (Set.subset_iUnion₂_of_subset p (mem_faceGen_self pmfSimplex p) Subset.rfl)

/-- Order-preserving bijection between norm-closed convex faces of $\Delta_{\mathbb{N}^+}$ and
subsets of $\mathbb{N}^+$. -/
@[expose] def closedFaceEquivSet :
    {F : Set Seq1 // Set.IsConvexFace pmfSimplex F ∧ IsClosed F} ≃o Set ℕ+ where
  toFun F := ⋃ p ∈ F.1, pmfSupport p
  invFun I :=
    ⟨pmfFaceOfSupport I, isConvexFace_pmfFaceOfSupport I, isClosed_pmfFaceOfSupport I⟩
  left_inv F := by ext1; exact (closure_face_pmfSimplex_eq F.2.1).symm.trans F.2.2.closure_eq
  right_inv I := Subset.antisymm (Set.iUnion₂_subset fun _ hp ↦ hp.2) fun n hnI ↦
    Set.mem_iUnion₂.mpr ⟨lp.single 1 n (1 : ℝ), single_mem_pmfFaceOfSupport hnI,
      by simp [mem_pmfSupport, lp.single_apply]⟩
  map_rel_iff' {F G} := by
    change (⋃ p ∈ F.1, pmfSupport p) ⊆ (⋃ p ∈ G.1, pmfSupport p) ↔ F.1 ⊆ G.1
    refine ⟨fun hsub ↦ ?_, fun hFG ↦ Set.biUnion_subset_biUnion_left hFG⟩
    have hF_eq : F.1 = pmfFaceOfSupport (⋃ p ∈ F.1, pmfSupport p) :=
      F.2.2.closure_eq.symm.trans (closure_face_pmfSimplex_eq F.2.1)
    have hG_eq : G.1 = pmfFaceOfSupport (⋃ p ∈ G.1, pmfSupport p) :=
      G.2.2.closure_eq.symm.trans (closure_face_pmfSimplex_eq G.2.1)
    rw [hF_eq, hG_eq]; exact fun _ ⟨hp, hps⟩ ↦ ⟨hp, hps.trans hsub⟩

end DiscreteMeasures

end Papers.arxiv_2404_00832
