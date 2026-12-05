module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Porter, "An Infinite Family of
   Real Quadratic Fields with Three Classes of Perfect Unary Forms", arXiv:2404.01538,
   https://arxiv.org/abs/2404.01538. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01538.Defs
public import TauCeti.NumberTheory.NumberField.Quadratic.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
public import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
public import TauCeti.NumberTheory.NumberField.Quadratic.Norm
public import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.InfinitePlace
public import PaperLib.NumberTheory.Zsqrtd.SignedPell
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.NumberField.Units.Basic

/-!
# Real Quadratic Field Setup for Perfect Unary Forms

This module builds the real-quadratic specialization of the general unary-form machinery in
`Papers.«arxiv-2404.01538».Defs` for a field $K = \mathbb{Q}(\sqrt{d})$ presented by an algebraic
integer $\theta \in \mathcal{O}_K$ with $\mathrm{minpoly}_{\mathbb{Z}}(\theta) = X^2 - d$ and
$\mathbb{Q}(\theta) = K$, where $d > 0$ (and $d \ge 0$ where applicable):

1. **Real embeddings and total positivity**: constructs the two real embeddings
   $\sigma_+(\theta) = \sqrt{d}$ (`posRealHom`) and $\sigma_-(\theta) = -\sqrt{d}$
   (`negRealHom`), shows every ring homomorphism $K \to \mathbb{R}$ is one of these two
   (`realRingHom_eq_pos_or_neg`), and characterizes `NumberField.IsTotallyPositive` in both
   real embeddings and rational coordinates (`isTotallyPositive_iff_pos_and_neg`,
   `isTotallyPositive_add_mul_gen_iff`).
2. **Quadratic conjugation invariance**: proves invariance of `unaryTraceForm`, `unaryMin`,
   `minimalVectors`, and `IsPerfectUnaryForm` under `NumberField.quadraticConj`.
3. **Perfection and non-perfection criteria**: proves Koecher-style two-vector coordinate criteria
   for perfection (`isPerfectUnaryForm_of_two_mem_coords`,
   `isPerfectUnaryForm_of_one_and_mem_coords`) and failure of perfection when
   $\mathcal{M}(a) \subseteq \{\pm v\}$ (`not_isPerfectUnaryForm_of_minimalVectors_subset_pair`).
4. **One-dimensional parameterization**: defines `quadFormAt θ t = 1/2 + t θ`, computes its
   positivity domain $4 d t^2 < 1$, its trace form in coordinates, its conjugation symmetry
   `t ↦ -t`, and the interval-concavity identity for `minimalVectors` on open intervals
   (`minimalVectors_quadFormAt_eq_inter_of_mem_Ioo`).
5. **Fundamental domain reduction**: shows every totally positive element of $K$ is
   `PerfectFormEquiv` to `quadFormAt θ t` for some $t$ in a fundamental interval
   $[t_{\mathrm{left}}, t_{\mathrm{right}}]$ (`exists_mem_Icc_perfectFormEquiv_quadFormAt`).
6. **Fundamental unit and Pell bridge**: bridges `IsFundamentalUnit` for $d \equiv 2, 3 \pmod{4}$
   to `(Pell.fundX d, Pell.fundY d)` (`isFundamentalUnit_iff_eq_fundX_fundY`), deduces positivity
   of the rational part (`pos_of_isFundamentalUnit_of_pos_im`), and establishes uniqueness of the
   representation $d = n^2 + r$ with $-n < r \le n$ (`pos_of_sq_add_rem`, `sq_add_rem_unique`).

## Main declarations

- `Papers.«arxiv-2404.01538».posRealHom`, `Papers.«arxiv-2404.01538».negRealHom`
- `Papers.«arxiv-2404.01538».realRingHom_eq_pos_or_neg`
- `Papers.«arxiv-2404.01538».isTotallyPositive_iff_pos_and_neg`
- `Papers.«arxiv-2404.01538».isTotallyPositive_add_mul_gen_iff`
- `Papers.«arxiv-2404.01538».unaryTraceForm_quadraticConj`,
  `Papers.«arxiv-2404.01538».unaryMin_quadraticConj`,
  `Papers.«arxiv-2404.01538».mem_minimalVectors_quadraticConj`,
  `Papers.«arxiv-2404.01538».isPerfectUnaryForm_quadraticConj`
- `Papers.«arxiv-2404.01538».isPerfectUnaryForm_of_two_mem_coords`,
  `Papers.«arxiv-2404.01538».isPerfectUnaryForm_of_one_and_mem_coords`,
  `Papers.«arxiv-2404.01538».not_isPerfectUnaryForm_of_minimalVectors_subset_pair`
- `Papers.«arxiv-2404.01538».quadFormAt`,
  `Papers.«arxiv-2404.01538».quadFormAt_isTotallyPositive_iff`,
  `Papers.«arxiv-2404.01538».unaryTraceForm_quadFormAt_coords`,
  `Papers.«arxiv-2404.01538».quadraticConj_quadFormAt`,
  `Papers.«arxiv-2404.01538».minimalVectors_quadFormAt_eq_inter_of_mem_Ioo`
- `Papers.«arxiv-2404.01538».exists_mem_Icc_perfectFormEquiv_quadFormAt`
- `Papers.«arxiv-2404.01538».isFundamentalUnit_iff_eq_fundX_fundY`,
  `Papers.«arxiv-2404.01538».pos_of_isFundamentalUnit_of_pos_im`,
  `Papers.«arxiv-2404.01538».pos_of_sq_add_rem`, `Papers.«arxiv-2404.01538».sq_add_rem_unique`

## Source correspondence

- `main.tex` (Section 1, lines 61–74, 85–98; Section 2, lines
  102–127, 211–231): real quadratic embeddings, conjugation symmetry of perfect forms, Koecher
  perfection / non-perfection criteria, the 1D fundamental-domain reduction, and the signed-Pell
  fundamental-unit and $d = n^2 + r$ arithmetic setup.
-/

@[expose] public section

open Polynomial NumberField NumberField.InfinitePlace

namespace Papers.arxiv_2404_01538

section RealEmbeddings

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

omit [NumberField K] in
/-- A nonnegative radicand of a quadratic presentation is strictly positive, since the radicand
is not a rational square. -/
lemma radicand_pos_of_nonneg (hmin : minpoly ℤ θ = X ^ 2 - C d) (hd : 0 ≤ d) : 0 < d := by
  refine lt_of_le_of_ne hd (fun h0 => ?_)
  subst h0
  exact not_isSquare_radicand hmin ⟨0, by norm_num⟩

omit [NumberField K] in
/-- A quadratic presentation with nonnegative radicand has radicand at least $2$. -/
lemma two_le_radicand_of_nonneg (hmin : minpoly ℤ θ = X ^ 2 - C d) (hd : 0 ≤ d) : 2 ≤ d := by
  have hpos := radicand_pos_of_nonneg hmin hd
  have hne1 : d ≠ 1 := by
    rintro rfl
    exact not_isSquare_radicand hmin ⟨1, by norm_num⟩
  omega

omit [NumberField K] in
/-- The radicand of a quadratic presentation is not an integer square. -/
lemma not_isSquare_int_radicand (hmin : minpoly ℤ θ = X ^ 2 - C d) : ¬ IsSquare d := by
  rintro ⟨k, hk⟩
  exact not_isSquare_radicand hmin ⟨(k : ℚ), by exact_mod_cast hk⟩

/-- The positive real embedding $K \to \mathbb{R}$ sending $\theta \mapsto \sqrt{d}$. -/
noncomputable def posRealHom (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 ≤ d) : K →+* ℝ :=
  ((PowerBasis.ofAdjoinEqTop' θ.isIntegral_coe.tower_top hgen).lift (Real.sqrt d) (by
    rw [PowerBasis.ofAdjoinEqTop'_gen, minpoly_rat_quadratic hmin]
    simp only [map_sub, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_intCast]
    rw [Real.sq_sqrt (by exact_mod_cast hd), sub_self])).toRingHom

/-- The negative real embedding $K \to \mathbb{R}$ sending $\theta \mapsto -\sqrt{d}$. -/
noncomputable def negRealHom (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 ≤ d) : K →+* ℝ :=
  ((PowerBasis.ofAdjoinEqTop' θ.isIntegral_coe.tower_top hgen).lift (-Real.sqrt d) (by
    rw [PowerBasis.ofAdjoinEqTop'_gen, minpoly_rat_quadratic hmin]
    simp only [map_sub, map_pow, aeval_X, aeval_C, eq_ratCast, Rat.cast_intCast, neg_sq]
    rw [Real.sq_sqrt (by exact_mod_cast hd), sub_self])).toRingHom

/-- The positive real embedding sends the generator $\theta$ to $\sqrt{d}$. -/
@[simp, grind =]
lemma posRealHom_gen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 ≤ d) :
    posRealHom hmin hgen hd (θ : K) = Real.sqrt d :=
  calc posRealHom hmin hgen hd (θ : K)
      = posRealHom hmin hgen hd
          (PowerBasis.ofAdjoinEqTop' θ.isIntegral_coe.tower_top hgen).gen :=
        congrArg (posRealHom hmin hgen hd)
          (PowerBasis.ofAdjoinEqTop'_gen θ.isIntegral_coe.tower_top hgen).symm
    _ = Real.sqrt d := PowerBasis.lift_gen _ _ _

/-- The negative real embedding sends the generator $\theta$ to $-\sqrt{d}$. -/
@[simp, grind =]
lemma negRealHom_gen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 ≤ d) :
    negRealHom hmin hgen hd (θ : K) = -Real.sqrt d :=
  calc negRealHom hmin hgen hd (θ : K)
      = negRealHom hmin hgen hd
          (PowerBasis.ofAdjoinEqTop' θ.isIntegral_coe.tower_top hgen).gen :=
        congrArg (negRealHom hmin hgen hd)
          (PowerBasis.ofAdjoinEqTop'_gen θ.isIntegral_coe.tower_top hgen).symm
    _ = -Real.sqrt d := PowerBasis.lift_gen _ _ _

/-- Coordinate evaluation of `posRealHom` on $a + b\theta$. -/
lemma posRealHom_add_mul_gen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 ≤ d) (a b : ℚ) :
    posRealHom hmin hgen hd (algebraMap ℚ K a + algebraMap ℚ K b * (θ : K)) =
      (a : ℝ) + (b : ℝ) * Real.sqrt d := by
  simp [eq_ratCast]

/-- Coordinate evaluation of `negRealHom` on $a + b\theta$. -/
lemma negRealHom_add_mul_gen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 ≤ d) (a b : ℚ) :
    negRealHom hmin hgen hd (algebraMap ℚ K a + algebraMap ℚ K b * (θ : K)) =
      (a : ℝ) - (b : ℝ) * Real.sqrt d := by
  simp [eq_ratCast]
  ring

/-- Composing `posRealHom` with quadratic conjugation yields `negRealHom`. -/
lemma posRealHom_quadraticConj (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 ≤ d) (x : K) :
    posRealHom hmin hgen hd (quadraticConj hmin hgen x) = negRealHom hmin hgen hd x := by
  have halg : (posRealHom hmin hgen hd).toRatAlgHom.comp
      (quadraticConj hmin hgen).toAlgHom = (negRealHom hmin hgen hd).toRatAlgHom := by
    apply AlgHom.ext_of_adjoin_eq_top hgen
    rintro y rfl
    simp
  exact AlgHom.congr_fun halg x

/-- Composing `negRealHom` with quadratic conjugation yields `posRealHom`. -/
lemma negRealHom_quadraticConj (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 ≤ d) (x : K) :
    negRealHom hmin hgen hd (quadraticConj hmin hgen x) = posRealHom hmin hgen hd x := by
  rw [← posRealHom_quadraticConj hmin hgen hd, quadraticConj_involutive]

/-- Every ring homomorphism $K \to \mathbb{R}$ equals `posRealHom` or `negRealHom`. -/
theorem realRingHom_eq_pos_or_neg (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 ≤ d) (σ : K →+* ℝ) :
    σ = posRealHom hmin hgen hd ∨ σ = negRealHom hmin hgen hd := by
  rcases realRingHom_eq_or_eq_comp_quadraticConj hmin hgen (posRealHom hmin hgen hd) σ with
    h | h
  · exact Or.inl h
  · refine Or.inr (RingHom.ext fun x => ?_)
    rw [h x, posRealHom_quadraticConj]

omit [NumberField K] in
private lemma exists_infinitePlace_isReal_embedding_eq (σ : K →+* ℝ) :
    ∃ (w : InfinitePlace K) (hw : w.IsReal), embedding_of_isReal hw = σ := by
  let φ : K →+* ℂ := Complex.ofRealHom.comp σ
  have hφ : ComplexEmbedding.IsReal φ := by
    rw [ComplexEmbedding.isReal_iff]
    ext x
    simp [φ]
  refine ⟨InfinitePlace.mk φ, isReal_mk_iff.mpr hφ, ?_⟩
  ext x
  apply Complex.ofReal_injective
  rw [embedding_of_isReal_apply, embedding_mk_eq_of_isReal hφ]
  rfl

/-- An element of a real quadratic field $K = \mathbb{Q}(\sqrt{d})$ is totally positive if and
only if its images under `posRealHom` and `negRealHom` are both strictly positive. -/
theorem isTotallyPositive_iff_pos_and_neg (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 ≤ d) {x : K} :
    NumberField.IsTotallyPositive x ↔
      0 < posRealHom hmin hgen hd x ∧ 0 < negRealHom hmin hgen hd x := by
  rw [NumberField.isTotallyPositive_iff]
  refine ⟨fun h => ?_, fun ⟨hpos, hneg⟩ w hw => ?_⟩
  · obtain ⟨wp, hwp, hep⟩ := exists_infinitePlace_isReal_embedding_eq (posRealHom hmin hgen hd)
    obtain ⟨wn, hwn, hen⟩ := exists_infinitePlace_isReal_embedding_eq (negRealHom hmin hgen hd)
    exact ⟨hep ▸ h wp hwp, hen ▸ h wn hwn⟩
  · rcases realRingHom_eq_pos_or_neg hmin hgen hd (embedding_of_isReal hw) with hσ | hσ
    · rwa [hσ]
    · rwa [hσ]

/-- Real characterization of total positivity for $a + b\theta$ ($a, b \in \mathbb{Q}$). -/
theorem isTotallyPositive_add_mul_gen_iff_real (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 ≤ d) (a b : ℚ) :
    NumberField.IsTotallyPositive (algebraMap ℚ K a + algebraMap ℚ K b * (θ : K)) ↔
      0 < (a : ℝ) + (b : ℝ) * Real.sqrt d ∧ 0 < (a : ℝ) - (b : ℝ) * Real.sqrt d := by
  rw [isTotallyPositive_iff_pos_and_neg hmin hgen hd, posRealHom_add_mul_gen,
    negRealHom_add_mul_gen]

/-- Rational characterization of total positivity for $a + b\theta$: $a > 0$ and $d b^2 < a^2$. -/
theorem isTotallyPositive_add_mul_gen_iff (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 < d) (a b : ℚ) :
    NumberField.IsTotallyPositive (algebraMap ℚ K a + algebraMap ℚ K b * (θ : K)) ↔
      0 < a ∧ (d : ℚ) * b ^ 2 < a ^ 2 := by
  rw [isTotallyPositive_add_mul_gen_iff_real hmin hgen hd.le]
  have hdR : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd.le
  have hsq : ((b : ℝ) * Real.sqrt d) ^ 2 = (d : ℝ) * (b : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hdR]
    ring
  refine ⟨fun ⟨h1, h2⟩ => ⟨?_, ?_⟩, fun ⟨ha, hdb⟩ => ?_⟩
  · have haR : (0 : ℝ) < (a : ℝ) := by linarith
    exact_mod_cast haR
  · have hprod : (0 : ℝ) < ((a : ℝ) + (b : ℝ) * Real.sqrt d) * ((a : ℝ) - (b : ℝ) * Real.sqrt d) :=
      mul_pos h1 h2
    have hdiff : (d : ℝ) * (b : ℝ) ^ 2 < (a : ℝ) ^ 2 := by
      linarith [show ((a : ℝ) + (b : ℝ) * Real.sqrt d) * ((a : ℝ) - (b : ℝ) * Real.sqrt d) =
        (a : ℝ) ^ 2 - (d : ℝ) * (b : ℝ) ^ 2 by linear_combination -hsq]
    exact_mod_cast hdiff
  · have hsq_lt : ((b : ℝ) * Real.sqrt d) ^ 2 < (a : ℝ) ^ 2 := by
      rw [hsq]
      exact_mod_cast hdb
    obtain ⟨h1, h2⟩ := abs_lt_of_sq_lt_sq' hsq_lt (by exact_mod_cast ha.le)
    exact ⟨by linarith, by linarith⟩

/-- Sums of totally positive elements are totally positive. -/
lemma isTotallyPositive_add {x y : K} (hx : NumberField.IsTotallyPositive x)
    (hy : NumberField.IsTotallyPositive y) : NumberField.IsTotallyPositive (x + y) :=
  NumberField.isTotallyPositive_iff.mpr fun w hw => by
    rw [map_add]
    exact add_pos (NumberField.isTotallyPositive_iff.mp hx w hw)
      (NumberField.isTotallyPositive_iff.mp hy w hw)

end RealEmbeddings

section ConjugationInvariance

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-- The trace form `unaryTraceForm` is invariant under simultaneous quadratic conjugation of the
form coefficient and the integral argument. -/
@[simp]
theorem unaryTraceForm_quadraticConj (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a : K) (x : 𝓞 K) :
    unaryTraceForm (quadraticConj hmin hgen a) (ringOfIntegersQuadraticConj hmin hgen x) =
      unaryTraceForm a x := by
  rw [unaryTraceForm_def, unaryTraceForm_def, coe_ringOfIntegersQuadraticConj, ← map_pow,
    ← map_mul]
  exact Algebra.trace_eq_of_algEquiv (quadraticConj hmin hgen) (a * (x : K) ^ 2)

private lemma isUnaryMin_quadraticConj_iff (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a : K) (m : ℚ) :
    IsUnaryMin (quadraticConj hmin hgen a) m ↔ IsUnaryMin a m := by
  let σO := ringOfIntegersQuadraticConj hmin hgen
  have hzero : ∀ x : 𝓞 K, σO x ≠ 0 ↔ x ≠ 0 := fun x =>
    not_congr (map_eq_zero_iff σO σO.injective)
  refine ⟨fun ⟨⟨x₀, hx₀, hxeq⟩, hle⟩ =>
      ⟨⟨σO x₀, (hzero x₀).mpr hx₀, ?_⟩, fun x hx => ?_⟩,
    fun ⟨⟨x₀, hx₀, hxeq⟩, hle⟩ =>
      ⟨⟨σO x₀, (hzero x₀).mpr hx₀, ?_⟩, fun x hx => ?_⟩⟩
  · rw [← unaryTraceForm_quadraticConj hmin hgen a (σO x₀),
      ringOfIntegersQuadraticConj_involutive hmin hgen x₀]
    exact hxeq
  · rw [← unaryTraceForm_quadraticConj hmin hgen]
    exact hle (σO x) ((hzero x).mpr hx)
  · rw [unaryTraceForm_quadraticConj]
    exact hxeq
  · have h1 := hle (σO x) ((hzero x).mpr hx)
    rwa [← unaryTraceForm_quadraticConj hmin hgen a (σO x),
      ringOfIntegersQuadraticConj_involutive hmin hgen x] at h1

/-- Quadratic conjugation preserves the unary minimum $\mu(a)$. -/
@[simp]
theorem unaryMin_quadraticConj (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a : K) :
    unaryMin (quadraticConj hmin hgen a) = unaryMin a := by
  classical
  by_cases h : ∃ m : ℚ, IsUnaryMin a m
  · have hm : IsUnaryMin a (unaryMin a) := isUnaryMin_unaryMin_of_exists h
    have hm' : IsUnaryMin (quadraticConj hmin hgen a) (unaryMin a) :=
      (isUnaryMin_quadraticConj_iff hmin hgen a (unaryMin a)).mpr hm
    exact (isUnaryMin_unaryMin_of_exists ⟨_, hm'⟩).unique hm'
  · have h' : ¬ ∃ m : ℚ, IsUnaryMin (quadraticConj hmin hgen a) m := by
      rintro ⟨m, hm⟩
      exact h ⟨m, (isUnaryMin_quadraticConj_iff hmin hgen a m).mp hm⟩
    have h1 : unaryMin (quadraticConj hmin hgen a) = 0 := by
      change (if h₀ : ∃ m : ℚ, IsUnaryMin (quadraticConj hmin hgen a) m then
        Classical.choose h₀ else 0) = 0
      exact dite_eq_right h'
    have h2 : unaryMin a = 0 := by
      change (if h₀ : ∃ m : ℚ, IsUnaryMin a m then Classical.choose h₀ else 0) = 0
      exact dite_eq_right h
    exact h1.trans h2.symm

/-- Quadratic conjugation maps minimal vectors of $a$ to minimal vectors of its conjugate. -/
theorem mem_minimalVectors_quadraticConj (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a : K) (x : 𝓞 K) :
    ringOfIntegersQuadraticConj hmin hgen x ∈ minimalVectors (quadraticConj hmin hgen a) ↔
      x ∈ minimalVectors a := by
  simp only [mem_minimalVectors_iff, unaryTraceForm_quadraticConj, unaryMin_quadraticConj]

/-- Membership characterization of `minimalVectors` under quadratic conjugation. -/
theorem mem_minimalVectors_quadraticConj_iff (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a : K) (x : 𝓞 K) :
    x ∈ minimalVectors (quadraticConj hmin hgen a) ↔
      ringOfIntegersQuadraticConj hmin hgen x ∈ minimalVectors a := by
  conv_lhs => rw [← ringOfIntegersQuadraticConj_involutive hmin hgen x]
  exact mem_minimalVectors_quadraticConj hmin hgen a _

/-- The minimal vectors of the quadratic conjugate are the conjugate image of `minimalVectors`. -/
theorem minimalVectors_quadraticConj (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a : K) :
    minimalVectors (quadraticConj hmin hgen a) =
      ringOfIntegersQuadraticConj hmin hgen '' minimalVectors a := by
  ext x
  refine ⟨fun hx => ⟨ringOfIntegersQuadraticConj hmin hgen x,
      (mem_minimalVectors_quadraticConj_iff hmin hgen a x).mp hx,
      ringOfIntegersQuadraticConj_involutive hmin hgen x⟩, ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact (mem_minimalVectors_quadraticConj hmin hgen a y).mpr hy

/-- Quadratic conjugation preserves perfection of unary forms. -/
theorem isPerfectUnaryForm_quadraticConj (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {a : K} (ha : IsPerfectUnaryForm a) :
    IsPerfectUnaryForm (quadraticConj hmin hgen a) := by
  refine ⟨ha.1.map (quadraticConj hmin hgen).toRingHom, fun b hb hμ hM => ?_⟩
  let b' := quadraticConj hmin hgen b
  have hb'_tp : NumberField.IsTotallyPositive b' := hb.map (quadraticConj hmin hgen).toRingHom
  have hμ' : unaryMin b' = unaryMin a := by
    rw [show b' = quadraticConj hmin hgen b from rfl, unaryMin_quadraticConj, hμ,
      unaryMin_quadraticConj]
  have hM' : minimalVectors b' = minimalVectors a := by
    ext x
    rw [show b' = quadraticConj hmin hgen b from rfl, mem_minimalVectors_quadraticConj_iff, hM,
      mem_minimalVectors_quadraticConj]
  have hb'_eq : b' = a := ha.2 b' hb'_tp hμ' hM'
  calc b = quadraticConj hmin hgen b' := (quadraticConj_involutive hmin hgen b).symm
    _ = quadraticConj hmin hgen a := by rw [hb'_eq]

/-- A unary form is perfect if and only if its quadratic conjugate is perfect. -/
@[simp]
theorem isPerfectUnaryForm_quadraticConj_iff (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a : K) :
    IsPerfectUnaryForm (quadraticConj hmin hgen a) ↔ IsPerfectUnaryForm a := by
  refine ⟨fun h => ?_, isPerfectUnaryForm_quadraticConj hmin hgen⟩
  have h' := isPerfectUnaryForm_quadraticConj hmin hgen h
  rwa [quadraticConj_involutive] at h'

end ConjugationInvariance

section PerfectionCriteria

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-- Trace formula in the $\mathbb{Q}$-basis $\{1, \theta\}$:
$\mathrm{Tr}_{K/\mathbb{Q}}(a + b\theta) = 2a$. -/
lemma trace_add_mul_gen (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a b : ℚ) :
    Algebra.trace ℚ K (algebraMap ℚ K a + algebraMap ℚ K b * (θ : K)) = 2 * a := by
  rw [map_add, ← Algebra.smul_def, map_smul, smul_eq_mul, trace_gen_eq_zero hmin, mul_zero,
    add_zero, Algebra.trace_algebraMap, finrank_rat_eq_two hmin hgen]
  simp [nsmul_eq_mul]

/-- Trace formula for `(c₀ + c₁ θ) * (u + v θ)^2`. -/
lemma trace_mul_sq_coords (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (c₀ c₁ u v : ℚ) :
    Algebra.trace ℚ K
      ((algebraMap ℚ K c₀ + algebraMap ℚ K c₁ * (θ : K)) *
        (algebraMap ℚ K u + algebraMap ℚ K v * (θ : K)) ^ 2) =
      2 * (c₀ * (u ^ 2 + (d : ℚ) * v ^ 2) + (d : ℚ) * c₁ * (2 * u * v)) := by
  have hθ2 : (θ : K) ^ 2 = (d : K) := by
    rw [coe_gen_sq_ratCast hmin, eq_ratCast, Rat.cast_intCast]
  have hθ3 : (θ : K) ^ 3 = (d : K) * (θ : K) := by
    rw [pow_succ, hθ2]
  have hid :
      (algebraMap ℚ K c₀ + algebraMap ℚ K c₁ * (θ : K)) *
          (algebraMap ℚ K u + algebraMap ℚ K v * (θ : K)) ^ 2 =
        algebraMap ℚ K (c₀ * (u ^ 2 + (d : ℚ) * v ^ 2) + (d : ℚ) * c₁ * (2 * u * v)) +
          algebraMap ℚ K (c₀ * (2 * u * v) + c₁ * (u ^ 2 + (d : ℚ) * v ^ 2)) * (θ : K) := by
    simp only [eq_ratCast]
    push_cast
    linear_combination ((c₀ : K) * (v : K) ^ 2 + 2 * (c₁ : K) * (u : K) * (v : K)) * hθ2 +
      ((c₁ : K) * (v : K) ^ 2) * hθ3
  rw [hid, trace_add_mul_gen hmin hgen]

/-- **Two-vector perfection criterion in coordinates**: if two minimal vectors of $a$ have linearly
independent squares $(u_1^2 + d v_1^2, 2 u_1 v_1)$ and $(u_2^2 + d v_2^2, 2 u_2 v_2)$ over
$\mathbb{Q}$, then $a x^2$ is a perfect unary form. -/
theorem isPerfectUnaryForm_of_two_mem_coords (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 ≤ d) {a : K}
    (ha : NumberField.IsTotallyPositive a) {x₁ x₂ : 𝓞 K}
    (hx₁ : x₁ ∈ minimalVectors a) (hx₂ : x₂ ∈ minimalVectors a) {u₁ v₁ u₂ v₂ : ℚ}
    (h₁ : (x₁ : K) = algebraMap ℚ K u₁ + algebraMap ℚ K v₁ * (θ : K))
    (h₂ : (x₂ : K) = algebraMap ℚ K u₂ + algebraMap ℚ K v₂ * (θ : K))
    (hdet : (u₁ ^ 2 + (d : ℚ) * v₁ ^ 2) * (2 * u₂ * v₂) ≠
      (u₂ ^ 2 + (d : ℚ) * v₂ ^ 2) * (2 * u₁ * v₁)) :
    IsPerfectUnaryForm a := by
  have : IsTotallyReal K := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hd
  refine (isPerfectUnaryForm_iff_trace_orthogonal_eq_zero ha).mpr fun c hc => ?_
  obtain ⟨c₁, c₀, rfl⟩ := exists_eq_add_mul_gen hmin hgen c
  have htr₁ : Algebra.trace ℚ K
      ((algebraMap ℚ K c₀ + algebraMap ℚ K c₁ * (θ : K)) * (x₁ : K) ^ 2) = 0 := hc x₁ hx₁
  have htr₂ : Algebra.trace ℚ K
      ((algebraMap ℚ K c₀ + algebraMap ℚ K c₁ * (θ : K)) * (x₂ : K) ^ 2) = 0 := hc x₂ hx₂
  rw [h₁, trace_mul_sq_coords hmin hgen] at htr₁
  rw [h₂, trace_mul_sq_coords hmin hgen] at htr₂
  set A₁ := u₁ ^ 2 + (d : ℚ) * v₁ ^ 2
  set B₁ := 2 * u₁ * v₁
  set A₂ := u₂ ^ 2 + (d : ℚ) * v₂ ^ 2
  set B₂ := 2 * u₂ * v₂
  have hdet0 : A₁ * B₂ - A₂ * B₁ ≠ 0 := sub_ne_zero.mpr hdet
  have heq₁ : c₀ * A₁ + (d : ℚ) * c₁ * B₁ = 0 := by linarith
  have heq₂ : c₀ * A₂ + (d : ℚ) * c₁ * B₂ = 0 := by linarith
  have hc₀_mul : c₀ * (A₁ * B₂ - A₂ * B₁) = 0 := by
    linear_combination B₂ * heq₁ - B₁ * heq₂
  have hc₁_mul : ((d : ℚ) * c₁) * (A₁ * B₂ - A₂ * B₁) = 0 := by
    linear_combination A₁ * heq₂ - A₂ * heq₁
  have hc₀ : c₀ = 0 := (mul_eq_zero.mp hc₀_mul).resolve_right hdet0
  have hd_ne : (d : ℚ) ≠ 0 := by
    exact_mod_cast (radicand_pos_of_nonneg hmin hd).ne'
  have hdc₁ : (d : ℚ) * c₁ = 0 := (mul_eq_zero.mp hc₁_mul).resolve_right hdet0
  have hc₁ : c₁ = 0 := (mul_eq_zero.mp hdc₁).resolve_left hd_ne
  simp [hc₀, hc₁]

/-- Specialization of `isPerfectUnaryForm_of_two_mem_coords` when $1 \in \mathcal{M}(a)$ and
another minimal vector $x = u + v\theta \in \mathcal{M}(a)$ has $u \neq 0$ and $v \neq 0$. -/
theorem isPerfectUnaryForm_of_one_and_mem_coords (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 ≤ d) {a : K}
    (ha : NumberField.IsTotallyPositive a) (h1 : (1 : 𝓞 K) ∈ minimalVectors a)
    {x : 𝓞 K} (hx : x ∈ minimalVectors a) {u v : ℚ}
    (hxcoord : (x : K) = algebraMap ℚ K u + algebraMap ℚ K v * (θ : K))
    (hu : u ≠ 0) (hv : v ≠ 0) :
    IsPerfectUnaryForm a := by
  refine isPerfectUnaryForm_of_two_mem_coords hmin hgen hd ha h1 hx (u₁ := 1) (v₁ := 0)
    (u₂ := u) (v₂ := v) (by simp) hxcoord ?_
  intro heq
  have huv : 2 * u * v = 0 := by linear_combination heq
  rcases mul_eq_zero.mp huv with h2u | hv0
  · rcases mul_eq_zero.mp h2u with h2 | hu0
    · norm_num at h2
    · exact hu hu0
  · exact hv hv0

/-- A positive unary form whose minimal vectors lie in a single pair $\{\pm v\}$ is not perfect. -/
theorem not_isPerfectUnaryForm_of_minimalVectors_subset_pair (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 ≤ d) {a : K}
    (ha : NumberField.IsTotallyPositive a) {v : 𝓞 K} (hv : v ≠ 0)
    (hsub : minimalVectors a ⊆ {v, -v}) :
    ¬ IsPerfectUnaryForm a := by
  have : IsTotallyReal K := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hd
  rw [isPerfectUnaryForm_iff_trace_orthogonal_eq_zero ha]
  intro horth
  have hvK : (v : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hv
  have hv2 : (v : K) ^ 2 ≠ 0 := pow_ne_zero 2 hvK
  have hc0 : (θ : K) / (v : K) ^ 2 = 0 := by
    refine horth ((θ : K) / (v : K) ^ 2) fun x hx => ?_
    have hxmem : x = v ∨ x = -v := by simpa using hsub hx
    have hx2 : (x : K) ^ 2 = (v : K) ^ 2 := by
      rcases hxmem with rfl | rfl <;> simp
    rw [hx2, div_mul_cancel₀ _ hv2, trace_gen_eq_zero hmin]
  exact coe_gen_ne_zero hmin ((div_eq_zero_iff.mp hc0).resolve_right hv2)

end PerfectionCriteria

section QuadFormAt

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

/-- The one-parameter family of unary forms $\frac{1}{2} + t\theta$ ($t \in \mathbb{Q}$)
normalized to trace $1$. -/
noncomputable def quadFormAt (θ : 𝓞 K) (t : ℚ) : K :=
  algebraMap ℚ K (1 / 2) + algebraMap ℚ K t * (θ : K)

/-- Definitional formula for `quadFormAt`. -/
lemma quadFormAt_def (θ : 𝓞 K) (t : ℚ) :
    quadFormAt θ t = algebraMap ℚ K (1 / 2) + algebraMap ℚ K t * (θ : K) :=
  rfl

/-- `quadFormAt θ t` is totally positive iff $4 d t^2 < 1$. -/
theorem quadFormAt_isTotallyPositive_iff (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 < d) (t : ℚ) :
    NumberField.IsTotallyPositive (quadFormAt θ t) ↔ 4 * (d : ℚ) * t ^ 2 < 1 := by
  rw [quadFormAt_def, isTotallyPositive_add_mul_gen_iff hmin hgen hd (1 / 2) t]
  constructor
  · rintro ⟨_, hlt⟩
    linarith
  · intro hlt
    exact ⟨by norm_num, by linarith⟩

/-- Coordinate formula for `unaryTraceForm (quadFormAt θ t) x`. -/
theorem unaryTraceForm_quadFormAt_coords (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (t : ℚ) {x : 𝓞 K} {x₀ x₁ : ℚ}
    (hx : (x : K) = algebraMap ℚ K x₀ + algebraMap ℚ K x₁ * (θ : K)) :
    unaryTraceForm (quadFormAt θ t) x =
      x₀ ^ 2 + (d : ℚ) * x₁ ^ 2 + 4 * (d : ℚ) * x₀ * x₁ * t := by
  rw [unaryTraceForm_def, quadFormAt_def, hx, trace_mul_sq_coords hmin hgen]
  ring

/-- `quadFormAt θ t` evaluates to $1$ at $x = 1$. -/
@[simp]
lemma unaryTraceForm_quadFormAt_one (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (t : ℚ) :
    unaryTraceForm (quadFormAt θ t) 1 = 1 := by
  have h1 := unaryTraceForm_quadFormAt_coords hmin hgen t (x := (1 : 𝓞 K)) (x₀ := 1) (x₁ := 0)
    (by simp)
  linarith

/-- Quadratic conjugation sends `quadFormAt θ t` to `quadFormAt θ (-t)`. -/
@[simp]
lemma quadraticConj_quadFormAt (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (t : ℚ) :
    quadraticConj hmin hgen (quadFormAt θ t) = quadFormAt θ (-t) := by
  rw [quadFormAt_def, quadFormAt_def, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes,
    quadraticConj_gen, map_neg]
  ring

private lemma quadFormAt_affine_comb (θ : 𝓞 K) {u v t : ℚ} (huv : u ≠ v) :
    quadFormAt θ t =
      algebraMap ℚ K ((v - t) / (v - u)) * quadFormAt θ u +
        algebraMap ℚ K ((t - u) / (v - u)) * quadFormAt θ v := by
  have hvu : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have hsum : (v - t) / (v - u) + (t - u) / (v - u) = 1 := by
    field_simp
    ring
  have hmix : ((v - t) / (v - u)) * u + ((t - u) / (v - u)) * v = t := by
    field_simp
    ring
  calc quadFormAt θ t
      = algebraMap ℚ K (1 / 2) + algebraMap ℚ K t * (θ : K) := rfl
    _ = algebraMap ℚ K ((v - t) / (v - u) * (1 / 2) + (t - u) / (v - u) * (1 / 2)) +
          algebraMap ℚ K (((v - t) / (v - u)) * u + ((t - u) / (v - u)) * v) * (θ : K) := by
          rw [hmix, show (v - t) / (v - u) * (1 / 2) + (t - u) / (v - u) * (1 / 2) =
            ((v - t) / (v - u) + (t - u) / (v - u)) * (1 / 2) by ring, hsum, one_mul]
    _ = algebraMap ℚ K ((v - t) / (v - u)) * quadFormAt θ u +
          algebraMap ℚ K ((t - u) / (v - u)) * quadFormAt θ v := by
          simp only [quadFormAt_def, map_add, map_mul]
          ring

/-- **Interval concavity for minimal vectors**: if $u < v$ lie in the positivity domain and share
a nonzero minimal vector $x_0$, then every $t \in (u, v)$ has minimal vector set equal to
$\mathcal{M}(\mathrm{quadFormAt}\,\theta\,u) \cap \mathcal{M}(\mathrm{quadFormAt}\,\theta\,v)$. -/
theorem minimalVectors_quadFormAt_eq_inter_of_mem_Ioo (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 ≤ d) {u v : ℚ} (huv : u < v)
    (hu : 4 * (d : ℚ) * u ^ 2 < 1) (hv : 4 * (d : ℚ) * v ^ 2 < 1)
    {x₀ : 𝓞 K} (hx₀ : x₀ ≠ 0)
    (hx₀u : x₀ ∈ minimalVectors (quadFormAt θ u))
    (hx₀v : x₀ ∈ minimalVectors (quadFormAt θ v))
    {t : ℚ} (ht : t ∈ Set.Ioo u v) :
    minimalVectors (quadFormAt θ t) =
      minimalVectors (quadFormAt θ u) ∩ minimalVectors (quadFormAt θ v) := by
  have : IsTotallyReal K := isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hd
  have hd_pos : 0 < d := radicand_pos_of_nonneg hmin hd
  have hu_tp : NumberField.IsTotallyPositive (quadFormAt θ u) :=
    (quadFormAt_isTotallyPositive_iff hmin hgen hd_pos u).mpr hu
  have hv_tp : NumberField.IsTotallyPositive (quadFormAt θ v) :=
    (quadFormAt_isTotallyPositive_iff hmin hgen hd_pos v).mpr hv
  let lam : ℚ := (v - t) / (v - u)
  let mu : ℚ := (t - u) / (v - u)
  have hlam : 0 < lam := div_pos (sub_pos.mpr ht.2) (sub_pos.mpr huv)
  have hmu : 0 < mu := div_pos (sub_pos.mpr ht.1) (sub_pos.mpr huv)
  have haff : quadFormAt θ t =
      algebraMap ℚ K lam * quadFormAt θ u + algebraMap ℚ K mu * quadFormAt θ v :=
    quadFormAt_affine_comb θ huv.ne
  have ht_tp : NumberField.IsTotallyPositive (quadFormAt θ t) := by
    rw [haff]
    exact isTotallyPositive_add ((isTotallyPositive_ratCast hlam).mul hu_tp)
      ((isTotallyPositive_ratCast hmu).mul hv_tp)
  have hform : ∀ x : 𝓞 K, unaryTraceForm (quadFormAt θ t) x =
      lam * unaryTraceForm (quadFormAt θ u) x + mu * unaryTraceForm (quadFormAt θ v) x := by
    intro x
    rw [haff, unaryTraceForm_add_left, unaryTraceForm_ratCast_mul, unaryTraceForm_ratCast_mul]
  have hx₀u_eq : unaryTraceForm (quadFormAt θ u) x₀ = unaryMin (quadFormAt θ u) := hx₀u
  have hx₀v_eq : unaryTraceForm (quadFormAt θ v) x₀ = unaryMin (quadFormAt θ v) := hx₀v
  have hμt : unaryMin (quadFormAt θ t) =
      lam * unaryMin (quadFormAt θ u) + mu * unaryMin (quadFormAt θ v) := by
    refine unaryMin_eq_of_le ⟨x₀, hx₀, ?_⟩ fun x hx => ?_
    · rw [hform, hx₀u_eq, hx₀v_eq]
    · rw [hform]
      have hle_u := unaryMin_le_of_ne_zero hu_tp hx
      have hle_v := unaryMin_le_of_ne_zero hv_tp hx
      nlinarith
  ext x
  simp only [Set.mem_inter_iff, mem_minimalVectors_iff, hμt, hform]
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    have hz : unaryTraceForm (quadFormAt θ t) 0 = unaryMin (quadFormAt θ t) := by
      rw [hform, hμt]
      exact h
    exact zero_notMem_minimalVectors ht_tp hz
  have hle_u := unaryMin_le_of_ne_zero hu_tp hx0
  have hle_v := unaryMin_le_of_ne_zero hv_tp hx0
  have hdiff_u : 0 ≤ unaryTraceForm (quadFormAt θ u) x - unaryMin (quadFormAt θ u) :=
    sub_nonneg.mpr hle_u
  have hdiff_v : 0 ≤ unaryTraceForm (quadFormAt θ v) x - unaryMin (quadFormAt θ v) :=
    sub_nonneg.mpr hle_v
  have hsum_zero : lam * (unaryTraceForm (quadFormAt θ u) x - unaryMin (quadFormAt θ u)) +
      mu * (unaryTraceForm (quadFormAt θ v) x - unaryMin (quadFormAt θ v)) = 0 := by
    linarith
  have hterm1 : lam * (unaryTraceForm (quadFormAt θ u) x - unaryMin (quadFormAt θ u)) = 0 := by
    nlinarith
  have hterm2 : mu * (unaryTraceForm (quadFormAt θ v) x - unaryMin (quadFormAt θ v)) = 0 := by
    nlinarith
  have hu_eq : unaryTraceForm (quadFormAt θ u) x - unaryMin (quadFormAt θ u) = 0 :=
    (mul_eq_zero.mp hterm1).resolve_left hlam.ne'
  have hv_eq : unaryTraceForm (quadFormAt θ v) x - unaryMin (quadFormAt θ v) = 0 :=
    (mul_eq_zero.mp hterm2).resolve_left hmu.ne'
  exact ⟨sub_eq_zero.mp hu_eq, sub_eq_zero.mp hv_eq⟩

end QuadFormAt

section FundamentalDomain

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

private lemma exists_homotheticEquiv_quadFormAt (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 < d) {a : K}
    (ha : NumberField.IsTotallyPositive a) :
    ∃ t : ℚ, 4 * (d : ℚ) * t ^ 2 < 1 ∧ HomotheticEquiv a (quadFormAt θ t) := by
  obtain ⟨a₁, a₀, rfl⟩ := exists_eq_add_mul_gen hmin hgen a
  have ha_pos : 0 < a₀ := ((isTotallyPositive_add_mul_gen_iff hmin hgen hd a₀ a₁).mp ha).1
  have hq : 0 < (2 * a₀)⁻¹ := inv_pos.mpr (by linarith)
  let t : ℚ := a₁ / (2 * a₀)
  have heq : quadFormAt θ t = algebraMap ℚ K (2 * a₀)⁻¹ *
      (algebraMap ℚ K a₀ + algebraMap ℚ K a₁ * (θ : K)) := by
    simp only [quadFormAt_def, t, mul_add]
    congr 1
    · rw [← map_mul]
      congr 1
      field_simp
    · rw [← mul_assoc, ← map_mul]
      congr 2
      field_simp
  have hhom : HomotheticEquiv (algebraMap ℚ K a₀ + algebraMap ℚ K a₁ * (θ : K))
      (quadFormAt θ t) := ⟨(2 * a₀)⁻¹, hq, heq⟩
  have ht_tp : NumberField.IsTotallyPositive (quadFormAt θ t) := by
    rw [heq]
    exact (isTotallyPositive_ratCast hq).mul ha
  exact ⟨t, (quadFormAt_isTotallyPositive_iff hmin hgen hd t).mp ht_tp, hhom⟩

private noncomputable def embeddingRatio (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 ≤ d) (b : K) : ℝ :=
  posRealHom hmin hgen hd b / negRealHom hmin hgen hd b

private lemma embeddingRatio_pos (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 ≤ d) {b : K}
    (hb : NumberField.IsTotallyPositive b) : 0 < embeddingRatio hmin hgen hd b := by
  obtain ⟨h1, h2⟩ := (isTotallyPositive_iff_pos_and_neg hmin hgen hd).mp hb
  exact div_pos h1 h2

private lemma embeddingRatio_ratCast_mul (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 ≤ d) {q : ℚ} (hq : q ≠ 0) (b : K) :
    embeddingRatio hmin hgen hd (algebraMap ℚ K q * b) = embeddingRatio hmin hgen hd b := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  simp only [embeddingRatio, map_mul, eq_ratCast, map_ratCast]
  exact mul_div_mul_left _ _ hqR

private lemma embeddingRatio_quadFormAt_le_iff (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 < d) {t₁ t₂ : ℚ}
    (ht₁ : 4 * (d : ℚ) * t₁ ^ 2 < 1) (ht₂ : 4 * (d : ℚ) * t₂ ^ 2 < 1) :
    embeddingRatio hmin hgen hd.le (quadFormAt θ t₁) ≤
      embeddingRatio hmin hgen hd.le (quadFormAt θ t₂) ↔ t₁ ≤ t₂ := by
  have htp₁ := (quadFormAt_isTotallyPositive_iff hmin hgen hd t₁).mpr ht₁
  have htp₂ := (quadFormAt_isTotallyPositive_iff hmin hgen hd t₂).mpr ht₂
  have hneg₁ : 0 < negRealHom hmin hgen hd.le (quadFormAt θ t₁) :=
    ((isTotallyPositive_iff_pos_and_neg hmin hgen hd.le).mp htp₁).2
  have hneg₂ : 0 < negRealHom hmin hgen hd.le (quadFormAt θ t₂) :=
    ((isTotallyPositive_iff_pos_and_neg hmin hgen hd.le).mp htp₂).2
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  rw [embeddingRatio, embeddingRatio, div_le_div_iff₀ hneg₁ hneg₂]
  simp only [quadFormAt_def, posRealHom_add_mul_gen, negRealHom_add_mul_gen]
  have hcross :
      ((1 / 2 : ℝ) + (t₁ : ℝ) * Real.sqrt d) * ((1 / 2 : ℝ) - (t₂ : ℝ) * Real.sqrt d) -
        ((1 / 2 : ℝ) + (t₂ : ℝ) * Real.sqrt d) * ((1 / 2 : ℝ) - (t₁ : ℝ) * Real.sqrt d) =
        ((t₁ : ℝ) - (t₂ : ℝ)) * Real.sqrt d := by ring
  constructor
  · intro hle
    have hdiff : ((t₁ : ℝ) - (t₂ : ℝ)) * Real.sqrt d ≤ 0 := by
      linarith [hcross]
    have htR : (t₁ : ℝ) ≤ (t₂ : ℝ) := by nlinarith
    exact_mod_cast htR
  · intro hle
    have htR : (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast hle
    have hdiff : ((t₁ : ℝ) - (t₂ : ℝ)) * Real.sqrt d ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htR) hsqrt.le
    push_cast
    linarith [hcross]

private lemma exists_zpow_between {R y : ℝ} (hR : 1 < R) (hy : 0 < y) :
    ∃ k : ℤ, 1 ≤ y * R ^ k ∧ y * R ^ k < R := by
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hδ : 0 < R - 1 := sub_pos.mpr hR
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (R - 1) ≤ R ^ n :=
    fun n => one_add_mul_sub_le_pow (by linarith) n
  obtain ⟨N, hN⟩ := exists_nat_gt ((y - 1) / (R - 1))
  have hRN : y < R ^ N := by
    have h1 : y - 1 < (N : ℝ) * (R - 1) := (div_lt_iff₀ hδ).mp hN
    linarith [hbern N]
  obtain ⟨M, hM⟩ := exists_nat_gt ((y⁻¹ - 1) / (R - 1))
  have hRM : y⁻¹ < R ^ M := by
    have h1 : y⁻¹ - 1 < (M : ℝ) * (R - 1) := (div_lt_iff₀ hδ).mp hM
    linarith [hbern M]
  have hRM_lt : R ^ (-(M : ℤ)) < y := by
    rw [zpow_neg, zpow_natCast, ← inv_inv y]
    exact inv_strictAnti₀ (inv_pos.mpr hy) hRM
  have hex : ∃ n : ℕ, y < R ^ (-(M : ℤ) + (n : ℤ)) := by
    refine ⟨M + N, ?_⟩
    rw [Nat.cast_add, show -(M : ℤ) + ((M : ℤ) + (N : ℤ)) = (N : ℤ) by ring, zpow_natCast]
    exact hRN
  classical
  let n₀ : ℕ := Nat.find hex
  have hn₀_spec : y < R ^ (-(M : ℤ) + (n₀ : ℤ)) := Nat.find_spec hex
  have hn₀_pos : 0 < n₀ := by
    by_contra h0
    have hz : n₀ = 0 := by omega
    rw [hz, Nat.cast_zero, add_zero] at hn₀_spec
    linarith
  let n' : ℕ := n₀ - 1
  have hn'_eq : n₀ = n' + 1 := by omega
  have hle_prev : R ^ (-(M : ℤ) + (n' : ℤ)) ≤ y := by
    by_contra hgt
    push Not at hgt
    have := Nat.find_min hex (show n' < n₀ by omega) hgt
    exact this
  let m : ℤ := -(M : ℤ) + (n' : ℤ)
  have hm1 : R ^ m ≤ y := hle_prev
  have hm2 : y < R ^ (m + 1) := by
    simpa [m, hn'_eq, Nat.cast_add, add_assoc] using hn₀_spec
  refine ⟨-m, ?_, ?_⟩
  · calc (1 : ℝ) = R ^ m * R ^ (-m) := by rw [← zpow_add₀ hRpos.ne', add_neg_cancel, zpow_zero]
      _ ≤ y * R ^ (-m) := mul_le_mul_of_nonneg_right hm1 (zpow_pos hRpos (-m)).le
  · calc y * R ^ (-m) < R ^ (m + 1) * R ^ (-m) :=
        mul_lt_mul_of_pos_right hm2 (zpow_pos hRpos (-m))
      _ = R := by rw [← zpow_add₀ hRpos.ne', show m + 1 + -m = 1 by ring, zpow_one]

/-- **One-dimensional fundamental domain reduction**: if $u \in \mathcal{O}_K^\times$ has positive
coordinates $\alpha + \beta\theta$ ($\alpha, \beta > 0$) with $\alpha^2 - d\beta^2 = 1$, and
$[t_{\mathrm{left}}, t_{\mathrm{right}}]$ is a fundamental interval glued by $u^2$, then every
totally positive element $a \in K$ is `PerfectFormEquiv` to `quadFormAt θ t` for some
$t \in [t_{\mathrm{left}}, t_{\mathrm{right}}]$. -/
theorem exists_mem_Icc_perfectFormEquiv_quadFormAt (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 < d) {u : (𝓞 K)ˣ} {α β : ℤ}
    (hu : ((u : 𝓞 K) : K) = algebraMap ℚ K (α : ℚ) + algebraMap ℚ K (β : ℚ) * (θ : K))
    (hα : 0 < α) (hβ : 0 < β) (hpell : α ^ 2 - d * β ^ 2 = 1)
    {t_left t_right : ℚ} (hl : 4 * (d : ℚ) * t_left ^ 2 < 1)
    (hr : 4 * (d : ℚ) * t_right ^ 2 < 1) (hlr : t_left < t_right)
    (hglue : HomotheticEquiv (quadFormAt θ t_right)
      (quadFormAt θ t_left * ((u : 𝓞 K) : K) ^ 2))
    {a : K} (ha : NumberField.IsTotallyPositive a) :
    ∃ t ∈ Set.Icc t_left t_right, PerfectFormEquiv a (quadFormAt θ t) := by
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  let φ := posRealHom hmin hgen hd.le
  let ψ := negRealHom hmin hgen hd.le
  have hφu : 1 < φ ((u : 𝓞 K) : K) := by
    dsimp [φ]
    rw [hu, posRealHom_add_mul_gen, Rat.cast_intCast, Rat.cast_intCast]
    have hαR : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
    have hβR : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
    nlinarith
  have hprod_u : φ ((u : 𝓞 K) : K) * ψ ((u : 𝓞 K) : K) = 1 := by
    dsimp [φ, ψ]
    rw [hu, posRealHom_add_mul_gen, negRealHom_add_mul_gen, Rat.cast_intCast, Rat.cast_intCast]
    have hdR : (Real.sqrt d) ^ 2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd.le)
    have hpellR : (α : ℝ) ^ 2 - (d : ℝ) * (β : ℝ) ^ 2 = 1 := by exact_mod_cast hpell
    linear_combination hpellR - (β : ℝ) ^ 2 * hdR
  have hψu : ψ ((u : 𝓞 K) : K) = (φ ((u : 𝓞 K) : K))⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod_u
  let R : ℝ := (φ ((u : 𝓞 K) : K)) ^ 4
  have hR_eq : ∀ (k : ℤ) (b : K),
      embeddingRatio hmin hgen hd.le (b * (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2) =
        embeddingRatio hmin hgen hd.le b * R ^ k := by
    intro k b
    have huk : (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) = ((u : 𝓞 K) : K) ^ k := by
      let f : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
      change ((f (u ^ k) : Kˣ) : K) = (((f u : Kˣ) : K) ^ k)
      rw [map_zpow, Units.val_zpow_eq_zpow_val]
    rw [embeddingRatio, huk, map_mul, map_pow, map_zpow₀, map_mul, map_pow, map_zpow₀]
    change (φ b * (φ ((u : 𝓞 K) : K) ^ k) ^ 2) / (ψ b * (ψ ((u : 𝓞 K) : K) ^ k) ^ 2) =
      (φ b / ψ b) * (φ ((u : 𝓞 K) : K) ^ 4) ^ k
    rw [hψu, inv_zpow]
    set w : ℝ := φ ((u : 𝓞 K) : K) ^ k
    have hφ0 : φ ((u : 𝓞 K) : K) ≠ 0 := (zero_lt_one.trans hφu).ne'
    have hw0 : w ≠ 0 := zpow_ne_zero k hφ0
    have hpow4 : w ^ 4 = (φ ((u : 𝓞 K) : K) ^ 4) ^ k := by
      dsimp [w]
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul, mul_comm]
    rw [← hpow4]
    field_simp [hw0]
  have hglue_ratio : embeddingRatio hmin hgen hd.le (quadFormAt θ t_right) =
      embeddingRatio hmin hgen hd.le (quadFormAt θ t_left) * R := by
    obtain ⟨q, hq, heq⟩ := hglue
    have h1 := embeddingRatio_ratCast_mul hmin hgen hd.le hq.ne' (quadFormAt θ t_right)
    rw [← heq] at h1
    have h2 := hR_eq 1 (quadFormAt θ t_left)
    simp only [zpow_one] at h2
    simpa using h1.symm.trans h2
  obtain ⟨t₀, ht₀, hhom₀⟩ := exists_homotheticEquiv_quadFormAt hmin hgen hd ha
  have ht₀_tp : NumberField.IsTotallyPositive (quadFormAt θ t₀) :=
    (quadFormAt_isTotallyPositive_iff hmin hgen hd t₀).mpr ht₀
  have htl_tp : NumberField.IsTotallyPositive (quadFormAt θ t_left) :=
    (quadFormAt_isTotallyPositive_iff hmin hgen hd t_left).mpr hl
  let L : ℝ := embeddingRatio hmin hgen hd.le (quadFormAt θ t_left)
  let ρ₀ : ℝ := embeddingRatio hmin hgen hd.le (quadFormAt θ t₀)
  have hL_pos : 0 < L := embeddingRatio_pos hmin hgen hd.le htl_tp
  have hρ₀_pos : 0 < ρ₀ := embeddingRatio_pos hmin hgen hd.le ht₀_tp
  have hR_gt : 1 < R := by
    by_contra! hRle
    have hle_ratio : embeddingRatio hmin hgen hd.le (quadFormAt θ t_right) ≤ L := by
      rw [hglue_ratio]
      change L * R ≤ L
      nlinarith
    exact hlr.not_ge ((embeddingRatio_quadFormAt_le_iff hmin hgen hd hr hl).mp hle_ratio)
  obtain ⟨k, hk1, hk2⟩ := exists_zpow_between hR_gt (div_pos hρ₀_pos hL_pos)
  have hL_le : L ≤ ρ₀ * R ^ k := by
    have h := mul_le_mul_of_nonneg_left hk1 hL_pos.le
    rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ hL_pos.ne'] at h
    exact h
  have hR_lt : ρ₀ * R ^ k < L * R := by
    have h := mul_lt_mul_of_pos_left hk2 hL_pos
    rw [← mul_assoc, mul_div_cancel₀ _ hL_pos.ne'] at h
    exact h
  let b : K := quadFormAt θ t₀ * (((u ^ k : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2
  have hb_unit : UnitEquiv (quadFormAt θ t₀) b := ⟨u ^ k, rfl⟩
  have hb_tp : NumberField.IsTotallyPositive b :=
    hb_unit.perfectFormEquiv.isTotallyPositive ht₀_tp
  obtain ⟨t, ht, hhom_b⟩ := exists_homotheticEquiv_quadFormAt hmin hgen hd hb_tp
  have hρ_t : embeddingRatio hmin hgen hd.le (quadFormAt θ t) = ρ₀ * R ^ k := by
    obtain ⟨q, hq, hqb⟩ := hhom_b
    rw [hqb, embeddingRatio_ratCast_mul hmin hgen hd.le hq.ne']
    exact hR_eq k (quadFormAt θ t₀)
  have ht_left_le : t_left ≤ t := by
    refine (embeddingRatio_quadFormAt_le_iff hmin hgen hd hl ht).mp ?_
    rw [hρ_t]
    exact hL_le
  have ht_le_right : t ≤ t_right := by
    refine (embeddingRatio_quadFormAt_le_iff hmin hgen hd ht hr).mp ?_
    rw [hρ_t, hglue_ratio]
    exact hR_lt.le
  refine ⟨t, ⟨ht_left_le, ht_le_right⟩, ?_⟩
  exact perfectFormEquiv_equivalence.trans hhom₀.perfectFormEquiv
    (perfectFormEquiv_equivalence.trans hb_unit.perfectFormEquiv hhom_b.perfectFormEquiv)

end FundamentalDomain

section FundamentalUnitAndRemainder

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {d : ℤ}

private lemma exists_int_coords_of_mod_four_ne_one (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d) (hd4 : d % 4 ≠ 1) (z : 𝓞 K) :
    ∃ a b : ℤ, (z : K) = algebraMap ℚ K (a : ℚ) + algebraMap ℚ K (b : ℚ) * (θ : K) := by
  let S : Subalgebra ℤ (𝓞 K) :=
    { carrier := {w : 𝓞 K | ∃ a b : ℤ, w = (a : 𝓞 K) + (b : 𝓞 K) * θ}
      mul_mem' := by
        rintro x y ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ + d * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
        have hθ : θ ^ 2 = (d : 𝓞 K) := by
          rw [gen_sq hmin, algebraMap_int_eq, eq_intCast]
        calc ((a₁ : 𝓞 K) + (b₁ : 𝓞 K) * θ) * ((a₂ : 𝓞 K) + (b₂ : 𝓞 K) * θ)
            = ((a₁ * a₂ : ℤ) : 𝓞 K) + ((a₁ * b₂ + b₁ * a₂ : ℤ) : 𝓞 K) * θ +
                ((b₁ * b₂ : ℤ) : 𝓞 K) * θ ^ 2 := by push_cast; ring
          _ = ((a₁ * a₂ + d * b₁ * b₂ : ℤ) : 𝓞 K) + ((a₁ * b₂ + b₁ * a₂ : ℤ) : 𝓞 K) * θ := by
                rw [hθ]; push_cast; ring
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro x y ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
      zero_mem' := ⟨0, 0, by simp⟩
      algebraMap_mem' := fun a => ⟨a, 0, by simp [algebraMap_int_eq, eq_intCast]⟩ }
  have htop : Algebra.adjoin ℤ {θ} ≤ S :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨0, 1, by simp⟩)
  have hz_mem : z ∈ S := by
    rw [adjoin_gen_eq_top_of_mod_four_ne_one hmin hgen hsf hd4] at htop
    exact htop Algebra.mem_top
  obtain ⟨a, b, rfl⟩ := hz_mem
  exact ⟨a, b, by simp only [RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_intCast]⟩

private lemma isSignedPellSolution_of_unit_coords (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {u : (𝓞 K)ˣ} {α β : ℤ}
    (hu : ((u : 𝓞 K) : K) = algebraMap ℚ K (α : ℚ) + algebraMap ℚ K (β : ℚ) * (θ : K)) :
    Pell.IsSignedPellSolution d α β := by
  have hnorm : |Algebra.norm ℚ ((u : 𝓞 K) : K)| = 1 := NumberField.Units.norm K u
  rw [hu, eq_ratCast, eq_ratCast, norm_add_mul_gen hmin hgen] at hnorm
  rcases abs_eq (zero_le_one' ℚ) |>.mp hnorm with h | h
  · left
    exact_mod_cast h
  · right
    exact_mod_cast h

private lemma exists_unit_of_isSignedPellSolution (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) {x y : ℤ} (hsol : Pell.IsSignedPellSolution d x y) :
    ∃ v : (𝓞 K)ˣ,
      ((v : 𝓞 K) : K) = algebraMap ℚ K (x : ℚ) + algebraMap ℚ K (y : ℚ) * (θ : K) := by
  let z : 𝓞 K := (x : 𝓞 K) + (y : 𝓞 K) * θ
  have hz_norm : Algebra.norm ℤ z = x ^ 2 - d * y ^ 2 :=
    TauCeti.NumberField.norm_int_add_mul_gen hmin hgen y x
  have hunit : IsUnit z := by
    rw [NumberField.isUnit_iff_norm, NumberField.RingOfIntegers.coe_norm,
      ← Algebra.coe_norm_int, hz_norm]
    rcases hsol with h | h <;> rw [h] <;> norm_num
  refine ⟨hunit.unit, ?_⟩
  rw [IsUnit.unit_spec]
  simp only [z, RingOfIntegers.coe_eq_algebraMap, map_add, map_mul, map_intCast]

private lemma negRealHom_lt_one_of_pos_im (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 < d) {u : (𝓞 K)ˣ} {α β : ℤ}
    (hu : ((u : 𝓞 K) : K) = algebraMap ℚ K (α : ℚ) + algebraMap ℚ K (β : ℚ) * (θ : K))
    (hβ : 0 < β) :
    negRealHom hmin hgen hd.le ((u : 𝓞 K) : K) < 1 := by
  have hd2 : 2 ≤ d := two_le_radicand_of_nonneg hmin hd.le
  have hsol := isSignedPellSolution_of_unit_coords hmin hgen hu
  rw [hu, negRealHom_add_mul_gen, Rat.cast_intCast, Rat.cast_intCast]
  have hsqrt : 1 < Real.sqrt d := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (by omega : (1 : ℤ) < d))
  by_cases hα : α ≤ 0
  · have hαR : (α : ℝ) ≤ 0 := by exact_mod_cast hα
    have hβR : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
    nlinarith
  · push Not at hα
    have hgt1 : 1 < (α : ℝ) + (β : ℝ) * Real.sqrt d := by
      have hαR : (1 : ℝ) ≤ (α : ℝ) := by exact_mod_cast hα
      have hβR : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
      nlinarith
    exact (abs_lt.mp (hsol.abs_sub_mul_sqrt_lt_one hd hgt1)).2

/-- If a unit $u = \alpha + \beta\theta$ with $\beta > 0$ is a fundamental unit of
$\mathbb{Q}(\sqrt{d})$ ($d > 0$), then $\alpha > 0$. -/
theorem pos_of_isFundamentalUnit_of_pos_im (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 < d) {u : (𝓞 K)ˣ} {α β : ℤ}
    (hu : ((u : 𝓞 K) : K) = algebraMap ℚ K (α : ℚ) + algebraMap ℚ K (β : ℚ) * (θ : K))
    (hβ : 0 < β) (hfu : IsFundamentalUnit u) :
    0 < α := by
  obtain ⟨σ, hσu, _⟩ := hfu
  have hpos : 1 < posRealHom hmin hgen hd.le ((u : 𝓞 K) : K) := by
    rcases realRingHom_eq_pos_or_neg hmin hgen hd.le σ with rfl | rfl
    · exact hσu
    · exact absurd hσu (not_lt_of_ge (negRealHom_lt_one_of_pos_im hmin hgen hd hu hβ).le)
  rw [hu, posRealHom_add_mul_gen, Rat.cast_intCast, Rat.cast_intCast] at hpos
  have hsol := isSignedPellSolution_of_unit_coords hmin hgen hu
  exact hsol.x_pos_of_add_sqrt_gt_one hd hpos

/-- **Fundamental unit / Pell bridge**: for squarefree $d > 0$ with $d \equiv 2, 3 \pmod{4}$, a
unit $u = \alpha + \beta\theta$ with $\beta > 0$ is a fundamental unit of $K$ if and only if
$(\alpha, \beta) = (\mathrm{fundX}(d), \mathrm{fundY}(d))$. -/
theorem isFundamentalUnit_iff_eq_fundX_fundY (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd : 0 < d) (hsf : Squarefree d)
    (hd4 : d % 4 = 2 ∨ d % 4 = 3) {u : (𝓞 K)ˣ} {α β : ℤ}
    (hu : ((u : 𝓞 K) : K) = algebraMap ℚ K (α : ℚ) + algebraMap ℚ K (β : ℚ) * (θ : K))
    (hβ : 0 < β) :
    IsFundamentalUnit u ↔ α = Pell.fundX d ∧ β = Pell.fundY d := by
  have hd2 : 2 ≤ d := two_le_radicand_of_nonneg hmin hd.le
  have hnsq : ¬ IsSquare d := not_isSquare_int_radicand hmin
  have hd4ne : d % 4 ≠ 1 := by omega
  have hsol_u := isSignedPellSolution_of_unit_coords hmin hgen hu
  refine ⟨fun hfu => ?_, ?_⟩
  · have hα_pos : 0 < α := pos_of_isFundamentalUnit_of_pos_im hmin hgen hd hu hβ hfu
    obtain ⟨σ, hσu, hσmin⟩ := hfu
    have hσ_eq : σ = posRealHom hmin hgen hd.le := by
      rcases realRingHom_eq_pos_or_neg hmin hgen hd.le σ with h | h
      · exact h
      · subst h
        exact absurd hσu (not_lt_of_ge (negRealHom_lt_one_of_pos_im hmin hgen hd hu hβ).le)
    subst hσ_eq
    have hgt1 : 1 < (α : ℝ) + (β : ℝ) * Real.sqrt d := by
      simpa [hu, posRealHom_add_mul_gen] using hσu
    have hle_fund : Pell.fundUnit d ≤ (α : ℝ) + (β : ℝ) * Real.sqrt d :=
      Pell.fundUnit_le_of_add_sqrt_gt_one hd2 hnsq hsol_u hgt1
    obtain ⟨v₁, hv₁⟩ := exists_unit_of_isSignedPellSolution hmin hgen
      (Pell.isSignedPellSolution_fund hd2 hnsq)
    have hv₁_gt : 1 < posRealHom hmin hgen hd.le ((v₁ : 𝓞 K) : K) := by
      rw [hv₁, posRealHom_add_mul_gen, Rat.cast_intCast, Rat.cast_intCast, ← Pell.fundUnit_def]
      exact Pell.one_lt_fundUnit hd2 hnsq
    have hu_le_v₁ := hσmin v₁ hv₁_gt
    rw [hu, hv₁, posRealHom_add_mul_gen, posRealHom_add_mul_gen, Rat.cast_intCast,
      Rat.cast_intCast, Rat.cast_intCast, Rat.cast_intCast, ← Pell.fundUnit_def] at hu_le_v₁
    have hadd_eq : (α : ℝ) + (β : ℝ) * Real.sqrt d = Pell.fundUnit d :=
      le_antisymm hu_le_v₁ hle_fund
    have hfsol := Pell.isSignedPellSolution_fund hd2 hnsq
    have hα_le : α ≤ Pell.fundX d :=
      (hsol_u.x_le_iff_add_sqrt_le hd2 hfsol hα_pos hβ (Pell.one_le_fundX d)
        (Pell.one_le_fundY hd2 hnsq)).mpr (by rw [← Pell.fundUnit_def]; exact hadd_eq.le)
    have hfund_le : Pell.fundX d ≤ α :=
      Pell.fundX_le_of_isSignedPellSolution hα_pos hβ hsol_u
    have hα_eq : α = Pell.fundX d := le_antisymm hα_le hfund_le
    refine ⟨hα_eq, ?_⟩
    exact hsol_u.eq_of_x_eq hd2 (hα_eq.symm ▸ hfsol) hα_pos hβ (Pell.one_le_fundY hd2 hnsq)
  · rintro ⟨rfl, rfl⟩
    refine ⟨posRealHom hmin hgen hd.le, ?_, fun v hv => ?_⟩
    · rw [hu, posRealHom_add_mul_gen, Rat.cast_intCast, Rat.cast_intCast, ← Pell.fundUnit_def]
      exact Pell.one_lt_fundUnit hd2 hnsq
    · obtain ⟨x, y, hxy⟩ := exists_int_coords_of_mod_four_ne_one hmin hgen hsf hd4ne (v : 𝓞 K)
      have hsol_v := isSignedPellSolution_of_unit_coords hmin hgen hxy
      rw [hu, posRealHom_add_mul_gen, Rat.cast_intCast, Rat.cast_intCast, ← Pell.fundUnit_def]
      rw [hxy, posRealHom_add_mul_gen, Rat.cast_intCast, Rat.cast_intCast] at hv ⊢
      exact Pell.fundUnit_le_of_add_sqrt_gt_one hd2 hnsq hsol_v hv

/-- If $d = n^2 + r > 0$ with $-n < r \le n$, then $n > 0$. -/
lemma pos_of_sq_add_rem {d n r : ℤ} (hd : 0 < d) (hdn : d = n ^ 2 + r) (hr1 : -n < r)
    (hr2 : r ≤ n) : 0 < n := by
  have hd_pos : 0 < n ^ 2 + r := by linarith [hd, hdn]
  have hlt : -n < n := lt_of_lt_of_le hr1 hr2
  nlinarith

/-- Uniqueness of the representation $d = n^2 + r$ with $n > 0$ and $-n < r \le n$. -/
lemma sq_add_rem_unique {n₁ r₁ n₂ r₂ : ℤ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hr₁1 : -n₁ < r₁) (hr₁2 : r₁ ≤ n₁) (hr₂1 : -n₂ < r₂) (hr₂2 : r₂ ≤ n₂)
    (heq : n₁ ^ 2 + r₁ = n₂ ^ 2 + r₂) :
    n₁ = n₂ ∧ r₁ = r₂ := by
  have hn_eq : n₁ = n₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : n₁ + 1 ≤ n₂ := hlt
      nlinarith
    · have h1 : n₂ + 1 ≤ n₁ := hgt
      nlinarith
  exact ⟨hn_eq, by subst hn_eq; linarith⟩

end FundamentalUnitAndRemainder

end Papers.arxiv_2404_01538
