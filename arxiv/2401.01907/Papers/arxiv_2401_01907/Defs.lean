module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alves, "On a version of the Problem B
   of Mahler involving derivatives", arXiv:2401.01907, https://arxiv.org/abs/2401.01907, DOI:
   https://doi.org/10.46298/cm.12784. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Definitions and Enumeration of Algebraic Numbers

This module defines the sets of complex algebraic numbers (`algebraicComplex`) and real
algebraic numbers (`realAlgebraic`), transcendental analytic functions over `ℂ(z)`
(`IsTranscendentalOn`), entire functions with rational Taylor coefficients (`HasRationalCoeffs`),
rational approximation helpers, and the conjugate-paired enumeration `algEnum : ℕ → ℂ` of
`algebraicComplex`.

## Main declarations

* `Papers.arxiv_2401_01907.algebraicComplex`: the set `{z : ℂ | IsAlgebraic ℚ z}` (`\QQ`).
* `Papers.arxiv_2401_01907.realAlgebraic`: the set `{z : ℂ | IsAlgebraic ℚ z ∧ z.im = 0}`.
* `Papers.arxiv_2401_01907.IsTranscendentalOn`: analyticity on `Ω` with no nontrivial
  two-variable polynomial relation `P(z, f(z)) = 0` on `Ω`.
* `Papers.arxiv_2401_01907.HasRationalCoeffs`: entire functions whose Taylor coefficients at
  `0` are rational.
* `Papers.arxiv_2401_01907.algEnum`: bijection from `Set.Ici 1` onto `algebraicComplex`
  with `algEnum 1 = 0`, `algEnum (3 * n - 1) = conj (algEnum (3 * n))`, non-real
  `algEnum (3 * n)`, and real `algEnum (3 * n + 1)`.
-/

public section

namespace Papers.arxiv_2401_01907

open Complex Polynomial Set

open scoped ComplexConjugate

/-! ### Complex and Real Algebraic Numbers -/

/-- The set `ℚbar` of complex algebraic numbers over `ℚ`. -/
def algebraicComplex : Set ℂ := {z : ℂ | IsAlgebraic ℚ z}

/-- Definitional formula for `algebraicComplex`. -/
theorem algebraicComplex_def : algebraicComplex = {z : ℂ | IsAlgebraic ℚ z} := by rfl

/-- The set `𝔸` of real algebraic numbers over `ℚ`, embedded in `ℂ`. -/
def realAlgebraic : Set ℂ := {z : ℂ | IsAlgebraic ℚ z ∧ z.im = 0}

/-- Definitional formula for `realAlgebraic`. -/
theorem realAlgebraic_def : realAlgebraic = {z : ℂ | IsAlgebraic ℚ z ∧ z.im = 0} := by rfl

theorem mem_algebraicComplex_iff {z : ℂ} : z ∈ algebraicComplex ↔ IsAlgebraic ℚ z :=
  Iff.rfl

theorem mem_realAlgebraic_iff {z : ℂ} :
    z ∈ realAlgebraic ↔ IsAlgebraic ℚ z ∧ z.im = 0 :=
  Iff.rfl

theorem realAlgebraic_subset_algebraicComplex : realAlgebraic ⊆ algebraicComplex :=
  fun _ hz ↦ hz.1

@[simp]
theorem zero_mem_algebraicComplex : (0 : ℂ) ∈ algebraicComplex := by
  rw [mem_algebraicComplex_iff, ← mem_algebraicClosure_iff (F := ℚ) (E := ℂ)]
  exact zero_mem _

@[simp]
theorem one_mem_algebraicComplex : (1 : ℂ) ∈ algebraicComplex := by
  rw [mem_algebraicComplex_iff, ← mem_algebraicClosure_iff (F := ℚ) (E := ℂ)]
  exact one_mem _

@[simp]
theorem ratCast_mem_algebraicComplex (q : ℚ) : (q : ℂ) ∈ algebraicComplex := by
  rw [mem_algebraicComplex_iff]
  exact isAlgebraic_ratCast ℚ q

theorem neg_mem_algebraicComplex {z : ℂ} (hz : z ∈ algebraicComplex) :
    -z ∈ algebraicComplex := by
  rw [mem_algebraicComplex_iff, ← mem_algebraicClosure_iff (F := ℚ) (E := ℂ)] at hz ⊢
  exact neg_mem hz

theorem add_mem_algebraicComplex {z w : ℂ} (hz : z ∈ algebraicComplex)
    (hw : w ∈ algebraicComplex) : z + w ∈ algebraicComplex := by
  rw [mem_algebraicComplex_iff, ← mem_algebraicClosure_iff (F := ℚ) (E := ℂ)] at hz hw ⊢
  exact add_mem hz hw

theorem sub_mem_algebraicComplex {z w : ℂ} (hz : z ∈ algebraicComplex)
    (hw : w ∈ algebraicComplex) : z - w ∈ algebraicComplex := by
  rw [mem_algebraicComplex_iff, ← mem_algebraicClosure_iff (F := ℚ) (E := ℂ)] at hz hw ⊢
  exact sub_mem hz hw

theorem mul_mem_algebraicComplex {z w : ℂ} (hz : z ∈ algebraicComplex)
    (hw : w ∈ algebraicComplex) : z * w ∈ algebraicComplex := by
  rw [mem_algebraicComplex_iff, ← mem_algebraicClosure_iff (F := ℚ) (E := ℂ)] at hz hw ⊢
  exact mul_mem hz hw

theorem inv_mem_algebraicComplex {z : ℂ} (hz : z ∈ algebraicComplex) :
    z⁻¹ ∈ algebraicComplex := by
  rw [mem_algebraicComplex_iff, ← mem_algebraicClosure_iff (F := ℚ) (E := ℂ)] at hz ⊢
  exact inv_mem hz

theorem div_mem_algebraicComplex {z w : ℂ} (hz : z ∈ algebraicComplex)
    (hw : w ∈ algebraicComplex) : z / w ∈ algebraicComplex := by
  rw [mem_algebraicComplex_iff, ← mem_algebraicClosure_iff (F := ℚ) (E := ℂ)] at hz hw ⊢
  exact div_mem hz hw

theorem pow_mem_algebraicComplex {z : ℂ} (hz : z ∈ algebraicComplex) (n : ℕ) :
    z ^ n ∈ algebraicComplex := by
  rw [mem_algebraicComplex_iff, ← mem_algebraicClosure_iff (F := ℚ) (E := ℂ)] at hz ⊢
  exact pow_mem hz n

theorem natCast_mem_algebraicComplex (n : ℕ) : (n : ℂ) ∈ algebraicComplex := by
  simpa using ratCast_mem_algebraicComplex (n : ℚ)

theorem intCast_mem_algebraicComplex (n : ℤ) : (n : ℂ) ∈ algebraicComplex := by
  simpa using ratCast_mem_algebraicComplex (n : ℚ)

theorem conj_mem_algebraicComplex {z : ℂ} (hz : z ∈ algebraicComplex) :
    conj z ∈ algebraicComplex := by
  rw [mem_algebraicComplex_iff] at hz ⊢
  rcases hz with ⟨p, hp0, hp⟩
  refine ⟨p, hp0, ?_⟩
  have h1 : aeval (conj z) p = conj (aeval z p) := by
    rw [aeval_def, aeval_def, eval₂_eq_sum_range, eval₂_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [map_mul, map_pow, eq_ratCast]
  rw [h1, hp, map_zero]

@[simp]
theorem conj_mem_algebraicComplex_iff {z : ℂ} :
    conj z ∈ algebraicComplex ↔ z ∈ algebraicComplex :=
  ⟨fun h ↦ by simpa using conj_mem_algebraicComplex h, conj_mem_algebraicComplex⟩

theorem ofReal_mem_algebraicComplex_iff {x : ℝ} :
    (x : ℂ) ∈ algebraicComplex ↔ IsAlgebraic ℚ x := by
  rw [mem_algebraicComplex_iff]
  have hcoe : (x : ℂ) = algebraMap ℝ ℂ x := rfl
  constructor
  · rintro ⟨p, hp0, hp⟩
    refine ⟨p, hp0, ?_⟩
    apply (algebraMap ℝ ℂ).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply ℂ x p]
    exact hcoe ▸ hp
  · rintro ⟨p, hp0, hp⟩
    refine ⟨p, hp0, ?_⟩
    rw [hcoe, Polynomial.aeval_algebraMap_apply ℂ x p, hp, map_zero]

theorem countable_algebraicComplex : algebraicComplex.Countable :=
  Algebraic.countable ℚ ℂ

@[simp]
theorem zero_mem_realAlgebraic : (0 : ℂ) ∈ realAlgebraic :=
  ⟨zero_mem_algebraicComplex, by simp⟩

@[simp]
theorem one_mem_realAlgebraic : (1 : ℂ) ∈ realAlgebraic :=
  ⟨one_mem_algebraicComplex, by simp⟩

@[simp]
theorem ratCast_mem_realAlgebraic (q : ℚ) : (q : ℂ) ∈ realAlgebraic :=
  ⟨ratCast_mem_algebraicComplex q, by simp⟩

theorem natCast_mem_realAlgebraic (n : ℕ) : (n : ℂ) ∈ realAlgebraic := by
  simpa using ratCast_mem_realAlgebraic (n : ℚ)

theorem intCast_mem_realAlgebraic (n : ℤ) : (n : ℂ) ∈ realAlgebraic := by
  simpa using ratCast_mem_realAlgebraic (n : ℚ)

theorem neg_mem_realAlgebraic {z : ℂ} (hz : z ∈ realAlgebraic) : -z ∈ realAlgebraic :=
  ⟨neg_mem_algebraicComplex hz.1, by simp [hz.2]⟩

theorem add_mem_realAlgebraic {z w : ℂ} (hz : z ∈ realAlgebraic)
    (hw : w ∈ realAlgebraic) : z + w ∈ realAlgebraic :=
  ⟨add_mem_algebraicComplex hz.1 hw.1, by simp [hz.2, hw.2]⟩

theorem sub_mem_realAlgebraic {z w : ℂ} (hz : z ∈ realAlgebraic)
    (hw : w ∈ realAlgebraic) : z - w ∈ realAlgebraic :=
  ⟨sub_mem_algebraicComplex hz.1 hw.1, by simp [hz.2, hw.2]⟩

theorem mul_mem_realAlgebraic {z w : ℂ} (hz : z ∈ realAlgebraic)
    (hw : w ∈ realAlgebraic) : z * w ∈ realAlgebraic :=
  ⟨mul_mem_algebraicComplex hz.1 hw.1, by simp [hz.2, hw.2]⟩

theorem div_mem_realAlgebraic {z w : ℂ} (hz : z ∈ realAlgebraic)
    (hw : w ∈ realAlgebraic) : z / w ∈ realAlgebraic := by
  refine ⟨div_mem_algebraicComplex hz.1 hw.1, ?_⟩
  have hzw : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz.2])
  have hww : w = (w.re : ℂ) := Complex.ext rfl (by simp [hw.2])
  rw [hzw, hww, ← Complex.ofReal_div]
  simp

/-- A complex root of a nonzero polynomial with algebraic coefficients is algebraic. -/
theorem isAlgebraic_of_poly_eval_zero {P : ℂ[X]} (hP : P ≠ 0)
    (hcoeff : ∀ k, P.coeff k ∈ algebraicComplex) {w : ℂ} (hw : P.eval w = 0) :
    w ∈ algebraicComplex := by
  let K := algebraicClosure ℚ ℂ
  have hc : ∀ k, P.coeff k ∈ K := fun k ↦
    (mem_algebraicClosure_iff (F := ℚ) (E := ℂ)).2 (hcoeff k)
  let Q : K[X] := ∑ i ∈ P.support, monomial i ⟨P.coeff i, hc i⟩
  have hQmap : Q.map (algebraMap K ℂ) = P := by
    ext k
    simp only [Q, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · exact (notMem_support_iff.mp hk).symm
  have hQ0 : Q ≠ 0 := by
    intro h0
    apply hP
    rw [← hQmap, h0, Polynomial.map_zero]
  have hQw : aeval w Q = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hQmap, hw]
  have hwK : IsAlgebraic K w := ⟨Q, hQ0, hQw⟩
  have hwQ : IsAlgebraic ℚ w := hwK.restrictScalars_of_isIntegral ℚ
  exact hwQ

/-! ### Transcendental Functions and Rational Taylor Coefficients -/

/-- An analytic function `f` on `Ω ⊆ ℂ` is transcendental over `ℂ(z)` if the only two-variable
polynomial `P ∈ ℂ[z, w]` satisfying `P(z, f(z)) = 0` for all `z ∈ Ω` is `0`. -/
def IsTranscendentalOn (Ω : Set ℂ) (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f Ω ∧
    ∀ P : MvPolynomial (Fin 2) ℂ, (∀ z ∈ Ω, MvPolynomial.eval ![z, f z] P = 0) → P = 0

/-- Definitional formula for `IsTranscendentalOn`. -/
theorem isTranscendentalOn_def (Ω : Set ℂ) (f : ℂ → ℂ) :
    IsTranscendentalOn Ω f =
      (AnalyticOnNhd ℂ f Ω ∧
        ∀ P : MvPolynomial (Fin 2) ℂ, (∀ z ∈ Ω, MvPolynomial.eval ![z, f z] P = 0) → P = 0) := by
  rfl

@[simp]
theorem isTranscendentalOn_iff {Ω : Set ℂ} {f : ℂ → ℂ} :
    IsTranscendentalOn Ω f ↔
      AnalyticOnNhd ℂ f Ω ∧
        ∀ P : MvPolynomial (Fin 2) ℂ, (∀ z ∈ Ω, MvPolynomial.eval ![z, f z] P = 0) → P = 0 :=
  Iff.rfl

/-- An entire function `f : ℂ → ℂ` has rational Taylor coefficients at `0`. -/
def HasRationalCoeffs (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧
    ∀ h : ℕ, iteratedDeriv h f 0 / (Nat.factorial h : ℂ) ∈ Set.range ((↑) : ℚ → ℂ)

/-- Definitional formula for `HasRationalCoeffs`. -/
theorem hasRationalCoeffs_def (f : ℂ → ℂ) :
    HasRationalCoeffs f =
      (Differentiable ℂ f ∧
        ∀ h : ℕ, iteratedDeriv h f 0 / (Nat.factorial h : ℂ) ∈ Set.range ((↑) : ℚ → ℂ)) := by
  rfl

@[simp]
theorem hasRationalCoeffs_iff {f : ℂ → ℂ} :
    HasRationalCoeffs f ↔
      Differentiable ℂ f ∧
        ∀ h : ℕ, iteratedDeriv h f 0 / (Nat.factorial h : ℂ) ∈ Set.range ((↑) : ℚ → ℂ) :=
  Iff.rfl

/-! ### Rational Approximation Helper -/

/-- Around any real number `c` and radius `δ > 0`, there exist at least two distinct nonzero
rational numbers `q₁ ≠ q₂` in the punctured interval `(c - δ, c + δ) \ {c}`. -/
theorem exists_two_rat_ne_zero_abs_sub_lt (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q₁ q₂ : ℚ, q₁ ≠ 0 ∧ q₂ ≠ 0 ∧ q₁ ≠ q₂ ∧
      0 < |c - (q₁ : ℝ)| ∧ |c - (q₁ : ℝ)| < δ ∧
      0 < |c - (q₂ : ℝ)| ∧ |c - (q₂ : ℝ)| < δ := by
  have hsub : ∀ a b : ℝ, a < b → ∃ q : ℚ, q ≠ 0 ∧ a < (q : ℝ) ∧ (q : ℝ) < b := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
      have hq0 : q ≠ 0 := by
        intro hq
        rw [hq, Rat.cast_zero] at hqa
        linarith
      exact ⟨q, hq0, hqa, hqb⟩
    · by_cases hb : b ≤ 0
      · obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
        have hq0 : q ≠ 0 := by
          intro hq
          rw [hq, Rat.cast_zero] at hqb
          linarith
        exact ⟨q, hq0, hqa, hqb⟩
      · push Not at ha hb
        obtain ⟨q, hq0', hqb⟩ := exists_rat_btwn hb
        have hq0 : q ≠ 0 := by
          intro hq
          rw [hq, Rat.cast_zero] at hq0'
          exact lt_irrefl _ hq0'
        exact ⟨q, hq0, ha.trans hq0', hqb⟩
  obtain ⟨q₁, hq₁0, hq₁a, hq₁b⟩ := hsub c (c + δ) (by linarith)
  obtain ⟨q₂, hq₂0, hq₂a, hq₂b⟩ := hsub c (q₁ : ℝ) hq₁a
  refine ⟨q₁, q₂, hq₁0, hq₂0, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [h] at hq₂b
    exact lt_irrefl _ hq₂b
  · exact abs_pos.mpr (sub_ne_zero.mpr hq₁a.ne)
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hq₁a)]
    linarith
  · exact abs_pos.mpr (sub_ne_zero.mpr hq₂a.ne)
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hq₂a)]
    linarith

/-! ### Conjugate-Paired Enumeration of `algebraicComplex` -/

private def upperHalfAlgSet : Set ℂ := {z : ℂ | IsAlgebraic ℚ z ∧ 0 < z.im}

private def realNzAlgSet : Set ℝ := {x : ℝ | IsAlgebraic ℚ x ∧ x ≠ 0}

private lemma countable_upperHalfAlgSet : Countable upperHalfAlgSet :=
  (countable_algebraicComplex.mono
    (show upperHalfAlgSet ⊆ algebraicComplex from fun _ hz ↦ hz.1)).to_subtype

private lemma infinite_upperHalfAlgSet : Infinite upperHalfAlgSet := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ ⟨((n + 1 : ℕ) : ℂ) * I,
      ⟨mul_mem_algebraicComplex (natCast_mem_algebraicComplex (n + 1)) ?_, ?_⟩⟩)
    ?_
  · refine ⟨X ^ 2 + 1, Polynomial.X_pow_add_C_ne_zero (by omega) 1, ?_⟩
    simp
  · simp only [mul_im, natCast_re, I_im, mul_one, natCast_im, I_re, mul_zero, add_zero]
    positivity
  · intro m n h
    have him := congrArg (fun x : upperHalfAlgSet ↦ x.1.im) h
    simp only [mul_im, natCast_re, I_im, mul_one, natCast_im, I_re, mul_zero, add_zero] at him
    exact_mod_cast Nat.succ_injective (by exact_mod_cast him)

private lemma countable_realNzAlgSet : Countable realNzAlgSet := by
  have hsub : ((fun x : ℝ ↦ (x : ℂ)) '' realNzAlgSet) ⊆ algebraicComplex := by
    rintro _ ⟨x, hx, rfl⟩
    exact ofReal_mem_algebraicComplex_iff.mpr hx.1
  have hc : (((↑) : ℝ → ℂ) '' realNzAlgSet).Countable := countable_algebraicComplex.mono hsub
  have hc' : realNzAlgSet.Countable :=
    (hc.preimage_of_injOn Complex.ofReal_injective.injOn).mono (Set.subset_preimage_image _ _)
  exact hc'.to_subtype

private lemma infinite_realNzAlgSet : Infinite realNzAlgSet := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ ⟨((n + 1 : ℕ) : ℝ), ⟨isAlgebraic_natCast (R := ℚ) (n + 1), by positivity⟩⟩) ?_
  intro m n h
  have hval := congrArg (fun x : realNzAlgSet ↦ x.1) h
  dsimp at hval
  exact_mod_cast Nat.succ_injective (by exact_mod_cast hval)

private noncomputable def posImEnum : ℕ ≃ upperHalfAlgSet := by
  have : Countable upperHalfAlgSet := countable_upperHalfAlgSet
  have : Infinite upperHalfAlgSet := infinite_upperHalfAlgSet
  exact (Cardinal.eq.mp (by rw [Cardinal.mk_nat, Cardinal.mk_eq_aleph0])).some

private noncomputable def realNzEnum : ℕ ≃ realNzAlgSet := by
  have : Countable realNzAlgSet := countable_realNzAlgSet
  have : Infinite realNzAlgSet := infinite_realNzAlgSet
  exact (Cardinal.eq.mp (by rw [Cardinal.mk_nat, Cardinal.mk_eq_aleph0])).some

/-- The canonical 1-indexed enumeration `{α₁, α₂, α₃, ...}` of `algebraicComplex`:
`algEnum 1 = 0`, and for every `n ≥ 1`, `algEnum (3 * n - 1) = conj (algEnum (3 * n))` are
non-real conjugates and `algEnum (3 * n + 1)` is real and nonzero. -/
noncomputable def algEnum (k : ℕ) : ℂ :=
  if k ≤ 1 then 0
  else if k % 3 = 2 then conj (posImEnum ((k + 1) / 3 - 1)).1
  else if k % 3 = 0 then (posImEnum (k / 3 - 1)).1
  else ((realNzEnum (k / 3 - 1)).1 : ℂ)

@[simp]
theorem algEnum_zero : algEnum 0 = 0 := by
  simp [algEnum]

@[simp]
theorem algEnum_one : algEnum 1 = 0 := by
  simp [algEnum]

private lemma algEnum_of_mod_two {k : ℕ} (hk : 2 ≤ k) (hm : k % 3 = 2) :
    algEnum k = conj (posImEnum ((k + 1) / 3 - 1)).1 := by
  rw [algEnum]
  split_ifs with h1
  · omega
  · rfl

private lemma algEnum_of_mod_zero {k : ℕ} (hk : 2 ≤ k) (hm : k % 3 = 0) :
    algEnum k = (posImEnum (k / 3 - 1)).1 := by
  rw [algEnum]
  split_ifs with h1 h2
  · omega
  · omega
  · rfl

private lemma algEnum_of_mod_one {k : ℕ} (hk : 2 ≤ k) (hm : k % 3 = 1) :
    algEnum k = ((realNzEnum (k / 3 - 1)).1 : ℂ) := by
  rw [algEnum]
  split_ifs with h1 h2 h3
  · omega
  · omega
  · omega
  · rfl

theorem algEnum_pair_conj {n : ℕ} (hn : 1 ≤ n) :
    algEnum (3 * n - 1) = conj (algEnum (3 * n)) := by
  rw [algEnum_of_mod_two (by omega) (by omega), algEnum_of_mod_zero (by omega) (by omega)]
  have h1 : (3 * n - 1 + 1) / 3 - 1 = n - 1 := by omega
  have h2 : (3 * n) / 3 - 1 = n - 1 := by omega
  rw [h1, h2]

theorem algEnum_pair_im_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < (algEnum (3 * n)).im := by
  rw [algEnum_of_mod_zero (by omega) (by omega)]
  exact (posImEnum ((3 * n) / 3 - 1)).2.2

theorem algEnum_pair_im_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (algEnum (3 * n)).im ≠ 0 :=
  (algEnum_pair_im_pos hn).ne'

theorem algEnum_pair_conj_im_neg {n : ℕ} (hn : 1 ≤ n) :
    (algEnum (3 * n - 1)).im < 0 := by
  rw [algEnum_pair_conj hn, conj_im]
  linarith [algEnum_pair_im_pos hn]

theorem algEnum_three_mul_add_one_im {n : ℕ} (hn : 1 ≤ n) :
    (algEnum (3 * n + 1)).im = 0 := by
  rw [algEnum_of_mod_one (by omega) (by omega)]
  simp

theorem algEnum_three_mul_add_one_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    algEnum (3 * n + 1) ≠ 0 := by
  rw [algEnum_of_mod_one (by omega) (by omega)]
  exact Complex.ofReal_ne_zero.mpr (realNzEnum _).2.2

theorem algEnum_mem_algebraicComplex (k : ℕ) : algEnum k ∈ algebraicComplex := by
  rcases le_or_gt k 1 with hk | hk
  · rw [algEnum, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    exact zero_mem_algebraicComplex
  · have hmod : k % 3 = 2 ∨ k % 3 = 0 ∨ k % 3 = 1 := by omega
    rcases hmod with hm | hm | hm
    · rw [algEnum_of_mod_two hk hm]
      exact conj_mem_algebraicComplex (posImEnum _).2.1
    · rw [algEnum_of_mod_zero hk hm]
      exact (posImEnum _).2.1
    · rw [algEnum_of_mod_one hk hm]
      exact ofReal_mem_algebraicComplex_iff.mpr (realNzEnum _).2.1

theorem algEnum_ne_zero_of_two_le {k : ℕ} (hk : 2 ≤ k) : algEnum k ≠ 0 := by
  have hmod : k % 3 = 2 ∨ k % 3 = 0 ∨ k % 3 = 1 := by omega
  rcases hmod with hm | hm | hm
  · rw [algEnum_of_mod_two hk hm]
    intro h0
    have him := congrArg Complex.im h0
    simp only [conj_im, zero_im, neg_eq_zero] at him
    exact (posImEnum _).2.2.ne' him
  · rw [algEnum_of_mod_zero hk hm]
    intro h0
    have him := congrArg Complex.im h0
    simp only [zero_im] at him
    exact (posImEnum _).2.2.ne' him
  · rw [algEnum_of_mod_one hk hm]
    exact Complex.ofReal_ne_zero.mpr (realNzEnum _).2.2

theorem algEnum_injOn : InjOn algEnum (Ici 1) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (mem_Ici.mp ha) with rfl | ha2 <;>
    rcases eq_or_lt_of_le (mem_Ici.mp hb) with rfl | hb2
  · rfl
  · exfalso
    rw [algEnum_one] at hab
    exact algEnum_ne_zero_of_two_le hb2 hab.symm
  · exfalso
    rw [algEnum_one] at hab
    exact algEnum_ne_zero_of_two_le ha2 hab
  · have hma : a % 3 = 2 ∨ a % 3 = 0 ∨ a % 3 = 1 := by omega
    have hmb : b % 3 = 2 ∨ b % 3 = 0 ∨ b % 3 = 1 := by omega
    have him := congrArg Complex.im hab
    rcases hma with ha0 | ha0 | ha0 <;> rcases hmb with hb0 | hb0 | hb0
    · rw [algEnum_of_mod_two ha2 ha0, algEnum_of_mod_two hb2 hb0] at hab
      have hinj := (starRingEnd ℂ).injective hab
      have hidx := posImEnum.injective (Subtype.ext hinj)
      omega
    · exfalso
      have hn1 : 1 ≤ (a + 1) / 3 := by omega
      have hn2 : 1 ≤ b / 3 := by omega
      have ha' : a = 3 * ((a + 1) / 3) - 1 := by omega
      have hb' : b = 3 * (b / 3) := by omega
      rw [ha', hb'] at him
      linarith [algEnum_pair_conj_im_neg hn1, algEnum_pair_im_pos hn2]
    · exfalso
      have hn1 : 1 ≤ (a + 1) / 3 := by omega
      have hn2 : 1 ≤ b / 3 := by omega
      have ha' : a = 3 * ((a + 1) / 3) - 1 := by omega
      have hb' : b = 3 * (b / 3) + 1 := by omega
      rw [ha', hb', algEnum_three_mul_add_one_im hn2] at him
      linarith [algEnum_pair_conj_im_neg hn1]
    · exfalso
      have hn1 : 1 ≤ a / 3 := by omega
      have hn2 : 1 ≤ (b + 1) / 3 := by omega
      have ha' : a = 3 * (a / 3) := by omega
      have hb' : b = 3 * ((b + 1) / 3) - 1 := by omega
      rw [ha', hb'] at him
      linarith [algEnum_pair_im_pos hn1, algEnum_pair_conj_im_neg hn2]
    · rw [algEnum_of_mod_zero ha2 ha0, algEnum_of_mod_zero hb2 hb0] at hab
      have hidx := posImEnum.injective (Subtype.ext hab)
      omega
    · exfalso
      have hn1 : 1 ≤ a / 3 := by omega
      have hn2 : 1 ≤ b / 3 := by omega
      have ha' : a = 3 * (a / 3) := by omega
      have hb' : b = 3 * (b / 3) + 1 := by omega
      rw [ha', hb', algEnum_three_mul_add_one_im hn2] at him
      linarith [algEnum_pair_im_pos hn1]
    · exfalso
      have hn1 : 1 ≤ a / 3 := by omega
      have hn2 : 1 ≤ (b + 1) / 3 := by omega
      have ha' : a = 3 * (a / 3) + 1 := by omega
      have hb' : b = 3 * ((b + 1) / 3) - 1 := by omega
      rw [ha', hb', algEnum_three_mul_add_one_im hn1] at him
      linarith [algEnum_pair_conj_im_neg hn2]
    · exfalso
      have hn1 : 1 ≤ a / 3 := by omega
      have hn2 : 1 ≤ b / 3 := by omega
      have ha' : a = 3 * (a / 3) + 1 := by omega
      have hb' : b = 3 * (b / 3) := by omega
      rw [ha', hb', algEnum_three_mul_add_one_im hn1] at him
      linarith [algEnum_pair_im_pos hn2]
    · rw [algEnum_of_mod_one ha2 ha0, algEnum_of_mod_one hb2 hb0] at hab
      have hre := Complex.ofReal_injective hab
      have hidx := realNzEnum.injective (Subtype.ext hre)
      omega

theorem algEnum_image_Ici_one : algEnum '' Ici 1 = algebraicComplex := by
  refine Subset.antisymm ?_ fun z hz ↦ ?_
  · rintro _ ⟨k, -, rfl⟩
    exact algEnum_mem_algebraicComplex k
  · rcases lt_trichotomy z.im 0 with him | him | him
    · have hcz : (conj z) ∈ upperHalfAlgSet :=
        ⟨conj_mem_algebraicComplex hz, by simp [him]⟩
      obtain ⟨m, hm⟩ := posImEnum.surjective ⟨conj z, hcz⟩
      refine ⟨3 * (m + 1) - 1, mem_Ici.mpr (by omega), ?_⟩
      rw [algEnum_of_mod_two (by omega) (by omega)]
      have hdiv : (3 * (m + 1) - 1 + 1) / 3 - 1 = m := by omega
      have hm' : (posImEnum m).1 = conj z := congrArg Subtype.val hm
      rw [hdiv, hm', Complex.conj_conj]
    · have hzre : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
      by_cases hz0 : z.re = 0
      · refine ⟨1, mem_Ici.mpr le_rfl, ?_⟩
        rw [algEnum_one, ← hzre, hz0, Complex.ofReal_zero]
      · have hrz : z.re ∈ realNzAlgSet :=
          ⟨ofReal_mem_algebraicComplex_iff.mp (hzre ▸ hz), hz0⟩
        obtain ⟨m, hm⟩ := realNzEnum.surjective ⟨z.re, hrz⟩
        refine ⟨3 * (m + 1) + 1, mem_Ici.mpr (by omega), ?_⟩
        rw [algEnum_of_mod_one (by omega) (by omega)]
        have hdiv : (3 * (m + 1) + 1) / 3 - 1 = m := by omega
        have hm' : (realNzEnum m).1 = z.re := congrArg Subtype.val hm
        rw [hdiv, hm', hzre]
    · have hzpos : z ∈ upperHalfAlgSet := ⟨hz, him⟩
      obtain ⟨m, hm⟩ := posImEnum.surjective ⟨z, hzpos⟩
      refine ⟨3 * (m + 1), mem_Ici.mpr (by omega), ?_⟩
      rw [algEnum_of_mod_zero (by omega) (by omega)]
      have hdiv : (3 * (m + 1)) / 3 - 1 = m := by omega
      rw [hdiv]
      exact congrArg Subtype.val hm

theorem exists_algEnum_eq_of_mem_algebraicComplex {z : ℂ} (hz : z ∈ algebraicComplex) :
    ∃ k ≥ 1, algEnum k = z := by
  have hz' : z ∈ algEnum '' Ici 1 := algEnum_image_Ici_one.symm ▸ hz
  obtain ⟨k, hk, hkz⟩ := hz'
  exact ⟨k, mem_Ici.mp hk, hkz⟩

theorem exists_mem_Icc_conj_algEnum {n k : ℕ} (hn : 1 ≤ n)
    (hk : k ∈ Finset.Icc 1 (3 * n + 1)) :
    ∃ j ∈ Finset.Icc 1 (3 * n + 1), conj (algEnum k) = algEnum j := by
  rw [Finset.mem_Icc] at hk
  rcases eq_or_lt_of_le hk.1 with rfl | hk2
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp⟩
  · have hmod : k % 3 = 2 ∨ k % 3 = 0 ∨ k % 3 = 1 := by omega
    rcases hmod with hm | hm | hm
    · set m := (k + 1) / 3
      have hm1 : 1 ≤ m := by omega
      have hk_eq : k = 3 * m - 1 := by omega
      have h3m : 3 * m ≤ 3 * n + 1 := by omega
      refine ⟨3 * m, Finset.mem_Icc.mpr ⟨by omega, h3m⟩, ?_⟩
      rw [hk_eq, algEnum_pair_conj hm1, Complex.conj_conj]
    · set m := k / 3
      have hm1 : 1 ≤ m := by omega
      have hk_eq : k = 3 * m := by omega
      refine ⟨3 * m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [hk_eq, algEnum_pair_conj hm1]
    · set m := k / 3
      have hm1 : 1 ≤ m := by omega
      have hk_eq : k = 3 * m + 1 := by omega
      refine ⟨k, Finset.mem_Icc.mpr hk, ?_⟩
      rw [hk_eq, Complex.conj_eq_iff_im.mpr (algEnum_three_mul_add_one_im hm1)]

end Papers.arxiv_2401_01907
