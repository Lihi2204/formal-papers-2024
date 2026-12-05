module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Allen Alexander, Bryan Dawson,
   "Hyperreal differentiation with an idempotent ultrafilter", arXiv:2411.14689,
   https://arxiv.org/abs/2411.14689v1, DOI: https://doi.org/10.4115/jla.2024.16.6. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Nonstandard.Defs
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Combinatorics.Hindman
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Analysis.Calculus.Nonstandard.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 4: Finite Calculus with an Idempotent Ultrafilter

Formalization of the first half of Section 4 (`\label{finitecalculussection}`,
`main.tex:609–790`) of Samuel Allen Alexander and Bryan Dawson, *"Hyperreal differentiation with
an idempotent ultrafilter"* (`arXiv:2411.14689`), in Lean with standard Lean axioms.

This module develops hyperreal finite calculus over an idempotent ultrafilter `q` on `ℕ+`:
idempotent ultrafilters on `ℕ+` and their freeness, the hyperreal field `PNatHyperreal q` and
its canonical infinite element `omegaPNat q`, the symmetric remainder `rm γ hγ` modulo an
irrational period `γ > 0`, Bergelson's circle-accumulation lemma, the finite derivative
`finiteDeriv q f x` and its standard-part/infinite-slope relation to classical differentiation,
the repaired chain rule for `Δ / [rm_γ]`, and the non-idempotent counterexample to Theorem 26(1).

## Main declarations

- `Papers.arxiv_2411_14689.setSubPNat`, `Papers.arxiv_2411_14689.IsIdempotentPNat`,
  `Papers.arxiv_2411_14689.isIdempotentPNat_iff_add_eq`,
  `Papers.arxiv_2411_14689.exists_idempotent_pnat`,
  `Papers.arxiv_2411_14689.isFree_of_idempotent_pnat`: idempotent ultrafilters on `ℕ+`.
- `Papers.arxiv_2411_14689.PNatHyperreal`, `Papers.arxiv_2411_14689.ofPNatFun`,
  `Papers.arxiv_2411_14689.pnatNonstandardExt`, `Papers.arxiv_2411_14689.omegaPNat`,
  `Papers.arxiv_2411_14689.omegaPNat_isInfinitePos`,
  `Papers.arxiv_2411_14689.omegaPNat_ne_ofReal`: hyperreals from an ultrafilter on `ℕ+`.
- `Papers.arxiv_2411_14689.rm`, `Papers.arxiv_2411_14689.rm_mem_Ioo`,
  `Papers.arxiv_2411_14689.rm_ne_zero`, `Papers.arxiv_2411_14689.exists_int_sub_eq_rm`,
  `Papers.arxiv_2411_14689.rm_eq_iff`, `Papers.arxiv_2411_14689.rm_add_of_abs_lt`,
  `Papers.arxiv_2411_14689.mem_abs_rm_lt_of_idempotent`: symmetric remainder modulo an
  irrational `γ > 0` and Bergelson's accumulation property.
- `Papers.arxiv_2411_14689.finiteDeriv`, `Papers.arxiv_2411_14689.finiteDeriv_eq_ofPNatFun`,
  `Papers.arxiv_2411_14689.stdPart_finiteDeriv_div_rm_eq_deriv`,
  `Papers.arxiv_2411_14689.isInfinitePos_finiteDeriv_div_rm_of_tendsto_atTop`,
  `Papers.arxiv_2411_14689.isInfiniteNeg_finiteDeriv_div_rm_of_tendsto_atBot`,
  `Papers.arxiv_2411_14689.finiteDeriv_div_rm_gt_of_faster_atTop`,
  `Papers.arxiv_2411_14689.finiteDeriv_div_rm_lt_of_faster_atBot`,
  `Papers.arxiv_2411_14689.isInfinitesimal_finiteDeriv_div_rm_comp_sub`,
  `Papers.arxiv_2411_14689.finiteDeriv_div_rm_counterexample_of_mem_Ioo`,
  `Papers.arxiv_2411_14689.exists_free_ultrafilter_counterexample_trickygammatheorem`,
  `Papers.arxiv_2411_14689.trickygammatheorem_nonvacuity_witness`: finite derivative, classical
  derivative/divergent quotient comparison, repaired chain rule, necessity of idempotency, and
  joint non-vacuity witness.

## Source correspondence

- `main.tex` (`\section{A variant of finite calculus ...}`,
  lines 609–790):
  - `\label{idempotentultrafilteronNdefn}`: `setSubPNat`, `IsIdempotentPNat`,
    `isIdempotentPNat_iff_add_eq`.
  - `\label{idempotentultrafiltersonNexist}`: `exists_idempotent_pnat`,
    `isFree_of_idempotent_pnat`.
  - `\label{definitionofhyperrealsfromN}`: `PNatHyperreal`, `ofPNatFun`, `pnatNonstandardExt`,
    `omegaPNat`, `omegaPNat_isInfinitePos`, `omegaPNat_ne_ofReal`.
  - `\label{remainderdefn}`: `rm`, `rm_mem_Ioo`, `rm_ne_zero`, `exists_int_sub_eq_rm`,
    `rm_eq_iff`, `rm_add_of_abs_lt`.
  - `\label{bergelsonlemma}`: `mem_abs_rm_lt_of_idempotent`.
  - `\label{finitederivdefn}`: `finiteDeriv`, `finiteDeriv_eq_ofPNatFun`.
  - `\label{trickygammatheorem}`: `stdPart_finiteDeriv_div_rm_eq_deriv`,
    `isInfinitePos_finiteDeriv_div_rm_of_tendsto_atTop`,
    `isInfiniteNeg_finiteDeriv_div_rm_of_tendsto_atBot`,
    `finiteDeriv_div_rm_gt_of_faster_atTop`, `finiteDeriv_div_rm_lt_of_faster_atBot`,
    `trickygammatheorem_nonvacuity_witness`.
  - Prose chain rule (`main.tex:769–776`): `isInfinitesimal_finiteDeriv_div_rm_comp_sub`
    (repaired with `Function.Periodic f γ`).
  - Prose non-idempotent counterexample (`main.tex:780–789`):
    `finiteDeriv_div_rm_counterexample_of_mem_Ioo`,
    `exists_free_ultrafilter_counterexample_trickygammatheorem`.

## Formalization notes

- In Section 4 (`main.tex:769–776`), the prose chain rule for `Δ / [rm_γ]` omits
  `Function.Periodic f γ`, without which `Δ f(g x) / [rm_γ]` can be infinite
  (`Papers.arxiv_2411_14689.counterexample_finiteDeriv_chain_rule` in
  `ErrataCounterexamples.lean`). Adding `Function.Periodic f γ` gives
  `isInfinitesimal_finiteDeriv_div_rm_comp_sub`.
-/

public section

open scoped Topology

namespace Papers.arxiv_2411_14689

attribute [local instance] Ultrafilter.add

private lemma int_mul_irrational_add_int_eq_zero {γ : ℝ} (hirr : Irrational γ) (a b : ℤ)
    (h : (a : ℝ) * γ + (b : ℝ) = 0) : a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · subst ha
    simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h
    exact ⟨rfl, h⟩
  · exfalso
    have ha' : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hγ : γ = ((-b : ℤ) : ℝ) / ((a : ℤ) : ℝ) := by
      rw [eq_div_iff ha', Int.cast_neg]
      linarith
    exact hirr.ne_rational (-b) a hγ

private lemma int_mul_irrational_add_int_ne_zero {γ : ℝ} (hirr : Irrational γ) (a b : ℤ)
    (hab : a ≠ 0 ∨ b ≠ 0) : (a : ℝ) * γ + (b : ℝ) ≠ 0 := by
  intro h
  obtain ⟨rfl, rfl⟩ := int_mul_irrational_add_int_eq_zero hirr a b h
  simp at hab

/-! ### Idempotent Ultrafilters on `ℕ+` -/

/-- The shifted subset `S - n = {m : ℕ+ | n + m ∈ S}` of positive integers. -/
@[expose]
def setSubPNat (S : Set ℕ+) (n : ℕ+) : Set ℕ+ :=
  {m : ℕ+ | n + m ∈ S}

/-- Definitional unfolding of `setSubPNat`. -/
theorem setSubPNat_def (S : Set ℕ+) (n : ℕ+) :
    setSubPNat S n = {m : ℕ+ | n + m ∈ S} :=
  rfl

/-- Membership characterization for `setSubPNat`. -/
@[simp, grind =]
theorem mem_setSubPNat (S : Set ℕ+) (n m : ℕ+) :
    m ∈ setSubPNat S n ↔ n + m ∈ S :=
  Iff.rfl

/-- An ultrafilter `q` on `ℕ+` is idempotent if `S ∈ q` iff `{n : ℕ+ | S - n ∈ q} ∈ q` for every
`S : Set ℕ+`. -/
@[expose]
def IsIdempotentPNat (q : Ultrafilter ℕ+) : Prop :=
  ∀ S : Set ℕ+, S ∈ q ↔ {n : ℕ+ | setSubPNat S n ∈ q} ∈ q

/-- Definitional unfolding of `IsIdempotentPNat`. -/
theorem isIdempotentPNat_def (q : Ultrafilter ℕ+) :
    IsIdempotentPNat q ↔ ∀ S : Set ℕ+, S ∈ q ↔ {n : ℕ+ | setSubPNat S n ∈ q} ∈ q :=
  Iff.rfl

/-- An ultrafilter `q` on `ℕ+` is idempotent if and only if `q + q = q` in the semigroup
structure on `Ultrafilter ℕ+`. -/
theorem isIdempotentPNat_iff_add_eq (q : Ultrafilter ℕ+) :
    IsIdempotentPNat q ↔ q + q = q := by
  rw [isIdempotentPNat_def, Ultrafilter.ext_iff]
  refine forall_congr' fun S ↦ ?_
  have hadd : S ∈ q + q ↔ {n : ℕ+ | setSubPNat S n ∈ q} ∈ q :=
    Ultrafilter.eventually_add q q (· ∈ S)
  rw [hadd]
  exact iff_comm

/-- There exists an idempotent ultrafilter on `ℕ+`. -/
theorem exists_idempotent_pnat : ∃ q : Ultrafilter ℕ+, IsIdempotentPNat q := by
  obtain ⟨q, hq⟩ := Ultrafilter.exists_idempotent_pnat
  exact ⟨q, (isIdempotentPNat_iff_add_eq q).mpr hq⟩

/-- Every idempotent ultrafilter on `ℕ+` is free. -/
theorem isFree_of_idempotent_pnat {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q) :
    Ultrafilter.IsFree q :=
  Ultrafilter.isFree_of_idempotent_pnat ((isIdempotentPNat_iff_add_eq q).mp hq)

/-! ### Hyperreals Constructed from an Ultrafilter on `ℕ+` -/

/-- The hyperreal field constructed from an ultrafilter `q` on `ℕ+`. -/
abbrev PNatHyperreal (q : Ultrafilter ℕ+) : Type :=
  Filter.Germ.HyperrealOn q

/-- The hyperreal germ `[f]_q` represented by a sequence `f : ℕ+ → ℝ`. -/
@[expose]
def ofPNatFun (q : Ultrafilter ℕ+) (f : ℕ+ → ℝ) : PNatHyperreal q :=
  Filter.Germ.HyperrealOn.ofFun q f

/-- Definitional unfolding of `ofPNatFun`. -/
theorem ofPNatFun_def (q : Ultrafilter ℕ+) (f : ℕ+ → ℝ) :
    ofPNatFun q f = Filter.Germ.HyperrealOn.ofFun q f :=
  rfl

/-- Two sequences represent the same hyperreal in `PNatHyperreal q` iff they agree `q`-a.e. -/
@[simp, grind =]
theorem ofPNatFun_eq_iff (q : Ultrafilter ℕ+) (f g : ℕ+ → ℝ) :
    ofPNatFun q f = ofPNatFun q g ↔ ∀ᶠ n : ℕ+ in q, f n = g n :=
  Filter.Germ.ofFun_eq_iff q f g

/-- Strict inequality in `PNatHyperreal q` is eventual strict inequality along `q`. -/
@[simp, grind =]
theorem ofPNatFun_lt_iff (q : Ultrafilter ℕ+) (f g : ℕ+ → ℝ) :
    ofPNatFun q f < ofPNatFun q g ↔ ∀ᶠ n : ℕ+ in q, f n < g n :=
  Filter.Germ.ofFun_lt_iff q f g

/-- Non-strict inequality in `PNatHyperreal q` is eventual inequality along `q`. -/
@[simp, grind =]
theorem ofPNatFun_le_iff (q : Ultrafilter ℕ+) (f g : ℕ+ → ℝ) :
    ofPNatFun q f ≤ ofPNatFun q g ↔ ∀ᶠ n : ℕ+ in q, f n ≤ g n :=
  Filter.Germ.ofFun_le_iff q f g

/-- `ofPNatFun q` commutes with pointwise addition. -/
@[simp, grind =]
theorem ofPNatFun_add (q : Ultrafilter ℕ+) (f g : ℕ+ → ℝ) :
    ofPNatFun q (f + g) = ofPNatFun q f + ofPNatFun q g :=
  rfl

/-- `ofPNatFun q` commutes with pointwise subtraction. -/
@[simp, grind =]
theorem ofPNatFun_sub (q : Ultrafilter ℕ+) (f g : ℕ+ → ℝ) :
    ofPNatFun q (f - g) = ofPNatFun q f - ofPNatFun q g :=
  rfl

/-- `ofPNatFun q` commutes with pointwise multiplication. -/
@[simp, grind =]
theorem ofPNatFun_mul (q : Ultrafilter ℕ+) (f g : ℕ+ → ℝ) :
    ofPNatFun q (f * g) = ofPNatFun q f * ofPNatFun q g :=
  rfl

/-- `ofPNatFun q` commutes with pointwise division. -/
@[simp, grind =]
theorem ofPNatFun_div (q : Ultrafilter ℕ+) (f g : ℕ+ → ℝ) :
    ofPNatFun q (f / g) = ofPNatFun q f / ofPNatFun q g :=
  rfl

/-- `ofPNatFun q` commutes with pointwise negation. -/
@[simp, grind =]
theorem ofPNatFun_neg (q : Ultrafilter ℕ+) (f : ℕ+ → ℝ) :
    ofPNatFun q (-f) = -ofPNatFun q f :=
  rfl

/-- `ofPNatFun q` commutes with pointwise absolute value. -/
@[simp, grind =]
theorem ofPNatFun_abs (q : Ultrafilter ℕ+) (f : ℕ+ → ℝ) :
    ofPNatFun q |f| = |ofPNatFun q f| :=
  Filter.Germ.ofFun_abs q f

/-- `ofPNatFun q` commutes with pointwise natural powers. -/
@[simp, grind =]
theorem ofPNatFun_pow (q : Ultrafilter ℕ+) (f : ℕ+ → ℝ) (k : ℕ) :
    ofPNatFun q (f ^ k) = (ofPNatFun q f) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, ofPNatFun_mul, ih]

/-- `ofPNatFun q` sends constant sequences to embedded real numbers. -/
@[simp]
theorem ofPNatFun_const (q : Ultrafilter ℕ+) (c : ℝ) :
    ofPNatFun q (fun _ ↦ c) = Filter.Germ.ofReal q c :=
  rfl

/-- The nonstandard extension `*f : PNatHyperreal q → PNatHyperreal q` of `f : ℝ → ℝ`. -/
@[expose]
def pnatNonstandardExt (q : Ultrafilter ℕ+) (f : ℝ → ℝ) :
    PNatHyperreal q → PNatHyperreal q :=
  Filter.Germ.nonstandardMap q f

/-- Definitional unfolding of `pnatNonstandardExt`. -/
theorem pnatNonstandardExt_def (q : Ultrafilter ℕ+) (f : ℝ → ℝ) :
    pnatNonstandardExt q f = Filter.Germ.nonstandardMap q f :=
  rfl

/-- Action of `pnatNonstandardExt q f` on `ofPNatFun q g`. -/
@[simp, grind =]
theorem pnatNonstandardExt_ofPNatFun (q : Ultrafilter ℕ+) (f : ℝ → ℝ) (g : ℕ+ → ℝ) :
    pnatNonstandardExt q f (ofPNatFun q g) = ofPNatFun q (f ∘ g) :=
  rfl

/-- Action of `pnatNonstandardExt q f` on an embedded real number `Filter.Germ.ofReal q r`. -/
@[simp, grind =]
theorem pnatNonstandardExt_ofReal (q : Ultrafilter ℕ+) (f : ℝ → ℝ) (r : ℝ) :
    pnatNonstandardExt q f (Filter.Germ.ofReal q r) = Filter.Germ.ofReal q (f r) :=
  rfl

/-- The canonical infinite hyperreal `Ω = [n ↦ n]` in `PNatHyperreal q`. -/
@[expose]
def omegaPNat (q : Ultrafilter ℕ+) : PNatHyperreal q :=
  ofPNatFun q (fun n : ℕ+ ↦ (n : ℝ))

/-- Definitional unfolding of `omegaPNat`. -/
theorem omegaPNat_def (q : Ultrafilter ℕ+) :
    omegaPNat q = ofPNatFun q (fun n : ℕ+ ↦ (n : ℝ)) :=
  rfl

/-- When `q` is a free ultrafilter on `ℕ+`, `omegaPNat q` is positive infinite. -/
theorem omegaPNat_isInfinitePos {q : Ultrafilter ℕ+} (hq : Ultrafilter.IsFree q) :
    Filter.Germ.IsInfinitePos (omegaPNat q) := by
  intro r
  rw [omegaPNat_def, ← ofPNatFun_const, ofPNatFun_lt_iff]
  obtain ⟨N, hN⟩ := exists_nat_gt r
  have hfin : ({n : ℕ+ | r < (n : ℝ)}ᶜ : Set ℕ+).Finite := by
    refine ((Finset.range N).finite_toSet.preimage Subtype.val_injective.injOn).subset ?_
    intro n hn
    change ¬ (r < (n : ℝ)) at hn
    rw [not_lt] at hn
    simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_range]
    exact_mod_cast hn.trans_lt hN
  have hmem : {n : ℕ+ | r < (n : ℝ)} ∈ Filter.cofinite := by
    simpa using hfin.compl_mem_cofinite
  exact (Ultrafilter.isFree_iff q).mp hq hmem

/-- When `q` is a free ultrafilter on `ℕ+`, `omegaPNat q` is not an embedded real number. -/
theorem omegaPNat_ne_ofReal {q : Ultrafilter ℕ+} (hq : Ultrafilter.IsFree q) (r : ℝ) :
    omegaPNat q ≠ Filter.Germ.ofReal q r :=
  (omegaPNat_isInfinitePos hq r).ne'

/-! ### Symmetric Remainder Modulo an Irrational Period and Bergelson's Lemma -/

/-- The symmetric remainder `rm_γ(n) = n - k γ ∈ (-γ / 2, γ / 2)` for `γ > 0` and `n : ℕ+`. -/
@[expose]
noncomputable def rm (γ : ℝ) (hγ : 0 < γ) (n : ℕ+) : ℝ :=
  toIcoMod hγ (-γ / 2) n

/-- Definitional unfolding of `rm`. -/
theorem rm_def (γ : ℝ) (hγ : 0 < γ) (n : ℕ+) :
    rm γ hγ n = toIcoMod hγ (-γ / 2) n :=
  rfl

/-- For every `n : ℕ+`, there exists `k : ℤ` such that `(n : ℝ) - k * γ = rm γ hγ n`. -/
theorem exists_int_sub_eq_rm {γ : ℝ} (hγ : 0 < γ) (n : ℕ+) :
    ∃ k : ℤ, (n : ℝ) - k * γ = rm γ hγ n := by
  refine ⟨toIcoDiv hγ (-γ / 2) n, ?_⟩
  rw [rm_def, toIcoMod, zsmul_eq_mul]

/-- For irrational `γ > 0`, `rm γ hγ n` lies in the open interval `(-γ / 2, γ / 2)`. -/
theorem rm_mem_Ioo {γ : ℝ} (hγ : 0 < γ) (hirr : Irrational γ) (n : ℕ+) :
    rm γ hγ n ∈ Set.Ioo (-γ / 2) (γ / 2) := by
  have hmem := toIcoMod_mem_Ico hγ (-γ / 2) (n : ℝ)
  have hlt : rm γ hγ n < γ / 2 := by
    rw [rm_def]
    linarith [hmem.2]
  refine ⟨lt_of_le_of_ne hmem.1 ?_, hlt⟩
  intro heq
  obtain ⟨k, hk⟩ := exists_int_sub_eq_rm hγ n
  have hn : 0 < (n : ℕ) := n.pos
  have hzero : ((2 * k - 1 : ℤ) : ℝ) * γ + ((-2 * (n : ℤ) : ℤ) : ℝ) = 0 := by
    push_cast
    linarith
  exact int_mul_irrational_add_int_ne_zero hirr (2 * k - 1) (-2 * (n : ℤ))
    (Or.inr (by omega)) hzero

/-- For irrational `γ > 0`, `rm γ hγ n` is never zero. -/
theorem rm_ne_zero {γ : ℝ} (hγ : 0 < γ) (hirr : Irrational γ) (n : ℕ+) :
    rm γ hγ n ≠ 0 := by
  intro heq
  obtain ⟨k, hk⟩ := exists_int_sub_eq_rm hγ n
  have hn : 0 < (n : ℕ) := n.pos
  have hzero : ((-k : ℤ) : ℝ) * γ + ((n : ℤ) : ℝ) = 0 := by
    push_cast
    linarith
  exact int_mul_irrational_add_int_ne_zero hirr (-k) n (Or.inr (by omega)) hzero

/-- Characterization of `rm γ hγ n = y` for irrational `γ > 0`. -/
theorem rm_eq_iff {γ : ℝ} (hγ : 0 < γ) (hirr : Irrational γ) {n : ℕ+} {y : ℝ} :
    rm γ hγ n = y ↔ y ∈ Set.Ioo (-γ / 2) (γ / 2) ∧ ∃ k : ℤ, (n : ℝ) - k * γ = y := by
  constructor
  · rintro rfl
    exact ⟨rm_mem_Ioo hγ hirr n, exists_int_sub_eq_rm hγ n⟩
  · rintro ⟨hy, k, hk⟩
    rw [rm_def, toIcoMod_eq_iff]
    refine ⟨⟨hy.1.le, by linarith [hy.2]⟩, k, ?_⟩
    rw [zsmul_eq_mul]
    linarith

/-- Additivity of the symmetric remainder `rm γ hγ` on positive integers whose remainders lie
in `(-γ / 4, γ / 4)`. -/
theorem rm_add_of_abs_lt {γ : ℝ} (hγ : 0 < γ) (hirr : Irrational γ) {n m : ℕ+}
    (hn : |rm γ hγ n| < γ / 4) (hm : |rm γ hγ m| < γ / 4) :
    rm γ hγ (n + m) = rm γ hγ n + rm γ hγ m := by
  rw [rm_eq_iff hγ hirr]
  obtain ⟨hn1, hn2⟩ := abs_lt.mp hn
  obtain ⟨hm1, hm2⟩ := abs_lt.mp hm
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  obtain ⟨kn, hkn⟩ := exists_int_sub_eq_rm hγ n
  obtain ⟨km, hkm⟩ := exists_int_sub_eq_rm hγ m
  refine ⟨kn + km, ?_⟩
  push_cast
  linarith

/-- Bergelson's circle-accumulation property for an idempotent ultrafilter `q` on `ℕ+`: for every
irrational `γ > 0` and `ε > 0`, `{n : ℕ+ | |rm γ hγ n| < ε}` belongs to `q`. -/
theorem mem_abs_rm_lt_of_idempotent {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {γ : ℝ} (hγ : 0 < γ) (_hirr : Irrational γ) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ+ | |rm γ hγ n| < ε} ∈ q :=
  Ultrafilter.mem_abs_toIcoMod_lt_of_idempotent_pnat ((isIdempotentPNat_iff_add_eq q).mp hq) hγ hε

private lemma tendsto_rm_nhdsNE_zero {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {γ : ℝ} (hγ : 0 < γ) (hirr : Irrational γ) :
    Filter.Tendsto (fun n : ℕ+ ↦ rm γ hγ n) q (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, ?_⟩
  · filter_upwards [mem_abs_rm_lt_of_idempotent hq hγ hirr hε] with n hn
    simpa [Real.dist_eq] using hn
  · exact Filter.Eventually.of_forall fun n ↦ rm_ne_zero hγ hirr n

/-! ### Finite Derivative and Classical Differentiation on Periodic Functions -/

/-- The finite derivative `Δ f(x) = *f(x + Ω) - f(x)` in `PNatHyperreal q`. -/
@[expose]
noncomputable def finiteDeriv (q : Ultrafilter ℕ+) (f : ℝ → ℝ) (x : ℝ) : PNatHyperreal q :=
  pnatNonstandardExt q f (Filter.Germ.ofReal q x + omegaPNat q) - Filter.Germ.ofReal q (f x)

/-- Definitional unfolding of `finiteDeriv`. -/
theorem finiteDeriv_def (q : Ultrafilter ℕ+) (f : ℝ → ℝ) (x : ℝ) :
    finiteDeriv q f x =
      pnatNonstandardExt q f (Filter.Germ.ofReal q x + omegaPNat q) - Filter.Germ.ofReal q (f x) :=
  rfl

/-- Sequence representation of `finiteDeriv q f x` in `PNatHyperreal q`. -/
theorem finiteDeriv_eq_ofPNatFun (q : Ultrafilter ℕ+) (f : ℝ → ℝ) (x : ℝ) :
    finiteDeriv q f x = ofPNatFun q (fun n : ℕ+ ↦ f (x + n) - f x) := by
  rw [finiteDeriv_def, omegaPNat_def, ← ofPNatFun_const q x, ← ofPNatFun_add,
    pnatNonstandardExt_ofPNatFun, ← ofPNatFun_const q (f x), ← ofPNatFun_sub]
  rfl

private lemma finiteDeriv_div_rm_eq_of_periodic (q : Ultrafilter ℕ+) {γ : ℝ} (hγ : 0 < γ)
    {f : ℝ → ℝ} (hfper : Function.Periodic f γ) (x : ℝ) :
    finiteDeriv q f x / ofPNatFun q (rm γ hγ) =
      ofPNatFun q (fun n : ℕ+ ↦ (f (x + rm γ hγ n) - f x) / rm γ hγ n) := by
  rw [finiteDeriv_eq_ofPNatFun, ← ofPNatFun_div]
  congr 1
  ext n
  obtain ⟨k, hk⟩ := exists_int_sub_eq_rm hγ n
  have hper : f (x + (n : ℝ)) = f (x + rm γ hγ n) := by
    have hx_eq : x + (n : ℝ) = (x + rm γ hγ n) + (k : ℝ) * γ := by linarith
    rw [hx_eq, hfper.int_mul k (x + rm γ hγ n)]
  simp only [Pi.div_apply, hper]

/-- For a `γ`-periodic function `f` differentiable at `x` (with `γ > 0` irrational and `q`
idempotent on `ℕ+`), `Δ f(x) / [rm_γ]` is finite and its standard part equals `deriv f x`. -/
theorem stdPart_finiteDeriv_div_rm_eq_deriv {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {γ : ℝ} (hγ : 0 < γ) (hirr : Irrational γ) {f : ℝ → ℝ} (hfper : Function.Periodic f γ)
    {x : ℝ} (hfx : DifferentiableAt ℝ f x) :
    Filter.Germ.IsFinite (finiteDeriv q f x / ofPNatFun q (rm γ hγ)) ∧
      Filter.Germ.stdPart (finiteDeriv q f x / ofPNatFun q (rm γ hγ)) = deriv f x := by
  rw [finiteDeriv_div_rm_eq_of_periodic q hγ hfper x]
  have htend :
      Filter.Tendsto (fun n : ℕ+ ↦ (f (x + rm γ hγ n) - f x) / rm γ hγ n) q
        (𝓝 (deriv f x)) := by
    have hslope := hfx.hasDerivAt.tendsto_slope_zero.comp (tendsto_rm_nhdsNE_zero hq hγ hirr)
    simpa [Function.comp_def, smul_eq_mul, div_eq_inv_mul] using hslope
  exact ⟨Filter.Germ.isFinite_of_tendsto htend, Filter.Germ.stdPart_of_tendsto htend⟩

/-- If `f` is `γ`-periodic (`γ > 0` irrational) and its difference quotient at `x` tends to `+∞`,
then `Δ f(x) / [rm_γ]` is positive infinite. -/
theorem isInfinitePos_finiteDeriv_div_rm_of_tendsto_atTop {q : Ultrafilter ℕ+}
    (hq : IsIdempotentPNat q) {γ : ℝ} (hγ : 0 < γ) (hirr : Irrational γ)
    {f : ℝ → ℝ} (hfper : Function.Periodic f γ) {x : ℝ}
    (hf : Filter.Tendsto (fun h : ℝ ↦ (f (x + h) - f x) / h) (𝓝[≠] 0) Filter.atTop) :
    Filter.Germ.IsInfinitePos (finiteDeriv q f x / ofPNatFun q (rm γ hγ)) := by
  rw [finiteDeriv_div_rm_eq_of_periodic q hγ hfper x]
  exact Filter.Germ.isInfinitePos_of_tendsto_atTop
    (hf.comp (tendsto_rm_nhdsNE_zero hq hγ hirr))

/-- If `f` is `γ`-periodic (`γ > 0` irrational) and its difference quotient at `x` tends to `-∞`,
then `Δ f(x) / [rm_γ]` is negative infinite. -/
theorem isInfiniteNeg_finiteDeriv_div_rm_of_tendsto_atBot {q : Ultrafilter ℕ+}
    (hq : IsIdempotentPNat q) {γ : ℝ} (hγ : 0 < γ) (hirr : Irrational γ)
    {f : ℝ → ℝ} (hfper : Function.Periodic f γ) {x : ℝ}
    (hf : Filter.Tendsto (fun h : ℝ ↦ (f (x + h) - f x) / h) (𝓝[≠] 0) Filter.atBot) :
    Filter.Germ.IsInfiniteNeg (finiteDeriv q f x / ofPNatFun q (rm γ hγ)) := by
  rw [finiteDeriv_div_rm_eq_of_periodic q hγ hfper x]
  exact Filter.Germ.isInfiniteNeg_of_tendsto_atBot
    (hf.comp (tendsto_rm_nhdsNE_zero hq hγ hirr))

/-- If `f, g` are `γ`-periodic (`γ > 0` irrational) and the difference quotient of `f` dominates
that of `g` on a punctured neighborhood of `0`, then `Δ f(x) / [rm_γ] > Δ g(x) / [rm_γ]`. -/
theorem finiteDeriv_div_rm_gt_of_faster_atTop {q : Ultrafilter ℕ+}
    (hq : IsIdempotentPNat q) {γ : ℝ} (hγ : 0 < γ) (hirr : Irrational γ)
    {f g : ℝ → ℝ} (hfper : Function.Periodic f γ) (hgper : Function.Periodic g γ) {x : ℝ}
    (_hf : Filter.Tendsto (fun h : ℝ ↦ (f (x + h) - f x) / h) (𝓝[≠] 0) Filter.atTop)
    (_hg : Filter.Tendsto (fun h : ℝ ↦ (g (x + h) - g x) / h) (𝓝[≠] 0) Filter.atTop)
    (hfast : ∃ δ > 0, ∀ h : ℝ, 0 < |h| → |h| < δ →
      (f (x + h) - f x) / h > (g (x + h) - g x) / h) :
    finiteDeriv q f x / ofPNatFun q (rm γ hγ) >
      finiteDeriv q g x / ofPNatFun q (rm γ hγ) := by
  rw [finiteDeriv_div_rm_eq_of_periodic q hγ hfper x,
    finiteDeriv_div_rm_eq_of_periodic q hγ hgper x, gt_iff_lt, ofPNatFun_lt_iff]
  obtain ⟨δ, hδ, hlt⟩ := hfast
  filter_upwards [mem_abs_rm_lt_of_idempotent hq hγ hirr hδ] with n hn
  exact hlt (rm γ hγ n) (abs_pos.mpr (rm_ne_zero hγ hirr n)) hn

/-- If `f, g` are `γ`-periodic (`γ > 0` irrational) and the difference quotient of `f` lies strictly
below that of `g` on a punctured neighborhood of `0`, then `Δ f(x) / [rm_γ] < Δ g(x) / [rm_γ]`. -/
theorem finiteDeriv_div_rm_lt_of_faster_atBot {q : Ultrafilter ℕ+}
    (hq : IsIdempotentPNat q) {γ : ℝ} (hγ : 0 < γ) (hirr : Irrational γ)
    {f g : ℝ → ℝ} (hfper : Function.Periodic f γ) (hgper : Function.Periodic g γ) {x : ℝ}
    (_hf : Filter.Tendsto (fun h : ℝ ↦ (f (x + h) - f x) / h) (𝓝[≠] 0) Filter.atBot)
    (_hg : Filter.Tendsto (fun h : ℝ ↦ (g (x + h) - g x) / h) (𝓝[≠] 0) Filter.atBot)
    (hfast : ∃ δ > 0, ∀ h : ℝ, 0 < |h| → |h| < δ →
      (f (x + h) - f x) / h < (g (x + h) - g x) / h) :
    finiteDeriv q f x / ofPNatFun q (rm γ hγ) <
      finiteDeriv q g x / ofPNatFun q (rm γ hγ) := by
  rw [finiteDeriv_div_rm_eq_of_periodic q hγ hfper x,
    finiteDeriv_div_rm_eq_of_periodic q hγ hgper x, ofPNatFun_lt_iff]
  obtain ⟨δ, hδ, hlt⟩ := hfast
  filter_upwards [mem_abs_rm_lt_of_idempotent hq hγ hirr hδ] with n hn
  exact hlt (rm γ hγ n) (abs_pos.mpr (rm_ne_zero hγ hirr n)) hn

/-- Repaired chain rule for `Δ / [rm_γ]` (`main.tex:769–776`): assuming both `f` and `g` are
`γ`-periodic (with `γ > 0` irrational and `q` idempotent on `ℕ+`), `f` is differentiable at `g x`,
and `g` is differentiable at `x`,
`Δ (f ∘ g)(x) / [rm_γ] - (Δ f(g x) / [rm_γ]) * (Δ g(x) / [rm_γ])` is infinitesimal. -/
theorem isInfinitesimal_finiteDeriv_div_rm_comp_sub {q : Ultrafilter ℕ+} (hq : IsIdempotentPNat q)
    {γ : ℝ} (hγ : 0 < γ) (hirr : Irrational γ) {f g : ℝ → ℝ}
    (hfper : Function.Periodic f γ) (hgper : Function.Periodic g γ) {x : ℝ}
    (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) :
    Filter.Germ.IsInfinitesimal
      (finiteDeriv q (f ∘ g) x / ofPNatFun q (rm γ hγ) -
        (finiteDeriv q f (g x) / ofPNatFun q (rm γ hγ)) *
          (finiteDeriv q g x / ofPNatFun q (rm γ hγ))) := by
  have hcomp_per : Function.Periodic (f ∘ g) γ := fun t ↦ congrArg f (hgper t)
  have hcomp_diff : DifferentiableAt ℝ (f ∘ g) x := hf.comp x hg
  obtain ⟨hfin_comp, hstd_comp⟩ :=
    stdPart_finiteDeriv_div_rm_eq_deriv hq hγ hirr hcomp_per hcomp_diff
  obtain ⟨hfin_f, hstd_f⟩ := stdPart_finiteDeriv_div_rm_eq_deriv hq hγ hirr hfper hf
  obtain ⟨hfin_g, hstd_g⟩ := stdPart_finiteDeriv_div_rm_eq_deriv hq hγ hirr hgper hg
  have hfin_prod :
      Filter.Germ.IsFinite
        ((finiteDeriv q f (g x) / ofPNatFun q (rm γ hγ)) *
          (finiteDeriv q g x / ofPNatFun q (rm γ hγ))) :=
    Filter.Germ.isFinite_mul hfin_f hfin_g
  have hstd_diff :
      Filter.Germ.stdPart
          (finiteDeriv q (f ∘ g) x / ofPNatFun q (rm γ hγ) -
            (finiteDeriv q f (g x) / ofPNatFun q (rm γ hγ)) *
              (finiteDeriv q g x / ofPNatFun q (rm γ hγ))) = 0 := by
    rw [Filter.Germ.stdPart_sub hfin_comp hfin_prod, Filter.Germ.stdPart_mul hfin_f hfin_g,
      hstd_comp, hstd_f, hstd_g, deriv_comp x hf hg, sub_self]
  simpa using (Filter.Germ.stdPart_eq_iff (Filter.Germ.isFinite_sub hfin_comp hfin_prod) 0).mp
    hstd_diff

private lemma exists_gt_rm_mem_Ioo_third {γ : ℝ} (hγ : 0 < γ) (hirr : Irrational γ) (N : ℕ+) :
    ∃ n : ℕ+, N < n ∧ rm γ hγ n ∈ Set.Ioo (γ / 3) (2 * γ / 3) := by
  classical
  obtain ⟨q₀, hq₀⟩ := exists_idempotent_pnat
  have hrm_mem : {k : ℕ+ | |rm γ hγ k| < γ / 12} ∈ q₀ :=
    mem_abs_rm_lt_of_idempotent hq₀ hγ hirr (by positivity)
  have hfin : ({k : ℕ+ | N < k}ᶜ : Set ℕ+).Finite := by
    refine ((Finset.range ((N : ℕ) + 1)).finite_toSet.preimage
      Subtype.val_injective.injOn).subset ?_
    intro k hk
    change ¬ (N < k) at hk
    have hk' : k ≤ N := not_lt.mp hk
    simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le hk'
  have hgt_mem : {k : ℕ+ | N < k} ∈ q₀ := by
    have hmem : {k : ℕ+ | N < k} ∈ Filter.cofinite := by
      simpa using hfin.compl_mem_cofinite
    exact (Ultrafilter.isFree_iff q₀).mp (isFree_of_idempotent_pnat hq₀) hmem
  obtain ⟨k, hk_abs, hk_gt⟩ := Filter.nonempty_of_mem (Filter.inter_mem hrm_mem hgt_mem)
  change |rm γ hγ k| < γ / 12 at hk_abs
  change N < k at hk_gt
  set r : ℝ := rm γ hγ k
  have hr_ne : r ≠ 0 := rm_ne_zero hγ hirr k
  rcases lt_or_gt_of_ne hr_ne with hr_neg | hr_pos
  · let s : ℝ := -r
    have hs_pos : 0 < s := neg_pos.mpr hr_neg
    have hs_lt : s < γ / 12 := by
      have habs : |r| = -r := abs_of_neg hr_neg
      simpa [s, habs] using hk_abs
    have hex : ∃ m : ℕ, γ / 2 < (m : ℝ) * s := by
      obtain ⟨m, hm⟩ := exists_nat_gt ((γ / 2) / s)
      exact ⟨m, (div_lt_iff₀ hs_pos).mp hm⟩
    let M : ℕ := Nat.find hex
    have hM_spec : γ / 2 < (M : ℝ) * s := Nat.find_spec hex
    have hM_ne : M ≠ 0 := by
      intro hM0
      rw [hM0, Nat.cast_zero, zero_mul] at hM_spec
      linarith
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hM_ne
    have hm_le : (m : ℝ) * s ≤ γ / 2 := by
      by_contra! hlt
      have hm_lt : m < M := by omega
      exact absurd hlt (Nat.find_min hex hm_lt)
    have hM_lt : (M : ℝ) * s < 7 * γ / 12 := by
      have hcast : (M : ℝ) = (m : ℝ) + 1 := by rw [hm_eq, Nat.cast_succ]
      have hmul : (M : ℝ) * s = (m : ℝ) * s + s := by rw [hcast]; ring
      linarith
    let y : ℝ := γ + (M : ℝ) * r
    have hy_eq : y = γ - (M : ℝ) * s := by
      dsimp only [y, s]
      ring
    have hy_low : γ / 3 < y := by linarith
    have hy_high : y < γ / 2 := by linarith
    let n : ℕ+ := ⟨M * (k : ℕ), Nat.mul_pos (Nat.pos_of_ne_zero hM_ne) k.pos⟩
    have hn_gt : N < n := by
      change (N : ℕ) < M * (k : ℕ)
      have hM_pos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM_ne
      calc
        (N : ℕ) < (k : ℕ) := hk_gt
        _ = 1 * (k : ℕ) := (one_mul _).symm
        _ ≤ M * (k : ℕ) := Nat.mul_le_mul_right (k : ℕ) hM_pos
    have hrm_n : rm γ hγ n = y := by
      rw [rm_eq_iff hγ hirr]
      refine ⟨⟨by linarith, hy_high⟩, ?_⟩
      obtain ⟨j, hj⟩ := exists_int_sub_eq_rm hγ k
      refine ⟨(M : ℤ) * j - 1, ?_⟩
      have hn_cast : (n : ℝ) = (M : ℝ) * (k : ℝ) := by simp [n, Nat.cast_mul]
      push_cast
      have hj' : (k : ℝ) - (j : ℝ) * γ = r := hj
      calc
        (n : ℝ) - ((M : ℝ) * (j : ℝ) - 1) * γ
            = (M : ℝ) * ((k : ℝ) - (j : ℝ) * γ) + γ := by rw [hn_cast]; ring
        _ = y := by rw [hj']; dsimp only [y]; ring
    exact ⟨n, hn_gt, hrm_n ▸ ⟨hy_low, by linarith⟩⟩
  · have hr_lt : r < γ / 12 := by simpa [abs_of_pos hr_pos] using hk_abs
    have hex : ∃ m : ℕ, γ / 3 < (m : ℝ) * r := by
      obtain ⟨m, hm⟩ := exists_nat_gt ((γ / 3) / r)
      exact ⟨m, (div_lt_iff₀ hr_pos).mp hm⟩
    let M : ℕ := Nat.find hex
    have hM_spec : γ / 3 < (M : ℝ) * r := Nat.find_spec hex
    have hM_ne : M ≠ 0 := by
      intro hM0
      rw [hM0, Nat.cast_zero, zero_mul] at hM_spec
      linarith
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hM_ne
    have hm_le : (m : ℝ) * r ≤ γ / 3 := by
      by_contra! hlt
      have hm_lt : m < M := by omega
      exact absurd hlt (Nat.find_min hex hm_lt)
    have hM_lt : (M : ℝ) * r < 5 * γ / 12 := by
      have hcast : (M : ℝ) = (m : ℝ) + 1 := by rw [hm_eq, Nat.cast_succ]
      have hmul : (M : ℝ) * r = (m : ℝ) * r + r := by rw [hcast]; ring
      linarith
    let y : ℝ := (M : ℝ) * r
    have hy_low : γ / 3 < y := hM_spec
    have hy_high : y < γ / 2 := by linarith
    let n : ℕ+ := ⟨M * (k : ℕ), Nat.mul_pos (Nat.pos_of_ne_zero hM_ne) k.pos⟩
    have hn_gt : N < n := by
      change (N : ℕ) < M * (k : ℕ)
      have hM_pos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr hM_ne
      calc
        (N : ℕ) < (k : ℕ) := hk_gt
        _ = 1 * (k : ℕ) := (one_mul _).symm
        _ ≤ M * (k : ℕ) := Nat.mul_le_mul_right (k : ℕ) hM_pos
    have hrm_n : rm γ hγ n = y := by
      rw [rm_eq_iff hγ hirr]
      refine ⟨⟨by linarith, hy_high⟩, ?_⟩
      obtain ⟨j, hj⟩ := exists_int_sub_eq_rm hγ k
      refine ⟨(M : ℤ) * j, ?_⟩
      have hn_cast : (n : ℝ) = (M : ℝ) * (k : ℝ) := by simp [n, Nat.cast_mul]
      push_cast
      have hj' : (k : ℝ) - (j : ℝ) * γ = r := hj
      calc
        (n : ℝ) - (M : ℝ) * (j : ℝ) * γ
            = (M : ℝ) * ((k : ℝ) - (j : ℝ) * γ) := by rw [hn_cast]; ring
        _ = y := by rw [hj']
    exact ⟨n, hn_gt, hrm_n ▸ ⟨hy_low, by linarith⟩⟩

/-- General non-idempotent counterexample implication (`main.tex:782–789`): if `q` concentrates
on `{n : ℕ+ | rm γ hγ n ∈ (γ / 3, 2 * γ / 3)}` and `f` is `γ`-periodic with `f 0 = 0`,
`deriv f 0 = 0`, and `f = 1` on `(γ / 3, 2 * γ / 3)`, then `finiteDeriv q f 0 = 1`,
`3 / (2 * γ) < finiteDeriv q f 0 / [rm_γ] < 3 / γ`, and
`stdPart (finiteDeriv q f 0 / [rm_γ]) ≠ deriv f 0`. -/
theorem finiteDeriv_div_rm_counterexample_of_mem_Ioo {q : Ultrafilter ℕ+} {γ : ℝ} (hγ : 0 < γ)
    (hq_mem : {n : ℕ+ | rm γ hγ n ∈ Set.Ioo (γ / 3) (2 * γ / 3)} ∈ q)
    {f : ℝ → ℝ} (hfper : Function.Periodic f γ) (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 0)
    (hf_one : ∀ x ∈ Set.Ioo (γ / 3) (2 * γ / 3), f x = 1) :
    finiteDeriv q f 0 = 1 ∧
      Filter.Germ.ofReal q (3 / (2 * γ)) < finiteDeriv q f 0 / ofPNatFun q (rm γ hγ) ∧
      finiteDeriv q f 0 / ofPNatFun q (rm γ hγ) < Filter.Germ.ofReal q (3 / γ) ∧
      Filter.Germ.IsFinite (finiteDeriv q f 0 / ofPNatFun q (rm γ hγ)) ∧
      Filter.Germ.stdPart (finiteDeriv q f 0 / ofPNatFun q (rm γ hγ)) ≠ deriv f 0 := by
  have hfd : finiteDeriv q f 0 = 1 := by
    rw [finiteDeriv_eq_ofPNatFun]
    change ofPNatFun q (fun n : ℕ+ ↦ f (0 + (n : ℝ)) - f 0) =
      ofPNatFun q (fun _ : ℕ+ ↦ (1 : ℝ))
    rw [ofPNatFun_eq_iff]
    filter_upwards [hq_mem] with n hn
    obtain ⟨k, hk⟩ := exists_int_sub_eq_rm hγ n
    have hper : f ((n : ℝ)) = f (rm γ hγ n) := by
      have hx : (n : ℝ) = rm γ hγ n + (k : ℝ) * γ := by linarith
      rw [hx, hfper.int_mul k (rm γ hγ n)]
    rw [zero_add, hper, hf_one (rm γ hγ n) hn, hf0, sub_zero]
  have hdiv_eq :
      finiteDeriv q f 0 / ofPNatFun q (rm γ hγ) =
        ofPNatFun q (fun n : ℕ+ ↦ 1 / rm γ hγ n) := by
    rw [hfd]
    change ofPNatFun q (fun _ : ℕ+ ↦ (1 : ℝ)) / ofPNatFun q (rm γ hγ) =
      ofPNatFun q (fun n : ℕ+ ↦ 1 / rm γ hγ n)
    rw [← ofPNatFun_div]
    rfl
  have hlow : Filter.Germ.ofReal q (3 / (2 * γ)) < finiteDeriv q f 0 / ofPNatFun q (rm γ hγ) := by
    rw [hdiv_eq, ← ofPNatFun_const, ofPNatFun_lt_iff]
    filter_upwards [hq_mem] with n hn
    have hrm_pos : 0 < rm γ hγ n := by linarith [hn.1]
    have h1 : 3 / (2 * γ) = 1 / (2 * γ / 3) := by ring
    rw [h1]
    exact one_div_lt_one_div_of_lt hrm_pos hn.2
  have hhigh : finiteDeriv q f 0 / ofPNatFun q (rm γ hγ) < Filter.Germ.ofReal q (3 / γ) := by
    rw [hdiv_eq, ← ofPNatFun_const, ofPNatFun_lt_iff]
    filter_upwards [hq_mem] with n hn
    have h1 : 3 / γ = 1 / (γ / 3) := by ring
    rw [h1]
    exact one_div_lt_one_div_of_lt (by positivity) hn.1
  have hpos : (0 : ℝ) < 3 / (2 * γ) := by positivity
  have hquot_pos : (0 : PNatHyperreal q) < finiteDeriv q f 0 / ofPNatFun q (rm γ hγ) := by
    have h0 : (0 : PNatHyperreal q) < Filter.Germ.ofReal q (3 / (2 * γ)) := by
      rw [← Filter.Germ.ofReal_zero, Filter.Germ.ofReal_lt_iff]
      exact hpos
    exact h0.trans hlow
  have hfin : Filter.Germ.IsFinite (finiteDeriv q f 0 / ofPNatFun q (rm γ hγ)) := by
    rw [Filter.Germ.isFinite_iff_exists_real_abs_le]
    refine ⟨3 / γ, ?_⟩
    rw [abs_of_pos hquot_pos]
    exact hhigh.le
  have hne : Filter.Germ.stdPart (finiteDeriv q f 0 / ofPNatFun q (rm γ hγ)) ≠ deriv f 0 := by
    intro hstd
    have hinf :
        Filter.Germ.IsInfinitesimal
          (finiteDeriv q f 0 / ofPNatFun q (rm γ hγ) - Filter.Germ.ofReal q (deriv f 0)) := by
      rw [← hstd]
      exact Filter.Germ.isInfinitesimal_sub_stdPart hfin
    have hlt := (Filter.Germ.isInfinitesimal_iff_forall_pos_lt _).mp hinf
      (3 / (2 * γ)) hpos
    rw [hf'0, Filter.Germ.ofReal_zero, sub_zero, abs_of_pos hquot_pos] at hlt
    exact (hlow.trans hlt).false
  exact ⟨hfd, hlow, hhigh, hfin, hne⟩

/-- Necessity of idempotency in `stdPart_finiteDeriv_div_rm_eq_deriv` (`main.tex:780–789`):
for every irrational `γ > 0`, there exist a free ultrafilter `q` on `ℕ+` containing
`{n : ℕ+ | rm γ hγ n ∈ (γ / 3, 2 * γ / 3)}` and a `γ`-periodic function `f : ℝ → ℝ`
differentiable at `0` with `f 0 = 0`, `deriv f 0 = 0`, and `f = 1` on `(γ / 3, 2 * γ / 3)`,
satisfying `finiteDeriv q f 0 = 1`, `3 / (2 * γ) < finiteDeriv q f 0 / [rm_γ] < 3 / γ`, and
`stdPart (finiteDeriv q f 0 / [rm_γ]) ≠ deriv f 0`. -/
theorem exists_free_ultrafilter_counterexample_trickygammatheorem {γ : ℝ} (hγ : 0 < γ)
    (hirr : Irrational γ) :
    ∃ (q : Ultrafilter ℕ+) (f : ℝ → ℝ),
      Ultrafilter.IsFree q ∧
        {n : ℕ+ | rm γ hγ n ∈ Set.Ioo (γ / 3) (2 * γ / 3)} ∈ q ∧
        Function.Periodic f γ ∧
        DifferentiableAt ℝ f 0 ∧
        f 0 = 0 ∧
        deriv f 0 = 0 ∧
        (∀ x ∈ Set.Ioo (γ / 3) (2 * γ / 3), f x = 1) ∧
        finiteDeriv q f 0 = 1 ∧
        Filter.Germ.ofReal q (3 / (2 * γ)) < finiteDeriv q f 0 / ofPNatFun q (rm γ hγ) ∧
        finiteDeriv q f 0 / ofPNatFun q (rm γ hγ) < Filter.Germ.ofReal q (3 / γ) ∧
        Filter.Germ.IsFinite (finiteDeriv q f 0 / ofPNatFun q (rm γ hγ)) ∧
        Filter.Germ.stdPart (finiteDeriv q f 0 / ofPNatFun q (rm γ hγ)) ≠ deriv f 0 := by
  classical
  let S₀ : Set ℕ+ := {n : ℕ+ | rm γ hγ n ∈ Set.Ioo (γ / 3) (2 * γ / 3)}
  have hne : Filter.NeBot (Filter.cofinite ⊓ Filter.principal S₀) := by
    rw [Filter.inf_principal_neBot_iff]
    intro U hU
    have hUc : Uᶜ.Finite := Filter.mem_cofinite.mp hU
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : S₀ ⊆ Uᶜ := fun x hx hxu ↦ by
      have hx_mem : x ∈ U ∩ S₀ := ⟨hxu, hx⟩
      rw [hempty] at hx_mem
      exact hx_mem
    have hSfin : S₀.Finite := hUc.subset hsub
    let M : ℕ+ := ⟨hSfin.toFinset.sup (fun x : ℕ+ ↦ (x : ℕ)) + 1, Nat.succ_pos _⟩
    obtain ⟨n, hn_gt, hn_mem⟩ := exists_gt_rm_mem_Ioo_third hγ hirr M
    have hn_le : (n : ℕ) ≤ hSfin.toFinset.sup (fun x : ℕ+ ↦ (x : ℕ)) :=
      Finset.le_sup (f := fun x : ℕ+ ↦ (x : ℕ)) (hSfin.mem_toFinset.mpr hn_mem)
    have hn_gt' : hSfin.toFinset.sup (fun x : ℕ+ ↦ (x : ℕ)) + 1 < (n : ℕ) := hn_gt
    omega
  let q : Ultrafilter ℕ+ := Ultrafilter.of (Filter.cofinite ⊓ Filter.principal S₀)
  have hq_free : Ultrafilter.IsFree q :=
    (Ultrafilter.isFree_iff q).mpr (le_trans (Ultrafilter.of_le _) inf_le_left)
  have hq_mem : S₀ ∈ q :=
    (le_trans (Ultrafilter.of_le _) inf_le_right) (Filter.mem_principal_self S₀)
  let f : ℝ → ℝ :=
    fun x ↦ if toIcoMod hγ (-γ / 6) x ∈ Set.Ioo (γ / 3) (2 * γ / 3) then 1 else 0
  have hfper : Function.Periodic f γ := by
    intro x
    have hmod : toIcoMod hγ (-γ / 6) (x + γ) = toIcoMod hγ (-γ / 6) x := by
      convert toIcoMod_add_zsmul hγ (-γ / 6) x 1
      simp
    change (if toIcoMod hγ (-γ / 6) (x + γ) ∈ Set.Ioo (γ / 3) (2 * γ / 3) then (1 : ℝ) else 0) =
      if toIcoMod hγ (-γ / 6) x ∈ Set.Ioo (γ / 3) (2 * γ / 3) then 1 else 0
    rw [hmod]
  have hf_ev : f =ᶠ[𝓝 (0 : ℝ)] fun _ : ℝ ↦ 0 := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioo (-γ / 6) (γ / 6), Ioo_mem_nhds (by linarith) (by linarith), fun y hy ↦ ?_⟩
    have hmod : toIcoMod hγ (-γ / 6) y = y :=
      (toIcoMod_eq_self hγ).mpr ⟨hy.1.le, by linarith [hy.2]⟩
    have hnot : y ∉ Set.Ioo (γ / 3) (2 * γ / 3) := by
      intro hmem
      linarith [hy.2, hmem.1]
    simp only [f, hmod, hnot, ↓reduceIte]
  have hf_diff : DifferentiableAt ℝ f 0 :=
    (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hf_ev
  have hf0 : f 0 = 0 := hf_ev.eq_of_nhds
  have hf'0 : deriv f 0 = 0 := hf_ev.deriv_eq.trans (deriv_const 0 0)
  have hf_one : ∀ x ∈ Set.Ioo (γ / 3) (2 * γ / 3), f x = 1 := by
    intro x hx
    have hmod : toIcoMod hγ (-γ / 6) x = x :=
      (toIcoMod_eq_self hγ).mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [f, hmod, hx, ↓reduceIte]
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    finiteDeriv_div_rm_counterexample_of_mem_Ioo hγ hq_mem hfper hf0 hf'0 hf_one
  exact ⟨q, f, hq_free, hq_mem, hfper, hf_diff, hf0, hf'0, hf_one, h1, h2, h3, h4, h5⟩

/-- Joint non-vacuity witness for the hypotheses of the `Δ / [rm_γ]` differentiation,
infinite-slope comparison, and chain-rule theorems (`\label{trickygammatheorem}` and
`main.tex:769–776`). -/
theorem trickygammatheorem_nonvacuity_witness :
    ∃ (q : Ultrafilter ℕ+) (γ : ℝ) (_hγ : 0 < γ) (_hirr : Irrational γ) (f₁ g₁ f₂ g₂ : ℝ → ℝ),
      IsIdempotentPNat q ∧
        Function.Periodic f₁ γ ∧
        Function.Periodic g₁ γ ∧
        DifferentiableAt ℝ f₁ (g₁ 0) ∧
        DifferentiableAt ℝ g₁ 0 ∧
        Function.Periodic f₂ γ ∧
        Function.Periodic g₂ γ ∧
        Filter.Tendsto (fun h : ℝ ↦ (f₂ (0 + h) - f₂ 0) / h) (𝓝[≠] 0) Filter.atTop ∧
        Filter.Tendsto (fun h : ℝ ↦ (g₂ (0 + h) - g₂ 0) / h) (𝓝[≠] 0) Filter.atTop ∧
        (∃ δ > 0, ∀ h : ℝ, 0 < |h| → |h| < δ →
          (f₂ (0 + h) - f₂ 0) / h > (g₂ (0 + h) - g₂ 0) / h) ∧
        Filter.Tendsto (fun h : ℝ ↦ ((-f₂) (0 + h) - (-f₂) 0) / h) (𝓝[≠] 0) Filter.atBot ∧
        Filter.Tendsto (fun h : ℝ ↦ ((-g₂) (0 + h) - (-g₂) 0) / h) (𝓝[≠] 0) Filter.atBot ∧
        (∃ δ > 0, ∀ h : ℝ, 0 < |h| → |h| < δ →
          ((-f₂) (0 + h) - (-f₂) 0) / h < ((-g₂) (0 + h) - (-g₂) 0) / h) := by
  obtain ⟨q, hq⟩ := exists_idempotent_pnat
  let γ : ℝ := Real.sqrt 2
  have hγ : 0 < γ := Real.sqrt_pos.mpr (by norm_num)
  have hirr : Irrational γ := irrational_sqrt_two
  let ω : ℝ := 2 * Real.pi / γ
  let f₁ : ℝ → ℝ := fun x ↦ Real.cos (ω * x)
  let g₁ : ℝ → ℝ := fun x ↦ Real.sin (ω * x)
  have hf₁_per : Function.Periodic f₁ γ := by
    intro x
    have hmul : ω * (x + γ) = ω * x + 2 * Real.pi := by
      dsimp only [ω]
      field_simp
    change Real.cos (ω * (x + γ)) = Real.cos (ω * x)
    rw [hmul, Real.cos_add_two_pi]
  have hg₁_per : Function.Periodic g₁ γ := by
    intro x
    have hmul : ω * (x + γ) = ω * x + 2 * Real.pi := by
      dsimp only [ω]
      field_simp
    change Real.sin (ω * (x + γ)) = Real.sin (ω * x)
    rw [hmul, Real.sin_add_two_pi]
  have hf₁_diff : DifferentiableAt ℝ f₁ (g₁ 0) :=
    (Real.differentiable_cos.comp (differentiable_id.const_mul ω)).differentiableAt
  have hg₁_diff : DifferentiableAt ℝ g₁ 0 :=
    (Real.differentiable_sin.comp (differentiable_id.const_mul ω)).differentiableAt
  let g₂ : ℝ → ℝ := fun x ↦
    if 0 ≤ toIcoMod hγ (-γ / 2) x then Real.sqrt (toIcoMod hγ (-γ / 2) x)
    else -Real.sqrt (-toIcoMod hγ (-γ / 2) x)
  let f₂ : ℝ → ℝ := fun x ↦ 2 * g₂ x
  have hg₂_per : Function.Periodic g₂ γ := by
    intro x
    have hmod : toIcoMod hγ (-γ / 2) (x + γ) = toIcoMod hγ (-γ / 2) x := by
      convert toIcoMod_add_zsmul hγ (-γ / 2) x 1
      simp
    dsimp only [g₂]
    rw [hmod]
  have hf₂_per : Function.Periodic f₂ γ := fun x ↦ congrArg (2 * ·) (hg₂_per x)
  have hmod0 : toIcoMod hγ (-γ / 2) 0 = 0 :=
    (toIcoMod_eq_self hγ).mpr ⟨by linarith, by linarith⟩
  have hg₂_zero : g₂ 0 = 0 := by simp [g₂, hmod0]
  have hf₂_zero : f₂ 0 = 0 := by simp [f₂, hg₂_zero]
  have hg₂_slope : ∀ h : ℝ, 0 < |h| → |h| < γ / 2 →
      (g₂ (0 + h) - g₂ 0) / h = (Real.sqrt |h|)⁻¹ := by
    intro h hh_pos hh_lt
    rw [zero_add, hg₂_zero, sub_zero]
    obtain ⟨hh1, hh2⟩ := abs_lt.mp hh_lt
    have hmod : toIcoMod hγ (-γ / 2) h = h :=
      (toIcoMod_eq_self hγ).mpr ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne (abs_pos.mp hh_pos) with hneg | hpos
    · have hnot : ¬ (0 ≤ h) := not_le.mpr hneg
      have habs : |h| = -h := abs_of_neg hneg
      have hs_pos : 0 < Real.sqrt (-h) := Real.sqrt_pos.mpr (neg_pos.mpr hneg)
      have hsq : Real.sqrt (-h) * Real.sqrt (-h) = -h :=
        Real.mul_self_sqrt (neg_pos.mpr hneg).le
      simp only [g₂, hmod, hnot, ↓reduceIte, habs]
      calc
        -Real.sqrt (-h) / h = Real.sqrt (-h) / (-h) := by ring
        _ = Real.sqrt (-h) / (Real.sqrt (-h) * Real.sqrt (-h)) := by rw [hsq]
        _ = (Real.sqrt (-h))⁻¹ := by
          rw [div_mul_eq_div_div, div_self hs_pos.ne', one_div]
    · have hle : 0 ≤ h := hpos.le
      have habs : |h| = h := abs_of_pos hpos
      have hs_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hpos
      have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hpos.le
      simp only [g₂, hmod, hle, ↓reduceIte, habs]
      calc
        Real.sqrt h / h = Real.sqrt h / (Real.sqrt h * Real.sqrt h) := by rw [hsq]
        _ = (Real.sqrt h)⁻¹ := by
          rw [div_mul_eq_div_div, div_self hs_pos.ne', one_div]
  have hf₂_slope : ∀ h : ℝ, 0 < |h| → |h| < γ / 2 →
      (f₂ (0 + h) - f₂ 0) / h = 2 * (Real.sqrt |h|)⁻¹ := by
    intro h hh_pos hh_lt
    have h1 : (f₂ (0 + h) - f₂ 0) / h = 2 * ((g₂ (0 + h) - g₂ 0) / h) := by
      simp only [f₂]
      ring
    rw [h1, hg₂_slope h hh_pos hh_lt]
  have hg₂_top :
      Filter.Tendsto (fun h : ℝ ↦ (g₂ (0 + h) - g₂ 0) / h) (𝓝[≠] 0) Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    let M : ℝ := max B 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hB_le : B ≤ M := le_max_left B 1
    let δ : ℝ := min (γ / 2) (1 / M ^ 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hγ) (by positivity)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun h hh_dist hh_ne ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hh_dist
    have hh_pos : 0 < |h| := abs_pos.mpr hh_ne
    have hh_γ : |h| < γ / 2 := lt_of_lt_of_le hh_dist (min_le_left _ _)
    have hh_M : |h| < 1 / M ^ 2 := lt_of_lt_of_le hh_dist (min_le_right _ _)
    rw [hg₂_slope h hh_pos hh_γ]
    have hs_pos : 0 < Real.sqrt |h| := Real.sqrt_pos.mpr hh_pos
    have hs_lt : Real.sqrt |h| < 1 / M := by
      have hsq_eq : (1 / M) ^ 2 = 1 / M ^ 2 := by ring
      rw [← hsq_eq] at hh_M
      exact (Real.sqrt_lt' (by positivity)).mpr hh_M
    have hinv_lt : M < (Real.sqrt |h|)⁻¹ := by
      have hM_inv_pos : 0 < 1 / M := by positivity
      calc
        M = (1 / M)⁻¹ := by field_simp
        _ < (Real.sqrt |h|)⁻¹ := (inv_lt_inv₀ hM_inv_pos hs_pos).mpr hs_lt
    exact hB_le.trans hinv_lt.le
  have hgt_top : ∃ δ > 0, ∀ h : ℝ, 0 < |h| → |h| < δ →
      (f₂ (0 + h) - f₂ 0) / h > (g₂ (0 + h) - g₂ 0) / h := by
    refine ⟨γ / 2, half_pos hγ, fun h hh_pos hh_lt ↦ ?_⟩
    rw [hf₂_slope h hh_pos hh_lt, hg₂_slope h hh_pos hh_lt]
    have hs_pos : 0 < (Real.sqrt |h|)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hh_pos)
    linarith
  have hf₂_top :
      Filter.Tendsto (fun h : ℝ ↦ (f₂ (0 + h) - f₂ 0) / h) (𝓝[≠] 0) Filter.atTop := by
    obtain ⟨δ, hδ_pos, hgt⟩ := hgt_top
    refine Filter.tendsto_atTop_mono' _ ?_ hg₂_top
    change ∀ᶠ h : ℝ in 𝓝[≠] 0, (g₂ (0 + h) - g₂ 0) / h ≤ (f₂ (0 + h) - f₂ 0) / h
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun h hh_dist hh_ne ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hh_dist
    exact (hgt h (abs_pos.mpr hh_ne) hh_dist).le
  have hg₂_bot :
      Filter.Tendsto (fun h : ℝ ↦ ((-g₂) (0 + h) - (-g₂) 0) / h) (𝓝[≠] 0) Filter.atBot := by
    have heq : (fun h : ℝ ↦ ((-g₂) (0 + h) - (-g₂) 0) / h) =
        fun h : ℝ ↦ -((g₂ (0 + h) - g₂ 0) / h) := by
      ext h
      simp only [Pi.neg_apply]
      ring
    rw [heq]
    exact Filter.tendsto_neg_atBot_iff.mpr hg₂_top
  have hf₂_bot :
      Filter.Tendsto (fun h : ℝ ↦ ((-f₂) (0 + h) - (-f₂) 0) / h) (𝓝[≠] 0) Filter.atBot := by
    have heq : (fun h : ℝ ↦ ((-f₂) (0 + h) - (-f₂) 0) / h) =
        fun h : ℝ ↦ -((f₂ (0 + h) - f₂ 0) / h) := by
      ext h
      simp only [Pi.neg_apply]
      ring
    rw [heq]
    exact Filter.tendsto_neg_atBot_iff.mpr hf₂_top
  have hlt_bot : ∃ δ > 0, ∀ h : ℝ, 0 < |h| → |h| < δ →
      ((-f₂) (0 + h) - (-f₂) 0) / h < ((-g₂) (0 + h) - (-g₂) 0) / h := by
    obtain ⟨δ, hδ_pos, hgt⟩ := hgt_top
    refine ⟨δ, hδ_pos, fun h hh_pos hh_lt ↦ ?_⟩
    have h1 : ((-f₂) (0 + h) - (-f₂) 0) / h = -((f₂ (0 + h) - f₂ 0) / h) := by
      simp only [Pi.neg_apply]
      ring
    have h2 : ((-g₂) (0 + h) - (-g₂) 0) / h = -((g₂ (0 + h) - g₂ 0) / h) := by
      simp only [Pi.neg_apply]
      ring
    rw [h1, h2]
    exact neg_lt_neg (hgt h hh_pos hh_lt)
  exact ⟨q, γ, hγ, hirr, f₁, g₁, f₂, g₂, hq, hf₁_per, hg₁_per, hf₁_diff, hg₁_diff,
    hf₂_per, hg₂_per, hf₂_top, hg₂_top, hgt_top, hf₂_bot, hg₂_bot, hlt_bot⟩

end Papers.arxiv_2411_14689

end
