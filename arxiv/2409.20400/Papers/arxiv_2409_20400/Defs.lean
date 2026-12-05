module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, George E. Andrews,
   Roberto Tauraso, "Further study on MacMahon-type sums of divisors", arXiv:2409.20400v1,
   https://arxiv.org/abs/2409.20400, DOI: https://doi.org/10.1007/s40993-024-00611-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.QuasiModular

import TauCeti.NumberTheory.ModularForms.DirectSum
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# MacMahon-Type Sums of Divisors and Mixed-Weight Quasimodular Spaces

Foundational definitions, formal power series, analytic convergence theorems, upper half-plane
lifts, mixed-weight quasimodular subspaces, and the formal $E_2$-derivation for the generalized
MacMahon-type divisor multisums
$$U_t(a, q) = \sum_{1 \le n_1 < n_2 < \dots < n_t}
  \frac{q^{n_1 + \dots + n_t}}{\prod_{i=1}^t (1 + a q^{n_i} + q^{2 n_i})}
  = \sum_{n \ge 0} \mathrm{MO}(a, t; n)\, q^n.$$

## Main declarations

- `macMahonParamSet`,
  `forall_isRootOfUnity_quad_iff_mem_macMahonParamSet`,
  `one_add_mul_add_sq_ne_zero_of_abs_le_two`: the cyclotomic parameter set
  $\{-2, -1, 0, 1, 2\}$, its characterization by roots of unity of $1 + a z + z^2 = 0$, and
  nonvanishing on the open unit disk.
- `StrictPosTuple`, `macMahonFactorSeries`,
  `macMahonPowerSeries`, `macMahonCoeff`: strictly increasing positive
  $t$-tuples, formal factor series $Q_m(a, X) \in R\llbracket X \rrbracket$ over any commutative
  ring $R$, formal multisums $U_t(a, X)$, and integer coefficients $\mathrm{MO}(a, t; n)$.
- `macMahonTerm`, `macMahonSeries`,
  `summable_norm_macMahonTerm`, `hasSum_macMahonSeries_mul_pow`,
  `hasSum_macMahonCoeff`, `eq_of_hasSum_pow_unitDisk`: analytic multisums,
  infinite-product generating series $F(x; a, q) = \prod_{m \ge 1} (1 + Q_m(a, q) x)$, bridge from
  formal coefficients to analytic values on $|q| < 1$, and power-series coefficient uniqueness.
- `macMahonUpper`, `mdifferentiable_macMahonUpper`,
  `isBoundedAtImInfty_macMahonUpper`, `hasSum_qExpansion_macMahonUpper`,
  `hasSum_normalizedDerivOfComplex_macMahonUpper`: upper half-plane lift
  $\tau \mapsto U_t(a, e^{2\pi i \tau})$, holomorphy, boundedness at $i\infty$, and termwise
  action of $D = (2\pi i)^{-1} d/d\tau$.
- `mixedQuasiModularSubmodule`, `levelOneQuasiModularAlgEquiv`,
  `quasiModularDerivE2`: mixed-weight quasimodular spaces
  $\widetilde{M}_{\le W}(\Gamma)$, the polynomial algebra isomorphism
  $\mathbb{C}[X_0, X_1, X_2] \simeq_{\mathbb{C}} \widetilde{M}(\mathrm{SL}_2(\mathbb{Z}))$, and the
  partial derivation $\partial_{E_2}$.

## Source correspondence

- `main.tex` (`arXiv:2409.20400v1`):
  - Introduction (`\label{defofU}`, lines 105–110): `macMahonParamSet`,
    `forall_isRootOfUnity_quad_iff_mem_macMahonParamSet`,
    `StrictPosTuple`, `macMahonPowerSeries`,
    `macMahonCoeff`, `macMahonSeries`, `hasSum_macMahonCoeff`.
  - Section 5 (line 366) and Section 6 (lines 410–432, Corollary `\label{quasi2}`):
    `macMahonFactorSeries`, `macMahonTerm`,
    `hasSum_macMahonSeries_mul_pow`, `macMahonUpper`,
    `mixedQuasiModularSubmodule`, `levelOneQuasiModularAlgEquiv`,
    `quasiModularDerivE2`.

## Formalization Notes

None in the foundational definitions covered by this module (note that Proposition 6.1 in
`main.tex` states factor $-1/2$ while its proof derives the true factor $-1/12$, addressed in the
downstream theorem module).
-/

public noncomputable section

open UpperHalfPlane hiding I
open Real Complex Matrix.SpecialLinearGroup ModularGroup EisensteinSeries OnePoint Derivative
open scoped Manifold MatrixGroups ModularForm Polynomial Topology

namespace Papers.arxiv_2409_20400

open ModularForm

section ParamSet

/-- The finite set $\{-2, -1, 0, 1, 2\}$ of integer parameters $a$ for which every complex root of
$1 + a z + z^2 = 0$ is a root of unity. -/
def macMahonParamSet : Finset ℤ := {-2, -1, 0, 1, 2}

/-- Explicit definition of `macMahonParamSet`. -/
theorem macMahonParamSet_def : macMahonParamSet = ({-2, -1, 0, 1, 2} : Finset ℤ) := (rfl)

/-- Membership characterization for `macMahonParamSet`. -/
@[simp, grind =] theorem mem_macMahonParamSet {a : ℤ} :
    a ∈ macMahonParamSet ↔ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by
  simp [macMahonParamSet]

/-- An integer belongs to `macMahonParamSet` if and only if $|a| \le 2$. -/
theorem abs_le_two_iff_mem_macMahonParamSet {a : ℤ} : |a| ≤ 2 ↔ a ∈ macMahonParamSet := by
  rw [mem_macMahonParamSet, abs_le]; omega

/-- For $a \in \mathbb{Z}$, every complex root of $1 + a z + z^2 = 0$ is a root of unity if and
only if $a \in \{-2, -1, 0, 1, 2\}$. -/
theorem forall_isRootOfUnity_quad_iff_mem_macMahonParamSet {a : ℤ} :
    (∀ z : ℂ, 1 + (a : ℂ) * z + z ^ 2 = 0 → ∃ k : ℕ, 0 < k ∧ z ^ k = 1) ↔
      a ∈ macMahonParamSet := by
  refine ⟨fun h ↦ ?_, fun ha z hz ↦ ?_⟩
  · rw [← abs_le_two_iff_mem_macMahonParamSet]
    by_contra! ha
    have ha_cases : (a : ℝ) ≤ -3 ∨ 3 ≤ (a : ℝ) := by
      rcases lt_abs.mp ha with h1 | h2
      · right; exact_mod_cast (show 3 ≤ a by omega)
      · left; exact_mod_cast (show a ≤ -3 by omega)
    have hdisc : 0 ≤ (a : ℝ) ^ 2 - 4 := by
      rcases ha_cases with h1 | h2 <;> nlinarith
    set s : ℝ := Real.sqrt ((a : ℝ) ^ 2 - 4)
    have hs : s ^ 2 = (a : ℝ) ^ 2 - 4 := Real.sq_sqrt hdisc
    set r : ℝ := (-(a : ℝ) + s) / 2
    have hr0 : 1 + (a : ℝ) * r + r ^ 2 = 0 := by dsimp [r]; linear_combination hs / 4
    have hz0 : 1 + (a : ℂ) * (r : ℂ) + (r : ℂ) ^ 2 = 0 := by exact_mod_cast hr0
    obtain ⟨k, hk, hzk⟩ := h (r : ℂ) hz0
    have hrk : r ^ k = 1 := by exact_mod_cast hzk
    have habs : |r| = 1 :=
      (pow_eq_one_iff_of_nonneg (abs_nonneg r) hk.ne').mp (by rw [← abs_pow, hrk, abs_one])
    have hr2 : r ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
    have har : (a : ℝ) * r = -2 := by linarith
    have hmul : |(a : ℝ) * r| = |(-2 : ℝ)| := congrArg abs har
    rw [abs_mul, habs, mul_one] at hmul
    have ha2 : |(a : ℝ)| = 2 := by norm_num at hmul; exact hmul
    rcases abs_le.mp ha2.le with ⟨hlo, hhi⟩
    rcases ha_cases with h1 | h2 <;> linarith
  · rcases mem_macMahonParamSet.mp ha with rfl | rfl | rfl | rfl | rfl
    · refine ⟨1, Nat.one_pos, ?_⟩
      have h1 : (z - 1) ^ 2 = 0 := by push_cast at hz; linear_combination hz
      rw [pow_one, sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h1)]
    · exact ⟨6, by positivity, by push_cast at hz; linear_combination (z ^ 3 - 1) * (1 + z) * hz⟩
    · exact ⟨4, by positivity, by push_cast at hz; linear_combination (z ^ 2 - 1) * hz⟩
    · exact ⟨3, by positivity, by push_cast at hz; linear_combination (z - 1) * hz⟩
    · refine ⟨2, by positivity, ?_⟩
      have h1 : (z + 1) ^ 2 = 0 := by push_cast at hz; linear_combination hz
      rw [eq_neg_of_add_eq_zero_left ((pow_eq_zero_iff two_ne_zero).mp h1)]; norm_num

private lemma exists_unit_roots_of_abs_le_two {a : ℝ} (ha : |a| ≤ 2) :
    ∃ α β : ℂ, ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ α + β = -(a : ℂ) ∧ α * β = 1 := by
  have hdisc : 0 ≤ 4 - a ^ 2 := by obtain ⟨h1, h2⟩ := abs_le.mp ha; nlinarith
  set s : ℝ := Real.sqrt (4 - a ^ 2)
  have hs : s ^ 2 = 4 - a ^ 2 := Real.sq_sqrt hdisc
  have hnorm : (-a / 2) ^ 2 + (s / 2) ^ 2 = 1 := by linear_combination hs / 4
  refine ⟨((-a / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * I,
    ((-a / 2 : ℝ) : ℂ) - ((s / 2 : ℝ) : ℂ) * I, ?_, ?_, by push_cast; ring, ?_⟩
  · refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    linear_combination hnorm
  · refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
    rw [← Complex.normSq_eq_norm_sq,
      show ((-a / 2 : ℝ) : ℂ) - ((s / 2 : ℝ) : ℂ) * I =
        ((-a / 2 : ℝ) : ℂ) + ((-s / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.normSq_add_mul_I]
    linear_combination hnorm
  · have hsC : (s : ℂ) ^ 2 = 4 - (a : ℂ) ^ 2 := by exact_mod_cast hs
    push_cast; linear_combination (-((s : ℂ) ^ 2) * I_sq + hsC) / 4

/-- For $a \in \mathbb{R}$ with $|a| \le 2$ and $w \in \mathbb{C}$ in the open unit disk
$\|w\| < 1$, the quadratic factor $1 + a w + w^2$ is nonzero. -/
theorem one_add_mul_add_sq_ne_zero_of_abs_le_two {a : ℝ} (ha : |a| ≤ 2) {w : ℂ} (hw : ‖w‖ < 1) :
    1 + (a : ℂ) * w + w ^ 2 ≠ 0 := by
  obtain ⟨α, β, hα, hβ, hsum, hprod⟩ := exists_unit_roots_of_abs_le_two ha
  have hfac : 1 + (a : ℂ) * w + w ^ 2 = (1 - α * w) * (1 - β * w) := by
    calc 1 + (a : ℂ) * w + w ^ 2 = 1 - (α + β) * w + (α * β) * w ^ 2 := by rw [hsum, hprod]; ring
      _ = (1 - α * w) * (1 - β * w) := by ring
  rw [hfac]
  refine mul_ne_zero (sub_ne_zero.mpr fun h1 ↦ ?_) (sub_ne_zero.mpr fun h2 ↦ ?_)
  · have := congrArg norm h1.symm; rw [norm_mul, hα, one_mul, norm_one] at this; exact hw.ne this
  · have := congrArg norm h2.symm; rw [norm_mul, hβ, one_mul, norm_one] at this; exact hw.ne this

/-- For $a \in \{-2, -1, 0, 1, 2\}$ and $\|w\| < 1$, we have $1 + a w + w^2 \neq 0$. -/
theorem one_add_mul_add_sq_ne_zero_of_mem_macMahonParamSet {a : ℤ} (ha : a ∈ macMahonParamSet)
    {w : ℂ} (hw : ‖w‖ < 1) : 1 + (a : ℂ) * w + w ^ 2 ≠ 0 := by
  have ha' : |(a : ℝ)| ≤ 2 := by exact_mod_cast abs_le_two_iff_mem_macMahonParamSet.mpr ha
  simpa [Complex.ofReal_intCast] using one_add_mul_add_sq_ne_zero_of_abs_le_two ha' hw

/-- For $a \in \mathbb{R}$ with $|a| \le 2$, $\|q\| < 1$, and $m \ge 1$, the denominator
$1 + a q^m + q^{2m}$ is nonzero. -/
theorem one_add_mul_pow_add_pow_two_mul_ne_zero_of_abs_le_two {a : ℝ} (ha : |a| ≤ 2) {q : ℂ}
    (hq : ‖q‖ < 1) {m : ℕ} (hm : 1 ≤ m) : 1 + (a : ℂ) * q ^ m + q ^ (2 * m) ≠ 0 := by
  rw [mul_comm 2 m, pow_mul]
  exact one_add_mul_add_sq_ne_zero_of_abs_le_two ha
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.pos_iff_ne_zero.mp hm))

/-- For $a \in \{-2, -1, 0, 1, 2\}$, $\|q\| < 1$, and $m \ge 1$, the denominator
$1 + a q^m + q^{2m}$ is nonzero. -/
theorem one_add_mul_pow_add_pow_two_mul_ne_zero_of_mem_macMahonParamSet {a : ℤ}
    (ha : a ∈ macMahonParamSet) {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 1 ≤ m) :
    1 + (a : ℂ) * q ^ m + q ^ (2 * m) ≠ 0 := by
  have ha' : |(a : ℝ)| ≤ 2 := by exact_mod_cast abs_le_two_iff_mem_macMahonParamSet.mpr ha
  simpa [Complex.ofReal_intCast] using
    one_add_mul_pow_add_pow_two_mul_ne_zero_of_abs_le_two ha' hq hm

end ParamSet

section FormalPowerSeries

/-- A strictly increasing $t$-tuple $1 \le n_1 < n_2 < \dots < n_t$ of positive integers,
indexing the multisum in $U_t(a, q)$. -/
structure StrictPosTuple (t : ℕ) where
  /-- The underlying function $\mathrm{Fin}\,t \to \mathbb{N}$. -/
  toFun : Fin t → ℕ
  /-- Strict monotonicity $i < j \implies s_i < s_j$. -/
  strictMono : StrictMono toFun
  /-- Positivity $1 \le s_i$ of every entry. -/
  one_le : ∀ i, 1 ≤ toFun i

/-- Coercion of a `StrictPosTuple t` to its indexing function `Fin t → ℕ`. -/
instance instCoeFunStrictPosTuple (t : ℕ) : CoeFun (StrictPosTuple t) (fun _ ↦ Fin t → ℕ) where
  coe := StrictPosTuple.toFun

@[ext] theorem StrictPosTuple.ext {t : ℕ} {s₁ s₂ : StrictPosTuple t} (h : ∀ i, s₁ i = s₂ i) :
    s₁ = s₂ := by cases s₁; cases s₂; simpa using funext h

/-- Function coercion on `StrictPosTuple t` is injective. -/
theorem StrictPosTuple.coe_injective (t : ℕ) :
    Function.Injective (fun s : StrictPosTuple t ↦ (⇑s : Fin t → ℕ)) :=
  fun _ _ h ↦ StrictPosTuple.ext (congrFun h)

/-- Countability of `StrictPosTuple t`. -/
instance instCountableStrictPosTuple (t : ℕ) : Countable (StrictPosTuple t) :=
  (StrictPosTuple.coe_injective t).countable

/-- Decidable equality on `StrictPosTuple t`. -/
instance instDecidableEqStrictPosTuple (t : ℕ) : DecidableEq (StrictPosTuple t) :=
  fun s₁ s₂ ↦ decidable_of_iff (⇑s₁ = ⇑s₂) (StrictPosTuple.coe_injective t).eq_iff

/-- Every entry $s_i$ of a strictly increasing positive tuple satisfies $i + 1 \le s_i$. -/
theorem StrictPosTuple.add_one_le {t : ℕ} (s : StrictPosTuple t) (i : Fin t) :
    (i : ℕ) + 1 ≤ s i := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => simpa using s.one_le ⟨0, hk⟩
  | succ k ih =>
    have hk' : k < t := Nat.lt_of_succ_lt hk
    have hlt : s ⟨k, hk'⟩ < s ⟨k + 1, hk⟩ := s.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    have hle : k + 1 ≤ s ⟨k, hk'⟩ := ih hk'
    change k + 1 + 1 ≤ s ⟨k + 1, hk⟩
    omega

/-- The sum of entries of `s : StrictPosTuple t` is at least the triangular number $t(t + 1)/2$. -/
theorem StrictPosTuple.triangular_le_sum {t : ℕ} (s : StrictPosTuple t) :
    t * (t + 1) / 2 ≤ ∑ i : Fin t, s i := by
  have hsum : ∑ i : Fin t, ((i : ℕ) + 1) ≤ ∑ i : Fin t, s i :=
    Finset.sum_le_sum fun i _ ↦ s.add_one_le i
  have h2 : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n, (k + 1) = n * (n + 1) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ]; linarith
  have htri : t * (t + 1) / 2 = ∑ i : Fin t, ((i : ℕ) + 1) := by
    have h2t := h2 t
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k + 1)]; omega
  exact htri.trans_le hsum

/-- Each entry of `s : StrictPosTuple t` is bounded by the total weight $\sum_i s_i$. -/
theorem StrictPosTuple.apply_le_sum {t : ℕ} (s : StrictPosTuple t) (i : Fin t) :
    s i ≤ ∑ j : Fin t, s j :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The unique empty tuple in `StrictPosTuple 0`. -/
def StrictPosTuple.empty : StrictPosTuple 0 := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Explicit definition of `StrictPosTuple.empty`. -/
theorem StrictPosTuple.empty_def :
    StrictPosTuple.empty = ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩ := (rfl)

/-- Uniqueness of the empty `StrictPosTuple 0`. -/
instance instUniqueStrictPosTupleZero : Unique (StrictPosTuple 0) where
  default := StrictPosTuple.empty
  uniq _ := StrictPosTuple.ext fun i ↦ i.elim0

/-- Equivalence between `StrictPosTuple 1` and `{n : ℕ // 1 ≤ n}`. -/
def StrictPosTuple.equivOne : StrictPosTuple 1 ≃ {n : ℕ // 1 ≤ n} where
  toFun s := ⟨s 0, s.one_le 0⟩
  invFun n := ⟨fun _ ↦ n.1, fun i j hij ↦ absurd hij (by simp [Fin.eq_zero i, Fin.eq_zero j]),
    fun _ ↦ n.2⟩
  left_inv s := StrictPosTuple.ext fun i ↦ by rw [Fin.eq_zero i]
  right_inv _ := rfl

@[simp, grind =] theorem StrictPosTuple.equivOne_apply (s : StrictPosTuple 1) :
    (StrictPosTuple.equivOne s : ℕ) = s 0 := (rfl)

@[simp, grind =] theorem StrictPosTuple.equivOne_symm_apply (n : {n : ℕ // 1 ≤ n}) (i : Fin 1) :
    StrictPosTuple.equivOne.symm n i = n.1 := (rfl)

/-- Equivalence between `StrictPosTuple 2` and pairs `(m, n)` with `1 ≤ m` and `m < n`. -/
def StrictPosTuple.equivTwo : StrictPosTuple 2 ≃ {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 < p.2} where
  toFun s := ⟨(s 0, s 1), s.one_le 0, s.strictMono (by decide : (0 : Fin 2) < 1)⟩
  invFun p :=
    { toFun := ![p.1.1, p.1.2]
      strictMono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [p.2.2]
      one_le := fun i ↦ by
        fin_cases i
        exacts [p.2.1, le_of_lt (lt_of_le_of_lt p.2.1 p.2.2)] }
  left_inv s := StrictPosTuple.ext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl

@[simp, grind =] theorem StrictPosTuple.equivTwo_apply (s : StrictPosTuple 2) :
    (StrictPosTuple.equivTwo s : ℕ × ℕ) = (s 0, s 1) := (rfl)

@[simp] theorem StrictPosTuple.equivTwo_symm_apply_zero
    (p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 < p.2}) : StrictPosTuple.equivTwo.symm p 0 = p.1.1 := (rfl)

@[simp] theorem StrictPosTuple.equivTwo_symm_apply_one
    (p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 < p.2}) : StrictPosTuple.equivTwo.symm p 1 = p.1.2 := (rfl)

private lemma sub_one_injective_of_strictPosTuple {t : ℕ} (u : StrictPosTuple t) :
    Function.Injective (fun i : Fin t ↦ u i - 1) := fun i j hij ↦ by
  dsimp only at hij
  have hi := u.one_le i; have hj := u.one_le j
  exact u.strictMono.injective (by omega)

/-- Bijection between `StrictPosTuple t` and cardinality-$t$ finite subsets of $\mathbb{N}$ via the
index shift $n_i \mapsto n_i - 1$. -/
def StrictPosTuple.equivFinsetCard (t : ℕ) :
    StrictPosTuple t ≃ {s : Finset ℕ // s.card = t} where
  toFun u := ⟨Finset.univ.map ⟨fun i : Fin t ↦ u i - 1, sub_one_injective_of_strictPosTuple u⟩,
    by simp⟩
  invFun s :=
    { toFun := fun i ↦ s.1.orderEmbOfFin s.2 i + 1
      strictMono := fun i j hij ↦ Nat.add_lt_add_right ((s.1.orderEmbOfFin s.2).strictMono hij) 1
      one_le := fun _ ↦ Nat.le_add_left 1 _ }
  left_inv u := by
    let emb : Fin t ↪ ℕ := ⟨fun i : Fin t ↦ u i - 1, sub_one_injective_of_strictPosTuple u⟩
    let s : Finset ℕ := Finset.univ.map emb
    have hs : s.card = t := by simp [s]
    have huniq : (fun i : Fin t ↦ u i - 1) = ⇑(s.orderEmbOfFin hs) :=
      Finset.orderEmbOfFin_unique hs (fun i ↦ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        (fun i j hij ↦ by
          have hi := u.one_le i; have hj := u.one_le j; have hlt := u.strictMono hij; omega)
    ext i
    have hi : u i - 1 = s.orderEmbOfFin hs i := congrFun huniq i
    have h1 := u.one_le i
    change s.orderEmbOfFin hs i + 1 = u i
    omega
  right_inv s := by
    ext m
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Nat.add_sub_cancel]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem s.1 s.2 i, fun hm ↦ by
      have hm' : m ∈ (s.1 : Set ℕ) := Finset.mem_coe.mpr hm
      rwa [← Finset.range_orderEmbOfFin s.1 s.2] at hm'⟩

@[simp] theorem StrictPosTuple.mem_equivFinsetCard_iff {t : ℕ} (u : StrictPosTuple t) (m : ℕ) :
    m ∈ (StrictPosTuple.equivFinsetCard t u).1 ↔ ∃ i : Fin t, u i - 1 = m := by
  simp [StrictPosTuple.equivFinsetCard, Function.Embedding.coeFn_mk]

@[simp] theorem StrictPosTuple.equivFinsetCard_symm_apply {t : ℕ}
    (s : {s : Finset ℕ // s.card = t}) (i : Fin t) :
    (StrictPosTuple.equivFinsetCard t).symm s i = s.1.orderEmbOfFin s.2 i + 1 := (rfl)

/-- Product over the image finset `equivFinsetCard t u`. -/
theorem StrictPosTuple.prod_equivFinsetCard {M : Type*} [CommMonoid M] {t : ℕ}
    (u : StrictPosTuple t) (f : ℕ → M) :
    (∏ m ∈ (StrictPosTuple.equivFinsetCard t u).1, f m) = ∏ i : Fin t, f (u i - 1) := by
  change (∏ m ∈ Finset.univ.map ⟨fun i : Fin t ↦ u i - 1, _⟩, f m) = _
  rw [Finset.prod_map]
  rfl

/-- The finite set of strictly increasing positive $t$-tuples with all entries at most $n$. -/
def StrictPosTuple.boundedFinset (t n : ℕ) : Finset (StrictPosTuple t) :=
  ((Finset.range n).powersetCard t).attach.map
    ⟨fun (s : {x : Finset ℕ // x ∈ (Finset.range n).powersetCard t}) ↦
        (StrictPosTuple.equivFinsetCard t).symm ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (·.1)
        ((StrictPosTuple.equivFinsetCard t).symm.injective h))⟩

/-- A tuple `u : StrictPosTuple t` belongs to `boundedFinset t n` iff every entry is $\le n$. -/
@[simp, grind =] theorem StrictPosTuple.mem_boundedFinset {t n : ℕ} {u : StrictPosTuple t} :
    u ∈ StrictPosTuple.boundedFinset t n ↔ ∀ i, u i ≤ n := by
  simp only [StrictPosTuple.boundedFinset, Finset.mem_map, Finset.mem_attach, true_and,
    Subtype.exists]
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨s, hs, rfl⟩ i
    obtain ⟨hs_sub, hs_card⟩ := Finset.mem_powersetCard.mp hs
    have hmem := hs_sub (Finset.orderEmbOfFin_mem s hs_card i)
    rw [Finset.mem_range] at hmem
    change s.orderEmbOfFin hs_card i + 1 ≤ n
    omega
  · let s := (StrictPosTuple.equivFinsetCard t u).1
    refine ⟨s, Finset.mem_powersetCard.mpr ⟨fun m hm ↦ ?_, (StrictPosTuple.equivFinsetCard t u).2⟩,
      (StrictPosTuple.equivFinsetCard t).symm_apply_apply u⟩
    obtain ⟨i, rfl⟩ := (StrictPosTuple.mem_equivFinsetCard_iff u m).mp hm
    have h1 := u.one_le i; have h2 := hu i; rw [Finset.mem_range]; omega

/-- Cardinality of `StrictPosTuple.boundedFinset t n` equals $\binom{n}{t}$. -/
@[simp] theorem StrictPosTuple.card_boundedFinset (t n : ℕ) :
    (StrictPosTuple.boundedFinset t n).card = n.choose t := by
  simp [StrictPosTuple.boundedFinset]

@[simp] theorem StrictPosTuple.boundedFinset_zero (n : ℕ) :
    StrictPosTuple.boundedFinset 0 n = {StrictPosTuple.empty} := by
  ext u; simp [Subsingleton.elim u StrictPosTuple.empty]

private lemma constantCoeff_quadDenom (R : Type*) [CommRing R] (a : R) {m : ℕ} (hm : m ≠ 0) :
    PowerSeries.constantCoeff
      (1 + PowerSeries.C a * PowerSeries.X ^ m + PowerSeries.X ^ (2 * m)) = ((1 : Rˣ) : R) := by
  simp [PowerSeries.constantCoeff_X, zero_pow hm, zero_pow (mul_ne_zero two_ne_zero hm)]

/-- The formal power series $Q_m(a, X) = X^m (1 + a X^m + X^{2m})^{-1} \in R\llbracket X \rrbracket$
for $m \ge 1$, and $0$ for $m = 0$, defined over any commutative ring $R$. -/
def macMahonFactorSeries (R : Type*) [CommRing R] (a : R) (m : ℕ) : PowerSeries R :=
  if m = 0 then 0 else PowerSeries.X ^ m *
    PowerSeries.invOfUnit (1 + PowerSeries.C a * PowerSeries.X ^ m + PowerSeries.X ^ (2 * m)) 1

/-- Explicit definition of `macMahonFactorSeries`. -/
theorem macMahonFactorSeries_def (R : Type*) [CommRing R] (a : R) (m : ℕ) :
    macMahonFactorSeries R a m = if m = 0 then 0 else PowerSeries.X ^ m *
      PowerSeries.invOfUnit
        (1 + PowerSeries.C a * PowerSeries.X ^ m + PowerSeries.X ^ (2 * m)) 1 := (rfl)

@[simp, grind =] theorem macMahonFactorSeries_zero (R : Type*) [CommRing R] (a : R) :
    macMahonFactorSeries R a 0 = 0 := by simp [macMahonFactorSeries]

/-- Positive-index formula for `macMahonFactorSeries`. -/
theorem macMahonFactorSeries_of_pos (R : Type*) [CommRing R] (a : R) {m : ℕ} (hm : 1 ≤ m) :
    macMahonFactorSeries R a m = PowerSeries.X ^ m *
      PowerSeries.invOfUnit
        (1 + PowerSeries.C a * PowerSeries.X ^ m + PowerSeries.X ^ (2 * m)) 1 := by
  rw [macMahonFactorSeries, ite_eq_right (Nat.pos_iff_ne_zero.mp hm)]

/-- Defining formal identity $(1 + a X^m + X^{2m}) Q_m(a, X) = X^m$ in $R\llbracket X \rrbracket$
for $m \ge 1$. -/
theorem mul_macMahonFactorSeries (R : Type*) [CommRing R] (a : R) {m : ℕ} (hm : 1 ≤ m) :
    (1 + PowerSeries.C a * PowerSeries.X ^ m + PowerSeries.X ^ (2 * m)) *
      macMahonFactorSeries R a m = PowerSeries.X ^ m := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  rw [macMahonFactorSeries_of_pos R a hm, mul_left_comm,
    PowerSeries.mul_invOfUnit _ 1 (constantCoeff_quadDenom R a hm0), mul_one]

/-- Vanishing of coefficients of `macMahonFactorSeries R a m` below degree $m$. -/
theorem coeff_macMahonFactorSeries_of_lt (R : Type*) [CommRing R] (a : R) {m k : ℕ}
    (hk : k < m) : (macMahonFactorSeries R a m).coeff k = 0 := by
  rw [macMahonFactorSeries_of_pos R a (Nat.one_le_of_lt hk), PowerSeries.coeff_X_pow_mul',
    ite_eq_right (not_le_of_gt hk)]

/-- Leading coefficient `(macMahonFactorSeries R a m).coeff m = 1` for $m \ge 1$. -/
@[simp] theorem coeff_macMahonFactorSeries_self (R : Type*) [CommRing R] (a : R) {m : ℕ}
    (hm : 1 ≤ m) : (macMahonFactorSeries R a m).coeff m = 1 := by
  rw [macMahonFactorSeries_of_pos R a hm, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl,
    tsub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit,
    inv_one, Units.val_one]

/-- Ring-homomorphism functoriality of `macMahonFactorSeries`. -/
@[simp] theorem map_macMahonFactorSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : R) (m : ℕ) :
    PowerSeries.map f (macMahonFactorSeries R a m) = macMahonFactorSeries S (f a) m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  let P_S : PowerSeries S := 1 + PowerSeries.C (f a) * PowerSeries.X ^ m + PowerSeries.X ^ (2 * m)
  have hmap : PowerSeries.map f
      (1 + PowerSeries.C a * PowerSeries.X ^ m + PowerSeries.X ^ (2 * m)) = P_S := by simp [P_S]
  have hmul : P_S * PowerSeries.map f (macMahonFactorSeries R a m) =
      P_S * macMahonFactorSeries S (f a) m := by
    calc P_S * PowerSeries.map f (macMahonFactorSeries R a m)
        = PowerSeries.map f ((1 + PowerSeries.C a * PowerSeries.X ^ m + PowerSeries.X ^ (2 * m)) *
            macMahonFactorSeries R a m) := by rw [map_mul, hmap]
      _ = PowerSeries.X ^ m := by rw [mul_macMahonFactorSeries R a hm]; simp
      _ = P_S * macMahonFactorSeries S (f a) m := (mul_macMahonFactorSeries S (f a) hm).symm
  have hinv := congrArg (PowerSeries.invOfUnit P_S 1 * ·) hmul
  simpa only [← mul_assoc, PowerSeries.invOfUnit_mul P_S 1 (constantCoeff_quadDenom S (f a) hm0),
    one_mul] using hinv

private lemma coeff_prod_eq_zero_of_lt_sum {R ι : Type*} [CommRing R] (I : Finset ι)
    (g : ι → PowerSeries R) (d : ι → ℕ) (hg : ∀ i ∈ I, ∀ k < d i, (g i).coeff k = 0) {n : ℕ}
    (hn : n < ∑ i ∈ I, d i) : (∏ i ∈ I, g i).coeff n = 0 := by
  classical
  induction I using Finset.induction_on generalizing n with
  | empty => simp at hn
  | insert i I hi ih =>
    rw [Finset.sum_insert hi] at hn; rw [Finset.prod_insert hi, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hkl
    by_cases h1 : kl.1 < d i
    · rw [hg i (Finset.mem_insert_self i I) kl.1 h1, zero_mul]
    · rw [ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)) (by omega), mul_zero]

/-- Any tuple product $\prod_{i=1}^t Q_{s_i}(a, X)$ has zero degree-$n$ coefficient when
$n < \sum_{i=1}^t s_i$. -/
theorem coeff_prod_macMahonFactorSeries_of_lt_sum (R : Type*) [CommRing R] (a : R) {t : ℕ}
    (s : StrictPosTuple t) {n : ℕ} (hn : n < ∑ i : Fin t, s i) :
    (∏ i : Fin t, macMahonFactorSeries R a (s i)).coeff n = 0 :=
  coeff_prod_eq_zero_of_lt_sum Finset.univ (fun i ↦ macMahonFactorSeries R a (s i)) (fun i ↦ s i)
    (fun _ _ _ hk ↦ coeff_macMahonFactorSeries_of_lt R a hk) hn

/-- Tuples outside `StrictPosTuple.boundedFinset t n` contribute zero to degree $n$. -/
theorem coeff_prod_macMahonFactorSeries_of_notMem_boundedFinset (R : Type*) [CommRing R] (a : R)
    {t n : ℕ} {s : StrictPosTuple t} (hs : s ∉ StrictPosTuple.boundedFinset t n) :
    (∏ i : Fin t, macMahonFactorSeries R a (s i)).coeff n = 0 := by
  rw [StrictPosTuple.mem_boundedFinset] at hs; push Not at hs; obtain ⟨i, hi⟩ := hs
  exact coeff_prod_macMahonFactorSeries_of_lt_sum R a s (lt_of_lt_of_le hi (s.apply_le_sum i))

/-- The formal MacMahon-type power series $U_t(a, X) \in R\llbracket X \rrbracket$ over a
commutative ring $R$. -/
def macMahonPowerSeries (R : Type*) [CommRing R] (a : R) (t : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦
    ∑ s ∈ StrictPosTuple.boundedFinset t n,
      (∏ i : Fin t, macMahonFactorSeries R a (s i)).coeff n

/-- Explicit definition of `macMahonPowerSeries`. -/
theorem macMahonPowerSeries_def (R : Type*) [CommRing R] (a : R) (t : ℕ) :
    macMahonPowerSeries R a t = PowerSeries.mk fun n ↦
      ∑ s ∈ StrictPosTuple.boundedFinset t n,
        (∏ i : Fin t, macMahonFactorSeries R a (s i)).coeff n := (rfl)

/-- Degree-$n$ coefficient of `macMahonPowerSeries`. -/
@[simp, grind =] theorem coeff_macMahonPowerSeries (R : Type*) [CommRing R] (a : R) (t n : ℕ) :
    (macMahonPowerSeries R a t).coeff n =
      ∑ s ∈ StrictPosTuple.boundedFinset t n,
        (∏ i : Fin t, macMahonFactorSeries R a (s i)).coeff n := by
  simp [macMahonPowerSeries]

/-- Convention $U_0(a, X) = 1$ in $R\llbracket X \rrbracket$. -/
@[simp] theorem macMahonPowerSeries_zero (R : Type*) [CommRing R] (a : R) :
    macMahonPowerSeries R a 0 = 1 := by ext n; simp [coeff_macMahonPowerSeries]

/-- Explicit $t = 1$ coefficient formula $[X^n] U_1(a, X) = \sum_{m=1}^n [X^n] Q_m(a, X)$. -/
theorem coeff_macMahonPowerSeries_one (R : Type*) [CommRing R] (a : R) (n : ℕ) :
    (macMahonPowerSeries R a 1).coeff n =
      ∑ m ∈ Finset.Icc 1 n, (macMahonFactorSeries R a m).coeff n := by
  rw [coeff_macMahonPowerSeries]
  refine Finset.sum_bij (fun s _ ↦ s 0)
    (fun s hs ↦ Finset.mem_Icc.mpr ⟨s.one_le 0, (StrictPosTuple.mem_boundedFinset.mp hs) 0⟩)
    (fun _ _ _ _ h ↦ StrictPosTuple.ext fun i ↦ by rw [Fin.eq_zero i]; exact h)
    (fun m hm ↦ ⟨StrictPosTuple.equivOne.symm ⟨m, (Finset.mem_Icc.mp hm).1⟩,
      StrictPosTuple.mem_boundedFinset.mpr fun _ ↦ (Finset.mem_Icc.mp hm).2, rfl⟩)
    (fun _ _ ↦ by simp)

/-- Vanishing $[X^n] U_t(a, X) = 0$ below the minimal weight $t(t + 1)/2$. -/
theorem coeff_macMahonPowerSeries_of_lt_triangular (R : Type*) [CommRing R] (a : R) {t n : ℕ}
    (hn : n < t * (t + 1) / 2) : (macMahonPowerSeries R a t).coeff n = 0 := by
  rw [coeff_macMahonPowerSeries]
  exact Finset.sum_eq_zero fun s _ ↦
    coeff_prod_macMahonFactorSeries_of_lt_sum R a s (lt_of_lt_of_le hn s.triangular_le_sum)

/-- Ring-homomorphism functoriality of `macMahonPowerSeries`. -/
@[simp] theorem map_macMahonPowerSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : R) (t : ℕ) :
    PowerSeries.map f (macMahonPowerSeries R a t) = macMahonPowerSeries S (f a) t := by
  ext n
  rw [PowerSeries.coeff_map, coeff_macMahonPowerSeries, coeff_macMahonPowerSeries, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← PowerSeries.coeff_map, map_prod]; simp [map_macMahonFactorSeries]

/-- The integer coefficient $\mathrm{MO}(a, t; n) = [X^n] U_t(a, X)$ of the formal MacMahon-type
series. -/
def macMahonCoeff (a : ℤ) (t n : ℕ) : ℤ := (macMahonPowerSeries ℤ a t).coeff n

/-- Explicit definition of `macMahonCoeff`. -/
theorem macMahonCoeff_def (a : ℤ) (t n : ℕ) :
    macMahonCoeff a t n = (macMahonPowerSeries ℤ a t).coeff n := (rfl)

@[simp, grind =] theorem macMahonCoeff_zero_left (a : ℤ) (n : ℕ) :
    macMahonCoeff a 0 n = if n = 0 then 1 else 0 := by
  rw [macMahonCoeff, macMahonPowerSeries_zero, PowerSeries.coeff_one]

/-- Vanishing $\mathrm{MO}(a, t; n) = 0$ for $n < t(t + 1)/2$. -/
theorem macMahonCoeff_of_lt_triangular {a : ℤ} {t n : ℕ} (hn : n < t * (t + 1) / 2) :
    macMahonCoeff a t n = 0 :=
  coeff_macMahonPowerSeries_of_lt_triangular ℤ a hn

/-- Vanishing $\mathrm{MO}(a, t; n) = 0$ for $n < t$. -/
@[simp] theorem macMahonCoeff_of_lt {a : ℤ} {t n : ℕ} (hn : n < t) : macMahonCoeff a t n = 0 := by
  have hmul : 2 * t ≤ t * (t + 1) := by nlinarith
  exact macMahonCoeff_of_lt_triangular (lt_of_lt_of_le hn (by omega))

/-- Over any commutative ring $R$, the degree-$n$ coefficient of `macMahonPowerSeries R (a : R) t`
is the cast of `macMahonCoeff a t n`. -/
theorem coeff_macMahonPowerSeries_intCast (R : Type*) [CommRing R] (a : ℤ) (t n : ℕ) :
    (macMahonPowerSeries R (a : R) t).coeff n = (macMahonCoeff a t n : R) := by
  have ha : (Int.castRingHom R) a = (a : R) := by simp
  rw [← ha, ← map_macMahonPowerSeries (Int.castRingHom R) a t, PowerSeries.coeff_map,
    ← macMahonCoeff_def]
  simp

end FormalPowerSeries

section AnalyticSeries

/-- The analytic rational factor $Q_m(a, q) = q^m / (1 + a q^m + q^{2m})$ for $a, q \in \mathbb{C}$
and $m \in \mathbb{N}$. -/
def macMahonTerm (a q : ℂ) (m : ℕ) : ℂ := q ^ m / (1 + a * q ^ m + q ^ (2 * m))

/-- Explicit definition of `macMahonTerm`. -/
theorem macMahonTerm_def (a q : ℂ) (m : ℕ) :
    macMahonTerm a q m = q ^ m / (1 + a * q ^ m + q ^ (2 * m)) := (rfl)

@[simp] theorem macMahonTerm_zero_q (a : ℂ) {m : ℕ} (hm : 1 ≤ m) : macMahonTerm a 0 m = 0 := by
  simp [macMahonTerm, zero_pow (Nat.pos_iff_ne_zero.mp hm)]

/-- The analytic MacMahon-type multisum
$U_t(a, q) = \sum_{1 \le n_1 < \dots < n_t} \prod_{i=1}^t Q_{n_i}(a, q)$. -/
def macMahonSeries (a : ℂ) (t : ℕ) (q : ℂ) : ℂ :=
  ∑' s : StrictPosTuple t, ∏ i : Fin t, macMahonTerm a q (s i)

/-- Explicit definition of `macMahonSeries`. -/
theorem macMahonSeries_def (a : ℂ) (t : ℕ) (q : ℂ) :
    macMahonSeries a t q = ∑' s : StrictPosTuple t, ∏ i : Fin t, macMahonTerm a q (s i) := (rfl)

@[simp, grind =] theorem macMahonSeries_zero (a q : ℂ) : macMahonSeries a 0 q = 1 := by
  rw [macMahonSeries, tsum_fintype]; simp

/-- Explicit $t = 1$ series representation $U_1(a, q) = \sum_{m=0}^\infty Q_{m+1}(a, q)$. -/
theorem macMahonSeries_one (a q : ℂ) :
    macMahonSeries a 1 q = ∑' m : ℕ, macMahonTerm a q (m + 1) := by
  let e : StrictPosTuple 1 ≃ ℕ := StrictPosTuple.equivOne.trans
    { toFun := fun n ↦ n.1 - 1, invFun := fun m ↦ ⟨m + 1, Nat.le_add_left 1 m⟩
      left_inv := fun n ↦ Subtype.ext (Nat.sub_add_cancel n.2)
      right_inv := fun m ↦ Nat.add_sub_cancel m 1 }
  rw [macMahonSeries, ← e.symm.tsum_eq]; exact tsum_congr fun m ↦ by simp [e]

/-- Absolute summability $\sum_{m=0}^\infty \|Q_{m+1}(a, q)\| < \infty$ on the open unit disk
$\|q\| < 1$ for every $a \in \mathbb{C}$. -/
theorem summable_norm_macMahonTerm (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun m : ℕ ↦ ‖macMahonTerm a q (m + 1)‖) := by
  have hpow : Filter.Tendsto (fun m : ℕ ↦ q ^ (m + 1)) Filter.atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (Filter.tendsto_add_atTop_nat 1)
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hpow2 : Filter.Tendsto (fun m : ℕ ↦ q ^ (2 * (m + 1))) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_mul] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq2).comp (Filter.tendsto_add_atTop_nat 1)
  have hden : Filter.Tendsto (fun m : ℕ ↦ ‖1 + a * q ^ (m + 1) + q ^ (2 * (m + 1))‖)
      Filter.atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℂ))).add (hpow.const_mul a)).add hpow2).norm
  have hev : ∀ᶠ m : ℕ in Filter.cofinite,
      (1 / 2 : ℝ) < ‖1 + a * q ^ (m + 1) + q ^ (2 * (m + 1))‖ :=
    Nat.cofinite_eq_atTop ▸ hden.eventually (Ioi_mem_nhds (by norm_num))
  have hgeom : Summable (fun m : ℕ ↦ 2 * ‖q‖ ^ (m + 1)) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq)).mul_left 2
  refine Summable.of_norm_bounded_eventually hgeom ?_
  filter_upwards [hev] with m hm
  rw [Real.norm_of_nonneg (norm_nonneg _), macMahonTerm, norm_div, norm_pow,
    div_le_iff₀ (lt_trans (by norm_num) hm)]
  nlinarith [pow_nonneg (norm_nonneg q) (m + 1)]

/-- Summability of `macMahonTerm a q (m + 1)` on $\|q\| < 1$. -/
theorem summable_macMahonTerm (a : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun m : ℕ ↦ macMahonTerm a q (m + 1)) :=
  (summable_norm_macMahonTerm a hq).of_norm

private lemma summable_pi_prod_nonneg {g : ℕ → ℝ} (hg0 : ∀ m, 0 ≤ g m) (hg : Summable g) :
    ∀ t : ℕ, Summable (fun v : Fin t → ℕ ↦ ∏ i : Fin t, g (v i)) ∧
      (∑' v : Fin t → ℕ, ∏ i : Fin t, g (v i)) = (∑' m : ℕ, g m) ^ t
  | 0 => ⟨Summable.of_finite, by rw [tsum_fintype]; simp⟩
  | t + 1 => by
    obtain ⟨ih_sum, ih_eq⟩ := summable_pi_prod_nonneg hg0 hg t
    let e : (ℕ × (Fin t → ℕ)) ≃ (Fin (t + 1) → ℕ) := Fin.consEquiv (fun _ : Fin (t + 1) ↦ ℕ)
    have hprod_sum : Summable (fun p : ℕ × (Fin t → ℕ) ↦ g p.1 * ∏ i : Fin t, g (p.2 i)) :=
      Summable.mul_of_nonneg hg ih_sum hg0 (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hg0 _)
    have hcomp : ∀ p : ℕ × (Fin t → ℕ),
        (∏ i : Fin (t + 1), g (e p i)) = g p.1 * ∏ i : Fin t, g (p.2 i) :=
      fun ⟨m, v⟩ ↦ by simp [e, Fin.prod_univ_succ]
    refine ⟨e.summable_iff.mp (hprod_sum.congr fun p ↦ (hcomp p).symm), ?_⟩
    rw [← e.tsum_eq, tsum_congr hcomp, hprod_sum.tsum_prod]
    simp_rw [tsum_mul_left, tsum_mul_right, ih_eq, pow_succ']

/-- Elementary-symmetric summability: if $\sum_{m=0}^\infty \|f(m+1)\| < \infty$, then
$s \mapsto \prod_{i=1}^t \|f(s_i)\|$ is summable over `StrictPosTuple t`. -/
theorem summable_prod_norm_strictPosTuple {f : ℕ → ℂ}
    (hf : Summable (fun m : ℕ ↦ ‖f (m + 1)‖)) (t : ℕ) :
    Summable (fun s : StrictPosTuple t ↦ ∏ i : Fin t, ‖f (s i)‖) := by
  have hfin := summable_finsetProd_of_summable_nonneg (fun _ ↦ norm_nonneg _) hf
  have hinj : Function.Injective (fun u : StrictPosTuple t ↦
      (StrictPosTuple.equivFinsetCard t u).1) :=
    Subtype.val_injective.comp (StrictPosTuple.equivFinsetCard t).injective
  refine (hfin.comp_injective hinj).congr fun u ↦ ?_
  dsimp only [Function.comp_apply]
  rw [StrictPosTuple.prod_equivFinsetCard]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [Nat.sub_add_cancel (u.one_le i)]

private lemma permProdStrictPosTuple_injective (t : ℕ) :
    Function.Injective
      (fun p : Equiv.Perm (Fin t) × StrictPosTuple t ↦ fun i : Fin t ↦ p.2 (p.1 i) - 1) := by
  rintro ⟨σ₁, s₁⟩ ⟨σ₂, s₂⟩ h
  have heq : ∀ i : Fin t, s₁ (σ₁ i) = s₂ (σ₂ i) := fun i ↦ by
    have hi : s₁ (σ₁ i) - 1 = s₂ (σ₂ i) - 1 := congrFun h i
    have h1 := s₁.one_le (σ₁ i); have h2 := s₂.one_le (σ₂ i); omega
  have hfin : StrictPosTuple.equivFinsetCard t s₁ = StrictPosTuple.equivFinsetCard t s₂ := by
    apply Subtype.ext; ext m; simp only [StrictPosTuple.mem_equivFinsetCard_iff]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨σ₂ (σ₁.symm j), ?_⟩, fun ⟨j, hj⟩ ↦ ⟨σ₁ (σ₂.symm j), ?_⟩⟩
    · have h1 := heq (σ₁.symm j); rw [σ₁.apply_symm_apply] at h1; rwa [← h1]
    · have h1 := heq (σ₂.symm j); rw [σ₂.apply_symm_apply] at h1; rwa [h1]
  have hs_eq : s₁ = s₂ := (StrictPosTuple.equivFinsetCard t).injective hfin
  subst hs_eq
  exact Prod.ext (Equiv.ext fun i ↦ s₁.strictMono.injective (heq i)) rfl

/-- Elementary-symmetric factorial bound
$\sum_{s \in \mathrm{StrictPosTuple}\,t} \prod_{i=1}^t \|f(s_i)\| \le
  \bigl(\sum_{m=0}^\infty \|f(m + 1)\|\bigr)^t / t!$. -/
theorem tsum_prod_norm_strictPosTuple_le {f : ℕ → ℂ}
    (hf : Summable (fun m : ℕ ↦ ‖f (m + 1)‖)) (t : ℕ) :
    (∑' s : StrictPosTuple t, ∏ i : Fin t, ‖f (s i)‖) ≤
      (∑' m : ℕ, ‖f (m + 1)‖) ^ t / t.factorial := by
  obtain ⟨hpi_sum, hpi_eq⟩ := summable_pi_prod_nonneg (fun _ ↦ norm_nonneg _) hf t
  let φ := fun p : Equiv.Perm (Fin t) × StrictPosTuple t ↦ fun i : Fin t ↦ p.2 (p.1 i) - 1
  have hle := tsum_comp_le_tsum_of_inj hpi_sum
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (permProdStrictPosTuple_injective t)
  have hpull : ∀ p : Equiv.Perm (Fin t) × StrictPosTuple t,
      (∏ i : Fin t, ‖f (φ p i + 1)‖) = (1 : ℝ) * ∏ i : Fin t, ‖f (p.2 i)‖ := fun ⟨σ, s⟩ ↦ by
    simp only [φ, one_mul]
    have h1 : ∀ i, (s (σ i) - 1) + 1 = s (σ i) := fun i ↦ Nat.sub_add_cancel (s.one_le (σ i))
    simp_rw [h1]; exact Equiv.prod_comp σ (fun j ↦ ‖f (s j)‖)
  dsimp only [Function.comp_def] at hle
  rw [tsum_congr hpull, hpi_eq] at hle
  have hs_sum := summable_prod_norm_strictPosTuple hf t
  have hpmul : Summable (fun p : Equiv.Perm (Fin t) × StrictPosTuple t ↦
      (1 : ℝ) * ∏ i : Fin t, ‖f (p.2 i)‖) :=
    Summable.mul_of_nonneg Summable.of_finite hs_sum (fun _ ↦ zero_le_one)
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  rw [hpmul.tsum_prod] at hle
  simp_rw [one_mul] at hle
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at hle
  exact (le_div_iff₀' (Nat.cast_pos.mpr t.factorial_pos)).mpr hle

/-- Complex summability of $s \mapsto \prod_{i=1}^t f(s_i)$ over `StrictPosTuple t`. -/
theorem summable_prod_strictPosTuple {f : ℕ → ℂ}
    (hf : Summable (fun m : ℕ ↦ ‖f (m + 1)‖)) (t : ℕ) :
    Summable (fun s : StrictPosTuple t ↦ ∏ i : Fin t, f (s i)) :=
  (summable_prod_norm_strictPosTuple hf t).of_norm_bounded fun _ ↦ by rw [norm_prod]

/-- Absolute summability of the defining series of `macMahonSeries a t q` on $\|q\| < 1$. -/
theorem summable_norm_prod_macMahonTerm (a : ℂ) (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun s : StrictPosTuple t ↦ ‖∏ i : Fin t, macMahonTerm a q (s i)‖) := by
  simp_rw [norm_prod]; exact summable_prod_norm_strictPosTuple (summable_norm_macMahonTerm a hq) t

/-- Summability of the defining series of `macMahonSeries a t q` on $\|q\| < 1$. -/
theorem summable_prod_macMahonTerm (a : ℂ) (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun s : StrictPosTuple t ↦ ∏ i : Fin t, macMahonTerm a q (s i)) :=
  (summable_norm_prod_macMahonTerm a t hq).of_norm

/-- Multipliability of the infinite generating product $\prod_{m \ge 1} (1 + x Q_m(a, q))$ for all
$a, x, q \in \mathbb{C}$ with $\|q\| < 1$. -/
theorem multipliable_one_add_mul_macMahonTerm (a x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun m : ℕ ↦ 1 + x * macMahonTerm a q (m + 1)) := by
  refine multipliable_one_add_of_summable ?_
  simp_rw [norm_mul]; exact (summable_norm_macMahonTerm a hq).mul_left ‖x‖

/-- Generating-function identity
$\sum_{t=0}^\infty U_t(a, q) x^t = \prod_{m=0}^\infty (1 + x Q_{m+1}(a, q))$ for all
$a, x, q \in \mathbb{C}$ with $\|q\| < 1$. -/
theorem hasSum_macMahonSeries_mul_pow (a x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun t : ℕ ↦ macMahonSeries a t q * x ^ t)
      (∏' m : ℕ, (1 + x * macMahonTerm a q (m + 1))) := by
  let g : ℕ → ℂ := fun m ↦ x * macMahonTerm a q (m + 1)
  have hg_norm : Summable (fun m : ℕ ↦ ‖g m‖) := by
    simp_rw [g, norm_mul]; exact (summable_norm_macMahonTerm a hq).mul_left ‖x‖
  have hfin_sum : Summable (fun s : Finset ℕ ↦ ∏ m ∈ s, g m) :=
    summable_finsetProd_of_summable_norm hg_norm
  rw [tprod_one_add hfin_sum]
  refine (hfin_sum.hasSum.tsum_fiberwise (fun s : Finset ℕ ↦ s.card)).congr_fun fun t ↦ ?_
  let e' : StrictPosTuple t ≃ ((fun s : Finset ℕ ↦ s.card) ⁻¹' {t}) :=
    (StrictPosTuple.equivFinsetCard t).trans (Equiv.subtypeEquivRight fun _ ↦ by simp)
  rw [← e'.tsum_eq (fun s ↦ ∏ m ∈ s.1, g m), macMahonSeries, ← tsum_mul_right]
  refine tsum_congr fun u ↦ ?_
  have he : (e' u).1 = (StrictPosTuple.equivFinsetCard t u).1 := rfl
  dsimp only [g]
  rw [he, StrictPosTuple.prod_equivFinsetCard, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_comm (x ^ t)]
  exact congrArg (· * x ^ t)
    (Finset.prod_congr rfl fun i _ ↦ by rw [Nat.sub_add_cancel (u.one_le i)])

/-- Summability of $t \mapsto U_t(a, q) x^t$ for all $a, x \in \mathbb{C}$ and $\|q\| < 1$. -/
theorem summable_macMahonSeries_mul_pow (a x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun t : ℕ ↦ macMahonSeries a t q * x ^ t) :=
  (hasSum_macMahonSeries_mul_pow a x hq).summable

private def gapGeomSeries (α : ℂ) (m : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ if m ∣ k then α ^ (k / m) else 0

private lemma one_sub_mul_gapGeomSeries (α : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    (1 - PowerSeries.C α * PowerSeries.X ^ m) * gapGeomSeries α m = 1 := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  ext k
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_one]
  simp only [gapGeomSeries, PowerSeries.coeff_mk]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [Nat.not_le_of_gt hm]
  · rw [ite_eq_right hk0]
    by_cases hmk : m ≤ k
    · rw [ite_eq_left hmk]
      obtain ⟨r, rfl⟩ : ∃ r, k = m + r := ⟨k - m, (Nat.add_sub_cancel' hmk).symm⟩
      rw [Nat.add_sub_cancel_left]
      by_cases hdvd : m ∣ r
      · rw [ite_eq_left (dvd_add dvd_rfl hdvd), ite_eq_left hdvd,
          Nat.add_div_left r (Nat.pos_of_ne_zero hm0), pow_succ']
        ring
      · have hdvd' : ¬ m ∣ m + r := fun h ↦ hdvd ((Nat.dvd_add_right dvd_rfl).mp h)
        rw [ite_eq_right hdvd', ite_eq_right hdvd, mul_zero, sub_zero]
    · rw [ite_eq_right hmk, mul_zero, sub_zero, ite_eq_right]
      exact fun hdvd ↦ hmk (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd)

private lemma macMahonFactorSeries_eq_mul_gapGeomSeries {a : ℝ} {α β : ℂ}
    (hsum : α + β = -(a : ℂ)) (hprod : α * β = 1) {m : ℕ} (hm : 1 ≤ m) :
    macMahonFactorSeries ℂ (a : ℂ) m =
      PowerSeries.X ^ m * gapGeomSeries α m * gapGeomSeries β m := by
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  let P_den : PowerSeries ℂ :=
    1 + PowerSeries.C (a : ℂ) * PowerSeries.X ^ m + PowerSeries.X ^ (2 * m)
  have hfac : P_den = (1 - PowerSeries.C α * PowerSeries.X ^ m) *
      (1 - PowerSeries.C β * PowerSeries.X ^ m) := by
    have hP : P_den = 1 - PowerSeries.C (α + β) * PowerSeries.X ^ m +
        PowerSeries.C (α * β) * PowerSeries.X ^ (2 * m) := by simp [P_den, hsum, hprod]
    rw [hP, map_add, map_mul]; ring
  have hmul : P_den * (PowerSeries.X ^ m * gapGeomSeries α m * gapGeomSeries β m) =
      P_den * macMahonFactorSeries ℂ (a : ℂ) m := by
    calc P_den * (PowerSeries.X ^ m * gapGeomSeries α m * gapGeomSeries β m)
        = PowerSeries.X ^ m * ((1 - PowerSeries.C α * PowerSeries.X ^ m) * gapGeomSeries α m) *
            ((1 - PowerSeries.C β * PowerSeries.X ^ m) * gapGeomSeries β m) := by rw [hfac]; ring
      _ = PowerSeries.X ^ m := by
          rw [one_sub_mul_gapGeomSeries α hm, one_sub_mul_gapGeomSeries β hm, mul_one, mul_one]
      _ = P_den * macMahonFactorSeries ℂ (a : ℂ) m := (mul_macMahonFactorSeries ℂ (a : ℂ) hm).symm
  have hinv := congrArg (PowerSeries.invOfUnit P_den 1 * ·) hmul
  have hunit := constantCoeff_quadDenom ℂ (a : ℂ) hm0
  simpa only [← mul_assoc, PowerSeries.invOfUnit_mul P_den 1 hunit, one_mul] using hinv.symm

private lemma hasSum_gapGeomSeries {α q : ℂ} (hα : ‖α‖ = 1) (hq : ‖q‖ < 1) {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun k : ℕ ↦ ‖(gapGeomSeries α m).coeff k * q ^ k‖) ∧
      HasSum (fun k : ℕ ↦ (gapGeomSeries α m).coeff k * q ^ k) ((1 - α * q ^ m)⁻¹) ∧
      (∑' k : ℕ, ‖(gapGeomSeries α m).coeff k * q ^ k‖) = (1 - ‖q‖ ^ m)⁻¹ := by
  have hm_pos : 0 < m := hm
  let emb : ℕ → ℕ := fun j ↦ j * m
  have hemb_inj : Function.Injective emb := fun i j h ↦ Nat.mul_right_cancel hm_pos h
  have hsupp : ∀ k ∉ Set.range emb, (gapGeomSeries α m).coeff k * q ^ k = 0 := fun k hk ↦ by
    have hndvd : ¬ m ∣ k := fun ⟨j, hj⟩ ↦ hk ⟨j, hj ▸ mul_comm j m⟩
    simp [gapGeomSeries, hndvd]
  have hsupp_norm : ∀ k ∉ Set.range emb, ‖(gapGeomSeries α m).coeff k * q ^ k‖ = 0 :=
    fun k hk ↦ by rw [hsupp k hk, norm_zero]
  have hcomp : ∀ j : ℕ, (gapGeomSeries α m).coeff (emb j) * q ^ (emb j) = (α * q ^ m) ^ j :=
    fun j ↦ by
      dsimp only [emb, gapGeomSeries]
      rw [PowerSeries.coeff_mk, ite_eq_left ⟨j, mul_comm j m⟩, Nat.mul_div_cancel j hm_pos,
        mul_pow, mul_comm j m, pow_mul]
  have hcomp_norm : ∀ j : ℕ, ‖(gapGeomSeries α m).coeff (emb j) * q ^ (emb j)‖ = (‖q‖ ^ m) ^ j :=
    fun j ↦ by simpa [norm_pow, norm_mul, hα] using congrArg norm (hcomp j)
  have hqm : ‖q‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg q) hq hm_pos.ne'
  have haqm : ‖α * q ^ m‖ < 1 := by simpa [norm_mul, hα, norm_pow] using hqm
  have h1 : HasSum (fun k : ℕ ↦ (gapGeomSeries α m).coeff k * q ^ k) ((1 - α * q ^ m)⁻¹) := by
    rw [← hemb_inj.hasSum_iff hsupp]
    exact (hasSum_geometric_of_norm_lt_one haqm).congr_fun fun j ↦ hcomp j
  have h2 : HasSum (fun k : ℕ ↦ ‖(gapGeomSeries α m).coeff k * q ^ k‖) ((1 - ‖q‖ ^ m)⁻¹) := by
    rw [← hemb_inj.hasSum_iff hsupp_norm]
    exact (hasSum_geometric_of_lt_one (pow_nonneg (norm_nonneg q) m) hqm).congr_fun fun j ↦
      hcomp_norm j
  exact ⟨h2.summable, h1, h2.tsum_eq⟩

private lemma powerSeries_mul_eval_hasSum {P Q : PowerSeries ℂ} {q p r : ℂ}
    (hP_norm : Summable (fun k : ℕ ↦ ‖P.coeff k * q ^ k‖))
    (hP : HasSum (fun k : ℕ ↦ P.coeff k * q ^ k) p)
    (hQ_norm : Summable (fun k : ℕ ↦ ‖Q.coeff k * q ^ k‖))
    (hQ : HasSum (fun k : ℕ ↦ Q.coeff k * q ^ k) r) :
    Summable (fun n : ℕ ↦ ‖(P * Q).coeff n * q ^ n‖) ∧
      HasSum (fun n : ℕ ↦ (P * Q).coeff n * q ^ n) (p * r) ∧
      (∑' n : ℕ, ‖(P * Q).coeff n * q ^ n‖) ≤
        (∑' k : ℕ, ‖P.coeff k * q ^ k‖) * (∑' k : ℕ, ‖Q.coeff k * q ^ k‖) := by
  have hterm (n : ℕ) : (P * Q).coeff n * q ^ n =
      ∑ kl ∈ Finset.antidiagonal n, (P.coeff kl.1 * q ^ kl.1) * (Q.coeff kl.2 * q ^ kl.2) := by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun kl hkl ↦ by rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
  simp_rw [hterm]
  have hsum_norm := summable_norm_sum_mul_antidiagonal_of_summable_norm hP_norm hQ_norm
  have htsum_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP_norm hQ_norm
  rw [hP.tsum_eq, hQ.tsum_eq] at htsum_eq
  have hP_nn : Summable (fun k : ℕ ↦ ‖‖P.coeff k * q ^ k‖‖) := by simpa using hP_norm
  have hQ_nn : Summable (fun k : ℕ ↦ ‖‖Q.coeff k * q ^ k‖‖) := by simpa using hQ_norm
  have hreal_sum := summable_norm_sum_mul_antidiagonal_of_summable_norm hP_nn hQ_nn
  have hreal_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP_nn hQ_nn
  refine ⟨hsum_norm, htsum_eq ▸ hsum_norm.of_norm.hasSum, hreal_eq ▸ ?_⟩
  refine Summable.tsum_le_tsum (fun n ↦ ?_) hsum_norm hreal_sum.of_norm
  exact (norm_sum_le _ _).trans_eq (by simp_rw [norm_mul])

/-- For $|a| \le 2$, $\|q\| < 1$, and $m \ge 1$, the formal series `macMahonFactorSeries ℂ a m`
converges absolutely at $q$ to `macMahonTerm a q m` with norm series bounded by
$\|q\|^m / (1 - \|q\|^m)^2$. -/
theorem hasSum_coeff_macMahonFactorSeries {a : ℝ} (ha : |a| ≤ 2) {q : ℂ} (hq : ‖q‖ < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun k : ℕ ↦ ‖(macMahonFactorSeries ℂ (a : ℂ) m).coeff k * q ^ k‖) ∧
      HasSum (fun k : ℕ ↦ (macMahonFactorSeries ℂ (a : ℂ) m).coeff k * q ^ k)
        (macMahonTerm (a : ℂ) q m) ∧
      (∑' k : ℕ, ‖(macMahonFactorSeries ℂ (a : ℂ) m).coeff k * q ^ k‖) ≤
        ‖q‖ ^ m / (1 - ‖q‖ ^ m) ^ 2 := by
  obtain ⟨α, β, hα, hβ, hsum, hprod⟩ := exists_unit_roots_of_abs_le_two ha
  rw [macMahonFactorSeries_eq_mul_gapGeomSeries hsum hprod hm]
  have hX_sum : HasSum (fun k : ℕ ↦ ((PowerSeries.X ^ m : PowerSeries ℂ).coeff k) * q ^ k)
      (q ^ m) := by
    have h1 := hasSum_single m (f := fun k : ℕ ↦
      ((PowerSeries.X ^ m : PowerSeries ℂ).coeff k) * q ^ k) fun k hk ↦ by
      simp [PowerSeries.coeff_X_pow, hk]
    simpa [PowerSeries.coeff_X_pow] using h1
  have hX_norm_sum : HasSum (fun k : ℕ ↦ ‖((PowerSeries.X ^ m : PowerSeries ℂ).coeff k) * q ^ k‖)
      (‖q‖ ^ m) := by
    have h1 := hasSum_single m (f := fun k : ℕ ↦
      ‖((PowerSeries.X ^ m : PowerSeries ℂ).coeff k) * q ^ k‖) fun k hk ↦ by
      simp [PowerSeries.coeff_X_pow, hk]
    simpa [PowerSeries.coeff_X_pow] using h1
  obtain ⟨hα_s, hα_hs, hα_eq⟩ := hasSum_gapGeomSeries hα hq hm
  obtain ⟨hβ_s, hβ_hs, hβ_eq⟩ := hasSum_gapGeomSeries hβ hq hm
  obtain ⟨h1_s, h1_hs, h1_le⟩ :=
    powerSeries_mul_eval_hasSum hX_norm_sum.summable hX_sum hα_s hα_hs
  obtain ⟨h2_s, h2_hs, h2_le⟩ := powerSeries_mul_eval_hasSum h1_s h1_hs hβ_s hβ_hs
  have hval : q ^ m * (1 - α * q ^ m)⁻¹ * (1 - β * q ^ m)⁻¹ = macMahonTerm (a : ℂ) q m := by
    have hfac : 1 + (a : ℂ) * q ^ m + q ^ (2 * m) = (1 - α * q ^ m) * (1 - β * q ^ m) := by
      calc 1 + (a : ℂ) * q ^ m + q ^ (2 * m)
          = 1 - (α + β) * q ^ m + (α * β) * (q ^ m) ^ 2 := by
            rw [hsum, hprod, mul_comm 2 m, pow_mul]; ring
        _ = (1 - α * q ^ m) * (1 - β * q ^ m) := by ring
    rw [macMahonTerm, hfac, div_eq_mul_inv, mul_inv, ← mul_assoc]
  refine ⟨h2_s, hval ▸ h2_hs, h2_le.trans ?_⟩
  rw [hβ_eq, sq, div_eq_mul_inv, mul_inv, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_
    (inv_nonneg.mpr (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg q) hq.le)))
  rw [hX_norm_sum.tsum_eq, hα_eq] at h1_le
  exact h1_le

private lemma prod_macMahonFactorSeries_eval_hasSum {a : ℝ} (ha : |a| ≤ 2) {q : ℂ} (hq : ‖q‖ < 1)
    {t : ℕ} (s : StrictPosTuple t) :
    Summable (fun n : ℕ ↦ ‖(∏ i : Fin t, macMahonFactorSeries ℂ (a : ℂ) (s i)).coeff n * q ^ n‖) ∧
      HasSum (fun n : ℕ ↦ (∏ i : Fin t, macMahonFactorSeries ℂ (a : ℂ) (s i)).coeff n * q ^ n)
        (∏ i : Fin t, macMahonTerm (a : ℂ) q (s i)) ∧
      (∑' n : ℕ, ‖(∏ i : Fin t, macMahonFactorSeries ℂ (a : ℂ) (s i)).coeff n * q ^ n‖) ≤
        ∏ i : Fin t, ‖macMahonTerm (-2 : ℂ) (‖q‖ : ℂ) (s i)‖ := by
  have hterm_major (m : ℕ) (hm : 1 ≤ m) :
      ‖q‖ ^ m / (1 - ‖q‖ ^ m) ^ 2 = ‖macMahonTerm (-2 : ℂ) (‖q‖ : ℂ) m‖ := by
    have hsub : 1 + (-2 : ℂ) * (‖q‖ : ℂ) ^ m + (‖q‖ : ℂ) ^ (2 * m) =
        (((1 - ‖q‖ ^ m) ^ 2 : ℝ) : ℂ) := by push_cast; rw [mul_comm 2 m, pow_mul]; ring
    rw [macMahonTerm, hsub, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg q), Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  suffices ∀ I : Finset (Fin t),
      Summable (fun n : ℕ ↦
        ‖(∏ i ∈ I, macMahonFactorSeries ℂ (a : ℂ) (s i)).coeff n * q ^ n‖) ∧
      HasSum (fun n : ℕ ↦ (∏ i ∈ I, macMahonFactorSeries ℂ (a : ℂ) (s i)).coeff n * q ^ n)
        (∏ i ∈ I, macMahonTerm (a : ℂ) q (s i)) ∧
      (∑' n : ℕ, ‖(∏ i ∈ I, macMahonFactorSeries ℂ (a : ℂ) (s i)).coeff n * q ^ n‖) ≤
        ∏ i ∈ I, ‖macMahonTerm (-2 : ℂ) (‖q‖ : ℂ) (s i)‖ from this Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have h1 : HasSum (fun n : ℕ ↦ ((1 : PowerSeries ℂ).coeff n) * q ^ n) 1 := by
      simpa using hasSum_single 0 (f := fun n : ℕ ↦ ((1 : PowerSeries ℂ).coeff n) * q ^ n)
        fun n hn ↦ by simp [PowerSeries.coeff_one, hn]
    have h1_norm : HasSum (fun n : ℕ ↦ ‖((1 : PowerSeries ℂ).coeff n) * q ^ n‖) 1 := by
      simpa using hasSum_single 0 (f := fun n : ℕ ↦ ‖((1 : PowerSeries ℂ).coeff n) * q ^ n‖)
        fun n hn ↦ by simp [PowerSeries.coeff_one, hn]
    exact ⟨h1_norm.summable, h1, h1_norm.tsum_eq.le⟩
  | insert i I hi ih =>
    obtain ⟨hi_s, hi_hs, hi_le⟩ := hasSum_coeff_macMahonFactorSeries ha hq (s.one_le i)
    obtain ⟨ih_s, ih_hs, ih_le⟩ := ih
    obtain ⟨hm_s, hm_hs, hm_le⟩ := powerSeries_mul_eval_hasSum hi_s hi_hs ih_s ih_hs
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    refine ⟨hm_s, hm_hs, hm_le.trans ?_⟩
    rw [hterm_major (s i) (s.one_le i)] at hi_le
    exact mul_le_mul hi_le ih_le (tsum_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _)

/-- Analytic-to-formal power-series bridge for $|a| \le 2$: on the open unit disk $\|q\| < 1$,
`macMahonPowerSeries ℂ (a : ℂ) t` converges to `macMahonSeries (a : ℂ) t q`. -/
theorem hasSum_macMahonPowerSeries_of_abs_le_two {a : ℝ} (ha : |a| ≤ 2) (t : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (macMahonPowerSeries ℂ (a : ℂ) t).coeff n * q ^ n)
      (macMahonSeries (a : ℂ) t q) := by
  let F : StrictPosTuple t → ℕ → ℂ := fun s n ↦
    (∏ i : Fin t, macMahonFactorSeries ℂ (a : ℂ) (s i)).coeff n * q ^ n
  have hF_row (s : StrictPosTuple t) := prod_macMahonFactorSeries_eval_hasSum ha hq s
  have hq_lt : ‖(‖q‖ : ℂ)‖ < 1 := by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq
  have hmajor : Summable (fun s : StrictPosTuple t ↦ ∑' n : ℕ, ‖F s n‖) :=
    (summable_prod_norm_strictPosTuple
      (summable_norm_macMahonTerm (-2 : ℂ) hq_lt) t).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun s ↦ (hF_row s).2.2)
  let uNN : (Σ _ : StrictPosTuple t, ℕ) → NNReal := fun p ↦ ⟨‖F p.1 p.2‖, norm_nonneg _⟩
  have huNN_sum : Summable uNN := NNReal.summable_sigma.mpr
    ⟨fun s ↦ NNReal.summable_coe.mp (hF_row s).1, NNReal.summable_coe.mp <|
      hmajor.congr fun s ↦ (NNReal.coe_tsum (f := fun n ↦ uNN ⟨s, n⟩)).symm⟩
  have hprod_norm : Summable (fun p : StrictPosTuple t × ℕ ↦ ‖F p.1 p.2‖) :=
    (Equiv.sigmaEquivProd (StrictPosTuple t) ℕ).summable_iff.mp (NNReal.summable_coe.mpr huNN_sum)
  have hprod_sum : Summable (Function.uncurry F) := hprod_norm.of_norm
  have hcol_sum : Summable (fun n : ℕ ↦ ∑' s : StrictPosTuple t, F s n) :=
    hprod_sum.prod_symm.prod
  have hcomm : (∑' n : ℕ, ∑' s : StrictPosTuple t, F s n) =
      ∑' s : StrictPosTuple t, ∑' n : ℕ, F s n := hprod_sum.tsum_comm
  have hrhs : (∑' s : StrictPosTuple t, ∑' n : ℕ, F s n) = macMahonSeries (a : ℂ) t q := by
    rw [macMahonSeries]; exact tsum_congr fun s ↦ (hF_row s).2.1.tsum_eq
  have hcol_eq (n : ℕ) :
      (∑' s : StrictPosTuple t, F s n) = (macMahonPowerSeries ℂ (a : ℂ) t).coeff n * q ^ n := by
    rw [tsum_eq_sum (s := StrictPosTuple.boundedFinset t n) fun s hs ↦ by
      dsimp [F]
      rw [coeff_prod_macMahonFactorSeries_of_notMem_boundedFinset ℂ (a : ℂ) hs, zero_mul]]
    rw [coeff_macMahonPowerSeries, Finset.sum_mul]
  have htot := hcol_sum.hasSum
  rw [hcomm, hrhs] at htot
  exact htot.congr_fun fun n ↦ (hcol_eq n).symm

/-- Analytic-to-formal power-series bridge: for $a \in \{-2, -1, 0, 1, 2\}$, $t \in \mathbb{N}$,
and $\|q\| < 1$, we have $\sum_{n=0}^\infty \mathrm{MO}(a, t; n) q^n = U_t(a, q)$. -/
theorem hasSum_macMahonCoeff {a : ℤ} (ha : a ∈ macMahonParamSet) (t : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (macMahonCoeff a t n : ℂ) * q ^ n) (macMahonSeries (a : ℂ) t q) := by
  have ha' : |(a : ℝ)| ≤ 2 := by exact_mod_cast abs_le_two_iff_mem_macMahonParamSet.mpr ha
  exact (hasSum_macMahonPowerSeries_of_abs_le_two ha' t hq).congr_fun fun n ↦ by
    rw [Complex.ofReal_intCast, coeff_macMahonPowerSeries_intCast]

/-- A complex power series $\sum_{n=0}^\infty c_n q^n$ converging to $g(q)$ everywhere on the open
unit disk $\|q\| < 1$ defines a formal multilinear series representation of $g$ on the open unit
ball centered at $0$. -/
theorem hasFPowerSeriesOnBall_of_hasSum_unitDisk {c : ℕ → ℂ} {g : ℂ → ℂ}
    (hc : ∀ {q : ℂ}, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ c n * q ^ n) (g q)) :
    HasFPowerSeriesOnBall g (.ofScalars ℂ c) 0 1 where
  r_le := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    lift r to NNReal using hr.ne_top
    have hr1 : ‖((r : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]; exact mod_cast hr
    apply FormalMultilinearSeries.le_radius_of_summable
    simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg r.coe_nonneg] using (hc hr1).summable.norm
  r_pos := zero_lt_one
  hasSum {y} hy := by
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, Metric.mem_ball, dist_zero_right] at hy
    rw [zero_add]
    exact (hc hy).congr_fun fun n ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Uniqueness of power-series coefficients on the open unit disk: if $\sum_{n=0}^\infty c_n q^n$
and $\sum_{n=0}^\infty d_n q^n$ both converge to $g(q)$ for every $\|q\| < 1$, then $c_n = d_n$ for
all $n \in \mathbb{N}$. -/
theorem eq_of_hasSum_pow_unitDisk {c d : ℕ → ℂ} {g : ℂ → ℂ}
    (hc : ∀ {q : ℂ}, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ c n * q ^ n) (g q))
    (hd : ∀ {q : ℂ}, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ d n * q ^ n) (g q)) (n : ℕ) :
    c n = d n := by
  have h1 := (hasFPowerSeriesOnBall_of_hasSum_unitDisk hc).hasFPowerSeriesAt
  have h2 := (hasFPowerSeriesOnBall_of_hasSum_unitDisk hd).hasFPowerSeriesAt
  simpa using congrArg (FormalMultilinearSeries.coeff · n) (h1.eq_formalMultilinearSeries h2)

end AnalyticSeries

section UpperHalfPlaneAndQuasiModular

/-- The upper half-plane lift $\tau \mapsto U_t(a, e^{2\pi i \tau})$ of `macMahonSeries`. -/
def macMahonUpper (a : ℂ) (t : ℕ) (τ : ℍ) : ℂ :=
  macMahonSeries a t (Function.Periodic.qParam 1 τ)

/-- Explicit function-level definition of `macMahonUpper`. -/
theorem macMahonUpper_def (a : ℂ) (t : ℕ) :
    macMahonUpper a t = fun τ : ℍ ↦ macMahonSeries a t (Function.Periodic.qParam 1 τ) := (rfl)

@[simp, grind =] theorem macMahonUpper_apply (a : ℂ) (t : ℕ) (τ : ℍ) :
    macMahonUpper a t τ = macMahonSeries a t (Function.Periodic.qParam 1 τ) := (rfl)

@[simp] theorem macMahonUpper_zero (a : ℂ) : macMahonUpper a 0 = Function.const ℍ 1 := by
  ext τ; simp

/-- Convergent $q$-expansion $\sum_{n=0}^\infty \mathrm{MO}(a, t; n) q^n = U_t(a, q(\tau))$ on the
upper half-plane for $a \in \{-2, -1, 0, 1, 2\}$. -/
theorem hasSum_qExpansion_macMahonUpper {a : ℤ} (ha : a ∈ macMahonParamSet) (t : ℕ) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (macMahonCoeff a t n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (macMahonUpper (a : ℂ) t τ) :=
  hasSum_macMahonCoeff ha t (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)

/-- Boundedness of `macMahonUpper (a : ℂ) t` at $i\infty$ for $a \in \{-2, -1, 0, 1, 2\}$. -/
theorem isBoundedAtImInfty_macMahonUpper {a : ℤ} (ha : a ∈ macMahonParamSet) (t : ℕ) :
    IsBoundedAtImInfty (macMahonUpper (a : ℂ) t) :=
  UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion one_pos fun τ ↦ by
    simpa [smul_eq_mul] using hasSum_qExpansion_macMahonUpper ha t τ

private lemma macMahonUpper_hasSum_deriv_aux {a : ℤ} (ha : a ∈ macMahonParamSet) (t : ℕ)
    {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ
        (fun w : ℂ ↦ ∑' n : ℕ, (macMahonCoeff a t n : ℂ) * Function.Periodic.qParam 1 w ^ n) z ∧
      HasSum (fun n : ℕ ↦ (macMahonCoeff a t n : ℂ) *
          (2 * π * I * n * Function.Periodic.qParam 1 z ^ n))
        (deriv (fun w : ℂ ↦ ∑' n : ℕ,
          (macMahonCoeff a t n : ℂ) * Function.Periodic.qParam 1 w ^ n) z) := by
  set ε := z.im / 2
  have hε : 0 < ε := half_pos hz
  have hU : IsOpen {w : ℂ | ε < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hzU : z ∈ {w : ℂ | ε < w.im} := half_lt_self hz
  set r : ℝ := Real.exp (-2 * π * ε / 1)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr : r < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) one_pos)
  have hrC : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr
  have hu := (hasSum_macMahonCoeff ha t hrC).summable.norm
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at hu
  have hdiff (n : ℕ) : DifferentiableOn ℂ
      (fun w : ℂ ↦ (macMahonCoeff a t n : ℂ) * Function.Periodic.qParam 1 w ^ n)
      {w : ℂ | ε < w.im} :=
    ((Function.Periodic.differentiable_qParam.pow n).const_mul _).differentiableOn
  have hle (n : ℕ) (w : ℂ) (hw : w ∈ {w : ℂ | ε < w.im}) :
      ‖(macMahonCoeff a t n : ℂ) * Function.Periodic.qParam 1 w ^ n‖ ≤
        ‖(macMahonCoeff a t n : ℂ)‖ * r ^ n := by
    rw [norm_mul, norm_pow]; gcongr
    exact ((Function.Periodic.norm_qParam_lt_iff one_pos ε w).mpr hw).le
  refine ⟨(differentiableOn_tsum_of_summable_norm hu hdiff hU hle).differentiableAt
    (hU.mem_nhds hzU), ?_⟩
  convert hasSum_deriv_of_summable_norm hu hdiff hU hle hzU using 2 with n
  have hpow : HasDerivAt (fun w : ℂ ↦ Function.Periodic.qParam 1 w ^ n)
      (2 * π * I * n * Function.Periodic.qParam 1 z ^ n) z := by
    convert (TauCeti.Periodic.hasDerivAt_qParam 1 z).pow n using 1
    rcases n with _ | n
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; push_cast; ring
  exact ((hpow.const_mul _).deriv).symm

private lemma macMahonUpper_comp_ofComplex_eventuallyEq {a : ℤ} (ha : a ∈ macMahonParamSet) (t : ℕ)
    (τ : ℍ) :
    macMahonUpper (a : ℂ) t ∘ ofComplex =ᶠ[𝓝 (τ : ℂ)]
      fun w : ℂ ↦ ∑' n : ℕ, (macMahonCoeff a t n : ℂ) * Function.Periodic.qParam 1 w ^ n := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw]
  exact (hasSum_qExpansion_macMahonUpper ha t ⟨w, hw⟩).tsum_eq.symm

/-- Holomorphy of `macMahonUpper (a : ℂ) t` on the upper half-plane for
$a \in \{-2, -1, 0, 1, 2\}$. -/
theorem mdifferentiable_macMahonUpper {a : ℤ} (ha : a ∈ macMahonParamSet) (t : ℕ) :
    MDiff (macMahonUpper (a : ℂ) t) := fun τ ↦
  mdifferentiableAt_iff.mpr <|
    (macMahonUpper_hasSum_deriv_aux ha t τ.im_pos).1.congr_of_eventuallyEq
      (macMahonUpper_comp_ofComplex_eventuallyEq ha t τ)

/-- Termwise normalized derivative $D(U_t(a, q(\tau))) = \sum_{n=0}^\infty n\,\mathrm{MO}(a, t; n)
q(\tau)^n$ on $\mathbb{H}$ for $a \in \{-2, -1, 0, 1, 2\}$. -/
theorem hasSum_normalizedDerivOfComplex_macMahonUpper {a : ℤ} (ha : a ∈ macMahonParamSet) (t : ℕ)
    (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (n : ℂ) * (macMahonCoeff a t n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (D (macMahonUpper (a : ℂ) t) τ) := by
  rw [Derivative.normalizedDerivOfComplex,
    (macMahonUpper_comp_ofComplex_eventuallyEq ha t τ).deriv_eq]
  have h2piI : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  convert (macMahonUpper_hasSum_deriv_aux ha t τ.im_pos).2.mul_left (2 * (π : ℂ) * I)⁻¹
    using 2 with n
  field_simp [h2piI]

/-- Period-$1$ translation invariance of `macMahonUpper a t` on $\mathbb{H}$. -/
theorem periodic_macMahonUpper_comp_ofComplex (a : ℂ) (t : ℕ) :
    Function.Periodic (macMahonUpper a t ∘ ofComplex) 1 :=
  TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex.comp (macMahonSeries a t)

/-- Identification of the width-$1$ `qExpansion` of `macMahonUpper (a : ℂ) t` with
`macMahonPowerSeries ℂ (a : ℂ) t` for $a \in \{-2, -1, 0, 1, 2\}$. -/
theorem qExpansion_macMahonUpper {a : ℤ} (ha : a ∈ macMahonParamSet) (t : ℕ) :
    qExpansion 1 (macMahonUpper (a : ℂ) t) = macMahonPowerSeries ℂ (a : ℂ) t := by
  ext n
  have hana : AnalyticAt ℂ (cuspFunction 1 (macMahonUpper (a : ℂ) t)) 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
      (periodic_macMahonUpper_comp_ofComplex (a : ℂ) t) (mdifferentiable_macMahonUpper ha t)
      (isBoundedAtImInfty_macMahonUpper ha t)
  rw [coeff_macMahonPowerSeries_intCast]
  exact (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos hana
    (fun τ ↦ by simpa [smul_eq_mul] using hasSum_qExpansion_macMahonUpper ha t τ) n).symm

/-- Subgroup contravariance of quasimodular component witnesses: restricting from $\Gamma_2$ to a
subgroup $\Gamma_1 \le \Gamma_2$ preserves `IsQuasiModularWitness`. -/
theorem IsQuasiModularWitness.anti_group {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (hΓ : Γ₁ ≤ Γ₂)
    {k : ℤ} {p : ℕ} {f : ℍ → ℂ} {F : Fin (p + 1) → ℍ → ℂ}
    (hF : IsQuasiModularWitness Γ₂ k p f F) : IsQuasiModularWitness Γ₁ k p f F := by
  rw [isQuasiModularWitness_iff] at hF ⊢
  exact ⟨hF.1, fun m _ hc ↦ hF.2.1 m (hc.mono (Subgroup.map_mono hΓ)),
    fun γ hγ ↦ hF.2.2 γ (hΓ hγ)⟩

/-- Subgroup contravariance $\widetilde{M}_k^{\le p}(\Gamma_2) \subseteq
\widetilde{M}_k^{\le p}(\Gamma_1)$ for $\Gamma_1 \le \Gamma_2 \le \mathrm{SL}_2(\mathbb{Z})$. -/
theorem anti_group_quasiModularSubmodule {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (hΓ : Γ₁ ≤ Γ₂)
    (k : ℤ) (p : ℕ) : quasiModularSubmodule Γ₂ k p ≤ quasiModularSubmodule Γ₁ k p := by
  intro f hf; rw [mem_quasiModularSubmodule_iff] at hf ⊢
  obtain ⟨F, hF⟩ := hf; exact ⟨F, IsQuasiModularWitness.anti_group hΓ hF⟩

/-- Every element of `quasiModularSubmodule Γ k p` is holomorphic on $\mathbb{H}$. -/
theorem mdifferentiable_of_mem_quasiModularSubmodule {Γ : Subgroup SL(2, ℤ)} {k : ℤ} {p : ℕ}
    {f : ℍ → ℂ} (hf : f ∈ quasiModularSubmodule Γ k p) : MDiff f := by
  obtain ⟨F, hF⟩ := mem_quasiModularSubmodule_iff.mp hf
  have h0 := (isQuasiModularWitness_iff.mp hF).1 0
  rwa [hF.apply_zero] at h0

/-- The $\mathbb{C}$-linear subspace $\widetilde{M}_{\le W}(\Gamma) =
\bigoplus_{k=0}^W \bigcup_{p \ge 0} \widetilde{M}_k^{\le p}(\Gamma) \subseteq
(\mathbb{H} \to \mathbb{C})$ of mixed-weight quasimodular forms of weight at most $W$ on
$\Gamma \le \mathrm{SL}_2(\mathbb{Z})$. -/
def mixedQuasiModularSubmodule (Γ : Subgroup SL(2, ℤ)) (W : ℕ) : Submodule ℂ (ℍ → ℂ) :=
  ⨆ k ∈ Finset.range (W + 1), ⨆ p : ℕ, quasiModularSubmodule Γ (k : ℤ) p

/-- Explicit definition of `mixedQuasiModularSubmodule`. -/
theorem mixedQuasiModularSubmodule_def (Γ : Subgroup SL(2, ℤ)) (W : ℕ) :
    mixedQuasiModularSubmodule Γ W =
      ⨆ k ∈ Finset.range (W + 1), ⨆ p : ℕ, quasiModularSubmodule Γ (k : ℤ) p := (rfl)

private lemma mixedQuasiModularSubmodule_eq_iSup_prod (Γ : Subgroup SL(2, ℤ)) (W : ℕ) :
    mixedQuasiModularSubmodule Γ W =
      ⨆ kp : Fin (W + 1) × ℕ, quasiModularSubmodule Γ (kp.1 : ℤ) kp.2 := by
  rw [mixedQuasiModularSubmodule_def]; apply le_antisymm
  · exact iSup₂_le fun k hk ↦ iSup_le fun p ↦ le_iSup
      (fun kp : Fin (W + 1) × ℕ ↦ quasiModularSubmodule Γ (kp.1 : ℤ) kp.2)
      (⟨k, Finset.mem_range.mp hk⟩, p)
  · exact iSup_le fun kp ↦ le_iSup₂_of_le (kp.1 : ℕ) (Finset.mem_range.mpr kp.1.isLt)
      (le_iSup (fun p : ℕ ↦ quasiModularSubmodule Γ ((kp.1 : ℕ) : ℤ) p) kp.2)

/-- Pure-weight inclusion $\widetilde{M}_k^{\le p}(\Gamma) \subseteq \widetilde{M}_{\le W}(\Gamma)$
for $k \le W$. -/
theorem mem_mixedQuasiModularSubmodule_of_mem_quasiModularSubmodule {Γ : Subgroup SL(2, ℤ)}
    {k W p : ℕ} (hk : k ≤ W) {f : ℍ → ℂ} (hf : f ∈ quasiModularSubmodule Γ (k : ℤ) p) :
    f ∈ mixedQuasiModularSubmodule Γ W := by
  rw [mixedQuasiModularSubmodule_eq_iSup_prod]
  exact (le_iSup (fun kp : Fin (W + 1) × ℕ ↦ quasiModularSubmodule Γ (kp.1 : ℤ) kp.2)
    (⟨k, Nat.lt_succ_of_le hk⟩, p)) hf

/-- Constant functions on $\mathbb{H}$ lie in `mixedQuasiModularSubmodule Γ W` for every $W$. -/
theorem const_mem_mixedQuasiModularSubmodule (Γ : Subgroup SL(2, ℤ)) (W : ℕ) (c : ℂ) :
    Function.const ℍ c ∈ mixedQuasiModularSubmodule Γ W := by
  refine mem_mixedQuasiModularSubmodule_of_mem_quasiModularSubmodule (Nat.zero_le W) (p := 0) ?_
  rw [mem_quasiModularSubmodule_iff]
  refine ⟨fun _ ↦ Function.const ℍ c, isQuasiModularWitness_iff.mpr ⟨fun _ _ ↦
    mdifferentiableAt_const, fun m c' _ g _ ↦ ?_, fun γ _ τ ↦ ?_⟩⟩
  · simp only [Fin.eq_zero m, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero]
    rw [show (Function.const ℍ c ∣[(0 : ℤ)] g) =
      Function.const ℍ (σ g c * |g.det.val| ^ ((0 : ℤ) - 1)) by ext z; simp [slash_apply]]
    exact atImInfty.const_boundedAtFilter _
  · simp [SL_slash_apply]

@[simp] theorem one_mem_mixedQuasiModularSubmodule (Γ : Subgroup SL(2, ℤ)) (W : ℕ) :
    (1 : ℍ → ℂ) ∈ mixedQuasiModularSubmodule Γ W :=
  const_mem_mixedQuasiModularSubmodule Γ W 1

/-- Weight monotonicity $\widetilde{M}_{\le W_1}(\Gamma) \subseteq
\widetilde{M}_{\le W_2}(\Gamma)$ for $W_1 \le W_2$. -/
theorem mono_weight_mixedQuasiModularSubmodule {Γ : Subgroup SL(2, ℤ)} {W₁ W₂ : ℕ}
    (hW : W₁ ≤ W₂) : mixedQuasiModularSubmodule Γ W₁ ≤ mixedQuasiModularSubmodule Γ W₂ := by
  rw [mixedQuasiModularSubmodule_eq_iSup_prod]
  exact iSup_le fun kp _ hf ↦
    mem_mixedQuasiModularSubmodule_of_mem_quasiModularSubmodule
      ((Nat.lt_succ_iff.mp kp.1.isLt).trans hW) hf

/-- Subgroup contravariance $\widetilde{M}_{\le W}(\Gamma_2) \subseteq
\widetilde{M}_{\le W}(\Gamma_1)$ for $\Gamma_1 \le \Gamma_2 \le \mathrm{SL}_2(\mathbb{Z})$. -/
theorem anti_group_mixedQuasiModularSubmodule {Γ₁ Γ₂ : Subgroup SL(2, ℤ)} (hΓ : Γ₁ ≤ Γ₂)
    (W : ℕ) : mixedQuasiModularSubmodule Γ₂ W ≤ mixedQuasiModularSubmodule Γ₁ W := by
  rw [mixedQuasiModularSubmodule_eq_iSup_prod, mixedQuasiModularSubmodule_eq_iSup_prod]
  exact iSup_mono fun kp ↦ anti_group_quasiModularSubmodule hΓ (kp.1 : ℤ) kp.2

/-- Multiplicative grading $\widetilde{M}_{\le W_1}(\Gamma) \cdot
\widetilde{M}_{\le W_2}(\Gamma) \subseteq \widetilde{M}_{\le W_1 + W_2}(\Gamma)$. -/
theorem mul_mem_mixedQuasiModularSubmodule {Γ : Subgroup SL(2, ℤ)} {W₁ W₂ : ℕ} {f g : ℍ → ℂ}
    (hf : f ∈ mixedQuasiModularSubmodule Γ W₁) (hg : g ∈ mixedQuasiModularSubmodule Γ W₂) :
    f * g ∈ mixedQuasiModularSubmodule Γ (W₁ + W₂) := by
  rw [mixedQuasiModularSubmodule_eq_iSup_prod] at hf hg
  refine Submodule.iSup_induction _ (motive := fun x ↦ x * g ∈ _) hf
    (fun ⟨k₁, p₁⟩ x hx ↦ Submodule.iSup_induction _ (motive := fun y ↦ x * y ∈ _) hg
      (fun ⟨k₂, p₂⟩ y hy ↦ ?_) (by simp) (fun _ _ ih₁ ih₂ ↦ by rw [mul_add]; exact add_mem ih₁ ih₂))
    (by simp) (fun _ _ ih₁ ih₂ ↦ by rw [add_mul]; exact add_mem ih₁ ih₂)
  have hk : (k₁ : ℕ) + (k₂ : ℕ) ≤ W₁ + W₂ :=
    Nat.add_le_add (Nat.lt_succ_iff.mp k₁.isLt) (Nat.lt_succ_iff.mp k₂.isLt)
  exact mem_mixedQuasiModularSubmodule_of_mem_quasiModularSubmodule hk
    (by simpa [Nat.cast_add] using mul_mem_quasiModularSubmodule hx hy)

private lemma mdiff_and_deriv_mem_mixedQuasiModularSubmodule {Γ : Subgroup SL(2, ℤ)} {W : ℕ}
    {f : ℍ → ℂ} (hf : f ∈ mixedQuasiModularSubmodule Γ W) :
    MDiff f ∧ D f ∈ mixedQuasiModularSubmodule Γ (W + 2) := by
  rw [mixedQuasiModularSubmodule_eq_iSup_prod] at hf
  refine Submodule.iSup_induction _
    (motive := fun (x : ℍ → ℂ) ↦ MDiff x ∧ D x ∈ mixedQuasiModularSubmodule Γ (W + 2)) hf
    (fun ⟨k, p⟩ x hx ↦ ⟨mdifferentiable_of_mem_quasiModularSubmodule hx, ?_⟩)
    ⟨fun _ ↦ mdifferentiableAt_const, by
      change D (fun _ ↦ 0) ∈ _; rw [normalizedDerivOfComplex_const]; exact zero_mem _⟩
    (fun x y ihx ihy ↦ ⟨ihx.1.add ihy.1, by
      rw [normalizedDerivOfComplex_add x y ihx.1 ihy.1]; exact add_mem ihx.2 ihy.2⟩)
  have hk : (k : ℕ) + 2 ≤ W + 2 := Nat.add_le_add_right (Nat.lt_succ_iff.mp k.isLt) 2
  exact mem_mixedQuasiModularSubmodule_of_mem_quasiModularSubmodule hk
    (by simpa using normalizedDerivOfComplex_mem_quasiModularSubmodule hx)

/-- Every element of `mixedQuasiModularSubmodule Γ W` is holomorphic on $\mathbb{H}$. -/
theorem mdifferentiable_of_mem_mixedQuasiModularSubmodule {Γ : Subgroup SL(2, ℤ)} {W : ℕ}
    {f : ℍ → ℂ} (hf : f ∈ mixedQuasiModularSubmodule Γ W) : MDiff f :=
  (mdiff_and_deriv_mem_mixedQuasiModularSubmodule hf).1

/-- Normalized derivative closure $D(\widetilde{M}_{\le W}(\Gamma)) \subseteq
\widetilde{M}_{\le W + 2}(\Gamma)$. -/
theorem normalizedDerivOfComplex_mem_mixedQuasiModularSubmodule {Γ : Subgroup SL(2, ℤ)} {W : ℕ}
    {f : ℍ → ℂ} (hf : f ∈ mixedQuasiModularSubmodule Γ W) :
    D f ∈ mixedQuasiModularSubmodule Γ (W + 2) :=
  (mdiff_and_deriv_mem_mixedQuasiModularSubmodule hf).2

/-- Level-one mixed-weight quasimodular forms belong to $\mathbb{C}[E_2, E_4, E_6]$. -/
theorem mem_range_evalE₂E₄E₆_of_mem_mixedQuasiModularSubmodule {W : ℕ} {f : ℍ → ℂ}
    (hf : f ∈ mixedQuasiModularSubmodule ⊤ W) : f ∈ evalE₂E₄E₆.range := by
  have hle : mixedQuasiModularSubmodule ⊤ W ≤ evalE₂E₄E₆.range.toSubmodule := by
    rw [mixedQuasiModularSubmodule_eq_iSup_prod, range_evalE₂E₄E₆_toSubmodule_eq_iSup]
    exact iSup_le fun kp : Fin (W + 1) × ℕ ↦
      le_iSup₂ (f := fun (k : ℤ) (p : ℕ) ↦ quasiModularSubmodule ⊤ k p) (kp.1 : ℤ) kp.2
  exact hle hf

/-- The $\mathbb{C}$-algebra isomorphism $\mathbb{C}[X_0, X_1, X_2] \simeq_{\mathbb{C}}
\mathbb{C}[E_2, E_4, E_6]$ sending $X_0 \mapsto E_2$, $X_1 \mapsto E_4$, $X_2 \mapsto E_6$. -/
def levelOneQuasiModularAlgEquiv : MvPolynomial (Fin 3) ℂ ≃ₐ[ℂ] evalE₂E₄E₆.range :=
  AlgEquiv.ofInjective evalE₂E₄E₆ evalE₂E₄E₆_injective

/-- Explicit definition of `levelOneQuasiModularAlgEquiv`. -/
theorem levelOneQuasiModularAlgEquiv_def :
    levelOneQuasiModularAlgEquiv = AlgEquiv.ofInjective evalE₂E₄E₆ evalE₂E₄E₆_injective := (rfl)

@[simp, grind =] theorem coe_levelOneQuasiModularAlgEquiv_apply (P : MvPolynomial (Fin 3) ℂ) :
    (levelOneQuasiModularAlgEquiv P : ℍ → ℂ) = evalE₂E₄E₆ P := (rfl)

@[simp, grind =] theorem levelOneQuasiModularAlgEquiv_symm_apply (P : MvPolynomial (Fin 3) ℂ)
    (hP : evalE₂E₄E₆ P ∈ evalE₂E₄E₆.range) :
    levelOneQuasiModularAlgEquiv.symm ⟨evalE₂E₄E₆ P, hP⟩ = P := by
  apply levelOneQuasiModularAlgEquiv.injective; ext τ; simp

/-- The formal $E_2$-derivation $\partial_{E_2}$ on the level-one quasimodular algebra
$\mathbb{C}[E_2, E_4, E_6]$, obtained by transporting $\partial / \partial X_0$ across
`levelOneQuasiModularAlgEquiv`. -/
def quasiModularDerivE2 : Derivation ℂ evalE₂E₄E₆.range evalE₂E₄E₆.range where
  toLinearMap :=
    levelOneQuasiModularAlgEquiv.toLinearEquiv.toLinearMap.comp
      ((MvPolynomial.pderiv (0 : Fin 3)).toLinearMap.comp
        levelOneQuasiModularAlgEquiv.symm.toLinearEquiv.toLinearMap)
  map_one_eq_zero' := by
    change levelOneQuasiModularAlgEquiv
      (MvPolynomial.pderiv 0 (levelOneQuasiModularAlgEquiv.symm 1)) = 0
    rw [map_one, Derivation.map_one_eq_zero, map_zero]
  leibniz' x y := by
    change levelOneQuasiModularAlgEquiv
        (MvPolynomial.pderiv 0 (levelOneQuasiModularAlgEquiv.symm (x * y))) =
      x • levelOneQuasiModularAlgEquiv
        (MvPolynomial.pderiv 0 (levelOneQuasiModularAlgEquiv.symm y)) +
      y • levelOneQuasiModularAlgEquiv
        (MvPolynomial.pderiv 0 (levelOneQuasiModularAlgEquiv.symm x))
    rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      levelOneQuasiModularAlgEquiv.apply_symm_apply,
      levelOneQuasiModularAlgEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul]

/-- Explicit evaluation formula for `quasiModularDerivE2`. -/
theorem quasiModularDerivE2_def (f : evalE₂E₄E₆.range) :
    quasiModularDerivE2 f =
      levelOneQuasiModularAlgEquiv
        (MvPolynomial.pderiv (0 : Fin 3) (levelOneQuasiModularAlgEquiv.symm f)) := (rfl)

@[simp, grind =] theorem quasiModularDerivE2_mk_evalE₂E₄E₆ (P : MvPolynomial (Fin 3) ℂ)
    (hP : evalE₂E₄E₆ P ∈ evalE₂E₄E₆.range) :
    quasiModularDerivE2 ⟨evalE₂E₄E₆ P, hP⟩ =
      ⟨evalE₂E₄E₆ (MvPolynomial.pderiv 0 P), AlgHom.mem_range_self evalE₂E₄E₆ _⟩ := by
  ext τ; simp [quasiModularDerivE2_def]

/-- Membership $E_2 \in \mathbb{C}[E_2, E_4, E_6]$. -/
theorem E2_mem_range_evalE₂E₄E₆ : E2 ∈ evalE₂E₄E₆.range :=
  evalE₂E₄E₆_X_zero ▸ AlgHom.mem_range_self evalE₂E₄E₆ (.X 0)

/-- Membership $E_4 \in \mathbb{C}[E_2, E_4, E_6]$. -/
theorem E₄_mem_range_evalE₂E₄E₆ : (⇑E₄ : ℍ → ℂ) ∈ evalE₂E₄E₆.range :=
  evalE₂E₄E₆_X_one ▸ AlgHom.mem_range_self evalE₂E₄E₆ (.X 1)

/-- Membership $E_6 \in \mathbb{C}[E_2, E_4, E_6]$. -/
theorem E₆_mem_range_evalE₂E₄E₆ : (⇑E₆ : ℍ → ℂ) ∈ evalE₂E₄E₆.range :=
  evalE₂E₄E₆_X_two ▸ AlgHom.mem_range_self evalE₂E₄E₆ (.X 2)

/-- Every level-one modular form $f \in M_k(\mathrm{SL}_2(\mathbb{Z}))$ belongs to
$\mathbb{C}[E_2, E_4, E_6]$. -/
theorem modularForm_mem_range_evalE₂E₄E₆ {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    (⇑f : ℍ → ℂ) ∈ evalE₂E₄E₆.range := by
  change (⇑f : ℍ → ℂ) ∈ evalE₂E₄E₆.range.toSubmodule
  rw [range_evalE₂E₄E₆_toSubmodule_eq_iSup]
  refine (le_iSup₂ (f := fun (k' : ℤ) (p' : ℕ) ↦ quasiModularSubmodule ⊤ k' p') k 0) ?_
  exact mem_quasiModularSubmodule_zero_iff.mpr
    ⟨f.mcast rfl (MonoidHom.range_eq_map (mapGL ℝ)).symm, rfl⟩

/-- Evaluation $\partial_{E_2}(E_2) = 1$. -/
@[simp, grind =] theorem quasiModularDerivE2_E2 (h : E2 ∈ evalE₂E₄E₆.range) :
    quasiModularDerivE2 ⟨E2, h⟩ = 1 := by
  have heq : (⟨E2, h⟩ : evalE₂E₄E₆.range) =
      ⟨evalE₂E₄E₆ (.X 0), AlgHom.mem_range_self evalE₂E₄E₆ (.X 0)⟩ := by ext τ; simp
  rw [heq, quasiModularDerivE2_mk_evalE₂E₄E₆]
  ext τ; simp [MvPolynomial.pderiv_X]

/-- Any polynomial in $E_4$ and $E_6$ alone lies in $\ker(\partial_{E_2})$. -/
theorem quasiModularDerivE2_aeval_E₄_E₆ (Q : MvPolynomial (Fin 2) ℂ)
    (h : MvPolynomial.aeval ![⇑E₄, ⇑E₆] Q ∈ evalE₂E₄E₆.range) :
    quasiModularDerivE2 ⟨MvPolynomial.aeval ![⇑E₄, ⇑E₆] Q, h⟩ = 0 := by
  have hQ3 : evalE₂E₄E₆ (MvPolynomial.rename Fin.succ Q) = MvPolynomial.aeval ![⇑E₄, ⇑E₆] Q := by
    rw [evalE₂E₄E₆_apply, MvPolynomial.aeval_rename]
    exact congrArg (fun v ↦ MvPolynomial.aeval v Q) (by ext i; fin_cases i <;> rfl)
  have heq : (⟨MvPolynomial.aeval ![⇑E₄, ⇑E₆] Q, h⟩ : evalE₂E₄E₆.range) =
      ⟨evalE₂E₄E₆ (MvPolynomial.rename Fin.succ Q),
        AlgHom.mem_range_self evalE₂E₄E₆ (MvPolynomial.rename Fin.succ Q)⟩ := by ext τ; simp [hQ3]
  have hpderiv : MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.rename Fin.succ Q) = 0 := by
    refine MvPolynomial.derivation_eq_zero_of_forall_mem_vars fun i hi ↦ ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename Fin.succ Q hi)
    simp [MvPolynomial.pderiv_X]
  rw [heq, quasiModularDerivE2_mk_evalE₂E₄E₆, hpderiv]
  ext τ; simp

/-- Every level-one modular form $f \in M_k(\mathrm{SL}_2(\mathbb{Z}))$ satisfies
$\partial_{E_2}(f) = 0$. -/
@[simp, grind =] theorem quasiModularDerivE2_modularForm {k : ℤ} (f : ModularForm 𝒮ℒ k)
    (hf : (⇑f : ℍ → ℂ) ∈ evalE₂E₄E₆.range) :
    quasiModularDerivE2 ⟨⇑f, hf⟩ = 0 := by
  have hcomp : (evalDirectSumAlgHom (Γ := 𝒮ℒ)).comp evalE₄E₆ = MvPolynomial.aeval ![⇑E₄, ⇑E₆] :=
    MvPolynomial.algHom_ext fun i ↦ by
      fin_cases i <;> exact (by change evalDirectSumAlgHom (evalE₄E₆ _) = _; simp)
  obtain ⟨Q, hQ⟩ := evalE₄E₆_surjective (DirectSum.of (ModularForm 𝒮ℒ) k f)
  have hf_eq : (⇑f : ℍ → ℂ) = MvPolynomial.aeval ![⇑E₄, ⇑E₆] Q := by
    rw [← hcomp, AlgHom.comp_apply, hQ, evalDirectSumAlgHom_of]
  have heq : (⟨⇑f, hf⟩ : evalE₂E₄E₆.range) =
      ⟨MvPolynomial.aeval ![⇑E₄, ⇑E₆] Q, hf_eq ▸ hf⟩ := by ext τ; simp [hf_eq]
  rw [heq]
  exact quasiModularDerivE2_aeval_E₄_E₆ Q (hf_eq ▸ hf)

/-- Evaluation $\partial_{E_2}(E_4) = 0$. -/
theorem quasiModularDerivE2_E₄ (h : (⇑E₄ : ℍ → ℂ) ∈ evalE₂E₄E₆.range) :
    quasiModularDerivE2 ⟨⇑E₄, h⟩ = 0 :=
  quasiModularDerivE2_modularForm E₄ h

/-- Evaluation $\partial_{E_2}(E_6) = 0$. -/
theorem quasiModularDerivE2_E₆ (h : (⇑E₆ : ℍ → ℂ) ∈ evalE₂E₄E₆.range) :
    quasiModularDerivE2 ⟨⇑E₆, h⟩ = 0 :=
  quasiModularDerivE2_modularForm E₆ h

end UpperHalfPlaneAndQuasiModular

end Papers.arxiv_2409_20400

end
