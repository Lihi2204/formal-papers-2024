module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, "Word maps, polynomial maps
and image ratios", arXiv:2405.17026 (v1), https://arxiv.org/abs/2405.17026v1. Original paper
copyright (c) 2024 Saikat Panja, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See Papers/arxiv_2405_17026/README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2405_17026.Defs

import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups
import Papers.arxiv_2405_17026.EngelSL2
import Papers.arxiv_2405_17026.MatrixPower
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Image Ratios of Word Maps and Power Maps in Finite Groups

This module formalizes Section 2 of Saikat Panja, *"Word maps, polynomial maps and image ratios"*
(`arXiv:2405.17026v1`), studying the image ratios $\mu(\omega, G) = |\omega(G)| / |G|$ and the
closure $\overline{\mathrm{R}(\omega)} \subseteq [0, 1]$ of the set of finite-group image ratios for
commutator words, words with nontrivial exponent greatest common divisor, two-variable Engel words,
and single-variable power words $x^M$.

## Main declarations

* **Generator exponent sums and commutator subgroup words** (`namespace FreeGroup`):
  * `FreeGroup.exponentSum`, `FreeGroup.exponentSum_def`: total signed exponent of a generator in a
    free-group word, together with homomorphism laws (`FreeGroup.exponentSum_one`,
    `FreeGroup.exponentSum_mul`, `FreeGroup.exponentSum_inv`, `FreeGroup.exponentSum_pow`,
    `FreeGroup.exponentSum_zpow`, `FreeGroup.exponentSum_commutatorElement`).
  * `FreeGroup.exponentSum_eq_zero_of_mem_commutator`,
    `FreeGroup.wordImage_eq_singleton_one_of_mem_commutator`,
    `FreeGroup.imageRatio_eq_one_div_natCard_of_mem_commutator`,
    `FreeGroup.imageRatio_multiplicative_zmod_of_mem_commutator`,
    `FreeGroup.zero_mem_closure_imageRatioSet_of_mem_commutator`: every word in
    $[F_\alpha, F_\alpha]$ has trivial image on commutative groups, image ratio $1 / n$ on
    $\mathbb{Z} / n\mathbb{Z}$, and $0 \in \overline{\mathrm{R}(\omega)}$.
* **Abelian prefix decomposition and exponent GCD** (`namespace FreeGroup`):
  * `FreeGroup.abelianPrefix`, `FreeGroup.evalWord_abelianPrefix`,
    `FreeGroup.exponentSum_abelianPrefix`,
    `FreeGroup.mem_commutator_fin_iff_forall_exponentSum_eq_zero`,
    `FreeGroup.exists_abelianPrefix_mul_mem_commutator`: canonical factorization
    $\omega = x_0^{a_0} \cdots x_{n-1}^{a_{n-1}} \omega'$ with $a_i \in \mathbb{Z}$ and
    $\omega' \in [F_n, F_n]$.
  * `FreeGroup.not_exists_nat_pow_mul_mem_commutator_inv_sq`,
    `FreeGroup.imageRatio_powerWord_two_zmod_three`,
    `FreeGroup.imageRatio_powerWord_two_zmod_three_ne_one_div_three`: concrete counterexamples
    illustrating signed exponents and coprime cyclic moduli.
  * `FreeGroup.exponentGcd`,
    `FreeGroup.imageRatio_pi_multiplicative_zmod_of_forall_dvd_exponentSum`,
    `FreeGroup.imageRatio_pi_multiplicative_zmod_exponentGcd`,
    `FreeGroup.zero_mem_closure_imageRatioSet_of_one_lt_exponentGcd`: when $k \mid a_i$ for all $i$
    (in particular $k = \gcd(|a_0|, \ldots, |a_{n-1}|) > 1$),
    $\mu(\omega, (\mathbb{Z}/k\mathbb{Z})^t) = 1 / k^t$ and $0 \in \overline{\mathrm{R}(\omega)}$.
* **Engel words on $\mathrm{SL}(2, q)$ and limit points** (`namespace FreeGroup`):
  * `FreeGroup.wordImage_engelWord_ne_univ_diff_one`,
    `FreeGroup.not_exists_threshold_wordImage_engelWord_sl2_eq_univ_diff_one`: identity membership
    obstruction to $e_i(\mathrm{SL}_2(q)) = \mathrm{SL}_2(q) \setminus \{\mathrm{Id}_2\}$.
  * `FreeGroup.one_sub_inv_two_pow_sub_one_le_imageRatio_engelWord_sl2`,
    `FreeGroup.tendsto_imageRatio_engelWord_sl2_two`,
    `FreeGroup.zero_and_one_mem_closure_imageRatioSet_engelWord`: unconditional characteristic-$2$
    lower bound on $\mathrm{SL}_2(\mathbb{F}_{2^r})$ and proof that
    $0, 1 \in \overline{\mathrm{R}(e_i)}$ for all $i \ge 1$.
* **Power maps on $\mathrm{GL}(2, q)$, arithmetic for $6 \nmid M$, and full-interval density**
  (`namespace FreeGroup`):
  * `FreeGroup.imageRatio_powerWord_gl_fin_two`,
    `FreeGroup.imageRatio_powerWord_gl_galoisField`: $\mu(x^M, \mathrm{GL}_2(\mathbb{F}_q)) =
    1 - 1 / q$ whenever $p \mid M$ and $\gcd(q^2 - 1, M) = 1$.
  * `FreeGroup.coprime_minFac_pow_totient_mul_add_one_sq_sub_one`,
    `FreeGroup.closure_imageRatioSet_powerWord_of_not_six_dvd`,
    `FreeGroup.zero_and_one_mem_closure_imageRatioSet_powerWord_of_not_six_dvd`,
    `FreeGroup.closure_imageRatioSet_powerWord_prime_pow`,
    `FreeGroup.closure_imageRatioSet_powerWord_of_odd`,
    `FreeGroup.closure_imageRatioSet_powerWord_of_not_three_dvd`: whenever $M \ge 2$ and
    $6 \nmid M$, infinitely many prime-power extensions of $p_1 = \mathrm{minFac}(M)$ satisfy
    $\gcd(p_1^{2r} - 1, M) = 1$, yielding $\overline{\mathrm{R}(x^M)} = [0, 1]$ (and in particular
    $0, 1 \in \overline{\mathrm{R}(x^M)}$).
  * `FreeGroup.imageRatio_powerWord_zmod_two_mul`,
    `FreeGroup.imageRatio_powerWord_four_zmod_eight`,
    `FreeGroup.imageRatio_powerWord_pi_zmod_two`,
    `FreeGroup.closure_imageRatioSet_powerWord_two_pow`,
    `FreeGroup.exists_powerWord_closure_imageRatioSet_eq_Icc`,
    `FreeGroup.imageRatio_powerWord_four_gl_galoisField_two_two`: exact ratio on
    $\mathbb{Z} / 2M\mathbb{Z}$, dyadic ratios on $(\mathbb{Z} / 2\mathbb{Z})^j$, full density
    $\overline{\mathrm{R}(x^{2^a})} = [0, 1]$ for all $a \ge 1$, and concrete
    $\mathrm{GL}_2(\mathbb{F}_4)$ verification.

## Source correspondence

Anchored to `arXiv:2405.17026`:

* `sec-intro.tex` (`\label{sec:introin}`, line 30):
  existence of $M \ge 2$ with $\overline{\mathrm{R}(x^M)} = [0, 1]$
  (`FreeGroup.exists_powerWord_closure_imageRatioSet_eq_Icc`).
* `sec-power-group.tex` (`\label{sec:finite-groups}`):
  * Lines 2–8 (commutator subgroup words): `FreeGroup.exponentSum`,
    `FreeGroup.exponentSum_eq_zero_of_mem_commutator`,
    `FreeGroup.imageRatio_multiplicative_zmod_of_mem_commutator`,
    `FreeGroup.zero_mem_closure_imageRatioSet_of_mem_commutator`.
  * Lines 10–12 (abelian prefix and exponent gcd): `FreeGroup.abelianPrefix`,
    `FreeGroup.exists_abelianPrefix_mul_mem_commutator`, `FreeGroup.exponentGcd`,
    `FreeGroup.imageRatio_pi_multiplicative_zmod_of_forall_dvd_exponentSum`,
    `FreeGroup.imageRatio_pi_multiplicative_zmod_exponentGcd`,
    `FreeGroup.zero_mem_closure_imageRatioSet_of_one_lt_exponentGcd`.
  * Lines 13–23 (Engel words and Remark 2.1):
    `FreeGroup.one_sub_inv_two_pow_sub_one_le_imageRatio_engelWord_sl2`,
    `FreeGroup.tendsto_imageRatio_engelWord_sl2_two`,
    `FreeGroup.zero_and_one_mem_closure_imageRatioSet_engelWord`.
  * Lines 24–69 (power maps on $\mathrm{GL}_2(q)$ and $6 \nmid M$):
    `FreeGroup.imageRatio_powerWord_gl_fin_two`,
    `FreeGroup.imageRatio_powerWord_gl_galoisField`,
    `FreeGroup.coprime_minFac_pow_totient_mul_add_one_sq_sub_one`,
    `FreeGroup.zero_and_one_mem_closure_imageRatioSet_powerWord_of_not_six_dvd`,
    `FreeGroup.closure_imageRatioSet_powerWord_of_not_six_dvd`,
    `FreeGroup.zero_and_one_mem_closure_imageRatioSet_powerWord_prime_pow`,
    `FreeGroup.zero_and_one_mem_closure_imageRatioSet_powerWord_of_odd`,
    `FreeGroup.zero_and_one_mem_closure_imageRatioSet_powerWord_of_not_three_dvd`.
  * Lines 70–105 (Theorem 2.2, `\label{thm:main-group}`):
    `FreeGroup.imageRatio_powerWord_pi_zmod_two`,
    `FreeGroup.closure_imageRatioSet_powerWord_two_pow`.
-/

public section

open scoped MatrixGroups commutatorElement

namespace Papers.arxiv_2405_17026

namespace FreeGroup

/-! ### 1. Generator Exponent Sums and Commutator Subgroup Words -/

section CommutatorWords

/-- Total signed exponent of the generator `i : α` in a free-group word `w : FreeGroup α`, defined
by lifting the indicator homomorphism sending `i` to `1 : ℤ` and all other generators to `0`. -/
noncomputable def exponentSum {α : Type*} (w : FreeGroup α) (i : α) : ℤ := by
  classical
  exact Multiplicative.toAdd
    (FreeGroup.lift (fun j ↦ if j = i then Multiplicative.ofAdd (1 : ℤ) else 1) w)

private noncomputable def exponentSumHom {α : Type*} (i : α) :
    FreeGroup α →* Multiplicative ℤ := by
  classical
  exact FreeGroup.lift fun j ↦ if j = i then Multiplicative.ofAdd (1 : ℤ) else 1

private lemma exponentSum_eq_hom {α : Type*} (w : FreeGroup α) (i : α) :
    exponentSum w i = Multiplicative.toAdd (exponentSumHom i w) := by
  rfl

/-- Explicit formula for `FreeGroup.exponentSum` under `[DecidableEq α]`. -/
theorem exponentSum_def {α : Type*} [DecidableEq α] (w : FreeGroup α) (i : α) :
    exponentSum w i =
      Multiplicative.toAdd
        (FreeGroup.lift (fun j ↦ if j = i then Multiplicative.ofAdd (1 : ℤ) else 1) w) := by
  dsimp only [exponentSum]
  congr!

/-- `FreeGroup.exponentSum` expressed via `FreeGroup.evalWord` in `Multiplicative ℤ`. -/
theorem exponentSum_eq_toAdd_evalWord {α : Type*} [DecidableEq α] (w : FreeGroup α) (i : α) :
    exponentSum w i =
      Multiplicative.toAdd
        (w.evalWord fun j ↦ if j = i then Multiplicative.ofAdd (1 : ℤ) else 1) := by
  rw [exponentSum_def, FreeGroup.evalWord_def]

@[simp, grind =]
theorem exponentSum_one {α : Type*} (i : α) :
    exponentSum (1 : FreeGroup α) i = 0 := by
  rw [exponentSum_eq_hom, _root_.map_one, toAdd_one]

@[simp, grind =]
theorem exponentSum_mul {α : Type*} (u v : FreeGroup α) (i : α) :
    exponentSum (u * v) i = exponentSum u i + exponentSum v i := by
  rw [exponentSum_eq_hom, exponentSum_eq_hom, exponentSum_eq_hom, _root_.map_mul, toAdd_mul]

@[simp, grind =]
theorem exponentSum_inv {α : Type*} (w : FreeGroup α) (i : α) :
    exponentSum w⁻¹ i = -exponentSum w i := by
  rw [exponentSum_eq_hom, exponentSum_eq_hom, _root_.map_inv, toAdd_inv]

@[simp, grind =]
theorem exponentSum_pow {α : Type*} (w : FreeGroup α) (n : ℕ) (i : α) :
    exponentSum (w ^ n) i = n * exponentSum w i := by
  rw [exponentSum_eq_hom, exponentSum_eq_hom, _root_.map_pow, toAdd_pow, nsmul_eq_mul]

@[simp, grind =]
theorem exponentSum_zpow {α : Type*} (w : FreeGroup α) (n : ℤ) (i : α) :
    exponentSum (w ^ n) i = n * exponentSum w i := by
  rw [exponentSum_eq_hom, exponentSum_eq_hom, _root_.map_zpow, toAdd_zpow, smul_eq_mul]

@[simp, grind =]
theorem exponentSum_of_self {α : Type*} (i : α) :
    exponentSum (FreeGroup.of i) i = 1 := by
  classical
  rw [exponentSum_def, FreeGroup.lift_apply_of]
  simp

/-- The exponent sum of a generator `FreeGroup.of i` at any distinct coordinate `j ≠ i` is `0`. -/
theorem exponentSum_of_ne {α : Type*} {i j : α} (hij : i ≠ j) :
    exponentSum (FreeGroup.of i) j = 0 := by
  classical
  rw [exponentSum_def, FreeGroup.lift_apply_of]
  simp [hij]

@[simp, grind =]
theorem exponentSum_commutatorElement {α : Type*} (u v : FreeGroup α) (i : α) :
    exponentSum (⁅u, v⁆ : FreeGroup α) i = 0 := by
  rw [commutatorElement_def, exponentSum_mul, exponentSum_mul, exponentSum_mul,
    exponentSum_inv, exponentSum_inv]
  ring

@[simp, grind =]
theorem exponentSum_powerWord (M : ℕ) (i : Fin 1) :
    exponentSum (powerWord M) i = M := by
  rw [Subsingleton.elim i 0, powerWord_def, exponentSum_pow, exponentSum_of_self, mul_one]

/-- Every word `w` in the commutator subgroup `commutator (FreeGroup α)` evaluates to `1` on any
assignment into a commutative group `A`. -/
theorem evalWord_eq_one_of_mem_commutator {α A : Type*} [CommGroup A] {w : FreeGroup α}
    (hw : w ∈ commutator (FreeGroup α)) (g : α → A) :
    w.evalWord g = 1 := by
  rw [commutator_eq_closure] at hw
  refine Subgroup.closure_induction ?_ (FreeGroup.evalWord_one g)
    (fun u v _ _ ihu ihv ↦ by rw [FreeGroup.evalWord_mul, ihu, ihv, mul_one])
    (fun u _ ihu ↦ by rw [FreeGroup.evalWord_inv, ihu, inv_one]) hw
  rintro _ ⟨u, v, rfl⟩
  rw [FreeGroup.evalWord_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)

/-- Every word `w` in the commutator subgroup `commutator (FreeGroup α)` has zero total exponent in
every generator `i : α`. -/
theorem exponentSum_eq_zero_of_mem_commutator {α : Type*} {w : FreeGroup α}
    (hw : w ∈ commutator (FreeGroup α)) (i : α) :
    exponentSum w i = 0 := by
  classical
  rw [exponentSum_eq_toAdd_evalWord, evalWord_eq_one_of_mem_commutator hw, toAdd_one]

/-- On any commutative group `A`, the word image of a commutator word `w ∈ commutator (FreeGroup α)`
is the singleton `{1}`. -/
theorem wordImage_eq_singleton_one_of_mem_commutator {α A : Type*} [CommGroup A] {w : FreeGroup α}
    (hw : w ∈ commutator (FreeGroup α)) :
    wordImage w A = {1} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (one_mem_wordImage w))
  intro x hx
  rw [mem_wordImage_iff] at hx
  rcases hx with ⟨g, rfl⟩
  exact Set.mem_singleton_iff.mpr (evalWord_eq_one_of_mem_commutator hw g)

/-- On any commutative group `A`, a commutator word `w ∈ commutator (FreeGroup α)` has image ratio
`1 / Nat.card A`. -/
theorem imageRatio_eq_one_div_natCard_of_mem_commutator {α A : Type*} [CommGroup A]
    {w : FreeGroup α} (hw : w ∈ commutator (FreeGroup α)) :
    imageRatio w A = 1 / (Nat.card A : ℝ) := by
  rw [imageRatio_def w, wordImage_eq_singleton_one_of_mem_commutator hw, Nat.card_unique,
    Nat.cast_one]

/-- On the finite cyclic group `Multiplicative (ZMod n)` (`n ≠ 0`), any commutator word
`w ∈ commutator (FreeGroup α)` has image ratio `1 / n`. -/
theorem imageRatio_multiplicative_zmod_of_mem_commutator {α : Type*} {w : FreeGroup α}
    (hw : w ∈ commutator (FreeGroup α)) (n : ℕ) [NeZero n] :
    imageRatio w (Multiplicative (ZMod n)) = 1 / (n : ℝ) := by
  rw [imageRatio_eq_one_div_natCard_of_mem_commutator hw,
    Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]

/-- For every word `w ∈ commutator (FreeGroup α)`, `0` belongs to `closure (imageRatioSet w)`. -/
theorem zero_mem_closure_imageRatioSet_of_mem_commutator {α : Type*} {w : FreeGroup α}
    (hw : w ∈ commutator (FreeGroup α)) :
    (0 : ℝ) ∈ closure (imageRatioSet w) := by
  have hmem : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ∈ imageRatioSet w := fun n ↦ by
    have hrat := imageRatio_multiplicative_zmod_of_mem_commutator hw (n + 1)
    rw [Nat.cast_add, Nat.cast_one] at hrat
    exact hrat ▸ imageRatio_mem_imageRatioSet w (G := Multiplicative (ZMod (n + 1)))
  exact mem_closure_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
    (Filter.Eventually.of_forall hmem)

end CommutatorWords

/-! ### 2. Abelian Prefix Decomposition and Exponent GCD -/

section AbelianPrefixAndGcd

/-- Ordered product `x_0 ^ (a 0) * ⋯ * x_{n - 1} ^ (a (n - 1))` of signed generator powers in
`FreeGroup (Fin n)`. -/
def abelianPrefix {n : ℕ} (a : Fin n → ℤ) : FreeGroup (Fin n) :=
  (List.ofFn fun i : Fin n ↦ FreeGroup.of i ^ a i).prod

/-- Definitional unfolding of `FreeGroup.abelianPrefix`. -/
theorem abelianPrefix_def {n : ℕ} (a : Fin n → ℤ) :
    abelianPrefix a = (List.ofFn fun i : Fin n ↦ FreeGroup.of i ^ a i).prod := by
  rfl

@[simp, grind =]
theorem abelianPrefix_zero {n : ℕ} :
    abelianPrefix (0 : Fin n → ℤ) = 1 := by
  rw [abelianPrefix_def]
  simp

private lemma evalWord_list_prod {α G : Type*} [Group G] (L : List (FreeGroup α)) (g : α → G) :
    L.prod.evalWord g = (L.map fun w ↦ w.evalWord g).prod := by
  induction L with
  | nil => simp
  | cons u L ih => rw [List.prod_cons, FreeGroup.evalWord_mul, List.map_cons, List.prod_cons, ih]

@[simp, grind =]
theorem evalWord_abelianPrefix {n : ℕ} {A : Type*} [CommGroup A]
    (a : Fin n → ℤ) (g : Fin n → A) :
    (abelianPrefix a).evalWord g = ∏ i : Fin n, g i ^ a i := by
  rw [abelianPrefix_def, evalWord_list_prod, List.map_ofFn]
  have hcomp : ((fun w : FreeGroup (Fin n) ↦ w.evalWord g) ∘ fun i : Fin n ↦ FreeGroup.of i ^ a i) =
      fun i : Fin n ↦ g i ^ a i := by
    ext i
    simp
  rw [hcomp, ← Fin.prod_ofFn]

@[simp, grind =]
theorem exponentSum_abelianPrefix {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
    exponentSum (abelianPrefix a) i = a i := by
  rw [exponentSum_eq_toAdd_evalWord, evalWord_abelianPrefix, toAdd_prod]
  have hterm : ∀ j : Fin n,
      Multiplicative.toAdd ((if j = i then Multiplicative.ofAdd (1 : ℤ) else 1) ^ a j) =
        if j = i then a i else 0 := fun j ↦ by
    split_ifs with hji <;> simp [hji]
  simp_rw [hterm]
  simp

/-- A word `w : FreeGroup (Fin n)` belongs to `commutator (FreeGroup (Fin n))` if and only if all of
its generator exponent sums vanish. -/
theorem mem_commutator_fin_iff_forall_exponentSum_eq_zero {n : ℕ} {w : FreeGroup (Fin n)} :
    w ∈ commutator (FreeGroup (Fin n)) ↔ ∀ i : Fin n, exponentSum w i = 0 := by
  refine ⟨fun hw i ↦ exponentSum_eq_zero_of_mem_commutator hw i, fun hzero ↦ ?_⟩
  let φ : FreeGroup (Fin n) →* Group.Abelianization (FreeGroup (Fin n)) :=
    { toFun := fun u ↦ ∏ i : Fin n, Group.Abelianization.of (FreeGroup.of i) ^ exponentSum u i
      map_one' := by simp
      map_mul' := fun u v ↦ by
        simp only [exponentSum_mul, zpow_add, Finset.prod_mul_distrib] }
  have hhom :
      (Group.Abelianization.of :
        FreeGroup (Fin n) →* Group.Abelianization (FreeGroup (Fin n))) = φ := by
    ext j
    dsimp only [φ, MonoidHom.coe_mk, OneHom.coe_mk]
    have hterm : ∀ i : Fin n,
        Group.Abelianization.of (FreeGroup.of i) ^ exponentSum (FreeGroup.of j) i =
          if i = j then Group.Abelianization.of (FreeGroup.of j) else 1 := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, exponentSum_of_ne (Ne.symm hij)]
    simp [hterm]
  rw [← Group.Abelianization.ker_of (FreeGroup (Fin n)), MonoidHom.mem_ker, hhom]
  simp [φ, hzero]

/-- Every word `w : FreeGroup (Fin n)` decomposes as `abelianPrefix (exponentSum w) * w'` for some
`w' ∈ commutator (FreeGroup (Fin n))`. -/
theorem exists_abelianPrefix_mul_mem_commutator {n : ℕ} (w : FreeGroup (Fin n)) :
    ∃ w' ∈ commutator (FreeGroup (Fin n)), w = abelianPrefix (exponentSum w) * w' := by
  refine ⟨(abelianPrefix (exponentSum w))⁻¹ * w, ?_, (mul_inv_cancel_left _ _).symm⟩
  rw [mem_commutator_fin_iff_forall_exponentSum_eq_zero]
  intro i
  rw [exponentSum_mul, exponentSum_inv, exponentSum_abelianPrefix, neg_add_cancel]

/-- Concrete witness that non-commutator words in `FreeGroup (Fin 1)` need signed integer exponents
in their abelian prefix: `x₀⁻¹ ^ 2 ∉ commutator (FreeGroup (Fin 1))`, yet `x₀⁻¹ ^ 2` cannot be
written as `abelianPrefix (fun i ↦ (a i : ℤ)) * w'` for any `a : Fin 1 → ℕ` and
`w' ∈ commutator (FreeGroup (Fin 1))`. -/
theorem not_exists_nat_pow_mul_mem_commutator_inv_sq :
    (FreeGroup.of (0 : Fin 1))⁻¹ ^ 2 ∉ commutator (FreeGroup (Fin 1)) ∧
      ¬ ∃ (a : Fin 1 → ℕ) (w' : FreeGroup (Fin 1)),
        w' ∈ commutator (FreeGroup (Fin 1)) ∧
          (FreeGroup.of (0 : Fin 1))⁻¹ ^ 2 = abelianPrefix (fun i ↦ (a i : ℤ)) * w' := by
  refine ⟨fun hmem ↦ ?_, ?_⟩
  · have hexp := exponentSum_eq_zero_of_mem_commutator hmem 0
    simp only [exponentSum_pow, exponentSum_inv, exponentSum_of_self] at hexp
    omega
  · rintro ⟨a, w', hw', heq⟩
    have hexp := congrArg (fun u : FreeGroup (Fin 1) ↦ exponentSum u 0) heq
    rw [exponentSum_pow, exponentSum_inv, exponentSum_of_self, exponentSum_mul,
      exponentSum_abelianPrefix, exponentSum_eq_zero_of_mem_commutator hw' 0, add_zero] at hexp
    omega

/-- On `Multiplicative (ZMod 3)`, the squaring word `powerWord 2` (which has exponent gcd `2 > 1`)
is surjective and therefore has image ratio `1`. -/
theorem imageRatio_powerWord_two_zmod_three :
    imageRatio (powerWord 2) (Multiplicative (ZMod 3)) = 1 := by
  rw [imageRatio_def (powerWord 2), natCard_wordImage_powerWord]
  have huniv : (Set.range fun x : Multiplicative (ZMod 3) ↦ x ^ 2) = Set.univ := by
    ext y
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    refine ⟨y ^ 2, ?_⟩
    apply Multiplicative.toAdd.injective
    simp only [toAdd_pow]
    revert y
    decide
  rw [huniv, Nat.card_congr (Equiv.Set.univ (Multiplicative (ZMod 3))),
    Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  norm_num

/-- `imageRatio (powerWord 2) (Multiplicative (ZMod 3))` is `1`, not `1 / 3`, showing that
`(ZMod k) ^ t` only collapses `w` when `k` divides every generator exponent sum of `w`. -/
theorem imageRatio_powerWord_two_zmod_three_ne_one_div_three :
    imageRatio (powerWord 2) (Multiplicative (ZMod 3)) ≠ 1 / 3 := by
  rw [imageRatio_powerWord_two_zmod_three]
  norm_num

/-- On a commutative group `A` of exponent dividing `k`, any word `w : FreeGroup (Fin n)` whose
generator exponent sums are all divisible by `k` has trivial word image `{1}`. -/
theorem wordImage_eq_singleton_one_of_forall_dvd_exponentSum {n : ℕ} {A : Type*} [CommGroup A]
    {w : FreeGroup (Fin n)} {k : ℕ} (hpow : ∀ x : A, x ^ k = 1)
    (hdvd : ∀ i : Fin n, (k : ℤ) ∣ exponentSum w i) :
    wordImage w A = {1} := by
  obtain ⟨w', hw', hw_eq⟩ := exists_abelianPrefix_mul_mem_commutator w
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (one_mem_wordImage w))
  intro y hy
  rw [mem_wordImage_iff] at hy
  rcases hy with ⟨g, rfl⟩
  rw [Set.mem_singleton_iff, hw_eq, FreeGroup.evalWord_mul, evalWord_abelianPrefix,
    evalWord_eq_one_of_mem_commutator hw' g, mul_one]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  obtain ⟨q, hq⟩ := hdvd i
  rw [hq, zpow_mul, zpow_natCast, hpow (g i), one_zpow]

/-- If `k ≠ 0` divides every generator exponent sum of `w : FreeGroup (Fin n)`, then `w` has image
ratio `1 / k` on `Multiplicative (ZMod k)`. -/
theorem imageRatio_multiplicative_zmod_of_forall_dvd_exponentSum {n : ℕ} {w : FreeGroup (Fin n)}
    {k : ℕ} [NeZero k] (hdvd : ∀ i : Fin n, (k : ℤ) ∣ exponentSum w i) :
    imageRatio w (Multiplicative (ZMod k)) = 1 / (k : ℝ) := by
  have hpow : ∀ x : Multiplicative (ZMod k), x ^ k = 1 := fun x ↦ by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [imageRatio_def w, wordImage_eq_singleton_one_of_forall_dvd_exponentSum hpow hdvd,
    Nat.card_unique, Nat.cast_one, Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card,
    ZMod.card]

/-- If `k ≠ 0` divides every generator exponent sum of `w : FreeGroup (Fin n)`, then `w` has image
ratio `1 / k ^ t` on the `t`-fold direct power `Fin t → Multiplicative (ZMod k)`. -/
theorem imageRatio_pi_multiplicative_zmod_of_forall_dvd_exponentSum {n : ℕ}
    {w : FreeGroup (Fin n)} {k : ℕ} [NeZero k] (hdvd : ∀ i : Fin n, (k : ℤ) ∣ exponentSum w i)
    (t : ℕ) :
    imageRatio w (Fin t → Multiplicative (ZMod k)) = 1 / (k : ℝ) ^ t := by
  rw [imageRatio_pi w]
  simp only [imageRatio_multiplicative_zmod_of_forall_dvd_exponentSum hdvd, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, one_div_pow]

/-- Greatest common divisor of the absolute generator exponent sums `|(exponentSum w i)|` of
`w : FreeGroup (Fin n)`. -/
noncomputable def exponentGcd {n : ℕ} (w : FreeGroup (Fin n)) : ℕ :=
  Finset.univ.gcd fun i : Fin n ↦ (exponentSum w i).natAbs

/-- Definitional unfolding of `FreeGroup.exponentGcd`. -/
theorem exponentGcd_def {n : ℕ} (w : FreeGroup (Fin n)) :
    exponentGcd w = Finset.univ.gcd fun i : Fin n ↦ (exponentSum w i).natAbs := by
  rfl

/-- `exponentGcd w` divides `exponentSum w i` in `ℤ` for every coordinate `i : Fin n`. -/
theorem exponentGcd_dvd_exponentSum {n : ℕ} (w : FreeGroup (Fin n)) (i : Fin n) :
    (exponentGcd w : ℤ) ∣ exponentSum w i := by
  rw [Int.ofNat_dvd_left, exponentGcd_def]
  exact Finset.gcd_dvd (Finset.mem_univ i)

@[simp, grind =]
theorem exponentGcd_powerWord (M : ℕ) :
    exponentGcd (powerWord M) = M := by
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext i
    simp [Subsingleton.elim i 0]
  rw [exponentGcd_def, huniv, Finset.gcd_singleton, exponentSum_powerWord, Int.natAbs_natCast,
    normalize_eq]

/-- When `1 < exponentGcd w`, the image ratio of `w : FreeGroup (Fin n)` on
`Fin t → Multiplicative (ZMod (exponentGcd w))` equals `1 / (exponentGcd w) ^ t`. -/
theorem imageRatio_pi_multiplicative_zmod_exponentGcd {n : ℕ} {w : FreeGroup (Fin n)}
    (ha : 1 < exponentGcd w) (t : ℕ) :
    imageRatio w (Fin t → Multiplicative (ZMod (exponentGcd w))) = 1 / (exponentGcd w : ℝ) ^ t := by
  have : NeZero (exponentGcd w) := ⟨by omega⟩
  exact imageRatio_pi_multiplicative_zmod_of_forall_dvd_exponentSum
    (exponentGcd_dvd_exponentSum w) t

/-- Whenever `1 < exponentGcd w`, `0` belongs to `closure (imageRatioSet w)`. -/
theorem zero_mem_closure_imageRatioSet_of_one_lt_exponentGcd {n : ℕ} {w : FreeGroup (Fin n)}
    (ha : 1 < exponentGcd w) :
    (0 : ℝ) ∈ closure (imageRatioSet w) := by
  have : NeZero (exponentGcd w) := ⟨by omega⟩
  have ha_real : (1 : ℝ) < (exponentGcd w : ℝ) := by exact_mod_cast ha
  have ha_pos : (0 : ℝ) < (exponentGcd w : ℝ) := by linarith
  have hnonneg : (0 : ℝ) ≤ 1 / (exponentGcd w : ℝ) := by positivity
  have hlt_one : (1 : ℝ) / (exponentGcd w : ℝ) < 1 := (div_lt_one ha_pos).mpr ha_real
  have hlim : Filter.Tendsto (fun t : ℕ ↦ 1 / (exponentGcd w : ℝ) ^ t) Filter.atTop (nhds 0) := by
    simpa only [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one hnonneg hlt_one
  have hmem : ∀ t : ℕ, 1 / (exponentGcd w : ℝ) ^ t ∈ imageRatioSet w := fun t ↦ by
    rw [← imageRatio_pi_multiplicative_zmod_exponentGcd ha t]
    exact imageRatio_mem_imageRatioSet w
  exact mem_closure_of_tendsto hlim (Filter.Eventually.of_forall hmem)

/-- For every integer `M ≥ 2`, `0` belongs to `closure (imageRatioSet (powerWord M))`. -/
theorem zero_mem_closure_imageRatioSet_powerWord {M : ℕ} (hM : 2 ≤ M) :
    (0 : ℝ) ∈ closure (imageRatioSet (powerWord M)) := by
  refine zero_mem_closure_imageRatioSet_of_one_lt_exponentGcd ?_
  rw [exponentGcd_powerWord]
  omega

end AbelianPrefixAndGcd

/-! ### 3. Engel Words on $\mathrm{SL}(2, q)$ and Limit Points -/

section EngelWords

/-- For every group `G` and every `i : ℕ`, `wordImage (engelWord i) G` is never equal to
`Set.univ \ {1}`, because `1` lies in every group word image. -/
theorem wordImage_engelWord_ne_univ_diff_one {G : Type*} [Group G] (i : ℕ) :
    wordImage (engelWord i) G ≠ Set.univ \ {1} := by
  rw [wordImage_engelWord]
  exact range_engelCommutator_ne_univ_diff_one i

/-- No threshold `q₀` can make `wordImage (engelWord i) SL(2, GaloisField p r) = Set.univ \ {1}`
for all prime powers `p ^ r ≥ q₀`, since `1` belongs to `wordImage (engelWord i)` on every group. -/
theorem not_exists_threshold_wordImage_engelWord_sl2_eq_univ_diff_one (i : ℕ) :
    ¬ ∃ q₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), 1 ≤ r → q₀ ≤ p ^ r →
      wordImage (engelWord i) SL(2, GaloisField p r) = Set.univ \ {1} := by
  rintro ⟨q₀, hq₀⟩
  have hr : 1 ≤ q₀ + 1 := by omega
  have hpow : q₀ ≤ 2 ^ (q₀ + 1) :=
    le_of_lt (lt_of_lt_of_le (Nat.lt_succ_self q₀) (Nat.lt_two_pow_self.le))
  exact wordImage_engelWord_ne_univ_diff_one i (hq₀ 2 (q₀ + 1) hr hpow)

private lemma one_sub_inv_two_pow_le_imageRatio_engelWord_sl2 {i r : ℕ}
    (hi : 1 ≤ i) (hr : 1 ≤ r) :
    1 - 1 / (2 : ℝ) ^ r ≤ imageRatio (engelWord i) SL(2, GaloisField 2 r) := by
  set F := GaloisField 2 r
  have hcardF : Nat.card F = 2 ^ r := GaloisField.card 2 r (by omega)
  have hq_ge2 : 2 ≤ Nat.card F := by
    rw [hcardF]
    exact le_self_pow₀ (by norm_num) (by omega)
  have hq2_ge4 : 4 ≤ Nat.card F ^ 2 := by nlinarith
  have hSL : Nat.card SL(2, F) = Nat.card F * (Nat.card F ^ 2 - 1) :=
    Matrix.SpecialLinearGroup.natCard_fin_two F
  have hge := Matrix.SpecialLinearGroup.natCard_range_engelCommutator_ge_charTwo (F := F) hi
  rw [imageRatio_def (engelWord i), natCard_wordImage_engelWord, hSL]
  have hSL_pos : (0 : ℝ) < (Nat.card F * (Nat.card F ^ 2 - 1) : ℕ) := by
    have hpos : 0 < Nat.card F * (Nat.card F ^ 2 - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast hpos
  have hge_real :
      ((Nat.card F * (Nat.card F ^ 2 - 1) - (Nat.card F ^ 2 - 1) : ℕ) : ℝ) ≤
        (Nat.card (Set.range fun p : SL(2, F) × SL(2, F) ↦ engelCommutator p.1 p.2 i) : ℝ) := by
    exact_mod_cast hge
  refine le_trans ?_ (div_le_div_of_nonneg_right hge_real hSL_pos.le)
  have hle_sub : Nat.card F ^ 2 - 1 ≤ Nat.card F * (Nat.card F ^ 2 - 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h1_le_sq : 1 ≤ Nat.card F ^ 2 := by omega
  rw [Nat.cast_sub hle_sub, Nat.cast_mul, Nat.cast_sub h1_le_sq, Nat.cast_pow, Nat.cast_one,
    hcardF, Nat.cast_pow, Nat.cast_ofNat]
  set q : ℝ := (2 : ℝ) ^ r
  have hq_pos : 0 < q := by positivity
  have hq2_ne : q ^ 2 - 1 ≠ 0 := by
    have hq_gt1 : 1 < q := one_lt_pow₀ (by norm_num) (by omega)
    nlinarith
  field_simp
  exact le_rfl

/-- For every `i ≥ 1` and `r ≥ 2`, the image ratio of the `i`-th Engel word on
`SL(2, GaloisField 2 r)` is at least `1 - 1 / (2 ^ r - 1)`. -/
theorem one_sub_inv_two_pow_sub_one_le_imageRatio_engelWord_sl2 {i r : ℕ}
    (hi : 1 ≤ i) (hr : 2 ≤ r) :
    1 - 1 / ((2 : ℝ) ^ r - 1) ≤ imageRatio (engelWord i) SL(2, GaloisField 2 r) := by
  have hbase := one_sub_inv_two_pow_le_imageRatio_engelWord_sl2 hi (by omega : 1 ≤ r)
  have h2r_gt1 : (1 : ℝ) < (2 : ℝ) ^ r := one_lt_pow₀ (by norm_num) (by omega)
  have hsub_pos : (0 : ℝ) < (2 : ℝ) ^ r - 1 := sub_pos.mpr h2r_gt1
  have hdiv_le : 1 / (2 : ℝ) ^ r ≤ 1 / ((2 : ℝ) ^ r - 1) :=
    one_div_le_one_div_of_le hsub_pos (by linarith)
  linarith

/-- As `r → ∞`, the image ratio of `engelWord i` (`i ≥ 1`) on `SL(2, GaloisField 2 (r + 2))`
converges to `1`. -/
theorem tendsto_imageRatio_engelWord_sl2_two {i : ℕ} (hi : 1 ≤ i) :
    Filter.Tendsto
      (fun r : ℕ ↦ imageRatio (engelWord i) SL(2, GaloisField 2 (r + 2)))
      Filter.atTop (nhds 1) := by
  have hpow0 : Filter.Tendsto (fun r : ℕ ↦ ((1 : ℝ) / 2) ^ (r + 2)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Filter.tendsto_add_atTop_nat 2)
  have hlow_lim : Filter.Tendsto (fun r : ℕ ↦ 1 - 1 / (2 : ℝ) ^ (r + 2)) Filter.atTop (nhds 1) := by
    simpa only [one_div_pow, sub_zero] using tendsto_const_nhds.sub hpow0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds
    (fun r ↦ one_sub_inv_two_pow_le_imageRatio_engelWord_sl2 hi (by omega))
    (fun r ↦ imageRatio_le_one (engelWord i))

/-- For every `i ≥ 1`, both `0` and `1` belong to `closure (imageRatioSet (engelWord i))`. -/
theorem zero_and_one_mem_closure_imageRatioSet_engelWord {i : ℕ} (hi : 1 ≤ i) :
    (0 : ℝ) ∈ closure (imageRatioSet (engelWord i)) ∧
      (1 : ℝ) ∈ closure (imageRatioSet (engelWord i)) := by
  refine ⟨zero_mem_closure_imageRatioSet_of_mem_commutator (engelWord_mem_commutator hi), ?_⟩
  exact mem_closure_of_tendsto (tendsto_imageRatio_engelWord_sl2_two hi)
    (Filter.Eventually.of_forall fun r ↦ imageRatio_mem_imageRatioSet (engelWord i))

end EngelWords

/-! ### 4. Power Maps on $\mathrm{GL}(2, q)$, Prime Powers, and $6 \nmid M$ -/

section PowerWordGL2

/-- Over any finite field `F` of characteristic `p` and cardinality `q`, if `p ∣ M` and
`Nat.Coprime (q ^ 2 - 1) M`, then `imageRatio (powerWord M) (GL (Fin 2) F) = 1 - 1 / q`. -/
theorem imageRatio_powerWord_gl_fin_two
    {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p] {M : ℕ}
    (hpM : p ∣ M) (hcop : Nat.Coprime (Nat.card F ^ 2 - 1) M) :
    imageRatio (powerWord M) (GL (Fin 2) F) = 1 - 1 / (Nat.card F : ℝ) := by
  rw [imageRatio_def (powerWord M), natCard_wordImage_powerWord,
    Matrix.GeneralLinearGroup.natCard_range_pow_fin_two_factored hpM hcop,
    TauCeti.natCard_GL_fin_two_eq_sq_sub_one_mul F]
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hq4 : 4 ≤ Nat.card F ^ 2 := by nlinarith
  have h1_le_q : 1 ≤ Nat.card F := by omega
  have h1_le_q2 : 1 ≤ Nat.card F ^ 2 := by omega
  have hq_ge2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast hq2
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1_le_q2,
    Nat.cast_sub h1_le_q, Nat.cast_pow, Nat.cast_one]
  set q : ℝ := (Nat.card F : ℝ)
  have hq_ne : q ≠ 0 := by linarith
  have hq1_ne : q - 1 ≠ 0 := by linarith
  have hq2_ne : q ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp

/-- Over `GaloisField p r` (`r > 0`), if `p ∣ M` and `Nat.Coprime ((p ^ r) ^ 2 - 1) M`, then
`imageRatio (powerWord M) (GL (Fin 2) (GaloisField p r)) = 1 - 1 / p ^ r`. -/
theorem imageRatio_powerWord_gl_galoisField
    {p r M : ℕ} [Fact p.Prime] (hr : 0 < r) (hpM : p ∣ M)
    (hcop : Nat.Coprime ((p ^ r) ^ 2 - 1) M) :
    imageRatio (powerWord M) (GL (Fin 2) (GaloisField p r)) = 1 - 1 / (p ^ r : ℝ) := by
  have hcard : Nat.card (GaloisField p r) = p ^ r := GaloisField.card p r hr.ne'
  rw [imageRatio_powerWord_gl_fin_two (F := GaloisField p r) hpM (hcard ▸ hcop),
    hcard, Nat.cast_pow]

private lemma not_dvd_minFac_sq_sub_one_of_not_six_dvd {M q : ℕ}
    (hM : 2 ≤ M) (h6 : ¬ 6 ∣ M) (hq : q.Prime) (hqM : q ∣ M) (hq_ne : q ≠ M.minFac) :
    ¬ q ∣ M.minFac ^ 2 - 1 := by
  set p₁ := M.minFac
  have hp₁ : p₁.Prime := Nat.minFac_prime (by omega)
  have hp₁_dvd : p₁ ∣ M := Nat.minFac_dvd M
  have hp₁_lt_q : p₁ < q := lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le hqM) hq_ne.symm
  have hp₁_ge2 : 2 ≤ p₁ := hp₁.two_le
  have hfac : p₁ ^ 2 - 1 = (p₁ - 1) * (p₁ + 1) := by
    zify [(by omega : 1 ≤ p₁), (by nlinarith : 1 ≤ p₁ ^ 2)]
    ring
  rw [hfac]
  intro hdvd
  rcases hq.dvd_mul.mp hdvd with hdvd_sub | hdvd_add
  · have hle : q ≤ p₁ - 1 := Nat.le_of_dvd (by omega) hdvd_sub
    omega
  · by_cases hp2 : p₁ = 2
    · rw [hp2] at hdvd_add hp₁_dvd hp₁_lt_q
      rcases (Nat.dvd_prime Nat.prime_three).mp (by simpa using hdvd_add) with hq1 | hq3
      · exact hq.ne_one hq1
      · rw [hq3] at hqM
        have hcop23 : Nat.Coprime 2 3 := by decide
        exact h6 (hcop23.mul_dvd_of_dvd_of_dvd hp₁_dvd hqM)
    · obtain ⟨k, hk⟩ : 2 ∣ p₁ + 1 := by
        obtain ⟨m, hm⟩ := hp₁.odd_of_ne_two hp2
        exact ⟨m + 1, by omega⟩
      rw [hk] at hdvd_add
      rcases hq.dvd_mul.mp hdvd_add with hdvd2 | hdvdk
      · have hle2 : q ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
        omega
      · have hlek : q ≤ k := Nat.le_of_dvd (by omega) hdvdk
        omega

/-- If `M ≥ 2` and `6 ∤ M`, then for `p₁ = M.minFac` and every `s : ℕ`, the exponent
`r = M.totient * s + 1` satisfies `Nat.Coprime ((p₁ ^ r) ^ 2 - 1) M`. -/
theorem coprime_minFac_pow_totient_mul_add_one_sq_sub_one
    {M : ℕ} (hM : 2 ≤ M) (h6 : ¬ 6 ∣ M) (s : ℕ) :
    Nat.Coprime ((M.minFac ^ (M.totient * s + 1)) ^ 2 - 1) M := by
  set p₁ := M.minFac
  set r := M.totient * s + 1
  have hp₁ : p₁.Prime := Nat.minFac_prime (by omega)
  have hr_pos : 1 ≤ r := by dsimp only [r]; omega
  have hp1_pow_ge1 : 1 ≤ (p₁ ^ r) ^ 2 :=
    Nat.one_le_pow 2 (p₁ ^ r) (Nat.pos_of_ne_zero (pow_ne_zero r hp₁.ne_zero))
  refine Nat.coprime_of_dvd' fun q hq hq_sub hqM ↦ ?_
  exfalso
  by_cases hqp : q = p₁
  · rw [hqp] at hq_sub
    have hdvd_pow : p₁ ∣ (p₁ ^ r) ^ 2 := by
      rw [← pow_mul]
      exact dvd_pow_self p₁ (by omega)
    have hdvd1 : p₁ ∣ (p₁ ^ r) ^ 2 - ((p₁ ^ r) ^ 2 - 1) := Nat.dvd_sub hdvd_pow hq_sub
    have hsub1 : (p₁ ^ r) ^ 2 - ((p₁ ^ r) ^ 2 - 1) = 1 := by omega
    rw [hsub1] at hdvd1
    exact hp₁.not_dvd_one hdvd1
  · let _ : Fact q.Prime := ⟨hq⟩
    have hp₁_lt_q : p₁ < q := lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le hqM) (Ne.symm hqp)
    have hp₁_zmod_ne : (p₁ : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hqp₁
      have hle : q ≤ p₁ := Nat.le_of_dvd hp₁.pos hqp₁
      omega
    have htot_dvd : q - 1 ∣ M.totient * s := by
      rw [← Nat.totient_prime hq]
      exact dvd_mul_of_dvd_left (Nat.totient_dvd_of_dvd hqM) s
    obtain ⟨d, hd⟩ := htot_dvd
    have hzmod_pow1 : ((p₁ ^ r) ^ 2 : ZMod q) = 1 := by
      have h0 : (((p₁ ^ r) ^ 2 - 1 : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hq_sub
      rw [Nat.cast_sub hp1_pow_ge1, Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at h0
      exact sub_eq_zero.mp h0
    have hzmod_reduce : ((p₁ : ZMod q) ^ r) ^ 2 = (p₁ : ZMod q) ^ 2 := by
      have hexp : r * 2 = (q - 1) * (2 * d) + 2 := by
        dsimp only [r]
        rw [hd]
        ring
      rw [← pow_mul, hexp, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hp₁_zmod_ne,
        one_pow, one_mul]
    have hp₁_sq_one : (p₁ : ZMod q) ^ 2 = 1 := hzmod_reduce.symm.trans hzmod_pow1
    have hq_dvd_sq : q ∣ p₁ ^ 2 - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have h1 : 1 ≤ p₁ ^ 2 := Nat.one_le_pow 2 p₁ hp₁.pos
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one, hp₁_sq_one, sub_self]
    exact not_dvd_minFac_sq_sub_one_of_not_six_dvd hM h6 hq hqM hqp hq_dvd_sq

/-- For any integer `M ≥ 2` not divisible by `6`, the closure of `imageRatioSet (powerWord M)` is
the entire unit interval `[0, 1]`. -/
theorem closure_imageRatioSet_powerWord_of_not_six_dvd {M : ℕ} (hM : 2 ≤ M) (h6 : ¬ 6 ∣ M) :
    closure (imageRatioSet (powerWord M)) = Set.Icc 0 1 := by
  set p₁ := M.minFac
  have hp₁ : p₁.Prime := Nat.minFac_prime (by omega)
  let _ : Fact p₁.Prime := ⟨hp₁⟩
  have hp₁M : p₁ ∣ M := Nat.minFac_dvd M
  have htot_pos : 1 ≤ M.totient := Nat.totient_pos.mpr (by omega)
  let r : ℕ → ℕ := fun s ↦ M.totient * s + 1
  let u : ℕ → ℝ := fun s ↦ 1 - 1 / (p₁ : ℝ) ^ (r s)
  have hu_mem : ∀ s : ℕ, u s ∈ imageRatioSet (powerWord M) := fun s ↦ by
    have hr_pos : 0 < r s := by dsimp only [r]; omega
    have hcop := coprime_minFac_pow_totient_mul_add_one_sq_sub_one hM h6 s
    have hrat := imageRatio_powerWord_gl_galoisField (p := p₁) hr_pos hp₁M hcop
    dsimp only [u]
    rw [← hrat]
    exact imageRatio_mem_imageRatioSet (powerWord M)
  have hu_lt : ∀ s : ℕ, u s < 1 := fun s ↦ by
    dsimp only [u]
    have hp_pos : (0 : ℝ) < (p₁ : ℝ) ^ (r s) := by
      have : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁.pos
      positivity
    linarith [one_div_pos.mpr hp_pos]
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds 1) := by
    have hp_ge2 : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁.two_le
    have hinv_le : ∀ s : ℕ, 1 / (p₁ : ℝ) ^ (r s) ≤ ((1 : ℝ) / 2) ^ (s + 1) := fun s ↦ by
      have hrs_ge : s + 1 ≤ r s := by
        dsimp only [r]
        nlinarith
      have h2_le_pow : (2 : ℝ) ^ (s + 1) ≤ (p₁ : ℝ) ^ (r s) :=
        le_trans (pow_le_pow_left₀ (by norm_num) hp_ge2 (s + 1))
          (pow_le_pow_right₀ (by linarith) hrs_ge)
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) h2_le_pow
    have hinv_lim : Filter.Tendsto (fun s : ℕ ↦ 1 / (p₁ : ℝ) ^ (r s)) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun s ↦ ?_) hinv_le
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (Filter.tendsto_add_atTop_nat 1))
      have : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁.pos
      positivity
    simpa only [u, sub_zero] using tendsto_const_nhds.sub hinv_lim
  exact Set.closure_eq_Icc_of_mul_mem_of_tendsto_one
    (imageRatioSet_subset_Icc (powerWord M))
    (fun hr hs ↦ mul_mem_imageRatioSet hr hs)
    hu_mem hu_lt hu_lim

/-- For any integer `M ≥ 2` not divisible by `6`, both `0` and `1` belong to
`closure (imageRatioSet (powerWord M))`. -/
theorem zero_and_one_mem_closure_imageRatioSet_powerWord_of_not_six_dvd
    {M : ℕ} (hM : 2 ≤ M) (h6 : ¬ 6 ∣ M) :
    (0 : ℝ) ∈ closure (imageRatioSet (powerWord M)) ∧
      (1 : ℝ) ∈ closure (imageRatioSet (powerWord M)) := by
  rw [closure_imageRatioSet_powerWord_of_not_six_dvd hM h6]
  exact ⟨by norm_num, by norm_num⟩

/-- For every prime `p` and exponent `t ≥ 1`, the closure of `imageRatioSet (powerWord (p ^ t))`
is `[0, 1]`. -/
theorem closure_imageRatioSet_powerWord_prime_pow {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) :
    closure (imageRatioSet (powerWord (p ^ t))) = Set.Icc 0 1 := by
  have hM : 2 ≤ p ^ t := le_trans hp.two_le (le_self_pow₀ hp.one_lt.le (by omega))
  have h6 : ¬ 6 ∣ p ^ t := by
    intro hdvd
    have h2 : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow ((by decide : 2 ∣ 6).trans hdvd)
    have h3 : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow ((by decide : 3 ∣ 6).trans hdvd)
    have hp2 : 2 = p := ((Nat.dvd_prime hp).mp h2).resolve_left (by decide)
    have hp3 : 3 = p := ((Nat.dvd_prime hp).mp h3).resolve_left (by decide)
    omega
  exact closure_imageRatioSet_powerWord_of_not_six_dvd hM h6

/-- For every prime `p` and exponent `t ≥ 1`, both `0` and `1` belong to
`closure (imageRatioSet (powerWord (p ^ t)))`. -/
theorem zero_and_one_mem_closure_imageRatioSet_powerWord_prime_pow
    {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) :
    (0 : ℝ) ∈ closure (imageRatioSet (powerWord (p ^ t))) ∧
      (1 : ℝ) ∈ closure (imageRatioSet (powerWord (p ^ t))) := by
  rw [closure_imageRatioSet_powerWord_prime_pow hp ht]
  exact ⟨by norm_num, by norm_num⟩

/-- For every odd integer `M ≥ 3`, `closure (imageRatioSet (powerWord M)) = [0, 1]`. -/
theorem closure_imageRatioSet_powerWord_of_odd {M : ℕ} (hM : 3 ≤ M) (hodd : Odd M) :
    closure (imageRatioSet (powerWord M)) = Set.Icc 0 1 := by
  refine closure_imageRatioSet_powerWord_of_not_six_dvd (by omega) fun h6 ↦ ?_
  have h2 : 2 ∣ M := (by decide : 2 ∣ 6).trans h6
  obtain ⟨k, hk⟩ := hodd
  omega

/-- For every odd integer `M ≥ 3`, both `0` and `1` belong to
`closure (imageRatioSet (powerWord M))`. -/
theorem zero_and_one_mem_closure_imageRatioSet_powerWord_of_odd
    {M : ℕ} (hM : 3 ≤ M) (hodd : Odd M) :
    (0 : ℝ) ∈ closure (imageRatioSet (powerWord M)) ∧
      (1 : ℝ) ∈ closure (imageRatioSet (powerWord M)) := by
  rw [closure_imageRatioSet_powerWord_of_odd hM hodd]
  exact ⟨by norm_num, by norm_num⟩

/-- For every integer `M ≥ 2` with `¬ 3 ∣ M`, `closure (imageRatioSet (powerWord M)) = [0, 1]`. -/
theorem closure_imageRatioSet_powerWord_of_not_three_dvd {M : ℕ} (hM : 2 ≤ M) (h3 : ¬ 3 ∣ M) :
    closure (imageRatioSet (powerWord M)) = Set.Icc 0 1 :=
  closure_imageRatioSet_powerWord_of_not_six_dvd hM fun h6 ↦ h3 ((by decide : 3 ∣ 6).trans h6)

/-- For every integer `M ≥ 2` with `¬ 3 ∣ M`, both `0` and `1` belong to
`closure (imageRatioSet (powerWord M))`. -/
theorem zero_and_one_mem_closure_imageRatioSet_powerWord_of_not_three_dvd
    {M : ℕ} (hM : 2 ≤ M) (h3 : ¬ 3 ∣ M) :
    (0 : ℝ) ∈ closure (imageRatioSet (powerWord M)) ∧
      (1 : ℝ) ∈ closure (imageRatioSet (powerWord M)) := by
  rw [closure_imageRatioSet_powerWord_of_not_three_dvd hM h3]
  exact ⟨by norm_num, by norm_num⟩

/-- Sharpness of `2 ≤ M`: for `M = 1`, `powerWord 1` is surjective on every group and therefore has
`imageRatioSet (powerWord 1) = {1}`. -/
theorem imageRatioSet_powerWord_one :
    imageRatioSet (powerWord 1) = {1} := by
  refine Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.mpr (one_mem_imageRatioSet (powerWord 1)))
  intro r hr
  rw [mem_imageRatioSet_iff] at hr
  rcases hr with ⟨G, _, _, rfl⟩
  rw [Set.mem_singleton_iff, imageRatio_def (powerWord 1), natCard_wordImage_powerWord]
  have huniv : (Set.range fun x : G ↦ x ^ 1) = Set.univ := by
    ext x
    simp
  rw [huniv, Nat.card_congr (Equiv.Set.univ G)]
  have hpos : (0 : ℝ) < (Nat.card G : ℝ) := by exact_mod_cast Nat.card_pos
  exact div_self hpos.ne'

end PowerWordGL2

/-! ### 5. Full-Interval Density for $2^a$-th Power Maps -/

section MainTheoremGroup

/-- For every `M ≠ 0`, the image ratio of `powerWord M` on `Multiplicative (ZMod (2 * M))` equals
`1 / M`, since the `M`-th power map on `ZMod (2 * M)` has two-element image `{0, M}`. -/
theorem imageRatio_powerWord_zmod_two_mul {M : ℕ} [NeZero M] :
    imageRatio (powerWord M) (Multiplicative (ZMod (2 * M))) = 1 / (M : ℝ) := by
  have hM_pos : 0 < M := NeZero.pos M
  have h2M : NeZero (2 * M) := ⟨by omega⟩
  rw [imageRatio_def (powerWord M), natCard_wordImage_powerWord]
  set c : Multiplicative (ZMod (2 * M)) := Multiplicative.ofAdd (M : ZMod (2 * M))
  have hrange :
      (Set.range fun x : Multiplicative (ZMod (2 * M)) ↦ x ^ M) = {1, c} := by
    ext y
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl⟩
      set k : ℕ := (Multiplicative.toAdd x).val
      have hk_eq : Multiplicative.toAdd x = (k : ZMod (2 * M)) :=
        (ZMod.natCast_zmod_val (Multiplicative.toAdd x)).symm
      rcases Nat.even_or_odd' k with ⟨q, hkq | hkq⟩
      · left
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_one, hk_eq, hkq, nsmul_eq_mul]
        push_cast
        have hzero : ((2 * M : ℕ) : ZMod (2 * M)) = 0 := ZMod.natCast_self (2 * M)
        push_cast at hzero
        linear_combination (q : ZMod (2 * M)) * hzero
      · right
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, hk_eq, hkq, nsmul_eq_mul]
        dsimp only [c]
        rw [toAdd_ofAdd]
        push_cast
        have hzero : ((2 * M : ℕ) : ZMod (2 * M)) = 0 := ZMod.natCast_self (2 * M)
        push_cast at hzero
        linear_combination (q : ZMod (2 * M)) * hzero
    · rintro (rfl | rfl)
      · exact ⟨1, one_pow M⟩
      · refine ⟨Multiplicative.ofAdd (1 : ZMod (2 * M)), ?_⟩
        apply Multiplicative.toAdd.injective
        dsimp only [c]
        rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul, mul_one]
  have h1_ne_c : (1 : Multiplicative (ZMod (2 * M))) ≠ c := by
    intro heq
    have h0M : (0 : ZMod (2 * M)) = (M : ZMod (2 * M)) := by
      simpa only [toAdd_one, c, toAdd_ofAdd] using congrArg Multiplicative.toAdd heq
    have hval := congrArg ZMod.val h0M.symm
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
    omega
  have hcard_pair : Nat.card ({1, c} : Set (Multiplicative (ZMod (2 * M)))) = 2 := by
    let e : Bool ≃ ({1, c} : Set (Multiplicative (ZMod (2 * M)))) :=
      { toFun := fun b ↦ if b then ⟨1, Or.inl rfl⟩ else ⟨c, Or.inr rfl⟩
        invFun := fun x ↦ by
          classical
          exact decide (x.1 = 1)
        left_inv := fun b ↦ by
          cases b <;> simp [h1_ne_c.symm]
        right_inv := fun ⟨x, hx⟩ ↦ by
          rcases hx with rfl | rfl <;> simp [h1_ne_c.symm] }
    rw [← Nat.card_congr e]
    simp
  rw [hrange, hcard_pair, Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card,
    ZMod.card]
  push_cast
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  field_simp

/-- Concrete specialization at `a = 2` (`M = 2 ^ 2 = 4`, `2 * M = 8`): the image ratio of
`powerWord (2 ^ 2)` on `Multiplicative (ZMod (2 * 2 ^ 2))` is `1 / 4`. -/
theorem imageRatio_powerWord_four_zmod_eight :
    imageRatio (powerWord (2 ^ 2)) (Multiplicative (ZMod (2 * 2 ^ 2))) = 1 / 4 := by
  rw [imageRatio_powerWord_zmod_two_mul]
  norm_num

/-- On `Multiplicative (ZMod (2 * 2 ^ 2))`, `powerWord (2 ^ 2)` has image ratio `1 / 4 ≠ 1 / 2`. -/
theorem imageRatio_powerWord_four_zmod_eight_ne_one_div_two :
    imageRatio (powerWord (2 ^ 2)) (Multiplicative (ZMod (2 * 2 ^ 2))) ≠ 1 / 2 := by
  rw [imageRatio_powerWord_four_zmod_eight]
  norm_num

/-- For every even exponent `M` and every `j : ℕ`, the image ratio of `powerWord M` on the
elementary abelian `2`-group `Fin j → Multiplicative (ZMod 2)` equals `1 / 2 ^ j`. -/
theorem imageRatio_powerWord_pi_zmod_two {M : ℕ} (hM : Even M) (j : ℕ) :
    imageRatio (powerWord M) (Fin j → Multiplicative (ZMod 2)) = 1 / (2 : ℝ) ^ j := by
  refine imageRatio_pi_multiplicative_zmod_of_forall_dvd_exponentSum (fun i ↦ ?_) j
  rw [exponentSum_powerWord]
  obtain ⟨k, rfl⟩ := hM
  exact ⟨k, by push_cast; ring⟩

/-- For every integer `a ≥ 1`, the closure of the finite-group image-ratio set of
`powerWord (2 ^ a)` is the full closed interval `[0, 1]`. -/
theorem closure_imageRatioSet_powerWord_two_pow {a : ℕ} (ha : 1 ≤ a) :
    closure (imageRatioSet (powerWord (2 ^ a))) = Set.Icc 0 1 :=
  closure_imageRatioSet_powerWord_prime_pow Nat.prime_two ha

/-- There exists an integer `M ≥ 2` such that `closure (imageRatioSet (powerWord M)) = [0, 1]`. -/
theorem exists_powerWord_closure_imageRatioSet_eq_Icc :
    ∃ M ≥ 2, closure (imageRatioSet (powerWord M)) = Set.Icc 0 1 :=
  ⟨2, le_rfl, by simpa using closure_imageRatioSet_powerWord_two_pow le_rfl⟩

/-- Concrete check on `GL (Fin 2) (GaloisField 2 2)`: the `4`-th power word `powerWord 4` has image
ratio `3 / 4`. -/
theorem imageRatio_powerWord_four_gl_galoisField_two_two :
    imageRatio (powerWord 4) (GL (Fin 2) (GaloisField 2 2)) = 3 / 4 := by
  have h := imageRatio_powerWord_gl_galoisField (p := 2) (r := 2) (M := 4)
    (by decide) (by decide) (by decide)
  norm_num at h ⊢
  exact h

end MainTheoremGroup

end FreeGroup

end Papers.arxiv_2405_17026

end
