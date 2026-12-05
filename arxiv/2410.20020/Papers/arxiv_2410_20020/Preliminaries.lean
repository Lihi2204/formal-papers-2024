module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Pernice, Oscar Sprumont, Mary
   Wootters, "List-Decoding Capacity Implies Capacity on the q-ary Symmetric Channel",
   arXiv:2410.20020 (v1), https://arxiv.org/abs/2410.20020. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Preliminaries, Isoperimetry over Finite Fields, and Russo's Lemma

This module formalizes the preliminary definitions and foundational inequalities of
Francisco Pernice, Oscar Sprumont, and Mary Wootters, *List-Decoding Capacity Implies Capacity
on the q-ary Symmetric Channel* (`arXiv:2410.20020v1`), covering Section 2 (finite-field Hamming
support, the $q$-ary $p$-noisy distribution, Hoeffding's inequality, and monotone decreasing
functions), Section 3 (Talagrand's $\mathbb{F}_q^n$ isoperimetric inequality and the minimum
positive boundary sensitivity bound), and the first part of Section 4 (Russo's lemma over
$\mathbb{F}_q^n$). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_20020.wordSupport`: the coordinate support
  $\mathrm{supp}(z) = \{i \in [n] : z_i \neq 0\}$ of a word $z \in \mathbb{F}_q^n$.
* `Papers.arxiv_2410_20020.charFun`: the $\{0, 1\}$-valued indicator function of a set.
* `Papers.arxiv_2410_20020.qaryCoordWeight`, `Papers.arxiv_2410_20020.qaryNoisyWeight`,
  `Papers.arxiv_2410_20020.qaryExpect`, `Papers.arxiv_2410_20020.qaryProb`: the $q$-ary
  $p$-noisy coordinate weight, product distribution weight, expectation, and probability.
* `Papers.arxiv_2410_20020.hoeffding_upper`, `Papers.arxiv_2410_20020.hoeffding_lower`,
  `Papers.arxiv_2410_20020.qaryProb_hammingNorm_ge_le`,
  `Papers.arxiv_2410_20020.qaryProb_hammingNorm_gt_le`,
  `Papers.arxiv_2410_20020.qaryProb_hammingNorm_le_sub_pow_quarter`: Hoeffding's inequality and
  $p$-noisy Hamming weight concentration.
* `Papers.arxiv_2410_20020.IsMonotoneDecreasing`: monotone decreasing Boolean-valued functions
  on $\mathbb{F}_q^n$, satisfying $f(z a_i) \le f(z 0_i)$ for all $a \neq 0$.
* `Papers.arxiv_2410_20020.boundaryCount`, `Papers.arxiv_2410_20020.minPosBoundary`: the
  coordinate boundary sensitivity $h_f(z)$ and minimum positive sensitivity $\Delta_f$.
* `Papers.arxiv_2410_20020.russo_qary`,
  `Papers.arxiv_2410_20020.antitoneOn_qaryExpect_of_isMonotoneDecreasing`: Russo's lemma over
  $\mathbb{F}_q^n$ and the resulting antitonicity of $p \mapsto \mathbb{E}_{z \sim p}[f(z)]$.
* `Papers.arxiv_2410_20020.talagrand_qary_isoperimetry`,
  `Papers.arxiv_2410_20020.expectation_boundaryCount_ge`: Talagrand's $\mathbb{F}_q^n$
  isoperimetric inequality and the $\sqrt{\Delta_f}$ lower bound on $\mathbb{E}_{z \sim p}[h_f(z)]$.

## Source correspondence

* Section 2.2, Lemma 4 (`\label{hoeffding}`, `main.tex:180-189`) $\leftrightarrow$
  `hoeffding_upper`, `hoeffding_lower`, `qaryProb_hammingNorm_ge_le`,
  `qaryProb_hammingNorm_gt_le`, `qaryProb_hammingNorm_le_sub_pow_quarter`.
* Section 2.3 (`\label{defnmonotone}`, `main.tex:194-199`) $\leftrightarrow$
  `IsMonotoneDecreasing`.
* Section 2.3, Fact 5 (`\label{strictlyincreasing}`, `main.tex:200-206`) $\leftrightarrow$
  `antitoneOn_qaryExpect_of_isMonotoneDecreasing`.
* Section 3, Theorem 7 (`\label{thmtalagrand}`, `main.tex:266-371`) $\leftrightarrow$
  `talagrand_qary_isoperimetry`.
* Section 3, Theorem 8 (`\label{isoperimetry}`, `main.tex:377-395`) $\leftrightarrow$
  `expectation_boundaryCount_ge`.
* Section 4, Lemma 9 (`\label{russoFq}`, `main.tex:399-424`) $\leftrightarrow$
  `russo_qary`.

## Formalization notes

* In Section 2.3 (`\label{defnmonotone}`, `main.tex:197`), the displayed inequality is printed as
  $f(z 0_i) \le f(z a_i)$, whereas the proof of Russo's lemma (`main.tex:413`: "Since $f$ is
  monotone decreasing, we must always have $f(z 0_i) \ge f(z a_i)$"), Fact 5 (`main.tex:200-206`),
  and the zero-codeword decoding region indicator (`main.tex:567`) all use the opposite direction
  $f(z a_i) \le f(z 0_i)$. We formalize the intended direction in `IsMonotoneDecreasing` and prove
  in `exists_isLiteralLine197Monotone_not_antitoneOn` that the literal inequality
  $f(z 0_i) \le f(z a_i)$ makes $p \mapsto \mathbb{E}_{z \sim p}[f(z)]$ increasing rather than
  decreasing.
-/

@[expose] public section

namespace Papers.arxiv_2410_20020

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

variable {F : Type*}

/-! ### Section 2.1 & 2.2: Support, Indicator, and the $q$-ary $p$-Noisy Distribution -/

/-- The coordinate support $\mathrm{supp}(z) = \{i \in [n] : z_i \neq 0\}$ of a word
$z \in F^n$. -/
def wordSupport {n : ℕ} [Zero F] [DecidableEq F] (z : Fin n → F) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ z i ≠ 0

theorem wordSupport_def {n : ℕ} [Zero F] [DecidableEq F] (z : Fin n → F) :
    wordSupport z = Finset.univ.filter fun i ↦ z i ≠ 0 :=
  rfl

@[simp, grind =]
theorem mem_wordSupport_iff {n : ℕ} [Zero F] [DecidableEq F] {z : Fin n → F} {i : Fin n} :
    i ∈ wordSupport z ↔ z i ≠ 0 := by
  simp [wordSupport]

@[simp]
theorem card_wordSupport_eq_hammingNorm {n : ℕ} [Zero F] [DecidableEq F] (z : Fin n → F) :
    (wordSupport z).card = hammingNorm z :=
  rfl

@[simp]
theorem wordSupport_zero {n : ℕ} [Zero F] [DecidableEq F] :
    wordSupport (0 : Fin n → F) = ∅ := by
  ext i
  simp

theorem wordSupport_sub_eq_filter_ne {n : ℕ} [AddGroup F] [DecidableEq F] (y z : Fin n → F) :
    wordSupport (y - z) = Finset.univ.filter fun i ↦ y i ≠ z i := by
  ext i
  simp [sub_ne_zero]

theorem card_wordSupport_sub_eq_hammingDist {n : ℕ} [AddGroup F] [DecidableEq F]
    (y z : Fin n → F) :
    (wordSupport (y - z)).card = hammingDist y z := by
  rw [wordSupport_sub_eq_filter_ne, hammingDist]

/-- The real-valued $\{0, 1\}$-indicator function $\mathbb{1}_S$ of a subset
$S \subseteq \alpha$. -/
def charFun {α : Type*} (S : Set α) [DecidablePred (· ∈ S)] (x : α) : ℝ :=
  if x ∈ S then 1 else 0

theorem charFun_def {α : Type*} (S : Set α) [DecidablePred (· ∈ S)] (x : α) :
    charFun S x = if x ∈ S then 1 else 0 :=
  rfl

@[simp, grind =]
theorem charFun_apply {α : Type*} (S : Set α) [DecidablePred (· ∈ S)] (x : α) :
    charFun S x = if x ∈ S then 1 else 0 :=
  rfl

theorem charFun_eq_zero_or_one {α : Type*} (S : Set α) [DecidablePred (· ∈ S)] (x : α) :
    charFun S x = 0 ∨ charFun S x = 1 := by
  unfold charFun
  split_ifs <;> simp

theorem charFun_nonneg {α : Type*} (S : Set α) [DecidablePred (· ∈ S)] (x : α) :
    0 ≤ charFun S x := by
  unfold charFun
  split_ifs <;> norm_num

theorem charFun_le_one {α : Type*} (S : Set α) [DecidablePred (· ∈ S)] (x : α) :
    charFun S x ≤ 1 := by
  unfold charFun
  split_ifs <;> norm_num

/-- Single-coordinate probability mass under the $q$-ary $p$-noisy distribution:
$1 - p$ at $0$, and $p / (q - 1)$ at each non-zero element $a \in F \setminus \{0\}$. -/
noncomputable def qaryCoordWeight [Zero F] [Fintype F] [DecidableEq F] (p : ℝ) (a : F) : ℝ :=
  if a = 0 then 1 - p else p / ((Fintype.card F : ℝ) - 1)

theorem qaryCoordWeight_def [Zero F] [Fintype F] [DecidableEq F] (p : ℝ) (a : F) :
    qaryCoordWeight p a = if a = 0 then 1 - p else p / ((Fintype.card F : ℝ) - 1) :=
  rfl

@[simp, grind =]
theorem qaryCoordWeight_zero [Zero F] [Fintype F] [DecidableEq F] (p : ℝ) :
    qaryCoordWeight (F := F) p 0 = 1 - p := by
  simp [qaryCoordWeight]

@[simp, grind =]
theorem qaryCoordWeight_of_ne_zero [Zero F] [Fintype F] [DecidableEq F] (p : ℝ) {a : F}
    (ha : a ≠ 0) :
    qaryCoordWeight p a = p / ((Fintype.card F : ℝ) - 1) := by
  simp [qaryCoordWeight, ha]

private theorem one_lt_card_real [Fintype F] [Nontrivial F] :
    (1 : ℝ) < (Fintype.card F : ℝ) := by
  exact_mod_cast Fintype.one_lt_card

private theorem card_sub_one_pos [Fintype F] [Nontrivial F] :
    (0 : ℝ) < (Fintype.card F : ℝ) - 1 :=
  sub_pos.mpr (one_lt_card_real (F := F))

private theorem card_sub_one_ne_zero [Fintype F] [Nontrivial F] :
    (Fintype.card F : ℝ) - 1 ≠ 0 :=
  ne_of_gt (card_sub_one_pos (F := F))

private theorem card_univ_erase_zero_real [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F] :
    ((Finset.univ.erase (0 : F)).card : ℝ) = (Fintype.card F : ℝ) - 1 := by
  have h1 : 1 ≤ Fintype.card F := Nat.one_le_of_lt Fintype.one_lt_card
  rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Nat.cast_sub h1,
    Nat.cast_one]

theorem qaryCoordWeight_nonneg [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F] {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (a : F) :
    0 ≤ qaryCoordWeight p a := by
  unfold qaryCoordWeight
  split_ifs
  · linarith [hp.2]
  · exact div_nonneg hp.1 (le_of_lt (card_sub_one_pos (F := F)))

@[simp]
theorem sum_qaryCoordWeight_eq_one [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F] (p : ℝ) :
    ∑ a : F, qaryCoordWeight p a = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), qaryCoordWeight_zero]
  have h_sum : ∑ a ∈ Finset.univ.erase (0 : F), qaryCoordWeight p a =
      ∑ _a ∈ Finset.univ.erase (0 : F), p / ((Fintype.card F : ℝ) - 1) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    exact qaryCoordWeight_of_ne_zero p (Finset.ne_of_mem_erase ha)
  rw [h_sum, Finset.sum_const, nsmul_eq_mul, card_univ_erase_zero_real,
    mul_div_cancel₀ _ (card_sub_one_ne_zero (F := F))]
  ring

theorem hasDerivAt_qaryCoordWeight [Zero F] [Fintype F] [DecidableEq F] (a : F) (p : ℝ) :
    HasDerivAt (fun t ↦ qaryCoordWeight t a)
      (if a = 0 then -1 else 1 / ((Fintype.card F : ℝ) - 1)) p := by
  by_cases ha : a = 0
  · subst ha
    simp only [qaryCoordWeight_zero, ↓reduceIte]
    simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
  · simp only [qaryCoordWeight_of_ne_zero _ ha, ha, ↓reduceIte]
    simpa [div_eq_mul_inv] using (hasDerivAt_id p).div_const ((Fintype.card F : ℝ) - 1)

/-- Product probability weight of a word $z \in F^n$ under the $q$-ary $p$-noisy distribution. -/
noncomputable def qaryNoisyWeight {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    (p : ℝ) (z : Fin n → F) : ℝ :=
  ∏ i : Fin n, qaryCoordWeight p (z i)

theorem qaryNoisyWeight_def {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    (p : ℝ) (z : Fin n → F) :
    qaryNoisyWeight p z = ∏ i : Fin n, qaryCoordWeight p (z i) :=
  rfl

theorem qaryNoisyWeight_eq_pow_hammingNorm {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    (p : ℝ) (z : Fin n → F) :
    qaryNoisyWeight p z =
      (1 - p) ^ (n - hammingNorm z) *
        (p / ((Fintype.card F : ℝ) - 1)) ^ hammingNorm z := by
  unfold qaryNoisyWeight
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ z i = 0)]
  have h_zero : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ z i = 0), qaryCoordWeight p (z i)) =
      (1 - p) ^ (n - hammingNorm z) := by
    have h_eq : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ z i = 0), qaryCoordWeight p (z i)) =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ z i = 0), (1 - p) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      simp [hi.2]
    rw [h_eq, Finset.prod_const]
    congr 1
    have h_compl : (Finset.univ.filter fun i : Fin n ↦ z i = 0) = (wordSupport z)ᶜ := by
      ext i
      simp [wordSupport]
    rw [h_compl, Finset.card_compl, Fintype.card_fin, card_wordSupport_eq_hammingNorm]
  have h_nonzero :
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬z i = 0), qaryCoordWeight p (z i)) =
        (p / ((Fintype.card F : ℝ) - 1)) ^ hammingNorm z := by
    have h_eq : (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬z i = 0), qaryCoordWeight p (z i)) =
        ∏ _i ∈ wordSupport z, (p / ((Fintype.card F : ℝ) - 1)) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [mem_wordSupport_iff] at hi
      exact qaryCoordWeight_of_ne_zero p hi
    rw [h_eq, Finset.prod_const, card_wordSupport_eq_hammingNorm]
  rw [h_zero, h_nonzero]

theorem qaryNoisyWeight_nonneg {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F]
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (z : Fin n → F) :
    0 ≤ qaryNoisyWeight p z :=
  Finset.prod_nonneg fun i _ ↦ qaryCoordWeight_nonneg hp (z i)

@[simp]
theorem sum_qaryNoisyWeight_eq_one {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F]
    (p : ℝ) :
    ∑ z : Fin n → F, qaryNoisyWeight p z = 1 := by
  unfold qaryNoisyWeight
  rw [← Fintype.prod_sum]
  simp [sum_qaryCoordWeight_eq_one]

theorem qaryNoisyWeight_snoc {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    (p : ℝ) (x : Fin n → F) (a : F) :
    qaryNoisyWeight p (Fin.snoc x a) = qaryNoisyWeight p x * qaryCoordWeight p a := by
  unfold qaryNoisyWeight
  rw [Fin.prod_univ_castSucc]
  simp

/-- Expectation $\mathbb{E}_{z \sim p}[\varphi(z)]$ of a real-valued function
$\varphi : F^n \to \mathbb{R}$ with respect to the $q$-ary $p$-noisy distribution. -/
noncomputable def qaryExpect {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    (p : ℝ) (φ : (Fin n → F) → ℝ) : ℝ :=
  ∑ z : Fin n → F, qaryNoisyWeight p z * φ z

theorem qaryExpect_def {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    (p : ℝ) (φ : (Fin n → F) → ℝ) :
    qaryExpect p φ = ∑ z : Fin n → F, qaryNoisyWeight p z * φ z :=
  rfl

/-- Probability $\Pr_{z \sim p}[z \in S]$ of an event $S \subseteq F^n$ under the $q$-ary
$p$-noisy distribution. -/
noncomputable def qaryProb {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    (p : ℝ) (S : Set (Fin n → F)) [DecidablePred (· ∈ S)] : ℝ :=
  ∑ z : Fin n → F, if z ∈ S then qaryNoisyWeight p z else 0

theorem qaryProb_def {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    (p : ℝ) (S : Set (Fin n → F)) [DecidablePred (· ∈ S)] :
    qaryProb p S = ∑ z : Fin n → F, if z ∈ S then qaryNoisyWeight p z else 0 :=
  rfl

theorem qaryExpect_charFun_eq_qaryProb {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    (p : ℝ) (S : Set (Fin n → F)) [DecidablePred (· ∈ S)] :
    qaryExpect p (charFun S) = qaryProb p S := by
  unfold qaryExpect qaryProb charFun
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs <;> ring

@[simp]
theorem qaryExpect_const {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F]
    (p : ℝ) (c : ℝ) :
    qaryExpect (F := F) (n := n) p (fun _ ↦ c) = c := by
  unfold qaryExpect
  rw [← Finset.sum_mul, sum_qaryNoisyWeight_eq_one, one_mul]

theorem qaryExpect_add {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    (p : ℝ) (φ ψ : (Fin n → F) → ℝ) :
    qaryExpect p (fun z ↦ φ z + ψ z) = qaryExpect p φ + qaryExpect p ψ := by
  unfold qaryExpect
  simp_rw [mul_add]
  exact Finset.sum_add_distrib

theorem qaryExpect_sub {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    (p : ℝ) (φ ψ : (Fin n → F) → ℝ) :
    qaryExpect p (fun z ↦ φ z - ψ z) = qaryExpect p φ - qaryExpect p ψ := by
  unfold qaryExpect
  simp_rw [mul_sub]
  exact Finset.sum_sub_distrib (fun z ↦ qaryNoisyWeight p z * φ z)
    (fun z ↦ qaryNoisyWeight p z * ψ z)

theorem qaryExpect_const_mul {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    (p : ℝ) (c : ℝ) (φ : (Fin n → F) → ℝ) :
    qaryExpect p (fun z ↦ c * φ z) = c * qaryExpect p φ := by
  unfold qaryExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  ring

theorem qaryExpect_mono {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F]
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) {φ ψ : (Fin n → F) → ℝ} (h : ∀ z, φ z ≤ ψ z) :
    qaryExpect p φ ≤ qaryExpect p ψ := by
  unfold qaryExpect
  refine Finset.sum_le_sum fun z _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (h z) (qaryNoisyWeight_nonneg hp z)

theorem qaryExpect_nonneg {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F]
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) {φ : (Fin n → F) → ℝ} (h : ∀ z, 0 ≤ φ z) :
    0 ≤ qaryExpect p φ := by
  unfold qaryExpect
  refine Finset.sum_nonneg fun z _ ↦ ?_
  exact mul_nonneg (qaryNoisyWeight_nonneg hp z) (h z)

theorem qaryProb_nonneg {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F]
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (S : Set (Fin n → F)) [DecidablePred (· ∈ S)] :
    0 ≤ qaryProb p S := by
  rw [← qaryExpect_charFun_eq_qaryProb]
  exact qaryExpect_nonneg hp (charFun_nonneg S)

theorem qaryProb_le_one {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F]
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) (S : Set (Fin n → F)) [DecidablePred (· ∈ S)] :
    qaryProb p S ≤ 1 := by
  rw [← qaryExpect_charFun_eq_qaryProb, ← qaryExpect_const (F := F) (n := n) p 1]
  exact qaryExpect_mono hp (charFun_le_one S)

@[simp]
theorem qaryProb_univ {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F] (p : ℝ) :
    qaryProb p (Set.univ : Set (Fin n → F)) = 1 := by
  simp [qaryProb]

/-- Decomposition of the $(n+1)$-coordinate $q$-ary $p$-noisy expectation by conditioning on the
last coordinate via `Fin.snoc`. -/
theorem qaryExpect_snoc {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    (p : ℝ) (φ : (Fin (n + 1) → F) → ℝ) :
    qaryExpect p φ =
      (1 - p) * qaryExpect p (fun x ↦ φ (Fin.snoc x 0)) +
        (p / ((Fintype.card F : ℝ) - 1)) *
          ∑ a ∈ Finset.univ.erase (0 : F), qaryExpect p (fun x ↦ φ (Fin.snoc x a)) := by
  unfold qaryExpect
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ F))]
  simp only [Fin.snocEquiv_apply, Fintype.sum_prod_type, qaryNoisyWeight_snoc]
  have h_pull : ∀ a : F,
      (∑ x : Fin n → F, qaryNoisyWeight p x * qaryCoordWeight p a * φ (Fin.snoc x a)) =
        qaryCoordWeight p a * ∑ x : Fin n → F, qaryNoisyWeight p x * φ (Fin.snoc x a) := by
    intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  simp_rw [h_pull]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), qaryCoordWeight_zero]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [qaryCoordWeight_of_ne_zero p (Finset.ne_of_mem_erase ha)]

/-! ### Section 2.2: Hoeffding's Inequality and $p$-Noisy Weight Concentration -/

/-- Upper-tail Hoeffding inequality for independent $[0, 1]$-valued random variables. -/
theorem hoeffding_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, AEMeasurable (X i) μ)
    (h_bdd : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | ∑ i : Fin n, μ[X i] + t < ∑ i : Fin n, X i ω} ≤
      Real.exp (-2 * t ^ 2 / n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h_empty : {ω : Ω | ∑ i : Fin 0, μ[X i] + t < ∑ i : Fin 0, X i ω} = ∅ := by
      ext ω
      simp [not_lt_of_ge ht.le]
    rw [h_empty]
    simp
  · let c0 : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
    let m : Fin n → ℝ := fun i ↦ μ[X i]
    have h_indep' : iIndepFun (fun i ω ↦ X i ω - m i) μ :=
      h_indep.comp (fun i x ↦ x - m i) (fun i ↦ measurable_id.sub_const _)
    have h_subG : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasSubgaussianMGF (fun ω ↦ X i ω - m i) c0 μ :=
      fun i _ ↦ hasSubgaussianMGF_of_mem_Icc (h_meas i) (h_bdd i)
    have h_step := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      h_indep' h_subG (ε := t) ht.le
    have h_sub : {ω : Ω | ∑ i : Fin n, μ[X i] + t < ∑ i : Fin n, X i ω} ⊆
        {ω : Ω | t ≤ ∑ i : Fin n, (X i ω - m i)} := by
      intro ω hω
      simp only [m, Set.mem_ofPred_eq, Finset.sum_sub_distrib] at hω ⊢
      linarith
    refine (measureReal_mono h_sub).trans (h_step.trans_eq ?_)
    congr 1
    have hc0 : (c0 : ℝ) = 1 / 4 := by
      simp [c0]
      norm_num
    have h_sum_c : (2 * (↑(∑ _i : Fin n, c0) : ℝ)) = (n : ℝ) / 2 := by
      push_cast
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc0]
      ring
    rw [h_sum_c]
    ring

/-- Lower-tail Hoeffding inequality for independent $[0, 1]$-valued random variables. -/
theorem hoeffding_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, AEMeasurable (X i) μ)
    (h_bdd : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | ∑ i : Fin n, X i ω < ∑ i : Fin n, μ[X i] - t} ≤
      Real.exp (-2 * t ^ 2 / n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h_empty : {ω : Ω | ∑ i : Fin 0, X i ω < ∑ i : Fin 0, μ[X i] - t} = ∅ := by
      ext ω
      simp [ht.le]
    rw [h_empty]
    simp
  · let c0 : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
    let m : Fin n → ℝ := fun i ↦ μ[X i]
    have h_indep' : iIndepFun (fun i ω ↦ -(X i ω - m i)) μ :=
      h_indep.comp (fun i x ↦ -(x - m i)) (fun i ↦ (measurable_id.sub_const _).neg)
    have h_subG : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasSubgaussianMGF (fun ω ↦ -(X i ω - m i)) c0 μ :=
      fun i _ ↦ (hasSubgaussianMGF_of_mem_Icc (h_meas i) (h_bdd i)).neg
    have h_step := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      h_indep' h_subG (ε := t) ht.le
    have h_sub : {ω : Ω | ∑ i : Fin n, X i ω < ∑ i : Fin n, μ[X i] - t} ⊆
        {ω : Ω | t ≤ ∑ i : Fin n, -(X i ω - m i)} := by
      intro ω hω
      simp only [m, Set.mem_ofPred_eq, neg_sub, Finset.sum_sub_distrib] at hω ⊢
      linarith
    refine (measureReal_mono h_sub).trans (h_step.trans_eq ?_)
    congr 1
    have hc0 : (c0 : ℝ) = 1 / 4 := by
      simp [c0]
      norm_num
    have h_sum_c : (2 * (↑(∑ _i : Fin n, c0) : ℝ)) = (n : ℝ) / 2 := by
      push_cast
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc0]
      ring
    rw [h_sum_c]
    ring

/-- Single-coordinate Hoeffding moment-generating function bound
$(1 - p) e^{-s p} + p e^{s (1 - p)} \le e^{s^2 / 8}$ for $p \in [0, 1]$, obtained by
instantiating `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` on a two-point Bernoulli
probability measure. -/
private theorem bernoulli_mgf_le {p : ℝ} (hp : p ∈ Set.Icc 0 1) (s : ℝ) :
    (1 - p) * Real.exp (-s * p) + p * Real.exp (s * (1 - p)) ≤ Real.exp (s ^ 2 / 8) := by
  let μ : Measure ℝ :=
    ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) + ENNReal.ofReal p • Measure.dirac (1 : ℝ)
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have hμ_prob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.ofReal_add h1p hp.1]
    ring_nf
    exact ENNReal.ofReal_one
  let X : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) id
  have hX_meas : Measurable X := measurable_id.indicator measurableSet_Icc
  have hX_bdd : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1 := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    unfold X Set.indicator
    split_ifs with hω
    · exact hω
    · exact ⟨le_rfl, zero_le_one⟩
  have hX0 : X 0 = 0 := by simp [X]
  have hX1 : X 1 = 1 := by simp [X]
  have h_subG := hasSubgaussianMGF_of_mem_Icc (μ := μ) hX_meas.aemeasurable hX_bdd
  have h_int_X : Integrable X μ := Integrable.of_mem_Icc 0 1 hX_meas.aemeasurable hX_bdd
  have h_mean : μ[X] = p := by
    have h_int1 : Integrable X (ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ)) :=
      h_int_X.left_of_add_measure
    have h_int2 : Integrable X (ENNReal.ofReal p • Measure.dirac (1 : ℝ)) :=
      h_int_X.right_of_add_measure
    rw [integral_add_measure h_int1 h_int2, integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ hX_meas.stronglyMeasurable,
      integral_dirac' _ _ hX_meas.stronglyMeasurable,
      ENNReal.toReal_ofReal h1p, ENNReal.toReal_ofReal hp.1, hX0, hX1]
    ring
  have h_mgf_le := h_subG.mgf_le s
  have h_int_exp := h_subG.integrable_exp_mul s
  have h_exp_meas : Measurable (fun ω ↦ Real.exp (s * (X ω - μ[X]))) := by fun_prop
  have h_mgf_eq : mgf (fun ω ↦ X ω - μ[X]) μ s =
      (1 - p) * Real.exp (-s * p) + p * Real.exp (s * (1 - p)) := by
    unfold mgf
    rw [integral_add_measure h_int_exp.left_of_add_measure h_int_exp.right_of_add_measure,
      integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ h_exp_meas.stronglyMeasurable,
      integral_dirac' _ _ h_exp_meas.stronglyMeasurable,
      ENNReal.toReal_ofReal h1p, ENNReal.toReal_ofReal hp.1, hX0, hX1, h_mean]
    simp [smul_eq_mul]
  rw [h_mgf_eq] at h_mgf_le
  refine h_mgf_le.trans_eq ?_
  have hc0 : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by simp; norm_num
  rw [hc0]; ring_nf

private theorem qaryExpect_exp_hammingNorm_le {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    [Nontrivial F] {p : ℝ} (hp : p ∈ Set.Icc 0 1) (s : ℝ) :
    qaryExpect (F := F) p (fun z : Fin n → F ↦ Real.exp (s * ((hammingNorm z : ℝ) - p * n))) ≤
      Real.exp (n * s ^ 2 / 8) := by
  let ind : F → ℝ := fun a ↦ if a = 0 then 0 else 1
  have h_ham : ∀ z : Fin n → F, (hammingNorm z : ℝ) = ∑ i : Fin n, ind (z i) := by
    intro z
    rw [hammingNorm, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [ind]; split_ifs <;> simp
  have h_prod : ∀ z : Fin n → F,
      qaryNoisyWeight p z * Real.exp (s * ((hammingNorm z : ℝ) - p * n)) =
        ∏ i : Fin n, (qaryCoordWeight p (z i) * Real.exp (s * (ind (z i) - p))) := by
    intro z
    rw [Finset.prod_mul_distrib, ← qaryNoisyWeight_def, ← Real.exp_sum, h_ham]
    congr 2; simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  unfold qaryExpect
  simp_rw [h_prod]
  rw [← Fintype.prod_sum
    (f := fun (_ : Fin n) (a : F) ↦ qaryCoordWeight p a * Real.exp (s * (ind a - p))),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h_coord : (∑ a : F, qaryCoordWeight p a * Real.exp (s * (ind a - p))) =
      (1 - p) * Real.exp (-s * p) + p * Real.exp (s * (1 - p)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), qaryCoordWeight_zero]
    have h0 : ind (0 : F) = 0 := by simp [ind]
    rw [h0]
    have h_erase :
        (∑ a ∈ Finset.univ.erase (0 : F), qaryCoordWeight p a * Real.exp (s * (ind a - p))) =
          ∑ _a ∈ Finset.univ.erase (0 : F),
            (p / ((Fintype.card F : ℝ) - 1)) * Real.exp (s * (1 - p)) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
      rw [qaryCoordWeight_of_ne_zero p ha0]
      simp only [ind, ha0, ↓reduceIte]
    rw [h_erase, Finset.sum_const, nsmul_eq_mul, card_univ_erase_zero_real,
      ← mul_assoc, mul_div_cancel₀ _ (card_sub_one_ne_zero (F := F))]
    simp
  have h_coord_nonneg : 0 ≤ ∑ a : F, qaryCoordWeight p a * Real.exp (s * (ind a - p)) :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg (qaryCoordWeight_nonneg hp a) (Real.exp_nonneg _)
  calc
    (∑ a : F, qaryCoordWeight p a * Real.exp (s * (ind a - p))) ^ n
      ≤ (Real.exp (s ^ 2 / 8)) ^ n := by
        rw [h_coord]
        exact pow_le_pow_left₀ (by rw [← h_coord]; exact h_coord_nonneg) (bernoulli_mgf_le hp s) n
    _ = Real.exp (n * s ^ 2 / 8) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

/-- Upper-tail Hoeffding concentration bound for the Hamming weight of a $q$-ary $p$-noisy
word: $\Pr_{z \sim p}[\mathrm{wt}(z) \ge p n + t] \le e^{-2 t^2 / n}$. -/
theorem qaryProb_hammingNorm_ge_le {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F]
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    qaryProb (F := F) p {z : Fin n → F | p * n + t ≤ (hammingNorm z : ℝ)} ≤
      Real.exp (-2 * t ^ 2 / n) := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, zero_add, div_zero, Real.exp_zero]
    exact qaryProb_le_one hp _
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    let s : ℝ := 4 * t / n
    have hs : 0 ≤ s := div_nonneg (by linarith) hn_pos.le
    let S : Set (Fin n → F) := {z : Fin n → F | p * n + t ≤ (hammingNorm z : ℝ)}
    have h_markov :
        Real.exp (s * t) * qaryProb (F := F) p S ≤
          qaryExpect (F := F) p
            (fun z : Fin n → F ↦ Real.exp (s * ((hammingNorm z : ℝ) - p * n))) := by
      rw [← qaryExpect_charFun_eq_qaryProb, ← qaryExpect_const_mul]
      refine qaryExpect_mono hp fun z ↦ ?_
      by_cases hz : z ∈ S
      · simp only [charFun, hz, ↓reduceIte, mul_one]
        simp only [S, Set.mem_ofPred_eq] at hz
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hs)
      · simp only [charFun, hz, ↓reduceIte, mul_zero]
        exact Real.exp_nonneg _
    have h_bound := h_markov.trans (qaryExpect_exp_hammingNorm_le (F := F) hp s)
    rw [mul_comm, ← le_div_iff₀ (Real.exp_pos (s * t)), ← Real.exp_sub] at h_bound
    refine h_bound.trans_eq ?_
    congr 1
    dsimp [s]
    field_simp [hn_pos.ne']
    ring

/-- Strict upper-tail Hoeffding concentration bound for the Hamming weight of a $q$-ary $p$-noisy
word: $\Pr_{z \sim p}[\mathrm{wt}(z) > p n + t] \le e^{-2 t^2 / n}$. -/
theorem qaryProb_hammingNorm_gt_le {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F]
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    qaryProb (F := F) p {z : Fin n → F | p * n + t < (hammingNorm z : ℝ)} ≤
      Real.exp (-2 * t ^ 2 / n) := by
  classical
  refine (Finset.sum_le_sum fun z _ ↦ ?_).trans (qaryProb_hammingNorm_ge_le hp ht)
  split_ifs with h1 h2
  · exact le_rfl
  · simp only [Set.mem_ofPred_eq] at h1 h2
    exact False.elim (h2 (le_of_lt h1))
  · exact qaryNoisyWeight_nonneg hp z
  · exact le_rfl

/-- Concentration bound under noise parameter $p - n^{-1/4} \in [0, 1]$: a random word has
Hamming weight at most $p n$ with probability at least $1 - e^{-2 \sqrt{n}}$. -/
theorem qaryProb_hammingNorm_le_sub_pow_quarter {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    [Nontrivial F] {p : ℝ} (hp : (p - (n : ℝ) ^ (-(1 / 4 : ℝ))) ∈ Set.Icc 0 1) :
    1 - Real.exp (-2 * √(n : ℝ)) ≤
      qaryProb (F := F) (p - (n : ℝ) ^ (-(1 / 4 : ℝ)))
        {z : Fin n → F | (hammingNorm z : ℝ) ≤ p * n} := by
  classical
  let p' : ℝ := p - (n : ℝ) ^ (-(1 / 4 : ℝ))
  let t : ℝ := (n : ℝ) ^ (-(1 / 4 : ℝ)) * n
  have ht : 0 ≤ t := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (Nat.cast_nonneg n)
  have h_compl :
      qaryProb (F := F) p' {z : Fin n → F | (hammingNorm z : ℝ) ≤ p * n} +
        qaryProb (F := F) p' {z : Fin n → F | p' * n + t < (hammingNorm z : ℝ)} = 1 := by
    unfold qaryProb
    rw [← Finset.sum_add_distrib, ← sum_qaryNoisyWeight_eq_one (F := F) (n := n) p']
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have h_eq : p' * n + t = p * n := by dsimp [p', t]; ring
    rw [h_eq]
    by_cases hz : (hammingNorm z : ℝ) ≤ p * n
    · have hnot : ¬(p * n < (hammingNorm z : ℝ)) := not_lt.mpr hz
      simp [hz, hnot]
    · have hlt : p * n < (hammingNorm z : ℝ) := lt_of_not_ge hz
      simp [hz, hlt]
  have h_tail := qaryProb_hammingNorm_gt_le (F := F) (n := n) hp ht
  have h_exp : -2 * t ^ 2 / (n : ℝ) = -2 * √(n : ℝ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [t]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      dsimp [t]
      rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]
      have h_pow : (n : ℝ) ^ (-(1 / 4 : ℝ) * (2 : ℕ)) * (n : ℝ) ^ 2 / (n : ℝ) =
          (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : (-(1 / 4 : ℝ) * (2 : ℕ) : ℝ) = -(1 / 2 : ℝ) := by norm_num
        rw [h1, mul_div_assoc]
        have h2 : (n : ℝ) ^ 2 / (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one, sq, mul_div_cancel_right₀ _ hn_pos.ne']
        rw [h2, ← Real.rpow_add hn_pos]
        norm_num
      rw [mul_div_assoc, h_pow]
  rw [h_exp] at h_tail
  linarith

/-! ### Section 2.3 & Section 3: Monotonicity, Boundary Sensitivity $h_f$, and $\Delta_f$ -/

/-- A function $f : F^n \to \{0, 1\}$ (represented with values in $\mathbb{R}$) is *monotone
decreasing* if $f(z) \in \{0, 1\}$ for all $z$ and replacing any zero coordinate by a non-zero
element cannot increase $f$: $f(z a_i) \le f(z 0_i)$ for all $a \neq 0$. -/
def IsMonotoneDecreasing {n : ℕ} [Zero F] (f : (Fin n → F) → ℝ) : Prop :=
  (∀ z, f z = 0 ∨ f z = 1) ∧
    ∀ (i : Fin n) (z : Fin n → F) (a : F),
      a ≠ 0 → f (Function.update z i a) ≤ f (Function.update z i 0)

theorem isMonotoneDecreasing_def {n : ℕ} [Zero F] (f : (Fin n → F) → ℝ) :
    IsMonotoneDecreasing f =
      ((∀ z, f z = 0 ∨ f z = 1) ∧
        ∀ (i : Fin n) (z : Fin n → F) (a : F),
          a ≠ 0 → f (Function.update z i a) ≤ f (Function.update z i 0)) :=
  rfl

@[simp, grind =]
theorem isMonotoneDecreasing_iff {n : ℕ} [Zero F] {f : (Fin n → F) → ℝ} :
    IsMonotoneDecreasing f ↔
      (∀ z, f z = 0 ∨ f z = 1) ∧
        ∀ (i : Fin n) (z : Fin n → F) (a : F),
          a ≠ 0 → f (Function.update z i a) ≤ f (Function.update z i 0) :=
  Iff.rfl

theorem IsMonotoneDecreasing.eq_zero_or_one {n : ℕ} [Zero F] {f : (Fin n → F) → ℝ}
    (hf : IsMonotoneDecreasing f) (z : Fin n → F) :
    f z = 0 ∨ f z = 1 :=
  hf.1 z

theorem IsMonotoneDecreasing.nonneg {n : ℕ} [Zero F] {f : (Fin n → F) → ℝ}
    (hf : IsMonotoneDecreasing f) (z : Fin n → F) :
    0 ≤ f z := by
  rcases hf.eq_zero_or_one z with h | h <;> linarith

theorem IsMonotoneDecreasing.le_one {n : ℕ} [Zero F] {f : (Fin n → F) → ℝ}
    (hf : IsMonotoneDecreasing f) (z : Fin n → F) :
    f z ≤ 1 := by
  rcases hf.eq_zero_or_one z with h | h <;> linarith

theorem IsMonotoneDecreasing.update_le {n : ℕ} [Zero F] {f : (Fin n → F) → ℝ}
    (hf : IsMonotoneDecreasing f) (i : Fin n) (z : Fin n → F) {a : F} (ha : a ≠ 0) :
    f (Function.update z i a) ≤ f (Function.update z i 0) :=
  hf.2 i z a ha

theorem IsMonotoneDecreasing.snoc {n : ℕ} [Zero F] {f : (Fin (n + 1) → F) → ℝ}
    (hf : IsMonotoneDecreasing f) (b : F) :
    IsMonotoneDecreasing (fun x : Fin n → F ↦ f (Fin.snoc x b)) := by
  refine ⟨fun x ↦ hf.eq_zero_or_one (Fin.snoc x b), fun i x a ha ↦ ?_⟩
  dsimp
  rw [Fin.snoc_update, Fin.snoc_update]
  exact hf.update_le i.castSucc (Fin.snoc x b) ha

/-- The coordinate boundary sensitivity $h_f(z)$ of $f : F^n \to \{0, 1\}$ at $z \in F^n$:
when $f(z) = 1$, the number of coordinates $i \in [n]$ such that $z_i = 0$ and
$f(z a_i) = 0$ for some $a \in F \setminus \{0\}$; and $0$ otherwise. -/
noncomputable def boundaryCount {n : ℕ} [Zero F]
    (f : (Fin n → F) → ℝ) (z : Fin n → F) : ℕ :=
  @ite ℕ (f z = 1) (Classical.dec (f z = 1))
    (@Finset.filter (Fin n)
      (fun i : Fin n ↦ z i = 0 ∧ ∃ a : F, a ≠ 0 ∧ f (Function.update z i a) = 0)
      (Classical.decPred _) Finset.univ).card
    0

theorem boundaryCount_def {n : ℕ} [Zero F]
    (f : (Fin n → F) → ℝ) (z : Fin n → F) :
    boundaryCount f z =
      @ite ℕ (f z = 1) (Classical.dec (f z = 1))
        (@Finset.filter (Fin n)
          (fun i : Fin n ↦ z i = 0 ∧ ∃ a : F, a ≠ 0 ∧ f (Function.update z i a) = 0)
          (Classical.decPred _) Finset.univ).card
        0 :=
  rfl

theorem boundaryCount_of_ne_one {n : ℕ} [Zero F]
    {f : (Fin n → F) → ℝ} {z : Fin n → F} (hz : f z ≠ 1) :
    boundaryCount f z = 0 := by
  simp [boundaryCount, hz]

theorem boundaryCount_of_eq_one {n : ℕ} [Zero F]
    {f : (Fin n → F) → ℝ} {z : Fin n → F} (hz : f z = 1) :
    boundaryCount f z =
      (@Finset.filter (Fin n)
        (fun i : Fin n ↦ z i = 0 ∧ ∃ a : F, a ≠ 0 ∧ f (Function.update z i a) = 0)
        (Classical.decPred _) Finset.univ).card := by
  simp [boundaryCount, hz]

/-- The minimum non-zero value $\Delta_f = \min \{h_f(z) : z \in F^n,\; h_f(z) \neq 0\}$ of the
boundary sensitivity $h_f$. -/
noncomputable def minPosBoundary {n : ℕ} [Zero F]
    (f : (Fin n → F) → ℝ) : ℕ :=
  sInf {k : ℕ | ∃ z : Fin n → F, boundaryCount f z = k ∧ k ≠ 0}

theorem minPosBoundary_def {n : ℕ} [Zero F]
    (f : (Fin n → F) → ℝ) :
    minPosBoundary f = sInf {k : ℕ | ∃ z : Fin n → F, boundaryCount f z = k ∧ k ≠ 0} :=
  rfl

theorem minPosBoundary_le_boundaryCount {n : ℕ} [Zero F]
    {f : (Fin n → F) → ℝ} {z : Fin n → F} (hz : boundaryCount f z ≠ 0) :
    minPosBoundary f ≤ boundaryCount f z :=
  Nat.sInf_le ⟨z, rfl, hz⟩

/-! ### Section 4 & Section 2.3: Russo's Lemma over $\mathbb{F}_q$ and Fact 5 -/

private noncomputable def qaryCoordWeightDeriv [Zero F] [Fintype F] [DecidableEq F] (a : F) : ℝ :=
  if a = 0 then -1 else 1 / ((Fintype.card F : ℝ) - 1)

private theorem hasDerivAt_qaryNoisyWeight {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    (z : Fin n → F) (p : ℝ) :
    HasDerivAt (fun t ↦ qaryNoisyWeight t z)
      (∑ i : Fin n,
        (∏ j ∈ Finset.univ.erase i, qaryCoordWeight p (z j)) * qaryCoordWeightDeriv (z i)) p := by
  unfold qaryNoisyWeight
  simpa using HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun (i : Fin n) (t : ℝ) ↦ qaryCoordWeight t (z i))
    (f' := fun i : Fin n ↦ qaryCoordWeightDeriv (z i))
    (fun i _ ↦ hasDerivAt_qaryCoordWeight (z i) p)

private theorem sum_erase_prod_eq_qaryExpect_update {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    [Nontrivial F] (p : ℝ) (i : Fin n) (g : (Fin n → F) → F → ℝ) :
    (∑ z : Fin n → F,
      (∏ j ∈ Finset.univ.erase i, qaryCoordWeight p (z j)) * g (Function.update z i 0) (z i)) =
      ∑ z : Fin n → F, qaryNoisyWeight p z * ∑ b : F, g (Function.update z i 0) b := by
  have h1 : ∀ z : Fin n → F,
      (∏ j ∈ Finset.univ.erase i, qaryCoordWeight p (z j)) * g (Function.update z i 0) (z i) =
        ∑ b : F, qaryCoordWeight p b *
          (∏ j ∈ Finset.univ.erase i, qaryCoordWeight p (z j)) *
          g (Function.update z i 0) (z i) := by
    intro z
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_qaryCoordWeight_eq_one, one_mul]
  simp_rw [h1, ← Fintype.sum_prod_type']
  let e : (Fin n → F) × F ≃ (Fin n → F) × F :=
    { toFun := fun wb ↦ (Function.update wb.1 i wb.2, wb.1 i)
      invFun := fun wb ↦ (Function.update wb.1 i wb.2, wb.1 i)
      left_inv := fun ⟨w, b⟩ ↦ by simp
      right_inv := fun ⟨w, b⟩ ↦ by simp }
  rw [← Equiv.sum_comp e]
  simp only [e, Equiv.coe_fn_mk]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have h_prod : (∏ j ∈ Finset.univ.erase i, qaryCoordWeight p (Function.update z i b j)) =
      ∏ j ∈ Finset.univ.erase i, qaryCoordWeight p (z j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h_prod, Function.update_idem, Function.update_self]
  have h_w : qaryCoordWeight p (z i) * (∏ j ∈ Finset.univ.erase i, qaryCoordWeight p (z j)) =
      qaryNoisyWeight p z :=
    Finset.mul_prod_erase Finset.univ (fun j ↦ qaryCoordWeight p (z j)) (Finset.mem_univ i)
  rw [h_w]

/-- Exact derivative of the $q$-ary $p$-noisy expectation
$t \mapsto \mathbb{E}_{z \sim t}[f(z)]$. -/
theorem hasDerivAt_qaryExpect {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F]
    (f : (Fin n → F) → ℝ) (p : ℝ) :
    HasDerivAt (fun t ↦ qaryExpect t f)
      (-(1 / ((Fintype.card F : ℝ) - 1)) *
        qaryExpect p (fun z ↦
          ∑ i : Fin n, ∑ a ∈ Finset.univ.erase (0 : F),
            (f (Function.update z i 0) - f (Function.update z i a)))) p := by
  unfold qaryExpect
  have h_raw : HasDerivAt (fun t ↦ ∑ z : Fin n → F, qaryNoisyWeight t z * f z)
      (∑ z : Fin n → F,
        (∑ i : Fin n,
          (∏ j ∈ Finset.univ.erase i, qaryCoordWeight p (z j)) *
            qaryCoordWeightDeriv (z i)) * f z) p := by
    refine HasDerivAt.fun_sum (u := Finset.univ) fun z _ ↦ ?_
    simpa using (hasDerivAt_qaryNoisyWeight z p).mul_const (f z)
  refine h_raw.congr_deriv ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h_coord : ∀ i : Fin n,
      (∑ z : Fin n → F,
        (∏ j ∈ Finset.univ.erase i, qaryCoordWeight p (z j)) *
          qaryCoordWeightDeriv (z i) * f z) =
        ∑ z : Fin n → F, qaryNoisyWeight p z *
          (-(1 / ((Fintype.card F : ℝ) - 1)) *
            ∑ a ∈ Finset.univ.erase (0 : F),
              (f (Function.update z i 0) - f (Function.update z i a))) := by
    intro i
    let g : (Fin n → F) → F → ℝ := fun w b ↦
      qaryCoordWeightDeriv b * f (Function.update w i b)
    have h_lhs :
        (∑ z : Fin n → F,
          (∏ j ∈ Finset.univ.erase i, qaryCoordWeight p (z j)) *
            qaryCoordWeightDeriv (z i) * f z) =
          ∑ z : Fin n → F,
            (∏ j ∈ Finset.univ.erase i, qaryCoordWeight p (z j)) *
              g (Function.update z i 0) (z i) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      dsimp [g]
      rw [Function.update_idem, Function.update_eq_self, mul_assoc]
    rw [h_lhs, sum_erase_prod_eq_qaryExpect_update p i g]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    congr 1
    dsimp [g]
    simp_rw [Function.update_idem]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
    have h0 : qaryCoordWeightDeriv (0 : F) = -1 := by simp [qaryCoordWeightDeriv]
    rw [h0]
    have h_erase :
        (∑ a ∈ Finset.univ.erase (0 : F),
          qaryCoordWeightDeriv a * f (Function.update z i a)) =
          (1 / ((Fintype.card F : ℝ) - 1)) *
            ∑ a ∈ Finset.univ.erase (0 : F), f (Function.update z i a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp [qaryCoordWeightDeriv, Finset.ne_of_mem_erase ha]
    rw [h_erase, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      card_univ_erase_zero_real]
    have hq := card_sub_one_ne_zero (F := F)
    field_simp [hq]
    ring
  simp_rw [h_coord]
  rw [← Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Russo's lemma over $\mathbb{F}_q$: for any monotone decreasing function
$f : F^n \to \{0, 1\}$ and $p \in [0, 1]$,
$\frac{d}{dp} \mathbb{E}_{z \sim p}[f(z)] \le -\frac{1}{q - 1} \mathbb{E}_{z \sim p}[h_f(z)]$. -/
theorem russo_qary {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F]
    {f : (Fin n → F) → ℝ} (hf : IsMonotoneDecreasing f) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    deriv (fun t ↦ qaryExpect t f) p ≤
      -(1 / ((Fintype.card F : ℝ) - 1)) *
        qaryExpect p (fun z ↦ (boundaryCount f z : ℝ)) := by
  rw [(hasDerivAt_qaryExpect f p).deriv]
  have h_pt : ∀ z : Fin n → F,
      (boundaryCount f z : ℝ) ≤
        ∑ i : Fin n, ∑ a ∈ Finset.univ.erase (0 : F),
          (f (Function.update z i 0) - f (Function.update z i a)) := by
    intro z
    have h_term_nonneg : ∀ (i : Fin n) (a : F), a ∈ Finset.univ.erase (0 : F) →
        0 ≤ f (Function.update z i 0) - f (Function.update z i a) := by
      intro i a ha
      exact sub_nonneg.mpr (hf.update_le i z (Finset.ne_of_mem_erase ha))
    by_cases hz : f z = 1
    · rw [boundaryCount_of_eq_one hz, ← Finset.sum_boole]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs with hi
      · rcases hi with ⟨hzi0, a0, ha0_ne, ha0_eq⟩
        have ha0_mem : a0 ∈ Finset.univ.erase (0 : F) :=
          Finset.mem_erase.mpr ⟨ha0_ne, Finset.mem_univ a0⟩
        have h_single := Finset.single_le_sum (fun a ha ↦ h_term_nonneg i a ha) ha0_mem
        have h_upd0 : Function.update z i 0 = z := by rw [← hzi0, Function.update_eq_self]
        rw [h_upd0, hz] at h_single ⊢
        rw [ha0_eq] at h_single
        linarith
      · exact Finset.sum_nonneg fun a ha ↦ h_term_nonneg i a ha
    · rw [boundaryCount_of_ne_one hz, Nat.cast_zero]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun a ha ↦ h_term_nonneg i a ha
  have h_exp := qaryExpect_mono hp h_pt
  have h_neg : -(1 / ((Fintype.card F : ℝ) - 1)) ≤ 0 := by
    linarith [div_pos zero_lt_one (card_sub_one_pos (F := F))]
  exact mul_le_mul_of_nonpos_left h_exp h_neg

/-- Existential `HasDerivAt` form of Russo's lemma over $\mathbb{F}_q$. -/
theorem hasDerivAt_qaryExpect_le {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F]
    {f : (Fin n → F) → ℝ} (hf : IsMonotoneDecreasing f) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∃ d : ℝ, HasDerivAt (fun t ↦ qaryExpect t f) d p ∧
      d ≤ -(1 / ((Fintype.card F : ℝ) - 1)) *
        qaryExpect p (fun z ↦ (boundaryCount f z : ℝ)) :=
  ⟨_, hasDerivAt_qaryExpect f p, by
    simpa [(hasDerivAt_qaryExpect f p).deriv] using russo_qary hf hp⟩

/-- For any monotone decreasing function $f : F^n \to \{0, 1\}$, the function
$g(p) = \mathbb{E}_{z \sim p}[f(z)]$ is antitone (decreasing) on $[0, 1]$. -/
theorem antitoneOn_qaryExpect_of_isMonotoneDecreasing {n : ℕ} [Zero F] [Fintype F]
    [DecidableEq F] [Nontrivial F] {f : (Fin n → F) → ℝ} (hf : IsMonotoneDecreasing f) :
    AntitoneOn (fun p ↦ qaryExpect p f) (Set.Icc 0 1) := by
  have h_diff : ∀ p : ℝ, DifferentiableAt ℝ (fun t ↦ qaryExpect t f) p :=
    fun p ↦ (hasDerivAt_qaryExpect f p).differentiableAt
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (Differentiable.continuous h_diff).continuousOn (fun p hp ↦ (h_diff p).differentiableWithinAt)
    fun p hp ↦ ?_
  have hp_icc : p ∈ Set.Icc (0 : ℝ) 1 := interior_subset hp
  refine (russo_qary hf hp_icc).trans ?_
  have h_nonneg : 0 ≤ qaryExpect p (fun z ↦ (boundaryCount f z : ℝ)) :=
    qaryExpect_nonneg hp_icc fun z ↦ Nat.cast_nonneg _
  have hq : 0 ≤ 1 / ((Fintype.card F : ℝ) - 1) :=
    div_nonneg zero_le_one (le_of_lt (card_sub_one_pos (F := F)))
  linarith [mul_nonneg hq h_nonneg]

/-- The reversed coordinate inequality $f(z 0_i) \le f(z a_i)$ for all $a \neq 0$. -/
def IsLiteralLine197Monotone {n : ℕ} [Zero F] (f : (Fin n → F) → ℝ) : Prop :=
  (∀ z, f z = 0 ∨ f z = 1) ∧
    ∀ (i : Fin n) (z : Fin n → F) (a : F),
      a ≠ 0 → f (Function.update z i 0) ≤ f (Function.update z i a)

/-- Under the reversed coordinate inequality $f(z 0_i) \le f(z a_i)$, antitonicity of
$p \mapsto \mathbb{E}_{z \sim p}[f(z)]$ fails because $f(z) = \mathbb{1}_{z_0 \neq 0}$ on
$\mathbb{F}_2^1$ satisfies $f(z 0_0) = 0 \le 1 = f(z 1_0)$ while
$\mathbb{E}_{z \sim p}[f(z)] = p$ is strictly increasing on $[0, 1]$. -/
theorem exists_isLiteralLine197Monotone_not_antitoneOn :
    ∃ f : (Fin 1 → ZMod 2) → ℝ,
      IsLiteralLine197Monotone f ∧ ¬AntitoneOn (fun p ↦ qaryExpect p f) (Set.Icc 0 1) := by
  let f : (Fin 1 → ZMod 2) → ℝ := fun z ↦ if z 0 = 0 then 0 else 1
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro z; dsimp [f]; split_ifs <;> simp
  · intro i z a ha; fin_cases i; dsimp [f]; simp [ha]
  · intro h_anti
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h_le := h_anti h0 h1 zero_le_one
    have h_zero_val : qaryExpect 0 f = 0 := by
      unfold qaryExpect qaryNoisyWeight
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      rw [Fin.prod_univ_one]
      by_cases hz : z 0 = 0 <;> simp [f, qaryCoordWeight, hz]
    have h_one_val : qaryExpect 1 f = 1 := by
      have h_eq : qaryExpect 1 f = ∑ z : Fin 1 → ZMod 2, qaryNoisyWeight 1 z := by
        unfold qaryExpect
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        unfold qaryNoisyWeight
        rw [Fin.prod_univ_one]
        by_cases hz : z 0 = 0 <;> simp [f, qaryCoordWeight, hz]
      rw [h_eq, sum_qaryNoisyWeight_eq_one]
    linarith

/-! ### Section 3: Talagrand's $\mathbb{F}_q^n$ Isoperimetric Inequality (Theorems 7 and 8) -/

private theorem boundaryCount_snoc_of_ne_zero {n : ℕ} [Zero F]
    (f : (Fin (n + 1) → F) → ℝ) (x : Fin n → F) {b : F} (hb : b ≠ 0) :
    boundaryCount f (Fin.snoc x b) =
      boundaryCount (fun y : Fin n → F ↦ f (Fin.snoc y b)) x := by
  let zb : Fin (n + 1) → F := Fin.snoc x b
  let fb : (Fin n → F) → ℝ := fun y ↦ f (Fin.snoc y b)
  change boundaryCount f zb = boundaryCount fb x
  by_cases hfx : f zb = 1
  · have hfx' : fb x = 1 := hfx
    rw [boundaryCount_of_eq_one hfx, boundaryCount_of_eq_one hfx']
    let P : Fin (n + 1) → Prop := fun i ↦
      zb i = 0 ∧ ∃ a : F, a ≠ 0 ∧ f (Function.update zb i a) = 0
    let Q : Fin n → Prop := fun j ↦
      x j = 0 ∧ ∃ a : F, a ≠ 0 ∧ fb (Function.update x j a) = 0
    have h_map :
        @Finset.filter (Fin (n + 1)) P (Classical.decPred P) Finset.univ =
          (@Finset.filter (Fin n) Q (Classical.decPred Q) Finset.univ).map Fin.castSuccEmb := by
      ext i
      cases i using Fin.lastCases with
      | last =>
        simp [P, zb, hb]
      | cast j =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, P, Q, zb, fb,
          Fin.snoc_castSucc, Fin.snoc_update]
    rw [h_map, Finset.card_map]
  · have hfx' : fb x ≠ 1 := hfx
    rw [boundaryCount_of_ne_one hfx, boundaryCount_of_ne_one hfx']

private theorem boundaryCount_snoc_zero {n : ℕ} [Zero F]
    [Nontrivial F] {f : (Fin (n + 1) → F) → ℝ} (hf : IsMonotoneDecreasing f) (x : Fin n → F) :
    (boundaryCount f (Fin.snoc x (0 : F)) : ℝ) =
      (boundaryCount (fun y : Fin n → F ↦ f (Fin.snoc y (0 : F))) x : ℝ) +
        (f (Fin.snoc x (0 : F)) -
          @ite ℝ (∃ a : F, a ≠ 0 ∧ f (Fin.snoc x a) = 0)
            (Classical.dec _) 0 1) := by
  let z0 : Fin (n + 1) → F := Fin.snoc x 0
  let f0 : (Fin n → F) → ℝ := fun y ↦ f (Fin.snoc y 0)
  change (boundaryCount f z0 : ℝ) = (boundaryCount f0 x : ℝ) + _
  let P : Fin (n + 1) → Prop := fun i ↦
    z0 i = 0 ∧ ∃ a : F, a ≠ 0 ∧ f (Function.update z0 i a) = 0
  let Q : Fin n → Prop := fun j ↦
    x j = 0 ∧ ∃ a : F, a ≠ 0 ∧ f0 (Function.update x j a) = 0
  by_cases hfx : f z0 = 1
  · have hfx' : f0 x = 1 := hfx
    rw [boundaryCount_of_eq_one hfx, boundaryCount_of_eq_one hfx', hfx]
    by_cases h_last : ∃ a : F, a ≠ 0 ∧ f (Fin.snoc x a) = 0
    · simp only [h_last, ↓reduceIte, sub_zero]
      have h_ins :
          @Finset.filter (Fin (n + 1)) P (Classical.decPred P) Finset.univ =
            insert (Fin.last n)
              ((@Finset.filter (Fin n) Q (Classical.decPred Q) Finset.univ).map
                Fin.castSuccEmb) := by
        ext i
        cases i using Fin.lastCases with
        | last =>
          simp [P, z0, Fin.update_snoc_last, h_last]
        | cast j =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.castSucc_ne_last, false_or, Finset.mem_map, Fin.castSuccEmb_apply,
            Fin.castSucc_inj, exists_eq_right, P, Q, z0, f0, Fin.snoc_castSucc, Fin.snoc_update]
      have h_not_mem :
          Fin.last n ∉
            (@Finset.filter (Fin n) Q (Classical.decPred Q) Finset.univ).map Fin.castSuccEmb := by
        simp [Fin.castSucc_ne_last]
      rw [h_ins, Finset.card_insert_of_notMem h_not_mem, Finset.card_map, Nat.cast_add,
        Nat.cast_one]
    · simp only [h_last, ↓reduceIte, sub_self, add_zero]
      congr 1
      have h_map :
          @Finset.filter (Fin (n + 1)) P (Classical.decPred P) Finset.univ =
            (@Finset.filter (Fin n) Q (Classical.decPred Q) Finset.univ).map Fin.castSuccEmb := by
        ext i
        cases i using Fin.lastCases with
        | last =>
          simp [P, z0, Fin.update_snoc_last, h_last]
        | cast j =>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right, P, Q, z0, f0,
            Fin.snoc_castSucc, Fin.snoc_update]
      rw [h_map, Finset.card_map]
  · have hfx' : f0 x ≠ 1 := hfx
    have hfx0 : f z0 = 0 := (hf.eq_zero_or_one z0).resolve_right hfx
    rw [boundaryCount_of_ne_one hfx, boundaryCount_of_ne_one hfx', hfx0]
    by_cases h_last : ∃ a : F, a ≠ 0 ∧ f (Fin.snoc x a) = 0
    · simp [h_last]
    · obtain ⟨a, ha⟩ := exists_ne (0 : F)
      have h_le : f (Fin.snoc x a) ≤ f z0 := by
        have := hf.update_le (Fin.last n) z0 ha
        simpa [z0, Fin.update_snoc_last] using this
      have hfa0 : f (Fin.snoc x a) = 0 :=
        le_antisymm (h_le.trans_eq hfx0) (hf.nonneg (Fin.snoc x a))
      exact False.elim (h_last ⟨a, ha, hfa0⟩)

/-- Variance decomposition inequality for the inductive step of Talagrand's $\mathbb{F}_q^n$
isoperimetric inequality. -/
private theorem variance_snoc_le {S : Finset F} {q1 : ℝ} (hq1 : (S.card : ℝ) = q1)
    (hq1_pos : 0 < q1) {p E0 Emin : ℝ} (hp : p ∈ Set.Icc 0 1) {Ea : F → ℝ}
    (h_le0 : ∀ a ∈ S, Ea a ≤ E0) (h_min : ∀ a ∈ S, Emin ≤ Ea a) :
    let E := (1 - p) * E0 + (p / q1) * ∑ a ∈ S, Ea a
    E * (1 - E) ≤
      (1 - p) * (E0 * (1 - E0)) + (p / q1) * (∑ a ∈ S, Ea a * (1 - Ea a)) +
        (E0 - Emin) ^ 2 := by
  intro E
  have h_sum_sq :
      ∑ a ∈ S, (E0 - Ea a) ^ 2 =
        q1 * E0 ^ 2 - 2 * E0 * (∑ a ∈ S, Ea a) + ∑ a ∈ S, Ea a ^ 2 := by
    have h_exp : ∀ a : F, (E0 - Ea a) ^ 2 = E0 ^ 2 - (2 * E0 * Ea a - Ea a ^ 2) :=
      fun a ↦ by ring
    simp_rw [h_exp, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hq1,
      ← Finset.mul_sum]
    ring
  have h_sum_var :
      ∑ a ∈ S, Ea a * (1 - Ea a) = (∑ a ∈ S, Ea a) - ∑ a ∈ S, Ea a ^ 2 := by
    have h_exp : ∀ a : F, Ea a * (1 - Ea a) = Ea a - Ea a ^ 2 := fun a ↦ by ring
    simp_rw [h_exp, Finset.sum_sub_distrib]
  have h_id :
      E * (1 - E) -
        ((1 - p) * (E0 * (1 - E0)) + (p / q1) * (∑ a ∈ S, Ea a * (1 - Ea a))) =
        (p / q1) * (∑ a ∈ S, (E0 - Ea a) ^ 2) -
          p ^ 2 * (E0 - (∑ a ∈ S, Ea a) / q1) ^ 2 := by
    dsimp [E]
    rw [h_sum_var, h_sum_sq]
    have hq_ne : q1 ≠ 0 := hq1_pos.ne'
    field_simp [hq_ne]
    ring
  have h_term_le : ∀ a ∈ S, (E0 - Ea a) ^ 2 ≤ (E0 - Emin) ^ 2 := by
    intro a ha
    have h1 : 0 ≤ E0 - Ea a := sub_nonneg.mpr (h_le0 a ha)
    have h2 : E0 - Ea a ≤ E0 - Emin := sub_le_sub_left (h_min a ha) E0
    nlinarith
  have h_sum_le : (p / q1) * (∑ a ∈ S, (E0 - Ea a) ^ 2) ≤ (E0 - Emin) ^ 2 := by
    calc
      (p / q1) * (∑ a ∈ S, (E0 - Ea a) ^ 2)
        ≤ (p / q1) * (∑ _a ∈ S, (E0 - Emin) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_term_le)
            (div_nonneg hp.1 hq1_pos.le)
      _ = p * (E0 - Emin) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, hq1]
          have hq_ne : q1 ≠ 0 := hq1_pos.ne'
          field_simp [hq_ne]
      _ ≤ 1 * (E0 - Emin) ^ 2 :=
          mul_le_mul_of_nonneg_right hp.2 (sq_nonneg _)
      _ = (E0 - Emin) ^ 2 := one_mul _
  have h_nonneg : 0 ≤ p ^ 2 * (E0 - (∑ a ∈ S, Ea a) / q1) ^ 2 := by positivity
  linarith

/-- Finite Cauchy-Schwarz lower bound for the expected square root of $h_{f_0} + f^-$ under the
$q$-ary $p$-noisy distribution. -/
private theorem qaryExpect_sqrt_add_ge {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F]
    {p : ℝ} (hp : p ∈ Set.Icc 0 1) {h0 fminus : (Fin n → F) → ℝ}
    (hh0 : ∀ x, 0 ≤ h0 x) (hfm : ∀ x, fminus x = 0 ∨ fminus x = 1)
    (h_half : qaryExpect p (fun x ↦ √(h0 x)) ≤ 1 / 2) :
    qaryExpect p (fun x ↦ √(h0 x)) + (qaryExpect p fminus) ^ 2 / 2 ≤
      qaryExpect p (fun x ↦ √(h0 x + fminus x)) := by
  have hfm_nonneg : ∀ x, 0 ≤ fminus x := by intro x; rcases hfm x with h | h <;> linarith
  have hfm_le_one : ∀ x, fminus x ≤ 1 := by intro x; rcases hfm x with h | h <;> linarith
  have h_diff_nonneg : ∀ x, 0 ≤ √(h0 x + fminus x) - √(h0 x) := by
    intro x
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt (le_add_of_nonneg_right (hfm_nonneg x)))
  have h_sum_nonneg : ∀ x, 0 ≤ √(h0 x + fminus x) + √(h0 x) :=
    fun x ↦ add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let u : (Fin n → F) → ℝ := fun x ↦
    √(qaryNoisyWeight p x) * √(√(h0 x + fminus x) - √(h0 x))
  let v : (Fin n → F) → ℝ := fun x ↦
    √(qaryNoisyWeight p x) * √(√(h0 x + fminus x) + √(h0 x))
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → F)) u v
  have h_uv : (∑ x : Fin n → F, u x * v x) = qaryExpect p fminus := by
    unfold qaryExpect
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [u, v]
    have hw : 0 ≤ qaryNoisyWeight p x := qaryNoisyWeight_nonneg hp x
    have h_prod :
        √(qaryNoisyWeight p x) * √(√(h0 x + fminus x) - √(h0 x)) *
          (√(qaryNoisyWeight p x) * √(√(h0 x + fminus x) + √(h0 x))) =
          qaryNoisyWeight p x *
            (√(√(h0 x + fminus x) - √(h0 x)) * √(√(h0 x + fminus x) + √(h0 x))) := by
      calc
        √(qaryNoisyWeight p x) * √(√(h0 x + fminus x) - √(h0 x)) *
            (√(qaryNoisyWeight p x) * √(√(h0 x + fminus x) + √(h0 x)))
          = (√(qaryNoisyWeight p x) * √(qaryNoisyWeight p x)) *
              (√(√(h0 x + fminus x) - √(h0 x)) * √(√(h0 x + fminus x) + √(h0 x))) := by ring
        _ = qaryNoisyWeight p x *
              (√(√(h0 x + fminus x) - √(h0 x)) * √(√(h0 x + fminus x) + √(h0 x))) := by
            rw [Real.mul_self_sqrt hw]
    rw [h_prod, ← Real.sqrt_mul (h_diff_nonneg x)]
    have h_sq_diff :
        (√(h0 x + fminus x) - √(h0 x)) * (√(h0 x + fminus x) + √(h0 x)) = fminus x := by
      have h1 : √(h0 x + fminus x) * √(h0 x + fminus x) = h0 x + fminus x :=
        Real.mul_self_sqrt (add_nonneg (hh0 x) (hfm_nonneg x))
      have h2 : √(h0 x) * √(h0 x) = h0 x := Real.mul_self_sqrt (hh0 x)
      linarith
    rw [h_sq_diff]
    rcases hfm x with h | h <;> simp [h]
  have h_u2 : (∑ x : Fin n → F, u x ^ 2) =
      qaryExpect p (fun x ↦ √(h0 x + fminus x)) - qaryExpect p (fun x ↦ √(h0 x)) := by
    rw [← qaryExpect_sub]
    unfold qaryExpect
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [u]
    rw [mul_pow, Real.sq_sqrt (qaryNoisyWeight_nonneg hp x),
      Real.sq_sqrt (h_diff_nonneg x)]
  have h_v2 : (∑ x : Fin n → F, v x ^ 2) =
      qaryExpect p (fun x ↦ √(h0 x + fminus x) + √(h0 x)) := by
    unfold qaryExpect
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [v]
    rw [mul_pow, Real.sq_sqrt (qaryNoisyWeight_nonneg hp x),
      Real.sq_sqrt (h_sum_nonneg x)]
  rw [h_uv, h_u2, h_v2] at h_cs
  have h_pt_subadd : ∀ x, √(h0 x + fminus x) + √(h0 x) ≤ fminus x + 2 * √(h0 x) := by
    intro x
    rcases hfm x with h | h
    · simp only [h, add_zero, zero_add]; linarith
    · rw [h]
      have h_le : √(h0 x + 1) ≤ √(h0 x) + 1 := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ √(h0 x) + 1)]
        refine Real.sqrt_le_sqrt ?_
        have h_sq : (√(h0 x)) ^ 2 = h0 x := Real.sq_sqrt (hh0 x)
        have h_nn : 0 ≤ √(h0 x) := Real.sqrt_nonneg _
        linarith
      linarith
  have h_v2_le_two : qaryExpect p (fun x ↦ √(h0 x + fminus x) + √(h0 x)) ≤ 2 := by
    calc
      qaryExpect p (fun x ↦ √(h0 x + fminus x) + √(h0 x))
        ≤ qaryExpect p (fun x ↦ fminus x + 2 * √(h0 x)) :=
          qaryExpect_mono hp h_pt_subadd
      _ = qaryExpect p fminus + 2 * qaryExpect p (fun x ↦ √(h0 x)) := by
          rw [qaryExpect_add, qaryExpect_const_mul]
      _ ≤ 1 + 2 * (1 / 2) := by
          have h_fm_exp : qaryExpect p fminus ≤ 1 := by
            rw [← qaryExpect_const (F := F) (n := n) p 1]
            exact qaryExpect_mono hp hfm_le_one
          linarith
      _ = 2 := by norm_num
  have h_u2_nonneg :
      0 ≤ qaryExpect p (fun x ↦ √(h0 x + fminus x)) - qaryExpect p (fun x ↦ √(h0 x)) := by
    rw [← qaryExpect_sub]
    exact qaryExpect_nonneg hp h_diff_nonneg
  have h_bound :
      (qaryExpect p fminus) ^ 2 ≤
        (qaryExpect p (fun x ↦ √(h0 x + fminus x)) - qaryExpect p (fun x ↦ √(h0 x))) * 2 :=
    h_cs.trans (mul_le_mul_of_nonneg_left h_v2_le_two h_u2_nonneg)
  linarith

/-- Talagrand's $\mathbb{F}_q^n$ isoperimetric inequality for monotone decreasing functions
$f : F^n \to \{0, 1\}$ under the $q$-ary $p$-noisy distribution. -/
theorem talagrand_qary_isoperimetry {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F]
    {f : (Fin n → F) → ℝ} (hf : IsMonotoneDecreasing f) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (1 - p) / 2 * (qaryExpect p f * (1 - qaryExpect p f)) ≤
      qaryExpect p (fun z ↦ √(boundaryCount f z : ℝ)) := by
  induction n with
  | zero =>
    have h_exp : qaryExpect p f = f default := by
      unfold qaryExpect qaryNoisyWeight
      rw [Fintype.sum_unique]
      simp
    have h_zero : qaryExpect p f * (1 - qaryExpect p f) = 0 := by
      rw [h_exp]
      rcases hf.eq_zero_or_one default with h | h <;> simp [h]
    rw [h_zero, mul_zero]
    exact qaryExpect_nonneg hp fun z ↦ Real.sqrt_nonneg _
  | succ n ih =>
    by_cases hp1 : p = 1
    · subst hp1
      simp only [sub_self, zero_div, zero_mul]
      exact qaryExpect_nonneg hp fun z ↦ Real.sqrt_nonneg _
    have hp_lt_one : p < 1 := lt_of_le_of_ne hp.2 hp1
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
    by_cases h_big : (1 - p) / 2 ≤ qaryExpect p (fun z ↦ √(boundaryCount f z : ℝ))
    · have h_ef_nonneg : 0 ≤ qaryExpect p f := qaryExpect_nonneg hp hf.nonneg
      have h_ef_le_one : qaryExpect p f ≤ 1 := by
        rw [← qaryExpect_const (F := F) (n := n + 1) p 1]
        exact qaryExpect_mono hp hf.le_one
      have h_prod_le_one : qaryExpect p f * (1 - qaryExpect p f) ≤ 1 := by nlinarith
      calc
        (1 - p) / 2 * (qaryExpect p f * (1 - qaryExpect p f))
          ≤ (1 - p) / 2 * 1 :=
            mul_le_mul_of_nonneg_left h_prod_le_one (by positivity)
        _ = (1 - p) / 2 := mul_one _
        _ ≤ qaryExpect p (fun z ↦ √(boundaryCount f z : ℝ)) := h_big
    have h_small : qaryExpect p (fun z ↦ √(boundaryCount f z : ℝ)) ≤ (1 - p) / 2 :=
      le_of_not_ge h_big
    let fa : F → (Fin n → F) → ℝ := fun a x ↦ f (Fin.snoc x a)
    let Ea : F → ℝ := fun a ↦ qaryExpect p (fa a)
    let fmin : (Fin n → F) → ℝ := fun x ↦
      @ite ℝ (∃ a : F, a ≠ 0 ∧ f (Fin.snoc x a) = 0) (Classical.dec _) 0 1
    let Emin : ℝ := qaryExpect p fmin
    let fminus : (Fin n → F) → ℝ := fun x ↦ fa 0 x - fmin x
    let h0 : (Fin n → F) → ℝ := fun x ↦ (boundaryCount (fa 0) x : ℝ)
    let S : Finset F := Finset.univ.erase 0
    let q1 : ℝ := (Fintype.card F : ℝ) - 1
    have hq1_card : (S.card : ℝ) = q1 := card_univ_erase_zero_real (F := F)
    have hq1_pos : 0 < q1 := card_sub_one_pos (F := F)
    have h_fa_mono : ∀ a : F, IsMonotoneDecreasing (fa a) := fun a ↦ hf.snoc a
    have h_pt_le0 : ∀ a ∈ S, ∀ x : Fin n → F, fa a x ≤ fa 0 x := by
      intro a ha x
      have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
      have := hf.update_le (Fin.last n) (Fin.snoc x 0) ha0
      simpa [fa, Fin.update_snoc_last] using this
    have h_pt_min : ∀ a ∈ S, ∀ x : Fin n → F, fmin x ≤ fa a x := by
      intro a ha x
      have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
      dsimp [fmin, fa]
      split_ifs with h_ex
      · exact hf.nonneg (Fin.snoc x a)
      · push Not at h_ex
        rcases hf.eq_zero_or_one (Fin.snoc x a) with h0 | h1
        · exact False.elim (h_ex a ha0 h0)
        · linarith
    have h_Ea_le0 : ∀ a ∈ S, Ea a ≤ Ea 0 :=
      fun a ha ↦ qaryExpect_mono hp (h_pt_le0 a ha)
    have h_Emin_le : ∀ a ∈ S, Emin ≤ Ea a :=
      fun a ha ↦ qaryExpect_mono hp (h_pt_min a ha)
    have h_fminus_zero_or_one : ∀ x : Fin n → F, fminus x = 0 ∨ fminus x = 1 := by
      intro x
      obtain ⟨a0, ha0⟩ := exists_ne (0 : F)
      have ha0_mem : a0 ∈ S := Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a0⟩
      have h_le : fmin x ≤ fa 0 x := (h_pt_min a0 ha0_mem x).trans (h_pt_le0 a0 ha0_mem x)
      have h_fmin_01 : fmin x = 0 ∨ fmin x = 1 := by dsimp [fmin]; split_ifs <;> simp
      dsimp [fminus, fa] at h_le ⊢
      rcases hf.eq_zero_or_one (Fin.snoc x 0) with h1 | h1 <;>
        rcases h_fmin_01 with h2 | h2
      · left; linarith
      · exfalso; linarith
      · right; linarith
      · left; linarith
    have h_exp_sqrt_snoc :
        qaryExpect p (fun z ↦ √(boundaryCount f z : ℝ)) =
          (1 - p) * qaryExpect p (fun x ↦ √(h0 x + fminus x)) +
            (p / q1) * ∑ a ∈ S, qaryExpect p (fun x ↦ √(boundaryCount (fa a) x : ℝ)) := by
      rw [qaryExpect_snoc]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp; congr 2; exact boundaryCount_snoc_zero hf x
      · congr 1
        refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp; congr 3; exact boundaryCount_snoc_of_ne_zero f x (Finset.ne_of_mem_erase ha)
    have h_h0_le_half : qaryExpect p (fun x ↦ √(h0 x)) ≤ 1 / 2 := by
      have h_le_add :
          qaryExpect p (fun x ↦ √(h0 x)) ≤ qaryExpect p (fun x ↦ √(h0 x + fminus x)) := by
        refine qaryExpect_mono hp fun x ↦ Real.sqrt_le_sqrt ?_
        have h_nn : 0 ≤ fminus x := by rcases h_fminus_zero_or_one x with h | h <;> linarith
        linarith
      have h_rest_nonneg :
          0 ≤ (p / q1) * ∑ a ∈ S, qaryExpect p (fun x ↦ √(boundaryCount (fa a) x : ℝ)) := by
        refine mul_nonneg (div_nonneg hp.1 hq1_pos.le) (Finset.sum_nonneg fun a _ ↦ ?_)
        exact qaryExpect_nonneg hp fun x ↦ Real.sqrt_nonneg _
      have h_prod_le : (1 - p) * qaryExpect p (fun x ↦ √(h0 x)) ≤ (1 - p) / 2 := by
        calc
          (1 - p) * qaryExpect p (fun x ↦ √(h0 x))
            ≤ (1 - p) * qaryExpect p (fun x ↦ √(h0 x + fminus x)) :=
              mul_le_mul_of_nonneg_left h_le_add h1p_pos.le
          _ ≤ (1 - p) * qaryExpect p (fun x ↦ √(h0 x + fminus x)) +
                (p / q1) * ∑ a ∈ S, qaryExpect p (fun x ↦ √(boundaryCount (fa a) x : ℝ)) :=
              le_add_of_nonneg_right h_rest_nonneg
          _ = qaryExpect p (fun z ↦ √(boundaryCount f z : ℝ)) := h_exp_sqrt_snoc.symm
          _ ≤ (1 - p) / 2 := h_small
      exact le_of_mul_le_mul_left (by linarith) h1p_pos
    have h_cs := qaryExpect_sqrt_add_ge (F := F) hp (fun x ↦ Nat.cast_nonneg _)
      h_fminus_zero_or_one h_h0_le_half
    have h_fminus_exp : qaryExpect p fminus = Ea 0 - Emin := qaryExpect_sub p (fa 0) fmin
    rw [h_fminus_exp] at h_cs
    have h_ih0 := ih (h_fa_mono 0)
    have h_iha :
        (p / q1) * ∑ a ∈ S, (1 - p) / 2 * (Ea a * (1 - Ea a)) ≤
          (p / q1) * ∑ a ∈ S, qaryExpect p (fun x ↦ √(boundaryCount (fa a) x : ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ih (h_fa_mono a))
        (div_nonneg hp.1 hq1_pos.le)
    have h_var := variance_snoc_le hq1_card hq1_pos hp h_Ea_le0 h_Emin_le
    have h_ef_snoc : qaryExpect p f = (1 - p) * Ea 0 + (p / q1) * ∑ a ∈ S, Ea a :=
      qaryExpect_snoc p f
    rw [← h_ef_snoc] at h_var
    rw [← Finset.mul_sum] at h_iha
    rw [h_exp_sqrt_snoc]
    have h_mul0 := mul_le_mul_of_nonneg_left (add_le_add_right h_ih0 ((Ea 0 - Emin) ^ 2 / 2))
      h1p_pos.le
    have h_mul_cs := mul_le_mul_of_nonneg_left h_cs h1p_pos.le
    have h_mul_var := mul_le_mul_of_nonneg_left h_var (by positivity : 0 ≤ (1 - p) / 2)
    linarith

/-- Lower bound on the expected boundary sensitivity $\mathbb{E}_{z \sim p}[h_f(z)]$ of a monotone
decreasing function $f : F^n \to \{0, 1\}$ in terms of $\sqrt{\Delta_f}$. -/
theorem expectation_boundaryCount_ge {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F]
    {f : (Fin n → F) → ℝ} (hf : IsMonotoneDecreasing f) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (1 - p) / 2 * √(minPosBoundary f : ℝ) * (qaryExpect p f * (1 - qaryExpect p f)) ≤
      qaryExpect p (fun z ↦ (boundaryCount f z : ℝ)) := by
  classical
  let ind_pos : (Fin n → F) → ℝ := fun z ↦ if boundaryCount f z = 0 then 0 else 1
  let u : (Fin n → F) → ℝ := fun z ↦ √(qaryNoisyWeight p z) * √(boundaryCount f z : ℝ)
  let v : (Fin n → F) → ℝ := fun z ↦ √(qaryNoisyWeight p z) * ind_pos z
  have h_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → F)) u v
  have h_uv : (∑ z : Fin n → F, u z * v z) =
      qaryExpect p (fun z ↦ √(boundaryCount f z : ℝ)) := by
    unfold qaryExpect
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp [u, v, ind_pos]
    have h_mul :
        √(qaryNoisyWeight p z) * √(boundaryCount f z : ℝ) *
          (√(qaryNoisyWeight p z) * if boundaryCount f z = 0 then 0 else 1) =
          (√(qaryNoisyWeight p z) * √(qaryNoisyWeight p z)) *
            (√(boundaryCount f z : ℝ) * if boundaryCount f z = 0 then 0 else 1) := by ring
    rw [h_mul, Real.mul_self_sqrt (qaryNoisyWeight_nonneg hp z)]
    split_ifs with hz
    · simp [hz]
    · ring
  have h_u2 : (∑ z : Fin n → F, u z ^ 2) =
      qaryExpect p (fun z ↦ (boundaryCount f z : ℝ)) := by
    unfold qaryExpect
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp [u]
    rw [mul_pow, Real.sq_sqrt (qaryNoisyWeight_nonneg hp z),
      Real.sq_sqrt (Nat.cast_nonneg _)]
  have h_v2 : (∑ z : Fin n → F, v z ^ 2) = qaryExpect p ind_pos := by
    unfold qaryExpect
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp [v, ind_pos]
    rw [mul_pow, Real.sq_sqrt (qaryNoisyWeight_nonneg hp z)]
    split_ifs <;> ring
  rw [h_uv, h_u2, h_v2] at h_cs
  have h_delta_ind :
      (minPosBoundary f : ℝ) * qaryExpect p ind_pos ≤
        qaryExpect p (fun z ↦ (boundaryCount f z : ℝ)) := by
    rw [← qaryExpect_const_mul]
    refine qaryExpect_mono hp fun z ↦ ?_
    dsimp [ind_pos]
    split_ifs with hz
    · simp [hz]
    · rw [mul_one]
      exact_mod_cast minPosBoundary_le_boundaryCount hz
  have h_eh_nonneg : 0 ≤ qaryExpect p (fun z ↦ (boundaryCount f z : ℝ)) :=
    qaryExpect_nonneg hp fun z ↦ Nat.cast_nonneg _
  have h_esqrt_nonneg : 0 ≤ qaryExpect p (fun z ↦ √(boundaryCount f z : ℝ)) :=
    qaryExpect_nonneg hp fun z ↦ Real.sqrt_nonneg _
  have h_sq_le :
      (√(minPosBoundary f : ℝ) * qaryExpect p (fun z ↦ √(boundaryCount f z : ℝ))) ^ 2 ≤
        (qaryExpect p (fun z ↦ (boundaryCount f z : ℝ))) ^ 2 := by
    calc
      (√(minPosBoundary f : ℝ) * qaryExpect p (fun z ↦ √(boundaryCount f z : ℝ))) ^ 2
        = (minPosBoundary f : ℝ) * (qaryExpect p (fun z ↦ √(boundaryCount f z : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      _ ≤ (minPosBoundary f : ℝ) *
            (qaryExpect p (fun z ↦ (boundaryCount f z : ℝ)) * qaryExpect p ind_pos) :=
          mul_le_mul_of_nonneg_left h_cs (Nat.cast_nonneg _)
      _ = qaryExpect p (fun z ↦ (boundaryCount f z : ℝ)) *
            ((minPosBoundary f : ℝ) * qaryExpect p ind_pos) := by ring
      _ ≤ qaryExpect p (fun z ↦ (boundaryCount f z : ℝ)) *
            qaryExpect p (fun z ↦ (boundaryCount f z : ℝ)) :=
          mul_le_mul_of_nonneg_left h_delta_ind h_eh_nonneg
      _ = (qaryExpect p (fun z ↦ (boundaryCount f z : ℝ))) ^ 2 := (sq _).symm
  have h_sqrt_le :
      √(minPosBoundary f : ℝ) * qaryExpect p (fun z ↦ √(boundaryCount f z : ℝ)) ≤
        qaryExpect p (fun z ↦ (boundaryCount f z : ℝ)) := by
    rw [← Real.sqrt_sq h_eh_nonneg,
      ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) h_esqrt_nonneg)]
    exact Real.sqrt_le_sqrt h_sq_le
  have h_tal := mul_le_mul_of_nonneg_left (talagrand_qary_isoperimetry hf hp)
    (Real.sqrt_nonneg (minPosBoundary f : ℝ))
  linarith

end Papers.arxiv_2410_20020
