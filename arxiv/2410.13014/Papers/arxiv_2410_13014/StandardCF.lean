module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Velibor Bojković, Jovana Nikolić, Mladen
   Zekić, "A note on rational surgeries on a Hopf link", arXiv:2410.13014 (v1),
   https://arxiv.org/abs/2410.13014, DOI: https://doi.org/10.21136/CMJ.2023.0144-22. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13014/README.md.
-/

public import Papers.arxiv_2410_13014.ContinuedFraction
public import TauCeti.FieldTheory.RatFunc.Mobius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Standard Continued Fractions, Rational-Function Evaluation, and Diophantine Solutions

This module formalizes standard continued fractions of rational numbers, convergent numerators and
denominators under Khinchin's boundary convention, the rational-function continued fraction
identity over `RatFunc ℚ`, and the parametrization of integer solutions to `p x - q y = ±1` as
one-step extensions `[a₀; a₁, …, aₙ, l]`.

## Main declarations

* `IsStandardCF`, `existsUnique_isStandardCF`, `ratStandardCF`: standard continued fractions
  `[a₀; a₁, …, aₙ]` and existence and uniqueness for every `r : ℚ`.
* `cfConvNum`, `cfConvDen`, `cfLastNum`, `cfPrevNum`, `cfLastDen`, `cfPrevDen`,
  `cfLastNum_mul_cfPrevDen_sub`, `cfLast_eq_of_isStandardCF`: convergents `(pᵢ, qᵢ)`, Khinchin
  boundary values `(p_{-1}, q_{-1}) = (1, 0)`, determinant identity, and reduced-fraction matching.
* `cfRatFuncAux`, `cfRatFunc`, `cfRatFunc_eq_div`, `cfRatFunc_eq_div_of_isStandardCF`,
  `cfRatFuncUneditedAux`, `cfRatFuncUnedited`, `cfEval_append_singleton_eq_slopeValue`:
  rational-function continued fraction evaluation in `RatFunc ℚ` and integer specialization.
* `exists_cfEval_append_eq_slopeValue_of_sub_eq_one`,
  `exists_cfEval_append_eq_slopeValue_of_sub_eq_neg_one`,
  `exists_cfEval_append_eq_slopeValue_of_sub_eq_one_or_neg_one`,
  `exists_cfEval_zero_cons_append_eq_rat_div`: Diophantine solutions to `p x - q y = ±1`.

## Source correspondence

* `IsStandardCF`, `existsUnique_isStandardCF`, `ratStandardCF` ↔ `arXiv:2410.13014v1`, Section 3,
  line 379.
* `cfRatFunc`, `cfRatFunc_eq_div_of_isStandardCF` ↔ `arXiv:2410.13014v1`, Section 3, Lemma 3.3
  (`\label{lem: rat func}`, Equation (3.1) `\label{eq: rat func}`, lines 381–390).
* `exists_cfEval_append_eq_slopeValue_of_sub_eq_one`,
  `exists_cfEval_append_eq_slopeValue_of_sub_eq_neg_one` ↔ `arXiv:2410.13014v1`, Section 3,
  Lemma 3.4 (`\label{lem: int solutions}`, lines 391–396).
* `exists_cfEval_zero_cons_append_eq_rat_div` ↔ `arXiv:2410.13014v1`, Section 3, Proof of
  Corollary 3.2 (`\label{cor: sphere}`, line 399).

## Formalization Notes

In `arXiv:2410.13014v1`, Section 3, Lemma 3.3 (`\label{lem: rat func}`, line 386), the `n ≥ 1`
step is printed with a wide fraction bar `\frac{a_n + 1}{x}` (`(aₙ + 1) / x`, recorded in
`cfRatFuncUnedited`) rather than `a_n + \frac{1}{x}` (`aₙ + 1 / x`, formalized in `cfRatFunc`).

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_13014

open Matrix TauCeti
open scoped OnePoint

/-! ### 1. Standard continued fractions (`arXiv:2410.13014v1`, Section 3, line 379) -/

/-- A continued fraction `[a₀; a₁, …, aₙ]` is standard if every tail entry is positive and, when
`n ≥ 1`, its final entry satisfies `1 < aₙ`. -/
def IsStandardCF (_a₀ : ℤ) (as : List ℤ) : Prop :=
  (∀ a ∈ as, 0 < a) ∧ ∀ h : as ≠ [], 1 < as.getLast h
/-- Definitional unfolding of `IsStandardCF`. -/
theorem isStandardCF_def (a₀ : ℤ) (as : List ℤ) :
    IsStandardCF a₀ as = ((∀ a ∈ as, 0 < a) ∧ ∀ h : as ≠ [], 1 < as.getLast h) := (rfl)
/-- Logical characterization of `IsStandardCF`. -/
theorem isStandardCF_iff {a₀ : ℤ} {as : List ℤ} :
    IsStandardCF a₀ as ↔ (∀ a ∈ as, 0 < a) ∧ ∀ h : as ≠ [], 1 < as.getLast h := Iff.rfl
/-- Any single-integer continued fraction `[a₀]` (`n = 0`) is standard. -/
@[simp] theorem isStandardCF_nil (a₀ : ℤ) : IsStandardCF a₀ [] := ⟨by simp, fun h ↦ absurd rfl h⟩

/-- A two-entry continued fraction `[a₀; a₁]` is standard if and only if `1 < a₁`. -/
@[simp] theorem isStandardCF_singleton {a₀ a₁ : ℤ} : IsStandardCF a₀ [a₁] ↔ 1 < a₁ := by
  rw [isStandardCF_iff]
  refine ⟨fun h ↦ h.2 (List.cons_ne_nil a₁ []), fun ha₁ ↦ ⟨fun a ha ↦ ?_, fun _ ↦ ha₁⟩⟩
  rcases List.mem_singleton.mp ha with rfl; omega

/-- Recursive characterization of `IsStandardCF` on tails of length at least `2`. -/
theorem isStandardCF_cons_cons {a₀ a₁ a₂ : ℤ} {rest : List ℤ} :
    IsStandardCF a₀ (a₁ :: a₂ :: rest) ↔ 0 < a₁ ∧ IsStandardCF a₁ (a₂ :: rest) := by
  rw [isStandardCF_iff, isStandardCF_iff]
  refine ⟨fun ⟨hpos, hlast⟩ ↦ ⟨hpos a₁ List.mem_cons_self,
      fun a ha ↦ hpos a (List.mem_cons_of_mem a₁ ha), fun hne ↦ ?_⟩,
    fun ⟨ha₁, hpos, hlast⟩ ↦ ⟨fun a ha ↦ ?_, fun _ ↦ ?_⟩⟩
  · simpa [List.getLast_cons hne] using hlast (List.cons_ne_nil a₁ (a₂ :: rest))
  · rcases List.mem_cons.mp ha with rfl | ha' <;> [exact ha₁; exact hpos a ha']
  · have hne : a₂ :: rest ≠ [] := List.cons_ne_nil a₂ rest
    simpa [List.getLast_cons hne] using hlast hne

/-- Every tail coefficient of a standard continued fraction is strictly positive. -/
theorem IsStandardCF.pos {a₀ : ℤ} {as : List ℤ} (h : IsStandardCF a₀ as) {a : ℤ} (ha : a ∈ as) :
    0 < a := h.1 a ha
/-- Dropping the initial step of `[a₀; a₁, …]` yields a standard continued fraction `[a₁; …]`. -/
theorem IsStandardCF.tail {a₀ a₁ : ℤ} {rest : List ℤ} (h : IsStandardCF a₀ (a₁ :: rest)) :
    IsStandardCF a₁ rest := by
  cases rest with
  | nil => exact isStandardCF_nil a₁
  | cons a₂ rest' => exact (isStandardCF_cons_cons.mp h).2

/-- If `IsStandardCF a₀ (a₁ :: rest)`, then `cfEval a₁ rest` is a finite rational `q > 1`. -/
theorem exists_one_lt_cfEval_of_isStandardCF_cons {a₀ a₁ : ℤ} {rest : List ℤ}
    (hstd : IsStandardCF a₀ (a₁ :: rest)) :
    ∃ q : ℚ, 1 < q ∧ cfEval a₁ rest = (q : OnePoint ℚ) := by
  induction rest generalizing a₀ a₁ with
  | nil => exact ⟨(a₁ : ℚ), by exact_mod_cast isStandardCF_singleton.mp hstd, cfEval_nil a₁⟩
  | cons a₂ rest' ih =>
    rcases isStandardCF_cons_cons.mp hstd with ⟨ha₁, htail⟩
    rcases ih htail with ⟨q, hq1, hqeval⟩
    have hq0 : (0 : ℚ) < q := lt_trans zero_lt_one hq1
    have hinv_pos : (0 : ℚ) < q⁻¹ := inv_pos.mpr hq0
    have ha₁_one : (1 : ℚ) ≤ (a₁ : ℚ) := by exact_mod_cast ha₁
    exact ⟨q⁻¹ + (a₁ : ℚ), by linarith,
      by rw [cfEval_cons, hqeval, projInv_coe_of_ne_zero hq0.ne', projAdd_coe]⟩

private theorem cfEval_nil_ne_cons_of_isStandardCF {a₀ b₀ b₁ : ℤ} {brest : List ℤ}
    (hb : IsStandardCF b₀ (b₁ :: brest)) : cfEval a₀ [] ≠ cfEval b₀ (b₁ :: brest) := by
  intro heval
  rcases exists_one_lt_cfEval_of_isStandardCF_cons hb with ⟨q, hq1, hqeval⟩
  have hq0 : (0 : ℚ) < q := lt_trans zero_lt_one hq1
  have hinv_pos : (0 : ℚ) < q⁻¹ := inv_pos.mpr hq0
  have hinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
  rw [cfEval_nil, cfEval_cons, hqeval, projInv_coe_of_ne_zero hq0.ne', projAdd_coe,
    OnePoint.coe_eq_coe] at heval
  have h1 : b₀ < a₀ := by exact_mod_cast (by linarith : (b₀ : ℚ) < (a₀ : ℚ))
  have h2 : a₀ < b₀ + 1 := by
    exact_mod_cast (by push_cast; linarith : (a₀ : ℚ) < ((b₀ + 1 : ℤ) : ℚ))
  omega

private theorem isStandardCF_unique {a₀ b₀ : ℤ} {as bs : List ℤ}
    (ha : IsStandardCF a₀ as) (hb : IsStandardCF b₀ bs) (heval : cfEval a₀ as = cfEval b₀ bs) :
    (a₀, as) = (b₀, bs) := by
  induction as generalizing a₀ b₀ bs with
  | nil =>
    cases bs with
    | nil =>
      rw [cfEval_nil, cfEval_nil, OnePoint.coe_eq_coe, Int.cast_inj] at heval
      exact Prod.ext heval rfl
    | cons _ _ => exact absurd heval (cfEval_nil_ne_cons_of_isStandardCF hb)
  | cons a₁ arest ih =>
    cases bs with
    | nil => exact absurd heval.symm (cfEval_nil_ne_cons_of_isStandardCF ha)
    | cons b₁ brest =>
      rcases exists_one_lt_cfEval_of_isStandardCF_cons ha with ⟨qa, hqa1, hqaeval⟩
      rcases exists_one_lt_cfEval_of_isStandardCF_cons hb with ⟨qb, hqb1, hqbeval⟩
      have hqa0 : (0 : ℚ) < qa := lt_trans zero_lt_one hqa1
      have hqb0 : (0 : ℚ) < qb := lt_trans zero_lt_one hqb1
      have hinv_qa_pos : (0 : ℚ) < qa⁻¹ := inv_pos.mpr hqa0
      have hinv_qa_lt : qa⁻¹ < 1 := inv_lt_one_of_one_lt₀ hqa1
      have hinv_qb_pos : (0 : ℚ) < qb⁻¹ := inv_pos.mpr hqb0
      have hinv_qb_lt : qb⁻¹ < 1 := inv_lt_one_of_one_lt₀ hqb1
      rw [cfEval_cons, cfEval_cons, hqaeval, hqbeval, projInv_coe_of_ne_zero hqa0.ne',
        projInv_coe_of_ne_zero hqb0.ne', projAdd_coe, projAdd_coe, OnePoint.coe_eq_coe] at heval
      have hlo : -1 < a₀ - b₀ := by
        exact_mod_cast (by push_cast; linarith : ((-1 : ℤ) : ℚ) < ((a₀ - b₀ : ℤ) : ℚ))
      have hhi : a₀ - b₀ < 1 := by
        exact_mod_cast (by push_cast; linarith : ((a₀ - b₀ : ℤ) : ℚ) < ((1 : ℤ) : ℚ))
      have hab₀ : a₀ = b₀ := by omega
      subst hab₀
      have hq_eq : qa = qb := inv_inj.mp (by linarith)
      injection ih ha.tail hb.tail (by rw [hqaeval, hqbeval, hq_eq]) with h1 h2
      subst h1 h2; rfl

private def stdCFOfIntNat (p : ℤ) (q : ℕ) (hq : 0 < q) : ℤ × List ℤ :=
  if hrem : p % (q : ℤ) = 0 then (p / (q : ℤ), [])
  else
    let sub := stdCFOfIntNat (q : ℤ) (p % (q : ℤ)).toNat (by
      have hq_pos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
      have hnonneg := Int.emod_nonneg p hq_pos.ne'; omega)
    (p / (q : ℤ), sub.1 :: sub.2)
termination_by q
decreasing_by
  have hq_pos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
  have hnonneg := Int.emod_nonneg p hq_pos.ne'
  have hlt := Int.emod_lt_of_pos p hq_pos; omega

private theorem stdCFOfIntNat_spec (p : ℤ) (q : ℕ) (hq : 0 < q) :
    IsStandardCF (stdCFOfIntNat p q hq).1 (stdCFOfIntNat p q hq).2 ∧
      cfEval (stdCFOfIntNat p q hq).1 (stdCFOfIntNat p q hq).2 =
        (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ) := by
  induction q using Nat.strongRecOn generalizing p with
  | ind q ih =>
    rw [stdCFOfIntNat]
    have hq_pos : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq
    have hq_rat_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
    have hdiv_mod : (q : ℤ) * (p / (q : ℤ)) + p % (q : ℤ) = p := Int.mul_ediv_add_emod p (q : ℤ)
    split_ifs with hrem
    · refine ⟨isStandardCF_nil _, ?_⟩
      rw [cfEval_nil, OnePoint.coe_eq_coe]
      have hp_rat : (p : ℚ) = (q : ℚ) * ((p / (q : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast (by omega : p = _)
      rw [hp_rat, mul_div_cancel_left₀ _ hq_rat_pos.ne']
    · dsimp only
      have hrem_nonneg : 0 ≤ p % (q : ℤ) := Int.emod_nonneg p hq_pos.ne'
      have hrem_lt : p % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos p hq_pos
      have htoNat_pos : 0 < (p % (q : ℤ)).toNat := by omega
      have hrem_q : (((p % (q : ℤ)).toNat : ℕ) : ℚ) = ((p % (q : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hrem_nonneg
      have hrem_rat_pos : (0 : ℚ) < ((p % (q : ℤ)).toNat : ℚ) := Nat.cast_pos.mpr htoNat_pos
      rcases ih (p % (q : ℤ)).toNat (by omega) (q : ℤ) htoNat_pos with ⟨hsub_std, hsub_eval⟩
      rcases hsub_eq : stdCFOfIntNat (q : ℤ) (p % (q : ℤ)).toNat htoNat_pos with ⟨a₁, rest⟩
      rw [hsub_eq] at hsub_std hsub_eval; dsimp only at hsub_std hsub_eval ⊢
      have hquot_gt_one : (1 : ℚ) < ((q : ℤ) : ℚ) / ((p % (q : ℤ)).toNat : ℚ) := by
        rw [one_lt_div hrem_rat_pos, hrem_q]; exact_mod_cast hrem_lt
      refine ⟨?_, ?_⟩
      · cases rest with
        | nil =>
          rw [cfEval_nil, OnePoint.coe_eq_coe] at hsub_eval
          exact isStandardCF_singleton.mpr (by exact_mod_cast (by linarith : (1 : ℚ) < (a₁ : ℚ)))
        | cons a₂ rest' =>
          refine isStandardCF_cons_cons.mpr ⟨?_, hsub_std⟩
          rcases exists_one_lt_cfEval_of_isStandardCF_cons hsub_std with ⟨r₂, hr₂1, hr₂eval⟩
          have hr₂0 : (0 : ℚ) < r₂ := lt_trans zero_lt_one hr₂1
          have hinv_lt : r₂⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr₂1
          rw [cfEval_cons, hr₂eval, projInv_coe_of_ne_zero hr₂0.ne', projAdd_coe,
            OnePoint.coe_eq_coe] at hsub_eval
          exact_mod_cast (by linarith : (0 : ℚ) < (a₁ : ℚ))
      · have hq_cast : ((q : ℤ) : ℚ) = (q : ℚ) := Int.cast_natCast q
        have hsub_ne : ((q : ℤ) : ℚ) / ((p % (q : ℤ)).toNat : ℚ) ≠ 0 :=
          div_ne_zero (by rw [hq_cast]; exact hq_rat_pos.ne') hrem_rat_pos.ne'
        rw [cfEval_cons, hsub_eval, projInv_coe_of_ne_zero hsub_ne, projAdd_coe,
          OnePoint.coe_eq_coe, inv_div, hq_cast, hrem_q]
        have hp_rat : (p : ℚ) = (q : ℚ) * ((p / (q : ℤ) : ℤ) : ℚ) + ((p % (q : ℤ) : ℤ) : ℚ) := by
          exact_mod_cast hdiv_mod.symm
        rw [hp_rat]; field_simp; ring

/-- Every rational number `r : ℚ` has a unique standard continued fraction `[a₀; a₁, …, aₙ]`. -/
theorem existsUnique_isStandardCF (r : ℚ) :
    ∃! p : ℤ × List ℤ, IsStandardCF p.1 p.2 ∧ cfEval p.1 p.2 = (r : OnePoint ℚ) := by
  rcases stdCFOfIntNat_spec r.num r.den r.pos with ⟨ha_std, ha_eval⟩
  rw [Rat.num_div_den] at ha_eval
  exact ⟨stdCFOfIntNat r.num r.den r.pos, ⟨ha_std, ha_eval⟩, fun ⟨_, _⟩ ⟨hb_std, hb_eval⟩ ↦
    isStandardCF_unique hb_std ha_std (hb_eval.trans ha_eval.symm)⟩

/-- The canonical standard continued fraction `(a₀, [a₁, …, aₙ])` of a rational number `r : ℚ`. -/
noncomputable def ratStandardCF (r : ℚ) : ℤ × List ℤ := (existsUnique_isStandardCF r).choose
/-- Definitional unfolding of `ratStandardCF`. -/
theorem ratStandardCF_def (r : ℚ) : ratStandardCF r = (existsUnique_isStandardCF r).choose := (rfl)
/-- `ratStandardCF r` is a standard continued fraction. -/
@[simp] theorem isStandardCF_ratStandardCF (r : ℚ) :
    IsStandardCF (ratStandardCF r).1 (ratStandardCF r).2 :=
  (existsUnique_isStandardCF r).choose_spec.1.1
/-- Evaluating `ratStandardCF r` recovers `(r : OnePoint ℚ)`. -/
@[simp] theorem cfEval_ratStandardCF (r : ℚ) :
    cfEval (ratStandardCF r).1 (ratStandardCF r).2 = (r : OnePoint ℚ) :=
  (existsUnique_isStandardCF r).choose_spec.1.2
/-- Any standard continued fraction evaluating to `r : ℚ` equals `ratStandardCF r`. -/
theorem eq_ratStandardCF_of_isStandardCF {a₀ : ℤ} {as : List ℤ} {r : ℚ}
    (hstd : IsStandardCF a₀ as) (hcf : cfEval a₀ as = (r : OnePoint ℚ)) :
    (a₀, as) = ratStandardCF r :=
  (existsUnique_isStandardCF r).choose_spec.2 (a₀, as) ⟨hstd, hcf⟩

/-! ### 2. Convergents `(pᵢ, qᵢ)` and Khinchin determinant identity -/

/-- Numerator `pᵢ` of the `i`-th convergent `[a₀; a₁, …, aᵢ]` (`0 ≤ i ≤ n`). -/
def cfConvNum (a₀ : ℤ) (as : List ℤ) (i : ℕ) : ℤ := GenContFract.continuant (a₀ :: as.take i)
/-- Definitional unfolding of `cfConvNum`. -/
theorem cfConvNum_def (a₀ : ℤ) (as : List ℤ) (i : ℕ) :
    cfConvNum a₀ as i = GenContFract.continuant (a₀ :: as.take i) := (rfl)
/-- At `i = 0`, `cfConvNum a₀ as 0 = a₀`. -/
@[simp] theorem cfConvNum_zero (a₀ : ℤ) (as : List ℤ) : cfConvNum a₀ as 0 = a₀ := by
  simp [cfConvNum_def, GenContFract.continuant_singleton]
/-- At `i = as.length`, `cfConvNum` equals `GenContFract.continuant (a₀ :: as)`. -/
@[simp] theorem cfConvNum_length (a₀ : ℤ) (as : List ℤ) :
    cfConvNum a₀ as as.length = GenContFract.continuant (a₀ :: as) := by simp [cfConvNum_def]

/-- Denominator `qᵢ` of the `i`-th convergent `[a₀; a₁, …, aᵢ]` (`0 ≤ i ≤ n`). -/
def cfConvDen (as : List ℤ) (i : ℕ) : ℤ := GenContFract.continuant (as.take i)
/-- Definitional unfolding of `cfConvDen`. -/
theorem cfConvDen_def (as : List ℤ) (i : ℕ) :
    cfConvDen as i = GenContFract.continuant (as.take i) := (rfl)
/-- At `i = 0`, `cfConvDen as 0 = 1`. -/
@[simp] theorem cfConvDen_zero (as : List ℤ) : cfConvDen as 0 = 1 := by
  simp [cfConvDen_def, GenContFract.continuant_nil]
/-- At `i = as.length`, `cfConvDen` equals `GenContFract.continuant as`. -/
@[simp] theorem cfConvDen_length (as : List ℤ) :
    cfConvDen as as.length = GenContFract.continuant as := by simp [cfConvDen_def]

/-- Final convergent numerator `pₙ` of `[a₀; a₁, …, aₙ]`, defined as `(cfListGL a₀ as) 0 0`. -/
def cfLastNum (a₀ : ℤ) (as : List ℤ) : ℤ := (cfListGL a₀ as : Matrix (Fin 2) (Fin 2) ℤ) 0 0
/-- Definitional unfolding of `cfLastNum`. -/
theorem cfLastNum_def (a₀ : ℤ) (as : List ℤ) :
    cfLastNum a₀ as = (cfListGL a₀ as : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := (rfl)
/-- Penultimate convergent numerator `p_{n-1}` (`p_{-1} = 1` for `n = 0`). -/
def cfPrevNum (a₀ : ℤ) (as : List ℤ) : ℤ := (cfListGL a₀ as : Matrix (Fin 2) (Fin 2) ℤ) 0 1
/-- Definitional unfolding of `cfPrevNum`. -/
theorem cfPrevNum_def (a₀ : ℤ) (as : List ℤ) :
    cfPrevNum a₀ as = (cfListGL a₀ as : Matrix (Fin 2) (Fin 2) ℤ) 0 1 := (rfl)
/-- Final convergent denominator `qₙ` of `[a₀; a₁, …, aₙ]`, defined as `(cfListGL a₀ as) 1 0`. -/
def cfLastDen (a₀ : ℤ) (as : List ℤ) : ℤ := (cfListGL a₀ as : Matrix (Fin 2) (Fin 2) ℤ) 1 0
/-- Definitional unfolding of `cfLastDen`. -/
theorem cfLastDen_def (a₀ : ℤ) (as : List ℤ) :
    cfLastDen a₀ as = (cfListGL a₀ as : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := (rfl)
/-- Penultimate convergent denominator `q_{n-1}` (`q_{-1} = 0` for `n = 0`). -/
def cfPrevDen (a₀ : ℤ) (as : List ℤ) : ℤ := (cfListGL a₀ as : Matrix (Fin 2) (Fin 2) ℤ) 1 1
/-- Definitional unfolding of `cfPrevDen`. -/
theorem cfPrevDen_def (a₀ : ℤ) (as : List ℤ) :
    cfPrevDen a₀ as = (cfListGL a₀ as : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := (rfl)

/-- For `as = []` (`n = 0`), `p₀ = a₀`. -/
@[simp] theorem cfLastNum_nil (a₀ : ℤ) : cfLastNum a₀ [] = a₀ := by simp [cfLastNum_def]
/-- For `as = []` (`n = 0`), Khinchin's convention gives `p_{-1} = 1`. -/
@[simp] theorem cfPrevNum_nil (a₀ : ℤ) : cfPrevNum a₀ [] = 1 := by simp [cfPrevNum_def]
/-- For `as = []` (`n = 0`), `q₀ = 1`. -/
@[simp] theorem cfLastDen_nil (a₀ : ℤ) : cfLastDen a₀ [] = 1 := by simp [cfLastDen_def]
/-- For `as = []` (`n = 0`), Khinchin's convention gives `q_{-1} = 0`. -/
@[simp] theorem cfPrevDen_nil (a₀ : ℤ) : cfPrevDen a₀ [] = 0 := by simp [cfPrevDen_def]

/-- Expresses `cfLastNum a₀ as` as `GenContFract.continuant (a₀ :: as)`. -/
theorem cfLastNum_eq_continuant (a₀ : ℤ) (as : List ℤ) :
    cfLastNum a₀ as = GenContFract.continuant (a₀ :: as) := by
  rw [cfLastNum_def, coe_cfListGL, GenContFract.continuantMatrix_zero_zero]
/-- Expresses `cfLastDen a₀ as` as `GenContFract.continuant as`. -/
theorem cfLastDen_eq_continuant (a₀ : ℤ) (as : List ℤ) :
    cfLastDen a₀ as = GenContFract.continuant as := by
  rw [cfLastDen_def, coe_cfListGL, GenContFract.continuantMatrix_one_zero]
/-- `cfLastDen a₀ as` is independent of the head coefficient `a₀`. -/
theorem cfLastDen_congr_head (a₀ b₀ : ℤ) (as : List ℤ) : cfLastDen a₀ as = cfLastDen b₀ as := by
  rw [cfLastDen_eq_continuant, cfLastDen_eq_continuant]
/-- `cfPrevDen a₀ as` is independent of the head coefficient `a₀`. -/
theorem cfPrevDen_congr_head (a₀ b₀ : ℤ) (as : List ℤ) : cfPrevDen a₀ as = cfPrevDen b₀ as := by
  rcases as.eq_nil_or_concat with rfl | ⟨init, last, rfl⟩
  · simp
  · rw [List.concat_eq_append, cfPrevDen_def, cfPrevDen_def, coe_cfListGL, coe_cfListGL,
      ← List.cons_append, ← List.cons_append, GenContFract.continuantMatrix_one_one,
      GenContFract.continuantMatrix_one_one]
/-- `cfLastNum a₀ as` agrees with `cfConvNum a₀ as as.length`. -/
theorem cfLastNum_eq_cfConvNum (a₀ : ℤ) (as : List ℤ) :
    cfLastNum a₀ as = cfConvNum a₀ as as.length := by rw [cfLastNum_eq_continuant, cfConvNum_length]
/-- `cfLastDen a₀ as` agrees with `cfConvDen as as.length`. -/
theorem cfLastDen_eq_cfConvDen (a₀ : ℤ) (as : List ℤ) :
    cfLastDen a₀ as = cfConvDen as as.length := by rw [cfLastDen_eq_continuant, cfConvDen_length]

/-- Right-step recurrence `p_{n+1} = pₙ b + p_{n-1}` when appending `b` to `bs`. -/
theorem cfLastNum_append_singleton (a₀ : ℤ) (bs : List ℤ) (b : ℤ) :
    cfLastNum a₀ (bs ++ [b]) = cfLastNum a₀ bs * b + cfPrevNum a₀ bs := by
  rw [cfLastNum_def, cfListGL_append, cfStepsGL_cons, cfStepsGL_nil, mul_one, Units.val_mul]
  simp [Matrix.mul_apply, Fin.sum_univ_two, cfLastNum_def, cfPrevNum_def]
/-- Appending `b` shifts the penultimate numerator to `cfLastNum a₀ bs`. -/
@[simp] theorem cfPrevNum_append_singleton (a₀ : ℤ) (bs : List ℤ) (b : ℤ) :
    cfPrevNum a₀ (bs ++ [b]) = cfLastNum a₀ bs := by
  rw [cfPrevNum_def, cfListGL_append, cfStepsGL_cons, cfStepsGL_nil, mul_one, Units.val_mul]
  simp [Matrix.mul_apply, Fin.sum_univ_two, cfLastNum_def]
/-- Right-step recurrence `q_{n+1} = qₙ b + q_{n-1}` when appending `b` to `bs`. -/
theorem cfLastDen_append_singleton (a₀ : ℤ) (bs : List ℤ) (b : ℤ) :
    cfLastDen a₀ (bs ++ [b]) = cfLastDen a₀ bs * b + cfPrevDen a₀ bs := by
  rw [cfLastDen_def, cfListGL_append, cfStepsGL_cons, cfStepsGL_nil, mul_one, Units.val_mul]
  simp [Matrix.mul_apply, Fin.sum_univ_two, cfLastDen_def, cfPrevDen_def]
/-- Appending `b` shifts the penultimate denominator to `cfLastDen a₀ bs`. -/
@[simp] theorem cfPrevDen_append_singleton (a₀ : ℤ) (bs : List ℤ) (b : ℤ) :
    cfPrevDen a₀ (bs ++ [b]) = cfLastDen a₀ bs := by
  rw [cfPrevDen_def, cfListGL_append, cfStepsGL_cons, cfStepsGL_nil, mul_one, Units.val_mul]
  simp [Matrix.mul_apply, Fin.sum_univ_two, cfLastDen_def]

/-- For nonempty `as` (`n ≥ 1`), `cfPrevNum a₀ as` agrees with `cfConvNum a₀ as (as.length - 1)`. -/
theorem cfPrevNum_of_ne_nil (a₀ : ℤ) {as : List ℤ} (has : as ≠ []) :
    cfPrevNum a₀ as = cfConvNum a₀ as (as.length - 1) := by
  rcases as.eq_nil_or_concat with rfl | ⟨_, _, rfl⟩
  · exact absurd rfl has
  · simp [List.concat_eq_append, cfLastNum_eq_continuant, cfConvNum_def]
/-- For nonempty `as` (`n ≥ 1`), `cfPrevDen a₀ as` agrees with `cfConvDen as (as.length - 1)`. -/
theorem cfPrevDen_of_ne_nil (a₀ : ℤ) {as : List ℤ} (has : as ≠ []) :
    cfPrevDen a₀ as = cfConvDen as (as.length - 1) := by
  rcases as.eq_nil_or_concat with rfl | ⟨_, _, rfl⟩
  · exact absurd rfl has
  · simp [List.concat_eq_append, cfLastDen_eq_continuant, cfConvDen_def]

/-- Every convergent numerator `pᵢ` and denominator `qᵢ` are coprime in `ℤ`. -/
theorem isCoprime_cfConvNum_cfConvDen (a₀ : ℤ) (as : List ℤ) (i : ℕ) :
    IsCoprime (cfConvNum a₀ as i) (cfConvDen as i) :=
  GenContFract.isCoprime_continuant_cons a₀ (as.take i)
/-- The final numerator `pₙ` and denominator `qₙ` are coprime in `ℤ`. -/
theorem isCoprime_cfLastNum_cfLastDen (a₀ : ℤ) (as : List ℤ) :
    IsCoprime (cfLastNum a₀ as) (cfLastDen a₀ as) := by
  rw [cfLastNum_eq_continuant, cfLastDen_eq_continuant]
  exact GenContFract.isCoprime_continuant_cons a₀ as

/-- When all tail entries are positive, every convergent denominator `qᵢ` is strictly positive. -/
theorem cfConvDen_pos_of_pos {as : List ℤ} (hpos : ∀ a ∈ as, 0 < a) (i : ℕ) :
    0 < cfConvDen as i := by
  rw [cfConvDen_def]
  exact GenContFract.continuant_pos fun b hb ↦ hpos b (List.mem_of_mem_take hb)
/-- Every convergent denominator `qᵢ` of a standard continued fraction is strictly positive. -/
theorem cfConvDen_pos_of_isStandardCF {a₀ : ℤ} {as : List ℤ} (hstd : IsStandardCF a₀ as) (i : ℕ) :
    0 < cfConvDen as i := cfConvDen_pos_of_pos hstd.1 i
/-- When all tail entries are positive, the final convergent denominator `qₙ` is positive. -/
theorem cfLastDen_pos_of_pos (a₀ : ℤ) {as : List ℤ} (hpos : ∀ a ∈ as, 0 < a) :
    0 < cfLastDen a₀ as := by rw [cfLastDen_eq_cfConvDen]; exact cfConvDen_pos_of_pos hpos as.length
/-- For a standard continued fraction, the final denominator `qₙ` is strictly positive. -/
theorem cfLastDen_pos_of_isStandardCF {a₀ : ℤ} {as : List ℤ} (hstd : IsStandardCF a₀ as) :
    0 < cfLastDen a₀ as := cfLastDen_pos_of_pos a₀ hstd.1

/-- Projective evaluation equals `slopeValue (cfLastNum a₀ as, cfLastDen a₀ as)`. -/
theorem cfEval_eq_slopeValue_cfLast (a₀ : ℤ) (as : List ℤ) :
    cfEval a₀ as = slopeValue (cfLastNum a₀ as, cfLastDen a₀ as) := by
  rw [cfEval_eq_slopeValue_continuant, cfLastNum_eq_continuant, cfLastDen_eq_continuant]
/-- When all tail entries are positive, `[a₀; a₁, …, aᵢ]` evaluates to `pᵢ / qᵢ`. -/
theorem cfEval_take_eq_rat_div_of_pos (a₀ : ℤ) {as : List ℤ} (hpos : ∀ a ∈ as, 0 < a) (i : ℕ) :
    cfEval a₀ (as.take i) =
      (((cfConvNum a₀ as i : ℚ) / (cfConvDen as i : ℚ) : ℚ) : OnePoint ℚ) := by
  rw [cfEval_eq_slopeValue_continuant, ← cfConvNum_def, ← cfConvDen_def,
    slopeValue_of_snd_ne_zero (cfConvDen_pos_of_pos hpos i).ne']
/-- When all tail entries are positive, `[a₀; a₁, …, aₙ]` evaluates to `pₙ / qₙ` in `OnePoint ℚ`. -/
theorem cfEval_eq_rat_div_of_pos (a₀ : ℤ) {as : List ℤ} (hpos : ∀ a ∈ as, 0 < a) :
    cfEval a₀ as =
      (((cfConvNum a₀ as as.length : ℚ) / (cfConvDen as as.length : ℚ) : ℚ) : OnePoint ℚ) := by
  simpa using cfEval_take_eq_rat_div_of_pos a₀ hpos as.length
/-- Every continued fraction with positive tail entries evaluates to a finite rational (`≠ ∞`). -/
theorem cfEval_ne_infty_of_pos (a₀ : ℤ) {as : List ℤ} (hpos : ∀ a ∈ as, 0 < a) :
    cfEval a₀ as ≠ ∞ := by rw [cfEval_eq_rat_div_of_pos a₀ hpos]; exact OnePoint.coe_ne_infty _
/-- A standard continued fraction evaluates to `(cfLastNum a₀ as : ℚ) / (cfLastDen a₀ as : ℚ)`. -/
theorem cfEval_eq_cfLast_div_of_isStandardCF {a₀ : ℤ} {as : List ℤ} (hstd : IsStandardCF a₀ as) :
    cfEval a₀ as = (((cfLastNum a₀ as : ℚ) / (cfLastDen a₀ as : ℚ) : ℚ) : OnePoint ℚ) := by
  rw [cfLastNum_eq_cfConvNum, cfLastDen_eq_cfConvDen]; exact cfEval_eq_rat_div_of_pos a₀ hstd.1
/-- Every standard continued fraction evaluates to a finite rational (`≠ ∞`). -/
theorem cfEval_ne_infty_of_isStandardCF {a₀ : ℤ} {as : List ℤ} (hstd : IsStandardCF a₀ as) :
    cfEval a₀ as ≠ ∞ := cfEval_ne_infty_of_pos a₀ hstd.1

/-- The determinant of `cfListGL a₀ as` in `ℤ` is `(-1) ^ (as.length + 1)`. -/
theorem det_cfListGL (a₀ : ℤ) (as : List ℤ) :
    ((cfListGL a₀ as).det : ℤ) = (-1 : ℤ) ^ (as.length + 1) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_cfListGL, GenContFract.det_continuantMatrix,
    List.length_cons]
/-- Khinchin determinant identity `pₙ q_{n-1} - qₙ p_{n-1} = (-1) ^ (n + 1)` for all `n ≥ 0`. -/
theorem cfLastNum_mul_cfPrevDen_sub (a₀ : ℤ) (as : List ℤ) :
    cfLastNum a₀ as * cfPrevDen a₀ as - cfLastDen a₀ as * cfPrevNum a₀ as =
      (-1 : ℤ) ^ (as.length + 1) := by
  have hdet := det_cfListGL a₀ as
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at hdet
  rw [cfLastNum_def, cfPrevDen_def, cfLastDen_def, cfPrevNum_def]; linarith

private theorem neg_one_pow_mul_self_int (m : ℕ) : ((-1 : ℤ) ^ m) * ((-1 : ℤ) ^ m) = 1 := by
  rcases Nat.even_or_odd m with hm | hm <;> simp [hm.neg_one_pow]

/-- Adjacent convergent denominators `qₙ` and `q_{n-1}` are coprime in `ℤ`. -/
theorem isCoprime_cfLastDen_cfPrevDen (a₀ : ℤ) (as : List ℤ) :
    IsCoprime (cfLastDen a₀ as) (cfPrevDen a₀ as) := by
  refine ⟨-((-1 : ℤ) ^ (as.length + 1)) * cfPrevNum a₀ as,
    ((-1 : ℤ) ^ (as.length + 1)) * cfLastNum a₀ as, ?_⟩
  linear_combination ((-1 : ℤ) ^ (as.length + 1)) * cfLastNum_mul_cfPrevDen_sub a₀ as +
    neg_one_pow_mul_self_int (as.length + 1)

/-- If `[a₀; a₁, …, aₙ]` evaluates to a reduced fraction `p / q` (`q ≠ 0`, `IsCoprime p q`), then
`(p, q)` equals `(pₙ, qₙ)` up to a simultaneous sign `±1`. -/
theorem eq_or_eq_neg_cfLast_of_cfEval_eq {a₀ : ℤ} {as : List ℤ} {p q : ℤ} (hq : q ≠ 0)
    (hpq : IsCoprime p q) (hcf : cfEval a₀ as = (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ)) :
    (p = cfLastNum a₀ as ∧ q = cfLastDen a₀ as) ∨
      (p = -cfLastNum a₀ as ∧ q = -cfLastDen a₀ as) := by
  have hpq_prim : IsPrimitive (p, q) := isPrimitive_prod_iff.mpr hpq
  have hcf_prim : IsPrimitive (cfLastNum a₀ as, cfLastDen a₀ as) :=
    isPrimitive_prod_iff.mpr (isCoprime_cfLastNum_cfLastDen a₀ as)
  have hval : Slope.value (Slope.mk (p, q) hpq_prim) =
      Slope.value (Slope.mk (cfLastNum a₀ as, cfLastDen a₀ as) hcf_prim) := by
    rw [Slope.value_mk, Slope.value_mk, slopeValue_of_snd_ne_zero hq,
      ← cfEval_eq_slopeValue_cfLast, hcf]
  have hmk : Slope.mk (p, q) hpq_prim = Slope.mk (cfLastNum a₀ as, cfLastDen a₀ as) hcf_prim := by
    rw [← slopeOfValue_value (Slope.mk (p, q) hpq_prim), hval, slopeOfValue_value]
  rcases (Slope.mk_eq_mk_iff hpq_prim hcf_prim).mp hmk with heq | hneg
  · exact Or.inl ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · exact Or.inr ⟨congrArg Prod.fst hneg, congrArg Prod.snd hneg⟩

/-- If a standard `[a₀; a₁, …, aₙ]` evaluates to `p / q` (`0 < q`, `IsCoprime p q`), then
`cfLastNum a₀ as = p` and `cfLastDen a₀ as = q`. -/
theorem cfLast_eq_of_isStandardCF {a₀ : ℤ} {as : List ℤ} {p q : ℤ} (hstd : IsStandardCF a₀ as)
    (hq : 0 < q) (hpq : IsCoprime p q)
    (hcf : cfEval a₀ as = (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ)) :
    cfLastNum a₀ as = p ∧ cfLastDen a₀ as = q := by
  have hqn_pos : 0 < cfLastDen a₀ as := cfLastDen_pos_of_isStandardCF hstd
  rcases eq_or_eq_neg_cfLast_of_cfEval_eq hq.ne' hpq hcf with ⟨hp, hq'⟩ | ⟨_, hq'⟩
  · exact ⟨hp.symm, hq'.symm⟩
  · omega

/-! ### 3. Rational-function evaluation (`arXiv:2410.13014v1`, Section 3, Lemma 3.3) -/

/-- Auxiliary continued-fraction evaluation `[a₀; a₁, …, aₙ, f]` in `RatFunc ℚ`. -/
noncomputable def cfRatFuncAux : ℤ → List ℤ → RatFunc ℚ → RatFunc ℚ
  | a₀, [], f => RatFunc.C (a₀ : ℚ) + f⁻¹
  | a₀, a₁ :: rest, f => RatFunc.C (a₀ : ℚ) + (cfRatFuncAux a₁ rest f)⁻¹
/-- Definitional unfolding of `cfRatFuncAux`. -/
theorem cfRatFuncAux_def (a₀ : ℤ) (as : List ℤ) (f : RatFunc ℚ) :
    cfRatFuncAux a₀ as f = match as with
      | [] => RatFunc.C (a₀ : ℚ) + f⁻¹
      | a₁ :: rest => RatFunc.C (a₀ : ℚ) + (cfRatFuncAux a₁ rest f)⁻¹ := by cases as <;> rfl
/-- Base case `cfRatFuncAux a₀ [] f = a₀ + 1 / f`. -/
@[simp] theorem cfRatFuncAux_nil (a₀ : ℤ) (f : RatFunc ℚ) :
    cfRatFuncAux a₀ [] f = RatFunc.C (a₀ : ℚ) + f⁻¹ := (rfl)
/-- Left-step recursion `cfRatFuncAux a₀ (a₁ :: rest) f = a₀ + 1 / cfRatFuncAux a₁ rest f`. -/
@[simp] theorem cfRatFuncAux_cons (a₀ a₁ : ℤ) (rest : List ℤ) (f : RatFunc ℚ) :
    cfRatFuncAux a₀ (a₁ :: rest) f = RatFunc.C (a₀ : ℚ) + (cfRatFuncAux a₁ rest f)⁻¹ := (rfl)
/-- Right-to-left step `cfRatFuncAux a₀ (bs ++ [aₙ]) f = cfRatFuncAux a₀ bs (aₙ + 1 / f)`. -/
theorem cfRatFuncAux_append_singleton (a₀ : ℤ) (bs : List ℤ) (aₙ : ℤ) (f : RatFunc ℚ) :
    cfRatFuncAux a₀ (bs ++ [aₙ]) f = cfRatFuncAux a₀ bs (RatFunc.C (aₙ : ℚ) + f⁻¹) := by
  induction bs generalizing a₀ with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem map_cfRatFuncAux {F : Type*} [FunLike F (RatFunc ℚ) (RatFunc ℚ)]
    [RingHomClass F (RatFunc ℚ) (RatFunc ℚ)] (φ : F) (a₀ : ℤ) (bs : List ℤ) (f : RatFunc ℚ) :
    φ (cfRatFuncAux a₀ bs f) = cfRatFuncAux a₀ bs (φ f) := by
  induction bs generalizing a₀ with
  | nil =>
    rw [cfRatFuncAux_nil, cfRatFuncAux_nil, map_intCast (RatFunc.C : ℚ →+* RatFunc ℚ),
      map_add, map_intCast, map_inv₀]
  | cons _ _ ih =>
    rw [cfRatFuncAux_cons, cfRatFuncAux_cons, map_intCast (RatFunc.C : ℚ →+* RatFunc ℚ),
      map_add, map_intCast, map_inv₀, ih]

/-- Continued-fraction rational function `[a₀; a₁, …, aₙ, X]` in `RatFunc ℚ`. -/
noncomputable def cfRatFunc (a₀ : ℤ) (as : List ℤ) : RatFunc ℚ := cfRatFuncAux a₀ as RatFunc.X
/-- Definitional unfolding of `cfRatFunc`. -/
theorem cfRatFunc_def (a₀ : ℤ) (as : List ℤ) :
    cfRatFunc a₀ as = cfRatFuncAux a₀ as RatFunc.X := (rfl)
/-- Base case `[a₀; X] = a₀ + 1 / X` for `n = 0`. -/
@[simp] theorem cfRatFunc_nil (a₀ : ℤ) : cfRatFunc a₀ [] = RatFunc.C (a₀ : ℚ) + RatFunc.X⁻¹ := (rfl)
/-- Left-step recursion `[a₀; a₁, …, aₙ, X] = a₀ + 1 / [a₁; …, aₙ, X]`. -/
theorem cfRatFunc_cons (a₀ a₁ : ℤ) (rest : List ℤ) :
    cfRatFunc a₀ (a₁ :: rest) = RatFunc.C (a₀ : ℚ) + (cfRatFunc a₁ rest)⁻¹ := (rfl)
/-- Right-to-left step `[a₀; bs ++ [aₙ], X] = [a₀; bs, aₙ + 1 / X]`. -/
theorem cfRatFunc_snoc (a₀ : ℤ) (bs : List ℤ) (aₙ : ℤ) :
    cfRatFunc a₀ (bs ++ [aₙ]) = cfRatFuncAux a₀ bs (RatFunc.C (aₙ : ℚ) + RatFunc.X⁻¹) :=
  cfRatFuncAux_append_singleton a₀ bs aₙ RatFunc.X

private theorem mobiusOf_step_eq (a : ℤ) :
    RatFunc.mobiusOf (a : ℚ) 1 1 0 = RatFunc.C (a : ℚ) + RatFunc.X⁻¹ := by
  rw [RatFunc.mobiusOf_def, map_one, map_zero, one_mul, add_zero, add_div,
    mul_div_cancel_right₀ _ RatFunc.X_ne_zero, one_div]

/-- Expresses `cfRatFunc a₀ as` as `RatFunc.mobiusOf pₙ p_{n-1} qₙ q_{n-1}` in `RatFunc ℚ`. -/
theorem cfRatFunc_eq_mobiusOf (a₀ : ℤ) (as : List ℤ) :
    cfRatFunc a₀ as =
      RatFunc.mobiusOf (cfLastNum a₀ as : ℚ) (cfPrevNum a₀ as : ℚ)
        (cfLastDen a₀ as : ℚ) (cfPrevDen a₀ as : ℚ) := by
  induction as using List.reverseRecOn with
  | nil => simp [mobiusOf_step_eq]
  | append_singleton bs aₙ ih =>
    have hdet : (aₙ : ℚ) * 0 - 1 * 1 ≠ 0 := by norm_num
    let φ := RatFunc.mobiusAutOf hdet
    have hφX : φ RatFunc.X = RatFunc.C (aₙ : ℚ) + RatFunc.X⁻¹ := by
      dsimp [φ]; rw [RatFunc.mobiusAutOf_X, mobiusOf_step_eq]
    rw [cfRatFunc_snoc, ← hφX, ← map_cfRatFuncAux φ a₀ bs RatFunc.X, ← cfRatFunc_def, ih]
    dsimp [φ]
    rw [RatFunc.mobiusAutOf_mobiusOf, cfLastNum_append_singleton, cfPrevNum_append_singleton,
      cfLastDen_append_singleton, cfPrevDen_append_singleton]
    push_cast; congr 1 <;> ring

/-- The denominator `qₙ X + q_{n-1}` of `cfRatFunc a₀ as` is nonzero in `RatFunc ℚ`. -/
theorem cfRatFunc_den_ne_zero (a₀ : ℤ) (as : List ℤ) :
    RatFunc.C (cfLastDen a₀ as : ℚ) * RatFunc.X + RatFunc.C (cfPrevDen a₀ as : ℚ) ≠ 0 := by
  refine RatFunc.C_mul_X_add_C_ne_zero ?_
  by_contra h; push Not at h
  have hcop := isCoprime_cfLastDen_cfPrevDen a₀ as
  rw [Int.cast_eq_zero.mp h.1, Int.cast_eq_zero.mp h.2] at hcop
  exact not_isUnit_zero (isCoprime_zero_left.mp hcop)

private theorem cfRatFunc_mul_den (a₀ : ℤ) (as : List ℤ) :
    cfRatFunc a₀ as *
        (RatFunc.C (cfLastDen a₀ as : ℚ) * RatFunc.X + RatFunc.C (cfPrevDen a₀ as : ℚ)) =
      RatFunc.C (cfLastNum a₀ as : ℚ) * RatFunc.X + RatFunc.C (cfPrevNum a₀ as : ℚ) := by
  rw [cfRatFunc_eq_mobiusOf, RatFunc.mobiusOf_def, div_mul_cancel₀ _ (cfRatFunc_den_ne_zero a₀ as)]

/-- Rational-function identity `[a₀; a₁, …, aₙ, X] = (pₙ X + p_{n-1}) / (qₙ X + q_{n-1})` in
`RatFunc ℚ` for arbitrary integer entries. -/
theorem cfRatFunc_eq_div (a₀ : ℤ) (as : List ℤ) :
    cfRatFunc a₀ as =
      (RatFunc.C (cfLastNum a₀ as : ℚ) * RatFunc.X + RatFunc.C (cfPrevNum a₀ as : ℚ)) /
        (RatFunc.C (cfLastDen a₀ as : ℚ) * RatFunc.X + RatFunc.C (cfPrevDen a₀ as : ℚ)) := by
  rw [cfRatFunc_eq_mobiusOf, RatFunc.mobiusOf_def]
/-- Rational-function identity `[a₀; a₁, …, aₙ, X] = (pₙ X + p_{n-1}) / (qₙ X + q_{n-1})` for any
standard continued fraction `[a₀; a₁, …, aₙ]`. -/
theorem cfRatFunc_eq_div_of_isStandardCF {a₀ : ℤ} {as : List ℤ} (hstd : IsStandardCF a₀ as) :
    cfRatFunc a₀ as =
      (RatFunc.C (cfLastNum a₀ as : ℚ) * RatFunc.X + RatFunc.C (cfPrevNum a₀ as : ℚ)) /
        (RatFunc.C (cfLastDen a₀ as : ℚ) * RatFunc.X + RatFunc.C (cfPrevDen a₀ as : ℚ)) := by
  have hqn : (cfLastDen a₀ as : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (cfLastDen_pos_of_isStandardCF hstd).ne'
  exact (eq_div_iff (RatFunc.C_mul_X_add_C_ne_zero (Or.inl hqn))).mpr (cfRatFunc_mul_den a₀ as)

/-- Literal printed recursion for `[a₀; a₁, …, aₙ, f]` using `(aₙ + 1) / f` at steps `n ≥ 1`. -/
noncomputable def cfRatFuncUneditedAux (a₀ : ℤ) (as : List ℤ) (f : RatFunc ℚ) : RatFunc ℚ :=
  RatFunc.C (a₀ : ℚ) + (as.foldr (fun a g ↦ (RatFunc.C (a : ℚ) + 1) / g) f)⁻¹
/-- Definitional unfolding of `cfRatFuncUneditedAux`. -/
theorem cfRatFuncUneditedAux_def (a₀ : ℤ) (as : List ℤ) (f : RatFunc ℚ) :
    cfRatFuncUneditedAux a₀ as f =
      RatFunc.C (a₀ : ℚ) + (as.foldr (fun a g ↦ (RatFunc.C (a : ℚ) + 1) / g) f)⁻¹ := (rfl)
/-- Base case `cfRatFuncUneditedAux a₀ [] f = a₀ + 1 / f` for `n = 0`. -/
@[simp] theorem cfRatFuncUneditedAux_nil (a₀ : ℤ) (f : RatFunc ℚ) :
    cfRatFuncUneditedAux a₀ [] f = RatFunc.C (a₀ : ℚ) + f⁻¹ := (rfl)
/-- Literal right-to-left step on `bs ++ [aₙ]` substituting `(aₙ + 1) / f`. -/
@[simp] theorem cfRatFuncUneditedAux_append_singleton (a₀ : ℤ) (bs : List ℤ) (aₙ : ℤ)
    (f : RatFunc ℚ) :
    cfRatFuncUneditedAux a₀ (bs ++ [aₙ]) f =
      cfRatFuncUneditedAux a₀ bs ((RatFunc.C (aₙ : ℚ) + 1) / f) := by
  simp [cfRatFuncUneditedAux_def, List.foldr_append]
/-- Literal printed rational-function evaluation `cfRatFuncUnedited a₀ as` at `RatFunc.X`. -/
noncomputable def cfRatFuncUnedited (a₀ : ℤ) (as : List ℤ) : RatFunc ℚ :=
  cfRatFuncUneditedAux a₀ as RatFunc.X
/-- Definitional unfolding of `cfRatFuncUnedited`. -/
theorem cfRatFuncUnedited_def (a₀ : ℤ) (as : List ℤ) :
    cfRatFuncUnedited a₀ as = cfRatFuncUneditedAux a₀ as RatFunc.X := (rfl)
/-- Base case `cfRatFuncUnedited a₀ [] = a₀ + 1 / X` for `n = 0`. -/
@[simp] theorem cfRatFuncUnedited_nil (a₀ : ℤ) :
    cfRatFuncUnedited a₀ [] = RatFunc.C (a₀ : ℚ) + RatFunc.X⁻¹ := (rfl)
/-- Right-to-left step of `cfRatFuncUnedited` on `bs ++ [aₙ]` using `(aₙ + 1) / X`. -/
theorem cfRatFuncUnedited_snoc (a₀ : ℤ) (bs : List ℤ) (aₙ : ℤ) :
    cfRatFuncUnedited a₀ (bs ++ [aₙ]) =
      cfRatFuncUneditedAux a₀ bs ((RatFunc.C (aₙ : ℚ) + 1) / RatFunc.X) :=
  cfRatFuncUneditedAux_append_singleton a₀ bs aₙ RatFunc.X
/-- Explicit evaluation of `cfRatFuncUnedited a₀ [a₁]` for `n = 1`. -/
theorem cfRatFuncUnedited_singleton (a₀ a₁ : ℤ) :
    cfRatFuncUnedited a₀ [a₁] = RatFunc.C (a₀ : ℚ) + ((RatFunc.C (a₁ : ℚ) + 1) / RatFunc.X)⁻¹ :=
  (rfl)
/-- On the standard continued fraction `[0; 2]`, `cfRatFuncUnedited 0 [2] ≠ cfRatFunc 0 [2]`. -/
theorem cfRatFuncUnedited_ne_cfRatFunc_zero_two : cfRatFuncUnedited 0 [2] ≠ cfRatFunc 0 [2] := by
  intro h
  have h1 : cfRatFuncUnedited 0 [2] = RatFunc.X / RatFunc.C 3 := by
    rw [cfRatFuncUnedited_singleton, Int.cast_zero, map_zero, zero_add, inv_div]
    congr 2; rw [Int.cast_ofNat, ← map_one RatFunc.C, ← map_add]; norm_num
  have h2 : cfRatFunc 0 [2] = RatFunc.X / (RatFunc.C 2 * RatFunc.X + RatFunc.C 1) := by
    rw [cfRatFunc_eq_div]
    have hp1 : cfLastNum 0 [2] = 1 := by simpa using cfLastNum_append_singleton 0 [] 2
    have hp0 : cfPrevNum 0 [2] = 0 := by simpa using cfPrevNum_append_singleton 0 [] 2
    have hq1 : cfLastDen 0 [2] = 2 := by simpa using cfLastDen_append_singleton 0 [] 2
    have hq0 : cfPrevDen 0 [2] = 1 := by simpa using cfPrevDen_append_singleton 0 [] 2
    rw [hp1, hp0, hq1, hq0]; simp
  rw [h1, h2] at h
  have hden3 : (RatFunc.C (3 : ℚ) : RatFunc ℚ) ≠ 0 :=
    (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr (by norm_num)
  have hden2 : (RatFunc.C (2 : ℚ) * RatFunc.X + RatFunc.C 1 : RatFunc ℚ) ≠ 0 :=
    RatFunc.C_mul_X_add_C_ne_zero (Or.inl (by norm_num))
  have hpoly : (RatFunc.C (2 : ℚ) * RatFunc.X + RatFunc.C 1 : RatFunc ℚ) = RatFunc.C 3 :=
    mul_left_cancel₀ RatFunc.X_ne_zero (by linear_combination (div_eq_div_iff hden3 hden2).mp h)
  have hc : RatFunc.C (1 : ℚ) - RatFunc.C (3 : ℚ) = RatFunc.C (-2 : ℚ) := by
    rw [← map_sub]; norm_num
  exact RatFunc.C_mul_X_add_C_ne_zero (c := (2 : ℚ)) (d := (-2 : ℚ)) (Or.inl (by norm_num))
    (by linear_combination hpoly - hc)
/-- Integer specialization `[a₀; a₁, …, aₙ, l] = slopeValue (pₙ l + p_{n-1}, qₙ l + q_{n-1})`. -/
theorem cfEval_append_singleton_eq_slopeValue (a₀ : ℤ) (as : List ℤ) (l : ℤ) :
    cfEval a₀ (as ++ [l]) = slopeValue (cfLastNum a₀ as * l + cfPrevNum a₀ as,
      cfLastDen a₀ as * l + cfPrevDen a₀ as) := by
  rw [cfEval_eq_slopeValue_cfLast, cfLastNum_append_singleton, cfLastDen_append_singleton]
/-- Finite-rational specialization `[a₀; a₁, …, aₙ, l] = (pₙ l + p_{n-1}) / (qₙ l + q_{n-1})`. -/
theorem cfEval_append_singleton_eq_rat_div {a₀ : ℤ} {as : List ℤ} {l : ℤ}
    (hden : cfLastDen a₀ as * l + cfPrevDen a₀ as ≠ 0) :
    cfEval a₀ (as ++ [l]) = ((((cfLastNum a₀ as * l + cfPrevNum a₀ as : ℤ) : ℚ) /
      ((cfLastDen a₀ as * l + cfPrevDen a₀ as : ℤ) : ℚ) : ℚ) : OnePoint ℚ) := by
  rw [cfEval_append_singleton_eq_slopeValue, slopeValue_of_snd_ne_zero hden]

/-! ### 4. Integer solutions to `p x - q y = ±1` (`arXiv:2410.13014v1`, Section 3, Lemma 3.4) -/

/-- Particular solution `((-1)^{n+1} q_{n-1}, (-1)^{n+1} p_{n-1})` to `pₙ x - qₙ y = 1`. -/
theorem cfLastNum_mul_particular_sub_eq_one (a₀ : ℤ) (as : List ℤ) :
    cfLastNum a₀ as * ((-1 : ℤ) ^ (as.length + 1) * cfPrevDen a₀ as) -
      cfLastDen a₀ as * ((-1 : ℤ) ^ (as.length + 1) * cfPrevNum a₀ as) = 1 := by
  linear_combination ((-1 : ℤ) ^ (as.length + 1)) * cfLastNum_mul_cfPrevDen_sub a₀ as +
    neg_one_pow_mul_self_int (as.length + 1)
/-- Particular solution `(x₀, y₀) = ((-1)^n q_{n-1}, (-1)^n p_{n-1})` to `pₙ x - qₙ y = -1`. -/
theorem cfLastNum_mul_particular_sub_eq_neg_one (a₀ : ℤ) (as : List ℤ) :
    cfLastNum a₀ as * ((-1 : ℤ) ^ as.length * cfPrevDen a₀ as) -
      cfLastDen a₀ as * ((-1 : ℤ) ^ as.length * cfPrevNum a₀ as) = -1 := by
  have hdet := cfLastNum_mul_cfPrevDen_sub a₀ as; rw [pow_succ, mul_neg_one] at hdet
  linear_combination ((-1 : ℤ) ^ as.length) * hdet - neg_one_pow_mul_self_int as.length

private theorem iff_cfLast_diophantine_of_particular {a₀ : ℤ} {as : List ℤ}
    (hqn : cfLastDen a₀ as ≠ 0) {x₀ y₀ c : ℤ}
    (hpart : cfLastNum a₀ as * x₀ - cfLastDen a₀ as * y₀ = c) (x y : ℤ) :
    cfLastNum a₀ as * x - cfLastDen a₀ as * y = c ↔
      ∃ k : ℤ, x = x₀ + k * cfLastDen a₀ as ∧ y = y₀ + k * cfLastNum a₀ as := by
  refine ⟨fun hxy ↦ ?_, fun ⟨k, hkx, hky⟩ ↦ by subst hkx hky; linear_combination hpart⟩
  have hhom : cfLastNum a₀ as * (x - x₀) = cfLastDen a₀ as * (y - y₀) := by
    linear_combination hxy - hpart
  rcases (isCoprime_cfLastNum_cfLastDen a₀ as).symm.dvd_of_dvd_mul_left ⟨y - y₀, hhom⟩ with ⟨k, hk⟩
  have hy : y - y₀ = cfLastNum a₀ as * k := mul_left_cancel₀ hqn (by rw [← hhom, hk]; ring)
  exact ⟨k, by linarith, by linarith⟩

/-- General integer solution parametrization for `pₙ x - qₙ y = 1` when `qₙ ≠ 0`. -/
theorem iff_cfLast_diophantine_eq_one {a₀ : ℤ} {as : List ℤ} (hqn : cfLastDen a₀ as ≠ 0)
    (x y : ℤ) : cfLastNum a₀ as * x - cfLastDen a₀ as * y = 1 ↔
      ∃ k : ℤ, x = (-1 : ℤ) ^ (as.length + 1) * cfPrevDen a₀ as + k * cfLastDen a₀ as ∧
        y = (-1 : ℤ) ^ (as.length + 1) * cfPrevNum a₀ as + k * cfLastNum a₀ as :=
  iff_cfLast_diophantine_of_particular hqn (cfLastNum_mul_particular_sub_eq_one a₀ as) x y
/-- General integer solution parametrization for `pₙ x - qₙ y = -1` when `qₙ ≠ 0`. -/
theorem iff_cfLast_diophantine_eq_neg_one {a₀ : ℤ} {as : List ℤ} (hqn : cfLastDen a₀ as ≠ 0)
    (x y : ℤ) : cfLastNum a₀ as * x - cfLastDen a₀ as * y = -1 ↔
      ∃ k : ℤ, x = (-1 : ℤ) ^ as.length * cfPrevDen a₀ as + k * cfLastDen a₀ as ∧
        y = (-1 : ℤ) ^ as.length * cfPrevNum a₀ as + k * cfLastNum a₀ as :=
  iff_cfLast_diophantine_of_particular hqn (cfLastNum_mul_particular_sub_eq_neg_one a₀ as) x y

private theorem slopeValue_eq_cfEval_append_of_param {a₀ : ℤ} {as : List ℤ} {x y k : ℤ} {m : ℕ}
    (hx : x = (-1 : ℤ) ^ m * cfPrevDen a₀ as + k * cfLastDen a₀ as)
    (hy : y = (-1 : ℤ) ^ m * cfPrevNum a₀ as + k * cfLastNum a₀ as) :
    slopeValue (y, x) = cfEval a₀ (as ++ [(-1 : ℤ) ^ m * k]) := by
  rw [cfEval_append_singleton_eq_slopeValue]; rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_one_pow] at hx hy ⊢; congr 1; ext <;> dsimp <;> linarith
  · rw [hm.neg_one_pow] at hx hy ⊢; rw [← slopeValue_neg]; congr 1; ext <;> dsimp <;> linarith

private theorem exists_append_of_cfLast_diophantine {a₀ : ℤ} {as : List ℤ}
    (hqn : cfLastDen a₀ as ≠ 0) {x y ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hxy : cfLastNum a₀ as * x - cfLastDen a₀ as * y = ε) :
    ∃ l : ℤ, slopeValue (y, x) = cfEval a₀ (as ++ [l]) := by
  rcases hε with rfl | rfl
  · rcases (iff_cfLast_diophantine_eq_one hqn x y).mp hxy with ⟨k, hx, hy⟩
    exact ⟨(-1 : ℤ) ^ (as.length + 1) * k, slopeValue_eq_cfEval_append_of_param hx hy⟩
  · rcases (iff_cfLast_diophantine_eq_neg_one hqn x y).mp hxy with ⟨k, hx, hy⟩
    exact ⟨(-1 : ℤ) ^ as.length * k, slopeValue_eq_cfEval_append_of_param hx hy⟩

/-- If `IsStandardCF a₀ as` represents `p / q` (`q ≠ 0`, `IsCoprime p q`) and `p x - q y = 1`, then
`slopeValue (y, x) = [a₀; a₁, …, aₙ, l]` for some `l : ℤ`. -/
theorem exists_cfEval_append_eq_slopeValue_of_sub_eq_one {p q a₀ : ℤ} {as : List ℤ} {x y : ℤ}
    (hpq : IsCoprime p q) (hq : q ≠ 0) (hstd : IsStandardCF a₀ as)
    (hcf : cfEval a₀ as = (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ)) (hxy : p * x - q * y = 1) :
    ∃ l : ℤ, slopeValue (y, x) = cfEval a₀ (as ++ [l]) := by
  have hqn : cfLastDen a₀ as ≠ 0 := (cfLastDen_pos_of_isStandardCF hstd).ne'
  rcases eq_or_eq_neg_cfLast_of_cfEval_eq hq hpq hcf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact exists_append_of_cfLast_diophantine hqn (Or.inl rfl) hxy
  · exact exists_append_of_cfLast_diophantine hqn (Or.inr rfl) (by linear_combination -hxy)
/-- Finite-rational specialization of `p x - q y = 1` when `x ≠ 0`: `y / x = [a₀; a₁, …, aₙ, l]`. -/
theorem exists_cfEval_append_eq_rat_div_of_sub_eq_one {p q a₀ : ℤ} {as : List ℤ} {x y : ℤ}
    (hpq : IsCoprime p q) (hq : q ≠ 0) (hx : x ≠ 0) (hstd : IsStandardCF a₀ as)
    (hcf : cfEval a₀ as = (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ)) (hxy : p * x - q * y = 1) :
    ∃ l : ℤ, (((y : ℚ) / (x : ℚ) : ℚ) : OnePoint ℚ) = cfEval a₀ (as ++ [l]) := by
  rcases exists_cfEval_append_eq_slopeValue_of_sub_eq_one hpq hq hstd hcf hxy with ⟨l, hl⟩
  exact ⟨l, by rw [← slopeValue_of_snd_ne_zero (v := (y, x)) hx, hl]⟩
/-- If `IsStandardCF a₀ as` represents `p / q` (`q ≠ 0`, `IsCoprime p q`) and `p x - q y = -1`,
then `slopeValue (y, x) = [a₀; a₁, …, aₙ, l]` for some `l : ℤ`. -/
theorem exists_cfEval_append_eq_slopeValue_of_sub_eq_neg_one {p q a₀ : ℤ} {as : List ℤ} {x y : ℤ}
    (hpq : IsCoprime p q) (hq : q ≠ 0) (hstd : IsStandardCF a₀ as)
    (hcf : cfEval a₀ as = (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ)) (hxy : p * x - q * y = -1) :
    ∃ l : ℤ, slopeValue (y, x) = cfEval a₀ (as ++ [l]) := by
  have hqn : cfLastDen a₀ as ≠ 0 := (cfLastDen_pos_of_isStandardCF hstd).ne'
  rcases eq_or_eq_neg_cfLast_of_cfEval_eq hq hpq hcf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact exists_append_of_cfLast_diophantine hqn (Or.inr rfl) hxy
  · exact exists_append_of_cfLast_diophantine hqn (Or.inl rfl) (by linear_combination -hxy)
/-- Finite-rational specialization of `p x - q y = -1` when `x ≠ 0`. -/
theorem exists_cfEval_append_eq_rat_div_of_sub_eq_neg_one {p q a₀ : ℤ} {as : List ℤ} {x y : ℤ}
    (hpq : IsCoprime p q) (hq : q ≠ 0) (hx : x ≠ 0) (hstd : IsStandardCF a₀ as)
    (hcf : cfEval a₀ as = (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ)) (hxy : p * x - q * y = -1) :
    ∃ l : ℤ, (((y : ℚ) / (x : ℚ) : ℚ) : OnePoint ℚ) = cfEval a₀ (as ++ [l]) := by
  rcases exists_cfEval_append_eq_slopeValue_of_sub_eq_neg_one hpq hq hstd hcf hxy with ⟨l, hl⟩
  exact ⟨l, by rw [← slopeValue_of_snd_ne_zero (v := (y, x)) hx, hl]⟩
/-- Any unimodular determinant relation `p x - q y = ±1` implies `IsCoprime p q`. -/
theorem isCoprime_of_mul_sub_mul_eq_one_or_neg_one {p q x y : ℤ}
    (hxy : p * x - q * y = 1 ∨ p * x - q * y = -1) : IsCoprime p q := by
  rcases hxy with h | h <;> [exact ⟨x, -y, by linear_combination h⟩;
    exact ⟨-x, y, by linear_combination -h⟩]
/-- Unified binder-minimal form for `p x - q y = ±1`: `slopeValue (y, x) = [a₀; a₁, …, aₙ, l]`. -/
theorem exists_cfEval_append_eq_slopeValue_of_sub_eq_one_or_neg_one {p q a₀ : ℤ} {as : List ℤ}
    {x y : ℤ} (hq : q ≠ 0) (hstd : IsStandardCF a₀ as)
    (hcf : cfEval a₀ as = (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ))
    (hxy : p * x - q * y = 1 ∨ p * x - q * y = -1) :
    ∃ l : ℤ, slopeValue (y, x) = cfEval a₀ (as ++ [l]) := by
  have hpq : IsCoprime p q := isCoprime_of_mul_sub_mul_eq_one_or_neg_one hxy
  rcases hxy with h1 | h1
  · exact exists_cfEval_append_eq_slopeValue_of_sub_eq_one hpq hq hstd hcf h1
  · exact exists_cfEval_append_eq_slopeValue_of_sub_eq_neg_one hpq hq hstd hcf h1
/-- Finite-rational unified form for `p x - q y = ±1` when `q ≠ 0` and `x ≠ 0`. -/
theorem exists_cfEval_append_eq_rat_div_of_sub_eq_one_or_neg_one {p q a₀ : ℤ} {as : List ℤ}
    {x y : ℤ} (hq : q ≠ 0) (hx : x ≠ 0) (hstd : IsStandardCF a₀ as)
    (hcf : cfEval a₀ as = (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ))
    (hxy : p * x - q * y = 1 ∨ p * x - q * y = -1) :
    ∃ l : ℤ, (((y : ℚ) / (x : ℚ) : ℚ) : OnePoint ℚ) = cfEval a₀ (as ++ [l]) := by
  rcases exists_cfEval_append_eq_slopeValue_of_sub_eq_one_or_neg_one hq hstd hcf hxy with ⟨l, hl⟩
  exact ⟨l, by rw [← slopeValue_of_snd_ne_zero (v := (y, x)) hx, hl]⟩
/-- Projective slope bridge for `p r - q s = ±1`: `slopeValue (r, s) = [0; a₀, a₁, …, aₙ, l]`. -/
theorem exists_cfEval_zero_cons_append_eq_slopeValue {p q r s a₀ : ℤ} {as : List ℤ}
    (hq : q ≠ 0) (hstd : IsStandardCF a₀ as)
    (hcf : cfEval a₀ as = (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ))
    (hprs : p * r - q * s = 1 ∨ p * r - q * s = -1) :
    ∃ l : ℤ, slopeValue (r, s) = cfEval 0 (a₀ :: as ++ [l]) := by
  rcases exists_cfEval_append_eq_slopeValue_of_sub_eq_one_or_neg_one hq hstd hcf hprs with ⟨l, hl⟩
  have hsr_ne : (s, r) ≠ (0, 0) := by rintro ⟨rfl, rfl⟩; rcases hprs with h | h <;> omega
  exact ⟨l, by rw [List.cons_append, cfEval_zero_cons, ← hl, projInv_slopeValue hsr_ne]⟩
/-- Rational framing bridge for `p r - q s = ±1` (`q ≠ 0`, `s ≠ 0`):
`r / s = [0; a₀, a₁, …, aₙ, l]` for some integer `l`. -/
theorem exists_cfEval_zero_cons_append_eq_rat_div {p q r s a₀ : ℤ} {as : List ℤ}
    (hq : q ≠ 0) (hs : s ≠ 0) (hstd : IsStandardCF a₀ as)
    (hcf : cfEval a₀ as = (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ))
    (hprs : p * r - q * s = 1 ∨ p * r - q * s = -1) :
    ∃ l : ℤ, (((r : ℚ) / (s : ℚ) : ℚ) : OnePoint ℚ) = cfEval 0 (a₀ :: as ++ [l]) := by
  rcases exists_cfEval_zero_cons_append_eq_slopeValue hq hstd hcf hprs with ⟨l, hl⟩
  exact ⟨l, by rw [← slopeValue_of_snd_ne_zero (v := (r, s)) hs, hl]⟩

end Papers.arxiv_2410_13014
