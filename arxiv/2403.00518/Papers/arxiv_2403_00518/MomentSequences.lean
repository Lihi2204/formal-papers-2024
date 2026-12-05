module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, Mehak Iqbal, "Quadratic
   functions as solutions of polynomial equations", arXiv:2403.00518 (v1),
   https://arxiv.org/abs/2403.00518v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00518.BellPolynomials

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Generalized Moment Sequences on Commutative Groups

This module formalizes algebraic and continuous generalized moment sequences of rank `r` on
commutative additive and multiplicative groups, their normalization by the generating exponential,
and the Fechner–Gselmann–Székelyhidi multivariate Bell-polynomial characterization theorem
(Theorem 5) in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00518.SatisfiesMomentEq`,
  `Papers.arxiv_2403_00518.IsAddExponential`,
  `Papers.arxiv_2403_00518.IsGenMomentSeq`,
  `Papers.arxiv_2403_00518.IsContGenMomentSeq`: binomial moment functional equation, nonzero
  exponentials, and algebraic/continuous generalized moment sequences of rank `r`.
- `Papers.arxiv_2403_00518.exists_bellPoly_of_isGenMomentSeq`,
  `Papers.arxiv_2403_00518.existsUnique_additive_bellPoly_of_isGenMomentSeq`,
  `Papers.arxiv_2403_00518.isGenMomentSeq_of_bellPoly`,
  `Papers.arxiv_2403_00518.isGenMomentSeq_iff_exists_bellPoly`,
  `Papers.arxiv_2403_00518.exists_cont_bellPoly_of_isContGenMomentSeq`,
  `Papers.arxiv_2403_00518.isContGenMomentSeq_of_bellPoly`: Bell-polynomial representation and
  uniqueness for generalized moment sequences.
- `Papers.arxiv_2403_00518.SatisfiesMulMomentEq`,
  `Papers.arxiv_2403_00518.IsMulExponential`,
  `Papers.arxiv_2403_00518.IsMulGenMomentSeq`,
  `Papers.arxiv_2403_00518.exists_mulAdditive_bellPoly_of_isMulGenMomentSeq`,
  `Papers.arxiv_2403_00518.isMulGenMomentSeq_of_bellPoly`: multiplicative-group counterparts for
  generalized moment sequences on `G` (such as `Fˣ`).

## Source correspondence

Source file: `main.tex` (`arXiv:2403.00518v1`, lines 524–576):
- `\label{dfn_moment}` & `\label{Eq3}` (`main.tex:524–531`): `SatisfiesMomentEq`,
  `IsAddExponential`, `IsGenMomentSeq`, `IsContGenMomentSeq`.
- Remark 5(a)–(c) (`main.tex:534–561`): `satisfiesMomentEq_fin_one_iff`,
  `SatisfiesMomentEq.eq_zero_of_zero_eq_zero`,
  `SatisfiesMomentEq.zero_eq_zero_or_isAddExponential`, `isGenMomentSeq_div_iff`.
- Theorem 5 (`\label{thm_moment}`, `main.tex:565–575`): `exists_bellPoly_of_isGenMomentSeq`,
  `existsUnique_additive_bellPoly_of_isGenMomentSeq`, `isGenMomentSeq_of_bellPoly`,
  `isGenMomentSeq_iff_exists_bellPoly`, `exists_cont_bellPoly_of_isContGenMomentSeq`,
  `isContGenMomentSeq_of_bellPoly`, `exists_mulAdditive_bellPoly_of_isMulGenMomentSeq`,
  `isMulGenMomentSeq_of_bellPoly`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_00518

/-! ### Generalized moment sequences on additive groups -/

section AdditiveMonoidMoment

variable {G K : Type*} [AddCommMonoid G] [CommSemiring K]

/-- Multi-index binomial moment functional equation
$f_\alpha(x + y) = \sum_{\beta \le \alpha} \binom{\alpha}{\beta} f_\beta(x) f_{\alpha - \beta}(y)$
of rank `r`. -/
def SatisfiesMomentEq {r : ℕ} (f : (Fin r → ℕ) → G → K) : Prop :=
  ∀ (α : Fin r → ℕ) (x y : G),
    f α (x + y) = ∑ β ∈ Finset.Iic α, (multiIndexChoose α β : K) * f β x * f (α - β) y

theorem satisfiesMomentEq_def {r : ℕ} (f : (Fin r → ℕ) → G → K) :
    SatisfiesMomentEq f =
      ∀ (α : Fin r → ℕ) (x y : G),
        f α (x + y) = ∑ β ∈ Finset.Iic α, (multiIndexChoose α β : K) * f β x * f (α - β) y :=
  rfl

@[grind =]
theorem satisfiesMomentEq_iff {r : ℕ} {f : (Fin r → ℕ) → G → K} :
    SatisfiesMomentEq f ↔
      ∀ (α : Fin r → ℕ) (x y : G),
        f α (x + y) = ∑ β ∈ Finset.Iic α, (multiIndexChoose α β : K) * f β x * f (α - β) y :=
  Iff.rfl

theorem satisfiesMomentEq_zero (r : ℕ) :
    SatisfiesMomentEq (0 : (Fin r → ℕ) → G → K) := by
  intro α x y; simp

/-- At $\alpha = 0$, the moment equation specializes to $f_0(x + y) = f_0(x) f_0(y)$. -/
theorem SatisfiesMomentEq.map_add_zero {r : ℕ} {f : (Fin r → ℕ) → G → K}
    (hf : SatisfiesMomentEq f) (x y : G) : f 0 (x + y) = f 0 x * f 0 y := by
  have hIic : (Finset.Iic (0 : Fin r → ℕ)) = {0} := by
    ext β; simp
  have hsub : (0 : Fin r → ℕ) - 0 = 0 := funext fun _ ↦ Nat.sub_zero 0
  simpa [hIic, hsub] using hf 0 x y

/-- If a solution of the moment equation has identically zero generating function $f_0 = 0$, then
every $f_\alpha$ is identically zero. -/
theorem SatisfiesMomentEq.eq_zero_of_zero_eq_zero {r : ℕ} {f : (Fin r → ℕ) → G → K}
    (hf : SatisfiesMomentEq f) (hf0 : f 0 = 0) : ∀ α : Fin r → ℕ, f α = 0 := by
  have hall : ∀ (n : ℕ) (α : Fin r → ℕ), multiIndexSize α = n → f α = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro α hn
        rcases eq_or_ne α 0 with rfl | hne
        · exact hf0
        · ext x
          have hstep := hf α x 0
          rw [add_zero] at hstep; rw [hstep]
          refine Finset.sum_eq_zero fun β hβ ↦ ?_
          rw [Finset.mem_Iic] at hβ
          rcases eq_or_ne β α with rfl | hβne
          · have h0 : f 0 0 = 0 := congrFun hf0 0
            have hsub : β - β = 0 := funext fun j ↦ Nat.sub_self (β j)
            rw [hsub, h0, mul_zero]
          · have hlt : multiIndexSize β < n := by
              rw [← hn]; exact multiIndexSize_strictMono (lt_of_le_of_ne hβ hβne)
            have hβ0 : f β x = 0 := congrFun (ih (multiIndexSize β) hlt β rfl) x
            simp [hβ0]
  exact fun α ↦ hall (multiIndexSize α) α rfl

/-- Rank-1 specialization: a family `f : (Fin 1 → ℕ) → G → K` satisfies `SatisfiesMomentEq` if and
only if its `ℕ`-indexed specialization satisfies the classical binomial moment equation. -/
theorem satisfiesMomentEq_fin_one_iff (f : (Fin 1 → ℕ) → G → K) :
    SatisfiesMomentEq f ↔
      ∀ (n : ℕ) (x y : G),
        f (Pi.single 0 n) (x + y) =
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : K) * f (Pi.single 0 k) x * f (Pi.single 0 (n - k)) y := by
  have hsub_single : ∀ a b : ℕ,
      (Pi.single (0 : Fin 1) a : Fin 1 → ℕ) - Pi.single 0 b = Pi.single 0 (a - b) :=
    fun a b ↦ funext fun j ↦ by fin_cases j; simp
  constructor
  · intro hf n x y
    rw [hf (Pi.single 0 n) x y, Iic_single_eq_map, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (multiIndexChoose (Pi.single 0 n) (Pi.single 0 k) : K) *
        f (Pi.single 0 k) x * f ((Pi.single (0 : Fin 1) n : Fin 1 → ℕ) - Pi.single 0 k) y = _
    rw [multiIndexChoose_single, hsub_single n k]
  · intro hf α x y
    have hα : α = Pi.single 0 (α 0) := funext fun j ↦ by fin_cases j; simp
    rw [hα, hf (α 0) x y, Iic_single_eq_map, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change _ = (multiIndexChoose (Pi.single 0 (α 0)) (Pi.single 0 k) : K) *
      f (Pi.single 0 k) x * f ((Pi.single (0 : Fin 1) (α 0) : Fin 1 → ℕ) - Pi.single 0 k) y
    rw [multiIndexChoose_single, hsub_single (α 0) k]

/-- Nonzero additive exponential $m \colon G \to K$ satisfying $m \neq 0$ and
$m(x + y) = m(x) m(y)$. -/
def IsAddExponential (m : G → K) : Prop := m ≠ 0 ∧ ∀ x y : G, m (x + y) = m x * m y

theorem isAddExponential_def (m : G → K) :
    IsAddExponential m = (m ≠ 0 ∧ ∀ x y : G, m (x + y) = m x * m y) := rfl

@[grind =]
theorem isAddExponential_iff {m : G → K} :
    IsAddExponential m ↔ m ≠ 0 ∧ ∀ x y : G, m (x + y) = m x * m y := Iff.rfl

theorem isAddExponential_const_one [Nontrivial K] :
    IsAddExponential (fun _ : G ↦ (1 : K)) :=
  ⟨fun h ↦ one_ne_zero (congrFun h 0), fun _ _ ↦ (mul_one 1).symm⟩

end AdditiveMonoidMoment

section AdditiveGroupMoment

variable {G K : Type*} [AddCommGroup G]

/-- Generalized moment sequence of rank `r` with nonzero generating function `f 0`. -/
def IsGenMomentSeq [CommSemiring K] (r : ℕ) (f : (Fin r → ℕ) → G → K) : Prop :=
  f 0 ≠ 0 ∧ SatisfiesMomentEq f

theorem isGenMomentSeq_def [CommSemiring K] (r : ℕ) (f : (Fin r → ℕ) → G → K) :
    IsGenMomentSeq r f = (f 0 ≠ 0 ∧ SatisfiesMomentEq f) := rfl

@[simp, grind =]
theorem isGenMomentSeq_iff [CommSemiring K] {r : ℕ} {f : (Fin r → ℕ) → G → K} :
    IsGenMomentSeq r f ↔ f 0 ≠ 0 ∧ SatisfiesMomentEq f := Iff.rfl

/-- Continuous complex-valued generalized moment sequence of rank `r` on a topological abelian
group `G`. -/
def IsContGenMomentSeq [TopologicalSpace G] (r : ℕ) (f : (Fin r → ℕ) → G → ℂ) : Prop :=
  IsGenMomentSeq r f ∧ ∀ α : Fin r → ℕ, Continuous (f α)

theorem isContGenMomentSeq_def [TopologicalSpace G] (r : ℕ) (f : (Fin r → ℕ) → G → ℂ) :
    IsContGenMomentSeq r f = (IsGenMomentSeq r f ∧ ∀ α : Fin r → ℕ, Continuous (f α)) := rfl

@[simp, grind =]
theorem isContGenMomentSeq_iff [TopologicalSpace G] {r : ℕ} {f : (Fin r → ℕ) → G → ℂ} :
    IsContGenMomentSeq r f ↔ IsGenMomentSeq r f ∧ ∀ α : Fin r → ℕ, Continuous (f α) := Iff.rfl

/-- The generating function `f 0` of any `IsGenMomentSeq` is an additive exponential. -/
theorem IsGenMomentSeq.isAddExponential_zero [CommSemiring K] {r : ℕ}
    {f : (Fin r → ℕ) → G → K} (hf : IsGenMomentSeq r f) : IsAddExponential (f 0) :=
  ⟨hf.1, hf.2.map_add_zero⟩

/-- Every additive exponential into a field takes only nonzero values. -/
theorem IsAddExponential.apply_ne_zero [Field K] {m : G → K} (hm : IsAddExponential m) (x : G) :
    m x ≠ 0 := by
  obtain ⟨hne, hmul⟩ := hm
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hne
  intro hx; apply hz
  have h := hmul x (z - x)
  rwa [add_sub_cancel, hx, zero_mul] at h

/-- Every additive exponential into a field maps `0` to `1`. -/
theorem IsAddExponential.map_zero_eq_one [Field K] {m : G → K} (hm : IsAddExponential m) :
    m 0 = 1 := by
  have h := hm.2 0 0; rw [add_zero] at h
  exact mul_left_cancel₀ (hm.apply_ne_zero 0) (by rw [mul_one]; exact h.symm)

/-- For a solution of the moment equation over a field, either $f_0 = 0$ (and then $f_\alpha = 0$
for all $\alpha$) or $f_0$ is a nowhere-vanishing exponential with $f_0(0) = 1$. -/
theorem SatisfiesMomentEq.zero_eq_zero_or_isAddExponential [Field K] {r : ℕ}
    {f : (Fin r → ℕ) → G → K} (hf : SatisfiesMomentEq f) :
    (f 0 = 0 ∧ ∀ α : Fin r → ℕ, f α = 0) ∨
      (IsAddExponential (f 0) ∧ f 0 0 = 1 ∧ ∀ x : G, f 0 x ≠ 0) := by
  rcases eq_or_ne (f 0) 0 with h0 | hne
  · exact Or.inl ⟨h0, hf.eq_zero_of_zero_eq_zero h0⟩
  · have hexp : IsAddExponential (f 0) := ⟨hne, hf.map_add_zero⟩
    exact Or.inr ⟨hexp, hexp.map_zero_eq_one, hexp.apply_ne_zero⟩

/-- Normalization equivalence: `f` is a generalized moment sequence with generating exponential
`m = f 0` if and only if `m` is an additive exponential and `f / m` is a normalized generalized
moment sequence with generating function `1`. -/
theorem isGenMomentSeq_div_iff [Field K] {r : ℕ} (f : (Fin r → ℕ) → G → K) :
    IsGenMomentSeq r f ↔
      IsAddExponential (f 0) ∧
        (fun x ↦ f 0 x / f 0 x) = (fun _ ↦ 1) ∧
        SatisfiesMomentEq (fun α x ↦ f α x / f 0 x) := by
  constructor
  · intro hf
    have hm : IsAddExponential (f 0) := hf.isAddExponential_zero
    refine ⟨hm, funext fun x ↦ div_self (hm.apply_ne_zero x), fun α x y ↦ ?_⟩
    dsimp only
    rw [hf.2 α x y, hm.2 x y, Finset.sum_div]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hx := hm.apply_ne_zero x; have hy := hm.apply_ne_zero y
    field_simp [hx, hy]
  · rintro ⟨hm, _, hdiv⟩
    refine ⟨hm.1, fun α x y ↦ ?_⟩
    have hstep := hdiv α x y; dsimp only at hstep
    have hmul :
        f α (x + y) =
          (∑ β ∈ Finset.Iic α,
              (multiIndexChoose α β : K) * (f β x / f 0 x) * (f (α - β) y / f 0 y)) *
            f 0 (x + y) :=
      (div_eq_iff (hm.apply_ne_zero (x + y))).mp hstep
    rw [hmul, hm.2 x y, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hx := hm.apply_ne_zero x; have hy := hm.apply_ne_zero y
    field_simp [hx, hy]

end AdditiveGroupMoment

/-! ### Bell-polynomial characterization of generalized moment sequences -/

section MomentTheorem

variable {G K : Type*} [AddCommGroup G] [Field K] [CharZero K]

private noncomputable def normMomentSeries {r : ℕ} (f : (Fin r → ℕ) → G → K) (x : G) :
    MvPowerSeries (Fin r) K :=
  fun d ↦ algebraMap ℚ K ((multiIndexFactorial d : ℚ)⁻¹) * (f d x / f 0 x)

private lemma constantCoeff_normMomentSeries {r : ℕ} {f : (Fin r → ℕ) → G → K}
    (hf : IsGenMomentSeq r f) (x : G) :
    MvPowerSeries.constantCoeff (normMomentSeries f x) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change normMomentSeries f x 0 = 1
  simp [normMomentSeries, div_self (hf.isAddExponential_zero.apply_ne_zero x)]

private lemma normMomentSeries_add {r : ℕ} {f : (Fin r → ℕ) → G → K}
    (hf : IsGenMomentSeq r f) (x y : G) :
    normMomentSeries f (x + y) = normMomentSeries f x * normMomentSeries f y := by
  have hdiv := ((isGenMomentSeq_div_iff f).mp hf).2.2
  ext d
  rw [← toFinsupp_coe d, coeff_mul_Iic]
  have hstep := hdiv (d : Fin r → ℕ) x y
  dsimp only at hstep
  change algebraMap ℚ K ((multiIndexFactorial (d : Fin r → ℕ) : ℚ)⁻¹) *
      (f (d : Fin r → ℕ) (x + y) / f 0 (x + y)) =
    ∑ β ∈ Finset.Iic (d : Fin r → ℕ),
      MvPowerSeries.coeff (toFinsupp β) (normMomentSeries f x) *
        MvPowerSeries.coeff (toFinsupp ((d : Fin r → ℕ) - β)) (normMomentSeries f y)
  rw [hstep, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [Finset.mem_Iic] at hβ
  have hchoose :
      algebraMap ℚ K ((multiIndexFactorial (d : Fin r → ℕ) : ℚ)⁻¹) *
          (multiIndexChoose (d : Fin r → ℕ) β : K) =
        algebraMap ℚ K ((multiIndexFactorial β : ℚ)⁻¹) *
          algebraMap ℚ K ((multiIndexFactorial ((d : Fin r → ℕ) - β) : ℚ)⁻¹) := by
    have hq :
        ((multiIndexFactorial (d : Fin r → ℕ) : ℚ)⁻¹) *
            (multiIndexChoose (d : Fin r → ℕ) β : ℚ) =
          ((multiIndexFactorial β : ℚ)⁻¹) *
            ((multiIndexFactorial ((d : Fin r → ℕ) - β) : ℚ)⁻¹) := by
      have hfac :
          (multiIndexChoose (d : Fin r → ℕ) β : ℚ) * (multiIndexFactorial β : ℚ) *
              (multiIndexFactorial ((d : Fin r → ℕ) - β) : ℚ) =
            (multiIndexFactorial (d : Fin r → ℕ) : ℚ) := by
        exact_mod_cast multiIndexChoose_mul_factorial_mul_factorial hβ
      have hch : (multiIndexChoose (d : Fin r → ℕ) β : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (multiIndexChoose_pos hβ).ne'
      have hb : (multiIndexFactorial β : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (multiIndexFactorial_ne_zero _)
      have hab : (multiIndexFactorial ((d : Fin r → ℕ) - β) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (multiIndexFactorial_ne_zero _)
      rw [← hfac]; field_simp [hch, hb, hab]
    simpa [map_mul, map_natCast] using congrArg (algebraMap ℚ K) hq
  change algebraMap ℚ K ((multiIndexFactorial (d : Fin r → ℕ) : ℚ)⁻¹) *
      ((multiIndexChoose (d : Fin r → ℕ) β : K) * (f β x / f 0 x) *
        (f ((d : Fin r → ℕ) - β) y / f 0 y)) =
    (algebraMap ℚ K ((multiIndexFactorial β : ℚ)⁻¹) * (f β x / f 0 x)) *
      (algebraMap ℚ K ((multiIndexFactorial ((d : Fin r → ℕ) - β) : ℚ)⁻¹) *
        (f ((d : Fin r → ℕ) - β) y / f 0 y))
  calc
    algebraMap ℚ K ((multiIndexFactorial (d : Fin r → ℕ) : ℚ)⁻¹) *
        ((multiIndexChoose (d : Fin r → ℕ) β : K) * (f β x / f 0 x) *
          (f ((d : Fin r → ℕ) - β) y / f 0 y))
      = (algebraMap ℚ K ((multiIndexFactorial (d : Fin r → ℕ) : ℚ)⁻¹) *
          (multiIndexChoose (d : Fin r → ℕ) β : K)) *
          (f β x / f 0 x) * (f ((d : Fin r → ℕ) - β) y / f 0 y) := by ring
    _ = _ := by rw [hchoose]; ring

private noncomputable def momentAdditiveSeq {r : ℕ} {f : (Fin r → ℕ) → G → K}
    (hf : IsGenMomentSeq r f) : (Fin r → ℕ) → (G →+ K) :=
  let L : G → MvPowerSeries (Fin r) K := fun x ↦ formalLog (normMomentSeries f x)
  have hL_add : ∀ x y : G, L (x + y) = L x + L y := fun x y ↦ by
    dsimp [L]
    rw [normMomentSeries_add hf x y,
      formalLog_mul (constantCoeff_normMomentSeries hf x) (constantCoeff_normMomentSeries hf y)]
  have hL_zero : L 0 = 0 := by
    have h00 := hL_add 0 0; rw [add_zero] at h00
    exact add_left_cancel (a := L 0) (by simpa using h00.symm)
  fun α ↦
    { toFun := fun x ↦ (multiIndexFactorial α : K) * MvPowerSeries.coeff (toFinsupp α) (L x)
      map_zero' := by simp [hL_zero]
      map_add' := fun x y ↦ by simp [hL_add x y, mul_add] }

private lemma momentAdditiveSeq_apply {r : ℕ} {f : (Fin r → ℕ) → G → K}
    (hf : IsGenMomentSeq r f) (α : Fin r → ℕ) (x : G) :
    momentAdditiveSeq hf α x =
      (multiIndexFactorial α : K) *
        MvPowerSeries.coeff (toFinsupp α) (formalLog (normMomentSeries f x)) := rfl

private lemma momentAdditiveSeq_zero {r : ℕ} {f : (Fin r → ℕ) → G → K}
    (hf : IsGenMomentSeq r f) : momentAdditiveSeq hf 0 = 0 := by
  ext x; simp [momentAdditiveSeq_apply]

private lemma evalMvBellPoly_momentAdditiveSeq {r : ℕ} {f : (Fin r → ℕ) → G → K}
    (hf : IsGenMomentSeq r f) (α : Fin r → ℕ) (x : G) :
    f α x = evalMvBellPoly (fun β ↦ momentAdditiveSeq hf β x) α * f 0 x := by
  have hin :
      expInputSeries (fun β ↦ momentAdditiveSeq hf β x) = formalLog (normMomentSeries f x) := by
    ext d
    change (if d = 0 then 0 else
      algebraMap ℚ K ((multiIndexFactorial d : ℚ)⁻¹) * momentAdditiveSeq hf d x) =
        MvPowerSeries.coeff d (formalLog (normMomentSeries f x))
    split_ifs with hd
    · subst hd; simp [MvPowerSeries.coeff_zero_eq_constantCoeff]
    · rw [momentAdditiveSeq_apply, toFinsupp_coe, ← mul_assoc, algebraMap_inv_mul_factorial,
        one_mul]
  rw [evalMvBellPoly_eq_formalExp, hin,
    formalExp_formalLog (constantCoeff_normMomentSeries hf x)]
  change f α x =
    (multiIndexFactorial α : K) * MvPowerSeries.coeff (toFinsupp α) (normMomentSeries f x) * f 0 x
  have hnorm :
      MvPowerSeries.coeff (toFinsupp α) (normMomentSeries f x) =
        algebraMap ℚ K ((multiIndexFactorial α : ℚ)⁻¹) * (f α x / f 0 x) := rfl
  rw [hnorm, ← mul_assoc, mul_comm (multiIndexFactorial α : K), algebraMap_inv_mul_factorial,
    one_mul, div_mul_cancel₀ _ (hf.isAddExponential_zero.apply_ne_zero x)]

/-- Pointwise uniqueness of Bell-polynomial additive coordinates normalized by `a₁ 0 = a₂ 0` when
multiplied by a nowhere-vanishing function `m`. -/
theorem eq_of_bellPoly_mul_eq {X : Type*} {r : ℕ} {m : X → K} (hm : ∀ x : X, m x ≠ 0)
    {a₁ a₂ : (Fin r → ℕ) → X → K} (h0 : ∀ x : X, a₁ 0 x = a₂ 0 x)
    (h : ∀ (α : Fin r → ℕ) (x : X),
      evalMvBellPoly (fun β ↦ a₁ β x) α * m x =
        evalMvBellPoly (fun β ↦ a₂ β x) α * m x) : a₁ = a₂ := by
  have hpt : ∀ x : X, (fun β ↦ a₁ β x) = (fun β ↦ a₂ β x) := fun x ↦
    eq_of_evalMvBellPoly_eq (h0 x) fun α ↦ mul_right_cancel₀ (hm x) (h α x)
  ext α x; exact congrFun (hpt x) α

/-- Unique normalized additive Bell-polynomial representation of a generalized moment sequence of
rank `r`: there exists a unique family of additive maps `a : (Fin r → ℕ) → (G →+ K)` with
`a 0 = 0` such that $f_\alpha(x) = B_\alpha(a(x)) f_0(x)$ for all $\alpha$ and $x$. -/
theorem existsUnique_additive_bellPoly_of_isGenMomentSeq {r : ℕ} {f : (Fin r → ℕ) → G → K}
    (hf : IsGenMomentSeq r f) :
    ∃! a : (Fin r → ℕ) → (G →+ K),
      a 0 = 0 ∧ ∀ (α : Fin r → ℕ) (x : G),
        f α x = evalMvBellPoly (fun β ↦ a β x) α * f 0 x := by
  refine ⟨momentAdditiveSeq hf,
    ⟨momentAdditiveSeq_zero hf, evalMvBellPoly_momentAdditiveSeq hf⟩, ?_⟩
  rintro a' ⟨ha'0, ha'eq⟩
  have hfun : (fun α x ↦ a' α x) = (fun α x ↦ momentAdditiveSeq hf α x) :=
    eq_of_bellPoly_mul_eq hf.isAddExponential_zero.apply_ne_zero
      (fun x ↦ by simp [ha'0, momentAdditiveSeq_zero hf])
      (fun α x ↦ by rw [← ha'eq α x, ← evalMvBellPoly_momentAdditiveSeq hf α x])
  ext α x; exact congrFun (congrFun hfun α) x

/-- Forward Bell-polynomial representation for a generalized moment sequence of rank `r`: there
exist an additive exponential `m : G → K` (namely `f 0`) and additive functions
`a : (Fin r → ℕ) → (G →+ K)` with `a 0 = 0` such that $f_\alpha(x) = B_\alpha(a(x)) m(x)$ for all
$\alpha$ and $x$. -/
theorem exists_bellPoly_of_isGenMomentSeq {r : ℕ} {f : (Fin r → ℕ) → G → K}
    (hf : IsGenMomentSeq r f) :
    ∃ (m : G → K) (a : (Fin r → ℕ) → (G →+ K)),
      IsAddExponential m ∧ m = f 0 ∧ a 0 = 0 ∧
        ∀ (α : Fin r → ℕ) (x : G), f α x = evalMvBellPoly (fun β ↦ a β x) α * m x := by
  obtain ⟨a, ⟨ha0, haeq⟩, _⟩ := existsUnique_additive_bellPoly_of_isGenMomentSeq hf
  exact ⟨f 0, a, hf.isAddExponential_zero, rfl, ha0, haeq⟩

/-- Bell-polynomial representation for any solution of `SatisfiesMomentEq` (including the
identically zero solution): there exist a multiplicative map `m : G → K` (`m = f 0`, satisfying
`∀ x y, m (x + y) = m x * m y`) and additive functions `a : (Fin r → ℕ) → (G →+ K)` with
`a 0 = 0` such that $f_\alpha(x) = B_\alpha(a(x)) m(x)$ for all $\alpha$ and $x$. -/
theorem exists_bellPoly_of_satisfiesMomentEq {r : ℕ} {f : (Fin r → ℕ) → G → K}
    (hf : SatisfiesMomentEq f) :
    ∃ (m : G → K) (a : (Fin r → ℕ) → (G →+ K)),
      m = f 0 ∧ (∀ x y : G, m (x + y) = m x * m y) ∧ a 0 = 0 ∧
        ∀ (α : Fin r → ℕ) (x : G), f α x = evalMvBellPoly (fun β ↦ a β x) α * m x := by
  rcases eq_or_ne (f 0) 0 with h0 | hne
  · have hall := hf.eq_zero_of_zero_eq_zero h0
    refine ⟨0, 0, h0.symm, fun _ _ ↦ (mul_zero 0).symm, rfl, fun α x ↦ ?_⟩
    simp [hall α]
  · obtain ⟨_, a, hm, rfl, ha0, haeq⟩ := exists_bellPoly_of_isGenMomentSeq ⟨hne, hf⟩
    exact ⟨f 0, a, rfl, hm.2, ha0, haeq⟩

end MomentTheorem

section MomentConverseAndContinuous

/-- Any sequence of the form $f_\alpha(x) = B_\alpha(a(x)) m(x)$ with multiplicative `m` and
additive coordinate maps `a β` satisfies the multi-index binomial moment equation. -/
theorem satisfiesMomentEq_of_bellPoly {G K : Type*} [AddCommMonoid G] [CommRing K] [Algebra ℚ K]
    {r : ℕ} {m : G → K} (hm : ∀ x y : G, m (x + y) = m x * m y)
    (a : (Fin r → ℕ) → G → K) (ha : ∀ (β : Fin r → ℕ) (x y : G), a β (x + y) = a β x + a β y) :
    SatisfiesMomentEq (fun α x ↦ evalMvBellPoly (fun β ↦ a β x) α * m x) := by
  intro α x y
  dsimp only
  have hadd : (fun β ↦ a β (x + y)) = fun β ↦ a β x + a β y := funext fun β ↦ ha β x y
  rw [hadd, evalMvBellPoly_add, hm x y, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  ring

/-- Converse Bell-polynomial theorem: for any additive exponential `m : G → K` and any family of
additive maps `a : (Fin r → ℕ) → (G →+ K)`, the sequence
$f_\alpha(x) = B_\alpha(a(x)) m(x)$ is a generalized moment sequence of rank `r` with generating
function $f_0 = m$. -/
theorem isGenMomentSeq_of_bellPoly {G K : Type*} [AddCommGroup G] [CommRing K] [Algebra ℚ K]
    {r : ℕ} {m : G → K} (hm : IsAddExponential m) (a : (Fin r → ℕ) → (G →+ K)) :
    IsGenMomentSeq r (fun α x ↦ evalMvBellPoly (fun β ↦ a β x) α * m x) ∧
      (fun x ↦ evalMvBellPoly (fun β ↦ a β x) (0 : Fin r → ℕ) * m x) = m := by
  have hf0 : (fun x ↦ evalMvBellPoly (fun β ↦ a β x) (0 : Fin r → ℕ) * m x) = m := by
    ext x; simp
  refine ⟨⟨?_, satisfiesMomentEq_of_bellPoly hm.2 (fun β x ↦ a β x)
    (fun β x y ↦ (a β).map_add x y)⟩, hf0⟩
  simpa [hf0] using hm.1

/-- Characterization of generalized moment sequences of rank `r` over a field of characteristic
zero by additive Bell-polynomial representations. -/
theorem isGenMomentSeq_iff_exists_bellPoly {G K : Type*} [AddCommGroup G] [Field K] [CharZero K]
    {r : ℕ} (f : (Fin r → ℕ) → G → K) :
    IsGenMomentSeq r f ↔
      ∃ (m : G → K) (a : (Fin r → ℕ) → (G →+ K)),
        IsAddExponential m ∧ a 0 = 0 ∧
          ∀ (α : Fin r → ℕ) (x : G), f α x = evalMvBellPoly (fun β ↦ a β x) α * m x := by
  constructor
  · intro hf
    obtain ⟨m, a, hm, _, ha0, haeq⟩ := exists_bellPoly_of_isGenMomentSeq hf
    exact ⟨m, a, hm, ha0, haeq⟩
  · rintro ⟨m, a, hm, _, haeq⟩
    have hfeq : f = fun α x ↦ evalMvBellPoly (fun β ↦ a β x) α * m x := by
      ext α x; exact haeq α x
    rw [hfeq]; exact (isGenMomentSeq_of_bellPoly hm a).1

/-- Continuous complex-valued forward Bell-polynomial theorem: if `f : (Fin r → ℕ) → G → ℂ` is a
continuous generalized moment sequence of rank `r` on a topological abelian group `G`, then there
exist a continuous exponential `m = f 0` and continuous additive functions
`a : (Fin r → ℕ) → (G →+ ℂ)` with `a 0 = 0` such that $f_\alpha(x) = B_\alpha(a(x)) m(x)$. -/
theorem exists_cont_bellPoly_of_isContGenMomentSeq {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] {r : ℕ} {f : (Fin r → ℕ) → G → ℂ} (hf : IsContGenMomentSeq r f) :
    ∃ (m : G → ℂ) (a : (Fin r → ℕ) → (G →+ ℂ)),
      IsAddExponential m ∧ Continuous m ∧ m = f 0 ∧ a 0 = 0 ∧
        (∀ α : Fin r → ℕ, Continuous (a α)) ∧
        ∀ (α : Fin r → ℕ) (x : G), f α x = evalMvBellPoly (fun β ↦ a β x) α * m x := by
  have hgen : IsGenMomentSeq r f := hf.1
  refine ⟨f 0, momentAdditiveSeq hgen, hgen.isAddExponential_zero, hf.2 0, rfl,
    momentAdditiveSeq_zero hgen, fun α ↦ ?_, evalMvBellPoly_momentAdditiveSeq hgen⟩
  have hfun :
      (fun x : G ↦ momentAdditiveSeq hgen α x) =
        fun x : G ↦ (multiIndexFactorial α : ℂ) *
          MvPowerSeries.coeff (toFinsupp α) (formalLog (normMomentSeries f x)) := rfl
  change Continuous (fun x : G ↦ momentAdditiveSeq hgen α x)
  rw [hfun]
  refine continuous_const.mul (continuous_coeff_formalLog (fun d ↦ ?_) (toFinsupp α))
  change Continuous fun x : G ↦ normMomentSeries f x d
  dsimp [normMomentSeries]
  exact continuous_const.mul
    ((hf.2 d).div (hf.2 0) hgen.isAddExponential_zero.apply_ne_zero)

/-- Continuous complex-valued converse Bell-polynomial theorem: for any continuous exponential
`m : G → ℂ` and continuous additive maps `a : (Fin r → ℕ) → (G →+ ℂ)`, the sequence
$f_\alpha(x) = B_\alpha(a(x)) m(x)$ is a continuous generalized moment sequence of rank `r`
associated with `m`. -/
theorem isContGenMomentSeq_of_bellPoly {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {r : ℕ} {m : G → ℂ} (hm : IsAddExponential m) (hm_cont : Continuous m)
    (a : (Fin r → ℕ) → (G →+ ℂ)) (ha_cont : ∀ α : Fin r → ℕ, Continuous (a α)) :
    IsContGenMomentSeq r (fun α x ↦ evalMvBellPoly (fun β ↦ a β x) α * m x) ∧
      (fun x ↦ evalMvBellPoly (fun β ↦ a β x) (0 : Fin r → ℕ) * m x) = m := by
  obtain ⟨hgen, hf0⟩ := isGenMomentSeq_of_bellPoly hm a
  exact ⟨⟨hgen, fun α ↦ (continuous_evalMvBellPoly ha_cont α).mul hm_cont⟩, hf0⟩

end MomentConverseAndContinuous

/-! ### Multiplicative-group generalized moment sequences -/

section MultiplicativeMonoidMoment

variable {G K : Type*} [CommMonoid G] [CommSemiring K]

/-- Multiplicative-group binomial moment functional equation
$f_\alpha(x y) = \sum_{\beta \le \alpha} \binom{\alpha}{\beta} f_\beta(x) f_{\alpha - \beta}(y)$
of rank `r`. -/
def SatisfiesMulMomentEq {r : ℕ} (f : (Fin r → ℕ) → G → K) : Prop :=
  ∀ (α : Fin r → ℕ) (x y : G),
    f α (x * y) = ∑ β ∈ Finset.Iic α, (multiIndexChoose α β : K) * f β x * f (α - β) y

theorem satisfiesMulMomentEq_def {r : ℕ} (f : (Fin r → ℕ) → G → K) :
    SatisfiesMulMomentEq f =
      ∀ (α : Fin r → ℕ) (x y : G),
        f α (x * y) = ∑ β ∈ Finset.Iic α, (multiIndexChoose α β : K) * f β x * f (α - β) y :=
  rfl

@[grind =]
theorem satisfiesMulMomentEq_iff {r : ℕ} {f : (Fin r → ℕ) → G → K} :
    SatisfiesMulMomentEq f ↔
      ∀ (α : Fin r → ℕ) (x y : G),
        f α (x * y) = ∑ β ∈ Finset.Iic α, (multiIndexChoose α β : K) * f β x * f (α - β) y :=
  Iff.rfl

theorem satisfiesMulMomentEq_zero (r : ℕ) :
    SatisfiesMulMomentEq (0 : (Fin r → ℕ) → G → K) := by
  intro α x y; simp

private lemma satisfiesMomentEq_toMul_iff {r : ℕ} (f : (Fin r → ℕ) → G → K) :
    SatisfiesMomentEq (fun α (x : Additive G) ↦ f α (Additive.toMul x)) ↔
      SatisfiesMulMomentEq f :=
  ⟨fun h α x y ↦ h α (Additive.ofMul x) (Additive.ofMul y),
   fun h α x y ↦ h α (Additive.toMul x) (Additive.toMul y)⟩

/-- If a solution of the multiplicative moment equation has $f_0 = 0$, then $f_\alpha = 0$ for all
$\alpha$. -/
theorem SatisfiesMulMomentEq.eq_zero_of_zero_eq_zero {r : ℕ} {f : (Fin r → ℕ) → G → K}
    (hf : SatisfiesMulMomentEq f) (hf0 : f 0 = 0) : ∀ α : Fin r → ℕ, f α = 0 := by
  have hadd : SatisfiesMomentEq (fun α (x : Additive G) ↦ f α (Additive.toMul x)) :=
    (satisfiesMomentEq_toMul_iff f).mpr hf
  have h0 : (fun x : Additive G ↦ f 0 (Additive.toMul x)) = 0 :=
    funext fun x ↦ congrFun hf0 (Additive.toMul x)
  have hall := hadd.eq_zero_of_zero_eq_zero h0
  exact fun α ↦ funext fun x ↦ congrFun (hall α) (Additive.ofMul x)

/-- Nonzero multiplicative exponential $m \colon G \to K$ satisfying $m \neq 0$ and
$m(x y) = m(x) m(y)$. -/
def IsMulExponential (m : G → K) : Prop := m ≠ 0 ∧ ∀ x y : G, m (x * y) = m x * m y

theorem isMulExponential_def (m : G → K) :
    IsMulExponential m = (m ≠ 0 ∧ ∀ x y : G, m (x * y) = m x * m y) := rfl

@[grind =]
theorem isMulExponential_iff {m : G → K} :
    IsMulExponential m ↔ m ≠ 0 ∧ ∀ x y : G, m (x * y) = m x * m y := Iff.rfl

theorem isMulExponential_const_one [Nontrivial K] :
    IsMulExponential (fun _ : G ↦ (1 : K)) :=
  ⟨fun h ↦ one_ne_zero (congrFun h 1), fun _ _ ↦ (mul_one 1).symm⟩

private lemma isAddExponential_toMul_iff (m : G → K) :
    IsAddExponential (fun x : Additive G ↦ m (Additive.toMul x)) ↔ IsMulExponential m := by
  constructor
  · rintro ⟨hne, hmul⟩
    refine ⟨fun hm0 ↦ hne (funext fun x ↦ congrFun hm0 (Additive.toMul x)),
      fun x y ↦ hmul (Additive.ofMul x) (Additive.ofMul y)⟩
  · rintro ⟨hne, hmul⟩
    refine ⟨fun hm0 ↦ hne (funext fun x ↦ congrFun hm0 (Additive.ofMul x)),
      fun x y ↦ hmul (Additive.toMul x) (Additive.toMul y)⟩

end MultiplicativeMonoidMoment

section MultiplicativeGroupMoment

variable {G K : Type*} [CommGroup G]

/-- Generalized moment sequence of rank `r` on a commutative multiplicative group `G`. -/
def IsMulGenMomentSeq [CommSemiring K] (r : ℕ) (f : (Fin r → ℕ) → G → K) : Prop :=
  f 0 ≠ 0 ∧ SatisfiesMulMomentEq f

theorem isMulGenMomentSeq_def [CommSemiring K] (r : ℕ) (f : (Fin r → ℕ) → G → K) :
    IsMulGenMomentSeq r f = (f 0 ≠ 0 ∧ SatisfiesMulMomentEq f) := rfl

@[simp, grind =]
theorem isMulGenMomentSeq_iff [CommSemiring K] {r : ℕ} {f : (Fin r → ℕ) → G → K} :
    IsMulGenMomentSeq r f ↔ f 0 ≠ 0 ∧ SatisfiesMulMomentEq f := Iff.rfl

private lemma isGenMomentSeq_toMul_iff [CommSemiring K] {r : ℕ} (f : (Fin r → ℕ) → G → K) :
    IsGenMomentSeq r (fun α (x : Additive G) ↦ f α (Additive.toMul x)) ↔
      IsMulGenMomentSeq r f := by
  rw [isGenMomentSeq_iff, isMulGenMomentSeq_iff, satisfiesMomentEq_toMul_iff]
  refine and_congr_left' ⟨fun hne h0 ↦ hne ?_, fun hne h0 ↦ hne ?_⟩
  · exact funext fun x ↦ congrFun h0 (Additive.toMul x)
  · exact funext fun x ↦ congrFun h0 (Additive.ofMul x)

/-- The generating function `f 0` of any `IsMulGenMomentSeq` is a multiplicative exponential. -/
theorem IsMulGenMomentSeq.isMulExponential_zero [CommSemiring K] {r : ℕ}
    {f : (Fin r → ℕ) → G → K} (hf : IsMulGenMomentSeq r f) : IsMulExponential (f 0) :=
  (isAddExponential_toMul_iff (f 0)).mp
    (((isGenMomentSeq_toMul_iff f).mpr hf).isAddExponential_zero)

/-- Every multiplicative exponential into a field takes only nonzero values. -/
theorem IsMulExponential.apply_ne_zero [Field K] {m : G → K}
    (hm : IsMulExponential m) (x : G) : m x ≠ 0 :=
  ((isAddExponential_toMul_iff m).mpr hm).apply_ne_zero (Additive.ofMul x)

/-- Every multiplicative exponential into a field maps `1` to `1`. -/
theorem IsMulExponential.map_one_eq_one [Field K] {m : G → K}
    (hm : IsMulExponential m) : m 1 = 1 :=
  ((isAddExponential_toMul_iff m).mpr hm).map_zero_eq_one

/-- Normalization equivalence on a multiplicative group: `f` is a generalized moment sequence iff
`f 0` is a multiplicative exponential and `f / f 0` is a normalized multiplicative moment
sequence. -/
theorem isMulGenMomentSeq_div_iff [Field K] {r : ℕ} (f : (Fin r → ℕ) → G → K) :
    IsMulGenMomentSeq r f ↔
      IsMulExponential (f 0) ∧
        (fun x ↦ f 0 x / f 0 x) = (fun _ ↦ 1) ∧
        SatisfiesMulMomentEq (fun α x ↦ f α x / f 0 x) := by
  rw [← isGenMomentSeq_toMul_iff, isGenMomentSeq_div_iff, isAddExponential_toMul_iff]
  have hdiv := satisfiesMomentEq_toMul_iff (fun α x ↦ f α x / f 0 x)
  change (IsMulExponential (f 0) ∧
      (fun x ↦ f 0 (Additive.toMul x) / f 0 (Additive.toMul x)) = (fun _ ↦ 1) ∧
      SatisfiesMomentEq (fun α (x : Additive G) ↦
        (fun α y ↦ f α y / f 0 y) α (Additive.toMul x))) ↔ _
  rw [hdiv]
  refine and_congr_right' (and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · exact funext fun x ↦ congrFun h (Additive.ofMul x)
  · exact funext fun x ↦ congrFun h (Additive.toMul x)

/-- Bell-polynomial characterization of generalized moment sequences on a commutative
multiplicative group `G` over a field `K` of characteristic zero: there exists a unique family
`a : (Fin r → ℕ) → G → K` with `a 0 = 0` such that each `a α` is a logarithm-type homomorphism
$a_\alpha(x y) = a_\alpha(x) + a_\alpha(y)$ and $f_\alpha(x) = B_\alpha(a(x)) f_0(x)$ for all
$\alpha$ and $x$. -/
theorem exists_mulAdditive_bellPoly_of_isMulGenMomentSeq [Field K] [CharZero K] {r : ℕ}
    {f : (Fin r → ℕ) → G → K} (hf : IsMulGenMomentSeq r f) :
    ∃ a : (Fin r → ℕ) → G → K,
      a 0 = 0 ∧
      (∀ (α : Fin r → ℕ) (x y : G), a α (x * y) = a α x + a α y) ∧
      (∀ (α : Fin r → ℕ) (x : G), f α x = evalMvBellPoly (fun β ↦ a β x) α * f 0 x) ∧
      ∀ a' : (Fin r → ℕ) → G → K,
        a' 0 = 0 →
        (∀ (α : Fin r → ℕ) (x : G), f α x = evalMvBellPoly (fun β ↦ a' β x) α * f 0 x) →
        a' = a := by
  have hf_add : IsGenMomentSeq r (fun α (x : Additive G) ↦ f α (Additive.toMul x)) :=
    (isGenMomentSeq_toMul_iff f).mpr hf
  obtain ⟨a_add, ⟨ha0, haeq⟩, _⟩ := existsUnique_additive_bellPoly_of_isGenMomentSeq hf_add
  let a : (Fin r → ℕ) → G → K := fun α x ↦ a_add α (Additive.ofMul x)
  have ha0' : a 0 = 0 := by ext x; simp [a, ha0]
  have hamul : ∀ (α : Fin r → ℕ) (x y : G), a α (x * y) = a α x + a α y := fun α x y ↦
    (a_add α).map_add (Additive.ofMul x) (Additive.ofMul y)
  have harep : ∀ (α : Fin r → ℕ) (x : G), f α x = evalMvBellPoly (fun β ↦ a β x) α * f 0 x :=
    fun α x ↦ haeq α (Additive.ofMul x)
  refine ⟨a, ha0', hamul, harep, fun a' ha'0 ha'rep ↦ ?_⟩
  exact eq_of_bellPoly_mul_eq hf.isMulExponential_zero.apply_ne_zero
    (fun x ↦ by simp [ha'0, ha0']) (fun α x ↦ by rw [← ha'rep α x, ← harep α x])

/-- Converse Bell-polynomial theorem on a commutative multiplicative group `G`: for any
multiplicative exponential `m : G → K` and any family `a : (Fin r → ℕ) → G → K` satisfying
$a_\beta(x y) = a_\beta(x) + a_\beta(y)$, the sequence $f_\alpha(x) = B_\alpha(a(x)) m(x)$ is a
multiplicative generalized moment sequence of rank `r` with $f_0 = m$. -/
theorem isMulGenMomentSeq_of_bellPoly [CommRing K] [Algebra ℚ K] {r : ℕ}
    {m : G → K} (hm : IsMulExponential m)
    (a : (Fin r → ℕ) → G → K) (ha : ∀ (β : Fin r → ℕ) (x y : G), a β (x * y) = a β x + a β y) :
    IsMulGenMomentSeq r (fun α x ↦ evalMvBellPoly (fun β ↦ a β x) α * m x) ∧
      (fun x ↦ evalMvBellPoly (fun β ↦ a β x) (0 : Fin r → ℕ) * m x) = m := by
  have hm_add : IsAddExponential (fun x : Additive G ↦ m (Additive.toMul x)) :=
    (isAddExponential_toMul_iff m).mpr hm
  let a_add : (Fin r → ℕ) → (Additive G →+ K) := fun β ↦
    { toFun := fun x ↦ a β (Additive.toMul x)
      map_zero' := by
        have h11 := ha β 1 1; rw [mul_one] at h11
        exact add_left_cancel (a := a β 1) (by simpa using h11.symm)
      map_add' := fun x y ↦ ha β (Additive.toMul x) (Additive.toMul y) }
  obtain ⟨hgen, hf0⟩ := isGenMomentSeq_of_bellPoly hm_add a_add
  exact ⟨(isGenMomentSeq_toMul_iff _).mp hgen, funext fun x ↦ congrFun hf0 (Additive.ofMul x)⟩

end MultiplicativeGroupMoment

end Papers.arxiv_2403_00518
