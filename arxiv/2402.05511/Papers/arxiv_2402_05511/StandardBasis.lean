module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyrille Chenavier, Thomas Cluzeau, Adya
   Musson-Leymarie, "Topological closure of formal power series ideals and application to
   topological rewriting theory", arXiv:2402.05511, https://arxiv.org/abs/2402.05511, DOI:
   https://doi.org/10.1016/j.jsc.2024.102416. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.InitialIdealDim
public import Papers.arxiv_2402_05511.AdicMetric

import Mathlib.Data.Finsupp.PWO
import Mathlib.Order.WellFoundedSet

/-!
# Leading Monomials and Standard Bases of Formal Power Series Ideals

For an index type `σ`, a semiring `R`, and a monomial order `m : MonomialOrder σ`, this module
develops the leading-monomial, leading-coefficient, remainder, and standard-basis theory on
`MvPowerSeries σ R`, together with degree-compatible bridges to `MvPowerSeries.order`,
`MvPowerSeries.adicDist`, and `Filter.Tendsto` for downstream closedness and rewriting proofs.

Following `source.tex` (Subsection 2.2), the paper's opposite
order `<_op` reverses the well-ordered monomial order `m`, so for a nonzero formal power series
`f`, its leading monomial `leadingMonomial m f` is the `m`-minimum exponent appearing with
nonzero coefficient (totalized to `0` at `f = 0`).

## Main declarations

- Monomial-order degree growth: `MonomialOrder.tendsto_degree_atTop_of_strictMono`,
  `MonomialOrder.IsDegreeCompatible.monotone_degree`.
- Leading monomial, coefficient, and remainder: `MvPowerSeries.leadingMonomial`,
  `MvPowerSeries.leadingMonomial_def`, `MvPowerSeries.leadingMonomial_zero`,
  `MvPowerSeries.coeff_leadingMonomial_ne_zero`,
  `MvPowerSeries.leadingMonomial_le_of_coeff_ne_zero`,
  `MvPowerSeries.coeff_eq_zero_of_lt_leadingMonomial`, `MvPowerSeries.leadingMonomial_le_iff`,
  `MvPowerSeries.leadingMonomial_eq_of_isLeast`, `MvPowerSeries.leadingMonomial_monomial`,
  `MvPowerSeries.leadingCoeff`, `MvPowerSeries.leadingCoeff_def`,
  `MvPowerSeries.leadingCoeff_ne_zero_iff`, `MvPowerSeries.remainder`,
  `MvPowerSeries.remainder_def`, `MvPowerSeries.monomial_leadingMonomial_sub_remainder`,
  `MvPowerSeries.coeff_leadingMonomial_remainder`, `MvPowerSeries.coeff_remainder_of_le`,
  `MvPowerSeries.leadingMonomial_lt_leadingMonomial_remainder`.
- Operational properties: `MvPowerSeries.leadingMonomial_monomial_one_mul`,
  `MvPowerSeries.leadingCoeff_monomial_one_mul`, `MvPowerSeries.remainder_monomial_one_mul`,
  `MvPowerSeries.leadingMonomial_smul`, `MvPowerSeries.leadingMonomial_C_mul`,
  `MvPowerSeries.leadingMonomial_mul`, `MvPowerSeries.leadingMonomial_add_ge_min`,
  `MvPowerSeries.leadingMonomial_sub_ge_min`, `MvPowerSeries.leadingMonomial_add_eq_left_of_lt`,
  `MvPowerSeries.leadingMonomial_sub_eq_left_of_lt`.
- Degree-compatible valuation and convergence bridges:
  `MvPowerSeries.coeff_eq_zero_of_degree_lt_degree_leadingMonomial`,
  `MvPowerSeries.order_eq_degree_leadingMonomial`,
  `MvPowerSeries.adicDist_zero_eq_inv_two_pow_degree_leadingMonomial`,
  `MvPowerSeries.adicDist_zero_le_inv_two_pow_of_le_leadingMonomial`,
  `MvPowerSeries.adicDist_le_inv_two_pow_of_forall_lt_coeff_eq`,
  `MvPowerSeries.leadingMonomial_eq_of_adicDist_lt`,
  `MvPowerSeries.degree_leadingMonomial_le_degree_leadingMonomial_remainder`,
  `MvPowerSeries.tendsto_degree_leadingMonomial_atTop`,
  `MvPowerSeries.tendsto_adicDist_zero_of_strictMono_leadingMonomial`,
  `MvPowerSeries.WithAdicMetric.tendsto_zero_of_strictMono_leadingMonomial`.
- Standard bases and Dickson existence: `MvPowerSeries.leadingMonomialSet`,
  `MvPowerSeries.mem_leadingMonomialSet_iff`, `MvPowerSeries.IsStandardBasis`,
  `MvPowerSeries.isStandardBasis_iff`, `MvPowerSeries.isStandardBasis_iff_leadingMonomialSet`,
  `MvPowerSeries.isStandardBasis_span_singleton`,
  `MvPowerSeries.exists_finset_isStandardBasis`.
- Concrete witnesses and errata counterexamples in `MvPowerSeries (Fin 2) ℚ`:
  `MvPowerSeries.isStandardBasis_span_X_zero`,
  `MvPowerSeries.isStandardBasis_span_X_zero_sub_X_one_sq`,
  `MvPowerSeries.not_isStandardBasis_singleton_zero_span_X_zero`,
  `MvPowerSeries.erratum_strict_lt_counterexample`,
  `MvPowerSeries.erratum_cancellation_counterexample`.

## Source correspondence

- `source.tex` (`arXiv:2402.05511`, Subsection 2.2, lines
  327–363):
  - Lines 331–333 (degree compatibility): reuses `MonomialOrder.IsDegreeCompatible` from
    `PaperLib.RingTheory.Groebner.InitialIdealDim`.
  - Lines 333–342 (`\lm`, `\lc`, `\rem`): `MvPowerSeries.leadingMonomial`,
    `MvPowerSeries.leadingCoeff`, `MvPowerSeries.remainder`,
    `MvPowerSeries.leadingMonomial_lt_leadingMonomial_remainder`.
  - Lines 344–351 (properties of `\lm`): `MvPowerSeries.leadingMonomial_monomial_one_mul`,
    `MvPowerSeries.leadingMonomial_add_ge_min`, `MvPowerSeries.leadingMonomial_smul`.
  - Lines 354–362 (standard basis definition and finite existence):
    `MvPowerSeries.IsStandardBasis`, `MvPowerSeries.exists_finset_isStandardBasis`.
  - Downstream bridges for Subsection 3.1 and Subsection 4.2:
    `MvPowerSeries.order_eq_degree_leadingMonomial`,
    `MvPowerSeries.adicDist_zero_eq_inv_two_pow_degree_leadingMonomial`,
    `MvPowerSeries.leadingMonomial_eq_of_adicDist_lt`,
    `MvPowerSeries.adicDist_le_inv_two_pow_of_forall_lt_coeff_eq`,
    `MonomialOrder.tendsto_degree_atTop_of_strictMono`,
    `MvPowerSeries.WithAdicMetric.tendsto_zero_of_strictMono_leadingMonomial`.

## Formalization Notes

- In `source.tex` (Subsection 2.2, lines 347–348), the additive
  leading-monomial property is stated with strict inequality
  `\lm(f + g) <_\mathrm{op} \max_{<_\mathrm{op}}\{\lm(f), \lm(g)\}` for all `f, g \ne 0`,
  omitting both the non-strict equality case (e.g., `f = 1`, `g = X 0`) and the cancellation case
  `f + g = 0` (e.g., `f = 1`, `g = -1`). `MvPowerSeries.leadingMonomial_add_ge_min` formalizes
  the sharp non-strict inequality assuming `f + g ≠ 0`, and
  `MvPowerSeries.erratum_strict_lt_counterexample` /
  `MvPowerSeries.erratum_cancellation_counterexample` witness both discrepancies in
  `MvPowerSeries (Fin 2) ℚ` under `MonomialOrder.degLex`.
-/

@[expose] public section

open Filter Topology
open scoped MonomialOrder

/-! ### 1. Degree growth along monotone and strictly monotone monomial sequences -/

namespace MonomialOrder

/-- Over finitely many variables, any sequence of monomial exponents that is strictly increasing
for a monomial order `m` has total degree tending to `atTop`. -/
theorem tendsto_degree_atTop_of_strictMono {σ : Type*} [Finite σ] (m : MonomialOrder σ)
    {u : ℕ → σ →₀ ℕ} (hu : StrictMono (fun k ↦ m.toSyn (u k))) :
    Tendsto (fun k ↦ (u k).degree) atTop atTop := by
  classical
  rw [tendsto_atTop_atTop]
  intro b
  have hu_inj : Function.Injective u := fun j k hjk ↦ hu.injective (congrArg m.toSyn hjk)
  have hpre : (u ⁻¹' {d : σ →₀ ℕ | d.degree < b}).Finite :=
    (Finsupp.finite_of_degree_lt b).preimage hu_inj.injOn
  refine ⟨hpre.toFinset.sup (· + 1), fun k hk ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hk_mem : k ∈ hpre.toFinset := hpre.mem_toFinset.mpr hlt
  have hle : k + 1 ≤ hpre.toFinset.sup (· + 1) :=
    Finset.le_sup (f := fun n ↦ n + 1) hk_mem
  omega

/-- For a degree-compatible monomial order `m`, any `m`-monotone sequence of monomial exponents has
monotone total degree. -/
theorem IsDegreeCompatible.monotone_degree {σ ι : Type*} [Preorder ι] {m : MonomialOrder σ}
    (hm : m.IsDegreeCompatible) {u : ι → σ →₀ ℕ}
    (hu : Monotone (fun k ↦ m.toSyn (u k))) :
    Monotone (fun k ↦ (u k).degree) :=
  fun _ _ h ↦ hm.degree_le_of_le (hu h)

end MonomialOrder

/-! ### 2. Leading monomial, leading coefficient, and remainder on `MvPowerSeries` -/

namespace MvPowerSeries

section LeadingMonomial

variable {σ R : Type*} [Semiring R] (m : MonomialOrder σ)

/-- The leading monomial exponent of `f : MvPowerSeries σ R` with respect to the monomial order
`m`, defined as the `m`-least exponent with nonzero coefficient (greatest under `<_op`) when
`f ≠ 0`, and `0` when `f = 0`. -/
noncomputable def leadingMonomial (f : MvPowerSeries σ R) : σ →₀ ℕ :=
  @dite _ (f = 0) (Classical.propDecidable _) (fun _ ↦ 0) fun hf ↦
    m.toSyn.symm <| WellFoundedLT.min {s : m.syn | coeff (m.toSyn.symm s) f ≠ 0} <|
      let ⟨d, hd⟩ := (ne_zero_iff_exists_coeff_ne_zero f).mp hf
      ⟨m.toSyn d, by simpa using hd⟩

/-- Definitional formula for `MvPowerSeries.leadingMonomial`. -/
theorem leadingMonomial_def (f : MvPowerSeries σ R) :
    leadingMonomial m f =
      @dite _ (f = 0) (Classical.propDecidable _) (fun _ ↦ 0) fun hf ↦
        m.toSyn.symm <| WellFoundedLT.min {s : m.syn | coeff (m.toSyn.symm s) f ≠ 0} <|
          let ⟨d, hd⟩ := (ne_zero_iff_exists_coeff_ne_zero f).mp hf
          ⟨m.toSyn d, by simpa using hd⟩ :=
  rfl

variable {m}

@[simp, grind =]
theorem leadingMonomial_zero : leadingMonomial m (0 : MvPowerSeries σ R) = 0 := by
  classical
  rw [leadingMonomial_def, dite_eq_left rfl]

/-- For a nonzero formal power series `f`, the coefficient of `leadingMonomial m f` in `f` is
nonzero. -/
theorem coeff_leadingMonomial_ne_zero {f : MvPowerSeries σ R} (hf : f ≠ 0) :
    coeff (leadingMonomial m f) f ≠ 0 := by
  classical
  rw [leadingMonomial_def, dite_eq_right hf]
  exact WellFounded.min_mem wellFounded_lt {s : m.syn | coeff (m.toSyn.symm s) f ≠ 0} _

/-- Every nonzero coefficient exponent `d` of `f` satisfies `leadingMonomial m f ≼[m] d`. -/
theorem leadingMonomial_le_of_coeff_ne_zero {f : MvPowerSeries σ R} {d : σ →₀ ℕ}
    (h : coeff d f ≠ 0) : leadingMonomial m f ≼[m] d := by
  classical
  have hf : f ≠ 0 := fun hf0 ↦ h (by simp [hf0])
  rw [leadingMonomial_def, dite_eq_right hf, AddEquiv.apply_symm_apply]
  exact WellFoundedLT.min_le (by simpa using h)

/-- Every exponent strictly `m`-smaller than `leadingMonomial m f` has zero coefficient in `f`. -/
theorem coeff_eq_zero_of_lt_leadingMonomial {f : MvPowerSeries σ R} {d : σ →₀ ℕ}
    (h : d ≺[m] leadingMonomial m f) : coeff d f = 0 := by
  by_contra hc
  exact not_lt_of_ge (leadingMonomial_le_of_coeff_ne_zero hc) h

/-- For nonzero `f`, `d₀ ≼[m] leadingMonomial m f` if and only if every nonzero coefficient
exponent of `f` is at least `d₀` for `m`. -/
theorem leadingMonomial_le_iff {f : MvPowerSeries σ R} (hf : f ≠ 0) {d₀ : σ →₀ ℕ} :
    d₀ ≼[m] leadingMonomial m f ↔ ∀ d, coeff d f ≠ 0 → d₀ ≼[m] d :=
  ⟨fun h _ hd ↦ h.trans (leadingMonomial_le_of_coeff_ne_zero hd),
    fun h ↦ h _ (coeff_leadingMonomial_ne_zero hf)⟩

/-- Uniqueness characterization: if `coeff d₀ f ≠ 0` and every nonzero coefficient exponent of `f`
is `m`-at least `d₀`, then `leadingMonomial m f = d₀`. -/
theorem leadingMonomial_eq_of_isLeast {f : MvPowerSeries σ R} {d₀ : σ →₀ ℕ}
    (hd₀ : coeff d₀ f ≠ 0) (hle : ∀ d, coeff d f ≠ 0 → d₀ ≼[m] d) :
    leadingMonomial m f = d₀ := by
  have hf : f ≠ 0 := fun hf0 ↦ hd₀ (by simp [hf0])
  exact m.toSyn.injective <| le_antisymm
    (leadingMonomial_le_of_coeff_ne_zero hd₀)
    (hle _ (coeff_leadingMonomial_ne_zero hf))

@[simp, grind =]
theorem leadingMonomial_monomial {d : σ →₀ ℕ} {c : R} (hc : c ≠ 0) :
    leadingMonomial m (monomial d c) = d := by
  refine leadingMonomial_eq_of_isLeast (by simp [hc]) fun e he ↦ ?_
  rw [eq_of_coeff_monomial_ne_zero he]

@[simp, grind =]
theorem leadingMonomial_C {c : R} (hc : c ≠ 0) :
    leadingMonomial m (C c : MvPowerSeries σ R) = 0 := by
  rw [← monomial_zero_eq_C_apply, leadingMonomial_monomial hc]

@[simp, grind =]
theorem leadingMonomial_one : leadingMonomial m (1 : MvPowerSeries σ R) = 0 := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · have h1 : (1 : MvPowerSeries σ R) = 0 := ext fun _ ↦ Subsingleton.elim _ _
    rw [h1, leadingMonomial_zero]
  · rw [← monomial_zero_one, leadingMonomial_monomial one_ne_zero]

@[simp, grind =]
theorem leadingMonomial_X [Nontrivial R] (s : σ) :
    leadingMonomial m (X s : MvPowerSeries σ R) = Finsupp.single s 1 := by
  rw [X_def, leadingMonomial_monomial one_ne_zero]

variable (m) in
/-- The leading coefficient `lc(f) = coeff (leadingMonomial m f) f` of a formal power series `f`
with respect to `m`. -/
noncomputable def leadingCoeff (f : MvPowerSeries σ R) : R :=
  coeff (leadingMonomial m f) f

/-- Definitional formula for `MvPowerSeries.leadingCoeff`. -/
theorem leadingCoeff_def (f : MvPowerSeries σ R) :
    leadingCoeff m f = coeff (leadingMonomial m f) f :=
  rfl

@[simp, grind =]
theorem leadingCoeff_zero : leadingCoeff m (0 : MvPowerSeries σ R) = 0 := by
  simp [leadingCoeff_def]

/-- `leadingCoeff m f` is nonzero if and only if `f ≠ 0`. -/
theorem leadingCoeff_ne_zero_iff {f : MvPowerSeries σ R} :
    leadingCoeff m f ≠ 0 ↔ f ≠ 0 :=
  ⟨fun h hf ↦ h (by simp [hf]), coeff_leadingMonomial_ne_zero⟩

@[simp, grind =]
theorem leadingCoeff_eq_zero_iff {f : MvPowerSeries σ R} :
    leadingCoeff m f = 0 ↔ f = 0 :=
  not_iff_not.mp leadingCoeff_ne_zero_iff

@[simp, grind =]
theorem leadingCoeff_monomial (d : σ →₀ ℕ) (c : R) :
    leadingCoeff m (monomial d c) = c := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [leadingCoeff_def, leadingMonomial_monomial hc, coeff_monomial_same]

@[simp, grind =]
theorem leadingCoeff_C (c : R) : leadingCoeff m (C c : MvPowerSeries σ R) = c := by
  rw [← monomial_zero_eq_C_apply, leadingCoeff_monomial]

@[simp, grind =]
theorem leadingCoeff_one : leadingCoeff m (1 : MvPowerSeries σ R) = 1 := by
  rw [← monomial_zero_one, leadingCoeff_monomial]

@[simp, grind =]
theorem leadingCoeff_X (s : σ) : leadingCoeff m (X s : MvPowerSeries σ R) = 1 := by
  rw [X_def, leadingCoeff_monomial]

end LeadingMonomial

section Remainder

variable {σ R : Type*} [Ring R] (m : MonomialOrder σ)

/-- The remainder `r(f) = monomial (leadingMonomial m f) (leadingCoeff m f) - f` of a formal
power series `f` with respect to `m`. -/
noncomputable def remainder (f : MvPowerSeries σ R) : MvPowerSeries σ R :=
  monomial (leadingMonomial m f) (leadingCoeff m f) - f

/-- Definitional formula for `MvPowerSeries.remainder`. -/
theorem remainder_def (f : MvPowerSeries σ R) :
    remainder m f = monomial (leadingMonomial m f) (leadingCoeff m f) - f :=
  rfl

variable {m}

@[simp, grind =]
theorem remainder_zero : remainder m (0 : MvPowerSeries σ R) = 0 := by
  simp [remainder_def]

/-- Reconstruction identity: subtracting `remainder m f` from the leading term recovers `f`. -/
theorem monomial_leadingMonomial_sub_remainder (f : MvPowerSeries σ R) :
    monomial (leadingMonomial m f) (leadingCoeff m f) - remainder m f = f := by
  rw [remainder_def, sub_sub_cancel]

@[simp, grind =]
theorem coeff_leadingMonomial_remainder (f : MvPowerSeries σ R) :
    coeff (leadingMonomial m f) (remainder m f) = 0 := by
  rw [remainder_def, map_sub, coeff_monomial_same, leadingCoeff_def, sub_self]

/-- Away from `leadingMonomial m f`, the coefficients of `remainder m f` are the negatives of
those of `f`. -/
theorem coeff_remainder_of_ne {f : MvPowerSeries σ R} {d : σ →₀ ℕ}
    (hd : d ≠ leadingMonomial m f) :
    coeff d (remainder m f) = -coeff d f := by
  rw [remainder_def, map_sub, coeff_monomial_ne hd, zero_sub]

/-- All coefficients of `remainder m f` at exponents `d ≼[m] leadingMonomial m f` vanish. -/
theorem coeff_remainder_of_le {f : MvPowerSeries σ R} {d : σ →₀ ℕ}
    (hd : d ≼[m] leadingMonomial m f) :
    coeff d (remainder m f) = 0 := by
  rcases hd.lt_or_eq with hlt | heq
  · rw [coeff_remainder_of_ne (fun h ↦ hlt.ne (congrArg m.toSyn h)),
      coeff_eq_zero_of_lt_leadingMonomial hlt, neg_zero]
  · rw [m.toSyn.injective heq, coeff_leadingMonomial_remainder]

/-- All coefficients of `remainder m f` at exponents `d ≺[m] leadingMonomial m f` vanish. -/
theorem coeff_remainder_of_lt {f : MvPowerSeries σ R} {d : σ →₀ ℕ}
    (hd : d ≺[m] leadingMonomial m f) :
    coeff d (remainder m f) = 0 :=
  coeff_remainder_of_le hd.le

/-- When `remainder m f ≠ 0`, its leading monomial is strictly `m`-greater than
`leadingMonomial m f` (equivalently, strictly smaller under `<_op`). -/
theorem leadingMonomial_lt_leadingMonomial_remainder {f : MvPowerSeries σ R}
    (hr : remainder m f ≠ 0) :
    leadingMonomial m f ≺[m] leadingMonomial m (remainder m f) := by
  by_contra hle
  push Not at hle
  exact coeff_leadingMonomial_ne_zero hr (coeff_remainder_of_le hle)

@[simp, grind =]
theorem remainder_monomial (d : σ →₀ ℕ) (c : R) :
    remainder m (monomial d c) = 0 := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [remainder_def, leadingMonomial_monomial hc, leadingCoeff_monomial, sub_self]

@[simp, grind =]
theorem remainder_C (c : R) : remainder m (C c : MvPowerSeries σ R) = 0 := by
  rw [← monomial_zero_eq_C_apply, remainder_monomial]

@[simp, grind =]
theorem remainder_one : remainder m (1 : MvPowerSeries σ R) = 0 := by
  rw [← monomial_zero_one, remainder_monomial]

@[simp, grind =]
theorem remainder_X (s : σ) : remainder m (X s : MvPowerSeries σ R) = 0 := by
  rw [X_def, remainder_monomial]

end Remainder

/-! ### 3. Leading-monomial properties under multiplication, scaling, and addition -/

section SemiringProperties

variable {σ R : Type*} [Semiring R] {m : MonomialOrder σ}

/-- Multiplying a nonzero series `f` on the left by `monomial μ c` shifts its leading monomial by
`μ` whenever `c * leadingCoeff m f ≠ 0`. -/
theorem leadingMonomial_monomial_mul {f : MvPowerSeries σ R} (μ : σ →₀ ℕ) {c : R}
    (hc : c * leadingCoeff m f ≠ 0) :
    leadingMonomial m (monomial μ c * f) = μ + leadingMonomial m f := by
  refine leadingMonomial_eq_of_isLeast ?_ fun e he ↦ ?_
  · rw [coeff_add_monomial_mul]
    exact hc
  · rw [coeff_monomial_mul] at he
    split_ifs at he with hμ
    · have hf' : coeff (e - μ) f ≠ 0 := right_ne_zero_of_mul he
      have hle := leadingMonomial_le_of_coeff_ne_zero (m := m) hf'
      calc
        m.toSyn (μ + leadingMonomial m f) = m.toSyn μ + m.toSyn (leadingMonomial m f) :=
          map_add m.toSyn μ (leadingMonomial m f)
        _ ≤ m.toSyn μ + m.toSyn (e - μ) := add_le_add_right hle _
        _ = m.toSyn e := by rw [← map_add, add_tsub_cancel_of_le hμ]
    · exact absurd rfl he

/-- Multiplying a nonzero series `f` on the left by a monic monomial `monomial μ 1` shifts its
leading monomial by `μ`. -/
theorem leadingMonomial_monomial_one_mul {f : MvPowerSeries σ R} (hf : f ≠ 0) (μ : σ →₀ ℕ) :
    leadingMonomial m (monomial μ (1 : R) * f) = μ + leadingMonomial m f :=
  leadingMonomial_monomial_mul μ (by rw [one_mul]; exact coeff_leadingMonomial_ne_zero hf)

/-- Multiplying `f` on the left by a monic monomial `monomial μ 1` preserves the leading
coefficient. -/
theorem leadingCoeff_monomial_one_mul (f : MvPowerSeries σ R) (μ : σ →₀ ℕ) :
    leadingCoeff m (monomial μ (1 : R) * f) = leadingCoeff m f := by
  by_cases hf : f = 0
  · subst hf; simp
  · rw [leadingCoeff_def, leadingMonomial_monomial_one_mul hf, coeff_add_monomial_mul, one_mul,
      leadingCoeff_def]

/-- Scaling `f` by `c` preserves `leadingMonomial m f` whenever `c * leadingCoeff m f ≠ 0`. -/
theorem leadingMonomial_smul_of_ne_zero {c : R} {f : MvPowerSeries σ R}
    (hcf : c * leadingCoeff m f ≠ 0) :
    leadingMonomial m (c • f) = leadingMonomial m f := by
  refine leadingMonomial_eq_of_isLeast ?_ fun d hd ↦ ?_
  · rw [coeff_smul]
    exact hcf
  · rw [coeff_smul] at hd
    exact leadingMonomial_le_of_coeff_ne_zero (right_ne_zero_of_mul hd)

private lemma coeff_add_leadingMonomial_mul (f g : MvPowerSeries σ R) :
    coeff (leadingMonomial m f + leadingMonomial m g) (f * g) =
      leadingCoeff m f * leadingCoeff m g := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (leadingMonomial m f, leadingMonomial m g)]
  · rfl
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : a ≺[m] leadingMonomial m f
    · rw [coeff_eq_zero_of_lt_leadingMonomial ha, zero_mul]
    · by_cases hb : b ≺[m] leadingMonomial m g
      · rw [coeff_eq_zero_of_lt_leadingMonomial hb, mul_zero]
      · push Not at ha hb
        rcases ha.lt_or_eq with ha' | ha' <;> rcases hb.lt_or_eq with hb' | hb'
        · have hlt := add_lt_add ha' hb'
          rw [← map_add, ← map_add, hab] at hlt
          exact (hlt.ne rfl).elim
        · have hlt := add_lt_add_of_lt_of_le ha' hb'.le
          rw [← map_add, ← map_add, hab] at hlt
          exact (hlt.ne rfl).elim
        · have hlt := add_lt_add_of_le_of_lt ha'.le hb'
          rw [← map_add, ← map_add, hab] at hlt
          exact (hlt.ne rfl).elim
        · exact (hne (Prod.ext (m.toSyn.injective ha').symm
            (m.toSyn.injective hb').symm)).elim
  · intro hnot
    exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim

/-- Multiplying two series preserves leading monomials whenever the product of their leading
coefficients is nonzero. -/
theorem leadingMonomial_mul_of_ne_zero {f g : MvPowerSeries σ R}
    (hfg : leadingCoeff m f * leadingCoeff m g ≠ 0) :
    leadingMonomial m (f * g) = leadingMonomial m f + leadingMonomial m g := by
  classical
  refine leadingMonomial_eq_of_isLeast (coeff_add_leadingMonomial_mul f g ▸ hfg) fun d hd ↦ ?_
  rw [coeff_mul] at hd
  obtain ⟨⟨a, b⟩, hab, hab0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [Finset.mem_antidiagonal] at hab
  have ha : leadingMonomial m f ≼[m] a :=
    leadingMonomial_le_of_coeff_ne_zero (left_ne_zero_of_mul hab0)
  have hb : leadingMonomial m g ≼[m] b :=
    leadingMonomial_le_of_coeff_ne_zero (right_ne_zero_of_mul hab0)
  rw [← hab, map_add, map_add]
  exact add_le_add ha hb

/-- Non-strict leading-monomial inequality for sums: when `f + g ≠ 0`, `leadingMonomial m (f + g)`
is at least the `m`-minimum of `leadingMonomial m f` and `leadingMonomial m g` (equivalently, at
most their `<_op`-maximum). -/
theorem leadingMonomial_add_ge_min {f g : MvPowerSeries σ R} (hfg : f + g ≠ 0) :
    min (m.toSyn (leadingMonomial m f)) (m.toSyn (leadingMonomial m g)) ≤
      m.toSyn (leadingMonomial m (f + g)) := by
  have hcoeff : coeff (leadingMonomial m (f + g)) f + coeff (leadingMonomial m (f + g)) g ≠ 0 := by
    simpa only [map_add] using coeff_leadingMonomial_ne_zero hfg
  by_contra hnot
  push Not at hnot
  have hf0 : coeff (leadingMonomial m (f + g)) f = 0 :=
    coeff_eq_zero_of_lt_leadingMonomial (lt_of_lt_of_le hnot (min_le_left _ _))
  have hg0 : coeff (leadingMonomial m (f + g)) g = 0 :=
    coeff_eq_zero_of_lt_leadingMonomial (lt_of_lt_of_le hnot (min_le_right _ _))
  exact hcoeff (by simp [hf0, hg0])

/-- If `f ≠ 0` and `leadingMonomial m f ≺[m] leadingMonomial m g`, then `f + g ≠ 0`. -/
theorem add_ne_zero_of_leadingMonomial_lt {f g : MvPowerSeries σ R} (hf : f ≠ 0)
    (hlt : leadingMonomial m f ≺[m] leadingMonomial m g) : f + g ≠ 0 := by
  intro h0
  have hc := congrArg (coeff (leadingMonomial m f)) h0
  rw [map_add, coeff_zero, coeff_eq_zero_of_lt_leadingMonomial hlt, add_zero] at hc
  exact coeff_leadingMonomial_ne_zero hf hc

/-- If `f ≠ 0` and `leadingMonomial m f ≺[m] leadingMonomial m g`, then
`leadingMonomial m (f + g) = leadingMonomial m f`. -/
theorem leadingMonomial_add_eq_left_of_lt {f g : MvPowerSeries σ R} (hf : f ≠ 0)
    (hlt : leadingMonomial m f ≺[m] leadingMonomial m g) :
    leadingMonomial m (f + g) = leadingMonomial m f := by
  refine leadingMonomial_eq_of_isLeast ?_ fun d hd ↦ ?_
  · rw [map_add, coeff_eq_zero_of_lt_leadingMonomial hlt, add_zero]
    exact coeff_leadingMonomial_ne_zero hf
  · rw [map_add] at hd
    by_contra hnot
    push Not at hnot
    exact hd (by
      rw [coeff_eq_zero_of_lt_leadingMonomial hnot,
        coeff_eq_zero_of_lt_leadingMonomial (hnot.trans hlt), add_zero])

/-- If `g ≠ 0` and `leadingMonomial m g ≺[m] leadingMonomial m f`, then
`leadingMonomial m (f + g) = leadingMonomial m g`. -/
theorem leadingMonomial_add_eq_right_of_lt {f g : MvPowerSeries σ R} (hg : g ≠ 0)
    (hlt : leadingMonomial m g ≺[m] leadingMonomial m f) :
    leadingMonomial m (f + g) = leadingMonomial m g := by
  rw [add_comm]
  exact leadingMonomial_add_eq_left_of_lt hg hlt

end SemiringProperties

section NoZeroDivisorsProperties

variable {σ R : Type*} [Semiring R] [NoZeroDivisors R] {m : MonomialOrder σ}

/-- Over a semiring with no zero divisors, multiplying a nonzero series `f` on the left by
`monomial μ c` (`c ≠ 0`) shifts its leading monomial by `μ`. -/
theorem leadingMonomial_monomial_mul_of_ne_zero {f : MvPowerSeries σ R} (hf : f ≠ 0)
    (μ : σ →₀ ℕ) {c : R} (hc : c ≠ 0) :
    leadingMonomial m (monomial μ c * f) = μ + leadingMonomial m f :=
  leadingMonomial_monomial_mul μ (mul_ne_zero hc (leadingCoeff_ne_zero_iff.mpr hf))

/-- Over a semiring with no zero divisors, left multiplication by `monomial μ c` scales the
leading coefficient by `c`. -/
theorem leadingCoeff_monomial_mul (f : MvPowerSeries σ R) (μ : σ →₀ ℕ) (c : R) :
    leadingCoeff m (monomial μ c * f) = c * leadingCoeff m f := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : f = 0
    · subst hf; simp
    · rw [leadingCoeff_def, leadingMonomial_monomial_mul_of_ne_zero hf μ hc,
        coeff_add_monomial_mul, leadingCoeff_def]

/-- Over a semiring with no zero divisors, scaling a nonzero series `f` by a nonzero scalar `c`
preserves its leading monomial. -/
theorem leadingMonomial_smul {c : R} (hc : c ≠ 0) {f : MvPowerSeries σ R} (hf : f ≠ 0) :
    leadingMonomial m (c • f) = leadingMonomial m f :=
  leadingMonomial_smul_of_ne_zero (mul_ne_zero hc (leadingCoeff_ne_zero_iff.mpr hf))

/-- Over a semiring with no zero divisors, multiplying a nonzero series `f` on the left by a
nonzero constant `C c` preserves its leading monomial. -/
theorem leadingMonomial_C_mul {c : R} (hc : c ≠ 0) {f : MvPowerSeries σ R} (hf : f ≠ 0) :
    leadingMonomial m (C c * f) = leadingMonomial m f := by
  rw [← smul_eq_C_mul]
  exact leadingMonomial_smul hc hf

/-- Over a semiring with no zero divisors, `leadingCoeff m (c • f) = c * leadingCoeff m f`. -/
theorem leadingCoeff_smul (c : R) (f : MvPowerSeries σ R) :
    leadingCoeff m (c • f) = c * leadingCoeff m f := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : f = 0
    · subst hf; simp
    · rw [leadingCoeff_def, leadingMonomial_smul hc hf, coeff_smul, leadingCoeff_def]

/-- Over a semiring with no zero divisors, the leading monomial of a product of nonzero series is
the sum of their leading monomials. -/
theorem leadingMonomial_mul {f g : MvPowerSeries σ R} (hf : f ≠ 0) (hg : g ≠ 0) :
    leadingMonomial m (f * g) = leadingMonomial m f + leadingMonomial m g :=
  leadingMonomial_mul_of_ne_zero
    (mul_ne_zero (leadingCoeff_ne_zero_iff.mpr hf) (leadingCoeff_ne_zero_iff.mpr hg))

/-- Over a semiring with no zero divisors, `leadingCoeff m` is multiplicative. -/
theorem leadingCoeff_mul (f g : MvPowerSeries σ R) :
    leadingCoeff m (f * g) = leadingCoeff m f * leadingCoeff m g := by
  by_cases hf : f = 0
  · subst hf; simp
  · by_cases hg : g = 0
    · subst hg; simp
    · rw [leadingCoeff_def, leadingMonomial_mul hf hg, coeff_add_leadingMonomial_mul]

end NoZeroDivisorsProperties

section RingProperties

variable {σ R : Type*} [Ring R] {m : MonomialOrder σ}

@[simp, grind =]
theorem leadingMonomial_neg (f : MvPowerSeries σ R) :
    leadingMonomial m (-f) = leadingMonomial m f := by
  by_cases hf : f = 0
  · subst hf; simp
  · refine leadingMonomial_eq_of_isLeast ?_ fun d hd ↦ ?_
    · rw [map_neg, neg_ne_zero]
      exact coeff_leadingMonomial_ne_zero hf
    · rw [map_neg, neg_ne_zero] at hd
      exact leadingMonomial_le_of_coeff_ne_zero hd

@[simp, grind =]
theorem leadingCoeff_neg (f : MvPowerSeries σ R) :
    leadingCoeff m (-f) = -leadingCoeff m f := by
  rw [leadingCoeff_def, leadingMonomial_neg, map_neg, leadingCoeff_def]

@[simp, grind =]
theorem remainder_neg (f : MvPowerSeries σ R) :
    remainder m (-f) = -remainder m f := by
  rw [remainder_def, leadingMonomial_neg, leadingCoeff_neg, map_neg, remainder_def]
  abel

/-- Multiplication on the left by a monic monomial `monomial μ 1` commutes with `remainder m`. -/
theorem remainder_monomial_one_mul (f : MvPowerSeries σ R) (μ : σ →₀ ℕ) :
    remainder m (monomial μ (1 : R) * f) = monomial μ (1 : R) * remainder m f := by
  by_cases hf : f = 0
  · subst hf; simp
  · rw [remainder_def, leadingMonomial_monomial_one_mul hf, leadingCoeff_monomial_one_mul,
      ← one_mul (leadingCoeff m f), ← monomial_mul_monomial, remainder_def, mul_sub]

/-- Non-strict leading-monomial inequality for differences `f - g ≠ 0`. -/
theorem leadingMonomial_sub_ge_min {f g : MvPowerSeries σ R} (hfg : f - g ≠ 0) :
    min (m.toSyn (leadingMonomial m f)) (m.toSyn (leadingMonomial m g)) ≤
      m.toSyn (leadingMonomial m (f - g)) := by
  rw [sub_eq_add_neg] at hfg ⊢
  simpa only [leadingMonomial_neg] using leadingMonomial_add_ge_min hfg

/-- If `f ≠ 0` and `leadingMonomial m f ≺[m] leadingMonomial m g`, then
`leadingMonomial m (f - g) = leadingMonomial m f`. -/
theorem leadingMonomial_sub_eq_left_of_lt {f g : MvPowerSeries σ R} (hf : f ≠ 0)
    (hlt : leadingMonomial m f ≺[m] leadingMonomial m g) :
    leadingMonomial m (f - g) = leadingMonomial m f := by
  rw [sub_eq_add_neg]
  exact leadingMonomial_add_eq_left_of_lt hf (by simpa only [leadingMonomial_neg] using hlt)

/-- If `g ≠ 0` and `leadingMonomial m g ≺[m] leadingMonomial m f`, then
`leadingMonomial m (f - g) = leadingMonomial m g`. -/
theorem leadingMonomial_sub_eq_right_of_lt {f g : MvPowerSeries σ R} (hg : g ≠ 0)
    (hlt : leadingMonomial m g ≺[m] leadingMonomial m f) :
    leadingMonomial m (f - g) = leadingMonomial m g := by
  rw [sub_eq_add_neg, ← leadingMonomial_neg g]
  exact leadingMonomial_add_eq_right_of_lt (neg_ne_zero.mpr hg)
    (by simpa only [leadingMonomial_neg] using hlt)

end RingProperties

section RingNoZeroDivisorsProperties

variable {σ R : Type*} [Ring R] [NoZeroDivisors R] {m : MonomialOrder σ}

/-- Over a ring with no zero divisors, scalar multiplication commutes with `remainder m`. -/
theorem remainder_smul (c : R) (f : MvPowerSeries σ R) :
    remainder m (c • f) = c • remainder m f := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : f = 0
    · subst hf; simp
    · rw [remainder_def, leadingMonomial_smul hc hf, leadingCoeff_smul, ← smul_eq_mul,
        LinearMap.map_smul, remainder_def, smul_sub]

end RingNoZeroDivisorsProperties

/-! ### 4. Degree-compatible bridges to `order`, `adicDist`, and `Tendsto` -/

section DegreeCompatibleSemiring

variable {σ R : Type*} [Semiring R] {m : MonomialOrder σ}

/-- When `m` is degree-compatible, all coefficients of `f` at total degree strictly smaller than
`(leadingMonomial m f).degree` vanish. -/
theorem coeff_eq_zero_of_degree_lt_degree_leadingMonomial (hm : m.IsDegreeCompatible)
    {f : MvPowerSeries σ R} {d : σ →₀ ℕ} (hd : d.degree < (leadingMonomial m f).degree) :
    coeff d f = 0 :=
  coeff_eq_zero_of_lt_leadingMonomial (hm d (leadingMonomial m f) hd)

/-- For a degree-compatible monomial order `m` and a nonzero series `f`, `f.order` equals the
total degree of `leadingMonomial m f`. -/
theorem order_eq_degree_leadingMonomial (hm : m.IsDegreeCompatible) {f : MvPowerSeries σ R}
    (hf : f ≠ 0) :
    f.order = ((leadingMonomial m f).degree : ℕ∞) := by
  rw [order_eq_nat]
  exact ⟨⟨leadingMonomial m f, coeff_leadingMonomial_ne_zero hf, rfl⟩,
    fun _ hd ↦ coeff_eq_zero_of_degree_lt_degree_leadingMonomial hm hd⟩

/-- Over finitely many variables, if the leading monomials of `u k` are strictly `m`-increasing,
their total degrees tend to `atTop`. -/
theorem tendsto_degree_leadingMonomial_atTop [Finite σ] (m : MonomialOrder σ)
    {u : ℕ → MvPowerSeries σ R}
    (hu : StrictMono (fun k ↦ m.toSyn (leadingMonomial m (u k)))) :
    Tendsto (fun k ↦ (leadingMonomial m (u k)).degree) atTop atTop :=
  m.tendsto_degree_atTop_of_strictMono hu

end DegreeCompatibleSemiring

section DegreeCompatibleRing

variable {σ R : Type*} [Ring R] {m : MonomialOrder σ}

/-- For a degree-compatible monomial order `m` and a nonzero series `f`, `adicDist f 0` equals
`(2 : ℝ)⁻¹ ^ (leadingMonomial m f).degree`. -/
theorem adicDist_zero_eq_inv_two_pow_degree_leadingMonomial (hm : m.IsDegreeCompatible)
    {f : MvPowerSeries σ R} (hf : f ≠ 0) :
    adicDist f 0 = (2 : ℝ)⁻¹ ^ (leadingMonomial m f).degree := by
  rw [adicDist_eq_of_ne hf, sub_zero, order_eq_degree_leadingMonomial hm hf, ENat.toNat_natCast]

/-- For a degree-compatible monomial order `m` and any series `f` (including `0`),
`adicDist f 0 ≤ (2 : ℝ)⁻¹ ^ (leadingMonomial m f).degree`. -/
theorem adicDist_zero_le_inv_two_pow_degree_leadingMonomial (hm : m.IsDegreeCompatible)
    (f : MvPowerSeries σ R) :
    adicDist f 0 ≤ (2 : ℝ)⁻¹ ^ (leadingMonomial m f).degree := by
  by_cases hf : f = 0
  · subst hf; simp
  · rw [adicDist_zero_eq_inv_two_pow_degree_leadingMonomial hm hf]

/-- If `m` is degree-compatible, `f ≠ 0`, and `d₀ ≼[m] leadingMonomial m f`, then
`adicDist f 0 ≤ (2 : ℝ)⁻¹ ^ d₀.degree`. -/
theorem adicDist_zero_le_inv_two_pow_of_le_leadingMonomial (hm : m.IsDegreeCompatible)
    {d₀ : σ →₀ ℕ} {f : MvPowerSeries σ R} (hf : f ≠ 0)
    (hd₀ : d₀ ≼[m] leadingMonomial m f) :
    adicDist f 0 ≤ (2 : ℝ)⁻¹ ^ d₀.degree := by
  rw [adicDist_zero_eq_inv_two_pow_degree_leadingMonomial hm hf]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (hm.degree_le_of_le hd₀)

/-- If `m` is degree-compatible and `f`, `g` agree on all monomials `d ≺[m] d₀`, then
`adicDist f g ≤ (2 : ℝ)⁻¹ ^ d₀.degree`. -/
theorem adicDist_le_inv_two_pow_of_forall_lt_coeff_eq (hm : m.IsDegreeCompatible)
    {d₀ : σ →₀ ℕ} {f g : MvPowerSeries σ R}
    (h : ∀ d : σ →₀ ℕ, d ≺[m] d₀ → coeff d f = coeff d g) :
    adicDist f g ≤ (2 : ℝ)⁻¹ ^ d₀.degree := by
  refine adicDist_le_inv_two_pow_iff.mpr (nat_le_order fun d hd ↦ ?_)
  rw [map_sub, sub_eq_zero]
  exact h d (hm d d₀ hd)

/-- If `m` is degree-compatible, `f ≠ 0`, and
`adicDist g f < (2 : ℝ)⁻¹ ^ (leadingMonomial m f).degree`, then `g ≠ 0` and
`leadingMonomial m g = leadingMonomial m f`. -/
theorem leadingMonomial_eq_of_adicDist_lt (hm : m.IsDegreeCompatible)
    {f g : MvPowerSeries σ R} (hf : f ≠ 0)
    (hg : adicDist g f < (2 : ℝ)⁻¹ ^ (leadingMonomial m f).degree) :
    g ≠ 0 ∧ leadingMonomial m g = leadingMonomial m f := by
  have hcoeff : ∀ d : σ →₀ ℕ, d ≼[m] leadingMonomial m f → coeff d g = coeff d f :=
    fun d hd ↦ coeff_eq_of_adicDist_lt hg (hm.degree_le_of_le hd)
  have hlead_g : coeff (leadingMonomial m f) g ≠ 0 := by
    rw [hcoeff (leadingMonomial m f) le_rfl]
    exact coeff_leadingMonomial_ne_zero hf
  refine ⟨fun hg0 ↦ hlead_g (by simp [hg0]), leadingMonomial_eq_of_isLeast hlead_g fun d hd ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hd_f : coeff d f ≠ 0 := by
    rwa [← hcoeff d hlt.le]
  exact not_lt_of_ge (leadingMonomial_le_of_coeff_ne_zero hd_f) hlt

/-- For a degree-compatible monomial order `m`, taking a nonzero remainder weakly increases the
total degree of the leading monomial. -/
theorem degree_leadingMonomial_le_degree_leadingMonomial_remainder (hm : m.IsDegreeCompatible)
    {f : MvPowerSeries σ R} (hr : remainder m f ≠ 0) :
    (leadingMonomial m f).degree ≤ (leadingMonomial m (remainder m f)).degree :=
  hm.degree_le_of_le (leadingMonomial_lt_leadingMonomial_remainder hr).le

/-- Over finitely many variables with a degree-compatible monomial order `m`, if the leading
monomials of `u k` are strictly `m`-increasing, then `adicDist (u k) 0 → 0`. -/
theorem tendsto_adicDist_zero_of_strictMono_leadingMonomial [Finite σ] (hm : m.IsDegreeCompatible)
    {u : ℕ → MvPowerSeries σ R}
    (hu : StrictMono (fun k ↦ m.toSyn (leadingMonomial m (u k)))) :
    Tendsto (fun k ↦ adicDist (u k) 0) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn).trans_lt hN
  refine squeeze_zero (fun k ↦ adicDist_nonneg (u k) 0)
    (fun k ↦ adicDist_zero_le_inv_two_pow_degree_leadingMonomial hm (u k)) ?_
  exact hpow.comp (tendsto_degree_leadingMonomial_atTop m hu)

namespace WithAdicMetric

open scoped WithAdicMetric

/-- Over finitely many variables with a degree-compatible monomial order `m`, if the leading
monomials of `u k` are strictly `m`-increasing, then `u k → 0` in `WithAdicMetric`. -/
theorem tendsto_zero_of_strictMono_leadingMonomial [Finite σ] (hm : m.IsDegreeCompatible)
    {u : ℕ → MvPowerSeries σ R}
    (hu : StrictMono (fun k ↦ m.toSyn (leadingMonomial m (u k)))) :
    Tendsto u atTop (𝓝 (0 : MvPowerSeries σ R)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_eq_adicDist] using tendsto_adicDist_zero_of_strictMono_leadingMonomial hm hu

end WithAdicMetric

end DegreeCompatibleRing

/-! ### 5. Leading monomial sets and standard bases -/

section LeadingMonomialSet

variable {σ R : Type*} [Semiring R] (m : MonomialOrder σ)

/-- The set of leading monomials of nonzero elements of a subset `S` of `MvPowerSeries σ R`. -/
def leadingMonomialSet (S : Set (MvPowerSeries σ R)) : Set (σ →₀ ℕ) :=
  {d | ∃ f ∈ S, f ≠ 0 ∧ leadingMonomial m f = d}

/-- Definitional formula for `MvPowerSeries.leadingMonomialSet`. -/
theorem leadingMonomialSet_def (S : Set (MvPowerSeries σ R)) :
    leadingMonomialSet m S = {d | ∃ f ∈ S, f ≠ 0 ∧ leadingMonomial m f = d} :=
  rfl

variable {m}

@[simp, grind =]
theorem mem_leadingMonomialSet_iff {S : Set (MvPowerSeries σ R)} {d : σ →₀ ℕ} :
    d ∈ leadingMonomialSet m S ↔ ∃ f ∈ S, f ≠ 0 ∧ leadingMonomial m f = d :=
  Iff.rfl

/-- If `f ∈ S` is nonzero, then `leadingMonomial m f ∈ leadingMonomialSet m S`. -/
theorem leadingMonomial_mem_leadingMonomialSet {S : Set (MvPowerSeries σ R)}
    {f : MvPowerSeries σ R} (hfS : f ∈ S) (hf0 : f ≠ 0) :
    leadingMonomial m f ∈ leadingMonomialSet m S :=
  ⟨f, hfS, hf0, rfl⟩

/-- `leadingMonomialSet m` is monotone with respect to subset inclusion. -/
theorem leadingMonomialSet_mono {S T : Set (MvPowerSeries σ R)} (hST : S ⊆ T) :
    leadingMonomialSet m S ⊆ leadingMonomialSet m T := by
  rintro d ⟨f, hfS, hf0, rfl⟩
  exact ⟨f, hST hfS, hf0, rfl⟩

@[simp, grind =]
theorem leadingMonomialSet_empty :
    leadingMonomialSet m (∅ : Set (MvPowerSeries σ R)) = ∅ := by
  ext d; simp

@[simp, grind =]
theorem leadingMonomialSet_singleton_zero :
    leadingMonomialSet m ({0} : Set (MvPowerSeries σ R)) = ∅ := by
  ext d; simp

@[simp, grind =]
theorem leadingMonomialSet_sdiff_singleton_zero (S : Set (MvPowerSeries σ R)) :
    leadingMonomialSet m (S \ {0}) = leadingMonomialSet m S := by
  ext d; simp [and_assoc]

end LeadingMonomialSet

section StandardBasis

variable {σ R : Type*} [CommSemiring R] (m : MonomialOrder σ)

/-- A subset `G` of an ideal `I` of `MvPowerSeries σ R` is a *standard basis* of `I` with
respect to `m` if the leading monomial of every nonzero element of `I` is divisible by the leading
monomial of some nonzero element of `G`. -/
def IsStandardBasis (G : Set (MvPowerSeries σ R)) (I : Ideal (MvPowerSeries σ R)) : Prop :=
  G ⊆ I ∧ ∀ f ∈ I, f ≠ 0 → ∃ g ∈ G, g ≠ 0 ∧ leadingMonomial m g ≤ leadingMonomial m f

/-- Unfolding formula for `MvPowerSeries.IsStandardBasis`. -/
theorem isStandardBasis_def (G : Set (MvPowerSeries σ R)) (I : Ideal (MvPowerSeries σ R)) :
    IsStandardBasis m G I ↔
      G ⊆ I ∧ ∀ f ∈ I, f ≠ 0 → ∃ g ∈ G, g ≠ 0 ∧ leadingMonomial m g ≤ leadingMonomial m f :=
  Iff.rfl

variable {m} {G G' : Set (MvPowerSeries σ R)} {I : Ideal (MvPowerSeries σ R)}

/-- Characterization of `MvPowerSeries.IsStandardBasis`. -/
theorem isStandardBasis_iff :
    IsStandardBasis m G I ↔
      G ⊆ I ∧ ∀ f ∈ I, f ≠ 0 → ∃ g ∈ G, g ≠ 0 ∧ leadingMonomial m g ≤ leadingMonomial m f :=
  Iff.rfl

/-- Every standard basis of `I` is contained in `I`. -/
theorem IsStandardBasis.subset (h : IsStandardBasis m G I) :
    G ⊆ (I : Set (MvPowerSeries σ R)) :=
  h.1

/-- For any nonzero `f ∈ I`, a standard basis of `I` contains a nonzero `g` whose leading
monomial divides `leadingMonomial m f`. -/
theorem IsStandardBasis.exists_le_leadingMonomial (h : IsStandardBasis m G I)
    {f : MvPowerSeries σ R} (hfI : f ∈ I) (hf0 : f ≠ 0) :
    ∃ g ∈ G, g ≠ 0 ∧ leadingMonomial m g ≤ leadingMonomial m f :=
  h.2 f hfI hf0

/-- Every ideal is a standard basis of itself. -/
theorem isStandardBasis_self (m : MonomialOrder σ) (I : Ideal (MvPowerSeries σ R)) :
    IsStandardBasis m (I : Set (MvPowerSeries σ R)) I :=
  ⟨Set.Subset.rfl, fun f hf hf0 ↦ ⟨f, hf, hf0, le_rfl⟩⟩

/-- Adjoining further elements of `I` to a standard basis of `I` preserves being a standard
basis. -/
theorem IsStandardBasis.mono (h : IsStandardBasis m G I) (hGG' : G ⊆ G')
    (hG'I : G' ⊆ (I : Set (MvPowerSeries σ R))) :
    IsStandardBasis m G' I :=
  ⟨hG'I, fun _ hf hf0 ↦
    let ⟨g, hgG, hg0, hle⟩ := h.exists_le_leadingMonomial hf hf0
    ⟨g, hGG' hgG, hg0, hle⟩⟩

@[simp, grind =]
theorem isStandardBasis_sdiff_singleton_zero :
    IsStandardBasis m (G \ {0}) I ↔ IsStandardBasis m G I := by
  refine ⟨fun h ↦ h.mono Set.sdiff_subset (fun g hg ↦ ?_), fun h ↦ ?_⟩
  · by_cases hg0 : g = 0
    · subst hg0; exact I.zero_mem
    · exact h.subset ⟨hg, hg0⟩
  · refine ⟨Set.sdiff_subset.trans h.subset, fun f hf hf0 ↦ ?_⟩
    obtain ⟨g, hgG, hg0, hle⟩ := h.exists_le_leadingMonomial hf hf0
    exact ⟨g, ⟨hgG, hg0⟩, hg0, hle⟩

/-- Characterization of standard bases of the zero ideal `⊥`. -/
theorem isStandardBasis_bot_iff :
    IsStandardBasis m G (⊥ : Ideal (MvPowerSeries σ R)) ↔ G ⊆ {0} := by
  refine ⟨fun h ↦ h.subset, fun h ↦ ⟨h, fun f hf hf0 ↦ ?_⟩⟩
  exact absurd (Ideal.mem_bot.mp hf) hf0

/-- The empty set is a standard basis of the zero ideal `⊥`. -/
theorem isStandardBasis_bot (m : MonomialOrder σ) :
    IsStandardBasis m (∅ : Set (MvPowerSeries σ R)) (⊥ : Ideal (MvPowerSeries σ R)) :=
  isStandardBasis_bot_iff.mpr (Set.empty_subset _)

/-- Leading-monomial-set characterization of `IsStandardBasis`: `G ⊆ I` is a standard basis of
`I` if and only if every monomial in `leadingMonomialSet m I` is divisible by a monomial in
`leadingMonomialSet m G`. -/
theorem isStandardBasis_iff_leadingMonomialSet :
    IsStandardBasis m G I ↔
      G ⊆ I ∧ ∀ d ∈ leadingMonomialSet m (I : Set (MvPowerSeries σ R)),
        ∃ e ∈ leadingMonomialSet m G, e ≤ d := by
  refine ⟨fun h ↦ ⟨h.subset, ?_⟩, fun ⟨hGI, hdiv⟩ ↦ ⟨hGI, ?_⟩⟩
  · rintro d ⟨f, hfI, hf0, rfl⟩
    obtain ⟨g, hgG, hg0, hle⟩ := h.exists_le_leadingMonomial hfI hf0
    exact ⟨leadingMonomial m g, leadingMonomial_mem_leadingMonomialSet hgG hg0, hle⟩
  · intro f hfI hf0
    obtain ⟨e, ⟨g, hgG, hg0, rfl⟩, hle⟩ :=
      hdiv (leadingMonomial m f) (leadingMonomial_mem_leadingMonomialSet hfI hf0)
    exact ⟨g, hgG, hg0, hle⟩

/-- **Existence of a finite standard basis** (via Dickson's lemma): over finitely many variables
and any commutative semiring `R`, every ideal of `MvPowerSeries σ R` admits a finite standard
basis with respect to any monomial order `m`. -/
theorem exists_finset_isStandardBasis [Finite σ] (m : MonomialOrder σ)
    (I : Ideal (MvPowerSeries σ R)) :
    ∃ G : Finset (MvPowerSeries σ R), IsStandardBasis m (G : Set (MvPowerSeries σ R)) I := by
  classical
  let S : Set (σ →₀ ℕ) := leadingMonomialSet m (I : Set (MvPowerSeries σ R))
  let M : Set (σ →₀ ℕ) := {d | Minimal (· ∈ S) d}
  have hAnti : IsAntichain (· ≤ ·) M :=
    fun _ hx _ hy hne hle ↦ hne (hy.eq_of_ge hx.prop hle).symm
  have hMfin : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain hAnti
  have hex : ∀ e : hMfin.toFinset, ∃ g : MvPowerSeries σ R,
      g ∈ I ∧ g ≠ 0 ∧ leadingMonomial m g = e.1 := fun e ↦
    (hMfin.mem_toFinset.mp e.2).prop
  choose g hgI hg0 hge using hex
  refine ⟨Finset.univ.image g, fun x hx ↦ ?_, fun f hfI hf0 ↦ ?_⟩
  · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hgI e
  · obtain ⟨e, hle, he⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal
      (leadingMonomial_mem_leadingMonomialSet hfI hf0)
    have heM : e ∈ hMfin.toFinset := hMfin.mem_toFinset.mpr he
    refine ⟨g ⟨e, heM⟩, Finset.mem_coe.mpr (Finset.mem_image_of_mem g (Finset.mem_univ _)),
      hg0 ⟨e, heM⟩, ?_⟩
    rw [hge ⟨e, heM⟩]
    exact hle

end StandardBasis

section PrincipalStandardBasis

variable {σ R : Type*} [CommSemiring R] [NoZeroDivisors R]

/-- Over a commutative semiring with no zero divisors, `{p}` is a standard basis of
`Ideal.span {p}` for any `p : MvPowerSeries σ R`. -/
theorem isStandardBasis_span_singleton (m : MonomialOrder σ) (p : MvPowerSeries σ R) :
    IsStandardBasis m ({p} : Set (MvPowerSeries σ R)) (Ideal.span {p}) := by
  refine ⟨Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_singleton p)),
    fun f hf hf0 ↦ ?_⟩
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
  have hp0 : p ≠ 0 := fun h ↦ hf0 (by simp [h])
  have hq0 : q ≠ 0 := fun h ↦ hf0 (by simp [h])
  refine ⟨p, Set.mem_singleton p, hp0, ?_⟩
  rw [leadingMonomial_mul hp0 hq0]
  exact le_self_add

end PrincipalStandardBasis

/-! ### 6. Concrete witnesses and errata counterexamples in `MvPowerSeries (Fin 2) ℚ` -/

section WitnessesAndErrata

/-- Positive witness in `MvPowerSeries (Fin 2) ℚ` under `MonomialOrder.degLex`: `{X 0}` is a
standard basis of `Ideal.span {X 0}`. -/
theorem isStandardBasis_span_X_zero :
    IsStandardBasis MonomialOrder.degLex
      ({(X 0 : MvPowerSeries (Fin 2) ℚ)} : Set (MvPowerSeries (Fin 2) ℚ))
      (Ideal.span {(X 0 : MvPowerSeries (Fin 2) ℚ)}) :=
  isStandardBasis_span_singleton MonomialOrder.degLex (X 0)

/-- Non-monomial positive witness in `MvPowerSeries (Fin 2) ℚ` under `MonomialOrder.degLex`:
`{X 0 - X 1 ^ 2}` is a standard basis of `Ideal.span {X 0 - X 1 ^ 2}`. -/
theorem isStandardBasis_span_X_zero_sub_X_one_sq :
    IsStandardBasis MonomialOrder.degLex
      ({(X 0 : MvPowerSeries (Fin 2) ℚ) - X 1 ^ 2} : Set (MvPowerSeries (Fin 2) ℚ))
      (Ideal.span {(X 0 : MvPowerSeries (Fin 2) ℚ) - X 1 ^ 2}) :=
  isStandardBasis_span_singleton MonomialOrder.degLex (X 0 - X 1 ^ 2)

/-- Negative witness: `{0}` is not a standard basis of `Ideal.span {X 0}` in
`MvPowerSeries (Fin 2) ℚ`, confirming the `g ≠ 0` requirement in `IsStandardBasis`. -/
theorem not_isStandardBasis_singleton_zero_span_X_zero :
    ¬ IsStandardBasis MonomialOrder.degLex
      ({(0 : MvPowerSeries (Fin 2) ℚ)} : Set (MvPowerSeries (Fin 2) ℚ))
      (Ideal.span {(X 0 : MvPowerSeries (Fin 2) ℚ)}) := by
  intro h
  have hX0 : (X 0 : MvPowerSeries (Fin 2) ℚ) ≠ 0 := by
    intro h0
    have hc := congrArg (coeff (Finsupp.single 0 1)) h0
    simp at hc
  obtain ⟨g, hg, hg0, _⟩ :=
    h.exists_le_leadingMonomial (Ideal.subset_span (Set.mem_singleton _)) hX0
  exact hg0 (Set.mem_singleton_iff.mp hg)

/-- Erratum counterexample for the strict additive leading-monomial inequality
`\lm(f + g) <_\mathrm{op} \max_{<_\mathrm{op}}\{\lm(f), \lm(g)\}`: in
`MvPowerSeries (Fin 2) ℚ` with `MonomialOrder.degLex`, `f = 1` and `g = X 0` satisfy `f ≠ 0`,
`g ≠ 0`, and `f + g ≠ 0`, yet `leadingMonomial degLex (f + g) = 0 = leadingMonomial degLex f`. -/
theorem erratum_strict_lt_counterexample :
    let f : MvPowerSeries (Fin 2) ℚ := 1
    let g : MvPowerSeries (Fin 2) ℚ := X 0
    f ≠ 0 ∧ g ≠ 0 ∧ f + g ≠ 0 ∧
      ¬ (min (MonomialOrder.degLex.toSyn (leadingMonomial MonomialOrder.degLex f))
          (MonomialOrder.degLex.toSyn (leadingMonomial MonomialOrder.degLex g)) <
        MonomialOrder.degLex.toSyn (leadingMonomial MonomialOrder.degLex (f + g))) := by
  intro f g
  have hf0 : f ≠ 0 := one_ne_zero
  have hg0 : g ≠ 0 := fun h ↦ by
    have hc := congrArg (coeff (Finsupp.single 0 1)) h
    rw [coeff_zero, coeff_index_single_self_X] at hc
    exact one_ne_zero hc
  have hlt : leadingMonomial MonomialOrder.degLex f ≺[MonomialOrder.degLex]
      leadingMonomial MonomialOrder.degLex g := by
    rw [show f = 1 from rfl, show g = X 0 from rfl, leadingMonomial_one, leadingMonomial_X]
    exact MonomialOrder.isDegreeCompatible_degLex 0 (Finsupp.single 0 1) (by simp)
  have hfg0 : f + g ≠ 0 := add_ne_zero_of_leadingMonomial_lt hf0 hlt
  refine ⟨hf0, hg0, hfg0, fun hstrict ↦ ?_⟩
  rw [leadingMonomial_add_eq_left_of_lt hf0 hlt, min_eq_left hlt.le] at hstrict
  exact (lt_irrefl _ hstrict)

/-- Erratum counterexample for total cancellation in the additive leading-monomial inequality: in
`MvPowerSeries (Fin 2) ℚ` with `MonomialOrder.degLex`, `f = 1` and `g = -1` satisfy `f ≠ 0`,
`g ≠ 0`, and `f + g = 0`, refuting the strict inequality under totalized `leadingMonomial`. -/
theorem erratum_cancellation_counterexample :
    let f : MvPowerSeries (Fin 2) ℚ := 1
    let g : MvPowerSeries (Fin 2) ℚ := -1
    f ≠ 0 ∧ g ≠ 0 ∧ f + g = 0 ∧
      ¬ (min (MonomialOrder.degLex.toSyn (leadingMonomial MonomialOrder.degLex f))
          (MonomialOrder.degLex.toSyn (leadingMonomial MonomialOrder.degLex g)) <
        MonomialOrder.degLex.toSyn (leadingMonomial MonomialOrder.degLex (f + g))) := by
  intro f g
  refine ⟨one_ne_zero, neg_ne_zero.mpr one_ne_zero, add_neg_cancel 1, fun hstrict ↦ ?_⟩
  rw [show f + g = 0 from add_neg_cancel 1, show f = 1 from rfl, show g = -1 from rfl,
    leadingMonomial_zero, leadingMonomial_neg, leadingMonomial_one, min_self] at hstrict
  exact lt_irrefl _ hstrict

end WitnessesAndErrata

end MvPowerSeries
