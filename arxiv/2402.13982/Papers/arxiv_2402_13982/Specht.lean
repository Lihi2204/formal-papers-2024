module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon Códamo, Plamen Koshlukov, "Specht
   property for the graded identities of the pair $(M_2(D), sl_2(D))$", arXiv:2402.13982,
   https://arxiv.org/abs/2402.13982. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13982.MonomialOrder

/-!
# Leading Monomials and the Specht Property for $(M_2(D), sl_2(D))$

Formalization of the end of Section 3 of `main.tex`
(lines 59 and 412–443): leading monomial `lm(f)`, leading coefficient `lc(f)`, and leading term
`lt(f)` on $D\langle X\rangle / I$ via `GradedPair.weakBasis`, Lemma `\label{mult6}` on
shift-product leading data over arbitrary commutative rings `D`, the Specht property
`GradedPair.HasWeakSpechtProperty`, ascending chain stabilization and finite homogeneous
generation above `basisIdeal D` over Noetherian commutative rings `D`, the main Specht theorem
for $(M_2(D), sl_2(D))$, joint witnesses over `ℤ`, and a sharpness counterexample over
`MvPolynomial ℕ ℤ` showing `[IsNoetherianRing D]` cannot be omitted.

## Main declarations

- `GradedPair.leadingMonomial`, `GradedPair.leadingMonomial_def`,
  `GradedPair.leadingCoeff`, `GradedPair.leadingCoeff_def`,
  `GradedPair.leadingTerm`, `GradedPair.leadingTerm_def`,
  `GradedPair.leadingMonomial_mem_support`, `GradedPair.leadingCoeff_ne_zero`,
  `GradedPair.le_leadingMonomial_of_repr_ne_zero`,
  `GradedPair.repr_eq_zero_of_leadingMonomial_lt`,
  `GradedPair.leadingMonomial_eq_of_repr`, `GradedPair.leadingCoeff_eq_of_repr`,
  `GradedPair.leadingTerm_eq_of_repr`, `GradedPair.ne_zero_of_eq_smul_add_sum`,
  `GradedPair.leadingMonomial_eq_of_eq_smul_add_sum`,
  `GradedPair.leadingCoeff_eq_of_eq_smul_add_sum`,
  `GradedPair.leadingTerm_eq_of_eq_smul_add_sum`, `GradedPair.leadingMonomial_sub_lt`.
- `GradedPair.shiftMulBasisIdx_strictMono`,
  `GradedPair.repr_basisElem_mul_shiftQuotientAlgHom_mul`,
  `GradedPair.exists_eq_of_repr_mul_shiftQuotientAlgHom_mul_ne_zero`,
  `GradedPair.exists_shiftQuotientAlgHom_mul_leadingMonomial_eq`.
- `GradedPair.HasWeakSpechtProperty`, `GradedPair.hasWeakSpechtProperty_def`,
  `GradedPair.hasWeakSpechtProperty_iff`,
  `GradedPair.not_strictMono_gradedWeakTIdeal_of_basisIdeal_le`,
  `GradedPair.acc_gradedWeakTIdeal_of_basisIdeal_le`,
  `GradedPair.exists_homogeneous_finset_gradedWeakTIdealSpan_eq_of_basisIdeal_le`,
  `GradedPair.hasWeakSpechtProperty_basisIdeal`,
  `GradedPair.hasWeakSpechtProperty_weakId_sl2`, `GradedPair.specht_sl2_pair`.
- Witnesses and sharpness: `GradedPair.hasWeakSpechtProperty_weakId_sl2_int`,
  `GradedPair.specht_sl2_pair_int`, `GradedPair.intIntermediateIdeal`,
  `GradedPair.intIntermediateIdeal_def`, `GradedPair.isGradedWeakTIdeal_intIntermediateIdeal`,
  `GradedPair.basisIdeal_lt_intIntermediateIdeal`, `GradedPair.intIntermediateIdeal_lt_top`,
  `GradedPair.freeAlgebraCoeffMap`, `GradedPair.freeAlgebraCoeffMap_def`,
  `GradedPair.freeAlgebraCoeffMap_apply`, `GradedPair.freeAlgebraCoeffMap_ι`,
  `GradedPair.freeAlgebraCoeffMap_yVar`, `GradedPair.freeAlgebraCoeffMap_zVar`,
  `GradedPair.freeAlgebraCoeffMap_algebraMap`, `GradedPair.wordCoeff_freeAlgebraCoeffMap`,
  `GradedPair.not_hasWeakSpechtProperty_weakId_sl2_mvPolynomial`.

## Source correspondence

- `main.tex` line 59 and line 73: `GradedPair.HasWeakSpechtProperty`.
- `main.tex` `Definition` (lines 412–414):
  `GradedPair.leadingMonomial`, `GradedPair.leadingCoeff`, `GradedPair.leadingTerm`.
- `main.tex` `\label{mult6}` (lines 416–423):
  `GradedPair.exists_shiftQuotientAlgHom_mul_leadingMonomial_eq`.
- `main.tex` Main `Theorem` (lines 427–443):
  `GradedPair.acc_gradedWeakTIdeal_of_basisIdeal_le`,
  `GradedPair.exists_homogeneous_finset_gradedWeakTIdealSpan_eq_of_basisIdeal_le`,
  `GradedPair.hasWeakSpechtProperty_basisIdeal`,
  `GradedPair.hasWeakSpechtProperty_weakId_sl2`, `GradedPair.specht_sl2_pair`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13982

namespace GradedPair

/-! ### 1. Leading Monomial, Coefficient, and Term -/

section LeadingData

variable (D : Type*) [CommRing D]

/-- Leading basis monomial `lm(q)` of a nonzero element `q` in `D⟨X⟩ / I`. -/
noncomputable def leadingMonomial (q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal)
    (hq : q ≠ 0) : BasisIdx :=
  ((weakBasis D).repr q).support.max'
    (Finsupp.support_nonempty_iff.mpr ((weakBasis D).repr.map_ne_zero_iff.mpr hq))

/-- Definitional unfolding of `GradedPair.leadingMonomial`. -/
theorem leadingMonomial_def (q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal) (hq : q ≠ 0) :
    leadingMonomial D q hq = ((weakBasis D).repr q).support.max'
      (Finsupp.support_nonempty_iff.mpr ((weakBasis D).repr.map_ne_zero_iff.mpr hq)) := rfl

/-- Leading scalar coefficient `lc(q)` of a nonzero element `q` in `D⟨X⟩ / I`. -/
noncomputable def leadingCoeff (q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal) (hq : q ≠ 0) :
    D :=
  (weakBasis D).repr q (leadingMonomial D q hq)

/-- Definitional unfolding of `GradedPair.leadingCoeff`. -/
theorem leadingCoeff_def (q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal) (hq : q ≠ 0) :
    leadingCoeff D q hq = (weakBasis D).repr q (leadingMonomial D q hq) := rfl

/-- Leading term `lt(q) = lc(q) • basisElem D (lm(q))` of a nonzero element `q` in `D⟨X⟩ / I`. -/
noncomputable def leadingTerm (q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal) (hq : q ≠ 0) :
    FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal :=
  leadingCoeff D q hq • basisElem D (leadingMonomial D q hq)

/-- Definitional unfolding of `GradedPair.leadingTerm`. -/
theorem leadingTerm_def (q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal) (hq : q ≠ 0) :
    leadingTerm D q hq = leadingCoeff D q hq • basisElem D (leadingMonomial D q hq) := rfl

variable {D}

/-- `leadingMonomial D q hq` lies in the coordinate support of `q`. -/
theorem leadingMonomial_mem_support (q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal)
    (hq : q ≠ 0) : leadingMonomial D q hq ∈ ((weakBasis D).repr q).support :=
  Finset.max'_mem _ _

/-- The leading coefficient `leadingCoeff D q hq` is nonzero. -/
theorem leadingCoeff_ne_zero (q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal) (hq : q ≠ 0) :
    leadingCoeff D q hq ≠ 0 :=
  Finsupp.mem_support_iff.mp (leadingMonomial_mem_support q hq)

/-- Every index appearing with nonzero coefficient in `q` is at most `leadingMonomial D q hq`. -/
theorem le_leadingMonomial_of_repr_ne_zero
    {q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal} (hq : q ≠ 0) {idx : BasisIdx}
    (hidx : (weakBasis D).repr q idx ≠ 0) : idx ≤ leadingMonomial D q hq :=
  Finset.le_max' _ idx (Finsupp.mem_support_iff.mpr hidx)

/-- Coefficients strictly above `leadingMonomial D q hq` vanish. -/
theorem repr_eq_zero_of_leadingMonomial_lt
    {q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal} (hq : q ≠ 0) {idx : BasisIdx}
    (hlt : leadingMonomial D q hq < idx) : (weakBasis D).repr q idx = 0 := by
  by_contra hne
  exact absurd (le_leadingMonomial_of_repr_ne_zero hq hne) (not_le_of_gt hlt)

/-- Characterization of `leadingMonomial` via nonzero coefficient at `m` and vanishing above `m`.
-/
theorem leadingMonomial_eq_of_repr {q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal}
    (hq : q ≠ 0) {m : BasisIdx} (hm : (weakBasis D).repr q m ≠ 0)
    (hlt : ∀ idx : BasisIdx, m < idx → (weakBasis D).repr q idx = 0) :
    leadingMonomial D q hq = m := by
  refine le_antisymm ?_ (le_leadingMonomial_of_repr_ne_zero hq hm)
  refine Finset.max'_le _ _ _ fun idx hidx ↦ ?_
  by_contra hgt
  exact Finsupp.mem_support_iff.mp hidx (hlt idx (not_le.mp hgt))

/-- Characterization of `leadingCoeff` from nonzero coefficient at `m` and vanishing above `m`. -/
theorem leadingCoeff_eq_of_repr {q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal}
    (hq : q ≠ 0) {m : BasisIdx} (hm : (weakBasis D).repr q m ≠ 0)
    (hlt : ∀ idx : BasisIdx, m < idx → (weakBasis D).repr q idx = 0) :
    leadingCoeff D q hq = (weakBasis D).repr q m := by
  rw [leadingCoeff_def, leadingMonomial_eq_of_repr hq hm hlt]

/-- Characterization of `leadingTerm` from nonzero coefficient at `m` and vanishing above `m`. -/
theorem leadingTerm_eq_of_repr {q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal}
    (hq : q ≠ 0) {m : BasisIdx} (hm : (weakBasis D).repr q m ≠ 0)
    (hlt : ∀ idx : BasisIdx, m < idx → (weakBasis D).repr q idx = 0) :
    leadingTerm D q hq = (weakBasis D).repr q m • basisElem D m := by
  rw [leadingTerm_def, leadingMonomial_eq_of_repr hq hm hlt, leadingCoeff_eq_of_repr hq hm hlt]

private lemma repr_sum_smul_basisElem {q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal}
    {α : D} {m : BasisIdx} {s : Finset BasisIdx} {c : BasisIdx → D}
    (hq : q = α • basisElem D m + ∑ idx ∈ s, c idx • basisElem D idx)
    (hlt : ∀ idx ∈ s, idx < m) :
    (weakBasis D).repr q m = α ∧ ∀ idx : BasisIdx, m < idx → (weakBasis D).repr q idx = 0 := by
  have hrepr_basis (j : BasisIdx) : (weakBasis D).repr (basisElem D j) = Finsupp.single j 1 := by
    rw [← weakBasis_apply D j, (weakBasis D).repr_self]
  have hrepr : (weakBasis D).repr q =
      α • Finsupp.single m 1 + ∑ idx ∈ s, c idx • Finsupp.single idx 1 := by
    rw [hq, map_add, map_smul, map_sum, hrepr_basis]
    congr 1; refine Finset.sum_congr rfl fun idx _ ↦ by rw [map_smul, hrepr_basis]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [hrepr, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
      Finset.sum_apply']
    have hzero : ∑ idx ∈ s, (c idx • Finsupp.single idx (1 : D)) m = 0 :=
      Finset.sum_eq_zero fun idx hidx ↦ by
        simp [ne_of_lt (hlt idx hidx)]
    rw [hzero, add_zero]
  · rw [hrepr, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
      ite_eq_right (fun heq ↦ absurd heq (ne_of_lt hj)), smul_zero, zero_add,
      Finset.sum_apply']
    exact Finset.sum_eq_zero fun idx hidx ↦ by
      simp [ne_of_lt ((hlt idx hidx).trans hj)]

/-- A combination `α • basisElem D m + ∑ idx ∈ s, c idx • basisElem D idx` with `α ≠ 0` and all
`idx < m` is nonzero. -/
theorem ne_zero_of_eq_smul_add_sum {q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal}
    {α : D} {m : BasisIdx} {s : Finset BasisIdx} {c : BasisIdx → D}
    (hq : q = α • basisElem D m + ∑ idx ∈ s, c idx • basisElem D idx)
    (hα : α ≠ 0) (hlt : ∀ idx ∈ s, idx < m) : q ≠ 0 := by
  intro h0
  have hm := (repr_sum_smul_basisElem hq hlt).1
  rw [h0, map_zero, Finsupp.zero_apply] at hm
  exact hα hm.symm

/-- Leading monomial of `α • basisElem D m + ∑ idx ∈ s, c idx • basisElem D idx` with `α ≠ 0` and
all `idx < m`. -/
theorem leadingMonomial_eq_of_eq_smul_add_sum
    {q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal} {α : D} {m : BasisIdx}
    {s : Finset BasisIdx} {c : BasisIdx → D}
    (hq : q = α • basisElem D m + ∑ idx ∈ s, c idx • basisElem D idx)
    (hα : α ≠ 0) (hlt : ∀ idx ∈ s, idx < m)
    (hne : q ≠ 0 := ne_zero_of_eq_smul_add_sum hq hα hlt) :
    leadingMonomial D q hne = m :=
  let ⟨hm, hgt⟩ := repr_sum_smul_basisElem hq hlt
  leadingMonomial_eq_of_repr hne (hm ▸ hα) hgt

/-- Leading coefficient of `α • basisElem D m + ∑ idx ∈ s, c idx • basisElem D idx` with `α ≠ 0`
and all `idx < m`. -/
theorem leadingCoeff_eq_of_eq_smul_add_sum
    {q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal} {α : D} {m : BasisIdx}
    {s : Finset BasisIdx} {c : BasisIdx → D}
    (hq : q = α • basisElem D m + ∑ idx ∈ s, c idx • basisElem D idx)
    (hα : α ≠ 0) (hlt : ∀ idx ∈ s, idx < m)
    (hne : q ≠ 0 := ne_zero_of_eq_smul_add_sum hq hα hlt) :
    leadingCoeff D q hne = α := by
  let ⟨hm, hgt⟩ := repr_sum_smul_basisElem hq hlt
  rw [leadingCoeff_eq_of_repr hne (hm ▸ hα) hgt, hm]

/-- Leading term of `α • basisElem D m + ∑ idx ∈ s, c idx • basisElem D idx` with `α ≠ 0` and all
`idx < m`. -/
theorem leadingTerm_eq_of_eq_smul_add_sum
    {q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal} {α : D} {m : BasisIdx}
    {s : Finset BasisIdx} {c : BasisIdx → D}
    (hq : q = α • basisElem D m + ∑ idx ∈ s, c idx • basisElem D idx)
    (hα : α ≠ 0) (hlt : ∀ idx ∈ s, idx < m)
    (hne : q ≠ 0 := ne_zero_of_eq_smul_add_sum hq hα hlt) :
    leadingTerm D q hne = α • basisElem D m := by
  rw [leadingTerm_def, leadingMonomial_eq_of_eq_smul_add_sum hq hα hlt hne,
    leadingCoeff_eq_of_eq_smul_add_sum hq hα hlt hne]

/-- Subtracting two nonzero elements with identical leading monomial and leading coefficient
strictly lowers the leading monomial whenever the difference is nonzero. -/
theorem leadingMonomial_sub_lt {q₁ q₂ : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hlm : leadingMonomial D q₁ hq₁ = leadingMonomial D q₂ hq₂)
    (hlc : leadingCoeff D q₁ hq₁ = leadingCoeff D q₂ hq₂)
    (hsub : q₁ - q₂ ≠ 0) :
    leadingMonomial D (q₁ - q₂) hsub < leadingMonomial D q₁ hq₁ := by
  set m := leadingMonomial D q₁ hq₁
  set m' := leadingMonomial D (q₁ - q₂) hsub
  have hnz : (weakBasis D).repr (q₁ - q₂) m' ≠ 0 := leadingCoeff_ne_zero (q₁ - q₂) hsub
  by_contra hnot
  rcases lt_or_eq_of_le (not_lt.mp hnot) with hgt | heq
  · have h1 : (weakBasis D).repr q₁ m' = 0 := repr_eq_zero_of_leadingMonomial_lt hq₁ hgt
    have h2 : (weakBasis D).repr q₂ m' = 0 :=
      repr_eq_zero_of_leadingMonomial_lt hq₂ (hlm ▸ hgt)
    rw [map_sub, Finsupp.sub_apply, h1, h2, sub_zero] at hnz
    exact hnz rfl
  · rw [← heq, map_sub, Finsupp.sub_apply] at hnz
    have hdiff : (weakBasis D).repr q₁ m - (weakBasis D).repr q₂ m = 0 := by
      have hlc' := hlc
      rw [leadingCoeff_def, leadingCoeff_def, ← hlm] at hlc'
      exact sub_eq_zero.mpr hlc'
    exact hnz hdiff

end LeadingData

/-! ### 2. Shift-Product Leading Preservation (`\label{mult6}`) -/

section MultSix

/-- Multiplication by pure-`y` `idxN` on the left, shift by `φ`, and pure-`z` `idxP` on the right
is strictly monotone on `BasisIdx`. -/
theorem shiftMulBasisIdx_strictMono {idxN idxP : BasisIdx} (hN : idxN.isPureY)
    (hP : idxP.yList = []) (φ : ℕ ↪o ℕ) :
    StrictMono (fun idx : BasisIdx ↦
      canonMulIdx idxN (canonMulIdx (shiftBasisIdx φ idx) idxP)) := fun _ _ h ↦
  canonMulIdx_lt_of_pureY_left hN (canonMulIdx_lt_of_pureZ_right hP (shiftBasisIdx_strictMono φ h))

private lemma shiftMulQuotient_eq_sum (D : Type*) [CommRing D] {idxN idxP : BasisIdx}
    (hN : idxN.isPureY) (hP : idxP.yList = []) (φ : ℕ ↪o ℕ)
    (q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal) :
    basisElem D idxN * shiftQuotientAlgHom D φ q * basisElem D idxP =
      ∑ idx' ∈ ((weakBasis D).repr q).support,
        (weakBasis D).repr q idx' •
          basisElem D (canonMulIdx idxN (canonMulIdx (shiftBasisIdx φ idx') idxP)) := by
  have hq_exp : q = ∑ idx' ∈ ((weakBasis D).repr q).support,
      (weakBasis D).repr q idx' • basisElem D idx' := by
    conv_lhs => rw [← (weakBasis D).linearCombination_repr q, Finsupp.linearCombination_apply,
      Finsupp.sum]
    refine Finset.sum_congr rfl fun idx' _ ↦ by rw [weakBasis_apply]
  conv_lhs => rw [hq_exp]
  simp_rw [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm,
    smul_mul_assoc, shiftQuotientAlgHom_basisElem]
  refine Finset.sum_congr rfl fun idx' _ ↦ ?_
  rw [mul_assoc, basisElem_mul_basisElem_of_pureZ_right D (shiftBasisIdx φ idx') hP,
    basisElem_mul_basisElem_of_pureY_left D hN]

/-- Coordinate transport under `q ↦ basisElem D idxN * φ̃(q) * basisElem D idxP` along the
strictly monotone map `idx ↦ canonMulIdx idxN (canonMulIdx (shiftBasisIdx φ idx) idxP)`. -/
theorem repr_basisElem_mul_shiftQuotientAlgHom_mul (D : Type*) [CommRing D]
    {idxN idxP : BasisIdx} (hN : idxN.isPureY) (hP : idxP.yList = []) (φ : ℕ ↪o ℕ)
    (q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal) (idx : BasisIdx) :
    (weakBasis D).repr (basisElem D idxN * shiftQuotientAlgHom D φ q * basisElem D idxP)
        (canonMulIdx idxN (canonMulIdx (shiftBasisIdx φ idx) idxP)) =
      (weakBasis D).repr q idx := by
  let ψ : BasisIdx → BasisIdx :=
    fun j ↦ canonMulIdx idxN (canonMulIdx (shiftBasisIdx φ j) idxP)
  have hψ_inj : Function.Injective ψ := (shiftMulBasisIdx_strictMono hN hP φ).injective
  have hrepr_basis (j : BasisIdx) : (weakBasis D).repr (basisElem D j) = Finsupp.single j 1 := by
    rw [← weakBasis_apply D j, (weakBasis D).repr_self]
  rw [shiftMulQuotient_eq_sum D hN hP φ q, map_sum, Finset.sum_apply']
  have hterm (idx' : BasisIdx) :
      ((weakBasis D).repr ((weakBasis D).repr q idx' • basisElem D (ψ idx'))) (ψ idx) =
        if idx' = idx then (weakBasis D).repr q idx else 0 := by
    rw [map_smul, hrepr_basis, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases heq : idx' = idx
    · subst heq; simp
    · dsimp [ψ]
      rw [ite_eq_right (fun h ↦ absurd h (hψ_inj.ne heq)), ite_eq_right (fun h ↦ absurd h heq),
        mul_zero]
  rw [Finset.sum_congr rfl fun idx' _ ↦ hterm idx']
  rw [Finset.sum_ite_eq']
  split_ifs with hne
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hne).symm

/-- Every support index `k` of `basisElem D idxN * φ̃(q) * basisElem D idxP` has the form
`ψ idx'` with `k ≤ ψ (leadingMonomial D q hq)`. -/
theorem exists_eq_of_repr_mul_shiftQuotientAlgHom_mul_ne_zero (D : Type*) [CommRing D]
    {idxN idxP : BasisIdx} (hN : idxN.isPureY) (hP : idxP.yList = []) (φ : ℕ ↪o ℕ)
    {q : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal} (hq : q ≠ 0) {k : BasisIdx}
    (hk : (weakBasis D).repr
      (basisElem D idxN * shiftQuotientAlgHom D φ q * basisElem D idxP) k ≠ 0) :
    ∃ idx' : BasisIdx,
      k = canonMulIdx idxN (canonMulIdx (shiftBasisIdx φ idx') idxP) ∧
        k ≤ canonMulIdx idxN
          (canonMulIdx (shiftBasisIdx φ (leadingMonomial D q hq)) idxP) := by
  let ψ : BasisIdx → BasisIdx :=
    fun j ↦ canonMulIdx idxN (canonMulIdx (shiftBasisIdx φ j) idxP)
  have hψ_mono := shiftMulBasisIdx_strictMono hN hP φ
  have hrepr_basis (j : BasisIdx) : (weakBasis D).repr (basisElem D j) = Finsupp.single j 1 := by
    rw [← weakBasis_apply D j, (weakBasis D).repr_self]
  rw [shiftMulQuotient_eq_sum D hN hP φ q, map_sum, Finset.sum_apply'] at hk
  obtain ⟨idx', hidx'_mem, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  rw [map_smul, hrepr_basis, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at hterm_ne
  by_cases heq : canonMulIdx idxN (canonMulIdx (shiftBasisIdx φ idx') idxP) = k
  · refine ⟨idx', heq.symm, heq ▸ hψ_mono.monotone ?_⟩
    exact le_leadingMonomial_of_repr_ne_zero hq (Finsupp.mem_support_iff.mp hidx'_mem)
  · exfalso; exact hterm_ne (by simp [heq])

/-- Lemma `\label{mult6}`: if `lm(q₁) ≤' lm(q₂)` over a commutative ring `D`, then there exist
`φ : ℕ ↪o ℕ`, pure-`y` `idxN`, and pure-`z` `idxP` such that
`basisElem D idxN * shiftQuotientAlgHom D φ q₁ * basisElem D idxP ≠ 0` has leading monomial
`lm(q₂)` and leading coefficient `lc(q₁)`. -/
theorem exists_shiftQuotientAlgHom_mul_leadingMonomial_eq (D : Type*) [CommRing D]
    {q₁ q₂ : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal}
    (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hsub : subwordBasisIdxLE (leadingMonomial D q₁ hq₁) (leadingMonomial D q₂ hq₂)) :
    ∃ (φ : ℕ ↪o ℕ) (idxN idxP : BasisIdx),
      idxN.isPureY ∧ idxP.yList = [] ∧
        ∃ hq : basisElem D idxN * shiftQuotientAlgHom D φ q₁ * basisElem D idxP ≠ 0,
          leadingMonomial D _ hq = leadingMonomial D q₂ hq₂ ∧
            leadingCoeff D _ hq = leadingCoeff D q₁ hq₁ := by
  obtain ⟨φ, idxN, idxP, hN, hP, hmul⟩ := exists_shift_mul_eq_of_subwordBasisIdxLE hsub
  let q' := basisElem D idxN * shiftQuotientAlgHom D φ q₁ * basisElem D idxP
  have hrepr_m : (weakBasis D).repr q' (leadingMonomial D q₂ hq₂) = leadingCoeff D q₁ hq₁ := by
    change (weakBasis D).repr (basisElem D idxN * shiftQuotientAlgHom D φ q₁ * basisElem D idxP)
        (leadingMonomial D q₂ hq₂) = leadingCoeff D q₁ hq₁
    rw [← hmul, repr_basisElem_mul_shiftQuotientAlgHom_mul D hN hP φ q₁ (leadingMonomial D q₁ hq₁),
      leadingCoeff_def]
  have hrepr_nz : (weakBasis D).repr q' (leadingMonomial D q₂ hq₂) ≠ 0 :=
    hrepr_m ▸ leadingCoeff_ne_zero q₁ hq₁
  have hq' : q' ≠ 0 := by
    intro h0
    rw [h0, map_zero, Finsupp.zero_apply] at hrepr_nz
    exact hrepr_nz rfl
  have hgt : ∀ idx : BasisIdx, leadingMonomial D q₂ hq₂ < idx →
      (weakBasis D).repr q' idx = 0 := by
    intro idx hlt
    by_contra hne
    obtain ⟨_, _, hle⟩ := exists_eq_of_repr_mul_shiftQuotientAlgHom_mul_ne_zero D hN hP φ hq₁ hne
    rw [hmul] at hle
    exact absurd hlt (not_lt_of_ge hle)
  refine ⟨φ, idxN, idxP, hN, hP, hq', leadingMonomial_eq_of_repr hq' hrepr_nz hgt, ?_⟩
  rw [leadingCoeff_eq_of_repr hq' hrepr_nz hgt, hrepr_m]

end MultSix

/-! ### 3. The Specht Property, ACC, and Main Theorem -/

section SpechtTheorem

/-- A two-sided ideal `I` of `FreeAlgebra D (ℕ ⊕ ℕ)` has the graded weak Specht property if `I`
is finitely generated as a graded weak `T`-ideal and every graded weak `T`-ideal `J ≥ I` is
finitely generated as a graded weak `T`-ideal. -/
def HasWeakSpechtProperty (D : Type*) [CommRing D]
    (I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))) : Prop :=
  (∃ T : Finset (FreeAlgebra D (ℕ ⊕ ℕ)),
      gradedWeakTIdealSpan D (T : Set (FreeAlgebra D (ℕ ⊕ ℕ))) = I) ∧
    ∀ J : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ)),
      IsGradedWeakTIdeal D J → I ≤ J →
        ∃ T : Finset (FreeAlgebra D (ℕ ⊕ ℕ)),
          gradedWeakTIdealSpan D (T : Set (FreeAlgebra D (ℕ ⊕ ℕ))) = J

/-- Definitional unfolding of `GradedPair.HasWeakSpechtProperty`. -/
theorem hasWeakSpechtProperty_def (D : Type*) [CommRing D]
    (I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))) :
    HasWeakSpechtProperty D I =
      ((∃ T : Finset (FreeAlgebra D (ℕ ⊕ ℕ)),
          gradedWeakTIdealSpan D (T : Set (FreeAlgebra D (ℕ ⊕ ℕ))) = I) ∧
        ∀ J : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ)),
          IsGradedWeakTIdeal D J → I ≤ J →
            ∃ T : Finset (FreeAlgebra D (ℕ ⊕ ℕ)),
              gradedWeakTIdealSpan D (T : Set (FreeAlgebra D (ℕ ⊕ ℕ))) = J) := rfl

/-- Characterization of `GradedPair.HasWeakSpechtProperty`. -/
@[grind =] theorem hasWeakSpechtProperty_iff {D : Type*} [CommRing D]
    {I : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))} :
    HasWeakSpechtProperty D I ↔
      (∃ T : Finset (FreeAlgebra D (ℕ ⊕ ℕ)),
          gradedWeakTIdealSpan D (T : Set (FreeAlgebra D (ℕ ⊕ ℕ))) = I) ∧
        ∀ J : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ)),
          IsGradedWeakTIdeal D J → I ≤ J →
            ∃ T : Finset (FreeAlgebra D (ℕ ⊕ ℕ)),
              gradedWeakTIdealSpan D (T : Set (FreeAlgebra D (ℕ ⊕ ℕ))) = J := Iff.rfl

private lemma smul_mem_twoSidedIdeal {D : Type*} [CommRing D]
    (J : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))) (r : D) {f : FreeAlgebra D (ℕ ⊕ ℕ)}
    (hf : f ∈ J) : r • f ∈ J := by
  rw [Algebra.smul_def]
  exact J.mul_mem_left _ _ hf

private lemma sum_fin_smul_mem_twoSidedIdeal {D : Type*} [CommRing D]
    (J : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ))) {k : ℕ} (β : Fin k → D)
    (F : Fin k → FreeAlgebra D (ℕ ⊕ ℕ)) (hF : ∀ l : Fin k, F l ∈ J) :
    ∑ l : Fin k, β l • F l ∈ J := by
  classical
  induction k with
  | zero => simp [J.zero_mem]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    exact J.add_mem (smul_mem_twoSidedIdeal J _ (hF 0))
      (ih (fun l ↦ β l.succ) (fun l ↦ F l.succ) (fun l ↦ hF l.succ))

/-- Over any Noetherian commutative ring `D`, there is no strictly ascending infinite chain of
graded weak `T`-ideals starting above `basisIdeal D`. -/
theorem not_strictMono_gradedWeakTIdeal_of_basisIdeal_le (D : Type*) [CommRing D]
    [IsNoetherianRing D] (JSeq : ℕ → TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ)))
    (hJ_ideal : ∀ n, IsGradedWeakTIdeal D (JSeq n)) (hJ_strict : StrictMono JSeq)
    (hJ_base : basisIdeal D ≤ JSeq 0) : False := by
  classical
  let diffQuot (n : ℕ) : Set (FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal) :=
    {q | ∃ f ∈ JSeq (n + 1), f ∉ JSeq n ∧ Ideal.Quotient.mk (basisIdeal D).asIdeal f = q}
  have hdiff_ne_zero : ∀ (n : ℕ) {q}, q ∈ diffQuot n → q ≠ 0 := by
    intro n q ⟨f, _, hf_not, hfq⟩ hq0
    rw [← hfq, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal] at hq0
    exact hf_not (hJ_strict.monotone (Nat.zero_le n) (hJ_base hq0))
  have hdiff_ne : ∀ n : ℕ, (diffQuot n).Nonempty := fun n ↦ by
    have hlt : JSeq n < JSeq (n + 1) := hJ_strict (Nat.lt_succ_self n)
    obtain ⟨f, hf1, hf0⟩ := IsConcreteLE.exists_of_lt hlt
    exact ⟨Ideal.Quotient.mk (basisIdeal D).asIdeal f, f, hf1, hf0, rfl⟩
  let L (n : ℕ) : Set BasisIdx :=
    {m | ∃ q ∈ diffQuot n, ∃ hq : q ≠ 0, leadingMonomial D q hq = m}
  have hL_ne : ∀ n : ℕ, (L n).Nonempty := fun n ↦ by
    obtain ⟨q, hq_mem⟩ := hdiff_ne n
    have hq0 : q ≠ 0 := hdiff_ne_zero n hq_mem
    exact ⟨leadingMonomial D q hq0, q, hq_mem, hq0, rfl⟩
  let M (n : ℕ) : BasisIdx := WellFounded.min wellFounded_lt (L n) (hL_ne n)
  have hM_mem (n : ℕ) : M n ∈ L n := WellFounded.min_mem wellFounded_lt (L n) (hL_ne n)
  have hM_min (n : ℕ) : ∀ m ∈ L n, M n ≤ m := fun m hm ↦
    le_of_not_gt (WellFounded.not_lt_min wellFounded_lt (L n) hm)
  choose q hq_mem hq_ne hq_lm using fun n ↦ hM_mem n
  choose f hf_in hf_not hfq using fun n ↦ hq_mem n
  let α (n : ℕ) : D := leadingCoeff D (q n) (hq_ne n)
  obtain ⟨sub, hsub⟩ :=
    Order.wellQuasiOrderedLE_iff_forall_monotone_subseq.mp
      (inferInstance : WellQuasiOrderedLE SubwordBasisIdx)
      (fun n ↦ toSubwordBasisIdx (M n))
  let ID : ℕ →o Ideal D :=
    { toFun := fun k ↦ Ideal.span (Set.range (fun l : Fin k ↦ α (sub l.1)))
      monotone' := fun k₁ k₂ hk ↦ Ideal.span_mono <| by
        rintro _ ⟨l, rfl⟩
        exact ⟨⟨l.1, lt_of_lt_of_le l.2 hk⟩, rfl⟩ }
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ID
  have hα_mem : α (sub k) ∈ ID k := by
    rw [hk (k + 1) (Nat.le_succ k)]
    exact Ideal.subset_span ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
  change α (sub k) ∈ Ideal.span (Set.range (fun l : Fin k ↦ α (sub l.1))) at hα_mem
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun D).mp hα_mem
  have hmul : ∀ l : Fin k, ∃ (φ : ℕ ↪o ℕ) (idxN idxP : BasisIdx),
      idxN.isPureY ∧ idxP.yList = [] ∧
        ∃ hg : basisElem D idxN * shiftQuotientAlgHom D φ (q (sub l.1)) * basisElem D idxP ≠ 0,
          leadingMonomial D _ hg = M (sub k) ∧ leadingCoeff D _ hg = α (sub l.1) := by
    intro l
    have hsw : subwordBasisIdxLE (leadingMonomial D (q (sub l.1)) (hq_ne (sub l.1)))
        (leadingMonomial D (q (sub k)) (hq_ne (sub k))) := by
      rw [hq_lm, hq_lm]
      exact toSubwordBasisIdx_le_toSubwordBasisIdx.mp (hsub l.2.le)
    obtain ⟨φ, idxN, idxP, hN, hP, hg, hlm, hlc⟩ :=
      exists_shiftQuotientAlgHom_mul_leadingMonomial_eq D (hq_ne (sub l.1)) (hq_ne (sub k)) hsw
    exact ⟨φ, idxN, idxP, hN, hP, hg, hlm.trans (hq_lm (sub k)), hlc⟩
  choose φ idxN idxP hN hP hg hlm hlc using hmul
  let g_l : Fin k → FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal :=
    fun l ↦ basisElem D (idxN l) * shiftQuotientAlgHom D (φ l) (q (sub l.1)) * basisElem D (idxP l)
  let F_l : Fin k → FreeAlgebra D (ℕ ⊕ ℕ) :=
    fun l ↦ toBasisMonomial D (idxN l) * shiftFreeHom D (φ l) (f (sub l.1)) *
      toBasisMonomial D (idxP l)
  have hmk_Fl : ∀ l : Fin k, Ideal.Quotient.mk (basisIdeal D).asIdeal (F_l l) = g_l l := by
    intro l
    dsimp [F_l, g_l]
    rw [map_mul, map_mul, ← basisElem_def, ← basisElem_def, ← shiftQuotientAlgHom_mk, hfq]
  have hFl_mem : ∀ l : Fin k, F_l l ∈ JSeq (sub k) := by
    intro l
    have hlt_sub : sub l.1 + 1 ≤ sub k := sub.strictMono l.2
    have hf_subk : f (sub l.1) ∈ JSeq (sub k) := hJ_strict.monotone hlt_sub (hf_in (sub l.1))
    have hshift : shiftFreeHom D (φ l) (f (sub l.1)) ∈ JSeq (sub k) :=
      (hJ_ideal (sub k)).map_mem (shiftFreeHom D (φ l)) hf_subk
    exact (JSeq (sub k)).mul_mem_right _ _ ((JSeq (sub k)).mul_mem_left _ _ hshift)
  let F : FreeAlgebra D (ℕ ⊕ ℕ) := ∑ l : Fin k, β l • F_l l
  let g : FreeAlgebra D (ℕ ⊕ ℕ) ⧸ (basisIdeal D).asIdeal := ∑ l : Fin k, β l • g_l l
  have hF_mem : F ∈ JSeq (sub k) := sum_fin_smul_mem_twoSidedIdeal _ β F_l hFl_mem
  have hmk_F : Ideal.Quotient.mk (basisIdeal D).asIdeal F = g := by
    dsimp [F, g]
    rw [← Ideal.Quotient.mkₐ_eq_mk D, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, Ideal.Quotient.mkₐ_eq_mk, hmk_Fl l]
  let F' := f (sub k) - F
  let g' := q (sub k) - g
  have hF'_in : F' ∈ JSeq (sub k + 1) :=
    (JSeq (sub k + 1)).sub_mem (hf_in (sub k)) (hJ_strict.monotone (Nat.le_succ _) hF_mem)
  have hF'_not : F' ∉ JSeq (sub k) := by
    intro hmem
    have hsum : F' + F ∈ JSeq (sub k) := (JSeq (sub k)).add_mem hmem hF_mem
    have heq : F' + F = f (sub k) := sub_add_cancel _ _
    exact hf_not (sub k) (heq ▸ hsum)
  have hmk_F' : Ideal.Quotient.mk (basisIdeal D).asIdeal F' = g' := by
    dsimp [F', g']
    rw [map_sub, hfq, hmk_F]
  have hg'_diff : g' ∈ diffQuot (sub k) := ⟨F', hF'_in, hF'_not, hmk_F'⟩
  have hg'_ne : g' ≠ 0 := hdiff_ne_zero (sub k) hg'_diff
  have hrepr_g_m : (weakBasis D).repr g (M (sub k)) = α (sub k) := by
    dsimp [g]
    rw [map_sum, Finset.sum_apply']
    have hsum : (∑ l : Fin k, ((weakBasis D).repr (β l • g_l l)) (M (sub k))) =
        ∑ l : Fin k, β l • α (sub l.1) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, ← hlm l, ← leadingCoeff_def, hlc l]
    rw [hsum, hβ]
  have hrepr_g_nz : (weakBasis D).repr g (M (sub k)) ≠ 0 :=
    hrepr_g_m ▸ leadingCoeff_ne_zero (q (sub k)) (hq_ne (sub k))
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, map_zero, Finsupp.zero_apply] at hrepr_g_nz
    exact hrepr_g_nz rfl
  have hrepr_g_gt : ∀ idx : BasisIdx, M (sub k) < idx → (weakBasis D).repr g idx = 0 := by
    intro idx hlt
    dsimp [g]
    rw [map_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [map_smul, Finsupp.smul_apply,
      repr_eq_zero_of_leadingMonomial_lt (hg l) ((hlm l).symm ▸ hlt), smul_zero]
  have hg_lm : leadingMonomial D g hg_ne = M (sub k) :=
    leadingMonomial_eq_of_repr hg_ne hrepr_g_nz hrepr_g_gt
  have hg_lc : leadingCoeff D g hg_ne = α (sub k) := by
    rw [leadingCoeff_eq_of_repr hg_ne hrepr_g_nz hrepr_g_gt, hrepr_g_m]
  have hlt_sub : leadingMonomial D g' hg'_ne < leadingMonomial D (q (sub k)) (hq_ne (sub k)) :=
    leadingMonomial_sub_lt (hq_ne (sub k)) hg_ne ((hq_lm (sub k)).trans hg_lm.symm) hg_lc.symm
      hg'_ne
  rw [hq_lm (sub k)] at hlt_sub
  have hmin : M (sub k) ≤ leadingMonomial D g' hg'_ne :=
    hM_min (sub k) (leadingMonomial D g' hg'_ne) ⟨g', hg'_diff, hg'_ne, rfl⟩
  exact absurd hlt_sub (not_lt_of_ge hmin)

/-- Ascending chain condition: over any Noetherian commutative ring `D`, every ascending chain of
graded weak `T`-ideals above `basisIdeal D` stabilizes. -/
theorem acc_gradedWeakTIdeal_of_basisIdeal_le (D : Type*) [CommRing D] [IsNoetherianRing D]
    (JSeq : ℕ → TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ)))
    (hJ_ideal : ∀ n, IsGradedWeakTIdeal D (JSeq n)) (hJ_mono : Monotone JSeq)
    (hJ_base : basisIdeal D ≤ JSeq 0) :
    ∃ N : ℕ, ∀ n ≥ N, JSeq n = JSeq N := by
  by_contra hno
  push Not at hno
  have hstep : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ JSeq N < JSeq n := by
    intro N
    obtain ⟨n, hn, hne⟩ := hno N
    have hle : JSeq N ≤ JSeq n := hJ_mono hn
    have hlt : JSeq N < JSeq n := lt_of_le_of_ne hle hne.symm
    have hNlt : N < n := lt_of_le_of_ne hn fun heq ↦ hne (heq ▸ rfl)
    exact ⟨n, hNlt, hlt⟩
  let sub : ℕ → ℕ := Nat.rec 0 fun _ k ↦ Classical.choose (hstep k)
  have hsub_lt : ∀ k : ℕ, sub k < sub (k + 1) := fun k ↦ (Classical.choose_spec (hstep (sub k))).1
  have hJ_lt : ∀ k : ℕ, JSeq (sub k) < JSeq (sub (k + 1)) :=
    fun k ↦ (Classical.choose_spec (hstep (sub k))).2
  exact not_strictMono_gradedWeakTIdeal_of_basisIdeal_le D (JSeq ∘ sub)
    (fun k ↦ hJ_ideal (sub k)) (strictMono_nat_of_lt_succ hJ_lt) hJ_base

private lemma coe_basisGenerators_finset (D : Type*) [CommRing D]
    [DecidableEq (FreeAlgebra D (ℕ ⊕ ℕ))] :
    (({commutatorYY D, tripleZZZ D, antiCommYZ D} : Finset (FreeAlgebra D (ℕ ⊕ ℕ))) :
      Set (FreeAlgebra D (ℕ ⊕ ℕ))) = basisGenerators D := by
  ext f
  constructor
  · intro hf
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl) <;> simp

/-- Every graded weak `T`-ideal `J` containing `basisIdeal D` over a Noetherian commutative ring
`D` is generated by a nonempty finite set of homogeneous polynomials. -/
theorem exists_homogeneous_finset_gradedWeakTIdealSpan_eq_of_basisIdeal_le
    (D : Type*) [CommRing D] [IsNoetherianRing D] (J : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ)))
    (hJ_ideal : IsGradedWeakTIdeal D J) (hJ_base : basisIdeal D ≤ J) :
    ∃ T : Finset (FreeAlgebra D (ℕ ⊕ ℕ)),
      T.Nonempty ∧
      (∀ f ∈ T, SetLike.IsHomogeneousElem (freeGrading D) f) ∧
      gradedWeakTIdealSpan D (T : Set (FreeAlgebra D (ℕ ⊕ ℕ))) = J := by
  classical
  let T₀ : Finset (FreeAlgebra D (ℕ ⊕ ℕ)) := {commutatorYY D, tripleZZZ D, antiCommYZ D}
  have hT₀_set : (T₀ : Set (FreeAlgebra D (ℕ ⊕ ℕ))) = basisGenerators D :=
    coe_basisGenerators_finset D
  have hT₀_ne : T₀.Nonempty := ⟨commutatorYY D, by simp [T₀]⟩
  have hT₀_hom : ∀ f ∈ T₀, SetLike.IsHomogeneousElem (freeGrading D) f := fun f hf ↦
    isHomogeneous_basisGenerators D f (hT₀_set ▸ hf)
  have hT₀_mem : ∀ f ∈ T₀, f ∈ J := fun f hf ↦
    hJ_base (basisIdeal_def D ▸ subset_gradedWeakTIdealSpan (basisGenerators D) (hT₀_set ▸ hf))
  let step (T : Finset (FreeAlgebra D (ℕ ⊕ ℕ))) : Finset (FreeAlgebra D (ℕ ⊕ ℕ)) :=
    if h : ∃ y ∈ J, y ∉ gradedWeakTIdealSpan D (T : Set (FreeAlgebra D (ℕ ⊕ ℕ))) ∧
        SetLike.IsHomogeneousElem (freeGrading D) y then
      insert (Classical.choose h) T
    else T
  let TSeq : ℕ → Finset (FreeAlgebra D (ℕ ⊕ ℕ)) := Nat.rec T₀ fun _ T ↦ step T
  have hTSeq_inv (n : ℕ) :
      T₀ ⊆ TSeq n ∧ (∀ f ∈ TSeq n, f ∈ J) ∧
        (∀ f ∈ TSeq n, SetLike.IsHomogeneousElem (freeGrading D) f) := by
    induction n with
    | zero => exact ⟨Finset.Subset.rfl, hT₀_mem, hT₀_hom⟩
    | succ n ih =>
      dsimp [TSeq, step]
      split_ifs with h
      · obtain ⟨hyJ, _, hyhom⟩ := Classical.choose_spec h
        refine ⟨ih.1.trans (Finset.subset_insert _ _), fun f hf ↦ ?_, fun f hf ↦ ?_⟩
        · rcases Finset.mem_insert.mp hf with rfl | hmem
          · exact hyJ
          · exact ih.2.1 f hmem
        · rcases Finset.mem_insert.mp hf with rfl | hmem
          · exact hyhom
          · exact ih.2.2 f hmem
      · exact ih
  let ISeq (n : ℕ) : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ)) :=
    gradedWeakTIdealSpan D (SetLike.coe (TSeq n))
  have hISeq_ideal (n : ℕ) : IsGradedWeakTIdeal D (ISeq n) :=
    isGradedWeakTIdeal_gradedWeakTIdealSpan _
  have hISeq_step (n : ℕ) : ISeq n ≤ ISeq (n + 1) := by
    refine (gradedWeakTIdealSpan_le_iff (hISeq_ideal (n + 1))).mpr ?_
    refine Set.Subset.trans ?_ (subset_gradedWeakTIdealSpan _)
    dsimp [TSeq, step]
    split_ifs
    · exact Finset.coe_subset.mpr (Finset.subset_insert _ _)
    · exact Set.Subset.rfl
  have hISeq_mono : Monotone ISeq := monotone_nat_of_le_succ hISeq_step
  have hISeq_base : basisIdeal D ≤ ISeq 0 := by
    rw [basisIdeal_def, ← hT₀_set]
    exact le_rfl
  obtain ⟨N, hN⟩ := acc_gradedWeakTIdeal_of_basisIdeal_le D ISeq hISeq_ideal hISeq_mono hISeq_base
  have hIN_le : ISeq N ≤ J :=
    (gradedWeakTIdealSpan_le_iff hJ_ideal).mpr fun f hf ↦ (hTSeq_inv N).2.1 f hf
  have hIN_eq : ISeq N = J := by
    by_contra hne
    have hlt : ISeq N < J := lt_of_le_of_ne hIN_le hne
    obtain ⟨x, hxJ, hx_not⟩ := IsConcreteLE.exists_of_lt hlt
    have hex_hom : ∃ y ∈ J, y ∉ ISeq N ∧ SetLike.IsHomogeneousElem (freeGrading D) y := by
      have hx0 : Superalgebra.proj (freeGrading D) 0 x ∈ J := by
        simpa [Superalgebra.proj_apply] using hJ_ideal.isHomogeneous 0 hxJ
      have hx1 : Superalgebra.proj (freeGrading D) 1 x ∈ J := by
        simpa [Superalgebra.proj_apply] using hJ_ideal.isHomogeneous 1 hxJ
      by_cases h0 : Superalgebra.proj (freeGrading D) 0 x ∈ ISeq N
      · refine ⟨Superalgebra.proj (freeGrading D) 1 x, hx1, fun h1 ↦ hx_not ?_,
          ⟨1, Superalgebra.proj_mem _ 1 x⟩⟩
        rw [← Superalgebra.proj_zero_add_proj_one (freeGrading D) x]
        exact (ISeq N).add_mem h0 h1
      · exact ⟨Superalgebra.proj (freeGrading D) 0 x, hx0, h0,
          ⟨0, Superalgebra.proj_mem _ 0 x⟩⟩
    have hstep_mem : Classical.choose hex_hom ∈ TSeq (N + 1) := by
      change Classical.choose hex_hom ∈ step (TSeq N)
      dsimp [step]
      rw [dite_eq_left hex_hom]
      exact Finset.mem_insert_self _ _
    have hin_succ : Classical.choose hex_hom ∈ ISeq (N + 1) :=
      subset_gradedWeakTIdealSpan _ (Finset.mem_coe.mpr hstep_mem)
    exact (Classical.choose_spec hex_hom).2.1
      ((SetLike.ext_iff.mp (hN (N + 1) (Nat.le_succ N)) _).mp hin_succ)
  exact ⟨TSeq N, hT₀_ne.mono (hTSeq_inv N).1, (hTSeq_inv N).2.2, hIN_eq⟩

/-- Over any Noetherian commutative ring `D`, `basisIdeal D` satisfies the graded weak Specht
property. -/
theorem hasWeakSpechtProperty_basisIdeal (D : Type*) [CommRing D] [IsNoetherianRing D] :
    HasWeakSpechtProperty D (basisIdeal D) := by
  classical
  refine ⟨⟨{commutatorYY D, tripleZZZ D, antiCommYZ D}, ?_⟩, fun J hJ_ideal hJ_base ↦ ?_⟩
  · rw [basisIdeal_def, coe_basisGenerators_finset D]
  · obtain ⟨T, _, _, hT⟩ :=
      exists_homogeneous_finset_gradedWeakTIdealSpan_eq_of_basisIdeal_le D J hJ_ideal hJ_base
    exact ⟨T, hT⟩

/-- Over any Noetherian commutative ring `D`, the graded weak identity ideal of `(M₂(D), sl₂(D))`
satisfies the graded weak Specht property. -/
theorem hasWeakSpechtProperty_weakId_sl2 (D : Type*) [CommRing D] [IsNoetherianRing D] :
    HasWeakSpechtProperty D
      (weakId D (Superalgebra.checkerboardGrading D) (LieAlgebra.SpecialLinear.sl (Fin 2) D)) := by
  let I := weakId D (Superalgebra.checkerboardGrading D) (LieAlgebra.SpecialLinear.sl (Fin 2) D)
  have hI_ideal : IsGradedWeakTIdeal D I := isGradedWeakTIdeal_weakId _ _
  have hI_base : basisIdeal D ≤ I := basisIdeal_le_weakId_sl2 D
  refine ⟨?_, fun J hJ_ideal hJ_le ↦ ?_⟩
  · obtain ⟨T, _, _, hT⟩ :=
      exists_homogeneous_finset_gradedWeakTIdealSpan_eq_of_basisIdeal_le D I hI_ideal hI_base
    exact ⟨T, hT⟩
  · obtain ⟨T, _, _, hT⟩ :=
      exists_homogeneous_finset_gradedWeakTIdealSpan_eq_of_basisIdeal_le D J hJ_ideal
        (hI_base.trans hJ_le)
    exact ⟨T, hT⟩

/-- Main Specht theorem for `(M₂(D), sl₂(D))` over any infinite Noetherian integral domain `D`:
the graded weak identity ideal equals `gradedWeakTIdealSpan D (basisGenerators D)` and satisfies
`HasWeakSpechtProperty`, with every containing graded weak `T`-ideal finitely generated by
homogeneous polynomials. -/
theorem specht_sl2_pair (D : Type*) [CommRing D] [IsNoetherianRing D] [IsDomain D] [Infinite D] :
    weakId D (Superalgebra.checkerboardGrading D)
        (LieAlgebra.SpecialLinear.sl (Fin 2) D) =
      gradedWeakTIdealSpan D (basisGenerators D) ∧
    HasWeakSpechtProperty D
      (weakId D (Superalgebra.checkerboardGrading D)
        (LieAlgebra.SpecialLinear.sl (Fin 2) D)) ∧
    ∀ J : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ)), IsGradedWeakTIdeal D J →
      weakId D (Superalgebra.checkerboardGrading D)
        (LieAlgebra.SpecialLinear.sl (Fin 2) D) ≤ J →
        ∃ T : Finset (FreeAlgebra D (ℕ ⊕ ℕ)),
          T.Nonempty ∧
          (∀ f ∈ T, SetLike.IsHomogeneousElem (freeGrading D) f) ∧
          gradedWeakTIdealSpan D (T : Set (FreeAlgebra D (ℕ ⊕ ℕ))) = J := by
  refine ⟨(basisIdeal_eq_weakId_sl2 D).symm.trans (basisIdeal_def D),
    hasWeakSpechtProperty_weakId_sl2 D, fun J hJ_ideal hJ_le ↦ ?_⟩
  exact exists_homogeneous_finset_gradedWeakTIdealSpan_eq_of_basisIdeal_le D J hJ_ideal
    ((basisIdeal_le_weakId_sl2 D).trans hJ_le)

end SpechtTheorem

/-! ### 4. Joint `ℤ` Witness and `[IsNoetherianRing D]` Sharpness Counterexample -/

section WitnessesAndSharpness

private lemma freeAlgebra_ringHom_ext {R B : Type*} [CommRing R] [Ring B]
    {f g : FreeAlgebra R (ℕ ⊕ ℕ) →+* B}
    (hmap : ∀ r : R, f (algebraMap R _ r) = g (algebraMap R _ r))
    (hι : ∀ x : ℕ ⊕ ℕ, f (FreeAlgebra.ι R x) = g (FreeAlgebra.ι R x)) : f = g := by
  ext x
  induction x using FreeAlgebra.induction with
  | grade0 r => exact hmap r
  | grade1 a => exact hι a
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- Joint intended-domain instantiation: `(M₂(ℤ), sl₂(ℤ))` satisfies `HasWeakSpechtProperty`. -/
theorem hasWeakSpechtProperty_weakId_sl2_int :
    HasWeakSpechtProperty ℤ
      (weakId ℤ (Superalgebra.checkerboardGrading ℤ) (LieAlgebra.SpecialLinear.sl (Fin 2) ℤ)) :=
  hasWeakSpechtProperty_weakId_sl2 ℤ

/-- Joint intended-domain instantiation of the main Specht theorem over `ℤ`. -/
theorem specht_sl2_pair_int :
    weakId ℤ (Superalgebra.checkerboardGrading ℤ)
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℤ) =
      gradedWeakTIdealSpan ℤ (basisGenerators ℤ) ∧
    HasWeakSpechtProperty ℤ
      (weakId ℤ (Superalgebra.checkerboardGrading ℤ)
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℤ)) ∧
    ∀ J : TwoSidedIdeal (FreeAlgebra ℤ (ℕ ⊕ ℕ)), IsGradedWeakTIdeal ℤ J →
      weakId ℤ (Superalgebra.checkerboardGrading ℤ)
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℤ) ≤ J →
        ∃ T : Finset (FreeAlgebra ℤ (ℕ ⊕ ℕ)),
          T.Nonempty ∧
          (∀ f ∈ T, SetLike.IsHomogeneousElem (freeGrading ℤ) f) ∧
          gradedWeakTIdealSpan ℤ (T : Set (FreeAlgebra ℤ (ℕ ⊕ ℕ))) = J :=
  specht_sl2_pair ℤ

/-- Nontrivial strict intermediate graded weak `T`-ideal over `ℤ` generated by
`basisGenerators ℤ ∪ {(2 : ℤ) • yVar ℤ 0}`. -/
def intIntermediateIdeal : TwoSidedIdeal (FreeAlgebra ℤ (ℕ ⊕ ℕ)) :=
  gradedWeakTIdealSpan ℤ (basisGenerators ℤ ∪ {(2 : ℤ) • yVar ℤ 0})

/-- Definitional unfolding of `GradedPair.intIntermediateIdeal`. -/
theorem intIntermediateIdeal_def :
    intIntermediateIdeal =
      gradedWeakTIdealSpan ℤ (basisGenerators ℤ ∪ {(2 : ℤ) • yVar ℤ 0}) := rfl

/-- `intIntermediateIdeal` is a graded weak `T`-ideal over `ℤ`. -/
theorem isGradedWeakTIdeal_intIntermediateIdeal :
    IsGradedWeakTIdeal ℤ intIntermediateIdeal :=
  isGradedWeakTIdeal_gradedWeakTIdealSpan _

/-- `basisIdeal ℤ` is strictly contained in `intIntermediateIdeal`. -/
theorem basisIdeal_lt_intIntermediateIdeal : basisIdeal ℤ < intIntermediateIdeal := by
  refine lt_of_le_of_ne ?_ ?_
  · rw [basisIdeal_def, gradedWeakTIdealSpan_le_iff isGradedWeakTIdeal_intIntermediateIdeal]
    rw [intIntermediateIdeal_def]
    exact Set.subset_union_left.trans (subset_gradedWeakTIdealSpan _)
  · intro heq
    have hmem : (2 : ℤ) • yVar ℤ 0 ∈ basisIdeal ℤ := by
      rw [heq, intIntermediateIdeal_def]
      exact subset_gradedWeakTIdealSpan _ (Set.subset_union_right rfl)
    have hker := (mem_basisIdeal_iff_genMatrixHom_eq_zero ℤ _).mp hmem
    have h00 := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) (MvPolynomial (ℕ × Fin 3) ℤ) ↦
        (M 0 0).coeff (Finsupp.single (0, (0 : Fin 3)) 1)) hker
    have hcoeff : ((2 : ℤ) • (MvPolynomial.X (0, (0 : Fin 3)) :
        MvPolynomial (ℕ × Fin 3) ℤ)).coeff (Finsupp.single (0, (0 : Fin 3)) 1) = 2 := by
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X]
      simp
    simp only [map_smul, genMatrixHom_yVar, Matrix.smul_apply, genY_def, diagSlMat_apply,
      and_self, ↓reduceIte, Matrix.zero_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at h00
    rw [hcoeff] at h00
    exact absurd h00 (by decide)

/-- `intIntermediateIdeal` is strictly contained in `⊤` (`y₀ ∉ intIntermediateIdeal`). -/
theorem intIntermediateIdeal_lt_top : intIntermediateIdeal < ⊤ := by
  let ψ : FreeAlgebra ℤ (ℕ ⊕ ℕ) →ₐ[ℤ] Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    FreeAlgebra.lift ℤ (Sum.elim (fun _ ↦ diagSlMat (1 : ZMod 2))
      (fun _ ↦ offDiagMat (1 : ZMod 2) 1))
  let ρ : MvPolynomial (ℕ × Fin 3) ℤ →+* ZMod 2 :=
    MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) (fun _ ↦ 1)
  have hcomp : ρ.mapMatrix.comp (genMatrixHom ℤ).toRingHom = ψ.toRingHom := by
    apply freeAlgebra_ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.commutes]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ρ]
    · intro x
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      cases x with
      | inl i =>
        rw [← yVar_def, genMatrixHom_yVar]
        simp only [ψ]
        ext r s; fin_cases r <;> fin_cases s <;> simp [genY_def, ρ]
      | inr j =>
        rw [← zVar_def, genMatrixHom_zVar]
        simp only [ψ]
        ext r s; fin_cases r <;> fin_cases s <;> simp [genZ_def, ρ]
  have hhom : ∀ f ∈ basisGenerators ℤ ∪ {(2 : ℤ) • yVar ℤ 0},
      SetLike.IsHomogeneousElem (freeGrading ℤ) f := by
    rintro f (hf | hf)
    · exact isHomogeneous_basisGenerators ℤ f hf
    · rw [Set.mem_singleton_iff.mp hf]
      exact ⟨0, Submodule.smul_mem _ _ (yVar_mem_freeGrading ℤ 0)⟩
  have hle_ker : intIntermediateIdeal ≤ TwoSidedIdeal.ker ψ.toRingHom := by
    rw [intIntermediateIdeal_def, gradedWeakTIdealSpan_eq_span_of_homogeneous hhom,
      TwoSidedIdeal.span_le]
    rintro _ ⟨f, hf, φ, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rcases hf with hf | hf
    · have hφf : φ f ∈ basisIdeal ℤ :=
        apply_mem_gradedWeakTIdealSpan hf φ
      have hgen0 : genMatrixHom ℤ (φ f) = 0 := basisIdeal_le_ker_genMatrixHom ℤ _ hφf
      have hψ := RingHom.congr_fun hcomp (φ f)
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hgen0,
        map_zero] at hψ
      exact hψ.symm
    · rw [Set.mem_singleton_iff.mp hf, map_smul, map_smul, two_smul]
      ext r s
      simp only [Matrix.add_apply, Matrix.zero_apply]
      exact CharTwo.add_self_eq_zero _
  refine lt_of_le_of_ne le_top fun htop ↦ ?_
  have hy0 : yVar ℤ 0 ∈ intIntermediateIdeal := htop ▸ trivial
  have hker0 : ψ (yVar ℤ 0) = 0 := (TwoSidedIdeal.mem_ker ψ.toRingHom).mp (hle_ker hy0)
  have h00 := congrFun (congrFun hker0 0) 0
  simp [ψ, yVar_def] at h00

/-- Base-ring coefficient map `FreeAlgebra R (ℕ ⊕ ℕ) →+* FreeAlgebra S (ℕ ⊕ ℕ)` induced by a
ring homomorphism `ρ : R →+* S`. -/
noncomputable def freeAlgebraCoeffMap {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) :
    FreeAlgebra R (ℕ ⊕ ℕ) →+* FreeAlgebra S (ℕ ⊕ ℕ) :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid.toRingEquiv.symm.toRingHom.comp
    (MonoidAlgebra.mapRingHom (FreeMonoid (ℕ ⊕ ℕ)) ρ)).comp
      FreeAlgebra.equivMonoidAlgebraFreeMonoid.toRingEquiv.toRingHom

/-- Definitional unfolding of `GradedPair.freeAlgebraCoeffMap`. -/
theorem freeAlgebraCoeffMap_def {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S) :
    freeAlgebraCoeffMap ρ =
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid.toRingEquiv.symm.toRingHom.comp
        (MonoidAlgebra.mapRingHom (FreeMonoid (ℕ ⊕ ℕ)) ρ)).comp
          FreeAlgebra.equivMonoidAlgebraFreeMonoid.toRingEquiv.toRingHom := rfl

/-- Pointwise evaluation formula for `GradedPair.freeAlgebraCoeffMap`. -/
theorem freeAlgebraCoeffMap_apply {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S)
    (f : FreeAlgebra R (ℕ ⊕ ℕ)) :
    freeAlgebraCoeffMap ρ f = FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
      (MonoidAlgebra.mapRingHom (FreeMonoid (ℕ ⊕ ℕ)) ρ
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid f)) := rfl

/-- `GradedPair.freeAlgebraCoeffMap` fixes generators `FreeAlgebra.ι _ x`. -/
@[simp] theorem freeAlgebraCoeffMap_ι {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S)
    (x : ℕ ⊕ ℕ) :
    freeAlgebraCoeffMap ρ (FreeAlgebra.ι R x) = FreeAlgebra.ι S x := by
  have hxR : FreeAlgebra.ι R x = ([x].map (FreeAlgebra.ι R)).prod := by simp
  have hxS : FreeAlgebra.ι S x = ([x].map (FreeAlgebra.ι S)).prod := by simp
  rw [freeAlgebraCoeffMap_apply, hxR, FreeAlgebra.equivMonoidAlgebraFreeMonoid_list_prod_map_ι,
    MonoidAlgebra.mapRingHom_single, map_one,
    ← FreeAlgebra.equivMonoidAlgebraFreeMonoid_list_prod_map_ι (R := S) [x],
    AlgEquiv.symm_apply_apply, ← hxS]

/-- `GradedPair.freeAlgebraCoeffMap` sends even generators `yVar R i` to `yVar S i`. -/
@[simp] theorem freeAlgebraCoeffMap_yVar {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S)
    (i : ℕ) : freeAlgebraCoeffMap ρ (yVar R i) = yVar S i :=
  freeAlgebraCoeffMap_ι ρ (Sum.inl i)

/-- `GradedPair.freeAlgebraCoeffMap` sends odd generators `zVar R j` to `zVar S j`. -/
@[simp] theorem freeAlgebraCoeffMap_zVar {R S : Type*} [CommRing R] [CommRing S] (ρ : R →+* S)
    (j : ℕ) : freeAlgebraCoeffMap ρ (zVar R j) = zVar S j :=
  freeAlgebraCoeffMap_ι ρ (Sum.inr j)

/-- `GradedPair.freeAlgebraCoeffMap` applies `ρ` to scalar coefficients `algebraMap R _ r`. -/
@[simp] theorem freeAlgebraCoeffMap_algebraMap {R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) (r : R) :
    freeAlgebraCoeffMap ρ (algebraMap R (FreeAlgebra R (ℕ ⊕ ℕ)) r) =
      algebraMap S (FreeAlgebra S (ℕ ⊕ ℕ)) (ρ r) := by
  rw [freeAlgebraCoeffMap_apply, AlgEquiv.commutes]
  change FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm
      (MonoidAlgebra.mapRingHom (FreeMonoid (ℕ ⊕ ℕ)) ρ (MonoidAlgebra.single 1 r)) = _
  rw [MonoidAlgebra.mapRingHom_single]
  have hsingle : MonoidAlgebra.single (1 : FreeMonoid (ℕ ⊕ ℕ)) (ρ r) =
      algebraMap S (MonoidAlgebra S (FreeMonoid (ℕ ⊕ ℕ))) (ρ r) := rfl
  rw [hsingle, ← AlgEquiv.commutes FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm (ρ r)]

/-- Word coefficients of `freeAlgebraCoeffMap ρ f` equal `ρ` applied to word coefficients of `f`.
-/
@[simp] theorem wordCoeff_freeAlgebraCoeffMap {R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) (f : FreeAlgebra R (ℕ ⊕ ℕ)) (w : FreeMonoid (ℕ ⊕ ℕ)) :
    FreeAlgebra.wordCoeff (freeAlgebraCoeffMap ρ f) w = ρ (FreeAlgebra.wordCoeff f w) := by
  rw [FreeAlgebra.wordCoeff_def, FreeAlgebra.wordCoeff_def, freeAlgebraCoeffMap_apply,
    AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_mapRingHom]

private lemma freeAlgebraCoeffMap_mem_freeGrading {R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) {d : ZMod 2} {f : FreeAlgebra R (ℕ ⊕ ℕ)} (hf : f ∈ freeGrading R d) :
    freeAlgebraCoeffMap ρ f ∈ freeGrading S d := by
  rw [mem_freeGrading_iff] at hf ⊢
  intro w hw
  rw [wordCoeff_freeAlgebraCoeffMap] at hw
  exact hf w (fun h0 ↦ hw (h0 ▸ map_zero ρ))

private lemma freeAlgebraCoeffMap_proj {R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) (d : ZMod 2) (f : FreeAlgebra R (ℕ ⊕ ℕ)) :
    freeAlgebraCoeffMap ρ (Superalgebra.proj (freeGrading R) d f) =
      Superalgebra.proj (freeGrading S) d (freeAlgebraCoeffMap ρ f) := by
  have h0 := freeAlgebraCoeffMap_mem_freeGrading ρ (Superalgebra.proj_mem (freeGrading R) 0 f)
  have h1 := freeAlgebraCoeffMap_mem_freeGrading ρ (Superalgebra.proj_mem (freeGrading R) 1 f)
  have hsum : freeAlgebraCoeffMap ρ f =
      freeAlgebraCoeffMap ρ (Superalgebra.proj (freeGrading R) 0 f) +
        freeAlgebraCoeffMap ρ (Superalgebra.proj (freeGrading R) 1 f) := by
    rw [← map_add, Superalgebra.proj_zero_add_proj_one]
  conv_rhs => rw [hsum, map_add]
  rcases Superalgebra.eq_zero_or_eq_one d with rfl | rfl
  · rw [Superalgebra.proj_of_mem_same _ h0,
      Superalgebra.proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [Superalgebra.proj_of_mem_ne _ h0 (by decide),
      Superalgebra.proj_of_mem_same _ h1, zero_add]

section LieCoeffMap

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma freeAlgebraCoeffMap_mem_freeLieSubalgebra {R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) {f : FreeAlgebra R (ℕ ⊕ ℕ)} (hf : f ∈ freeLieSubalgebra R) :
    freeAlgebraCoeffMap ρ f ∈ freeLieSubalgebra S := by
  rw [freeLieSubalgebra_def] at hf
  induction hf using LieSubalgebra.lieSpan_induction with
  | mem _ hu =>
    rcases hu with ⟨x, rfl⟩
    rw [freeAlgebraCoeffMap_ι]
    exact LieSubalgebra.subset_lieSpan ⟨x, rfl⟩
  | zero => rw [map_zero]; exact LieSubalgebra.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact LieSubalgebra.add_mem _ ha hb
  | smul r a _ ha =>
    rw [Algebra.smul_def, map_mul, freeAlgebraCoeffMap_algebraMap, ← Algebra.smul_def]
    exact LieSubalgebra.smul_mem _ (ρ r) ha
  | lie a b _ _ ha hb =>
    change freeAlgebraCoeffMap ρ (a * b - b * a) ∈ freeLieSubalgebra S
    rw [map_sub, map_mul, map_mul]
    exact LieSubalgebra.lie_mem _ ha hb

end LieCoeffMap

private lemma freeAlgebraCoeffMap_comp_gradedPairHom {R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S)
    (φ : GradedPairHom (freeGrading R) (freeGrading R)
      (freeLieSubalgebra R) (freeLieSubalgebra R)) :
    ∃ φS : GradedPairHom (freeGrading S) (freeGrading S)
        (freeLieSubalgebra S) (freeLieSubalgebra S),
      ∀ g : FreeAlgebra R (ℕ ⊕ ℕ),
        freeAlgebraCoeffMap ρ (φ g) = φS (freeAlgebraCoeffMap ρ g) := by
  let v : ℕ ⊕ ℕ → FreeAlgebra S (ℕ ⊕ ℕ) :=
    fun x ↦ freeAlgebraCoeffMap ρ (φ (FreeAlgebra.ι R x))
  have hv : IsGradedWeakValuation (freeGrading S) (freeLieSubalgebra S) v :=
    ⟨fun i ↦ ⟨freeAlgebraCoeffMap_mem_freeGrading ρ (φ.map_mem_grade (yVar_mem_freeGrading R i)),
        freeAlgebraCoeffMap_mem_freeLieSubalgebra ρ
          (φ.map_mem_lie (yVar_mem_freeLieSubalgebra R i))⟩,
     fun j ↦ ⟨freeAlgebraCoeffMap_mem_freeGrading ρ (φ.map_mem_grade (zVar_mem_freeGrading R j)),
        freeAlgebraCoeffMap_mem_freeLieSubalgebra ρ
          (φ.map_mem_lie (zVar_mem_freeLieSubalgebra R j))⟩⟩
  let φS := liftGradedPairHom (freeGrading S) (freeLieSubalgebra S) v hv
  refine ⟨φS, fun g ↦ ?_⟩
  have hcomp : (freeAlgebraCoeffMap ρ).comp φ.toAlgHom.toRingHom =
      φS.toAlgHom.toRingHom.comp (freeAlgebraCoeffMap ρ) := by
    apply freeAlgebra_ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        AlgHom.commutes, freeAlgebraCoeffMap_algebraMap]
    · intro x
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        GradedPairHom.toAlgHom_apply, freeAlgebraCoeffMap_ι]
      rw [show φS (FreeAlgebra.ι S x) = v x from
        liftGradedPairHom_ι (freeGrading S) (freeLieSubalgebra S) v hv x]
  exact RingHom.congr_fun hcomp g

/-- Sharpness of `[IsNoetherianRing D]`: over the non-Noetherian infinite integral domain
`D = MvPolynomial ℕ ℤ`, `(M₂(D), sl₂(D))` does not satisfy `HasWeakSpechtProperty`. -/
theorem not_hasWeakSpechtProperty_weakId_sl2_mvPolynomial :
    ¬ HasWeakSpechtProperty (MvPolynomial ℕ ℤ)
      (weakId (MvPolynomial ℕ ℤ) (Superalgebra.checkerboardGrading (MvPolynomial ℕ ℤ))
        (LieAlgebra.SpecialLinear.sl (Fin 2) (MvPolynomial ℕ ℤ))) := by
  classical
  intro ⟨_, hspecht⟩
  let D := MvPolynomial ℕ ℤ
  let ρ₀ : D →+* ℤ := MvPolynomial.eval (0 : ℕ → ℤ)
  let π₀ : FreeAlgebra D (ℕ ⊕ ℕ) →+*
      Matrix (Fin 2) (Fin 2) (MvPolynomial (ℕ × Fin 3) ℤ) :=
    (genMatrixHom ℤ).toRingHom.comp (freeAlgebraCoeffMap ρ₀)
  let J_sharp : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ)) := TwoSidedIdeal.ker π₀
  have hmem_J_sharp (f : FreeAlgebra D (ℕ ⊕ ℕ)) :
      f ∈ J_sharp ↔ freeAlgebraCoeffMap ρ₀ f ∈ basisIdeal ℤ := by
    rw [TwoSidedIdeal.mem_ker, mem_basisIdeal_iff_genMatrixHom_eq_zero]
    rfl
  have hJ_ideal : IsGradedWeakTIdeal D J_sharp := by
    refine ⟨fun d f hf ↦ ?_, fun φ f hf ↦ ?_⟩
    · change Superalgebra.proj (freeGrading D) d f ∈ J_sharp
      rw [hmem_J_sharp, freeAlgebraCoeffMap_proj]
      exact (isGradedWeakTIdeal_gradedWeakTIdealSpan (basisGenerators ℤ)).isHomogeneous d
        ((hmem_J_sharp f).mp hf)
    · rw [hmem_J_sharp] at hf ⊢
      obtain ⟨φℤ, hφℤ⟩ := freeAlgebraCoeffMap_comp_gradedPairHom ρ₀ φ
      rw [hφℤ]
      exact (isGradedWeakTIdeal_gradedWeakTIdealSpan (basisGenerators ℤ)).map_mem φℤ hf
  have hweak_le :
      weakId D (Superalgebra.checkerboardGrading D) (LieAlgebra.SpecialLinear.sl (Fin 2) D) ≤
        J_sharp := by
    rw [← basisIdeal_eq_weakId_sl2 D, basisIdeal_def, gradedWeakTIdealSpan_le_iff hJ_ideal]
    rintro _ (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, hmem_J_sharp]
      have heq : freeAlgebraCoeffMap ρ₀ (commutatorYY D) = commutatorYY ℤ := by
        simp [commutatorYY_def]
      rw [heq]
      exact basisIdeal_def ℤ ▸ subset_gradedWeakTIdealSpan _ (Or.inl rfl)
    · rw [SetLike.mem_coe, hmem_J_sharp]
      have heq : freeAlgebraCoeffMap ρ₀ (tripleZZZ D) = tripleZZZ ℤ := by
        simp [tripleZZZ_def]
      rw [heq]
      exact basisIdeal_def ℤ ▸ subset_gradedWeakTIdealSpan _ (Or.inr (Or.inl rfl))
    · rw [SetLike.mem_coe, hmem_J_sharp]
      have heq : freeAlgebraCoeffMap ρ₀ (antiCommYZ D) = antiCommYZ ℤ := by
        simp [antiCommYZ_def]
      rw [heq]
      exact basisIdeal_def ℤ ▸ subset_gradedWeakTIdealSpan _ (Or.inr (Or.inr rfl))
  obtain ⟨T, hT⟩ := hspecht J_sharp hJ_ideal hweak_le
  let usedVars : Finset ℕ := T.biUnion fun t ↦
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid t).coeff.support.biUnion fun w ↦
      (FreeAlgebra.wordCoeff t w).vars
  let k : ℕ := if h : usedVars.Nonempty then usedVars.max' h + 1 else 0
  have hk_not_mem : k ∉ usedVars := by
    intro hmem
    dsimp [k] at hmem
    split_ifs at hmem with hne
    · have hle := Finset.le_max' usedVars _ hmem
      omega
    · exact hne ⟨_, hmem⟩
  let σk : ℕ → ℤ := fun m ↦ if m = k then 1 else 0
  let ρk : D →+* ℤ := MvPolynomial.eval σk
  have hcoeff_eq : ∀ t ∈ T, freeAlgebraCoeffMap ρk t = freeAlgebraCoeffMap ρ₀ t := by
    intro t ht
    rw [FreeAlgebra.ext_iff]
    intro w
    rw [wordCoeff_freeAlgebraCoeffMap, wordCoeff_freeAlgebraCoeffMap]
    by_cases hw : FreeAlgebra.wordCoeff t w = 0
    · simp [hw]
    · have hw_supp : w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid t).coeff.support :=
        Finsupp.mem_support_iff.mpr hw
      have hk_var : k ∉ (FreeAlgebra.wordCoeff t w).vars := fun hk_in ↦
        hk_not_mem (Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_biUnion.mpr ⟨w, hw_supp, hk_in⟩⟩)
      have hzero : ∀ m ∈ (FreeAlgebra.wordCoeff t w).vars, σk m = 0 := fun m hm ↦ by
        have hmk : m ≠ k := fun heq ↦ hk_var (heq ▸ hm)
        simp [σk, hmk]
      have heval_k : ρk (FreeAlgebra.wordCoeff t w) =
          MvPolynomial.constantCoeff (FreeAlgebra.wordCoeff t w) :=
        MvPolynomial.eval₂Hom_eq_constantCoeff_of_vars (RingHom.id ℤ) hzero
      have heval_0 : ρ₀ (FreeAlgebra.wordCoeff t w) =
          MvPolynomial.constantCoeff (FreeAlgebra.wordCoeff t w) :=
        MvPolynomial.eval₂Hom_eq_constantCoeff_of_vars (RingHom.id ℤ) fun _ _ ↦ rfl
      exact heval_k.trans heval_0.symm
  let K : TwoSidedIdeal (FreeAlgebra D (ℕ ⊕ ℕ)) :=
    TwoSidedIdeal.ker ((genMatrixHom ℤ).toRingHom.comp (freeAlgebraCoeffMap ρk))
  have hmem_K (f : FreeAlgebra D (ℕ ⊕ ℕ)) :
      f ∈ K ↔ freeAlgebraCoeffMap ρk f ∈ basisIdeal ℤ := by
    rw [TwoSidedIdeal.mem_ker, mem_basisIdeal_iff_genMatrixHom_eq_zero]
    rfl
  have hK_ideal : IsGradedWeakTIdeal D K := by
    refine ⟨fun d f hf ↦ ?_, fun φ f hf ↦ ?_⟩
    · change Superalgebra.proj (freeGrading D) d f ∈ K
      rw [hmem_K, freeAlgebraCoeffMap_proj]
      exact (isGradedWeakTIdeal_gradedWeakTIdealSpan (basisGenerators ℤ)).isHomogeneous d
        ((hmem_K f).mp hf)
    · rw [hmem_K] at hf ⊢
      obtain ⟨φℤ, hφℤ⟩ := freeAlgebraCoeffMap_comp_gradedPairHom ρk φ
      rw [hφℤ]
      exact (isGradedWeakTIdeal_gradedWeakTIdealSpan (basisGenerators ℤ)).map_mem φℤ hf
  have hT_sub_K : (T : Set (FreeAlgebra D (ℕ ⊕ ℕ))) ⊆ K := fun t ht ↦ by
    have htJ : t ∈ J_sharp := hT ▸ subset_gradedWeakTIdealSpan _ ht
    rw [SetLike.mem_coe, hmem_K, hcoeff_eq t ht]
    exact (hmem_J_sharp t).mp htJ
  have hJ_le_K : J_sharp ≤ K := by
    rw [← hT]
    exact (gradedWeakTIdealSpan_le_iff hK_ideal).mpr hT_sub_K
  let gk : FreeAlgebra D (ℕ ⊕ ℕ) :=
    algebraMap D (FreeAlgebra D (ℕ ⊕ ℕ)) (MvPolynomial.X k) * yVar D 0
  have hgk_J : gk ∈ J_sharp := by
    rw [hmem_J_sharp]
    have h0 : freeAlgebraCoeffMap ρ₀ gk = 0 := by
      rw [map_mul, freeAlgebraCoeffMap_algebraMap, freeAlgebraCoeffMap_yVar]
      have hX0 : ρ₀ (MvPolynomial.X k) = 0 := MvPolynomial.eval_X k
      rw [hX0, map_zero, zero_mul]
    rw [h0]
    exact (basisIdeal ℤ).zero_mem
  have hgk_K : gk ∈ K := hJ_le_K hgk_J
  rw [hmem_K] at hgk_K
  have hgk_val : freeAlgebraCoeffMap ρk gk = yVar ℤ 0 := by
    rw [map_mul, freeAlgebraCoeffMap_algebraMap, freeAlgebraCoeffMap_yVar]
    have hXk : ρk (MvPolynomial.X k) = 1 := by
      change MvPolynomial.eval σk (MvPolynomial.X k) = 1
      rw [MvPolynomial.eval_X]
      simp [σk]
    rw [hXk, map_one, one_mul]
  rw [hgk_val] at hgk_K
  exact yVar_zero_notMem_weakId_sl2 ℤ (basisIdeal_le_weakId_sl2 ℤ hgk_K)

end WitnessesAndSharpness

end GradedPair

end Papers.arxiv_2402_13982
