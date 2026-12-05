module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Huang, "Cokernels of random matrix
   products and flag Cohen--Lenstra heuristic", arXiv:2403.09909,
   https://arxiv.org/abs/2403.09909v1, DOI: https://doi.org/10.1515/forum-2024-0129. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NilpotentCount
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Papers.arxiv_2403_09909.Defs
public import Papers.arxiv_2403_09909.ParabolicModel

/-!
# Function-Field Flag Cohen--Lenstra Series and Parabolic Matrix Counting

Formalization of Section 5.1 of Yifeng Huang, *Cokernels of random
matrix products and flag Cohen--Lenstra heuristic* (`arXiv:2403.09909`), establishing the
function-field flag Cohen--Lenstra identity over $R = \mathbb{F}_q[\![T]\!]$ (`PowerSeries F`)
under standard Lean axioms:

- **Flag isomorphism classes and parabolic orbits**: building on the parabolic coordinate model in
  `Papers.arxiv_2403_09909.ParabolicModel`, conjugation orbits of `ParabolicGL` on
  `ParabolicNilp` biject onto isomorphism classes of flags with dimension vector `dims`
  (`exists_parabolicNilp_of_flagClass`, `orbitQuotientEquivFlagClass`), proving finiteness of
  fixed-dimension-vector flag classes (`finite_flagClass_dimVec_eq`).
- **Flag Cohen--Lenstra series, Eq., and
  Proposition 5.2**: `flagCohenLenstraSeriesPowerSeries F k` equals the
  infinite sum over $F$-finite-dimensional flag classes
  (`flagCohenLenstraSeriesPowerSeries_eq_tsum`), satisfies the parabolic matrix ratio identity
  (`flagCohenLenstraSeriesPowerSeries_coeff`), factors into univariate block ratios
  (`flagCohenLenstraSeriesPowerSeries_eq_prod_subst`), and equals Euler's infinite product
  (`flagCohenLenstraSeriesPowerSeries_eq_tprod`).

## Main declarations

- `FlagClass.IsFiniteDimF`, `FlagClass.dimVec`, `exists_parabolicNilp_of_flagClass`,
  `orbitQuotientEquivFlagClass`, `finite_flagClass_dimVec_eq`.
- `flagCohenLenstraSeriesPowerSeries`, `flagCohenLenstraSeriesPowerSeries_coeff_eq_sum`,
  `flagCohenLenstraSeriesPowerSeries_eq_tsum`, `flagCohenLenstraSeriesPowerSeries_coeff`,
  `flagCohenLenstraSeriesPowerSeries_eq_prod_subst`,
  `flagCohenLenstraSeriesPowerSeries_eq_tprod`.
- `flagCohenLenstraSeriesPowerSeries_coeff_zero`,
  `flagCohenLenstraSeriesPowerSeries_zmod_two_two_one`.

## Source correspondence

- `flag-cohen-lenstra-arxiv.tex` (`arXiv:2403.09909`):
  - Section 5.1: `orbitQuotientEquivFlagClass`,
    `exists_parabolicNilp_of_flagClass`, `finite_flagClass_dimVec_eq`.
  - Eq.: `flagCohenLenstraSeriesPowerSeries`,
    `flagCohenLenstraSeriesPowerSeries_eq_tsum`.
  - Eq.: `flagCohenLenstraSeriesPowerSeries_coeff`.
  - Proposition 5.2: `flagCohenLenstraSeriesPowerSeries_eq_tprod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_09909

open scoped MvPowerSeries.WithPiTopology

universe u v

/-! ### 1. Flag Cohen--Lenstra Series and Prop. 5.2 -/

section FlagCohenLenstraSeries

/-- Predicate that a flag isomorphism class `x : FlagClass (PowerSeries F) k` has finite
$F$-dimension on its top module $G_k$. -/
def FlagClass.IsFiniteDimF (F : Type u) [Field F] {k : ℕ}
    (x : FlagClass (PowerSeries F) k) : Prop :=
  Papers.arxiv_2403_09909.IsFiniteDimF F (x.rep.obj (Fin.last k))

theorem FlagClass.isFiniteDimF_toFlagClass_iff (F : Type u) [Field F] {k : ℕ}
    (G : SurjFlag.{u, v} (PowerSeries F) k) :
    (toFlagClass G).IsFiniteDimF F ↔
      Papers.arxiv_2403_09909.IsFiniteDimF F (G.obj (Fin.last k)) := by
  obtain ⟨e⟩ := nonempty_surjFlagEquiv_rep G
  exact isFiniteDimF_congr (e.equiv (Fin.last k))

theorem FlagClass.isFinite_of_isFiniteDimF {F : Type u} [Field F] [Finite F] {k : ℕ}
    {x : FlagClass (PowerSeries F) k} (hfin : x.IsFiniteDimF F) : x.IsFinite := by
  rw [← toFlagClass_rep x, FlagClass.isFinite_toFlagClass_iff]
  exact finite_of_isFiniteDimF hfin

/-- The dimension vector $n_j(\mathbf{G}) := \dim_F G_j - \dim_F G_{j-1}$ (`j : Fin k`) of a
flag class $\mathbf{G} \in \mathbf{Fl}_k(F[\![T]\!])$. -/
noncomputable def FlagClass.dimVec (F : Type u) [Field F] {k : ℕ}
    (x : FlagClass (PowerSeries F) k) (j : Fin k) : ℕ :=
  finDimF F (x.rep.obj j.succ) - finDimF F (x.rep.obj j.castSucc)

theorem FlagClass.dimVec_toFlagClass (F : Type u) [Field F] {k : ℕ}
    (G : SurjFlag.{u, v} (PowerSeries F) k) (j : Fin k) :
    (toFlagClass G).dimVec F j = finDimF F (G.obj j.succ) - finDimF F (G.obj j.castSucc) := by
  obtain ⟨e⟩ := nonempty_surjFlagEquiv_rep G
  change finDimF F _ - finDimF F _ = _
  rw [finDimF_congr (e.equiv j.succ), finDimF_congr (e.equiv j.castSucc)]

theorem exists_parabolicNilp_of_flagClass {F : Type u} [Field F] {k : ℕ} (dims : Fin k → ℕ)
    (x : FlagClass (PowerSeries F) k) (hfin : x.IsFiniteDimF F)
    (hdims : ∀ j : Fin k, x.dimVec F j = dims j) :
    ∃ M : ParabolicNilp F dims, toFlagClass (flagOfParabolicNilp F dims M) = x := by
  obtain ⟨M, hEq⟩ := exists_parabolicNilp_of_surjFlag dims x.rep hfin hdims
  exact ⟨M, ((toFlagClass_eq_iff _ _).mpr hEq).trans (toFlagClass_rep x)⟩

/-- Canonical bijection between `ParabolicGL F dims`-conjugation orbits in `ParabolicNilp F dims`
and isomorphism classes of $F$-finite-dimensional flags with dimension vector `dims`. -/
noncomputable def orbitQuotientEquivFlagClass (F : Type u) [Field F] {k : ℕ} (dims : Fin k → ℕ) :
    MulAction.orbitRel.Quotient (ParabolicGL F dims) (ParabolicNilp F dims) ≃
      {x : FlagClass (PowerSeries F) k // x.IsFiniteDimF F ∧ ∀ j, x.dimVec F j = dims j} :=
  let f : ParabolicNilp F dims →
      {x : FlagClass (PowerSeries F) k // x.IsFiniteDimF F ∧ ∀ j, x.dimVec F j = dims j} :=
    fun M ↦ ⟨toFlagClass (flagOfParabolicNilp F dims M),
      (FlagClass.isFiniteDimF_toFlagClass_iff F _).mpr (flagOfParabolicNilp_isFiniteDimF F dims M),
      fun j ↦ (FlagClass.dimVec_toFlagClass F _ j).trans
        (flagOfParabolicNilp_dimVec_step F dims M j)⟩
  let qf := Quotient.lift f fun M₁ M₂ hrel ↦ by
    obtain ⟨P, hP⟩ := MulAction.orbitRel_apply.mp hrel
    exact Subtype.ext ((exists_smul_eq_iff_toFlagClass_eq M₂ M₁).mp ⟨P, hP⟩).symm
  Equiv.ofBijective qf ⟨fun a b hab ↦ Quotient.inductionOn₂ a b (fun M₁ M₂ h ↦ by
      obtain ⟨P, hP⟩ := (exists_smul_eq_iff_toFlagClass_eq M₂ M₁).mpr (congrArg Subtype.val h).symm
      exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨P, hP⟩)) hab,
    fun y ↦ by
      obtain ⟨M, hM⟩ := exists_parabolicNilp_of_flagClass dims y.1 y.2.1 y.2.2
      exact ⟨Quotient.mk _ M, Subtype.ext hM⟩⟩

/-- Over a finite field $F$, there are finitely many isomorphism classes of $k$-surjective
`PowerSeries F`-module flags with a fixed dimension vector `dims`. -/
theorem finite_flagClass_dimVec_eq (F : Type u) [Field F] [Finite F] (k : ℕ)
    (dims : Fin k → ℕ) :
    Finite {x : FlagClass (PowerSeries F) k // x.IsFiniteDimF F ∧ ∀ j, x.dimVec F j = dims j} :=
  Finite.of_equiv _ (orbitQuotientEquivFlagClass F dims)

/-- The **flag Cohen--Lenstra series** $\widehat{Z}_{F[\![T]\!]}(t_1, \dots, t_k) \in
\mathbb{Q}[\![t_1, \dots, t_k]\!]$, whose $t_1^{e(0)} \cdots
t_k^{e(k-1)}$ coefficient is $\sum_{\mathbf{G}} |\mathrm{Aut}(\mathbf{G})|^{-1}$ over all
$F$-finite-dimensional flags $\mathbf{G} \in \mathbf{Fl}_k(F[\![T]\!])$ with dimension vector
`e`. -/
noncomputable def flagCohenLenstraSeriesPowerSeries (F : Type u) [Field F] [Fintype F]
    (k : ℕ) : MvPowerSeries (Fin k) ℚ :=
  fun e ↦
    let _ : Fintype {x : FlagClass (PowerSeries F) k //
        x.IsFiniteDimF F ∧ ∀ j, x.dimVec F j = e j} :=
      @Fintype.ofFinite _ (finite_flagClass_dimVec_eq F k (fun j ↦ e j))
    ∑ x : {x : FlagClass (PowerSeries F) k //
        x.IsFiniteDimF F ∧ ∀ j, x.dimVec F j = e j}, ((x.1.autCard : ℚ)⁻¹)

theorem flagCohenLenstraSeriesPowerSeries_coeff_eq_sum (F : Type u) [Field F] [Fintype F]
    (k : ℕ) (e : Fin k →₀ ℕ)
    [inst : Fintype {x : FlagClass (PowerSeries F) k //
      x.IsFiniteDimF F ∧ ∀ j, x.dimVec F j = e j}] :
    MvPowerSeries.coeff e (flagCohenLenstraSeriesPowerSeries F k) =
      ∑ x : {x : FlagClass (PowerSeries F) k //
        x.IsFiniteDimF F ∧ ∀ j, x.dimVec F j = e j}, ((x.1.autCard : ℚ)⁻¹) := by
  change (let _ := @Fintype.ofFinite _ (finite_flagClass_dimVec_eq F k (fun j ↦ e j));
      ∑ x : {x : FlagClass (PowerSeries F) k //
        x.IsFiniteDimF F ∧ ∀ j, x.dimVec F j = e j}, ((x.1.autCard : ℚ)⁻¹)) = _
  dsimp only
  rw [Subsingleton.elim (@Fintype.ofFinite _ (finite_flagClass_dimVec_eq F k (fun j ↦ e j))) inst]

/-- Infinite-sum expansion of `flagCohenLenstraSeriesPowerSeries F k`
over all $F$-finite-dimensional flag isomorphism classes $\mathbf{G} \in \mathbf{Fl}_k(F[\![T]\!])$
under `MvPowerSeries.WithPiTopology`. -/
theorem flagCohenLenstraSeriesPowerSeries_eq_tsum (F : Type u) [Field F] [Fintype F]
    (k : ℕ) :
    flagCohenLenstraSeriesPowerSeries F k =
      ∑' x : {x : FlagClass (PowerSeries F) k // x.IsFiniteDimF F},
        ((x.1.autCard : ℚ)⁻¹) •
          ∏ j : Fin k, (MvPowerSeries.X j : MvPowerSeries (Fin k) ℚ) ^ x.1.dimVec F j := by
  let term : {x : FlagClass (PowerSeries F) k // x.IsFiniteDimF F} → MvPowerSeries (Fin k) ℚ :=
    fun x ↦ ((x.1.autCard : ℚ)⁻¹) •
      ∏ j : Fin k, (MvPowerSeries.X j : MvPowerSeries (Fin k) ℚ) ^ x.1.dimVec F j
  have hprod : ∀ x : {x : FlagClass (PowerSeries F) k // x.IsFiniteDimF F},
      (∏ j : Fin k, (MvPowerSeries.X j : MvPowerSeries (Fin k) ℚ) ^ x.1.dimVec F j) =
        MvPowerSeries.monomial (∑ j : Fin k, Finsupp.single j (x.1.dimVec F j)) 1 := fun x ↦ by
    simp_rw [MvPowerSeries.X_pow_eq]
    induction (Finset.univ : Finset (Fin k)) using Finset.induction with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, ih, MvPowerSeries.monomial_mul_monomial, one_mul,
        Finset.sum_insert hj]
  have hcoeff : ∀ (e : Fin k →₀ ℕ)
      (x : {x : FlagClass (PowerSeries F) k // x.IsFiniteDimF F}),
      MvPowerSeries.coeff e (term x) =
        if (∀ j : Fin k, x.1.dimVec F j = e j) then (x.1.autCard : ℚ)⁻¹ else 0 := by
    intro e x
    dsimp only [term]
    rw [hprod x, map_smul, MvPowerSeries.coeff_monomial, smul_eq_mul]
    have heq : (e = ∑ j : Fin k, Finsupp.single j (x.1.dimVec F j)) ↔
        (∀ j : Fin k, x.1.dimVec F j = e j) := by
      refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
      · have hj := congrArg (fun f : Fin k →₀ ℕ ↦ f j) h
        rw [Finset.sum_apply', Finset.sum_eq_single j] at hj
        · simpa using hj.symm
        · intro i _ hij; exact Finsupp.single_eq_of_ne hij.symm
        · intro habs; exact absurd (Finset.mem_univ j) habs
      · simp_rw [h]; exact (Finsupp.univ_sum_single e).symm
    by_cases h : ∀ j : Fin k, x.1.dimVec F j = e j
    · simp [h]
    · simp [h, mt heq.mp h]
  have hsum : HasSum term (flagCohenLenstraSeriesPowerSeries F k) := by
    rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro e
    let S : Set {x : FlagClass (PowerSeries F) k // x.IsFiniteDimF F} :=
      {x | ∀ j : Fin k, x.1.dimVec F j = e j}
    let eqS : S ≃ {x : FlagClass (PowerSeries F) k //
        x.IsFiniteDimF F ∧ ∀ j, x.dimVec F j = e j} :=
      { toFun := fun ⟨⟨x, hx⟩, h⟩ ↦ ⟨x, hx, h⟩
        invFun := fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hx⟩, h⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hfinS : S.Finite := by
      have _ : Finite {x : FlagClass (PowerSeries F) k //
          x.IsFiniteDimF F ∧ ∀ j, x.dimVec F j = e j} :=
        finite_flagClass_dimVec_eq F k (fun j ↦ e j)
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ eqS.symm)
    let s : Finset {x : FlagClass (PowerSeries F) k // x.IsFiniteDimF F} := hfinS.toFinset
    have hs_out : ∀ x ∉ s, MvPowerSeries.coeff e (term x) = 0 := fun x hx ↦ by
      have hxS : ¬ (∀ j : Fin k, x.1.dimVec F j = e j) := by
        simpa [s, S, hfinS.mem_toFinset] using hx
      simp [hcoeff e x, hxS]
    have hs_val : (∑ x ∈ s, MvPowerSeries.coeff e (term x)) =
        MvPowerSeries.coeff e (flagCohenLenstraSeriesPowerSeries F k) := by
      let _ : Fintype S := hfinS.fintype
      let _ : Fintype {x : FlagClass (PowerSeries F) k //
          x.IsFiniteDimF F ∧ ∀ j, x.dimVec F j = e j} :=
        Fintype.ofEquiv S eqS
      let eqsS : s ≃ S :=
        { toFun := fun x ↦ ⟨x.1, hfinS.mem_toFinset.mp x.2⟩
          invFun := fun x ↦ ⟨x.1, hfinS.mem_toFinset.mpr x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [flagCohenLenstraSeriesPowerSeries_coeff_eq_sum F k e]
      calc (∑ x ∈ s, MvPowerSeries.coeff e (term x))
          = ∑ x : s, MvPowerSeries.coeff e (term x.1) := (Finset.sum_coe_sort s _).symm
        _ = ∑ x : S, MvPowerSeries.coeff e (term x.1) :=
            Fintype.sum_equiv eqsS _ _ fun _ ↦ rfl
        _ = ∑ x : S, ((x.1.1.autCard : ℚ)⁻¹) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hx2 : ∀ j : Fin k, x.1.1.dimVec F j = e j := x.2
            simp [hcoeff e x.1, hx2]
        _ = ∑ x : {x : FlagClass (PowerSeries F) k //
              x.IsFiniteDimF F ∧ ∀ j, x.dimVec F j = e j}, ((x.1.autCard : ℚ)⁻¹) :=
            Fintype.sum_equiv eqS _ _ fun _ ↦ rfl
    exact hs_val ▸ hasSum_sum_of_ne_finset_zero hs_out
  exact hsum.tsum_eq.symm

private lemma sum_inv_stabilizer_eq_card_div {G X : Type*} [Group G] [MulAction G X]
    [Finite G] [Finite X] [Fintype (MulAction.orbitRel.Quotient G X)] :
    ∑ ω : MulAction.orbitRel.Quotient G X,
        (Nat.card (MulAction.stabilizer G (Quotient.out ω)) : ℚ)⁻¹ =
      (Nat.card X : ℚ) / Nat.card G := by
  classical
  let _ : Fintype G := Fintype.ofFinite G; let _ : Fintype X := Fintype.ofFinite X
  have hGne : (Nat.card G : ℚ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have horb_stab : ∀ ω : MulAction.orbitRel.Quotient G X,
      (Nat.card (MulAction.stabilizer G (Quotient.out ω)) : ℚ)⁻¹ =
        (Nat.card (MulAction.orbit G (Quotient.out ω)) : ℚ) / Nat.card G := fun ω ↦ by
    have hmul : Nat.card (MulAction.orbit G (Quotient.out ω)) *
        Nat.card (MulAction.stabilizer G (Quotient.out ω)) = Nat.card G := by
      simpa [Nat.card_eq_fintype_card] using
        MulAction.card_orbit_mul_card_stabilizer_eq_card_group G (Quotient.out ω)
    have hstab_ne : (Nat.card (MulAction.stabilizer G (Quotient.out ω)) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.card_pos (α := MulAction.stabilizer G (Quotient.out ω))).ne'
    have hq : (Nat.card (MulAction.orbit G (Quotient.out ω)) : ℚ) *
        Nat.card (MulAction.stabilizer G (Quotient.out ω)) = Nat.card G := by exact_mod_cast hmul
    rw [inv_eq_one_div, div_eq_div_iff hstab_ne hGne, one_mul, hq]
  simp_rw [horb_stab, ← Finset.sum_div]; congr 1
  have hpart : ∑ ω : MulAction.orbitRel.Quotient G X,
      Nat.card (MulAction.orbit G (Quotient.out ω)) = Nat.card X := by
    let eFib := (Equiv.sigmaFiberEquiv (Quotient.mk (MulAction.orbitRel G X))).symm
    have hfib : ∀ ω : MulAction.orbitRel.Quotient G X,
        {x : X // Quotient.mk (MulAction.orbitRel G X) x = ω} ≃
          MulAction.orbit G (Quotient.out ω) := fun ω ↦
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, MulAction.orbitRel_apply.mp
          (Quotient.exact (hx.trans (Quotient.out_eq ω).symm))⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x, (Quotient.sound (MulAction.orbitRel_apply.mpr hx)).trans
          (Quotient.out_eq ω)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hcard := Nat.card_congr eFib; rw [Nat.card_sigma] at hcard; rw [hcard]
    exact Finset.sum_congr rfl fun ω _ ↦ (Nat.card_congr (hfib ω)).symm
  exact_mod_cast hpart

/-- **Equation (5.4):** The $t_1^{e(0)} \cdots t_k^{e(k-1)}$ coefficient of
the function-field flag Cohen--Lenstra series $\widehat{Z}_{F[\![T]\!]}(t_1, \dots, t_k)$ equals
$|\mathrm{Nilp}_{e(0),\dots,e(k-1)}(F)| / |\mathrm{GL}_{e(0),\dots,e(k-1)}(F)|$. -/
theorem flagCohenLenstraSeriesPowerSeries_coeff (F : Type u) [Field F] [Fintype F]
    (k : ℕ) (e : Fin k →₀ ℕ) :
    MvPowerSeries.coeff e (flagCohenLenstraSeriesPowerSeries F k) =
      (Nat.card (ParabolicNilp F (fun j ↦ e j)) : ℚ) /
        Nat.card (ParabolicGL F (fun j ↦ e j)) := by
  let dims : Fin k → ℕ := fun j ↦ e j
  let _ : Fintype {x : FlagClass (PowerSeries F) k //
      x.IsFiniteDimF F ∧ ∀ j, x.dimVec F j = dims j} :=
    @Fintype.ofFinite _ (finite_flagClass_dimVec_eq F k dims)
  let eOrb := orbitQuotientEquivFlagClass F dims
  let _ : Fintype (MulAction.orbitRel.Quotient (ParabolicGL F dims) (ParabolicNilp F dims)) :=
    Fintype.ofEquiv _ eOrb.symm
  rw [flagCohenLenstraSeriesPowerSeries_coeff_eq_sum F k e, ← Equiv.sum_comp eOrb]
  have hterm : ∀ ω : MulAction.orbitRel.Quotient (ParabolicGL F dims) (ParabolicNilp F dims),
      ((eOrb ω).1.autCard : ℚ)⁻¹ =
        (Nat.card (MulAction.stabilizer (ParabolicGL F dims) (Quotient.out ω)) : ℚ)⁻¹ := fun ω ↦ by
    have hval : (eOrb ω).1 = toFlagClass (flagOfParabolicNilp F dims (Quotient.out ω)) := by
      conv_lhs => rw [(Quotient.out_eq ω).symm]
      rfl
    rw [hval, FlagClass.autCard_toFlagClass,
      ← Nat.card_congr (stabilizerParabolicEquivAut (Quotient.out ω)).toEquiv]
  simp_rw [hterm]
  exact sum_inv_stabilizer_eq_card_div

private lemma flagCohenLenstraSeriesPowerSeries_eq_blockLower (F : Type u) [Field F] [Fintype F]
    (k : ℕ) :
    flagCohenLenstraSeriesPowerSeries F k =
      ((fun e : Fin k →₀ ℕ ↦
          (Nat.card {M : Matrix (Fin (∑ j, e j)) (Fin (∑ j, e j)) F //
              M.BlockTriangular (OrderDual.toDual ∘ Matrix.blockOf e) ∧ IsNilpotent M} : ℚ) /
            Nat.card {M : Matrix (Fin (∑ j, e j)) (Fin (∑ j, e j)) F //
              M.BlockTriangular (OrderDual.toDual ∘ Matrix.blockOf e) ∧ IsUnit M}) :
          MvPowerSeries (Fin k) ℚ) := by
  ext e
  rw [flagCohenLenstraSeriesPowerSeries_coeff F k e,
    Nat.card_congr (ParabolicNilp.equivSubtype F (fun j ↦ e j)),
    Nat.card_congr (ParabolicGL.equivSubtype F (fun j ↦ e j))]
  rfl

/-- **Equation (5.5):** Factorization of $\widehat{Z}_{F[\![T]\!]}(t_1, \dots, t_k)$ into the
product of $k$ univariate nilpotent-to-invertible generating series. -/
theorem flagCohenLenstraSeriesPowerSeries_eq_prod_subst (F : Type u) [Field F] [Fintype F]
    (k : ℕ) :
    flagCohenLenstraSeriesPowerSeries F k =
      ∏ j : Fin k, PowerSeries.subst (MvPowerSeries.X j)
        (PowerSeries.mk fun n ↦
          (Nat.card {M : Matrix (Fin n) (Fin n) F // IsNilpotent M} : ℚ) /
            Nat.card (GL (Fin n) F)) := by
  rw [flagCohenLenstraSeriesPowerSeries_eq_blockLower]
  exact Matrix.mvPowerSeries_blockLower_isNilpotent_div_isUnit_eq_prod_subst k F

/-- **Proposition 5.2:** For any finite field $F$ with $q = |F|$, the
function-field flag Cohen--Lenstra series satisfies
$$\widehat{Z}_{F[\![T]\!]}(t_1, \dots, t_k) = \prod_{j=1}^k \prod_{i=1}^\infty
\frac{1}{1 - q^{-i} t_j}$$
in `MvPowerSeries (Fin k) ℚ` under `MvPowerSeries.WithPiTopology`. -/
theorem flagCohenLenstraSeriesPowerSeries_eq_tprod (F : Type u) [Field F] [Fintype F]
    (k : ℕ) :
    flagCohenLenstraSeriesPowerSeries F k =
      ∏ j : Fin k, ∏' i : ℕ,
        (1 - MvPowerSeries.C ((Fintype.card F : ℚ)⁻¹ ^ (i + 1)) * MvPowerSeries.X j :
          MvPowerSeries (Fin k) ℚ)⁻¹ := by
  rw [flagCohenLenstraSeriesPowerSeries_eq_blockLower]
  exact Matrix.mvPowerSeries_blockLower_isNilpotent_div_isUnit_eq_prod_tprod k F

/-! ### 4. Non-Vacuity Witnesses -/

/-- The constant term of `flagCohenLenstraSeriesPowerSeries F k` is `1`. -/
theorem flagCohenLenstraSeriesPowerSeries_coeff_zero (F : Type u) [Field F] [Fintype F]
    (k : ℕ) :
    MvPowerSeries.coeff 0 (flagCohenLenstraSeriesPowerSeries F k) = 1 := by
  rw [flagCohenLenstraSeriesPowerSeries_coeff,
    Nat.card_congr (ParabolicNilp.equivSubtype F _),
    Nat.card_congr (ParabolicGL.equivSubtype F _),
    Matrix.natCard_blockLowerTriangular_isNilpotent,
    Matrix.natCard_blockLowerTriangular_isUnit]
  simp

/-- Concrete witness over $\mathbb{F}_2[\![T]\!]$ for $k = 2$ and dimension vector $(2, 1)$:
the coefficient of $t_1^2 t_2$ in $\widehat{Z}_{\mathbb{F}_2[\![T]\!]}(t_1, t_2)$ equals $2/3$. -/
theorem flagCohenLenstraSeriesPowerSeries_zmod_two_two_one :
    MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1)
      (flagCohenLenstraSeriesPowerSeries (ZMod 2) 2) = 2 / 3 := by
  rw [flagCohenLenstraSeriesPowerSeries_coeff,
    Nat.card_congr (ParabolicNilp.equivSubtype (ZMod 2) _),
    Nat.card_congr (ParabolicGL.equivSubtype (ZMod 2) _)]
  have hdims : (fun j : Fin 2 ↦
      (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) j) =
      (fun j : Fin 2 ↦ if j = 0 then 2 else 1) := by
    ext j; fin_cases j <;> simp
  rw [hdims]
  exact Matrix.natCard_blockLowerTriangular_zmod_two_two_one.2.2

end FlagCohenLenstraSeries

end Papers.arxiv_2403_09909
