module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro García-Sánchez, Salvatore Tringali,
   "Semigroups of ideals and isomorphism problems", arXiv:2410.15622,
   https://arxiv.org/abs/2410.15622, DOI: https://doi.org/10.1090/proc/17122. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15622.FGIsom
public import TauCeti.NumberTheory.NumericalSemigroup.Basic
public import Mathlib.Data.NNRat.Defs
public import Mathlib.Algebra.Field.Rat

import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum

/-!
# Section 3 Corollaries: Rational Puiseux Monoids and Numerical Monoids

Formalization of the end of Section 3 (`\label{cor:fin-generated-ideals-in-puiseux-monoids}` and
`\label{cor:numerical-mons}`, `main.tex` lines 542–565) of
García-Sánchez and Tringali, *Semigroups of ideals and isomorphism problems* (`arXiv:2410.15622`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Puiseux monoid structural properties: `isReducedMonoid_multiplicative_addSubmonoid_nnrat`,
  `isCancelMul_multiplicative_addSubmonoid_nnrat`, `isDuo_multiplicative_addSubmonoid_nnrat`,
  `isArchimedean_multiplicative_addSubmonoid_nnrat`.
- Corollary 24:
  `mulEquiv_of_fgIdealSubsemigroup_equiv_nnrat`, `addEquiv_of_fgIdealSubsemigroup_equiv_nnrat`.
- Numerical monoid structural properties and Higgins's rigidity theorem:
  `isReducedMonoid_multiplicative_addSubmonoid_nat`,
  `isCancelMul_multiplicative_addSubmonoid_nat`, `isDuo_multiplicative_addSubmonoid_nat`,
  `isStronglyArchimedean_multiplicative_of_isNumericalSemigroup`,
  `eq_of_isNumericalSemigroup_of_addEquiv`, `eq_of_isNumericalSemigroup_of_mulEquiv`.
- Corollary 25:
  `eq_of_isNumericalSemigroup_of_idealSemigroup_equiv`.
- Non-vacuity witnesses: `puiseux_fgIdeal_isom_nonvacuous`,
  `numerical_idealSemigroup_isom_nonvacuous`.

## Source correspondence

- `main.tex` (`arXiv:2410.15622`), Section 3:
  - Corollary 24 (`\label{cor:fin-generated-ideals-in-puiseux-monoids}`, lines 544–553)
  - Corollary 25 (`\label{cor:numerical-mons}`, lines 560–565), including Higgins (1969)
    Theorem 3.2 (`eq_of_isNumericalSemigroup_of_addEquiv`).

## Formalization Notes

- In `main.tex:564`, the proof of Corollary 25 cites
  `\ref{thm:isom-ideals-fg-primary}` (Theorem 23, for finitely generated ideal semigroups) by
  typo where `\ref{th:isom-ideals-sp}` (Theorem 18, for full ideal semigroups, as correctly
  stated at line 557) applies. The formalization applies Theorem 18 faithfully.
-/

public section

namespace Papers.arxiv_2410_15622

/-! ### Reduced-Quotient Isomorphism Lifting for Reduced Monoids -/

section ReducedBridge

private lemma isReducedMonoid_unitization_of_monoid {H : Type*} [Monoid H]
    (hred : IsReducedMonoid H) : IsReducedMonoid (Unitization H) := by
  rw [isReducedMonoid_iff]
  intro u hu
  have huH : IsUnit ((Unitization.monoidMulEquiv H).symm u) :=
    (MulEquiv.isUnit_map (Unitization.monoidMulEquiv H).symm).mpr hu
  have h1 : (Unitization.monoidMulEquiv H).symm u = 1 := hred.eq_one_of_isUnit huH
  simpa only [MulEquiv.apply_symm_apply, map_one] using
    congrArg (Unitization.monoidMulEquiv H) h1

private noncomputable def mulEquiv_of_reducedQuotientMulEquiv {H K : Type*}
    [Monoid H] [Monoid K]
    (hHred : IsReducedMonoid H) [IsCancelMul H] (hHD : IsDuo H)
    (hKred : IsReducedMonoid K) [IsCancelMul K] (hKD : IsDuo K)
    (q : ReducedQuotient H ≃* ReducedQuotient K) : H ≃* K :=
  have : IsCancelMul (Unitization H) := Unitization.isCancelMul
  have : IsCancelMul (Unitization K) := Unitization.isCancelMul
  let eH := reducedQuotientMulEquivOfReduced hHD (isReducedMonoid_unitization_of_monoid hHred)
    (IsCancelMul.toIsUnitCancellativeMonoid _)
  let eK := reducedQuotientMulEquivOfReduced hKD (isReducedMonoid_unitization_of_monoid hKred)
    (IsCancelMul.toIsUnitCancellativeMonoid _)
  eH.trans (q.trans eK.symm)

private lemma ideal_nontrivial_of_not_forall_isUnit {H : Type*} [Monoid H] (hD : IsDuo H)
    (hne : ¬ ∀ x : H, IsUnit x) :
    Nontrivial (IdealSemigroup H) ∧ Nontrivial (principalIdealSubsemigroup H) ∧
      Nontrivial (fgIdealSubsemigroup H) ∧ Nontrivial (ReducedQuotient H) := by
  have hntI : Nontrivial (IdealSemigroup H) := by
    rw [← not_subsingleton_iff_nontrivial, subsingleton_idealSemigroup_iff_forall_isUnit hD]
    exact hne
  have hntP : Nontrivial (principalIdealSubsemigroup H) :=
    (nontrivial_principalIdealSubsemigroup_iff hD).mpr hntI
  have hntFG : Nontrivial (fgIdealSubsemigroup H) := by
    obtain ⟨⟨I, hI⟩, ⟨J, hJ⟩, hIJ⟩ := exists_pair_ne (principalIdealSubsemigroup H)
    exact ⟨⟨⟨I, principalIdealSubsemigroup_le_fgIdealSubsemigroup H hI⟩,
      ⟨J, principalIdealSubsemigroup_le_fgIdealSubsemigroup H hJ⟩,
      fun heq ↦ hIJ (Subtype.ext (congrArg (Subtype.val : fgIdealSubsemigroup H → _) heq))⟩⟩
  have hntR : Nontrivial (ReducedQuotient H) :=
    @Function.Injective.nontrivial _ _ hntP _ (reducedQuotientMulEquivPrincipal hD).symm.injective
  exact ⟨hntI, hntP, hntFG, hntR⟩

end ReducedBridge

/-! ### Rational Puiseux Monoids and Finitely Generated Ideal Isomorphisms -/

section PuiseuxMonoids

/-- Every rational Puiseux monoid (written multiplicatively) is reduced. -/
theorem isReducedMonoid_multiplicative_addSubmonoid_nnrat (M : AddSubmonoid NNRat) :
    IsReducedMonoid (Multiplicative M) := by
  rw [isReducedMonoid_iff]
  intro u hu
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hadd : u.toAdd.1 + v.toAdd.1 = 0 := by
    have h := congrArg (fun x : Multiplicative M ↦ x.toAdd.1) hv
    simpa only [toAdd_mul, AddSubmonoid.coe_add, toAdd_one, AddSubmonoid.coe_zero] using h
  have hle : u.toAdd.1 ≤ 0 := hadd ▸ le_self_add
  have hu0 : u.toAdd.1 = 0 := (NNRat.nonpos_iff_eq_zero _).mp hle
  exact Multiplicative.toAdd.injective (Subtype.ext (hu0.trans (AddSubmonoid.coe_zero M).symm))

/-- Every rational Puiseux monoid (written multiplicatively) is cancellative. -/
theorem isCancelMul_multiplicative_addSubmonoid_nnrat (M : AddSubmonoid NNRat) :
    IsCancelMul (Multiplicative M) :=
  inferInstance

/-- Every rational Puiseux monoid (written multiplicatively) is commutative, hence duo. -/
theorem isDuo_multiplicative_addSubmonoid_nnrat (M : AddSubmonoid NNRat) :
    IsDuo (Multiplicative M) :=
  IsDuo.of_comm

/-- Every rational Puiseux monoid (written multiplicatively) is Archimedean. -/
theorem isArchimedean_multiplicative_addSubmonoid_nnrat (M : AddSubmonoid NNRat) :
    IsArchimedean (Multiplicative M) := by
  rw [isArchimedean_monoid_iff]
  intro a b hb
  let x : M := Multiplicative.toAdd a
  let y : M := Multiplicative.toAdd b
  have hy0 : (y : NNRat) ≠ 0 := by
    intro h
    apply hb
    have hb1 : b = 1 :=
      Multiplicative.toAdd.injective (Subtype.ext (h.trans (AddSubmonoid.coe_zero M).symm))
    rw [hb1]
    exact isUnit_one
  by_cases hx0 : (x : NNRat) = 0
  · refine ⟨1, 1, b, ?_⟩
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    simp [x, hx0]
  · have ha : 0 < (x : NNRat).num := NNRat.num_pos.mpr (pos_iff_ne_zero.mpr hx0)
    have hc : 0 < (y : NNRat).num := NNRat.num_pos.mpr (pos_iff_ne_zero.mpr hy0)
    have hb_den : 0 < (x : NNRat).den := NNRat.den_pos (x : NNRat)
    have hd_den : 0 < (y : NNRat).den := NNRat.den_pos (y : NNRat)
    have hbc : 1 ≤ (x : NNRat).den * (y : NNRat).num := Nat.mul_pos hb_den hc
    let k : ℕ+ := ⟨(x : NNRat).num * (y : NNRat).den, Nat.mul_pos ha hd_den⟩
    let z : M := ((x : NNRat).den * (y : NNRat).num - 1) • x
    refine ⟨k, 1, Multiplicative.ofAdd z, ?_⟩
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    have hlhs : ((b ^ (k : ℕ) : Multiplicative M).toAdd : NNRat) =
        ((x : NNRat).num : NNRat) * ((y : NNRat).num : NNRat) := by
      calc ((b ^ (k : ℕ) : Multiplicative M).toAdd : NNRat)
          = (k : ℕ) • (y : NNRat) := by simp [y]
        _ = (((x : NNRat).num * (y : NNRat).den : ℕ) : NNRat) * (y : NNRat) := by
            rw [nsmul_eq_mul]; rfl
        _ = ((x : NNRat).num : NNRat) * (((y : NNRat).den : NNRat) * (y : NNRat)) := by
            rw [Nat.cast_mul, mul_assoc]
        _ = ((x : NNRat).num : NNRat) * ((y : NNRat).num : NNRat) := by
            rw [NNRat.den_mul_eq_num]
    have hrhs : ((1 * a * Multiplicative.ofAdd z : Multiplicative M).toAdd : NNRat) =
        ((x : NNRat).num : NNRat) * ((y : NNRat).num : NNRat) := by
      calc ((1 * a * Multiplicative.ofAdd z : Multiplicative M).toAdd : NNRat)
          = (x : NNRat) + ((x : NNRat).den * (y : NNRat).num - 1) • (x : NNRat) := by
            simp [x, z]
        _ = (1 + ((x : NNRat).den * (y : NNRat).num - 1)) • (x : NNRat) := by
            rw [add_nsmul, one_nsmul]
        _ = (((x : NNRat).den * (y : NNRat).num : ℕ) : NNRat) * (x : NNRat) := by
            rw [Nat.add_sub_of_le hbc, nsmul_eq_mul]
        _ = ((y : NNRat).num : NNRat) * (((x : NNRat).den : NNRat) * (x : NNRat)) := by
            rw [mul_comm ((x : NNRat).den) ((y : NNRat).num), Nat.cast_mul, mul_assoc]
        _ = ((x : NNRat).num : NNRat) * ((y : NNRat).num : NNRat) := by
            rw [NNRat.den_mul_eq_num, mul_comm]
    exact hlhs.trans hrhs.symm

/-- If two rational Puiseux monoids have isomorphic semigroups of finitely generated ideals, then
their multiplicative counterparts are isomorphic. -/
theorem mulEquiv_of_fgIdealSubsemigroup_equiv_nnrat {H K : AddSubmonoid NNRat}
    (h : Nonempty (fgIdealSubsemigroup (Multiplicative H) ≃*
      fgIdealSubsemigroup (Multiplicative K))) :
    Nonempty (Multiplicative H ≃* Multiplicative K) := by
  have := isCancelMul_multiplicative_addSubmonoid_nnrat H
  have := isCancelMul_multiplicative_addSubmonoid_nnrat K
  obtain ⟨q⟩ := reducedQuotient_nonempty_mulEquiv_of_fgIdeal
    (isArchimedean_multiplicative_addSubmonoid_nnrat H)
    (isDuo_multiplicative_addSubmonoid_nnrat H)
    (isArchimedean_multiplicative_addSubmonoid_nnrat K)
    (isDuo_multiplicative_addSubmonoid_nnrat K) h
  exact ⟨mulEquiv_of_reducedQuotientMulEquiv
    (isReducedMonoid_multiplicative_addSubmonoid_nnrat H)
    (isDuo_multiplicative_addSubmonoid_nnrat H)
    (isReducedMonoid_multiplicative_addSubmonoid_nnrat K)
    (isDuo_multiplicative_addSubmonoid_nnrat K) q⟩

/-- If two rational Puiseux monoids have isomorphic semigroups of finitely generated ideals, then
the Puiseux monoids themselves are isomorphic as additive monoids. -/
theorem addEquiv_of_fgIdealSubsemigroup_equiv_nnrat {H K : AddSubmonoid NNRat}
    (h : Nonempty (fgIdealSubsemigroup (Multiplicative H) ≃*
      fgIdealSubsemigroup (Multiplicative K))) :
    Nonempty (H ≃+ K) :=
  let ⟨e⟩ := mulEquiv_of_fgIdealSubsemigroup_equiv_nnrat h
  ⟨AddEquiv.toMultiplicative.symm e⟩

/-- Concrete non-vacuity witness on `AddSubmonoid.closure {(1 / 2 : NNRat), (1 / 3 : NNRat)}`
and `AddSubmonoid.closure {(1 : NNRat), (2 / 3 : NNRat)}`, showing two distinct non-trivial
Puiseux monoids with isomorphic finitely generated ideal semigroups and isomorphic additive
structures. -/
theorem puiseux_fgIdeal_isom_nonvacuous :
    let H : AddSubmonoid NNRat := AddSubmonoid.closure {(1 / 2 : NNRat), (1 / 3 : NNRat)}
    let K : AddSubmonoid NNRat := AddSubmonoid.closure {(1 : NNRat), (2 / 3 : NNRat)}
    H ≠ K ∧
      Nontrivial H ∧ Nontrivial K ∧
      (¬ ∀ x : Multiplicative H, IsUnit x) ∧
      IsReducedMonoid (Multiplicative H) ∧ IsCancelMul (Multiplicative H) ∧
      IsDuo (Multiplicative H) ∧ IsArchimedean (Multiplicative H) ∧
      IsReducedMonoid (Multiplicative K) ∧ IsCancelMul (Multiplicative K) ∧
      IsDuo (Multiplicative K) ∧ IsArchimedean (Multiplicative K) ∧
      Nontrivial (fgIdealSubsemigroup (Multiplicative H)) ∧
      Nontrivial (fgIdealSubsemigroup (Multiplicative K)) ∧
      Nonempty (fgIdealSubsemigroup (Multiplicative H) ≃*
        fgIdealSubsemigroup (Multiplicative K)) ∧
      Nonempty (Multiplicative H ≃* Multiplicative K) ∧
      Nonempty (H ≃+ K) := by
  let H : AddSubmonoid NNRat := AddSubmonoid.closure {(1 / 2 : NNRat), (1 / 3 : NNRat)}
  let K : AddSubmonoid NNRat := AddSubmonoid.closure {(1 : NNRat), (2 / 3 : NNRat)}
  have h_half : (1 / 2 : NNRat) ∈ H :=
    AddSubmonoid.subset_closure (by simp)
  have h_one : (1 : NNRat) ∈ K :=
    AddSubmonoid.subset_closure (by simp)
  have hK_mul3 : ∀ y ∈ K, ∃ n : ℕ, 3 * y = (n : NNRat) := by
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨3, by norm_num⟩
      · exact ⟨2, by norm_num⟩
    | zero => exact ⟨0, by norm_num⟩
    | add _ _ _ _ ih1 ih2 =>
      obtain ⟨n1, hn1⟩ := ih1
      obtain ⟨n2, hn2⟩ := ih2
      exact ⟨n1 + n2, by rw [mul_add, hn1, hn2, Nat.cast_add]⟩
  have h_half_not_K : (1 / 2 : NNRat) ∉ K := by
    intro hmem
    obtain ⟨n, hn⟩ := hK_mul3 (1 / 2 : NNRat) hmem
    have h2 : (3 : NNRat) = ((2 * n : ℕ) : NNRat) := by
      calc (3 : NNRat) = 2 * (3 * (1 / 2 : NNRat)) := by norm_num
        _ = 2 * (n : NNRat) := by rw [hn]
        _ = ((2 * n : ℕ) : NNRat) := by norm_cast
    have hnat : (3 : ℕ) = 2 * n := Nat.cast_injective h2
    omega
  have hHK_ne : H ≠ K := fun heq ↦ h_half_not_K (heq ▸ h_half)
  have h_mul2 : ∀ x ∈ H, 2 * x ∈ K := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · rw [show (2 : NNRat) * (1 / 2 : NNRat) = 1 by norm_num]
        exact h_one
      · rw [show (2 : NNRat) * (1 / 3 : NNRat) = 2 / 3 by norm_num]
        exact AddSubmonoid.subset_closure (by simp)
    | zero =>
      rw [mul_zero]
      exact K.zero_mem
    | add _ _ _ _ ih1 ih2 =>
      rw [mul_add]
      exact K.add_mem ih1 ih2
  have h_div2 : ∀ y ∈ K, (1 / 2 : NNRat) * y ∈ H := by
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · rw [mul_one]
        exact h_half
      · rw [show (1 / 2 : NNRat) * (2 / 3 : NNRat) = 1 / 3 by norm_num]
        exact AddSubmonoid.subset_closure (by simp)
    | zero =>
      rw [mul_zero]
      exact H.zero_mem
    | add _ _ _ _ ih1 ih2 =>
      rw [mul_add]
      exact H.add_mem ih1 ih2
  let eAdd : H ≃+ K :=
    { toFun := fun x ↦ ⟨2 * (x : NNRat), h_mul2 x.1 x.2⟩
      invFun := fun y ↦ ⟨(1 / 2 : NNRat) * (y : NNRat), h_div2 y.1 y.2⟩
      left_inv := fun x ↦ Subtype.ext (by dsimp only; rw [← mul_assoc]; norm_num)
      right_inv := fun y ↦ Subtype.ext (by dsimp only; rw [← mul_assoc]; norm_num)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (by simp [mul_add]) }
  let eMul : Multiplicative H ≃* Multiplicative K := AddEquiv.toMultiplicative eAdd
  let fFG : fgIdealSubsemigroup (Multiplicative H) ≃*
      fgIdealSubsemigroup (Multiplicative K) :=
    { toFun := fun I ↦ ⟨IdealSemigroup.congr eMul I.1,
        (congr_mem_fgIdealSubsemigroup_iff eMul I.1).mpr I.2⟩
      invFun := fun J ↦ ⟨IdealSemigroup.congr eMul.symm J.1,
        (congr_mem_fgIdealSubsemigroup_iff eMul.symm J.1).mpr J.2⟩
      left_inv := fun I ↦ Subtype.ext (IdealSemigroup.ext fun x ↦ by
        simp only [IdealSemigroup.mem_congr]
        exact ⟨fun ⟨y, ⟨x', hx', hy⟩, hx⟩ ↦ by rwa [← hx, ← hy, MulEquiv.symm_apply_apply],
          fun hx ↦ ⟨eMul x, ⟨x, hx, rfl⟩, MulEquiv.symm_apply_apply eMul x⟩⟩)
      right_inv := fun J ↦ Subtype.ext (IdealSemigroup.ext fun y ↦ by
        simp only [IdealSemigroup.mem_congr]
        exact ⟨fun ⟨x, ⟨y', hy', hx⟩, hy⟩ ↦ by rwa [← hy, ← hx, MulEquiv.apply_symm_apply],
          fun hy ↦ ⟨eMul.symm y, ⟨y, hy, rfl⟩, MulEquiv.apply_symm_apply eMul y⟩⟩)
      map_mul' := fun I₁ I₂ ↦ Subtype.ext (map_mul (IdealSemigroup.congr eMul) I₁.1 I₂.1) }
  have hredH := isReducedMonoid_multiplicative_addSubmonoid_nnrat H
  have hredK := isReducedMonoid_multiplicative_addSubmonoid_nnrat K
  have hduoH := isDuo_multiplicative_addSubmonoid_nnrat H
  have hduoK := isDuo_multiplicative_addSubmonoid_nnrat K
  have h_half_ne0 : (⟨1 / 2, h_half⟩ : H) ≠ 0 := fun h ↦ by
    have h0 := congrArg (Subtype.val : H → NNRat) h
    rw [AddSubmonoid.coe_zero] at h0
    norm_num at h0
  have h_one_ne0 : (⟨1, h_one⟩ : K) ≠ 0 := fun h ↦ by
    have h0 := congrArg (Subtype.val : K → NNRat) h
    rw [AddSubmonoid.coe_zero] at h0
    norm_num at h0
  have hnuH : ¬ ∀ x : Multiplicative H, IsUnit x := fun hall ↦
    h_half_ne0 (toAdd_eq_zero.mpr
      (hredH.eq_one_of_isUnit (hall (Multiplicative.ofAdd ⟨1 / 2, h_half⟩))))
  have hnuK : ¬ ∀ x : Multiplicative K, IsUnit x := fun hall ↦
    h_one_ne0 (toAdd_eq_zero.mpr
      (hredK.eq_one_of_isUnit (hall (Multiplicative.ofAdd ⟨1, h_one⟩))))
  have hntH : Nontrivial H := ⟨⟨⟨1 / 2, h_half⟩, 0, h_half_ne0⟩⟩
  have hntK : Nontrivial K := ⟨⟨⟨1, h_one⟩, 0, h_one_ne0⟩⟩
  have hFG_H := (ideal_nontrivial_of_not_forall_isUnit hduoH hnuH).2.2.1
  have hFG_K := (ideal_nontrivial_of_not_forall_isUnit hduoK hnuK).2.2.1
  have heqFG : Nonempty (fgIdealSubsemigroup (Multiplicative H) ≃*
      fgIdealSubsemigroup (Multiplicative K)) := ⟨fFG⟩
  exact ⟨hHK_ne, hntH, hntK, hnuH, hredH,
    isCancelMul_multiplicative_addSubmonoid_nnrat H, hduoH,
    isArchimedean_multiplicative_addSubmonoid_nnrat H, hredK,
    isCancelMul_multiplicative_addSubmonoid_nnrat K, hduoK,
    isArchimedean_multiplicative_addSubmonoid_nnrat K, hFG_H, hFG_K, heqFG,
    mulEquiv_of_fgIdealSubsemigroup_equiv_nnrat heqFG,
    addEquiv_of_fgIdealSubsemigroup_equiv_nnrat heqFG⟩

end PuiseuxMonoids

/-! ### Numerical Monoids, Higgins's Rigidity Theorem, and Ideal Isomorphisms -/

section NumericalMonoids

/-- Every additive submonoid of `ℕ` (written multiplicatively) is reduced. -/
theorem isReducedMonoid_multiplicative_addSubmonoid_nat (H : AddSubmonoid ℕ) :
    IsReducedMonoid (Multiplicative H) := by
  rw [isReducedMonoid_iff]
  intro u hu
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hadd : u.toAdd.1 + v.toAdd.1 = 0 := by
    have h := congrArg (fun x : Multiplicative H ↦ x.toAdd.1) hv
    simpa only [toAdd_mul, AddSubmonoid.coe_add, toAdd_one, AddSubmonoid.coe_zero] using h
  have hu0 : u.toAdd.1 = 0 := Nat.eq_zero_of_add_eq_zero_right hadd
  exact Multiplicative.toAdd.injective (Subtype.ext (hu0.trans (AddSubmonoid.coe_zero H).symm))

/-- Every additive submonoid of `ℕ` (written multiplicatively) is cancellative. -/
theorem isCancelMul_multiplicative_addSubmonoid_nat (H : AddSubmonoid ℕ) :
    IsCancelMul (Multiplicative H) :=
  inferInstance

/-- Every additive submonoid of `ℕ` (written multiplicatively) is commutative, hence duo. -/
theorem isDuo_multiplicative_addSubmonoid_nat (H : AddSubmonoid ℕ) :
    IsDuo (Multiplicative H) :=
  IsDuo.of_comm

private lemma length_le_toAdd_prod_of_not_isUnit_nat {H : AddSubmonoid ℕ}
    (l : List (Multiplicative H)) (hnu : ∀ b ∈ l, ¬ IsUnit b) :
    l.length ≤ l.prod.toAdd.1 := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    have hb1 : b ≠ 1 := fun h ↦ hnu b List.mem_cons_self (h ▸ isUnit_one)
    have hbn0 : b.toAdd.1 ≠ 0 := fun h ↦
      hb1 (Multiplicative.toAdd.injective (Subtype.ext (h.trans (AddSubmonoid.coe_zero H).symm)))
    have hih := ih fun c hc ↦ hnu c (List.mem_cons_of_mem b hc)
    rw [List.length_cons, List.prod_cons, toAdd_mul, AddSubmonoid.coe_add]
    omega

/-- Every numerical monoid (written multiplicatively) is strongly Archimedean. -/
theorem isStronglyArchimedean_multiplicative_of_isNumericalSemigroup {H : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) : IsStronglyArchimedean (Multiplicative H) := by
  rw [isStronglyArchimedean_monoid_iff]
  intro a
  refine ⟨⟨a.toAdd.1 + H.numericalConductor + 1, Nat.succ_pos _⟩, fun l hl hnu ↦ ?_⟩
  have hlen : l.length ≤ l.prod.toAdd.1 :=
    length_le_toAdd_prod_of_not_isUnit_nat l hnu
  rw [hl] at hlen
  change a.toAdd.1 + H.numericalConductor + 1 ≤ l.prod.toAdd.1 at hlen
  have hd_ge : H.numericalConductor ≤ l.prod.toAdd.1 - a.toAdd.1 := by omega
  have hd_mem : l.prod.toAdd.1 - a.toAdd.1 ∈ H :=
    AddSubmonoid.mem_of_numericalConductor_le hH hd_ge
  let v : Multiplicative H := Multiplicative.ofAdd ⟨l.prod.toAdd.1 - a.toAdd.1, hd_mem⟩
  refine ⟨1, v, ?_⟩
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  rw [one_mul, toAdd_mul, AddSubmonoid.coe_add, toAdd_ofAdd]
  dsimp only
  omega

private lemma exists_nat_mul_of_addHom {H K : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) (φ : H →+ K) :
    ∃ q : ℕ, ∀ x : H, (φ x : ℕ) = q * (x : ℕ) := by
  let c : ℕ := max H.numericalConductor 1
  have hc_pos : 0 < c := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have hc_mem : c ∈ H := AddSubmonoid.mem_of_numericalConductor_le hH (le_max_left _ _)
  have hc1_mem : c + 1 ∈ H :=
    AddSubmonoid.mem_of_numericalConductor_le hH (Nat.le_trans (le_max_left _ _) (Nat.le_succ _))
  let x₀ : H := ⟨c, hc_mem⟩
  let x₁ : H := ⟨c + 1, hc1_mem⟩
  have hcomm_mul : (c + 1) • x₀ = c • x₁ := by
    apply Subtype.ext
    change (c + 1) * c = c * (c + 1)
    exact Nat.mul_comm (c + 1) c
  have hmap := congrArg (fun y : K ↦ (y : ℕ)) (by simpa only [map_nsmul] using congrArg φ hcomm_mul)
  change (c + 1) * (φ x₀ : ℕ) = c * (φ x₁ : ℕ) at hmap
  have hdvd_mul : c ∣ (c + 1) * (φ x₀ : ℕ) := ⟨(φ x₁ : ℕ), hmap⟩
  have hcop : c.Coprime (c + 1) := by
    rw [Nat.add_comm]
    exact Nat.coprime_add_self_right.mpr (Nat.coprime_one_right c)
  obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_left hdvd_mul
  refine ⟨q, fun x ↦ ?_⟩
  have hx_mul : c • x = (x : ℕ) • x₀ := by
    apply Subtype.ext
    change c * (x : ℕ) = (x : ℕ) * c
    exact Nat.mul_comm c (x : ℕ)
  have hmapx := congrArg (fun y : K ↦ (y : ℕ)) (by simpa only [map_nsmul] using congrArg φ hx_mul)
  change c * (φ x : ℕ) = (x : ℕ) * (φ x₀ : ℕ) at hmapx
  rw [hq] at hmapx
  have hmul : c * (φ x : ℕ) = c * (q * (x : ℕ)) := by
    calc c * (φ x : ℕ) = (x : ℕ) * (c * q) := hmapx
      _ = c * (q * (x : ℕ)) := by rw [Nat.mul_left_comm, Nat.mul_comm q (x : ℕ)]
  exact Nat.eq_of_mul_eq_mul_left hc_pos hmul

/-- Two numerical monoids that are isomorphic as additive monoids are equal. -/
theorem eq_of_isNumericalSemigroup_of_addEquiv {H K : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) (hK : K.IsNumericalSemigroup) (e : H ≃+ K) : H = K := by
  obtain ⟨q, hq⟩ := exists_nat_mul_of_addHom hH (e : H →+ K)
  obtain ⟨q', hq'⟩ := exists_nat_mul_of_addHom hK (e.symm : K →+ H)
  have hq_e : ∀ x : H, (e x : ℕ) = q * (x : ℕ) := hq
  have hq'_e : ∀ y : K, (e.symm y : ℕ) = q' * (y : ℕ) := hq'
  let c : ℕ := max H.numericalConductor 1
  have hc_pos : 0 < c := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  let x₀ : H := ⟨c, AddSubmonoid.mem_of_numericalConductor_le hH (le_max_left _ _)⟩
  have hfix : (x₀ : ℕ) = (q' * q) * (x₀ : ℕ) := by
    calc (x₀ : ℕ) = (e.symm (e x₀) : ℕ) := by rw [e.symm_apply_apply]
      _ = q' * (e x₀ : ℕ) := hq'_e (e x₀)
      _ = q' * (q * (x₀ : ℕ)) := by rw [hq_e x₀]
      _ = (q' * q) * (x₀ : ℕ) := (Nat.mul_assoc q' q (x₀ : ℕ)).symm
  have h1mul : 1 * c = (q' * q) * c := by
    simpa only [one_mul] using hfix
  have hqq' : q' * q = 1 := (Nat.eq_of_mul_eq_mul_right hc_pos h1mul).symm
  have hq'1 : q' = 1 := Nat.eq_one_of_mul_eq_one_right hqq'
  have hq1 : q = 1 := Nat.eq_one_of_mul_eq_one_left hqq'
  ext n
  constructor
  · intro hn
    have hmem := (e ⟨n, hn⟩).2
    have heq : (e ⟨n, hn⟩ : ℕ) = n := by rw [hq_e ⟨n, hn⟩, hq1, one_mul]
    rwa [heq] at hmem
  · intro hn
    have hmem := (e.symm ⟨n, hn⟩).2
    have heq : (e.symm ⟨n, hn⟩ : ℕ) = n := by rw [hq'_e ⟨n, hn⟩, hq'1, one_mul]
    rwa [heq] at hmem

/-- Two numerical monoids whose multiplicative counterparts are isomorphic are equal. -/
theorem eq_of_isNumericalSemigroup_of_mulEquiv {H K : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) (hK : K.IsNumericalSemigroup)
    (e : Multiplicative H ≃* Multiplicative K) : H = K :=
  eq_of_isNumericalSemigroup_of_addEquiv hH hK (AddEquiv.toMultiplicative.symm e)

/-- If two numerical monoids have isomorphic ideal semigroups, then they are equal. -/
theorem eq_of_isNumericalSemigroup_of_idealSemigroup_equiv {H K : AddSubmonoid ℕ}
    (hH : H.IsNumericalSemigroup) (hK : K.IsNumericalSemigroup)
    (h : Nonempty (IdealSemigroup (Multiplicative H) ≃*
      IdealSemigroup (Multiplicative K))) :
    H = K := by
  have := isCancelMul_multiplicative_addSubmonoid_nat H
  have := isCancelMul_multiplicative_addSubmonoid_nat K
  obtain ⟨q⟩ := reducedQuotient_nonempty_mulEquiv_of_idealSemigroup
    (isStronglyArchimedean_multiplicative_of_isNumericalSemigroup hH)
    (isDuo_multiplicative_addSubmonoid_nat H)
    (isStronglyArchimedean_multiplicative_of_isNumericalSemigroup hK)
    (isDuo_multiplicative_addSubmonoid_nat K) h
  exact eq_of_isNumericalSemigroup_of_mulEquiv hH hK
    (mulEquiv_of_reducedQuotientMulEquiv
      (isReducedMonoid_multiplicative_addSubmonoid_nat H)
      (isDuo_multiplicative_addSubmonoid_nat H)
      (isReducedMonoid_multiplicative_addSubmonoid_nat K)
      (isDuo_multiplicative_addSubmonoid_nat K) q)

/-- Concrete non-vacuity witness on the proper numerical monoid `AddSubmonoid.closure {2, 3}`,
showing `H ≠ ⊤`, nontriviality of `IdealSemigroup (Multiplicative H)`, and all hypotheses of
ideal-semigroup rigidity. -/
theorem numerical_idealSemigroup_isom_nonvacuous :
    let H : AddSubmonoid ℕ := AddSubmonoid.closure ({2, 3} : Set ℕ)
    H.IsNumericalSemigroup ∧ H ≠ ⊤ ∧ (1 : ℕ) ∉ H ∧
      Nontrivial H ∧ (¬ ∀ x : Multiplicative H, IsUnit x) ∧
      IsReducedMonoid (Multiplicative H) ∧ IsCancelMul (Multiplicative H) ∧
      IsDuo (Multiplicative H) ∧ IsStronglyArchimedean (Multiplicative H) ∧
      Nontrivial (IdealSemigroup (Multiplicative H)) ∧
      Nontrivial (principalIdealSubsemigroup (Multiplicative H)) ∧
      Nontrivial (ReducedQuotient (Multiplicative H)) ∧
      Nonempty (IdealSemigroup (Multiplicative H) ≃*
        IdealSemigroup (Multiplicative H)) := by
  let H : AddSubmonoid ℕ := AddSubmonoid.closure ({2, 3} : Set ℕ)
  have hHnum : H.IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_pair_iff 2 3).mpr (by decide)
  have h1_not_H : (1 : ℕ) ∉ H := by
    rw [AddSubmonoid.mem_closure_pair]
    rintro ⟨m, n, hmn⟩
    simp only [smul_eq_mul] at hmn
    omega
  have hH_ne_top : H ≠ ⊤ := fun htop ↦ h1_not_H (htop ▸ AddSubmonoid.mem_top 1)
  have h2_mem : (2 : ℕ) ∈ H := AddSubmonoid.subset_closure (by simp)
  have h2_ne0 : (⟨2, h2_mem⟩ : H) ≠ 0 := fun h ↦ by
    have h0 : (2 : ℕ) = 0 := congrArg (fun x : H ↦ (x : ℕ)) h
    omega
  have hntH : Nontrivial H := ⟨⟨⟨2, h2_mem⟩, 0, h2_ne0⟩⟩
  have hredH := isReducedMonoid_multiplicative_addSubmonoid_nat H
  have hduoH := isDuo_multiplicative_addSubmonoid_nat H
  have hnuH : ¬ ∀ x : Multiplicative H, IsUnit x := fun hall ↦
    h2_ne0 (toAdd_eq_zero.mpr
      (hredH.eq_one_of_isUnit (hall (Multiplicative.ofAdd ⟨2, h2_mem⟩))))
  obtain ⟨hntI, hntP, _, hntR⟩ := ideal_nontrivial_of_not_forall_isUnit hduoH hnuH
  exact ⟨hHnum, hH_ne_top, h1_not_H, hntH, hnuH, hredH,
    isCancelMul_multiplicative_addSubmonoid_nat H, hduoH,
    isStronglyArchimedean_multiplicative_of_isNumericalSemigroup hHnum,
    hntI, hntP, hntR, ⟨MulEquiv.refl _⟩⟩

end NumericalMonoids

end Papers.arxiv_2410_15622
