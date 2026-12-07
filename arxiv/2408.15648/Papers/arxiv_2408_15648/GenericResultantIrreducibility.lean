module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v3), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2408_15648.RationalMapModels
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Absolute Irreducibility and Partial Derivatives of the Generic Resultant

Formalizes the absolute irreducibility of the generic resultant polynomial
`𝔯(x₀, …, x_d, y₀, …, y_d) ∈ ℤ[x₀, …, y_d]` over `ℚ` (and its irreducibility over `ℤ`) for every
degree `d ≥ 1`, as well as nonvanishing and exact degree `2d - 1` of every partial derivative
`∂𝔯/∂x_i` and `∂𝔯/∂y_j` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.isAbsolutelyIrreducible_genericResultant`,
  `Papers.arxiv_2408_15648.irreducible_genericResultant_rat`,
  `Papers.arxiv_2408_15648.irreducible_genericResultant_int`: absolute irreducibility of the
  generic resultant polynomial over `ℚ` and irreducibility over `ℚ` and `ℤ` for `d ≥ 1`.
* `Papers.arxiv_2408_15648.degreeOf_genericResultant_eq`,
  `Papers.arxiv_2408_15648.pderiv_genericResultant_ne_zero`,
  `Papers.arxiv_2408_15648.totalDegree_pderiv_genericResultant`,
  `Papers.arxiv_2408_15648.degreeOf_pderiv_genericResultant_le`: individual variable degree `d`,
  nonvanishing of all partial derivatives, total degree `2d - 1`, and individual degree bound
  `d - 1`.

## Source correspondence

* `arXiv:2408.15648v3`, Section 4.2 (`v5_Submitted.tex:741`):
  individual variable degree `d` of `𝔯`.
* `arXiv:2408.15648v3`, Section 4.3 (`v5_Submitted.tex:832-841`): absolute
  irreducibility of `𝔯` and properties of its partial derivatives `𝔰 = ∂𝔯/∂z`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

/-! ### 1. UFD and degree-one irreducibility helpers -/

private lemma irreducible_of_totalDegree_eq_one {K σ : Type*} [Field K]
    {P : MvPolynomial σ K} (hdeg : P.totalDegree = 1) : Irreducible P := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hdeg
  refine ⟨fun hu ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have h0 := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hP0).mp hu
    omega
  · have ha0 : a ≠ 0 := by
      rintro rfl
      simp [hab] at hP0
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp [hab] at hP0
    have hsum : P.totalDegree = a.totalDegree + b.totalDegree := by
      rw [hab, MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0]
    rw [hdeg] at hsum
    rcases Nat.eq_zero_or_pos a.totalDegree with ha | ha
    · exact Or.inl ((MvPolynomial.isUnit_iff_totalDegree_eq_zero ha0).mpr ha)
    · have hb : b.totalDegree = 0 := by omega
      exact Or.inr ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hb0).mpr hb)

private lemma finset_prod_prime_dvd_of_pairwise_not_associated {α ι : Type*}
    [CommMonoidWithZero α] [IsCancelMulZero α] {S : Finset ι} {f : ι → α}
    (hprime : ∀ i ∈ S, Prime (f i))
    (hassoc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ Associated (f i) (f j))
    {x : α} (hdvd : ∀ i ∈ S, f i ∣ x) :
    (∏ i ∈ S, f i) ∣ x := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have ha_mem : a ∈ insert a S := Finset.mem_insert_self a S
    have hS_prime : ∀ i ∈ S, Prime (f i) := fun i hi ↦ hprime i (Finset.mem_insert_of_mem hi)
    have hS_assoc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ Associated (f i) (f j) := fun i hi j hj hij ↦
      hassoc i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hS_dvd : ∀ i ∈ S, f i ∣ x := fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi)
    obtain ⟨y, hy⟩ := ih hS_prime hS_assoc hS_dvd
    have hfa_dvd : f a ∣ (∏ i ∈ S, f i) * y := hy ▸ hdvd a ha_mem
    rcases (hprime a ha_mem).dvd_or_dvd hfa_dvd with hdvd_prod | hdvd_y
    · exfalso
      have hmem_dvd : ∀ T : Finset ι, (∀ i ∈ T, Prime (f i)) → f a ∣ (∏ i ∈ T, f i) →
          ∃ b ∈ T, f a ∣ f b := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          intro _ h1
          simp only [Finset.prod_empty] at h1
          exact absurd (isUnit_of_dvd_one h1) (hprime a ha_mem).not_isUnit
        | insert b T hb ihT =>
          intro hTp hprod
          rw [Finset.prod_insert hb] at hprod
          rcases (hprime a ha_mem).dvd_or_dvd hprod with h1 | h2
          · exact ⟨b, Finset.mem_insert_self b T, h1⟩
          · obtain ⟨c, hc, hfc⟩ := ihT (fun i hi ↦ hTp i (Finset.mem_insert_of_mem hi)) h2
            exact ⟨c, Finset.mem_insert_of_mem hc, hfc⟩
      obtain ⟨b, hbS, hfab⟩ := hmem_dvd S hS_prime hdvd_prod
      have hab_ne : a ≠ b := fun h ↦ ha (h ▸ hbS)
      have hb_irr : Irreducible (f b) := (hS_prime b hbS).irreducible
      have ha_irr : Irreducible (f a) := (hprime a ha_mem).irreducible
      exact hassoc a ha_mem b (Finset.mem_insert_of_mem hbS) hab_ne
        (ha_irr.associated_of_dvd hb_irr hfab)
    · obtain ⟨z, rfl⟩ := hdvd_y
      exact ⟨z, by rw [hy, ← mul_assoc, mul_comm (∏ i ∈ S, f i) (f a)]⟩

private lemma dvd_prime_pow_mul_prime_pow {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {p q : R} (hp : Prime p) (hq : Prime q)
    (hpq : ¬ Associated p q) :
    ∀ {n a b : ℕ} {h : R}, a + b ≤ n → h ∣ p ^ a * q ^ b →
      ∃ i j : ℕ, Associated h (p ^ i * q ^ j)
  | 0, a, b, h, hle, hdvd => by
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    simp only [pow_zero, mul_one] at hdvd
    exact ⟨0, 0, by simpa [associated_one_iff_isUnit] using isUnit_of_dvd_one hdvd⟩
  | n + 1, a, b, h, hle, hdvd => by
    by_cases hu : IsUnit h
    · exact ⟨0, 0, by simpa [associated_one_iff_isUnit] using hu⟩
    · have hh0 : h ≠ 0 := by
        rintro rfl
        rw [zero_dvd_iff] at hdvd
        exact mul_ne_zero (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero) hdvd
      obtain ⟨r, hr_irr, hr_dvd_h⟩ := WfDvdMonoid.exists_irreducible_factor hu hh0
      have hr_prime : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.mp hr_irr
      have hr_dvd_prod : r ∣ p ^ a * q ^ b := hr_dvd_h.trans hdvd
      obtain ⟨h', rfl⟩ := hr_dvd_h
      rcases hr_prime.dvd_or_dvd hr_dvd_prod with hr_pa | hr_qb
      · have hr_dvd_p : r ∣ p := hr_prime.dvd_of_dvd_pow hr_pa
        have hr_assoc_p : Associated r p := hr_irr.associated_of_dvd hp.irreducible hr_dvd_p
        have ha1 : 1 ≤ a := by
          by_contra ha0
          have ha_eq : a = 0 := by omega
          rw [ha_eq, pow_zero] at hr_pa
          exact hr_irr.not_isUnit (isUnit_of_dvd_one hr_pa)
        obtain ⟨u, hu_eq⟩ := hr_assoc_p
        have hr_eq : r = p * (u⁻¹ : Rˣ) := by
          rw [← hu_eq, mul_assoc, Units.mul_inv, mul_one]
        have hp_dvd : p * ((u⁻¹ : Rˣ) * h') ∣ p * (p ^ (a - 1) * q ^ b) := by
          have hpow : p ^ a = p * p ^ (a - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel ha1, pow_succ']
          rw [hr_eq, mul_assoc, hpow, mul_assoc] at hdvd
          exact hdvd
        have hh'_dvd : h' ∣ p ^ (a - 1) * q ^ b :=
          Units.mul_left_dvd.mp ((mul_dvd_mul_iff_left hp.ne_zero).mp hp_dvd)
        obtain ⟨i, j, hij⟩ := dvd_prime_pow_mul_prime_pow hp hq hpq (n := n) (by omega) hh'_dvd
        refine ⟨i + 1, j, ?_⟩
        have h1 : Associated (r * h') (p * h') := ⟨u, by rw [← hu_eq, mul_right_comm]⟩
        have h2 : Associated (p * h') (p * (p ^ i * q ^ j)) := Associated.mul_left p hij
        have h3 : p * (p ^ i * q ^ j) = p ^ (i + 1) * q ^ j := by rw [pow_succ', mul_assoc]
        exact h1.trans (h3 ▸ h2)
      · have hr_dvd_q : r ∣ q := hr_prime.dvd_of_dvd_pow hr_qb
        have hr_assoc_q : Associated r q := hr_irr.associated_of_dvd hq.irreducible hr_dvd_q
        have hb1 : 1 ≤ b := by
          by_contra hb0
          have hb_eq : b = 0 := by omega
          rw [hb_eq, pow_zero] at hr_qb
          exact hr_irr.not_isUnit (isUnit_of_dvd_one hr_qb)
        obtain ⟨u, hu_eq⟩ := hr_assoc_q
        have hr_eq : r = q * (u⁻¹ : Rˣ) := by
          rw [← hu_eq, mul_assoc, Units.mul_inv, mul_one]
        have hq_dvd : q * ((u⁻¹ : Rˣ) * h') ∣ q * (p ^ a * q ^ (b - 1)) := by
          have hpow : q ^ b = q * q ^ (b - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hb1, pow_succ']
          rw [hr_eq, mul_assoc, hpow] at hdvd
          convert hdvd using 1
          ring
        have hh'_dvd : h' ∣ p ^ a * q ^ (b - 1) :=
          Units.mul_left_dvd.mp ((mul_dvd_mul_iff_left hq.ne_zero).mp hq_dvd)
        obtain ⟨i, j, hij⟩ := dvd_prime_pow_mul_prime_pow hp hq hpq (n := n) (by omega) hh'_dvd
        refine ⟨i, j + 1, ?_⟩
        have h1 : Associated (r * h') (q * h') := ⟨u, by rw [← hu_eq, mul_right_comm]⟩
        have h2 : Associated (q * h') (q * (p ^ i * q ^ j)) := Associated.mul_left q hij
        have h3 : q * (p ^ i * q ^ j) = p ^ i * q ^ (j + 1) := by rw [pow_succ', mul_left_comm]
        exact h1.trans (h3 ▸ h2)

/-! ### 2. Vieta splitting homomorphism and absolute irreducibility of `genericResultant d` -/

private abbrev VietaVar (d : ℕ) : Type := Fin 2 ⊕ Fin d ⊕ Fin d

private noncomputable def vietaPolyA (d : ℕ) :
    Polynomial (MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)) :=
  Polynomial.C (MvPolynomial.X (Sum.inl 0)) *
    ∏ r : Fin d, (Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inl r))))

private noncomputable def vietaPolyB (d : ℕ) :
    Polynomial (MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)) :=
  Polynomial.C (MvPolynomial.X (Sum.inl 1)) *
    ∏ s : Fin d, (Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inr s))))

private lemma monic_prod_vietaA (d : ℕ) :
    (∏ r : Fin d,
      (Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inl r)) :
        MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

private lemma monic_prod_vietaB (d : ℕ) :
    (∏ s : Fin d,
      (Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inr s)) :
        MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

private lemma natDegree_prod_vietaA (d : ℕ) :
    (∏ r : Fin d,
      (Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inl r)) :
        MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)))).natDegree = d := by
  rw [Polynomial.natDegree_prod _ _ fun _ _ ↦ (Polynomial.monic_X_sub_C _).ne_zero]
  simp

private lemma natDegree_prod_vietaB (d : ℕ) :
    (∏ s : Fin d,
      (Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inr s)) :
        MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)))).natDegree = d := by
  rw [Polynomial.natDegree_prod _ _ fun _ _ ↦ (Polynomial.monic_X_sub_C _).ne_zero]
  simp

private lemma natDegree_vietaPolyA_le (d : ℕ) : (vietaPolyA d).natDegree ≤ d := by
  unfold vietaPolyA
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_prod_vietaA]

private lemma natDegree_vietaPolyB_le (d : ℕ) : (vietaPolyB d).natDegree ≤ d := by
  unfold vietaPolyB
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_prod_vietaB]

private noncomputable def vietaHom (d : ℕ) :
    MvPolynomial (Fin (2 * d + 2)) (AlgebraicClosure ℚ) →ₐ[AlgebraicClosure ℚ]
      MvPolynomial (VietaVar d) (AlgebraicClosure ℚ) :=
  MvPolynomial.aeval fun k : Fin (2 * d + 2) ↦
    if k.1 ≤ d then (vietaPolyA d).coeff k.1 else (vietaPolyB d).coeff (k.1 - (d + 1))

private lemma coeffPolyA_vietaHom (d : ℕ) :
    coeffPolyA d (fun k ↦ vietaHom d (MvPolynomial.X k)) = vietaPolyA d := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [coeff_coeffPolyA]
  split_ifs with hk
  · simp [vietaHom, hk]
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_vietaPolyA_le d).trans_lt (not_le.mp hk))).symm

private lemma coeffPolyB_vietaHom (d : ℕ) :
    coeffPolyB d (fun k ↦ vietaHom d (MvPolynomial.X k)) = vietaPolyB d := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
  rw [coeff_coeffPolyB]
  split_ifs with hk
  · have hnot : ¬ (d + 1 + k) ≤ d := by omega
    simp [vietaHom, hnot]
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_vietaPolyB_le d).trans_lt (not_le.mp hk))).symm

private lemma vietaHom_genericResultant (d : ℕ) :
    vietaHom d ((genericResultant d).map (algebraMap ℤ (AlgebraicClosure ℚ))) =
      MvPolynomial.X (Sum.inl 0) ^ d * MvPolynomial.X (Sum.inl 1) ^ d *
        ∏ r : Fin d, ∏ s : Fin d,
          (MvPolynomial.X (Sum.inr (Sum.inl r)) - MvPolynomial.X (Sum.inr (Sum.inr s))) := by
  have hmap : vietaHom d ((genericResultant d).map (algebraMap ℤ (AlgebraicClosure ℚ))) =
      MvPolynomial.aeval (fun k ↦ vietaHom d (MvPolynomial.X k)) (genericResultant d) := by
    rw [vietaHom, MvPolynomial.aeval_map_algebraMap]
    simp
  have haev : MvPolynomial.aeval (fun k ↦ vietaHom d (MvPolynomial.X k)) (genericResultant d) =
      Polynomial.resultant (coeffPolyA d (fun k ↦ vietaHom d (MvPolynomial.X k)))
        (coeffPolyB d (fun k ↦ vietaHom d (MvPolynomial.X k))) d d :=
    aeval_genericResultant d (fun k ↦ vietaHom d (MvPolynomial.X k))
  rw [hmap, haev, coeffPolyA_vietaHom, coeffPolyB_vietaHom,
    vietaPolyA, vietaPolyB, Polynomial.resultant_C_mul_left, Polynomial.resultant_C_mul_right]
  set Pu := ∏ r : Fin d,
    (Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inl r)) :
      MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)))
  set Pw := ∏ s : Fin d,
    (Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inr s)) :
      MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)))
  have hPu_deg : Pu.natDegree = d := natDegree_prod_vietaA d
  have hPw_deg : Pw.natDegree = d := natDegree_prod_vietaB d
  have hPu_lc : ∏ r : Fin d,
      (Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inl r)) :
        MvPolynomial (VietaVar d) (AlgebraicClosure ℚ))).leadingCoeff ≠ 0 := by
    simp [Polynomial.monic_X_sub_C]
  have hres : Pu.resultant Pw d d =
      ∏ r : Fin d, ∏ s : Fin d,
        (MvPolynomial.X (Sum.inr (Sum.inl r)) - MvPolynomial.X (Sum.inr (Sum.inr s))) := by
    have hres_aux : ∀ m : ℕ, m = Pu.natDegree → Pu.resultant Pw m d =
        ∏ r : Fin d, ∏ s : Fin d,
          (MvPolynomial.X (Sum.inr (Sum.inl r)) - MvPolynomial.X (Sum.inr (Sum.inr s))) := by
      rintro _ rfl
      rw [Polynomial.resultant_prod_left Finset.univ _ Pw d hPu_lc (hPw_deg.le)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      have hdeg1 : (Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inl r)) :
          MvPolynomial (VietaVar d) (AlgebraicClosure ℚ))).natDegree = 1 :=
        Polynomial.natDegree_X_sub_C _
      have hsub1 :
          (Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inl r)) :
            MvPolynomial (VietaVar d) (AlgebraicClosure ℚ))).resultant Pw 1 d =
            Pw.eval (MvPolynomial.X (Sum.inr (Sum.inl r))) :=
        Polynomial.resultant_X_sub_C_left Pw d _ hPw_deg.le
      rw [hdeg1, hsub1, Polynomial.eval_prod]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      simp
    exact hres_aux d hPu_deg.symm
  rw [hres]
  ring

private lemma vietaHom_injective (d : ℕ) : Function.Injective (vietaHom d) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro P hP0
  let xLead : Fin (2 * d + 2) := ⟨d, by omega⟩
  let yLead : Fin (2 * d + 2) := ⟨2 * d + 1, by omega⟩
  have hprod0 : (MvPolynomial.X xLead : MvPolynomial (Fin (2 * d + 2)) (AlgebraicClosure ℚ)) *
      MvPolynomial.X yLead * P = 0 := by
    rw [MvPolynomial.funext_iff]
    intro v
    simp only [map_mul, MvPolynomial.eval_X, map_zero]
    by_cases hx : v xLead = 0
    · simp [hx]
    by_cases hy : v yLead = 0
    · simp [hy]
    let A : Polynomial (AlgebraicClosure ℚ) := coeffPolyA d v
    let B : Polynomial (AlgebraicClosure ℚ) := coeffPolyB d v
    have hA_coeff_d : A.coeff d = v xLead := by simp [A, coeff_coeffPolyA, xLead]
    have hB_coeff_d : B.coeff d = v yLead := by
      have hidx : (⟨d + 1 + d, by omega⟩ : Fin (2 * d + 2)) = yLead :=
        Fin.ext (by dsimp [yLead]; omega)
      simp [B, coeff_coeffPolyB, hidx]
    have hA_deg : A.natDegree = d :=
      le_antisymm (natDegree_coeffPolyA_le d v)
        (Polynomial.le_natDegree_of_ne_zero (hA_coeff_d ▸ hx))
    have hB_deg : B.natDegree = d :=
      le_antisymm (natDegree_coeffPolyB_le d v)
        (Polynomial.le_natDegree_of_ne_zero (hB_coeff_d ▸ hy))
    have hA_lc : A.leadingCoeff = v xLead := by
      rw [Polynomial.leadingCoeff, hA_deg, hA_coeff_d]
    have hB_lc : B.leadingCoeff = v yLead := by
      rw [Polynomial.leadingCoeff, hB_deg, hB_coeff_d]
    have hA_splits : A.Splits := IsAlgClosed.splits A
    have hB_splits : B.Splits := IsAlgClosed.splits B
    have hA_card : A.roots.card = d := by
      rw [← hA_splits.natDegree_eq_card_roots, hA_deg]
    have hB_card : B.roots.card = d := by
      rw [← hB_splits.natDegree_eq_card_roots, hB_deg]
    have hA_len : A.roots.toList.length = d := by rw [Multiset.length_toList, hA_card]
    have hB_len : B.roots.toList.length = d := by rw [Multiset.length_toList, hB_card]
    let α : Fin d → AlgebraicClosure ℚ := fun r ↦ A.roots.toList[r.1]'(by omega)
    let β : Fin d → AlgebraicClosure ℚ := fun s ↦ B.roots.toList[s.1]'(by omega)
    have hA_prod : A = Polynomial.C (v xLead) *
        ∏ r : Fin d, (Polynomial.X - Polynomial.C (α r)) := by
      have hlist : A.roots.toList = List.ofFn α :=
        List.ext_getElem (by simp [hA_len]) fun i hi1 hi2 ↦ by simp [α]
      have hroots : A.roots = ↑(List.ofFn α) := by
        rw [← hlist, Multiset.coe_toList]
      calc A = Polynomial.C A.leadingCoeff *
            (A.roots.map (Polynomial.X - Polynomial.C ·)).prod := hA_splits.eq_prod_roots
        _ = Polynomial.C (v xLead) *
            ((List.ofFn α).map (Polynomial.X - Polynomial.C ·)).prod := by
            rw [hA_lc, hroots, Multiset.map_coe, Multiset.prod_coe]
        _ = Polynomial.C (v xLead) * ∏ r : Fin d, (Polynomial.X - Polynomial.C (α r)) := by
            congr 1
            rw [List.ofFn_eq_map, List.map_map]
            rfl
    have hB_prod : B = Polynomial.C (v yLead) *
        ∏ s : Fin d, (Polynomial.X - Polynomial.C (β s)) := by
      have hlist : B.roots.toList = List.ofFn β :=
        List.ext_getElem (by simp [hB_len]) fun i hi1 hi2 ↦ by simp [β]
      have hroots : B.roots = ↑(List.ofFn β) := by
        rw [← hlist, Multiset.coe_toList]
      calc B = Polynomial.C B.leadingCoeff *
            (B.roots.map (Polynomial.X - Polynomial.C ·)).prod := hB_splits.eq_prod_roots
        _ = Polynomial.C (v yLead) *
            ((List.ofFn β).map (Polynomial.X - Polynomial.C ·)).prod := by
            rw [hB_lc, hroots, Multiset.map_coe, Multiset.prod_coe]
        _ = Polynomial.C (v yLead) * ∏ s : Fin d, (Polynomial.X - Polynomial.C (β s)) := by
            congr 1
            rw [List.ofFn_eq_map, List.map_map]
            rfl
    let pt : VietaVar d → AlgebraicClosure ℚ
      | Sum.inl 0 => v xLead
      | Sum.inl 1 => v yLead
      | Sum.inr (Sum.inl r) => α r
      | Sum.inr (Sum.inr s) => β s
    have hmapA : (vietaPolyA d).map (MvPolynomial.eval pt) = A := by
      rw [hA_prod]
      unfold vietaPolyA
      simp only [Polynomial.map_mul, Polynomial.map_C, MvPolynomial.eval_X, pt,
        Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X]
    have hmapB : (vietaPolyB d).map (MvPolynomial.eval pt) = B := by
      rw [hB_prod]
      unfold vietaPolyB
      simp only [Polynomial.map_mul, Polynomial.map_C, MvPolynomial.eval_X, pt,
        Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X]
    have hv_eq : ∀ k : Fin (2 * d + 2),
        MvPolynomial.eval pt (vietaHom d (MvPolynomial.X k)) = v k := by
      intro k
      by_cases hk : k.1 ≤ d
      · simp only [vietaHom, MvPolynomial.aeval_X, hk, ↓reduceIte]
        rw [← Polynomial.coeff_map, hmapA, coeff_coeffPolyA]
        simp [hk]
      · simp only [vietaHom, MvPolynomial.aeval_X, hk, ↓reduceIte]
        rw [← Polynomial.coeff_map, hmapB, coeff_coeffPolyB]
        have hk' : k.1 - (d + 1) ≤ d := by omega
        have hidx : (⟨d + 1 + (k.1 - (d + 1)), by omega⟩ : Fin (2 * d + 2)) = k :=
          Fin.ext (by dsimp; omega)
        simp [hk', hidx]
    have hevalP : MvPolynomial.eval v P = MvPolynomial.eval pt (vietaHom d P) := by
      have hcomp : (MvPolynomial.eval pt).comp (vietaHom d).toRingHom =
          (MvPolynomial.eval v : MvPolynomial (Fin (2 * d + 2)) (AlgebraicClosure ℚ) →+*
            AlgebraicClosure ℚ) := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp
        · intro k
          simpa using hv_eq k
      exact (RingHom.congr_fun hcomp P).symm
    rw [hevalP, hP0, map_zero, mul_zero]
  have hx0 : (MvPolynomial.X xLead : MvPolynomial (Fin (2 * d + 2)) (AlgebraicClosure ℚ)) ≠ 0 :=
    MvPolynomial.X_ne_zero xLead
  have hy0 : (MvPolynomial.X yLead : MvPolynomial (Fin (2 * d + 2)) (AlgebraicClosure ℚ)) ≠ 0 :=
    MvPolynomial.X_ne_zero yLead
  exact (mul_eq_zero.mp hprod0).resolve_left (mul_ne_zero hx0 hy0)

private def permVietaU {d : ℕ} (σ : Equiv.Perm (Fin d)) : VietaVar d ≃ VietaVar d where
  toFun
    | Sum.inl i => Sum.inl i
    | Sum.inr (Sum.inl r) => Sum.inr (Sum.inl (σ r))
    | Sum.inr (Sum.inr s) => Sum.inr (Sum.inr s)
  invFun
    | Sum.inl i => Sum.inl i
    | Sum.inr (Sum.inl r) => Sum.inr (Sum.inl (σ.symm r))
    | Sum.inr (Sum.inr s) => Sum.inr (Sum.inr s)
  left_inv x := by rcases x with i | (r | s) <;> simp
  right_inv x := by rcases x with i | (r | s) <;> simp

private def permVietaW {d : ℕ} (ρ : Equiv.Perm (Fin d)) : VietaVar d ≃ VietaVar d where
  toFun
    | Sum.inl i => Sum.inl i
    | Sum.inr (Sum.inl r) => Sum.inr (Sum.inl r)
    | Sum.inr (Sum.inr s) => Sum.inr (Sum.inr (ρ s))
  invFun
    | Sum.inl i => Sum.inl i
    | Sum.inr (Sum.inl r) => Sum.inr (Sum.inl r)
    | Sum.inr (Sum.inr s) => Sum.inr (Sum.inr (ρ.symm s))
  left_inv x := by rcases x with i | (r | s) <;> simp
  right_inv x := by rcases x with i | (r | s) <;> simp

private lemma rename_permVietaU_vietaHom {d : ℕ} (σ : Equiv.Perm (Fin d))
    (P : MvPolynomial (Fin (2 * d + 2)) (AlgebraicClosure ℚ)) :
    MvPolynomial.rename (permVietaU σ) (vietaHom d P) = vietaHom d P := by
  have hA : (vietaPolyA d).map (MvPolynomial.rename (permVietaU σ)).toRingHom = vietaPolyA d := by
    unfold vietaPolyA
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
      permVietaU, Equiv.coe_fn_mk]
    congr 1
    exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  have hB : (vietaPolyB d).map (MvPolynomial.rename (permVietaU σ)).toRingHom = vietaPolyB d := by
    unfold vietaPolyB
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
      permVietaU, Equiv.coe_fn_mk]
  have hcomp : (MvPolynomial.rename (permVietaU σ)).comp (vietaHom d) = vietaHom d := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, vietaHom, MvPolynomial.aeval_X]
    split_ifs with hk
    · change ((MvPolynomial.rename (permVietaU σ)).toRingHom) ((vietaPolyA d).coeff k.1) = _
      rw [← Polynomial.coeff_map, hA]
    · change ((MvPolynomial.rename (permVietaU σ)).toRingHom)
        ((vietaPolyB d).coeff (k.1 - (d + 1))) = _
      rw [← Polynomial.coeff_map, hB]
  exact AlgHom.congr_fun hcomp P

private lemma rename_permVietaW_vietaHom {d : ℕ} (ρ : Equiv.Perm (Fin d))
    (P : MvPolynomial (Fin (2 * d + 2)) (AlgebraicClosure ℚ)) :
    MvPolynomial.rename (permVietaW ρ) (vietaHom d P) = vietaHom d P := by
  have hA : (vietaPolyA d).map (MvPolynomial.rename (permVietaW ρ)).toRingHom = vietaPolyA d := by
    unfold vietaPolyA
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
      permVietaW, Equiv.coe_fn_mk]
  have hB : (vietaPolyB d).map (MvPolynomial.rename (permVietaW ρ)).toRingHom = vietaPolyB d := by
    unfold vietaPolyB
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub,
      Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X,
      permVietaW, Equiv.coe_fn_mk]
    congr 1
    exact Fintype.prod_equiv ρ _ _ fun _ ↦ rfl
  have hcomp : (MvPolynomial.rename (permVietaW ρ)).comp (vietaHom d) = vietaHom d := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, vietaHom, MvPolynomial.aeval_X]
    split_ifs with hk
    · change ((MvPolynomial.rename (permVietaW ρ)).toRingHom) ((vietaPolyA d).coeff k.1) = _
      rw [← Polynomial.coeff_map, hA]
    · change ((MvPolynomial.rename (permVietaW ρ)).toRingHom)
        ((vietaPolyB d).coeff (k.1 - (d + 1))) = _
      rw [← Polynomial.coeff_map, hB]
  exact AlgHom.congr_fun hcomp P

private lemma totalDegree_vietaDiff (d : ℕ) (r s : Fin d) :
    ((MvPolynomial.X (Sum.inr (Sum.inl r)) - MvPolynomial.X (Sum.inr (Sum.inr s)) :
      MvPolynomial (VietaVar d) (AlgebraicClosure ℚ))).totalDegree = 1 := by
  let L : MvPolynomial (VietaVar d) (AlgebraicClosure ℚ) :=
    MvPolynomial.X (Sum.inr (Sum.inl r)) - MvPolynomial.X (Sum.inr (Sum.inr s))
  have hhom : L.IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X _ _).sub (MvPolynomial.isHomogeneous_X _ _)
  refine hhom.totalDegree ?_
  intro h0
  have hne : (Finsupp.single (Sum.inr (Sum.inr s)) 1 : VietaVar d →₀ ℕ) ≠
      Finsupp.single (Sum.inr (Sum.inl r)) 1 := by
    intro heq
    have := congrArg (fun m : VietaVar d →₀ ℕ ↦ m (Sum.inr (Sum.inl r))) heq
    simp at this
  have hc := congrArg (fun p : MvPolynomial (VietaVar d) (AlgebraicClosure ℚ) ↦
    p.coeff (Finsupp.single (Sum.inr (Sum.inl r)) 1)) h0
  simp [L, MvPolynomial.coeff_X, hne] at hc

private lemma eq_C_coeff_zero_of_units {K σ : Type*} [Field K] (u : (MvPolynomial σ K)ˣ) :
    (u : MvPolynomial σ K) = MvPolynomial.C ((u : MvPolynomial σ K).coeff 0) ∧
      (u : MvPolynomial σ K).coeff 0 ≠ 0 := by
  have huC : (u : MvPolynomial σ K) = MvPolynomial.C ((u : MvPolynomial σ K).coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.isUnit_iff_totalDegree_eq_zero u.ne_zero).mp u.isUnit)
  exact ⟨huC, fun hc ↦ u.ne_zero (by rw [huC, hc, map_zero])⟩

private lemma not_associated_vietaDiff {d : ℕ} {p₁ p₂ : Fin d × Fin d} (hne : p₁ ≠ p₂) :
    ¬ Associated
      (MvPolynomial.X (Sum.inr (Sum.inl p₁.1)) - MvPolynomial.X (Sum.inr (Sum.inr p₁.2)) :
        MvPolynomial (VietaVar d) (AlgebraicClosure ℚ))
      (MvPolynomial.X (Sum.inr (Sum.inl p₂.1)) - MvPolynomial.X (Sum.inr (Sum.inr p₂.2)) :
        MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)) := by
  rintro ⟨u, hu⟩
  obtain ⟨huC, hc0⟩ := eq_C_coeff_zero_of_units u
  set c := (u : MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)).coeff 0
  have hu_eq : ((MvPolynomial.X (Sum.inr (Sum.inl p₁.1)) -
      MvPolynomial.X (Sum.inr (Sum.inr p₁.2)) :
        MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)) * MvPolynomial.C c) =
      MvPolynomial.X (Sum.inr (Sum.inl p₂.1)) - MvPolynomial.X (Sum.inr (Sum.inr p₂.2)) := by
    simpa [huC] using hu
  have hcoeff_r : p₁.1 = p₂.1 ∧ c = 1 := by
    have hne_rs : (Finsupp.single (Sum.inr (Sum.inr p₁.2)) 1 : VietaVar d →₀ ℕ) ≠
        Finsupp.single (Sum.inr (Sum.inl p₁.1)) 1 := by
      intro heq
      have := congrArg (fun m : VietaVar d →₀ ℕ ↦ m (Sum.inr (Sum.inl p₁.1))) heq
      simp at this
    have hne_rs2 : (Finsupp.single (Sum.inr (Sum.inr p₂.2)) 1 : VietaVar d →₀ ℕ) ≠
        Finsupp.single (Sum.inr (Sum.inl p₁.1)) 1 := by
      intro heq
      have := congrArg (fun m : VietaVar d →₀ ℕ ↦ m (Sum.inr (Sum.inl p₁.1))) heq
      simp at this
    have h := congrArg (fun q : MvPolynomial (VietaVar d) (AlgebraicClosure ℚ) ↦
      q.coeff (Finsupp.single (Sum.inr (Sum.inl p₁.1)) 1)) hu_eq
    simp only [mul_comm _ (MvPolynomial.C c), MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_X, hne_rs, hne_rs2, ↓reduceIte, sub_zero, mul_one] at h
    by_cases hr : p₁.1 = p₂.1
    · simp only [hr, ↓reduceIte] at h
      exact ⟨hr, h⟩
    · have hne' : (Finsupp.single (Sum.inr (Sum.inl p₂.1)) 1 : VietaVar d →₀ ℕ) ≠
          Finsupp.single (Sum.inr (Sum.inl p₁.1)) 1 := by
        intro heq
        have := congrArg (fun m : VietaVar d →₀ ℕ ↦ m (Sum.inr (Sum.inl p₁.1))) heq
        simp [hr] at this
      simp only [hne', ↓reduceIte] at h
      exact absurd h hc0
  have hcoeff_s : p₁.2 = p₂.2 := by
    have hne_sr : (Finsupp.single (Sum.inr (Sum.inl p₁.1)) 1 : VietaVar d →₀ ℕ) ≠
        Finsupp.single (Sum.inr (Sum.inr p₁.2)) 1 := by
      intro heq
      have := congrArg (fun m : VietaVar d →₀ ℕ ↦ m (Sum.inr (Sum.inr p₁.2))) heq
      simp at this
    have hne_sr2 : (Finsupp.single (Sum.inr (Sum.inl p₂.1)) 1 : VietaVar d →₀ ℕ) ≠
        Finsupp.single (Sum.inr (Sum.inr p₁.2)) 1 := by
      intro heq
      have := congrArg (fun m : VietaVar d →₀ ℕ ↦ m (Sum.inr (Sum.inr p₁.2))) heq
      simp at this
    have h := congrArg (fun q : MvPolynomial (VietaVar d) (AlgebraicClosure ℚ) ↦
      q.coeff (Finsupp.single (Sum.inr (Sum.inr p₁.2)) 1)) hu_eq
    simp only [hcoeff_r.2, map_one, mul_one, MvPolynomial.coeff_sub, MvPolynomial.coeff_X,
      hne_sr, hne_sr2, ↓reduceIte, zero_sub] at h
    by_cases hs : p₁.2 = p₂.2
    · exact hs
    · have hne' : (Finsupp.single (Sum.inr (Sum.inr p₂.2)) 1 : VietaVar d →₀ ℕ) ≠
          Finsupp.single (Sum.inr (Sum.inr p₁.2)) 1 := by
        intro heq
        have := congrArg (fun m : VietaVar d →₀ ℕ ↦ m (Sum.inr (Sum.inr p₁.2))) heq
        simp [hs] at this
      simp only [hne', ↓reduceIte] at h
      norm_num at h
  exact hne (Prod.ext hcoeff_r.1 hcoeff_s)

private lemma not_associated_X_inl_zero_one (d : ℕ) :
    ¬ Associated
      (MvPolynomial.X (Sum.inl 0) : MvPolynomial (VietaVar d) (AlgebraicClosure ℚ))
      (MvPolynomial.X (Sum.inl 1) : MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)) := by
  rintro ⟨u, hu⟩
  obtain ⟨huC, hc0⟩ := eq_C_coeff_zero_of_units u
  set c := (u : MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)).coeff 0
  have hu_eq : (MvPolynomial.X (Sum.inl 0) : MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)) *
      MvPolynomial.C c = MvPolynomial.X (Sum.inl 1) := by
    simpa [huC] using hu
  have hne01 : (Finsupp.single (Sum.inl 1) 1 : VietaVar d →₀ ℕ) ≠
      Finsupp.single (Sum.inl 0) 1 := by
    intro heq
    have := congrArg (fun m : VietaVar d →₀ ℕ ↦ m (Sum.inl 0)) heq
    simp at this
  have h := congrArg (fun q : MvPolynomial (VietaVar d) (AlgebraicClosure ℚ) ↦
    q.coeff (Finsupp.single (Sum.inl 0) 1)) hu_eq
  simp only [mul_comm _ (MvPolynomial.C c), MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
    hne01, ↓reduceIte, mul_one] at h
  exact hc0 h

private lemma isUnit_of_vieta_factor {d : ℕ} (hd : 1 ≤ d)
    {g h : MvPolynomial (Fin (2 * d + 2)) (AlgebraicClosure ℚ)}
    (hgh : (genericResultant d).map (algebraMap ℤ (AlgebraicClosure ℚ)) = g * h)
    (hdvd_init : (MvPolynomial.X (Sum.inr (Sum.inl ⟨0, hd⟩)) -
        MvPolynomial.X (Sum.inr (Sum.inr ⟨0, hd⟩)) :
      MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)) ∣ vietaHom d g) :
    IsUnit h := by
  let L : Fin d × Fin d → MvPolynomial (VietaVar d) (AlgebraicClosure ℚ) :=
    fun p ↦ MvPolynomial.X (Sum.inr (Sum.inl p.1)) - MvPolynomial.X (Sum.inr (Sum.inr p.2))
  have hL_prime : ∀ p ∈ (Finset.univ : Finset (Fin d × Fin d)), Prime (L p) := fun p _ ↦
    UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (irreducible_of_totalDegree_eq_one (totalDegree_vietaDiff d p.1 p.2))
  have hL_dvd_all : ∀ p ∈ (Finset.univ : Finset (Fin d × Fin d)), L p ∣ vietaHom d g := by
    rintro ⟨r, s⟩ _
    let r₀ : Fin d := ⟨0, hd⟩
    let s₀ : Fin d := ⟨0, hd⟩
    have h1 : MvPolynomial.rename (permVietaU (Equiv.swap r₀ r)) (L (r₀, s₀)) ∣
        MvPolynomial.rename (permVietaU (Equiv.swap r₀ r)) (vietaHom d g) :=
      map_dvd (MvPolynomial.rename (permVietaU (Equiv.swap r₀ r))) hdvd_init
    rw [rename_permVietaU_vietaHom] at h1
    have hL1 : MvPolynomial.rename (permVietaU (Equiv.swap r₀ r)) (L (r₀, s₀)) = L (r, s₀) := by
      simp [L, permVietaU]
    rw [hL1] at h1
    have h2 : MvPolynomial.rename (permVietaW (Equiv.swap s₀ s)) (L (r, s₀)) ∣
        MvPolynomial.rename (permVietaW (Equiv.swap s₀ s)) (vietaHom d g) :=
      map_dvd (MvPolynomial.rename (permVietaW (Equiv.swap s₀ s))) h1
    rw [rename_permVietaW_vietaHom] at h2
    have hL2 : MvPolynomial.rename (permVietaW (Equiv.swap s₀ s)) (L (r, s₀)) = L (r, s) := by
      simp [L, permVietaW]
    rwa [hL2] at h2
  have hprod_dvd : (∏ p : Fin d × Fin d, L p) ∣ vietaHom d g :=
    finset_prod_prime_dvd_of_pairwise_not_associated hL_prime
      (fun _ _ _ _ hne ↦ not_associated_vietaDiff hne) hL_dvd_all
  have hprod_eq : (∏ p : Fin d × Fin d, L p) =
      ∏ r : Fin d, ∏ s : Fin d,
        (MvPolynomial.X (Sum.inr (Sum.inl r)) - MvPolynomial.X (Sum.inr (Sum.inr s))) :=
    Fintype.prod_prod_type L
  obtain ⟨q, hq⟩ := hprod_dvd
  rw [hprod_eq] at hq
  have hvieta := congrArg (vietaHom d) hgh
  rw [vietaHom_genericResultant, map_mul, hq] at hvieta
  set P_all := ∏ r : Fin d, ∏ s : Fin d,
    (MvPolynomial.X (Sum.inr (Sum.inl r)) - MvPolynomial.X (Sum.inr (Sum.inr s)) :
      MvPolynomial (VietaVar d) (AlgebraicClosure ℚ))
  have hP_ne : P_all ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ Finset.prod_ne_zero_iff.mpr fun s _ ↦ ?_
    exact (irreducible_of_totalDegree_eq_one (totalDegree_vietaDiff d r s)).ne_zero
  have hcancel : MvPolynomial.X (Sum.inl 0) ^ d * MvPolynomial.X (Sum.inl 1) ^ d =
      q * vietaHom d h := by
    refine mul_left_cancel₀ hP_ne ?_
    calc P_all * (MvPolynomial.X (Sum.inl 0) ^ d * MvPolynomial.X (Sum.inl 1) ^ d)
        = MvPolynomial.X (Sum.inl 0) ^ d * MvPolynomial.X (Sum.inl 1) ^ d * P_all := by ring
      _ = P_all * q * vietaHom d h := hvieta
      _ = P_all * (q * vietaHom d h) := by ring
  have hp0 : Prime (MvPolynomial.X (Sum.inl 0) :
      MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (irreducible_of_totalDegree_eq_one (MvPolynomial.totalDegree_X _))
  have hp1 : Prime (MvPolynomial.X (Sum.inl 1) :
      MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (irreducible_of_totalDegree_eq_one (MvPolynomial.totalDegree_X _))
  have hh_dvd : vietaHom d h ∣
      MvPolynomial.X (Sum.inl 0) ^ d * MvPolynomial.X (Sum.inl 1) ^ d :=
    ⟨q, by rw [hcancel, mul_comm]⟩
  obtain ⟨i, j, u, hu⟩ := dvd_prime_pow_mul_prime_pow hp0 hp1
    (not_associated_X_inl_zero_one d) (le_refl (d + d)) hh_dvd
  obtain ⟨huC, hc0⟩ := eq_C_coeff_zero_of_units u
  set c := (u : MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)).coeff 0
  let xLead : Fin (2 * d + 2) := ⟨d, by omega⟩
  let yLead : Fin (2 * d + 2) := ⟨2 * d + 1, by omega⟩
  have hxLead_img : vietaHom d (MvPolynomial.X xLead) = MvPolynomial.X (Sum.inl 0) := by
    simp only [vietaHom, MvPolynomial.aeval_X, xLead, le_refl, ↓reduceIte, vietaPolyA,
      Polynomial.coeff_C_mul]
    have hcoeff : (∏ r : Fin d, (Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inl r)) :
        MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)))).coeff d = 1 := by
      convert (monic_prod_vietaA d).coeff_natDegree
      exact (natDegree_prod_vietaA d).symm
    rw [hcoeff, mul_one]
  have hyLead_img : vietaHom d (MvPolynomial.X yLead) = MvPolynomial.X (Sum.inl 1) := by
    have hnot : ¬ (2 * d + 1) ≤ d := by omega
    have hsub : 2 * d + 1 - (d + 1) = d := by omega
    simp only [vietaHom, MvPolynomial.aeval_X, yLead, hnot, ↓reduceIte, hsub, vietaPolyB,
      Polynomial.coeff_C_mul]
    have hcoeff : (∏ s : Fin d, (Polynomial.X - Polynomial.C (MvPolynomial.X (Sum.inr (Sum.inr s)) :
        MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)))).coeff d = 1 := by
      convert (monic_prod_vietaB d).coeff_natDegree
      exact (natDegree_prod_vietaB d).symm
    rw [hcoeff, mul_one]
  have hu_inv : ((u⁻¹ : (MvPolynomial (VietaVar d) (AlgebraicClosure ℚ))ˣ) :
      MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)) = MvPolynomial.C c⁻¹ := by
    apply mul_left_cancel₀ u.ne_zero
    rw [Units.mul_inv, huC, ← map_mul, mul_inv_cancel₀ hc0, map_one]
  have hh_eq : h = MvPolynomial.C c⁻¹ * MvPolynomial.X xLead ^ i * MvPolynomial.X yLead ^ j := by
    apply vietaHom_injective d
    rw [map_mul, map_mul, MvPolynomial.algHom_C, ← MvPolynomial.C_eq_algebraMap, map_pow, map_pow,
      hxLead_img, hyLead_img, ← hu_inv]
    calc vietaHom d h
        = (vietaHom d h * (u : MvPolynomial (VietaVar d) (AlgebraicClosure ℚ))) *
            ((u⁻¹ : (MvPolynomial (VietaVar d) (AlgebraicClosure ℚ))ˣ) :
              MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)) := by
          rw [mul_assoc, Units.mul_inv, mul_one]
      _ = (MvPolynomial.X (Sum.inl 0) ^ i * MvPolynomial.X (Sum.inl 1) ^ j) *
            ((u⁻¹ : (MvPolynomial (VietaVar d) (AlgebraicClosure ℚ))ˣ) :
              MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)) := by
          rw [hu]
      _ = ((u⁻¹ : (MvPolynomial (VietaVar d) (AlgebraicClosure ℚ))ˣ) :
              MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)) *
            MvPolynomial.X (Sum.inl 0) ^ i * MvPolynomial.X (Sum.inl 1) ^ j := by
          ring
  have hj0 : j = 0 := by
    by_contra hj_ne
    let v₁ : Fin (2 * d + 2) → AlgebraicClosure ℚ := fun k ↦
      if k.1 = d ∨ k.1 = d + 1 then 1 else 0
    have hev1 : MvPolynomial.eval v₁
        ((genericResultant d).map (algebraMap ℤ (AlgebraicClosure ℚ))) = 1 := by
      have h1 := congrArg (algebraMap ℤ (AlgebraicClosure ℚ)) (eval_genericResultant_Xd_one d)
      rw [map_one] at h1
      convert h1 using 1
      rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq, MvPolynomial.eval_eq, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [v₁, map_mul, map_prod]
    have hv₁_y : v₁ yLead = 0 := by simp [v₁, yLead]; omega
    have hev_gh := congrArg (MvPolynomial.eval v₁) hgh
    rw [hev1, hh_eq, map_mul, map_mul, map_pow, MvPolynomial.eval_X, hv₁_y,
      zero_pow hj_ne, mul_zero, mul_zero] at hev_gh
    exact one_ne_zero hev_gh
  have hi0 : i = 0 := by
    by_contra hi_ne
    let v₂ : Fin (2 * d + 2) → AlgebraicClosure ℚ := fun k ↦
      if k.1 = 0 ∨ k.1 = 2 * d + 1 then 1 else 0
    have hev2 : MvPolynomial.eval v₂
        ((genericResultant d).map (algebraMap ℤ (AlgebraicClosure ℚ))) = (-1) ^ (d * d) := by
      have haev2 : MvPolynomial.aeval v₂ (genericResultant d) =
          Polynomial.resultant (coeffPolyA d v₂) (coeffPolyB d v₂) d d :=
        aeval_genericResultant d v₂
      have hres2 : MvPolynomial.aeval v₂ (genericResultant d) = (-1) ^ (d * d) := by
        rw [haev2]
        have hA2 : coeffPolyA d v₂ = Polynomial.C 1 := by
          refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
          rw [coeff_coeffPolyA, Polynomial.coeff_C]
          by_cases hn : n ≤ d
          · simp only [hn, ↓reduceDIte, v₂]
            split_ifs <;> first | omega | simp
          · rw [dite_eq_right (fun h ↦ absurd h hn)]
            split_ifs <;> first | omega | simp
        have hB2 : coeffPolyB d v₂ = Polynomial.X ^ d := by
          refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
          rw [coeff_coeffPolyB, Polynomial.coeff_X_pow]
          by_cases hn : n ≤ d
          · simp only [hn, ↓reduceDIte, v₂]
            split_ifs <;> first | omega | simp
          · rw [dite_eq_right (fun h ↦ absurd h hn)]
            split_ifs <;> first | omega | simp
        rw [hA2, hB2, Polynomial.resultant_C_left, Polynomial.coeff_X_pow_self]
        simp
      simpa [MvPolynomial.aeval_def, MvPolynomial.eval_map] using hres2
    have hv₂_x : v₂ xLead = 0 := by simp [v₂, xLead]; omega
    have hev_gh := congrArg (MvPolynomial.eval v₂) hgh
    rw [hev2, hh_eq, hj0, pow_zero, mul_one, map_mul, map_mul, map_pow, MvPolynomial.eval_X,
      hv₂_x, zero_pow hi_ne, mul_zero, mul_zero] at hev_gh
    exact pow_ne_zero (d * d) (neg_ne_zero.mpr one_ne_zero) hev_gh
  rw [hh_eq, hi0, hj0, pow_zero, pow_zero, mul_one, mul_one]
  exact (IsUnit.mk0 c⁻¹ (inv_ne_zero hc0)).map MvPolynomial.C

/-- The generic Sylvester resultant polynomial over `ℚ` is absolutely irreducible for every
degree `d ≥ 1` (`v5_Submitted.tex:832-834`). -/
theorem isAbsolutelyIrreducible_genericResultant {d : ℕ} (hd : 1 ≤ d) :
    ((genericResultant d).map (Int.castRingHom ℚ)).IsAbsolutelyIrreducible := by
  rw [MvPolynomial.isAbsolutelyIrreducible_iff]
  have hcomp_hom :
      (algebraMap ℚ (AlgebraicClosure ℚ)).comp (Int.castRingHom ℚ) =
        algebraMap ℤ (AlgebraicClosure ℚ) :=
    Subsingleton.elim _ _
  have hR_eq :
      ((genericResultant d).map (Int.castRingHom ℚ)).map (algebraMap ℚ (AlgebraicClosure ℚ)) =
        (genericResultant d).map (algebraMap ℤ (AlgebraicClosure ℚ)) := by
    rw [MvPolynomial.map_map, hcomp_hom]
  rw [hR_eq]
  have hR_ne :
      (genericResultant d).map (algebraMap ℤ (AlgebraicClosure ℚ)) ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun k : Fin (2 * d + 2) ↦
      if k.1 = d ∨ k.1 = d + 1 then (1 : AlgebraicClosure ℚ) else 0)) h0
    rw [map_zero] at h1
    have h2 := congrArg (algebraMap ℤ (AlgebraicClosure ℚ)) (eval_genericResultant_Xd_one d)
    rw [map_one] at h2
    have h12 : MvPolynomial.eval (fun k : Fin (2 * d + 2) ↦
        if k.1 = d ∨ k.1 = d + 1 then (1 : AlgebraicClosure ℚ) else 0)
        ((genericResultant d).map (algebraMap ℤ (AlgebraicClosure ℚ))) =
        algebraMap ℤ (AlgebraicClosure ℚ) (MvPolynomial.eval (fun k : Fin (2 * d + 2) ↦
          if k.1 = d ∨ k.1 = d + 1 then (1 : ℤ) else 0) (genericResultant d)) := by
      rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq, MvPolynomial.eval_eq, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [map_mul, map_prod]
    rw [h12, h2] at h1
    exact one_ne_zero h1
  refine ⟨fun hu ↦ ?_, fun g h hgh ↦ ?_⟩
  · have hdeg0 := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hR_ne).mp hu
    have hvieta :
        (vietaHom d ((genericResultant d).map (algebraMap ℤ (AlgebraicClosure ℚ)))).totalDegree =
          0 := by
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0, MvPolynomial.algHom_C,
        ← MvPolynomial.C_eq_algebraMap, MvPolynomial.totalDegree_C]
    have hdeg_vieta :
        (vietaHom d ((genericResultant d).map (algebraMap ℤ (AlgebraicClosure ℚ)))).totalDegree =
          2 * d + d * d := by
      rw [vietaHom_genericResultant]
      have hp0 : (MvPolynomial.X (Sum.inl 0) :
          MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)) ^ d ≠ 0 :=
        pow_ne_zero d (MvPolynomial.X_ne_zero _)
      have hp1 : (MvPolynomial.X (Sum.inl 1) :
          MvPolynomial (VietaVar d) (AlgebraicClosure ℚ)) ^ d ≠ 0 :=
        pow_ne_zero d (MvPolynomial.X_ne_zero _)
      have hp_diff : (∏ r : Fin d, ∏ s : Fin d,
          (MvPolynomial.X (Sum.inr (Sum.inl r)) - MvPolynomial.X (Sum.inr (Sum.inr s)) :
            MvPolynomial (VietaVar d) (AlgebraicClosure ℚ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ ↦ Finset.prod_ne_zero_iff.mpr fun s _ ↦
          (irreducible_of_totalDegree_eq_one (totalDegree_vietaDiff d r s)).ne_zero
      rw [MvPolynomial.totalDegree_mul_of_isDomain (mul_ne_zero hp0 hp1) hp_diff,
        MvPolynomial.totalDegree_mul_of_isDomain hp0 hp1,
        MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow]
      have hprod_deg : (∏ r : Fin d, ∏ s : Fin d,
          (MvPolynomial.X (Sum.inr (Sum.inl r)) - MvPolynomial.X (Sum.inr (Sum.inr s)) :
            MvPolynomial (VietaVar d) (AlgebraicClosure ℚ))).totalDegree = d * d := by
        have hhom_prod : (∏ r : Fin d, ∏ s : Fin d,
            (MvPolynomial.X (Sum.inr (Sum.inl r)) - MvPolynomial.X (Sum.inr (Sum.inr s)) :
              MvPolynomial (VietaVar d) (AlgebraicClosure ℚ))).IsHomogeneous (d * d) := by
          have : d * d = ∑ _r : Fin d, ∑ _s : Fin d, 1 := by simp
          rw [this]
          refine MvPolynomial.IsHomogeneous.prod _ _ (fun _ ↦ ∑ _s : Fin d, 1) fun r _ ↦
            MvPolynomial.IsHomogeneous.prod _ _ (fun _ ↦ 1) fun s _ ↦ ?_
          exact (MvPolynomial.isHomogeneous_X _ _).sub (MvPolynomial.isHomogeneous_X _ _)
        exact hhom_prod.totalDegree hp_diff
      rw [hprod_deg]
      omega
    omega
  · let r₀ : Fin d := ⟨0, hd⟩
    let L₀ : MvPolynomial (VietaVar d) (AlgebraicClosure ℚ) :=
      MvPolynomial.X (Sum.inr (Sum.inl r₀)) - MvPolynomial.X (Sum.inr (Sum.inr r₀))
    have hL₀_prime : Prime L₀ :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (irreducible_of_totalDegree_eq_one (totalDegree_vietaDiff d r₀ r₀))
    have hL₀_dvd_prod : L₀ ∣ vietaHom d g * vietaHom d h := by
      rw [← map_mul, ← hgh, vietaHom_genericResultant]
      refine dvd_mul_of_dvd_right ?_ _
      let inner : Fin d → MvPolynomial (VietaVar d) (AlgebraicClosure ℚ) := fun r ↦
        ∏ s : Fin d, (MvPolynomial.X (Sum.inr (Sum.inl r)) - MvPolynomial.X (Sum.inr (Sum.inr s)))
      have h1 : L₀ ∣ inner r₀ :=
        Finset.dvd_prod_of_mem
          (fun s : Fin d ↦
            (MvPolynomial.X (Sum.inr (Sum.inl r₀)) - MvPolynomial.X (Sum.inr (Sum.inr s))))
          (Finset.mem_univ r₀)
      have h2 : inner r₀ ∣ ∏ r : Fin d, inner r :=
        Finset.dvd_prod_of_mem inner (Finset.mem_univ r₀)
      exact h1.trans h2
    rcases hL₀_prime.dvd_or_dvd hL₀_dvd_prod with hg_dvd | hh_dvd
    · exact Or.inr (isUnit_of_vieta_factor hd hgh hg_dvd)
    · exact Or.inl (isUnit_of_vieta_factor hd (hgh.trans (mul_comm g h)) hh_dvd)

/-- The generic Sylvester resultant polynomial is irreducible over `ℚ` for every `d ≥ 1`. -/
theorem irreducible_genericResultant_rat {d : ℕ} (hd : 1 ≤ d) :
    Irreducible ((genericResultant d).map (Int.castRingHom ℚ)) :=
  (isAbsolutelyIrreducible_genericResultant hd).irreducible

/-- The generic Sylvester resultant polynomial is irreducible in `ℤ[x_0, ..., y_d]` for `d ≥ 1`. -/
theorem irreducible_genericResultant_int {d : ℕ} (hd : 1 ≤ d) :
    Irreducible (genericResultant d) := by
  have hirrQ := irreducible_genericResultant_rat hd
  refine ⟨fun hu ↦ hirrQ.not_isUnit (hu.map (MvPolynomial.map (Int.castRingHom ℚ))), ?_⟩
  intro a b hab
  have habQ : (genericResultant d).map (Int.castRingHom ℚ) =
      a.map (Int.castRingHom ℚ) * b.map (Int.castRingHom ℚ) := by
    rw [hab, map_mul (MvPolynomial.map (Int.castRingHom ℚ))]
  rcases hirrQ.isUnit_or_isUnit habQ with haQ | hbQ
  · left
    have ha_ne : a.map (Int.castRingHom ℚ) ≠ 0 := haQ.ne_zero
    have hdeg0 := (MvPolynomial.isUnit_iff_totalDegree_eq_zero ha_ne).mp haQ
    have haC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    set m : ℤ := a.coeff 0
    have ha_eq : a = MvPolynomial.C m := by
      ext α
      rcases eq_or_ne α 0 with rfl | hα
      · rw [MvPolynomial.coeff_C]; simp [m]
      · have hq := congrArg (fun p : MvPolynomial (Fin (2 * d + 2)) ℚ ↦ p.coeff α) haC
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C,
          ite_eq_right (fun h ↦ absurd h.symm hα)] at hq
        rw [MvPolynomial.coeff_C, ite_eq_right (fun h ↦ absurd h.symm hα)]
        exact Int.cast_eq_zero.mp hq
    have hm_unit : IsUnit m := by
      have hev := congrArg (MvPolynomial.eval (fun k : Fin (2 * d + 2) ↦
        if k.1 = d ∨ k.1 = d + 1 then (1 : ℤ) else 0)) hab
      rw [eval_genericResultant_Xd_one, ha_eq, map_mul, MvPolynomial.eval_C] at hev
      exact IsUnit.of_mul_eq_one _ hev.symm
    rw [ha_eq]
    exact hm_unit.map MvPolynomial.C
  · right
    have hb_ne : b.map (Int.castRingHom ℚ) ≠ 0 := hbQ.ne_zero
    have hdeg0 := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hb_ne).mp hbQ
    have hbC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
    set m : ℤ := b.coeff 0
    have hb_eq : b = MvPolynomial.C m := by
      ext α
      rcases eq_or_ne α 0 with rfl | hα
      · rw [MvPolynomial.coeff_C]; simp [m]
      · have hq := congrArg (fun p : MvPolynomial (Fin (2 * d + 2)) ℚ ↦ p.coeff α) hbC
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C,
          ite_eq_right (fun h ↦ absurd h.symm hα)] at hq
        rw [MvPolynomial.coeff_C, ite_eq_right (fun h ↦ absurd h.symm hα)]
        exact Int.cast_eq_zero.mp hq
    have hm_unit : IsUnit m := by
      have hev := congrArg (MvPolynomial.eval (fun k : Fin (2 * d + 2) ↦
        if k.1 = d ∨ k.1 = d + 1 then (1 : ℤ) else 0)) hab
      rw [eval_genericResultant_Xd_one, hb_eq, map_mul, MvPolynomial.eval_C] at hev
      exact IsUnit.of_mul_eq_one_right _ hev.symm
    rw [hb_eq]
    exact hm_unit.map MvPolynomial.C

private lemma resultant_X_pow_one_add_X_pow {R : Type*} [CommRing R] {d i : ℕ}
    (hd : 1 ≤ d) (hi : i ≤ d) :
    (Polynomial.X ^ i : Polynomial R).resultant (1 + Polynomial.X ^ d) d d =
      (-1) ^ (d * (d - i)) := by
  have hsplit : i + (d - i) = d := Nat.add_sub_of_le hi
  have hdeg_le : (Polynomial.X ^ i : Polynomial R).natDegree ≤ i := Polynomial.natDegree_X_pow_le i
  have hd0 : d ≠ 0 := by omega
  have hcoeff_d : (1 + Polynomial.X ^ d : Polynomial R).coeff d = 1 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow_self,
      ite_eq_right (fun h ↦ absurd h hd0), zero_add]
  have h1 : (Polynomial.X ^ i : Polynomial R).resultant (1 + Polynomial.X ^ d) d d =
      (-1) ^ (d * (d - i)) * (1 + Polynomial.X ^ d : Polynomial R).coeff d ^ (d - i) *
        (Polynomial.X ^ i : Polynomial R).resultant (1 + Polynomial.X ^ d) i d := by
    have haux : ∀ m : ℕ, m = i + (d - i) →
        (Polynomial.X ^ i : Polynomial R).resultant (1 + Polynomial.X ^ d) m d =
          (-1) ^ (d * (d - i)) * (1 + Polynomial.X ^ d : Polynomial R).coeff d ^ (d - i) *
            (Polynomial.X ^ i : Polynomial R).resultant (1 + Polynomial.X ^ d) i d := by
      rintro _ rfl
      exact Polynomial.resultant_add_left_deg _ _ _ _ _ hdeg_le
    exact haux d hsplit.symm
  rw [h1, hcoeff_d, one_pow, mul_one]
  have h2 : (1 + Polynomial.X ^ d : Polynomial R) =
      1 + (Polynomial.X ^ i : Polynomial R) * Polynomial.X ^ (d - i) := by
    rw [← pow_add, hsplit]
  have hdeg_p : (Polynomial.X ^ (d - i) : Polynomial R).natDegree + i ≤ d := by
    refine (Nat.add_le_add_right (Polynomial.natDegree_X_pow_le _) _).trans ?_
    omega
  rw [h2, Polynomial.resultant_add_mul_right (Polynomial.X ^ i) 1 (Polynomial.X ^ (d - i)) i d
      hdeg_p hdeg_le,
    Polynomial.resultant_one_right, Polynomial.coeff_X_pow_self, one_pow, mul_one]

/-- For every `d ≥ 1` and every variable `i : Fin (2 * d + 2)`, the individual degree of
`genericResultant d` in variable `i` equals `d` (`v5_Submitted.tex:741`). -/
theorem degreeOf_genericResultant_eq {d : ℕ} (hd : 1 ≤ d) (i : Fin (2 * d + 2)) :
    (genericResultant d).degreeOf i = d := by
  refine le_antisymm (degreeOf_genericResultant_le d i) ?_
  have hi_lt : i.1 < 2 * d + 2 := i.2
  by_cases hi : i.1 ≤ d
  · let w : Fin (2 * d + 2) → Polynomial ℤ := fun k ↦
      if k = i then Polynomial.X else if k.1 = d + 1 ∨ k.1 = 2 * d + 1 then 1 else 0
    have haev : MvPolynomial.aeval w (genericResultant d) =
        Polynomial.resultant (coeffPolyA d w) (coeffPolyB d w) d d :=
      aeval_genericResultant d w
    have hA : coeffPolyA d w = Polynomial.C Polynomial.X * Polynomial.X ^ i.1 := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
      rw [coeff_coeffPolyA, Polynomial.coeff_C_mul_X_pow]
      by_cases hn : n ≤ d
      · simp only [hn, ↓reduceDIte, w, Fin.ext_iff]
        split_ifs <;> first | omega | simp
      · rw [dite_eq_right (fun h ↦ absurd h hn)]
        split_ifs <;> first | omega | simp
    have hB : coeffPolyB d w = 1 + Polynomial.X ^ d := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
      rw [coeff_coeffPolyB, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
      by_cases hn : n ≤ d
      · simp only [hn, ↓reduceDIte, w, Fin.ext_iff]
        split_ifs <;> first | omega | simp
      · rw [dite_eq_right (fun h ↦ absurd h hn)]
        split_ifs <;> first | omega | simp
    have hres : MvPolynomial.aeval w (genericResultant d) =
        (-1) ^ (d * (d - i.1)) * Polynomial.X ^ d := by
      rw [haev, hA, hB, Polynomial.resultant_C_mul_left, resultant_X_pow_one_add_X_pow hd hi]
      ring
    have hdeg_le : (MvPolynomial.aeval w (genericResultant d)).natDegree ≤
        (genericResultant d).degreeOf i := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun m hm ↦ ?_⟩
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hterm : ∀ k ∈ m.support, (w k ^ m k).natDegree ≤ if k = i then m i else 0 := by
        intro k _
        by_cases hki : k = i
        · subst hki; simp [w]
        · simp only [hki, ↓reduceIte, w]
          split_ifs with hkd
          · simp
          · rcases eq_or_ne (m k) 0 with hmk | hmk
            · simp [hmk]
            · simp [zero_pow hmk]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_ite_eq']
      by_cases hi_supp : i ∈ m.support
      · simp only [hi_supp, ↓reduceIte]
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun μ : Fin (2 * d + 2) →₀ ℕ ↦ μ i) hm
      · simp [hi_supp]
    have hnat : ((-1 : Polynomial ℤ) ^ (d * (d - i.1)) * Polynomial.X ^ d).natDegree = d := by
      have hC : ((-1 : Polynomial ℤ) ^ (d * (d - i.1))) =
          Polynomial.C ((-1 : ℤ) ^ (d * (d - i.1))) := by simp
      have hne_lead : ((-1 : ℤ) ^ (d * (d - i.1))) ≠ 0 :=
        pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      rw [hC, Polynomial.natDegree_C_mul hne_lead, Polynomial.natDegree_X_pow]
    rw [hres, hnat] at hdeg_le
    exact hdeg_le
  · let w : Fin (2 * d + 2) → Polynomial ℤ := fun k ↦
      if k = i then Polynomial.X else if k.1 = 0 ∨ k.1 = d then 1 else 0
    have haev : MvPolynomial.aeval w (genericResultant d) =
        Polynomial.resultant (coeffPolyA d w) (coeffPolyB d w) d d :=
      aeval_genericResultant d w
    have hA : coeffPolyA d w = 1 + Polynomial.X ^ d := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
      rw [coeff_coeffPolyA, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow]
      by_cases hn : n ≤ d
      · simp only [hn, ↓reduceDIte, w, Fin.ext_iff]
        split_ifs <;> first | omega | simp
      · rw [dite_eq_right (fun h ↦ absurd h hn)]
        split_ifs <;> first | omega | simp
    have hB : coeffPolyB d w = Polynomial.C Polynomial.X * Polynomial.X ^ (i.1 - (d + 1)) := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
      rw [coeff_coeffPolyB, Polynomial.coeff_C_mul_X_pow]
      by_cases hn : n ≤ d
      · simp only [hn, ↓reduceDIte, w, Fin.ext_iff]
        split_ifs <;> first | omega | simp
      · rw [dite_eq_right (fun h ↦ absurd h hn)]
        split_ifs <;> first | omega | simp
    have hsub_le : i.1 - (d + 1) ≤ d := by omega
    have hres : MvPolynomial.aeval w (genericResultant d) =
        (-1) ^ (d * d + d * (d - (i.1 - (d + 1)))) * Polynomial.X ^ d := by
      rw [haev, hA, hB, Polynomial.resultant_comm, Polynomial.resultant_C_mul_left,
        resultant_X_pow_one_add_X_pow hd hsub_le, pow_add]
      ring
    have hdeg_le : (MvPolynomial.aeval w (genericResultant d)).natDegree ≤
        (genericResultant d).degreeOf i := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun m hm ↦ ?_⟩
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hterm : ∀ k ∈ m.support, (w k ^ m k).natDegree ≤ if k = i then m i else 0 := by
        intro k _
        by_cases hki : k = i
        · subst hki; simp [w]
        · simp only [hki, ↓reduceIte, w]
          split_ifs with hkd
          · simp
          · rcases eq_or_ne (m k) 0 with hmk | hmk
            · simp [hmk]
            · simp [zero_pow hmk]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_ite_eq']
      by_cases hi_supp : i ∈ m.support
      · simp only [hi_supp, ↓reduceIte]
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun μ : Fin (2 * d + 2) →₀ ℕ ↦ μ i) hm
      · simp [hi_supp]
    have hnat :
        ((-1 : Polynomial ℤ) ^ (d * d + d * (d - (i.1 - (d + 1)))) * Polynomial.X ^ d).natDegree =
          d := by
      have hC : ((-1 : Polynomial ℤ) ^ (d * d + d * (d - (i.1 - (d + 1))))) =
          Polynomial.C ((-1 : ℤ) ^ (d * d + d * (d - (i.1 - (d + 1))))) := by simp
      have hne_lead : ((-1 : ℤ) ^ (d * d + d * (d - (i.1 - (d + 1))))) ≠ 0 :=
        pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      rw [hC, Polynomial.natDegree_C_mul hne_lead, Polynomial.natDegree_X_pow]
    rw [hres, hnat] at hdeg_le
    exact hdeg_le

/-- For `d ≥ 1` and every variable `i : Fin (2 * d + 2)`, the partial derivative
`MvPolynomial.pderiv i (genericResultant d)` is nonzero (`v5_Submitted.tex:839-841`). -/
theorem pderiv_genericResultant_ne_zero {d : ℕ} (hd : 1 ≤ d) (i : Fin (2 * d + 2)) :
    MvPolynomial.pderiv i (genericResultant d) ≠ 0 := by
  intro h0
  have hdeg := degreeOf_genericResultant_eq hd i
  have hex : ∃ m ∈ (genericResultant d).support, m i = d := by
    by_contra hall
    push Not at hall
    have hle : ((genericResultant d).support.sup fun m ↦ m i) ≤ d - 1 := by
      refine Finset.sup_le fun m hm ↦ ?_
      have hmi_le : m i ≤ (genericResultant d).degreeOf i := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun μ : Fin (2 * d + 2) →₀ ℕ ↦ μ i) hm
      have hlt : m i < d := Nat.lt_of_le_of_ne (by omega) (hall m hm)
      omega
    rw [← MvPolynomial.degreeOf_eq_sup] at hle
    omega
  obtain ⟨m, hm, hmi⟩ := hex
  let m' : Fin (2 * d + 2) →₀ ℕ := m - Finsupp.single i 1
  have hm'_add : m' + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
  have hm'i : m' i = d - 1 := by
    simp [m', hmi]
  have hc := congrArg (fun p : MvPolynomial (Fin (2 * d + 2)) ℤ ↦ p.coeff m') h0
  rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_pderiv, hm'_add] at hc
  have hcoeff_ne : (genericResultant d).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hfac_ne : (↑(m' i + 1) : ℤ) ≠ 0 := by
    have : m' i + 1 = d := by omega
    rw [this]
    exact Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero hcoeff_ne hfac_ne hc

/-- For `d ≥ 1`, every partial derivative `MvPolynomial.pderiv i (genericResultant d)` is
homogeneous of degree `2 * d - 1` (`v5_Submitted.tex:840`). -/
theorem isHomogeneous_pderiv_genericResultant {d : ℕ} (hd : 1 ≤ d) (i : Fin (2 * d + 2)) :
    (MvPolynomial.pderiv i (genericResultant d)).IsHomogeneous (2 * d - 1) := by
  intro m' hm'
  rw [MvPolynomial.coeff_pderiv] at hm'
  have hne : (genericResultant d).coeff (m' + Finsupp.single i 1) ≠ 0 := left_ne_zero_of_mul hm'
  have hdeg := isHomogeneous_genericResultant d hne
  rw [map_add] at hdeg
  simp [Finsupp.weight_apply] at hdeg ⊢
  omega

/-- For `d ≥ 1`, every partial derivative `MvPolynomial.pderiv i (genericResultant d)` has total
degree `2 * d - 1` (`v5_Submitted.tex:840`). -/
theorem totalDegree_pderiv_genericResultant {d : ℕ} (hd : 1 ≤ d) (i : Fin (2 * d + 2)) :
    (MvPolynomial.pderiv i (genericResultant d)).totalDegree = 2 * d - 1 :=
  (isHomogeneous_pderiv_genericResultant hd i).totalDegree (pderiv_genericResultant_ne_zero hd i)

/-- Every partial derivative `MvPolynomial.pderiv i (genericResultant d)` has degree at most
`d - 1` in variable `i` (`v5_Submitted.tex:840`). -/
theorem degreeOf_pderiv_genericResultant_le (d : ℕ) (i : Fin (2 * d + 2)) :
    (MvPolynomial.pderiv i (genericResultant d)).degreeOf i ≤ d - 1 :=
  (MvPolynomial.degreeOf_pderiv_le i (genericResultant d)).trans
    (Nat.sub_le_sub_right (degreeOf_genericResultant_le d i) 1)

end Papers.arxiv_2408_15648
