module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dong-Dong Hou, Yan-Quan Feng, Dimitri
   Leemans, Hai-Peng Qu, "String C-groups of order $4p^m$", arXiv:2407.10388,
   https://arxiv.org/abs/2407.10388, DOI: https://doi.org/10.1080/00927872.2025.2459858.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Papers.arxiv_2407_10388.Section5Lemma1

import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.SpecificGroups.KleinFour

/-!
# Automorphisms $\sigma$ and $\tau$ and the Klein-Four Subgroup $\langle \sigma, \tau \rangle$

Constructs the commuting involutive automorphisms `tauAut` ($\tau$) and `sigmaAut` ($\sigma$) of
`MaximalClassPGroup p m` (verifying the Table 1 binomial cancellations of `arXiv:2407.10388`) and
proves that `section5AutSubgroup p m hp = Subgroup.closure {sigmaAut p m hp, tauAut p m}` is a
Klein four-group (`section5AutMulEquiv`, `isKleinFour_section5AutSubgroup`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `tauAut`, `tauAut_mcGenS`, `tauAut_mcGenS_zero`, `tauAut_mcBeta`, `tauAut_sq`, `tauAut_ne_one`.
* `mcSigmaEnd`, `mcSigmaEnd_apply`, `mcSigmaEnd_single`, `mcShiftHom_mcSigmaEnd_mcShiftHom`,
  `mcSigmaEnd_involutive`, `mcSigmaEquiv`, `mcSigmaEquiv_apply`, `sigmaAut`, `sigmaAut_mcGenS_zero`,
  `sigmaAut_mcBeta`, `sigmaAut_mcSeq`, `sigmaAut_sq`, `sigmaAut_ne_one`, `sigmaAut_ne_tauAut`,
  `commute_sigmaAut_tauAut`.
* `section5AutSubgroup`, `section5AutSubgroup_def`, `sigmaAut_mem_section5AutSubgroup`,
  `tauAut_mem_section5AutSubgroup`, `section5Sigma`, `section5Sigma_coe`, `section5Tau`,
  `section5Tau_coe`, `section5Sigma_sq`, `section5Tau_sq`, `commute_section5Sigma_section5Tau`,
  `section5AutMulEquiv`, `isKleinFour_section5AutSubgroup`.

## Source correspondence

* `main.tex` (`arXiv:2407.10388`):
  * Unnamed Lemma and Table 1 `\label{tableU}` (lines 548–662): `tauAut`, `mcSigmaEnd`,
    `mcShiftHom_mcSigmaEnd_mcShiftHom`, `sigmaAut`, `section5AutMulEquiv`,
    `isKleinFour_section5AutSubgroup`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2407_10388

private lemma prime_two_le {p : ℕ} [Fact p.Prime] : 2 ≤ p := (Fact.out : p.Prime).two_le

private lemma prime_sub_one_pos {p : ℕ} [Fact p.Prime] : 0 < p - 1 := by
  have := prime_two_le (p := p); omega

private lemma prime_sub_two_lt {p : ℕ} [Fact p.Prime] : p - 2 < p - 1 := by
  have := prime_two_le (p := p); omega

private lemma three_le_of_odd_prime {p : ℕ} [Fact p.Prime] (hp : Odd p) : 3 ≤ p :=
  (eq_or_lt_of_le (prime_two_le (p := p))).elim (fun h2 ↦ absurd (h2 ▸ hp) (by decide)) id

private abbrev mcShiftEnd (p m : ℕ) [Fact p.Prime] :
    AddMonoid.End (MaximalClassAbelian p m) := mcShiftHom p m

private lemma end_pow_apply {M : Type*} [AddCommMonoid M] (f : AddMonoid.End M) (n : ℕ)
    (a : M) : (f ^ n) a = f^[n] a := by
  induction n with | zero => rfl | succ n ih =>
    rw [pow_succ']; exact (congrArg f ih).trans (Function.iterate_succ_apply' f n a).symm

private lemma end_sum_apply {M ι : Type*} [AddCommGroup M] (s : Finset ι)
    (f : ι → AddMonoid.End M) (a : M) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical induction s using Finset.induction with | empty => simp | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (AddMonoidHom.add_apply _ _ a).trans (congrArg _ ih)

private lemma mulAut_eq_of_eq_gen {p m : ℕ} [Fact p.Prime]
    {α β : MulAut (MaximalClassPGroup p m)}
    (hs : α (mcGenS p m ⟨0, prime_sub_one_pos⟩) = β (mcGenS p m ⟨0, prime_sub_one_pos⟩))
    (hβ : α (mcBeta p m) = β (mcBeta p m)) : α = β := by
  have hle : Subgroup.closure {mcGenS p m ⟨0, prime_sub_one_pos⟩, mcBeta p m} ≤
      α.toMonoidHom.eqLocus β.toMonoidHom := by
    rw [Subgroup.closure_le]; rintro x (rfl | rfl) <;> assumption
  rw [closure_mcGenS_zero_mcBeta, top_le_iff] at hle
  exact MulEquiv.ext fun x ↦ (eq_top_iff.mp hle) (Subgroup.mem_top x)

private lemma false_of_mcBeta_inv_eq {p m : ℕ} [Fact p.Prime] (hp : Odd p)
    (h : (mcBeta p m)⁻¹ = mcBeta p m) : False := by
  rw [inv_eq_iff_mul_eq_one, ← sq] at h
  have hdvd : orderOf (mcBeta p m) ∣ 2 := orderOf_dvd_of_pow_eq_one h
  rw [orderOf_mcBeta] at hdvd
  have hp3 := three_le_of_odd_prime hp; have := Nat.le_of_dvd (by decide) hdvd; omega

private def mcNegEquiv (A : Type*) [AddCommGroup A] : A ≃+ A where
  toFun := Neg.neg; invFun := Neg.neg
  left_inv := neg_neg; right_inv := neg_neg; map_add' := neg_add

private lemma mcNegEquiv_comm_mcShiftHom {p m : ℕ} [Fact p.Prime]
    (a : MaximalClassAbelian p m) :
    mcNegEquiv (MaximalClassAbelian p m) (mcShiftHom p m a) =
      mcShiftHom p m (mcNegEquiv (MaximalClassAbelian p m) a) :=
  (map_neg (mcShiftHom p m) a).symm

/-- The involutive automorphism $\tau \in \mathrm{Aut}(P)$ sending $s_1 \mapsto s_1^{-1}$ and
$\beta \mapsto \beta$ (and $s_i \mapsto s_i^{-1}$ for all $1 \le i \le p - 1$). -/
def tauAut (p m : ℕ) [Fact p.Prime] : MulAut (MaximalClassPGroup p m) :=
  mcMulAutIdRight (mcNegEquiv (MaximalClassAbelian p m)) mcNegEquiv_comm_mcShiftHom

/-- `tauAut` inverts every generator `mcGenS p m i`. -/
@[simp] theorem tauAut_mcGenS (p m : ℕ) [Fact p.Prime] (i : Fin (p - 1)) :
    tauAut p m (mcGenS p m i) = (mcGenS p m i)⁻¹ := by
  dsimp [tauAut]; rw [mcMulAutIdRight_apply_mcGenS]
  change SemidirectProduct.inl (Multiplicative.ofAdd (-Pi.single i 1)) = _
  rw [ofAdd_neg, map_inv, mcGenS_def]

/-- `tauAut` inverts `mcGenS p m 0`. -/
theorem tauAut_mcGenS_zero (p m : ℕ) [Fact p.Prime] :
    tauAut p m (mcGenS p m ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩) =
      (mcGenS p m ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩)⁻¹ :=
  tauAut_mcGenS p m ⟨0, prime_sub_one_pos⟩

/-- `tauAut` fixes `mcBeta p m`. -/
@[simp] theorem tauAut_mcBeta (p m : ℕ) [Fact p.Prime] :
    tauAut p m (mcBeta p m) = mcBeta p m := by
  dsimp [tauAut]; exact mcMulAutIdRight_apply_mcBeta _ _

/-- `tauAut` satisfies $\tau^2 = 1$. -/
theorem tauAut_sq (p m : ℕ) [Fact p.Prime] : tauAut p m ^ 2 = 1 := by
  refine mulAut_eq_of_eq_gen ?_ ?_
  · rw [sq, MulAut.mul_apply, tauAut_mcGenS_zero, map_inv, tauAut_mcGenS_zero, inv_inv,
      MulAut.one_apply]
  · rw [sq, MulAut.mul_apply, tauAut_mcBeta, tauAut_mcBeta, MulAut.one_apply]

/-- `tauAut` is nontrivial for odd primes $p$. -/
theorem tauAut_ne_one {p m : ℕ} [Fact p.Prime] (hp : Odd p) : tauAut p m ≠ 1 := by
  intro h
  have hs := congrArg (fun f : MulAut (MaximalClassPGroup p m) ↦
    f (mcGenS p m ⟨0, prime_sub_one_pos⟩)) h
  rw [tauAut_mcGenS_zero, MulAut.one_apply, inv_eq_iff_mul_eq_one, ← sq] at hs
  have hdvd : orderOf (mcGenS p m ⟨0, prime_sub_one_pos⟩) ∣ 2 := orderOf_dvd_of_pow_eq_one hs
  rw [orderOf_mcGenS] at hdvd
  have hpe : p ∣ p ^ mcAbelianExp p m ⟨0, prime_sub_one_pos⟩ :=
    dvd_pow_self p (Nat.ne_of_gt (one_le_mcAbelianExp_zero prime_two_le))
  have hp3 := three_le_of_odd_prime hp; have := Nat.le_of_dvd (by decide) (hpe.trans hdvd); omega

private def mcSigmaCoord (p m : ℕ) [Fact p.Prime] (j : Fin (p - 1)) :
    AddMonoid.End (MaximalClassAbelian p m) :=
  let base : AddMonoid.End (MaximalClassAbelian p m) :=
    ((mcShiftEnd p m) ^ (p - j.1)).comp
      ((AddMonoidHom.single (fun i ↦ ZMod (p ^ mcAbelianExp p m i)) j).comp
        (Pi.evalAddMonoidHom (fun i ↦ ZMod (p ^ mcAbelianExp p m i)) j))
  if Even j.1 then base else -base

/-- Additive endomorphism of `MaximalClassAbelian p m` implementing $\sigma$ on $A$:
$s_k \mapsto (s_k^{\beta^{1-k}})^{(-1)^{k-1}}$ for $1 \le k \le p - 1$. -/
def mcSigmaEnd (p m : ℕ) [Fact p.Prime] :
    MaximalClassAbelian p m →+ MaximalClassAbelian p m :=
  (∑ j : Fin (p - 1), mcSigmaCoord p m j : AddMonoid.End (MaximalClassAbelian p m))

/-- Coordinatewise formula for `mcSigmaEnd`. -/
theorem mcSigmaEnd_apply (p m : ℕ) [Fact p.Prime] (a : MaximalClassAbelian p m) :
    mcSigmaEnd p m a = ∑ j : Fin (p - 1), (if Even j.1 then (1 : ℤ) else -1) •
      (mcShiftHom p m)^[p - j.1] (Pi.single j (a j)) := by
  change (∑ j : Fin (p - 1), mcSigmaCoord p m j) a = _; rw [end_sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [mcSigmaCoord]; by_cases hj : Even j.1
  · simp only [hj, ↓reduceIte, one_smul]
    change (mcShiftEnd p m ^ (p - j.1)) (Pi.single j (a j)) = _; rw [end_pow_apply]; rfl
  · simp only [hj, ↓reduceIte, neg_smul, one_smul]
    change -((mcShiftEnd p m ^ (p - j.1)) (Pi.single j (a j))) = _; rw [end_pow_apply]; rfl

/-- Action of `mcSigmaEnd` on a standard basis vector `Pi.single i 1`. -/
@[simp] theorem mcSigmaEnd_single (p m : ℕ) [Fact p.Prime] (i : Fin (p - 1)) :
    mcSigmaEnd p m (Pi.single i 1) =
      (-1 : ℤ) ^ i.1 • (mcShiftHom p m)^[p - i.1] (Pi.single i 1) := by
  rw [mcSigmaEnd_apply, Finset.sum_eq_single i
    (fun j _ hji ↦ by
      have h0 : (Pi.single i (1 : ZMod (p ^ mcAbelianExp p m i)) : MaximalClassAbelian p m) j =
          0 := Pi.single_eq_of_ne hji _
      rw [h0, Pi.single_zero, Function.iterate_fixed (map_zero _), smul_zero])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same]
  split_ifs with heven
  · rw [heven.neg_one_pow, one_smul]
  · rw [(Nat.not_even_iff_odd.mp heven).neg_one_pow]

private lemma addMonoidHom_eq_of_eq_single {p m : ℕ} [Fact p.Prime]
    {f g : MaximalClassAbelian p m →+ MaximalClassAbelian p m}
    (h : ∀ i : Fin (p - 1), f (Pi.single i 1) = g (Pi.single i 1))
    (a : MaximalClassAbelian p m) : f a = g a := by
  have ha : a = ∑ i : Fin (p - 1), (a i).val • Pi.single i 1 := by
    ext j; rw [Finset.sum_apply, Finset.sum_eq_single j
      (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij.symm]) (by simp)]
    simp
  rw [ha, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_nsmul, map_nsmul, h i]

private lemma mcSigmaEnd_mcAbelianSeq_prime {p m : ℕ} [Fact p.Prime] (hp : Odd p) :
    mcSigmaEnd p m (mcAbelianSeq p m p) = mcShiftHom p m (mcAbelianSeq p m p) := by
  have hp3 := three_le_of_odd_prime hp
  conv_lhs => rw [mcAbelianSeq_prime, map_sum]
  have hterm : ∀ j : Fin (p - 1),
      mcSigmaEnd p m ((-(Nat.choose p (j.1 + 1) : ℤ)) • Pi.single j 1) =
        ((-1 : ℤ) ^ (j.1 + 1) * (Nat.choose p (j.1 + 1) : ℤ)) •
          (mcShiftHom p m)^[p + 1 - (j.1 + 1)] (mcAbelianSeq p m (j.1 + 1)) := fun j ↦ by
    rw [map_zsmul, mcSigmaEnd_single, smul_smul, mcAbelianSeq_add_one,
      show p + 1 - (j.1 + 1) = p - j.1 by omega, pow_succ']; congr 1; ring
  have h1 : (∑ j : Fin (p - 1),
      mcSigmaEnd p m ((-(Nat.choose p (j.1 + 1) : ℤ)) • Pi.single j 1)) =
      ∑ j' ∈ Finset.Icc 1 (p - 1), ((-1 : ℤ) ^ j' * (Nat.choose p j' : ℤ)) •
        (mcShiftHom p m)^[p + 1 - j'] (mcAbelianSeq p m j') := by
    simp_rw [hterm]
    exact Finset.sum_bij (fun j _ ↦ j.1 + 1)
      (fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun j' hj' ↦ ⟨⟨j' - 1, by rw [Finset.mem_Icc] at hj'; omega⟩, Finset.mem_univ _,
        by rw [Finset.mem_Icc] at hj'; dsimp; omega⟩) (fun _ _ ↦ rfl)
  rw [h1, show Finset.Icc 1 (p - 1) = insert 1 (Finset.Icc 2 (p - 1)) by
      ext j'; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
    show ((-1 : ℤ) ^ 1 * (Nat.choose p 1 : ℤ)) •
        (mcShiftHom p m)^[p + 1 - 1] (mcAbelianSeq p m 1) =
      (-(Nat.choose p 1 : ℤ)) • mcAbelianSeq p m 1 by
      rw [show p + 1 - 1 = p by omega, iterate_mcShiftHom_prime, pow_one, neg_one_mul]]
  have hexp : ∀ j' ∈ Finset.Icc 2 (p - 1),
      ((-1 : ℤ) ^ j' * (Nat.choose p j' : ℤ)) •
          (mcShiftHom p m)^[p + 1 - j'] (mcAbelianSeq p m j') =
        ∑ i ∈ Finset.Icc 2 (p + 1), if j' ≤ i then ((-1 : ℤ) ^ j' *
          (Nat.choose (p + 1 - j') (i - j') : ℤ) * (Nat.choose p j' : ℤ)) •
          mcAbelianSeq p m i else 0 := fun j' hj' ↦ by
    rw [Finset.mem_Icc] at hj'
    rw [iterate_mcShiftHom_mcAbelianSeq p m (by omega) (p + 1 - j'),
      show j' + (p + 1 - j') = p + 1 by omega, Finset.smul_sum,
      ← show (Finset.Icc 2 (p + 1)).filter (j' ≤ ·) = Finset.Icc j' (p + 1) by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> [rw [smul_smul]; rfl]; congr 1; ring
  let c : ℕ → ℤ := fun i ↦ if i = p + 1 then (p : ℤ)
    else if i = p then ((p : ℤ) - 1) * (Nat.choose p (p - 1) : ℤ)
    else -(Nat.choose p i : ℤ) + ((p : ℤ) - 1) * (Nat.choose p (i - 1) : ℤ)
  have hcol : ∀ i ∈ Finset.Icc 2 (p + 1),
      (∑ j' ∈ Finset.Icc 2 (p - 1), if j' ≤ i then ((-1 : ℤ) ^ j' *
        (Nat.choose (p + 1 - j') (i - j') : ℤ) * (Nat.choose p j' : ℤ)) •
        mcAbelianSeq p m i else 0) = c i • mcAbelianSeq p m i := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi; rw [← Finset.sum_filter, ← Finset.sum_smul]; congr 1
    rcases eq_or_lt_of_le hi.2 with hip1_eq | hip1
    · subst i; rw [Finset.filter_true_of_mem fun j' hj' ↦ by rw [Finset.mem_Icc] at hj'; omega]
      simp only [c, ↓reduceIte]
      have hcongr : (∑ j' ∈ Finset.Icc 2 (p - 1), (-1 : ℤ) ^ j' *
          (Nat.choose (p + 1 - j') (p + 1 - j') : ℤ) * (Nat.choose p j' : ℤ)) =
          ∑ j' ∈ Finset.Icc 2 (p - 1), (-1 : ℤ) ^ j' * (Nat.choose p j' : ℤ) :=
        Finset.sum_congr rfl fun j' _ ↦ by rw [Nat.choose_self, Nat.cast_one, mul_one]
      rw [hcongr, alternating_sum_choose_prime_icc Fact.out hp]
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hip1) with hip_eq | hip
      · subst i; rw [Finset.filter_true_of_mem fun j' hj' ↦ by rw [Finset.mem_Icc] at hj'; omega]
        simp only [c, show p ≠ p + 1 by omega, ↓reduceIte]
        have htot := table_u_sum_identity (p := p) (i := p) (by omega) le_rfl
        rw [show Finset.Icc 2 p = insert p (Finset.Icc 2 (p - 1)) by
            ext j'; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.choose_self,
          Nat.cast_one, mul_one, show p + 1 - p = 1 by omega, show p - p = 0 by omega,
          Nat.choose_zero_right, Nat.cast_one, mul_one, hp.neg_one_pow] at htot
        linarith
      · rw [show (Finset.Icc 2 (p - 1)).filter (· ≤ i) = Finset.Icc 2 i by
          ext j'; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
        simp only [c, show i ≠ p + 1 by omega, show i ≠ p by omega, ↓reduceIte]
        exact table_u_sum_identity hi.1 (by omega)
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.sum_congr rfl hcol,
    show Finset.Icc 2 (p + 1) = insert (p + 1) (insert p (Finset.Icc 2 (p - 1))) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  let f1 (i : ℕ) : ℤ := -(Nat.choose p i : ℤ)
  let f2 (i : ℕ) : ℤ := ((p : ℤ) - 1) * (Nat.choose p (i - 1) : ℤ)
  have hc_p1 : c (p + 1) = p := by simp [c]
  have hc_p : c p = f2 p := by simp [c, f2]
  have hmid : (∑ i ∈ Finset.Icc 2 (p - 1), c i • mcAbelianSeq p m i) =
      (∑ i ∈ Finset.Icc 2 (p - 1), f1 i • mcAbelianSeq p m i) +
        ∑ i ∈ Finset.Icc 2 (p - 1), f2 i • mcAbelianSeq p m i := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    simp only [c, f1, f2, show i ≠ p + 1 by omega, show i ≠ p by omega, ↓reduceIte, add_smul]
  have hpart1 : f1 1 • mcAbelianSeq p m 1 +
      ∑ i ∈ Finset.Icc 2 (p - 1), f1 i • mcAbelianSeq p m i = mcAbelianSeq p m p := by
    rw [← Finset.sum_insert (s := Finset.Icc 2 (p - 1)) (a := 1)
        (f := fun i ↦ f1 i • mcAbelianSeq p m i) (by simp),
      show insert 1 (Finset.Icc 2 (p - 1)) = Finset.Icc 1 (p - 1) by
        ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega, mcAbelianSeq_prime]; symm
    exact Finset.sum_bij (fun j _ ↦ j.1 + 1) (fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun i hi ↦ ⟨⟨i - 1, by rw [Finset.mem_Icc] at hi; omega⟩, Finset.mem_univ _,
        by rw [Finset.mem_Icc] at hi; dsimp; omega⟩) (fun j _ ↦ by rw [mcAbelianSeq_add_one])
  have hpart2 : f2 p • mcAbelianSeq p m p +
      ∑ i ∈ Finset.Icc 2 (p - 1), f2 i • mcAbelianSeq p m i =
      (1 - (p : ℤ)) • mcAbelianSeq p m (p + 1) := by
    rw [← Finset.sum_insert (s := Finset.Icc 2 (p - 1)) (a := p)
        (f := fun i ↦ f2 i • mcAbelianSeq p m i) (by simp only [Finset.mem_Icc]; omega),
      show insert p (Finset.Icc 2 (p - 1)) = Finset.Icc 2 p by
        ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      mcAbelianSeq_prime_add_one, Finset.smul_sum]; symm
    exact Finset.sum_bij (fun j _ ↦ j.1 + 2) (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun i hi ↦ ⟨⟨i - 2, by rw [Finset.mem_Icc] at hi; omega⟩, Finset.mem_univ _,
        by rw [Finset.mem_Icc] at hi; dsimp; omega⟩)
      (fun j _ ↦ by dsimp [f2]; rw [smul_smul]; congr 1; ring)
  rw [hc_p1, hc_p, hmid]
  calc f1 1 • mcAbelianSeq p m 1 + ((p : ℤ) • mcAbelianSeq p m (p + 1) +
        (f2 p • mcAbelianSeq p m p +
          ((∑ i ∈ Finset.Icc 2 (p - 1), f1 i • mcAbelianSeq p m i) +
            ∑ i ∈ Finset.Icc 2 (p - 1), f2 i • mcAbelianSeq p m i)))
    _ = (f1 1 • mcAbelianSeq p m 1 + ∑ i ∈ Finset.Icc 2 (p - 1), f1 i • mcAbelianSeq p m i) +
          (f2 p • mcAbelianSeq p m p + ∑ i ∈ Finset.Icc 2 (p - 1), f2 i • mcAbelianSeq p m i) +
          (p : ℤ) • mcAbelianSeq p m (p + 1) := by abel
    _ = mcAbelianSeq p m p +
          ((1 - (p : ℤ)) • mcAbelianSeq p m (p + 1) + (p : ℤ) • mcAbelianSeq p m (p + 1)) := by
        rw [hpart1, hpart2, add_assoc]
    _ = mcAbelianSeq p m p + mcAbelianSeq p m (p + 1) := by
        rw [← add_smul, show (1 - (p : ℤ)) + (p : ℤ) = 1 by ring, one_smul]
    _ = mcShiftHom p m (mcAbelianSeq p m p) := by
        rw [show p + 1 = (p - 1) + 2 by omega, mcAbelianSeq_succ_succ,
          show (p - 1) + 1 = p by omega, add_sub_cancel]

private lemma iterate_mcShiftHom_sub {p m : ℕ} [Fact p.Prime] (n : ℕ)
    (a b : MaximalClassAbelian p m) :
    (mcShiftHom p m)^[n] (a - b) = (mcShiftHom p m)^[n] a - (mcShiftHom p m)^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sub]

/-- Conjugation relation $T(S(T(a))) = S(a)$ for `mcSigmaEnd`, showing $\sigma$ respects the
action of $\beta$ on $A$. -/
theorem mcShiftHom_mcSigmaEnd_mcShiftHom {p m : ℕ} [Fact p.Prime] (hp : Odd p)
    (a : MaximalClassAbelian p m) :
    mcShiftHom p m (mcSigmaEnd p m (mcShiftHom p m a)) = mcSigmaEnd p m a := by
  let lhs : MaximalClassAbelian p m →+ MaximalClassAbelian p m :=
    (mcShiftHom p m).comp ((mcSigmaEnd p m).comp (mcShiftHom p m))
  change lhs a = mcSigmaEnd p m a
  refine addMonoidHom_eq_of_eq_single (fun i ↦ ?_) a; dsimp [lhs]
  by_cases hi : i.1 + 1 < p - 1
  · let i' : Fin (p - 1) := ⟨i.1 + 1, hi⟩
    rw [mcShiftHom_single_lt hi, map_add, mcSigmaEnd_single, mcSigmaEnd_single]
    have hpow_sub : (mcShiftHom p m)^[p - i'.1] (Pi.single i' 1) =
        (mcShiftHom p m)^[p - i.1] (Pi.single i 1) -
          (mcShiftHom p m)^[p - i'.1] (Pi.single i 1) := by
      rw [show (Pi.single i' 1 : MaximalClassAbelian p m) =
          mcShiftHom p m (Pi.single i 1) - Pi.single i 1 by
          rw [mcShiftHom_single_lt hi, add_sub_cancel_left],
        iterate_mcShiftHom_sub, ← Function.iterate_succ_apply (mcShiftHom p m) (p - i'.1),
        show (p - i'.1).succ = p - i.1 by dsimp [i']; have := i.2; omega]
    rw [hpow_sub, show (-1 : ℤ) ^ i'.1 = -((-1 : ℤ) ^ i.1) by dsimp [i']; rw [pow_succ']; ring,
      smul_sub]
    simp_rw [neg_smul]
    rw [show ∀ u v : MaximalClassAbelian p m, u + (-u - -v) = v from fun _ _ ↦ by abel,
      map_zsmul, ← Function.iterate_succ_apply' (mcShiftHom p m) (p - i'.1),
      show (p - i'.1).succ = p - i.1 by dsimp [i']; have := i.2; omega]
  · have hp3 := three_le_of_odd_prime hp
    have hieq : i = ⟨p - 2, prime_sub_two_lt⟩ := Fin.ext (by dsimp; have := i.2; omega)
    subst hieq
    let eLast : MaximalClassAbelian p m := Pi.single ⟨p - 2, prime_sub_two_lt⟩ 1
    have hlast : mcShiftHom p m eLast = eLast + mcAbelianSeq p m p := by
      rw [mcShiftHom_single_last, mcAbelianSeq_prime, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 2; ext j; rw [neg_zsmul]
    have hs_last : mcSigmaEnd p m eLast = -((mcShiftHom p m)^[2] eLast) := by
      have hodd_p2 : Odd (p - 2) := by obtain ⟨k, hk⟩ := hp; exact ⟨k - 1, by omega⟩
      rw [mcSigmaEnd_single, hodd_p2.neg_one_pow, neg_one_zsmul, show p - (p - 2) = 2 by omega]
    calc mcShiftHom p m (mcSigmaEnd p m (mcShiftHom p m eLast))
      _ = mcShiftHom p m (mcSigmaEnd p m eLast + mcSigmaEnd p m (mcAbelianSeq p m p)) := by
          rw [hlast, map_add]
      _ = mcShiftHom p m
            (-((mcShiftHom p m)^[2] eLast) + mcShiftHom p m (mcAbelianSeq p m p)) := by
          rw [hs_last, mcSigmaEnd_mcAbelianSeq_prime hp]
      _ = mcShiftHom p m (-(mcShiftHom p m (mcShiftHom p m eLast)) +
            mcShiftHom p m (mcShiftHom p m eLast - eLast)) := by
          rw [show mcAbelianSeq p m p = mcShiftHom p m eLast - eLast by
            rw [hlast, add_sub_cancel_left]]; rfl
      _ = -((mcShiftHom p m)^[2] eLast) := by
          rw [map_sub, show ∀ u v : MaximalClassAbelian p m, -u + (u - v) = -v from
            fun _ _ ↦ by abel, map_neg]; rfl
      _ = mcSigmaEnd p m eLast := hs_last.symm

/-- `mcSigmaEnd` is an involution on `MaximalClassAbelian p m`. -/
theorem mcSigmaEnd_involutive {p m : ℕ} [Fact p.Prime] (hp : Odd p)
    (a : MaximalClassAbelian p m) : mcSigmaEnd p m (mcSigmaEnd p m a) = a := by
  have hprime_succ : ∀ b, mcShiftHom p m ((mcShiftHom p m)^[p - 1] b) = b := fun b ↦ by
    have hp1 : (p - 1).succ = p := by have := prime_two_le (p := p); omega
    rw [← Function.iterate_succ_apply' (mcShiftHom p m) (p - 1) b, hp1, iterate_mcShiftHom_prime]
  have hinv_swap : ∀ b, mcSigmaEnd p m ((mcShiftHom p m)^[p - 1] b) =
      mcShiftHom p m (mcSigmaEnd p m b) := fun b ↦ by
    have h := mcShiftHom_mcSigmaEnd_mcShiftHom hp ((mcShiftHom p m)^[p - 1] b)
    rw [hprime_succ] at h; exact h.symm
  have hinv_T : ∀ b, mcSigmaEnd p m (mcShiftHom p m b) =
      (mcShiftHom p m)^[p - 1] (mcSigmaEnd p m b) := fun b ↦ by
    have hp1 : (p - 1).succ = p := by have := prime_two_le (p := p); omega
    have h1 := iterate_mcShiftHom_prime p m (mcSigmaEnd p m (mcShiftHom p m b))
    conv_lhs at h1 => arg 2; rw [← hp1]
    rw [Function.iterate_succ_apply, mcShiftHom_mcSigmaEnd_mcShiftHom hp b] at h1
    exact h1.symm
  have hbasis : ∀ (k : ℕ) (hk : k < p - 1),
      mcSigmaEnd p m (mcSigmaEnd p m (Pi.single ⟨k, hk⟩ 1)) = Pi.single ⟨k, hk⟩ 1 := fun k ↦ by
    induction k with
    | zero => intro hk; simp [mcSigmaEnd_single, iterate_mcShiftHom_prime]
    | succ k ih =>
      intro hk
      rw [show (Pi.single ⟨k + 1, hk⟩ 1 : MaximalClassAbelian p m) =
          mcShiftHom p m (Pi.single ⟨k, Nat.lt_of_succ_lt hk⟩ 1) -
            Pi.single ⟨k, Nat.lt_of_succ_lt hk⟩ 1 by
          rw [mcShiftHom_single_lt hk, add_sub_cancel_left],
        map_sub, map_sub, hinv_T, hinv_swap, ih (Nat.lt_of_succ_lt hk)]
  change ((mcSigmaEnd p m).comp (mcSigmaEnd p m)) a = (AddMonoidHom.id _) a
  exact addMonoidHom_eq_of_eq_single (fun i ↦ hbasis i.1 i.2) a

/-- Additive automorphism `mcSigmaEquiv` on `MaximalClassAbelian p m`. -/
def mcSigmaEquiv {p m : ℕ} [Fact p.Prime] (hp : Odd p) :
    MaximalClassAbelian p m ≃+ MaximalClassAbelian p m where
  toFun := mcSigmaEnd p m; invFun := mcSigmaEnd p m
  left_inv := mcSigmaEnd_involutive hp; right_inv := mcSigmaEnd_involutive hp
  map_add' := (mcSigmaEnd p m).map_add

/-- Evaluation of `mcSigmaEquiv` equals `mcSigmaEnd`. -/
@[simp] theorem mcSigmaEquiv_apply {p m : ℕ} [Fact p.Prime] (hp : Odd p)
    (a : MaximalClassAbelian p m) : mcSigmaEquiv hp a = mcSigmaEnd p m a := by rfl

/-- The involutive automorphism $\sigma \in \mathrm{Aut}(P)$ sending $s_1 \mapsto s_1$ and
$\beta \mapsto \beta^{-1}$. -/
def sigmaAut (p m : ℕ) [Fact p.Prime] (hp : Odd p) : MulAut (MaximalClassPGroup p m) :=
  mcMulAutInvRight (mcSigmaEquiv hp) fun a ↦ by
    rw [mcSigmaEquiv_apply, mcSigmaEquiv_apply]; exact mcShiftHom_mcSigmaEnd_mcShiftHom hp a

/-- `sigmaAut` fixes `mcGenS p m 0`. -/
@[simp] theorem sigmaAut_mcGenS_zero (p m : ℕ) [Fact p.Prime] (hp : Odd p) :
    sigmaAut p m hp (mcGenS p m ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩) =
      mcGenS p m ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩ := by
  dsimp [sigmaAut]; rw [mcMulAutInvRight_apply_mcGenS]
  simp [mcSigmaEquiv_apply, mcSigmaEnd_single, iterate_mcShiftHom_prime, mcGenS_def]

/-- `sigmaAut` inverts `mcBeta p m`. -/
@[simp] theorem sigmaAut_mcBeta (p m : ℕ) [Fact p.Prime] (hp : Odd p) :
    sigmaAut p m hp (mcBeta p m) = (mcBeta p m)⁻¹ := by
  dsimp [sigmaAut]; exact mcMulAutInvRight_apply_mcBeta _ _

/-- Action of `sigmaAut` on `mcSeq p m k` (Lemma 1(2) applied to `sigmaAut`). -/
theorem sigmaAut_mcSeq (p m : ℕ) [Fact p.Prime] (hp : Odd p) {k : ℕ} (hk : 1 ≤ k) :
    sigmaAut p m hp (mcSeq p m k) =
      if Odd k then rightConj (mcSeq p m k) (mcBeta p m ^ (1 - (k : ℤ)))
      else (rightConj (mcSeq p m k) (mcBeta p m ^ (1 - (k : ℤ))))⁻¹ :=
  map_mcSeq_of_eq_mcGenS_zero_mcBeta_inv (sigmaAut p m hp) (sigmaAut_mcGenS_zero p m hp)
    (sigmaAut_mcBeta p m hp) hk

/-- `sigmaAut` satisfies $\sigma^2 = 1$. -/
theorem sigmaAut_sq (p m : ℕ) [Fact p.Prime] (hp : Odd p) : sigmaAut p m hp ^ 2 = 1 := by
  refine mulAut_eq_of_eq_gen ?_ ?_
  · rw [sq, MulAut.mul_apply, sigmaAut_mcGenS_zero, sigmaAut_mcGenS_zero, MulAut.one_apply]
  · rw [sq, MulAut.mul_apply, sigmaAut_mcBeta, map_inv, sigmaAut_mcBeta, inv_inv,
      MulAut.one_apply]

/-- `sigmaAut` is nontrivial for odd primes $p$. -/
theorem sigmaAut_ne_one {p m : ℕ} [Fact p.Prime] (hp : Odd p) : sigmaAut p m hp ≠ 1 := fun h ↦ by
  have hβ := congrArg (fun f : MulAut (MaximalClassPGroup p m) ↦ f (mcBeta p m)) h
  rw [sigmaAut_mcBeta, MulAut.one_apply] at hβ; exact false_of_mcBeta_inv_eq hp hβ

/-- `sigmaAut` and `tauAut` are distinct. -/
theorem sigmaAut_ne_tauAut {p m : ℕ} [Fact p.Prime] (hp : Odd p) :
    sigmaAut p m hp ≠ tauAut p m := fun h ↦ by
  have hβ := congrArg (fun f : MulAut (MaximalClassPGroup p m) ↦ f (mcBeta p m)) h
  rw [sigmaAut_mcBeta, tauAut_mcBeta] at hβ; exact false_of_mcBeta_inv_eq hp hβ

/-- `sigmaAut` and `tauAut` commute. -/
theorem commute_sigmaAut_tauAut (p m : ℕ) [Fact p.Prime] (hp : Odd p) :
    Commute (sigmaAut p m hp) (tauAut p m) := by
  refine mulAut_eq_of_eq_gen ?_ ?_
  · rw [MulAut.mul_apply, MulAut.mul_apply, tauAut_mcGenS_zero, map_inv, sigmaAut_mcGenS_zero,
      tauAut_mcGenS_zero]
  · rw [MulAut.mul_apply, MulAut.mul_apply, tauAut_mcBeta, sigmaAut_mcBeta, map_inv,
      tauAut_mcBeta]

/-- The subgroup $\langle \sigma, \tau \rangle \le \mathrm{Aut}(P)$. -/
def section5AutSubgroup (p m : ℕ) [Fact p.Prime] (hp : Odd p) :
    Subgroup (MulAut (MaximalClassPGroup p m)) :=
  Subgroup.closure {sigmaAut p m hp, tauAut p m}

/-- Explicit definition of `section5AutSubgroup p m hp`. -/
theorem section5AutSubgroup_def (p m : ℕ) [Fact p.Prime] (hp : Odd p) :
    section5AutSubgroup p m hp = Subgroup.closure {sigmaAut p m hp, tauAut p m} := by rfl

/-- Membership of `sigmaAut p m hp` in `section5AutSubgroup p m hp`. -/
theorem sigmaAut_mem_section5AutSubgroup (p m : ℕ) [Fact p.Prime] (hp : Odd p) :
    sigmaAut p m hp ∈ section5AutSubgroup p m hp :=
  Subgroup.subset_closure (Set.mem_insert _ _)

/-- Membership of `tauAut p m` in `section5AutSubgroup p m hp`. -/
theorem tauAut_mem_section5AutSubgroup (p m : ℕ) [Fact p.Prime] (hp : Odd p) :
    tauAut p m ∈ section5AutSubgroup p m hp :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

/-- Generator $\sigma$ in `section5AutSubgroup p m hp`. -/
def section5Sigma (p m : ℕ) [Fact p.Prime] (hp : Odd p) : ↥(section5AutSubgroup p m hp) :=
  ⟨sigmaAut p m hp, sigmaAut_mem_section5AutSubgroup p m hp⟩

/-- Coercion of `section5Sigma` to `MulAut` equals `sigmaAut`. -/
@[simp] theorem section5Sigma_coe (p m : ℕ) [Fact p.Prime] (hp : Odd p) :
    (section5Sigma p m hp).1 = sigmaAut p m hp := by rfl

/-- Generator $\tau$ in `section5AutSubgroup p m hp`. -/
def section5Tau (p m : ℕ) [Fact p.Prime] (hp : Odd p) : ↥(section5AutSubgroup p m hp) :=
  ⟨tauAut p m, tauAut_mem_section5AutSubgroup p m hp⟩

/-- Coercion of `section5Tau` to `MulAut` equals `tauAut`. -/
@[simp] theorem section5Tau_coe (p m : ℕ) [Fact p.Prime] (hp : Odd p) :
    (section5Tau p m hp).1 = tauAut p m := by rfl

/-- `section5Sigma p m hp` squares to $1$. -/
theorem section5Sigma_sq (p m : ℕ) [Fact p.Prime] (hp : Odd p) :
    section5Sigma p m hp ^ 2 = 1 :=
  Subtype.ext (by simp [sigmaAut_sq p m hp])

/-- `section5Tau p m hp` squares to $1$. -/
theorem section5Tau_sq (p m : ℕ) [Fact p.Prime] (hp : Odd p) :
    section5Tau p m hp ^ 2 = 1 :=
  Subtype.ext (by simp [tauAut_sq p m])

/-- `section5Sigma` and `section5Tau` commute. -/
theorem commute_section5Sigma_section5Tau (p m : ℕ) [Fact p.Prime] (hp : Odd p) :
    Commute (section5Sigma p m hp) (section5Tau p m hp) :=
  Subtype.ext (by simpa using (commute_sigmaAut_tauAut p m hp).eq)

private lemma pow_mod_two_eq_pow {G : Type*} [Monoid G] {u : G} (hu : u ^ 2 = 1) (n : ℕ) :
    u ^ (n % 2) = u ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, hu, one_pow, one_mul]

/-- Explicit isomorphism $\mathbb{Z}_2 \times \mathbb{Z}_2 \simeq^* \langle \sigma, \tau \rangle$
(Unnamed Lemma, lines 548–550). -/
noncomputable def section5AutMulEquiv (p m : ℕ) [Fact p.Prime] (hp : Odd p) :
    Multiplicative (ZMod 2 × ZMod 2) ≃* ↥(section5AutSubgroup p m hp) :=
  let s := section5Sigma p m hp; let t := section5Tau p m hp
  have hs2 : s ^ 2 = 1 := section5Sigma_sq p m hp
  have ht2 : t ^ 2 = 1 := section5Tau_sq p m hp
  have hcomm : Commute s t := commute_section5Sigma_section5Tau p m hp
  let φ : Multiplicative (ZMod 2 × ZMod 2) →* ↥(section5AutSubgroup p m hp) :=
    { toFun := fun z ↦ s ^ z.toAdd.1.val * t ^ z.toAdd.2.val, map_one' := by simp
      map_mul' := fun z₁ z₂ ↦ by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
        rw [ZMod.val_add, ZMod.val_add, pow_mod_two_eq_pow hs2, pow_mod_two_eq_pow ht2,
          pow_add, pow_add]
        calc s ^ z₁.toAdd.1.val * s ^ z₂.toAdd.1.val * (t ^ z₁.toAdd.2.val * t ^ z₂.toAdd.2.val)
          _ = s ^ z₁.toAdd.1.val * (s ^ z₂.toAdd.1.val * t ^ z₁.toAdd.2.val) *
                t ^ z₂.toAdd.2.val := by group
          _ = s ^ z₁.toAdd.1.val * (t ^ z₁.toAdd.2.val * s ^ z₂.toAdd.1.val) *
                t ^ z₂.toAdd.2.val := by
              rw [((hcomm.pow_left z₂.toAdd.1.val).pow_right z₁.toAdd.2.val).eq]
          _ = s ^ z₁.toAdd.1.val * t ^ z₁.toAdd.2.val *
                (s ^ z₂.toAdd.1.val * t ^ z₂.toAdd.2.val) := by group }
  MulEquiv.ofBijective φ
    ⟨by
      rw [injective_iff_map_eq_one]; intro z hz
      have ha : z.toAdd.1.val < 2 := ZMod.val_lt _; have hb : z.toAdd.2.val < 2 := ZMod.val_lt _
      have heq : (s ^ z.toAdd.1.val * t ^ z.toAdd.2.val).1 = 1 := congrArg Subtype.val hz
      interval_cases ha_val : z.toAdd.1.val <;> interval_cases hb_val : z.toAdd.2.val
      · apply Multiplicative.toAdd.injective; ext <;> exact ZMod.val_injective 2 (by simp [*])
      · simp only [pow_zero, one_mul, pow_one] at heq
        exact absurd heq (tauAut_ne_one hp)
      · simp only [pow_one, pow_zero, mul_one] at heq
        exact absurd heq (sigmaAut_ne_one hp)
      · simp only [pow_one] at heq
        exfalso
        have hβ := congrArg (fun f : MulAut (MaximalClassPGroup p m) ↦ f (mcBeta p m)) heq
        change sigmaAut p m hp (tauAut p m (mcBeta p m)) = mcBeta p m at hβ
        rw [tauAut_mcBeta, sigmaAut_mcBeta] at hβ; exact false_of_mcBeta_inv_eq hp hβ,
     by
      rintro ⟨x, hx⟩
      have hsub : section5AutSubgroup p m hp ≤
          φ.range.map (section5AutSubgroup p m hp).subtype := by
        conv_lhs => rw [section5AutSubgroup_def]
        rw [Subgroup.closure_le]; rintro y (rfl | rfl)
        · exact ⟨s, ⟨Multiplicative.ofAdd (1, 0), by simp [φ, s, t, ZMod.val_one]⟩, rfl⟩
        · exact ⟨t, ⟨Multiplicative.ofAdd (0, 1), by simp [φ, s, t, ZMod.val_one]⟩, rfl⟩
      rcases hsub hx with ⟨y, ⟨z, rfl⟩, hy⟩; exact ⟨z, Subtype.ext hy⟩⟩

/-- The automorphism subgroup $\langle \sigma, \tau \rangle \le \mathrm{Aut}(P)$ is a Klein
four-group (Unnamed Lemma, lines 548–550). -/
theorem isKleinFour_section5AutSubgroup (p m : ℕ) [Fact p.Prime] (hp : Odd p) :
    IsKleinFour ↥(section5AutSubgroup p m hp) :=
  MulEquiv.isKleinFour (section5AutMulEquiv p m hp)

end Papers.arxiv_2407_10388
