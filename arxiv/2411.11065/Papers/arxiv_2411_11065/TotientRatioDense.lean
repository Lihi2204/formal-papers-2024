module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karin Halupczok, Marvin Ohst, "Density
   properties of fractions with Euler's totient function", arXiv:2411.11065v1,
   https://arxiv.org/abs/2411.11065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Topology.Order.Real
public import Papers.arxiv_2411_11065.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserSchoenfeld
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.SumPrimeReciprocals

/-!
# Density of Euler Totient Ratios in the Non-Proportional Case

This module formalizes the dense case of Section 4 of Karin Halupczok and Marvin Ohst,
*"Density Properties of Fractions with Euler's Totient Function"* (arXiv:2411.11065),
under standard Lean axioms:

* the set `shiftedPhiRatioAPSet` of shifted totient ratios $\varphi(n + b) / \varphi(n + d)$
  over arithmetic progressions $n \equiv r \pmod{m}$ and its density in $(0, \infty)$ for
  $b \ne d$ (adapted from Schinzel's method via Mertens' product divergence, the Chinese
  remainder theorem, telescoping prime-tail bounds, and explicit $n$-th prime lower bounds);
* positivity and density in $(0, \infty)$ of `phiRatioSet a c b d`, the set of totient ratios
  $\varphi(an + b) / \varphi(cn + d)$, whenever $ad \ne bc$.

## Source correspondence

Corresponds to `PhiFractions_MO_KH_acceptedversion_for_Arxiv.tex`:
- Lemma `\label{Lem4.1}`: `shiftedPhiRatioAPSet`, `shiftedPhiRatioAPSet_subset_Ioi`,
  `shiftedPhiRatioAPSet_dense_Ioi`
- Theorem `\label{Thm4.2 dense case}`: `phiRatioSet_subset_Ioi`, `phiRatioSet_dense_Ioi_of_det_ne`
-/

@[expose] public section

namespace Papers.arxiv_2411_11065

open Filter Topology

/-! ### Shifted Totient Ratios in Arithmetic Progressions -/

section ShiftedAPDef

/-- The set of shifted totient ratios $\varphi(n + b) / \varphi(n + d)$ for positive integers
`n > max (-b) (-d)` satisfying `n ≡ r [ZMOD m]`. -/
def shiftedPhiRatioAPSet (m : ℕ) (b d r : ℤ) : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, 0 < n ∧ max (-(b : ℝ)) (-(d : ℝ)) < (n : ℝ) ∧ (n : ℤ) ≡ r [ZMOD m] ∧
    x = (((n : ℤ) + b).toNat.totient : ℝ) / (((n : ℤ) + d).toNat.totient : ℝ)}

/-- Unfolding identity for `shiftedPhiRatioAPSet`. -/
theorem shiftedPhiRatioAPSet_def (m : ℕ) (b d r : ℤ) :
    shiftedPhiRatioAPSet m b d r =
      {x : ℝ | ∃ n : ℕ, 0 < n ∧ max (-(b : ℝ)) (-(d : ℝ)) < (n : ℝ) ∧ (n : ℤ) ≡ r [ZMOD m] ∧
        x = (((n : ℤ) + b).toNat.totient : ℝ) / (((n : ℤ) + d).toNat.totient : ℝ)} :=
  rfl

/-- Membership characterization for `shiftedPhiRatioAPSet`. -/
@[simp]
theorem mem_shiftedPhiRatioAPSet_iff {m : ℕ} {b d r : ℤ} {x : ℝ} :
    x ∈ shiftedPhiRatioAPSet m b d r ↔
      ∃ n : ℕ, 0 < n ∧ max (-(b : ℝ)) (-(d : ℝ)) < (n : ℝ) ∧ (n : ℤ) ≡ r [ZMOD m] ∧
        x = (((n : ℤ) + b).toNat.totient : ℝ) / (((n : ℤ) + d).toNat.totient : ℝ) :=
  Iff.rfl

/-- Every element of `shiftedPhiRatioAPSet m b d r` is strictly positive. -/
theorem shiftedPhiRatioAPSet_subset_Ioi (m : ℕ) (b d r : ℤ) :
    shiftedPhiRatioAPSet m b d r ⊆ Set.Ioi 0 := by
  intro x hx
  rcases (mem_shiftedPhiRatioAPSet_iff).mp hx with ⟨n, _, hmax, _, rfl⟩
  have hb_real : (0 : ℝ) < ((n : ℤ) + b : ℤ) := by
    have h1 : -(b : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hmax
    push_cast; linarith
  have hd_real : (0 : ℝ) < ((n : ℤ) + d : ℤ) := by
    have h2 : -(d : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hmax
    push_cast; linarith
  have hb_pos : 0 < ((n : ℤ) + b).toNat := Int.lt_toNat.mpr (by exact_mod_cast hb_real)
  have hd_pos : 0 < ((n : ℤ) + d).toNat := Int.lt_toNat.mpr (by exact_mod_cast hd_real)
  exact div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hb_pos))
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd_pos))

end ShiftedAPDef

/-! ### Auxiliary Prime-Block, Telescoping, and CRT Lemmas -/

section AuxHelpers

private lemma nthPrime_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma nthPrime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma nthPrime_pos (i : ℕ) : 0 < Nat.nth Nat.Prime i :=
  (nthPrime_prime i).pos

private lemma one_sub_inv_pos_of_prime {p : ℕ} (hp : p.Prime) :
    (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  linarith

private lemma totient_div_self_eq_prod {n : ℕ} (hn : 0 < n) :
    (n.totient : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have hq : ((n.totient : ℚ) : ℝ) =
      (((n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) :=
    congrArg (Rat.cast (K := ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at hq
  exact (div_eq_iff (Nat.cast_ne_zero.mpr hn.ne')).mpr (by linarith)

private lemma prod_nthPrime_pos (S : Finset ℕ) : 0 < ∏ i ∈ S, Nat.nth Nat.Prime i :=
  Finset.prod_pos fun i _ ↦ nthPrime_pos i

private lemma primeFactors_prod_nthPrime (S : Finset ℕ) :
    (∏ i ∈ S, Nat.nth Nat.Prime i).primeFactors = S.image (Nat.nth Nat.Prime) := by
  have hpos : 0 < ∏ i ∈ S, Nat.nth Nat.Prime i := prod_nthPrime_pos S
  ext p
  simp only [Nat.mem_primeFactors, ne_eq, hpos.ne', not_false_eq_true, and_true, Finset.mem_image]
  constructor
  · rintro ⟨hp, hdvd⟩
    rcases (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd with ⟨i, hi, hpi⟩
    exact ⟨i, hi, ((nthPrime_prime i).dvd_iff_eq hp.ne_one).mp hpi⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨nthPrime_prime i, Finset.dvd_prod_of_mem _ hi⟩

private lemma totient_div_prod_nthPrime (S : Finset ℕ) :
    ((∏ i ∈ S, Nat.nth Nat.Prime i).totient : ℝ) /
        ((∏ i ∈ S, Nat.nth Nat.Prime i : ℕ) : ℝ) =
      ∏ i ∈ S, (1 - (Nat.nth Nat.Prime i : ℝ)⁻¹) := by
  rw [totient_div_self_eq_prod (prod_nthPrime_pos S), primeFactors_prod_nthPrime,
    Finset.prod_image (fun _ _ _ _ h ↦ nthPrime_strictMono.injective h)]

private lemma coprime_of_disjoint_primeFactors {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hdisj : Disjoint a.primeFactors b.primeFactors) : a.Coprime b := by
  refine Nat.coprime_of_dvd' fun p hp hpa hpb ↦ ?_
  have hmemA : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha.ne'⟩
  have hmemB : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpb, hb.ne'⟩
  exact False.elim (Finset.disjoint_left.mp hdisj hmemA hmemB)

private lemma tendsto_prod_Ico_one_sub_inv_nthPrime (a : ℕ) :
    Tendsto (fun k ↦ ∏ i ∈ Finset.Ico a (a + k), (1 - (Nat.nth Nat.Prime i : ℝ)⁻¹))
      atTop (nhds 0) := by
  have htop_le :
      Tendsto (fun n ↦ ∏ p ∈ Nat.primesLE n, (1 - (p : ℝ)⁻¹)⁻¹) atTop atTop := by
    simpa using Nat.tendsto_prod_primesLE_filter_notMem_one_sub_inv_inv_atTop (∅ : Finset ℕ)
  have htop_range :
      Tendsto (fun k ↦ ∏ i ∈ Finset.range k, (1 - (Nat.nth Nat.Prime i : ℝ)⁻¹)⁻¹)
        atTop atTop :=
    Nat.tendsto_prod_primesLE_iff.mp htop_le
  have hzero_range :
      Tendsto (fun k ↦ ∏ i ∈ Finset.range k, (1 - (Nat.nth Nat.Prime i : ℝ)⁻¹))
        atTop (nhds 0) := by
    refine htop_range.inv_tendsto_atTop.congr fun k ↦ ?_
    change (∏ i ∈ Finset.range k, (1 - (Nat.nth Nat.Prime i : ℝ)⁻¹)⁻¹)⁻¹ = _
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ inv_inv _
  have hshift :
      Tendsto (fun k ↦ ∏ i ∈ Finset.range (a + k), (1 - (Nat.nth Nat.Prime i : ℝ)⁻¹))
        atTop (nhds 0) := by
    simpa [Function.comp_def, Nat.add_comm] using hzero_range.comp (tendsto_add_atTop_nat a)
  set c : ℝ := ∏ i ∈ Finset.range a, (1 - (Nat.nth Nat.Prime i : ℝ)⁻¹)
  have hc_pos : 0 < c := Finset.prod_pos fun i _ ↦ one_sub_inv_pos_of_prime (nthPrime_prime i)
  have hdiv :
      Tendsto (fun k ↦
          (∏ i ∈ Finset.range (a + k), (1 - (Nat.nth Nat.Prime i : ℝ)⁻¹)) / c)
        atTop (nhds 0) := by
    simpa using hshift.div_const c
  refine hdiv.congr fun k ↦ ?_
  have hunion : Finset.range (a + k) = Finset.range a ∪ Finset.Ico a (a + k) := by
    ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a (a + k)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  rw [hunion, Finset.prod_union hdisj, mul_div_cancel_left₀ _ hc_pos.ne']

private lemma prod_telescoping_div (P : ℝ) (hP : 0 < P) (s : ℕ) :
    ∏ i ∈ Finset.range s, ((P + (i : ℝ)) / (P + (i : ℝ) + 1)) = P / (P + (s : ℝ)) := by
  induction s with
  | zero => simp [div_self hP.ne']
  | succ s ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : P + (s : ℝ) ≠ 0 := by positivity
    have h2 : P + ((s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma prod_one_sub_inv_ge_of_card_le {U : Finset ℕ} {P M : ℕ} (hP : 0 < P)
    (hU : ∀ p ∈ U, P < p) (hcard : U.card ≤ M) :
    (P : ℝ) / ((P : ℝ) + (M : ℝ)) ≤ ∏ p ∈ U, (1 - (p : ℝ)⁻¹) := by
  set s : ℕ := U.card
  let u : Fin s ↪o ℕ := U.orderEmbOfFin rfl
  have hu_ge : ∀ (n : ℕ) (hn : n < s), P + n + 1 ≤ u ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro h0
      have hlt : P < u ⟨0, h0⟩ := hU _ (U.orderEmbOfFin_mem rfl ⟨0, h0⟩)
      omega
    | succ n ih =>
      intro hn1
      have hn : n < s := Nat.lt_of_succ_lt hn1
      have hlt : u ⟨n, hn⟩ < u ⟨n + 1, hn1⟩ := u.strictMono (Nat.lt_succ_self n)
      have hprev := ih hn
      omega
  have hbij : ∏ p ∈ U, (1 - (p : ℝ)⁻¹) = ∏ i : Fin s, (1 - (u i : ℝ)⁻¹) := by
    symm
    refine Finset.prod_nbij (fun i : Fin s ↦ u i)
      (fun i _ ↦ U.orderEmbOfFin_mem rfl i) (fun _ _ _ _ hij ↦ u.injective hij) ?_
      (fun _ _ ↦ rfl)
    intro p hp
    have hmem : p ∈ Set.range u := by rw [Finset.range_orderEmbOfFin]; exact hp
    rcases hmem with ⟨i, rfl⟩
    exact ⟨i, Finset.mem_univ i, rfl⟩
  have hprod_ge :
      ∏ i : Fin s, (((P : ℝ) + ((i : ℕ) : ℝ)) / ((P : ℝ) + ((i : ℕ) : ℝ) + 1)) ≤
        ∏ i : Fin s, (1 - (u i : ℝ)⁻¹) := by
    refine Finset.prod_le_prod₀ (fun i _ ↦ by positivity) (fun i _ ↦ ?_)
    have hle : (P : ℝ) + ((i : ℕ) : ℝ) + 1 ≤ (u i : ℝ) := by exact_mod_cast hu_ge i.1 i.2
    have hpos : (0 : ℝ) < (P : ℝ) + ((i : ℕ) : ℝ) + 1 := by positivity
    have hinv : (u i : ℝ)⁻¹ ≤ ((P : ℝ) + ((i : ℕ) : ℝ) + 1)⁻¹ := inv_anti₀ hpos hle
    have heq :
        ((P : ℝ) + ((i : ℕ) : ℝ)) / ((P : ℝ) + ((i : ℕ) : ℝ) + 1) =
          1 - ((P : ℝ) + ((i : ℕ) : ℝ) + 1)⁻¹ := by
      field_simp; ring
    linarith
  have hfin_eq :
      ∏ i : Fin s, (((P : ℝ) + ((i : ℕ) : ℝ)) / ((P : ℝ) + ((i : ℕ) : ℝ) + 1)) =
        ∏ i ∈ Finset.range s, (((P : ℝ) + (i : ℝ)) / ((P : ℝ) + (i : ℝ) + 1)) := by
    simpa using Fin.prod_univ_eq_prod_range
      (fun i : ℕ ↦ ((P : ℝ) + (i : ℝ)) / ((P : ℝ) + (i : ℝ) + 1)) s
  have htele : (P : ℝ) / ((P : ℝ) + (s : ℝ)) ≤ ∏ p ∈ U, (1 - (p : ℝ)⁻¹) := by
    rw [hbij, ← prod_telescoping_div (P : ℝ) (Nat.cast_pos.mpr hP) s, ← hfin_eq]
    exact hprod_ge
  have hsm : (s : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard
  exact le_trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg P) (by positivity) (by linarith)) htele

private lemma prod_one_sub_inv_le_one {U : Finset ℕ} (hU : ∀ p ∈ U, 1 ≤ p) :
    ∏ p ∈ U, (1 - (p : ℝ)⁻¹) ≤ 1 := by
  refine Finset.prod_le_one₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hU p hp
    linarith [inv_le_one_of_one_le₀ hp1]
  · have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
    linarith

private lemma prod_primes_dvd_of_subset {U : Finset ℕ} {y : ℕ}
    (hU : ∀ p ∈ U, p.Prime ∧ p ∣ y) : ∏ p ∈ U, p ∣ y := by
  induction U using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons]
    have ha := hU a (Finset.mem_cons_self a s)
    have hs : ∏ p ∈ s, p ∣ y := ih fun p hp ↦ hU p (Finset.mem_cons_of_mem hp)
    have hcop : a.Coprime (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes ha.1 (hU q (Finset.mem_cons_of_mem hq)).1).mpr
          (fun hEq ↦ has (hEq ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd ha.2 hs

private lemma card_large_primeFactors_lt {y P M : ℕ} (hy : 0 < y) (hP : 1 ≤ P) (hM : 1 ≤ M)
    (hy_le : y ≤ P ^ M) :
    (y.primeFactors.filter (fun p ↦ P < p)).card < M := by
  set U := y.primeFactors.filter (fun p ↦ P < p)
  by_contra hnot
  have hge : M ≤ U.card := Nat.le_of_not_lt hnot
  have hU_pos : 0 < U.card := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hge
  have hdvd : ∏ p ∈ U, p ∣ y := prod_primes_dvd_of_subset fun p hp ↦
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp),
      Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)⟩
  have hprod_le_y : ∏ p ∈ U, p ≤ y := Nat.le_of_dvd hy hdvd
  have hpow_le : (P + 1) ^ U.card ≤ ∏ p ∈ U, p := by
    calc
      (P + 1) ^ U.card = ∏ _p ∈ U, (P + 1) := by simp
      _ ≤ ∏ p ∈ U, p := Finset.prod_le_prod fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hstrict : P ^ U.card < (P + 1) ^ U.card :=
    Nat.pow_lt_pow_left (Nat.lt_succ_self P) hU_pos.ne'
  have hpow_mono : P ^ M ≤ P ^ U.card := Nat.pow_le_pow_right hP hge
  omega

private lemma tendsto_nthPrime_div_add (h : ℕ) (ℓ : ℕ → ℕ) :
    Tendsto
      (fun k ↦
        (Nat.nth Nat.Prime (h + k + ℓ k - 1) : ℝ) /
          ((Nat.nth Nat.Prime (h + k + ℓ k - 1) : ℝ) + ((k + ℓ k : ℕ) : ℝ)))
      atTop (nhds 1) := by
  have hRS := Nat.hasRosserSchoenfeldNthPrimeLowerBound_iff.mp
    Nat.hasRosserSchoenfeldNthPrimeLowerBound_one_eighth
  have hratio_zero :
      Tendsto (fun k ↦ ((k + ℓ k : ℕ) : ℝ) / (Nat.nth Nat.Prime (h + k + ℓ k - 1) : ℝ))
        atTop (nhds 0) := by
    have hlog_top : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hupper : Tendsto (fun k : ℕ ↦ (8 : ℝ) / Real.log (k : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    refine eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩
    set N : ℕ := h + k + ℓ k
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlogk_pos : 0 < Real.log (k : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hlog_le : Real.log (k : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hk_pos (by exact_mod_cast (by omega : k ≤ N))
    have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlogk_pos hlog_le
    have hlb_raw := hRS (N - 1)
    have hcastN : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      have : N - 1 + 1 = N := by omega
      exact_mod_cast this
    rw [hcastN] at hlb_raw
    have hnum_le : ((k + ℓ k : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : k + ℓ k ≤ N)
    calc
      ((k + ℓ k : ℕ) : ℝ) / (Nat.nth Nat.Prime (N - 1) : ℝ)
          ≤ (N : ℝ) / ((1 / 8 : ℝ) * (N : ℝ) * Real.log (N : ℝ)) :=
            div_le_div₀ hN_pos.le hnum_le (by positivity) hlb_raw
      _ = 8 / Real.log (N : ℝ) := by field_simp
      _ ≤ 8 / Real.log (k : ℝ) := div_le_div_of_nonneg_left (by norm_num) hlogk_pos hlog_le
  have h1 :
      Tendsto
        (fun k ↦ (1 + ((k + ℓ k : ℕ) : ℝ) / (Nat.nth Nat.Prime (h + k + ℓ k - 1) : ℝ))⁻¹)
        atTop (nhds 1) := by
    have hadd :
        Tendsto
          (fun k ↦ 1 + ((k + ℓ k : ℕ) : ℝ) / (Nat.nth Nat.Prime (h + k + ℓ k - 1) : ℝ))
          atTop (nhds (1 + 0)) := tendsto_const_nhds.add hratio_zero
    simpa using hadd.inv₀ (by norm_num)
  refine h1.congr fun k ↦ ?_
  have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime (h + k + ℓ k - 1) : ℝ) :=
    Nat.cast_pos.mpr (nthPrime_pos _)
  have hden_pos :
      (0 : ℝ) < (Nat.nth Nat.Prime (h + k + ℓ k - 1) : ℝ) + ((k + ℓ k : ℕ) : ℝ) := by
    positivity
  field_simp

private lemma totient_div_mul_block_eq {F y h N : ℕ} {I₁ I₂ : Finset ℕ}
    (hF : 0 < F) (hy : 0 < y) (hN : 1 ≤ N)
    (hF_pf : F.primeFactors = (Finset.range h).image (Nat.nth Nat.Prime))
    (hdisj_F1 : Disjoint (Finset.range h) I₁)
    (hcover : Finset.range h ∪ I₁ ∪ I₂ = Finset.range N)
    (hyB : y.Coprime (∏ i ∈ I₂, Nat.nth Nat.Prime i)) :
    let A := ∏ i ∈ I₁, Nat.nth Nat.Prime i
    let P := Nat.nth Nat.Prime (N - 1)
    ((A * y).totient : ℝ) / ((A * y : ℕ) : ℝ) =
      ((gammaPart F y).totient : ℝ) / (gammaPart F y : ℝ) *
        ((A.totient : ℝ) / (A : ℝ)) *
        ∏ p ∈ y.primeFactors.filter (fun p ↦ P < p), (1 - (p : ℝ)⁻¹) := by
  intro A P
  have hA_pos : 0 < A := prod_nthPrime_pos I₁
  have hAy_pos : 0 < A * y := Nat.mul_pos hA_pos hy
  have hA_pf : A.primeFactors = I₁.image (Nat.nth Nat.Prime) := primeFactors_prod_nthPrime I₁
  set U := y.primeFactors.filter (fun p ↦ P < p)
  have hP_range : ∀ p : ℕ, p.Prime →
      (p ≤ P ↔ p ∈ (Finset.range N).image (Nat.nth Nat.Prime)) := by
    intro p hp
    have hEqN : Nat.primeCounting P = N := by
      change Nat.primeCounting (Nat.nth Nat.Prime (N - 1)) = N
      rw [Nat.primeCounting_nth_prime]
      omega
    have hmem_le : p ∈ Nat.primesLE P ↔ p ≤ P := by simp [Nat.mem_primesLE, hp]
    rw [← hmem_le, Nat.primesLE_eq_image_nth, hEqN]
  have hgp_pf : (gammaPart F y).primeFactors = y.primeFactors.filter (fun p ↦ p ∣ F) := by
    rw [gammaPart_primeFactors]; ext p; simp [Int.natCast_dvd_natCast]
  have hgp_sub_F : (gammaPart F y).primeFactors ⊆ (Finset.range h).image (Nat.nth Nat.Prime) := by
    intro p hp
    rw [hgp_pf, Finset.mem_filter] at hp
    rw [← hF_pf]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp.1, hp.2, hF.ne'⟩
  have hdisj_gpA : Disjoint (gammaPart F y).primeFactors A.primeFactors := by
    rw [hA_pf]
    refine Disjoint.mono_left hgp_sub_F ?_
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨j, hj, hij⟩
    have hEq : j = i := nthPrime_strictMono.injective hij
    exact Finset.disjoint_left.mp hdisj_F1 hi (hEq ▸ hj)
  have hdisj_gpA_U : Disjoint ((gammaPart F y).primeFactors ∪ A.primeFactors) U := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hp_gt : P < p := (Finset.mem_filter.mp hp2).2
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp2).1
    have hsub : (Finset.range h ∪ I₁) ⊆ Finset.range N := by
      rw [← hcover]; exact Finset.subset_union_left
    have hp_in_N : p ∈ (Finset.range N).image (Nat.nth Nat.Prime) := by
      rcases Finset.mem_union.mp hp1 with hp_gp | hp_A
      · rcases Finset.mem_image.mp (hgp_sub_F hp_gp) with ⟨i, hi, rfl⟩
        exact Finset.mem_image_of_mem _ (hsub (Finset.mem_union_left _ hi))
      · rw [hA_pf] at hp_A
        rcases Finset.mem_image.mp hp_A with ⟨i, hi, rfl⟩
        exact Finset.mem_image_of_mem _ (hsub (Finset.mem_union_right _ hi))
    have hp_le : p ≤ P := (hP_range p hpp).mpr hp_in_N
    omega
  have hpf_eq :
      (A * y).primeFactors = (gammaPart F y).primeFactors ∪ A.primeFactors ∪ U := by
    rw [Nat.primeFactors_mul hA_pos.ne' hy.ne']
    ext p
    simp only [Finset.mem_union, hgp_pf, Finset.mem_filter, U]
    constructor
    · rintro (hpA | hpy)
      · exact Or.inl (Or.inr hpA)
      · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpy
        by_cases hgt : P < p
        · exact Or.inr ⟨hpy, hgt⟩
        · have hp_in_N : p ∈ (Finset.range N).image (Nat.nth Nat.Prime) :=
            (hP_range p hpp).mp (Nat.le_of_not_lt hgt)
          rcases Finset.mem_image.mp hp_in_N with ⟨i, hiN, rfl⟩
          rw [← hcover] at hiN
          rcases Finset.mem_union.mp hiN with hiF1 | hi2
          · rcases Finset.mem_union.mp hiF1 with hiF | hi1
            · left; left
              refine ⟨hpy, Nat.dvd_of_mem_primeFactors ?_⟩
              rw [hF_pf]; exact Finset.mem_image_of_mem _ hiF
            · left; right; rw [hA_pf]; exact Finset.mem_image_of_mem _ hi1
          · exfalso
            have hdvd_y : Nat.nth Nat.Prime i ∣ y := Nat.dvd_of_mem_primeFactors hpy
            have hdvd_B : Nat.nth Nat.Prime i ∣ ∏ j ∈ I₂, Nat.nth Nat.Prime j :=
              Finset.dvd_prod_of_mem _ hi2
            have hdvd_one : Nat.nth Nat.Prime i ∣ 1 := by
              rw [← hyB.gcd_eq_one]; exact Nat.dvd_gcd hdvd_y hdvd_B
            exact (nthPrime_prime i).not_dvd_one hdvd_one
    · rintro ((⟨hpy, _⟩ | hpA) | ⟨hpy, _⟩)
      · exact Or.inr hpy
      · exact Or.inl hpA
      · exact Or.inr hpy
  rw [totient_div_self_eq_prod hAy_pos, hpf_eq, Finset.prod_union hdisj_gpA_U,
    Finset.prod_union hdisj_gpA, ← totient_div_self_eq_prod (gammaPart_pos F y),
    ← totient_div_self_eq_prod hA_pos]

private lemma totient_div_gammaPart_eq_of_gcd_eq {F y g : ℕ} (hy : 0 < y) (hg : 0 < g)
    (h : y.gcd F = g) :
    ((gammaPart F y).totient : ℝ) / (gammaPart F y : ℝ) = (g.totient : ℝ) / (g : ℝ) := by
  have hpf : (gammaPart F y).primeFactors = g.primeFactors := by
    rw [gammaPart_primeFactors]
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Int.natAbs_natCast,
      Int.natCast_dvd_natCast, ne_eq]
    constructor
    · rintro ⟨⟨hp, hpy, _⟩, hpF⟩
      exact ⟨hp, h ▸ Nat.dvd_gcd hpy hpF, hg.ne'⟩
    · rintro ⟨hp, hpg, _⟩
      rw [← h] at hpg
      exact ⟨⟨hp, dvd_trans hpg (Nat.gcd_dvd_left y F), hy.ne'⟩,
        dvd_trans hpg (Nat.gcd_dvd_right y F)⟩
  rw [totient_div_self_eq_prod (gammaPart_pos F y), totient_div_self_eq_prod hg, hpf]

private lemma exists_crt_in_interval {F A B : ℕ} (hF : 0 < F) (hA : 0 < A) (hB : 0 < B)
    (hFA : F.Coprime A) (hFB : F.Coprime B) (hAB : A.Coprime B) (rF rA rB : ℤ) :
    ∃ n : ℕ, F * A * B < n ∧ n ≤ 2 * (F * A * B) ∧
      (n : ℤ) ≡ rF [ZMOD F] ∧ (n : ℤ) ≡ rA [ZMOD A] ∧ (n : ℤ) ≡ rB [ZMOD B] := by
  set aF : ℕ := (rF % (F : ℤ)).toNat
  set aA : ℕ := (rA % (A : ℤ)).toNat
  set aB : ℕ := (rB % (B : ℤ)).toNat
  have haF : (aF : ℤ) = rF % (F : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg rF (Int.natCast_ne_zero.mpr hF.ne'))
  have haA : (aA : ℤ) = rA % (A : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg rA (Int.natCast_ne_zero.mpr hA.ne'))
  have haB : (aB : ℤ) = rB % (B : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg rB (Int.natCast_ne_zero.mpr hB.ne'))
  let c₁ := Nat.chineseRemainder hFA aF aA
  have hFAB : (F * A).Coprime B := hFB.mul_left hAB
  let c₂ := Nat.chineseRemainder hFAB c₁.val aB
  have hc₂_lt : c₂.val < F * A * B :=
    Nat.chineseRemainder_lt_mul hFAB c₁.val aB (Nat.mul_pos hF hA).ne' hB.ne'
  set M : ℕ := F * A * B
  have hM : 0 < M := Nat.mul_pos (Nat.mul_pos hF hA) hB
  let n : ℕ := if c₂.val = 0 then 2 * M else M + c₂.val
  have hn_gt : M < n := by dsimp only [n]; split_ifs <;> omega
  have hn_le : n ≤ 2 * M := by dsimp only [n]; split_ifs <;> omega
  have hn_modM : n ≡ c₂.val [MOD M] := by
    dsimp only [n]
    split_ifs with h0
    · rw [h0]; exact Nat.modEq_zero_iff_dvd.mpr ⟨2, by ring⟩
    · have hadd := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl M)).add_right c₂.val
      rwa [zero_add] at hadd
  have hn_modFA : n ≡ c₁.val [MOD F * A] := (hn_modM.of_mul_right B).trans c₂.property.1
  have hn_modF : (n : ℤ) ≡ rF [ZMOD F] := by
    have h1 : (n : ℤ) ≡ (aF : ℤ) [ZMOD F] :=
      Int.natCast_modEq_iff.mpr ((hn_modFA.of_mul_right A).trans c₁.property.1)
    rw [haF] at h1
    exact h1.trans (Int.mod_modEq rF (F : ℤ))
  have hn_modA : (n : ℤ) ≡ rA [ZMOD A] := by
    have h1 : (n : ℤ) ≡ (aA : ℤ) [ZMOD A] :=
      Int.natCast_modEq_iff.mpr ((hn_modFA.of_mul_left F).trans c₁.property.2)
    rw [haA] at h1
    exact h1.trans (Int.mod_modEq rA (A : ℤ))
  have hn_modB : (n : ℤ) ≡ rB [ZMOD B] := by
    have h1 : (n : ℤ) ≡ (aB : ℤ) [ZMOD B] :=
      Int.natCast_modEq_iff.mpr ((hn_modM.of_mul_left (F * A)).trans c₂.property.2)
    rw [haB] at h1
    exact h1.trans (Int.mod_modEq rB (B : ℤ))
  exact ⟨n, hn_gt, hn_le, hn_modF, hn_modA, hn_modB⟩

private lemma tendsto_add_div_add_of_atTop {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (b d : ℤ) :
    Tendsto (fun k ↦ ((n k : ℝ) + (b : ℝ)) / ((n k : ℝ) + (d : ℝ))) atTop (nhds 1) := by
  have hn_real : Tendsto (fun k ↦ (n k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hnum : Tendsto (fun k ↦ (1 : ℝ) + (b : ℝ) / (n k : ℝ)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hn_real)
  have hden : Tendsto (fun k ↦ (1 : ℝ) + (d : ℝ) / (n k : ℝ)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hn_real)
  have hdiv :
      Tendsto (fun k ↦ ((1 : ℝ) + (b : ℝ) / (n k : ℝ)) / ((1 : ℝ) + (d : ℝ) / (n k : ℝ)))
        atTop (nhds 1) := by
    simpa [Pi.div_def] using hnum.div hden one_ne_zero
  refine hdiv.congr' ?_
  filter_upwards [hn_real.eventually_gt_atTop (max 0 (-(d : ℝ)))] with k hk
  have hn_pos : (0 : ℝ) < (n k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
  have hnd_pos : (0 : ℝ) < (n k : ℝ) + (d : ℝ) := by
    linarith [lt_of_le_of_lt (le_max_right _ _) hk]
  field_simp

private lemma mul_le_mul_of_crt_upper {F A B n y : ℕ} {d : ℤ}
    (hA : 0 < A) (hB : 0 < B) (hA_big : 2 * F + 1 ≤ A) (hAB_d : d ≤ (A : ℤ) * (B : ℤ))
    (hn_le : n ≤ 2 * (F * A * B)) (hAy : (A : ℤ) * (y : ℤ) = (n : ℤ) + d) :
    y ≤ A * B := by
  have hn_int : (n : ℤ) ≤ 2 * ((F : ℤ) * (A : ℤ) * (B : ℤ)) := by exact_mod_cast hn_le
  have hA_int : 2 * (F : ℤ) + 1 ≤ (A : ℤ) := by exact_mod_cast hA_big
  have hAB_pos : (0 : ℤ) < (A : ℤ) * (B : ℤ) :=
    mul_pos (Int.natCast_pos.mpr hA) (Int.natCast_pos.mpr hB)
  have hy_int : (A : ℤ) * (y : ℤ) ≤ (A : ℤ) * ((A : ℤ) * (B : ℤ)) := by nlinarith
  have hy_le : (y : ℤ) ≤ (A : ℤ) * (B : ℤ) :=
    le_of_mul_le_mul_left hy_int (Int.natCast_pos.mpr hA)
  exact_mod_cast hy_le

private lemma coprime_of_linear_diff_dvd {F A B x y : ℕ} {diff : ℤ}
    (hdiff_dvd : diff.natAbs ∣ F) (hFA : F.Coprime A)
    (heq : (A : ℤ) * (y : ℤ) - (B : ℤ) * (x : ℤ) = diff) :
    x.Coprime A := by
  refine Nat.coprime_of_dvd' fun p hp hpx hpA ↦ ?_
  have hp_diff : (p : ℤ) ∣ diff := by
    rw [← heq]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpA) _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpx) _)
  have hp_F : p ∣ F := dvd_trans (Int.natCast_dvd.mp hp_diff) hdiff_dvd
  have hp_one : p ∣ 1 := by
    rw [← hFA.gcd_eq_one]
    exact Nat.dvd_gcd hp_F hpA
  exact False.elim (hp.not_dvd_one hp_one)

private lemma gcd_cancel_of_mul_modEq {F A y g : ℕ}
    (hFA : F.Coprime A) (hgF : g ∣ F) (hmod : (A : ℤ) * (y : ℤ) ≡ (g : ℤ) [ZMOD F]) :
    y.gcd F = g := by
  have h1 := int_gcd_eq_of_modEq hmod
  rw [← Nat.cast_mul, Int.gcd, Int.gcd, Int.natAbs_natCast, Int.natAbs_natCast,
    Int.natAbs_natCast, Nat.gcd_eq_left hgF] at h1
  rwa [hFA.symm.gcd_mul_left_cancel y] at h1

private lemma exists_prime_block_seq (h : ℕ) {z' : ℝ} (hz' : 0 < z') :
    let A : ℕ → ℕ := fun k ↦ ∏ i ∈ Finset.Ico h (h + k), Nat.nth Nat.Prime i
    ∃ ℓ : ℕ → ℕ,
      let B : ℕ → ℕ := fun k ↦ ∏ i ∈ Finset.Ico (h + k) (h + k + ℓ k), Nat.nth Nat.Prime i
      Tendsto A atTop atTop ∧ Tendsto B atTop atTop ∧
        Tendsto (fun k ↦ (((B k).totient : ℝ) / (B k : ℝ)) /
          (((A k).totient : ℝ) / (A k : ℝ))) atTop (nhds z') := by
  classical
  intro A
  have hA_pos : ∀ k, 0 < A k := fun k ↦ prod_nthPrime_pos _
  have hA_ratio_eq : ∀ k,
      ((A k).totient : ℝ) / (A k : ℝ) =
        ∏ i ∈ Finset.Ico h (h + k), (1 - (Nat.nth Nat.Prime i : ℝ)⁻¹) := fun _ ↦
    totient_div_prod_nthPrime _
  have hA_ratio_pos : ∀ k, (0 : ℝ) < ((A k).totient : ℝ) / (A k : ℝ) := fun k ↦
    div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (hA_pos k))) (Nat.cast_pos.mpr (hA_pos k))
  have hA_ratio_zero : Tendsto (fun k ↦ ((A k).totient : ℝ) / (A k : ℝ)) atTop (nhds 0) := by
    simpa only [hA_ratio_eq] using tendsto_prod_Ico_one_sub_inv_nthPrime h
  have hℓ_ex : ∀ k, ∃ l : ℕ,
      ∏ i ∈ Finset.Ico (h + k) (h + k + l), (1 - (Nat.nth Nat.Prime i : ℝ)⁻¹) <
        z' * (((A k).totient : ℝ) / (A k : ℝ)) := by
    intro k
    have hlt := (tendsto_order.mp (tendsto_prod_Ico_one_sub_inv_nthPrime (h + k))).2
      (z' * (((A k).totient : ℝ) / (A k : ℝ))) (mul_pos hz' (hA_ratio_pos k))
    rcases eventually_atTop.mp hlt with ⟨l, hl⟩
    exact ⟨l, hl l le_rfl⟩
  let ℓ : ℕ → ℕ := fun k ↦ Nat.find (hℓ_ex k)
  let B : ℕ → ℕ := fun k ↦ ∏ i ∈ Finset.Ico (h + k) (h + k + ℓ k), Nat.nth Nat.Prime i
  have hB_pos : ∀ k, 0 < B k := fun k ↦ prod_nthPrime_pos _
  have hB_ratio_eq : ∀ k,
      ((B k).totient : ℝ) / (B k : ℝ) =
        ∏ i ∈ Finset.Ico (h + k) (h + k + ℓ k), (1 - (Nat.nth Nat.Prime i : ℝ)⁻¹) := fun _ ↦
    totient_div_prod_nthPrime _
  have hℓ_lt : ∀ k, ((B k).totient : ℝ) / (B k : ℝ) < z' * (((A k).totient : ℝ) / (A k : ℝ)) :=
    fun k ↦ by rw [hB_ratio_eq]; exact Nat.find_spec (hℓ_ex k)
  have hℓ_min : ∀ k l, l < ℓ k →
      z' * (((A k).totient : ℝ) / (A k : ℝ)) ≤
        ∏ i ∈ Finset.Ico (h + k) (h + k + l), (1 - (Nat.nth Nat.Prime i : ℝ)⁻¹) := fun k l hl ↦
    le_of_not_gt (Nat.find_min (hℓ_ex k) hl)
  have hℓ_pos : ∀ᶠ k in atTop, 1 ≤ ℓ k := by
    have ht : Tendsto (fun k ↦ z' * (((A k).totient : ℝ) / (A k : ℝ))) atTop (nhds 0) := by
      simpa using hA_ratio_zero.const_mul z'
    filter_upwards [(tendsto_order.mp ht).2 1 zero_lt_one] with k hk
    by_contra hnot
    have h0 : ℓ k = 0 := by omega
    have hspec := hℓ_lt k
    rw [hB_ratio_eq, h0] at hspec
    simp at hspec
    linarith
  have hA_atTop : Tendsto A atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_sub_atTop_nat 1)
    refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hmem : h + k - 1 ∈ Finset.Ico h (h + k) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hdiv : Nat.nth Nat.Prime (h + k - 1) ≤ A k :=
      Nat.le_of_dvd (hA_pos k) (Finset.dvd_prod_of_mem _ hmem)
    have hle1 : k - 1 ≤ h + k - 1 := by omega
    have hle2 : h + k - 1 ≤ Nat.nth Nat.Prime (h + k - 1) := nthPrime_strictMono.id_le _
    exact le_trans hle1 (le_trans hle2 hdiv)
  have hB_atTop : Tendsto B atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [hℓ_pos] with k hk
    have hmem : h + k + ℓ k - 1 ∈ Finset.Ico (h + k) (h + k + ℓ k) :=
      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hdiv : Nat.nth Nat.Prime (h + k + ℓ k - 1) ≤ B k :=
      Nat.le_of_dvd (hB_pos k) (Finset.dvd_prod_of_mem _ hmem)
    have hle1 : k ≤ h + k + ℓ k - 1 := by omega
    have hle2 : h + k + ℓ k - 1 ≤ Nat.nth Nat.Prime (h + k + ℓ k - 1) :=
      nthPrime_strictMono.id_le _
    exact le_trans hle1 (le_trans hle2 hdiv)
  have hBA_tendsto :
      Tendsto (fun k ↦ (((B k).totient : ℝ) / (B k : ℝ)) / (((A k).totient : ℝ) / (A k : ℝ)))
        atTop (nhds z') := by
    have hp_top : Tendsto (fun k ↦ (Nat.nth Nat.Prime (h + k + ℓ k - 1) : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
      filter_upwards [hℓ_pos] with k hk
      have hle : k ≤ Nat.nth Nat.Prime (h + k + ℓ k - 1) :=
        le_trans (by omega : k ≤ h + k + ℓ k - 1) (nthPrime_strictMono.id_le _)
      exact_mod_cast hle
    have hlow_lim :
        Tendsto (fun k ↦ z' * (1 - (Nat.nth Nat.Prime (h + k + ℓ k - 1) : ℝ)⁻¹))
          atTop (nhds z') := by
      have hsub :
          Tendsto (fun k ↦ (1 : ℝ) - (Nat.nth Nat.Prime (h + k + ℓ k - 1) : ℝ)⁻¹)
            atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp_top.inv_tendsto_atTop
      simpa using hsub.const_mul z'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun k ↦ ((div_lt_iff₀ (hA_ratio_pos k)).mpr (hℓ_lt k)).le)
    filter_upwards [hℓ_pos] with k hk
    set l' := ℓ k - 1
    have hmin := hℓ_min k l' (by omega)
    have hidx : h + k + ℓ k = (h + k + l') + 1 := by omega
    have hprod_step :
        ((B k).totient : ℝ) / (B k : ℝ) =
          (∏ i ∈ Finset.Ico (h + k) (h + k + l'), (1 - (Nat.nth Nat.Prime i : ℝ)⁻¹)) *
            (1 - (Nat.nth Nat.Prime (h + k + l') : ℝ)⁻¹) := by
      rw [hB_ratio_eq, hidx, Finset.prod_Ico_succ_top (by omega)]
    have hfac_pos : 0 < 1 - (Nat.nth Nat.Prime (h + k + l') : ℝ)⁻¹ :=
      one_sub_inv_pos_of_prime (nthPrime_prime _)
    have hmul :
        z' * (((A k).totient : ℝ) / (A k : ℝ)) *
            (1 - (Nat.nth Nat.Prime (h + k + l') : ℝ)⁻¹) ≤
          ((B k).totient : ℝ) / (B k : ℝ) := by
      rw [hprod_step]
      exact mul_le_mul_of_nonneg_right hmin hfac_pos.le
    have hl'_eq : h + k + l' = h + k + ℓ k - 1 := by omega
    rw [hl'_eq] at hmul
    exact (le_div_iff₀ (hA_ratio_pos k)).mpr (by linarith)
  exact ⟨ℓ, hA_atTop, hB_atTop, hBA_tendsto⟩

private lemma prod_Ico_mul_le_nthPrime_pow (h k l : ℕ) (hk : 1 ≤ k) :
    (∏ i ∈ Finset.Ico h (h + k), Nat.nth Nat.Prime i) *
        (∏ i ∈ Finset.Ico (h + k) (h + k + l), Nat.nth Nat.Prime i) ≤
      (Nat.nth Nat.Prime (h + k + l - 1)) ^ (k + l) := by
  have hdisj : Disjoint (Finset.Ico h (h + k)) (Finset.Ico (h + k) (h + k + l)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    rw [Finset.mem_Ico] at h1 h2; omega
  have hunion :
      Finset.Ico h (h + k) ∪ Finset.Ico (h + k) (h + k + l) = Finset.Ico h (h + k + l) := by
    ext i; simp only [Finset.mem_union, Finset.mem_Ico]; omega
  rw [← Finset.prod_union hdisj, hunion]
  calc
    ∏ i ∈ Finset.Ico h (h + k + l), Nat.nth Nat.Prime i
        ≤ ∏ _i ∈ Finset.Ico h (h + k + l), Nat.nth Nat.Prime (h + k + l - 1) :=
          Finset.prod_le_prod fun i hi ↦ by
            rw [Finset.mem_Ico] at hi
            exact nthPrime_strictMono.monotone (by omega)
    _ = (Nat.nth Nat.Prime (h + k + l - 1)) ^ (k + l) := by
          simp [Nat.card_Ico, show h + k + l - h = k + l by omega]

private lemma ratio_div_eq_mul_ratios {a b c d e f g h : ℝ}
    (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hh : h ≠ 0) :
    (a * (c * e * g)) / (b * (d * f * h)) = (a / b) * (c / d) * (e / f) * (g / h) := by
  field_simp

end AuxHelpers

/-! ### Density of Shifted Totient Ratios in Arithmetic Progressions -/

section ShiftedAPDense

/-- For every `m > 0`, `b ≠ d`, and `r : ℤ`, the set of shifted totient ratios
$\{\varphi(n + b) / \varphi(n + d) : n > \max(-b, -d),\; n \equiv r \pmod{m}\}$
is dense in $(0, \infty)$. -/
theorem shiftedPhiRatioAPSet_dense_Ioi {m : ℕ} (hm : 0 < m) {b d : ℤ} (hbd : b ≠ d) (r : ℤ) :
    Set.Ioi (0 : ℝ) ⊆ closure (shiftedPhiRatioAPSet m b d r) := by
  classical
  intro z hz
  change (0 : ℝ) < z at hz
  -- Shift r by a multiple of m so that r' + b > 0 and r' + d > 0.
  set θ : ℕ := (-r - b).natAbs + (-r - d).natAbs + 1
  set r' : ℤ := r + (θ : ℤ) * (m : ℤ)
  have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hθ_eq : (θ : ℤ) = ((-r - b).natAbs : ℤ) + ((-r - d).natAbs : ℤ) + 1 := by
    dsimp only [θ]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
  have hθ_mul : (θ : ℤ) ≤ (θ : ℤ) * (m : ℤ) := le_mul_of_one_le_right (Nat.cast_nonneg θ) hm1
  have hr'b_pos : 0 < r' + b := by
    have h1 : -r - b ≤ ((-r - b).natAbs : ℤ) := Int.le_natAbs
    have h2 : (0 : ℤ) ≤ ((-r - d).natAbs : ℤ) := Nat.cast_nonneg _
    dsimp only [r']; linarith
  have hr'd_pos : 0 < r' + d := by
    have h1 : -r - d ≤ ((-r - d).natAbs : ℤ) := Int.le_natAbs
    have h2 : (0 : ℤ) ≤ ((-r - b).natAbs : ℤ) := Nat.cast_nonneg _
    dsimp only [r']; linarith
  have hr'_mod : r' ≡ r [ZMOD m] := by
    rw [Int.modEq_iff_dvd]; exact ⟨-(θ : ℤ), by dsimp only [r']; ring⟩
  set rb : ℕ := (r' + b).toNat
  set rd : ℕ := (r' + d).toNat
  have hrb_pos : 0 < rb := Int.lt_toNat.mpr hr'b_pos
  have hrd_pos : 0 < rd := Int.lt_toNat.mpr hr'd_pos
  have hrb_cast : (rb : ℤ) = r' + b := Int.toNat_of_nonneg hr'b_pos.le
  have hrd_cast : (rd : ℤ) = r' + d := Int.toNat_of_nonneg hr'd_pos.le
  set crb : ℝ := (rb.totient : ℝ) / (rb : ℝ)
  set crd : ℝ := (rd.totient : ℝ) / (rd : ℝ)
  have hcrb_pos : 0 < crb :=
    div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hrb_pos)) (Nat.cast_pos.mpr hrb_pos)
  have hcrd_pos : 0 < crd :=
    div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hrd_pos)) (Nat.cast_pos.mpr hrd_pos)
  set z' : ℝ := (crd / crb) * z
  have hz' : 0 < z' := mul_pos (div_pos hcrd_pos hcrb_pos) hz
  -- Construct F and prime index cutoff h.
  have hbd_pos : 0 < (b - d).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hbd)
  set M₀ : ℕ := m * (b - d).natAbs * rb * rd
  have hM₀_pos : 0 < M₀ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hm hbd_pos) hrb_pos) hrd_pos
  set h : ℕ := Nat.primeCounting M₀
  set F : ℕ := M₀ * ∏ i ∈ Finset.range h, Nat.nth Nat.Prime i
  have hF_pos : 0 < F := Nat.mul_pos hM₀_pos (prod_nthPrime_pos _)
  have hF_pf : F.primeFactors = (Finset.range h).image (Nat.nth Nat.Prime) := by
    rw [Nat.primeFactors_mul hM₀_pos.ne' (prod_nthPrime_pos _).ne', primeFactors_prod_nthPrime]
    refine Finset.union_eq_right.mpr fun p hp ↦ ?_
    rw [← Nat.primesLE_eq_image_nth]
    exact Nat.mem_primesLE.mpr
      ⟨Nat.le_of_dvd hM₀_pos (Nat.dvd_of_mem_primeFactors hp), Nat.prime_of_mem_primeFactors hp⟩
  have hm_dvd_F : m ∣ F :=
    dvd_trans (dvd_trans (dvd_trans (dvd_mul_right m _) (dvd_mul_right _ _)) (dvd_mul_right _ _))
      (dvd_mul_right M₀ _)
  have hbd_dvd_F : (b - d).natAbs ∣ F :=
    dvd_trans (dvd_trans (dvd_trans (dvd_mul_left _ m) (dvd_mul_right _ _)) (dvd_mul_right _ _))
      (dvd_mul_right M₀ _)
  have hdb_dvd_F : (d - b).natAbs ∣ F := by
    have hEq : (d - b).natAbs = (b - d).natAbs := by rw [← Int.natAbs_neg]; congr 1; ring
    rwa [hEq]
  have hrb_dvd_F : rb ∣ F :=
    dvd_trans (dvd_trans (dvd_mul_left rb _) (dvd_mul_right _ _)) (dvd_mul_right M₀ _)
  have hrd_dvd_F : rd ∣ F := dvd_trans (dvd_mul_left rd _) (dvd_mul_right M₀ _)
  -- Step 1: Prime blocks A_k and B_k.
  let A : ℕ → ℕ := fun k ↦ ∏ i ∈ Finset.Ico h (h + k), Nat.nth Nat.Prime i
  rcases exists_prime_block_seq h hz' with ⟨ℓ, hA_atTop, hB_atTop, hBA_tendsto⟩
  let B : ℕ → ℕ := fun k ↦ ∏ i ∈ Finset.Ico (h + k) (h + k + ℓ k), Nat.nth Nat.Prime i
  have hA_pos : ∀ k, 0 < A k := fun _ ↦ prod_nthPrime_pos _
  have hB_pos : ∀ k, 0 < B k := fun _ ↦ prod_nthPrime_pos _
  -- Step 2: CRT sequence n_k and quotients x_k, y_k.
  have hFA_cop : ∀ k, F.Coprime (A k) := fun k ↦ by
    refine coprime_of_disjoint_primeFactors hF_pos (hA_pos k) ?_
    rw [hF_pf, primeFactors_prod_nthPrime, Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨j, hj, hij⟩
    have := nthPrime_strictMono.injective hij
    rw [Finset.mem_range] at hi; rw [Finset.mem_Ico] at hj; omega
  have hFB_cop : ∀ k, F.Coprime (B k) := fun k ↦ by
    refine coprime_of_disjoint_primeFactors hF_pos (hB_pos k) ?_
    rw [hF_pf, primeFactors_prod_nthPrime, Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨j, hj, hij⟩
    have := nthPrime_strictMono.injective hij
    rw [Finset.mem_range] at hi; rw [Finset.mem_Ico] at hj; omega
  have hAB_cop : ∀ k, (A k).Coprime (B k) := fun k ↦ by
    refine coprime_of_disjoint_primeFactors (hA_pos k) (hB_pos k) ?_
    rw [primeFactors_prod_nthPrime, primeFactors_prod_nthPrime, Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨j, hj, hij⟩
    have := nthPrime_strictMono.injective hij
    rw [Finset.mem_Ico] at hi hj; omega
  have hcrt : ∀ k, ∃ n : ℕ, F * A k * B k < n ∧ n ≤ 2 * (F * A k * B k) ∧
      (n : ℤ) ≡ r' [ZMOD F] ∧ (n : ℤ) ≡ -d [ZMOD A k] ∧ (n : ℤ) ≡ -b [ZMOD B k] := fun k ↦
    exists_crt_in_interval hF_pos (hA_pos k) (hB_pos k) (hFA_cop k) (hFB_cop k) (hAB_cop k)
      r' (-d) (-b)
  let n_seq : ℕ → ℕ := fun k ↦ Classical.choose (hcrt k)
  have hn_gt : ∀ k, F * A k * B k < n_seq k := fun k ↦ (Classical.choose_spec (hcrt k)).1
  have hn_le : ∀ k, n_seq k ≤ 2 * (F * A k * B k) := fun k ↦ (Classical.choose_spec (hcrt k)).2.1
  have hn_modF : ∀ k, (n_seq k : ℤ) ≡ r' [ZMOD F] := fun k ↦
    (Classical.choose_spec (hcrt k)).2.2.1
  have hn_modA : ∀ k, (n_seq k : ℤ) ≡ -d [ZMOD A k] := fun k ↦
    (Classical.choose_spec (hcrt k)).2.2.2.1
  have hn_modB : ∀ k, (n_seq k : ℤ) ≡ -b [ZMOD B k] := fun k ↦
    (Classical.choose_spec (hcrt k)).2.2.2.2
  have hn_mod_m : ∀ k, (n_seq k : ℤ) ≡ r [ZMOD m] := fun k ↦
    ((hn_modF k).of_dvd (Int.natCast_dvd_natCast.mpr hm_dvd_F)).trans hr'_mod
  have hn_pos : ∀ k, 0 < n_seq k := fun k ↦
    lt_trans (Nat.mul_pos (Nat.mul_pos hF_pos (hA_pos k)) (hB_pos k)) (hn_gt k)
  have hn_atTop : Tendsto n_seq atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) hA_atTop
    exact le_trans (le_trans (Nat.le_mul_of_pos_left _ hF_pos)
      (Nat.le_mul_of_pos_right _ (hB_pos k))) (hn_gt k).le
  have hn_gt_max : ∀ᶠ k in atTop, max (-(b : ℝ)) (-(d : ℝ)) < (n_seq k : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hn_atTop).eventually_gt_atTop _
  let x_seq : ℕ → ℕ := fun k ↦ ((n_seq k : ℤ) + b).toNat / B k
  let y_seq : ℕ → ℕ := fun k ↦ ((n_seq k : ℤ) + d).toNat / A k
  have hxy_eq : ∀ᶠ k in atTop,
      0 < y_seq k ∧ 0 < x_seq k ∧
        A k * y_seq k = ((n_seq k : ℤ) + d).toNat ∧
        B k * x_seq k = ((n_seq k : ℤ) + b).toNat ∧
        (A k : ℤ) * (y_seq k : ℤ) = (n_seq k : ℤ) + d ∧
        (B k : ℤ) * (x_seq k : ℤ) = (n_seq k : ℤ) + b := by
    filter_upwards [hn_gt_max] with k hk
    have hnb_pos : (0 : ℤ) < (n_seq k : ℤ) + b := by
      have : -(b : ℝ) < (n_seq k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
      have hr : (0 : ℝ) < ((n_seq k : ℤ) + b : ℤ) := by push_cast; linarith
      exact_mod_cast hr
    have hnd_pos : (0 : ℤ) < (n_seq k : ℤ) + d := by
      have : -(d : ℝ) < (n_seq k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
      have hr : (0 : ℝ) < ((n_seq k : ℤ) + d : ℤ) := by push_cast; linarith
      exact_mod_cast hr
    have hAdvd : A k ∣ ((n_seq k : ℤ) + d).toNat := by
      rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hnd_pos.le]
      have h1 := Int.modEq_iff_dvd.mp (hn_modA k)
      have hneg : -d - (n_seq k : ℤ) = -((n_seq k : ℤ) + d) := by ring
      rwa [hneg, dvd_neg] at h1
    have hBdvd : B k ∣ ((n_seq k : ℤ) + b).toNat := by
      rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hnb_pos.le]
      have h1 := Int.modEq_iff_dvd.mp (hn_modB k)
      have hneg : -b - (n_seq k : ℤ) = -((n_seq k : ℤ) + b) := by ring
      rwa [hneg, dvd_neg] at h1
    have hAy : A k * y_seq k = ((n_seq k : ℤ) + d).toNat := Nat.mul_div_cancel' hAdvd
    have hBx : B k * x_seq k = ((n_seq k : ℤ) + b).toNat := Nat.mul_div_cancel' hBdvd
    have hy_pos : 0 < y_seq k := by
      have hpos := Int.lt_toNat.mpr hnd_pos
      rw [← hAy] at hpos
      exact Nat.pos_of_mul_pos_left hpos
    have hx_pos : 0 < x_seq k := by
      have hpos := Int.lt_toNat.mpr hnb_pos
      rw [← hBx] at hpos
      exact Nat.pos_of_mul_pos_left hpos
    have hAy_int : (A k : ℤ) * (y_seq k : ℤ) = (n_seq k : ℤ) + d := by
      rw [← Nat.cast_mul, hAy, Int.toNat_of_nonneg hnd_pos.le]
    have hBx_int : (B k : ℤ) * (x_seq k : ℤ) = (n_seq k : ℤ) + b := by
      rw [← Nat.cast_mul, hBx, Int.toNat_of_nonneg hnb_pos.le]
    exact ⟨hy_pos, hx_pos, hAy, hBx, hAy_int, hBx_int⟩
  -- Step 3: Upper bounds, coprimality, and large prime-factor tail products → 1.
  have hxy_le : ∀ᶠ k in atTop, y_seq k ≤ A k * B k ∧ x_seq k ≤ A k * B k := by
    filter_upwards [hxy_eq, hA_atTop.eventually_ge_atTop (2 * F + 1),
      hB_atTop.eventually_ge_atTop (2 * F + 1),
      hA_atTop.eventually_ge_atTop (b.natAbs + d.natAbs)] with k hxy hA1 hB1 hAbd
    rcases hxy with ⟨_, _, _, _, hAy_int, hBx_int⟩
    have hAB_ge : (b.natAbs : ℤ) + (d.natAbs : ℤ) ≤ (A k : ℤ) * (B k : ℤ) := by
      have h1 : b.natAbs + d.natAbs ≤ A k * B k :=
        le_trans hAbd (Nat.le_mul_of_pos_right _ (hB_pos k))
      have h2 : ((b.natAbs + d.natAbs : ℕ) : ℤ) ≤ ((A k * B k : ℕ) : ℤ) := by exact_mod_cast h1
      simpa [Nat.cast_add, Nat.cast_mul] using h2
    have hd_le : d ≤ (A k : ℤ) * (B k : ℤ) := by
      have h1 : d ≤ (d.natAbs : ℤ) := Int.le_natAbs
      have h2 : (0 : ℤ) ≤ (b.natAbs : ℤ) := Nat.cast_nonneg _
      linarith
    have hb_le : b ≤ (B k : ℤ) * (A k : ℤ) := by
      have h1 : b ≤ (b.natAbs : ℤ) := Int.le_natAbs
      have h2 : (0 : ℤ) ≤ (d.natAbs : ℤ) := Nat.cast_nonneg _
      linarith
    have hy_le : y_seq k ≤ A k * B k :=
      mul_le_mul_of_crt_upper (hA_pos k) (hB_pos k) hA1 hd_le (hn_le k) hAy_int
    have hx_le : x_seq k ≤ A k * B k := by
      have hn_le' : n_seq k ≤ 2 * (F * B k * A k) := by
        rw [mul_assoc F (B k) (A k), mul_comm (B k) (A k), ← mul_assoc F (A k) (B k)]
        exact hn_le k
      have hx := mul_le_mul_of_crt_upper (hB_pos k) (hA_pos k) hB1 hb_le hn_le' hBx_int
      rwa [mul_comm] at hx
    exact ⟨hy_le, hx_le⟩
  have hxy_cop : ∀ᶠ k in atTop, (x_seq k).Coprime (A k) ∧ (y_seq k).Coprime (B k) := by
    filter_upwards [hxy_eq] with k hxy
    rcases hxy with ⟨_, _, _, _, hAy_int, hBx_int⟩
    refine ⟨coprime_of_linear_diff_dvd (B := B k) (y := y_seq k) hdb_dvd_F (hFA_cop k)
        (by linarith),
      coprime_of_linear_diff_dvd (B := A k) (y := x_seq k) hbd_dvd_F (hFB_cop k)
        (by linarith)⟩
  let P_seq : ℕ → ℕ := fun k ↦ Nat.nth Nat.Prime (h + k + ℓ k - 1)
  let U_seq : ℕ → Finset ℕ := fun k ↦ (y_seq k).primeFactors.filter (fun p ↦ P_seq k < p)
  let V_seq : ℕ → Finset ℕ := fun k ↦ (x_seq k).primeFactors.filter (fun p ↦ P_seq k < p)
  have hU_tendsto : Tendsto (fun k ↦ ∏ p ∈ U_seq k, (1 - (p : ℝ)⁻¹)) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_nthPrime_div_add h ℓ)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, hxy_eq, hxy_le] with k hk hxy hle
      have hcard := card_large_primeFactors_lt hxy.1 (nthPrime_pos _) (by omega)
        (le_trans hle.1 (prod_Ico_mul_le_nthPrime_pow h k (ℓ k) hk))
      exact prod_one_sub_inv_ge_of_card_le (nthPrime_pos _)
        (fun p hp ↦ (Finset.mem_filter.mp hp).2) hcard.le
    · exact Filter.Eventually.of_forall fun k ↦ prod_one_sub_inv_le_one fun p hp ↦
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
  have hV_tendsto : Tendsto (fun k ↦ ∏ p ∈ V_seq k, (1 - (p : ℝ)⁻¹)) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_nthPrime_div_add h ℓ)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, hxy_eq, hxy_le] with k hk hxy hle
      have hcard := card_large_primeFactors_lt hxy.2.1 (nthPrime_pos _) (by omega)
        (le_trans hle.2 (prod_Ico_mul_le_nthPrime_pow h k (ℓ k) hk))
      exact prod_one_sub_inv_ge_of_card_le (nthPrime_pos _)
        (fun p hp ↦ (Finset.mem_filter.mp hp).2) hcard.le
    · exact Filter.Eventually.of_forall fun k ↦ prod_one_sub_inv_le_one fun p hp ↦
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
  -- Step 4: Constancy of gamma_F factors and convergence to z.
  have hgamma_const : ∀ᶠ k in atTop,
      ((gammaPart F (y_seq k)).totient : ℝ) / (gammaPart F (y_seq k) : ℝ) = crd ∧
      ((gammaPart F (x_seq k)).totient : ℝ) / (gammaPart F (x_seq k) : ℝ) = crb := by
    filter_upwards [hxy_eq] with k hxy
    rcases hxy with ⟨hy_pos, hx_pos, _, _, hAy_int, hBx_int⟩
    have hgcd_y : (y_seq k).gcd F = rd :=
      gcd_cancel_of_mul_modEq (hFA_cop k) hrd_dvd_F (by
        rw [hAy_int, hrd_cast]; exact (hn_modF k).add_right d)
    have hgcd_x : (x_seq k).gcd F = rb :=
      gcd_cancel_of_mul_modEq (hFB_cop k) hrb_dvd_F (by
        rw [hBx_int, hrb_cast]; exact (hn_modF k).add_right b)
    exact ⟨totient_div_gammaPart_eq_of_gcd_eq hy_pos hrd_pos hgcd_y,
      totient_div_gammaPart_eq_of_gcd_eq hx_pos hrb_pos hgcd_x⟩
  have hmain_tendsto :
      Tendsto
        (fun k ↦
          (((n_seq k : ℤ) + b).toNat.totient : ℝ) / (((n_seq k : ℤ) + d).toNat.totient : ℝ))
        atTop (nhds z) := by
    let g : ℕ → ℝ := fun k ↦
      (((n_seq k : ℝ) + (b : ℝ)) / ((n_seq k : ℝ) + (d : ℝ))) * (crb / crd) *
        ((((B k).totient : ℝ) / (B k : ℝ)) / (((A k).totient : ℝ) / (A k : ℝ))) *
        ((∏ p ∈ V_seq k, (1 - (p : ℝ)⁻¹)) / (∏ p ∈ U_seq k, (1 - (p : ℝ)⁻¹)))
    have hg_tendsto : Tendsto g atTop (nhds z) := by
      have h1 := tendsto_add_div_add_of_atTop hn_atTop b d
      have h2 : Tendsto (fun _ : ℕ ↦ crb / crd) atTop (nhds (crb / crd)) := tendsto_const_nhds
      have h4 : Tendsto (fun k ↦ (∏ p ∈ V_seq k, (1 - (p : ℝ)⁻¹)) /
          (∏ p ∈ U_seq k, (1 - (p : ℝ)⁻¹))) atTop (nhds 1) := by
        simpa [Pi.div_def] using hV_tendsto.div hU_tendsto one_ne_zero
      have hz_eq : 1 * (crb / crd) * z' * 1 = z := by
        dsimp only [z']; field_simp [hcrb_pos.ne', hcrd_pos.ne']
      have hprod := ((h1.mul h2).mul hBA_tendsto).mul h4
      rw [hz_eq] at hprod
      exact hprod
    refine hg_tendsto.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hxy_eq, hxy_cop, hgamma_const] with k hk hxy hcop hgam
    rcases hxy with ⟨hy_pos, hx_pos, hAy, hBx, hAy_int, hBx_int⟩
    have hdisj_FA : Disjoint (Finset.range h) (Finset.Ico h (h + k)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    have hdisj_FB : Disjoint (Finset.range h) (Finset.Ico (h + k) (h + k + ℓ k)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    have hcover1 :
        Finset.range h ∪ Finset.Ico h (h + k) ∪ Finset.Ico (h + k) (h + k + ℓ k) =
          Finset.range (h + k + ℓ k) := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hcover2 :
        Finset.range h ∪ Finset.Ico (h + k) (h + k + ℓ k) ∪ Finset.Ico h (h + k) =
          Finset.range (h + k + ℓ k) := by
      rw [Finset.union_right_comm]; exact hcover1
    have hblock_y := totient_div_mul_block_eq hF_pos hy_pos (by omega : 1 ≤ h + k + ℓ k)
      hF_pf hdisj_FA hcover1 hcop.2
    have hblock_x := totient_div_mul_block_eq hF_pos hx_pos (by omega : 1 ≤ h + k + ℓ k)
      hF_pf hdisj_FB hcover2 hcop.1
    dsimp only at hblock_y hblock_x
    rw [hgam.1] at hblock_y
    rw [hgam.2] at hblock_x
    have hnd_cast : ((A k * y_seq k : ℕ) : ℝ) = (n_seq k : ℝ) + (d : ℝ) := by
      have : ((A k * y_seq k : ℕ) : ℤ) = (n_seq k : ℤ) + d := by
        simpa [Nat.cast_mul] using hAy_int
      exact_mod_cast this
    have hnb_cast : ((B k * x_seq k : ℕ) : ℝ) = (n_seq k : ℝ) + (b : ℝ) := by
      have : ((B k * x_seq k : ℕ) : ℤ) = (n_seq k : ℤ) + b := by
        simpa [Nat.cast_mul] using hBx_int
      exact_mod_cast this
    have hnd_pos_r : (0 : ℝ) < (n_seq k : ℝ) + (d : ℝ) := by
      rw [← hnd_cast]; exact Nat.cast_pos.mpr (Nat.mul_pos (hA_pos k) hy_pos)
    have hnb_pos_r : (0 : ℝ) < (n_seq k : ℝ) + (b : ℝ) := by
      rw [← hnb_cast]; exact Nat.cast_pos.mpr (Nat.mul_pos (hB_pos k) hx_pos)
    have hAy_tot :
        (((n_seq k : ℤ) + d).toNat.totient : ℝ) =
          ((n_seq k : ℝ) + (d : ℝ)) *
            (crd * (((A k).totient : ℝ) / (A k : ℝ)) * ∏ p ∈ U_seq k, (1 - (p : ℝ)⁻¹)) := by
      rw [← hAy]
      have h1 := (div_eq_iff (by rw [hnd_cast]; exact hnd_pos_r.ne')).mp hblock_y
      rw [hnd_cast] at h1; linarith
    have hBx_tot :
        (((n_seq k : ℤ) + b).toNat.totient : ℝ) =
          ((n_seq k : ℝ) + (b : ℝ)) *
            (crb * (((B k).totient : ℝ) / (B k : ℝ)) * ∏ p ∈ V_seq k, (1 - (p : ℝ)⁻¹)) := by
      rw [← hBx]
      have h1 := (div_eq_iff (by rw [hnb_cast]; exact hnb_pos_r.ne')).mp hblock_x
      rw [hnb_cast] at h1; linarith
    have hA_ratio_pos : (0 : ℝ) < ((A k).totient : ℝ) / (A k : ℝ) :=
      div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (hA_pos k))) (Nat.cast_pos.mpr (hA_pos k))
    have hU_pos : (0 : ℝ) < ∏ p ∈ U_seq k, (1 - (p : ℝ)⁻¹) :=
      Finset.prod_pos fun p hp ↦
        one_sub_inv_pos_of_prime (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    dsimp only [g]
    rw [hAy_tot, hBx_tot]
    exact (ratio_div_eq_mul_ratios hnd_pos_r.ne' hcrd_pos.ne' hA_ratio_pos.ne' hU_pos.ne').symm
  refine mem_closure_of_tendsto hmain_tendsto ?_
  filter_upwards [hn_gt_max] with k hk
  exact (mem_shiftedPhiRatioAPSet_iff).mpr ⟨n_seq k, hn_pos k, hk, hn_mod_m k, rfl⟩

end ShiftedAPDense

/-! ### General Non-Proportional Dense Case -/

section GeneralDenseCase

/-- Every element of `phiRatioSet a c b d` is strictly positive when `0 < a` and `0 < c`. -/
theorem phiRatioSet_subset_Ioi {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (b d : ℤ) :
    phiRatioSet a c b d ⊆ Set.Ioi 0 := by
  intro x hx
  rcases (mem_phiRatioSet_iff).mp hx with ⟨n, _, hmax, rfl⟩
  have h1 : 0 < ((a : ℤ) * (n : ℤ) + b).toNat :=
    Int.lt_toNat.mpr (int_mul_add_pos_of_gt_neg_div ha (lt_of_le_of_lt (le_max_left _ _) hmax))
  have h2 : 0 < ((c : ℤ) * (n : ℤ) + d).toNat :=
    Int.lt_toNat.mpr (int_mul_add_pos_of_gt_neg_div hc (lt_of_le_of_lt (le_max_right _ _) hmax))
  exact div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr h1))
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr h2))

/-- For all `a, c > 0` and `b, d : ℤ` with `a * d ≠ b * c`, the set of Euler totient ratios
$\{\varphi(an + b) / \varphi(cn + d) : n > \max(-b / a, -d / c)\}$ is dense in $(0, \infty)$. -/
theorem phiRatioSet_dense_Ioi_of_det_ne {a c : ℕ} (ha : 0 < a) (hc : 0 < c) {b d : ℤ}
    (hdet : (a : ℤ) * d ≠ b * (c : ℤ)) :
    Set.Ioi (0 : ℝ) ⊆ closure (phiRatioSet a c b d) := by
  intro z hz
  change (0 : ℝ) < z at hz
  set r : ℕ := b.natAbs + d.natAbs + 1
  have hr_eq : (r : ℤ) = (b.natAbs : ℤ) + (d.natAbs : ℤ) + 1 := by
    dsimp only [r]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
  have hαr_pos_int : 0 < (a : ℤ) * (r : ℤ) + b := by
    have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
    have hb_ge : -(b.natAbs : ℤ) ≤ b := by
      have : -b ≤ (b.natAbs : ℤ) := by simpa [Int.natAbs_neg] using Int.le_natAbs (a := -b)
      linarith
    have hd_nn : (0 : ℤ) ≤ (d.natAbs : ℤ) := Nat.cast_nonneg _
    have hmul : (r : ℤ) ≤ (a : ℤ) * (r : ℤ) := le_mul_of_one_le_left (Nat.cast_nonneg r) ha1
    linarith
  have hβr_pos_int : 0 < (c : ℤ) * (r : ℤ) + d := by
    have hc1 : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc
    have hd_ge : -(d.natAbs : ℤ) ≤ d := by
      have : -d ≤ (d.natAbs : ℤ) := by simpa [Int.natAbs_neg] using Int.le_natAbs (a := -d)
      linarith
    have hb_nn : (0 : ℤ) ≤ (b.natAbs : ℤ) := Nat.cast_nonneg _
    have hmul : (r : ℤ) ≤ (c : ℤ) * (r : ℤ) := le_mul_of_one_le_left (Nat.cast_nonneg r) hc1
    linarith
  set αr : ℕ := ((a : ℤ) * (r : ℤ) + b).toNat
  set βr : ℕ := ((c : ℤ) * (r : ℤ) + d).toNat
  have hαr_cast : (αr : ℤ) = (a : ℤ) * (r : ℤ) + b := Int.toNat_of_nonneg hαr_pos_int.le
  have hβr_cast : (βr : ℤ) = (c : ℤ) * (r : ℤ) + d := Int.toNat_of_nonneg hβr_pos_int.le
  set numC : ℕ := gammaPart βr a * (tauPart βr a).totient
  set denC : ℕ := gammaPart αr c * (tauPart αr c).totient
  have hnumC_pos : 0 < numC :=
    Nat.mul_pos (gammaPart_pos _ _) (Nat.totient_pos.mpr (tauPart_pos _ _))
  have hdenC_pos : 0 < denC :=
    Nat.mul_pos (gammaPart_pos _ _) (Nat.totient_pos.mpr (tauPart_pos _ _))
  set C : ℝ := (numC : ℝ) / (denC : ℝ)
  have hC_pos : 0 < C := div_pos (Nat.cast_pos.mpr hnumC_pos) (Nat.cast_pos.mpr hdenC_pos)
  set w : ℝ := C⁻¹ * z
  have hw_pos : 0 < w := mul_pos (inv_pos.mpr hC_pos) hz
  set S : Set ℝ :=
    shiftedPhiRatioAPSet (a ^ 2 * c ^ 2) (b * (c : ℤ)) ((a : ℤ) * d) ((a : ℤ) * (c : ℤ) * (r : ℤ))
  have hm_pos : 0 < a ^ 2 * c ^ 2 := Nat.mul_pos (pow_pos ha 2) (pow_pos hc 2)
  have hw_mem : w ∈ closure S :=
    shiftedPhiRatioAPSet_dense_Ioi hm_pos hdet.symm ((a : ℤ) * (c : ℤ) * (r : ℤ)) hw_pos
  have himage_sub : (fun y : ℝ ↦ C * y) '' S ⊆ phiRatioSet a c b d := by
    rintro _ ⟨y, hy, rfl⟩
    rcases (mem_shiftedPhiRatioAPSet_iff).mp hy with ⟨s, hs_pos, hs_max, hs_mod, rfl⟩
    rcases Int.modEq_iff_dvd.mp hs_mod with ⟨t, ht⟩
    set x : ℤ := -t
    have hs_eq_int : (s : ℤ) = x * ((a : ℤ) ^ 2 * (c : ℤ) ^ 2) + (a : ℤ) * (c : ℤ) * (r : ℤ) := by
      have hcast : ((a ^ 2 * c ^ 2 : ℕ) : ℤ) = (a : ℤ) ^ 2 * (c : ℤ) ^ 2 := by push_cast; rfl
      rw [hcast] at ht; dsimp only [x]; linarith
    have hac_dvd_s : a * c ∣ s := by
      rw [← Int.natCast_dvd_natCast]
      refine ⟨x * (a : ℤ) * (c : ℤ) + (r : ℤ), ?_⟩
      push_cast; linarith
    set n : ℕ := s / (a * c)
    have hs_mul : a * c * n = s := Nat.mul_div_cancel' hac_dvd_s
    have hn_pos : 0 < n := Nat.pos_of_mul_pos_left (hs_mul.symm ▸ hs_pos)
    have hs_int : (s : ℤ) = (a : ℤ) * (c : ℤ) * (n : ℤ) := by
      have : ((a * c * n : ℕ) : ℤ) = (s : ℤ) := congrArg (Nat.cast (R := ℤ)) hs_mul
      simpa [Nat.cast_mul] using this.symm
    have hn_eq_int : (n : ℤ) = x * (a : ℤ) * (c : ℤ) + (r : ℤ) := by
      have hmul_int :
          ((a : ℤ) * (c : ℤ)) * (n : ℤ) =
            ((a : ℤ) * (c : ℤ)) * (x * (a : ℤ) * (c : ℤ) + (r : ℤ)) := by linarith
      exact mul_left_cancel₀ (mul_ne_zero (Int.natCast_ne_zero.mpr ha.ne')
        (Int.natCast_ne_zero.mpr hc.ne')) hmul_int
    have ha_real : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
    have hc_real : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    have hs_real : (s : ℝ) = (a : ℝ) * (c : ℝ) * (n : ℝ) := by
      have : ((a * c * n : ℕ) : ℝ) = (s : ℝ) := congrArg (Nat.cast (R := ℝ)) hs_mul
      simpa [Nat.cast_mul] using this.symm
    have hn_max : max (-(b : ℝ) / (a : ℝ)) (-(d : ℝ) / (c : ℝ)) < (n : ℝ) := by
      refine max_lt ?_ ?_
      · have h1 : -(((b * (c : ℤ) : ℤ) : ℝ)) < (s : ℝ) :=
          lt_of_le_of_lt (le_max_left _ _) hs_max
        rw [hs_real] at h1; push_cast at h1; rw [div_lt_iff₀ ha_real]; nlinarith
      · have h2 : -((((a : ℤ) * d : ℤ) : ℝ)) < (s : ℝ) :=
          lt_of_le_of_lt (le_max_right _ _) hs_max
        rw [hs_real] at h2; push_cast at h2; rw [div_lt_iff₀ hc_real]; nlinarith
    have hαn_pos_int : 0 < (a : ℤ) * (n : ℤ) + b :=
      int_mul_add_pos_of_gt_neg_div ha (lt_of_le_of_lt (le_max_left _ _) hn_max)
    have hβn_pos_int : 0 < (c : ℤ) * (n : ℤ) + d :=
      int_mul_add_pos_of_gt_neg_div hc (lt_of_le_of_lt (le_max_right _ _) hn_max)
    set αn : ℕ := ((a : ℤ) * (n : ℤ) + b).toNat
    set βn : ℕ := ((c : ℤ) * (n : ℤ) + d).toNat
    have hαn_pos : 0 < αn := Int.lt_toNat.mpr hαn_pos_int
    have hβn_pos : 0 < βn := Int.lt_toNat.mpr hβn_pos_int
    have hαn_cast : (αn : ℤ) = (a : ℤ) * (n : ℤ) + b := Int.toNat_of_nonneg hαn_pos_int.le
    have hβn_cast : (βn : ℤ) = (c : ℤ) * (n : ℤ) + d := Int.toNat_of_nonneg hβn_pos_int.le
    have hs_bc : ((s : ℤ) + b * (c : ℤ)).toNat = αn * c := by
      have h1 : (s : ℤ) + b * (c : ℤ) = ((αn * c : ℕ) : ℤ) := by
        rw [Nat.cast_mul, hαn_cast, hs_int]; ring
      rw [h1, Int.toNat_natCast]
    have hs_ad : ((s : ℤ) + (a : ℤ) * d).toNat = βn * a := by
      have h1 : (s : ℤ) + (a : ℤ) * d = ((βn * a : ℕ) : ℤ) := by
        rw [Nat.cast_mul, hβn_cast, hs_int]; ring
      rw [h1, Int.toNat_natCast]
    have hα_mod : (αn : ℤ) ≡ (αr : ℤ) [ZMOD c] := by
      rw [Int.modEq_iff_dvd, hαn_cast, hαr_cast, hn_eq_int]
      exact ⟨-(x * (a : ℤ) ^ 2), by ring⟩
    have hβ_mod : (βn : ℤ) ≡ (βr : ℤ) [ZMOD a] := by
      rw [Int.modEq_iff_dvd, hβn_cast, hβr_cast, hn_eq_int]
      exact ⟨-(x * (c : ℤ) ^ 2), by ring⟩
    have hα_gcd : Int.gcd (c : ℤ) (αn : ℤ) = Int.gcd (c : ℤ) (αr : ℤ) := by
      rw [Int.gcd_comm (c : ℤ) (αn : ℤ), Int.gcd_comm (c : ℤ) (αr : ℤ)]
      exact int_gcd_eq_of_modEq hα_mod
    have hβ_gcd : Int.gcd (a : ℤ) (βn : ℤ) = Int.gcd (a : ℤ) (βr : ℤ) := by
      rw [Int.gcd_comm (a : ℤ) (βn : ℤ), Int.gcd_comm (a : ℤ) (βr : ℤ)]
      exact int_gcd_eq_of_modEq hβ_mod
    have htot_bc : ((s : ℤ) + b * (c : ℤ)).toNat.totient = denC * αn.totient := by
      rw [hs_bc, totient_mul_eq_gamma_tau hαn_pos hc, gammaPart_eq_of_gcd_eq hα_gcd,
        tauPart_eq_of_gcd_eq hα_gcd]
    have htot_ad : ((s : ℤ) + (a : ℤ) * d).toNat.totient = numC * βn.totient := by
      rw [hs_ad, totient_mul_eq_gamma_tau hβn_pos ha, gammaPart_eq_of_gcd_eq hβ_gcd,
        tauPart_eq_of_gcd_eq hβ_gcd]
    refine (mem_phiRatioSet_iff).mpr ⟨n, hn_pos, hn_max, ?_⟩
    change C * ((((s : ℤ) + b * (c : ℤ)).toNat.totient : ℝ) /
      (((s : ℤ) + (a : ℤ) * d).toNat.totient : ℝ)) = (αn.totient : ℝ) / (βn.totient : ℝ)
    rw [htot_bc, htot_ad]
    dsimp only [C]
    push_cast
    have hnum_ne : (numC : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnumC_pos.ne'
    have hden_ne : (denC : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdenC_pos.ne'
    have hβ_ne : (βn.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hβn_pos).ne'
    field_simp
  have hz_eq : C * w = z := mul_inv_cancel_left₀ hC_pos.ne' z
  rw [← hz_eq]
  exact closure_mono himage_sub
    (image_closure_subset_closure_image (continuous_const_mul C) ⟨w, hw_mem, rfl⟩)

end GeneralDenseCase

end Papers.arxiv_2411_11065
