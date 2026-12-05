module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal, Manu Isaacs,
   "An Elementary Method For Fast Modular Exponentiation With Factored Modulus",
   arXiv:2401.10497, https://arxiv.org/abs/2401.10497. Original paper copyright (c) 2024
   Anay Aggarwal, Manu Isaacs, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2401_10497.RadicalSummatoryBasic
public import Papers.arxiv_2401_10497.RadicalSummatorySimplex

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Saddle-Point Lower Bound and Main Asymptotic Theorems for the Radical Quotient Sum

This module completes the formalization of Section 4 of `main.tex`
by proving:
1. `Nat.sumDivRadical_div_ge_cofactor_lower`: an explicit lower bound on
   $\mathrm{sumDivRadical}(x) / x$ built from pairwise-disjoint cofactors $u \prod_{p \in I}
   p^{a_p + 2} \le x$ over $K$-element subsets $I$ of primes in $(z, W]$ with exponents
   satisfying $\sum_{p \in I} a_p \log p \le L$;
2. `Nat.eventually_le_log_sumDivRadical_div`: the saddle-point lower bound
   $1 - \varepsilon \le \log(\mathrm{sumDivRadical}(x) / x) / \sqrt{8 \log x / \log \log x}$
   using Stirling's bound (`Stirling.stirlingSeq'_antitone`), Abel summation, and the simplex
   estimate;
3. `Nat.tendsto_log_sumDivRadical_div_sqrt` and `Nat.exists_tendsto_zero_sumDivRadical_eq`
   (Theorem `\label{advancedthm}`);
4. `Nat.not_sumDivRadical_isBigO_mul_rpow_log` (Theorem `\label{goodone}`).

## Main declarations

- `Nat.eventually_le_log_sumDivRadical_div`: saddle-point lower bound
  $1 - \varepsilon \le \log(\mathrm{sumDivRadical}(x) / x) / \sqrt{8 \log x / \log \log x}$.

## Source correspondence

Lower-bound half of `\label{advancedthm}` in Section 4 of `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset UniqueFactorizationMonoid
open scoped Nat Topology

namespace Papers.arxiv_2401_10497



private lemma Nat.sumDivRadical_div_ge_cofactor_lower (x : ℕ) (hx : 1 ≤ x)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {z : ℝ} (hz : 2 ≤ z) (hzP : ∀ p ∈ P, z < (p : ℝ))
    (K : ℕ) {L : ℝ} (hL : 0 ≤ L) (N : ℕ) (hN : ∀ p ∈ P, L / Real.log (p : ℝ) ≤ (N : ℝ))
    (hprodW : ∀ I ∈ P.powersetCard K, ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ) * Real.exp L ≤ (x : ℝ) / 8)
    (hzK : (K : ℝ) / z + 2 / z ≤ 1 / 4) :
    (1 / 4 : ℝ) * (L ^ K / ((K ! : ℝ) ^ 2)) *
        (K ! : ℝ) * ∑ I ∈ P.powersetCard K, ∏ p ∈ I, (1 / ((p : ℝ) * Real.log (p : ℝ))) ≤
      sumDivRadical x / (x : ℝ) := by
  classical
  let Aset := fun I : Finset ℕ ↦
    (I.pi fun _ ↦ Finset.range (N + 1)).filter
      (fun a ↦ ∑ p ∈ I.attach, (a p.1 p.2 : ℝ) * Real.log (p.1 : ℝ) ≤ L)
  let baseProd : ∀ I : Finset ℕ, (∀ p ∈ I, ℕ) → ℕ :=
    fun I a ↦ ∏ p ∈ I.attach, p.1 ^ (a p.1 p.2 + 2)
  let Uset : ∀ I : Finset ℕ, (∀ p ∈ I, ℕ) → Finset ℕ := fun I a ↦
    (Finset.Icc 1 (x / baseProd I a)).filter
      (fun u ↦ (∀ p ∈ I, ¬ p ∣ u) ∧ (∀ p ∈ P \ I, ¬ p ^ 2 ∣ u))
  let T := (P.powersetCard K).sigma (fun I ↦ (Aset I).sigma (fun a ↦ Uset I a))
  let cofactorMap : (Σ I : Finset ℕ, Σ _ : (∀ p ∈ I, ℕ), ℕ) → ℕ :=
    fun ⟨I, a, u⟩ ↦ u * baseProd I a
  have hbase_pos : ∀ I ∈ P.powersetCard K, ∀ a ∈ Aset I, 0 < baseProd I a := by
    intro I hI a _
    refine Finset.prod_pos fun p _ ↦ ?_
    have hp := hP p.1 ((Finset.mem_powersetCard.mp hI).1 p.2)
    exact pow_pos hp.pos _
  have hbase_le : ∀ I ∈ P.powersetCard K, ∀ a ∈ Aset I,
      ((baseProd I a : ℕ) : ℝ) ≤ (x : ℝ) / 8 := by
    intro I hI a ha
    have ha_sum : ∑ p ∈ I.attach, (a p.1 p.2 : ℝ) * Real.log (p.1 : ℝ) ≤ L :=
      (Finset.mem_filter.mp ha).2
    have hprod_eq :
        ((baseProd I a : ℕ) : ℝ) =
          ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ) *
            Real.exp (∑ p ∈ I.attach, (a p.1 p.2 : ℝ) * Real.log (p.1 : ℝ)) := by
      have h1 : baseProd I a =
          (∏ p ∈ I, p ^ 2) * (∏ p ∈ I.attach, p.1 ^ (a p.1 p.2)) := by
        dsimp only [baseProd]
        have hmul : ∀ p ∈ I.attach, p.1 ^ (a p.1 p.2 + 2) = p.1 ^ 2 * p.1 ^ (a p.1 p.2) := by
          intro p _
          rw [pow_add, mul_comm]
        rw [Finset.prod_congr rfl hmul, Finset.prod_mul_distrib,
          Finset.prod_attach I (fun p ↦ p ^ 2)]
      rw [h1, Nat.cast_mul, Real.exp_sum]
      congr 1
      push_cast
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hp := hP p.1 ((Finset.mem_powersetCard.mp hI).1 p.2)
      have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr hp.pos
      rw [Real.exp_nat_mul, Real.exp_log hp_pos]
    rw [hprod_eq]
    calc ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ) *
            Real.exp (∑ p ∈ I.attach, (a p.1 p.2 : ℝ) * Real.log (p.1 : ℝ))
        ≤ ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ) * Real.exp L := by gcongr
      _ ≤ (x : ℝ) / 8 := hprodW I hI
  have hmem_Icc : ∀ t ∈ T, cofactorMap t ∈ Finset.Icc 1 x := by
    rintro ⟨I, a, u⟩ ht
    rcases Finset.mem_sigma.mp ht with ⟨hI, ht2⟩
    rcases Finset.mem_sigma.mp ht2 with ⟨ha, hu⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    have hu1 : 1 ≤ u := hu.1.1
    have hux : u ≤ x / baseProd I a := hu.1.2
    have hbp_pos : 0 < baseProd I a := hbase_pos I hI a ha
    rw [Finset.mem_Icc]
    refine ⟨Nat.mul_pos hu1 hbp_pos, ?_⟩
    exact (Nat.mul_le_mul_right (baseProd I a) hux).trans (Nat.div_mul_le_self x (baseProd I a))
  have hfact_base : ∀ I ∈ P.powersetCard K, ∀ a ∈ Aset I, ∀ p : ℕ, p.Prime →
      (baseProd I a).factorization p = if h : p ∈ I then a p h + 2 else 0 := by
    intro I hI a _ p hp
    have hnz : ∀ q ∈ I.attach, q.1 ^ (a q.1 q.2 + 2) ≠ 0 := by
      intro q _
      have hq := hP q.1 ((Finset.mem_powersetCard.mp hI).1 q.2)
      exact pow_ne_zero _ hq.ne_zero
    dsimp only [baseProd]
    rw [Nat.factorization_prod_apply hnz]
    by_cases hpI : p ∈ I
    · simp only [hpI, ↓reduceDIte]
      have hmem : (⟨p, hpI⟩ : {x // x ∈ I}) ∈ I.attach := Finset.mem_attach I ⟨p, hpI⟩
      rw [Finset.sum_eq_single ⟨p, hpI⟩]
      · simp [hp.factorization_pow]
      · intro q _ hqp
        have hq := hP q.1 ((Finset.mem_powersetCard.mp hI).1 q.2)
        have hne : q.1 ≠ p := fun heq ↦ hqp (Subtype.ext heq)
        simp [hq.factorization_pow, hne]
      · intro habs
        exact False.elim (habs hmem)
    · simp only [hpI, ↓reduceDIte]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hq := hP q.1 ((Finset.mem_powersetCard.mp hI).1 q.2)
      have hne : q.1 ≠ p := fun heq ↦ hpI (heq ▸ q.2)
      simp [hq.factorization_pow, hne]
  have hfact_phi : ∀ t ∈ T, ∀ p ∈ P,
      (cofactorMap t).factorization p =
        t.2.2.factorization p + if h : p ∈ t.1 then t.2.1 p h + 2 else 0 := by
    rintro ⟨I, a, u⟩ ht p hpP
    rcases Finset.mem_sigma.mp ht with ⟨hI, ht2⟩
    rcases Finset.mem_sigma.mp ht2 with ⟨ha, hu⟩
    have hu_mem : u ∈ Finset.Icc 1 (x / baseProd I a) := (Finset.mem_filter.mp hu).1
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_mem).1
    have hu0 : u ≠ 0 := by omega
    have hbp0 : baseProd I a ≠ 0 := (hbase_pos I hI a ha).ne'
    dsimp only [cofactorMap]
    rw [Nat.factorization_mul hu0 hbp0, Finsupp.add_apply,
      hfact_base I hI a ha p (hP p hpP)]
  have hI_rec : ∀ t ∈ T, P.filter (fun p ↦ p ^ 2 ∣ cofactorMap t) = t.1 := by
    rintro ⟨I, a, u⟩ ht
    rcases Finset.mem_sigma.mp ht with ⟨hI, ht2⟩
    rcases Finset.mem_sigma.mp ht2 with ⟨ha, hu⟩
    have hu_prop := Finset.mem_filter.mp hu
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu_prop.1).1
    have hu0 : u ≠ 0 := by omega
    have hbp0 : baseProd I a ≠ 0 := (hbase_pos I hI a ha).ne'
    have hphi0 : cofactorMap ⟨I, a, u⟩ ≠ 0 := mul_ne_zero hu0 hbp0
    ext p
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hpP, hpp⟩
      have hp_pr := hP p hpP
      have hfac2 : 2 ≤ (cofactorMap ⟨I, a, u⟩).factorization p :=
        (hp_pr.pow_dvd_iff_le_factorization hphi0).mp hpp
      by_contra hpI
      have hnot2 : ¬ p ^ 2 ∣ u := hu_prop.2.2 p (Finset.mem_sdiff.mpr ⟨hpP, hpI⟩)
      have hu_fac : u.factorization p < 2 := by
        by_contra hge
        push Not at hge
        exact hnot2 ((hp_pr.pow_dvd_iff_le_factorization hu0).mpr hge)
      have hphi_fac := hfact_phi ⟨I, a, u⟩ ht p hpP
      dsimp only at hphi_fac
      simp only [hpI, ↓reduceDIte, add_zero] at hphi_fac
      omega
    · intro hpI
      have hpP : p ∈ P := (Finset.mem_powersetCard.mp hI).1 hpI
      have hp_pr := hP p hpP
      refine ⟨hpP, ?_⟩
      rw [hp_pr.pow_dvd_iff_le_factorization hphi0, hfact_phi ⟨I, a, u⟩ ht p hpP]
      dsimp only
      simp only [hpI, ↓reduceDIte]
      omega
  have hphi_inj : Set.InjOn cofactorMap T := by
    rintro ⟨I₁, a₁, u₁⟩ h1 ⟨I₂, a₂, u₂⟩ h2 heq
    have hI_eq : I₁ = I₂ := by
      calc I₁ = P.filter (fun p ↦ p ^ 2 ∣ cofactorMap ⟨I₁, a₁, u₁⟩) :=
            (hI_rec ⟨I₁, a₁, u₁⟩ h1).symm
        _ = P.filter (fun p ↦ p ^ 2 ∣ cofactorMap ⟨I₂, a₂, u₂⟩) := by rw [heq]
        _ = I₂ := hI_rec ⟨I₂, a₂, u₂⟩ h2
    subst hI_eq
    rcases Finset.mem_sigma.mp h1 with ⟨hI, h1'⟩
    rcases Finset.mem_sigma.mp h1' with ⟨ha₁, hu₁⟩
    rcases Finset.mem_sigma.mp h2 with ⟨_, h2'⟩
    rcases Finset.mem_sigma.mp h2' with ⟨ha₂, hu₂⟩
    have hu₁_mem : u₁ ∈ Finset.Icc 1 (x / baseProd I₁ a₁) := (Finset.mem_filter.mp hu₁).1
    have hu₂_mem : u₂ ∈ Finset.Icc 1 (x / baseProd I₁ a₂) := (Finset.mem_filter.mp hu₂).1
    have hu₁1 : 1 ≤ u₁ := (Finset.mem_Icc.mp hu₁_mem).1
    have hu₂1 : 1 ≤ u₂ := (Finset.mem_Icc.mp hu₂_mem).1
    have hu₁0 : u₁ ≠ 0 := by omega
    have hu₂0 : u₂ ≠ 0 := by omega
    have ha_eq : a₁ = a₂ := by
      funext p hp
      have hpP : p ∈ P := (Finset.mem_powersetCard.mp hI).1 hp
      have hf₁ := hfact_phi ⟨I₁, a₁, u₁⟩ h1 p hpP
      have hf₂ := hfact_phi ⟨I₁, a₂, u₂⟩ h2 p hpP
      have hnot1 : ¬ p ∣ u₁ := (Finset.mem_filter.mp hu₁).2.1 p hp
      have hnot2 : ¬ p ∣ u₂ := (Finset.mem_filter.mp hu₂).2.1 p hp
      have hz1 : u₁.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnot1
      have hz2 : u₂.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnot2
      dsimp only at hf₁ hf₂
      simp only [hz1, zero_add, hp, ↓reduceDIte] at hf₁
      simp only [hz2, zero_add, hp, ↓reduceDIte] at hf₂
      have hfeq :
          (cofactorMap ⟨I₁, a₁, u₁⟩).factorization p =
            (cofactorMap ⟨I₁, a₂, u₂⟩).factorization p := by
        rw [heq]
      omega
    subst ha_eq
    have hbp_pos : 0 < baseProd I₁ a₁ := hbase_pos I₁ hI a₁ ha₁
    have hu_eq : u₁ = u₂ := Nat.eq_of_mul_eq_mul_right hbp_pos heq
    subst hu_eq
    rfl
  have hterm_ge : ∀ I ∈ P.powersetCard K, ∀ a ∈ Aset I, ∀ u ∈ Uset I a,
      (∏ p ∈ I.attach, (p.1 : ℝ) ^ (a p.1 p.2 + 1)) ≤
        ((cofactorMap ⟨I, a, u⟩ : ℕ) : ℝ) /
          ((UniqueFactorizationMonoid.radical (cofactorMap ⟨I, a, u⟩) : ℕ) : ℝ) := by
    intro I hI a ha u hu
    have hu_prop := Finset.mem_filter.mp hu
    have hu0 : u ≠ 0 := by rw [Finset.mem_Icc] at hu_prop; omega
    have hcop : Nat.Coprime u (baseProd I a) := by
      dsimp only [baseProd]
      exact Nat.Coprime.symm (Nat.Coprime.prod_left fun p _ ↦ by
        have hp_pr := hP p.1 ((Finset.mem_powersetCard.mp hI).1 p.2)
        exact (hp_pr.coprime_iff_not_dvd.mpr (hu_prop.2.1 p.1 p.2)).pow_left _)
    have hrad_phi :
        UniqueFactorizationMonoid.radical (cofactorMap ⟨I, a, u⟩) =
          UniqueFactorizationMonoid.radical u *
            UniqueFactorizationMonoid.radical (baseProd I a) := by
      dsimp only [cofactorMap]
      exact UniqueFactorizationMonoid.radical_mul (Nat.coprime_iff_isRelPrime.mp hcop)
    have hrad_base : UniqueFactorizationMonoid.radical (baseProd I a) = ∏ p ∈ I, p := by
      dsimp only [baseProd]
      have hpair : Set.Pairwise (I.attach : Set {p // p ∈ I})
          (Function.onFun IsRelPrime fun p : {p // p ∈ I} ↦ p.1 ^ (a p.1 p.2 + 2)) := by
        rintro p _ q _ hpq
        have hne : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
        have hp_pr := hP p.1 ((Finset.mem_powersetCard.mp hI).1 p.2)
        have hq_pr := hP q.1 ((Finset.mem_powersetCard.mp hI).1 q.2)
        exact Nat.coprime_iff_isRelPrime.mp (((Nat.coprime_primes hp_pr hq_pr).mpr hne).pow _ _)
      rw [UniqueFactorizationMonoid.radical_prod I.attach hpair]
      have hcongr :
          ∏ p ∈ I.attach, UniqueFactorizationMonoid.radical (p.1 ^ (a p.1 p.2 + 2)) =
            ∏ p ∈ I.attach, p.1 := by
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        have hp_pr := hP p.1 ((Finset.mem_powersetCard.mp hI).1 p.2)
        simpa using UniqueFactorizationMonoid.radical_pow_of_prime hp_pr.prime (Nat.succ_ne_zero _)
      rw [hcongr, Finset.prod_attach I (fun p ↦ p)]
    have hrad_u_le : UniqueFactorizationMonoid.radical u ≤ u :=
      Nat.radical_le_self_iff.mpr hu0
    have hdiv_nat :
        (∏ p ∈ I.attach, p.1 ^ (a p.1 p.2 + 1)) * UniqueFactorizationMonoid.radical (baseProd I a) =
          baseProd I a := by
      rw [hrad_base, ← Finset.prod_attach I (fun p ↦ p)]
      dsimp only [baseProd]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      ring
    have hrad_phi_pos :
        (0 : ℝ) < ((UniqueFactorizationMonoid.radical (cofactorMap ⟨I, a, u⟩) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.radical_pos _)
    rw [le_div_iff₀ hrad_phi_pos, hrad_phi, Nat.cast_mul]
    calc (∏ p ∈ I.attach, (p.1 : ℝ) ^ (a p.1 p.2 + 1)) *
          (((UniqueFactorizationMonoid.radical u : ℕ) : ℝ) *
            ((UniqueFactorizationMonoid.radical (baseProd I a) : ℕ) : ℝ))
        = ((UniqueFactorizationMonoid.radical u : ℕ) : ℝ) *
            ((∏ p ∈ I.attach, (p.1 : ℝ) ^ (a p.1 p.2 + 1)) *
              ((UniqueFactorizationMonoid.radical (baseProd I a) : ℕ) : ℝ)) := by ring
      _ = ((UniqueFactorizationMonoid.radical u : ℕ) : ℝ) * ((baseProd I a : ℕ) : ℝ) := by
            congr 1
            exact_mod_cast hdiv_nat
      _ ≤ (u : ℝ) * ((baseProd I a : ℕ) : ℝ) := by
            have hru : ((UniqueFactorizationMonoid.radical u : ℕ) : ℝ) ≤ (u : ℝ) :=
              Nat.cast_le.mpr hrad_u_le
            exact mul_le_mul_of_nonneg_right hru (Nat.cast_nonneg _)
      _ = ((cofactorMap ⟨I, a, u⟩ : ℕ) : ℝ) := by dsimp only [cofactorMap]; push_cast; ring
  have hU_card : ∀ I ∈ P.powersetCard K, ∀ a ∈ Aset I,
      (x : ℝ) / (2 * ((baseProd I a : ℕ) : ℝ)) ≤ ((Uset I a).card : ℝ) := by
    intro I hI a ha
    let Y : ℕ := x / baseProd I a
    have hbp_pos : 0 < baseProd I a := hbase_pos I hI a ha
    have hbp_le : ((baseProd I a : ℕ) : ℝ) ≤ (x : ℝ) / 8 := hbase_le I hI a ha
    have hY_ge8 : 8 ≤ Y := by
      have h1 : 8 * baseProd I a ≤ x := by
        have h1r : ((8 * baseProd I a : ℕ) : ℝ) ≤ (x : ℝ) := by
          push_cast
          linarith
        exact Nat.cast_le.mp h1r
      exact (Nat.le_div_iff_mul_le hbp_pos).mpr h1
    have hY_real : (x : ℝ) / ((baseProd I a : ℕ) : ℝ) - 1 ≤ (Y : ℝ) := by
      have hlt : x < (Y + 1) * baseProd I a := by
        simpa [Y, add_mul, one_mul] using Nat.lt_div_mul_add hbp_pos (a := x)
      have hlt_r : (x : ℝ) < ((Y : ℝ) + 1) * ((baseProd I a : ℕ) : ℝ) := by exact_mod_cast hlt
      have hbp_r : (0 : ℝ) < ((baseProd I a : ℕ) : ℝ) := Nat.cast_pos.mpr hbp_pos
      have := (div_lt_iff₀ hbp_r).mpr hlt_r
      linarith
    let bad1 := (Finset.Icc 1 Y).filter (fun u ↦ ∃ p ∈ I, p ∣ u)
    let bad2 := (Finset.Icc 1 Y).filter (fun u ↦ ∃ p ∈ P \ I, p ^ 2 ∣ u)
    have hcomp : Finset.Icc 1 Y ⊆ Uset I a ∪ (bad1 ∪ bad2) := by
      intro u hu
      by_cases huU : u ∈ Uset I a
      · exact Finset.mem_union_left _ huU
      · refine Finset.mem_union_right _ ?_
        dsimp only [Uset] at huU
        rw [Finset.mem_filter] at huU
        have hnot : ¬ ((∀ p ∈ I, ¬ p ∣ u) ∧ (∀ p ∈ P \ I, ¬ p ^ 2 ∣ u)) :=
          fun h ↦ huU ⟨hu, h⟩
        rw [not_and_or] at hnot
        push Not at hnot
        rcases hnot with ⟨p, hpI, hpu⟩ | ⟨p, hpP, hppu⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, p, hpI, hpu⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, p, hpP, hppu⟩)
    have hbad1_le : (bad1.card : ℝ) ≤ (Y : ℝ) * ((K : ℝ) / z) := by
      have hsub : bad1 ⊆ I.biUnion fun p ↦ (Finset.Icc 1 Y).filter (fun u ↦ p ∣ u) := by
        intro u hu
        rw [Finset.mem_filter] at hu
        rcases hu.2 with ⟨p, hpI, hpu⟩
        exact Finset.mem_biUnion.mpr ⟨p, hpI, Finset.mem_filter.mpr ⟨hu.1, hpu⟩⟩
      have hcard_p : ∀ p ∈ I, (((Finset.Icc 1 Y).filter (fun u ↦ p ∣ u)).card : ℝ) ≤
          (Y : ℝ) / z := by
        intro p hpI
        have hp_pr := hP p ((Finset.mem_powersetCard.mp hI).1 hpI)
        have hp_pos : 0 < p := hp_pr.pos
        have hp_gt : z < (p : ℝ) := hzP p ((Finset.mem_powersetCard.mp hI).1 hpI)
        have hinj :
            ((Finset.Icc 1 Y).filter (fun u ↦ p ∣ u)).card ≤ (Finset.Icc 1 (Y / p)).card := by
          refine Finset.card_le_card_of_injOn (fun u ↦ u / p) ?_ ?_
          · intro u hu
            rcases Finset.mem_filter.mp hu with ⟨huI, q, rfl⟩
            have hq_pos : 0 < q := by
              by_contra hq0
              have : q = 0 := by omega
              subst this
              simp at huI
            dsimp only
            rw [Nat.mul_div_cancel_left q hp_pos]
            have hle : q ≤ Y / p :=
              (Nat.le_div_iff_mul_le hp_pos).mpr
                (by rw [mul_comm]; exact (Finset.mem_Icc.mp huI).2)
            exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hq_pos, hle⟩)
          · intro u₁ hu₁ u₂ hu₂ heq
            dsimp only at heq
            rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hu₁).2,
              ← Nat.mul_div_cancel' (Finset.mem_filter.mp hu₂).2, heq]
        simp only [Nat.card_Icc, add_tsub_cancel_right] at hinj
        calc (((Finset.Icc 1 Y).filter (fun u ↦ p ∣ u)).card : ℝ)
            ≤ ((Y / p : ℕ) : ℝ) := Nat.cast_le.mpr hinj
          _ ≤ (Y : ℝ) / (p : ℝ) := Nat.cast_div_le
          _ ≤ (Y : ℝ) / z := div_le_div_of_nonneg_left (Nat.cast_nonneg Y) (by linarith) hp_gt.le
      have hcard_sum :
          (bad1.card : ℝ) ≤ ∑ p ∈ I, (((Finset.Icc 1 Y).filter (fun u ↦ p ∣ u)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      calc (bad1.card : ℝ)
          ≤ ∑ _p ∈ I, ((Y : ℝ) / z) := hcard_sum.trans (Finset.sum_le_sum hcard_p)
        _ = (I.card : ℝ) * ((Y : ℝ) / z) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = (Y : ℝ) * ((K : ℝ) / z) := by
            rw [(Finset.mem_powersetCard.mp hI).2]; ring
    have hbad2_le : (bad2.card : ℝ) ≤ (Y : ℝ) * (2 / z) := by
      have hsub :
          bad2 ⊆ (P \ I).biUnion fun p ↦ (Finset.Icc 1 Y).filter (fun u ↦ p ^ 2 ∣ u) := by
        intro u hu
        rw [Finset.mem_filter] at hu
        rcases hu.2 with ⟨p, hpP, hppu⟩
        exact Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_filter.mpr ⟨hu.1, hppu⟩⟩
      let M := Finset.sup P id
      have hP_sub : P \ I ⊆ (Finset.Icc 1 M).filter (fun n : ℕ ↦ z < (n : ℝ)) := by
        intro p hp
        have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
        have hp_pr := hP p hpP
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hp_pr.one_le, Finset.le_sup (f := id) hpP⟩, hzP p hpP⟩
      have hcard_p : ∀ p ∈ P \ I, (((Finset.Icc 1 Y).filter (fun u ↦ p ^ 2 ∣ u)).card : ℝ) ≤
          (Y : ℝ) / (p : ℝ) ^ 2 := by
        intro p hp
        have hp_pr := hP p (Finset.mem_sdiff.mp hp).1
        have hp2_pos : 0 < p ^ 2 := pow_pos hp_pr.pos 2
        have hinj : ((Finset.Icc 1 Y).filter (fun u ↦ p ^ 2 ∣ u)).card ≤
            (Finset.Icc 1 (Y / p ^ 2)).card := by
          refine Finset.card_le_card_of_injOn (fun u ↦ u / p ^ 2) ?_ ?_
          · intro u hu
            rcases Finset.mem_filter.mp hu with ⟨huI, q, rfl⟩
            have hq_pos : 0 < q := by
              by_contra hq0
              have : q = 0 := by omega
              subst this
              simp at huI
            dsimp only
            rw [Nat.mul_div_cancel_left q hp2_pos]
            have hle : q ≤ Y / p ^ 2 :=
              (Nat.le_div_iff_mul_le hp2_pos).mpr
                (by rw [mul_comm]; exact (Finset.mem_Icc.mp huI).2)
            exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hq_pos, hle⟩)
          · intro u₁ hu₁ u₂ hu₂ heq
            dsimp only at heq
            rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hu₁).2,
              ← Nat.mul_div_cancel' (Finset.mem_filter.mp hu₂).2, heq]
        simp only [Nat.card_Icc, add_tsub_cancel_right] at hinj
        calc (((Finset.Icc 1 Y).filter (fun u ↦ p ^ 2 ∣ u)).card : ℝ)
            ≤ ((Y / p ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hinj
          _ ≤ (Y : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
          _ = (Y : ℝ) / (p : ℝ) ^ 2 := by push_cast; rfl
      have hcard_sum :
          (bad2.card : ℝ) ≤
            ∑ p ∈ P \ I, (((Finset.Icc 1 Y).filter (fun u ↦ p ^ 2 ∣ u)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      calc (bad2.card : ℝ)
          ≤ ∑ p ∈ P \ I, (Y : ℝ) / (p : ℝ) ^ 2 := hcard_sum.trans (Finset.sum_le_sum hcard_p)
        _ = (Y : ℝ) * ∑ p ∈ P \ I, (1 / (p : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (Y : ℝ) * ∑ n ∈ (Finset.Icc 1 M).filter (fun n : ℕ ↦ z < (n : ℝ)),
              (1 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ ↦ by positivity)
              (Nat.cast_nonneg Y)
        _ ≤ (Y : ℝ) * (2 / z) := by
            gcongr
            exact sum_Ioi_inv_sq_le_two_div (by linarith) M
    have hY_le_card : (Y : ℝ) ≤ ((Uset I a).card : ℝ) + (bad1.card : ℝ) + (bad2.card : ℝ) := by
      have hnat : Y ≤ (Uset I a).card + bad1.card + bad2.card := by
        have hc1 : (Finset.Icc 1 Y).card ≤ (Uset I a ∪ (bad1 ∪ bad2)).card :=
          Finset.card_le_card hcomp
        have hc2 : (Uset I a ∪ (bad1 ∪ bad2)).card ≤ (Uset I a).card + (bad1 ∪ bad2).card :=
          Finset.card_union_le _ _
        have hc3 : (bad1 ∪ bad2).card ≤ bad1.card + bad2.card := Finset.card_union_le _ _
        have hc0 : Y = (Finset.Icc 1 Y).card := (Nat.card_Icc 1 Y).symm.trans (by simp)
        omega
      exact_mod_cast hnat
    have hU_ge_34 : (3 / 4 : ℝ) * (Y : ℝ) ≤ ((Uset I a).card : ℝ) := by
      have hbad_sum : (bad1.card : ℝ) + (bad2.card : ℝ) ≤ (Y : ℝ) * (1 / 4 : ℝ) := by
        have h12 :
            (bad1.card : ℝ) + (bad2.card : ℝ) ≤ (Y : ℝ) * ((K : ℝ) / z) + (Y : ℝ) * (2 / z) := by
          linarith [hbad1_le, hbad2_le]
        calc (bad1.card : ℝ) + (bad2.card : ℝ)
            ≤ (Y : ℝ) * ((K : ℝ) / z) + (Y : ℝ) * (2 / z) := h12
          _ = (Y : ℝ) * ((K : ℝ) / z + 2 / z) := by ring
          _ ≤ (Y : ℝ) * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hzK (Nat.cast_nonneg Y)
      linarith
    have h34_ge : (x : ℝ) / (2 * ((baseProd I a : ℕ) : ℝ)) ≤ (3 / 4 : ℝ) * (Y : ℝ) := by
      have hY8_r : (8 : ℝ) ≤ (Y : ℝ) := Nat.ofNat_le_cast.mpr hY_ge8
      calc (x : ℝ) / (2 * ((baseProd I a : ℕ) : ℝ))
          = (1 / 2 : ℝ) * ((x : ℝ) / ((baseProd I a : ℕ) : ℝ)) := by ring
        _ ≤ (1 / 2 : ℝ) * ((Y : ℝ) + 1) := by linarith [hY_real]
        _ ≤ (3 / 4 : ℝ) * (Y : ℝ) := by linarith
    exact h34_ge.trans hU_ge_34
  have hsum_T_le :
      ∑ t ∈ T, ((cofactorMap t : ℕ) : ℝ) /
          ((UniqueFactorizationMonoid.radical (cofactorMap t) : ℕ) : ℝ) ≤
        sumDivRadical x := by
    have h1 :
        ∑ t ∈ T, ((cofactorMap t : ℕ) : ℝ) /
            ((UniqueFactorizationMonoid.radical (cofactorMap t) : ℕ) : ℝ) =
          ∑ m ∈ T.image cofactorMap, (m : ℝ) / ((UniqueFactorizationMonoid.radical m : ℕ) : ℝ) :=
      (Finset.sum_image (f := fun m : ℕ ↦
        (m : ℝ) / ((UniqueFactorizationMonoid.radical m : ℕ) : ℝ)) hphi_inj).symm
    have hsub : T.image cofactorMap ⊆ Finset.Icc 1 x := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
      exact hmem_Icc t ht
    rw [h1, sumDivRadical_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hT_ge :
      ((x : ℝ) / 4) * (L ^ K / ((K ! : ℝ) ^ 2)) *
          (K ! : ℝ) * ∑ I ∈ P.powersetCard K, ∏ p ∈ I, (1 / ((p : ℝ) * Real.log (p : ℝ))) ≤
        ∑ t ∈ T, ((cofactorMap t : ℕ) : ℝ) /
          ((UniqueFactorizationMonoid.radical (cofactorMap t) : ℕ) : ℝ) := by
    have hT_eq :
        ∑ t ∈ T, ((cofactorMap t : ℕ) : ℝ) /
            ((UniqueFactorizationMonoid.radical (cofactorMap t) : ℕ) : ℝ) =
          ∑ x_1 ∈ P.powersetCard K, ∑ x_2 ∈ (Aset x_1).sigma (fun a ↦ Uset x_1 a),
            ((cofactorMap ⟨x_1, x_2.1, x_2.2⟩ : ℕ) : ℝ) /
              ((UniqueFactorizationMonoid.radical (cofactorMap ⟨x_1, x_2.1, x_2.2⟩) : ℕ) : ℝ) := by
      dsimp only [T]
      rw [Finset.sum_sigma]
    rw [hT_eq]
    have hinner : ∀ I ∈ P.powersetCard K,
        (x : ℝ) / 2 * (L ^ K / ((K ! : ℝ) * ∏ p ∈ I, Real.log (p : ℝ))) *
            ∏ p ∈ I, (1 / (p : ℝ)) ≤
          ∑ a ∈ Aset I, ∑ u ∈ Uset I a,
            ((cofactorMap ⟨I, a, u⟩ : ℕ) : ℝ) /
              ((UniqueFactorizationMonoid.radical (cofactorMap ⟨I, a, u⟩) : ℕ) : ℝ) := by
      intro I hI
      have hI_card : I.card = K := (Finset.mem_powersetCard.mp hI).2
      have hI_pr : ∀ p ∈ I, p.Prime := fun p hp ↦ hP p ((Finset.mem_powersetCard.mp hI).1 hp)
      have hA_card := prod_log_le_rpow_sum_of_simplex hI_pr hL N
        (fun p hp ↦ hN p ((Finset.mem_powersetCard.mp hI).1 hp))
      rw [hI_card] at hA_card
      have hinner_a : ∀ a ∈ Aset I,
          (x : ℝ) / 2 * ∏ p ∈ I, (1 / (p : ℝ)) ≤
            ∑ u ∈ Uset I a, ((cofactorMap ⟨I, a, u⟩ : ℕ) : ℝ) /
              ((UniqueFactorizationMonoid.radical (cofactorMap ⟨I, a, u⟩) : ℕ) : ℝ) := by
        intro a ha
        have hterm_a : ∀ u ∈ Uset I a,
            ∏ p ∈ I.attach, (p.1 : ℝ) ^ (a p.1 p.2 + 1) ≤
              ((cofactorMap ⟨I, a, u⟩ : ℕ) : ℝ) /
                ((UniqueFactorizationMonoid.radical (cofactorMap ⟨I, a, u⟩) : ℕ) : ℝ) :=
          fun u hu ↦ hterm_ge I hI a ha u hu
        have hsum_u :
            ((Uset I a).card : ℝ) * ∏ p ∈ I.attach, (p.1 : ℝ) ^ (a p.1 p.2 + 1) ≤
              ∑ u ∈ Uset I a, ((cofactorMap ⟨I, a, u⟩ : ℕ) : ℝ) /
                ((UniqueFactorizationMonoid.radical (cofactorMap ⟨I, a, u⟩) : ℕ) : ℝ) := by
          have := Finset.sum_le_sum hterm_a
          simpa [Finset.sum_const, nsmul_eq_mul] using this
        have hU_ge := hU_card I hI a ha
        have hprod_id :
            ((baseProd I a : ℕ) : ℝ)⁻¹ * ∏ p ∈ I.attach, (p.1 : ℝ) ^ (a p.1 p.2 + 1) =
              ∏ p ∈ I, (1 / (p : ℝ)) := by
          have hbp_r :
              ((baseProd I a : ℕ) : ℝ) = ∏ p ∈ I.attach, (p.1 : ℝ) ^ (a p.1 p.2 + 2) := by
            dsimp only [baseProd]
            push_cast
            rfl
          rw [hbp_r, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
          have hcongr :
              ∏ p ∈ I.attach, ((p.1 : ℝ) ^ (a p.1 p.2 + 2))⁻¹ * (p.1 : ℝ) ^ (a p.1 p.2 + 1) =
                ∏ p ∈ I.attach, (1 / (p.1 : ℝ)) := by
            refine Finset.prod_congr rfl fun p _ ↦ ?_
            have hp_pr := hI_pr p.1 p.2
            have hp0 : (p.1 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp_pr.pos).ne'
            rw [pow_succ _ (a p.1 p.2 + 1)]
            field_simp
          rw [hcongr, Finset.prod_attach I (fun p ↦ (1 / (p : ℝ)))]
        have hprod_nn : 0 ≤ ∏ p ∈ I.attach, (p.1 : ℝ) ^ (a p.1 p.2 + 1) :=
          Finset.prod_nonneg fun p _ ↦ by positivity
        calc (x : ℝ) / 2 * ∏ p ∈ I, (1 / (p : ℝ))
            = (x : ℝ) / (2 * ((baseProd I a : ℕ) : ℝ)) *
                ∏ p ∈ I.attach, (p.1 : ℝ) ^ (a p.1 p.2 + 1) := by
                rw [← hprod_id]; ring
          _ ≤ ((Uset I a).card : ℝ) * ∏ p ∈ I.attach, (p.1 : ℝ) ^ (a p.1 p.2 + 1) :=
                mul_le_mul_of_nonneg_right hU_ge hprod_nn
          _ ≤ ∑ u ∈ Uset I a, ((cofactorMap ⟨I, a, u⟩ : ℕ) : ℝ) /
                ((UniqueFactorizationMonoid.radical (cofactorMap ⟨I, a, u⟩) : ℕ) : ℝ) := hsum_u
      have hfactor_nn : 0 ≤ (x : ℝ) / 2 * ∏ p ∈ I, (1 / (p : ℝ)) := by
        have hx0 : 0 ≤ (x : ℝ) := Nat.cast_nonneg x
        have hp_nn : 0 ≤ ∏ p ∈ I, (1 / (p : ℝ)) := Finset.prod_nonneg fun _ _ ↦ by positivity
        positivity
      calc (x : ℝ) / 2 * (L ^ K / ((K ! : ℝ) * ∏ p ∈ I, Real.log (p : ℝ))) *
              ∏ p ∈ I, (1 / (p : ℝ))
          = (L ^ K / ((K ! : ℝ) * ∏ p ∈ I, Real.log (p : ℝ))) *
              ((x : ℝ) / 2 * ∏ p ∈ I, (1 / (p : ℝ))) := by ring
        _ ≤ ((Aset I).card : ℝ) * ((x : ℝ) / 2 * ∏ p ∈ I, (1 / (p : ℝ))) :=
              mul_le_mul_of_nonneg_right hA_card hfactor_nn
        _ = ∑ _a ∈ Aset I, ((x : ℝ) / 2 * ∏ p ∈ I, (1 / (p : ℝ))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ Aset I, ∑ u ∈ Uset I a,
              ((cofactorMap ⟨I, a, u⟩ : ℕ) : ℝ) /
                ((UniqueFactorizationMonoid.radical (cofactorMap ⟨I, a, u⟩) : ℕ) : ℝ) :=
              Finset.sum_le_sum hinner_a
    have houter :
        ∑ I ∈ P.powersetCard K,
            (x : ℝ) / 2 * (L ^ K / ((K ! : ℝ) * ∏ p ∈ I, Real.log (p : ℝ))) *
              ∏ p ∈ I, (1 / (p : ℝ)) ≤
          ∑ x_1 ∈ P.powersetCard K, ∑ x_2 ∈ (Aset x_1).sigma (fun a ↦ Uset x_1 a),
            ((cofactorMap ⟨x_1, x_2.1, x_2.2⟩ : ℕ) : ℝ) /
              ((UniqueFactorizationMonoid.radical (cofactorMap ⟨x_1, x_2.1, x_2.2⟩) : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun I hI ↦ ?_
      rw [Finset.sum_sigma]
      exact hinner I hI
    have hsum_lhs_eq :
        ∑ I ∈ P.powersetCard K,
            (x : ℝ) / 2 * (L ^ K / ((K ! : ℝ) * ∏ p ∈ I, Real.log (p : ℝ))) *
              ∏ p ∈ I, (1 / (p : ℝ)) =
          ((x : ℝ) / 2) * (L ^ K / ((K ! : ℝ) ^ 2)) *
            (K ! : ℝ) * ∑ I ∈ P.powersetCard K, ∏ p ∈ I, (1 / ((p : ℝ) * Real.log (p : ℝ))) := by
      have hK_ne : (K ! : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos K)).ne'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      have hprod_mul :
          (∏ p ∈ I, Real.log (p : ℝ))⁻¹ * (∏ p ∈ I, (1 / (p : ℝ))) =
            ∏ p ∈ I, (1 / ((p : ℝ) * Real.log (p : ℝ))) := by
        rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        ring
      calc (x : ℝ) / 2 * (L ^ K / ((K ! : ℝ) * ∏ p ∈ I, Real.log (p : ℝ))) *
              ∏ p ∈ I, (1 / (p : ℝ))
          = ((x : ℝ) / 2) * (L ^ K / ((K ! : ℝ) ^ 2)) * (K ! : ℝ) *
              ((∏ p ∈ I, Real.log (p : ℝ))⁻¹ * ∏ p ∈ I, (1 / (p : ℝ))) := by
              field_simp
        _ = ((x : ℝ) / 2) * (L ^ K / ((K ! : ℝ) ^ 2)) * (K ! : ℝ) *
              ∏ p ∈ I, (1 / ((p : ℝ) * Real.log (p : ℝ))) := by
              rw [hprod_mul]
    have hhalf_ge_quarter :
        ((x : ℝ) / 4) * (L ^ K / ((K ! : ℝ) ^ 2)) *
            (K ! : ℝ) * ∑ I ∈ P.powersetCard K, ∏ p ∈ I, (1 / ((p : ℝ) * Real.log (p : ℝ))) ≤
          ((x : ℝ) / 2) * (L ^ K / ((K ! : ℝ) ^ 2)) *
            (K ! : ℝ) * ∑ I ∈ P.powersetCard K, ∏ p ∈ I, (1 / ((p : ℝ) * Real.log (p : ℝ))) := by
      have hx0 : 0 ≤ (x : ℝ) := Nat.cast_nonneg x
      have hL0 : 0 ≤ L ^ K := pow_nonneg hL K
      have hsum0 : 0 ≤ ∑ I ∈ P.powersetCard K, ∏ p ∈ I, (1 / ((p : ℝ) * Real.log (p : ℝ))) := by
        refine Finset.sum_nonneg fun I hI ↦ Finset.prod_nonneg fun p hp ↦ ?_
        have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
        positivity
      have h14 : (x : ℝ) / 4 ≤ (x : ℝ) / 2 := by linarith
      have hrest : 0 ≤ (L ^ K / ((K ! : ℝ) ^ 2)) * (K ! : ℝ) *
          ∑ I ∈ P.powersetCard K, ∏ p ∈ I, (1 / ((p : ℝ) * Real.log (p : ℝ))) := by
        positivity
      nlinarith
    linarith [hhalf_ge_quarter, hsum_lhs_eq, houter]
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
  have hfinal := hT_ge.trans hsum_T_le
  rw [le_div_iff₀ hx_pos]
  calc ((1 / 4 : ℝ) * (L ^ K / ((K ! : ℝ) ^ 2)) *
          (K ! : ℝ) * ∑ I ∈ P.powersetCard K, ∏ p ∈ I, (1 / ((p : ℝ) * Real.log (p : ℝ)))) *
          (x : ℝ)
      = ((x : ℝ) / 4) * (L ^ K / ((K ! : ℝ) ^ 2)) *
          (K ! : ℝ) * ∑ I ∈ P.powersetCard K, ∏ p ∈ I, (1 / ((p : ℝ) * Real.log (p : ℝ))) := by
          ring
    _ ≤ sumDivRadical x := hfinal

private lemma Nat.factorial_le_stirling_const (K : ℕ) (hK : 1 ≤ K) :
    (K ! : ℝ) ≤ (Real.exp 1 / Real.sqrt 2) * Real.sqrt (2 * (K : ℝ)) *
      ((K : ℝ) / Real.exp 1) ^ K := by
  have hst : Stirling.stirlingSeq K ≤ Stirling.stirlingSeq 1 := by
    rcases K with _ | K
    · omega
    · simpa using Stirling.stirlingSeq'_antitone (Nat.zero_le K)
  have hst' : (K ! : ℝ) / (Real.sqrt (2 * (K : ℝ)) * ((K : ℝ) / Real.exp 1) ^ K) ≤
      Real.exp 1 / Real.sqrt 2 := by
    rw [Stirling.stirlingSeq, Stirling.stirlingSeq_one] at hst
    exact hst
  have hden : 0 < Real.sqrt (2 * (K : ℝ)) * ((K : ℝ) / Real.exp 1) ^ K := by
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    positivity
  rw [div_le_iff₀ hden] at hst'
  linarith

/-- Asymptotic lower bound: for every $\varepsilon > 0$, eventually
$1 - \varepsilon \le \log(\mathrm{sumDivRadical}(x) / x) / \sqrt{8 \log x / \log \log x}$. -/
theorem Nat.eventually_le_log_sumDivRadical_div {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      1 - ε ≤
        Real.log (sumDivRadical x / (x : ℝ)) /
          Real.sqrt (8 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) := by
  set η : ℝ := min (ε / 16) (1 / 16)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη16 : η ≤ ε / 16 := min_le_left _ _
  have hη_small : η ≤ 1 / 16 := min_le_right _ _
  set δ : ℝ := η / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨A₀, hA₀3, hA₀⟩ := exists_theta_bounds hδ
  let Lfn : ℕ → ℝ := fun x ↦
    Real.sqrt (8 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)))
  let zfn : ℕ → ℝ := fun x ↦
    Real.sqrt (Real.log (x : ℝ)) * (Real.log (Real.log (x : ℝ))) ^ 2
  let Wfn : ℕ → ℝ := fun x ↦
    Real.exp (η * Real.sqrt (Real.log (x : ℝ)) / Real.log (Real.log (x : ℝ)))
  let Kfn : ℕ → ℕ := fun x ↦
    ⌊(1 - 2 * η) * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)))⌋₊
  let L₀fn : ℕ → ℝ := fun x ↦ (1 - 2 * η) * Real.log (x : ℝ)
  have hl₁_top : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl₂_top : Tendsto (fun x : ℕ ↦ Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hl₁_top
  have hsqrt_l₁_top : Tendsto (fun x : ℕ ↦ Real.sqrt (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hl₁_top
  have hdiv_sqrt_top :
      Tendsto (fun x : ℕ ↦ Real.sqrt (Real.log (x : ℝ)) / Real.log (Real.log (x : ℝ)))
        atTop atTop := by
    have h0 : Tendsto (fun u : ℝ ↦ Real.log u / Real.sqrt u) atTop (𝓝 0) := by
      have hlo := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      refine hlo.tendsto_div_nhds_zero.congr' ?_
      filter_upwards with u
      rw [Real.sqrt_eq_rpow]
    have hcomp := h0.comp hl₁_top
    have hpos : ∀ᶠ x : ℕ in atTop,
        0 < Real.log (Real.log (x : ℝ)) / Real.sqrt (Real.log (x : ℝ)) := by
      filter_upwards [hl₁_top.eventually_gt_atTop 1, hl₂_top.eventually_gt_atTop 0] with x h1 h2
      have := Real.sqrt_pos.mpr (by linarith : 0 < Real.log (x : ℝ))
      positivity
    have hinv := tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcomp hpos)
    refine hinv.congr' ?_
    filter_upwards with x
    simp [Function.comp_apply, inv_div]
  have hz_top : Tendsto zfn atTop atTop := by
    refine Tendsto.atTop_mul_atTop₀ hsqrt_l₁_top ?_
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hl₂_top
  have hsqrt_div_top :
      Tendsto (fun x : ℕ ↦ Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))))
        atTop atTop :=
    tendsto_sqrt_mul_log_div_log_log (by norm_num)
  have hK_top : Tendsto Kfn atTop atTop := by
    have hmul : Tendsto
        (fun x : ℕ ↦ (1 - 2 * η) * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))))
        atTop atTop :=
      Tendsto.const_mul_atTop (by linarith : 0 < 1 - 2 * η) hsqrt_div_top
    exact tendsto_nat_floor_atTop.comp hmul
  have hz_lt_W : ∀ᶠ x : ℕ in atTop, zfn x ≤ Wfn x := by
    have hlog_div :
        Tendsto (fun x : ℕ ↦ Real.log (zfn x) / Real.log (Wfn x)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℕ ↦
          ((1 / 2 : ℝ) * Real.log (Real.log (x : ℝ)) +
            2 * Real.log (Real.log (Real.log (x : ℝ)))) /
            (η * Real.sqrt (Real.log (x : ℝ)) / Real.log (Real.log (x : ℝ)))) atTop (𝓝 0) := by
        have hterm1 : Tendsto
            (fun x : ℕ ↦ ((Real.log (Real.log (x : ℝ))) ^ 2 / Real.sqrt (Real.log (x : ℝ))))
            atTop (𝓝 0) := by
          have hlo : (fun u : ℝ ↦ (Real.log u) ^ (2 : ℝ)) =o[atTop] (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) :=
            isLittleO_log_rpow_rpow_atTop 2 (by norm_num)
          refine (hlo.tendsto_div_nhds_zero.comp hl₁_top).congr' ?_
          filter_upwards [hl₁_top.eventually_gt_atTop 0] with x hx
          simp [Function.comp_apply, Real.sqrt_eq_rpow]
        have hterm2 : Tendsto
            (fun x : ℕ ↦ (Real.log (Real.log (Real.log (x : ℝ))) * Real.log (Real.log (x : ℝ))) /
              Real.sqrt (Real.log (x : ℝ))) atTop (𝓝 0) := by
          have hlim_l : Tendsto (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u) atTop (𝓝 0) :=
            (Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
          have hprod := (hlim_l.comp hl₁_top).mul hterm1
          refine (hprod.congr' ?_).trans (by rw [zero_mul])
          filter_upwards [hl₂_top.eventually_gt_atTop 0] with x hl2
          simp only [Function.comp_apply]
          field_simp
        have hcomb := ((tendsto_const_nhds (x := (1 / (2 * η) : ℝ))).mul hterm1).add
          ((tendsto_const_nhds (x := (2 / η : ℝ))).mul hterm2)
        refine (hcomb.congr' ?_).trans (by simp)
        filter_upwards [hl₁_top.eventually_gt_atTop 0, hl₂_top.eventually_gt_atTop 0] with x hl1 hl2
        field_simp
      refine h1.congr' ?_
      filter_upwards [hl₁_top.eventually_gt_atTop 1, hl₂_top.eventually_gt_atTop 1] with x hl1 hl2
      have hl1_pos : 0 < Real.log (x : ℝ) := by linarith
      have hl2_pos : 0 < Real.log (Real.log (x : ℝ)) := by linarith
      dsimp only [zfn, Wfn]
      rw [Real.log_mul (Real.sqrt_pos.mpr hl1_pos).ne' (pow_ne_zero 2 hl2_pos.ne'),
        Real.log_sqrt hl1_pos.le, Real.log_pow, Real.log_exp]
      simp only [Nat.cast_ofNat]
      ring
    filter_upwards [hz_top.eventually_gt_atTop 1, hdiv_sqrt_top.eventually_gt_atTop 0,
      hlog_div.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with x hz1 hdiv0 hrat
    have hW_log_pos : 0 < Real.log (Wfn x) := by
      dsimp only [Wfn]
      rw [Real.log_exp, mul_div_assoc]
      exact mul_pos hη hdiv0
    have hlog_le : Real.log (zfn x) ≤ Real.log (Wfn x) := by
      have := (div_le_iff₀ hW_log_pos).mp hrat
      linarith
    exact (Real.log_le_log_iff (by linarith) (Real.exp_pos _)).mp hlog_le
  have hlogz_ratio :
      Tendsto (fun x : ℕ ↦ Real.log (zfn x) / Real.log (Real.log (x : ℝ))) atTop (𝓝 (1 / 2)) := by
    have hterm : Tendsto
        (fun x : ℕ ↦ 2 * (Real.log (Real.log (Real.log (x : ℝ))) / Real.log (Real.log (x : ℝ))))
        atTop (𝓝 0) := by
      have h := (Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero.comp hl₂_top
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul h
    have heq :
        (fun x : ℕ ↦ Real.log (zfn x) / Real.log (Real.log (x : ℝ))) =ᶠ[atTop]
          (fun x : ℕ ↦ (1 / 2 : ℝ) +
            2 * (Real.log (Real.log (Real.log (x : ℝ))) / Real.log (Real.log (x : ℝ)))) := by
      filter_upwards [hl₁_top.eventually_gt_atTop 0, hl₂_top.eventually_gt_atTop 0] with x hl1 hl2
      dsimp only [zfn]
      rw [Real.log_mul (Real.sqrt_pos.mpr hl1).ne' (pow_ne_zero 2 hl2.ne'),
        Real.log_sqrt hl1.le, Real.log_pow]
      simp only [Nat.cast_ofNat]
      field_simp
    refine (Tendsto.congr' heq.symm ?_)
    simpa using tendsto_const_nhds.add hterm
  have hlogW_div_logz :
      Tendsto (fun x : ℕ ↦ Real.log (zfn x) / Real.log (Wfn x)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun x : ℕ ↦ Real.log (zfn x) / Real.log (Real.log (x : ℝ)))
        atTop (𝓝 (1 / 2)) := hlogz_ratio
    have hden : Tendsto (fun x : ℕ ↦ Real.log (Wfn x) / Real.log (Real.log (x : ℝ)))
        atTop atTop := by
      have h1 : Tendsto (fun x : ℕ ↦
          η * (Real.sqrt (Real.log (x : ℝ)) / (Real.log (Real.log (x : ℝ))) ^ 2))
          atTop atTop := by
        have hlo :
            (fun u : ℝ ↦ (Real.log u) ^ (2 : ℝ)) =o[atTop] (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) :=
          isLittleO_log_rpow_rpow_atTop 2 (by norm_num)
        have h0 := hlo.tendsto_div_nhds_zero.comp hl₁_top
        have hpos : ∀ᶠ x : ℕ in atTop,
            0 < (Real.log (Real.log (x : ℝ))) ^ 2 / Real.sqrt (Real.log (x : ℝ)) := by
          filter_upwards [hl₁_top.eventually_gt_atTop 1,
            hl₂_top.eventually_gt_atTop 0] with x hl1 hl2
          have := Real.sqrt_pos.mpr (by linarith : 0 < Real.log (x : ℝ))
          positivity
        have hinv := tendsto_inv_nhdsGT_zero.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (h0.congr' (by
              filter_upwards [hl₁_top.eventually_gt_atTop 0] with x hx
              simp [Function.comp_apply, Real.sqrt_eq_rpow])) hpos)
        refine Tendsto.const_mul_atTop hη (hinv.congr' ?_)
        filter_upwards with x
        simp [inv_div]
      refine h1.congr' ?_
      filter_upwards with x
      dsimp only [Wfn]
      rw [Real.log_exp]
      ring
    have hdiv := hnum.div_atTop hden
    refine hdiv.congr' ?_
    filter_upwards [hl₂_top.eventually_gt_atTop 0] with x hl2
    field_simp
  have hKz_o : Tendsto (fun x : ℕ ↦ (Kfn x : ℝ) / zfn x + 2 / zfn x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℕ ↦ (Kfn x : ℝ) / zfn x) atTop (𝓝 0) := by
      have hmain : Tendsto (fun x : ℕ ↦ Real.sqrt 2 / (Real.log (Real.log (x : ℝ))) ^ 2)
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hl₂_top)
      refine squeeze_zero' (Eventually.of_forall fun x ↦ by
          have hz_nn : 0 ≤ zfn x := by dsimp only [zfn]; positivity
          exact div_nonneg (Nat.cast_nonneg _) hz_nn) ?_ hmain
      filter_upwards [hl₁_top.eventually_gt_atTop 0, hl₂_top.eventually_ge_atTop 1] with x hl1 hl2
      have hfl : (Kfn x : ℝ) ≤
          (1 - 2 * η) * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) :=
        Nat.floor_le (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
      have hsqrt_le : Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) ≤
          Real.sqrt 2 * Real.sqrt (Real.log (x : ℝ)) := by
        rw [← Real.sqrt_mul (by norm_num)]
        refine Real.sqrt_le_sqrt ?_
        calc 2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))
            ≤ 2 * Real.log (x : ℝ) / 1 := by gcongr
          _ = 2 * Real.log (x : ℝ) := div_one _
      have hK_le : (Kfn x : ℝ) ≤ Real.sqrt 2 * Real.sqrt (Real.log (x : ℝ)) := by
        have h1m : 1 - 2 * η ≤ 1 := by linarith
        have hsr_nn : 0 ≤ Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) :=
          Real.sqrt_nonneg _
        calc (Kfn x : ℝ)
            ≤ (1 - 2 * η) * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) := hfl
          _ ≤ 1 * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) :=
              mul_le_mul_of_nonneg_right h1m hsr_nn
          _ = Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) := one_mul _
          _ ≤ Real.sqrt 2 * Real.sqrt (Real.log (x : ℝ)) := hsqrt_le
      have hsqrt_pos : 0 < Real.sqrt (Real.log (x : ℝ)) := Real.sqrt_pos.mpr hl1
      have hz_pos : 0 < zfn x := by dsimp only [zfn]; positivity
      calc (Kfn x : ℝ) / zfn x
          ≤ (Real.sqrt 2 * Real.sqrt (Real.log (x : ℝ))) / zfn x :=
            div_le_div_of_nonneg_right hK_le hz_pos.le
        _ = Real.sqrt 2 / (Real.log (Real.log (x : ℝ))) ^ 2 := by
            dsimp only [zfn]
            field_simp
    have h2 : Tendsto (fun x : ℕ ↦ 2 / zfn x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hz_top
    simpa using h1.add h2
  have hKQ_o :
      Tendsto (fun x : ℕ ↦
        ((Kfn x : ℝ) * (1 / (zfn x * Real.log (zfn x)))) / (1 / Real.log (zfn x))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℕ ↦ (Kfn x : ℝ) / zfn x) atTop (𝓝 0) := by
      have h2 : Tendsto (fun x : ℕ ↦ 2 / zfn x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hz_top
      have hsub := hKz_o.sub h2
      refine (hsub.congr' ?_).trans (by simp)
      filter_upwards with x
      ring
    refine h1.congr' ?_
    filter_upwards [hz_top.eventually_gt_atTop 1] with x hz1
    have hlogz : Real.log (zfn x) ≠ 0 := (Real.log_pos hz1).ne'
    field_simp
  have hK_ratio :
      Tendsto (fun x : ℕ ↦ (Kfn x : ℝ) /
        ((1 - 2 * η) * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)))))
        atTop (𝓝 1) := by
    let yfn : ℕ → ℝ := fun x ↦
      (1 - 2 * η) * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)))
    have hy_top : Tendsto yfn atTop atTop :=
      Tendsto.const_mul_atTop (by linarith : 0 < 1 - 2 * η) hsqrt_div_top
    have hlow : Tendsto (fun x : ℕ ↦ 1 - 1 / yfn x) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hy_top)
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hy_top.eventually_gt_atTop 0] with x hy
      have h1 : yfn x - 1 < (Kfn x : ℝ) := Nat.sub_one_lt_floor (yfn x)
      rw [le_div_iff₀ hy]
      calc (1 - 1 / yfn x) * yfn x = yfn x - 1 := by field_simp
        _ ≤ (Kfn x : ℝ) := h1.le
    · filter_upwards [hy_top.eventually_gt_atTop 0] with x hy
      exact (div_le_one hy).mpr (Nat.floor_le hy.le)
  have hM_lower :
      ∀ᶠ x : ℕ in atTop,
        (1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ))) ≤
          (∑ p ∈ (Nat.primesLE ⌊Wfn x⌋₊).filter (fun p : ℕ ↦ zfn x < (p : ℝ)),
              1 / ((p : ℝ) * Real.log (p : ℝ))) -
            (Kfn x : ℝ) * (1 / (zfn x * Real.log (zfn x))) := by
    have hinv_z_div : Tendsto (fun x : ℕ ↦ 1 / Real.log (zfn x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hz_top)
    have hlogz_eq :
        Tendsto (fun x : ℕ ↦ (1 / Real.log (zfn x)) / (2 / Real.log (Real.log (x : ℝ))))
          atTop (𝓝 1) := by
      have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
      have hinv := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hlogz_ratio.inv₀ hne)
      refine (hinv.congr' ?_).trans (by norm_num)
      filter_upwards [hz_top.eventually_gt_atTop 1, hl₂_top.eventually_gt_atTop 0] with x hz1 hl2
      have hlogz : Real.log (zfn x) ≠ 0 := (Real.log_pos hz1).ne'
      field_simp
    have htail_o :
        Tendsto (fun x : ℕ ↦
          ((2 * δ) / (Real.log (zfn x)) ^ 2 + (1 - δ) / Real.log (Wfn x) +
            (Kfn x : ℝ) * (1 / (zfn x * Real.log (zfn x)))) / (1 / Real.log (zfn x)))
          atTop (𝓝 0) := by
      have ht1 : Tendsto (fun x : ℕ ↦ (2 * δ) / Real.log (zfn x)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := 2 * δ)).mul hinv_z_div
      have ht2 : Tendsto (fun x : ℕ ↦ (1 - δ) * (Real.log (zfn x) / Real.log (Wfn x)))
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 1 - δ)).mul hlogW_div_logz
      have ht3 : Tendsto
          (fun x : ℕ ↦ ((Kfn x : ℝ) * (1 / (zfn x * Real.log (zfn x)))) / (1 / Real.log (zfn x)))
          atTop (𝓝 0) := hKQ_o
      have hsum := (ht1.add ht2).add ht3
      refine (hsum.congr' ?_).trans (by simp)
      filter_upwards [hz_top.eventually_gt_atTop 1, hdiv_sqrt_top.eventually_gt_atTop 0] with
        x hz1 hdiv
      have hlogz : Real.log (zfn x) ≠ 0 := (Real.log_pos hz1).ne'
      have hlogW : Real.log (Wfn x) ≠ 0 := by
        dsimp only [Wfn]
        rw [Real.log_exp]
        have : 0 < η * Real.sqrt (Real.log (x : ℝ)) / Real.log (Real.log (x : ℝ)) := by
          rw [mul_div_assoc]
          exact mul_pos hη hdiv
        exact this.ne'
      field_simp
    filter_upwards [hz_top.eventually_ge_atTop A₀, hz_top.eventually_ge_atTop 3, hz_lt_W,
      hl₂_top.eventually_gt_atTop 0, hdiv_sqrt_top.eventually_gt_atTop 0,
      htail_o.eventually_le_const (by positivity : (0 : ℝ) < δ / 2),
      hlogz_eq.eventually (Ioo_mem_nhds (by linarith : 1 - δ / 2 < 1)
        (by linarith : 1 < 1 + δ / 2))] with
      x hzA₀ hz3 hzw hl2 hdiv htail_bd hrat_bd
    have hlogz_pos : 0 < Real.log (zfn x) := Real.log_pos (by linarith)
    have hW_ge_z : zfn x ≤ Wfn x := hzw
    have htheta_bd : ∀ t ∈ Set.Icc (zfn x) (Wfn x),
        (1 - δ) * t ≤ Chebyshev.theta t ∧ Chebyshev.theta t ≤ (1 + δ) * t :=
      fun t ht ↦ hA₀ t (hzA₀.trans ht.1)
    have hAb := sum_Ioc_prime_inv_mul_log_ge (by linarith) hW_ge_z htheta_bd
    have hsub_eq :
        (Nat.primesLE ⌊Wfn x⌋₊).filter (fun p : ℕ ↦ zfn x < (p : ℝ)) =
          (Finset.Ioc ⌊zfn x⌋₊ ⌊Wfn x⌋₊).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hpW, hp_pr⟩, hpz⟩
        exact ⟨⟨(Nat.floor_lt (by linarith)).mpr hpz, hpW⟩, hp_pr⟩
      · rintro ⟨⟨hpz, hpW⟩, hp_pr⟩
        exact ⟨⟨hpW, hp_pr⟩, (Nat.floor_lt (by linarith)).mp hpz⟩
    rw [hsub_eq]
    have h1_minus_sum :
        (1 - δ) / Real.log (zfn x) - (1 + δ - (1 - δ)) / (Real.log (zfn x)) ^ 2 -
            (1 - δ) / Real.log (Wfn x) - (Kfn x : ℝ) * (1 / (zfn x * Real.log (zfn x))) ≥
          (1 - 3 / 2 * δ) / Real.log (zfn x) := by
      have htail_val :
          (2 * δ) / (Real.log (zfn x)) ^ 2 + (1 - δ) / Real.log (Wfn x) +
              (Kfn x : ℝ) * (1 / (zfn x * Real.log (zfn x))) ≤
            (δ / 2) * (1 / Real.log (zfn x)) :=
        (div_le_iff₀ (by positivity : 0 < 1 / Real.log (zfn x))).mp htail_bd
      have h2δ : 1 + δ - (1 - δ) = 2 * δ := by ring
      rw [h2δ]
      linarith [show (1 - δ) / Real.log (zfn x) - (δ / 2) * (1 / Real.log (zfn x)) =
        (1 - 3 / 2 * δ) / Real.log (zfn x) by ring]
    have hlogz_lower : (1 - δ / 2) * (2 / Real.log (Real.log (x : ℝ))) ≤ 1 / Real.log (zfn x) :=
      (le_div_iff₀ (by positivity : 0 < 2 / Real.log (Real.log (x : ℝ)))).mp hrat_bd.1.le
    have hprod_ge : (1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ))) ≤
        (1 - 3 / 2 * δ) * (1 - δ / 2) * (2 / Real.log (Real.log (x : ℝ))) := by
      have h2l_nn : 0 ≤ 2 / Real.log (Real.log (x : ℝ)) := by positivity
      have hcoef : 1 - 3 * δ ≤ (1 - 3 / 2 * δ) * (1 - δ / 2) := by
        have hδ_pos : 0 ≤ δ := hδ.le
        nlinarith [mul_nonneg hδ_pos hδ_pos]
      exact mul_le_mul_of_nonneg_right hcoef h2l_nn
    have h1m32d : 0 ≤ 1 - 3 / 2 * δ := by dsimp only [δ]; linarith
    calc (1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ)))
        ≤ (1 - 3 / 2 * δ) * ((1 - δ / 2) * (2 / Real.log (Real.log (x : ℝ)))) := by
          linarith [hprod_ge]
      _ ≤ (1 - 3 / 2 * δ) * (1 / Real.log (zfn x)) :=
          mul_le_mul_of_nonneg_left hlogz_lower h1m32d
      _ = (1 - 3 / 2 * δ) / Real.log (zfn x) := by ring
      _ ≤ (1 - δ) / Real.log (zfn x) - (1 + δ - (1 - δ)) / (Real.log (zfn x)) ^ 2 -
            (1 - δ) / Real.log (Wfn x) - (Kfn x : ℝ) * (1 / (zfn x * Real.log (zfn x))) :=
          h1_minus_sum
      _ ≤ (∑ p ∈ (Finset.Ioc ⌊zfn x⌋₊ ⌊Wfn x⌋₊).filter Nat.Prime,
              1 / ((p : ℝ) * Real.log (p : ℝ))) -
            (Kfn x : ℝ) * (1 / (zfn x * Real.log (zfn x))) := by linarith [hAb]
  have hLfn_top : Tendsto Lfn atTop atTop := by
    refine (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) hsqrt_div_top).congr fun x ↦ ?_
    dsimp only [Lfn]
    rw [show (2 : ℝ) * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) =
      Real.sqrt 4 * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  have hprod_small : ∀ᶠ x : ℕ in atTop,
      ((Wfn x) ^ (2 * (Kfn x : ℝ)) * Real.exp (L₀fn x)) ≤ (x : ℝ) / 8 := by
    have hlog_o :
        Tendsto (fun x : ℕ ↦
          (2 * (Kfn x : ℝ) * Real.log (Wfn x) + Real.log 8) / Real.log (x : ℝ)) atTop (𝓝 0) := by
      have h1 : ∀ᶠ x : ℕ in atTop,
          0 ≤ (2 * (Kfn x : ℝ) * Real.log (Wfn x) + Real.log 8) / Real.log (x : ℝ) := by
        filter_upwards [hl₁_top.eventually_gt_atTop 1, hl₂_top.eventually_gt_atTop 0] with x hl1 hl2
        have : 0 ≤ Real.log (Wfn x) := by
          dsimp only [Wfn]
          rw [Real.log_exp]
          have := Real.sqrt_nonneg (Real.log (x : ℝ))
          positivity
        have : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
        positivity
      have h2 : ∀ᶠ x : ℕ in atTop,
          (2 * (Kfn x : ℝ) * Real.log (Wfn x) + Real.log 8) / Real.log (x : ℝ) ≤
            (4 * η / (Real.log (Real.log (x : ℝ))) ^ (3 / 2 : ℝ)) +
              Real.log 8 / Real.log (x : ℝ) := by
        filter_upwards [hl₁_top.eventually_gt_atTop 1, hl₂_top.eventually_gt_atTop 0] with x hl1 hl2
        have hl1_pos : 0 < Real.log (x : ℝ) := by linarith
        have hK_le : (Kfn x : ℝ) ≤
            Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) := by
          have hl10 : 0 ≤ Real.log (x : ℝ) := by linarith
          have hfl : (Kfn x : ℝ) ≤
              (1 - 2 * η) * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) :=
            Nat.floor_le (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
          nlinarith [Real.sqrt_nonneg (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)))]
        have hW_log : Real.log (Wfn x) =
            η * Real.sqrt (Real.log (x : ℝ)) / Real.log (Real.log (x : ℝ)) := by
          dsimp only [Wfn]
          exact Real.log_exp _
        have hprod_le : 2 * (Kfn x : ℝ) * Real.log (Wfn x) ≤
            2 * Real.sqrt 2 * η * Real.log (x : ℝ) /
              (Real.log (Real.log (x : ℝ))) ^ (3 / 2 : ℝ) := by
          rw [hW_log]
          have hdiv_nn : 0 ≤ 2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)) :=
            div_nonneg (by linarith) hl2.le
          have hnum_nn : 0 ≤ 2 * (Real.log (x : ℝ)) ^ 2 := by positivity
          have hsq : Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) *
              Real.sqrt (Real.log (x : ℝ)) =
              Real.sqrt 2 * Real.log (x : ℝ) / Real.sqrt (Real.log (Real.log (x : ℝ))) := by
            rw [← Real.sqrt_mul hdiv_nn,
              show 2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)) * Real.log (x : ℝ) =
                2 * (Real.log (x : ℝ)) ^ 2 / Real.log (Real.log (x : ℝ)) by ring,
              Real.sqrt_div hnum_nn, Real.sqrt_mul (by norm_num), Real.sqrt_sq hl1_pos.le]
          calc 2 * (Kfn x : ℝ) * (η * Real.sqrt (Real.log (x : ℝ)) / Real.log (Real.log (x : ℝ)))
              ≤ 2 * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) *
                  (η * Real.sqrt (Real.log (x : ℝ)) / Real.log (Real.log (x : ℝ))) := by
                    have h1 :
                        0 ≤ η * Real.sqrt (Real.log (x : ℝ)) / Real.log (Real.log (x : ℝ)) := by
                      have : 0 ≤ Real.sqrt (Real.log (x : ℝ)) := Real.sqrt_nonneg _
                      positivity
                    exact mul_le_mul_of_nonneg_right (by gcongr) h1
            _ = 2 * η * (Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) *
                  Real.sqrt (Real.log (x : ℝ))) / Real.log (Real.log (x : ℝ)) := by ring
            _ = 2 * η * (Real.sqrt 2 * Real.log (x : ℝ) / Real.sqrt (Real.log (Real.log (x : ℝ)))) /
                  Real.log (Real.log (x : ℝ)) := by rw [hsq]
            _ = 2 * Real.sqrt 2 * η * Real.log (x : ℝ) /
                  (Real.log (Real.log (x : ℝ)) * Real.sqrt (Real.log (Real.log (x : ℝ)))) := by ring
            _ = 2 * Real.sqrt 2 * η * Real.log (x : ℝ) /
                  (Real.log (Real.log (x : ℝ))) ^ (3 / 2 : ℝ) := by
                    congr 1
                    rw [Real.sqrt_eq_rpow]
                    conv_lhs => lhs; rw [← Real.rpow_one (Real.log (Real.log (x : ℝ)))]
                    rw [← Real.rpow_add hl2]
                    norm_num
        have h2sqrt2 : 2 * Real.sqrt 2 ≤ 4 := by
          have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
          linarith
        have hrpow_pos : 0 < (Real.log (Real.log (x : ℝ))) ^ (3 / 2 : ℝ) :=
          Real.rpow_pos_of_pos hl2 _
        calc (2 * (Kfn x : ℝ) * Real.log (Wfn x) + Real.log 8) / Real.log (x : ℝ)
            ≤ (2 * Real.sqrt 2 * η * Real.log (x : ℝ) /
                (Real.log (Real.log (x : ℝ))) ^ (3 / 2 : ℝ) + Real.log 8) / Real.log (x : ℝ) := by
                  gcongr
          _ ≤ (4 * η * Real.log (x : ℝ) /
                (Real.log (Real.log (x : ℝ))) ^ (3 / 2 : ℝ) + Real.log 8) / Real.log (x : ℝ) := by
                  gcongr
          _ = 4 * η / (Real.log (Real.log (x : ℝ))) ^ (3 / 2 : ℝ) +
                Real.log 8 / Real.log (x : ℝ) := by
                  field_simp
      have htop_lim : Tendsto (fun x : ℕ ↦
          4 * η / (Real.log (Real.log (x : ℝ))) ^ (3 / 2 : ℝ) + Real.log 8 / Real.log (x : ℝ))
          atTop (𝓝 0) := by
        have ht1 : Tendsto (fun x : ℕ ↦ 4 * η / (Real.log (Real.log (x : ℝ))) ^ (3 / 2 : ℝ))
            atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp hl₂_top)
        have ht2 : Tendsto (fun x : ℕ ↦ Real.log 8 / Real.log (x : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hl₁_top
        simpa using ht1.add ht2
      exact squeeze_zero' h1 h2 htop_lim
    filter_upwards [hl₁_top.eventually_gt_atTop 0, hlog_o.eventually_le_const hη] with x hl1 hbd
    have hsum_le : 2 * (Kfn x : ℝ) * Real.log (Wfn x) + Real.log 8 ≤ η * Real.log (x : ℝ) :=
      (div_le_iff₀ hl1).mp hbd
    have htotal : 2 * (Kfn x : ℝ) * Real.log (Wfn x) + L₀fn x ≤ Real.log (x : ℝ) - Real.log 8 := by
      dsimp only [L₀fn]
      have hη_le : η * Real.log (x : ℝ) ≤ (2 * η) * Real.log (x : ℝ) := by
        gcongr
        linarith
      linarith
    have hx_pos : 0 < (x : ℝ) := by
      by_contra hx0
      push Not at hx0
      have hzero : Real.log (x : ℝ) ≤ 0 := by
        by_cases hxeq : (x : ℝ) = 0
        · simp [hxeq]
        · have hxneg : (x : ℝ) < 0 := lt_of_le_of_ne hx0 hxeq
          have : (x : ℝ) ≥ 0 := Nat.cast_nonneg x
          linarith
      linarith
    have hexp := Real.exp_le_exp.mpr htotal
    rw [Real.exp_add, Real.exp_sub, Real.exp_log hx_pos,
      Real.exp_log (by norm_num : (0 : ℝ) < 8)] at hexp
    have hW_rpow : (Wfn x) ^ (2 * (Kfn x : ℝ)) = Real.exp (2 * (Kfn x : ℝ) * Real.log (Wfn x)) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), mul_comm]
    rwa [← hW_rpow] at hexp
  have hlogK_div_L :
      Tendsto (fun x : ℕ ↦
        (Real.log (1 / 4) - 2 * Real.log (Real.exp 1 / Real.sqrt 2 * Real.sqrt (2 * (Kfn x : ℝ)))) /
          Lfn x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℕ ↦ Real.log (1 / 4) / Lfn x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hLfn_top
    have h2 : Tendsto (fun x : ℕ ↦
        2 * Real.log (Real.exp 1 / Real.sqrt 2 * Real.sqrt (2 * (Kfn x : ℝ))) / Lfn x)
        atTop (𝓝 0) := by
      have hconst : Tendsto (fun x : ℕ ↦ 2 * Real.log (Real.exp 1 / Real.sqrt 2) / Lfn x)
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hLfn_top
      have hsqrt_o : Tendsto (fun x : ℕ ↦ Real.log (2 * (Kfn x : ℝ)) / Lfn x) atTop (𝓝 0) := by
        have hK_le_L : ∀ᶠ x : ℕ in atTop, 2 * (Kfn x : ℝ) ≤ Lfn x := by
          filter_upwards [hl₁_top.eventually_gt_atTop 0, hl₂_top.eventually_gt_atTop 0] with
            x hl1 hl2
          have hfl : (Kfn x : ℝ) ≤
              (1 - 2 * η) * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) :=
            Nat.floor_le (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
          have hL_eq :
              Lfn x = 2 * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) := by
            dsimp only [Lfn]
            rw [show (2 : ℝ) * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) =
              Real.sqrt 4 * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
              ← Real.sqrt_mul (by norm_num)]
            congr 1
            ring
          nlinarith [Real.sqrt_nonneg (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)))]
        have hlim_L : Tendsto (fun x : ℕ ↦ Real.log (Lfn x) / Lfn x) atTop (𝓝 0) :=
          (Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero.comp hLfn_top
        refine squeeze_zero' ?_ ?_ hlim_L
        · filter_upwards [hK_top.eventually_ge_atTop 1, hLfn_top.eventually_gt_atTop 0] with
            x hK1 hLx
          have h2K : (1 : ℝ) ≤ 2 * (Kfn x : ℝ) := by
            have : (1 : ℝ) ≤ (Kfn x : ℝ) := Nat.one_le_cast.mpr hK1
            linarith
          have hlog_nn : 0 ≤ Real.log (2 * (Kfn x : ℝ)) := Real.log_nonneg h2K
          exact div_nonneg hlog_nn hLx.le
        · filter_upwards [hK_top.eventually_ge_atTop 1, hK_le_L,
            hLfn_top.eventually_gt_atTop 0] with x hK1 hKL hLx
          have h2K : (0 : ℝ) < 2 * (Kfn x : ℝ) := by
            have : (1 : ℝ) ≤ (Kfn x : ℝ) := Nat.one_le_cast.mpr hK1
            linarith
          exact div_le_div_of_nonneg_right (Real.log_le_log h2K hKL) hLx.le
      refine ((hconst.add hsqrt_o).congr' ?_).trans (by simp)
      filter_upwards [hK_top.eventually_ge_atTop 1] with x hK1
      have hKpos : 0 < (Kfn x : ℝ) := Nat.cast_pos.mpr hK1
      have h2Kpos : 0 < 2 * (Kfn x : ℝ) := by linarith
      rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr h2Kpos).ne', Real.log_sqrt h2Kpos.le]
      ring
    refine ((h1.sub h2).congr' ?_).trans (by simp)
    filter_upwards with x
    ring
  filter_upwards [eventually_ge_atTop 16, hl₁_top.eventually_gt_atTop 0,
    hl₂_top.eventually_gt_atTop 0, hz_top.eventually_ge_atTop 2, hz_lt_W,
    hK_top.eventually_ge_atTop 1, hKz_o.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4),
    hM_lower, hprod_small,
    hlogK_div_L.eventually (Ici_mem_nhds (by linarith : -(η : ℝ) < 0)),
    hK_ratio.eventually (Ici_mem_nhds (by linarith : (1 - η : ℝ) < 1))] with
    x hx16 hl1 hl2 hz2 hzw hK1 hKz hM_bd hprod_bd hlogK_bd hK_rat_bd
  have hx1 : 1 ≤ x := by omega
  let P : Finset ℕ := (Nat.primesLE ⌊Wfn x⌋₊).filter (fun p : ℕ ↦ zfn x < (p : ℝ))
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have hzP : ∀ p ∈ P, zfn x < (p : ℝ) := fun p hp ↦ (Finset.mem_filter.mp hp).2
  let N : ℕ := ⌊L₀fn x / Real.log 2⌋₊ + 1
  have hN : ∀ p ∈ P, L₀fn x / Real.log (p : ℝ) ≤ (N : ℝ) := by
    intro p hp
    have hp_pr := hP p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp_pr.two_le
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hL₀_nn : 0 ≤ L₀fn x := by
      dsimp only [L₀fn]
      have : 0 ≤ 1 - 2 * η := by linarith
      positivity
    calc L₀fn x / Real.log (p : ℝ)
        ≤ L₀fn x / Real.log 2 :=
          div_le_div_of_nonneg_left hL₀_nn hl2 (Real.log_le_log (by norm_num) hp2)
      _ ≤ (N : ℝ) := by
          dsimp only [N]
          push_cast
          exact (Nat.lt_floor_add_one _).le
  have hprodW : ∀ I ∈ P.powersetCard (Kfn x),
      ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ) * Real.exp (L₀fn x) ≤ (x : ℝ) / 8 := by
    intro I hI
    rw [Finset.mem_powersetCard] at hI
    have hprod_le : ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ) ≤ (Wfn x) ^ (2 * (Kfn x : ℝ)) := by
      have hterm : ∀ p ∈ I, (p : ℝ) ^ 2 ≤ (Wfn x) ^ (2 : ℝ) := by
        intro p hp
        have hpW : (p : ℝ) ≤ Wfn x := by
          have hp_le : p ≤ ⌊Wfn x⌋₊ := Nat.le_of_mem_primesLE (Finset.mem_filter.mp (hI.1 hp)).1
          have hfl : (⌊Wfn x⌋₊ : ℝ) ≤ Wfn x := Nat.floor_le (Real.exp_pos _).le
          exact (Nat.cast_le.mpr hp_le).trans hfl
        have hp_nn : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
        calc (p : ℝ) ^ 2 = (p : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
          _ ≤ (Wfn x) ^ (2 : ℝ) := Real.rpow_le_rpow hp_nn hpW (by norm_num)
      have hprod_nat : ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ) = ∏ p ∈ I, (p : ℝ) ^ 2 := by
        push_cast; rfl
      rw [hprod_nat]
      have hprod_bound :
          ∏ p ∈ I, (p : ℝ) ^ 2 ≤ ∏ _p ∈ I, (Wfn x) ^ (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm
      calc ∏ p ∈ I, (p : ℝ) ^ 2
          ≤ ∏ _p ∈ I, (Wfn x) ^ (2 : ℝ) := hprod_bound
        _ = ((Wfn x) ^ (2 : ℝ)) ^ I.card := by simp
        _ = ((Wfn x) ^ (2 : ℝ)) ^ (Kfn x) := by rw [hI.2]
        _ = ((Wfn x) ^ (2 : ℝ)) ^ ((Kfn x : ℝ)) := (Real.rpow_natCast _ _).symm
        _ = (Wfn x) ^ (2 * (Kfn x : ℝ)) := by
              rw [← Real.rpow_mul (Real.exp_pos _).le, mul_comm (2 : ℝ)]
    have hexp_nn : 0 ≤ Real.exp (L₀fn x) := (Real.exp_pos _).le
    calc ((∏ p ∈ I, p ^ 2 : ℕ) : ℝ) * Real.exp (L₀fn x)
        ≤ (Wfn x) ^ (2 * (Kfn x : ℝ)) * Real.exp (L₀fn x) :=
          mul_le_mul_of_nonneg_right hprod_le hexp_nn
      _ ≤ (x : ℝ) / 8 := hprod_bd
  have hL₀_nn : 0 ≤ L₀fn x := by
    dsimp only [L₀fn]
    have : 0 ≤ 1 - 2 * η := by linarith
    positivity
  have hlower :=
    sumDivRadical_div_ge_cofactor_lower x hx1 P hP hz2 hzP (Kfn x) hL₀_nn N hN hprodW hKz
  let f : ℕ → ℝ := fun p ↦ 1 / ((p : ℝ) * Real.log (p : ℝ))
  have hf0 : ∀ p ∈ P, 0 ≤ f p := fun p hp ↦ by
    have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    positivity
  let Q : ℝ := 1 / (zfn x * Real.log (zfn x))
  have hQ : ∀ p ∈ P, f p ≤ Q := by
    intro p hp
    have hpz : zfn x < (p : ℝ) := hzP p hp
    have hlogz_pos : 0 < Real.log (zfn x) := Real.log_pos (by linarith)
    have hden_le : zfn x * Real.log (zfn x) ≤ (p : ℝ) * Real.log (p : ℝ) :=
      mul_le_mul hpz.le (Real.log_le_log (by linarith) hpz.le) hlogz_pos.le (by linarith)
    exact one_div_le_one_div_of_le (by positivity) hden_le
  have hQ0 : 0 ≤ Q := by
    have hlogz_pos : 0 < Real.log (zfn x) := Real.log_pos (by linarith)
    positivity
  have h1m3d : 0 ≤ 1 - 3 * δ := by dsimp only [δ]; linarith
  have h1m2e : 0 ≤ 1 - 2 * η := by linarith
  have hMQ_pos :
      (1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ))) ≤ (∑ p ∈ P, f p) - (Kfn x : ℝ) * Q := hM_bd
  have hKQ : (Kfn x : ℝ) * Q ≤ ∑ p ∈ P, f p := by
    have h0 : 0 ≤ (1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ))) := by positivity
    linarith
  have hfact_sum := factorial_mul_sum_powersetCard_ge P f hf0 hQ hQ0 (Kfn x) hKQ
  have hpow_ge :
      ((1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ)))) ^ (Kfn x) ≤
        ((∑ p ∈ P, f p) - (Kfn x : ℝ) * Q) ^ (Kfn x) :=
    pow_le_pow_left₀ (by positivity) hM_bd (Kfn x)
  have hstirling := factorial_le_stirling_const (Kfn x) hK1
  have hC_pos : 0 < Real.exp 1 / Real.sqrt 2 * Real.sqrt (2 * (Kfn x : ℝ)) := by
    have : 0 < (Kfn x : ℝ) := Nat.cast_pos.mpr hK1
    positivity
  have hst_sq :
      ((Kfn x)! : ℝ) ^ 2 ≤
        (Real.exp 1 / Real.sqrt 2 * Real.sqrt (2 * (Kfn x : ℝ))) ^ 2 *
          (((Kfn x : ℝ) / Real.exp 1) ^ 2) ^ (Kfn x) := by
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ ((Kfn x)! : ℝ)) hstirling 2
    rw [mul_pow, ← pow_mul, mul_comm (Kfn x) 2, pow_mul] at h1
    exact h1
  have hbase_ge_e2 :
      Real.exp 2 ≤
        L₀fn x * ((1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ)))) /
          ((Kfn x : ℝ) / Real.exp 1) ^ 2 := by
    have hK_le_y :
        (Kfn x : ℝ) ≤
          (1 - 2 * η) * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) :=
      Nat.floor_le (mul_nonneg h1m2e (Real.sqrt_nonneg _))
    have hK_sq_le :
        (Kfn x : ℝ) ^ 2 ≤
          (1 - 2 * η) ^ 2 * (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) := by
      have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ (Kfn x : ℝ)) hK_le_y 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
      exact h1
    have hnum_eq :
        L₀fn x * ((1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ)))) =
          (1 - 3 * δ) * (1 - 2 * η) * (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) := by
      dsimp only [L₀fn]
      ring
    have hK_pos : 0 < (Kfn x : ℝ) := Nat.cast_pos.mpr hK1
    have hcoef_ge : (1 - 2 * η) ^ 2 ≤ (1 - 3 * δ) * (1 - 2 * η) := by
      have h1 : 1 - 2 * η ≤ 1 - 3 * δ := by dsimp only [δ]; linarith
      rw [sq]
      exact mul_le_mul_of_nonneg_right h1 h1m2e
    have hdiv_ge1 :
        1 ≤ L₀fn x * ((1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ)))) / (Kfn x : ℝ) ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hK_pos), hnum_eq]
      calc (Kfn x : ℝ) ^ 2
          ≤ (1 - 2 * η) ^ 2 * (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) := hK_sq_le
        _ ≤ (1 - 3 * δ) * (1 - 2 * η) * (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) :=
            mul_le_mul_of_nonneg_right hcoef_ge (by positivity)
    rw [div_pow, div_div_eq_mul_div, show Real.exp 2 = (Real.exp 1) ^ 2 by
      rw [← Real.exp_nat_mul]; norm_num]
    calc (Real.exp 1) ^ 2
        = 1 * (Real.exp 1) ^ 2 := (one_mul _).symm
      _ ≤ (L₀fn x * ((1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ)))) / (Kfn x : ℝ) ^ 2) *
            (Real.exp 1) ^ 2 := mul_le_mul_of_nonneg_right hdiv_ge1 (by positivity)
      _ = L₀fn x * ((1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ)))) * (Real.exp 1) ^ 2 /
            (Kfn x : ℝ) ^ 2 := by ring
  have hmain_prod :
      (1 / 4 : ℝ) / (Real.exp 1 / Real.sqrt 2 * Real.sqrt (2 * (Kfn x : ℝ))) ^ 2 *
          (Real.exp 2) ^ (Kfn x) ≤
        sumDivRadical x / (x : ℝ) := by
    have hK_fac_pos : 0 < ((Kfn x)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (Kfn x))
    have hM_nn : 0 ≤ (1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ))) := by positivity
    have hcomb :
        (1 / 4 : ℝ) * ((L₀fn x) ^ (Kfn x) / ((Kfn x)! : ℝ) ^ 2) *
            ((1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ)))) ^ (Kfn x) ≤
          sumDivRadical x / (x : ℝ) := by
      calc (1 / 4 : ℝ) * ((L₀fn x) ^ (Kfn x) / ((Kfn x)! : ℝ) ^ 2) *
              ((1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ)))) ^ (Kfn x)
          ≤ (1 / 4 : ℝ) * ((L₀fn x) ^ (Kfn x) / ((Kfn x)! : ℝ) ^ 2) *
              (((Kfn x)! : ℝ) * ∑ I ∈ P.powersetCard (Kfn x), ∏ p ∈ I, f p) := by
                gcongr
                exact hpow_ge.trans hfact_sum
        _ = (1 / 4 : ℝ) * ((L₀fn x) ^ (Kfn x) / ((Kfn x)! : ℝ) ^ 2) *
              ((Kfn x)! : ℝ) * ∑ I ∈ P.powersetCard (Kfn x), ∏ p ∈ I, f p := by ring
        _ ≤ sumDivRadical x / (x : ℝ) := hlower
    have hfrac_le :
        (1 / 4 : ℝ) / (Real.exp 1 / Real.sqrt 2 * Real.sqrt (2 * (Kfn x : ℝ))) ^ 2 *
            (Real.exp 2) ^ (Kfn x) ≤
          (1 / 4 : ℝ) * ((L₀fn x) ^ (Kfn x) / ((Kfn x)! : ℝ) ^ 2) *
            ((1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ)))) ^ (Kfn x) := by
      have hpow_base :
          (Real.exp 2) ^ (Kfn x) ≤
            (L₀fn x) ^ (Kfn x) * ((1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ)))) ^ (Kfn x) /
              (((Kfn x : ℝ) / Real.exp 1) ^ 2) ^ (Kfn x) := by
        rw [← mul_pow, ← div_pow]
        exact pow_le_pow_left₀ (Real.exp_pos 2).le hbase_ge_e2 (Kfn x)
      have hden_pos :
          0 < (Real.exp 1 / Real.sqrt 2 * Real.sqrt (2 * (Kfn x : ℝ))) ^ 2 *
            (((Kfn x : ℝ) / Real.exp 1) ^ 2) ^ (Kfn x) := by positivity
      calc (1 / 4 : ℝ) / (Real.exp 1 / Real.sqrt 2 * Real.sqrt (2 * (Kfn x : ℝ))) ^ 2 *
              (Real.exp 2) ^ (Kfn x)
          ≤ (1 / 4 : ℝ) / (Real.exp 1 / Real.sqrt 2 * Real.sqrt (2 * (Kfn x : ℝ))) ^ 2 *
              ((L₀fn x) ^ (Kfn x) * ((1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ)))) ^ (Kfn x) /
                (((Kfn x : ℝ) / Real.exp 1) ^ 2) ^ (Kfn x)) := by
                  gcongr
        _ = (1 / 4 : ℝ) * ((L₀fn x) ^ (Kfn x) *
              ((1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ)))) ^ (Kfn x)) /
              ((Real.exp 1 / Real.sqrt 2 * Real.sqrt (2 * (Kfn x : ℝ))) ^ 2 *
                (((Kfn x : ℝ) / Real.exp 1) ^ 2) ^ (Kfn x)) := by ring
        _ ≤ (1 / 4 : ℝ) * ((L₀fn x) ^ (Kfn x) *
              ((1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ)))) ^ (Kfn x)) /
              (((Kfn x)! : ℝ) ^ 2) := by
                refine div_le_div_of_nonneg_left ?_ (pow_pos hK_fac_pos 2) hst_sq
                positivity
        _ = (1 / 4 : ℝ) * ((L₀fn x) ^ (Kfn x) / ((Kfn x)! : ℝ) ^ 2) *
              ((1 - 3 * δ) * (2 / Real.log (Real.log (x : ℝ)))) ^ (Kfn x) := by ring
    exact hfrac_le.trans hcomb
  have hlog_lhs_pos :
      0 < (1 / 4 : ℝ) / (Real.exp 1 / Real.sqrt 2 * Real.sqrt (2 * (Kfn x : ℝ))) ^ 2 *
        (Real.exp 2) ^ (Kfn x) := by
    positivity
  have hlog_main := Real.log_le_log hlog_lhs_pos hmain_prod
  rw [Real.log_mul (by positivity) (pow_ne_zero _ (Real.exp_pos 2).ne'),
    Real.log_div (by norm_num) (pow_ne_zero 2 hC_pos.ne'), Real.log_pow, Real.log_pow,
    Real.log_exp] at hlog_main
  have hL_eq : Lfn x = 2 * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) := by
    dsimp only [Lfn]
    rw [show (2 : ℝ) * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) =
      Real.sqrt 4 * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  have hL_pos : 0 < Lfn x := by
    rw [hL_eq]
    have : 0 < Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) :=
      Real.sqrt_pos.mpr (_root_.div_pos (by positivity) hl2)
    positivity
  have h2K_div_L : (1 - η) * (1 - 2 * η) ≤ ((Kfn x : ℝ) * 2) / Lfn x := by
    have hsqrt_pos :
        0 < (1 - 2 * η) * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) := by
      have : 0 < Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) :=
        Real.sqrt_pos.mpr (_root_.div_pos (by positivity) hl2)
      exact mul_pos (by linarith) this
    have hK_ge := (le_div_iff₀ hsqrt_pos).mp hK_rat_bd
    rw [hL_eq, le_div_iff₀ (by linarith [hL_pos, hL_eq])]
    calc (1 - η) * (1 - 2 * η) *
            (2 * Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))))
        = 2 * ((1 - η) * ((1 - 2 * η) *
            Real.sqrt (2 * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))))) := by
          ring
      _ ≤ 2 * (Kfn x : ℝ) := by linarith
      _ = (Kfn x : ℝ) * 2 := by ring
  have hdiv_L := div_le_div_of_nonneg_right hlog_main hL_pos.le
  have heps : 1 - ε ≤ (1 - η) * (1 - 2 * η) - η := by
    have h1 : (1 - η) * (1 - 2 * η) - η = 1 - 4 * η + 2 * η ^ 2 := by ring
    have h2 : 0 ≤ 2 * η ^ 2 := by positivity
    linarith
  have hsub_add :
      (1 - η) * (1 - 2 * η) - η ≤
        ((Kfn x : ℝ) * 2) / Lfn x +
          (Real.log (1 / 4) -
            2 * Real.log (Real.exp 1 / Real.sqrt 2 * Real.sqrt (2 * (Kfn x : ℝ)))) / Lfn x := by
    linarith [h2K_div_L, hlogK_bd]
  have hcomb_L :
      ((Kfn x : ℝ) * 2) / Lfn x +
          (Real.log (1 / 4) -
            2 * Real.log (Real.exp 1 / Real.sqrt 2 * Real.sqrt (2 * (Kfn x : ℝ)))) / Lfn x =
        (Real.log (1 / 4) -
          2 * Real.log (Real.exp 1 / Real.sqrt 2 * Real.sqrt (2 * (Kfn x : ℝ))) +
          ↑(Kfn x) * 2) / Lfn x := by
    ring
  exact heps.trans (hsub_add.trans (hcomb_L ▸ hdiv_L))




end Papers.arxiv_2401_10497

end
