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

public import Papers.arxiv_2411_11065.Basic
public import Papers.arxiv_2411_11065.RadicalSet

import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Separation.Basic
import Papers.arxiv_2411_11065.LinearFraction

/-!
# Characterization of the Boundary Condition $M = \mathbb{N}_{>-b/a}$

This module formalizes Section 5.1, Theorem 23 (`\label{Thm3.6}`) of Karin Halupczok and Marvin
Ohst, *"Density Properties of Fractions with Euler's Totient Function"* (arXiv:2411.11065),
under standard Lean axioms:

* Part (i): for $c > 0$, the admissible set $M = \mathrm{linearAdmissibleSet}\, a\, b\, c\, d$
  is infinite (`linearAdmissibleSet_infinite`) and admits the explicit reformulation
  $M = \{n \in \mathbb{N}_{>0} : n > -b/a \text{ and }
  \gamma_g(r_n)\varphi(\tau_g(r_n))/a' - d/c \le n\}$ (`linearAdmissibleSet_eq_ge_bound`);
* Part (ii): the prime radical set $P(a, b)$ is infinite (`primeRadicalSet_infinite`) and
  contained in $R'(a, b)$ (`primeRadicalSet_subset_radicalComplSet`), and for $c > 0$ we obtain
  the chains $M \cap R(a, b) \neq \emptyset \implies b/a \le d/c \implies M = \mathbb{N}_{>-b/a}$
  and $M \cap P(a, b) \neq \emptyset \implies (b - g)/a \le d/c \implies R'(a, b) \subseteq M$;
* Part (iii): for $c > 0$, $M = \mathbb{N}_{>-b/a}$ holds if and only if $d/c \ge b/a$ when
  $\rho(a, b) \ge 1$ and $d/c \ge (b - g)/a$ otherwise (`linearAdmissibleSet_eq_pos_gt_iff`);
* Negative-slope discrepancy and repair: a compiling counterexample at
  $(a, b, c, d) = (1, 0, -1, 0)$ (`thm3_6_neg_c_counterexample`) showing that the stated `≤`
  condition fails when $c < 0$, together with the repaired characterization
  `linearAdmissibleSetNeg` using the reversed inequality $\varphi(an + b)/(cn + d) \ge D$ for
  $c < 0$.

## Source correspondence

Corresponds to `PhiFractions_MO_KH_acceptedversion_for_Arxiv.tex`
(arXiv:2411.11065):
- Theorem `\label{Thm3.6}`(i): `linearAdmissibleSet_infinite`, `linearAdmissibleSet_eq_ge_bound`
- Theorem `\label{Thm3.6}`(ii): `primeRadicalSet_infinite`,
  `primeRadicalSet_subset_radicalComplSet`, `div_ge_of_inter_radicalSet_nonempty`,
  `linearAdmissibleSet_eq_pos_gt_of_div_ge`, `div_ge_sub_gcd_of_inter_primeRadicalSet_nonempty`,
  `radicalComplSet_subset_linearAdmissibleSet_of_div_ge`
- Theorem `\label{Thm3.6}`(iii): `linearAdmissibleSet_eq_pos_gt_iff`
- Negative-slope counterexample & repaired `c < 0` version: `thm3_6_neg_c_counterexample`,
  `linearAdmissibleSetNeg`, `linearAdmissibleSetNeg_eq_linearAdmissibleSet_neg`,
  `linearAdmissibleSetNeg_infinite`, `linearAdmissibleSetNeg_eq_ge_bound`,
  `div_ge_of_inter_radicalSet_nonempty_neg`, `linearAdmissibleSetNeg_eq_pos_gt_of_div_ge`,
  `div_ge_sub_gcd_of_inter_primeRadicalSet_nonempty_neg`,
  `radicalComplSet_subset_linearAdmissibleSetNeg_of_div_ge`,
  `linearAdmissibleSetNeg_eq_pos_gt_iff`

## Formalization notes

In `arXiv:2411.11065` (Section 5.1, Theorem 23), the hypothesis is written
$c \in \mathbb{R}_{\neq 0}$ while keeping the inequality
$\varphi(an + b)/(cn + d) \le a\varphi(g)/(cg)$ in the definition of $M$. Dividing through by
$c$ preserves the inequality only for $c > 0$; for $c < 0$ it reverses the inequality. At
$(a, b, c, d) = (1, 0, -1, 0)$ we have $M = \{1\}$ (finite) and $b/a = 0 \le 0 = d/c$ while
$M \neq \mathbb{N}_{>0}$ (`thm3_6_neg_c_counterexample`). The theorem holds as stated for $c > 0$,
and holds for $c < 0$ when $M$ is defined with the reversed inequality
$\varphi(an + b)/(cn + d) \ge a\varphi(g)/(cg)$ (`linearAdmissibleSetNeg`).
-/

@[expose] public section

namespace Papers.arxiv_2411_11065

/-! ### Reduced-Parameter Arithmetic Helpers -/

section Helpers

private lemma gcd_pos {a : ℕ} (ha : 0 < a) (b : ℤ) : 0 < Int.gcd a b :=
  Nat.gcd_pos_of_pos_left b.natAbs ha

private lemma a'_pos {a : ℕ} (ha : 0 < a) (b : ℤ) : 0 < a / Int.gcd a b :=
  Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b.natAbs)) (gcd_pos ha b)

private lemma gcd_mul_a' (a : ℕ) (b : ℤ) : Int.gcd a b * (a / Int.gcd a b) = a :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left a b.natAbs)

private lemma gcd_mul_b' (a : ℕ) (b : ℤ) :
    (Int.gcd a b : ℤ) * (b / (Int.gcd a b : ℤ)) = b :=
  Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)

private lemma div_eq_reduced {a : ℕ} (ha : 0 < a) (b : ℤ) :
    (b : ℝ) / (a : ℝ) = ((b / (Int.gcd a b : ℤ) : ℤ) : ℝ) / ((a / Int.gcd a b : ℕ) : ℝ) := by
  have hg : ((Int.gcd a b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (gcd_pos ha b).ne'
  have ha' : ((a / Int.gcd a b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (a'_pos ha b).ne'
  have ha_eq : (a : ℝ) = (Int.gcd a b : ℝ) * ((a / Int.gcd a b : ℕ) : ℝ) := by
    exact_mod_cast (gcd_mul_a' a b).symm
  have hb_eq : (b : ℝ) = (Int.gcd a b : ℝ) * ((b / (Int.gcd a b : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (gcd_mul_b' a b).symm
  rw [ha_eq, hb_eq]
  field_simp

private lemma sub_gcd_div_eq_reduced {a : ℕ} (ha : 0 < a) (b : ℤ) :
    ((b : ℝ) - (Int.gcd a b : ℝ)) / (a : ℝ) =
      (((b / (Int.gcd a b : ℤ) : ℤ) : ℝ) - 1) / ((a / Int.gcd a b : ℕ) : ℝ) := by
  have hg : ((Int.gcd a b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (gcd_pos ha b).ne'
  have ha' : ((a / Int.gcd a b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (a'_pos ha b).ne'
  have ha_eq : (a : ℝ) = (Int.gcd a b : ℝ) * ((a / Int.gcd a b : ℕ) : ℝ) := by
    exact_mod_cast (gcd_mul_a' a b).symm
  have hb_eq : (b : ℝ) = (Int.gcd a b : ℝ) * ((b / (Int.gcd a b : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (gcd_mul_b' a b).symm
  rw [ha_eq, hb_eq]
  field_simp

private lemma neg_div_eq_reduced {a : ℕ} (ha : 0 < a) (b : ℤ) :
    -(b : ℝ) / (a : ℝ) = -((b / (Int.gcd a b : ℤ) : ℤ) : ℝ) / ((a / Int.gcd a b : ℕ) : ℝ) := by
  rw [neg_div, neg_div, div_eq_reduced ha b]

private lemma gt_neg_div_iff_reduced_pos {a : ℕ} (ha : 0 < a) (b : ℤ) (n : ℕ) :
    -(b : ℝ) / (a : ℝ) < (n : ℝ) ↔
      0 < ((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ) := by
  set a' : ℕ := a / Int.gcd a b
  set b' : ℤ := b / (Int.gcd a b : ℤ)
  rw [neg_div_eq_reduced ha b]
  have ha'_pos : (0 : ℝ) < (a' : ℝ) := Nat.cast_pos.mpr (a'_pos ha b)
  rw [div_lt_iff₀ ha'_pos]
  constructor
  · intro h
    have hr : (0 : ℝ) < (((a' : ℤ) * (n : ℤ) + b' : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast hr
  · intro h
    have hr : (0 : ℝ) < (((a' : ℤ) * (n : ℤ) + b' : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at hr
    linarith

private lemma linear_eq_gcd_mul_reduced (a : ℕ) (b : ℤ) (n : ℕ) :
    (a : ℤ) * (n : ℤ) + b =
      (Int.gcd a b : ℤ) * (((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ)) := by
  have ha_eq : (a : ℤ) = (Int.gcd a b : ℤ) * ((a / Int.gcd a b : ℕ) : ℤ) := by
    exact_mod_cast (gcd_mul_a' a b).symm
  have hb_eq : b = (Int.gcd a b : ℤ) * (b / (Int.gcd a b : ℤ)) := (gcd_mul_b' a b).symm
  calc (a : ℤ) * (n : ℤ) + b
      = (Int.gcd a b : ℤ) * ((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) +
          (Int.gcd a b : ℤ) * (b / (Int.gcd a b : ℤ)) := by rw [← ha_eq, ← hb_eq]
    _ = (Int.gcd a b : ℤ) * (((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ)) := by
        ring

private lemma toNat_linear_eq_gcd_mul {a : ℕ} (ha : 0 < a) (b : ℤ) {n : ℕ}
    (hn : -(b : ℝ) / (a : ℝ) < (n : ℝ)) :
    ((a : ℤ) * (n : ℤ) + b).toNat =
      Int.gcd a b * (((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ)).toNat := by
  have hr_pos : 0 < ((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ) :=
    (gt_neg_div_iff_reduced_pos ha b n).mp hn
  have hr_coe :
      ((((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ)).toNat : ℤ) =
        ((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ) :=
    Int.toNat_of_nonneg hr_pos.le
  have hcast :
      ((Int.gcd a b *
        (((a / Int.gcd a b : ℕ) : ℤ) * (n : ℤ) + b / (Int.gcd a b : ℤ)).toNat : ℕ) : ℤ) =
      (a : ℤ) * (n : ℤ) + b := by
    rw [Nat.cast_mul, hr_coe, ← linear_eq_gcd_mul_reduced a b n]
  rw [← hcast, Int.toNat_natCast]

private lemma gammaPart_tauPart_of_mem_primeRadicalSet {a : ℕ} {b : ℤ} {n : ℕ}
    (hn : n ∈ primeRadicalSet a b) :
    let g := Int.gcd a b
    let r := ((a / g : ℕ) : ℤ) * (n : ℤ) + b / (g : ℤ)
    gammaPart g r = 1 ∧ tauPart g r = r.toNat := by
  rcases mem_primeRadicalSet_iff.mp hn with ⟨_, hr_pos, hp_prime, hp_ndvd⟩
  set g : ℕ := Int.gcd a b
  set r : ℤ := ((a / g : ℕ) : ℤ) * (n : ℤ) + b / (g : ℤ)
  set p : ℕ := r.toNat
  have hp_coe : (p : ℤ) = r := Int.toNat_of_nonneg hr_pos.le
  have hgam_dvd : gammaPart g p ∣ p := by
    simpa only [Int.natAbs_natCast] using gammaPart_dvd_natAbs g p
  have hgam_eq_one : gammaPart g p = 1 := by
    rcases (Nat.dvd_prime hp_prime).mp hgam_dvd with h1 | hp_eq
    · exact h1
    · exfalso
      have hmem : p ∈ (gammaPart g p).primeFactors := by
        rw [hp_eq]
        exact Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_rfl, hp_prime.ne_zero⟩
      rw [gammaPart_primeFactors, Finset.mem_filter] at hmem
      exact hp_ndvd (Int.natCast_dvd_natCast.mp hmem.2)
  have htau_eq : tauPart g p = p := by
    have hmul := gammaPart_mul_tauPart_nat hp_prime.pos g
    rw [hgam_eq_one, one_mul] at hmul
    exact hmul
  change gammaPart (g : ℤ) r = 1 ∧ tauPart (g : ℤ) r = p
  rw [← hp_coe]
  exact ⟨hgam_eq_one, htau_eq⟩

end Helpers

/-! ### Part (i): Infinitude and Explicit Lower-Bound Reformulation of $M$ -/

section PartOne

/-- For `0 < a`, `b : ℤ`, `0 < c`, and `d : ℝ`, the admissible set `linearAdmissibleSet a b c d`
is infinite. -/
theorem linearAdmissibleSet_infinite {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ} (hc : 0 < c) (d : ℝ) :
    (linearAdmissibleSet a b c d).Infinite := by
  intro hfin
  have hfin_img : (linearPhiFractionSet a b c d).Finite := by
    rw [linearPhiFractionSet_def]
    exact hfin.image _
  have hsub : Set.Ioc 0 (linearDensityLimit a b c) ⊆ linearPhiFractionSet a b c d := by
    have hcl := linearPhiFractionSet_dense_Ioc ha b hc d
    rwa [hfin_img.isClosed.closure_eq] at hcl
  exact Set.Ioc_infinite (linearDensityLimit_pos ha b hc) (hfin_img.subset hsub)

/-- Explicit reformulation of `linearAdmissibleSet a b c d` for `0 < c` in terms of `gammaPart`
and `tauPart` applied to the reduced linear form `r_n = a' * n + b'`. -/
theorem linearAdmissibleSet_eq_ge_bound {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ} (hc : 0 < c)
    (d : ℝ) :
    let g := Int.gcd a b
    let a' := a / g
    let b' := b / (g : ℤ)
    linearAdmissibleSet a b c d =
      {n : ℕ | 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ) ∧
        ((gammaPart g ((a' : ℤ) * (n : ℤ) + b') *
          (tauPart g ((a' : ℤ) * (n : ℤ) + b')).totient : ℕ) : ℝ) / (a' : ℝ) - d / c ≤
          (n : ℝ)} := by
  set g : ℕ := Int.gcd a b
  set a' : ℕ := a / g
  set b' : ℤ := b / (g : ℤ)
  have hg_pos : 0 < g := gcd_pos ha b
  have ha'_pos : 0 < a' := a'_pos ha b
  have hφg_pos : 0 < g.totient := Nat.totient_pos.mpr hg_pos
  have hD_eq : linearDensityLimit a b c = ((a' : ℝ) * (g.totient : ℝ)) / c := by
    rw [linearDensityLimit_def]
    have hg_eq : Int.gcd a b = g := rfl
    have ha_eq : (a : ℝ) = (g : ℝ) * (a' : ℝ) := by exact_mod_cast (gcd_mul_a' a b).symm
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hc_ne : c ≠ 0 := hc.ne'
    rw [hg_eq, ha_eq]
    field_simp
  ext n
  rw [mem_linearAdmissibleSet_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hn_pos, hmax, hle⟩
    have hn_a : -(b : ℝ) / (a : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hmax
    have hn_c : -d / c < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hmax
    refine ⟨hn_pos, hn_a, ?_⟩
    set r : ℤ := (a' : ℤ) * (n : ℤ) + b'
    have hr_pos : 0 < r := (gt_neg_div_iff_reduced_pos ha b n).mp hn_a
    have hr_nat_pos : 0 < r.toNat := Int.lt_toNat.mpr hr_pos
    have hr_coe : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_pos.le
    have htot : ((a : ℤ) * (n : ℤ) + b).toNat.totient =
        gammaPart g r * (tauPart g r).totient * g.totient := by
      rw [toNat_linear_eq_gcd_mul ha b hn_a, totient_mul_eq_gamma_tau hg_pos hr_nat_pos, hr_coe]
    rw [linearPhiFraction_def, htot, hD_eq] at hle
    have hden_pos : 0 < c * (n : ℝ) + d := by
      have := (div_lt_iff₀ hc).mp hn_c; linarith
    have hcross :
        (((gammaPart g r * (tauPart g r).totient * g.totient : ℕ) : ℝ)) * c ≤
          ((a' : ℝ) * (g.totient : ℝ)) * (c * (n : ℝ) + d) :=
      (div_le_div_iff₀ hden_pos hc).mp hle
    have hφg_real : (0 : ℝ) < (g.totient : ℝ) := Nat.cast_pos.mpr hφg_pos
    have ha'_real : (0 : ℝ) < (a' : ℝ) := Nat.cast_pos.mpr ha'_pos
    have hmul :
        (((gammaPart g r * (tauPart g r).totient : ℕ) : ℝ) * c) * (g.totient : ℝ) ≤
          ((a' : ℝ) * (c * (n : ℝ) + d)) * (g.totient : ℝ) := by
      push_cast at hcross ⊢; linarith
    have hcancel := le_of_mul_le_mul_right hmul hφg_real
    have hdiv : ((gammaPart g r * (tauPart g r).totient : ℕ) : ℝ) / (a' : ℝ) ≤
        (n : ℝ) + d / c := by
      rw [div_le_iff₀ ha'_real]
      have h1 : (((gammaPart g r * (tauPart g r).totient : ℕ) : ℝ)) * c ≤
          (((n : ℝ) + d / c) * (a' : ℝ)) * c := by
        have hc_ne : c ≠ 0 := hc.ne'
        have hrhs : (((n : ℝ) + d / c) * (a' : ℝ)) * c = (a' : ℝ) * (c * (n : ℝ) + d) := by
          field_simp
        rw [hrhs]
        exact hcancel
      exact le_of_mul_le_mul_right h1 hc
    linarith
  · rintro ⟨hn_pos, hn_a, hbound⟩
    set r : ℤ := (a' : ℤ) * (n : ℤ) + b'
    have hr_pos : 0 < r := (gt_neg_div_iff_reduced_pos ha b n).mp hn_a
    have hr_nat_pos : 0 < r.toNat := Int.lt_toNat.mpr hr_pos
    have hr_coe : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_pos.le
    have hK_pos : (0 : ℝ) < ((gammaPart g r * (tauPart g r).totient : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (gammaPart_pos g r) (Nat.totient_pos.mpr (tauPart_pos g r))
    have ha'_real : (0 : ℝ) < (a' : ℝ) := Nat.cast_pos.mpr ha'_pos
    have hnd_pos : 0 < (n : ℝ) + d / c := by
      have hpos : 0 < ((gammaPart g r * (tauPart g r).totient : ℕ) : ℝ) / (a' : ℝ) :=
        div_pos hK_pos ha'_real
      linarith
    have hn_c : -d / c < (n : ℝ) := by
      rw [neg_div]; linarith
    refine ⟨hn_pos, max_lt hn_a hn_c, ?_⟩
    have htot : ((a : ℤ) * (n : ℤ) + b).toNat.totient =
        gammaPart g r * (tauPart g r).totient * g.totient := by
      rw [toNat_linear_eq_gcd_mul ha b hn_a, totient_mul_eq_gamma_tau hg_pos hr_nat_pos, hr_coe]
    rw [linearPhiFraction_def, htot, hD_eq]
    have hden_pos : 0 < c * (n : ℝ) + d := by
      have := (div_lt_iff₀ hc).mp hn_c; linarith
    rw [div_le_div_iff₀ hden_pos hc]
    have hle1 : ((gammaPart g r * (tauPart g r).totient : ℕ) : ℝ) ≤
        ((n : ℝ) + d / c) * (a' : ℝ) := (div_le_iff₀ ha'_real).mp (by linarith)
    have hle2 : ((gammaPart g r * (tauPart g r).totient : ℕ) : ℝ) * c ≤
        (a' : ℝ) * (c * (n : ℝ) + d) := by
      have hc_ne : c ≠ 0 := hc.ne'
      have hmul := mul_le_mul_of_nonneg_right hle1 hc.le
      have hrhs : ((n : ℝ) + d / c) * (a' : ℝ) * c = (a' : ℝ) * (c * (n : ℝ) + d) := by
        field_simp
      rwa [hrhs] at hmul
    have hφg_nn : (0 : ℝ) ≤ (g.totient : ℝ) := Nat.cast_nonneg _
    have hmul3 := mul_le_mul_of_nonneg_right hle2 hφg_nn
    push_cast at hmul3 ⊢
    linarith

end PartOne

/-! ### Part (ii): Infinitude of $P(a, b)$ and Threshold Implications -/

section PartTwo

/-- For every `0 < a` and `b : ℤ`, the prime radical set `primeRadicalSet a b` is infinite. -/
theorem primeRadicalSet_infinite {a : ℕ} (ha : 0 < a) (b : ℤ) :
    (primeRadicalSet a b).Infinite := by
  set g : ℕ := Int.gcd a b
  set a' : ℕ := a / g
  set b' : ℤ := b / (g : ℤ)
  have hg_pos : 0 < g := gcd_pos ha b
  have ha'_pos : 0 < a' := a'_pos ha b
  have hb'_abs : b'.natAbs = b.natAbs / g := by
    have hmul : g * b'.natAbs = b.natAbs := by
      have := congrArg Int.natAbs (gcd_mul_b' a b)
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
    exact Nat.eq_div_of_mul_eq_right hg_pos.ne' hmul
  have hcop' : IsCoprime b' (a' : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    change Nat.gcd b'.natAbs (a' : ℤ).natAbs = 1
    rw [Int.natAbs_natCast, hb'_abs, Nat.gcd_comm]
    exact (Nat.coprime_div_gcd_div_gcd hg_pos).gcd_eq_one
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (max (a' * N + b'.natAbs) g) ha'_pos.ne' hcop'
  have hp_gt_lin : a' * N + b'.natAbs < p := lt_of_le_of_lt (le_max_left _ _) hp_gt
  have hp_gt_g : g < p := lt_of_le_of_lt (le_max_right _ _) hp_gt
  have hsub_pos : 0 < (p : ℤ) - b' := by
    have h1 : (b'.natAbs : ℤ) < (p : ℤ) := by
      have : b'.natAbs < p := lt_of_le_of_lt (Nat.le_add_left _ _) hp_gt_lin
      exact_mod_cast this
    have h2 : b' ≤ (b'.natAbs : ℤ) := Int.le_natAbs
    linarith
  have hdvd_int : (a' : ℤ) ∣ (p : ℤ) - b' := Int.modEq_iff_dvd.mp hp_mod.symm
  have htoNat_eq : (((p : ℤ) - b').toNat : ℤ) = (p : ℤ) - b' := Int.toNat_of_nonneg hsub_pos.le
  have hdvd_nat : a' ∣ ((p : ℤ) - b').toNat :=
    Int.natCast_dvd_natCast.mp (htoNat_eq.symm ▸ hdvd_int)
  let n : ℕ := ((p : ℤ) - b').toNat / a'
  have han_add_b' : (a' : ℤ) * (n : ℤ) + b' = (p : ℤ) := by
    have hmul : a' * n = ((p : ℤ) - b').toNat := Nat.mul_div_cancel' hdvd_nat
    have hcast : (a' : ℤ) * (n : ℤ) = (p : ℤ) - b' := by
      rw [← htoNat_eq, ← hmul, Nat.cast_mul]
    linarith
  have hN_lt_n : N < n := by
    have h1 : (a' : ℤ) * (N : ℤ) + b' < (p : ℤ) := by
      have hcast : (a' : ℤ) * (N : ℤ) + (b'.natAbs : ℤ) < (p : ℤ) := by exact_mod_cast hp_gt_lin
      have h2 : b' ≤ (b'.natAbs : ℤ) := Int.le_natAbs
      linarith
    have h2 : (a' : ℤ) * (N : ℤ) < (a' : ℤ) * (n : ℤ) := by linarith
    exact Int.ofNat_lt.mp (lt_of_mul_lt_mul_left h2 (Nat.cast_nonneg a'))
  refine ⟨n, ?_, hN_lt_n⟩
  rw [mem_primeRadicalSet_iff]
  have htoNat_p : ((a' : ℤ) * (n : ℤ) + b').toNat = p := by
    rw [han_add_b']; exact Int.toNat_natCast p
  refine ⟨Nat.zero_lt_of_lt hN_lt_n, ?_, htoNat_p ▸ hp_prime, ?_⟩
  · rw [han_add_b']; exact_mod_cast hp_prime.pos
  · rw [htoNat_p]
    exact fun hdvd ↦ hp_gt_g.not_ge (Nat.le_of_dvd hg_pos hdvd)

/-- Every element of `primeRadicalSet a b` belongs to `radicalComplSet a b`. -/
theorem primeRadicalSet_subset_radicalComplSet {a : ℕ} (ha : 0 < a) (b : ℤ) :
    primeRadicalSet a b ⊆ radicalComplSet a b := by
  intro n hn
  have hgt := gammaPart_tauPart_of_mem_primeRadicalSet hn
  rcases mem_primeRadicalSet_iff.mp hn with ⟨hn_pos, hr_pos, hp_prime, _⟩
  rw [mem_radicalComplSet_iff]
  refine ⟨hn_pos, (gt_neg_div_iff_reduced_pos ha b n).mpr hr_pos, ?_⟩
  rw [hgt.2]
  exact hp_prime.two_le

/-- If `linearAdmissibleSet a b c d ∩ radicalSet a b` is nonempty (with `0 < c`), then
`b / a ≤ d / c`. -/
theorem div_ge_of_inter_radicalSet_nonempty {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ} (hc : 0 < c)
    (d : ℝ) (h : (linearAdmissibleSet a b c d ∩ radicalSet a b).Nonempty) :
    (b : ℝ) / (a : ℝ) ≤ d / c := by
  obtain ⟨n, hnM, hnR⟩ := h
  rw [linearAdmissibleSet_eq_ge_bound ha b hc d] at hnM
  rcases hnM with ⟨_, hn_a, hbound⟩
  rcases mem_radicalSet_iff.mp hnR with ⟨_, _, hrad_dvd⟩
  set g : ℕ := Int.gcd a b
  set a' : ℕ := a / g
  set b' : ℤ := b / (g : ℤ)
  set r : ℤ := (a' : ℤ) * (n : ℤ) + b'
  have hr_pos : 0 < r := (gt_neg_div_iff_reduced_pos ha b n).mp hn_a
  have hr_coe : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_pos.le
  have htau1 : tauPart g r = 1 := by
    rw [← hr_coe]
    exact (radical_dvd_iff_tauPart_eq_one (gcd_pos ha b)).mp hrad_dvd
  have hgam_eq : (gammaPart g r : ℤ) = r := by
    have hmul := gammaPart_mul_tauPart_of_pos hr_pos g
    rw [htau1, Nat.cast_one, mul_one] at hmul
    exact hmul
  have hgam_real : (gammaPart g r : ℝ) = (a' : ℝ) * (n : ℝ) + (b' : ℝ) := by
    have : (gammaPart g r : ℝ) = (r : ℝ) := by exact_mod_cast hgam_eq
    rw [this]; simp only [r]; push_cast; ring
  have ha'_ne : (a' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (a'_pos ha b).ne'
  rw [htau1, Nat.totient_one, mul_one, hgam_real] at hbound
  have hsplit : ((a' : ℝ) * (n : ℝ) + (b' : ℝ)) / (a' : ℝ) = (n : ℝ) + (b' : ℝ) / (a' : ℝ) := by
    field_simp
  rw [hsplit] at hbound
  rw [div_eq_reduced ha b]
  linarith

/-- If `b / a ≤ d / c` (with `0 < c`), then `linearAdmissibleSet a b c d` equals the full set
of positive integers `n > -b / a`. -/
theorem linearAdmissibleSet_eq_pos_gt_of_div_ge {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ}
    (hc : 0 < c) (d : ℝ) (h : (b : ℝ) / (a : ℝ) ≤ d / c) :
    linearAdmissibleSet a b c d = {n : ℕ | 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ)} := by
  rw [linearAdmissibleSet_eq_ge_bound ha b hc d]
  ext n
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, ?_⟩⟩
  set g : ℕ := Int.gcd a b
  set a' : ℕ := a / g
  set b' : ℤ := b / (g : ℤ)
  set r : ℤ := (a' : ℤ) * (n : ℤ) + b'
  have hr_pos : 0 < r := (gt_neg_div_iff_reduced_pos ha b n).mp h2
  have ha'_pos : (0 : ℝ) < (a' : ℝ) := Nat.cast_pos.mpr (a'_pos ha b)
  have hprod_real : ((gammaPart g r * tauPart g r : ℕ) : ℝ) = (a' : ℝ) * (n : ℝ) + (b' : ℝ) := by
    have hmul := gammaPart_mul_tauPart_of_pos hr_pos g
    have : ((gammaPart g r * tauPart g r : ℕ) : ℤ) = r := by push_cast; exact hmul
    have hcast : ((gammaPart g r * tauPart g r : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast this
    rw [hcast]; simp only [r]; push_cast; ring
  have hle_num : ((gammaPart g r * (tauPart g r).totient : ℕ) : ℝ) ≤
      ((gammaPart g r * tauPart g r : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left (gammaPart g r) (Nat.totient_le (tauPart g r))
  have hdiv_le : ((gammaPart g r * (tauPart g r).totient : ℕ) : ℝ) / (a' : ℝ) ≤
      ((a' : ℝ) * (n : ℝ) + (b' : ℝ)) / (a' : ℝ) := by
    rw [← hprod_real]
    exact div_le_div_of_nonneg_right hle_num ha'_pos.le
  have hsplit : ((a' : ℝ) * (n : ℝ) + (b' : ℝ)) / (a' : ℝ) = (n : ℝ) + (b' : ℝ) / (a' : ℝ) := by
    have ha'_ne : (a' : ℝ) ≠ 0 := ha'_pos.ne'
    field_simp
  rw [div_eq_reduced ha b] at h
  linarith

/-- If `linearAdmissibleSet a b c d ∩ primeRadicalSet a b` is nonempty (with `0 < c`), then
`(b - gcd(a, b)) / a ≤ d / c`. -/
theorem div_ge_sub_gcd_of_inter_primeRadicalSet_nonempty {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ}
    (hc : 0 < c) (d : ℝ) (h : (linearAdmissibleSet a b c d ∩ primeRadicalSet a b).Nonempty) :
    ((b : ℝ) - (Int.gcd a b : ℝ)) / (a : ℝ) ≤ d / c := by
  obtain ⟨n, hnM, hnP⟩ := h
  have hgt := gammaPart_tauPart_of_mem_primeRadicalSet hnP
  rcases mem_primeRadicalSet_iff.mp hnP with ⟨_, hr_pos, hp_prime, _⟩
  rw [linearAdmissibleSet_eq_ge_bound ha b hc d] at hnM
  rcases hnM with ⟨_, _, hbound⟩
  set g : ℕ := Int.gcd a b
  set a' : ℕ := a / g
  set b' : ℤ := b / (g : ℤ)
  set r : ℤ := (a' : ℤ) * (n : ℤ) + b'
  have hr_coe : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_pos.le
  have htot_real : (((tauPart g r).totient : ℕ) : ℝ) = (a' : ℝ) * (n : ℝ) + (b' : ℝ) - 1 := by
    rw [hgt.2, Nat.totient_prime hp_prime, Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one]
    have hp_real : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast hr_coe
    rw [hp_real]; simp only [r]; push_cast; ring
  rw [hgt.1, one_mul, htot_real] at hbound
  have ha'_ne : (a' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (a'_pos ha b).ne'
  have hsplit : ((a' : ℝ) * (n : ℝ) + (b' : ℝ) - 1) / (a' : ℝ) =
      (n : ℝ) + ((b' : ℝ) - 1) / (a' : ℝ) := by
    field_simp; ring
  rw [hsplit] at hbound
  rw [sub_gcd_div_eq_reduced ha b]
  linarith

/-- If `(b - gcd(a, b)) / a ≤ d / c` (with `0 < c`), then `radicalComplSet a b` is contained in
`linearAdmissibleSet a b c d`. -/
theorem radicalComplSet_subset_linearAdmissibleSet_of_div_ge {a : ℕ} (ha : 0 < a) (b : ℤ)
    {c : ℝ} (hc : 0 < c) (d : ℝ) (h : ((b : ℝ) - (Int.gcd a b : ℝ)) / (a : ℝ) ≤ d / c) :
    radicalComplSet a b ⊆ linearAdmissibleSet a b c d := by
  rw [linearAdmissibleSet_eq_ge_bound ha b hc d]
  intro n hn
  rcases mem_radicalComplSet_iff.mp hn with ⟨hn_pos, hn_a, htau2⟩
  refine ⟨hn_pos, hn_a, ?_⟩
  set g : ℕ := Int.gcd a b
  set a' : ℕ := a / g
  set b' : ℤ := b / (g : ℤ)
  set r : ℤ := (a' : ℤ) * (n : ℤ) + b'
  have hr_pos : 0 < r := (gt_neg_div_iff_reduced_pos ha b n).mp hn_a
  have ha'_pos : (0 : ℝ) < (a' : ℝ) := Nat.cast_pos.mpr (a'_pos ha b)
  have htot_lt : (tauPart g r).totient < tauPart g r := Nat.totient_lt _ (by omega)
  have htot_le : (tauPart g r).totient ≤ tauPart g r - 1 := Nat.le_sub_one_of_lt htot_lt
  have htot_real : ((tauPart g r).totient : ℝ) ≤ (tauPart g r : ℝ) - 1 := by
    have h1 : ((tauPart g r).totient : ℝ) ≤ ((tauPart g r - 1 : ℕ) : ℝ) := by
      exact_mod_cast htot_le
    rwa [Nat.cast_sub (by omega : 1 ≤ tauPart g r), Nat.cast_one] at h1
  have hprod_real : (gammaPart g r : ℝ) * (tauPart g r : ℝ) = (a' : ℝ) * (n : ℝ) + (b' : ℝ) := by
    have hmul := gammaPart_mul_tauPart_of_pos hr_pos g
    have : ((gammaPart g r : ℝ) * (tauPart g r : ℝ)) = (r : ℝ) := by exact_mod_cast hmul
    rw [this]; simp only [r]; push_cast; ring
  have hgam_ge1 : (1 : ℝ) ≤ (gammaPart g r : ℝ) := by exact_mod_cast gammaPart_pos g r
  have hnum_le : ((gammaPart g r * (tauPart g r).totient : ℕ) : ℝ) ≤
      (a' : ℝ) * (n : ℝ) + (b' : ℝ) - 1 := by
    have h1 : (gammaPart g r : ℝ) * ((tauPart g r).totient : ℝ) ≤
        (gammaPart g r : ℝ) * ((tauPart g r : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left htot_real (Nat.cast_nonneg _)
    push_cast
    linarith
  have hdiv_le : ((gammaPart g r * (tauPart g r).totient : ℕ) : ℝ) / (a' : ℝ) ≤
      ((a' : ℝ) * (n : ℝ) + (b' : ℝ) - 1) / (a' : ℝ) :=
    div_le_div_of_nonneg_right hnum_le ha'_pos.le
  have hsplit : ((a' : ℝ) * (n : ℝ) + (b' : ℝ) - 1) / (a' : ℝ) =
      (n : ℝ) + ((b' : ℝ) - 1) / (a' : ℝ) := by
    have ha'_ne : (a' : ℝ) ≠ 0 := ha'_pos.ne'
    field_simp; ring
  rw [sub_gcd_div_eq_reduced ha b] at h
  linarith

end PartTwo

/-! ### Part (iii): Complete Characterization of $M = \mathbb{N}_{>-b/a}$ -/

section PartThree

/-- **Boundary condition characterization**: for `0 < a`, `b : ℤ`, `0 < c`, and `d : ℝ`,
`linearAdmissibleSet a b c d` equals `{n : ℕ | 0 < n ∧ -b / a < n}` if and only if
`d / c ≥ b / a` when `1 ≤ rho a b` and `d / c ≥ (b - gcd(a, b)) / a` otherwise. -/
theorem linearAdmissibleSet_eq_pos_gt_iff {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ} (hc : 0 < c)
    (d : ℝ) :
    linearAdmissibleSet a b c d = {n : ℕ | 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ)} ↔
      (if 1 ≤ rho a b then (b : ℝ) / (a : ℝ)
        else ((b : ℝ) - (Int.gcd a b : ℝ)) / (a : ℝ)) ≤ d / c := by
  have hrho_iff : 1 ≤ rho a b ↔ (radicalSet a b).Nonempty := by
    rw [rho_def, Order.one_le_iff_ne_zero, Set.encard_ne_zero]
  split_ifs with hrho
  · constructor
    · intro hM
      obtain ⟨n, hnR⟩ := hrho_iff.mp hrho
      have hn_gt : n ∈ {n : ℕ | 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ)} := by
        rcases mem_radicalSet_iff.mp hnR with ⟨h1, h2, _⟩
        exact ⟨h1, h2⟩
      exact div_ge_of_inter_radicalSet_nonempty ha b hc d ⟨n, hM.symm ▸ hn_gt, hnR⟩
    · exact linearAdmissibleSet_eq_pos_gt_of_div_ge ha b hc d
  · have hR_empty : radicalSet a b = ∅ := Set.not_nonempty_iff_eq_empty.mp (mt hrho_iff.mpr hrho)
    constructor
    · intro hM
      obtain ⟨n, hnP⟩ := (primeRadicalSet_infinite ha b).nonempty
      have hnR' : n ∈ radicalComplSet a b := primeRadicalSet_subset_radicalComplSet ha b hnP
      have hn_gt : n ∈ {n : ℕ | 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ)} := by
        rcases mem_radicalComplSet_iff.mp hnR' with ⟨h1, h2, _⟩
        exact ⟨h1, h2⟩
      exact div_ge_sub_gcd_of_inter_primeRadicalSet_nonempty ha b hc d ⟨n, hM.symm ▸ hn_gt, hnP⟩
    · intro hge
      refine Set.Subset.antisymm ?_ ?_
      · intro n hn
        rcases mem_linearAdmissibleSet_iff.mp hn with ⟨h1, hmax, _⟩
        exact ⟨h1, lt_of_le_of_lt (le_max_left _ _) hmax⟩
      · have hcov := radicalSet_union_radicalComplSet ha b
        rw [hR_empty, Set.empty_union] at hcov
        rw [← hcov]
        exact radicalComplSet_subset_linearAdmissibleSet_of_div_ge ha b hc d hge

end PartThree

/-! ### Negative-Slope Counterexample and Repaired $c < 0$ Characterization -/

section NegativeSlope

/-- Counterexample for `c < 0`: at `(a, b, c, d) = (1, 0, -1, 0)`, the set
`linearAdmissibleSet 1 0 (-1) 0` collapses to the singleton `{1}` (finite), and satisfies
`0 / 1 ≤ 0 / (-1)` while failing to equal `{n : ℕ | 0 < n ∧ -0 / 1 < n}`. -/
theorem thm3_6_neg_c_counterexample :
    (linearAdmissibleSet 1 0 (-1) 0) = {1} ∧
      (linearAdmissibleSet 1 0 (-1) 0).Finite ∧
      (0 : ℝ) / (1 : ℝ) ≤ (0 : ℝ) / (-1 : ℝ) ∧
      linearAdmissibleSet 1 0 (-1) 0 ≠
        {n : ℕ | 0 < n ∧ -((0 : ℤ) : ℝ) / (1 : ℝ) < (n : ℝ)} := by
  have heq : linearAdmissibleSet 1 0 (-1) 0 = {1} := by
    ext n
    rw [mem_linearAdmissibleSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn_pos, _, hle⟩
      rw [linearPhiFraction_def, linearDensityLimit_def] at hle
      have hgcd : Int.gcd (1 : ℕ) (0 : ℤ) = 1 := by simp
      have htoNat : (((1 : ℕ) : ℤ) * (n : ℤ) + 0).toNat = n := by simp
      rw [hgcd, htoNat] at hle
      have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hle' : -((n.totient : ℝ) / (n : ℝ)) ≤ -1 := by
        simpa [neg_div, div_neg] using hle
      have h1 : (n : ℝ) ≤ (n.totient : ℝ) := (one_le_div hn_real).mp (by linarith)
      have hnat : n ≤ n.totient := by exact_mod_cast h1
      by_contra hne
      have hlt : n.totient < n := Nat.totient_lt n (by omega)
      omega
    · rintro rfl
      refine ⟨zero_lt_one, ?_, ?_⟩
      · norm_num
      · rw [linearPhiFraction_def, linearDensityLimit_def]
        norm_num
  refine ⟨heq, heq ▸ Set.finite_singleton 1, by norm_num, ?_⟩
  intro hcontra
  have h2 : (2 : ℕ) ∈ {n : ℕ | 0 < n ∧ -((0 : ℤ) : ℝ) / (1 : ℝ) < (n : ℝ)} := by
    simp only [Set.mem_ofPred_eq]
    exact ⟨by omega, by norm_num⟩
  rw [← hcontra, heq, Set.mem_singleton_iff] at h2
  omega

/-- The negative-slope admissible set, defined with the reversed inequality
`linearDensityLimit a b c ≤ linearPhiFraction a b c d n`. -/
noncomputable def linearAdmissibleSetNeg (a : ℕ) (b : ℤ) (c d : ℝ) : Set ℕ :=
  {n : ℕ | 0 < n ∧ max (-(b : ℝ) / (a : ℝ)) (-d / c) < (n : ℝ) ∧
    linearDensityLimit a b c ≤ linearPhiFraction a b c d n}

/-- Unfolding identity for `linearAdmissibleSetNeg`. -/
theorem linearAdmissibleSetNeg_def (a : ℕ) (b : ℤ) (c d : ℝ) :
    linearAdmissibleSetNeg a b c d =
      {n : ℕ | 0 < n ∧ max (-(b : ℝ) / (a : ℝ)) (-d / c) < (n : ℝ) ∧
        linearDensityLimit a b c ≤ linearPhiFraction a b c d n} :=
  rfl

/-- Membership characterization for `linearAdmissibleSetNeg`. -/
@[simp]
theorem mem_linearAdmissibleSetNeg_iff {a : ℕ} {b : ℤ} {c d : ℝ} {n : ℕ} :
    n ∈ linearAdmissibleSetNeg a b c d ↔
      0 < n ∧ max (-(b : ℝ) / (a : ℝ)) (-d / c) < (n : ℝ) ∧
        linearDensityLimit a b c ≤ linearPhiFraction a b c d n :=
  Iff.rfl

/-- Negating `(c, d)` identifies `linearAdmissibleSetNeg a b c d` with
`linearAdmissibleSet a b (-c) (-d)`. -/
theorem linearAdmissibleSetNeg_eq_linearAdmissibleSet_neg (a : ℕ) (b : ℤ) (c d : ℝ) :
    linearAdmissibleSetNeg a b c d = linearAdmissibleSet a b (-c) (-d) := by
  ext n
  rw [mem_linearAdmissibleSetNeg_iff, mem_linearAdmissibleSet_iff]
  have hratio : -(-d) / (-c) = -d / c := by rw [neg_neg, div_neg, neg_div]
  have hD : linearDensityLimit a b (-c) = -linearDensityLimit a b c := by
    rw [linearDensityLimit_def, linearDensityLimit_def, neg_mul, div_neg]
  have hF : linearPhiFraction a b (-c) (-d) n = -linearPhiFraction a b c d n := by
    rw [linearPhiFraction_def, linearPhiFraction_def]
    have hden : (-c) * (n : ℝ) + (-d) = -(c * (n : ℝ) + d) := by ring
    rw [hden, div_neg]
  rw [hratio, hD, hF, neg_le_neg_iff]

/-- Repaired negative-slope infinitude: for `0 < a`, `b : ℤ`, `c < 0`, and `d : ℝ`,
`linearAdmissibleSetNeg a b c d` is infinite. -/
theorem linearAdmissibleSetNeg_infinite {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ} (hc : c < 0)
    (d : ℝ) : (linearAdmissibleSetNeg a b c d).Infinite := by
  rw [linearAdmissibleSetNeg_eq_linearAdmissibleSet_neg]
  exact linearAdmissibleSet_infinite ha b (neg_pos.mpr hc) (-d)

/-- Repaired negative-slope reformulation of `linearAdmissibleSetNeg a b c d` for `c < 0`. -/
theorem linearAdmissibleSetNeg_eq_ge_bound {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ} (hc : c < 0)
    (d : ℝ) :
    let g := Int.gcd a b
    let a' := a / g
    let b' := b / (g : ℤ)
    linearAdmissibleSetNeg a b c d =
      {n : ℕ | 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ) ∧
        ((gammaPart g ((a' : ℤ) * (n : ℤ) + b') *
          (tauPart g ((a' : ℤ) * (n : ℤ) + b')).totient : ℕ) : ℝ) / (a' : ℝ) - d / c ≤
          (n : ℝ)} := by
  rw [linearAdmissibleSetNeg_eq_linearAdmissibleSet_neg,
    linearAdmissibleSet_eq_ge_bound ha b (neg_pos.mpr hc) (-d), neg_div_neg_eq]

/-- Repaired negative-slope threshold implication from a nonempty intersection with
`radicalSet a b`. -/
theorem div_ge_of_inter_radicalSet_nonempty_neg {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ}
    (hc : c < 0) (d : ℝ) (h : (linearAdmissibleSetNeg a b c d ∩ radicalSet a b).Nonempty) :
    (b : ℝ) / (a : ℝ) ≤ d / c := by
  rw [linearAdmissibleSetNeg_eq_linearAdmissibleSet_neg] at h
  simpa only [neg_div_neg_eq] using
    div_ge_of_inter_radicalSet_nonempty ha b (neg_pos.mpr hc) (-d) h

/-- Repaired negative-slope equality `linearAdmissibleSetNeg = N_{>-b/a}` when `b / a ≤ d / c`. -/
theorem linearAdmissibleSetNeg_eq_pos_gt_of_div_ge {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ}
    (hc : c < 0) (d : ℝ) (h : (b : ℝ) / (a : ℝ) ≤ d / c) :
    linearAdmissibleSetNeg a b c d = {n : ℕ | 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ)} := by
  rw [linearAdmissibleSetNeg_eq_linearAdmissibleSet_neg]
  exact linearAdmissibleSet_eq_pos_gt_of_div_ge ha b (neg_pos.mpr hc) (-d)
    (by rwa [neg_div_neg_eq])

/-- Repaired negative-slope threshold implication from a nonempty intersection with
`primeRadicalSet a b`. -/
theorem div_ge_sub_gcd_of_inter_primeRadicalSet_nonempty_neg {a : ℕ} (ha : 0 < a) (b : ℤ)
    {c : ℝ} (hc : c < 0) (d : ℝ)
    (h : (linearAdmissibleSetNeg a b c d ∩ primeRadicalSet a b).Nonempty) :
    ((b : ℝ) - (Int.gcd a b : ℝ)) / (a : ℝ) ≤ d / c := by
  rw [linearAdmissibleSetNeg_eq_linearAdmissibleSet_neg] at h
  simpa only [neg_div_neg_eq] using
    div_ge_sub_gcd_of_inter_primeRadicalSet_nonempty ha b (neg_pos.mpr hc) (-d) h

/-- Repaired negative-slope inclusion `radicalComplSet a b ⊆ linearAdmissibleSetNeg a b c d`
when `(b - gcd(a, b)) / a ≤ d / c`. -/
theorem radicalComplSet_subset_linearAdmissibleSetNeg_of_div_ge {a : ℕ} (ha : 0 < a) (b : ℤ)
    {c : ℝ} (hc : c < 0) (d : ℝ) (h : ((b : ℝ) - (Int.gcd a b : ℝ)) / (a : ℝ) ≤ d / c) :
    radicalComplSet a b ⊆ linearAdmissibleSetNeg a b c d := by
  rw [linearAdmissibleSetNeg_eq_linearAdmissibleSet_neg]
  exact radicalComplSet_subset_linearAdmissibleSet_of_div_ge ha b (neg_pos.mpr hc) (-d)
    (by rwa [neg_div_neg_eq])

/-- **Repaired negative-slope boundary condition characterization**: for `0 < a`, `b : ℤ`,
`c < 0`, and `d : ℝ`, `linearAdmissibleSetNeg a b c d` equals `{n : ℕ | 0 < n ∧ -b / a < n}` if
and only if `d / c ≥ b / a` when `1 ≤ rho a b` and `d / c ≥ (b - gcd(a, b)) / a` otherwise. -/
theorem linearAdmissibleSetNeg_eq_pos_gt_iff {a : ℕ} (ha : 0 < a) (b : ℤ) {c : ℝ} (hc : c < 0)
    (d : ℝ) :
    linearAdmissibleSetNeg a b c d = {n : ℕ | 0 < n ∧ -(b : ℝ) / (a : ℝ) < (n : ℝ)} ↔
      (if 1 ≤ rho a b then (b : ℝ) / (a : ℝ)
        else ((b : ℝ) - (Int.gcd a b : ℝ)) / (a : ℝ)) ≤ d / c := by
  rw [linearAdmissibleSetNeg_eq_linearAdmissibleSet_neg,
    linearAdmissibleSet_eq_pos_gt_iff ha b (neg_pos.mpr hc) (-d), neg_div_neg_eq]

end NegativeSlope

end Papers.arxiv_2411_11065
