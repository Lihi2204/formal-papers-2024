module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikhamoni Nath, Arpan Chandra Mazumder,
   Dhiren Kumar Basnet, "Primitive normal pairs with prescribed traces over finite fields",
   arXiv:2405.19068 (v4), https://arxiv.org/abs/2405.19068. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19068.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divisor-Count Bounds for Square-Free Integer and Polynomial Divisors

This module formalizes the square-free divisor-count bounds $W(t)$, $W(q^m - 1)$, and $W(g)$ from
Section 5 of *Primitive normal pairs with prescribed traces over finite fields*
(`arXiv:2405.19068v4`), together with a counterexample to the strict inequality in the $W(t)$
theorem and its sharp $\le$ repair, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_19068.not_sqfreeDivCount_strict_lt`: refutation of the strict inequality
  $W(t) < D \cdot t^{1/\nu}$ at $t = 1, \nu = 1$.
- `Papers.arxiv_2405_19068.sqfreeDivCount_le_D_mul_rpow`: sharp divisor-count bound
  $W(t) \le D \cdot t^{1/\nu}$ for all real $\nu > 0$ and integers $t \ge 1$.
- `Papers.arxiv_2405_19068.sqfreeDivCount_sub_one_lt_D_mul_rpow`: strict bound
  $W(N - 1) < D \cdot N^{1/\nu}$ for all real $\nu > 0$ and integers $N \ge 2$.
- `Papers.arxiv_2405_19068.divisorBound_pow_sub_one_le`: uniform upper bound on $D(p^a - 1)$
  over primes $\ell \le 2^\nu$ with $\ell \ne p$.
- `Papers.arxiv_2405_19068.polySqfreeDivCount_le_two_pow`: upper bound $W(g) \le 2^{\deg g}$
  for every nonzero polynomial $g \in F[X]$.

## Source correspondence

* `main.tex` (`arXiv:2405.19068v4`):
  * Divisor-count theorem (`main.tex:356-358`): `not_sqfreeDivCount_strict_lt`,
    `sqfreeDivCount_le_D_mul_rpow`.
  * Remark on $W(q^m - 1)$, $D(5^{km} - 1)$, and $W(x^m - 1)$ (`main.tex:360-402`):
    `sqfreeDivCount_sub_one_lt_D_mul_rpow`, `divisorBound_pow_sub_one_le`,
    `polySqfreeDivCount_le_two_pow`.

## Formalization Notes

* The strict inequality $W(t) < D \cdot t^{1/\nu}$ (`main.tex:356-358`) fails when all prime
  divisors of $t$ are $\le 2^\nu$ (for example $t = 1, \nu = 1$); `sqfreeDivCount_le_D_mul_rpow`
  establishes the sharp $\le$ inequality, from which the strict inequality
  $W(q^m - 1) < D \cdot q^{m/\nu}$ (`sqfreeDivCount_sub_one_lt_D_mul_rpow`) follows; see
  `Papers/arxiv_2405_19068/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2405_19068

open Polynomial PaperLib.Polynomial

/-! ### 1. Integer Square-Free Divisor Bound $W(t)$ -/

section IntegerDivisorBound

private lemma sqfreeDivCount_eq_two_pow {t : ℕ} (ht : t ≠ 0) :
    sqfreeDivCount t = 2 ^ t.primeFactors.card := by
  have heqv : (t.divisors.filter Squarefree) ≃ t.primeFactors.powerset :=
    { toFun := fun ⟨k, hk⟩ ↦ ⟨k.primeFactors, Finset.mem_powerset.mpr
        (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1) ht)⟩
      invFun := fun ⟨s, hs⟩ ↦ ⟨∏ p ∈ s, p, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ _
          (Finset.mem_powerset.mp hs)).trans (Nat.prod_primeFactors_dvd t), ht⟩,
        (Nat.squarefree_prod_primeFactors t).squarefree_of_dvd
          (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hs))⟩⟩
      left_inv := fun ⟨k, hk⟩ ↦ Subtype.ext
        (Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hk).2)
      right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext
        (Nat.primeFactors_prod fun p hp ↦
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)) }
  rw [sqfreeDivCount_def, ← Fintype.card_coe, Fintype.card_congr heqv, Fintype.card_coe,
    Finset.card_powerset]

private lemma prod_rpow_eq_rpow_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    ∏ i ∈ s, (f i) ^ r = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Refutes the strict inequality $W(t) < D \cdot t^{1/\nu}$ over all $\nu > 0$ and $t \ge 1$,
witnessed at $t = 1$ and $\nu = 1$. -/
theorem not_sqfreeDivCount_strict_lt :
    ¬ (∀ (ν : ℝ) (t : ℕ), 0 < ν → 1 ≤ t →
        let S := t.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ (2 : ℝ) ^ ν)
        let D : ℝ := (2 : ℝ) ^ S.card / (∏ p ∈ S, (p : ℝ)) ^ (1 / ν)
        (sqfreeDivCount t : ℝ) < D * (t : ℝ) ^ (1 / ν)) := by
  intro H
  have h1 := H 1 1 one_pos le_rfl
  rw [sqfreeDivCount_def] at h1
  have hS1 : (Nat.divisors 1 |>.filter Squarefree) = {1} := by
    ext d
    simp only [Finset.mem_filter, Nat.divisors_one, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm ▸ squarefree_one⟩⟩
  rw [hS1, Finset.card_singleton] at h1
  simp only [Nat.primeFactors_one, Finset.filter_empty, Finset.card_empty, pow_zero,
    Finset.prod_empty, Nat.cast_one] at h1
  norm_num at h1

/-- Sharp divisor-count bound $W(t) \le D \cdot t^{1/\nu}$ for every real $\nu > 0$ and positive
integer $t \ge 1$, where $D$ ranges over prime divisors $p \mid t$ satisfying $p \le 2^\nu$. -/
theorem sqfreeDivCount_le_D_mul_rpow {ν : ℝ} (hν : 0 < ν) {t : ℕ} (ht : 1 ≤ t) :
    let S := t.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ (2 : ℝ) ^ ν)
    let D : ℝ := (2 : ℝ) ^ S.card / (∏ p ∈ S, (p : ℝ)) ^ (1 / ν)
    (sqfreeDivCount t : ℝ) ≤ D * (t : ℝ) ^ (1 / ν) := by
  intro S D
  set T := t.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ (2 : ℝ) ^ ν)
  have hpart : S ∪ T = t.primeFactors ∧ Disjoint S T := by
    refine ⟨?_, Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1⟩
    ext p
    simp only [S, T, Finset.mem_union, Finset.mem_filter]
    tauto
  have hcard : t.primeFactors.card = S.card + T.card := by
    rw [← hpart.1, Finset.card_union_of_disjoint hpart.2]
  have hW : (sqfreeDivCount t : ℝ) = (2 : ℝ) ^ S.card * (2 : ℝ) ^ T.card := by
    rw [sqfreeDivCount_eq_two_pow (by omega), hcard, pow_add, Nat.cast_mul]
    simp
  have hprod_le : (∏ p ∈ S, (p : ℝ)) * (∏ p ∈ T, (p : ℝ)) ≤ (t : ℝ) := by
    have hnat : (∏ p ∈ S, p) * (∏ p ∈ T, p) ∣ t := by
      rw [← Finset.prod_union hpart.2, hpart.1]
      exact Nat.prod_primeFactors_dvd t
    have hle : ((∏ p ∈ S, p) * (∏ p ∈ T, p) : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (by omega) hnat
    simpa [Nat.cast_mul, Nat.cast_prod] using hle
  have hS_pos : 0 < ∏ p ∈ S, (p : ℝ) := Finset.prod_pos fun p hp ↦
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hT_pos : 0 < ∏ p ∈ T, (p : ℝ) := Finset.prod_pos fun p hp ↦
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hpow_le : (∏ p ∈ S, (p : ℝ)) ^ (1 / ν) * (∏ p ∈ T, (p : ℝ)) ^ (1 / ν) ≤
      (t : ℝ) ^ (1 / ν) := by
    rw [← Real.mul_rpow hS_pos.le hT_pos.le]
    exact Real.rpow_le_rpow (mul_pos hS_pos hT_pos).le hprod_le (by positivity)
  have hT_pow : (2 : ℝ) ^ T.card ≤ (∏ p ∈ T, (p : ℝ)) ^ (1 / ν) := by
    rw [← prod_rpow_eq_rpow_prod T (fun p ↦ (p : ℝ)) (fun p _ ↦ Nat.cast_nonneg p) (1 / ν)]
    have hconst : (∏ _p ∈ T, (2 : ℝ)) = (2 : ℝ) ^ T.card := Finset.prod_const _
    rw [← hconst]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
    have hgt : (2 : ℝ) ^ ν < (p : ℝ) := not_le.mp (Finset.mem_filter.mp hp).2
    have h2eq : (2 : ℝ) = ((2 : ℝ) ^ ν) ^ (1 / ν) := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hν.ne', Real.rpow_one]
    rw [h2eq]
    exact Real.rpow_le_rpow (by positivity) hgt.le (by positivity)
  have hS_rpow_pos : 0 < (∏ p ∈ S, (p : ℝ)) ^ (1 / ν) := Real.rpow_pos_of_pos hS_pos _
  rw [hW]
  dsimp only [D]
  rw [div_mul_eq_mul_div, le_div_iff₀' hS_rpow_pos]
  calc (∏ p ∈ S, (p : ℝ)) ^ (1 / ν) * ((2 : ℝ) ^ S.card * (2 : ℝ) ^ T.card)
      = (2 : ℝ) ^ S.card * ((∏ p ∈ S, (p : ℝ)) ^ (1 / ν) * (2 : ℝ) ^ T.card) := by ring
    _ ≤ (2 : ℝ) ^ S.card * ((∏ p ∈ S, (p : ℝ)) ^ (1 / ν) * (∏ p ∈ T, (p : ℝ)) ^ (1 / ν)) := by
      gcongr
    _ ≤ (2 : ℝ) ^ S.card * (t : ℝ) ^ (1 / ν) := by gcongr

/-- Strict upper bound $W(N - 1) < D \cdot N^{1/\nu}$ for every real $\nu > 0$ and integer
$N \ge 2$, where $D$ is computed from the prime divisors of $N - 1$ at most $2^\nu$. -/
theorem sqfreeDivCount_sub_one_lt_D_mul_rpow {ν : ℝ} (hν : 0 < ν) {N : ℕ} (hN : 2 ≤ N) :
    let S := (N - 1).primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ (2 : ℝ) ^ ν)
    let D : ℝ := (2 : ℝ) ^ S.card / (∏ p ∈ S, (p : ℝ)) ^ (1 / ν)
    (sqfreeDivCount (N - 1) : ℝ) < D * (N : ℝ) ^ (1 / ν) := by
  intro S D
  have hle := sqfreeDivCount_le_D_mul_rpow hν (t := N - 1) (by omega)
  dsimp only at hle
  have hS_pos : 0 < ∏ p ∈ S, (p : ℝ) := Finset.prod_pos fun p hp ↦
    Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hD_pos : 0 < D := div_pos (by positivity) (Real.rpow_pos_of_pos hS_pos _)
  have hlt_base : ((N - 1 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : N - 1 < N)
  have hlt_rpow : ((N - 1 : ℕ) : ℝ) ^ (1 / ν) < (N : ℝ) ^ (1 / ν) :=
    Real.rpow_lt_rpow (Nat.cast_nonneg _) hlt_base (by positivity)
  exact hle.trans_lt (mul_lt_mul_of_pos_left hlt_rpow hD_pos)

/-- Uniform upper bound on the divisor constant of $p^a - 1$: since $p \nmid (p^a - 1)$ and every
prime $\ell \le 2^\nu$ satisfies $2 / \ell^{1/\nu} \ge 1$, the divisor constant of $p^a - 1$ is
at most $\prod_{\ell \le \lfloor 2^\nu \rfloor,\, \ell \ne p} 2 / \ell^{1/\nu}$. -/
theorem divisorBound_pow_sub_one_le {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) {ν : ℝ} (hν : 0 < ν) :
    let t := p ^ a - 1
    let S := t.primeFactors.filter (fun ℓ : ℕ ↦ (ℓ : ℝ) ≤ (2 : ℝ) ^ ν)
    let U := (Finset.range (Nat.floor ((2 : ℝ) ^ ν) + 1)).filter
      (fun ℓ : ℕ ↦ ℓ.Prime ∧ ℓ ≠ p ∧ (ℓ : ℝ) ≤ (2 : ℝ) ^ ν)
    (2 : ℝ) ^ S.card / (∏ ℓ ∈ S, (ℓ : ℝ)) ^ (1 / ν) ≤
      ∏ ℓ ∈ U, (2 : ℝ) / (ℓ : ℝ) ^ (1 / ν) := by
  intro t S U
  have hS_sub : S ⊆ U := by
    intro ℓ hℓ
    obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨hℓ_prime, hℓ_dvd, _⟩ := Nat.mem_primeFactors.mp hmem
    have hℓ_ne_p : ℓ ≠ p := by
      intro rfl
      have hpa_pos : 1 ≤ ℓ ^ a := Nat.one_le_pow a ℓ hℓ_prime.pos
      have hdvd_p : ℓ ∣ ℓ ^ a := dvd_pow_self ℓ (by omega)
      have hdvd_one : ℓ ∣ 1 := by
        have hsub : ℓ ^ a - (ℓ ^ a - 1) = 1 := by omega
        exact hsub ▸ Nat.dvd_sub hdvd_p hℓ_dvd
      exact hℓ_prime.not_dvd_one hdvd_one
    have hℓ_floor : ℓ ≤ Nat.floor ((2 : ℝ) ^ ν) := Nat.le_floor hle
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ_floor), hℓ_prime, hℓ_ne_p, hle⟩
  have hS_eq : (2 : ℝ) ^ S.card / (∏ ℓ ∈ S, (ℓ : ℝ)) ^ (1 / ν) =
      ∏ ℓ ∈ S, (2 : ℝ) / (ℓ : ℝ) ^ (1 / ν) := by
    rw [← prod_rpow_eq_rpow_prod S (fun ℓ ↦ (ℓ : ℝ)) (fun ℓ _ ↦ Nat.cast_nonneg ℓ) (1 / ν),
      ← Finset.prod_const (2 : ℝ), Finset.prod_div_distrib]
  rw [hS_eq, ← Finset.prod_sdiff hS_sub]
  refine le_mul_of_one_le_left
    (Finset.prod_nonneg fun ℓ hℓ ↦ by
      have hpos : 0 < (ℓ : ℝ) :=
        Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hℓ).1).pos
      positivity) ?_
  calc (1 : ℝ) = ∏ _ℓ ∈ U \ S, (1 : ℝ) := Finset.prod_const_one.symm
    _ ≤ ∏ ℓ ∈ U \ S, (2 : ℝ) / (ℓ : ℝ) ^ (1 / ν) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun ℓ hℓ ↦ ?_
      obtain ⟨_, hℓ_prime, _, hle⟩ := Finset.mem_filter.mp (Finset.sdiff_subset hℓ)
      have hpos : 0 < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_prime.pos
      refine (one_le_div (Real.rpow_pos_of_pos hpos _)).mpr ?_
      calc (ℓ : ℝ) ^ (1 / ν) ≤ ((2 : ℝ) ^ ν) ^ (1 / ν) :=
            Real.rpow_le_rpow hpos.le hle (by positivity)
        _ = 2 := by rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hν.ne', Real.rpow_one]

end IntegerDivisorBound

/-! ### 2. Polynomial Square-Free Divisor Bound $W(g)$ -/

section PolyDivisorBound

/-- Upper bound $W(g) \le 2^{\deg g}$ on the number of monic square-free divisors of any nonzero
polynomial $g \in F[X]$. -/
theorem polySqfreeDivCount_le_two_pow {F : Type*} [Field F] {g : F[X]} (hg : g ≠ 0) :
    polySqfreeDivCount g ≤ 2 ^ g.natDegree := by
  classical
  rw [polySqfreeDivCount_def]
  set P := g.monicDivisors.filter Irreducible
  have hsub : g.monicDivisors.filter Squarefree ⊆ P.powerset.image (fun s ↦ ∏ p ∈ s, p) := by
    intro d hd
    rw [Finset.mem_filter, mem_monicDivisors hg] at hd
    rcases hd with ⟨⟨hd_mon, hd_dvd⟩, hd_sq⟩
    suffices h : ∀ (n : ℕ) (d : F[X]), d.natDegree = n → d.Monic → Squarefree d → d ∣ g →
        ∃ s ⊆ P, ∏ p ∈ s, p = d by
      obtain ⟨s, hs_sub, hs_prod⟩ := h d.natDegree d rfl hd_mon hd_sq hd_dvd
      exact Finset.mem_image.mpr ⟨s, Finset.mem_powerset.mpr hs_sub, hs_prod⟩
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro d hdeg hd_mon hd_sq hd_dvd
      rcases eq_or_ne n 0 with rfl | hn0
      · have hd1 : d = 1 := hd_mon.natDegree_eq_zero.mp hdeg
        exact ⟨∅, Finset.empty_subset _, by simp [hd1]⟩
      · have hd_nunit : ¬ IsUnit d := fun hu ↦ by
          have := natDegree_eq_zero_of_isUnit hu
          omega
        obtain ⟨p₀, hp₀_irr, hp₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hd_nunit
          hd_mon.ne_zero
        set p := normalize p₀
        have hp_mon : p.Monic := monic_normalize hp₀_irr.ne_zero
        have hp_irr : Irreducible p := (normalize_associated p₀).symm.irreducible hp₀_irr
        have hp_dvd_d : p ∣ d := (normalize_associated p₀).dvd.trans hp₀_dvd
        have hp_mem : p ∈ P :=
          Finset.mem_filter.mpr ⟨(mem_monicDivisors hg).mpr ⟨hp_mon, hp_dvd_d.trans hd_dvd⟩,
            hp_irr⟩
        obtain ⟨q, hq⟩ := hp_dvd_d
        have hq_mon : q.Monic := hp_mon.of_mul_monic_left (hq ▸ hd_mon)
        have hq_dvd_g : q ∣ g := (dvd_mul_left q p).trans (hq ▸ hd_dvd)
        have hq_sq : Squarefree q := hd_sq.squarefree_of_dvd ⟨p, by rw [hq, mul_comm]⟩
        have hp_deg : 0 < p.natDegree := hp_irr.natDegree_pos
        have hq_deg : q.natDegree < n := by
          rw [← hdeg, hq, natDegree_mul hp_mon.ne_zero hq_mon.ne_zero]
          omega
        obtain ⟨s, hs_sub, hs_prod⟩ := ih q.natDegree hq_deg q rfl hq_mon hq_sq hq_dvd_g
        have hp_notin : p ∉ s := by
          intro hmem
          have hp_dvd_q : p ∣ q := hs_prod ▸ Finset.dvd_prod_of_mem _ hmem
          have hp_sq_dvd : p * p ∣ d := by
            obtain ⟨r, hr⟩ := hp_dvd_q
            exact ⟨r, by rw [hq, hr]; ring⟩
          exact hp_irr.not_isUnit (hd_sq p hp_sq_dvd)
        refine ⟨insert p s, Finset.insert_subset_iff.mpr ⟨hp_mem, hs_sub⟩, ?_⟩
        rw [Finset.prod_insert hp_notin, hs_prod, ← hq]
  have hP_dvd : ∏ p ∈ P, p ∣ g := by
    refine Finset.prod_dvd_of_coprime ?_ fun p hp ↦
      ((mem_monicDivisors hg).mp (Finset.mem_filter.mp hp).1).2
    intro p₁ hp₁ p₂ hp₂ hne
    have h1 := Finset.mem_filter.mp hp₁
    have h2 := Finset.mem_filter.mp hp₂
    have hm1 := ((mem_monicDivisors hg).mp h1.1).1
    have hm2 := ((mem_monicDivisors hg).mp h2.1).1
    refine (h1.2.isCoprime_or_dvd p₂).resolve_right fun hdvd ↦ hne ?_
    exact eq_of_monic_of_associated hm1 hm2 (h1.2.associated_of_dvd h2.2 hdvd)
  have hP_card : P.card ≤ g.natDegree := by
    have hdeg_le := natDegree_le_of_dvd hP_dvd hg
    have hdeg_eq : (∏ p ∈ P, p).natDegree = ∑ p ∈ P, p.natDegree :=
      natDegree_prod_of_monic P _ fun p hp ↦
        ((mem_monicDivisors hg).mp (Finset.mem_filter.mp hp).1).1
    have hsum_ge : P.card ≤ ∑ p ∈ P, p.natDegree := by
      calc P.card = ∑ _p ∈ P, 1 := by simp
        _ ≤ ∑ p ∈ P, p.natDegree :=
          Finset.sum_le_sum fun p hp ↦ (Finset.mem_filter.mp hp).2.natDegree_pos
    omega
  calc (g.monicDivisors.filter Squarefree).card
      ≤ (P.powerset.image (fun s ↦ ∏ p ∈ s, p)).card := Finset.card_le_card hsub
    _ ≤ P.powerset.card := Finset.card_image_le
    _ = 2 ^ P.card := Finset.card_powerset P
    _ ≤ 2 ^ g.natDegree := Nat.pow_le_pow_right (by decide) hP_card

end PolyDivisorBound

end Papers.arxiv_2405_19068
