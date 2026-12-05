module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Yan, "Descents and
   inversions in powers of permutations", arXiv:2408.01211, https://arxiv.org/abs/2408.01211.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.FieldSimp
public import Papers.arxiv_2408_01211.ExpectationLemmas

/-!
# Expected Number of Descents and Inversions in Powers of Permutations

Formalization of Section 1 (Theorems 1.1 and 1.2, lines 60--82) and the concluding expectation
proofs and specializations in Section 2 (`\label{sec:expectation}`, lines 226--288) of Stijn
Cambie and Jun Yan, *Descents and inversions in powers of permutations* (`arXiv:2408.01211`).

## Main declarations

* `Papers.«arxiv-2408.01211».sum_nonInversionCount_sub_inversionCount_pow`: exact identity
  $\sum_{\pi \in \mathfrak{S}_n} (\mathrm{noninv}(\pi^k) - \mathrm{inv}(\pi^k)) =
  \frac{(\tau(k)-1)n \cdot n!}{3} +
  \frac{(\tau(k)^2 - \tau(k) - \tau_{\mathrm{o}}(k) + \sigma(k))n!}{6}$ (line 228).
* `Papers.«arxiv-2408.01211».twelve_mul_sum_inversionCount_pow_int`,
  `Papers.«arxiv-2408.01211».expected_inversionCount_pow`: **Theorem 1.2** (`\label{inversion}`,
  lines 76--79), giving both the exact integer sum and the expected number of inversions
  $\frac{1}{n!} \sum_{\pi \in \mathfrak{S}_n} \mathrm{inv}(\pi^k) =
  \frac{n(n-1)}{4} - \frac{(\tau(k)-1)n}{6} -
  \frac{\tau(k)^2 - \tau(k) - \tau_{\mathrm{o}}(k) + \sigma(k)}{12}$ for $k \ge 1$ and
  $n \ge 2k + 1$.
* `Papers.«arxiv-2408.01211».sum_ascentCount_sub_descentCount_pow_int`,
  `Papers.«arxiv-2408.01211».two_mul_sum_descentCount_pow_int`,
  `Papers.«arxiv-2408.01211».expected_descentCount_pow`: **Theorem 1.1** (`\label{descent}`,
  lines 70--73), giving both the exact integer sum and the expected number of descents
  $\frac{1}{n!} \sum_{\pi \in \mathfrak{S}_n} \mathrm{des}(\pi^k) =
  \frac{n-1}{2} - \frac{\tau(k)^2 - \tau(k) - \tau_{\mathrm{o}}(k) + \sigma(k)}{2n}$ for
  $k \ge 1$ and $n \ge 2k + 1$.
* `Papers.«arxiv-2408.01211».expected_descentCount_pow_odd_prime`,
  `Papers.«arxiv-2408.01211».expected_inversionCount_pow_odd_prime`: odd-prime specializations
  $\frac{n-1}{2} - \frac{p+1}{2n}$ and $\frac{n(n-1)}{4} - \frac{n}{6} - \frac{p+1}{12}$
  (line 284).
* `Papers.«arxiv-2408.01211».expected_descentCount_pow_two`,
  `Papers.«arxiv-2408.01211».expected_descentCount_pow_three`: confirmation of Archer--Geary
  Conjecture 6.1 (`\frac{n-1}{2} - \frac{2}{n}`) for $k = 2$ ($n \ge 5$) and $k = 3$ ($n \ge 7$)
  (line 81).
* `Papers.«arxiv-2408.01211».expected_descentCount_pow_of_le_add_largestProperDivisor`: validity of
  Theorem 1.1 under the sharper bound $n \ge k + \ell(k)$ for $k \ge 2$ (lines 286--287).

## Source correspondence

- `main.tex` (`arXiv:2408.01211v1`):
  - Theorem 1.1 (`\label{descent}`, lines 70--73, proof lines 268--282):
    `sum_ascentCount_sub_descentCount_pow_int`, `two_mul_sum_descentCount_pow_int`,
    `expected_descentCount_pow`.
  - Theorem 1.2 (`\label{inversion}`, lines 76--79, proof lines 226--266):
    `sum_nonInversionCount_sub_inversionCount_pow`, `twelve_mul_sum_inversionCount_pow_int`,
    `expected_inversionCount_pow`.
  - Archer--Geary Conjecture 6.1 corollaries for $k = 2, 3$ (line 81):
    `expected_descentCount_pow_two`, `expected_descentCount_pow_three`.
  - Odd-prime specialization (line 284): `expected_descentCount_pow_odd_prime`,
    `expected_inversionCount_pow_odd_prime`.
  - Stronger bound remark $n \ge k + \ell(k)$ (lines 286--287):
    `sum_ascentCount_sub_descentCount_pow_of_le_add_largestProperDivisor`,
    `expected_descentCount_pow_of_le_add_largestProperDivisor`.
-/

@[expose] public section

namespace Papers.arxiv_2408_01211

open Equiv Equiv.Perm Finset Function

/-! ### Pairwise non-inversion minus inversion contribution for Theorem 1.2 -/

private lemma card_fin_lt {n : ℕ} (i : Fin n) :
    (Finset.univ.filter fun z : Fin n ↦ z < i).card = i.1 := by
  have hbij : (Finset.univ.filter fun z : Fin n ↦ z < i).card = (Finset.range i.1).card := by
    refine Finset.card_bij (fun z _ ↦ z.1) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz
      exact Finset.mem_range.mpr hz.2
    · intro z₁ _ z₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
  rw [hbij, Finset.card_range]

private lemma card_fin_gt {n : ℕ} (i : Fin n) :
    (Finset.univ.filter fun z : Fin n ↦ i < z).card = n - i.1 - 1 := by
  have hbij : (Finset.univ.filter fun z : Fin n ↦ i < z).card =
      (Finset.Ioo i.1 n).card := by
    refine Finset.card_bij (fun z _ ↦ z.1) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz
      exact Finset.mem_Ioo.mpr ⟨hz.2, z.2⟩
    · intro z₁ _ z₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_Ioo] at hm
      exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
  rw [hbij, Nat.card_Ioo]

private lemma sum_nonInversionCount_sub_inversionCount_at_pair {n k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) {i j : Fin n} (hij_lt : i < j) :
    (∑ π : Perm (Fin n),
        ((if (π ^ k) i < (π ^ k) j then (1 : ℤ) else 0) -
         (if (π ^ k) j < (π ^ k) i then (1 : ℤ) else 0))) =
      2 * ((j.1 : ℤ) - (i.1 : ℤ) - 1) *
        ((((ArithmeticFunction.sigma 0 k : ℤ) * n - (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 -
            (ArithmeticFunction.sigma 1 k : ℤ)) -
          ((n : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) - (oddDivisorCount k : ℤ))) *
         ((n - 3).factorial : ℤ)) +
      ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
        (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) *
        ((n - 2).factorial : ℤ) := by
  have hij : i ≠ j := Fin.ne_of_lt hij_lt
  have hi_lt := i.2
  have hj_lt := j.2
  let offDiag := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2
  let fiber : Fin n × Fin n → Finset (Perm (Fin n)) := fun p ↦
    Finset.univ.filter fun π : Perm (Fin n) ↦ (π ^ k) i = p.1 ∧ (π ^ k) j = p.2
  let w : Fin n × Fin n → ℤ := fun p ↦
    (if p.1 < p.2 then (1 : ℤ) else 0) - (if p.2 < p.1 then (1 : ℤ) else 0)
  have hpart : (∑ π : Perm (Fin n),
      ((if (π ^ k) i < (π ^ k) j then (1 : ℤ) else 0) -
       (if (π ^ k) j < (π ^ k) i then (1 : ℤ) else 0))) =
      ∑ p ∈ offDiag, ((fiber p).card : ℤ) * w p := by
    have huniv : (Finset.univ : Finset (Perm (Fin n))) = offDiag.biUnion fiber := by
      ext π
      simp only [Finset.mem_univ, true_iff, Finset.mem_biUnion, offDiag, fiber, Finset.mem_filter,
        true_and]
      exact ⟨((π ^ k) i, (π ^ k) j), (π ^ k).injective.ne hij, rfl, rfl⟩
    rw [huniv, Finset.sum_biUnion]
    swap
    · intro p₁ _ p₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]; intro π h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hconst : ∀ π ∈ fiber p,
        ((if (π ^ k) i < (π ^ k) j then (1 : ℤ) else 0) -
         (if (π ^ k) j < (π ^ k) i then (1 : ℤ) else 0)) = w p := by
      intro π hπ
      rw [Finset.mem_filter] at hπ
      simp [w, hπ.2.1, hπ.2.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  let R := (Finset.univ.erase i).erase j
  let P1 := offDiag.filter fun p ↦ p.1 ∈ R ∧ p.2 ∈ R
  let P2 := R.image fun z ↦ (i, z)
  let P3 := R.image fun z ↦ (z, j)
  let P4 := R.image fun z ↦ (j, z)
  let P5 := R.image fun z ↦ (z, i)
  have hoff_eq :
      offDiag = ({(i, j), (j, i)} : Finset (Fin n × Fin n)) ∪ P1 ∪ P2 ∪ P3 ∪ P4 ∪ P5 := by
    ext ⟨a, b⟩
    simp only [offDiag, P1, P2, P3, P4, P5, R, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_erase, and_true, Prod.mk.injEq]
    constructor
    · intro hab
      by_cases hai : a = i
      · subst hai
        by_cases hbj : b = j
        · left; left; left; left; left; left; exact ⟨rfl, hbj⟩
        · left; left; left; right; exact ⟨b, ⟨hbj, hab.symm⟩, rfl, rfl⟩
      · by_cases haj : a = j
        · subst haj
          by_cases hbi : b = i
          · left; left; left; left; left; right; exact ⟨rfl, hbi⟩
          · left; right; exact ⟨b, ⟨hab.symm, hbi⟩, rfl, rfl⟩
        · by_cases hbj : b = j
          · left; left; right; exact ⟨a, ⟨haj, hai⟩, rfl, hbj.symm⟩
          · by_cases hbi : b = i
            · right; exact ⟨a, ⟨haj, hai⟩, rfl, hbi.symm⟩
            · left; left; left; left; right; exact ⟨hab, ⟨⟨haj, hai⟩, ⟨hbj, hbi⟩⟩⟩
    · rintro ((((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hab, _⟩) | ⟨z, ⟨hzj, hzi⟩, rfl, rfl⟩) |
        ⟨z, ⟨hzj, hzi⟩, rfl, rfl⟩) | ⟨z, ⟨hzj, hzi⟩, rfl, rfl⟩) | ⟨z, ⟨hzj, hzi⟩, rfl, rfl⟩)
      · exact hij
      · exact hij.symm
      · exact hab
      · exact hzi.symm
      · exact hzj
      · exact hzj.symm
      · exact hzi
  have hd1 : _root_.Disjoint ({(i, j), (j, i)} : Finset (Fin n × Fin n)) P1 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_insert, Finset.mem_singleton, P1, R, Finset.mem_filter,
      Finset.mem_erase] at hp1 hp2
    rcases hp1 with rfl | rfl <;> simp at hp2
  have hd2 : _root_.Disjoint ({(i, j), (j, i)} ∪ P1) P2 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    rcases Finset.mem_image.mp hp2 with ⟨z, hz, rfl⟩
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, P1, R,
      Finset.mem_filter, Finset.mem_erase, Prod.mk.injEq] at hp1 hz
    rcases hp1 with (⟨_, rfl⟩ | ⟨hji, _⟩) | ⟨_, ⟨hii, _⟩, _⟩ <;> simp_all
  have hd3 : _root_.Disjoint ({(i, j), (j, i)} ∪ P1 ∪ P2) P3 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    rcases Finset.mem_image.mp hp2 with ⟨z, hz, rfl⟩
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, P1, P2, R,
      Finset.mem_filter, Finset.mem_erase, Finset.mem_image, Prod.mk.injEq] at hp1 hz
    rcases hp1 with ((⟨rfl, _⟩ | ⟨_, hij'⟩) | ⟨_, _, ⟨hjj, _⟩⟩) | ⟨w, _, rfl, _⟩ <;> simp_all
  have hd4 : _root_.Disjoint ({(i, j), (j, i)} ∪ P1 ∪ P2 ∪ P3) P4 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    rcases Finset.mem_image.mp hp2 with ⟨z, hz, rfl⟩
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, P1, P2, P3, R,
      Finset.mem_filter, Finset.mem_erase, Finset.mem_image, Prod.mk.injEq] at hp1 hz
    rcases hp1 with (((⟨hij', _⟩ | ⟨_, rfl⟩) | ⟨_, ⟨hjj, _⟩, _⟩) | ⟨w, _, rfl, _⟩) |
      ⟨w, _, _, rfl⟩ <;> simp_all
  have hd5 : _root_.Disjoint ({(i, j), (j, i)} ∪ P1 ∪ P2 ∪ P3 ∪ P4) P5 := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    rcases Finset.mem_image.mp hp2 with ⟨z, hz, rfl⟩
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, P1, P2, P3, P4, R,
      Finset.mem_filter, Finset.mem_erase, Finset.mem_image, Prod.mk.injEq] at hp1 hz
    rcases hp1 with ((((⟨_, hij'⟩ | ⟨rfl, _⟩) | ⟨_, _, ⟨hii, _⟩⟩) | ⟨w, _, _, rfl⟩) |
      ⟨w, _, rfl, _⟩) | ⟨w, _, rfl, _⟩ <;> simp_all
  have hP1_zero : (∑ p ∈ P1, ((fiber p).card : ℤ) * w p) = 0 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not P1 (fun p ↦ p.1 < p.2)
      (fun p ↦ ((fiber p).card : ℤ) * w p)
    have hneg : (∑ p ∈ P1.filter (fun p ↦ ¬ p.1 < p.2), ((fiber p).card : ℤ) * w p) =
        -(∑ p ∈ P1.filter (fun p ↦ p.1 < p.2), ((fiber p).card : ℤ) * w p) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [P1, offDiag, R, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase] at hp ⊢
        refine ⟨⟨hp.1.1.symm, hp.1.2.2, hp.1.2.1⟩, ?_⟩
        have hlt : p.2 < p.1 := lt_of_le_of_ne (not_lt.mp hp.2) hp.1.1.symm
        exact hlt
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro q hq
        simp only [P1, offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1.1.symm⟩, hq.1.2.2, hq.1.2.1⟩,
          not_lt.mpr (le_of_lt hq.2)⟩, Prod.ext rfl rfl⟩
      · intro p hp
        simp only [P1, offDiag, R, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, and_true] at hp
        have hgt : p.2 < p.1 := lt_of_le_of_ne (not_lt.mp hp.2) hp.1.1.symm
        have hcard : (fiber (p.2, p.1)).card = (fiber p).card :=
          card_pow_pair_eq_independent n k hp.1.2.2.2 hp.1.2.2.1 hp.1.2.1.2 hp.1.2.1.1
            hp.1.2.1.2 hp.1.2.1.1 hp.1.2.2.2 hp.1.2.2.1
            (iff_of_false hp.1.1.symm hp.1.1)
        rw [hcard]
        simp [w, hp.2, hgt]
    linarith
  have hsum_R_i : (∑ z ∈ R, w (i, z)) = (n : ℤ) - 2 * (i.1 : ℤ) - 2 := by
    have hlt_eq : R.filter (fun z ↦ z < i) = Finset.univ.filter (fun z : Fin n ↦ z < i) := by
      ext z
      simp only [R, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      exact ⟨fun h ↦ h.2, fun hz ↦ ⟨⟨Fin.ne_of_lt (lt_trans hz hij_lt), Fin.ne_of_lt hz⟩, hz⟩⟩
    have hgt_eq :
        R.filter (fun z ↦ i < z) = (Finset.univ.filter (fun z : Fin n ↦ i < z)).erase j := by
      ext z
      simp only [R, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      constructor
      · rintro ⟨⟨hzj, _⟩, hz⟩; exact ⟨hzj, hz⟩
      · rintro ⟨hzj, hz⟩; exact ⟨⟨hzj, Fin.ne_of_gt hz⟩, hz⟩
    have hsub : (∑ z ∈ R, w (i, z)) =
        ((R.filter (fun z ↦ i < z)).card : ℤ) - ((R.filter (fun z ↦ z < i)).card : ℤ) := by
      simp only [w, Finset.sum_sub_distrib, Finset.sum_boole]
    rw [hsub, hgt_eq, hlt_eq,
      Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij_lt⟩),
      card_fin_gt, card_fin_lt]
    have h1 : ((n - i.1 - 1 - 1 : ℕ) : ℤ) = (n : ℤ) - (i.1 : ℤ) - 2 := by omega
    rw [h1]; ring
  have hsum_R_j : (∑ z ∈ R, w (j, z)) = (n : ℤ) - 2 * (j.1 : ℤ) := by
    have hlt_eq :
        R.filter (fun z ↦ z < j) = (Finset.univ.filter (fun z : Fin n ↦ z < j)).erase i := by
      ext z
      simp only [R, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      constructor
      · rintro ⟨⟨_, hzi⟩, hz⟩; exact ⟨hzi, hz⟩
      · rintro ⟨hzi, hz⟩; exact ⟨⟨Fin.ne_of_lt hz, hzi⟩, hz⟩
    have hgt_eq : R.filter (fun z ↦ j < z) = Finset.univ.filter (fun z : Fin n ↦ j < z) := by
      ext z
      simp only [R, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      exact ⟨fun h ↦ h.2, fun hz ↦ ⟨⟨Fin.ne_of_gt hz, Fin.ne_of_gt (lt_trans hij_lt hz)⟩, hz⟩⟩
    have hsub : (∑ z ∈ R, w (j, z)) =
        ((R.filter (fun z ↦ j < z)).card : ℤ) - ((R.filter (fun z ↦ z < j)).card : ℤ) := by
      simp only [w, Finset.sum_sub_distrib, Finset.sum_boole]
    rw [hsub, hgt_eq, hlt_eq,
      Finset.card_erase_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij_lt⟩ :
          i ∈ Finset.univ.filter fun z : Fin n ↦ z < j),
      card_fin_gt, card_fin_lt]
    have h1 : ((n - j.1 - 1 : ℕ) : ℤ) = (n : ℤ) - (j.1 : ℤ) - 1 := by omega
    have h2 : ((j.1 - 1 : ℕ) : ℤ) = (j.1 : ℤ) - 1 := by omega
    rw [h1, h2]; ring
  have hP2 : (∑ p ∈ P2, ((fiber p).card : ℤ) * w p) =
      ((n : ℤ) - 2 * (i.1 : ℤ) - 2) *
        (((ArithmeticFunction.sigma 0 k : ℤ) * n - (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 -
          (ArithmeticFunction.sigma 1 k : ℤ)) * ((n - 3).factorial : ℤ)) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
    have hterm : ∀ z ∈ R, ((fiber (i, z)).card : ℤ) * w (i, z) =
        w (i, z) * (((ArithmeticFunction.sigma 0 k : ℤ) * n -
          (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 -
          (ArithmeticFunction.sigma 1 k : ℤ)) * ((n - 3).factorial : ℤ)) := by
      intro z hz
      simp only [R, Finset.mem_erase] at hz
      rw [card_pow_pair_eq_itoi_int hk hn hij hz.2.1.symm hz.1.symm, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum_R_i]
  have hP3 : (∑ p ∈ P3, ((fiber p).card : ℤ) * w p) =
      (2 * (j.1 : ℤ) - (n : ℤ)) *
        (((ArithmeticFunction.sigma 0 k : ℤ) * n - (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 -
          (ArithmeticFunction.sigma 1 k : ℤ)) * ((n - 3).factorial : ℤ)) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
    have hterm : ∀ z ∈ R, ((fiber (z, j)).card : ℤ) * w (z, j) =
        (-w (j, z)) * (((ArithmeticFunction.sigma 0 k : ℤ) * n -
          (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 1 k : ℤ)) *
          ((n - 3).factorial : ℤ)) := by
      intro z hz
      simp only [R, Finset.mem_erase] at hz
      have hcomm : fiber (z, j) = Finset.univ.filter fun π : Perm (Fin n) ↦
          (π ^ k) j = j ∧ (π ^ k) i = z := by ext π; simp [fiber, and_comm]
      have hw : w (z, j) = -w (j, z) := by simp [w]
      rw [hcomm, card_pow_pair_eq_itoi_int hk hn hij.symm hz.1.symm hz.2.1.symm, hw, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_neg_distrib, hsum_R_j]
    ring
  have hP4 : (∑ p ∈ P4, ((fiber p).card : ℤ) * w p) =
      ((n : ℤ) - 2 * (j.1 : ℤ)) *
        (((n : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) - (oddDivisorCount k : ℤ)) *
          ((n - 3).factorial : ℤ)) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
    have hterm : ∀ z ∈ R, ((fiber (j, z)).card : ℤ) * w (j, z) =
        w (j, z) * (((n : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) - (oddDivisorCount k : ℤ)) *
          ((n - 3).factorial : ℤ)) := by
      intro z hz
      simp only [R, Finset.mem_erase] at hz
      rw [card_pow_pair_eq_itoj_int hk hn hij hz.2.1.symm hz.1.symm, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum_R_j]
  have hP5 : (∑ p ∈ P5, ((fiber p).card : ℤ) * w p) =
      (2 * (i.1 : ℤ) + 2 - (n : ℤ)) *
        (((n : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) - (oddDivisorCount k : ℤ)) *
          ((n - 3).factorial : ℤ)) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
    have hterm : ∀ z ∈ R, ((fiber (z, i)).card : ℤ) * w (z, i) =
        (-w (i, z)) * (((n : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) - (oddDivisorCount k : ℤ)) *
          ((n - 3).factorial : ℤ)) := by
      intro z hz
      simp only [R, Finset.mem_erase] at hz
      have hcomm : fiber (z, i) = Finset.univ.filter fun π : Perm (Fin n) ↦
          (π ^ k) j = i ∧ (π ^ k) i = z := by ext π; simp [fiber, and_comm]
      have hw : w (z, i) = -w (i, z) := by simp [w]
      rw [hcomm, card_pow_pair_eq_itoj_int hk hn hij.symm hz.1.symm hz.2.1.symm, hw, mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_neg_distrib, hsum_R_i]
    ring
  have hpair_terms : (∑ p ∈ ({(i, j), (j, i)} : Finset (Fin n × Fin n)),
      ((fiber p).card : ℤ) * w p) =
      ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
        (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) *
        ((n - 2).factorial : ℤ) := by
    rw [Finset.sum_pair (fun h ↦ hij (Prod.mk.inj h).1)]
    have hwi : w (i, j) = 1 := by simp [w, hij_lt, le_of_lt hij_lt]
    have hwj : w (j, i) = -1 := by simp [w, hij_lt, not_lt.mpr (le_of_lt hij_lt)]
    rw [hwi, hwj, card_pow_pair_eq_ijfixed_int hk hn hij,
      card_pow_pair_eq_ijexchange_int hk hn hij]
    ring
  rw [hpart, hoff_eq, Finset.sum_union hd5, Finset.sum_union hd4, Finset.sum_union hd3,
    Finset.sum_union hd2, Finset.sum_union hd1, hpair_terms, hP1_zero, hP2, hP3, hP4, hP5]
  ring

private lemma two_mul_sum_fin_val (m : ℕ) :
    2 * (∑ i : Fin m, i.1) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ k ihk =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel]
    have hsub : k * (k - 1) + 2 * k = (k + 1) * k := by
      rcases k with _ | k
      · simp
      · simp; ring
    rw [Nat.mul_add, ihk, hsub]

private lemma three_mul_sum_two_mul_sub_sub_one_fin (n : ℕ) :
    3 * (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      2 * ((p.2.1 : ℤ) - (p.1.1 : ℤ) - 1)) =
      (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    let S_old := Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2
    let S_new := Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 < p.2
    let emb : Fin m × Fin m ↪ Fin (m + 1) × Fin (m + 1) :=
      ⟨fun p ↦ (p.1.castSucc, p.2.castSucc), fun p₁ p₂ h ↦
        Prod.ext (Fin.castSucc_inj.mp (Prod.mk.inj h).1)
          (Fin.castSucc_inj.mp (Prod.mk.inj h).2)⟩
    let last : Fin m ↪ Fin (m + 1) × Fin (m + 1) :=
      ⟨fun i ↦ (i.castSucc, Fin.last m), fun i₁ i₂ h ↦
        Fin.castSucc_inj.mp (Prod.mk.inj h).1⟩
    have hdisj : _root_.Disjoint (S_old.map emb) (Finset.univ.map last) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_map.mp hp1 with ⟨q, _, rfl⟩
      rcases Finset.mem_map.mp hp2 with ⟨i, _, h⟩
      have h2 := congrArg Fin.val (Prod.mk.inj h).2
      simp at h2; omega
    have hunion : S_new = S_old.map emb ∪ Finset.univ.map last := by
      ext ⟨a, b⟩
      simp only [S_new, S_old, emb, last, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_map]
      constructor
      · intro hab
        by_cases hb : b = Fin.last m
        · subst hb
          right
          refine ⟨⟨a.1, hab⟩, rfl⟩
        · obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hb
          left
          refine ⟨(⟨a.1, lt_trans hab b'.2⟩, b'), hab, rfl⟩
      · rintro (⟨⟨a', b'⟩, h, h_eq⟩ | ⟨i, h_eq⟩)
        · rcases Prod.mk.inj h_eq with ⟨rfl, rfl⟩; exact h
        · rcases Prod.mk.inj h_eq with ⟨rfl, rfl⟩; exact Fin.castSucc_lt_last i
    have hsum_last : (∑ i : Fin m, 2 * (((Fin.last m).1 : ℤ) - (i.castSucc.1 : ℤ) - 1)) =
        (m : ℤ) * ((m : ℤ) - 1) := by
      have hterm : ∀ i : Fin m,
          2 * (((Fin.last m).1 : ℤ) - (i.castSucc.1 : ℤ) - 1) =
            2 * ((m : ℤ) - 1) - 2 * (i.1 : ℤ) := by
        intro i; simp; ring
      rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hsum_i : (∑ i : Fin m, (i.1 : ℤ)) = ((∑ i : Fin m, i.1 : ℕ) : ℤ) := by push_cast; rfl
      have htri : 2 * (∑ i : Fin m, i.1) = m * (m - 1) := two_mul_sum_fin_val m
      have htri_z : 2 * (∑ i : Fin m, (i.1 : ℤ)) = (m : ℤ) * ((m : ℤ) - 1) := by
        have hcast : ((m * (m - 1) : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
          rcases m with _ | m
          · simp
          · push_cast; simp
        rw [hsum_i, ← hcast]; exact_mod_cast htri
      linarith
    change 3 * (∑ p ∈ S_new, 2 * ((p.2.1 : ℤ) - (p.1.1 : ℤ) - 1)) = _
    rw [hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, mul_add]
    change 3 * (∑ p ∈ S_old, 2 * ((p.2.1 : ℤ) - (p.1.1 : ℤ) - 1)) +
        3 * (∑ i : Fin m, 2 * (((Fin.last m).1 : ℤ) - (i.castSucc.1 : ℤ) - 1)) = _
    rw [ih, hsum_last]
    push_cast
    ring

/-! ### Theorem 1.2 (`\label{inversion}`) -/

/-- Exact integer-scaled sum identity for Theorem 1.2 (`\label{inversion}`, line 228):
for `1 ≤ k` and `2 * k + 1 ≤ n`,
$6 \sum_{\pi \in \mathfrak{S}_n} (\mathrm{noninv}(\pi^k) - \mathrm{inv}(\pi^k)) =
2(\tau(k) - 1) n \cdot n! + (\tau(k)^2 - \tau(k) - \tau_{\mathrm{o}}(k) + \sigma(k)) n!$. -/
theorem six_mul_sum_nonInversionCount_sub_inversionCount_pow_int {n k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    6 * (∑ π : Perm (Fin n), ((nonInversionCount (π ^ k) : ℤ) - (inversionCount (π ^ k) : ℤ))) =
      2 * ((ArithmeticFunction.sigma 0 k : ℤ) - 1) * (n : ℤ) * (n.factorial : ℤ) +
        ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
          (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) * (n.factorial : ℤ) := by
  let P := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  have hswap : (∑ π : Perm (Fin n),
      ((nonInversionCount (π ^ k) : ℤ) - (inversionCount (π ^ k) : ℤ))) =
      ∑ p ∈ P, ∑ π : Perm (Fin n),
        ((if (π ^ k) p.1 < (π ^ k) p.2 then (1 : ℤ) else 0) -
         (if (π ^ k) p.2 < (π ^ k) p.1 then (1 : ℤ) else 0)) := by
    have hinner : ∀ π : Perm (Fin n),
        ((nonInversionCount (π ^ k) : ℤ) - (inversionCount (π ^ k) : ℤ)) =
          ∑ p ∈ P, ((if (π ^ k) p.1 < (π ^ k) p.2 then (1 : ℤ) else 0) -
            (if (π ^ k) p.2 < (π ^ k) p.1 then (1 : ℤ) else 0)) := by
      intro π
      have hP_eq :
          (∑ p ∈ P, ((if (π ^ k) p.1 < (π ^ k) p.2 then (1 : ℤ) else 0) -
            (if (π ^ k) p.2 < (π ^ k) p.1 then (1 : ℤ) else 0))) =
          ∑ a : Fin n, ∑ b : Fin n,
            if a < b then
              ((if (π ^ k) a < (π ^ k) b then (1 : ℤ) else 0) -
               (if (π ^ k) b < (π ^ k) a then (1 : ℤ) else 0))
            else 0 := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
      rw [hP_eq, nonInversionCount_eq_sum_ite, inversionCount_eq_sum_ite]
      push_cast
      have hsub_a : ∀ a : Fin n,
          (∑ b : Fin n, if a < b then
            ((if (π ^ k) a < (π ^ k) b then (1 : ℤ) else 0) -
             (if (π ^ k) b < (π ^ k) a then (1 : ℤ) else 0)) else 0) =
          (∑ b : Fin n, if a < b ∧ (π ^ k) a < (π ^ k) b then (1 : ℤ) else 0) -
          (∑ b : Fin n, if a < b ∧ (π ^ k) b < (π ^ k) a then (1 : ℤ) else 0) := by
        intro a
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hab : a < b
        · by_cases hlt1 : (π ^ k) a < (π ^ k) b
          · have hlt2 : ¬ (π ^ k) b < (π ^ k) a := lt_asymm hlt1
            simp [hab, hlt1, hlt2]
          · by_cases hlt2 : (π ^ k) b < (π ^ k) a <;> simp [hab, hlt1, hlt2]
        · simp [hab]
      symm
      refine (Finset.sum_congr rfl fun a _ ↦ hsub_a a).trans ?_
      rw [← Finset.sum_sub_distrib]
      simp only [Perm.coe_pow]
    simp_rw [hinner]
    exact Finset.sum_comm
  have hP_card : P.card = n.choose 2 := card_filter_lt_fin n
  have hP_sum : (∑ p ∈ P,
      (2 * ((p.2.1 : ℤ) - (p.1.1 : ℤ) - 1) *
        ((((ArithmeticFunction.sigma 0 k : ℤ) * n - (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 -
            (ArithmeticFunction.sigma 1 k : ℤ)) -
          ((n : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) - (oddDivisorCount k : ℤ))) *
         ((n - 3).factorial : ℤ)) +
      ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
        (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) *
        ((n - 2).factorial : ℤ))) =
      (∑ p ∈ P, 2 * ((p.2.1 : ℤ) - (p.1.1 : ℤ) - 1)) *
        ((((ArithmeticFunction.sigma 0 k : ℤ) * n - (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 -
            (ArithmeticFunction.sigma 1 k : ℤ)) -
          ((n : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) - (oddDivisorCount k : ℤ))) *
         ((n - 3).factorial : ℤ)) +
      (P.card : ℤ) *
        (((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
          (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) *
          ((n - 2).factorial : ℤ)) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  have hfac0 :
      (n.factorial : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n - 3).factorial : ℤ) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    ring
  have hfac2 : (n.factorial : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n - 2).factorial : ℤ) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    ring
  have hchoose : 2 * (P.card : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    rw [hP_card]
    have h2c : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (n.even_mul_pred_self))
    have hcast : ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
      have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      push_cast; rw [this]
    rw [← hcast]; exact_mod_cast h2c
  rw [hswap, Finset.sum_congr rfl (fun p hp ↦
      sum_nonInversionCount_sub_inversionCount_at_pair hk hn (Finset.mem_filter.mp hp).2),
    hP_sum]
  have h3 := three_mul_sum_two_mul_sub_sub_one_fin n
  calc
    6 * ((∑ p ∈ P, 2 * ((p.2.1 : ℤ) - (p.1.1 : ℤ) - 1)) *
        ((((ArithmeticFunction.sigma 0 k : ℤ) * n - (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 -
            (ArithmeticFunction.sigma 1 k : ℤ)) -
          ((n : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) - (oddDivisorCount k : ℤ))) *
         ((n - 3).factorial : ℤ)) +
      (P.card : ℤ) *
        (((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
          (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) *
          ((n - 2).factorial : ℤ)))
      = 2 * (3 * (∑ p ∈ P, 2 * ((p.2.1 : ℤ) - (p.1.1 : ℤ) - 1))) *
        ((((ArithmeticFunction.sigma 0 k : ℤ) * n - (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 -
            (ArithmeticFunction.sigma 1 k : ℤ)) -
          ((n : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) - (oddDivisorCount k : ℤ))) *
         ((n - 3).factorial : ℤ)) +
        3 * (2 * (P.card : ℤ)) *
        (((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
          (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) *
          ((n - 2).factorial : ℤ)) := by ring
    _ = 2 * ((n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n - 3).factorial : ℤ)) *
        (((ArithmeticFunction.sigma 0 k : ℤ) * n - (ArithmeticFunction.sigma 0 k : ℤ) ^ 2 -
            (ArithmeticFunction.sigma 1 k : ℤ)) -
          ((n : ℤ) - (ArithmeticFunction.sigma 0 k : ℤ) - (oddDivisorCount k : ℤ))) +
        3 * ((n : ℤ) * ((n : ℤ) - 1) * ((n - 2).factorial : ℤ)) *
        ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
          (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) := by
      rw [h3, hchoose]; ring
    _ = 2 * ((ArithmeticFunction.sigma 0 k : ℤ) - 1) * (n : ℤ) * (n.factorial : ℤ) +
        ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
          (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) * (n.factorial : ℤ) := by
      rw [← hfac0, ← hfac2]; ring

/-- Rational form of the non-inversion minus inversion sum identity (line 228):
for `1 ≤ k` and `2 * k + 1 ≤ n`,
$\sum_{\pi \in \mathfrak{S}_n} (\mathrm{noninv}(\pi^k) - \mathrm{inv}(\pi^k)) =
\frac{(\tau(k)-1)n \cdot n!}{3} +
\frac{(\tau(k)^2 - \tau(k) - \tau_{\mathrm{o}}(k) + \sigma(k))n!}{6}$. -/
theorem sum_nonInversionCount_sub_inversionCount_pow {n k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (∑ π : Perm (Fin n), ((nonInversionCount (π ^ k) : ℚ) - (inversionCount (π ^ k) : ℚ))) =
      (((ArithmeticFunction.sigma 0 k : ℚ) - 1) * (n : ℚ) * (n.factorial : ℚ)) / 3 +
        (((ArithmeticFunction.sigma 0 k : ℚ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℚ) -
          (oddDivisorCount k : ℚ) + (ArithmeticFunction.sigma 1 k : ℚ)) *
          (n.factorial : ℚ)) / 6 := by
  have hint := six_mul_sum_nonInversionCount_sub_inversionCount_pow_int hk hn
  have hq : (6 : ℚ) *
      (∑ π : Perm (Fin n), ((nonInversionCount (π ^ k) : ℚ) - (inversionCount (π ^ k) : ℚ))) =
      2 * ((ArithmeticFunction.sigma 0 k : ℚ) - 1) * (n : ℚ) * (n.factorial : ℚ) +
        ((ArithmeticFunction.sigma 0 k : ℚ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℚ) -
          (oddDivisorCount k : ℚ) + (ArithmeticFunction.sigma 1 k : ℚ)) * (n.factorial : ℚ) := by
    exact_mod_cast hint
  linarith

/-- Exact integer-scaled sum identity for Theorem 1.2 (`\label{inversion}`):
for `1 ≤ k` and `2 * k + 1 ≤ n`,
$12 \sum_{\pi \in \mathfrak{S}_n} \mathrm{inv}(\pi^k) =
\bigl(3n(n - 1) - 2(\tau(k) - 1)n -
(\tau(k)^2 - \tau(k) - \tau_{\mathrm{o}}(k) + \sigma(k))\bigr) n!$. -/
theorem twelve_mul_sum_inversionCount_pow_int {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    12 * (∑ π : Perm (Fin n), (inversionCount (π ^ k) : ℤ)) =
      (3 * (n : ℤ) * ((n : ℤ) - 1) - 2 * ((ArithmeticFunction.sigma 0 k : ℤ) - 1) * (n : ℤ) -
        ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
          (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ))) * (n.factorial : ℤ) := by
  have hdiff := six_mul_sum_nonInversionCount_sub_inversionCount_pow_int hk hn
  have hsum :
      (∑ π : Perm (Fin n), ((nonInversionCount (π ^ k) : ℤ) + (inversionCount (π ^ k) : ℤ))) =
      (n.choose 2 : ℤ) * (n.factorial : ℤ) := by
    have hpt : ∀ π : Perm (Fin n),
        ((nonInversionCount (π ^ k) : ℤ) + (inversionCount (π ^ k) : ℤ)) = (n.choose 2 : ℤ) := by
      intro π
      have := inversionCount_add_nonInversionCount (π ^ k)
      omega
    rw [Finset.sum_congr rfl (fun π _ ↦ hpt π), Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have h2c : 2 * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (n.even_mul_pred_self))
    have hcast : ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
      have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      push_cast; rw [this]
    rw [← hcast]; exact_mod_cast hnat
  have hadd :
      (∑ π : Perm (Fin n), ((nonInversionCount (π ^ k) : ℤ) + (inversionCount (π ^ k) : ℤ))) -
      (∑ π : Perm (Fin n), ((nonInversionCount (π ^ k) : ℤ) - (inversionCount (π ^ k) : ℤ))) =
      2 * (∑ π : Perm (Fin n), (inversionCount (π ^ k) : ℤ)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ by ring
  calc
    12 * (∑ π : Perm (Fin n), (inversionCount (π ^ k) : ℤ))
      = 6 * (2 * (∑ π : Perm (Fin n), (inversionCount (π ^ k) : ℤ))) := by ring
    _ = 6 * ((n.choose 2 : ℤ) * (n.factorial : ℤ)) -
        6 * (∑ π : Perm (Fin n),
          ((nonInversionCount (π ^ k) : ℤ) - (inversionCount (π ^ k) : ℤ))) := by
      rw [← hadd, hsum]; ring
    _ = 3 * (2 * (n.choose 2 : ℤ)) * (n.factorial : ℤ) -
        (2 * ((ArithmeticFunction.sigma 0 k : ℤ) - 1) * (n : ℤ) * (n.factorial : ℤ) +
          ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
            (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) * (n.factorial : ℤ)) := by
      rw [hdiff]; ring
    _ = (3 * (n : ℤ) * ((n : ℤ) - 1) - 2 * ((ArithmeticFunction.sigma 0 k : ℤ) - 1) * (n : ℤ) -
        ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
          (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ))) * (n.factorial : ℤ) := by
      rw [h2c]; ring

/-- **Theorem 1.2 (`\label{inversion}`, lines 76--79)**: For `1 ≤ k` and `2 * k + 1 ≤ n`,
the expected number of inversions in the `k`-th powers of permutations in $\mathfrak{S}_n$ is
$$\frac{1}{n!} \sum_{\pi \in \mathfrak{S}_n} \mathrm{inv}(\pi^k) =
\frac{n(n - 1)}{4} - \frac{(\tau(k) - 1)n}{6} -
\frac{\tau(k)^2 - \tau(k) - \tau_{\mathrm{o}}(k) + \sigma(k)}{12}.$$ -/
theorem expected_inversionCount_pow {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (1 / (n.factorial : ℚ)) * ∑ π : Perm (Fin n), (inversionCount (π ^ k) : ℚ) =
      ((n : ℚ) * ((n : ℚ) - 1)) / 4 -
        (((ArithmeticFunction.sigma 0 k : ℚ) - 1) * (n : ℚ)) / 6 -
        ((ArithmeticFunction.sigma 0 k : ℚ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℚ) -
          (oddDivisorCount k : ℚ) + (ArithmeticFunction.sigma 1 k : ℚ)) / 12 := by
  have hint := twelve_mul_sum_inversionCount_pow_int hk hn
  have hq : (12 : ℚ) * ∑ π : Perm (Fin n), (inversionCount (π ^ k) : ℚ) =
      (3 * (n : ℚ) * ((n : ℚ) - 1) - 2 * ((ArithmeticFunction.sigma 0 k : ℚ) - 1) * (n : ℚ) -
        ((ArithmeticFunction.sigma 0 k : ℚ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℚ) -
          (oddDivisorCount k : ℚ) + (ArithmeticFunction.sigma 1 k : ℚ))) * (n.factorial : ℚ) := by
    exact_mod_cast hint
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac_ne]
  linarith

/-! ### Theorem 1.1 (`\label{descent}`) and stronger bound $n \ge k + \ell(k)$ -/

private theorem descentCount_pow_of_ascent_sub_descent {n k : ℕ} (hn1 : 1 ≤ n)
    (hdiff : (∑ π : Perm (Fin n), (((π ^ k).ascentCount : ℤ) - ((π ^ k).descentCount : ℤ))) =
      ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
        (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) * ((n - 1).factorial : ℤ)) :
    (1 / (n.factorial : ℚ)) * ∑ π : Perm (Fin n), ((π ^ k).descentCount : ℚ) =
      ((n : ℚ) - 1) / 2 -
        ((ArithmeticFunction.sigma 0 k : ℚ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℚ) -
          (oddDivisorCount k : ℚ) + (ArithmeticFunction.sigma 1 k : ℚ)) / (2 * (n : ℚ)) := by
  have hsum : (∑ π : Perm (Fin n), (((π ^ k).ascentCount : ℤ) + ((π ^ k).descentCount : ℤ))) =
      ((n : ℤ) - 1) * (n.factorial : ℤ) := by
    have hpt : ∀ π : Perm (Fin n),
        (((π ^ k).ascentCount : ℤ) + ((π ^ k).descentCount : ℤ)) = (n : ℤ) - 1 := by
      intro π
      have := Perm.descentCount_add_ascentCount (π ^ k)
      omega
    rw [Finset.sum_congr rfl (fun π _ ↦ hpt π), Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have h2_int : 2 * (∑ π : Perm (Fin n), ((π ^ k).descentCount : ℤ)) =
      ((n : ℤ) - 1) * (n.factorial : ℤ) -
        ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
          (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) *
          ((n - 1).factorial : ℤ) := by
    have hsub : (∑ π : Perm (Fin n), (((π ^ k).ascentCount : ℤ) + ((π ^ k).descentCount : ℤ))) -
        (∑ π : Perm (Fin n), (((π ^ k).ascentCount : ℤ) - ((π ^ k).descentCount : ℤ))) =
        2 * (∑ π : Perm (Fin n), ((π ^ k).descentCount : ℤ)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ ↦ by ring
    linarith
  have hfac_n : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [Nat.factorial_succ]
  have h2_q : (2 : ℚ) * ∑ π : Perm (Fin n), ((π ^ k).descentCount : ℚ) =
      ((n : ℚ) - 1) * (n.factorial : ℚ) -
        ((ArithmeticFunction.sigma 0 k : ℚ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℚ) -
          (oddDivisorCount k : ℚ) + (ArithmeticFunction.sigma 1 k : ℚ)) *
          ((n - 1).factorial : ℚ) := by
    exact_mod_cast h2_int
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac1_ne : ((n - 1).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1))
  rw [hfac_n] at h2_q ⊢
  field_simp [hn_ne, hfac1_ne]
  linarith

/-- Ascent minus descent sum identity for Theorem 1.1 (`\label{descent}`, line 270):
for `1 ≤ k` and `2 * k + 1 ≤ n`,
$\sum_{\pi \in \mathfrak{S}_n} (\mathrm{asc}(\pi^k) - \mathrm{des}(\pi^k)) =
(\tau(k)^2 - \tau(k) - \tau_{\mathrm{o}}(k) + \sigma(k)) (n - 1)!$. -/
theorem sum_ascentCount_sub_descentCount_pow_int {n k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (∑ π : Perm (Fin n), (((π ^ k).ascentCount : ℤ) - ((π ^ k).descentCount : ℤ))) =
      ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
        (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) *
        ((n - 1).factorial : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hswap : (∑ π : Perm (Fin (m + 1)),
      (((π ^ k).ascentCount : ℤ) - ((π ^ k).descentCount : ℤ))) =
      ∑ j : Fin m, ∑ π : Perm (Fin (m + 1)),
        ((if (π ^ k) j.castSucc < (π ^ k) j.succ then (1 : ℤ) else 0) -
         (if (π ^ k) j.succ < (π ^ k) j.castSucc then (1 : ℤ) else 0)) := by
    have hinner : ∀ π : Perm (Fin (m + 1)),
        (((π ^ k).ascentCount : ℤ) - ((π ^ k).descentCount : ℤ)) =
          ∑ j : Fin m, ((if (π ^ k) j.castSucc < (π ^ k) j.succ then (1 : ℤ) else 0) -
            (if (π ^ k) j.succ < (π ^ k) j.castSucc then (1 : ℤ) else 0)) := by
      intro π
      rw [ascentCount_succ_eq_sum_ite, descentCount_succ_eq_sum_ite]
      push_cast
      rw [← Finset.sum_sub_distrib]
    simp_rw [hinner]
    exact Finset.sum_comm
  have hpos : ∀ j : Fin m, (∑ π : Perm (Fin (m + 1)),
      ((if (π ^ k) j.castSucc < (π ^ k) j.succ then (1 : ℤ) else 0) -
       (if (π ^ k) j.succ < (π ^ k) j.castSucc then (1 : ℤ) else 0))) =
      ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
        (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) *
        ((m - 1).factorial : ℤ) := by
    intro j
    let P : Perm (Fin (m + 1)) → Prop := fun π ↦
      ({(π ^ k) j.castSucc, (π ^ k) j.succ} : Finset (Fin (m + 1))) = {j.castSucc, j.succ}
    have hsplit_asc : (∑ π : Perm (Fin (m + 1)),
        if (π ^ k) j.castSucc < (π ^ k) j.succ then (1 : ℤ) else 0) =
        ((Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          P π ∧ (π ^ k) j.castSucc < (π ^ k) j.succ).card : ℤ) +
        ((Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          ¬ P π ∧ (π ^ k) j.castSucc < (π ^ k) j.succ).card : ℤ) := by
      have hcard := (Finset.card_filter_add_card_filter_not P
        (s := Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          (π ^ k) j.castSucc < (π ^ k) j.succ)).symm
      rw [Finset.sum_boole]
      have hcard' : (Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          (π ^ k) j.castSucc < (π ^ k) j.succ).card =
          (Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
            P π ∧ (π ^ k) j.castSucc < (π ^ k) j.succ).card +
          (Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
            ¬ P π ∧ (π ^ k) j.castSucc < (π ^ k) j.succ).card := by
        refine hcard.trans ?_
        congr 1 <;> congr 1 <;> ext π <;> simp [and_comm]
      have hcard_z := congrArg (fun m : ℕ ↦ (m : ℤ)) hcard'
      rw [Nat.cast_add] at hcard_z
      exact hcard_z
    have hsplit_des : (∑ π : Perm (Fin (m + 1)),
        if (π ^ k) j.succ < (π ^ k) j.castSucc then (1 : ℤ) else 0) =
        ((Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          P π ∧ (π ^ k) j.succ < (π ^ k) j.castSucc).card : ℤ) +
        ((Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          ¬ P π ∧ (π ^ k) j.succ < (π ^ k) j.castSucc).card : ℤ) := by
      have hcard := (Finset.card_filter_add_card_filter_not P
        (s := Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          (π ^ k) j.succ < (π ^ k) j.castSucc)).symm
      rw [Finset.sum_boole]
      have hcard' : (Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          (π ^ k) j.succ < (π ^ k) j.castSucc).card =
          (Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
            P π ∧ (π ^ k) j.succ < (π ^ k) j.castSucc).card +
          (Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
            ¬ P π ∧ (π ^ k) j.succ < (π ^ k) j.castSucc).card := by
        refine hcard.trans ?_
        congr 1 <;> congr 1 <;> ext π <;> simp [and_comm]
      have hcard_z := congrArg (fun m : ℕ ↦ (m : ℤ)) hcard'
      rw [Nat.cast_add] at hcard_z
      exact hcard_z
    have hcancel_half :
        ((Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          ¬ P π ∧ (π ^ k) j.castSucc < (π ^ k) j.succ).card : ℤ) =
        ((Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          ¬ P π ∧ (π ^ k) j.succ < (π ^ k) j.castSucc).card : ℤ) :=
      congrArg Nat.cast (card_often_half_descent_eq_ascent m k j).symm
    have heq_fix : (Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
        P π ∧ (π ^ k) j.castSucc < (π ^ k) j.succ) =
        Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          (π ^ k) j.castSucc = j.castSucc ∧ (π ^ k) j.succ = j.succ := by
      ext π
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hset, hlt⟩
        have hmem : (π ^ k) j.castSucc ∈ ({j.castSucc, j.succ} : Finset (Fin (m + 1))) := by
          rw [← hset]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h0 | h1
        · have hmem2 : (π ^ k) j.succ ∈ ({j.castSucc, j.succ} : Finset (Fin (m + 1))) := by
            rw [← hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
          rcases hmem2 with h2 | h2
          · exact False.elim (Fin.castSucc_lt_succ.ne ((π ^ k).injective (h0.trans h2.symm)))
          · exact ⟨h0, h2⟩
        · rw [h1] at hlt
          have hmem2 : (π ^ k) j.succ ∈ ({j.castSucc, j.succ} : Finset (Fin (m + 1))) := by
            rw [← hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
          rcases hmem2 with h2 | h2
          · rw [h2] at hlt; exact False.elim (lt_asymm Fin.castSucc_lt_succ hlt)
          · exact False.elim (Fin.castSucc_lt_succ.ne ((π ^ k).injective (h1.trans h2.symm)))
      · rintro ⟨h0, h1⟩
        exact ⟨by simp [h0, h1], by rw [h0, h1]; exact Fin.castSucc_lt_succ⟩
    have heq_exc : (Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
        P π ∧ (π ^ k) j.succ < (π ^ k) j.castSucc) =
        Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          (π ^ k) j.castSucc = j.succ ∧ (π ^ k) j.succ = j.castSucc := by
      ext π
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hset, hlt⟩
        have hmem : (π ^ k) j.castSucc ∈ ({j.castSucc, j.succ} : Finset (Fin (m + 1))) := by
          rw [← hset]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h0 | h1
        · rw [h0] at hlt
          have hmem2 : (π ^ k) j.succ ∈ ({j.castSucc, j.succ} : Finset (Fin (m + 1))) := by
            rw [← hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
          rcases hmem2 with h2 | h2
          · exact False.elim (Fin.castSucc_lt_succ.ne ((π ^ k).injective (h0.trans h2.symm)))
          · rw [h2] at hlt; exact False.elim (lt_asymm Fin.castSucc_lt_succ hlt)
        · have hmem2 : (π ^ k) j.succ ∈ ({j.castSucc, j.succ} : Finset (Fin (m + 1))) := by
            rw [← hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
          rcases hmem2 with h2 | h2
          · exact ⟨h1, h2⟩
          · exact False.elim (Fin.castSucc_lt_succ.ne ((π ^ k).injective (h1.trans h2.symm)))
      · rintro ⟨h0, h1⟩
        exact ⟨by simp [h0, h1, Finset.pair_comm], by rw [h0, h1]; exact Fin.castSucc_lt_succ⟩
    rw [Finset.sum_sub_distrib, hsplit_asc, hsplit_des, hcancel_half, heq_fix, heq_exc]
    have hfix_int := card_pow_pair_eq_ijfixed_int hk hn j.castSucc_lt_succ.ne
    have hexc_int := card_pow_pair_eq_ijexchange_int hk hn j.castSucc_lt_succ.ne
    have hm2 : m + 1 - 2 = m - 1 := by omega
    rw [hm2] at hfix_int hexc_int
    linarith
  have hfac_m : (m.factorial : ℤ) = (m : ℤ) * ((m - 1).factorial : ℤ) := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    simp [Nat.factorial_succ]
  rw [hswap, Finset.sum_congr rfl (fun j _ ↦ hpos j), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hfac_m]
  ring

/-- Exact integer-scaled sum identity for Theorem 1.1 (`\label{descent}`):
for `1 ≤ k` and `2 * k + 1 ≤ n`,
$2 \sum_{\pi \in \mathfrak{S}_n} \mathrm{des}(\pi^k) =
(n - 1) n! - (\tau(k)^2 - \tau(k) - \tau_{\mathrm{o}}(k) + \sigma(k)) (n - 1)!$. -/
theorem two_mul_sum_descentCount_pow_int {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    2 * (∑ π : Perm (Fin n), ((π ^ k).descentCount : ℤ)) =
      ((n : ℤ) - 1) * (n.factorial : ℤ) -
        ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
          (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) *
          ((n - 1).factorial : ℤ) := by
  have hdiff := sum_ascentCount_sub_descentCount_pow_int hk hn
  have hsum : (∑ π : Perm (Fin n), (((π ^ k).ascentCount : ℤ) + ((π ^ k).descentCount : ℤ))) =
      ((n : ℤ) - 1) * (n.factorial : ℤ) := by
    have hpt : ∀ π : Perm (Fin n),
        (((π ^ k).ascentCount : ℤ) + ((π ^ k).descentCount : ℤ)) = (n : ℤ) - 1 := by
      intro π
      have := Perm.descentCount_add_ascentCount (π ^ k)
      omega
    rw [Finset.sum_congr rfl (fun π _ ↦ hpt π), Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hsub : (∑ π : Perm (Fin n), (((π ^ k).ascentCount : ℤ) + ((π ^ k).descentCount : ℤ))) -
      (∑ π : Perm (Fin n), (((π ^ k).ascentCount : ℤ) - ((π ^ k).descentCount : ℤ))) =
      2 * (∑ π : Perm (Fin n), ((π ^ k).descentCount : ℤ)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ by ring
  linarith

/-- **Theorem 1.1 (`\label{descent}`, lines 70--73)**: For `1 ≤ k` and `2 * k + 1 ≤ n`,
the expected number of descents in the `k`-th powers of permutations in $\mathfrak{S}_n$ is
$$\frac{1}{n!} \sum_{\pi \in \mathfrak{S}_n} \mathrm{des}(\pi^k) =
\frac{n - 1}{2} - \frac{\tau(k)^2 - \tau(k) - \tau_{\mathrm{o}}(k) + \sigma(k)}{2n}.$$ -/
theorem expected_descentCount_pow {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (1 / (n.factorial : ℚ)) * ∑ π : Perm (Fin n), ((π ^ k).descentCount : ℚ) =
      ((n : ℚ) - 1) / 2 -
        ((ArithmeticFunction.sigma 0 k : ℚ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℚ) -
          (oddDivisorCount k : ℚ) + (ArithmeticFunction.sigma 1 k : ℚ)) / (2 * (n : ℚ)) :=
  descentCount_pow_of_ascent_sub_descent (by omega)
    (sum_ascentCount_sub_descentCount_pow_int hk hn)

/-- **Stronger bound remark (lines 286--287)**: For `2 ≤ k` and `k + largestProperDivisor k ≤ n`,
the ascent-minus-descent sum identity holds with the weaker lower bound $n \ge k + \ell(k)$. -/
theorem sum_ascentCount_sub_descentCount_pow_of_le_add_largestProperDivisor {n k : ℕ}
    (hk : 2 ≤ k) (hn : k + largestProperDivisor k ≤ n) :
    (∑ π : Perm (Fin n), (((π ^ k).ascentCount : ℤ) - ((π ^ k).descentCount : ℤ))) =
      ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
        (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) *
        ((n - 1).factorial : ℤ) := by
  have hk_pos : 1 ≤ k := by omega
  have hl_mem := largestProperDivisor_mem_properDivisors hk
  have hl_pos : 1 ≤ largestProperDivisor k :=
    Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hl_mem).1 (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hswap : (∑ π : Perm (Fin (m + 1)),
      (((π ^ k).ascentCount : ℤ) - ((π ^ k).descentCount : ℤ))) =
      ∑ j : Fin m, ∑ π : Perm (Fin (m + 1)),
        ((if (π ^ k) j.castSucc < (π ^ k) j.succ then (1 : ℤ) else 0) -
         (if (π ^ k) j.succ < (π ^ k) j.castSucc then (1 : ℤ) else 0)) := by
    have hinner : ∀ π : Perm (Fin (m + 1)),
        (((π ^ k).ascentCount : ℤ) - ((π ^ k).descentCount : ℤ)) =
          ∑ j : Fin m, ((if (π ^ k) j.castSucc < (π ^ k) j.succ then (1 : ℤ) else 0) -
            (if (π ^ k) j.succ < (π ^ k) j.castSucc then (1 : ℤ) else 0)) := by
      intro π
      rw [ascentCount_succ_eq_sum_ite, descentCount_succ_eq_sum_ite]
      push_cast
      rw [← Finset.sum_sub_distrib]
    simp_rw [hinner]
    exact Finset.sum_comm
  have hpos : ∀ j : Fin m, (∑ π : Perm (Fin (m + 1)),
      ((if (π ^ k) j.castSucc < (π ^ k) j.succ then (1 : ℤ) else 0) -
       (if (π ^ k) j.succ < (π ^ k) j.castSucc then (1 : ℤ) else 0))) =
      ((ArithmeticFunction.sigma 0 k : ℤ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℤ) -
        (oddDivisorCount k : ℤ) + (ArithmeticFunction.sigma 1 k : ℤ)) *
        ((m - 1).factorial : ℤ) := by
    intro j
    let P : Perm (Fin (m + 1)) → Prop := fun π ↦
      ({(π ^ k) j.castSucc, (π ^ k) j.succ} : Finset (Fin (m + 1))) = {j.castSucc, j.succ}
    have hsplit_asc : (∑ π : Perm (Fin (m + 1)),
        if (π ^ k) j.castSucc < (π ^ k) j.succ then (1 : ℤ) else 0) =
        ((Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          P π ∧ (π ^ k) j.castSucc < (π ^ k) j.succ).card : ℤ) +
        ((Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          ¬ P π ∧ (π ^ k) j.castSucc < (π ^ k) j.succ).card : ℤ) := by
      have hcard := (Finset.card_filter_add_card_filter_not P
        (s := Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          (π ^ k) j.castSucc < (π ^ k) j.succ)).symm
      rw [Finset.sum_boole]
      have hcard' : (Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          (π ^ k) j.castSucc < (π ^ k) j.succ).card =
          (Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
            P π ∧ (π ^ k) j.castSucc < (π ^ k) j.succ).card +
          (Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
            ¬ P π ∧ (π ^ k) j.castSucc < (π ^ k) j.succ).card := by
        refine hcard.trans ?_
        congr 1 <;> congr 1 <;> ext π <;> simp [and_comm]
      have hcard_z := congrArg (fun m : ℕ ↦ (m : ℤ)) hcard'
      rw [Nat.cast_add] at hcard_z
      exact hcard_z
    have hsplit_des : (∑ π : Perm (Fin (m + 1)),
        if (π ^ k) j.succ < (π ^ k) j.castSucc then (1 : ℤ) else 0) =
        ((Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          P π ∧ (π ^ k) j.succ < (π ^ k) j.castSucc).card : ℤ) +
        ((Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          ¬ P π ∧ (π ^ k) j.succ < (π ^ k) j.castSucc).card : ℤ) := by
      have hcard := (Finset.card_filter_add_card_filter_not P
        (s := Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          (π ^ k) j.succ < (π ^ k) j.castSucc)).symm
      rw [Finset.sum_boole]
      have hcard' : (Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          (π ^ k) j.succ < (π ^ k) j.castSucc).card =
          (Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
            P π ∧ (π ^ k) j.succ < (π ^ k) j.castSucc).card +
          (Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
            ¬ P π ∧ (π ^ k) j.succ < (π ^ k) j.castSucc).card := by
        refine hcard.trans ?_
        congr 1 <;> congr 1 <;> ext π <;> simp [and_comm]
      have hcard_z := congrArg (fun m : ℕ ↦ (m : ℤ)) hcard'
      rw [Nat.cast_add] at hcard_z
      exact hcard_z
    have hcancel_half :
        ((Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          ¬ P π ∧ (π ^ k) j.castSucc < (π ^ k) j.succ).card : ℤ) =
        ((Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          ¬ P π ∧ (π ^ k) j.succ < (π ^ k) j.castSucc).card : ℤ) :=
      congrArg Nat.cast (card_often_half_descent_eq_ascent m k j).symm
    have heq_fix : (Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
        P π ∧ (π ^ k) j.castSucc < (π ^ k) j.succ) =
        Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          (π ^ k) j.castSucc = j.castSucc ∧ (π ^ k) j.succ = j.succ := by
      ext π
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hset, hlt⟩
        have hmem : (π ^ k) j.castSucc ∈ ({j.castSucc, j.succ} : Finset (Fin (m + 1))) := by
          rw [← hset]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h0 | h1
        · have hmem2 : (π ^ k) j.succ ∈ ({j.castSucc, j.succ} : Finset (Fin (m + 1))) := by
            rw [← hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
          rcases hmem2 with h2 | h2
          · exact False.elim (Fin.castSucc_lt_succ.ne ((π ^ k).injective (h0.trans h2.symm)))
          · exact ⟨h0, h2⟩
        · rw [h1] at hlt
          have hmem2 : (π ^ k) j.succ ∈ ({j.castSucc, j.succ} : Finset (Fin (m + 1))) := by
            rw [← hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
          rcases hmem2 with h2 | h2
          · rw [h2] at hlt; exact False.elim (lt_asymm Fin.castSucc_lt_succ hlt)
          · exact False.elim (Fin.castSucc_lt_succ.ne ((π ^ k).injective (h1.trans h2.symm)))
      · rintro ⟨h0, h1⟩
        exact ⟨by simp [h0, h1], by rw [h0, h1]; exact Fin.castSucc_lt_succ⟩
    have heq_exc : (Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
        P π ∧ (π ^ k) j.succ < (π ^ k) j.castSucc) =
        Finset.univ.filter fun π : Perm (Fin (m + 1)) ↦
          (π ^ k) j.castSucc = j.succ ∧ (π ^ k) j.succ = j.castSucc := by
      ext π
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hset, hlt⟩
        have hmem : (π ^ k) j.castSucc ∈ ({j.castSucc, j.succ} : Finset (Fin (m + 1))) := by
          rw [← hset]; exact Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h0 | h1
        · rw [h0] at hlt
          have hmem2 : (π ^ k) j.succ ∈ ({j.castSucc, j.succ} : Finset (Fin (m + 1))) := by
            rw [← hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
          rcases hmem2 with h2 | h2
          · exact False.elim (Fin.castSucc_lt_succ.ne ((π ^ k).injective (h0.trans h2.symm)))
          · rw [h2] at hlt; exact False.elim (lt_asymm Fin.castSucc_lt_succ hlt)
        · have hmem2 : (π ^ k) j.succ ∈ ({j.castSucc, j.succ} : Finset (Fin (m + 1))) := by
            rw [← hset]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
          rcases hmem2 with h2 | h2
          · exact ⟨h1, h2⟩
          · exact False.elim (Fin.castSucc_lt_succ.ne ((π ^ k).injective (h1.trans h2.symm)))
      · rintro ⟨h0, h1⟩
        exact ⟨by simp [h0, h1, Finset.pair_comm], by rw [h0, h1]; exact Fin.castSucc_lt_succ⟩
    rw [Finset.sum_sub_distrib, hsplit_asc, hsplit_des, hcancel_half, heq_fix, heq_exc]
    have hdiff_int :=
      card_pow_pair_ijfixed_sub_ijexchange_of_le_add_largestProperDivisor hk hn
        j.castSucc_lt_succ.ne
    have hm2 : m + 1 - 2 = m - 1 := by omega
    rw [hm2] at hdiff_int
    linarith
  have hfac_m : (m.factorial : ℤ) = (m : ℤ) * ((m - 1).factorial : ℤ) := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    simp [Nat.factorial_succ]
  rw [hswap, Finset.sum_congr rfl (fun j _ ↦ hpos j), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hfac_m]
  ring

/-- **Stronger bound remark (lines 286--287)**: For `2 ≤ k` and `k + largestProperDivisor k ≤ n`,
Theorem 1.1 (`expected_descentCount_pow`) still holds:
$$\frac{1}{n!} \sum_{\pi \in \mathfrak{S}_n} \mathrm{des}(\pi^k) =
\frac{n - 1}{2} - \frac{\tau(k)^2 - \tau(k) - \tau_{\mathrm{o}}(k) + \sigma(k)}{2n}.$$ -/
theorem expected_descentCount_pow_of_le_add_largestProperDivisor {n k : ℕ}
    (hk : 2 ≤ k) (hn : k + largestProperDivisor k ≤ n) :
    (1 / (n.factorial : ℚ)) * ∑ π : Perm (Fin n), ((π ^ k).descentCount : ℚ) =
      ((n : ℚ) - 1) / 2 -
        ((ArithmeticFunction.sigma 0 k : ℚ) ^ 2 - (ArithmeticFunction.sigma 0 k : ℚ) -
          (oddDivisorCount k : ℚ) + (ArithmeticFunction.sigma 1 k : ℚ)) / (2 * (n : ℚ)) := by
  have hl_mem := largestProperDivisor_mem_properDivisors hk
  have hl_pos : 1 ≤ largestProperDivisor k :=
    Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hl_mem).1 (by omega)
  exact descentCount_pow_of_ascent_sub_descent (by omega)
    (sum_ascentCount_sub_descentCount_pow_of_le_add_largestProperDivisor hk hn)

/-! ### Odd-prime specializations and Archer--Geary Conjecture 6.1 (`k = 2, 3`) -/

private lemma divisorCombination_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((ArithmeticFunction.sigma 0 p : ℚ) ^ 2 - (ArithmeticFunction.sigma 0 p : ℚ) -
      (oddDivisorCount p : ℚ) + (ArithmeticFunction.sigma 1 p : ℚ)) = (p : ℚ) + 1 := by
  have htau : ArithmeticFunction.sigma 0 p = 2 := by
    rw [ArithmeticFunction.sigma_zero_apply, hp.divisors,
      Finset.card_pair (Ne.symm hp.ne_one)]
  have hsigma : ArithmeticFunction.sigma 1 p = p + 1 := by
    rw [ArithmeticFunction.sigma_one_apply, hp.divisors,
      Finset.sum_pair (Ne.symm hp.ne_one)]
    ring
  have hnot2 : ¬ 2 ∣ p := fun h2 ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2).symm
  have hval : padicValNat 2 p = 0 := by
    by_contra hne
    have hdvd1 : 2 ^ 1 ∣ 2 ^ padicValNat 2 p := Nat.pow_dvd_pow 2 (by omega)
    have hdvd2 : 2 ^ padicValNat 2 p ∣ p := by
      rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 p
    exact hnot2 (by simpa using dvd_trans hdvd1 hdvd2)
  have hodd : oddDivisorCount p = 2 := by
    rw [oddDivisorCount_def, hval, pow_zero, Nat.div_one, htau]
  rw [htau, hsigma, hodd]
  push_cast
  ring

/-- **Odd-prime specialization (line 284)**: For an odd prime `p` (`hp : p.Prime`, `hp2 : p ≠ 2`)
and `2 * p + 1 ≤ n`, the expected number of descents in $\pi^p$ is
$\frac{n - 1}{2} - \frac{p + 1}{2n}$. -/
theorem expected_descentCount_pow_odd_prime {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 2 * p + 1 ≤ n) :
    (1 / (n.factorial : ℚ)) * ∑ π : Perm (Fin n), ((π ^ p).descentCount : ℚ) =
      ((n : ℚ) - 1) / 2 - ((p : ℚ) + 1) / (2 * (n : ℚ)) := by
  rw [expected_descentCount_pow hp.one_lt.le hn, divisorCombination_odd_prime hp hp2]

/-- **Odd-prime specialization (line 284)**: For an odd prime `p` (`hp : p.Prime`, `hp2 : p ≠ 2`)
and `2 * p + 1 ≤ n`, the expected number of inversions in $\pi^p$ is
$\frac{n(n - 1)}{4} - \frac{n}{6} - \frac{p + 1}{12}$. -/
theorem expected_inversionCount_pow_odd_prime {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 2 * p + 1 ≤ n) :
    (1 / (n.factorial : ℚ)) * ∑ π : Perm (Fin n), (inversionCount (π ^ p) : ℚ) =
      ((n : ℚ) * ((n : ℚ) - 1)) / 4 - (n : ℚ) / 6 - ((p : ℚ) + 1) / 12 := by
  have htau : ArithmeticFunction.sigma 0 p = 2 := by
    rw [ArithmeticFunction.sigma_zero_apply, hp.divisors,
      Finset.card_pair (Ne.symm hp.ne_one)]
  rw [expected_inversionCount_pow hp.one_lt.le hn, divisorCombination_odd_prime hp hp2, htau]
  push_cast
  ring

/-- **Archer--Geary Conjecture 6.1 for $k = 2$ (line 81)**: For `5 ≤ n`, the expected number of
descents in $\pi^2$ for $\pi \in \mathfrak{S}_n$ is $\frac{n - 1}{2} - \frac{2}{n}$. -/
theorem expected_descentCount_pow_two {n : ℕ} (hn : 5 ≤ n) :
    (1 / (n.factorial : ℚ)) * ∑ π : Perm (Fin n), ((π ^ 2).descentCount : ℚ) =
      ((n : ℚ) - 1) / 2 - 2 / (n : ℚ) := by
  have htau : ArithmeticFunction.sigma 0 2 = 2 := by
    rw [ArithmeticFunction.sigma_zero_apply, Nat.prime_two.divisors,
      Finset.card_pair (by omega)]
  have hsigma : ArithmeticFunction.sigma 1 2 = 3 := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.prime_two.divisors,
      Finset.sum_pair (by omega)]
  have hodd : oddDivisorCount 2 = 1 := by
    rw [oddDivisorCount_def]
    have hval : padicValNat 2 2 = 1 := by
      have hdvd : 2 ^ padicValNat 2 2 ∣ 2 := by
        rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 2
      have hndvd : ¬ 2 ^ (padicValNat 2 2 + 1) ∣ 2 := by
        rw [Nat.padicValNat_def]; exact pow_succ_multiplicity_not_dvd (by omega)
      have hle : padicValNat 2 2 ≤ 1 := by
        by_contra hgt
        have h4 : 2 ^ 2 ∣ 2 ^ padicValNat 2 2 := Nat.pow_dvd_pow 2 (by omega)
        have h42 := Nat.le_of_dvd (by omega) (dvd_trans h4 hdvd)
        omega
      have hge : 1 ≤ padicValNat 2 2 := by
        by_contra hlt
        have h0 : padicValNat 2 2 = 0 := by omega
        rw [h0] at hndvd
        exact hndvd (by norm_num)
      omega
    rw [hval, pow_one, Nat.div_self (by omega)]
    simp
  rw [expected_descentCount_pow (by omega) (by omega), htau, hsigma, hodd]
  push_cast
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]
  ring

/-- **Archer--Geary Conjecture 6.1 for $k = 3$ (line 81)**: For `7 ≤ n`, the expected number of
descents in $\pi^3$ for $\pi \in \mathfrak{S}_n$ is $\frac{n - 1}{2} - \frac{2}{n}$. -/
theorem expected_descentCount_pow_three {n : ℕ} (hn : 7 ≤ n) :
    (1 / (n.factorial : ℚ)) * ∑ π : Perm (Fin n), ((π ^ 3).descentCount : ℚ) =
      ((n : ℚ) - 1) / 2 - 2 / (n : ℚ) := by
  rw [expected_descentCount_pow_odd_prime Nat.prime_three (by omega) (by omega)]
  push_cast
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]
  ring

end Papers.arxiv_2408_01211
