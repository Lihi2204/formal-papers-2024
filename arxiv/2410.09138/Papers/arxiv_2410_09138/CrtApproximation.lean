module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Resolution of an Erd\H{o}s'
   problem on least common multiples", arXiv:2410.09138 (v1), https://arxiv.org/abs/2410.09138.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2410_09138.ValuationIdentity

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.GCD
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chinese Remainder Approximation and Interval Placement of CRT Solutions

This module formalizes Claim 3 and the interval placement of the Chinese
remainder solutions $x_{\vec{a}}$ and $y_{\vec{b}}$ from Section 2 of Stijn Cambie,
*"Resolution of an Erd\H{o}s' problem on least common multiples"*, `arXiv:2410.09138v1`.

It includes:
- a formalization `UnrestrictedCombinationClaim` of Claim 3 without the CRT weight divisibility
  hypothesis $p_j \mid w_i$ ($i \ne j$), together with the explicit counterexample
  $r = 2, p_1 = 3, p_2 = 5, w_1 = 5, w_2 = 1$ (`not_unrestrictedCombinationClaim`, see
  `README.md#formalization-notes`);
- the sharp repaired theorem `crt_combination_in_interval` under the CRT weight divisibility
  hypothesis $\forall i \ne j, p_j \mid w_i$;
- the construction of $x_{\vec{a}}$ and $y_{\vec{b}}$ inside short subintervals of $[0, M)$
  (`exists_crt_lower_in_interval`, `exists_crt_upper_in_interval`).

## Main declarations

- `Papers.arxiv_2410_09138.UnrestrictedCombinationClaim`,
  `Papers.arxiv_2410_09138.not_unrestrictedCombinationClaim`: counterexample to Claim 3 without
  CRT weight divisibility.
- `Papers.arxiv_2410_09138.isCoprime_weight_of_surjective`,
  `Papers.arxiv_2410_09138.crt_combination_in_interval`: sharp repaired Claim 3.
- `Papers.arxiv_2410_09138.exists_crt_lower_in_interval`,
  `Papers.arxiv_2410_09138.exists_crt_upper_in_interval`: existence of $x_{\vec{a}}$ and
  $y_{\vec{b}}$ in target subintervals of $[0, M)$ (`main.tex`, lines 203–214).

## Source correspondence

- `main.tex` (`\label{clm:approx}`, lines 187–198):
  `UnrestrictedCombinationClaim`, `not_unrestrictedCombinationClaim`,
  `isCoprime_weight_of_surjective`, `crt_combination_in_interval`.
- `main.tex` (Section 2, lines 203–214):
  `exists_crt_lower_in_interval`, `exists_crt_upper_in_interval`.

## Formalization Notes

Claim 3 omits the CRT divisibility condition $p_j \mid w_i$ ($i \ne j$).
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2410_09138

open Finset

/-! ### Counterexample to Unrestricted Claim 3 -/

/-- Literal statement of Claim 3 (`\label{clm:approx}`, `main.tex` lines 187–190) without the
CRT divisibility hypothesis $p_j \mid w_i$ ($i \ne j$). -/
def UnrestrictedCombinationClaim : Prop :=
  ∀ (r : ℕ) (p : Fin r → ℕ) (w : Fin r → ℤ) (B : Fin r → Finset ℕ) (ε : ℝ) (n : ℕ),
    StrictMono p →
    (∀ i, (p i).Prime) →
    (∀ i, B i ⊆ Finset.Icc 1 (p i)) →
    (∀ i, (1 - ε) * (p i : ℝ) ≤ ((B i).card : ℝ)) →
    ε * (∑ i, (p i : ℝ)) < (n : ℝ) →
    (∀ i, n ≤ p i) →
    (∀ x : ZMod (∏ i, p i), ∃ c : Fin r → ℕ,
      (∀ i, 1 ≤ c i ∧ c i ≤ p i) ∧
      ((∑ i, (c i : ℤ) * w i : ℤ) : ZMod (∏ i, p i)) = x) →
    ∀ a : ℤ, ∃ z ∈ Finset.Ico a (a + (n : ℤ)), ∃ c : Fin r → ℕ,
      (∀ i, c i ∈ B i) ∧
      ((∑ i, (c i : ℤ) * w i : ℤ) : ZMod (∏ i, p i)) = (z : ZMod (∏ i, p i))

/-- Refutation of `UnrestrictedCombinationClaim`: for $r = 2$, $p_1 = 3$, $p_2 = 5$, $w_1 = 5$,
$w_2 = 1$, $B_1 = \{1, 2\}$, $B_2 = \{1, 2, 3, 4\}$, $\varepsilon = 37/100$, and $n = 3$, every
residue modulo $15$ is represented by $5 c_1 + c_2$ with $1 \le c_i \le p_i$, yet none of the
$3$ consecutive integers $\{0, 1, 2\}$ is represented with $(c_1, c_2) \in B_1 \times B_2$. -/
theorem not_unrestrictedCombinationClaim : ¬ UnrestrictedCombinationClaim := by
  intro hclaim
  let p : Fin 2 → ℕ := ![3, 5]
  let w : Fin 2 → ℤ := ![5, 1]
  let B : Fin 2 → Finset ℕ := ![{1, 2}, {1, 2, 3, 4}]
  have hp_mono : StrictMono p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hp_prime : ∀ i, (p i).Prime := by
    intro i
    fin_cases i <;> decide
  have hB_sub : ∀ i, B i ⊆ Finset.Icc 1 (p i) := by
    intro i
    fin_cases i <;> decide
  have hB_card : ∀ i, (1 - (37 / 100 : ℝ)) * (p i : ℝ) ≤ ((B i).card : ℝ) := by
    intro i
    fin_cases i <;> norm_num [p, B]
  have hsum_lt : (37 / 100 : ℝ) * (∑ i : Fin 2, (p i : ℝ)) < (3 : ℝ) := by
    norm_num [Fin.sum_univ_two, p]
  have hn_le : ∀ i, 3 ≤ p i := by
    intro i
    fin_cases i <;> decide
  have hsurj : ∀ x : ZMod (∏ i : Fin 2, p i), ∃ c : Fin 2 → ℕ,
      (∀ i, 1 ≤ c i ∧ c i ≤ p i) ∧
      ((∑ i, (c i : ℤ) * w i : ℤ) : ZMod (∏ i : Fin 2, p i)) = x := by
    have hprod : ∏ i : Fin 2, p i = 15 := by decide
    rw [hprod]
    suffices h : ∀ x : ZMod 15, ∃ c₁ ∈ Finset.Icc (1 : ℕ) 3, ∃ c₂ ∈ Finset.Icc (1 : ℕ) 5,
        (((c₁ : ℤ) * 5 + (c₂ : ℤ) * 1 : ℤ) : ZMod 15) = x by
      intro x
      obtain ⟨c₁, hc₁, c₂, hc₂, heq⟩ := h x
      refine ⟨![c₁, c₂], ?_, ?_⟩
      · intro i
        fin_cases i
        · exact Finset.mem_Icc.mp hc₁
        · exact Finset.mem_Icc.mp hc₂
      · simpa [Fin.sum_univ_two, w] using heq
    decide
  obtain ⟨z, hz, c, hcB, heq⟩ :=
    hclaim 2 p w B (37 / 100) 3 hp_mono hp_prime hB_sub hB_card hsum_lt hn_le hsurj 0
  have hprod : ∏ i : Fin 2, p i = 15 := by decide
  rw [hprod] at heq
  have hc0 : c 0 ∈ ({1, 2} : Finset ℕ) := hcB 0
  have hc1 : c 1 ∈ ({1, 2, 3, 4} : Finset ℕ) := hcB 1
  have hrew : ((∑ i : Fin 2, (c i : ℤ) * w i : ℤ) : ZMod 15) =
      (((c 0 : ℤ) * 5 + (c 1 : ℤ) * 1 : ℤ) : ZMod 15) := by
    simp [Fin.sum_univ_two, w]
  rw [hrew] at heq
  have hfalse : ∀ z ∈ Finset.Ico (0 : ℤ) 3,
      ∀ c₁ ∈ ({1, 2} : Finset ℕ), ∀ c₂ ∈ ({1, 2, 3, 4} : Finset ℕ),
        (((c₁ : ℤ) * 5 + (c₂ : ℤ) * 1 : ℤ) : ZMod 15) ≠ (z : ZMod 15) := by
    decide
  exact hfalse z hz (c 0) hc0 (c 1) hc1 heq

/-! ### Sharp Repaired Claim 3 -/

/-- Under the CRT weight divisibility condition $p_j \mid w_i$ ($i \ne j$), surjectivity of
$\sum_i c_i w_i$ modulo $P = \prod_i p_i$ implies $\gcd(w_i, p_i) = 1$ for every $i$. -/
theorem isCoprime_weight_of_surjective {r : ℕ} {p : Fin r → ℕ} {w : Fin r → ℤ}
    (_hp : ∀ i, (p i).Prime) (hcrt : ∀ i j, i ≠ j → ((p j : ℤ) ∣ w i))
    (hsurj : ∀ x : ZMod (∏ i, p i), ∃ c : Fin r → ℕ,
      ((∑ i, (c i : ℤ) * w i : ℤ) : ZMod (∏ i, p i)) = x) :
    ∀ i, IsCoprime (w i) (p i) := by
  intro i
  have hpi_dvd : (p i : ℤ) ∣ ((∏ j, p j : ℕ) : ℤ) :=
    Int.ofNat_dvd.mpr (Finset.dvd_prod_of_mem p (Finset.mem_univ i))
  obtain ⟨c, hc⟩ := hsurj 1
  have hdvd_P : ((∏ j, p j : ℕ) : ℤ) ∣ (∑ j, (c j : ℤ) * w j) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, hc, sub_self]
  have hdvd_pi : (p i : ℤ) ∣ (∑ j, (c j : ℤ) * w j) - 1 := dvd_trans hpi_dvd hdvd_P
  have hdvd_rest : (p i : ℤ) ∣ ∑ j ∈ Finset.univ.erase i, (c j : ℤ) * w j := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact dvd_mul_of_dvd_right (hcrt j i hji) _
  have hsum_split : ∑ j, (c j : ℤ) * w j =
      (c i : ℤ) * w i + ∑ j ∈ Finset.univ.erase i, (c j : ℤ) * w j :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  obtain ⟨k, hk⟩ : (p i : ℤ) ∣ (c i : ℤ) * w i - 1 := by
    have : ((c i : ℤ) * w i - 1) =
        ((∑ j, (c j : ℤ) * w j) - 1) - ∑ j ∈ Finset.univ.erase i, (c j : ℤ) * w j := by
      linarith [hsum_split]
    rw [this]
    exact dvd_sub hdvd_pi hdvd_rest
  refine ⟨(c i : ℤ), -k, ?_⟩
  linarith

private lemma natMod_modEq (x : ℤ) {m : ℕ} (hm : 0 < m) :
    ((x.natMod m : ℕ) : ℤ) ≡ x [ZMOD (m : ℤ)] := by
  have hnn : 0 ≤ x % (m : ℤ) := Int.emod_nonneg x (Int.ofNat_ne_zero.mpr hm.ne')
  change ((x % (m : ℤ)).toNat : ℤ) ≡ x [ZMOD (m : ℤ)]
  rw [Int.toNat_of_nonneg hnn]
  exact Int.mod_modEq x (m : ℤ)

/-- Sharp repaired Claim 3 (`\label{clm:approx}`, `main.tex` lines 187–198): given pairwise
distinct primes $p_1, \dots, p_r$, weights $w_1, \dots, w_r \in \mathbb{Z}$ satisfying the CRT
divisibility condition $p_j \mid w_i$ ($i \ne j$) and $\gcd(w_i, p_i) = 1$, and subsets
$B_i \subseteq \{1, \dots, p_i\}$ with $|B_i| \ge (1 - \varepsilon) p_i$ where
$\varepsilon \sum_{i=1}^r p_i < n \le p_i$ for all $i$, among every $n$ consecutive integers
$[a, a + n)$ there exists $z$ congruent modulo $P = \prod_{i=1}^r p_i$ to $\sum_{i=1}^r c_i w_i$
with $c_i \in B_i$ for every $i$. -/
theorem crt_combination_in_interval {r : ℕ} {p : Fin r → ℕ} {w : Fin r → ℤ}
    {B : Fin r → Finset ℕ} {ε : ℝ} {n : ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (hcrt : ∀ i j, i ≠ j → ((p j : ℤ) ∣ w i))
    (hcop : ∀ i, IsCoprime (w i) (p i))
    (hB_sub : ∀ i, B i ⊆ Finset.Icc 1 (p i))
    (hB_card : ∀ i, (1 - ε) * (p i : ℝ) ≤ ((B i).card : ℝ))
    (hsum_lt : ε * (∑ i, (p i : ℝ)) < (n : ℝ))
    (hn_le : ∀ i, n ≤ p i) (a : ℤ) :
    ∃ z ∈ Finset.Ico a (a + (n : ℤ)), ∃ c : Fin r → ℕ,
      (∀ i, c i ∈ B i) ∧
      ((∑ i, (c i : ℤ) * w i : ℤ) : ZMod (∏ i, p i)) = (z : ZMod (∏ i, p i)) := by
  classical
  have hex_c : ∀ i, ∃ ci : ℤ, IsCoprime ci (p i) ∧ ((p i : ℤ) ∣ ci * w i - 1) := by
    intro i
    obtain ⟨u, v, huv⟩ := hcop i
    refine ⟨u, ⟨w i, v, by linarith⟩, ⟨-v, ?_⟩⟩
    linarith
  choose cStar hcStar_cop hcStar_dvd using hex_c
  let I : Finset ℤ := Finset.Ico a (a + (n : ℤ))
  let coeff : Fin r → ℤ → ℕ := fun i z ↦ ((z * cStar i - 1).natMod (p i)) + 1
  let bad : Fin r → Finset ℤ := fun i ↦ I.filter (fun z ↦ coeff i z ∉ B i)
  have hbad_card : ∀ i, ((bad i).card : ℝ) ≤ ε * (p i : ℝ) := by
    intro i
    have hpi_pos : 0 < p i := (hp i).pos
    have hinj : Set.InjOn (coeff i) (bad i) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hz₁ hz₂
      dsimp only [coeff] at hEq
      have hmod_eq : (z₁ * cStar i - 1).natMod (p i) = (z₂ * cStar i - 1).natMod (p i) := by
        omega
      have hdvd_diff : (p i : ℤ) ∣ (z₁ - z₂) * cStar i := by
        have h1 : ((z₁ * cStar i - 1).natMod (p i) : ℤ) ≡ z₁ * cStar i - 1 [ZMOD (p i : ℤ)] :=
          natMod_modEq _ hpi_pos
        have h2 : ((z₂ * cStar i - 1).natMod (p i) : ℤ) ≡ z₂ * cStar i - 1 [ZMOD (p i : ℤ)] :=
          natMod_modEq _ hpi_pos
        rw [hmod_eq] at h1
        have hcongr : z₁ * cStar i - 1 ≡ z₂ * cStar i - 1 [ZMOD (p i : ℤ)] := h1.symm.trans h2
        rw [Int.modEq_iff_dvd] at hcongr
        have hcongr' := dvd_neg.mpr hcongr
        convert hcongr' using 1
        ring
      have hdvd_z : (p i : ℤ) ∣ z₁ - z₂ :=
        (hcStar_cop i).symm.dvd_of_dvd_mul_right hdvd_diff
      obtain ⟨q, hq⟩ := hdvd_z
      have hni : (n : ℤ) ≤ (p i : ℤ) := Int.ofNat_le.mpr (hn_le i)
      have hlt1 : -(p i : ℤ) < z₁ - z₂ := by linarith [hz₁.1.1, hz₂.1.2]
      have hlt2 : z₁ - z₂ < (p i : ℤ) := by linarith [hz₁.1.2, hz₂.1.1]
      have hpi_zpos : (0 : ℤ) < (p i : ℤ) := Int.ofNat_lt.mpr hpi_pos
      have hq0 : q = 0 := by nlinarith
      subst hq0
      linarith
    have himg_sub : (bad i).image (coeff i) ⊆ Finset.Icc 1 (p i) \ B i := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_filter] at hz
      rw [Finset.mem_sdiff, Finset.mem_Icc]
      dsimp only [coeff]
      have hlt : (z * cStar i - 1).natMod (p i) < p i := Int.natMod_lt hpi_pos.ne'
      exact ⟨⟨by omega, by omega⟩, hz.2⟩
    have hcard_le : (bad i).card ≤ p i - (B i).card := by
      calc (bad i).card
          = ((bad i).image (coeff i)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (p i) \ B i).card := Finset.card_le_card himg_sub
        _ = (Finset.Icc 1 (p i)).card - (B i).card := Finset.card_sdiff_of_subset (hB_sub i)
        _ = p i - (B i).card := by simp [Nat.card_Icc]
    have hcast_le : ((bad i).card : ℝ) ≤ (p i : ℝ) - ((B i).card : ℝ) := by
      have hB_le : (B i).card ≤ p i := by
        simpa [Nat.card_Icc] using Finset.card_le_card (hB_sub i)
      exact_mod_cast hcard_le
    linarith [hB_card i]
  have hunion_lt : ((Finset.univ.biUnion bad).card : ℝ) < (I.card : ℝ) := by
    have hI_card : I.card = n := by
      dsimp only [I]
      rw [Int.card_Ico]
      omega
    have hsum_le : ((Finset.univ.biUnion bad).card : ℝ) ≤ ∑ i, ((bad i).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum_eps : ∑ i, ((bad i).card : ℝ) ≤ ε * ∑ i, (p i : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ hbad_card i
    rw [hI_card]
    linarith
  have hsdiff_nonempty : (I \ Finset.univ.biUnion bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : I ⊆ Finset.univ.biUnion bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : (I.card : ℝ) ≤ ((Finset.univ.biUnion bad).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    linarith
  obtain ⟨z, hz⟩ := hsdiff_nonempty
  rw [Finset.mem_sdiff, Finset.mem_biUnion] at hz
  refine ⟨z, hz.1, fun i ↦ coeff i z, ?_, ?_⟩
  · intro i
    by_contra hnot
    exact hz.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hz.1, hnot⟩⟩
  · rw [eq_comm, ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd]
    have hdvd_single : ∀ j : Fin r, (p j : ℤ) ∣ z - ∑ i, (coeff i z : ℤ) * w i := by
      intro j
      have hpj_pos : 0 < p j := (hp j).pos
      have hterm_j : (p j : ℤ) ∣ z - (coeff j z : ℤ) * w j := by
        have hmod : ((coeff j z : ℤ)) ≡ z * cStar j [ZMOD (p j : ℤ)] := by
          dsimp only [coeff]
          have h2 := (natMod_modEq (z * cStar j - 1) hpj_pos).add_right 1
          simpa [Nat.cast_add, Nat.cast_one] using h2
        rw [Int.modEq_iff_dvd] at hmod
        obtain ⟨q₁, hq₁⟩ := hmod
        obtain ⟨q₂, hq₂⟩ := hcStar_dvd j
        refine ⟨-z * q₂ + w j * q₁, ?_⟩
        linear_combination -z * hq₂ + w j * hq₁
      have hsum_split : ∑ i, (coeff i z : ℤ) * w i =
          (coeff j z : ℤ) * w j + ∑ i ∈ Finset.univ.erase j, (coeff i z : ℤ) * w i :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
      have hdvd_other : (p j : ℤ) ∣ ∑ i ∈ Finset.univ.erase j, (coeff i z : ℤ) * w i := by
        refine Finset.dvd_sum fun i hi ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        exact dvd_mul_of_dvd_right (hcrt i j hij) _
      have heq_sub : z - ∑ i, (coeff i z : ℤ) * w i =
          (z - (coeff j z : ℤ) * w j) - ∑ i ∈ Finset.univ.erase j, (coeff i z : ℤ) * w i := by
        linarith [hsum_split]
      rw [heq_sub]
      exact dvd_sub hterm_j hdvd_other
    have hprod_dvd : ∀ s : Finset (Fin r), (∏ j ∈ s, p j) ∣
        ((z - ∑ i, (coeff i z : ℤ) * w i).natAbs) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha]
        have hcop_at : Nat.Coprime (p a) (∏ j ∈ t, p j) := by
          refine Nat.Coprime.prod_right fun j hj ↦ ?_
          exact (Nat.coprime_primes (hp a) (hp j)).mpr (fun h ↦ ha (hp_inj h ▸ hj))
        exact hcop_at.mul_dvd_of_dvd_of_dvd (Int.ofNat_dvd_left.mp (hdvd_single a)) ih
    have hdvd_z : ((∏ j, p j : ℕ) : ℤ) ∣ z - ∑ i, (coeff i z : ℤ) * w i :=
      Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (hprod_dvd Finset.univ))
    obtain ⟨q, hq⟩ := hdvd_z
    refine ⟨-q, ?_⟩
    linarith

/-! ### Constructing CRT Weights and Interval Solutions in $[0, M)$ -/

private lemma exists_crt_weights_for_primes {r : ℕ} {p : Fin r → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime) {Q : ℕ}
    (hQ_cop : ∀ i, Nat.Coprime Q (p i)) :
    ∃ w : Fin r → ℤ,
      (∀ i j, i ≠ j → ((p j : ℤ) ∣ w i)) ∧
      (∀ i, IsCoprime (w i) (p i)) ∧
      (∀ i, ((p i : ℤ) ∣ (Q : ℤ) * w i - 1)) := by
  have hex : ∀ i, ∃ wi : ℤ,
      (∀ j, i ≠ j → ((p j : ℤ) ∣ wi)) ∧
      IsCoprime wi (p i) ∧
      ((p i : ℤ) ∣ (Q : ℤ) * wi - 1) := by
    intro i
    let P_other : ℤ := ∏ j ∈ Finset.univ.erase i, (p j : ℤ)
    have hcop_P : Nat.Coprime (p i) (Q * ∏ j ∈ Finset.univ.erase i, p j) := by
      refine Nat.Coprime.mul_right (hQ_cop i).symm ?_
      refine Nat.Coprime.prod_right fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun h ↦ hij (hp_inj h))
    have hcop_int : IsCoprime (p i : ℤ) ((Q : ℤ) * P_other) := by
      have h := Nat.isCoprime_iff_coprime.mpr hcop_P
      simpa [P_other, Nat.cast_mul, Nat.cast_prod] using h
    obtain ⟨a, b, hab⟩ := hcop_int
    refine ⟨b * P_other, ?_, ?_, ?_⟩
    · intro j hij
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hj_mem) b
    · refine ⟨(Q : ℤ), a, ?_⟩
      linarith
    · refine ⟨-a, ?_⟩
      linarith
  choose w hw_div hw_cop hw_inv using hex
  exact ⟨w, hw_div, hw_cop, hw_inv⟩

private lemma exists_multiple_in_nat_interval {P Q n L₀ : ℕ} (hQ : 0 < Q)
    {z : ℤ} (hz : z ∈ Finset.Ico (((L₀ + Q - 1) / Q : ℕ) : ℤ)
      ((((L₀ + Q - 1) / Q : ℕ) : ℤ) + (n : ℤ))) :
    ∃ x : ℕ, L₀ ≤ x ∧ x < L₀ + n * Q ∧ Q ∣ x ∧ ((x / Q : ℕ) : ℤ) ≡ z [ZMOD (P : ℤ)] := by
  have hz_nn : 0 ≤ z := by
    rw [Finset.mem_Ico] at hz
    have h0 : (0 : ℤ) ≤ (((L₀ + Q - 1) / Q : ℕ) : ℤ) := Int.natCast_nonneg _
    linarith
  let t : ℕ := z.toNat
  have ht_eq : (t : ℤ) = z := Int.toNat_of_nonneg hz_nn
  rw [Finset.mem_Ico, ← ht_eq] at hz
  have ht_lo : (L₀ + Q - 1) / Q ≤ t := Int.ofNat_le.mp hz.1
  have ht_hi : t < (L₀ + Q - 1) / Q + n := Int.ofNat_lt.mp hz.2
  have hx_lo : L₀ ≤ t * Q := by
    have h1 : (L₀ + Q - 1) / Q * Q ≤ t * Q := Nat.mul_le_mul_right Q ht_lo
    have h2 : L₀ ≤ (L₀ + Q - 1) / Q * Q := by
      have hdiv := Nat.div_add_mod (L₀ + Q - 1) Q
      have hcomm : Q * ((L₀ + Q - 1) / Q) = (L₀ + Q - 1) / Q * Q := mul_comm _ _
      have hmod := Nat.mod_lt (L₀ + Q - 1) hQ
      omega
    exact h2.trans h1
  have hx_hi : t * Q < L₀ + n * Q := by
    have h1 : (t + 1) * Q ≤ ((L₀ + Q - 1) / Q + n) * Q := Nat.mul_le_mul_right Q ht_hi
    have h2 : (L₀ + Q - 1) / Q * Q ≤ L₀ + Q - 1 := Nat.div_mul_le_self _ Q
    have h3 : ((L₀ + Q - 1) / Q + n) * Q = (L₀ + Q - 1) / Q * Q + n * Q := by ring
    have h4 : (t + 1) * Q = t * Q + Q := by ring
    have h5 : (L₀ + Q - 1) / Q * Q + n * Q ≤ L₀ + Q - 1 + n * Q := Nat.add_le_add_right h2 _
    omega
  refine ⟨t * Q, hx_lo, hx_hi, dvd_mul_left Q t, ?_⟩
  rw [Nat.mul_div_cancel t hQ, ht_eq]

private lemma dvd_lcmUpto {d k : ℕ} (hd : 1 ≤ d) (hdk : d ≤ k) : d ∣ Nat.lcmUpto k := by
  rw [← Nat.factorization_le_iff_dvd (by omega) (Nat.lcmUpto_pos k).ne']
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_lcmUpto k hp]
    by_cases h0 : d.factorization p = 0
    · omega
    · have hdvd : p ^ d.factorization p ∣ d := Nat.ordProj_dvd d p
      have hle_k : p ^ d.factorization p ≤ k := (Nat.le_of_dvd (by omega) hdvd).trans hdk
      exact (Nat.le_log_iff_pow_le hp.one_lt (by omega)).mpr hle_k
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Existence of $y = y_{\vec{b}}$ in any subinterval of $[0, M)$ of length
$n \cdot (M / (p_1 p_2))$ given two distinct primes $p_1, p_2 \in (\sqrt{k}, k]$ and
$n \le \min(p_1, p_2)$ with $\frac{1}{20}(p_1 + p_2) < n$ (`main.tex`, lines 203–210). -/
theorem exists_crt_upper_in_interval {k p₁ p₂ n L₀ : ℕ} (hk : 4 ≤ k)
    (hp₁_prime : p₁.Prime) (hp₂_prime : p₂.Prime) (hp_ne : p₁ ≠ p₂)
    (hp₁_lo : k.sqrt < p₁) (hp₁_hi : p₁ ≤ k)
    (hp₂_lo : k.sqrt < p₂) (hp₂_hi : p₂ ≤ k)
    (hB₁_size : (1 - (1 / 20 : ℝ)) * (p₁ : ℝ) ≤ ((p₁ - (p₁ - k % p₁) + 1 : ℕ) : ℝ))
    (hB₂_size : (1 - (1 / 20 : ℝ)) * (p₂ : ℝ) ≤ ((p₂ - (p₂ - k % p₂) + 1 : ℕ) : ℝ))
    (hn_gt : (1 / 20 : ℝ) * ((p₁ : ℝ) + (p₂ : ℝ)) < (n : ℝ))
    (hn_le₁ : n ≤ p₁) (hn_le₂ : n ≤ p₂)
    (hhi : L₀ + n * (Nat.lcmUpto k / (p₁ * p₂)) ≤ Nat.lcmUpto k) :
    ∃ y : ℕ, L₀ ≤ y ∧ y < L₀ + n * (Nat.lcmUpto k / (p₁ * p₂)) ∧
      y % smallPrimePowProd k = 0 ∧
      ∀ p : ℕ, k.sqrt < p → p ≤ k → p.Prime → y % p = 0 ∨ p - k % p ≤ y % p := by
  let M := Nat.lcmUpto k
  let P := p₁ * p₂
  let Q := M / P
  have hP_pos : 0 < P := mul_pos hp₁_prime.pos hp₂_prime.pos
  have hp₁_dvd_M : p₁ ∣ M := dvd_lcmUpto hp₁_prime.pos hp₁_hi
  have hp₂_dvd_M : p₂ ∣ M := dvd_lcmUpto hp₂_prime.pos hp₂_hi
  have hP_dvd_M : P ∣ M :=
    ((Nat.coprime_primes hp₁_prime hp₂_prime).mpr hp_ne).mul_dvd_of_dvd_of_dvd hp₁_dvd_M hp₂_dvd_M
  have hMPQ : M = P * Q := (Nat.mul_div_cancel' hP_dvd_M).symm
  have hQ_pos : 0 < Q := Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos k) hP_dvd_M) hP_pos
  have hQ_cop : ∀ p : ℕ, p.Prime → k.sqrt < p → p ∣ P → Nat.Coprime Q p := by
    intro p hp hplo hp_dvd_P
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    have hp2_dvd : p ^ 2 ∣ M := by
      calc p ^ 2 = p * p := pow_two p
        _ ∣ P * Q := Nat.mul_dvd_mul hp_dvd_P hdvd
        _ = M := hMPQ.symm
    have hp2_le : p ^ 2 ≤ k :=
      (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_pos k).ne').mp hp2_dvd |>
        fun h ↦ (Nat.pow_le_pow_right hp.pos (by rwa [Nat.factorization_lcmUpto k hp] at h)).trans
          (Nat.pow_log_le_self p (by omega))
    have hk_lt : k < p ^ 2 := by rw [pow_two]; exact Nat.sqrt_lt.mp hplo
    exact absurd hp2_le (not_le_of_gt hk_lt)
  let pVec : Fin 2 → ℕ := ![p₁, p₂]
  have hpVec_inj : Function.Injective pVec := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [pVec]
  have hpVec_prime : ∀ i, (pVec i).Prime := by
    intro i
    fin_cases i
    · exact hp₁_prime
    · exact hp₂_prime
  have hQ_cop_vec : ∀ i, Nat.Coprime Q (pVec i) := by
    intro i
    fin_cases i
    · exact hQ_cop p₁ hp₁_prime hp₁_lo (dvd_mul_right p₁ p₂)
    · exact hQ_cop p₂ hp₂_prime hp₂_lo (dvd_mul_left p₂ p₁)
  obtain ⟨w, hw_div, hw_cop, hw_inv⟩ :=
    exists_crt_weights_for_primes hpVec_inj hpVec_prime hQ_cop_vec
  let B : Fin 2 → Finset ℕ := ![Finset.Icc (p₁ - k % p₁) p₁, Finset.Icc (p₂ - k % p₂) p₂]
  have hB_sub : ∀ i, B i ⊆ Finset.Icc 1 (pVec i) := by
    intro i
    fin_cases i
    · refine Finset.Icc_subset_Icc ?_ le_rfl
      have := Nat.mod_lt k hp₁_prime.pos
      omega
    · refine Finset.Icc_subset_Icc ?_ le_rfl
      have := Nat.mod_lt k hp₂_prime.pos
      omega
  have hB_card : ∀ i, (1 - (1 / 20 : ℝ)) * (pVec i : ℝ) ≤ ((B i).card : ℝ) := by
    intro i
    fin_cases i
    · change (1 - (1 / 20 : ℝ)) * (p₁ : ℝ) ≤ ((Finset.Icc (p₁ - k % p₁) p₁).card : ℝ)
      have hsub : p₁ + 1 - (p₁ - k % p₁) = p₁ - (p₁ - k % p₁) + 1 := by omega
      rw [Nat.card_Icc, hsub]
      exact hB₁_size
    · change (1 - (1 / 20 : ℝ)) * (p₂ : ℝ) ≤ ((Finset.Icc (p₂ - k % p₂) p₂).card : ℝ)
      have hsub : p₂ + 1 - (p₂ - k % p₂) = p₂ - (p₂ - k % p₂) + 1 := by omega
      rw [Nat.card_Icc, hsub]
      exact hB₂_size
  have hn_le_vec : ∀ i, n ≤ pVec i := by
    intro i
    fin_cases i
    · exact hn_le₁
    · exact hn_le₂
  obtain ⟨z, hz, c, hcB, heq⟩ := crt_combination_in_interval hpVec_inj hpVec_prime hw_div hw_cop
    hB_sub hB_card (by simpa [Fin.sum_univ_two, pVec] using hn_gt)
    hn_le_vec
    (((L₀ + Q - 1) / Q : ℕ) : ℤ)
  obtain ⟨y, hy_lo, hy_hi, hQ_dvd_y, hyQ_congr⟩ :=
    exists_multiple_in_nat_interval (P := P) hQ_pos hz
  refine ⟨y, hy_lo, hy_hi, ?_, ?_⟩
  · have hm_dvd_Q : smallPrimePowProd k ∣ Q := by
      have hm_dvd_M : smallPrimePowProd k ∣ M := smallPrimePowProd_dvd_lcmUpto k
      have hm_cop_P : Nat.Coprime (smallPrimePowProd k) P := by
        refine Nat.Coprime.mul_right ?_ ?_
        · rw [Nat.coprime_comm, hp₁_prime.coprime_iff_not_dvd]
          intro hdvd
          have hfact := factorization_smallPrimePowProd (k := k) hp₁_prime
          simp only [not_le_of_gt hp₁_lo, ↓reduceIte] at hfact
          have := (hp₁_prime.pow_dvd_iff_le_factorization (k := 1)
            (smallPrimePowProd_pos k).ne').mp (by simpa using hdvd)
          omega
        · rw [Nat.coprime_comm, hp₂_prime.coprime_iff_not_dvd]
          intro hdvd
          have hfact := factorization_smallPrimePowProd (k := k) hp₂_prime
          simp only [not_le_of_gt hp₂_lo, ↓reduceIte] at hfact
          have := (hp₂_prime.pow_dvd_iff_le_factorization (k := 1)
            (smallPrimePowProd_pos k).ne').mp (by simpa using hdvd)
          omega
      rw [hMPQ] at hm_dvd_M
      exact hm_cop_P.dvd_of_dvd_mul_left hm_dvd_M
    exact Nat.dvd_iff_mod_eq_zero.mp (dvd_trans hm_dvd_Q hQ_dvd_y)
  · intro p hplo hphi hp
    have hprod_eq : ∏ i : Fin 2, pVec i = P := by simp [Fin.prod_univ_two, pVec, P]
    rw [hprod_eq] at heq
    have hcoord_mod : ∀ i : Fin 2, (y % (pVec i) : ℕ) = (c i) % (pVec i) := by
      intro i
      have hpi_dvd_P : pVec i ∣ P := by
        rw [← hprod_eq]
        exact Finset.dvd_prod_of_mem pVec (Finset.mem_univ i)
      have hzP : ((y / Q : ℕ) : ℤ) ≡ ∑ j, (c j : ℤ) * w j [ZMOD (P : ℤ)] :=
        hyQ_congr.trans ((ZMod.intCast_eq_intCast_iff _ _ _).mp heq.symm)
      have h1 : ((y / Q : ℕ) : ℤ) ≡ ∑ j, (c j : ℤ) * w j [ZMOD (pVec i : ℤ)] :=
        hzP.of_dvd (Int.ofNat_dvd.mpr hpi_dvd_P)
      have hy_eq : y = Q * (y / Q) := (Nat.mul_div_cancel' hQ_dvd_y).symm
      have h2 : (y : ℤ) ≡ (Q : ℤ) * ∑ j, (c j : ℤ) * w j [ZMOD (pVec i : ℤ)] := by
        calc (y : ℤ) = (Q : ℤ) * ((y / Q : ℕ) : ℤ) := by exact_mod_cast hy_eq
          _ ≡ (Q : ℤ) * ∑ j, (c j : ℤ) * w j [ZMOD (pVec i : ℤ)] := h1.mul_left _
      have h3 : (Q : ℤ) * ∑ j, (c j : ℤ) * w j ≡ (c i : ℤ) [ZMOD (pVec i : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have hsum_split : ((c i : ℤ) * w i + ∑ j ∈ Finset.univ.erase i, (c j : ℤ) * w j) -
            ∑ j, (c j : ℤ) * w j = 0 := by
          rw [Finset.add_sum_erase (Finset.univ : Finset (Fin 2)) (fun j ↦ (c j : ℤ) * w j)
            (Finset.mem_univ i), sub_self]
        obtain ⟨r_i, hr_i⟩ := hw_inv i
        have hdvd_rest : (pVec i : ℤ) ∣ ∑ j ∈ Finset.univ.erase i, (c j : ℤ) * w j := by
          refine Finset.dvd_sum fun j hj ↦ ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          exact dvd_mul_of_dvd_right (hw_div j i hji) _
        obtain ⟨r_rest, hr_rest⟩ := hdvd_rest
        refine ⟨-(c i : ℤ) * r_i - (Q : ℤ) * r_rest, ?_⟩
        linear_combination (Q : ℤ) * hsum_split - (c i : ℤ) * hr_i - (Q : ℤ) * hr_rest
      have h4 := Int.natCast_modEq_iff.mp (h2.trans h3)
      simpa [Nat.ModEq] using h4
    by_cases hp1 : p = p₁
    · subst hp1
      have hmem : c 0 ∈ Finset.Icc (p - k % p) p := hcB 0
      rw [Finset.mem_Icc] at hmem
      have hmod_eq : y % p = (c 0) % p := hcoord_mod 0
      by_cases hcp : c 0 = p
      · left; rw [hmod_eq, hcp, Nat.mod_self]
      · right
        have hc0_lt : c 0 < p := Nat.lt_of_le_of_ne hmem.2 hcp
        rw [hmod_eq, Nat.mod_eq_of_lt hc0_lt]
        exact hmem.1
    · by_cases hp2 : p = p₂
      · subst hp2
        have hmem : c 1 ∈ Finset.Icc (p - k % p) p := hcB 1
        rw [Finset.mem_Icc] at hmem
        have hmod_eq : y % p = (c 1) % p := hcoord_mod 1
        by_cases hcp : c 1 = p
        · left; rw [hmod_eq, hcp, Nat.mod_self]
        · right
          have hc1_lt : c 1 < p := Nat.lt_of_le_of_ne hmem.2 hcp
          rw [hmod_eq, Nat.mod_eq_of_lt hc1_lt]
          exact hmem.1
      · left
        have hp_dvd_Q : p ∣ Q := by
          have hp_dvd_M : p ∣ M := dvd_lcmUpto hp.pos hphi
          have hp_cop_P : Nat.Coprime p P :=
            ((Nat.coprime_primes hp hp₁_prime).mpr hp1).mul_right
              ((Nat.coprime_primes hp hp₂_prime).mpr hp2)
          rw [hMPQ] at hp_dvd_M
          exact hp_cop_P.dvd_of_dvd_mul_left hp_dvd_M
        exact Nat.dvd_iff_mod_eq_zero.mp (dvd_trans hp_dvd_Q hQ_dvd_y)

/-- Existence of $x = x_{\vec{a}}$ in any subinterval of $[0, M)$ of length
$n \cdot (M / (q_1 q_2 q_3))$ given three distinct primes $q_1, q_2, q_3 \in (\sqrt{k}, k)$ and
$n \le \min(q_1, q_2, q_3)$ with $\frac{1}{20}(q_1 + q_2 + q_3) < n$ (`main.tex`, line 212). -/
theorem exists_crt_lower_in_interval {k q₁ q₂ q₃ n L₀ : ℕ} (hk : 4 ≤ k) (hL₀ : 1 ≤ L₀)
    (hq₁_prime : q₁.Prime) (hq₂_prime : q₂.Prime) (hq₃_prime : q₃.Prime)
    (hq₁₂ : q₁ ≠ q₂) (hq₁₃ : q₁ ≠ q₃) (hq₂₃ : q₂ ≠ q₃)
    (hq₁_lo : k.sqrt < q₁) (hq₁_half : k / 2 < q₁) (hq₁_hi : q₁ < k)
    (hq₂_lo : k.sqrt < q₂) (hq₂_half : k / 2 < q₂) (hq₂_hi : q₂ < k)
    (hq₃_lo : k.sqrt < q₃) (hq₃_half : k / 2 < q₃) (hq₃_hi : q₃ < k)
    (hA₁_size : (1 - (1 / 20 : ℝ)) * (q₁ : ℝ) ≤ ((q₁ - k % q₁ : ℕ) : ℝ))
    (hA₂_size : (1 - (1 / 20 : ℝ)) * (q₂ : ℝ) ≤ ((q₂ - k % q₂ : ℕ) : ℝ))
    (hA₃_size : (1 - (1 / 20 : ℝ)) * (q₃ : ℝ) ≤ ((q₃ - k % q₃ : ℕ) : ℝ))
    (hn_gt : (1 / 20 : ℝ) * ((q₁ : ℝ) + (q₂ : ℝ) + (q₃ : ℝ)) < (n : ℝ))
    (hn_le₁ : n ≤ q₁) (hn_le₂ : n ≤ q₂) (hn_le₃ : n ≤ q₃)
    (hhi : L₀ + n * (Nat.lcmUpto k / (q₁ * q₂ * q₃)) ≤ Nat.lcmUpto k) :
    ∃ x : ℕ, L₀ ≤ x ∧ x < L₀ + n * (Nat.lcmUpto k / (q₁ * q₂ * q₃)) ∧
      x % smallPrimePowProd k = 1 % smallPrimePowProd k ∧
      ∀ p : ℕ, k.sqrt < p → p ≤ k → p.Prime → 1 ≤ x % p ∧ x % p ≤ p - k % p := by
  let M := Nat.lcmUpto k
  let P := q₁ * q₂ * q₃
  let Q := M / P
  have hP_pos : 0 < P := mul_pos (mul_pos hq₁_prime.pos hq₂_prime.pos) hq₃_prime.pos
  have hq₁_dvd : q₁ ∣ M := dvd_lcmUpto hq₁_prime.pos hq₁_hi.le
  have hq₂_dvd : q₂ ∣ M := dvd_lcmUpto hq₂_prime.pos hq₂_hi.le
  have hq₃_dvd : q₃ ∣ M := dvd_lcmUpto hq₃_prime.pos hq₃_hi.le
  have hP_dvd_M : P ∣ M := by
    have h12 : Nat.Coprime (q₁ * q₂) q₃ :=
      ((Nat.coprime_primes hq₁_prime hq₃_prime).mpr hq₁₃).mul_left
        ((Nat.coprime_primes hq₂_prime hq₃_prime).mpr hq₂₃)
    exact h12.mul_dvd_of_dvd_of_dvd
      (((Nat.coprime_primes hq₁_prime hq₂_prime).mpr hq₁₂).mul_dvd_of_dvd_of_dvd hq₁_dvd hq₂_dvd)
      hq₃_dvd
  have hMPQ : M = P * Q := (Nat.mul_div_cancel' hP_dvd_M).symm
  have hQ_pos : 0 < Q := Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos k) hP_dvd_M) hP_pos
  have hQ_cop : ∀ p : ℕ, p.Prime → k.sqrt < p → p ∣ P → Nat.Coprime Q p := by
    intro p hp hplo hp_dvd_P
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    have hp2_dvd : p ^ 2 ∣ M := by
      calc p ^ 2 = p * p := pow_two p
        _ ∣ P * Q := Nat.mul_dvd_mul hp_dvd_P hdvd
        _ = M := hMPQ.symm
    have hp2_le : p ^ 2 ≤ k :=
      (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_pos k).ne').mp hp2_dvd |>
        fun h ↦ (Nat.pow_le_pow_right hp.pos (by rwa [Nat.factorization_lcmUpto k hp] at h)).trans
          (Nat.pow_log_le_self p (by omega))
    have hk_lt : k < p ^ 2 := by rw [pow_two]; exact Nat.sqrt_lt.mp hplo
    exact absurd hp2_le (not_le_of_gt hk_lt)
  let qVec : Fin 3 → ℕ := ![q₁, q₂, q₃]
  have hqVec_inj : Function.Injective qVec := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [qVec]
  have hqVec_prime : ∀ i, (qVec i).Prime := by
    intro i
    fin_cases i
    · exact hq₁_prime
    · exact hq₂_prime
    · exact hq₃_prime
  have hQ_cop_vec : ∀ i, Nat.Coprime Q (qVec i) := by
    intro i
    fin_cases i
    · exact hQ_cop q₁ hq₁_prime hq₁_lo (dvd_mul_of_dvd_left (dvd_mul_right q₁ q₂) q₃)
    · exact hQ_cop q₂ hq₂_prime hq₂_lo (dvd_mul_of_dvd_left (dvd_mul_left q₂ q₁) q₃)
    · exact hQ_cop q₃ hq₃_prime hq₃_lo (dvd_mul_left q₃ (q₁ * q₂))
  obtain ⟨w, hw_div, hw_cop, hw_inv⟩ :=
    exists_crt_weights_for_primes hqVec_inj hqVec_prime hQ_cop_vec
  let L₁ : ℕ := L₀ - 1
  have hL₁_hi : L₁ + n * Q ≤ M := by
    dsimp only [L₁, Q, M, P]
    omega
  have hn_le_vec : ∀ i, n ≤ qVec i := by
    intro i
    fin_cases i
    · exact hn_le₁
    · exact hn_le₂
    · exact hn_le₃
  obtain ⟨z, hz, c, hcA, heq⟩ := crt_combination_in_interval hqVec_inj hqVec_prime hw_div hw_cop
    (p := qVec) (w := w)
    (B := ![Finset.Icc 1 (q₁ - k % q₁), Finset.Icc 1 (q₂ - k % q₂), Finset.Icc 1 (q₃ - k % q₃)])
    (ε := 1 / 20) (n := n)
    (fun i ↦ by fin_cases i <;> exact Finset.Icc_subset_Icc_right (Nat.sub_le _ _))
    (fun i ↦ by
      fin_cases i
      · change (1 - (1 / 20 : ℝ)) * (q₁ : ℝ) ≤ ((Finset.Icc 1 (q₁ - k % q₁)).card : ℝ)
        rw [Nat.card_Icc]
        exact hA₁_size
      · change (1 - (1 / 20 : ℝ)) * (q₂ : ℝ) ≤ ((Finset.Icc 1 (q₂ - k % q₂)).card : ℝ)
        rw [Nat.card_Icc]
        exact hA₂_size
      · change (1 - (1 / 20 : ℝ)) * (q₃ : ℝ) ≤ ((Finset.Icc 1 (q₃ - k % q₃)).card : ℝ)
        rw [Nat.card_Icc]
        exact hA₃_size)
    (by simpa [Fin.sum_univ_three, qVec, add_assoc] using hn_gt)
    hn_le_vec
    ((((L₁ + Q - 1) / Q : ℕ) : ℤ) + ∑ i, w i)
  let z' : ℤ := z - ∑ i, w i
  have hz' : z' ∈ Finset.Ico (((L₁ + Q - 1) / Q : ℕ) : ℤ)
      ((((L₁ + Q - 1) / Q : ℕ) : ℤ) + (n : ℤ)) := by
    rw [Finset.mem_Ico] at hz ⊢
    dsimp only [z']
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨y₀, hy₀_lo, hy₀_hi, hQ_dvd_y₀, hy₀Q_congr⟩ :=
    exists_multiple_in_nat_interval (P := P) hQ_pos hz'
  refine ⟨y₀ + 1, ?_, ?_, ?_, ?_⟩
  · dsimp only [L₁] at hy₀_lo
    omega
  · dsimp only [L₁, Q, M, P] at hy₀_hi
    omega
  · have hm_dvd_Q : smallPrimePowProd k ∣ Q := by
      have hm_dvd_M : smallPrimePowProd k ∣ M := smallPrimePowProd_dvd_lcmUpto k
      have hm_cop_P : Nat.Coprime (smallPrimePowProd k) P := by
        refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_
        · rw [Nat.coprime_comm, hq₁_prime.coprime_iff_not_dvd]
          intro hdvd
          have hfact := factorization_smallPrimePowProd (k := k) hq₁_prime
          simp only [not_le_of_gt hq₁_lo, ↓reduceIte] at hfact
          have := (hq₁_prime.pow_dvd_iff_le_factorization (k := 1)
            (smallPrimePowProd_pos k).ne').mp (by simpa using hdvd)
          omega
        · rw [Nat.coprime_comm, hq₂_prime.coprime_iff_not_dvd]
          intro hdvd
          have hfact := factorization_smallPrimePowProd (k := k) hq₂_prime
          simp only [not_le_of_gt hq₂_lo, ↓reduceIte] at hfact
          have := (hq₂_prime.pow_dvd_iff_le_factorization (k := 1)
            (smallPrimePowProd_pos k).ne').mp (by simpa using hdvd)
          omega
        · rw [Nat.coprime_comm, hq₃_prime.coprime_iff_not_dvd]
          intro hdvd
          have hfact := factorization_smallPrimePowProd (k := k) hq₃_prime
          simp only [not_le_of_gt hq₃_lo, ↓reduceIte] at hfact
          have := (hq₃_prime.pow_dvd_iff_le_factorization (k := 1)
            (smallPrimePowProd_pos k).ne').mp (by simpa using hdvd)
          omega
      rw [hMPQ] at hm_dvd_M
      exact hm_cop_P.dvd_of_dvd_mul_left hm_dvd_M
    exact Nat.dvd_iff_mod_eq_zero.mp (dvd_trans hm_dvd_Q hQ_dvd_y₀) |> fun h ↦ by
      rw [Nat.add_mod, h, zero_add, Nat.mod_mod]
  · intro p hplo hphi hp
    have hprod_eq : ∏ i : Fin 3, qVec i = P := by simp [Fin.prod_univ_three, qVec, P, mul_assoc]
    rw [hprod_eq] at heq
    have hz'_congr : z' ≡ ∑ i, ((c i : ℤ) - 1) * w i [ZMOD (P : ℤ)] := by
      have hzP : z ≡ ∑ i, (c i : ℤ) * w i [ZMOD (P : ℤ)] :=
        (ZMod.intCast_eq_intCast_iff _ _ _).mp heq.symm
      dsimp only [z']
      have hsub := hzP.sub_right (∑ i, w i)
      convert hsub using 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hy₀Q_sum : ((y₀ / Q : ℕ) : ℤ) ≡ ∑ i, ((c i : ℤ) - 1) * w i [ZMOD (P : ℤ)] :=
      hy₀Q_congr.trans hz'_congr
    have hcoord_mod : ∀ i : Fin 3, ((y₀ + 1) % (qVec i) : ℕ) = (c i) % (qVec i) := by
      intro i
      have hqi_dvd_P : qVec i ∣ P := by
        rw [← hprod_eq]
        exact Finset.dvd_prod_of_mem qVec (Finset.mem_univ i)
      have h1 : ((y₀ / Q : ℕ) : ℤ) ≡ ∑ j, ((c j : ℤ) - 1) * w j [ZMOD (qVec i : ℤ)] :=
        hy₀Q_sum.of_dvd (Int.ofNat_dvd.mpr hqi_dvd_P)
      have hy₀_eq : y₀ = Q * (y₀ / Q) := (Nat.mul_div_cancel' hQ_dvd_y₀).symm
      have h2 : (y₀ : ℤ) ≡ (Q : ℤ) * ∑ j, ((c j : ℤ) - 1) * w j [ZMOD (qVec i : ℤ)] := by
        calc (y₀ : ℤ) = (Q : ℤ) * ((y₀ / Q : ℕ) : ℤ) := by exact_mod_cast hy₀_eq
          _ ≡ (Q : ℤ) * ∑ j, ((c j : ℤ) - 1) * w j [ZMOD (qVec i : ℤ)] := h1.mul_left _
      have h3 : (Q : ℤ) * ∑ j, ((c j : ℤ) - 1) * w j ≡ (c i : ℤ) - 1 [ZMOD (qVec i : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        have hsum_split : ∑ j, ((c j : ℤ) - 1) * w j =
            ((c i : ℤ) - 1) * w i + ∑ j ∈ Finset.univ.erase i, ((c j : ℤ) - 1) * w j :=
          (Finset.add_sum_erase (Finset.univ : Finset (Fin 3))
            (fun j ↦ ((c j : ℤ) - 1) * w j) (Finset.mem_univ i)).symm
        obtain ⟨r_i, hr_i⟩ := hw_inv i
        have hdvd_rest : (qVec i : ℤ) ∣ ∑ j ∈ Finset.univ.erase i, ((c j : ℤ) - 1) * w j := by
          refine Finset.dvd_sum fun j hj ↦ ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          exact dvd_mul_of_dvd_right (hw_div j i hji) _
        obtain ⟨r_rest, hr_rest⟩ := hdvd_rest
        refine ⟨-((c i : ℤ) - 1) * r_i - (Q : ℤ) * r_rest, ?_⟩
        linear_combination -(Q : ℤ) * hsum_split - ((c i : ℤ) - 1) * hr_i - (Q : ℤ) * hr_rest
      have h4 := (h2.trans h3).add_right 1
      have h5 : (((y₀ + 1 : ℕ) : ℤ)) ≡ ((c i : ℕ) : ℤ) [ZMOD (qVec i : ℤ)] := by
        simpa [Nat.cast_add, Nat.cast_one] using h4
      have h6 := Int.natCast_modEq_iff.mp h5
      simpa [Nat.ModEq] using h6
    have hk_mod_pos : ∀ q : ℕ, k / 2 < q → q < k → 0 < k % q := by
      intro q hq_half hq_hi
      have hdiv1 : k / q = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hdiv_eq := Nat.div_add_mod k q
      rw [hdiv1, mul_one] at hdiv_eq
      omega
    by_cases hq1 : p = q₁
    · subst hq1
      have hmem : c 0 ∈ Finset.Icc 1 (p - k % p) := hcA 0
      rw [Finset.mem_Icc] at hmem
      have hmod_eq : (y₀ + 1) % p = (c 0) % p := hcoord_mod 0
      have hmod_pos := hk_mod_pos p hq₁_half hq₁_hi
      have hc0_lt : c 0 < p := by omega
      rw [hmod_eq, Nat.mod_eq_of_lt hc0_lt]
      exact hmem
    · by_cases hq2 : p = q₂
      · subst hq2
        have hmem : c 1 ∈ Finset.Icc 1 (p - k % p) := hcA 1
        rw [Finset.mem_Icc] at hmem
        have hmod_eq : (y₀ + 1) % p = (c 1) % p := hcoord_mod 1
        have hmod_pos := hk_mod_pos p hq₂_half hq₂_hi
        have hc1_lt : c 1 < p := by omega
        rw [hmod_eq, Nat.mod_eq_of_lt hc1_lt]
        exact hmem
      · by_cases hq3 : p = q₃
        · subst hq3
          have hmem : c 2 ∈ Finset.Icc 1 (p - k % p) := hcA 2
          rw [Finset.mem_Icc] at hmem
          have hmod_eq : (y₀ + 1) % p = (c 2) % p := hcoord_mod 2
          have hmod_pos := hk_mod_pos p hq₃_half hq₃_hi
          have hc2_lt : c 2 < p := by omega
          rw [hmod_eq, Nat.mod_eq_of_lt hc2_lt]
          exact hmem
        · have hp_dvd_Q : p ∣ Q := by
            have hp_dvd_M : p ∣ M := dvd_lcmUpto hp.pos hphi
            have hp_cop_P : Nat.Coprime p P :=
              (((Nat.coprime_primes hp hq₁_prime).mpr hq1).mul_right
                ((Nat.coprime_primes hp hq₂_prime).mpr hq2)).mul_right
                ((Nat.coprime_primes hp hq₃_prime).mpr hq3)
            rw [hMPQ] at hp_dvd_M
            exact hp_cop_P.dvd_of_dvd_mul_left hp_dvd_M
          have hp_dvd_y₀ : p ∣ y₀ := dvd_trans hp_dvd_Q hQ_dvd_y₀
          have hmod1 : (y₀ + 1) % p = 1 := by
            rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hp_dvd_y₀, zero_add,
              Nat.mod_mod, Nat.mod_eq_of_lt hp.one_lt]
          have hmodk_lt : k % p < p := Nat.mod_lt k hp.pos
          omega

end Papers.arxiv_2410_09138
