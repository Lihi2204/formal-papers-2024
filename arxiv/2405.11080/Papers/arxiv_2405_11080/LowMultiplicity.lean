module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram Bogart, Seyed Amin Seyed Fakhari,
   "Unboundedness of irreducible decompositions of numerical semigroups", arXiv:2405.11080,
   https://arxiv.org/abs/2405.11080, DOI: https://doi.org/10.1080/00927872.2024.2409325.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11080.Defs

/-!
# Low-Multiplicity Numerical Semigroups and Prime-Square Specialization

This module proves the Frobenius rigidity lemma for irreducible over-semigroups of `S_{k,n}`, the
lower bound `d - 1` on the number of irreducible components of `S_{k,n}`, the proof-step
counterexample at `(k, d, n, i) = (3, 3, 8, 2)` and composite-multiplicity witness at
`(15, 3, 224)`, and the prime-square corollary yielding exact minimum decomposition number `p - 1`
for `⟨p, p ^ 2 + 1, …, p ^ 2 + p - 1⟩` from Tristram Bogart and Seyed Amin Seyed Fakhari,
*Unboundedness of irreducible decompositions of numerical semigroups* (`arXiv:2405.11080v1`,
Section 2), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2405.11080».numericalFrobenius_eq_of_irred_over_lowMultSemigroup`,
  `Papers.«arxiv-2405.11080».numericalFrobenius_eq_of_irred_over_lowMultSemigroup_of_le_minFac`:
  Frobenius rigidity of irreducible over-semigroups of `S_{k,n}` (for `1 ≤ i ≤ d - 1` and up to
  `d = k.minFac` when `k ≥ 3`).
- `Papers.«arxiv-2405.11080».card_ge_of_isIrreducibleDecomp_lowMultSemigroup`,
  `Papers.«arxiv-2405.11080».pred_minFac_le_irredDecompNumber_lowMultSemigroup`,
  `Papers.«arxiv-2405.11080».lowMultSemigroup_three_eight_proof_step_counterexample`,
  `Papers.«arxiv-2405.11080».lowMultSemigroup_fifteen_224_witness`: lower bound `d - 1` on every
  irreducible decomposition of `S_{k,n}`, proof-step counterexample at `(3, 3, 8, 2)`, and
  composite-`k` witness at `(15, 3, 224)`.
- `Papers.«arxiv-2405.11080».primeSquareSemigroup`,
  `Papers.«arxiv-2405.11080».primeSquareSemigroup_eq_closure_Icc`,
  `Papers.«arxiv-2405.11080».primeSquareSemigroup_eq_lowMultSemigroup`,
  `Papers.«arxiv-2405.11080».isNumericalSemigroup_primeSquareSemigroup`,
  `Papers.«arxiv-2405.11080».numericalFrobenius_primeSquareSemigroup`,
  `Papers.«arxiv-2405.11080».bigPseudoFrobenius_primeSquareSemigroup`,
  `Papers.«arxiv-2405.11080».irredDecompNumber_primeSquareSemigroup`,
  `Papers.«arxiv-2405.11080».isLeast_card_isIrreducibleDecomp_primeSquareSemigroup`,
  `Papers.«arxiv-2405.11080».exists_primeSquareSemigroup_irredDecompNumber_gt`: prime-square
  specialization `⟨p, p ^ 2 + 1, …, p ^ 2 + p - 1⟩` of exact decomposition number `p - 1` and
  unboundedness over primes.

## Source correspondence

Source file: `main.tex` (`arXiv:2405.11080v1`).

- `\label{irredgap}` (lines 283–296):
  `numericalFrobenius_eq_of_irred_over_lowMultSemigroup`,
  `numericalFrobenius_eq_of_irred_over_lowMultSemigroup_of_le_minFac`.
- `\label{thm:lowmultiplicity}` (lines 275–279, 300–302):
  `card_ge_of_isIrreducibleDecomp_lowMultSemigroup`,
  `pred_minFac_le_irredDecompNumber_lowMultSemigroup`,
  `lowMultSemigroup_three_eight_proof_step_counterexample`,
  `lowMultSemigroup_fifteen_224_witness`.
- `\label{sec:constructions}` (Corollary 2.4, lines 306–313):
  `primeSquareSemigroup`, `primeSquareSemigroup_def`, `primeSquareSemigroup_eq_closure_Icc`,
  `primeSquareSemigroup_eq_lowMultSemigroup`, `isNumericalSemigroup_primeSquareSemigroup`,
  `numericalFrobenius_primeSquareSemigroup`, `bigPseudoFrobenius_primeSquareSemigroup`,
  `irredDecompNumber_primeSquareSemigroup`,
  `isLeast_card_isIrreducibleDecomp_primeSquareSemigroup`,
  `exists_primeSquareSemigroup_irredDecompNumber_gt`.
-/

public section

namespace Papers.arxiv_2405_11080

open AddSubmonoid

/-! ### Frobenius rigidity of irreducible over-semigroups and decomposition lower bound -/

section IrredGapAndLowerBound

private lemma coprime_of_pos_of_lt_minFac {k a : ℕ} (ha_pos : 0 < a) (ha_lt : a < k.minFac) :
    a.Coprime k := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  let g := Nat.gcd a k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k ha_pos
  have hp_prime : g.minFac.Prime := Nat.minFac_prime hne
  have hp_a : g.minFac ∣ a := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left a k)
  have hp_k : g.minFac ∣ k := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right a k)
  have hle_a : g.minFac ≤ a := Nat.le_of_dvd ha_pos hp_a
  have hmin_le : k.minFac ≤ g.minFac := Nat.minFac_le_of_dvd hp_prime.two_le hp_k
  omega

/-- Sharp Frobenius rigidity up to `k.minFac`: if `k ≥ 3`, `n ≥ k ^ 2 - 1`, `I` is an irreducible
numerical semigroup containing `lowMultSemigroup k n`, and `i ∈ {1, …, k.minFac}` is such that
`n - i` is a gap of `I`, then `I.numericalFrobenius = n - i`. -/
theorem numericalFrobenius_eq_of_irred_over_lowMultSemigroup_of_le_minFac {k n i : ℕ}
    {I : AddSubmonoid ℕ} (hk : 3 ≤ k) (hn : k ^ 2 - 1 ≤ n)
    (hI : I.IsIrreducibleNumerical) (hsub : lowMultSemigroup k n ≤ I)
    (hi : i ∈ Set.Icc 1 k.minFac) (hgap : n - i ∈ I.numericalGaps) :
    I.numericalFrobenius = ((n - i : ℕ) : ℤ) := by
  have hd_le_k : k.minFac ≤ k := Nat.minFac_le (by omega)
  have hk_lt_n : k < n := by
    have hk2 : k + 2 ≤ k ^ 2 := by nlinarith
    omega
  rw [Set.mem_Icc] at hi
  have hnotMem : n - i ∉ I := (mem_numericalGaps I).mp hgap
  have hle_low : ((n - i : ℕ) : ℤ) ≤ I.numericalFrobenius :=
    le_numericalFrobenius_of_notMem hI.isNumericalSemigroup hnotMem
  have hS := isNumericalSemigroup_lowMultSemigroup (k := k) (n := n) (by omega)
  have hle_high : I.numericalFrobenius ≤ ((n - 1 : ℕ) : ℤ) :=
    (numericalFrobenius_anti hS hsub).trans
      (numericalFrobenius_lowMultSemigroup_le (by omega) (by omega))
  by_contra hne
  let f : ℕ := I.numericalFrobenius.toNat
  have hf_eq : I.numericalFrobenius = (f : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have hf_bounds : n - i < f ∧ f ≤ n - 1 := by omega
  let j : ℕ := n - f
  have hj_bounds : 1 ≤ j ∧ j < i := by omega
  have hf_nj : I.numericalFrobenius = ((n - j : ℕ) : ℤ) := by omega
  have h2ne : 2 * (n - i) ≠ n - j := by
    have hk2 : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    omega
  have hij_mem : i - j ∈ I := by
    have hsub_mem := sub_mem_of_isIrreducibleNumerical_nat hI hf_nj hnotMem h2ne
    rwa [show (n - j) - (n - i) = i - j by omega] at hsub_mem
  have hcop : (i - j).Coprime k :=
    coprime_of_pos_of_lt_minFac (by omega) (by omega)
  have hk_mem : k ∈ I :=
    hsub ((mem_lowMultSemigroup_iff (by omega)).mpr (Or.inl (dvd_refl k)))
  have hpair_le : AddSubmonoid.closure ({i - j, k} : Set ℕ) ≤ I := by
    rw [AddSubmonoid.closure_le]
    rintro x (hEq | hEq)
    · exact hEq ▸ hij_mem
    · exact hEq ▸ hk_mem
  have hpair_num : (AddSubmonoid.closure ({i - j, k} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_pair_iff (i - j) k).mpr hcop
  have hF_le :
      I.numericalFrobenius ≤ (AddSubmonoid.closure ({i - j, k} : Set ℕ)).numericalFrobenius :=
    numericalFrobenius_anti hpair_num hpair_le
  rw [numericalFrobenius_closure_pair hcop (by omega) (by omega), hf_nj] at hF_le
  have hij_le_k : i - j ≤ k - 1 := by omega
  have hnj_ge : k ^ 2 - k ≤ n - j := by omega
  have hmul_le : ((i - j : ℕ) : ℤ) * k ≤ ((k - 1 : ℕ) : ℤ) * k :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij_le_k) (by positivity)
  have hcontra : ((k ^ 2 - k : ℕ) : ℤ) ≤ ((k - 1 : ℕ) : ℤ) * k - 1 - k := by omega
  have hk_pos_sq : k ≤ k ^ 2 := by nlinarith
  rw [Nat.cast_sub hk_pos_sq, Nat.cast_sub (by omega : 1 ≤ k)] at hcontra
  push_cast at hcontra
  nlinarith

/-- If `k ≥ 2` has smallest prime divisor `d`, `n ≥ k ^ 2 - 1`, `I` is an irreducible numerical
semigroup containing `lowMultSemigroup k n`, and `i ∈ {1, …, d - 1}` is such that `n - i` is a gap
of `I`, then `I.numericalFrobenius = n - i`. -/
theorem numericalFrobenius_eq_of_irred_over_lowMultSemigroup {k d n i : ℕ} {I : AddSubmonoid ℕ}
    (hk : 2 ≤ k) (hd : IsLeast {p : ℕ | p.Prime ∧ p ∣ k} d) (hn : k ^ 2 - 1 ≤ n)
    (hI : I.IsIrreducibleNumerical) (hsub : lowMultSemigroup k n ≤ I)
    (hi : i ∈ Set.Icc 1 (d - 1)) (hgap : n - i ∈ I.numericalGaps) :
    I.numericalFrobenius = ((n - i : ℕ) : ℤ) := by
  have hd_eq : d = k.minFac := (isLeast_prime_dvd_iff_eq_minFac hk).mp hd
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have hd2 : d = 2 := hd_eq.trans Nat.prime_two.minFac_eq
    subst hd2
    have hi1 : i = 1 := by
      rw [Set.mem_Icc] at hi
      omega
    subst hi1
    apply le_antisymm
    · exact (numericalFrobenius_anti (isNumericalSemigroup_lowMultSemigroup le_rfl) hsub).trans
        (numericalFrobenius_lowMultSemigroup_le le_rfl (by omega))
    · exact le_numericalFrobenius_of_notMem hI.isNumericalSemigroup ((mem_numericalGaps I).mp hgap)
  · apply numericalFrobenius_eq_of_irred_over_lowMultSemigroup_of_le_minFac (by omega) hn
      hI hsub _ hgap
    rw [Set.mem_Icc] at hi ⊢
    omega

/-- If `k ≥ 2` has smallest prime divisor `d` and `n ≥ k ^ 2 - 1` satisfies `¬ k ∣ n - 1`, then
every finite irreducible decomposition of `lowMultSemigroup k n` has at least `d - 1` irreducible
components. -/
theorem card_ge_of_isIrreducibleDecomp_lowMultSemigroup {k d n : ℕ}
    {ℱ : Finset (AddSubmonoid ℕ)} (hk : 2 ≤ k) (hd : IsLeast {p : ℕ | p.Prime ∧ p ∣ k} d)
    (hn : k ^ 2 - 1 ≤ n) (hndvd : ¬ k ∣ n - 1)
    (hℱ : (lowMultSemigroup k n).IsIrreducibleDecomp ℱ) :
    d - 1 ≤ ℱ.card := by
  classical
  have hd_eq : d = k.minFac := (isLeast_prime_dvd_iff_eq_minFac hk).mp hd
  have hd_two : 2 ≤ d := hd.1.1.two_le
  have hd_le_k : d ≤ k := Nat.le_of_dvd (by omega) hd.1.2
  rcases eq_or_lt_of_le hd_two with rfl | hd3
  · have hne : lowMultSemigroup k n ≠ ⊤ := by
      intro htop
      have hF := numericalFrobenius_lowMultSemigroup hk hn hndvd
      rw [htop, numericalFrobenius_top] at hF
      omega
    exact (hℱ.nonempty_of_ne_top hne).card_pos
  · have hk3 : 3 ≤ k := by omega
    have hd_lt_n : d < n := by
      have hk2 : k + 2 ≤ k ^ 2 := by nlinarith
      omega
    let C : Finset ℕ := (Finset.Icc 1 d).filter (fun i ↦ ¬ k ∣ n - i)
    let B : Finset ℕ := (Finset.Icc 1 d).filter (fun i ↦ k ∣ n - i)
    have hBC : B.card + C.card = d := by
      have hsum := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 d)
        (fun i ↦ k ∣ n - i)
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hsum
    have hB_le : B.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hi₁ hi₂
      have hsub_dvd : ∀ {a b : ℕ}, 1 ≤ a → a < b → b ≤ d → k ∣ n - a → k ∣ n - b → False :=
        fun {a b} ha hab hbd ha_dvd hb_dvd ↦ by
          have hEq : n - b + (b - a) = n - a := by omega
          have hdvd_diff : k ∣ b - a := (Nat.dvd_add_iff_right hb_dvd).mpr (hEq ▸ ha_dvd)
          have hle_diff : k ≤ b - a := Nat.le_of_dvd (by omega) hdvd_diff
          omega
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact (hsub_dvd hi₁.1.1 hlt hi₂.1.2 hi₁.2 hi₂.2).elim
      · rfl
      · exact (hsub_dvd hi₂.1.1 hgt hi₁.1.2 hi₂.2 hi₁.2).elim
    let g : AddSubmonoid ℕ → ℕ := fun I ↦ n - I.numericalFrobenius.toNat
    have hC_sub : C ⊆ ℱ.image g := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_Icc] at hi
      have hnotS : n - i ∉ lowMultSemigroup k n := by
        rw [mem_lowMultSemigroup_iff (by omega)]
        rintro (hdvd | hle)
        · exact hi.2 hdvd
        · omega
      obtain ⟨I, hIℱ, hnotI⟩ := hℱ.exists_notMem hnotS
      have hFI : I.numericalFrobenius = ((n - i : ℕ) : ℤ) :=
        numericalFrobenius_eq_of_irred_over_lowMultSemigroup_of_le_minFac hk3 hn
          (hℱ.isIrreducibleNumerical hIℱ) (hℱ.le_of_mem hIℱ) ⟨hi.1.1, hd_eq ▸ hi.1.2⟩
          ((mem_numericalGaps I).mpr hnotI)
      refine Finset.mem_image.mpr ⟨I, hIℱ, ?_⟩
      dsimp only [g]
      rw [hFI, Int.toNat_natCast]
      omega
    have hC_le : C.card ≤ ℱ.card := (Finset.card_le_card hC_sub).trans Finset.card_image_le
    omega

/-- Minimum-component formulation: for `k ≥ 2` and `n ≥ k ^ 2 - 1` with `¬ k ∣ n - 1`,
`k.minFac - 1 ≤ (lowMultSemigroup k n).irredDecompNumber`. -/
theorem pred_minFac_le_irredDecompNumber_lowMultSemigroup {k n : ℕ} (hk : 2 ≤ k)
    (hn : k ^ 2 - 1 ≤ n) (hndvd : ¬ k ∣ n - 1) :
    k.minFac - 1 ≤ (lowMultSemigroup k n).irredDecompNumber :=
  (le_irredDecompNumber_iff (isNumericalSemigroup_lowMultSemigroup hk)).mpr fun _ hℱ ↦
    card_ge_of_isIrreducibleDecomp_lowMultSemigroup hk
      ((isLeast_prime_dvd_iff_eq_minFac hk).mpr rfl) hn hndvd hℱ

/-- Proof-step counterexample at `(k, d, n, i) = (3, 3, 8, 2)`: all hypotheses of the
low-multiplicity theorem hold and `2 ∈ [1, 3 - 1]`, yet `8 - 2 = 6` belongs to
`lowMultSemigroup 3 8` and therefore is not a gap of any irreducible component of
`lowMultSemigroup 3 8`. -/
theorem lowMultSemigroup_three_eight_proof_step_counterexample :
    2 ≤ 3 ∧
      IsLeast {p : ℕ | p.Prime ∧ p ∣ 3} 3 ∧
      3 ^ 2 - 1 ≤ 8 ∧
      ¬ (3 ∣ 8 - 1) ∧
      2 ∈ Set.Icc 1 (3 - 1) ∧
      (lowMultSemigroup 3 8).IsNumericalSemigroup ∧
      (∀ ℱ : Finset (AddSubmonoid ℕ),
        (lowMultSemigroup 3 8).IsIrreducibleDecomp ℱ →
          ¬ ∃ I ∈ ℱ, 8 - 2 ∈ I.numericalGaps) := by
  refine ⟨by omega, (isLeast_prime_dvd_iff_eq_minFac (by omega)).mpr Nat.prime_three.minFac_eq.symm,
    by omega, by omega, by simp, isNumericalSemigroup_lowMultSemigroup (by omega), ?_⟩
  rintro ℱ hℱ ⟨I, hIℱ, hgap⟩
  have h6 : 8 - 2 ∈ lowMultSemigroup 3 8 :=
    (mem_lowMultSemigroup_iff (by omega)).mpr (Or.inl ⟨2, rfl⟩)
  exact (mem_numericalGaps I).mp hgap (hℱ.le_of_mem hIℱ h6)

/-- Composite-multiplicity intended-domain witness `(k, d, n) = (15, 3, 224)`: `15` has smallest
prime divisor `3`, `224 ≥ 15 ^ 2 - 1` is not `1` modulo `15`, and every irreducible decomposition
of `lowMultSemigroup 15 224` has at least `2` components. -/
theorem lowMultSemigroup_fifteen_224_witness :
    2 ≤ 15 ∧
      IsLeast {p : ℕ | p.Prime ∧ p ∣ 15} 3 ∧
      15 ^ 2 - 1 ≤ 224 ∧
      ¬ (15 ∣ 224 - 1) ∧
      2 ≤ (lowMultSemigroup 15 224).irredDecompNumber := by
  have hisLeast3 : IsLeast {p : ℕ | p.Prime ∧ p ∣ 15} 3 := by
    refine ⟨⟨Nat.prime_three, ⟨5, by omega⟩⟩, fun p ⟨hp, hdvd⟩ ↦ ?_⟩
    have hp2 : 2 ≤ p := hp.two_le
    by_contra hlt
    have hp_eq : p = 2 := by omega
    rw [hp_eq] at hdvd
    omega
  have hmin15 : (15 : ℕ).minFac = 3 :=
    ((isLeast_prime_dvd_iff_eq_minFac (by omega)).mp hisLeast3).symm
  refine ⟨by omega, hisLeast3, by decide, by omega, ?_⟩
  have hle := pred_minFac_le_irredDecompNumber_lowMultSemigroup (k := 15) (n := 224)
    (by omega) (by decide) (by omega)
  rwa [hmin15] at hle

end IrredGapAndLowerBound

/-! ### Prime-square family and unboundedness of irreducible decompositions -/

section PrimeSquareFamily

/-- For `p : ℕ`, the prime-square semigroup `⟨p, p ^ 2 + 1, p ^ 2 + 2, …, p ^ 2 + p - 1⟩`. -/
def primeSquareSemigroup (p : ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure (insert p (Set.Ico (p ^ 2 + 1) (p ^ 2 + p)))

/-- Exact defining formula for `primeSquareSemigroup`. -/
theorem primeSquareSemigroup_def (p : ℕ) :
    primeSquareSemigroup p =
      AddSubmonoid.closure (insert p (Set.Ico (p ^ 2 + 1) (p ^ 2 + p))) := by rfl

/-- Closed-interval generator presentation
`primeSquareSemigroup p = ⟨p, p ^ 2 + 1, …, p ^ 2 + p - 1⟩` for `1 ≤ p`. -/
theorem primeSquareSemigroup_eq_closure_Icc {p : ℕ} (hp : 1 ≤ p) :
    primeSquareSemigroup p =
      AddSubmonoid.closure (insert p (Set.Icc (p ^ 2 + 1) (p ^ 2 + p - 1))) := by
  rw [primeSquareSemigroup_def]
  congr 2
  ext x
  simp only [Set.mem_Ico, Set.mem_Icc]
  omega

/-- For every `p > 0`, `primeSquareSemigroup p` coincides with `lowMultSemigroup p (p ^ 2)`. -/
theorem primeSquareSemigroup_eq_lowMultSemigroup {p : ℕ} (hp : 0 < p) :
    primeSquareSemigroup p = lowMultSemigroup p (p ^ 2) := by
  apply le_antisymm
  · rw [primeSquareSemigroup_def, lowMultSemigroup_def]
    exact AddSubmonoid.closure_mono
      (Set.insert_subset_insert (Set.Ico_subset_Ico_left (by omega)))
  · intro m hm
    rw [mem_lowMultSemigroup_iff hp] at hm
    rw [primeSquareSemigroup_def]
    have hp_mem : p ∈ AddSubmonoid.closure (insert p (Set.Ico (p ^ 2 + 1) (p ^ 2 + p))) :=
      AddSubmonoid.subset_closure (Set.mem_insert p _)
    rcases hm with ⟨q, rfl⟩ | hge
    · simpa only [smul_eq_mul, mul_comm] using nsmul_mem hp_mem q
    · let q := (m - p ^ 2) / p
      let r := (m - p ^ 2) % p
      have hr : r < p := Nat.mod_lt (m - p ^ 2) hp
      have hdiv : p * q + r = m - p ^ 2 := Nat.div_add_mod (m - p ^ 2) p
      have hdiv' : p * q + r + p ^ 2 = m := by omega
      rcases eq_or_ne r 0 with hr0 | hr0
      · have hm_eq : (p + q) • p = m := by
          simp only [smul_eq_mul]
          nlinarith
        exact hm_eq ▸ nsmul_mem hp_mem (p + q)
      · have hqk : q • p ∈ AddSubmonoid.closure (insert p (Set.Ico (p ^ 2 + 1) (p ^ 2 + p))) :=
          nsmul_mem hp_mem q
        have hpr : p ^ 2 + r ∈ AddSubmonoid.closure (insert p (Set.Ico (p ^ 2 + 1) (p ^ 2 + p))) :=
          AddSubmonoid.subset_closure (Set.mem_insert_of_mem p ⟨by omega, by omega⟩)
        have hm_eq : q • p + (p ^ 2 + r) = m := by
          simp only [smul_eq_mul]
          nlinarith
        exact hm_eq ▸ add_mem hqk hpr

private lemma not_dvd_sq_sub_one_of_prime {p : ℕ} (hp : p.Prime) : ¬ p ∣ p ^ 2 - 1 := by
  intro hdvd
  have hp2 : 4 ≤ p ^ 2 := by
    have := hp.two_le
    nlinarith
  have h1 : p ^ 2 - 1 + 1 = p ^ 2 := by omega
  have hEq : p ^ 2 - 1 + 1 = p * p := by rw [h1, sq]
  have hdvd1 : p ∣ 1 := (Nat.dvd_add_iff_right hdvd).mpr (hEq ▸ dvd_mul_right p p)
  have hle1 : p ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd1
  exact absurd hle1 (not_le.mpr hp.one_lt)

/-- For every prime `p`, `primeSquareSemigroup p` is a numerical semigroup. -/
theorem isNumericalSemigroup_primeSquareSemigroup {p : ℕ} (hp : p.Prime) :
    (primeSquareSemigroup p).IsNumericalSemigroup := by
  rw [primeSquareSemigroup_eq_lowMultSemigroup hp.pos]
  exact isNumericalSemigroup_lowMultSemigroup hp.two_le

/-- For every prime `p`, the Frobenius number of `primeSquareSemigroup p` is `p ^ 2 - 1`. -/
theorem numericalFrobenius_primeSquareSemigroup {p : ℕ} (hp : p.Prime) :
    (primeSquareSemigroup p).numericalFrobenius = ((p ^ 2 - 1 : ℕ) : ℤ) := by
  rw [primeSquareSemigroup_eq_lowMultSemigroup hp.pos]
  exact numericalFrobenius_lowMultSemigroup hp.two_le (by omega) (not_dvd_sq_sub_one_of_prime hp)

/-- For every prime `p`, the set of big pseudo-Frobenius numbers of `primeSquareSemigroup p` is the
`p - 1`-element interval `[p ^ 2 - p + 1, p ^ 2)`. -/
theorem bigPseudoFrobenius_primeSquareSemigroup {p : ℕ} (hp : p.Prime) :
    (primeSquareSemigroup p).bigPseudoFrobenius = Set.Ico (p ^ 2 - p + 1) (p ^ 2) := by
  have hp_two : 2 ≤ p := hp.two_le
  have hp_sq : p ≤ p ^ 2 := by nlinarith
  ext a
  rw [mem_bigPseudoFrobenius_iff, mem_pseudoFrobenius_natCast_iff,
    numericalFrobenius_primeSquareSemigroup hp, primeSquareSemigroup_eq_lowMultSemigroup hp.pos,
    Set.mem_Ico]
  constructor
  · rintro ⟨⟨ha_not, hadd⟩, -⟩
    rw [mem_lowMultSemigroup_iff hp.pos] at ha_not
    push Not at ha_not
    have hap : a + p ∈ lowMultSemigroup p (p ^ 2) :=
      hadd p ((mem_lowMultSemigroup_iff hp.pos).mpr (Or.inl (dvd_refl p))) hp.ne_zero
    rw [mem_lowMultSemigroup_iff hp.pos] at hap
    rcases hap with hdvd_ap | hge_ap
    · exact (ha_not.1 (Nat.dvd_add_self_right.mp hdvd_ap)).elim
    · have hne_ap : a + p ≠ p ^ 2 := by
        intro hEq
        have hdvd_sq : p ∣ a + p := by
          rw [hEq, sq]
          exact dvd_mul_right p p
        exact ha_not.1 (Nat.dvd_add_self_right.mp hdvd_sq)
      exact ⟨by omega, by omega⟩
  · rintro ⟨ha_ge, ha_lt⟩
    refine ⟨⟨?_, fun s hs hs0 ↦ ?_⟩, ?_⟩
    · rw [mem_lowMultSemigroup_iff hp.pos]
      rintro (⟨q, rfl⟩ | hge)
      · rcases le_or_gt p q with hle | hlt
        · nlinarith
        · have hq_le : q ≤ p - 1 := by omega
          have hmul_le : p * q ≤ p * (p - 1) := Nat.mul_le_mul_left p hq_le
          rw [Nat.mul_sub_left_distrib, mul_one, ← sq] at hmul_le
          omega
      · omega
    · rw [mem_lowMultSemigroup_iff hp.pos] at hs ⊢
      rcases hs with hdvd_s | hge_s
      · have hp_le_s : p ≤ s := Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) hdvd_s
        exact Or.inr (by omega)
      · exact Or.inr (by omega)
    · have hp_pos_sq : 1 ≤ p ^ 2 := by nlinarith
      rw [Nat.cast_sub hp_pos_sq]
      push_cast
      have ha_z : (p : ℤ) ^ 2 - p + 1 ≤ a := by
        have hsub : ((p ^ 2 - p + 1 : ℕ) : ℤ) ≤ a := by exact_mod_cast ha_ge
        rw [Nat.cast_add, Nat.cast_sub hp_sq] at hsub
        simpa using hsub
      nlinarith

/-- For every prime `p`, the minimum number of irreducible components in an irreducible
decomposition of `primeSquareSemigroup p` is `p - 1`. -/
theorem irredDecompNumber_primeSquareSemigroup {p : ℕ} (hp : p.Prime) :
    (primeSquareSemigroup p).irredDecompNumber = p - 1 := by
  have hp_two : 2 ≤ p := hp.two_le
  have hp_sq : p ≤ p ^ 2 := by nlinarith
  apply le_antisymm
  · let a : Fin (p - 1) → ℕ := fun i ↦ p ^ 2 - p + 1 + i.1
    have ha_range : Set.range a = (primeSquareSemigroup p).bigPseudoFrobenius := by
      rw [bigPseudoFrobenius_primeSquareSemigroup hp]
      ext x
      simp only [Set.mem_range, Set.mem_Ico, a]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨by omega, by omega⟩
      · intro hx
        refine ⟨⟨x - (p ^ 2 - p + 1), by omega⟩, ?_⟩
        dsimp only
        omega
    obtain ⟨ℱ, hℱ, hcard⟩ := exists_isIrreducibleDecomp_card_le_of_range_bigPseudoFrobenius
      (isNumericalSemigroup_primeSquareSemigroup hp) ha_range
    exact (irredDecompNumber_le_card hℱ).trans hcard
  · rw [primeSquareSemigroup_eq_lowMultSemigroup hp.pos]
    have hle := pred_minFac_le_irredDecompNumber_lowMultSemigroup hp.two_le (by omega)
      (not_dvd_sq_sub_one_of_prime hp)
    rwa [hp.minFac_eq] at hle

/-- Set-theoretic minimum form: for every prime `p`, `p - 1` is the least cardinality of a finite
irreducible decomposition of `primeSquareSemigroup p`. -/
theorem isLeast_card_isIrreducibleDecomp_primeSquareSemigroup {p : ℕ} (hp : p.Prime) :
    IsLeast {r : ℕ | ∃ ℱ : Finset (AddSubmonoid ℕ),
      (primeSquareSemigroup p).IsIrreducibleDecomp ℱ ∧ ℱ.card = r} (p - 1) := by
  have hS := isNumericalSemigroup_primeSquareSemigroup hp
  have hEq := irredDecompNumber_primeSquareSemigroup hp
  refine ⟨?_, fun _ ⟨ℱ, hℱ, hcard⟩ ↦ hEq ▸ hcard ▸ irredDecompNumber_le_card hℱ⟩
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isIrreducibleDecomp_card_eq hS
  exact ⟨ℱ, hℱ, hcard.trans hEq⟩

/-- The minimum number of components in an irreducible decomposition of `primeSquareSemigroup p` is
unbounded over primes `p`: for every `N : ℕ`, there exists a prime `p` with
`N < (primeSquareSemigroup p).irredDecompNumber`. -/
theorem exists_primeSquareSemigroup_irredDecompNumber_gt (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < (primeSquareSemigroup p).irredDecompNumber := by
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (N + 2)
  refine ⟨p, hp, ?_⟩
  rw [irredDecompNumber_primeSquareSemigroup hp]
  omega

end PrimeSquareFamily

end Papers.arxiv_2405_11080
