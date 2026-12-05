module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhixon Macías, "On self-homeomorphisms of
   the Macías space", arXiv:2411.06661v1, https://arxiv.org/abs/2411.06661. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06661.Preliminaries

/-!
# Coprime-Set Images and Characterization of Self-Homeomorphisms of `MaciasSpace`

This module formalizes the second half of Section 3 of Jhixon Macías, "On self-homeomorphisms of
the Macías space" (`arXiv:2411.06661v1`), under standard Lean axioms:

1. **Positive-integer prime-factor API**: `pnatPrimeFactors`, its membership characterization
   `mem_pnatPrimeFactors_iff`, positivity of `Nat.factorization` on prime factors
   (`factorization_pos_of_mem_pnatPrimeFactors`), and the prime-power factorization identity
   `prod_pnatPrimeFactors_pow_factorization`.
2. **Prime-power decomposition and coprime-set images**: every self-homeomorphism `h` of
   `MaciasSpace` satisfies `h '' MaciasSpace.sigma p = MaciasSpace.sigma (h ⟨p⟩).val`
   for primes `p` (`homeomorph_image_coprimeSet_prime`), decomposes `h ⟨n⟩` for `1 < n` into a
   product of powers of prime images `h ⟨p ^ γ p⟩` over `p ∈ pnatPrimeFactors n`
   (`homeomorph_of_one_lt` and `homeomorph_of_one_lt_list`), satisfies
   `h '' MaciasSpace.sigma n = MaciasSpace.sigma (h ⟨n⟩).val` for all `n : ℕ+`
   (`homeomorph_image_coprimeSet`), and respects multiplicative coprime sets
   (`homeomorph_image_coprimeSet_mul`).
3. **Characterization of self-homeomorphisms and transposition counterexample**: a bijection
   `h : MaciasSpace ≃ MaciasSpace` is a homeomorphism if and only if
   `h '' MaciasSpace.sigma n = MaciasSpace.sigma (h ⟨n⟩).val` for all `n : ℕ+`
   (`isHomeomorph_iff_image_coprimeSet`, bundled as `homeomorphOfImageCoprimeSet`), and the
   transposition `swapTwoThreeEquiv` swapping `2` and `3` is neither continuous
   (`not_continuous_swapTwoThree`) nor induced by a self-homeomorphism
   (`not_exists_homeomorph_swapTwoThree`).

## Main declarations

- `Papers.arxiv_2411_06661.pnatPrimeFactors`,
  `Papers.arxiv_2411_06661.pnatPrimeFactors_def`,
  `Papers.arxiv_2411_06661.mem_pnatPrimeFactors_iff`,
  `Papers.arxiv_2411_06661.factorization_pos_of_mem_pnatPrimeFactors`,
  `Papers.arxiv_2411_06661.prod_pnatPrimeFactors_pow_factorization`.
- `Papers.arxiv_2411_06661.homeomorph_image_coprimeSet_prime`,
  `Papers.arxiv_2411_06661.homeomorph_of_one_lt`,
  `Papers.arxiv_2411_06661.homeomorph_of_one_lt_list`,
  `Papers.arxiv_2411_06661.homeomorph_image_coprimeSet`,
  `Papers.arxiv_2411_06661.homeomorph_image_coprimeSet_mul`.
- `Papers.arxiv_2411_06661.isHomeomorph_iff_image_coprimeSet`,
  `Papers.arxiv_2411_06661.homeomorphOfImageCoprimeSet`,
  `Papers.arxiv_2411_06661.homeomorphOfImageCoprimeSet_apply`,
  `Papers.arxiv_2411_06661.homeomorphOfImageCoprimeSet_symm_apply`.
- `Papers.arxiv_2411_06661.swapTwoThreeFun`,
  `Papers.arxiv_2411_06661.swapTwoThreeFun_def`,
  `Papers.arxiv_2411_06661.swapTwoThreeFun_two`,
  `Papers.arxiv_2411_06661.swapTwoThreeFun_three`,
  `Papers.arxiv_2411_06661.swapTwoThreeFun_of_ne`,
  `Papers.arxiv_2411_06661.swapTwoThreeFun_involutive`,
  `Papers.arxiv_2411_06661.swapTwoThreeEquiv`,
  `Papers.arxiv_2411_06661.swapTwoThreeEquiv_apply`,
  `Papers.arxiv_2411_06661.swapTwoThreeEquiv_symm_apply`,
  `Papers.arxiv_2411_06661.not_continuous_swapTwoThree`,
  `Papers.arxiv_2411_06661.not_exists_homeomorph_swapTwoThree`.

## Source correspondence

- `arXiv:2411.06661v1`, Section 3, Lemma 3.7: `homeomorph_image_coprimeSet_prime`.
- `arXiv:2411.06661v1`, Section 3, Lemma 3.8:
  `homeomorph_of_one_lt`, `homeomorph_of_one_lt_list`.
- `arXiv:2411.06661v1`, Section 3, Lemma 3.9: `homeomorph_image_coprimeSet`.
- `arXiv:2411.06661v1`, Section 3, Corollary 3.10: `homeomorph_image_coprimeSet_mul`.
- `arXiv:2411.06661v1`, Section 3, Lemma 3.11:
  `isHomeomorph_iff_image_coprimeSet`, `homeomorphOfImageCoprimeSet`,
  `homeomorphOfImageCoprimeSet_apply`, `homeomorphOfImageCoprimeSet_symm_apply`.
- `arXiv:2411.06661v1`, Section 3, Example 3.12:
  `swapTwoThreeFun`, `swapTwoThreeEquiv`, `not_continuous_swapTwoThree`,
  `not_exists_homeomorph_swapTwoThree`.
-/

@[expose] public section

namespace Papers.arxiv_2411_06661

open Set Topology

/-! ### Positive-Integer Prime Factors -/

/-- The finite set of prime factors of `n : ℕ+` viewed in `ℕ+`. -/
def pnatPrimeFactors (n : ℕ+) : Finset ℕ+ :=
  (n : ℕ).primeFactors.subtype (fun p ↦ 0 < p)

/-- Definitional unfolding of `pnatPrimeFactors`. -/
theorem pnatPrimeFactors_def (n : ℕ+) :
    pnatPrimeFactors n = (n : ℕ).primeFactors.subtype (fun p ↦ 0 < p) :=
  rfl

/-- Membership characterization for `pnatPrimeFactors`. -/
@[simp, grind =]
theorem mem_pnatPrimeFactors_iff {n p : ℕ+} :
    p ∈ pnatPrimeFactors n ↔ (p : ℕ).Prime ∧ (p : ℕ) ∣ (n : ℕ) := by
  rw [pnatPrimeFactors_def]
  have hmem : (⟨(p : ℕ), p.pos⟩ : {x : ℕ // 0 < x}) ∈
      (n : ℕ).primeFactors.subtype (fun q ↦ 0 < q) ↔ (p : ℕ) ∈ (n : ℕ).primeFactors :=
    Finset.mem_subtype
  change (⟨(p : ℕ), p.pos⟩ : {x : ℕ // 0 < x}) ∈
    (n : ℕ).primeFactors.subtype (fun q ↦ 0 < q) ↔ _
  rw [hmem, Nat.mem_primeFactors]
  exact ⟨fun ⟨hp, hpn, _⟩ ↦ ⟨hp, hpn⟩, fun ⟨hp, hpn⟩ ↦ ⟨hp, hpn, n.ne_zero⟩⟩

/-- For every `p ∈ pnatPrimeFactors n`, the `p`-adic valuation `(n : ℕ).factorization p` is
strictly positive. -/
theorem factorization_pos_of_mem_pnatPrimeFactors {n p : ℕ+}
    (hp : p ∈ pnatPrimeFactors n) :
    0 < (n : ℕ).factorization p := by
  obtain ⟨hp_prime, hp_dvd⟩ := mem_pnatPrimeFactors_iff.mp hp
  exact hp_prime.factorization_pos_of_dvd n.ne_zero hp_dvd

private lemma pnat_coe_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ+) :
    ((∏ i ∈ s, f i : ℕ+) : ℕ) = ∏ i ∈ s, (f i : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, PNat.mul_coe, ih]

/-- Every positive integer `n : ℕ+` equals the product of `p ^ ((n : ℕ).factorization p)` over
`p ∈ pnatPrimeFactors n`. -/
theorem prod_pnatPrimeFactors_pow_factorization (n : ℕ+) :
    n = ∏ p ∈ pnatPrimeFactors n, p ^ ((n : ℕ).factorization p) := by
  apply PNat.eq
  have hcoe :
      ((∏ p ∈ pnatPrimeFactors n, p ^ ((n : ℕ).factorization p) : ℕ+) : ℕ) =
        ∏ p ∈ pnatPrimeFactors n, (p : ℕ) ^ ((n : ℕ).factorization p) := by
    rw [pnat_coe_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    exact PNat.pow_coe p ((n : ℕ).factorization p)
  have him : (pnatPrimeFactors n).image (fun p : ℕ+ ↦ (p : ℕ)) = (n : ℕ).primeFactors := by
    ext x
    simp only [Finset.mem_image, Nat.mem_primeFactors]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hp_prime, hp_dvd⟩ := mem_pnatPrimeFactors_iff.mp hp
      exact ⟨hp_prime, hp_dvd, n.ne_zero⟩
    · rintro ⟨hx_prime, hx_dvd, _⟩
      exact ⟨⟨x, hx_prime.pos⟩, mem_pnatPrimeFactors_iff.mpr ⟨hx_prime, hx_dvd⟩, rfl⟩
  rw [hcoe, ← Finset.prod_image (f := fun x : ℕ ↦ x ^ ((n : ℕ).factorization x))
    (fun _ _ _ _ h ↦ PNat.coe_injective h), him]
  exact (Nat.prod_factorization_pow_eq_self n.ne_zero).symm

/-! ### Coprime-Set Images and Prime-Power Decompositions -/

private lemma homeomorph_closure_singleton (h : MaciasSpace ≃ₜ MaciasSpace) (x : MaciasSpace) :
    closure ({h x} : Set MaciasSpace) = h '' closure ({x} : Set MaciasSpace) := by
  rw [← Set.image_singleton, ← h.image_closure]

private lemma prime_dvd_finset_prod {ι : Type*} {r : ℕ} (hr : r.Prime)
    (s : Finset ι) (f : ι → ℕ) (h : r ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.dvd_one] at h
    exact absurd h hr.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hr.dvd_mul.mp h with hra | hrs
    · exact ⟨a, Finset.mem_insert_self a s, hra⟩
    · obtain ⟨i, his, hri⟩ := ih hrs
      exact ⟨i, Finset.mem_insert_of_mem his, hri⟩

/-- Every self-homeomorphism `h` of `MaciasSpace` maps `MaciasSpace.sigma p` onto
`MaciasSpace.sigma (h ⟨p⟩).val` for every prime `p : ℕ+`. -/
theorem homeomorph_image_coprimeSet_prime (h : MaciasSpace ≃ₜ MaciasSpace) {p : ℕ+}
    (hp : (p : ℕ).Prime) :
    h '' MaciasSpace.sigma p = MaciasSpace.sigma (h ⟨p⟩).val := by
  obtain ⟨γ, α, hq, hp_eq⟩ := homeomorph_prime_eq_pow_prime h hp
  let q : ℕ+ := (h ⟨p ^ (γ : ℕ)⟩).val
  have hp_val : (h ⟨p⟩).val = q ^ (α : ℕ) := congrArg MaciasSpace.val hp_eq
  rw [hp_val, sigma_pow]
  apply compl_injective
  rw [← Set.image_compl_eq h.bijective, compl_sigma_prime hp,
    ← closure_singleton_prime hp, ← homeomorph_closure_singleton, hp_eq,
    closure_singleton_prime_pow hq α, ← compl_sigma_prime hq]

/-- For every self-homeomorphism `h : MaciasSpace ≃ₜ MaciasSpace` and every `1 < n`, there exist
functions `γ α : ℕ+ → ℕ+` such that `(h ⟨p ^ γ p⟩).natVal` is prime for each
`p ∈ pnatPrimeFactors n` and `(h ⟨n⟩).val = ∏ p ∈ pnatPrimeFactors n, (h ⟨p ^ γ p⟩).val ^ α p`.
-/
theorem homeomorph_of_one_lt (h : MaciasSpace ≃ₜ MaciasSpace) {n : ℕ+} (hn : 1 < n) :
    ∃ γ α : ℕ+ → ℕ+,
      (∀ p ∈ pnatPrimeFactors n, (h ⟨p ^ (γ p : ℕ)⟩).natVal.Prime) ∧
        (h ⟨n⟩).val = ∏ p ∈ pnatPrimeFactors n, (h ⟨p ^ (γ p : ℕ)⟩).val ^ (α p : ℕ) := by
  classical
  let γ : ℕ+ → ℕ+ := fun p ↦
    if hp : (p : ℕ).Prime then (homeomorph_prime_eq_pow_prime h hp).choose else 1
  let β : ℕ+ → ℕ+ := fun p ↦
    if hp : (p : ℕ).Prime then (homeomorph_prime_eq_pow_prime h hp).choose_spec.choose else 1
  let q : ℕ+ → ℕ+ := fun p ↦ (h ⟨p ^ (γ p : ℕ)⟩).val
  have hq_spec : ∀ {p : ℕ+}, (p : ℕ).Prime →
      (q p : ℕ).Prime ∧ h ⟨p⟩ = ⟨q p ^ (β p : ℕ)⟩ := by
    intro p hp
    have hspec := (homeomorph_prime_eq_pow_prime h hp).choose_spec.choose_spec
    have hγ_eq : γ p = (homeomorph_prime_eq_pow_prime h hp).choose := dite_eq_left hp
    have hβ_eq : β p = (homeomorph_prime_eq_pow_prime h hp).choose_spec.choose := dite_eq_left hp
    refine ⟨?_, ?_⟩
    · change (h ⟨p ^ (γ p : ℕ)⟩).natVal.Prime
      rw [hγ_eq]
      exact hspec.1
    · change h ⟨p⟩ = ⟨(h ⟨p ^ (γ p : ℕ)⟩).val ^ (β p : ℕ)⟩
      rw [hγ_eq, hβ_eq]
      exact hspec.2
  have hq_prime : ∀ p ∈ pnatPrimeFactors n, (q p : ℕ).Prime := fun p hp ↦
    (hq_spec (mem_pnatPrimeFactors_iff.mp hp).1).1
  let y : ℕ+ := (h ⟨n⟩).val
  have hy_eq : h ⟨n⟩ = ⟨y⟩ := rfl
  have hcl_n : closure ({⟨n⟩} : Set MaciasSpace) =
      ⋂ (p : ℕ+) (_ : p ∈ pnatPrimeFactors n), mulSet p := by
    rw [closure_singleton_eq_biInter_primeFactors hn]
    ext x
    simp only [Set.mem_iInter, mem_mulSet_iff, mem_pnatPrimeFactors_iff]
    constructor
    · intro hx p ⟨hp, hpn⟩
      exact hx p (Nat.mem_primeFactors.mpr ⟨hp, hpn, n.ne_zero⟩)
    · intro hx p hp
      exact hx ⟨p, (Nat.prime_of_mem_primeFactors hp).pos⟩
        ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
  have hcl_y : closure ({⟨y⟩} : Set MaciasSpace) =
      ⋂ (p : ℕ+) (_ : p ∈ pnatPrimeFactors n), mulSet (q p) := by
    rw [← hy_eq, homeomorph_closure_singleton, hcl_n]
    ext z
    obtain ⟨x, rfl⟩ := h.surjective z
    simp only [h.injective.mem_set_image, Set.mem_iInter]
    refine forall_congr' fun p ↦ forall_congr' fun hp ↦ ?_
    have hp_prime : (p : ℕ).Prime := (mem_pnatPrimeFactors_iff.mp hp).1
    obtain ⟨hqp, hpow⟩ := hq_spec hp_prime
    have him : h '' mulSet p = mulSet (q p) := by
      rw [← closure_singleton_prime hp_prime, ← homeomorph_closure_singleton, hpow,
        closure_singleton_prime_pow hqp (β p)]
    rw [← him, h.injective.mem_set_image]
  have hq_dvd : ∀ p ∈ pnatPrimeFactors n, (q p : ℕ) ∣ (y : ℕ) := by
    intro p hp
    have hy_mem : (⟨y⟩ : MaciasSpace) ∈ closure ({⟨y⟩} : Set MaciasSpace) := subset_closure rfl
    rw [hcl_y] at hy_mem
    have hy_mul := (Set.mem_iInter₂.mp hy_mem) p hp
    exact mem_mulSet_iff.mp hy_mul
  have h_dvd_y : ∀ r : ℕ, r.Prime → r ∣ (y : ℕ) → ∃ p ∈ pnatPrimeFactors n, (q p : ℕ) = r := by
    intro r hr hry
    let P : ℕ+ := ∏ p ∈ pnatPrimeFactors n, q p
    have hcoe_P : (P : ℕ) = ∏ p' ∈ pnatPrimeFactors n, (q p' : ℕ) :=
      pnat_coe_prod (pnatPrimeFactors n) q
    have hP_cl : (⟨P⟩ : MaciasSpace) ∈ closure ({⟨y⟩} : Set MaciasSpace) := by
      rw [hcl_y]
      refine Set.mem_iInter₂.mpr fun p hp ↦ ?_
      rw [mem_mulSet_iff, MaciasSpace.natVal_mk, hcoe_P]
      exact Finset.dvd_prod_of_mem (fun p' ↦ (q p' : ℕ)) hp
    have hrP : r ∣ (P : ℕ) := MaciasSpace.mem_closure_singleton_iff.mp hP_cl r hr hry
    rw [hcoe_P] at hrP
    obtain ⟨p, hp, hrqp⟩ := prime_dvd_finset_prod hr (pnatPrimeFactors n) (fun p' ↦ (q p' : ℕ)) hrP
    exact ⟨p, hp, ((Nat.dvd_prime (hq_prime p hp)).mp hrqp).resolve_left hr.ne_one |>.symm⟩
  have hq_inj : ∀ p₁ ∈ pnatPrimeFactors n, ∀ p₂ ∈ pnatPrimeFactors n,
      (q p₁ : ℕ) = (q p₂ : ℕ) → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ hqeq
    have hp₁_prime : (p₁ : ℕ).Prime := (mem_pnatPrimeFactors_iff.mp hp₁).1
    have hp₂_prime : (p₂ : ℕ).Prime := (mem_pnatPrimeFactors_iff.mp hp₂).1
    obtain ⟨_, hpow₁⟩ := hq_spec hp₁_prime
    obtain ⟨hq₂, _⟩ := hq_spec hp₂_prime
    have hqeq_pnat : q p₁ = q p₂ := PNat.eq hqeq
    have heq₁ : h ⟨p₁⟩ = ⟨(h ⟨p₂ ^ (γ p₂ : ℕ)⟩).val ^ (β p₁ : ℕ)⟩ := by
      rw [hpow₁, hqeq_pnat]
    exact homeomorph_prime_inj h hp₂_prime hp₁_prime hq₂ heq₁
  let α : ℕ+ → ℕ+ := fun p ↦
    if hp : p ∈ pnatPrimeFactors n then
      ⟨(y : ℕ).factorization (q p : ℕ),
        (hq_prime p hp).factorization_pos_of_dvd y.ne_zero (hq_dvd p hp)⟩
    else 1
  refine ⟨γ, α, hq_prime, PNat.eq ?_⟩
  have hcoe_prod :
      ((∏ p ∈ pnatPrimeFactors n, q p ^ (α p : ℕ) : ℕ+) : ℕ) =
        ∏ p ∈ pnatPrimeFactors n, (q p : ℕ) ^ (α p : ℕ) := by
    rw [pnat_coe_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    exact PNat.pow_coe (q p) (α p)
  change (y : ℕ) = ((∏ p ∈ pnatPrimeFactors n, q p ^ (α p : ℕ) : ℕ+) : ℕ)
  rw [hcoe_prod]
  have hcongr :
      (∏ p ∈ pnatPrimeFactors n, (q p : ℕ) ^ (α p : ℕ)) =
        ∏ p ∈ pnatPrimeFactors n, (q p : ℕ) ^ ((y : ℕ).factorization (q p : ℕ)) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hα_eq : (α p : ℕ) = (y : ℕ).factorization (q p : ℕ) :=
      congrArg PNat.val (dite_eq_left hp)
    rw [hα_eq]
  rw [hcongr,
    ← Finset.prod_image (f := fun r : ℕ ↦ r ^ ((y : ℕ).factorization r)) hq_inj]
  have him_eq : (pnatPrimeFactors n).image (fun p ↦ (q p : ℕ)) = (y : ℕ).primeFactors := by
    ext r
    simp only [Finset.mem_image, Nat.mem_primeFactors]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hq_prime p hp, hq_dvd p hp, y.ne_zero⟩
    · rintro ⟨hr, hry, _⟩
      exact h_dvd_y r hr hry
  rw [him_eq]
  exact (Nat.prod_factorization_pow_eq_self y.ne_zero).symm

/-- List form of the prime-power decomposition for `h ⟨n⟩` when `1 < n`. -/
theorem homeomorph_of_one_lt_list (h : MaciasSpace ≃ₜ MaciasSpace) {n : ℕ+} (hn : 1 < n) :
    ∃ (ps : List ℕ+) (γ α : ℕ+ → ℕ+),
      ps.Nodup ∧
        (∀ p, p ∈ ps ↔ (p : ℕ).Prime ∧ (p : ℕ) ∣ (n : ℕ)) ∧
        (∀ p ∈ ps, (h ⟨p ^ (γ p : ℕ)⟩).natVal.Prime) ∧
        (h ⟨n⟩).val = (ps.map fun p ↦ (h ⟨p ^ (γ p : ℕ)⟩).val ^ (α p : ℕ)).prod := by
  obtain ⟨γ, α, hq, hn_eq⟩ := homeomorph_of_one_lt h hn
  refine ⟨(pnatPrimeFactors n).toList, γ, α, Finset.nodup_toList _, ?_, ?_, ?_⟩
  · intro p
    rw [Finset.mem_toList, mem_pnatPrimeFactors_iff]
  · intro p hp
    exact hq p (Finset.mem_toList.mp hp)
  · rw [hn_eq, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl

private lemma sigma_eq_biInter_pnatPrimeFactors (n : ℕ+) :
    MaciasSpace.sigma n =
      ⋂ (p : ℕ+) (_ : p ∈ pnatPrimeFactors n), MaciasSpace.sigma p := by
  ext x
  simp only [MaciasSpace.mem_sigma_iff, Set.mem_iInter, mem_pnatPrimeFactors_iff]
  constructor
  · intro hcop p ⟨_, hpn⟩
    exact hcop.coprime_dvd_left hpn
  · intro h
    by_contra hncop
    obtain ⟨p, hp, hpgcd⟩ := Nat.exists_prime_and_dvd hncop
    have hcop_p := h ⟨p, hp.pos⟩ ⟨hp, hpgcd.trans (Nat.gcd_dvd_left _ _)⟩
    exact hp.not_dvd_one (hcop_p.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl
      (hpgcd.trans (Nat.gcd_dvd_right _ _)))

private lemma sigma_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ+) :
    MaciasSpace.sigma (∏ i ∈ s, f i) =
      ⋂ (i : ι) (_ : i ∈ s), MaciasSpace.sigma (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [MaciasSpace.sigma_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, MaciasSpace.sigma_mul, ih]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert]
    exact ⟨fun ⟨hxa, hxs⟩ i hi ↦ hi.elim (fun hia ↦ hia ▸ hxa) (hxs i),
      fun hx ↦ ⟨hx a (Or.inl rfl), fun i hi ↦ hx i (Or.inr hi)⟩⟩

private lemma sigma_homeomorph_prime_pow (h : MaciasSpace ≃ₜ MaciasSpace) {p γ : ℕ+}
    (hp : (p : ℕ).Prime) (hq : (h ⟨p ^ (γ : ℕ)⟩).natVal.Prime) :
    MaciasSpace.sigma (h ⟨p ^ (γ : ℕ)⟩).val = h '' MaciasSpace.sigma p := by
  obtain ⟨γ', α', hq', hp_eq⟩ := homeomorph_prime_eq_pow_prime h hp
  have huniq := homeomorph_prime_unique h hp hq hq'
  have hval : (h ⟨p⟩).val = (h ⟨p ^ (γ : ℕ)⟩).val ^ (α' : ℕ) := by
    rw [hp_eq, huniq]
  rw [homeomorph_image_coprimeSet_prime h hp, hval, sigma_pow]

/-- Every self-homeomorphism `h` of `MaciasSpace` maps `MaciasSpace.sigma n` onto
`MaciasSpace.sigma (h ⟨n⟩).val` for every `n : ℕ+`. -/
theorem homeomorph_image_coprimeSet (h : MaciasSpace ≃ₜ MaciasSpace) (n : ℕ+) :
    h '' MaciasSpace.sigma n = MaciasSpace.sigma (h ⟨n⟩).val := by
  by_cases hn1 : n = 1
  · subst hn1
    have h1 : (h ⟨1⟩).val = 1 := congrArg MaciasSpace.val (homeomorph_apply_one h)
    rw [h1, MaciasSpace.sigma_one, Set.image_univ, h.surjective.range_eq]
  · have hn : 1 < n := lt_of_le_of_ne one_le (Ne.symm hn1)
    obtain ⟨γ, α, hq, hn_eq⟩ := homeomorph_of_one_lt h hn
    rw [hn_eq, sigma_prod]
    have hcongr :
        (⋂ (p : ℕ+) (_ : p ∈ pnatPrimeFactors n),
          MaciasSpace.sigma ((h ⟨p ^ (γ p : ℕ)⟩).val ^ (α p : ℕ))) =
          ⋂ (p : ℕ+) (_ : p ∈ pnatPrimeFactors n), h '' MaciasSpace.sigma p := by
      refine Set.iInter₂_congr fun p hp ↦ ?_
      rw [sigma_pow,
        sigma_homeomorph_prime_pow h (mem_pnatPrimeFactors_iff.mp hp).1 (hq p hp)]
    rw [hcongr]
    have him_inter :
        (⋂ (p : ℕ+) (_ : p ∈ pnatPrimeFactors n), h '' MaciasSpace.sigma p) =
          h '' (⋂ (p : ℕ+) (_ : p ∈ pnatPrimeFactors n), MaciasSpace.sigma p) := by
      ext y
      obtain ⟨x, rfl⟩ := h.surjective y
      simp [h.injective.mem_set_image]
    rw [him_inter, ← sigma_eq_biInter_pnatPrimeFactors]

/-- For every self-homeomorphism `h` of `MaciasSpace` and all `n, m : ℕ+`,
`h '' MaciasSpace.sigma (n * m) = MaciasSpace.sigma (h ⟨n * m⟩).val` and
`MaciasSpace.sigma (h ⟨n * m⟩).val = MaciasSpace.sigma ((h ⟨n⟩).val * (h ⟨m⟩).val)`. -/
theorem homeomorph_image_coprimeSet_mul (h : MaciasSpace ≃ₜ MaciasSpace) (n m : ℕ+) :
    h '' MaciasSpace.sigma (n * m) = MaciasSpace.sigma (h ⟨n * m⟩).val ∧
      MaciasSpace.sigma (h ⟨n * m⟩).val =
        MaciasSpace.sigma ((h ⟨n⟩).val * (h ⟨m⟩).val) := by
  refine ⟨homeomorph_image_coprimeSet h (n * m), ?_⟩
  rw [← homeomorph_image_coprimeSet h (n * m), MaciasSpace.sigma_mul,
    Set.image_inter h.injective, homeomorph_image_coprimeSet h n,
    homeomorph_image_coprimeSet h m, ← MaciasSpace.sigma_mul]

/-! ### Characterization of Self-Homeomorphisms and Transposition Example -/

private lemma continuous_of_preimage_sigma {f : MaciasSpace → MaciasSpace}
    (hf : ∀ k : ℕ+, IsOpen (f ⁻¹' MaciasSpace.sigma k)) : Continuous f := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨k, hfxk, hkU⟩ := MaciasSpace.exists_sigma_subset hU hx
  exact ⟨f ⁻¹' MaciasSpace.sigma k, Set.preimage_mono hkU, hf k, hfxk⟩

/-- A bijection `h : MaciasSpace ≃ MaciasSpace` is a homeomorphism if and only if
`h '' MaciasSpace.sigma n = MaciasSpace.sigma (h ⟨n⟩).val` for every `n : ℕ+`. -/
theorem isHomeomorph_iff_image_coprimeSet (h : MaciasSpace ≃ MaciasSpace) :
    Continuous h ∧ Continuous h.symm ↔
      ∀ n : ℕ+, h '' MaciasSpace.sigma n = MaciasSpace.sigma (h ⟨n⟩).val := by
  constructor
  · rintro ⟨hc, hcs⟩ n
    exact homeomorph_image_coprimeSet ⟨h, hc, hcs⟩ n
  · intro hh
    refine ⟨continuous_of_preimage_sigma fun k ↦ ?_,
      continuous_of_preimage_sigma fun n ↦ ?_⟩
    · let m : ℕ+ := (h.symm ⟨k⟩).val
      have hm_eq : h ⟨m⟩ = ⟨k⟩ := h.apply_symm_apply ⟨k⟩
      have hpre : h ⁻¹' MaciasSpace.sigma k = MaciasSpace.sigma m := by
        have hk_val : (h ⟨m⟩).val = k := congrArg MaciasSpace.val hm_eq
        rw [← hk_val, ← hh m, h.preimage_image]
      rw [hpre]
      exact MaciasSpace.isOpen_sigma m
    · have hpre : h.symm ⁻¹' MaciasSpace.sigma n =
          MaciasSpace.sigma (h ⟨n⟩).val := by
        rw [← hh n]
        ext x
        simp
      rw [hpre]
      exact MaciasSpace.isOpen_sigma (h ⟨n⟩).val

/-- Construct a self-homeomorphism of `MaciasSpace` from a bijection `h` satisfying
`h '' MaciasSpace.sigma n = MaciasSpace.sigma (h ⟨n⟩).val` for every `n : ℕ+`. -/
def homeomorphOfImageCoprimeSet (h : MaciasSpace ≃ MaciasSpace)
    (hh : ∀ n : ℕ+, h '' MaciasSpace.sigma n = MaciasSpace.sigma (h ⟨n⟩).val) :
    MaciasSpace ≃ₜ MaciasSpace where
  toEquiv := h
  continuous_toFun := ((isHomeomorph_iff_image_coprimeSet h).mpr hh).1
  continuous_invFun := ((isHomeomorph_iff_image_coprimeSet h).mpr hh).2

/-- Evaluation of `homeomorphOfImageCoprimeSet`. -/
@[simp, grind =]
theorem homeomorphOfImageCoprimeSet_apply (h : MaciasSpace ≃ MaciasSpace)
    (hh : ∀ n : ℕ+, h '' MaciasSpace.sigma n = MaciasSpace.sigma (h ⟨n⟩).val)
    (x : MaciasSpace) :
    homeomorphOfImageCoprimeSet h hh x = h x :=
  rfl

/-- Evaluation of `(homeomorphOfImageCoprimeSet h hh).symm`. -/
@[simp, grind =]
theorem homeomorphOfImageCoprimeSet_symm_apply (h : MaciasSpace ≃ MaciasSpace)
    (hh : ∀ n : ℕ+, h '' MaciasSpace.sigma n = MaciasSpace.sigma (h ⟨n⟩).val)
    (x : MaciasSpace) :
    (homeomorphOfImageCoprimeSet h hh).symm x = h.symm x :=
  rfl

/-- The transposition on `MaciasSpace` swapping `2` and `3` while fixing all other points. -/
def swapTwoThreeFun (x : MaciasSpace) : MaciasSpace :=
  if x = MaciasSpace.ofNat 3 then MaciasSpace.ofNat 2
  else if x = MaciasSpace.ofNat 2 then MaciasSpace.ofNat 3
  else x

/-- Definitional unfolding of `swapTwoThreeFun`. -/
theorem swapTwoThreeFun_def (x : MaciasSpace) :
    swapTwoThreeFun x =
      if x = MaciasSpace.ofNat 3 then MaciasSpace.ofNat 2
      else if x = MaciasSpace.ofNat 2 then MaciasSpace.ofNat 3
      else x :=
  rfl

/-- `swapTwoThreeFun` maps `2` to `3`. -/
@[simp]
theorem swapTwoThreeFun_two :
    swapTwoThreeFun (MaciasSpace.ofNat 2) = MaciasSpace.ofNat 3 := by
  rw [swapTwoThreeFun_def]
  have h23 : MaciasSpace.ofNat 2 ≠ MaciasSpace.ofNat 3 := by decide
  simp [h23]

/-- `swapTwoThreeFun` maps `3` to `2`. -/
@[simp]
theorem swapTwoThreeFun_three :
    swapTwoThreeFun (MaciasSpace.ofNat 3) = MaciasSpace.ofNat 2 := by
  rw [swapTwoThreeFun_def]
  simp

/-- `swapTwoThreeFun` fixes every point of `MaciasSpace` distinct from `2` and `3`. -/
@[simp]
theorem swapTwoThreeFun_of_ne {x : MaciasSpace}
    (h2 : x ≠ MaciasSpace.ofNat 2) (h3 : x ≠ MaciasSpace.ofNat 3) :
    swapTwoThreeFun x = x := by
  rw [swapTwoThreeFun_def]
  simp [h2, h3]

/-- `swapTwoThreeFun` is an involution on `MaciasSpace`. -/
@[simp]
theorem swapTwoThreeFun_involutive : Function.Involutive swapTwoThreeFun := by
  intro x
  by_cases h2 : x = MaciasSpace.ofNat 2
  · subst h2
    simp
  · by_cases h3 : x = MaciasSpace.ofNat 3
    · subst h3
      simp
    · simp [h2, h3]

/-- The bijection `MaciasSpace ≃ MaciasSpace` induced by `swapTwoThreeFun`. -/
def swapTwoThreeEquiv : MaciasSpace ≃ MaciasSpace where
  toFun := swapTwoThreeFun
  invFun := swapTwoThreeFun
  left_inv := swapTwoThreeFun_involutive
  right_inv := swapTwoThreeFun_involutive

/-- Evaluation of `swapTwoThreeEquiv`. -/
@[simp]
theorem swapTwoThreeEquiv_apply (x : MaciasSpace) :
    swapTwoThreeEquiv x = swapTwoThreeFun x :=
  rfl

/-- Evaluation of `swapTwoThreeEquiv.symm`. -/
@[simp]
theorem swapTwoThreeEquiv_symm_apply (x : MaciasSpace) :
    swapTwoThreeEquiv.symm x = swapTwoThreeFun x :=
  rfl

/-- The transposition `swapTwoThreeEquiv` is not continuous on `MaciasSpace`. -/
theorem not_continuous_swapTwoThree : ¬ Continuous swapTwoThreeEquiv := by
  intro hcont
  let h : MaciasSpace ≃ₜ MaciasSpace := ⟨swapTwoThreeEquiv, hcont, hcont⟩
  have him : h '' MaciasSpace.sigma 3 = MaciasSpace.sigma 2 := by
    have h3 : (h ⟨3⟩).val = 2 := by
      change (swapTwoThreeEquiv (MaciasSpace.ofNat 3)).val = 2
      simp
    rw [homeomorph_image_coprimeSet h 3, h3]
  have h4_mem : MaciasSpace.ofNat 4 ∈ MaciasSpace.sigma 3 := by
    rw [MaciasSpace.mem_sigma_iff, MaciasSpace.natVal_ofNat]
    decide
  have h4_im : h (MaciasSpace.ofNat 4) ∈ MaciasSpace.sigma 2 := by
    rw [← him]
    exact Set.mem_image_of_mem h h4_mem
  have h4_fix : h (MaciasSpace.ofNat 4) = MaciasSpace.ofNat 4 :=
    swapTwoThreeFun_of_ne (x := MaciasSpace.ofNat 4) (by decide) (by decide)
  rw [h4_fix, MaciasSpace.mem_sigma_iff, MaciasSpace.natVal_ofNat] at h4_im
  exact absurd h4_im (by decide)

/-- There is no self-homeomorphism of `MaciasSpace` whose underlying map is `swapTwoThreeEquiv`.
-/
theorem not_exists_homeomorph_swapTwoThree :
    ¬ ∃ h : MaciasSpace ≃ₜ MaciasSpace, (h : MaciasSpace → MaciasSpace) = swapTwoThreeEquiv := by
  rintro ⟨h, heq⟩
  exact not_continuous_swapTwoThree (by rw [← heq]; exact h.continuous)

end Papers.arxiv_2411_06661
