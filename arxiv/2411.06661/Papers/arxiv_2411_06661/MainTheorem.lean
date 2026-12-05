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

public import Papers.arxiv_2411_06661.CoprimeImages

/-!
# Main Theorem on Self-Homeomorphisms of the Macías Space

This module formalizes the concluding main theorem (Theorem 3.15) of Section 3 of Jhixon Macías,
"On self-homeomorphisms of the Macías space" (`arXiv:2411.06661v1`), under standard Lean axioms,
together with an explicit counterexample and sharp repair for the third assertion:

1. **Prime-divisor sets and global prime-power set**: `primeDivisorSet n` (the set of primes
   dividing `n : ℕ+` in `MaciasSpace`) and `primePowerSetAll` (the set of all positive prime powers
   `p ^ k` in `MaciasSpace`), with membership characterizations `mem_primeDivisorSet_iff`,
   `mem_primeDivisorSet_iff_mem_pnatPrimeFactors`, `primeDivisorSet_one`,
   `mem_primePowerSetAll_iff`, and `mem_primePowerSetAll_iff_exists_pow`.
2. **Fixed point and prime-power invariance**: every self-homeomorphism `h` of `MaciasSpace` fixes
   `MaciasSpace.ofNat 1` (`mainth_part1`) and preserves `primePowerSetAll` (`mainth_part2`).
3. **Counterexample and sharp repair for prime-divisor images**: the literal claim
   `h '' primeDivisorSet n = primeDivisorSet (h ⟨n⟩).val` fails for `h = swapTwoFour` at `n = 2`
   (`swapTwoFour_primeDivisorSet_two_ne`, `mainth_part3_counterexample`), since `4` belongs to
   `swapTwoFour '' primeDivisorSet 2` while `primeDivisorSet (swapTwoFour ⟨2⟩).val` is `{2}`.
   We prove the sharp description of `primeDivisorSet (h ⟨n⟩).val` (`mainth_part3_repaired` and
   `mainth_part3_repaired_image`) and the exact necessary and sufficient condition under which
   `h '' primeDivisorSet n = primeDivisorSet (h ⟨n⟩).val` holds (`mainth_part3_iff`).
4. **Coprime-set invariance and combined main theorem**: every self-homeomorphism `h` satisfies
   `h '' MaciasSpace.sigma n = MaciasSpace.sigma (h ⟨n⟩).val` (`mainth_part4`), bundled
   with Parts (1), (2), and repaired Part (3) in `mainth`.

## Main declarations

- `Papers.arxiv_2411_06661.primeDivisorSet`,
  `Papers.arxiv_2411_06661.primeDivisorSet_def`,
  `Papers.arxiv_2411_06661.mem_primeDivisorSet_iff`,
  `Papers.arxiv_2411_06661.mem_primeDivisorSet_iff_mem_pnatPrimeFactors`,
  `Papers.arxiv_2411_06661.primeDivisorSet_one`.
- `Papers.arxiv_2411_06661.primePowerSetAll`,
  `Papers.arxiv_2411_06661.primePowerSetAll_def`,
  `Papers.arxiv_2411_06661.mem_primePowerSetAll_iff`,
  `Papers.arxiv_2411_06661.mem_primePowerSetAll_iff_exists_pow`.
- `Papers.arxiv_2411_06661.mainth_part1`,
  `Papers.arxiv_2411_06661.mainth_part2`,
  `Papers.arxiv_2411_06661.swapTwoFour_primeDivisorSet_two_ne`,
  `Papers.arxiv_2411_06661.mainth_part3_counterexample`,
  `Papers.arxiv_2411_06661.mainth_part3_repaired`,
  `Papers.arxiv_2411_06661.mainth_part3_repaired_image`,
  `Papers.arxiv_2411_06661.mainth_part3_iff`,
  `Papers.arxiv_2411_06661.mainth_part4`,
  `Papers.arxiv_2411_06661.mainth`.

## Source correspondence

- `arXiv:2411.06661v1`, Section 3, `ℙ_n` and `ℙ^ℕ`:
  `primeDivisorSet`, `primePowerSetAll`.
- `arXiv:2411.06661v1`, Section 3, Theorem 3.15:
  `mainth_part1`, `mainth_part2`, `mainth_part3_repaired`, `mainth_part3_repaired_image`,
  `mainth_part3_iff`, `mainth_part4`, `mainth`.
-/

@[expose] public section

namespace Papers.arxiv_2411_06661

open Set Topology

/-! ### Prime-Divisor Sets and Global Prime-Power Set -/

/-- The set of points in `MaciasSpace` whose underlying natural number is a prime divisor of
`n : ℕ+`. -/
def primeDivisorSet (n : ℕ+) : Set MaciasSpace :=
  {x | x.natVal.Prime ∧ x.natVal ∣ (n : ℕ)}

/-- Definitional unfolding of `primeDivisorSet`. -/
theorem primeDivisorSet_def (n : ℕ+) :
    primeDivisorSet n = {x | x.natVal.Prime ∧ x.natVal ∣ (n : ℕ)} :=
  rfl

/-- Membership characterization for `primeDivisorSet`. -/
@[simp, grind =]
theorem mem_primeDivisorSet_iff {n : ℕ+} {x : MaciasSpace} :
    x ∈ primeDivisorSet n ↔ x.natVal.Prime ∧ x.natVal ∣ (n : ℕ) :=
  Iff.rfl

/-- Membership of `⟨x⟩` in `primeDivisorSet n` is equivalent to membership of `x` in
`pnatPrimeFactors n`. -/
theorem mem_primeDivisorSet_iff_mem_pnatPrimeFactors {n x : ℕ+} :
    (⟨x⟩ : MaciasSpace) ∈ primeDivisorSet n ↔ x ∈ pnatPrimeFactors n := by
  rw [mem_primeDivisorSet_iff, MaciasSpace.natVal_mk, mem_pnatPrimeFactors_iff]

/-- The prime-divisor set of `1` in `MaciasSpace` is empty. -/
theorem primeDivisorSet_one : primeDivisorSet 1 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_primeDivisorSet_iff, PNat.val_ofNat, Nat.dvd_one] at hx
  exact hx.1.ne_one hx.2

/-- The set of all points in `MaciasSpace` whose underlying positive integer is a positive
integer power of a prime. -/
def primePowerSetAll : Set MaciasSpace :=
  {x | ∃ p : ℕ+, (p : ℕ).Prime ∧ x ∈ primePowerSet p}

/-- Definitional unfolding of `primePowerSetAll`. -/
theorem primePowerSetAll_def :
    primePowerSetAll = {x | ∃ p : ℕ+, (p : ℕ).Prime ∧ x ∈ primePowerSet p} :=
  rfl

/-- Membership characterization for `primePowerSetAll`. -/
@[simp, grind =]
theorem mem_primePowerSetAll_iff {x : MaciasSpace} :
    x ∈ primePowerSetAll ↔ ∃ p : ℕ+, (p : ℕ).Prime ∧ x ∈ primePowerSet p :=
  Iff.rfl

/-- Membership in `primePowerSetAll` expressed directly as existence of a prime `p : ℕ+` and
exponent `k : ℕ+` with `x.val = p ^ (k : ℕ)`. -/
theorem mem_primePowerSetAll_iff_exists_pow {x : MaciasSpace} :
    x ∈ primePowerSetAll ↔ ∃ p k : ℕ+, (p : ℕ).Prime ∧ x.val = p ^ (k : ℕ) := by
  simp only [mem_primePowerSetAll_iff, mem_primePowerSet_iff]
  exact ⟨fun ⟨p, hp, k, hk⟩ ↦ ⟨p, k, hp, hk⟩, fun ⟨p, k, hp, hk⟩ ↦ ⟨p, hp, k, hk⟩⟩

/-! ### Fixed Point and Global Prime-Power Invariance -/

/-- Every self-homeomorphism of `MaciasSpace` fixes `MaciasSpace.ofNat 1`. -/
theorem mainth_part1 (h : MaciasSpace ≃ₜ MaciasSpace) :
    h (MaciasSpace.ofNat 1) = MaciasSpace.ofNat 1 :=
  homeomorph_apply_one h

private lemma image_primePowerSetAll_subset (h : MaciasSpace ≃ₜ MaciasSpace) :
    h '' primePowerSetAll ⊆ primePowerSetAll := by
  rintro y ⟨x, hx, rfl⟩
  rw [mem_primePowerSetAll_iff] at hx ⊢
  obtain ⟨p, hp, hxp⟩ := hx
  obtain ⟨γ, _, hq, _⟩ := homeomorph_prime_eq_pow_prime h hp
  have him : h x ∈ h '' primePowerSet p := Set.mem_image_of_mem h hxp
  rw [homeomorph_image_primePowerSet h hp hq] at him
  exact ⟨(h ⟨p ^ (γ : ℕ)⟩).val, hq, him⟩

/-- Every self-homeomorphism of `MaciasSpace` maps `primePowerSetAll` onto `primePowerSetAll`. -/
theorem mainth_part2 (h : MaciasSpace ≃ₜ MaciasSpace) :
    h '' primePowerSetAll = primePowerSetAll := by
  refine Set.Subset.antisymm (image_primePowerSetAll_subset h) fun y hy ↦ ?_
  have hsymm : h.symm y ∈ primePowerSetAll :=
    image_primePowerSetAll_subset h.symm ⟨y, hy, rfl⟩
  exact ⟨h.symm y, hsymm, h.apply_symm_apply y⟩

/-! ### Counterexample and Sharp Repairs for Prime-Divisor Images -/

/-- The self-homeomorphism `swapTwoFour` fails to satisfy
`h '' primeDivisorSet n = primeDivisorSet (h ⟨n⟩).val` at `n = 2`, since `4` belongs to
`swapTwoFour '' primeDivisorSet 2` while `4 ∉ primeDivisorSet (swapTwoFour ⟨2⟩).val`. -/
theorem swapTwoFour_primeDivisorSet_two_ne :
    swapTwoFour '' primeDivisorSet 2 ≠ primeDivisorSet (swapTwoFour ⟨2⟩).val := by
  have h2_mem : MaciasSpace.ofNat 2 ∈ primeDivisorSet 2 := by
    rw [mem_primeDivisorSet_iff, MaciasSpace.natVal_ofNat]
    exact ⟨Nat.prime_two, dvd_rfl⟩
  have h4_mem : MaciasSpace.ofNat 4 ∈ swapTwoFour '' primeDivisorSet 2 := by
    refine ⟨MaciasSpace.ofNat 2, h2_mem, ?_⟩
    rw [swapTwoFour_apply, swapTwoFourFun_two]
  have h4_notMem : MaciasSpace.ofNat 4 ∉ primeDivisorSet (swapTwoFour ⟨2⟩).val := by
    intro h4
    rw [mem_primeDivisorSet_iff, MaciasSpace.natVal_ofNat] at h4
    exact absurd h4.1 (by decide)
  intro heq
  rw [heq] at h4_mem
  exact h4_notMem h4_mem

/-- There exist a self-homeomorphism `h` of `MaciasSpace` and `n : ℕ+` such that
`h '' primeDivisorSet n ≠ primeDivisorSet (h ⟨n⟩).val`. -/
theorem mainth_part3_counterexample :
    ∃ (h : MaciasSpace ≃ₜ MaciasSpace) (n : ℕ+),
      h '' primeDivisorSet n ≠ primeDivisorSet (h ⟨n⟩).val :=
  ⟨swapTwoFour, 2, swapTwoFour_primeDivisorSet_two_ne⟩

private lemma pnat_coe_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ+) :
    ((∏ i ∈ s, f i : ℕ+) : ℕ) = ∏ i ∈ s, (f i : ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, PNat.mul_coe, ih]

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

/-- Sharp characterization of `primeDivisorSet (h ⟨n⟩).val` for any self-homeomorphism `h` of
`MaciasSpace` and any `n : ℕ+`: a point `q : MaciasSpace` lies in `primeDivisorSet (h ⟨n⟩).val` if
and only if `q.natVal` is prime and `q = h ⟨p.val ^ γ⟩` for some `p ∈ primeDivisorSet n` and
`γ : ℕ+`. -/
theorem mainth_part3_repaired (h : MaciasSpace ≃ₜ MaciasSpace) (n : ℕ+) :
    primeDivisorSet (h ⟨n⟩).val =
      {q : MaciasSpace | q.natVal.Prime ∧
        ∃ p ∈ primeDivisorSet n, ∃ γ : ℕ+, h ⟨p.val ^ (γ : ℕ)⟩ = q} := by
  by_cases hn1 : n = 1
  · subst hn1
    have h1 : (h ⟨1⟩).val = 1 :=
      congrArg MaciasSpace.val (homeomorph_apply_one h)
    simp only [h1, primeDivisorSet_one]
    ext q
    simp
  · have hn : 1 < n := lt_of_le_of_ne one_le (Ne.symm hn1)
    obtain ⟨γ₀, α₀, hq₀, hn_eq⟩ := homeomorph_of_one_lt h hn
    have hcoe_prod :
        ((h ⟨n⟩).val : ℕ) =
          ∏ p ∈ pnatPrimeFactors n, (h ⟨p ^ (γ₀ p : ℕ)⟩).natVal ^ (α₀ p : ℕ) := by
      rw [hn_eq, pnat_coe_prod]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [PNat.pow_coe]
      rfl
    ext q
    simp only [mem_primeDivisorSet_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun hq_prime ↦ ⟨?_, ?_⟩
    · intro hq_dvd
      rw [hcoe_prod] at hq_dvd
      obtain ⟨p, hp, hq_pow⟩ := prime_dvd_finset_prod hq_prime _ _ hq_dvd
      have hq_dvd_p : q.natVal ∣ (h ⟨p ^ (γ₀ p : ℕ)⟩).natVal :=
        hq_prime.dvd_of_dvd_pow hq_pow
      have hnat_eq : q.natVal = (h ⟨p ^ (γ₀ p : ℕ)⟩).natVal :=
        ((Nat.dvd_prime (hq₀ p hp)).mp hq_dvd_p).resolve_left hq_prime.ne_one
      exact ⟨⟨p⟩, mem_primeDivisorSet_iff_mem_pnatPrimeFactors.mpr hp, γ₀ p,
        MaciasSpace.natVal_injective hnat_eq.symm⟩
    · rintro ⟨p, hp, γ, hq_eq⟩
      let p₀ : ℕ+ := p.val
      have hp₀ : p₀ ∈ pnatPrimeFactors n :=
        mem_primeDivisorSet_iff_mem_pnatPrimeFactors.mp hp
      have hp₀_prime : (p₀ : ℕ).Prime := (mem_pnatPrimeFactors_iff.mp hp₀).1
      have hq_prime' : (h ⟨p₀ ^ (γ : ℕ)⟩).natVal.Prime := by
        rw [hq_eq]
        exact hq_prime
      have huniq : h ⟨p₀ ^ (γ : ℕ)⟩ = h ⟨p₀ ^ (γ₀ p₀ : ℕ)⟩ :=
        homeomorph_prime_unique h hp₀_prime hq_prime' (hq₀ p₀ hp₀)
      have hq_eq₀ : q = h ⟨p₀ ^ (γ₀ p₀ : ℕ)⟩ := hq_eq.symm.trans huniq
      have hval_eq : q.natVal = (h ⟨p₀ ^ (γ₀ p₀ : ℕ)⟩).natVal :=
        congrArg MaciasSpace.natVal hq_eq₀
      rw [hcoe_prod, hval_eq]
      exact (dvd_pow_self _ (α₀ p₀).ne_zero).trans
        (Finset.dvd_prod_of_mem
          (fun p' ↦ (h ⟨p' ^ (γ₀ p' : ℕ)⟩).natVal ^ (α₀ p' : ℕ)) hp₀)

/-- Image form of the sharp characterization of `primeDivisorSet (h ⟨n⟩).val`: it equals the
intersection of the set of primes in `MaciasSpace` with the image under `h` of the union of
`primePowerSet p.val` over `p ∈ primeDivisorSet n`. -/
theorem mainth_part3_repaired_image (h : MaciasSpace ≃ₜ MaciasSpace) (n : ℕ+) :
    primeDivisorSet (h ⟨n⟩).val =
      {q : MaciasSpace | q.natVal.Prime} ∩
        (h '' ⋃ p ∈ primeDivisorSet n, primePowerSet p.val) := by
  rw [mainth_part3_repaired h n]
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_image, Set.mem_iUnion, exists_prop,
    mem_primePowerSet_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨p, hp, γ, hq⟩
    exact ⟨⟨p.val ^ (γ : ℕ)⟩, ⟨p, hp, γ, rfl⟩, hq⟩
  · rintro ⟨x, ⟨p, hp, γ, hx⟩, hq⟩
    exact ⟨p, hp, γ, by rw [← MaciasSpace.ext hx, hq]⟩

/-- Necessary and sufficient condition for the literal prime-divisor image identity at `n : ℕ+`:
`h '' primeDivisorSet n = primeDivisorSet (h ⟨n⟩).val` holds if and only if `(h p).natVal` is
prime for every `p ∈ primeDivisorSet n`. -/
theorem mainth_part3_iff (h : MaciasSpace ≃ₜ MaciasSpace) (n : ℕ+) :
    h '' primeDivisorSet n = primeDivisorSet (h ⟨n⟩).val ↔
      ∀ p ∈ primeDivisorSet n, (h p).natVal.Prime := by
  constructor
  · intro heq p hp
    have him : h p ∈ primeDivisorSet (h ⟨n⟩).val := by
      rw [← heq]
      exact Set.mem_image_of_mem h hp
    exact (mem_primeDivisorSet_iff.mp him).1
  · intro hprime
    rw [mainth_part3_repaired h n]
    ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨hprime p hp, p, hp, 1, ?_⟩
      have hp_eq : (⟨p.val ^ ((1 : ℕ+) : ℕ)⟩ : MaciasSpace) = p :=
        MaciasSpace.ext (by simp)
      rw [hp_eq]
    · rintro ⟨hq_prime, p, hp, γ, hγ⟩
      have hp_prime : (p.val : ℕ).Prime := (mem_primeDivisorSet_iff.mp hp).1
      have hp_eq : (⟨p.val ^ ((1 : ℕ+) : ℕ)⟩ : MaciasSpace) = p :=
        MaciasSpace.ext (by simp)
      have h1_prime : (h ⟨p.val ^ ((1 : ℕ+) : ℕ)⟩).natVal.Prime := by
        rw [hp_eq]
        exact hprime p hp
      have hγ_prime : (h ⟨p.val ^ (γ : ℕ)⟩).natVal.Prime := by
        rw [hγ]
        exact hq_prime
      have huniq : h ⟨p.val ^ ((1 : ℕ+) : ℕ)⟩ = h ⟨p.val ^ (γ : ℕ)⟩ :=
        homeomorph_prime_unique h hp_prime h1_prime hγ_prime
      exact ⟨p, hp, by rw [← hp_eq, huniq, hγ]⟩

/-! ### Coprime-Set Invariance and Combined Main Theorem -/

/-- Every self-homeomorphism `h` of `MaciasSpace` maps `MaciasSpace.sigma n` onto
`MaciasSpace.sigma (h ⟨n⟩).val` for every `n : ℕ+`. -/
theorem mainth_part4 (h : MaciasSpace ≃ₜ MaciasSpace) (n : ℕ+) :
    h '' MaciasSpace.sigma n = MaciasSpace.sigma (h ⟨n⟩).val :=
  homeomorph_image_coprimeSet h n

/-- Combined main theorem on self-homeomorphisms `h` of `MaciasSpace`: `h` fixes
`MaciasSpace.ofNat 1`, preserves `primePowerSetAll`, maps primes dividing `n` via prime powers
into `primeDivisorSet (h ⟨n⟩).val`, and maps `MaciasSpace.sigma n` onto
`MaciasSpace.sigma (h ⟨n⟩).val`. -/
theorem mainth (h : MaciasSpace ≃ₜ MaciasSpace) :
    h (MaciasSpace.ofNat 1) = MaciasSpace.ofNat 1 ∧
      h '' primePowerSetAll = primePowerSetAll ∧
      (∀ n : ℕ+, primeDivisorSet (h ⟨n⟩).val =
        {q : MaciasSpace | q.natVal.Prime ∧
          ∃ p ∈ primeDivisorSet n, ∃ γ : ℕ+, h ⟨p.val ^ (γ : ℕ)⟩ = q}) ∧
      (∀ n : ℕ+, h '' MaciasSpace.sigma n = MaciasSpace.sigma (h ⟨n⟩).val) :=
  ⟨mainth_part1 h, mainth_part2 h, mainth_part3_repaired h, mainth_part4 h⟩

end Papers.arxiv_2411_06661
