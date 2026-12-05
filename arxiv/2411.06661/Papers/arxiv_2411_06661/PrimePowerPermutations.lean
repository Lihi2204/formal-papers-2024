module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhixon Macías, "On self-homeomorphisms of
   the Mac\'ias space", arXiv:2411.06661, https://arxiv.org/abs/2411.06661. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06661.CoprimeImages

/-!
# Prime-Power Permutations and Self-Homeomorphisms of `MaciasSpace`

This module formalizes the prime-power permutation constructions of self-homeomorphisms of
`MaciasSpace` in Section 3 of Jhixon Macías, "On self-homeomorphisms of the Macías space"
(`arXiv:2411.06661`), under standard Lean axioms:

1. **Single-prime power-set bijection construction**: given a prime `p`, subsets
   `A, A' ⊆ primePowerSet p`, and a bijection `σ : A ≃ A'` satisfying overlap compatibility
   `σ ⟨x, hx⟩ = σ.symm ⟨x, hx'⟩` for all `x ∈ A ∩ A'`, the piecewise map `primePowerFun A A' σ`
   is an involution (`primePowerFun_involutive`, bundled as `primePowerEquiv`) and defines a
   self-homeomorphism `primePowerHomeomorph` of `MaciasSpace` via `homeomorphOfImageCoprimeSet`.
   Specializing to `p = 2`, `A = A' = {2, 4}`, and the transposition `2 ↔ 4` (`twoFourSwapEquiv`)
   recovers `swapTwoFour` (`primePowerHomeomorph_two_swap_eq_swapTwoFour`).
2. **Necessity of overlap compatibility**: without overlap compatibility on `A ∩ A'`,
   `primePowerFun` can fail to be injective (`primePowerFun_not_injective_without_compat`) and
   need not be induced by any self-homeomorphism (`primePowerFun_not_homeomorph_without_compat`),
   as witnessed for `p = 2` by `A = {2, 4}`, `A' = {4, 8}`, and `2 ↦ 4, 4 ↦ 8`.
3. **Multi-prime power-set bijection construction**: distinct primes have disjoint prime-power
   sets (`disjoint_primePowerSet_of_ne`), so any family of bijections `σ p hp : A p ≃ A' p` across
   a nonempty collection `P` of primes with `A p, A' p ⊆ primePowerSet p` and overlap
   compatibility on each `A p ∩ A' p` induces an involution `multiPrimePowerFun`
   (`multiPrimePowerFun_involutive`, bundled as `multiPrimePowerEquiv`) and a self-homeomorphism
   `multiPrimePowerHomeomorph` of `MaciasSpace`, together with a counterexample when overlap
   compatibility fails (`multiPrimePowerFun_not_injective_without_compat`).

## Main declarations

- `Papers.arxiv_2411_06661.primePowerFun`,
  `Papers.arxiv_2411_06661.primePowerFun_def`,
  `Papers.arxiv_2411_06661.primePowerFun_of_mem_left`,
  `Papers.arxiv_2411_06661.primePowerFun_of_mem_right`,
  `Papers.arxiv_2411_06661.primePowerFun_of_not_mem`,
  `Papers.arxiv_2411_06661.primePowerFun_involutive`,
  `Papers.arxiv_2411_06661.primePowerFun_not_injective_without_compat`,
  `Papers.arxiv_2411_06661.primePowerFun_not_homeomorph_without_compat`.
- `Papers.arxiv_2411_06661.primePowerEquiv`,
  `Papers.arxiv_2411_06661.primePowerEquiv_apply`,
  `Papers.arxiv_2411_06661.primePowerEquiv_symm_apply`,
  `Papers.arxiv_2411_06661.primePowerEquiv_image_coprimeSet`,
  `Papers.arxiv_2411_06661.primePowerHomeomorph`,
  `Papers.arxiv_2411_06661.primePowerHomeomorph_apply`,
  `Papers.arxiv_2411_06661.primePowerHomeomorph_symm_apply`.
- `Papers.arxiv_2411_06661.twoFourSwapEquiv`,
  `Papers.arxiv_2411_06661.twoFourSet_subset_primePowerSet_two`,
  `Papers.arxiv_2411_06661.twoFourSwapEquiv_compat`,
  `Papers.arxiv_2411_06661.primePowerHomeomorph_two_swap_eq_swapTwoFour`.
- `Papers.arxiv_2411_06661.disjoint_primePowerSet_of_ne`,
  `Papers.arxiv_2411_06661.multiPrimePowerFun`,
  `Papers.arxiv_2411_06661.multiPrimePowerFun_def`,
  `Papers.arxiv_2411_06661.multiPrimePowerFun_of_mem_left`,
  `Papers.arxiv_2411_06661.multiPrimePowerFun_of_mem_right`,
  `Papers.arxiv_2411_06661.multiPrimePowerFun_of_not_mem`,
  `Papers.arxiv_2411_06661.multiPrimePowerFun_involutive`,
  `Papers.arxiv_2411_06661.multiPrimePowerFun_not_injective_without_compat`,
  `Papers.arxiv_2411_06661.multiPrimePowerEquiv`,
  `Papers.arxiv_2411_06661.multiPrimePowerEquiv_apply`,
  `Papers.arxiv_2411_06661.multiPrimePowerEquiv_symm_apply`,
  `Papers.arxiv_2411_06661.multiPrimePowerEquiv_image_coprimeSet`,
  `Papers.arxiv_2411_06661.multiPrimePowerHomeomorph`,
  `Papers.arxiv_2411_06661.multiPrimePowerHomeomorph_apply`,
  `Papers.arxiv_2411_06661.multiPrimePowerHomeomorph_symm_apply`.

## Source correspondence

- `arXiv:2411.06661`, Section 3, Example `\label{th2h}`:
  `primePowerFun`, `primePowerEquiv`, `primePowerHomeomorph`, `primePowerHomeomorph_apply`,
  `primePowerHomeomorph_symm_apply`.
- `arXiv:2411.06661`, Section 3, specialization remark following Example `\label{th2h}`:
  `twoFourSwapEquiv`, `primePowerHomeomorph_two_swap_eq_swapTwoFour`.
- `arXiv:2411.06661`, Section 3, Example `\label{th3h}`:
  `disjoint_primePowerSet_of_ne`, `multiPrimePowerFun`, `multiPrimePowerEquiv`,
  `multiPrimePowerHomeomorph`, `multiPrimePowerHomeomorph_apply`,
  `multiPrimePowerHomeomorph_symm_apply`.

## Formalization Notes

- In `arXiv:2411.06661`, Section 3, Examples `\label{th2h}` and `\label{th3h}`, the piecewise
  definition of `h` sends `n ∈ A_p` to `σ^p(n)` and `n ∈ A'_p` to `σ^{-p}(n)` without requiring
  `A_p` and `A'_p` to be disjoint or requiring overlap compatibility `σ^p(x) = σ^{-p}(x)` on
  `A_p ∩ A'_p`. When `A_p ∩ A'_p ≠ ∅` and `σ^p` is not an involution on the overlap (e.g.
  `p = 2`, `A_2 = {2, 4}`, `A'_2 = {4, 8}`, `σ^2(2) = 4`, `σ^2(4) = 8`), the two branches
  disagree at `4` and the priority-disambiguated map satisfies `h(2) = 4 = h(8)`, so it fails to
  be injective and is not a homeomorphism (`primePowerFun_not_injective_without_compat`,
  `primePowerFun_not_homeomorph_without_compat`,
  `multiPrimePowerFun_not_injective_without_compat`). Adding the overlap-compatibility condition
  on `A_p ∩ A'_p` restores bijectivity and continuity (`primePowerHomeomorph`,
  `multiPrimePowerHomeomorph`).
-/

@[expose] public section

namespace Papers.arxiv_2411_06661

open Set Topology

private lemma homeomorph_of_involutive_mem_primePowerSet
    (e : MaciasSpace ≃ MaciasSpace)
    (he_symm : ∀ x, e.symm x = e x)
    (hpow : ∀ x : MaciasSpace,
      e x = x ∨ ∃ p : ℕ+, x ∈ primePowerSet p ∧ e x ∈ primePowerSet p) :
    ∀ n : ℕ+, e '' MaciasSpace.sigma n = MaciasSpace.sigma (e ⟨n⟩).val := by
  have hmem : ∀ (n : ℕ+) (x : MaciasSpace),
      e x ∈ MaciasSpace.sigma n ↔ x ∈ MaciasSpace.sigma n := by
    intro n x
    rcases hpow x with hx | ⟨p, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    · rw [hx]
    · simp only [MaciasSpace.mem_sigma_iff, MaciasSpace.natVal_def, hk₁, hk₂, PNat.pow_coe]
      rw [Nat.coprime_pow_right_iff k₂.pos, Nat.coprime_pow_right_iff k₁.pos]
  intro n
  have hset : MaciasSpace.sigma (e ⟨n⟩).val = MaciasSpace.sigma n := by
    rcases hpow ⟨n⟩ with hn | ⟨p, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    · have hval : (e ⟨n⟩).val = n := congrArg MaciasSpace.val hn
      rw [hval]
    · have hk₁' : n = p ^ (k₁ : ℕ) := hk₁
      rw [hk₂, hk₁', sigma_pow, sigma_pow]
  rw [hset]
  ext y
  rw [e.image_eq_preimage_symm]
  simp only [Set.mem_preimage, he_symm]
  exact hmem n y

/-! ### Single-Prime Power-Set Bijection Construction -/

/-- Piecewise map on `MaciasSpace` induced by a bijection `σ : A ≃ A'`, sending `x ∈ A` to
`σ ⟨x, hx⟩`, `x ∈ A' \ A` to `σ.symm ⟨x, hx'⟩`, and fixing all points outside `A ∪ A'`. -/
noncomputable def primePowerFun (A A' : Set MaciasSpace) (σ : A ≃ A')
    (x : MaciasSpace) : MaciasSpace := by
  classical
  exact if hx : x ∈ A then (σ ⟨x, hx⟩ : MaciasSpace)
    else if hx' : x ∈ A' then (σ.symm ⟨x, hx'⟩ : MaciasSpace)
    else x

/-- Definitional unfolding of `primePowerFun`. -/
theorem primePowerFun_def (A A' : Set MaciasSpace) (σ : A ≃ A') (x : MaciasSpace) :
    primePowerFun A A' σ x =
      @dite MaciasSpace (x ∈ A) (Classical.propDecidable _)
        (fun hx ↦ (σ ⟨x, hx⟩ : MaciasSpace))
        (fun _ ↦ @dite MaciasSpace (x ∈ A') (Classical.propDecidable _)
          (fun hx' ↦ (σ.symm ⟨x, hx'⟩ : MaciasSpace))
          (fun _ ↦ x)) :=
  rfl

/-- Evaluation of `primePowerFun A A' σ` at a point `x ∈ A`. -/
theorem primePowerFun_of_mem_left {A A' : Set MaciasSpace} (σ : A ≃ A')
    {x : MaciasSpace} (hx : x ∈ A) :
    primePowerFun A A' σ x = (σ ⟨x, hx⟩ : MaciasSpace) := by
  classical
  rw [primePowerFun_def]
  split_ifs
  rfl

/-- Evaluation of `primePowerFun A A' σ` at a point `x ∈ A'` under overlap compatibility on
`A ∩ A'`. -/
theorem primePowerFun_of_mem_right {A A' : Set MaciasSpace} (σ : A ≃ A')
    (hcompat : ∀ y : MaciasSpace, (hy : y ∈ A) → (hy' : y ∈ A') →
      (σ ⟨y, hy⟩ : MaciasSpace) = (σ.symm ⟨y, hy'⟩ : MaciasSpace))
    {x : MaciasSpace} (hx' : x ∈ A') :
    primePowerFun A A' σ x = (σ.symm ⟨x, hx'⟩ : MaciasSpace) := by
  classical
  rw [primePowerFun_def]
  split_ifs with hx
  · exact hcompat x hx hx'
  · rfl

private lemma primePowerFun_of_not_mem_left {A A' : Set MaciasSpace} (σ : A ≃ A')
    {x : MaciasSpace} (hx : x ∉ A) (hx' : x ∈ A') :
    primePowerFun A A' σ x = (σ.symm ⟨x, hx'⟩ : MaciasSpace) := by
  classical
  rw [primePowerFun_def]
  split_ifs
  rfl

/-- Evaluation of `primePowerFun A A' σ` at a point outside `A ∪ A'`. -/
theorem primePowerFun_of_not_mem {A A' : Set MaciasSpace} (σ : A ≃ A')
    {x : MaciasSpace} (hx : x ∉ A) (hx' : x ∉ A') :
    primePowerFun A A' σ x = x := by
  classical
  rw [primePowerFun_def]
  split_ifs
  rfl

/-- Under overlap compatibility on `A ∩ A'`, `primePowerFun A A' σ` is an involution. -/
theorem primePowerFun_involutive (A A' : Set MaciasSpace) (σ : A ≃ A')
    (hcompat : ∀ x : MaciasSpace, (hx : x ∈ A) → (hx' : x ∈ A') →
      (σ ⟨x, hx⟩ : MaciasSpace) = (σ.symm ⟨x, hx'⟩ : MaciasSpace)) :
    Function.Involutive (primePowerFun A A' σ) := by
  intro x
  classical
  by_cases hx : x ∈ A
  · rw [primePowerFun_of_mem_left σ hx]
    have hy' : (σ ⟨x, hx⟩ : MaciasSpace) ∈ A' := (σ ⟨x, hx⟩).2
    rw [primePowerFun_of_mem_right σ hcompat hy']
    simp
  · by_cases hx' : x ∈ A'
    · rw [primePowerFun_of_mem_right σ hcompat hx']
      have hy : (σ.symm ⟨x, hx'⟩ : MaciasSpace) ∈ A := (σ.symm ⟨x, hx'⟩).2
      rw [primePowerFun_of_mem_left σ hy]
      simp
    · rw [primePowerFun_of_not_mem σ hx hx', primePowerFun_of_not_mem σ hx hx']

private def ceLeftSet : Set MaciasSpace :=
  {MaciasSpace.ofNat 2, MaciasSpace.ofNat 4}

private def ceRightSet : Set MaciasSpace :=
  {MaciasSpace.ofNat 4, MaciasSpace.ofNat 8}

private lemma ceLeftSet_subset : ceLeftSet ⊆ primePowerSet 2 := by
  intro x hx
  rw [mem_primePowerSet_iff]
  rcases hx with rfl | rfl
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

private lemma ceRightSet_subset : ceRightSet ⊆ primePowerSet 2 := by
  intro x hx
  rw [mem_primePowerSet_iff]
  rcases hx with rfl | rfl
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

private def ceSigma : ceLeftSet ≃ ceRightSet where
  toFun x :=
    if (x : MaciasSpace) = MaciasSpace.ofNat 2 then
      ⟨MaciasSpace.ofNat 4, Or.inl rfl⟩
    else
      ⟨MaciasSpace.ofNat 8, Or.inr rfl⟩
  invFun y :=
    if (y : MaciasSpace) = MaciasSpace.ofNat 4 then
      ⟨MaciasSpace.ofNat 2, Or.inl rfl⟩
    else
      ⟨MaciasSpace.ofNat 4, Or.inr rfl⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    rcases hx with rfl | rfl <;> exact Subtype.ext (by decide)
  right_inv y := by
    rcases y with ⟨y, hy⟩
    rcases hy with rfl | rfl <;> exact Subtype.ext (by decide)

/-- Without overlap compatibility on `A ∩ A'`, `primePowerFun` can fail to be injective: for
`p = 2`, `A = {2, 4} ⊆ primePowerSet 2`, `A' = {4, 8} ⊆ primePowerSet 2`, and `σ : A ≃ A'` sending
`2 ↦ 4` and `4 ↦ 8`, both `2` and `8` map to `4`. -/
theorem primePowerFun_not_injective_without_compat :
    ∃ (A A' : Set MaciasSpace) (σ : A ≃ A'),
      A ⊆ primePowerSet 2 ∧
      A' ⊆ primePowerSet 2 ∧
      primePowerFun A A' σ (MaciasSpace.ofNat 2) =
        primePowerFun A A' σ (MaciasSpace.ofNat 8) ∧
      ¬ Function.Injective (primePowerFun A A' σ) := by
  have h2_eq : primePowerFun ceLeftSet ceRightSet ceSigma (MaciasSpace.ofNat 2) =
      MaciasSpace.ofNat 4 := by
    rw [primePowerFun_of_mem_left ceSigma (Or.inl rfl : MaciasSpace.ofNat 2 ∈ ceLeftSet)]
    decide
  have h8_eq : primePowerFun ceLeftSet ceRightSet ceSigma (MaciasSpace.ofNat 8) =
      MaciasSpace.ofNat 4 := by
    have h8_nmem : MaciasSpace.ofNat 8 ∉ ceLeftSet := by
      rintro (h | h) <;> exact absurd h (by decide)
    rw [primePowerFun_of_not_mem_left ceSigma h8_nmem
      (Or.inr rfl : MaciasSpace.ofNat 8 ∈ ceRightSet)]
    decide
  have heq : primePowerFun ceLeftSet ceRightSet ceSigma (MaciasSpace.ofNat 2) =
      primePowerFun ceLeftSet ceRightSet ceSigma (MaciasSpace.ofNat 8) :=
    h2_eq.trans h8_eq.symm
  refine ⟨ceLeftSet, ceRightSet, ceSigma, ceLeftSet_subset, ceRightSet_subset, heq,
    fun hinj ↦ absurd (hinj heq) (by decide)⟩

/-- Without overlap compatibility on `A ∩ A'`, `primePowerFun` need not be induced by any
self-homeomorphism of `MaciasSpace`. -/
theorem primePowerFun_not_homeomorph_without_compat :
    ∃ (A A' : Set MaciasSpace) (σ : A ≃ A'),
      A ⊆ primePowerSet 2 ∧
      A' ⊆ primePowerSet 2 ∧
      ¬ ∃ h : MaciasSpace ≃ₜ MaciasSpace,
        (h : MaciasSpace → MaciasSpace) = primePowerFun A A' σ := by
  obtain ⟨A, A', σ, hA, hA', heq, _⟩ := primePowerFun_not_injective_without_compat
  refine ⟨A, A', σ, hA, hA', ?_⟩
  rintro ⟨h, hh⟩
  have h28 : h (MaciasSpace.ofNat 2) = h (MaciasSpace.ofNat 8) := by
    rw [hh]
    exact heq
  exact absurd (h.injective h28) (by decide)

/-- The bijection `MaciasSpace ≃ MaciasSpace` induced by `primePowerFun A A' σ` under overlap
compatibility on `A ∩ A'`. -/
noncomputable def primePowerEquiv (A A' : Set MaciasSpace) (σ : A ≃ A')
    (hcompat : ∀ x : MaciasSpace, (hx : x ∈ A) → (hx' : x ∈ A') →
      (σ ⟨x, hx⟩ : MaciasSpace) = (σ.symm ⟨x, hx'⟩ : MaciasSpace)) :
    MaciasSpace ≃ MaciasSpace where
  toFun := primePowerFun A A' σ
  invFun := primePowerFun A A' σ
  left_inv := primePowerFun_involutive A A' σ hcompat
  right_inv := primePowerFun_involutive A A' σ hcompat

/-- Evaluation of `primePowerEquiv`. -/
@[simp, grind =]
theorem primePowerEquiv_apply (A A' : Set MaciasSpace) (σ : A ≃ A')
    (hcompat : ∀ x : MaciasSpace, (hx : x ∈ A) → (hx' : x ∈ A') →
      (σ ⟨x, hx⟩ : MaciasSpace) = (σ.symm ⟨x, hx'⟩ : MaciasSpace))
    (x : MaciasSpace) :
    primePowerEquiv A A' σ hcompat x = primePowerFun A A' σ x :=
  rfl

/-- Evaluation of `(primePowerEquiv A A' σ hcompat).symm`. -/
@[simp, grind =]
theorem primePowerEquiv_symm_apply (A A' : Set MaciasSpace) (σ : A ≃ A')
    (hcompat : ∀ x : MaciasSpace, (hx : x ∈ A) → (hx' : x ∈ A') →
      (σ ⟨x, hx⟩ : MaciasSpace) = (σ.symm ⟨x, hx'⟩ : MaciasSpace))
    (x : MaciasSpace) :
    (primePowerEquiv A A' σ hcompat).symm x = primePowerFun A A' σ x :=
  rfl

/-- A single-prime power-set bijection satisfies the coprime-set image condition for
`homeomorphOfImageCoprimeSet`. -/
theorem primePowerEquiv_image_coprimeSet (p : ℕ+) (hp : (p : ℕ).Prime)
    (A A' : Set MaciasSpace) (hA : A ⊆ primePowerSet p) (hA' : A' ⊆ primePowerSet p)
    (σ : A ≃ A')
    (hcompat : ∀ x : MaciasSpace, (hx : x ∈ A) → (hx' : x ∈ A') →
      (σ ⟨x, hx⟩ : MaciasSpace) = (σ.symm ⟨x, hx'⟩ : MaciasSpace)) :
    ∀ n : ℕ+,
      primePowerEquiv A A' σ hcompat '' MaciasSpace.sigma n =
        MaciasSpace.sigma (primePowerEquiv A A' σ hcompat ⟨n⟩).val := by
  classical
  intro n
  by_cases hn1 : n = 1
  · subst hn1
    have h1_not_pow : (⟨1⟩ : MaciasSpace) ∉ primePowerSet p := by
      rintro ⟨k, hk⟩
      have hpow1 : (p : ℕ) ^ (k : ℕ) = 1 := by
        rw [← PNat.pow_coe, ← hk]
        rfl
      exact absurd hpow1 (Nat.one_lt_pow k.ne_zero hp.one_lt).ne'
    have h1_fix : primePowerEquiv A A' σ hcompat ⟨1⟩ = ⟨1⟩ := by
      rw [primePowerEquiv_apply,
        primePowerFun_of_not_mem σ (fun h ↦ h1_not_pow (hA h)) (fun h ↦ h1_not_pow (hA' h))]
    have h1_val : (primePowerEquiv A A' σ hcompat ⟨1⟩).val = 1 :=
      congrArg MaciasSpace.val h1_fix
    rw [h1_val, MaciasSpace.sigma_one, Set.image_univ,
      (primePowerEquiv A A' σ hcompat).surjective.range_eq]
  · refine homeomorph_of_involutive_mem_primePowerSet _ (fun _ ↦ rfl) (fun x ↦ ?_) n
    by_cases hx : x ∈ A
    · refine Or.inr ⟨p, hA hx, ?_⟩
      rw [primePowerEquiv_apply, primePowerFun_of_mem_left σ hx]
      exact hA' (σ ⟨x, hx⟩).2
    · by_cases hx' : x ∈ A'
      · refine Or.inr ⟨p, hA' hx', ?_⟩
        rw [primePowerEquiv_apply, primePowerFun_of_mem_right σ hcompat hx']
        exact hA (σ.symm ⟨x, hx'⟩).2
      · refine Or.inl ?_
        rw [primePowerEquiv_apply, primePowerFun_of_not_mem σ hx hx']

/-- The self-homeomorphism of `MaciasSpace` induced by a bijection `σ : A ≃ A'` between subsets
`A, A' ⊆ primePowerSet p` for a prime `p`, under overlap compatibility on `A ∩ A'`. -/
noncomputable def primePowerHomeomorph (p : ℕ+) (hp : (p : ℕ).Prime)
    (A A' : Set MaciasSpace) (hA : A ⊆ primePowerSet p) (hA' : A' ⊆ primePowerSet p)
    (σ : A ≃ A')
    (hcompat : ∀ x : MaciasSpace, (hx : x ∈ A) → (hx' : x ∈ A') →
      (σ ⟨x, hx⟩ : MaciasSpace) = (σ.symm ⟨x, hx'⟩ : MaciasSpace)) :
    MaciasSpace ≃ₜ MaciasSpace :=
  homeomorphOfImageCoprimeSet
    (primePowerEquiv A A' σ hcompat)
    (primePowerEquiv_image_coprimeSet p hp A A' hA hA' σ hcompat)

/-- Evaluation of `primePowerHomeomorph`. -/
@[simp, grind =]
theorem primePowerHomeomorph_apply (p : ℕ+) (hp : (p : ℕ).Prime)
    (A A' : Set MaciasSpace) (hA : A ⊆ primePowerSet p) (hA' : A' ⊆ primePowerSet p)
    (σ : A ≃ A')
    (hcompat : ∀ x : MaciasSpace, (hx : x ∈ A) → (hx' : x ∈ A') →
      (σ ⟨x, hx⟩ : MaciasSpace) = (σ.symm ⟨x, hx'⟩ : MaciasSpace))
    (x : MaciasSpace) :
    primePowerHomeomorph p hp A A' hA hA' σ hcompat x = primePowerFun A A' σ x :=
  rfl

/-- Evaluation of `(primePowerHomeomorph ...).symm`. -/
@[simp, grind =]
theorem primePowerHomeomorph_symm_apply (p : ℕ+) (hp : (p : ℕ).Prime)
    (A A' : Set MaciasSpace) (hA : A ⊆ primePowerSet p) (hA' : A' ⊆ primePowerSet p)
    (σ : A ≃ A')
    (hcompat : ∀ x : MaciasSpace, (hx : x ∈ A) → (hx' : x ∈ A') →
      (σ ⟨x, hx⟩ : MaciasSpace) = (σ.symm ⟨x, hx'⟩ : MaciasSpace))
    (x : MaciasSpace) :
    (primePowerHomeomorph p hp A A' hA hA' σ hcompat).symm x = primePowerFun A A' σ x :=
  rfl

/-- The transposition on `{MaciasSpace.ofNat 2, MaciasSpace.ofNat 4}` swapping `2` and `4`. -/
def twoFourSwapEquiv :
    ({MaciasSpace.ofNat 2, MaciasSpace.ofNat 4} : Set MaciasSpace) ≃
      ({MaciasSpace.ofNat 2, MaciasSpace.ofNat 4} : Set MaciasSpace) where
  toFun x :=
    if (x : MaciasSpace) = MaciasSpace.ofNat 2 then
      ⟨MaciasSpace.ofNat 4, Or.inr rfl⟩
    else
      ⟨MaciasSpace.ofNat 2, Or.inl rfl⟩
  invFun x :=
    if (x : MaciasSpace) = MaciasSpace.ofNat 2 then
      ⟨MaciasSpace.ofNat 4, Or.inr rfl⟩
    else
      ⟨MaciasSpace.ofNat 2, Or.inl rfl⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    rcases hx with rfl | rfl <;> exact Subtype.ext (by decide)
  right_inv x := by
    rcases x with ⟨x, hx⟩
    rcases hx with rfl | rfl <;> exact Subtype.ext (by decide)

/-- The set `{MaciasSpace.ofNat 2, MaciasSpace.ofNat 4}` is contained in `primePowerSet 2`. -/
theorem twoFourSet_subset_primePowerSet_two :
    ({MaciasSpace.ofNat 2, MaciasSpace.ofNat 4} : Set MaciasSpace) ⊆ primePowerSet 2 :=
  ceLeftSet_subset

/-- `twoFourSwapEquiv` satisfies overlap compatibility. -/
theorem twoFourSwapEquiv_compat :
    ∀ x : MaciasSpace,
      (hx : x ∈ ({MaciasSpace.ofNat 2, MaciasSpace.ofNat 4} : Set MaciasSpace)) →
      (hx' : x ∈ ({MaciasSpace.ofNat 2, MaciasSpace.ofNat 4} : Set MaciasSpace)) →
      (twoFourSwapEquiv ⟨x, hx⟩ : MaciasSpace) =
        (twoFourSwapEquiv.symm ⟨x, hx'⟩ : MaciasSpace) :=
  fun _ _ _ ↦ rfl

/-- Specializing `primePowerHomeomorph` to `p = 2`, `A = A' = {2, 4}`, and the transposition
`2 ↔ 4` recovers `swapTwoFour`. -/
theorem primePowerHomeomorph_two_swap_eq_swapTwoFour :
    primePowerHomeomorph 2 (by decide)
      {MaciasSpace.ofNat 2, MaciasSpace.ofNat 4}
      {MaciasSpace.ofNat 2, MaciasSpace.ofNat 4}
      twoFourSet_subset_primePowerSet_two
      twoFourSet_subset_primePowerSet_two
      twoFourSwapEquiv
      twoFourSwapEquiv_compat = swapTwoFour := by
  have hp2 : ((2 : ℕ+) : ℕ).Prime := by decide
  change primePowerHomeomorph 2 hp2
    {MaciasSpace.ofNat 2, MaciasSpace.ofNat 4}
    {MaciasSpace.ofNat 2, MaciasSpace.ofNat 4}
    twoFourSet_subset_primePowerSet_two
    twoFourSet_subset_primePowerSet_two
    twoFourSwapEquiv
    twoFourSwapEquiv_compat = swapTwoFour
  ext x
  rw [primePowerHomeomorph_apply, swapTwoFour_apply]
  by_cases h2 : x = MaciasSpace.ofNat 2
  · subst h2
    rw [primePowerFun_of_mem_left twoFourSwapEquiv
      (Or.inl rfl : MaciasSpace.ofNat 2 ∈
        ({MaciasSpace.ofNat 2, MaciasSpace.ofNat 4} : Set MaciasSpace)),
      swapTwoFourFun_two]
    decide
  · by_cases h4 : x = MaciasSpace.ofNat 4
    · subst h4
      rw [primePowerFun_of_mem_left twoFourSwapEquiv
        (Or.inr rfl : MaciasSpace.ofNat 4 ∈
          ({MaciasSpace.ofNat 2, MaciasSpace.ofNat 4} : Set MaciasSpace)),
        swapTwoFourFun_four]
      decide
    · have hx_nmem : x ∉ ({MaciasSpace.ofNat 2, MaciasSpace.ofNat 4} : Set MaciasSpace) := by
        rintro (rfl | rfl)
        · exact h2 rfl
        · exact h4 rfl
      rw [primePowerFun_of_not_mem twoFourSwapEquiv hx_nmem hx_nmem,
        swapTwoFourFun_of_ne h2 h4]

/-! ### Multi-Prime Power-Set Bijection Construction -/

/-- For distinct primes `p ≠ q`, `primePowerSet p` and `primePowerSet q` are disjoint. -/
theorem disjoint_primePowerSet_of_ne {p q : ℕ+}
    (hp : (p : ℕ).Prime) (hq : (q : ℕ).Prime) (hpq : p ≠ q) :
    Disjoint (primePowerSet p) (primePowerSet q) := by
  rw [Set.disjoint_left]
  rintro x ⟨k, hxk⟩ ⟨m, hxm⟩
  have hpow : (p : ℕ) ^ (k : ℕ) = (q : ℕ) ^ (m : ℕ) :=
    congrArg PNat.val (hxk.symm.trans hxm)
  have hdvd : (p : ℕ) ∣ (q : ℕ) ^ (m : ℕ) := by
    rw [← hpow]
    exact dvd_pow_self (p : ℕ) k.ne_zero
  have hpq_nat : (p : ℕ) = (q : ℕ) :=
    ((Nat.dvd_prime hq).mp (hp.dvd_of_dvd_pow hdvd)).resolve_left hp.ne_one
  exact hpq (PNat.eq hpq_nat)

private lemma eq_of_mem_primePowerSet {P : Set ℕ+} (hP : ∀ p ∈ P, (p : ℕ).Prime)
    {p q : ℕ+} (hp : p ∈ P) (hq : q ∈ P) {x : MaciasSpace}
    (hxp : x ∈ primePowerSet p) (hxq : x ∈ primePowerSet q) :
    p = q := by
  by_contra hpq
  exact (Set.disjoint_left.mp
    (disjoint_primePowerSet_of_ne (hP p hp) (hP q hq) hpq)) hxp hxq

/-- Piecewise map on `MaciasSpace` induced by a family of bijections `σ p hp : A p ≃ A' p`
over `p ∈ P`, sending `x ∈ ⋃ p ∈ P, A p` to `σ p hp x`,
`x ∈ (⋃ p ∈ P, A' p) \ (⋃ p ∈ P, A p)` to `(σ p hp).symm x`, and fixing all other points. -/
noncomputable def multiPrimePowerFun (P : Set ℕ+)
    (A A' : ℕ+ → Set MaciasSpace) (σ : ∀ p ∈ P, A p ≃ A' p)
    (x : MaciasSpace) : MaciasSpace := by
  classical
  exact if hx : ∃ p ∈ P, x ∈ A p then
    (σ hx.choose hx.choose_spec.1 ⟨x, hx.choose_spec.2⟩ : MaciasSpace)
  else if hx' : ∃ p ∈ P, x ∈ A' p then
    ((σ hx'.choose hx'.choose_spec.1).symm ⟨x, hx'.choose_spec.2⟩ : MaciasSpace)
  else x

/-- Definitional unfolding of `multiPrimePowerFun`. -/
theorem multiPrimePowerFun_def (P : Set ℕ+)
    (A A' : ℕ+ → Set MaciasSpace) (σ : ∀ p ∈ P, A p ≃ A' p)
    (x : MaciasSpace) :
    multiPrimePowerFun P A A' σ x =
      @dite MaciasSpace (∃ p ∈ P, x ∈ A p) (Classical.propDecidable _)
        (fun hx ↦ (σ hx.choose hx.choose_spec.1 ⟨x, hx.choose_spec.2⟩ : MaciasSpace))
        (fun _ ↦ @dite MaciasSpace (∃ p ∈ P, x ∈ A' p) (Classical.propDecidable _)
          (fun hx' ↦
            ((σ hx'.choose hx'.choose_spec.1).symm ⟨x, hx'.choose_spec.2⟩ : MaciasSpace))
          (fun _ ↦ x)) :=
  rfl

/-- Evaluation of `multiPrimePowerFun P A A' σ` when `p ∈ P` and `x ∈ A p`. -/
theorem multiPrimePowerFun_of_mem_left {P : Set ℕ+}
    (hP : ∀ p ∈ P, (p : ℕ).Prime)
    {A : ℕ+ → Set MaciasSpace} (hA : ∀ p ∈ P, A p ⊆ primePowerSet p)
    (A' : ℕ+ → Set MaciasSpace) (σ : ∀ p ∈ P, A p ≃ A' p)
    {p : ℕ+} (hp : p ∈ P) {x : MaciasSpace} (hx : x ∈ A p) :
    multiPrimePowerFun P A A' σ x = (σ p hp ⟨x, hx⟩ : MaciasSpace) := by
  classical
  rw [multiPrimePowerFun_def]
  split_ifs with h1
  · obtain rfl : h1.choose = p :=
      eq_of_mem_primePowerSet hP h1.choose_spec.1 hp
        (hA h1.choose h1.choose_spec.1 h1.choose_spec.2) (hA p hp hx)
    rfl
  · exact absurd ⟨p, hp, hx⟩ h1
  · exact absurd ⟨p, hp, hx⟩ h1

private lemma multiPrimePowerFun_of_not_mem_left {P : Set ℕ+}
    (A A' : ℕ+ → Set MaciasSpace) (σ : ∀ p ∈ P, A p ≃ A' p)
    {x : MaciasSpace} (hx : ∀ p ∈ P, x ∉ A p)
    {p : ℕ+} (hp : p ∈ P) (hx' : x ∈ A' p)
    (huniq : ∀ q ∈ P, x ∈ A' q → q = p) :
    multiPrimePowerFun P A A' σ x = ((σ p hp).symm ⟨x, hx'⟩ : MaciasSpace) := by
  classical
  rw [multiPrimePowerFun_def]
  split_ifs with h1 h2
  · obtain ⟨q, hq, hxq⟩ := h1
    exact absurd hxq (hx q hq)
  · obtain rfl : h2.choose = p := huniq h2.choose h2.choose_spec.1 h2.choose_spec.2
    rfl
  · exact absurd ⟨p, hp, hx'⟩ h2

/-- Evaluation of `multiPrimePowerFun P A A' σ` when `p ∈ P` and `x ∈ A' p`, under overlap
compatibility on `A p ∩ A' p`. -/
theorem multiPrimePowerFun_of_mem_right {P : Set ℕ+}
    (hP : ∀ p ∈ P, (p : ℕ).Prime)
    {A A' : ℕ+ → Set MaciasSpace}
    (hA : ∀ p ∈ P, A p ⊆ primePowerSet p)
    (hA' : ∀ p ∈ P, A' p ⊆ primePowerSet p)
    (σ : ∀ p ∈ P, A p ≃ A' p)
    (hcompat : ∀ p (hp : p ∈ P), ∀ y : MaciasSpace, (hy : y ∈ A p) → (hy' : y ∈ A' p) →
      (σ p hp ⟨y, hy⟩ : MaciasSpace) = ((σ p hp).symm ⟨y, hy'⟩ : MaciasSpace))
    {p : ℕ+} (hp : p ∈ P) {x : MaciasSpace} (hx' : x ∈ A' p) :
    multiPrimePowerFun P A A' σ x = ((σ p hp).symm ⟨x, hx'⟩ : MaciasSpace) := by
  classical
  by_cases h1 : ∃ q ∈ P, x ∈ A q
  · obtain ⟨q, hq, hxq⟩ := h1
    obtain rfl : q = p :=
      eq_of_mem_primePowerSet hP hq hp (hA q hq hxq) (hA' p hp hx')
    rw [multiPrimePowerFun_of_mem_left hP hA A' σ hq hxq]
    exact hcompat q hq x hxq hx'
  · push Not at h1
    refine multiPrimePowerFun_of_not_mem_left A A' σ h1 hp hx' fun q hq hx'q ↦ ?_
    exact eq_of_mem_primePowerSet hP hq hp (hA' q hq hx'q) (hA' p hp hx')

/-- Evaluation of `multiPrimePowerFun P A A' σ` at a point outside `⋃ p ∈ P, (A p ∪ A' p)`. -/
theorem multiPrimePowerFun_of_not_mem {P : Set ℕ+}
    (A A' : ℕ+ → Set MaciasSpace) (σ : ∀ p ∈ P, A p ≃ A' p)
    {x : MaciasSpace} (hx : ∀ p ∈ P, x ∉ A p) (hx' : ∀ p ∈ P, x ∉ A' p) :
    multiPrimePowerFun P A A' σ x = x := by
  classical
  rw [multiPrimePowerFun_def]
  split_ifs with h1 h2
  · obtain ⟨p, hp, hxp⟩ := h1
    exact absurd hxp (hx p hp)
  · obtain ⟨p, hp, hx'p⟩ := h2
    exact absurd hx'p (hx' p hp)
  · rfl

/-- Under overlap compatibility on each `A p ∩ A' p`, `multiPrimePowerFun P A A' σ` is an
involution. -/
theorem multiPrimePowerFun_involutive
    (P : Set ℕ+) (hP : ∀ p ∈ P, (p : ℕ).Prime)
    (A A' : ℕ+ → Set MaciasSpace)
    (hA : ∀ p ∈ P, A p ⊆ primePowerSet p)
    (hA' : ∀ p ∈ P, A' p ⊆ primePowerSet p)
    (σ : ∀ p ∈ P, A p ≃ A' p)
    (hcompat : ∀ p (hp : p ∈ P), ∀ x : MaciasSpace, (hx : x ∈ A p) → (hx' : x ∈ A' p) →
      (σ p hp ⟨x, hx⟩ : MaciasSpace) = ((σ p hp).symm ⟨x, hx'⟩ : MaciasSpace)) :
    Function.Involutive (multiPrimePowerFun P A A' σ) := by
  intro x
  classical
  by_cases h1 : ∃ p ∈ P, x ∈ A p
  · obtain ⟨p, hp, hx⟩ := h1
    rw [multiPrimePowerFun_of_mem_left hP hA A' σ hp hx]
    have hy' : (σ p hp ⟨x, hx⟩ : MaciasSpace) ∈ A' p := (σ p hp ⟨x, hx⟩).2
    rw [multiPrimePowerFun_of_mem_right hP hA hA' σ hcompat hp hy']
    simp
  · by_cases h2 : ∃ p ∈ P, x ∈ A' p
    · obtain ⟨p, hp, hx'⟩ := h2
      rw [multiPrimePowerFun_of_mem_right hP hA hA' σ hcompat hp hx']
      have hy : ((σ p hp).symm ⟨x, hx'⟩ : MaciasSpace) ∈ A p :=
        ((σ p hp).symm ⟨x, hx'⟩).2
      rw [multiPrimePowerFun_of_mem_left hP hA A' σ hp hy]
      simp
    · push Not at h1 h2
      rw [multiPrimePowerFun_of_not_mem A A' σ h1 h2,
        multiPrimePowerFun_of_not_mem A A' σ h1 h2]

/-- Without overlap compatibility on each `A p ∩ A' p`, `multiPrimePowerFun` can fail to be
injective even for `P = {2}`. -/
theorem multiPrimePowerFun_not_injective_without_compat :
    ∃ (A A' : ℕ+ → Set MaciasSpace) (σ : ∀ p ∈ ({2} : Set ℕ+), A p ≃ A' p),
      (∀ p ∈ ({2} : Set ℕ+), A p ⊆ primePowerSet p) ∧
      (∀ p ∈ ({2} : Set ℕ+), A' p ⊆ primePowerSet p) ∧
      multiPrimePowerFun ({2} : Set ℕ+) A A' σ (MaciasSpace.ofNat 2) =
        multiPrimePowerFun ({2} : Set ℕ+) A A' σ (MaciasSpace.ofNat 8) ∧
      ¬ Function.Injective (multiPrimePowerFun ({2} : Set ℕ+) A A' σ) := by
  let A : ℕ+ → Set MaciasSpace := fun _ ↦ ceLeftSet
  let A' : ℕ+ → Set MaciasSpace := fun _ ↦ ceRightSet
  let σ : ∀ p ∈ ({2} : Set ℕ+), A p ≃ A' p := fun _ _ ↦ ceSigma
  have hP : ∀ p ∈ ({2} : Set ℕ+), (p : ℕ).Prime := by
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact Nat.prime_two
  have hA : ∀ p ∈ ({2} : Set ℕ+), A p ⊆ primePowerSet p := by
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact ceLeftSet_subset
  have hA' : ∀ p ∈ ({2} : Set ℕ+), A' p ⊆ primePowerSet p := by
    intro p hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact ceRightSet_subset
  have h2_eq : multiPrimePowerFun ({2} : Set ℕ+) A A' σ (MaciasSpace.ofNat 2) =
      MaciasSpace.ofNat 4 := by
    rw [multiPrimePowerFun_of_mem_left hP hA A' σ (Set.mem_singleton 2)
      (Or.inl rfl : MaciasSpace.ofNat 2 ∈ A 2)]
    decide
  have h8_eq : multiPrimePowerFun ({2} : Set ℕ+) A A' σ (MaciasSpace.ofNat 8) =
      MaciasSpace.ofNat 4 := by
    have h8_nmem : ∀ p ∈ ({2} : Set ℕ+), MaciasSpace.ofNat 8 ∉ A p := by
      intro p _ h8
      rcases h8 with h | h <;> exact absurd h (by decide)
    rw [multiPrimePowerFun_of_not_mem_left A A' σ h8_nmem (Set.mem_singleton 2)
      (Or.inr rfl : MaciasSpace.ofNat 8 ∈ A' 2) (fun q hq _ ↦ hq)]
    decide
  have heq : multiPrimePowerFun ({2} : Set ℕ+) A A' σ (MaciasSpace.ofNat 2) =
      multiPrimePowerFun ({2} : Set ℕ+) A A' σ (MaciasSpace.ofNat 8) :=
    h2_eq.trans h8_eq.symm
  refine ⟨A, A', σ, hA, hA', heq, fun hinj ↦ absurd (hinj heq) (by decide)⟩

/-- The bijection `MaciasSpace ≃ MaciasSpace` induced by `multiPrimePowerFun P A A' σ` under
overlap compatibility on each `A p ∩ A' p`. -/
noncomputable def multiPrimePowerEquiv
    (P : Set ℕ+) (hP : ∀ p ∈ P, (p : ℕ).Prime)
    (A A' : ℕ+ → Set MaciasSpace)
    (hA : ∀ p ∈ P, A p ⊆ primePowerSet p)
    (hA' : ∀ p ∈ P, A' p ⊆ primePowerSet p)
    (σ : ∀ p ∈ P, A p ≃ A' p)
    (hcompat : ∀ p (hp : p ∈ P), ∀ x : MaciasSpace, (hx : x ∈ A p) → (hx' : x ∈ A' p) →
      (σ p hp ⟨x, hx⟩ : MaciasSpace) = ((σ p hp).symm ⟨x, hx'⟩ : MaciasSpace)) :
    MaciasSpace ≃ MaciasSpace where
  toFun := multiPrimePowerFun P A A' σ
  invFun := multiPrimePowerFun P A A' σ
  left_inv := multiPrimePowerFun_involutive P hP A A' hA hA' σ hcompat
  right_inv := multiPrimePowerFun_involutive P hP A A' hA hA' σ hcompat

/-- Evaluation of `multiPrimePowerEquiv`. -/
@[simp, grind =]
theorem multiPrimePowerEquiv_apply
    (P : Set ℕ+) (hP : ∀ p ∈ P, (p : ℕ).Prime)
    (A A' : ℕ+ → Set MaciasSpace)
    (hA : ∀ p ∈ P, A p ⊆ primePowerSet p)
    (hA' : ∀ p ∈ P, A' p ⊆ primePowerSet p)
    (σ : ∀ p ∈ P, A p ≃ A' p)
    (hcompat : ∀ p (hp : p ∈ P), ∀ x : MaciasSpace, (hx : x ∈ A p) → (hx' : x ∈ A' p) →
      (σ p hp ⟨x, hx⟩ : MaciasSpace) = ((σ p hp).symm ⟨x, hx'⟩ : MaciasSpace))
    (x : MaciasSpace) :
    multiPrimePowerEquiv P hP A A' hA hA' σ hcompat x =
      multiPrimePowerFun P A A' σ x :=
  rfl

/-- Evaluation of `(multiPrimePowerEquiv ...).symm`. -/
@[simp, grind =]
theorem multiPrimePowerEquiv_symm_apply
    (P : Set ℕ+) (hP : ∀ p ∈ P, (p : ℕ).Prime)
    (A A' : ℕ+ → Set MaciasSpace)
    (hA : ∀ p ∈ P, A p ⊆ primePowerSet p)
    (hA' : ∀ p ∈ P, A' p ⊆ primePowerSet p)
    (σ : ∀ p ∈ P, A p ≃ A' p)
    (hcompat : ∀ p (hp : p ∈ P), ∀ x : MaciasSpace, (hx : x ∈ A p) → (hx' : x ∈ A' p) →
      (σ p hp ⟨x, hx⟩ : MaciasSpace) = ((σ p hp).symm ⟨x, hx'⟩ : MaciasSpace))
    (x : MaciasSpace) :
    (multiPrimePowerEquiv P hP A A' hA hA' σ hcompat).symm x =
      multiPrimePowerFun P A A' σ x :=
  rfl

/-- A multi-prime power-set bijection satisfies the coprime-set image condition for
`homeomorphOfImageCoprimeSet`. -/
theorem multiPrimePowerEquiv_image_coprimeSet
    (P : Set ℕ+) (hP_ne : P.Nonempty) (hP : ∀ p ∈ P, (p : ℕ).Prime)
    (A A' : ℕ+ → Set MaciasSpace)
    (hA : ∀ p ∈ P, A p ⊆ primePowerSet p)
    (hA' : ∀ p ∈ P, A' p ⊆ primePowerSet p)
    (σ : ∀ p ∈ P, A p ≃ A' p)
    (hcompat : ∀ p (hp : p ∈ P), ∀ x : MaciasSpace, (hx : x ∈ A p) → (hx' : x ∈ A' p) →
      (σ p hp ⟨x, hx⟩ : MaciasSpace) = ((σ p hp).symm ⟨x, hx'⟩ : MaciasSpace)) :
    ∀ n : ℕ+,
      multiPrimePowerEquiv P hP A A' hA hA' σ hcompat '' MaciasSpace.sigma n =
        MaciasSpace.sigma
          (multiPrimePowerEquiv P hP A A' hA hA' σ hcompat ⟨n⟩).val := by
  classical
  obtain ⟨p₀, hp₀⟩ := hP_ne
  refine homeomorph_of_involutive_mem_primePowerSet _ (fun _ ↦ rfl) fun x ↦ ?_
  have hmem_A : ∀ p (hp : p ∈ P), x ∈ A p →
      ∃ q : ℕ+, x ∈ primePowerSet q ∧
        multiPrimePowerEquiv P hP A A' hA hA' σ hcompat x ∈ primePowerSet q := by
    intro p hp hx
    refine ⟨p, hA p hp hx, ?_⟩
    rw [multiPrimePowerEquiv_apply, multiPrimePowerFun_of_mem_left hP hA A' σ hp hx]
    exact hA' p hp (σ p hp ⟨x, hx⟩).2
  have hmem_A' : ∀ p (hp : p ∈ P), x ∈ A' p →
      ∃ q : ℕ+, x ∈ primePowerSet q ∧
        multiPrimePowerEquiv P hP A A' hA hA' σ hcompat x ∈ primePowerSet q := by
    intro p hp hx'
    refine ⟨p, hA' p hp hx', ?_⟩
    rw [multiPrimePowerEquiv_apply,
      multiPrimePowerFun_of_mem_right hP hA hA' σ hcompat hp hx']
    exact hA p hp ((σ p hp).symm ⟨x, hx'⟩).2
  by_cases hx₀ : x ∈ A p₀
  · exact Or.inr (hmem_A p₀ hp₀ hx₀)
  · by_cases hx'₀ : x ∈ A' p₀
    · exact Or.inr (hmem_A' p₀ hp₀ hx'₀)
    · by_cases h1 : ∃ p ∈ P, x ∈ A p
      · obtain ⟨p, hp, hx⟩ := h1
        exact Or.inr (hmem_A p hp hx)
      · by_cases h2 : ∃ p ∈ P, x ∈ A' p
        · obtain ⟨p, hp, hx'⟩ := h2
          exact Or.inr (hmem_A' p hp hx')
        · push Not at h1 h2
          refine Or.inl ?_
          rw [multiPrimePowerEquiv_apply, multiPrimePowerFun_of_not_mem A A' σ h1 h2]

/-- The self-homeomorphism of `MaciasSpace` induced by a family of bijections
`σ p hp : A p ≃ A' p` between subsets `A p, A' p ⊆ primePowerSet p` across a nonempty collection
`P` of primes, under overlap compatibility on each `A p ∩ A' p`. -/
noncomputable def multiPrimePowerHomeomorph
    (P : Set ℕ+) (hP_ne : P.Nonempty) (hP : ∀ p ∈ P, (p : ℕ).Prime)
    (A A' : ℕ+ → Set MaciasSpace)
    (hA : ∀ p ∈ P, A p ⊆ primePowerSet p)
    (hA' : ∀ p ∈ P, A' p ⊆ primePowerSet p)
    (σ : ∀ p ∈ P, A p ≃ A' p)
    (hcompat : ∀ p (hp : p ∈ P), ∀ x : MaciasSpace, (hx : x ∈ A p) → (hx' : x ∈ A' p) →
      (σ p hp ⟨x, hx⟩ : MaciasSpace) = ((σ p hp).symm ⟨x, hx'⟩ : MaciasSpace)) :
    MaciasSpace ≃ₜ MaciasSpace :=
  homeomorphOfImageCoprimeSet
    (multiPrimePowerEquiv P hP A A' hA hA' σ hcompat)
    (multiPrimePowerEquiv_image_coprimeSet P hP_ne hP A A' hA hA' σ hcompat)

/-- Evaluation of `multiPrimePowerHomeomorph`. -/
@[simp, grind =]
theorem multiPrimePowerHomeomorph_apply
    (P : Set ℕ+) (hP_ne : P.Nonempty) (hP : ∀ p ∈ P, (p : ℕ).Prime)
    (A A' : ℕ+ → Set MaciasSpace)
    (hA : ∀ p ∈ P, A p ⊆ primePowerSet p)
    (hA' : ∀ p ∈ P, A' p ⊆ primePowerSet p)
    (σ : ∀ p ∈ P, A p ≃ A' p)
    (hcompat : ∀ p (hp : p ∈ P), ∀ x : MaciasSpace, (hx : x ∈ A p) → (hx' : x ∈ A' p) →
      (σ p hp ⟨x, hx⟩ : MaciasSpace) = ((σ p hp).symm ⟨x, hx'⟩ : MaciasSpace))
    (x : MaciasSpace) :
    multiPrimePowerHomeomorph P hP_ne hP A A' hA hA' σ hcompat x =
      multiPrimePowerFun P A A' σ x :=
  rfl

/-- Evaluation of `(multiPrimePowerHomeomorph ...).symm`. -/
@[simp, grind =]
theorem multiPrimePowerHomeomorph_symm_apply
    (P : Set ℕ+) (hP_ne : P.Nonempty) (hP : ∀ p ∈ P, (p : ℕ).Prime)
    (A A' : ℕ+ → Set MaciasSpace)
    (hA : ∀ p ∈ P, A p ⊆ primePowerSet p)
    (hA' : ∀ p ∈ P, A' p ⊆ primePowerSet p)
    (σ : ∀ p ∈ P, A p ≃ A' p)
    (hcompat : ∀ p (hp : p ∈ P), ∀ x : MaciasSpace, (hx : x ∈ A p) → (hx' : x ∈ A' p) →
      (σ p hp ⟨x, hx⟩ : MaciasSpace) = ((σ p hp).symm ⟨x, hx'⟩ : MaciasSpace))
    (x : MaciasSpace) :
    (multiPrimePowerHomeomorph P hP_ne hP A A' hA hA' σ hcompat).symm x =
      multiPrimePowerFun P A A' σ x :=
  rfl

end Papers.arxiv_2411_06661
