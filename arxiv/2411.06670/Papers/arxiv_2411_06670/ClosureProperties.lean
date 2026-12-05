module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhixon Macías, Reyes Ortiz, "A note on the
   Macías topology", arXiv:2411.06670, https://arxiv.org/abs/2411.06670. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06670.Preliminaries
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.Tactic.LinearCombination

/-!
# Closure Properties in the Macías Topology

This module formalizes Section 3 of Jhixon Macías and Reyes Ortiz,
*A note on the Macías topology* (`arXiv:2411.06670`):

1. **Singleton closures and principal ideals**:
   - $\mathbf{cl}_{\widetilde{M(R)}}(\{x\}) = \langle x \rangle$ if and only if
     $\langle x \rangle$ is closed in $\widetilde{M(R)}$ (and analogously in $M(R)$).
   - $x \in \sigma_x \iff x \in R^\times$, and for $x \in R^\#$,
     $\langle x \rangle \subseteq \mathbf{cl}_{\widetilde{M(R)}}(\{x\}) \subseteq
     R \setminus \sigma_x$.
2. **Multiplicativity of singleton closures and ultraconnectedness**:
   - $\mathbf{cl}_{\widetilde{M(R)}}(\{xy\}) =
     \mathbf{cl}_{\widetilde{M(R)}}(\{x\}) \cap \mathbf{cl}_{\widetilde{M(R)}}(\{y\})$ for all
     $x, y \in R$ (and analogously on $M(R)$ for integral domains).
   - Hence $\widetilde{M(R)}$ and $M(R)$ are ultraconnected, normal, limit point compact,
     pseudocompact, and path-connected.
3. **Jacobson radical of an ideal (`\label{propclausure}` and corollaries)**:
   - Defining
     $\mathbb{j}(I) =
     \bigcap_{\mathfrak{m} \in \mathfrak{M}, I \subseteq \mathfrak{m}} \mathfrak{m}$,
     we prove $\mathbf{cl}_{\widetilde{M(R)}}(\{x\}) = \mathbb{j}(\langle x \rangle)$,
     $\sqrt{\langle x \rangle} \subseteq \mathbf{cl}_{\widetilde{M(R)}}(\{x\})$,
     and $\mathbf{cl}_{\widetilde{M(R)}}(I) = \mathbb{j}(I)$ for proper ideals $I$.
4. **Coprimality vs. comaximality and UFD-to-PID criterion
   (`\label{th3}`–`\label{th5}`)**:
   - Characterization of when coprimality implies comaximality in integral and atomic domains, and
     the topological criterion for a unique factorization domain to be a principal ideal domain.

## Main declarations

- `Papers.arxiv_2411_06670.closure_singleton_eq_span_iff_isClosed`,
  `Papers.arxiv_2411_06670.closure_nonzeroSingleton_eq_nonzeroSpan_iff_isClosed`,
  `Papers.arxiv_2411_06670.mem_comaximalSet_self_iff`,
  `Papers.arxiv_2411_06670.closure_singleton_bounds_of_nonunit`,
  `Papers.arxiv_2411_06670.closure_nonzeroSingleton_bounds_of_nonunit`,
  `Papers.arxiv_2411_06670.not_isUltraconnectedSpace_nonzeroMaciasSpace_zmod6`,
  `Papers.arxiv_2411_06670.erratum_example1_disproof`,
  `Papers.arxiv_2411_06670.example1_prod_closure_inter`,
  `Papers.arxiv_2411_06670.closure_singleton_mul`,
  `Papers.arxiv_2411_06670.closure_nonzeroSingleton_mul`,
  `Papers.arxiv_2411_06670.isUltraconnectedSpace_maciasSpace`,
  `Papers.arxiv_2411_06670.isUltraconnectedSpace_nonzeroMaciasSpace`,
  `Papers.arxiv_2411_06670.idealJacobson`,
  `Papers.arxiv_2411_06670.closure_singleton_eq_idealJacobson`,
  `Papers.arxiv_2411_06670.closure_nonzeroSingleton_eq_idealJacobson`,
  `Papers.arxiv_2411_06670.radical_span_subset_closure_singleton`,
  `Papers.arxiv_2411_06670.closure_singleton_eq_radical_of_irreducible_of_pid`,
  `Papers.arxiv_2411_06670.erratum_prime_closure_disproof`,
  `Papers.arxiv_2411_06670.closure_singleton_eq_span_of_isMaximal`,
  `Papers.arxiv_2411_06670.closure_ideal_eq_idealJacobson`,
  `Papers.arxiv_2411_06670.erratum_prop_ideal_nonzero_disproof`,
  `Papers.arxiv_2411_06670.closure_nonzeroIdeal_eq_idealJacobson`,
  `Papers.arxiv_2411_06670.CoprimeImpliesComaximal`,
  `Papers.arxiv_2411_06670.compl_comaximalSet_eq_span_of_prime`,
  `Papers.arxiv_2411_06670.coprimeImpliesComaximal_of_forall_nonzeroNonunit`,
  `Papers.arxiv_2411_06670.coprimeImpliesComaximal_of_atomic`,
  `Papers.arxiv_2411_06670.isPrincipalIdealRing_iff_closure_irreducible_of_ufd`.

## Source correspondence

- Specification file: `mtii.tex`:
  - `\label{th1}`: `closure_singleton_eq_span_iff_isClosed`,
    `closure_nonzeroSingleton_eq_nonzeroSpan_iff_isClosed`.
  - `\label{lem}`: `mem_comaximalSet_self_iff`.
  - `\label{th2}`: `closure_singleton_bounds_of_nonunit`,
    `closure_nonzeroSingleton_bounds_of_nonunit`.
  - `\label{example1}`: `not_isUltraconnectedSpace_nonzeroMaciasSpace_zmod6`,
    `erratum_example1_disproof`, `example1_prod_closure_inter`.
  - `\label{cor}`: `closure_singleton_mul`, `closure_nonzeroSingleton_mul`.
  - Unnumbered corollary on ultraconnectedness and consequences:
    `isUltraconnectedSpace_maciasSpace`, `normalSpace_maciasSpace`,
    `limitPointCompactSpace_maciasSpace`, `isPseudocompact_maciasSpace`,
    `pathConnectedSpace_maciasSpace`, `isUltraconnectedSpace_nonzeroMaciasSpace`,
    `normalSpace_nonzeroMaciasSpace`, `limitPointCompactSpace_nonzeroMaciasSpace`,
    `isPseudocompact_nonzeroMaciasSpace`, `pathConnectedSpace_nonzeroMaciasSpace`.
  - `\label{propclausure}`: `idealJacobson`, `closure_singleton_eq_idealJacobson`,
    `closure_nonzeroSingleton_eq_idealJacobson`.
  - Corollaries after `\label{propclausure}`: `radical_span_subset_closure_singleton`,
    `radical_span_nonzeroTrace_subset_closure_nonzeroSingleton`,
    `closure_singleton_eq_radical_of_irreducible_of_pid`,
    `closure_nonzeroSingleton_eq_radical_of_irreducible_of_pid`,
    `erratum_prime_closure_disproof`, `closure_singleton_eq_span_of_isMaximal`.
  - Unnumbered proposition on proper ideals: `closure_ideal_eq_idealJacobson`,
    `erratum_prop_ideal_nonzero_disproof`, `closure_nonzeroIdeal_eq_idealJacobson`.
  - `\label{th3}`: `compl_comaximalSet_eq_span_of_prime`.
  - `\label{th4}`: `coprimeImpliesComaximal_of_forall_nonzeroNonunit`.
  - `\label{th5}`: `coprimeImpliesComaximal_of_atomic`.
  - `\label{corcara}`: `isPrincipalIdealRing_iff_closure_irreducible_of_ufd`.

## Formalization Notes

1. Example `\ref{example1}` (`mtii.tex`, lines 155 and 163) states that in
   $\widetilde{M(\mathbb{Z}\times\mathbb{Z})}$,
   $\mathbf{cl}(\{(2,0)\}) \cap \mathbf{cl}(\{(0,3)\}) = \emptyset \neq \mathbf{cl}(\{(0,0)\})$.
   In fact $(2\mathbb{Z}\times\{0\}) \cap (\{0\}\times 3\mathbb{Z}) = \{(0,0)\}$
   (`erratum_example1_disproof`, `example1_prod_closure_inter`).
2. The third corollary after Proposition `\ref{propclausure}` (`mtii.tex`, line 235) states that
   $\mathbf{cl}_{\widetilde{M(R)}}(\{x\}) = \langle x \rangle$ whenever $x$ is prime in $R$.
   For the prime element $X \in \mathbb{Z}_{(2)}[X]$,
   $\mathbf{cl}_{\widetilde{M(R)}}(\{X\}) = \langle 2, X \rangle \neq \langle X \rangle$
   (`erratum_prime_closure_disproof`); equality holds when $\langle x \rangle$ is maximal
   (`closure_singleton_eq_span_of_isMaximal`).
3. The unnumbered proposition on proper ideals (`mtii.tex`, line 239) states that
   $\mathbf{cl}_{M(R)}(I^0) = \mathbb{j}(I)^0$ for every proper ideal $I$. For $I = \{0\}$ in
   $\mathbb{Z}_{(2)}$, $\mathbf{cl}_{M(R)}(\emptyset) = \emptyset \neq \langle 2 \rangle^0$
   (`erratum_prop_ideal_nonzero_disproof`); equality holds for every nonzero proper ideal
   (`closure_nonzeroIdeal_eq_idealJacobson`).
-/

@[expose] public section

namespace Papers.arxiv_2411_06670

open Set Topology

section SingletonClosures

variable {R : Type*} [CommRing R]

/-- Every multiple of $x$ lies in $\mathbf{cl}_{\widetilde{M(R)}}(\{x\})$. -/
theorem span_subset_closure_singleton (x : R) :
    MaciasSpace.val ⁻¹' (Ideal.span ({x} : Set R) : Set R) ⊆
      closure ({(⟨x⟩ : MaciasSpace R)} : Set (MaciasSpace R)) := by
  intro y hy
  rw [mem_preimage, SetLike.mem_coe, Ideal.mem_span_singleton] at hy
  rcases hy with ⟨a, hya⟩
  rw [mem_closure_maciasSpace_iff]
  simp only [mem_singleton_iff, exists_eq_left]
  intro r hyr
  rw [hya, mem_comaximalSet_comm, comaximalSet_mul, mem_inter_iff] at hyr
  exact mem_comaximalSet_comm.mp hyr.1

/-- Theorem `\ref{th1}` for $\widetilde{M(R)}$:
$\mathbf{cl}_{\widetilde{M(R)}}(\{x\}) = \langle x \rangle$ if and only if $\langle x \rangle$ is
closed in $\widetilde{M(R)}$. -/
theorem closure_singleton_eq_span_iff_isClosed (x : R) :
    closure ({(⟨x⟩ : MaciasSpace R)} : Set (MaciasSpace R)) =
      MaciasSpace.val ⁻¹' (Ideal.span ({x} : Set R) : Set R) ↔
      IsClosed (MaciasSpace.val ⁻¹' (Ideal.span ({x} : Set R) : Set R)) := by
  constructor
  · intro h
    rw [← h]
    exact isClosed_closure
  · intro hclosed
    refine Subset.antisymm ?_ (span_subset_closure_singleton x)
    refine hclosed.closure_subset_iff.mpr ?_
    rw [singleton_subset_iff, mem_preimage, SetLike.mem_coe]
    exact Ideal.subset_span (mem_singleton x)

/-- Theorem `\ref{th1}` for $M(R)$: for $x \in R^0$,
$\mathbf{cl}_{M(R)}(\{x\}) = \langle x \rangle^0$ if and only if $\langle x \rangle^0$ is closed in
$M(R)$. -/
theorem closure_nonzeroSingleton_eq_nonzeroSpan_iff_isClosed [Nontrivial R] [NoZeroDivisors R]
    (x : NonzeroMaciasSpace R) :
    closure ({x} : Set (NonzeroMaciasSpace R)) =
      nonzeroTrace (Ideal.span ({x.val} : Set R) : Set R) ↔
      IsClosed (nonzeroTrace (Ideal.span ({x.val} : Set R) : Set R)) := by
  constructor
  · intro h
    rw [← h]
    exact isClosed_closure
  · intro hclosed
    refine Subset.antisymm ?_ ?_
    · refine hclosed.closure_subset_iff.mpr ?_
      rw [singleton_subset_iff, mem_nonzeroTrace_iff, SetLike.mem_coe]
      exact Ideal.subset_span (mem_singleton x.val)
    · intro y hy
      rw [mem_closure_nonzeroMacias_singleton_iff]
      exact span_subset_closure_singleton x.val hy

/-- Lemma `\ref{lem}`: $x \in \sigma_x$ if and only if $x \in R^\times$. -/
theorem mem_comaximalSet_self_iff (x : R) :
    x ∈ comaximalSet x ↔ IsUnit x := by
  rw [mem_comaximalSet_iff, isCoprime_self]

/-- Theorem `\ref{th2}` for $\widetilde{M(R)}$ (generalized to any nonunit
$x \in R \setminus R^\times$):
$\langle x \rangle \subseteq \mathbf{cl}_{\widetilde{M(R)}}(\{x\}) \subseteq
R \setminus \sigma_x$. -/
theorem closure_singleton_bounds_of_nonunit {x : R} (hxu : ¬ IsUnit x) :
    MaciasSpace.val ⁻¹' (Ideal.span ({x} : Set R) : Set R) ⊆
      closure ({(⟨x⟩ : MaciasSpace R)} : Set (MaciasSpace R)) ∧
      closure ({(⟨x⟩ : MaciasSpace R)} : Set (MaciasSpace R)) ⊆
        (MaciasSpace.val ⁻¹' comaximalSet x)ᶜ := by
  refine ⟨span_subset_closure_singleton x, ?_⟩
  refine (isOpen_comaximalSet x).isClosed_compl.closure_subset_iff.mpr ?_
  rw [singleton_subset_iff, mem_compl_iff, mem_preimage, mem_comaximalSet_self_iff]
  exact hxu

/-- Theorem `\ref{th2}` for $M(R)$: if $x \in R^\#$, then
$\langle x \rangle^0 \subseteq \mathbf{cl}_{M(R)}(\{x\}) \subseteq R^0 \setminus \sigma_x^0$. -/
theorem closure_nonzeroSingleton_bounds_of_nonunit [Nontrivial R] [NoZeroDivisors R]
    (x : NonzeroMaciasSpace R) (hxu : ¬ IsUnit x.val) :
    nonzeroTrace (Ideal.span ({x.val} : Set R) : Set R) ⊆
      closure ({x} : Set (NonzeroMaciasSpace R)) ∧
      closure ({x} : Set (NonzeroMaciasSpace R)) ⊆
        (nonzeroComaximalSet x.val)ᶜ := by
  refine ⟨fun y hy ↦ (mem_closure_nonzeroMacias_singleton_iff y x).mpr
    (span_subset_closure_singleton x.val hy), ?_⟩
  refine (isOpen_nonzeroComaximalSet x).isClosed_compl.closure_subset_iff.mpr ?_
  rw [singleton_subset_iff, mem_compl_iff, mem_nonzeroComaximalSet_iff, mem_comaximalSet_self_iff]
  exact hxu

end SingletonClosures

section Example1AndUltraconnectedness

/-- Example `\ref{example1}`, first part: $M(\mathbb{Z}/6\mathbb{Z})$ is not ultraconnected. -/
theorem not_isUltraconnectedSpace_nonzeroMaciasSpace_zmod6 :
    ¬ UltraconnectedSpace (NonzeroMaciasSpace (ZMod 6)) := by
  intro hultra
  let x2 : NonzeroMaciasSpace (ZMod 6) := ⟨2, by decide⟩
  let x3 : NonzeroMaciasSpace (ZMod 6) := ⟨3, by decide⟩
  have hcl2 : IsClosed (nonzeroComaximalSet (3 : ZMod 6))ᶜ :=
    (isOpen_nonzeroComaximalSet x3).isClosed_compl
  have hcl3 : IsClosed (nonzeroComaximalSet (2 : ZMod 6))ᶜ :=
    (isOpen_nonzeroComaximalSet x2).isClosed_compl
  have hne2 : ((nonzeroComaximalSet (3 : ZMod 6))ᶜ).Nonempty := by
    refine ⟨x3, ?_⟩
    rw [mem_compl_iff, mem_nonzeroComaximalSet_iff, mem_comaximalSet_iff]
    rintro ⟨a, b, hab⟩
    revert a b
    decide
  have hne3 : ((nonzeroComaximalSet (2 : ZMod 6))ᶜ).Nonempty := by
    refine ⟨x2, ?_⟩
    rw [mem_compl_iff, mem_nonzeroComaximalSet_iff, mem_comaximalSet_iff]
    rintro ⟨a, b, hab⟩
    revert a b
    decide
  obtain ⟨z, hz2, hz3⟩ := nonempty_preultraconnected_inter hcl2 hcl3 hne2 hne3
  rw [mem_compl_iff, mem_nonzeroComaximalSet_iff, mem_comaximalSet_iff] at hz2 hz3
  have hz_ne : z.val ≠ 0 := z.ne_zero
  have hcases : ∀ v : ZMod 6, v ≠ 0 → IsCoprime (3 : ZMod 6) v ∨ IsCoprime (2 : ZMod 6) v := by
    intro v hv
    fin_cases v
    · exact absurd rfl hv
    · left; exact ⟨0, 1, by decide⟩
    · left; exact ⟨1, -1, by decide⟩
    · right; exact ⟨-1, 1, by decide⟩
    · left; exact ⟨-1, 1, by decide⟩
    · left; exact ⟨2, -1, by decide⟩
  rcases hcases z.val hz_ne with h | h
  · exact hz2 h
  · exact hz3 h

/-- Helper characterizing the closure of `{(2, 0)}` in
$\widetilde{M(\mathbb{Z} \times \mathbb{Z})}$. -/
private lemma closure_two_zero_prod :
    closure ({(⟨(2, 0)⟩ : MaciasSpace (ℤ × ℤ))} : Set (MaciasSpace (ℤ × ℤ))) =
      {z : MaciasSpace (ℤ × ℤ) | (2 : ℤ) ∣ z.val.1 ∧ z.val.2 = 0} := by
  ext z
  rw [mem_closure_maciasSpace_iff]
  simp only [mem_singleton_iff, exists_eq_left, mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hndvd
      have hcop2 : IsCoprime (2 : ℤ) z.val.1 := by
        refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
        have hdvd : (Int.gcd 2 z.val.1 : ℤ) ∣ 2 := Int.gcd_dvd_left 2 z.val.1
        have hpos : 0 ≤ (Int.gcd 2 z.val.1 : ℤ) := Int.natCast_nonneg _
        have hle : (Int.gcd 2 z.val.1 : ℤ) ≤ 2 := Int.le_of_dvd (by decide) hdvd
        interval_cases hgcd : (Int.gcd 2 z.val.1 : ℤ)
        · have : (2 : ℤ) = 0 := zero_dvd_iff.mp (hgcd ▸ hdvd)
          omega
        · exact Int.ofNat.inj hgcd
        · exfalso
          exact hndvd (hgcd ▸ Int.gcd_dvd_right 2 z.val.1)
      obtain ⟨a, b, hab⟩ := hcop2
      have hmem : z.val ∈ comaximalSet ((2, 1) : ℤ × ℤ) := by
        rw [mem_comaximalSet_iff]
        refine ⟨(a, 1), (b, 0), ?_⟩
        ext <;> simp [hab]
      obtain ⟨u, v, huv⟩ := mem_comaximalSet_iff.mp (h (2, 1) hmem)
      have h1 := congrArg Prod.fst huv
      simp only [Prod.fst_add, Prod.fst_mul, Prod.fst_one] at h1
      omega
    · by_contra hz2
      let y0 : ℤ := if 1 + z.val.2 = -1 then 1 - z.val.2 else 1 + z.val.2
      have hy0_cop : IsCoprime y0 z.val.2 := by
        dsimp [y0]
        split_ifs
        · exact ⟨1, 1, by ring⟩
        · exact ⟨1, -1, by ring⟩
      have hy0_not_unit : ¬ IsUnit y0 := by
        rw [Int.isUnit_iff]
        dsimp [y0]
        split_ifs with hneg <;> omega
      have hmem : z.val ∈ comaximalSet ((1, y0) : ℤ × ℤ) := by
        rw [mem_comaximalSet_iff]
        obtain ⟨a, b, hab⟩ := hy0_cop
        refine ⟨(1, a), (0, b), ?_⟩
        ext <;> simp [hab]
      obtain ⟨u, v, huv⟩ := mem_comaximalSet_iff.mp (h (1, y0) hmem)
      have h2 := congrArg Prod.snd huv
      simp only [Prod.snd_add, Prod.snd_mul, Prod.snd_one] at h2
      exact hy0_not_unit (isUnit_iff_exists_inv.mpr ⟨u.2, by linear_combination h2⟩)
  · rintro ⟨⟨k, hk1⟩, hk2⟩ r hr
    obtain ⟨u, v, huv⟩ := mem_comaximalSet_iff.mp hr
    rw [mem_comaximalSet_iff]
    have h1 := congrArg Prod.fst huv
    have h2 := congrArg Prod.snd huv
    simp only [Prod.fst_add, Prod.fst_mul, Prod.fst_one, hk1] at h1
    simp only [Prod.snd_add, Prod.snd_mul, Prod.snd_one, hk2, mul_zero, add_zero] at h2
    refine ⟨(u.1, u.2), (v.1 * k, 0), ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.fst_mul, Prod.fst_one]
      linear_combination h1
    · simp [h2]

/-- Helper characterizing the closure of `{(0, 3)}` in
$\widetilde{M(\mathbb{Z} \times \mathbb{Z})}$. -/
private lemma closure_zero_three_prod :
    closure ({(⟨(0, 3)⟩ : MaciasSpace (ℤ × ℤ))} : Set (MaciasSpace (ℤ × ℤ))) =
      {z : MaciasSpace (ℤ × ℤ) | z.val.1 = 0 ∧ (3 : ℤ) ∣ z.val.2} := by
  ext z
  rw [mem_closure_maciasSpace_iff]
  simp only [mem_singleton_iff, exists_eq_left, mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hz1
      let x0 : ℤ := if 1 + z.val.1 = -1 then 1 - z.val.1 else 1 + z.val.1
      have hx0_cop : IsCoprime x0 z.val.1 := by
        dsimp [x0]
        split_ifs
        · exact ⟨1, 1, by ring⟩
        · exact ⟨1, -1, by ring⟩
      have hx0_not_unit : ¬ IsUnit x0 := by
        rw [Int.isUnit_iff]
        dsimp [x0]
        split_ifs with hneg <;> omega
      have hmem : z.val ∈ comaximalSet ((x0, 1) : ℤ × ℤ) := by
        rw [mem_comaximalSet_iff]
        obtain ⟨a, b, hab⟩ := hx0_cop
        refine ⟨(a, 1), (b, 0), ?_⟩
        ext <;> simp [hab]
      obtain ⟨u, v, huv⟩ := mem_comaximalSet_iff.mp (h (x0, 1) hmem)
      have h1 := congrArg Prod.fst huv
      simp only [Prod.fst_add, Prod.fst_mul, Prod.fst_one] at h1
      exact hx0_not_unit (isUnit_iff_exists_inv.mpr ⟨u.1, by linear_combination h1⟩)
    · by_contra hndvd
      have hcop3 : IsCoprime (3 : ℤ) z.val.2 := by
        refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
        have hdvd : (Int.gcd 3 z.val.2 : ℤ) ∣ 3 := Int.gcd_dvd_left 3 z.val.2
        have hpos : 0 ≤ (Int.gcd 3 z.val.2 : ℤ) := Int.natCast_nonneg _
        have hle : (Int.gcd 3 z.val.2 : ℤ) ≤ 3 := Int.le_of_dvd (by decide) hdvd
        interval_cases hgcd : (Int.gcd 3 z.val.2 : ℤ)
        · have : (3 : ℤ) = 0 := zero_dvd_iff.mp (hgcd ▸ hdvd)
          omega
        · exact Int.ofNat.inj hgcd
        · have : (2 : ℤ) ∣ 3 := hgcd ▸ hdvd
          omega
        · exfalso
          exact hndvd (hgcd ▸ Int.gcd_dvd_right 3 z.val.2)
      obtain ⟨a, b, hab⟩ := hcop3
      have hmem : z.val ∈ comaximalSet ((1, 3) : ℤ × ℤ) := by
        rw [mem_comaximalSet_iff]
        refine ⟨(1, a), (0, b), ?_⟩
        ext <;> simp [hab]
      obtain ⟨u, v, huv⟩ := mem_comaximalSet_iff.mp (h (1, 3) hmem)
      have h2 := congrArg Prod.snd huv
      simp only [Prod.snd_add, Prod.snd_mul, Prod.snd_one] at h2
      omega
  · rintro ⟨hk1, ⟨k, hk2⟩⟩ r hr
    obtain ⟨u, v, huv⟩ := mem_comaximalSet_iff.mp hr
    rw [mem_comaximalSet_iff]
    have h1 := congrArg Prod.fst huv
    have h2 := congrArg Prod.snd huv
    simp only [Prod.fst_add, Prod.fst_mul, Prod.fst_one, hk1, mul_zero, add_zero] at h1
    simp only [Prod.snd_add, Prod.snd_mul, Prod.snd_one, hk2] at h2
    refine ⟨(u.1, u.2), (0, v.2 * k), ?_⟩
    ext
    · simp [h1]
    · simp only [Prod.snd_add, Prod.snd_mul, Prod.snd_one]
      linear_combination h2

/-- Example `\ref{example1}`, second part (erratum counterexample): in
$\widetilde{M(\mathbb{Z} \times \mathbb{Z})}$, the intersection
$\mathbf{cl}(\{(2,0)\}) \cap \mathbf{cl}(\{(0,3)\})$ is `{(0, 0)}`, refuting the paper's claim
that this intersection is empty and unequal to $\mathbf{cl}(\{(2,0) \cdot (0,3)\})$. -/
theorem erratum_example1_disproof :
    closure ({(⟨(2, 0)⟩ : MaciasSpace (ℤ × ℤ))} : Set (MaciasSpace (ℤ × ℤ))) ∩
      closure ({(⟨(0, 3)⟩ : MaciasSpace (ℤ × ℤ))} : Set (MaciasSpace (ℤ × ℤ))) ≠ ∅ ∧
    closure ({(⟨(2, 0)⟩ : MaciasSpace (ℤ × ℤ))} : Set (MaciasSpace (ℤ × ℤ))) ∩
      closure ({(⟨(0, 3)⟩ : MaciasSpace (ℤ × ℤ))} : Set (MaciasSpace (ℤ × ℤ))) =
      closure ({(⟨(2, 0) * (0, 3)⟩ : MaciasSpace (ℤ × ℤ))} : Set (MaciasSpace (ℤ × ℤ))) := by
  have h00 : (⟨(0, 0)⟩ : MaciasSpace (ℤ × ℤ)) ∈
      closure ({(⟨(2, 0)⟩ : MaciasSpace (ℤ × ℤ))} : Set (MaciasSpace (ℤ × ℤ))) ∩
        closure ({(⟨(0, 3)⟩ : MaciasSpace (ℤ × ℤ))} : Set (MaciasSpace (ℤ × ℤ))) := by
    rw [closure_two_zero_prod, closure_zero_three_prod]
    simp
  refine ⟨ne_of_mem_of_not_mem' h00 (notMem_empty _), ?_⟩
  ext z
  rw [mem_inter_iff, closure_two_zero_prod, closure_zero_three_prod]
  simp only [mem_ofPred_eq, Prod.mk_mul_mk, mul_zero, zero_mul]
  constructor
  · rintro ⟨⟨_, hz2⟩, ⟨hz1, _⟩⟩
    have hz : z = ⟨(0, 0)⟩ := by
      ext <;> simp [hz1, hz2]
    rw [hz]
    exact subset_closure rfl
  · intro hz
    rw [mem_closure_maciasSpace_iff] at hz
    simp only [mem_singleton_iff, exists_eq_left] at hz
    have hz1 : z.val.1 = 0 := by
      by_contra hne
      let x0 : ℤ := if 1 + z.val.1 = -1 then 1 - z.val.1 else 1 + z.val.1
      have hx0_cop : IsCoprime x0 z.val.1 := by
        dsimp [x0]
        split_ifs
        · exact ⟨1, 1, by ring⟩
        · exact ⟨1, -1, by ring⟩
      have hx0_not_unit : ¬ IsUnit x0 := by
        rw [Int.isUnit_iff]
        dsimp [x0]
        split_ifs with hneg <;> omega
      have hmem : z.val ∈ comaximalSet ((x0, 1) : ℤ × ℤ) := by
        rw [mem_comaximalSet_iff]
        obtain ⟨a, b, hab⟩ := hx0_cop
        refine ⟨(a, 1), (b, 0), ?_⟩
        ext <;> simp [hab]
      obtain ⟨u, v, huv⟩ := mem_comaximalSet_iff.mp (hz (x0, 1) hmem)
      have h1 := congrArg Prod.fst huv
      simp only [Prod.fst_add, Prod.fst_mul, Prod.fst_one] at h1
      exact hx0_not_unit (isUnit_iff_exists_inv.mpr ⟨u.1, by linear_combination h1⟩)
    have hz2 : z.val.2 = 0 := by
      by_contra hne
      let y0 : ℤ := if 1 + z.val.2 = -1 then 1 - z.val.2 else 1 + z.val.2
      have hy0_cop : IsCoprime y0 z.val.2 := by
        dsimp [y0]
        split_ifs
        · exact ⟨1, 1, by ring⟩
        · exact ⟨1, -1, by ring⟩
      have hy0_not_unit : ¬ IsUnit y0 := by
        rw [Int.isUnit_iff]
        dsimp [y0]
        split_ifs with hneg <;> omega
      have hmem : z.val ∈ comaximalSet ((1, y0) : ℤ × ℤ) := by
        rw [mem_comaximalSet_iff]
        obtain ⟨a, b, hab⟩ := hy0_cop
        refine ⟨(1, a), (0, b), ?_⟩
        ext <;> simp [hab]
      obtain ⟨u, v, huv⟩ := mem_comaximalSet_iff.mp (hz (1, y0) hmem)
      have h2 := congrArg Prod.snd huv
      simp only [Prod.snd_add, Prod.snd_mul, Prod.snd_one] at h2
      exact hy0_not_unit (isUnit_iff_exists_inv.mpr ⟨u.2, by linear_combination h2⟩)
    simp [hz1, hz2]

/-- Example `\ref{example1}`, sharp statement: in $\widetilde{M(\mathbb{Z} \times \mathbb{Z})}$,
$\mathbf{cl}(\{(2,0)\}) \cap \mathbf{cl}(\{(0,3)\}) = \{(0,0)\}$. -/
theorem example1_prod_closure_inter :
    closure ({(⟨(2, 0)⟩ : MaciasSpace (ℤ × ℤ))} : Set (MaciasSpace (ℤ × ℤ))) ∩
      closure ({(⟨(0, 3)⟩ : MaciasSpace (ℤ × ℤ))} : Set (MaciasSpace (ℤ × ℤ))) =
      {(⟨(0, 0)⟩ : MaciasSpace (ℤ × ℤ))} := by
  ext z
  rw [mem_inter_iff, closure_two_zero_prod, closure_zero_three_prod, mem_singleton_iff]
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨⟨_, hz2⟩, ⟨hz1, _⟩⟩
    ext <;> simp [hz1, hz2]
  · rintro rfl
    simp

section GeneralRingCorollaries

variable {R : Type*} [CommRing R]

/-- Theorem `\ref{cor}` for $\widetilde{M(R)}$: for any $x, y \in R$,
$\mathbf{cl}_{\widetilde{M(R)}}(\{xy\}) =
\mathbf{cl}_{\widetilde{M(R)}}(\{x\}) \cap \mathbf{cl}_{\widetilde{M(R)}}(\{y\})$. -/
theorem closure_singleton_mul (x y : R) :
    closure ({(⟨x * y⟩ : MaciasSpace R)} : Set (MaciasSpace R)) =
      closure ({(⟨x⟩ : MaciasSpace R)} : Set (MaciasSpace R)) ∩
        closure ({(⟨y⟩ : MaciasSpace R)} : Set (MaciasSpace R)) := by
  ext z
  rw [mem_inter_iff, mem_closure_maciasSpace_iff, mem_closure_maciasSpace_iff,
    mem_closure_maciasSpace_iff]
  simp only [mem_singleton_iff, exists_eq_left]
  constructor
  · intro h
    refine ⟨fun r hzr ↦ ?_, fun r hzr ↦ ?_⟩
    · have hxyr := h r hzr
      rw [mem_comaximalSet_comm, comaximalSet_mul, mem_inter_iff] at hxyr
      exact mem_comaximalSet_comm.mp hxyr.1
    · have hxyr := h r hzr
      rw [mem_comaximalSet_comm, comaximalSet_mul, mem_inter_iff] at hxyr
      exact mem_comaximalSet_comm.mp hxyr.2
  · rintro ⟨hx, hy⟩ r hzr
    rw [mem_comaximalSet_comm, comaximalSet_mul, mem_inter_iff]
    exact ⟨mem_comaximalSet_comm.mp (hx r hzr), mem_comaximalSet_comm.mp (hy r hzr)⟩

/-- Theorem `\ref{cor}` for $M(R)$: when $R$ has no zero divisors, for any $x, y \in R^0$,
$\mathbf{cl}_{M(R)}(\{xy\}) = \mathbf{cl}_{M(R)}(\{x\}) \cap \mathbf{cl}_{M(R)}(\{y\})$. -/
theorem closure_nonzeroSingleton_mul [Nontrivial R] [NoZeroDivisors R]
    (x y : NonzeroMaciasSpace R) :
    closure ({(⟨x.val * y.val, mul_ne_zero x.ne_zero y.ne_zero⟩ : NonzeroMaciasSpace R)} :
      Set (NonzeroMaciasSpace R)) =
      closure ({x} : Set (NonzeroMaciasSpace R)) ∩
        closure ({y} : Set (NonzeroMaciasSpace R)) := by
  ext z
  rw [mem_inter_iff, mem_closure_nonzeroMacias_singleton_iff,
    mem_closure_nonzeroMacias_singleton_iff, mem_closure_nonzeroMacias_singleton_iff]
  change z.toMacias ∈ closure ({(⟨x.val * y.val⟩ : MaciasSpace R)} : Set (MaciasSpace R)) ↔
    z.toMacias ∈ closure ({(⟨x.val⟩ : MaciasSpace R)} : Set (MaciasSpace R)) ∧
      z.toMacias ∈ closure ({(⟨y.val⟩ : MaciasSpace R)} : Set (MaciasSpace R))
  rw [closure_singleton_mul, mem_inter_iff]

/-- Unnumbered corollary after Theorem `\ref{cor}`: $\widetilde{M(R)}$ is ultraconnected for
every commutative ring $R$. -/
theorem isUltraconnectedSpace_maciasSpace :
    UltraconnectedSpace (MaciasSpace R) :=
  have : PreultraconnectedSpace (MaciasSpace R) :=
    preultraconnectedSpace_iff_closure_singleton_inter_forall.mpr fun x y ↦ by
      refine ⟨⟨x.val * y.val⟩, ?_⟩
      rw [← closure_singleton_mul x.val y.val]
      exact subset_closure rfl
  ⟨inferInstance⟩

/-- Unnumbered corollary after Theorem `\ref{cor}`: $\widetilde{M(R)}$ is normal. -/
theorem normalSpace_maciasSpace : NormalSpace (MaciasSpace R) :=
  @PreultraconnectedSpace.normalSpace _ _
    (isUltraconnectedSpace_maciasSpace (R := R)).toPreultraconnectedSpace

/-- Unnumbered corollary after Theorem `\ref{cor}`: $\widetilde{M(R)}$ is limit point compact. -/
theorem limitPointCompactSpace_maciasSpace :
    LimitPointCompactSpace (MaciasSpace R) :=
  @PreultraconnectedSpace.limitPointCompactSpace _ _
    (isUltraconnectedSpace_maciasSpace (R := R)).toPreultraconnectedSpace

/-- Unnumbered corollary after Theorem `\ref{cor}`: $\widetilde{M(R)}$ is pseudocompact. -/
theorem isPseudocompact_maciasSpace :
    TopologicalSpace.IsPseudocompact (MaciasSpace R) :=
  @PreultraconnectedSpace.isPseudocompact _ _
    (isUltraconnectedSpace_maciasSpace (R := R)).toPreultraconnectedSpace

/-- Unnumbered corollary after Theorem `\ref{cor}`: $\widetilde{M(R)}$ is path-connected. -/
theorem pathConnectedSpace_maciasSpace : PathConnectedSpace (MaciasSpace R) :=
  @UltraconnectedSpace.pathConnectedSpace _ _ (isUltraconnectedSpace_maciasSpace (R := R))

/-- Unnumbered corollary after Theorem `\ref{cor}`: $M(R)$ is ultraconnected when $R$ is
nontrivial with no zero divisors. -/
theorem isUltraconnectedSpace_nonzeroMaciasSpace [Nontrivial R] [NoZeroDivisors R] :
    UltraconnectedSpace (NonzeroMaciasSpace R) :=
  have : PreultraconnectedSpace (NonzeroMaciasSpace R) :=
    preultraconnectedSpace_iff_closure_singleton_inter_forall.mpr fun x y ↦ by
      refine ⟨⟨x.val * y.val, mul_ne_zero x.ne_zero y.ne_zero⟩, ?_⟩
      rw [← closure_nonzeroSingleton_mul x y]
      exact subset_closure rfl
  ⟨inferInstance⟩

/-- Unnumbered corollary after Theorem `\ref{cor}`: $M(R)$ is normal. -/
theorem normalSpace_nonzeroMaciasSpace [Nontrivial R] [NoZeroDivisors R] :
    NormalSpace (NonzeroMaciasSpace R) :=
  @PreultraconnectedSpace.normalSpace _ _
    (isUltraconnectedSpace_nonzeroMaciasSpace (R := R)).toPreultraconnectedSpace

/-- Unnumbered corollary after Theorem `\ref{cor}`: $M(R)$ is limit point compact. -/
theorem limitPointCompactSpace_nonzeroMaciasSpace [Nontrivial R] [NoZeroDivisors R] :
    LimitPointCompactSpace (NonzeroMaciasSpace R) :=
  @PreultraconnectedSpace.limitPointCompactSpace _ _
    (isUltraconnectedSpace_nonzeroMaciasSpace (R := R)).toPreultraconnectedSpace

/-- Unnumbered corollary after Theorem `\ref{cor}`: $M(R)$ is pseudocompact. -/
theorem isPseudocompact_nonzeroMaciasSpace [Nontrivial R] [NoZeroDivisors R] :
    TopologicalSpace.IsPseudocompact (NonzeroMaciasSpace R) :=
  @PreultraconnectedSpace.isPseudocompact _ _
    (isUltraconnectedSpace_nonzeroMaciasSpace (R := R)).toPreultraconnectedSpace

/-- Unnumbered corollary after Theorem `\ref{cor}`: $M(R)$ is path-connected. -/
theorem pathConnectedSpace_nonzeroMaciasSpace [Nontrivial R] [NoZeroDivisors R] :
    PathConnectedSpace (NonzeroMaciasSpace R) :=
  @UltraconnectedSpace.pathConnectedSpace _ _
    (isUltraconnectedSpace_nonzeroMaciasSpace (R := R))

end GeneralRingCorollaries

end Example1AndUltraconnectedness

section JacobsonOfIdeal

variable {R : Type*} [CommRing R]

/-- The intersection
$\mathbb{j}(I) = \bigcap_{\mathfrak{m} \in \mathfrak{M}, I \subseteq \mathfrak{m}} \mathfrak{m}$
of all maximal ideals containing an ideal $I$ (Gilmer's Jacobson radical of $I$). -/
def idealJacobson (I : Ideal R) : Ideal R :=
  sInf {m : Ideal R | m.IsMaximal ∧ I ≤ m}

theorem mem_idealJacobson_iff {I : Ideal R} {r : R} :
    r ∈ idealJacobson I ↔ ∀ m : Ideal R, m.IsMaximal → I ≤ m → r ∈ m := by
  simp only [idealJacobson, Submodule.mem_sInf, mem_ofPred_eq, and_imp]

private lemma sup_span_eq_top_of_isMaximal_of_notMem {m : Ideal R} (hm : m.IsMaximal)
    {x : R} (hxm : x ∉ m) : Ideal.span ({x} : Set R) ⊔ m = ⊤ := by
  refine hm.1.2 _ (lt_of_le_of_ne le_sup_right fun h ↦ ?_)
  apply hxm
  rw [h]
  exact Ideal.mem_sup_left (Ideal.subset_span (mem_singleton x))

/-- Unnumbered proposition on proper ideals (`\label{section3}`, line 239) for $\widetilde{M(R)}$
(generalized to any ideal $I$ of $R$): $\mathbf{cl}_{\widetilde{M(R)}}(I) = \mathbb{j}(I)$. -/
theorem closure_ideal_eq_idealJacobson (I : Ideal R) :
    closure (MaciasSpace.val ⁻¹' (I : Set R)) =
      MaciasSpace.val ⁻¹' (idealJacobson I : Set R) := by
  ext r
  rw [mem_closure_maciasSpace_iff, mem_preimage, SetLike.mem_coe, mem_idealJacobson_iff]
  constructor
  · intro h m hm hIm
    by_contra hrm
    have hcop := sup_span_eq_top_of_isMaximal_of_notMem hm hrm
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at hcop
    obtain ⟨w, hrspan, y, hym, hy1⟩ := hcop
    obtain ⟨a, har⟩ := Ideal.mem_span_singleton.mp hrspan
    have hmem : r.val ∈ comaximalSet y := by
      rw [mem_comaximalSet_iff]
      refine ⟨1, a, ?_⟩
      linear_combination hy1 - har
    obtain ⟨z, hzI, hzy⟩ := h y hmem
    obtain ⟨c, d, hcd⟩ := mem_comaximalSet_iff.mp hzy
    have h1m : (1 : R) ∈ m := by
      have hsum : c * y + d * z.val ∈ m :=
        m.add_mem (m.mul_mem_left c hym) (m.mul_mem_left d (hIm hzI))
      rwa [hcd] at hsum
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1m)
  · intro hr k hk
    by_contra hdisj
    push Not at hdisj
    have hsup : I ⊔ Ideal.span ({k} : Set R) ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at htop
      obtain ⟨z, hzI, w, hkspan, hzk1⟩ := htop
      obtain ⟨b, hbk⟩ := Ideal.mem_span_singleton.mp hkspan
      have hzk : (⟨z⟩ : MaciasSpace R).val ∈ comaximalSet k := by
        rw [mem_comaximalSet_iff]
        refine ⟨b, 1, ?_⟩
        linear_combination hzk1 - hbk
      exact hdisj ⟨z⟩ hzI hzk
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hsup
    have hIm : I ≤ m := le_sup_left.trans hle
    have hkm : k ∈ m := (le_sup_right.trans hle) (Ideal.subset_span (mem_singleton k))
    have hrm : r.val ∈ m := hr m hm hIm
    obtain ⟨a, b, hab⟩ := mem_comaximalSet_iff.mp hk
    have h1m : (1 : R) ∈ m := by
      have hsum : a * k + b * r.val ∈ m :=
        m.add_mem (m.mul_mem_left a hkm) (m.mul_mem_left b hrm)
      rwa [hab] at hsum
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1m)

/-- Proposition `\ref{propclausure}` for $\widetilde{M(R)}$: for every $x \in R$,
$\mathbf{cl}_{\widetilde{M(R)}}(\{x\}) = \mathbb{j}(\langle x \rangle)$. -/
theorem closure_singleton_eq_idealJacobson (x : R) :
    closure ({(⟨x⟩ : MaciasSpace R)} : Set (MaciasSpace R)) =
      MaciasSpace.val ⁻¹' (idealJacobson (Ideal.span ({x} : Set R)) : Set R) := by
  have hcl_span : closure (MaciasSpace.val ⁻¹' (Ideal.span ({x} : Set R) : Set R)) =
      closure ({(⟨x⟩ : MaciasSpace R)} : Set (MaciasSpace R)) := by
    refine Subset.antisymm ?_ (closure_mono ?_)
    · exact isClosed_closure.closure_subset_iff.mpr (span_subset_closure_singleton x)
    · rw [singleton_subset_iff, mem_preimage, SetLike.mem_coe]
      exact Ideal.subset_span (mem_singleton x)
  rw [← hcl_span]
  exact closure_ideal_eq_idealJacobson (Ideal.span ({x} : Set R))

/-- Proposition `\ref{propclausure}` for $M(R)$: when $R$ has no zero divisors, for every
$x \in R^0$, $\mathbf{cl}_{M(R)}(\{x\}) = \mathbb{j}(\langle x \rangle)^0$. -/
theorem closure_nonzeroSingleton_eq_idealJacobson [Nontrivial R] [NoZeroDivisors R]
    (x : NonzeroMaciasSpace R) :
    closure ({x} : Set (NonzeroMaciasSpace R)) =
      nonzeroTrace (idealJacobson (Ideal.span ({x.val} : Set R)) : Set R) := by
  ext y
  rw [mem_closure_nonzeroMacias_singleton_iff, closure_singleton_eq_idealJacobson]
  rfl

/-- First corollary after Proposition `\ref{propclausure}` for $\widetilde{M(R)}$:
$\sqrt{\langle x \rangle} \subseteq \mathbf{cl}_{\widetilde{M(R)}}(\{x\})$. -/
theorem radical_span_subset_closure_singleton (x : R) :
    MaciasSpace.val ⁻¹' ((Ideal.span ({x} : Set R)).radical : Set R) ⊆
      closure ({(⟨x⟩ : MaciasSpace R)} : Set (MaciasSpace R)) := by
  rw [closure_singleton_eq_idealJacobson]
  intro r hr
  rw [mem_preimage, SetLike.mem_coe, mem_idealJacobson_iff]
  intro m hm hxm
  exact (hm.isPrime.radical_le_iff.mpr hxm) hr

/-- First corollary after Proposition `\ref{propclausure}` for $M(R)$:
$\sqrt{\langle x \rangle}^0 \subseteq \mathbf{cl}_{M(R)}(\{x\})$. -/
theorem radical_span_nonzeroTrace_subset_closure_nonzeroSingleton [Nontrivial R] [NoZeroDivisors R]
    (x : NonzeroMaciasSpace R) :
    nonzeroTrace ((Ideal.span ({x.val} : Set R)).radical : Set R) ⊆
      closure ({x} : Set (NonzeroMaciasSpace R)) := by
  intro y hy
  rw [mem_closure_nonzeroMacias_singleton_iff]
  exact radical_span_subset_closure_singleton x.val hy

/-- Second corollary after Proposition `\ref{propclausure}` for $\widetilde{M(R)}$: in a PID $R$,
for every irreducible element $p \in R$,
$\mathbf{cl}_{\widetilde{M(R)}}(\{p\}) = \sqrt{\langle p \rangle}$. -/
theorem closure_singleton_eq_radical_of_irreducible_of_pid [IsDomain R] [IsPrincipalIdealRing R]
    {p : R} (hp : Irreducible p) :
    closure ({(⟨p⟩ : MaciasSpace R)} : Set (MaciasSpace R)) =
      MaciasSpace.val ⁻¹' ((Ideal.span ({p} : Set R)).radical : Set R) := by
  have hprime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  have hid_prime : (Ideal.span ({p} : Set R)).IsPrime :=
    (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  rw [closure_singleton_eq_span_of_irreducible_of_pid hp, hid_prime.radical]

/-- Second corollary after Proposition `\ref{propclausure}` for $M(R)$: in a PID $R$, for every
irreducible element $p \in R^0$, $\mathbf{cl}_{M(R)}(\{p\}) = \sqrt{\langle p \rangle}^0$. -/
theorem closure_nonzeroSingleton_eq_radical_of_irreducible_of_pid [IsDomain R]
    [IsPrincipalIdealRing R] (p : NonzeroMaciasSpace R) (hp : Irreducible p.val) :
    closure ({p} : Set (NonzeroMaciasSpace R)) =
      nonzeroTrace ((Ideal.span ({p.val} : Set R)).radical : Set R) := by
  ext y
  rw [mem_closure_nonzeroMacias_singleton_iff]
  change y.toMacias ∈ closure ({(⟨p.val⟩ : MaciasSpace R)} : Set (MaciasSpace R)) ↔
    y ∈ nonzeroTrace ((Ideal.span ({p.val} : Set R)).radical : Set R)
  rw [closure_singleton_eq_radical_of_irreducible_of_pid hp]
  rfl

private lemma prime_X_poly {A : Type*} [CommRing A] [IsDomain A] :
    Prime (Polynomial.X : Polynomial A) := by
  refine ⟨Polynomial.X_ne_zero, Polynomial.not_isUnit_X, fun a b hab ↦ ?_⟩
  have h0 : a.coeff 0 * b.coeff 0 = 0 := by
    rcases hab with ⟨c, hc⟩
    have hc0 := congrArg (fun p : Polynomial A ↦ p.coeff 0) hc
    simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul] at hc0
    exact hc0
  rw [mul_eq_zero] at h0
  rcases h0 with ha0 | hb0
  · left
    exact Polynomial.X_dvd_iff.mpr ha0
  · right
    exact Polynomial.X_dvd_iff.mpr hb0

/-- Third corollary after Proposition `\ref{propclausure}` (erratum counterexample): in the
polynomial ring $R = \mathbb{Z}_{(2)}[X]$ over $\mathbb{Z}$ localized at $\langle 2 \rangle$,
the indeterminate $X$ is prime, yet $\mathbf{cl}_{\widetilde{M(R)}}(\{X\}) \neq \langle X \rangle$
because $2 \in \mathbf{cl}_{\widetilde{M(R)}}(\{X\}) \setminus \langle X \rangle$. -/
theorem erratum_prime_closure_disproof (P : Ideal ℤ) [P.IsPrime]
    (hP : P = Ideal.span ({(2 : ℤ)} : Set ℤ)) :
    Prime (Polynomial.X : Polynomial (Localization.AtPrime P)) ∧
      closure ({(⟨Polynomial.X⟩ : MaciasSpace (Polynomial (Localization.AtPrime P)))} :
        Set (MaciasSpace (Polynomial (Localization.AtPrime P)))) ≠
        MaciasSpace.val ⁻¹' (Ideal.span ({(Polynomial.X :
          Polynomial (Localization.AtPrime P))} :
          Set (Polynomial (Localization.AtPrime P))) :
          Set (Polynomial (Localization.AtPrime P))) := by
  refine ⟨prime_X_poly, ?_⟩
  intro heq
  have h2_mem : (⟨(2 : Polynomial (Localization.AtPrime P))⟩ :
      MaciasSpace (Polynomial (Localization.AtPrime P))) ∈
      closure ({(⟨Polynomial.X⟩ : MaciasSpace (Polynomial (Localization.AtPrime P)))} :
        Set (MaciasSpace (Polynomial (Localization.AtPrime P)))) := by
    rw [closure_singleton_eq_idealJacobson, mem_preimage, SetLike.mem_coe, mem_idealJacobson_iff]
    intro m hm hXm
    by_contra h2m
    have hcop := sup_span_eq_top_of_isMaximal_of_notMem hm h2m
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at hcop
    obtain ⟨w, h2s, y, hym, hy1⟩ := hcop
    obtain ⟨a, ha2⟩ := Ideal.mem_span_singleton.mp h2s
    have hcoeff0 : a.coeff 0 * 2 + y.coeff 0 = 1 := by
      have h0 := congrArg (fun p : Polynomial (Localization.AtPrime P) ↦ p.coeff 0) hy1
      simp only [Polynomial.coeff_add, ha2, Polynomial.mul_coeff_zero, Polynomial.coeff_ofNat_zero,
        AddMonoidAlgebra.coeff_one_zero] at h0
      linear_combination h0
    let maxLoc := IsLocalRing.maximalIdeal (Localization.AtPrime P)
    have hy0_mem : y.coeff 0 ∈ maxLoc := by
      by_contra hy0_nmem
      have hy0_unit : IsUnit (y.coeff 0) :=
        IsLocalRing.notMem_maximalIdeal.mp hy0_nmem
      have hker : RingHom.ker (Polynomial.evalRingHom (0 : Localization.AtPrime P)) =
          Ideal.span ({(Polynomial.X : Polynomial (Localization.AtPrime P))} :
            Set (Polynomial (Localization.AtPrime P))) := by
        simpa using Polynomial.ker_evalRingHom (0 : Localization.AtPrime P)
      have hy_eq : y - Polynomial.C (y.coeff 0) ∈
          Ideal.span ({(Polynomial.X : Polynomial (Localization.AtPrime P))} :
            Set (Polynomial (Localization.AtPrime P))) := by
        rw [← hker, RingHom.mem_ker, map_sub, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, sub_eq_zero, Polynomial.eval_eq_sum_range, Finset.sum_eq_single 0]
        · simp
        · intro b _ hb0
          simp [zero_pow hb0]
        · intro h0
          exfalso
          exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))
      have hy_mk : Ideal.Quotient.mk m y = Ideal.Quotient.mk m (Polynomial.C (y.coeff 0)) :=
        Ideal.Quotient.eq.mpr (hXm hy_eq)
      have hy_unit_mod : IsUnit (Ideal.Quotient.mk m y) := by
        rw [hy_mk]
        exact hy0_unit.map ((Ideal.Quotient.mk m).comp Polynomial.C)
      have h0_mod : Ideal.Quotient.mk m y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hym
      rw [h0_mod] at hy_unit_mod
      have := Ideal.Quotient.field m
      exact not_isUnit_zero hy_unit_mod
    have h2_loc : (2 : Localization.AtPrime P) ∈ maxLoc := by
      have h2_in_P : (2 : ℤ) ∈ P := by
        rw [hP]
        exact Ideal.subset_span (mem_singleton (2 : ℤ))
      have h2_mem :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P 2).mpr h2_in_P
      simpa only [map_ofNat] using h2_mem
    have h1_loc : (1 : Localization.AtPrime P) ∈ maxLoc := by
      have hsum : a.coeff 0 * 2 + y.coeff 0 ∈ maxLoc :=
        maxLoc.add_mem (maxLoc.mul_mem_left _ h2_loc) hy0_mem
      rwa [hcoeff0] at hsum
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one maxLoc).mpr h1_loc)
  rw [heq, mem_preimage, SetLike.mem_coe, Ideal.mem_span_singleton] at h2_mem
  rcases h2_mem with ⟨q, hq⟩
  have hdeg := congrArg Polynomial.natDegree hq
  by_cases hq0 : q = 0
  · subst hq0
    rw [mul_zero] at hq
    have h20 : (2 : Localization.AtPrime P) = 0 := by
      simpa using congrArg (fun p : Polynomial (Localization.AtPrime P) ↦ p.coeff 0) hq
    have h2z : (2 : ℤ) = 0 :=
      (IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors)
        (by simpa using h20)
    omega
  · rw [Polynomial.natDegree_ofNat, Polynomial.natDegree_X_mul hq0] at hdeg
    omega

/-- Third corollary after Proposition `\ref{propclausure}` (sharp repair): if $\langle x \rangle$ is
a maximal ideal of $R$, then $\mathbf{cl}_{\widetilde{M(R)}}(\{x\}) = \langle x \rangle$. -/
theorem closure_singleton_eq_span_of_isMaximal {x : R}
    (hmax : (Ideal.span ({x} : Set R)).IsMaximal) :
    closure ({(⟨x⟩ : MaciasSpace R)} : Set (MaciasSpace R)) =
      MaciasSpace.val ⁻¹' (Ideal.span ({x} : Set R) : Set R) := by
  rw [closure_singleton_eq_idealJacobson]
  ext r
  simp only [mem_preimage, SetLike.mem_coe, mem_idealJacobson_iff]
  refine ⟨fun h ↦ h _ hmax le_rfl, fun hr m _ hxm ↦ hxm hr⟩

/-- Unnumbered proposition on proper ideals (erratum counterexample for $M(R)$): for
$R = \mathbb{Z}_{(2)}$ and the proper zero ideal $I = \bot$,
$\mathbf{cl}_{M(R)}(I^0) = \emptyset \neq \mathbb{j}(I)^0$. -/
theorem erratum_prop_ideal_nonzero_disproof (P : Ideal ℤ) [P.IsPrime]
    (hP : P = Ideal.span ({(2 : ℤ)} : Set ℤ)) :
    closure (nonzeroTrace ((⊥ : Ideal (Localization.AtPrime P)) :
      Set (Localization.AtPrime P))) ≠
      nonzeroTrace (idealJacobson (⊥ : Ideal (Localization.AtPrime P)) :
        Set (Localization.AtPrime P)) := by
  intro heq
  have hemp : nonzeroTrace ((⊥ : Ideal (Localization.AtPrime P)) :
      Set (Localization.AtPrime P)) = ∅ := by
    ext x
    simp [x.ne_zero]
  rw [hemp, closure_empty] at heq
  have h2ne : (algebraMap ℤ (Localization.AtPrime P) 2) ≠ 0 := by
    intro h0
    have h2z : (2 : ℤ) = 0 :=
      (IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors)
        (by simpa using h0)
    omega
  let x2 : NonzeroMaciasSpace (Localization.AtPrime P) := ⟨algebraMap ℤ _ 2, h2ne⟩
  have hx2_mem : x2 ∈ nonzeroTrace (idealJacobson (⊥ : Ideal (Localization.AtPrime P)) :
      Set (Localization.AtPrime P)) := by
    rw [mem_nonzeroTrace_iff, SetLike.mem_coe, mem_idealJacobson_iff]
    intro m hm _
    have hm_eq : m = IsLocalRing.maximalIdeal _ := IsLocalRing.eq_maximalIdeal hm
    rw [hm_eq]
    have h2_in_P : (2 : ℤ) ∈ P := by
      rw [hP]
      exact Ideal.subset_span (mem_singleton (2 : ℤ))
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P 2).mpr h2_in_P
  rw [← heq] at hx2_mem
  exact hx2_mem

/-- Unnumbered proposition on proper ideals (sharp repair for $M(R)$): for every nonzero proper
ideal $I$ of an integral domain $R$, $\mathbf{cl}_{M(R)}(I^0) = \mathbb{j}(I)^0$. -/
theorem closure_nonzeroIdeal_eq_idealJacobson [IsDomain R] {I : Ideal R}
    (hI0 : I ≠ ⊥) (hItop : I ≠ ⊤) :
    closure (nonzeroTrace (I : Set R)) = nonzeroTrace (idealJacobson I : Set R) := by
  ext r
  rw [mem_closure_nonzeroMaciasSpace_iff, mem_nonzeroTrace_iff, SetLike.mem_coe,
    mem_idealJacobson_iff]
  constructor
  · intro h m hm hIm
    by_contra hrm
    have hcop := sup_span_eq_top_of_isMaximal_of_notMem hm hrm
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at hcop
    obtain ⟨w, hrspan, y, hym, hy1⟩ := hcop
    obtain ⟨a, har⟩ := Ideal.mem_span_singleton.mp hrspan
    by_cases hy0 : y = 0
    · subst hy0
      rw [add_zero] at hy1
      have hru : IsUnit r.val := isUnit_iff_exists_inv.mpr ⟨a, by linear_combination hy1 - har⟩
      obtain ⟨w', hwI, hw0⟩ := (Submodule.ne_bot_iff I).mp hI0
      obtain ⟨z, hzI, hzw⟩ := h ⟨w', hw0⟩ (by
        rw [mem_nonzeroComaximalSet_iff]
        exact mem_comaximalSet_of_isUnit hru w')
      obtain ⟨c, d, hcd⟩ := mem_comaximalSet_iff.mp (mem_nonzeroComaximalSet_iff.mp hzw)
      have h1I : (1 : R) ∈ I := by
        have hsum : c * w' + d * z.val ∈ I :=
          I.add_mem (I.mul_mem_left c hwI) (I.mul_mem_left d hzI)
        rwa [hcd] at hsum
      exact hItop ((Ideal.eq_top_iff_one I).mpr h1I)
    · have hmem : r ∈ nonzeroComaximalSet y := by
        rw [mem_nonzeroComaximalSet_iff, mem_comaximalSet_iff]
        refine ⟨1, a, ?_⟩
        linear_combination hy1 - har
      obtain ⟨z, hzI, hzy⟩ := h ⟨y, hy0⟩ hmem
      obtain ⟨c, d, hcd⟩ := mem_comaximalSet_iff.mp (mem_nonzeroComaximalSet_iff.mp hzy)
      have h1m : (1 : R) ∈ m := by
        have hsum : c * y + d * z.val ∈ m :=
          m.add_mem (m.mul_mem_left c hym) (m.mul_mem_left d (hIm hzI))
        rwa [hcd] at hsum
      exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1m)
  · intro hr k hk
    by_contra hdisj
    push Not at hdisj
    have hsup : I ⊔ Ideal.span ({k.val} : Set R) ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at htop
      obtain ⟨z, hzI, w, hkspan, hzk1⟩ := htop
      obtain ⟨b, hbk⟩ := Ideal.mem_span_singleton.mp hkspan
      by_cases hz0 : z = 0
      · subst hz0
        rw [zero_add] at hzk1
        have hku : IsUnit k.val := isUnit_iff_exists_inv.mpr ⟨b, by linear_combination hzk1 - hbk⟩
        obtain ⟨w', hwI, hw0⟩ := (Submodule.ne_bot_iff I).mp hI0
        refine hdisj ⟨w', hw0⟩ hwI ?_
        rw [mem_nonzeroComaximalSet_iff]
        exact mem_comaximalSet_comm.mp (mem_comaximalSet_of_isUnit hku w')
      · refine hdisj ⟨z, hz0⟩ hzI ?_
        rw [mem_nonzeroComaximalSet_iff, mem_comaximalSet_iff]
        refine ⟨b, 1, ?_⟩
        linear_combination hzk1 - hbk
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hsup
    have hIm : I ≤ m := le_sup_left.trans hle
    have hkm : k.val ∈ m := (le_sup_right.trans hle) (Ideal.subset_span (mem_singleton k.val))
    have hrm : r.val ∈ m := hr m hm hIm
    obtain ⟨a, b, hab⟩ := mem_comaximalSet_iff.mp (mem_nonzeroComaximalSet_iff.mp hk)
    have h1m : (1 : R) ∈ m := by
      have hsum : a * k.val + b * r.val ∈ m :=
        m.add_mem (m.mul_mem_left a hkm) (m.mul_mem_left b hrm)
      rwa [hab] at hsum
    exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1m)

end JacobsonOfIdeal

section CoprimalityAndUFD

variable {R : Type*} [CommRing R]

variable (R) in
/-- The condition that pairwise coprimality (having no common nonunit divisor) implies
comaximality ($\langle x \rangle + \langle y \rangle = R$). -/
def CoprimeImpliesComaximal : Prop :=
  ∀ x y : R, IsRelPrime x y → IsCoprime x y

/-- Theorem `\ref{th3}`: if coprimality implies comaximality in an integral domain $R$ and $p \in R$
is prime, then $R \setminus \sigma_p = \langle p \rangle$. -/
theorem compl_comaximalSet_eq_span_of_prime [IsDomain R] (hcc : CoprimeImpliesComaximal R)
    {p : R} (hp : Prime p) :
    (MaciasSpace.val ⁻¹' comaximalSet p)ᶜ =
      MaciasSpace.val ⁻¹' (Ideal.span ({p} : Set R) : Set R) := by
  ext x
  rw [mem_compl_iff, mem_preimage, mem_comaximalSet_iff, mem_preimage, SetLike.mem_coe,
    Ideal.mem_span_singleton]
  constructor
  · intro hncop
    by_contra hndvd
    refine hncop (hcc p x.val ?_)
    intro d hdp hdx
    rcases hdp with ⟨c, hpc⟩
    rcases hp.irreducible.isUnit_or_isUnit hpc with hd | hc
    · exact hd
    · exfalso
      rcases hc with ⟨u, rfl⟩
      exact hndvd (dvd_trans ⟨u⁻¹.val, by rw [hpc, mul_assoc, u.mul_inv, mul_one]⟩ hdx)
  · rintro ⟨a, hxa⟩ hcop
    rw [hxa] at hcop
    exact hp.not_isUnit (isCoprime_self.mp (IsCoprime.of_isCoprime_of_dvd_right hcop ⟨a, rfl⟩))

/-- Theorem `\ref{th4}` (generalized to any commutative ring $R$): if
$R \setminus \sigma_x = \langle x \rangle$ for every nonzero nonunit $x \in R^\#$, then coprimality
implies comaximality in $R$. -/
theorem coprimeImpliesComaximal_of_forall_nonzeroNonunit
    (h : ∀ x : R, x ≠ 0 → ¬ IsUnit x →
      (MaciasSpace.val ⁻¹' comaximalSet x)ᶜ =
        MaciasSpace.val ⁻¹' (Ideal.span ({x} : Set R) : Set R)) :
    CoprimeImpliesComaximal R := by
  intro x y hrel
  by_cases hx0 : x = 0
  · subst hx0
    exact isCoprime_zero_left.mpr (@hrel y (dvd_zero y) dvd_rfl)
  by_cases hy0 : y = 0
  · subst hy0
    exact isCoprime_zero_right.mpr (@hrel x dvd_rfl (dvd_zero x))
  by_cases hxu : IsUnit x
  · exact mem_comaximalSet_comm.mp (mem_comaximalSet_of_isUnit hxu y)
  by_cases hyu : IsUnit y
  · exact mem_comaximalSet_of_isUnit hyu x
  by_contra hncop
  have hy_mem : (⟨y⟩ : MaciasSpace R) ∈ (MaciasSpace.val ⁻¹' comaximalSet x)ᶜ := by
    rw [mem_compl_iff, mem_preimage, mem_comaximalSet_iff]
    exact hncop
  rw [h x hx0 hxu, mem_preimage, SetLike.mem_coe, Ideal.mem_span_singleton] at hy_mem
  exact hxu (@hrel x dvd_rfl hy_mem)

/-- Theorem `\ref{th5}` (generalized to any commutative ring $R$ with atomic factorizations): if
every nonzero nonunit factors as a finite product of irreducibles and
$R \setminus \sigma_p = \langle p \rangle$ for every irreducible element $p \in R$, then
coprimality implies comaximality. -/
theorem coprimeImpliesComaximal_of_atomic
    (hatomic : ∀ x : R, x ≠ 0 → ¬ IsUnit x →
      ∃ s : Multiset R, (∀ p ∈ s, Irreducible p) ∧ Associated s.prod x)
    (h : ∀ p : R, Irreducible p →
      (MaciasSpace.val ⁻¹' comaximalSet p)ᶜ =
        MaciasSpace.val ⁻¹' (Ideal.span ({p} : Set R) : Set R)) :
    CoprimeImpliesComaximal R := by
  have factor_lemma : ∀ (s : Multiset R), (∀ p ∈ s, Irreducible p) →
      (MaciasSpace.val ⁻¹' comaximalSet s.prod)ᶜ ⊆
        ⋃ p ∈ s, MaciasSpace.val ⁻¹' (Ideal.span ({p} : Set R) : Set R) := by
    intro s hs z hz
    rw [mem_compl_iff, mem_preimage] at hz
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.prod_zero, mem_comaximalSet_iff] at hz
      exact False.elim (hz isCoprime_one_left)
    | cons p t ih =>
      rw [Multiset.prod_cons, comaximalSet_mul, mem_inter_iff, not_and_or] at hz
      simp only [Multiset.mem_cons, iUnion_iUnion_eq_or_left, mem_union]
      rcases hz with hzp | hzt
      · left
        have hzp' : z ∈ (MaciasSpace.val ⁻¹' comaximalSet p)ᶜ := hzp
        rw [h p (hs p (Multiset.mem_cons_self p t))] at hzp'
        exact hzp'
      · right
        exact ih (fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq)) hzt
  intro x y hrel
  by_cases hx0 : x = 0
  · subst hx0
    exact isCoprime_zero_left.mpr (@hrel y (dvd_zero y) dvd_rfl)
  by_cases hy0 : y = 0
  · subst hy0
    exact isCoprime_zero_right.mpr (@hrel x dvd_rfl (dvd_zero x))
  by_cases hxu : IsUnit x
  · exact mem_comaximalSet_comm.mp (mem_comaximalSet_of_isUnit hxu y)
  by_cases hyu : IsUnit y
  · exact mem_comaximalSet_of_isUnit hyu x
  obtain ⟨sx, hsx, ⟨ux, hux⟩⟩ := hatomic x hx0 hxu
  obtain ⟨sy, hsy, ⟨uy, huy⟩⟩ := hatomic y hy0 hyu
  by_contra hncop
  have hy_not_x : (⟨y⟩ : MaciasSpace R) ∈ (MaciasSpace.val ⁻¹' comaximalSet sx.prod)ᶜ := by
    rw [mem_compl_iff, mem_preimage, mem_comaximalSet_iff]
    intro hcop
    refine hncop ?_
    rw [← hux, IsCoprime.mul_left_iff]
    exact ⟨hcop, mem_comaximalSet_comm.mp (mem_comaximalSet_of_isUnit ux.isUnit y)⟩
  have hmem_union := factor_lemma sx hsx hy_not_x
  simp only [mem_iUnion, mem_preimage, SetLike.mem_coe, Ideal.mem_span_singleton] at hmem_union
  obtain ⟨p, hp_mem, hy_span⟩ := hmem_union
  have hp_dvd_x : p ∣ x := dvd_trans (Multiset.dvd_prod hp_mem) ⟨ux, hux.symm⟩
  exact (hsx p hp_mem).not_isUnit (@hrel p hp_dvd_x hy_span)

/-- Corollary `\ref{corcara}`: if $R$ is a unique factorization domain, then $R$ is a principal
ideal domain if and only if for every irreducible element $p \in R$,
$\langle p \rangle = \mathbf{cl}_{\widetilde{M(R)}}(\{p\}) = R \setminus \sigma_p$. -/
theorem isPrincipalIdealRing_iff_closure_irreducible_of_ufd [IsDomain R]
    [UniqueFactorizationMonoid R] :
    IsPrincipalIdealRing R ↔
      ∀ p : R, Irreducible p →
        closure ({(⟨p⟩ : MaciasSpace R)} : Set (MaciasSpace R)) =
          MaciasSpace.val ⁻¹' (Ideal.span ({p} : Set R) : Set R) ∧
          (MaciasSpace.val ⁻¹' comaximalSet p)ᶜ =
            MaciasSpace.val ⁻¹' (Ideal.span ({p} : Set R) : Set R) := by
  constructor
  · intro hpid p hp
    have hprime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
    refine ⟨closure_singleton_eq_span_of_irreducible_of_pid hp, ?_⟩
    refine compl_comaximalSet_eq_span_of_prime ?_ hprime
    intro x y hrel
    exact isRelPrime_iff_isCoprime.mp hrel
  · intro h
    have hcc : CoprimeImpliesComaximal R := by
      refine coprimeImpliesComaximal_of_atomic ?_ (fun p hp ↦ (h p hp).2)
      intro x hx0 hxu
      obtain ⟨s, hs, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors x hx0
      exact ⟨s, fun p hp ↦ (hs p hp).irreducible, hassoc⟩
    have hbezout : ∀ a b : R, ∃ g : R, Ideal.span ({a, b} : Set R) = Ideal.span ({g} : Set R) := by
      intro a b
      by_cases ha0 : a = 0
      · subst ha0
        refine ⟨b, ?_⟩
        ext z
        simp only [Ideal.mem_span_pair, Ideal.mem_span_singleton]
        constructor
        · rintro ⟨r, s, rfl⟩
          exact ⟨s, by ring⟩
        · rintro ⟨c, rfl⟩
          exact ⟨0, c, by ring⟩
      let S : Set R := {a' : R | ∃ g : R, g ∣ a ∧ g ∣ b ∧ a = g * a'}
      have hSne : S.Nonempty := ⟨a, 1, one_dvd a, one_dvd b, (one_mul a).symm⟩
      obtain ⟨a', ⟨g, hga, hgb, ha_eq⟩, hmin_a'⟩ :=
        WellFounded.has_min wellFounded_dvdNotUnit S hSne
      obtain ⟨b', hb_eq⟩ := hgb
      have hrel : IsRelPrime a' b' := by
        intro d hda hdb
        by_contra hndu
        rcases hda with ⟨c, ha'c⟩
        have ha'_nz : a' ≠ 0 := fun ha'0 ↦ ha0 (by simp [ha_eq, ha'0])
        have hc_in : c ∈ S := by
          refine ⟨g * d, ?_, ?_, ?_⟩
          · exact ⟨c, by rw [ha_eq, ha'c, mul_assoc]⟩
          · rcases hdb with ⟨e, hb'e⟩
            exact ⟨e, by rw [hb_eq, hb'e, mul_assoc]⟩
          · rw [ha_eq, ha'c, mul_assoc]
        exact hmin_a' c hc_in ⟨fun hc0 ↦ ha'_nz (by simp [ha'c, hc0]), d, hndu,
          by rw [ha'c, mul_comm]⟩
      obtain ⟨u, v, huv⟩ := hcc a' b' hrel
      refine ⟨g, ?_⟩
      ext z
      simp only [Ideal.mem_span_pair, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨r, s, rfl⟩
        exact ⟨r * a' + s * b', by rw [ha_eq, hb_eq]; ring⟩
      · rintro ⟨c, rfl⟩
        refine ⟨c * u, c * v, ?_⟩
        calc c * u * a + c * v * b
            = c * g * (u * a' + v * b') := by rw [ha_eq, hb_eq]; ring
          _ = g * c := by rw [huv]; ring
    refine ⟨fun I ↦ ?_⟩
    by_cases hIbot : I = ⊥
    · subst hIbot
      exact ⟨0, by simp⟩
    obtain ⟨a₀, ha₀I, ha₀0⟩ := (Submodule.ne_bot_iff I).mp hIbot
    have hmin : ∃ a ∈ I, a ≠ 0 ∧ ∀ b ∈ I, ¬ DvdNotUnit b a := by
      have hne_set : {x : R | x ∈ I ∧ x ≠ 0}.Nonempty := ⟨a₀, ha₀I, ha₀0⟩
      obtain ⟨a, ha_mem, ha_min⟩ :=
        WellFounded.has_min wellFounded_dvdNotUnit _ hne_set
      exact ⟨a, ha_mem.1, ha_mem.2, fun b hbI hdvd ↦ ha_min b ⟨hbI, fun hb0 ↦ by
        rcases hdvd with ⟨hb0', _⟩
        exact hb0' hb0⟩ hdvd⟩
    obtain ⟨a, haI, ha0, hamin⟩ := hmin
    refine ⟨a, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr haI)⟩
    intro b hbI
    obtain ⟨g, hg⟩ := hbezout a b
    have hg_mem : g ∈ Ideal.span ({g} : Set R) := Ideal.subset_span (mem_singleton g)
    rw [← hg, Ideal.mem_span_pair] at hg_mem
    obtain ⟨u, v, huv⟩ := hg_mem
    have hgI : g ∈ I := by
      rw [← huv]
      exact I.add_mem (I.mul_mem_left u haI) (I.mul_mem_left v hbI)
    have hga : g ∣ a := by
      have ha_in : a ∈ Ideal.span ({a, b} : Set R) := Ideal.subset_span (by simp)
      rw [hg, Ideal.mem_span_singleton] at ha_in
      exact ha_in
    have hgb : g ∣ b := by
      have hb_in : b ∈ Ideal.span ({a, b} : Set R) := Ideal.subset_span (by simp)
      rw [hg, Ideal.mem_span_singleton] at hb_in
      exact hb_in
    have hg0 : g ≠ 0 := fun hg0 ↦ ha0 (zero_dvd_iff.mp (hg0 ▸ hga))
    rcases hga with ⟨c, hac⟩
    have hcu : IsUnit c := by
      by_contra hncu
      exact hamin g hgI ⟨hg0, c, hncu, hac⟩
    rw [Ideal.mem_span_singleton]
    rcases hcu with ⟨u', rfl⟩
    exact dvd_trans ⟨u'⁻¹.val, by rw [hac, mul_assoc, u'.mul_inv, mul_one]⟩ hgb

end CoprimalityAndUFD

end Papers.arxiv_2411_06670
