module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "On $z$-ideals and
   $z$-closure operations of semirings, I", arXiv:2410.09052, https://arxiv.org/abs/2410.09052.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.BourneQuotient
public import PaperLib.RingTheory.Ideal.ZIdeal
public import Papers.arxiv_2410_09052.Preliminaries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Distinguished Classes of $z$-Ideals: $z$-Maximal, $z$-Prime, $z$-Semiprime, and $z$-Radical

This module formalizes the first part of Section 4 (lines 384–573) of Amartya
Goswami, *"On $z$-ideals and $z$-closure operations of semirings, I"*, `arXiv:2410.09052`, under
standard Lean axioms. It develops the theory of $z$-maximal, $z$-prime, $z$-semiprime, and
$z$-radical ideals in commutative semirings:

1. **$z$-maximal ideals**: existence of $z$-maximal ideals above proper $z$-ideals and
   coincidence of $z$-maximal ideals with maximal ideals (`exists_le_isZMaximal`,
   `isZMaximal_iff_isMaximal`, `isZMaximal_iff_isMaximal'`).
2. **$z$-prime ideals and prime avoidance**: unconditional characterization of $z$-prime ideals as
   prime $z$-ideals in arbitrary commutative semirings (`isZPrime_iff_isPrime_and_isZIdeal`),
   existence of minimal $z$-prime ideals in nontrivial commutative semirings
   (`exists_minimal_isZPrime`), and the Prime Avoidance Lemma for subtractive $z$-ideals
   (`zPrime_avoidance_of_isSubtractive`) and over commutative rings
   (`zPrime_avoidance_of_commRing`).
3. **$z$-semiprime ideals and $z$-radicals**: unconditional characterization of $z$-semiprime
   ideals as semiprime $z$-ideals (`isZSemiprime_iff_isSemiprime_and_isZIdeal`), basic calculus
   of the $z$-radical (`zRadical_isZIdeal_and_le`, `zRadical_idem`,
   `zRadical_mul_eq_zRadical_inf`), multiplicative-submonoid separation lemmas
   (`isZPrime_iff_compl_mulClosed`, `isZPrime_of_maximal_disjoint_zIdeal`,
   `mem_zRadical_iff_forall_submonoid_not_disjoint`,
   `exists_submonoid_mem_disjoint_of_isZSemiprime`), the three-way characterization of proper
   $z$-semiprime ideals (`isZSemiprime_tfae`, `isZSemiprime_iff_ne_top_and_isZRadical`), and the
   minimality of $\sqrt[z]{A}$ among $z$-semiprime ideals containing a proper ideal $A$
   (`zRadical_isLeast_isZSemiprime`).

## Main declarations

- `exists_le_isZMaximal`, `isZMaximal_iff_isMaximal`, `isZMaximal_iff_isMaximal'`
- `isZPrime_iff_isPrime_and_isZIdeal`, `isZPrime_iff_of_isBZISemiring`,
  `exists_minimal_isZPrime`, `exists_minimal_isZPrime_of_isBZISemiring`
- `zPrime_avoidance_of_isSubtractive`, `zPrime_avoidance_of_commRing`,
  `exists_counterexample_zPrime_avoidance_without_isSubtractive`
- `isZSemiprime_iff_isSemiprime_and_isZIdeal`, `isZSemiprime_iff_of_isBZISemiring`
- `zRadical_mono`, `zRadical_isZIdeal_and_le`, `zRadical_idem`,
  `zRadical_inf_le_zRadical_inf`, `zRadical_inf_le_zRadical_mul`,
  `zRadical_mul_eq_zRadical_inf`
- `isZPrime_iff_compl_mulClosed`, `isZPrime_of_maximal_disjoint_zIdeal`,
  `mem_zRadical_iff_forall_submonoid_not_disjoint`,
  `exists_submonoid_mem_disjoint_of_isZSemiprime`
- `isZSemiprime_tfae`, `isZSemiprime_tfae_of_isBZISemiring`,
  `isZSemiprime_iff_ne_top_and_isZRadical`, `zRadical_isLeast_isZSemiprime`,
  `exists_isZIdeal_isZRadical_not_isZSemiprime`

## Source correspondence

- Section 4 (lines 384–573) of `zisr.tex`:
  - Lemma 4.2: `exists_le_isZMaximal`.
  - Proposition 4.3: `isZMaximal_iff_isMaximal`, `isZMaximal_iff_isMaximal'`.
  - Proposition 4.5: `isZPrime_iff_isPrime_and_isZIdeal`,
    `isZPrime_iff_of_isBZISemiring`.
  - Proposition 4.6: `exists_minimal_isZPrime`,
    `exists_minimal_isZPrime_of_isBZISemiring`.
  - Proposition 4.7 (Prime Avoidance Lemma, lines 450–455): `zPrime_avoidance_of_isSubtractive`,
    `zPrime_avoidance_of_commRing`.
  - Proposition 4.9: `isZSemiprime_iff_isSemiprime_and_isZIdeal`,
    `isZSemiprime_iff_of_isBZISemiring`.
  - Lemma 4.11: `zRadical_isZIdeal_and_le`,
    `zRadical_idem`, `zRadical_inf_le_zRadical_inf`, `zRadical_inf_le_zRadical_mul`,
    `zRadical_mul_eq_zRadical_inf`.
  - Lemma 4.12: `isZPrime_iff_compl_mulClosed`.
  - Lemma 4.13: `isZPrime_of_maximal_disjoint_zIdeal`.
  - Lemma 4.14: `mem_zRadical_iff_forall_submonoid_not_disjoint`.
  - Lemma 4.15: `exists_submonoid_mem_disjoint_of_isZSemiprime`.
  - Theorem 4.16: `isZSemiprime_tfae`, `isZSemiprime_tfae_of_isBZISemiring`,
    `isZSemiprime_iff_ne_top_and_isZRadical`.
  - Corollary 4.17 (lines 569–572): `zRadical_isLeast_isZSemiprime`.
-/

@[expose] public section

namespace Papers.arxiv_2410_09052

/-! ### 1. $z$-Maximal Ideals -/

section ZMaximal

variable {S : Type*} [CommSemiring S]

/-- Every maximal ideal of a commutative semiring is $z$-maximal. -/
private theorem isMaximal_isZMaximal {M : Ideal S} (hM : M.IsMaximal) : M.IsZMaximal :=
  Ideal.isZMaximal_iff.mpr ⟨hM.isZIdeal, hM.ne_top, fun _ _ hJne hMJ ↦ hM.eq_of_le hJne hMJ⟩

/-- Every proper ideal (in particular, every proper $z$-ideal) of a commutative semiring is
contained in a $z$-maximal ideal. -/
theorem exists_le_isZMaximal {A : Ideal S} (hne : A ≠ ⊤) :
    ∃ M : Ideal S, M.IsZMaximal ∧ A ≤ M := by
  obtain ⟨M, hM, hAM⟩ := Ideal.exists_le_maximal A hne
  exact ⟨M, isMaximal_isZMaximal hM, hAM⟩

/-- An ideal of a commutative semiring is $z$-maximal if and only if it is both a maximal ideal
and a $z$-ideal. -/
theorem isZMaximal_iff_isMaximal {M : Ideal S} :
    M.IsZMaximal ↔ M.IsMaximal ∧ M.IsZIdeal := by
  refine ⟨fun hM ↦ ⟨Ideal.isMaximal_def.mpr ⟨hM.ne_top, fun J hMJ ↦ ?_⟩, hM.isZIdeal⟩,
    fun ⟨hM, _⟩ ↦ isMaximal_isZMaximal hM⟩
  by_contra hJne
  obtain ⟨K, hKmax, hJK⟩ := Ideal.exists_le_maximal J hJne
  have hMK : M = K := hM.eq_of_le hKmax.isZIdeal hKmax.ne_top (hMJ.le.trans hJK)
  exact hMJ.ne (le_antisymm hMJ.le (hJK.trans_eq hMK.symm))

/-- An ideal of a commutative semiring is $z$-maximal if and only if it is a maximal ideal. -/
theorem isZMaximal_iff_isMaximal' {M : Ideal S} :
    M.IsZMaximal ↔ M.IsMaximal :=
  isZMaximal_iff_isMaximal.trans ⟨And.left, fun h ↦ ⟨h, h.isZIdeal⟩⟩

end ZMaximal

/-! ### 2. $z$-Prime Ideals, Minimal $z$-Primes, and Prime Avoidance -/

section ZPrime

variable {S : Type*} [CommSemiring S]

/-- In any commutative semiring, an ideal is $z$-prime if and only if it is both a prime ideal
and a $z$-ideal. -/
theorem isZPrime_iff_isPrime_and_isZIdeal {P : Ideal S} :
    P.IsZPrime ↔ P.IsPrime ∧ P.IsZIdeal := by
  refine ⟨fun hP ↦ ⟨⟨hP.ne_top, fun {a b} hab ↦ ?_⟩, hP.isZIdeal⟩,
    fun ⟨hPrime, hZ⟩ ↦ Ideal.isZPrime_iff.mpr ⟨hZ, hPrime.ne_top, fun A B _ _ hAB ↦
      hPrime.mul_le.mp hAB⟩⟩
  have hmul : (Ideal.span {a}).zClosure * (Ideal.span {b}).zClosure ≤ P := by
    calc (Ideal.span {a}).zClosure * (Ideal.span {b}).zClosure
        ≤ (Ideal.span {a} * Ideal.span {b}).zClosure :=
          Ideal.zClosure_mul_zClosure_le (Ideal.span {a}) (Ideal.span {b})
      _ = (Ideal.span {a * b}).zClosure := by rw [Ideal.span_singleton_mul_span_singleton]
      _ ≤ P.zClosure := Ideal.zClosure_mono (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hab))
      _ = P := hP.isZIdeal.zClosure_eq
  rcases hP.mul_le (Ideal.zClosure_isZIdeal _) (Ideal.zClosure_isZIdeal _) hmul with ha | hb
  · exact Or.inl (ha (Ideal.le_zClosure _ (Ideal.subset_span (Set.mem_singleton a))))
  · exact Or.inr (hb (Ideal.le_zClosure _ (Ideal.subset_span (Set.mem_singleton b))))

end ZPrime

section ZPrimeBZI1

/-- In a bzi-semiring, an ideal is $z$-prime if and only if it is both a prime ideal and a
$z$-ideal. -/
theorem isZPrime_iff_of_isBZISemiring (S : Type*) [CommSemiring S] [Ring.IsBZISemiring S]
    {P : Ideal S} :
    P.IsZPrime ↔ P.IsPrime ∧ P.IsZIdeal := by
  refine ⟨fun hP ↦ ⟨⟨hP.ne_top, fun {a b} hab ↦ ?_⟩, hP.isZIdeal⟩,
    fun ⟨hPrime, hZ⟩ ↦ Ideal.isZPrime_iff.mpr ⟨hZ, hPrime.ne_top, fun A B _ _ hAB ↦
      hPrime.mul_le.mp hAB⟩⟩
  have hmul : (Ideal.span {a}).zClosure * (Ideal.span {b}).zClosure ≤ P := by
    rw [Ring.IsBZISemiring.mul_eq_inf_of_isZIdeal
      (Ideal.zClosure_isZIdeal _) (Ideal.zClosure_isZIdeal _), ← Ideal.zClosure_inf]
    refine (Ideal.zClosure_le_iff hP.isZIdeal).mpr fun x ⟨hxa, hxb⟩ ↦ ?_
    have hx2 : x ^ 2 ∈ Ideal.span {a * b} := by
      rw [pow_two, ← Ideal.span_singleton_mul_span_singleton]
      exact Ideal.mul_mem_mul hxa hxb
    exact hP.isZIdeal.isRadical
      ⟨2, (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hab)) hx2⟩
  rcases hP.mul_le (Ideal.zClosure_isZIdeal _) (Ideal.zClosure_isZIdeal _) hmul with ha | hb
  · exact Or.inl (ha (Ideal.le_zClosure _ (Ideal.subset_span (Set.mem_singleton a))))
  · exact Or.inr (hb (Ideal.le_zClosure _ (Ideal.subset_span (Set.mem_singleton b))))

end ZPrimeBZI1

section ZPrimeCont1

variable {S : Type*} [CommSemiring S]

private theorem exists_minimal_isZPrime_of_iff [Nontrivial S]
    (hiff : ∀ P : Ideal S, P.IsZPrime ↔ P.IsPrime ∧ P.IsZIdeal) :
    ∃ P : Ideal S, Minimal Ideal.IsZPrime P := by
  obtain ⟨M, hM, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal S) bot_ne_top
  have hMz : M.IsZPrime := (hiff M).mpr ⟨hM.isPrime, hM.isZIdeal⟩
  let ℱ : Set (Ideal S)ᵒᵈ := {P : Ideal S | P.IsZPrime}
  have hchain : ∀ C ⊆ ℱ, IsChain (· ≤ ·) C → ∀ P ∈ C, ∃ ub ∈ ℱ, ∀ Q ∈ C, Q ≤ ub := by
    intro C hCF hC P₀ hP₀
    have hC' : IsChain (· ≤ ·) (OrderDual.ofDual ⁻¹' C) := hC.symm
    let L : Ideal S := sInf (OrderDual.ofDual ⁻¹' C)
    refine ⟨OrderDual.toDual L, ?_, fun Q hQC ↦ (sInf_le hQC : L ≤ OrderDual.ofDual Q)⟩
    change L.IsZPrime
    refine (hiff L).mpr ⟨⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩,
      Ideal.IsZIdeal.sInf fun Q hQC ↦ (hCF hQC).isZIdeal⟩
    · have hP₀_ne : OrderDual.ofDual P₀ ≠ ⊤ := (hCF hP₀).ne_top
      exact hP₀_ne (top_unique (htop ▸ sInf_le hP₀))
    · by_contra! hnot
      rw [Ideal.mem_sInf, Ideal.mem_sInf] at hnot
      push Not at hnot
      obtain ⟨⟨P₁, hP₁C, haP₁⟩, ⟨P₂, hP₂C, hbP₂⟩⟩ := hnot
      have hP₁_prime : P₁.IsPrime := ((hiff P₁).mp (hCF hP₁C)).1
      have hP₂_prime : P₂.IsPrime := ((hiff P₂).mp (hCF hP₂C)).1
      rcases hC'.total hP₁C hP₂C with h12 | h21
      · have hab₁ : a * b ∈ P₁ := sInf_le hP₁C hab
        exact (hP₁_prime.mem_or_mem hab₁).elim haP₁ (fun hb₁ ↦ hbP₂ (h12 hb₁))
      · have hab₂ : a * b ∈ P₂ := sInf_le hP₂C hab
        exact (hP₂_prime.mem_or_mem hab₂).elim (fun ha₂ ↦ haP₁ (h21 ha₂)) hbP₂
  obtain ⟨P, -, hPmin⟩ := zorn_le_nonempty₀ ℱ hchain (OrderDual.toDual M) hMz
  exact ⟨OrderDual.ofDual P, hPmin⟩

/-- Every nontrivial commutative semiring contains a minimal $z$-prime ideal. -/
theorem exists_minimal_isZPrime [Nontrivial S] :
    ∃ P : Ideal S, Minimal Ideal.IsZPrime P :=
  exists_minimal_isZPrime_of_iff fun _ ↦ isZPrime_iff_isPrime_and_isZIdeal

end ZPrimeCont1

section ZPrimeBZI2

/-- Every nontrivial bzi-semiring contains a minimal $z$-prime ideal. -/
theorem exists_minimal_isZPrime_of_isBZISemiring
    (S : Type*) [CommSemiring S] [Nontrivial S] [Ring.IsBZISemiring S] :
    ∃ P : Ideal S, Minimal Ideal.IsZPrime P :=
  exists_minimal_isZPrime_of_iff fun _ ↦ isZPrime_iff_of_isBZISemiring S

end ZPrimeBZI2

section ZPrimeCont2

variable {S : Type*} [CommSemiring S]

private theorem fin_prod_mem_of_mul_closed {A : Set S} (hmul : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A) :
    ∀ {m : ℕ}, 0 < m → ∀ (f : Fin m → S), (∀ j, f j ∈ A) → (∏ j : Fin m, f j) ∈ A
  | 0, hm, _, _ => absurd hm (lt_irrefl 0)
  | 1, _, f, hf => by simpa using hf 0
  | k + 2, _, f, hf => by
    rw [Fin.prod_univ_castSucc]
    exact hmul _ (fin_prod_mem_of_mul_closed hmul (Nat.succ_pos k) (fun j ↦ f j.castSucc)
      fun j ↦ hf j.castSucc) _ (hf (Fin.last (k + 1)))

private theorem isPrime_prod_mem_exists {P : Ideal S} (hP : P.IsPrime) :
    ∀ {m : ℕ} (f : Fin m → S), (∏ j : Fin m, f j) ∈ P → ∃ j : Fin m, f j ∈ P
  | 0, _, hprod => by
    rw [Fin.prod_univ_zero] at hprod
    exact absurd (P.eq_top_of_isUnit_mem hprod isUnit_one) hP.ne_top
  | m + 1, f, hprod => by
    rw [Fin.prod_univ_castSucc] at hprod
    rcases hP.mem_or_mem hprod with hinit | hlast
    · obtain ⟨j, hj⟩ := isPrime_prod_mem_exists hP (fun j ↦ f j.castSucc) hinit
      exact ⟨j.castSucc, hj⟩
    · exact ⟨Fin.last m, hlast⟩

private theorem prime_avoidance_aux {A : Set S} (hA : A.Nonempty)
    (hadd : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A) (hmul : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A) :
    ∀ (n : ℕ) (p : Fin n → Ideal S),
      (∀ j, (p j).IsSubtractive) →
      (∀ j : Fin n, 2 ≤ j.val → (p j).IsPrime) →
      (∀ j, ¬ A ⊆ p j) →
      ∃ x ∈ A, ∀ j, x ∉ p j
  | 0, _, _, _, _ =>
    let ⟨x, hx⟩ := hA
    ⟨x, hx, fun j ↦ j.elim0⟩
  | 1, p, _, _, hnot => by
    obtain ⟨x, hxA, hxp⟩ := Set.not_subset.mp (hnot 0)
    refine ⟨x, hxA, fun j ↦ ?_⟩
    fin_cases j
    exact hxp
  | 2, p, hsub, _, hnot => by
    obtain ⟨x₀, hx₀A, hx₀0⟩ := Set.not_subset.mp (hnot 0)
    obtain ⟨x₁, hx₁A, hx₁1⟩ := Set.not_subset.mp (hnot 1)
    by_cases hx₀1 : x₀ ∈ p 1
    · by_cases hx₁0 : x₁ ∈ p 0
      · refine ⟨x₀ + x₁, hadd x₀ hx₀A x₁ hx₁A, fun j ↦ ?_⟩
        fin_cases j
        · intro hsum
          have := hsub 0
          exact hx₀0 (Ideal.mem_of_add_mem_right hsum hx₁0)
        · intro hsum
          have := hsub 1
          exact hx₁1 (Ideal.mem_of_add_mem_left hsum hx₀1)
      · refine ⟨x₁, hx₁A, fun j ↦ ?_⟩
        fin_cases j
        · exact hx₁0
        · exact hx₁1
    · refine ⟨x₀, hx₀A, fun j ↦ ?_⟩
      fin_cases j
      · exact hx₀0
      · exact hx₀1
  | k + 3, p, hsub, hp, hnot => by
    let m : ℕ := k + 2
    have hm_pos : 0 < m := Nat.succ_pos (k + 1)
    have hlast_prime : (p (Fin.last m)).IsPrime := hp (Fin.last m) (by simp [m])
    obtain ⟨y, hyA, hy⟩ := prime_avoidance_aux hA hadd hmul m (fun j ↦ p j.castSucc)
      (fun j ↦ hsub j.castSucc) (fun j hj ↦ hp j.castSucc (by simpa using hj))
      (fun j ↦ hnot j.castSucc)
    by_cases hy_last : y ∈ p (Fin.last m)
    · have hex : ∀ j : Fin m, ∃ x ∈ A, ∀ i : Fin m, x ∉ p (j.castSucc.succAbove i) := by
        intro j
        refine prime_avoidance_aux hA hadd hmul m (fun i ↦ p (j.castSucc.succAbove i))
          (fun i ↦ hsub (j.castSucc.succAbove i)) (fun i hi ↦ hp _ ?_)
          (fun i ↦ hnot (j.castSucc.succAbove i))
        have hle : i.val ≤ (j.castSucc.succAbove i).val := by
          rw [Fin.succAbove]
          split_ifs <;> simp
        exact le_trans hi hle
      choose x hxA hx using hex
      have hx_ne : ∀ (j : Fin m) (q : Fin (m + 1)), q ≠ j.castSucc → x j ∉ p q := by
        intro j q hqj
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hqj
        exact hx j i
      by_cases hhit : ∃ j : Fin m, x j ∉ p j.castSucc
      · obtain ⟨j, hj⟩ := hhit
        refine ⟨x j, hxA j, fun q ↦ ?_⟩
        rcases eq_or_ne q j.castSucc with rfl | hne
        · exact hj
        · exact hx_ne j q hne
      · push Not at hhit
        let w : S := ∏ j : Fin m, x j
        have hwA : w ∈ A := fin_prod_mem_of_mul_closed hmul hm_pos x hxA
        have hw_init : ∀ i : Fin m, w ∈ p i.castSucc := by
          intro i
          dsimp only [w]
          rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)]
          exact (p i.castSucc).mul_mem_right _ (hhit i)
        have hw_last : w ∉ p (Fin.last m) := by
          intro hwP
          obtain ⟨j, hjP⟩ := isPrime_prod_mem_exists hlast_prime x hwP
          exact hx_ne j (Fin.last m) (Fin.castSucc_lt_last j).ne.symm hjP
        refine ⟨y + w, hadd y hyA w hwA, fun q ↦ ?_⟩
        rcases Fin.eq_castSucc_or_eq_last q with ⟨i, rfl⟩ | rfl
        · intro hsum
          have := hsub i.castSucc
          exact hy i (Ideal.mem_of_add_mem_right hsum (hw_init i))
        · intro hsum
          have := hsub (Fin.last m)
          exact hw_last (Ideal.mem_of_add_mem_left hsum hy_last)
    · refine ⟨y, hyA, fun q ↦ ?_⟩
      rcases Fin.eq_castSucc_or_eq_last q with ⟨i, rfl⟩ | rfl
      · exact hy i
      · exact hy_last

/-- **Prime Avoidance Lemma for subtractive ideals**: if $A$ is a nonempty subset of a
commutative semiring $S$ closed under addition and multiplication, and $p_0, \dots, p_{n-1}$ are
subtractive ideals of $S$ such that $p_j$ is $z$-prime for all $2 \le j$ and
$A \nsubseteq p_j$ for all $j$, then there exists $x \in A$ with $x \notin p_j$ for every $j$. -/
theorem zPrime_avoidance_of_isSubtractive
    {A : Set S} (hA : A.Nonempty)
    (hadd : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A)
    (hmul : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A)
    (n : ℕ) (p : Fin n → Ideal S)
    (hsub : ∀ j, (p j).IsSubtractive)
    (hp : ∀ j : Fin n, 2 ≤ j.val → (p j).IsZPrime)
    (hnot : ∀ j, ¬ A ⊆ p j) :
    ∃ x ∈ A, ∀ j, x ∉ p j :=
  prime_avoidance_aux hA hadd hmul n p hsub
    (fun j hj ↦ (isZPrime_iff_isPrime_and_isZIdeal.mp (hp j hj)).1) hnot

end ZPrimeCont2

/-- **Prime Avoidance Lemma in commutative rings**: over a commutative ring $R$, subtractivity
holds automatically for every ideal, so if $A \subseteq R$ is nonempty and closed under addition and
multiplication, and $p_0, \dots, p_{n-1}$ are ideals of $R$ with $p_j$ $z$-prime for $2 \le j$ and
$A \nsubseteq p_j$ for all $j$, then there exists $x \in A$ avoiding every $p_j$. -/
theorem zPrime_avoidance_of_commRing {R : Type*} [CommRing R]
    {A : Set R} (hA : A.Nonempty)
    (hadd : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A)
    (hmul : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A)
    (n : ℕ) (p : Fin n → Ideal R)
    (hp : ∀ j : Fin n, 2 ≤ j.val → (p j).IsZPrime)
    (hnot : ∀ j, ¬ A ⊆ p j) :
    ∃ x ∈ A, ∀ j, x ∉ p j :=
  zPrime_avoidance_of_isSubtractive hA hadd hmul n p
    (fun j ↦ Ideal.instIsSubtractiveOfRing (p j)) hp hnot

private structure FourElem : Type where
  fst : Bool
  snd : Bool
  deriving DecidableEq

private def FourElem.zero : FourElem := ⟨false, false⟩
private def FourElem.one : FourElem := ⟨true, false⟩
private def FourElem.eps : FourElem := ⟨false, true⟩
private def FourElem.top : FourElem := ⟨true, true⟩

private instance : Fintype FourElem where
  elems := ⟨[FourElem.zero, FourElem.one, FourElem.eps, FourElem.top], by decide⟩
  complete := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> decide

private def FourElem.add (x y : FourElem) : FourElem :=
  ⟨x.fst || y.fst, x.snd || y.snd⟩

private def FourElem.mul : FourElem → FourElem → FourElem
  | ⟨false, false⟩, _ => FourElem.zero
  | _, ⟨false, false⟩ => FourElem.zero
  | ⟨true, false⟩, x => x
  | x, ⟨true, false⟩ => x
  | ⟨false, true⟩, _ => FourElem.eps
  | _, ⟨false, true⟩ => FourElem.eps
  | ⟨true, true⟩, ⟨true, true⟩ => FourElem.top

private instance : Zero FourElem := ⟨FourElem.zero⟩
private instance : One FourElem := ⟨FourElem.one⟩
private instance : Add FourElem := ⟨FourElem.add⟩
private instance : Mul FourElem := ⟨FourElem.mul⟩

private instance : CommSemiring FourElem where
  add := FourElem.add
  add_assoc := by decide
  zero := FourElem.zero
  zero_add := by decide
  add_zero := by decide
  nsmul := nsmulRec
  add_comm := by decide
  mul := FourElem.mul
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_assoc := by decide
  one := FourElem.one
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide

private def fourMaxIdeal : Ideal FourElem where
  carrier := {x : FourElem | x ≠ FourElem.one}
  zero_mem' := by decide
  add_mem' := by decide
  smul_mem' := by decide

private theorem fourElem_add_ne_zero :
    ∀ a b : FourElem, a ≠ FourElem.zero → b ≠ FourElem.zero → a + b ≠ FourElem.zero := by
  decide

private theorem fourElem_add_eq_one :
    ∀ a b : FourElem, a ≠ FourElem.zero → b ≠ FourElem.zero →
      a + b = FourElem.one → a = FourElem.one ∧ b = FourElem.one := by
  decide

private theorem fourElem_mul_ne_zero :
    ∀ a b : FourElem, a ≠ FourElem.zero → b ≠ FourElem.zero → a * b ≠ FourElem.zero := by
  decide

private theorem fourElem_mul_eq_one :
    ∀ a b : FourElem, a * b = FourElem.one → a = FourElem.one ∧ b = FourElem.one := by
  decide

private theorem fourElem_zero_mul : ∀ a : FourElem, FourElem.zero * a = FourElem.zero := by
  decide

private theorem fourElem_one_mul : ∀ a : FourElem, FourElem.one * a = a := by
  decide

/-- Without the subtractivity hypothesis, Prime Avoidance fails for $z$-ideals in commutative
semirings already for $n = 2$ and $z$-maximal (hence $z$-prime) ideals. -/
theorem exists_counterexample_zPrime_avoidance_without_isSubtractive :
    ∃ (S : Type) (_ : CommSemiring S) (A : Set S)
      (_ : A.Nonempty) (_ : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A) (_ : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A)
      (p : Fin 2 → Ideal S),
      (∀ j, (p j).IsZIdeal) ∧ (∀ j, (p j).IsZPrime) ∧ (∀ j, ¬ A ⊆ p j) ∧
      ¬ (∃ x ∈ A, ∀ j, x ∉ p j) := by
  let S := FourElem × FourElem
  let p₀ : Ideal S := fourMaxIdeal.comap (RingHom.fst FourElem FourElem)
  let p₁ : Ideal S := fourMaxIdeal.comap (RingHom.snd FourElem FourElem)
  have hp₀_max : p₀.IsMaximal := by
    refine Ideal.isMaximal_iff.mpr ⟨?_, fun J x hpJ hxp hxJ ↦ ?_⟩
    · rw [Ideal.mem_comap, map_one]
      exact not_not.mpr rfl
    · have hx1 : x.1 = FourElem.one := not_not.mp hxp
      have h01 : (FourElem.zero, FourElem.one) ∈ J :=
        hpJ (by decide : FourElem.zero ≠ FourElem.one)
      have h10 : (FourElem.one, FourElem.zero) ∈ J := by
        have hmul := J.mul_mem_left (FourElem.one, FourElem.zero) hxJ
        have heq : (FourElem.one, FourElem.zero) * x = (FourElem.one, FourElem.zero) := by
          ext
          · exact (fourElem_one_mul x.1).trans hx1
          · exact fourElem_zero_mul x.2
        exact heq ▸ hmul
      have h11 : (FourElem.one, FourElem.zero) + (FourElem.zero, FourElem.one) = (1 : S) := rfl
      rw [← h11]
      exact J.add_mem h10 h01
  have hp₁_max : p₁.IsMaximal := by
    refine Ideal.isMaximal_iff.mpr ⟨?_, fun J x hpJ hxp hxJ ↦ ?_⟩
    · rw [Ideal.mem_comap, map_one]
      exact not_not.mpr rfl
    · have hx2 : x.2 = FourElem.one := not_not.mp hxp
      have h10 : (FourElem.one, FourElem.zero) ∈ J :=
        hpJ (by decide : FourElem.zero ≠ FourElem.one)
      have h01 : (FourElem.zero, FourElem.one) ∈ J := by
        have hmul := J.mul_mem_left (FourElem.zero, FourElem.one) hxJ
        have heq : (FourElem.zero, FourElem.one) * x = (FourElem.zero, FourElem.one) := by
          ext
          · exact fourElem_zero_mul x.1
          · exact (fourElem_one_mul x.2).trans hx2
        exact heq ▸ hmul
      have h11 : (FourElem.one, FourElem.zero) + (FourElem.zero, FourElem.one) = (1 : S) := rfl
      rw [← h11]
      exact J.add_mem h10 h01
  let A : Set S := {x : S | x.1 ≠ FourElem.zero ∧ x.2 ≠ FourElem.zero ∧
    x ≠ (FourElem.one, FourElem.one)}
  have h1eps : (FourElem.one, FourElem.eps) ∈ A :=
    ⟨by decide, by decide, fun h ↦ absurd (congrArg Prod.snd h) (by decide)⟩
  have heps1 : (FourElem.eps, FourElem.one) ∈ A :=
    ⟨by decide, by decide, fun h ↦ absurd (congrArg Prod.fst h) (by decide)⟩
  have hA : A.Nonempty := ⟨(FourElem.one, FourElem.eps), h1eps⟩
  have hadd : ∀ x ∈ A, ∀ y ∈ A, x + y ∈ A := by
    rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂, hx11⟩ ⟨y₁, y₂⟩ ⟨hy₁, hy₂, _⟩
    refine ⟨fourElem_add_ne_zero x₁ y₁ hx₁ hy₁, fourElem_add_ne_zero x₂ y₂ hx₂ hy₂, ?_⟩
    intro hsum
    obtain ⟨hx1', _⟩ := fourElem_add_eq_one x₁ y₁ hx₁ hy₁ (congrArg Prod.fst hsum)
    obtain ⟨hx2', _⟩ := fourElem_add_eq_one x₂ y₂ hx₂ hy₂ (congrArg Prod.snd hsum)
    exact hx11 (Prod.ext hx1' hx2')
  have hmul : ∀ x ∈ A, ∀ y ∈ A, x * y ∈ A := by
    rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂, hx11⟩ ⟨y₁, y₂⟩ ⟨hy₁, hy₂, _⟩
    refine ⟨fourElem_mul_ne_zero x₁ y₁ hx₁ hy₁, fourElem_mul_ne_zero x₂ y₂ hx₂ hy₂, ?_⟩
    intro hprod
    obtain ⟨hx1', _⟩ := fourElem_mul_eq_one x₁ y₁ (congrArg Prod.fst hprod)
    obtain ⟨hx2', _⟩ := fourElem_mul_eq_one x₂ y₂ (congrArg Prod.snd hprod)
    exact hx11 (Prod.ext hx1' hx2')
  let p : Fin 2 → Ideal S := ![p₀, p₁]
  refine ⟨S, inferInstance, A, hA, hadd, hmul, p, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · fin_cases j
    · exact hp₀_max.isZIdeal
    · exact hp₁_max.isZIdeal
  · fin_cases j
    · exact isZPrime_iff_isPrime_and_isZIdeal.mpr ⟨hp₀_max.isPrime, hp₀_max.isZIdeal⟩
    · exact isZPrime_iff_isPrime_and_isZIdeal.mpr ⟨hp₁_max.isPrime, hp₁_max.isZIdeal⟩
  · fin_cases j
    · intro hsub
      exact (hsub h1eps) rfl
    · intro hsub
      exact (hsub heps1) rfl
  · rintro ⟨⟨x₁, x₂⟩, hxA, hx⟩
    exact hxA.2.2 (Prod.ext (not_not.mp (hx 0)) (not_not.mp (hx 1)))

/-! ### 3. $z$-Semiprime Ideals and $z$-Radicals -/

section ZSemiprimeAndZRadical

variable {S : Type*} [CommSemiring S]

/-- In any commutative semiring, an ideal is $z$-semiprime if and only if it is both a $z$-ideal
and a semiprime ideal. -/
theorem isZSemiprime_iff_isSemiprime_and_isZIdeal {Q : Ideal S} :
    Q.IsZSemiprime ↔ Q.IsZIdeal ∧ IsSemiprime Q := by
  refine ⟨fun hQ ↦ ⟨hQ.isZIdeal, isSemiprime_iff.mpr ⟨hQ.ne_top, fun A hA ↦ ?_⟩⟩,
    fun ⟨hZ, hSemi⟩ ↦ Ideal.isZSemiprime_iff.mpr ⟨hZ, hSemi.1, fun A _ hA ↦ hSemi.2 hA⟩⟩
  have hsq : A.zClosure ^ 2 ≤ Q := by
    rw [pow_two]
    calc A.zClosure * A.zClosure
        ≤ (A * A).zClosure := Ideal.zClosure_mul_zClosure_le A A
      _ = (A ^ 2).zClosure := by rw [pow_two]
      _ ≤ Q.zClosure := Ideal.zClosure_mono hA
      _ = Q := hQ.isZIdeal.zClosure_eq
  exact (Ideal.le_zClosure A).trans (hQ.le_of_sq_le (Ideal.zClosure_isZIdeal A) hsq)

end ZSemiprimeAndZRadical

section ZSemiprimeBZI1

/-- In a bzi-semiring, an ideal is $z$-semiprime if and only if it is both a $z$-ideal and a
semiprime ideal. -/
theorem isZSemiprime_iff_of_isBZISemiring (S : Type*) [CommSemiring S] [Ring.IsBZISemiring S]
    {Q : Ideal S} :
    Q.IsZSemiprime ↔ Q.IsZIdeal ∧ IsSemiprime Q := by
  refine ⟨fun hQ ↦ ⟨hQ.isZIdeal, isSemiprime_iff.mpr ⟨hQ.ne_top, fun A hA ↦ ?_⟩⟩,
    fun ⟨hZ, hSemi⟩ ↦ Ideal.isZSemiprime_iff.mpr ⟨hZ, hSemi.1, fun A _ hA ↦ hSemi.2 hA⟩⟩
  have hsq : A.zClosure ^ 2 ≤ Q := by
    rw [pow_two, Ring.IsBZISemiring.mul_eq_inf_of_isZIdeal
      (Ideal.zClosure_isZIdeal A) (Ideal.zClosure_isZIdeal A), ← Ideal.zClosure_inf, inf_idem]
    exact (Ideal.zClosure_le_iff hQ.isZIdeal).mpr fun x hx ↦
      hQ.isZIdeal.isRadical ⟨2, hA (Ideal.pow_mem_pow hx 2)⟩
  exact (Ideal.le_zClosure A).trans (hQ.le_of_sq_le (Ideal.zClosure_isZIdeal A) hsq)

end ZSemiprimeBZI1

section ZSemiprimeCont1

variable {S : Type*} [CommSemiring S]

/-- Taking the $z$-radical is monotone with respect to ideal inclusion. -/
theorem zRadical_mono {A B : Ideal S} (h : A ≤ B) : A.zRadical ≤ B.zRadical :=
  fun _ hx ↦ Ideal.mem_zRadical_iff.mpr fun _ hP hBP ↦
    Ideal.mem_zRadical_iff.mp hx hP (h.trans hBP)

/-- For any ideal $A$ of a commutative semiring, its $z$-radical $\sqrt[z]{A}$ is a $z$-ideal
containing $A$. -/
theorem zRadical_isZIdeal_and_le (A : Ideal S) :
    A.zRadical.IsZIdeal ∧ A ≤ A.zRadical := by
  refine ⟨Ideal.IsZIdeal.sInf fun _ hP ↦ hP.1.isZIdeal, fun _ hx ↦ ?_⟩
  exact Ideal.mem_zRadical_iff.mpr fun _ _ hAP ↦ hAP hx

/-- The $z$-radical operator is idempotent: $\sqrt[z]{\sqrt[z]{A}} = \sqrt[z]{A}$. -/
theorem zRadical_idem (A : Ideal S) : A.zRadical.zRadical = A.zRadical := by
  refine le_antisymm (fun x hx ↦ Ideal.mem_zRadical_iff.mpr fun P hP hAP ↦ ?_)
    (zRadical_isZIdeal_and_le A.zRadical).2
  have hrad_le : A.zRadical ≤ P := fun y hy ↦ Ideal.mem_zRadical_iff.mp hy hP hAP
  exact Ideal.mem_zRadical_iff.mp hx hP hrad_le

/-- For any two ideals $A$ and $B$, $\sqrt[z]{A} \cap \sqrt[z]{B} \le \sqrt[z]{A \cap B}$. -/
theorem zRadical_inf_le_zRadical_inf (A B : Ideal S) :
    A.zRadical ⊓ B.zRadical ≤ (A ⊓ B).zRadical := by
  intro x ⟨hxA, hxB⟩
  refine Ideal.mem_zRadical_iff.mpr fun P hP hABP ↦ ?_
  have hP_prime : P.IsPrime := (isZPrime_iff_isPrime_and_isZIdeal.mp hP).1
  rcases hP_prime.inf_le.mp hABP with hAP | hBP
  · exact Ideal.mem_zRadical_iff.mp hxA hP hAP
  · exact Ideal.mem_zRadical_iff.mp hxB hP hBP

/-- For any two ideals $A$ and $B$, $\sqrt[z]{A \cap B} \le \sqrt[z]{A B}$. -/
theorem zRadical_inf_le_zRadical_mul (A B : Ideal S) :
    (A ⊓ B).zRadical ≤ (A * B).zRadical := by
  intro x hx
  refine Ideal.mem_zRadical_iff.mpr fun P hP hABP ↦ ?_
  have hP_prime : P.IsPrime := (isZPrime_iff_isPrime_and_isZIdeal.mp hP).1
  rcases hP_prime.mul_le.mp hABP with hAP | hBP
  · exact Ideal.mem_zRadical_iff.mp hx hP (inf_le_left.trans hAP)
  · exact Ideal.mem_zRadical_iff.mp hx hP (inf_le_right.trans hBP)

/-- For any two ideals $A$ and $B$ of a commutative semiring,
$\sqrt[z]{A B} = \sqrt[z]{A \cap B} = \sqrt[z]{A} \cap \sqrt[z]{B}$. -/
theorem zRadical_mul_eq_zRadical_inf (A B : Ideal S) :
    (A * B).zRadical = (A ⊓ B).zRadical ∧ (A ⊓ B).zRadical = A.zRadical ⊓ B.zRadical := by
  have h1 : (A * B).zRadical ≤ (A ⊓ B).zRadical := zRadical_mono Ideal.mul_le_inf
  have h2 : (A ⊓ B).zRadical ≤ A.zRadical ⊓ B.zRadical :=
    le_inf (zRadical_mono inf_le_left) (zRadical_mono inf_le_right)
  have h3 : A.zRadical ⊓ B.zRadical ≤ (A ⊓ B).zRadical := zRadical_inf_le_zRadical_inf A B
  have h4 : (A ⊓ B).zRadical ≤ (A * B).zRadical := zRadical_inf_le_zRadical_mul A B
  exact ⟨le_antisymm h1 h4, le_antisymm h2 h3⟩

/-- A $z$-ideal $P$ of a commutative semiring $S$ is $z$-prime if and only if its complement
$S \setminus P$ is multiplicatively closed (contains $1$ and is closed under multiplication). -/
theorem isZPrime_iff_compl_mulClosed {P : Ideal S} (hP : P.IsZIdeal) :
    P.IsZPrime ↔ (1 : S) ∉ P ∧ ∀ x y : S, x ∉ P → y ∉ P → x * y ∉ P := by
  rw [isZPrime_iff_isPrime_and_isZIdeal]
  refine ⟨fun ⟨hPrime, _⟩ ↦ ⟨P.ne_top_iff_one.mp hPrime.ne_top,
      fun x y hx hy hxy ↦ (hPrime.mem_or_mem hxy).elim hx hy⟩,
    fun ⟨h1, hmul⟩ ↦ ⟨⟨P.ne_top_iff_one.mpr h1, fun {x y} hxy ↦ ?_⟩, hP⟩⟩
  by_contra! hnot
  exact hmul x y hnot.1 hnot.2 hxy

/-- If $T$ is a multiplicative submonoid of $S$ and $P$ is a $z$-ideal maximal with respect to
being disjoint from $T$, then $P$ is $z$-prime. -/
theorem isZPrime_of_maximal_disjoint_zIdeal {T : Submonoid S} {P : Ideal S}
    (hmax : Maximal (fun J : Ideal S ↦ J.IsZIdeal ∧ Disjoint (J : Set S) T) P) :
    P.IsZPrime := by
  have hPz : P.IsZIdeal := hmax.prop.1
  have hPdisj : Disjoint (P : Set S) T := hmax.prop.2
  have hPne : P ≠ ⊤ := fun htop ↦
    Set.disjoint_left.mp hPdisj (htop ▸ Submodule.mem_top : (1 : S) ∈ P) T.one_mem
  refine isZPrime_iff_isPrime_and_isZIdeal.mpr ⟨⟨hPne, fun {a b} hab ↦ ?_⟩, hPz⟩
  by_contra! hnot
  rcases hnot with ⟨haP, hbP⟩
  have hit : ∀ x : S, x ∉ P → ∃ m : S, m ∈ (P ⊔ Ideal.span {x}).zClosure ∧ m ∈ T := by
    intro x hxP
    by_contra hdisj_x
    have hdisj' : Disjoint ((P ⊔ Ideal.span {x}).zClosure : Set S) T :=
      Set.disjoint_left.mpr fun m hmZ hmT ↦ hdisj_x ⟨m, hmZ, hmT⟩
    have hle : P ≤ (P ⊔ Ideal.span {x}).zClosure :=
      le_sup_left.trans (Ideal.le_zClosure _)
    have hge : (P ⊔ Ideal.span {x}).zClosure ≤ P :=
      hmax.2 ⟨Ideal.zClosure_isZIdeal _, hdisj'⟩ hle
    exact hxP (hge (Ideal.le_zClosure _ (Ideal.mem_sup_right (Ideal.subset_span rfl))))
  obtain ⟨m₁, hm₁Z, hm₁T⟩ := hit a haP
  obtain ⟨m₂, hm₂Z, hm₂T⟩ := hit b hbP
  have hprod_le : (P ⊔ Ideal.span {a}) * (P ⊔ Ideal.span {b}) ≤ P := by
    rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    refine sup_le (sup_le Ideal.mul_le_right Ideal.mul_le_left)
      (sup_le Ideal.mul_le_right ?_)
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_le]
    exact Set.singleton_subset_iff.mpr hab
  have hm_P : m₁ * m₂ ∈ P := by
    have hcl := Ideal.zClosure_mul_zClosure_le (P ⊔ Ideal.span {a}) (P ⊔ Ideal.span {b})
      (Ideal.mul_mem_mul hm₁Z hm₂Z)
    exact ((Ideal.zClosure_le_iff hPz).mpr hprod_le) hcl
  exact Set.disjoint_left.mp hPdisj hm_P (T.mul_mem hm₁T hm₂T)

/-- For any $z$-ideal $A$ of a commutative semiring $S$ and $r \in S$, one has $r \in \sqrt[z]{A}$
if and only if every multiplicative submonoid $T \le S$ containing $r$ meets $A$. -/
theorem mem_zRadical_iff_forall_submonoid_not_disjoint {A : Ideal S} (hA : A.IsZIdeal) (r : S) :
    r ∈ A.zRadical ↔ ∀ T : Submonoid S, r ∈ T → ¬ Disjoint (T : Set S) A := by
  refine ⟨fun hr T hrT hdisj ↦ ?_, fun h ↦ Ideal.mem_zRadical_iff.mpr fun P hP hAP ↦ ?_⟩
  · obtain ⟨P, hAP, hPprime, hPz, hPdisj⟩ :=
      Ideal.exists_isPrime_isZIdeal_le_disjoint hA hdisj.symm
    have hrP : r ∈ P :=
      Ideal.mem_zRadical_iff.mp hr (isZPrime_iff_isPrime_and_isZIdeal.mpr ⟨hPprime, hPz⟩) hAP
    exact Set.disjoint_left.mp hPdisj hrP hrT
  · have hPprime : P.IsPrime := (isZPrime_iff_isPrime_and_isZIdeal.mp hP).1
    by_contra hrP
    let T : Submonoid S :=
      { carrier := {x : S | x ∉ P}
        one_mem' := P.ne_top_iff_one.mp hPprime.ne_top
        mul_mem' := fun hx hy hxy ↦ (hPprime.mem_or_mem hxy).elim hx hy }
    apply h T hrP
    rw [Set.disjoint_left]
    intro x hxT hxA
    exact hxT (hAP hxA)

/-- If $A$ is a $z$-semiprime ideal of a commutative semiring $S$ and $x \notin A$, then there
exists a multiplicative submonoid $T \le S$ with $x \in T$ and $T \cap A = \emptyset$. -/
theorem exists_submonoid_mem_disjoint_of_isZSemiprime {A : Ideal S} (hA : A.IsZSemiprime)
    {x : S} (hx : x ∉ A) :
    ∃ T : Submonoid S, x ∈ T ∧ Disjoint (T : Set S) A := by
  refine ⟨Submonoid.closure {x}, Submonoid.subset_closure rfl,
    Set.disjoint_left.mpr fun y hyT hyA ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.mp hyT
  cases n with
  | zero =>
    rw [pow_zero] at hyA
    exact hA.ne_top (A.eq_top_of_isUnit_mem hyA isUnit_one)
  | succ k =>
    exact hx (hA.isZIdeal.isRadical ⟨k + 1, hyA⟩)

private theorem isZSemiprime_tfae_of_iff {A : Ideal S} (hA : A.IsZIdeal) (hproper : A ≠ ⊤)
    (hiff : ∀ Q : Ideal S, Q.IsZSemiprime ↔ Q.IsZIdeal ∧ IsSemiprime Q) :
    List.TFAE
      [A.IsZSemiprime,
       ∃ Pset : Set (Ideal S), (∀ P ∈ Pset, P.IsZPrime) ∧ A = sInf Pset,
       A.IsZRadical] := by
  tfae_have 1 → 3 := by
    intro hsp
    rw [Ideal.isZRadical_iff]
    refine le_antisymm (fun x hxrad ↦ ?_) (zRadical_isZIdeal_and_le A).2
    by_contra hxA
    obtain ⟨T, hxT, hdisj⟩ := exists_submonoid_mem_disjoint_of_isZSemiprime hsp hxA
    exact (mem_zRadical_iff_forall_submonoid_not_disjoint hA x).mp hxrad T hxT hdisj
  tfae_have 3 → 2 := by
    intro hrad
    refine ⟨{P : Ideal S | P.IsZPrime ∧ A ≤ P}, fun _ hP ↦ hP.1, ?_⟩
    rw [Ideal.isZRadical_iff] at hrad
    exact hrad.symm
  tfae_have 2 → 1 := by
    rintro ⟨Pset, hPset, rfl⟩
    refine (hiff (sInf Pset)).mpr
      ⟨Ideal.IsZIdeal.sInf fun P hP ↦ (hPset P hP).isZIdeal,
        isSemiprime_iff.mpr ⟨hproper, fun B hB ↦ le_sInf fun P hP ↦ ?_⟩⟩
    exact ((hiff P).mp (hPset P hP).isZSemiprime).2.2 (hB.trans (sInf_le hP))
  tfae_finish

/-- Three-way characterization of proper $z$-semiprime ideals in any commutative semiring:
for a proper $z$-ideal $A$, the following are equivalent:
(1) $A$ is $z$-semiprime;
(2) $A$ is an intersection of $z$-prime ideals of $S$;
(3) $A$ is a $z$-radical ideal. -/
theorem isZSemiprime_tfae {A : Ideal S} (hA : A.IsZIdeal) (hproper : A ≠ ⊤) :
    List.TFAE
      [A.IsZSemiprime,
       ∃ Pset : Set (Ideal S), (∀ P ∈ Pset, P.IsZPrime) ∧ A = sInf Pset,
       A.IsZRadical] :=
  isZSemiprime_tfae_of_iff hA hproper fun _ ↦ isZSemiprime_iff_isSemiprime_and_isZIdeal

end ZSemiprimeCont1

section ZSemiprimeBZI2

/-- Three-way characterization of proper $z$-semiprime ideals in a bzi-semiring. -/
theorem isZSemiprime_tfae_of_isBZISemiring
    (S : Type*) [CommSemiring S] [Ring.IsBZISemiring S] {A : Ideal S}
    (hA : A.IsZIdeal) (hproper : A ≠ ⊤) :
    List.TFAE
      [A.IsZSemiprime,
       ∃ Pset : Set (Ideal S), (∀ P ∈ Pset, P.IsZPrime) ∧ A = sInf Pset,
       A.IsZRadical] :=
  isZSemiprime_tfae_of_iff hA hproper fun _ ↦ isZSemiprime_iff_of_isBZISemiring S

end ZSemiprimeBZI2

section ZSemiprimeCont2

variable {S : Type*} [CommSemiring S]

/-- A $z$-ideal $A$ of a commutative semiring is $z$-semiprime if and only if $A \neq \top$ and
$A$ is a $z$-radical ideal. -/
theorem isZSemiprime_iff_ne_top_and_isZRadical {A : Ideal S} (hA : A.IsZIdeal) :
    A.IsZSemiprime ↔ A ≠ ⊤ ∧ A.IsZRadical := by
  refine ⟨fun h ↦ ⟨h.ne_top, (isZSemiprime_tfae hA h.ne_top).out 1 3 |>.mp h⟩,
    fun ⟨hne, hrad⟩ ↦ (isZSemiprime_tfae hA hne).out 3 1 |>.mp hrad⟩

/-- For any proper ideal $A$ of a commutative semiring $S$, its $z$-radical $\sqrt[z]{A}$ is the
smallest $z$-semiprime ideal of $S$ containing $A$. -/
theorem zRadical_isLeast_isZSemiprime {A : Ideal S} (hproper : A ≠ ⊤) :
    A.zRadical.IsZSemiprime ∧ A ≤ A.zRadical ∧
      ∀ Q : Ideal S, Q.IsZSemiprime → A ≤ Q → A.zRadical ≤ Q := by
  obtain ⟨M, hM, hAM⟩ := Ideal.exists_le_maximal A hproper
  have hMz : M.IsZPrime := isZPrime_iff_isPrime_and_isZIdeal.mpr ⟨hM.isPrime, hM.isZIdeal⟩
  have hrad_ne : A.zRadical ≠ ⊤ := fun htop ↦
    hM.ne_top (top_unique (htop ▸ (sInf_le ⟨hMz, hAM⟩ : A.zRadical ≤ M)))
  obtain ⟨hrad_z, hA_le⟩ := zRadical_isZIdeal_and_le A
  have hrad_sp : A.zRadical.IsZSemiprime :=
    (isZSemiprime_iff_ne_top_and_isZRadical hrad_z).mpr
      ⟨hrad_ne, Ideal.isZRadical_iff.mpr (zRadical_idem A)⟩
  refine ⟨hrad_sp, hA_le, fun Q hQ hAQ ↦ ?_⟩
  have hQrad : Q.IsZRadical :=
    (isZSemiprime_iff_ne_top_and_isZRadical hQ.isZIdeal).mp hQ |>.2
  rw [Ideal.isZRadical_iff] at hQrad
  exact (zRadical_mono hAQ).trans_eq hQrad

/-- In any commutative semiring $S$, the unit ideal $\top$ is a $z$-ideal and a $z$-radical ideal,
yet is not $z$-semiprime (since $z$-semiprime ideals are proper by definition). -/
theorem exists_isZIdeal_isZRadical_not_isZSemiprime :
    ∃ A : Ideal S, A.IsZIdeal ∧ A.IsZRadical ∧ ¬ A.IsZSemiprime :=
  ⟨⊤, Ideal.IsZIdeal.top, Ideal.isZRadical_iff.mpr Ideal.zRadical_top,
    fun h ↦ h.ne_top rfl⟩

end ZSemiprimeCont2

end Papers.arxiv_2410_09052
