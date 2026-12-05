module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Behzadipour, Henk Koppelaar, Peyman
   Nasehpour, "Algebraic properties of Indigenous semirings", arXiv:2412.02118,
   https://arxiv.org/abs/2412.02118, DOI: https://doi.org/10.1142/S2811007225500051. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.Algebra.Semiring.BourneQuotient
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.ContinuousMap.T0Sierpinski
public import Papers.arxiv_2412_02118.AdjoinZero
public import Papers.arxiv_2412_02118.EntireSemirings

/-!
# Algebraic Properties of Indigenous Semirings $S_k$

Formalization of all twelve structural properties of $S_k = I_k \cup \{0\}$ from Section 3 of
Behzadipour, Koppelaar, and Nasehpour, *Algebraic properties of Indigenous semirings*
(`arXiv:2412.02118`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_02118.indigenousSemiring_isInformationAlgebra` and
  `Papers.arxiv_2412_02118.indigenousSemiring_not_isDomain`: $S_k$ is a totally ordered
  information algebra that is not a semidomain.
* `Papers.arxiv_2412_02118.localizationEquivBoolSemifield`: localizing $S_k$ at a submonoid
  avoiding $0$ and containing an element other than $1$ yields a semiring isomorphic to
  `BoolSemifield`.
* `Papers.arxiv_2412_02118.IndigenousSemiring.maxIdeal`,
  `Papers.arxiv_2412_02118.IndigenousSemiring.instIsLocalRing`, and
  `Papers.arxiv_2412_02118.IndigenousSemiring.smallestNonzeroIdeal`: $S_k$ is local with
  maximal ideal $S_k \setminus \{1\}$ and smallest nonzero ideal $\mathfrak{s}_k = \{0, m\}$.
* `Papers.arxiv_2412_02118.IsAustere`, `Papers.arxiv_2412_02118.indigenousSemiring_isAustere`,
  `Papers.arxiv_2412_02118.indigenousSemiring_isPrime_iff`,
  `Papers.arxiv_2412_02118.indigenousSemiring_exists_nonzero_principal_prime_iff`,
  `Papers.arxiv_2412_02118.indigenousSemiring_zariskiTopology_homeomorph_sierpinski`, and
  `Papers.arxiv_2412_02118.indigenousSemiring_isRadical_iff`: subtractive, prime, principal
  prime, Zariski-topological, and radical ideal classifications for $S_k$.
* `Papers.arxiv_2412_02118.mul_smallestNonzeroIdeal_eq`,
  `Papers.arxiv_2412_02118.prod_nonzero_proper_ideals_eq_smallest`,
  `Papers.arxiv_2412_02118.prod_nonzeroProperIdeals_eq_singleton`, and
  `Papers.arxiv_2412_02118.nonzeroIdealSubmonoid_pow_ne_singleton`: ideal absorption,
  nilpotency of nonzero proper ideals, and counterexample to unguarded monoid nilpotency.

## Source correspondence

Section 3:
* `\label{IndigenoustotallyorderedIA}`: `indigenousSemiring_isInformationAlgebra`,
  `indigenousSemiring_not_isCancelMulZero`, `indigenousSemiring_not_isDomain`.
* `\label{LocalizationIndigenous}`, `\label{Indigenouslocal}`: `localizationEquivBoolSemifield`,
  `localization_indigenousSemiring_equiv_boolSemifield`, `IndigenousSemiring.maxIdeal`,
  `IndigenousSemiring.instIsLocalRing`, `indigenousSemiring_maximalIdeal_eq`,
  `indigenousSemiring_isMaximal_iff`.
* `\label{misinanynonzeroideal}`, `\label{Subtractiveidealsindigenoussemirings}`:
  `IndigenousSemiring.smallestNonzeroIdeal`, `many_mem_of_ne_bot`,
  `smallestNonzeroIdeal_le_of_ne_bot`, `IsAustere`, `indigenousSemiring_isAustere`,
  `indigenousSemiring_isSubtractive_iff`.
* `\label{PrimeidealsIndigenoussemiring}`, `\label{RadicalidealsIndigenoussemirings}`:
  `indigenousSemiring_isPrime_iff`, `indigenousSemiring_exists_nonzero_principal_prime_iff`,
  `indigenousSemiring_zariskiTopology_homeomorph_sierpinski`,
  `indigenousSemiring_radical_eq_maxIdeal`, `indigenousSemiring_radical_eq_sInf_prime`,
  `indigenousSemiring_isRadical_iff`.
* `\label{SemiringidealsIndigenousinformationalgebra}`,
  `\label{Monoidnonzeroidealsnilpotent}`: `indigenousSemiring_ideal_isOrderedRing`,
  `indigenousSemiring_ideal_isInformationAlgebra`, `indigenousSemiring_ideal_chain`,
  `IndigenousSemiring.nonzeroIdealSubmonoid`, `mul_smallestNonzeroIdeal_eq`,
  `prod_nonzero_proper_ideals_eq_smallest`, `prod_nonzeroProperIdeals_eq_singleton`,
  `nonzeroIdealSubmonoid_pow_ne_singleton`.

## Formalization Notes

In `\label{Monoidnonzeroidealsnilpotent}`, the source proves $\prod_{i=1}^n I_i = \mathfrak{s}_k$
for nonzero proper ideals ($2^n > k$) and paraphrases this as $M^n = \{\mathfrak{s}_k\}$ for
$M = \mathrm{Id}(S_k) \setminus \{\mathbf{0}\}$. Since $\top = S_k \in M$ satisfies $S_k^n = S_k
\neq \mathfrak{s}_k$, $M^n \neq \{\mathfrak{s}_k\}$ for all $n$
(`nonzeroIdealSubmonoid_pow_ne_singleton`); nilpotency holds for nonzero *proper* ideals
(`prod_nonzeroProperIdeals_eq_singleton`).
-/

public section

namespace Papers.arxiv_2412_02118

open IndigenousSemiring (many ofFin many_ne_zero many_ne_one one_ne_many ofFin_ne_zero
  ofFin_ne_many ofFin_inj one_eq_ofFin many_add add_many many_mul_of_ne_zero mul_many_of_ne_zero
  ofFin_add_ofFin ofFin_mul_ofFin eq_zero_or_ofFin_or_many mul_eq_one_iff add_eq_one_iff
  pow_eq_many_of_ne_zero_ne_one)

/-! ### Information algebra structure and non-cancellation -/

/-- Every Indigenous semiring $S_k$ is an information algebra (entire and zero-sum-free). -/
theorem indigenousSemiring_isInformationAlgebra (k : ℕ+) :
    IsInformationAlgebra (IndigenousSemiring k) :=
  isInformationAlgebra_iff.mpr ⟨inferInstance, inferInstance⟩

/-- No Indigenous semiring $S_k$ is multiplicatively cancellative on nonzero elements, because
$m \cdot 1 = m = m \cdot m$ while $m \neq 0$ and $1 \neq m$. -/
theorem indigenousSemiring_not_isCancelMulZero (k : ℕ+) :
    ¬ IsCancelMulZero (IndigenousSemiring k) := fun _ ↦
  one_ne_many <| mul_left_cancel₀ many_ne_zero
    (by simp : (many : IndigenousSemiring k) * 1 = many * many)

/-- No Indigenous semiring $S_k$ is a semidomain (`IsDomain`). -/
theorem indigenousSemiring_not_isDomain (k : ℕ+) : ¬ IsDomain (IndigenousSemiring k) :=
  fun _ ↦ indigenousSemiring_not_isCancelMulZero k inferInstance

/-! ### Localization of $S_k$ at a submonoid containing a non-unit -/

private lemma localization_nontrivial_of_zero_notMem {k : ℕ+}
    (U : Submonoid (IndigenousSemiring k)) (h0 : (0 : IndigenousSemiring k) ∉ U) :
    Nontrivial (Localization U) := by
  refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
  have hmap : algebraMap (IndigenousSemiring k) (Localization U) 0 =
      algebraMap (IndigenousSemiring k) (Localization U) 1 := by
    simpa only [map_zero, map_one] using h01
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists U (Localization U)).mp hmap
  rw [mul_zero, mul_one] at hc
  exact h0 (hc ▸ c.2)

private lemma localization_eq_one_of_ne_zero {k : ℕ+}
    (U : Submonoid (IndigenousSemiring k)) (h0 : (0 : IndigenousSemiring k) ∉ U)
    (hmany : many ∈ U) {x : Localization U} (hx : x ≠ 0) : x = 1 := by
  obtain ⟨⟨r, u⟩, hxu⟩ := IsLocalization.surj U x
  have hr0 : r ≠ 0 := fun hr ↦ hx <|
    (IsLocalization.map_units (Localization U) u).mul_left_eq_zero.mp (by rw [hxu, hr, map_zero])
  have hu0 : (u : IndigenousSemiring k) ≠ 0 := fun hu ↦ h0 (hu ▸ u.2)
  let um : U := ⟨many, hmany⟩
  have hmul : algebraMap (IndigenousSemiring k) (Localization U) um *
      (x * algebraMap (IndigenousSemiring k) (Localization U) u) =
      algebraMap (IndigenousSemiring k) (Localization U) um *
        (1 * algebraMap (IndigenousSemiring k) (Localization U) u) := by
    rw [hxu, one_mul, ← map_mul, ← map_mul]
    exact congrArg _ ((many_mul_of_ne_zero hr0).trans (many_mul_of_ne_zero hu0).symm)
  exact (IsLocalization.map_units (Localization U) u).mul_right_cancel
    ((IsLocalization.map_units (Localization U) um).mul_left_cancel hmul)

/-- If $U \subseteq S_k \setminus \{0\}$ is a multiplicatively closed subset containing an element
different from $1$, then $U^{-1} S_k$ is isomorphic to the Boolean semifield $\mathbb{B}$. -/
noncomputable def localizationEquivBoolSemifield {k : ℕ+}
    (U : Submonoid (IndigenousSemiring k)) (h0 : (0 : IndigenousSemiring k) ∉ U)
    (ha : ∃ a ∈ U, a ≠ 1) : Localization U ≃+* BoolSemifield := by
  have hIA := isInformationAlgebra_localization (indigenousSemiring_isInformationAlgebra k) U h0
  have _ : Nontrivial (Localization U) := localization_nontrivial_of_zero_notMem U h0
  have _ : NoZeroDivisors (Localization U) := hIA.noZeroDivisors
  have _ : IsZeroSumFree (Localization U) := hIA.isZeroSumFree
  have hmany : many ∈ U := by
    obtain ⟨a, haU, ha1⟩ := ha
    obtain ⟨n, _, hpow⟩ := pow_eq_many_of_ne_zero_ne_one (fun h ↦ h0 (h ▸ haU)) ha1
    exact hpow ▸ U.pow_mem haU n
  let φ : Localization U →+* BoolSemifield := BoolSemifield.ofZeroSumFreeDomain
  refine RingEquiv.ofBijective φ ⟨fun x y hxy ↦ ?_, fun b ↦ ?_⟩
  · by_cases hx : x = 0 <;> by_cases hy : y = 0
    · exact hx.trans hy.symm
    · exact (zero_ne_one ((by rw [hx, map_zero] : φ x = 0).symm.trans
        (hxy.trans (BoolSemifield.ofZeroSumFreeDomain_eq_one_iff.mpr hy)))).elim
    · exact (one_ne_zero ((BoolSemifield.ofZeroSumFreeDomain_eq_one_iff.mpr hx).symm.trans
        (hxy.trans (by rw [hy, map_zero] : φ y = 0)))).elim
    · exact (localization_eq_one_of_ne_zero U h0 hmany hx).trans
        (localization_eq_one_of_ne_zero U h0 hmany hy).symm
  · rcases BoolSemifield.eq_zero_or_eq_one b with rfl | rfl
    · exact ⟨0, map_zero φ⟩
    · exact ⟨1, map_one φ⟩

/-- Existence of a semiring isomorphism $U^{-1} S_k \cong \mathbb{B}$ whenever $0 \notin U$ and
$U$ contains an element distinct from $1$. -/
theorem localization_indigenousSemiring_equiv_boolSemifield {k : ℕ+}
    (U : Submonoid (IndigenousSemiring k)) (h0 : (0 : IndigenousSemiring k) ∉ U)
    (ha : ∃ a ∈ U, a ≠ 1) : Nonempty (Localization U ≃+* BoolSemifield) :=
  ⟨localizationEquivBoolSemifield U h0 ha⟩

private lemma ofFin_ne_one_of_pos {k : ℕ+} {i : Fin (k : ℕ)} (hi : 0 < i.val) :
    (ofFin i : IndigenousSemiring k) ≠ 1 := by
  intro h1
  rw [one_eq_ofFin, ofFin_inj] at h1
  have hval := congrArg Fin.val h1; dsimp at hval; omega

private lemma ofFin_eq_one_of_val_zero {k : ℕ+} {i : Fin (k : ℕ)} (hi : i.val = 0) :
    (ofFin i : IndigenousSemiring k) = 1 := by
  rw [one_eq_ofFin, ofFin_inj]; exact Fin.ext hi

/-- Specialization of the localization isomorphism to a submonoid $U \subseteq S_k \setminus \{0\}$
containing a finite element $a > 1$ (represented as `IndigenousSemiring.ofFin i` with `0 < i.val`).
-/
theorem localization_indigenousSemiring_equiv_boolSemifield_of_ofFin {k : ℕ+}
    (U : Submonoid (IndigenousSemiring k)) (h0 : (0 : IndigenousSemiring k) ∉ U)
    (i : Fin (k : ℕ)) (hi : 0 < i.val) (hiU : IndigenousSemiring.ofFin i ∈ U) :
    Nonempty (Localization U ≃+* BoolSemifield) :=
  localization_indigenousSemiring_equiv_boolSemifield U h0 ⟨ofFin i, hiU, ofFin_ne_one_of_pos hi⟩

/-! ### Local semiring structure and unique maximal ideal $\mathfrak{m}_k = S_k \setminus \{1\}$ -/

namespace IndigenousSemiring

/-- The unique maximal ideal $\mathfrak{m}_k = S_k \setminus \{1\}$ of the Indigenous semiring
$S_k$. -/
def maxIdeal (k : ℕ+) : Ideal (IndigenousSemiring k) where
  carrier := {x | x ≠ 1}
  zero_mem' := zero_ne_one
  add_mem' {_ _} ha hb hab := (add_eq_one_iff.mp hab).elim (fun h ↦ ha h.1) (fun h ↦ hb h.2)
  smul_mem' _ {_} hx hcx := hx (mul_eq_one_iff.mp hcx).2

@[simp]
lemma mem_maxIdeal_iff {k : ℕ+} {x : IndigenousSemiring k} : x ∈ maxIdeal k ↔ x ≠ 1 := Iff.rfl

lemma maxIdeal_ne_bot (k : ℕ+) : maxIdeal k ≠ ⊥ := fun h ↦
  many_ne_zero (Ideal.mem_bot.mp (h ▸ many_ne_one : (many : IndigenousSemiring k) ∈ (⊥ : Ideal _)))

lemma maxIdeal_ne_top (k : ℕ+) : maxIdeal k ≠ ⊤ := fun h ↦
  (h ▸ Submodule.mem_top : (1 : IndigenousSemiring k) ∈ maxIdeal k) rfl

/-- The only unit of the Indigenous semiring $S_k$ is $1$. -/
lemma isUnit_iff {k : ℕ+} {x : IndigenousSemiring k} : IsUnit x ↔ x = 1 :=
  ⟨fun ⟨u, hu⟩ ↦ (mul_eq_one_iff.mp (hu ▸ u.mul_inv)).1, fun h ↦ h ▸ isUnit_one⟩

/-- Every Indigenous semiring $S_k$ is a local semiring. -/
instance instIsLocalRing (k : ℕ+) : IsLocalRing (IndigenousSemiring k) where
  isUnit_or_isUnit_of_add_one h :=
    (add_eq_one_iff.mp h).imp (fun ⟨ha, _⟩ ↦ ha ▸ isUnit_one) (fun ⟨_, hb⟩ ↦ hb ▸ isUnit_one)

/-- The smallest nonzero ideal $\mathfrak{s}_k = \{0, m\}$ of the Indigenous semiring $S_k$. -/
def smallestNonzeroIdeal (k : ℕ+) : Ideal (IndigenousSemiring k) where
  carrier := {x | x = 0 ∨ x = many}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  smul_mem' c {x} hx := by
    rw [smul_eq_mul]
    rcases hx with rfl | rfl
    · exact Or.inl (mul_zero c)
    · by_cases hc : c = 0
      · exact Or.inl (hc ▸ zero_mul many)
      · exact Or.inr (mul_many_of_ne_zero hc)

@[simp]
lemma mem_smallestNonzeroIdeal_iff {k : ℕ+} {x : IndigenousSemiring k} :
    x ∈ smallestNonzeroIdeal k ↔ x = 0 ∨ x = many := Iff.rfl

end IndigenousSemiring

/-- The canonical maximal ideal of the local semiring $S_k$ is $\mathfrak{m}_k = S_k \setminus
\{1\}$. -/
theorem indigenousSemiring_maximalIdeal_eq (k : ℕ+) :
    IsLocalRing.maximalIdeal (IndigenousSemiring k) = IndigenousSemiring.maxIdeal k := by
  ext x
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, IndigenousSemiring.isUnit_iff,
    IndigenousSemiring.mem_maxIdeal_iff]

/-- An ideal of $S_k$ is maximal if and only if it equals $\mathfrak{m}_k = S_k \setminus \{1\}$. -/
theorem indigenousSemiring_isMaximal_iff (k : ℕ+) (I : Ideal (IndigenousSemiring k)) :
    I.IsMaximal ↔ I = IndigenousSemiring.maxIdeal k := by
  rw [IsLocalRing.isMaximal_iff, indigenousSemiring_maximalIdeal_eq]

/-! ### The smallest nonzero ideal $\mathfrak{s}_k = \{0, m\}$ -/

/-- The ideal $\mathfrak{s}_k = \{0, m\}$ is nonzero. -/
theorem smallestNonzeroIdeal_ne_bot (k : ℕ+) :
    IndigenousSemiring.smallestNonzeroIdeal k ≠ ⊥ := fun h ↦
  many_ne_zero (Ideal.mem_bot.mp (h ▸ Or.inr rfl : (many : IndigenousSemiring k) ∈ (⊥ : Ideal _)))

/-- The ideal $\mathfrak{s}_k = \{0, m\}$ is a proper ideal of $S_k$. -/
theorem smallestNonzeroIdeal_ne_top (k : ℕ+) :
    IndigenousSemiring.smallestNonzeroIdeal k ≠ ⊤ := fun h ↦
  (h ▸ Submodule.mem_top : (1 : IndigenousSemiring k) ∈
    IndigenousSemiring.smallestNonzeroIdeal k).elim one_ne_zero one_ne_many

/-- Every nonzero ideal of $S_k$ contains the absorbing element $m$. -/
theorem many_mem_of_ne_bot {k : ℕ+} {I : Ideal (IndigenousSemiring k)} (hI : I ≠ ⊥) :
    IndigenousSemiring.many ∈ I := by
  obtain ⟨s, hsI, hs0⟩ := (Submodule.ne_bot_iff I).mp hI
  exact (many_mul_of_ne_zero hs0) ▸ I.mul_mem_left many hsI

/-- Every nonzero ideal of $S_k$ contains $\mathfrak{s}_k = \{0, m\}$. -/
theorem smallestNonzeroIdeal_le_of_ne_bot {k : ℕ+} {I : Ideal (IndigenousSemiring k)}
    (hI : I ≠ ⊥) : IndigenousSemiring.smallestNonzeroIdeal k ≤ I := fun _ hx ↦
  hx.elim (fun h ↦ h ▸ I.zero_mem) (fun h ↦ h ▸ many_mem_of_ne_bot hI)

/-! ### Austere semirings and subtractive ideals -/

/-- A semiring is *austere* if its only subtractive ideals are $\bot$ and $\top$. -/
def IsAustere (S : Type*) [Semiring S] : Prop :=
  ∀ I : Ideal S, I.IsSubtractive → I = ⊥ ∨ I = ⊤

lemma isAustere_def (S : Type*) [Semiring S] :
    IsAustere S = (∀ I : Ideal S, I.IsSubtractive → I = ⊥ ∨ I = ⊤) := (rfl)

@[simp]
lemma isAustere_iff (S : Type*) [Semiring S] :
    IsAustere S ↔ ∀ I : Ideal S, I.IsSubtractive → I = ⊥ ∨ I = ⊤ := Iff.rfl

/-- Every Indigenous semiring $S_k$ is austere. -/
theorem indigenousSemiring_isAustere (k : ℕ+) : IsAustere (IndigenousSemiring k) := fun I hI ↦ by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have hm : many ∈ I := many_mem_of_ne_bot hbot
    exact (Ideal.eq_top_iff_one I).mpr
      (Ideal.isSubtractive_iff.mp hI (by simpa only [add_many] using hm) hm)

/-- An ideal of $S_k$ is subtractive if and only if it is $\{0\}$ or $S_k$. -/
theorem indigenousSemiring_isSubtractive_iff (k : ℕ+) (I : Ideal (IndigenousSemiring k)) :
    I.IsSubtractive ↔ I = ⊥ ∨ I = ⊤ :=
  ⟨indigenousSemiring_isAustere k I, fun h ↦ by rcases h with rfl | rfl <;> infer_instance⟩

/-! ### Prime ideals, principal prime criterion, and Zariski spectrum -/

private lemma bot_isPrime_indigenousSemiring (k : ℕ+) :
    (⊥ : Ideal (IndigenousSemiring k)).IsPrime where
  ne_top' := bot_ne_top
  mem_or_mem' hxy := (mul_eq_zero.mp (Ideal.mem_bot.mp hxy)).imp Ideal.mem_bot.mpr Ideal.mem_bot.mpr

/-- The only prime ideals of $S_k$ are $\{0\}$ and $\mathfrak{m}_k = S_k \setminus \{1\}$. -/
theorem indigenousSemiring_isPrime_iff (k : ℕ+) (P : Ideal (IndigenousSemiring k)) :
    P.IsPrime ↔ P = ⊥ ∨ P = IndigenousSemiring.maxIdeal k := by
  constructor
  · intro hP
    by_cases hbot : P = ⊥
    · exact Or.inl hbot
    · right
      apply le_antisymm
      · intro x hx hx1; subst hx1; exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr hx)
      · intro a ha
        by_cases ha0 : a = 0
        · subst ha0; exact P.zero_mem
        · obtain ⟨n, _, hpow⟩ := pow_eq_many_of_ne_zero_ne_one ha0 ha
          exact hP.mem_of_pow_mem n (hpow.symm ▸ many_mem_of_ne_bot hbot)
  · rintro (rfl | rfl)
    · exact bot_isPrime_indigenousSemiring k
    · exact ((indigenousSemiring_isMaximal_iff k _).mpr rfl).isPrime

private lemma mul_eq_ofFin_imp {k : ℕ+} {a r : IndigenousSemiring k} {m : Fin (k : ℕ)}
    (hm : a * r = ofFin m) :
    ∃ i j : Fin (k : ℕ), a = ofFin i ∧ r = ofFin j ∧ (i.val + 1) * (j.val + 1) = m.val + 1 := by
  rcases eq_zero_or_ofFin_or_many a with rfl | ⟨i, rfl⟩ | rfl
  · rw [zero_mul] at hm; exact (ofFin_ne_zero _ hm.symm).elim
  · rcases eq_zero_or_ofFin_or_many r with rfl | ⟨j, rfl⟩ | rfl
    · rw [mul_zero] at hm; exact (ofFin_ne_zero _ hm.symm).elim
    · rw [ofFin_mul_ofFin] at hm
      split_ifs at hm with hle
      · have hval := congrArg Fin.val (ofFin_inj.mp hm)
        have hpos : 0 < (i.val + 1) * (j.val + 1) :=
          Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        dsimp at hval; exact ⟨i, j, rfl, rfl, by omega⟩
      · exact (ofFin_ne_many _ hm.symm).elim
    · rw [mul_many_of_ne_zero (ofFin_ne_zero _)] at hm; exact (ofFin_ne_many _ hm.symm).elim
  · by_cases hr0 : r = 0
    · subst hr0; rw [mul_zero] at hm; exact (ofFin_ne_zero _ hm.symm).elim
    · rw [many_mul_of_ne_zero hr0] at hm; exact (ofFin_ne_many _ hm.symm).elim

/-- The Indigenous semiring $S_k$ has a nonzero principal prime ideal if and only if $k \le 2$. -/
theorem indigenousSemiring_exists_nonzero_principal_prime_iff (k : ℕ+) :
    (∃ a : IndigenousSemiring k, Ideal.span {a} ≠ ⊥ ∧ (Ideal.span {a}).IsPrime) ↔ k ≤ 2 := by
  constructor
  · rintro ⟨a, hne, hprime⟩
    have hspan : Ideal.span ({a} : Set (IndigenousSemiring k)) = IndigenousSemiring.maxIdeal k :=
      ((indigenousSemiring_isPrime_iff k _).mp hprime).resolve_left hne
    by_contra hk
    have hk3 : 3 ≤ (k : ℕ) := by have : ¬ (k : ℕ) ≤ 2 := hk; omega
    let m₂ : Fin (k : ℕ) := ⟨1, by omega⟩
    let m₃ : Fin (k : ℕ) := ⟨2, by omega⟩
    have hm₂ : ofFin m₂ ∈ Ideal.span ({a} : Set (IndigenousSemiring k)) :=
      hspan ▸ ofFin_ne_one_of_pos (by dsimp [m₂]; omega)
    have hm₃ : ofFin m₃ ∈ Ideal.span ({a} : Set (IndigenousSemiring k)) :=
      hspan ▸ ofFin_ne_one_of_pos (by dsimp [m₃]; omega)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hm₂
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hm₃
    obtain ⟨i, j, rfl, _, hprod2⟩ := mul_eq_ofFin_imp hr.symm
    obtain ⟨i', j', hi_eq, _, hprod3⟩ := mul_eq_ofFin_imp hs.symm
    rw [(ofFin_inj.mp hi_eq).symm] at hprod3
    have ha_ne1 : (ofFin i : IndigenousSemiring k) ≠ 1 :=
      (hspan ▸ Ideal.subset_span (Set.mem_singleton _) : ofFin i ∈ IndigenousSemiring.maxIdeal k)
    have hi1 : 1 ≤ i.val := by
      by_contra hlt; exact ha_ne1 (ofFin_eq_one_of_val_zero (by omega))
    have h2 : (i.val + 1) * (j.val + 1) = 2 := hprod2
    have h3 : (i.val + 1) * (j'.val + 1) = 3 := hprod3
    have hj0 : j.val = 0 := by
      by_contra hjne
      have h4 := Nat.mul_le_mul (by omega : 2 ≤ i.val + 1) (by omega : 2 ≤ j.val + 1)
      omega
    have hi2 : i.val + 1 = 2 := by rw [hj0, Nat.zero_add, mul_one] at h2; exact h2
    rw [hi2] at h3; omega
  · intro hk
    have hk_cases : (k : ℕ) = 1 ∨ (k : ℕ) = 2 := by
      have hpos := k.pos; have hle : (k : ℕ) ≤ 2 := hk; omega
    rcases hk_cases with hk1 | hk2
    · have hspan : Ideal.span ({many} : Set (IndigenousSemiring k)) =
          IndigenousSemiring.maxIdeal k := by
        ext x
        rw [Ideal.mem_span_singleton, IndigenousSemiring.mem_maxIdeal_iff]
        refine ⟨fun ⟨_, hr⟩ h1 ↦ many_ne_one (mul_eq_one_iff.mp (hr ▸ h1)).1, fun hx1 ↦ ?_⟩
        rcases eq_zero_or_ofFin_or_many x with rfl | ⟨i, rfl⟩ | rfl
        · exact ⟨0, (mul_zero _).symm⟩
        · have := i.isLt; exact (hx1 (ofFin_eq_one_of_val_zero (by omega))).elim
        · exact ⟨1, (mul_one _).symm⟩
      exact ⟨many, hspan ▸ IndigenousSemiring.maxIdeal_ne_bot k,
        hspan ▸ (indigenousSemiring_isPrime_iff k _).mpr (Or.inr rfl)⟩
    · let e₂ : IndigenousSemiring k := ofFin ⟨1, by omega⟩
      have he₂_ne1 : e₂ ≠ 1 := ofFin_ne_one_of_pos (by dsimp; omega)
      have hspan : Ideal.span ({e₂} : Set (IndigenousSemiring k)) =
          IndigenousSemiring.maxIdeal k := by
        ext x
        rw [Ideal.mem_span_singleton, IndigenousSemiring.mem_maxIdeal_iff]
        refine ⟨fun ⟨_, hr⟩ h1 ↦ he₂_ne1 (mul_eq_one_iff.mp (hr ▸ h1)).1, fun hx1 ↦ ?_⟩
        rcases eq_zero_or_ofFin_or_many x with rfl | ⟨i, rfl⟩ | rfl
        · exact ⟨0, (mul_zero _).symm⟩
        · have hi_lt : i.val < 2 := hk2 ▸ i.isLt
          have hi1 : i = ⟨1, by omega⟩ := Fin.ext (by
            by_contra hne; dsimp at hne; exact hx1 (ofFin_eq_one_of_val_zero (by omega)))
          exact ⟨1, by rw [mul_one, hi1]⟩
        · exact ⟨many, (mul_many_of_ne_zero (ofFin_ne_zero _)).symm⟩
      exact ⟨e₂, hspan ▸ IndigenousSemiring.maxIdeal_ne_bot k,
        hspan ▸ (indigenousSemiring_isPrime_iff k _).mpr (Or.inr rfl)⟩

/-- The Zariski spectrum of $S_k$ is homeomorphic to the Sierpiński space `Prop`. -/
theorem indigenousSemiring_zariskiTopology_homeomorph_sierpinski (k : ℕ+) :
    Nonempty (PrimeSpectrum (IndigenousSemiring k) ≃ₜ Prop) :=
  zariskiTopology_homeomorph_sierpinski
    ⟨IndigenousSemiring.maxIdeal k,
      ⟨(indigenousSemiring_isPrime_iff k _).mpr (Or.inr rfl), IndigenousSemiring.maxIdeal_ne_bot k⟩,
      fun P ⟨hP_prime, hP_ne⟩ ↦
        ((indigenousSemiring_isPrime_iff k P).mp hP_prime).resolve_left hP_ne⟩

/-! ### Radicals and radical ideals -/

/-- The radical of any nonzero proper ideal of $S_k$ is $\mathfrak{m}_k = S_k \setminus \{1\}$. -/
theorem indigenousSemiring_radical_eq_maxIdeal {k : ℕ+} {I : Ideal (IndigenousSemiring k)}
    (h0 : I ≠ ⊥) (htop : I ≠ ⊤) : I.radical = IndigenousSemiring.maxIdeal k := by
  apply le_antisymm
  · intro x ⟨n, hxn⟩ hx1
    subst hx1; rw [one_pow] at hxn; exact htop ((Ideal.eq_top_iff_one I).mpr hxn)
  · intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact ⟨1, by simpa only [pow_one] using I.zero_mem⟩
    · obtain ⟨n, _, hpow⟩ := pow_eq_many_of_ne_zero_ne_one hx0 hx
      exact ⟨n, hpow.symm ▸ many_mem_of_ne_bot h0⟩

/-- The radical of every ideal of $S_k$ equals the intersection of all prime ideals containing it.
-/
theorem indigenousSemiring_radical_eq_sInf_prime {k : ℕ+} (I : Ideal (IndigenousSemiring k)) :
    I.radical = sInf {P : Ideal (IndigenousSemiring k) | P.IsPrime ∧ I ≤ P} := by
  by_cases h0 : I = ⊥
  · subst h0
    have hbotP := bot_isPrime_indigenousSemiring k
    rw [hbotP.radical]; exact le_antisymm bot_le (sInf_le ⟨hbotP, le_rfl⟩)
  · by_cases htop : I = ⊤
    · subst htop; rw [Ideal.radical_top]
      have hemp : {P : Ideal (IndigenousSemiring k) | P.IsPrime ∧ ⊤ ≤ P} = ∅ := by
        ext P
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hP hle ↦ hP.ne_top (top_le_iff.mp hle)
      rw [hemp, sInf_empty]
    · rw [indigenousSemiring_radical_eq_maxIdeal h0 htop]
      have hsing : {P : Ideal (IndigenousSemiring k) | P.IsPrime ∧ I ≤ P} =
          {IndigenousSemiring.maxIdeal k} := by
        ext P
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun ⟨hP_prime, hIP⟩ ↦ ?_, fun h ↦ h ▸ ⟨(indigenousSemiring_isPrime_iff k _).mpr
          (Or.inr rfl), (indigenousSemiring_maximalIdeal_eq k) ▸ IsLocalRing.le_maximalIdeal htop⟩⟩
        rcases (indigenousSemiring_isPrime_iff k P).mp hP_prime with rfl | rfl
        · exact (h0 (le_bot_iff.mp hIP)).elim
        · rfl
      rw [hsing, sInf_singleton]

/-- The only radical ideals of $S_k$ are $\{0\}$, $S_k \setminus \{1\}$, and $S_k$. -/
theorem indigenousSemiring_isRadical_iff (k : ℕ+) (I : Ideal (IndigenousSemiring k)) :
    I.IsRadical ↔ I = ⊥ ∨ I = IndigenousSemiring.maxIdeal k ∨ I = ⊤ := by
  constructor
  · intro hI
    by_cases h0 : I = ⊥
    · exact Or.inl h0
    · by_cases htop : I = ⊤
      · exact Or.inr (Or.inr htop)
      · exact Or.inr (Or.inl
          (hI.radical.symm.trans (indigenousSemiring_radical_eq_maxIdeal h0 htop)))
  · rintro (rfl | rfl | rfl)
    · exact (bot_isPrime_indigenousSemiring k).isRadical
    · exact ((indigenousSemiring_isPrime_iff k _).mpr (Or.inr rfl)).isRadical
    · exact fun _ _ ↦ Submodule.mem_top

/-! ### Ideal semiring, absorbing element, and nilpotency of nonzero proper ideals -/

/-- The ideal semiring $\mathrm{Id}(S_k)$ is a partially ordered semiring. -/
theorem indigenousSemiring_ideal_isOrderedRing (k : ℕ+) :
    IsOrderedRing (Ideal (IndigenousSemiring k)) :=
  ideal_isOrderedRing (IndigenousSemiring k)

/-- The ideal semiring $\mathrm{Id}(S_k)$ is an information algebra. -/
theorem indigenousSemiring_ideal_isInformationAlgebra (k : ℕ+) :
    IsInformationAlgebra (Ideal (IndigenousSemiring k)) :=
  (isInformationAlgebra_ideal_iff (IndigenousSemiring k)).mpr inferInstance

/-- Every nonzero proper ideal $I$ of $S_k$ sits in the inclusion chain
$\{0\} \subseteq \mathfrak{s}_k \subseteq I \subseteq \mathfrak{m}_k \subseteq S_k$. -/
theorem indigenousSemiring_ideal_chain {k : ℕ+} {I : Ideal (IndigenousSemiring k)}
    (h0 : I ≠ ⊥) (htop : I ≠ ⊤) :
    (⊥ : Ideal (IndigenousSemiring k)) ≤ IndigenousSemiring.smallestNonzeroIdeal k ∧
      IndigenousSemiring.smallestNonzeroIdeal k ≤ I ∧
      I ≤ IndigenousSemiring.maxIdeal k ∧
      IndigenousSemiring.maxIdeal k ≤ ⊤ :=
  ⟨bot_le, smallestNonzeroIdeal_le_of_ne_bot h0,
    (indigenousSemiring_maximalIdeal_eq k) ▸ IsLocalRing.le_maximalIdeal htop, le_top⟩

namespace IndigenousSemiring

/-- The multiplicative monoid $(\mathrm{Id}(S_k) \setminus \{\mathbf{0}\}, \cdot)$ of nonzero
ideals of $S_k$. -/
def nonzeroIdealSubmonoid (k : ℕ+) : Submonoid (Ideal (IndigenousSemiring k)) where
  carrier := {I | I ≠ ⊥}
  one_mem' := by
    change (1 : Ideal (IndigenousSemiring k)) ≠ ⊥
    rw [Ideal.one_eq_top]; exact top_ne_bot
  mul_mem' {I J} hI hJ hIJ := by
    have hnd := (indigenousSemiring_ideal_isInformationAlgebra k).noZeroDivisors
    have hzero : I * J = 0 := by rwa [Ideal.zero_eq_bot]
    rcases hnd.eq_zero_or_eq_zero_of_mul_eq_zero hzero with h | h
    · exact hI (by rwa [← Ideal.zero_eq_bot])
    · exact hJ (by rwa [← Ideal.zero_eq_bot])

@[simp]
lemma mem_nonzeroIdealSubmonoid_iff {k : ℕ+} {I : Ideal (IndigenousSemiring k)} :
    I ∈ nonzeroIdealSubmonoid k ↔ I ≠ ⊥ := Iff.rfl

end IndigenousSemiring

/-- For every nonzero ideal $I$ of $S_k$, $I \cdot \mathfrak{s}_k = \mathfrak{s}_k$. -/
theorem mul_smallestNonzeroIdeal_eq {k : ℕ+} {I : Ideal (IndigenousSemiring k)} (hI : I ≠ ⊥) :
    I * IndigenousSemiring.smallestNonzeroIdeal k = IndigenousSemiring.smallestNonzeroIdeal k :=
  le_antisymm Ideal.mul_le_right (smallestNonzeroIdeal_le_of_ne_bot
    ((IndigenousSemiring.nonzeroIdealSubmonoid k).mul_mem hI (smallestNonzeroIdeal_ne_bot k)))

/-- For every nonzero ideal $I$ of $S_k$, $\mathfrak{s}_k \cdot I = \mathfrak{s}_k$. -/
theorem smallestNonzeroIdeal_mul_eq {k : ℕ+} {I : Ideal (IndigenousSemiring k)} (hI : I ≠ ⊥) :
    IndigenousSemiring.smallestNonzeroIdeal k * I = IndigenousSemiring.smallestNonzeroIdeal k := by
  rw [mul_comm, mul_smallestNonzeroIdeal_eq hI]

private lemma mul_mem_tailIdeal {k : ℕ+} {d m : ℕ} {a b : IndigenousSemiring k}
    (ha : a = 0 ∨ a = many ∨ ∃ i : Fin (k : ℕ), a = ofFin i ∧ d ≤ i.val + 1)
    (hb : ∀ j : Fin (k : ℕ), b = ofFin j → m ≤ j.val + 1) :
    a * b = 0 ∨ a * b = many ∨ ∃ l : Fin (k : ℕ), a * b = ofFin l ∧ m * d ≤ l.val + 1 := by
  rcases ha with rfl | rfl | ⟨i, rfl, hi⟩
  · exact Or.inl (zero_mul b)
  · by_cases hb0 : b = 0
    · subst hb0; exact Or.inl (mul_zero _)
    · exact Or.inr (Or.inl (many_mul_of_ne_zero hb0))
  · rcases eq_zero_or_ofFin_or_many b with rfl | ⟨j, rfl⟩ | rfl
    · exact Or.inl (mul_zero _)
    · rw [ofFin_mul_ofFin]
      split_ifs with hle
      · have hpos : 0 < (i.val + 1) * (j.val + 1) :=
          Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        have hge : m * d ≤ (i.val + 1) * (j.val + 1) :=
          (Nat.mul_comm m d).le.trans (Nat.mul_le_mul hi (hb j rfl))
        exact Or.inr (Or.inr ⟨_, rfl, by dsimp; omega⟩)
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl (mul_many_of_ne_zero (ofFin_ne_zero _)))

private def tailIdeal (k : ℕ+) (d : ℕ) : Ideal (IndigenousSemiring k) where
  carrier := {x | x = 0 ∨ x = many ∨ ∃ i : Fin (k : ℕ), x = ofFin i ∧ d ≤ i.val + 1}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    rcases ha with rfl | rfl | ⟨i, rfl, hi⟩
    · simpa only [zero_add] using hb
    · exact Or.inr (Or.inl (many_add b))
    · rcases hb with rfl | rfl | ⟨j, rfl, _⟩
      · exact Or.inr (Or.inr ⟨i, by simp, hi⟩)
      · exact Or.inr (Or.inl (add_many _))
      · rw [ofFin_add_ofFin]
        split_ifs with hle
        · exact Or.inr (Or.inr ⟨_, rfl, by dsimp; omega⟩)
        · exact Or.inr (Or.inl rfl)
  smul_mem' c {x} hx := by
    rw [smul_eq_mul, mul_comm]
    have h := mul_mem_tailIdeal (m := 1) (b := c) hx (fun j _ ↦ Nat.succ_pos j.val)
    simpa only [one_mul, Set.mem_ofPred_eq] using h

private lemma tailIdeal_mul_maxIdeal_le (k : ℕ+) (d : ℕ) :
    tailIdeal k d * IndigenousSemiring.maxIdeal k ≤ tailIdeal k (2 * d) :=
  Ideal.mul_le.mpr fun _ ha _ hb ↦ mul_mem_tailIdeal (m := 2) ha fun _ hj ↦ by
    by_contra hlt; exact hb (hj.trans (ofFin_eq_one_of_val_zero (by omega)))

private lemma maxIdeal_pow_le_tailIdeal (k : ℕ+) (n : ℕ) :
    (IndigenousSemiring.maxIdeal k) ^ n ≤ tailIdeal k (2 ^ n) := by
  induction n with
  | zero =>
    intro x _
    rcases eq_zero_or_ofFin_or_many x with rfl | ⟨i, rfl⟩ | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨i, rfl, by simp⟩)
    · exact Or.inr (Or.inl rfl)
  | succ m ih =>
    calc (IndigenousSemiring.maxIdeal k) ^ (m + 1)
        = (IndigenousSemiring.maxIdeal k) ^ m * IndigenousSemiring.maxIdeal k := pow_succ _ _
      _ ≤ tailIdeal k (2 ^ m) * IndigenousSemiring.maxIdeal k := Ideal.mul_mono_left ih
      _ ≤ tailIdeal k (2 * 2 ^ m) := tailIdeal_mul_maxIdeal_le k (2 ^ m)
      _ = tailIdeal k (2 ^ (m + 1)) := by rw [pow_succ']

private lemma prod_fin_le_maxIdeal_pow {k : ℕ+} :
    ∀ {n : ℕ} (I : Fin n → Ideal (IndigenousSemiring k)),
      (∀ i, I i ≠ ⊤) → (∏ i, I i) ≤ (IndigenousSemiring.maxIdeal k) ^ n
  | 0, _, _ => by simp
  | n + 1, I, htop => by
    rw [Fin.prod_univ_succ, pow_succ']
    have h0 : I 0 ≤ IndigenousSemiring.maxIdeal k :=
      (indigenousSemiring_maximalIdeal_eq k) ▸ IsLocalRing.le_maximalIdeal (htop 0)
    exact Ideal.mul_mono h0 (prod_fin_le_maxIdeal_pow (fun i ↦ I i.succ) (fun i ↦ htop i.succ))

/-- Any product of $n$ nonzero proper ideals of $S_k$ with $k < 2^n$ equals $\mathfrak{s}_k$. -/
theorem prod_nonzero_proper_ideals_eq_smallest {k : ℕ+} {n : ℕ} (hn : (k : ℕ) < 2 ^ n)
    (I : Fin n → Ideal (IndigenousSemiring k)) (h0 : ∀ i, I i ≠ ⊥) (htop : ∀ i, I i ≠ ⊤) :
    (∏ i, I i) = IndigenousSemiring.smallestNonzeroIdeal k := by
  apply le_antisymm
  · refine (prod_fin_le_maxIdeal_pow I htop).trans ((maxIdeal_pow_le_tailIdeal k n).trans ?_)
    intro x hx
    rcases hx with rfl | rfl | ⟨i, rfl, hi⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; have hlt : i.val + 1 ≤ (k : ℕ) := i.isLt; omega
  · exact smallestNonzeroIdeal_le_of_ne_bot
      ((IndigenousSemiring.nonzeroIdealSubmonoid k).prod_mem fun i _ ↦ h0 i)

/-- The set of nonzero proper ideals $\mathrm{Id}(S_k) \setminus \{\mathbf{0}, S_k\}$. -/
def nonzeroProperIdeals (k : ℕ+) : Set (Ideal (IndigenousSemiring k)) :=
  {I | I ≠ ⊥ ∧ I ≠ ⊤}

lemma nonzeroProperIdeals_def (k : ℕ+) :
    nonzeroProperIdeals k = {I : Ideal (IndigenousSemiring k) | I ≠ ⊥ ∧ I ≠ ⊤} := (rfl)

@[simp]
lemma mem_nonzeroProperIdeals_iff {k : ℕ+} {I : Ideal (IndigenousSemiring k)} :
    I ∈ nonzeroProperIdeals k ↔ I ≠ ⊥ ∧ I ≠ ⊤ := Iff.rfl

/-- Nilpotency of the multiplicative semigroup of nonzero proper ideals: whenever $k < 2^n$, the
set of $n$-fold products of nonzero proper ideals of $S_k$ is the singleton $\{\mathfrak{s}_k\}$. -/
theorem prod_nonzeroProperIdeals_eq_singleton {k : ℕ+} {n : ℕ} (hn : (k : ℕ) < 2 ^ n) :
    {J | ∃ I : Fin n → Ideal (IndigenousSemiring k),
      (∀ i, I i ∈ nonzeroProperIdeals k) ∧ J = ∏ i, I i} =
      {IndigenousSemiring.smallestNonzeroIdeal k} := by
  ext J
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨I, hI, hJ⟩ ↦
    hJ.trans (prod_nonzero_proper_ideals_eq_smallest hn I (fun i ↦ (hI i).1) (fun i ↦ (hI i).2)),
    fun hJ ↦ hJ ▸ ⟨fun _ ↦ IndigenousSemiring.smallestNonzeroIdeal k,
      fun _ ↦ ⟨smallestNonzeroIdeal_ne_bot k, smallestNonzeroIdeal_ne_top k⟩,
      (prod_nonzero_proper_ideals_eq_smallest hn _ (fun _ ↦ smallestNonzeroIdeal_ne_bot k)
        (fun _ ↦ smallestNonzeroIdeal_ne_top k)).symm⟩⟩

/-- Disproof of the unguarded monoid-nilpotency paraphrase: for every $k \in \mathbb{N}_+$ and
every $n \in \mathbb{N}$, the $n$-fold product set of the full nonzero-ideal monoid
$M = \mathrm{Id}(S_k) \setminus \{\mathbf{0}\}$ contains $\top = S_k \neq \mathfrak{s}_k$ and is
therefore never equal to $\{\mathfrak{s}_k\}$. -/
theorem nonzeroIdealSubmonoid_pow_ne_singleton (k : ℕ+) (n : ℕ) :
    {J | ∃ I : Fin n → Ideal (IndigenousSemiring k),
      (∀ i, I i ∈ IndigenousSemiring.nonzeroIdealSubmonoid k) ∧ J = ∏ i, I i} ≠
      {IndigenousSemiring.smallestNonzeroIdeal k} := by
  intro heq
  have htop_mem : (⊤ : Ideal (IndigenousSemiring k)) ∈
      {J | ∃ I : Fin n → Ideal (IndigenousSemiring k),
        (∀ i, I i ∈ IndigenousSemiring.nonzeroIdealSubmonoid k) ∧ J = ∏ i, I i} :=
    ⟨fun _ ↦ ⊤, fun _ ↦ top_ne_bot, by simp [← Ideal.one_eq_top]⟩
  rw [heq, Set.mem_singleton_iff] at htop_mem
  exact smallestNonzeroIdeal_ne_top k htop_mem.symm

end Papers.arxiv_2412_02118
