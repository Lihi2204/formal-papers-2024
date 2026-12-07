module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonathan Ebejer and Josef Lauri, "Using Schur Rings to Produce GRRs for Dihedral Groups.",
arXiv:2401.02305 (v2), https://arxiv.org/abs/2401.02305. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.GraphicalRegularRep
public import Papers.arxiv_2401_02305.DihedralGRR

import PaperLib.GroupTheory.SpecificGroups.Dihedral

/-!
# Modular Congruence Inheritability, Counterexamples, and Prime Parameter Families

This module formalizes the modular-arithmetic inheritability theory, boundary counterexamples,
closed-form prime parameter families, Section 3.3 table verifications, and Section 4 infinite
families of Jonathan Ebejer and Josef Lauri, *Using Schur Rings to Produce GRRs for Dihedral
Groups.* (`arXiv:2401.02305v2`, Sections 3 and 4). All declarations live in
`namespace Papers.arxiv_2401_02305`.

1. **Sharp integer congruence inheritability**: when both
   $\alpha r - \beta s$ and $\gamma t$ lie in $[0, m_1)$, the congruence
   $\alpha r - \beta s \equiv \gamma t \pmod{m_1}$ forces the exact integer equality
   $\alpha r - \beta s = \gamma t$ and hence $\alpha r - \beta s \equiv \gamma t \pmod{m_2}$ for
   every integer modulus $m_2$ (`Int.eq_of_modEq_of_mem_Ico`, `Int.modEq_of_modEq_of_mem_Ico`,
   `Int.mem_Ico_and_modEq_of_lt`).
2. **Hypothesis-sharpness and dihedral GRR counterexamples**: explicit prime counterexamples at
   $(p_1, p_2) = (11, 13)$ and $(11, 17)$ showing that neither the upper endpoint $p_1$ of
   $[0, p_1]$ nor an unbounded right-hand side $\gamma t$ preserves congruence or the dihedral GRR
   property, together with counterexamples at $n = 7$ for the Section 3.3 table row
   $(7, 2, 3, 0)$ and at $n = 13$ for the Section 4 family $\{a, ab^3, ab^4\}$.
3. **Prime parameter inheritability and Corollary 3.2.1**: lifting
   pairwise-distinct residue triples $(r, s, t) \in [0, p_1)^3$ satisfying
   $3r - 2s \equiv t \pmod{p_1}$ and $3r - 2s \in [0, p_1)$ from any prime $p_1$ to
   $\mathrm{Cay}(D_{p_2}, \{a_2 b_2^r, a_2 b_2^s, a_2 b_2^t\})$ being a GRR of `DihedralGroup p₂`
   for every prime $p_2 > p_1$ (`isGRR_mulCayley_dihedralTripleSet_of_prime_inherit`).
4. **Section 3.1/3.2 examples, Section 3.3 prime table, and Section 4 infinite prime families**:
   Figure 3 (`\label{fig:graph2}`, $D_{11}$) and Figure 4 (`\label{fig:graph3}`, $D_{13}$)
   cubic GRR proofs, GRR inheritability for every row of `sectionThreePrimeTable` across all
   primes $p_2 \ge p$ (with $p_2 > 7$ for row $p = 7$), and the Section 4 infinite prime families
   $\{a, ab^2, ab^3\}$ (all primes $p > 7$, hence all primes $p > 11$) and $\{a, ab^3, ab^4\}$
   (both $p = 11$ and all primes $p > 13$, showing sharpness of excluding $p = 13$).

## Main declarations

* `Int.eq_of_modEq_of_mem_Ico`, `Int.modEq_of_modEq_of_mem_Ico`,
  `Int.mem_Ico_and_modEq_of_lt`
* `not_modEq_upper_endpoint_counterexample`, `not_modEq_pos_rhs_overflow_counterexample`,
  `not_modEq_three_mul_add_counterexample`, `not_isGRR_mulCayley_seventeen_endpoint`,
  `not_isGRR_mulCayley_thirteen_unbounded`
* `prime_inherit_coprime_and_modEq`, `prime_inherit_three_mul_sub_two_mul`,
  `isGRR_mulCayley_dihedralTripleSet_of_prime_inherit`
* `isGRR_mulCayley_dihedralTripleSet_thirteen_three_four_one`,
  `prime_mod_six_eq_one_or_five`, `tableRowParams`,
  `tableRowParams_mem_Ico_and_eq_of_three_lt`, `tableRowParams_strictMono_and_eq_of_five_lt`,
  `tableRowParams_prime_inherit_of_le`, `isGRR_mulCayley_tableRowParams_of_le`,
  `sectionThreePrimeTable`, `mem_sectionThreePrimeTable_iff`,
  `isGRR_mulCayley_of_mem_sectionThreePrimeTable`,
  `sixty_seven_table_row_modEq_and_typo_not_modEq`, `not_modEq_of_perm_sixty_seven_typo`
* `isGRR_mulCayley_dihedralTripleSet_three_four_one_of_prime`,
  `isGRR_mulCayley_dihedralTripleSet_two_three_zero_of_prime`,
  `isGRR_mulCayley_dihedralTripleSet_four_zero_three_of_prime`,
  `not_isGRR_mulCayley_dihedralTripleSet_thirteen_four_zero_three`,
  `isGRR_mulCayley_dihedralTripleSet_eleven_four_zero_three`

## Source correspondence

`Paper1.tex` (`arXiv:2401.02305v2`):
* Section 3.1 (`\label{fig:graph2}`, `Paper1.tex:538-553`):
  `three_four_one_prime_params`, `tableRowParams_eleven`,
  `isGRR_mulCayley_dihedralTripleSet_eleven_three_four_one` (from `DihedralGRR`).
* Section 3.2, Theorem 3.2.1 (`\label{thm:321}`, `Paper1.tex:565-580`):
  `Int.eq_of_modEq_of_mem_Ico`, `Int.modEq_of_modEq_of_mem_Ico`,
  `Int.mem_Ico_and_modEq_of_lt`, `not_modEq_upper_endpoint_counterexample`,
  `not_modEq_pos_rhs_overflow_counterexample`, `not_modEq_three_mul_add_counterexample`.
* Section 3.2, Corollary 3.2.1 (`\label{cor:inherit}`, `Paper1.tex:586-598`) and
  Figure 4:
  `prime_inherit_coprime_and_modEq`, `prime_inherit_three_mul_sub_two_mul`,
  `isGRR_mulCayley_dihedralTripleSet_of_prime_inherit`,
  `isGRR_mulCayley_dihedralTripleSet_thirteen_three_four_one`,
  `not_isGRR_mulCayley_seventeen_endpoint`, `not_isGRR_mulCayley_thirteen_unbounded`.
* Section 3.3 (`Paper1.tex:602-642`): `prime_mod_six_eq_one_or_five`,
  `tableRowParams`, `tableRowParams_five`, `tableRowParams_mem_Ico_and_eq_of_three_lt`,
  `tableRowParams_strictMono_and_eq_of_five_lt`, `tableRowParams_prime_inherit_of_le`,
  `isGRR_mulCayley_tableRowParams_of_le`, `sectionThreePrimeTable`,
  `mem_sectionThreePrimeTable_iff`, `isGRR_mulCayley_of_mem_sectionThreePrimeTable`,
  `tableRowParams_eleven`, `tableRowParams_sixty_seven`,
  `sixty_seven_table_row_modEq_and_typo_not_modEq`, `not_modEq_of_perm_sixty_seven_typo`.
* Section 4 (`Paper1.tex:648-658`): `two_three_zero_prime_params`,
  `four_zero_three_prime_params`, `isGRR_mulCayley_dihedralTripleSet_three_four_one_of_prime`,
  `isGRR_mulCayley_dihedralTripleSet_two_three_zero_of_prime`,
  `isGRR_mulCayley_dihedralTripleSet_four_zero_three_of_prime`,
  `not_isGRR_mulCayley_dihedralTripleSet_thirteen_four_zero_three`,
  `isGRR_mulCayley_dihedralTripleSet_eleven_four_zero_three`.

## Formalization Notes

1. **Section 3.2, Theorem 3.2.1 (`\label{thm:321}`, `Paper1.tex:565-580`, `arXiv:2401.02305v2`)**:
   The proof deduces $x = 0$ in $\alpha r - \beta s = \gamma t + x p_1$ from the closed-interval
   condition $\alpha r - \beta s \in [0, p_1]$ alone. Concluding $x = 0$ requires the half-open
   bounds $0 \le \alpha r - \beta s < p_1$ and $0 \le \gamma t < p_1$:
   * At $\alpha r - \beta s = p_1$, $(p_1, p_2) = (11, 13)$, $(\alpha, \beta, \gamma) = (3, 2, 1)$,
     and $(r, s, t) = (5, 2, 0)$ satisfies $3 \cdot 5 - 2 \cdot 2 = 11 \in [0, 11]$ and
     $11 \equiv 0 \pmod{11}$, yet $11 \not\equiv 0 \pmod{13}$
     (`not_modEq_upper_endpoint_counterexample`).
   * With positive coefficients and positive distinct parameters $< p_1$, $(p_1, p_2) = (11, 13)$,
     $(\alpha, \beta, \gamma) = (3, 2, 3)$, and $(r, s, t) = (6, 7, 5)$ satisfies
     $3 \cdot 6 - 2 \cdot 7 = 4 \in (0, 11)$ and $4 \equiv 15 \pmod{11}$, yet
     $4 \not\equiv 15 \pmod{13}$ (`not_modEq_pos_rhs_overflow_counterexample`); similarly
     $(\alpha, \beta, \gamma) = (3, -1, 4)$ at $(2, 3, 5)$ fails modulo $13$
     (`not_modEq_three_mul_add_counterexample`).
2. **Section 3.2, Corollary 3.2.1 (`\label{cor:inherit}`, `Paper1.tex:586-588`,
   `arXiv:2401.02305v2`)**: The statement omits the residue bounds $0 \le r, s, t < p_1$, pairwise
   distinctness, and $0 \le 3r - 2s < p_1$ (mentioned in Section 3.3, line 603). At
   $(p_1, p_2) = (11, 17)$ and $(r, s, t) = (9, 8, 0)$, $3 \cdot 9 - 2 \cdot 8 = 11 \in [0, 11]$
   yet $\mathrm{Cay}(D_{17}, \{ab^9, ab^8, a\})$ is not a GRR
   (`not_isGRR_mulCayley_seventeen_endpoint`); similarly at $(p_1, p_2) = (11, 13)$ and
   $(r, s, t) = (3, 9, 2)$, $3 \cdot 3 - 2 \cdot 9 = -9 \equiv 2 \pmod{11}$ yet
   $\mathrm{Cay}(D_{13}, \{ab^3, ab^9, ab^2\})$ is not a GRR
   (`not_isGRR_mulCayley_thirteen_unbounded`). Moreover, $p_1 \ge 5$ (and $p_2 > 7$ when
   $p_1 = 5$) or $p_1 \ge 7$ ensures $p_2 > 7$ for the repaired Corollary 2.1.1.
3. **Section 3.3, Table row $p = 7$ and row $p = 67$ (`Paper1.tex:603, 616, 631`,
   `arXiv:2401.02305v2`)**:
   * Row 1 (`Paper1.tex:616`) lists $p = 7$ with $(r, s, t) = (2, 3, 0)$ ($\{ab^2, ab^3, a\}$)
     while claiming all rows yield GRRs of $D_p$ for $p$ and all larger primes (`Paper1.tex:603`).
     At $p = 7$, $\mathrm{Cay}(D_7, \{ab^2, ab^3, a\})$ is not a GRR of $D_7$
     (`not_isGRR_mulCayley_dihedralTripleSet_seven_two_three_zero` in `DihedralGRR`), whereas
     for every prime $p_2 > 7$ it is a GRR of $D_{p_2}$
     (`isGRR_mulCayley_of_mem_sectionThreePrimeTable`).
   * Row $p = 67$ (`Paper1.tex:631`) records $(r, s, t) = (22, 33, 0)$ in columns 2–4, whereas
     column 5 prints $\{ab^{22}, ab^{38}, a\}$ with $38$ in place of $33$, for which no permutation
     of $\{22, 38, 0\}$ satisfies $3r - 2s \equiv t \pmod{67}$ or $3r + s \equiv 4t \pmod{67}$
     (`sixty_seven_table_row_modEq_and_typo_not_modEq`, `not_modEq_of_perm_sixty_seven_typo`).
4. **Section 4, infinite family $\{a, ab^3, ab^4\}$ at $p = 13$ (`Paper1.tex:652`,
   `arXiv:2401.02305v2`)**: The conclusion states that $\{a, ab^3, ab^4\}$ yields GRRs of $D_n$
   for all primes $n > 11$. For $n = 13 > 11$, $\mathrm{Cay}(D_{13}, \{a, ab^3, ab^4\})$ is not a
   GRR of $D_{13}$ because the affine automorphism $ab^i \mapsto ab^{3i + 4}$ cyclically permutes
   $\{a, ab^4, ab^3\}$ (`not_isGRR_mulCayley_dihedralTripleSet_thirteen_four_zero_three`); the
   claim holds for every prime $p > 13$ (and $p = 11$, while $\{a, ab^2, ab^3\}$ holds for all
   primes $p > 7$).
-/

public section

namespace Papers.arxiv_2401_02305

open DihedralGroup

/-! ### 1. Sharp Integer Congruence Inheritability -/

namespace Int

/-- If $\alpha r - \beta s \equiv \gamma t \pmod{m_1}$ and both $\alpha r - \beta s$ and
$\gamma t$ lie in the half-open interval $[0, m_1)$, then $\alpha r - \beta s = \gamma t$ as
integers. -/
theorem eq_of_modEq_of_mem_Ico {m₁ α β γ r s t : ℤ}
    (hmod : α * r - β * s ≡ γ * t [ZMOD m₁])
    (hlhs : α * r - β * s ∈ Set.Ico 0 m₁) (hrhs : γ * t ∈ Set.Ico 0 m₁) :
    α * r - β * s = γ * t := by
  rw [← _root_.Int.emod_eq_of_lt hlhs.1 hlhs.2, ← _root_.Int.emod_eq_of_lt hrhs.1 hrhs.2]
  exact hmod.eq

/-- **Sharp Modular Congruence Inheritability**: if $\alpha r - \beta s \equiv \gamma t \pmod{m_1}$
with both $\alpha r - \beta s \in [0, m_1)$ and $\gamma t \in [0, m_1)$, then
$\alpha r - \beta s = \gamma t$ in $\mathbb{Z}$ and $\alpha r - \beta s \equiv \gamma t \pmod{m_2}$
for every integer modulus $m_2$. -/
theorem modEq_of_modEq_of_mem_Ico {m₁ α β γ r s t : ℤ} (m₂ : ℤ)
    (hmod : α * r - β * s ≡ γ * t [ZMOD m₁])
    (hlhs : α * r - β * s ∈ Set.Ico 0 m₁) (hrhs : γ * t ∈ Set.Ico 0 m₁) :
    α * r - β * s = γ * t ∧ α * r - β * s ≡ γ * t [ZMOD m₂] := by
  have heq : α * r - β * s = γ * t := eq_of_modEq_of_mem_Ico hmod hlhs hrhs
  exact ⟨heq, heq ▸ _root_.Int.ModEq.refl _⟩

/-- Monotonicity form of modular congruence inheritability: when $m_1 < m_2$, the half-open bounds
$\alpha r - \beta s \in [0, m_1)$ and $\gamma t \in [0, m_1)$ together with
$\alpha r - \beta s \equiv \gamma t \pmod{m_1}$ imply $\alpha r - \beta s = \gamma t$, preserve both
half-open bounds modulo $m_2$, and yield $\alpha r - \beta s \equiv \gamma t \pmod{m_2}$. -/
theorem mem_Ico_and_modEq_of_lt {m₁ m₂ α β γ r s t : ℤ} (hlt : m₁ < m₂)
    (hmod : α * r - β * s ≡ γ * t [ZMOD m₁])
    (hlhs : α * r - β * s ∈ Set.Ico 0 m₁) (hrhs : γ * t ∈ Set.Ico 0 m₁) :
    α * r - β * s = γ * t ∧ α * r - β * s ∈ Set.Ico 0 m₂ ∧
      γ * t ∈ Set.Ico 0 m₂ ∧ α * r - β * s ≡ γ * t [ZMOD m₂] := by
  have heq : α * r - β * s = γ * t := eq_of_modEq_of_mem_Ico hmod hlhs hrhs
  exact ⟨heq, ⟨hlhs.1, lt_trans hlhs.2 hlt⟩, ⟨hrhs.1, lt_trans hrhs.2 hlt⟩,
    heq ▸ _root_.Int.ModEq.refl _⟩

end Int

/-! ### 2. Boundary Counterexamples for Congruence and Dihedral GRR Inheritability -/

/-- Upper-endpoint counterexample at $p_1 = 11 < 13 = p_2$ with $(\alpha, \beta, \gamma) =
(3, 2, 1)$ and pairwise-distinct $(r, s, t) = (5, 2, 0)$ in $[0, 11)$:
$3 \cdot 5 - 2 \cdot 2 = 11$ lies in the closed interval $[0, 11]$ and satisfies
$3 \cdot 5 - 2 \cdot 2 \equiv 1 \cdot 0 \pmod{11}$, yet
$3 \cdot 5 - 2 \cdot 2 \not\equiv 1 \cdot 0 \pmod{13}$. -/
theorem not_modEq_upper_endpoint_counterexample :
    Nat.Prime 11 ∧ Nat.Prime 13 ∧ 11 < 13 ∧
      (5 : ℤ) ∈ Set.Ico 0 11 ∧ (2 : ℤ) ∈ Set.Ico 0 11 ∧ (0 : ℤ) ∈ Set.Ico 0 11 ∧
      (5 : ℤ) ≠ 2 ∧ (5 : ℤ) ≠ 0 ∧ (2 : ℤ) ≠ 0 ∧
      (3 * 5 - 2 * 2 : ℤ) ∈ Set.Icc 0 11 ∧ (1 * 0 : ℤ) ∈ Set.Ico 0 11 ∧
      (3 * 5 - 2 * 2 : ℤ) ≡ 1 * 0 [ZMOD 11] ∧
      ¬ ((3 * 5 - 2 * 2 : ℤ) ≡ 1 * 0 [ZMOD 13]) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp only [Set.mem_Ico, Set.mem_Icc]
  decide

/-- Strictly positive parameter counterexample at $p_1 = 11 < 13 = p_2$ with positive coefficients
$(\alpha, \beta, \gamma) = (3, 2, 3)$ and pairwise-distinct positive integers
$(r, s, t) = (6, 7, 5)$ in $[1, 11)$: $3 \cdot 6 - 2 \cdot 7 = 4$ lies strictly inside $(0, 11)$
and satisfies $3 \cdot 6 - 2 \cdot 7 \equiv 3 \cdot 5 \pmod{11}$, yet
$3 \cdot 6 - 2 \cdot 7 \not\equiv 3 \cdot 5 \pmod{13}$ because $\gamma t = 15 \ge 11$. -/
theorem not_modEq_pos_rhs_overflow_counterexample :
    Nat.Prime 11 ∧ Nat.Prime 13 ∧ 11 < 13 ∧
      0 < (3 : ℤ) ∧ 0 < (2 : ℤ) ∧
      (6 : ℤ) ∈ Set.Ico 1 11 ∧ (7 : ℤ) ∈ Set.Ico 1 11 ∧ (5 : ℤ) ∈ Set.Ico 1 11 ∧
      (6 : ℤ) ≠ 7 ∧ (6 : ℤ) ≠ 5 ∧ (7 : ℤ) ≠ 5 ∧
      (3 * 6 - 2 * 7 : ℤ) ∈ Set.Ioo 0 11 ∧
      (3 * 6 - 2 * 7 : ℤ) ≡ 3 * 5 [ZMOD 11] ∧
      ¬ ((3 * 6 - 2 * 7 : ℤ) ≡ 3 * 5 [ZMOD 13]) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp only [Set.mem_Ico, Set.mem_Ioo]
  decide

/-- Counterexample for the $3r + s \equiv 4t$ congruence family at $p_1 = 11 < 13 = p_2$ with
pairwise-distinct positive integers $(r, s, t) = (2, 3, 5)$ in $[1, 11)$:
$3 \cdot 2 + 3 = 9 \in (0, 11)$ and $3 \cdot 2 + 3 \equiv 4 \cdot 5 \pmod{11}$, yet
$3 \cdot 2 + 3 \not\equiv 4 \cdot 5 \pmod{13}$ because $4 \cdot 5 = 20 \ge 11$. -/
theorem not_modEq_three_mul_add_counterexample :
    Nat.Prime 11 ∧ Nat.Prime 13 ∧ 11 < 13 ∧
      (2 : ℤ) ∈ Set.Ico 1 11 ∧ (3 : ℤ) ∈ Set.Ico 1 11 ∧ (5 : ℤ) ∈ Set.Ico 1 11 ∧
      (2 : ℤ) ≠ 3 ∧ (2 : ℤ) ≠ 5 ∧ (3 : ℤ) ≠ 5 ∧
      (3 * 2 + 3 : ℤ) ∈ Set.Ioo 0 11 ∧
      (3 * 2 + 3 : ℤ) ≡ 4 * 5 [ZMOD 11] ∧
      ¬ ((3 * 2 + 3 : ℤ) ≡ 4 * 5 [ZMOD 13]) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp only [Set.mem_Ico, Set.mem_Ioo]
  decide

/-- Helper obstructing `IsGRR` on `DihedralGroup n` whenever conjugation by a reflection `sr k` is
nontrivial and swaps `sr a` with `sr b` while fixing `sr k`. -/
private lemma not_isGRR_mulCayley_of_conj_sr {n : ℕ} (a b k : ZMod n)
    (hne : MulAut.conj (sr k) (r 1) ≠ r 1)
    (ha : MulAut.conj (sr k) (sr a) = sr b)
    (hb : MulAut.conj (sr k) (sr b) = sr a) :
    ¬ (SimpleGraph.mulCayley ({sr a, sr b, sr k} : Set (DihedralGroup n))).IsGRR
        (DihedralGroup n) := by
  have hα : MulAut.conj (sr k) ≠ 1 := fun h ↦ hne (congrArg (· (r 1)) h)
  have hfwd : ∀ g : DihedralGroup n,
      g ∈ ({sr a, sr b, sr k} : Set (DihedralGroup n)) →
        MulAut.conj (sr k) g ∈ ({sr a, sr b, sr k} : Set (DihedralGroup n)) := by
    rintro g (rfl | rfl | rfl)
    · exact Or.inr (Or.inl ha)
    · exact Or.inl hb
    · refine Or.inr (Or.inr ?_)
      simp [MulAut.conj_apply]
  have hinvol : ∀ g : DihedralGroup n, MulAut.conj (sr k) (MulAut.conj (sr k) g) = g := fun g ↦ by
    rw [← MulAut.mul_apply, ← map_mul, sr_mul_self, map_one, MulAut.one_apply]
  exact SimpleGraph.not_isGRR_mulCayley_of_mulAut_ne_one hα fun g ↦
    ⟨hfwd g, fun hg ↦ hinvol g ▸ hfwd _ hg⟩

/-- Dihedral GRR inheritability counterexample at the closed-interval endpoint $3r - 2s = p_1$:
for $p_1 = 11 < 17 = p_2$ and pairwise-distinct $(r, s, t) = (9, 8, 0)$ in $[0, 11)$,
$3 \cdot 9 - 2 \cdot 8 = 11 \in [0, 11]$ and $3 \cdot 9 - 2 \cdot 8 \equiv 0 \pmod{11}$, yet
$3 \cdot 9 - 2 \cdot 8 \not\equiv 0 \pmod{17}$ and
$\mathrm{Cay}(D_{17}, \{\mathrm{sr}\,9, \mathrm{sr}\,8, \mathrm{sr}\,0\})$ is not a GRR of
`DihedralGroup 17`. -/
theorem not_isGRR_mulCayley_seventeen_endpoint :
    Nat.Prime 11 ∧ Nat.Prime 17 ∧ 11 < 17 ∧
      (9 : ℤ) ∈ Set.Ico 0 11 ∧ (8 : ℤ) ∈ Set.Ico 0 11 ∧ (0 : ℤ) ∈ Set.Ico 0 11 ∧
      (9 : ℤ) ≠ 8 ∧ (9 : ℤ) ≠ 0 ∧ (8 : ℤ) ≠ 0 ∧
      (3 * 9 - 2 * 8 : ℤ) ∈ Set.Icc 0 11 ∧
      (3 * 9 - 2 * 8 : ℤ) ≡ 0 [ZMOD 11] ∧
      ¬ ((3 * 9 - 2 * 8 : ℤ) ≡ 0 [ZMOD 17]) ∧
      ¬ (SimpleGraph.mulCayley
          ({sr (9 : ZMod 17), sr 8, sr 0} : Set (DihedralGroup 17))).IsGRR
          (DihedralGroup 17) := by
  have hnotGRR : ¬ (SimpleGraph.mulCayley
      ({sr (9 : ZMod 17), sr 8, sr 0} : Set (DihedralGroup 17))).IsGRR (DihedralGroup 17) :=
    not_isGRR_mulCayley_of_conj_sr 9 8 0 (by decide) (by decide) (by decide)
  simp only [Set.mem_Ico, Set.mem_Icc, hnotGRR, not_false_eq_true, and_true]
  decide

/-- Dihedral GRR inheritability counterexample when the interval bound $0 \le 3r - 2s < p_1$ is
omitted: for $p_1 = 11 < 13 = p_2$ and pairwise-distinct positive integers $(r, s, t) = (3, 9, 2)$
in $[1, 11)$, $3 \cdot 3 - 2 \cdot 9 = -9 \equiv 2 \pmod{11}$, yet
$3 \cdot 3 - 2 \cdot 9 \not\equiv 2 \pmod{13}$ and
$\mathrm{Cay}(D_{13}, \{\mathrm{sr}\,3, \mathrm{sr}\,9, \mathrm{sr}\,2\})$ is not a GRR of
`DihedralGroup 13`. -/
theorem not_isGRR_mulCayley_thirteen_unbounded :
    Nat.Prime 11 ∧ Nat.Prime 13 ∧ 11 < 13 ∧
      (3 : ℤ) ∈ Set.Ico 1 11 ∧ (9 : ℤ) ∈ Set.Ico 1 11 ∧ (2 : ℤ) ∈ Set.Ico 1 11 ∧
      (3 : ℤ) ≠ 9 ∧ (3 : ℤ) ≠ 2 ∧ (9 : ℤ) ≠ 2 ∧
      (3 * 3 - 2 * 9 : ℤ) ≡ 2 [ZMOD 11] ∧
      ¬ ((3 * 3 - 2 * 9 : ℤ) ≡ 2 [ZMOD 13]) ∧
      ¬ (SimpleGraph.mulCayley
          ({sr (3 : ZMod 13), sr 9, sr 2} : Set (DihedralGroup 13))).IsGRR
          (DihedralGroup 13) := by
  have hset : ({sr (3 : ZMod 13), sr 9, sr 2} : Set (DihedralGroup 13)) =
      {sr (3 : ZMod 13), sr 2, sr 9} := by
    ext g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hnotGRR : ¬ (SimpleGraph.mulCayley
      ({sr (3 : ZMod 13), sr 9, sr 2} : Set (DihedralGroup 13))).IsGRR (DihedralGroup 13) := by
    rw [hset]
    exact not_isGRR_mulCayley_of_conj_sr 3 2 9 (by decide) (by decide) (by decide)
  simp only [Set.mem_Ico, hnotGRR, not_false_eq_true, and_true]
  decide

/-! ### 3. Prime Parameter Inheritability and Corollary 3.2.1 -/

private lemma natAbs_sub_coprime_of_mem_Ico_of_prime {p : ℕ} {x y : ℤ} (hp : Nat.Prime p)
    (hx : x ∈ Set.Ico 0 (p : ℤ)) (hy : y ∈ Set.Ico 0 (p : ℤ)) (hxy : x ≠ y) :
    (x - y).natAbs.Coprime p := by
  have hpos : 0 < (x - y).natAbs := _root_.Int.natAbs_pos.mpr (sub_ne_zero.mpr hxy)
  have hlt : (x - y).natAbs < p := by
    rcases hx with ⟨hx0, hxp⟩
    rcases hy with ⟨hy0, hyp⟩
    omega
  exact Nat.coprime_comm.mpr <| hp.coprime_iff_not_dvd.mpr fun hdvd ↦
    not_le_of_gt hlt (Nat.le_of_dvd hpos hdvd)

/-- **Prime Parameter Inheritability**: if $p_1 < p_2$ are primes, $r, s, t \in [0, p_1)$ are
pairwise-distinct integers, $\alpha r - \beta s \equiv \gamma t \pmod{p_1}$, and both
$\alpha r - \beta s$ and $\gamma t$ lie in $[0, p_1)$, then pairwise difference coprimality holds
modulo both $p_1$ and $p_2$, $r, s, t \in [0, p_2)$, $\alpha r - \beta s = \gamma t$,
$\alpha r - \beta s \in [0, p_2)$, and $\alpha r - \beta s \equiv \gamma t \pmod{p_2}$. -/
theorem prime_inherit_coprime_and_modEq {p₁ p₂ : ℕ} {α β γ r s t : ℤ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hlt : p₁ < p₂)
    (hr : r ∈ Set.Ico 0 (p₁ : ℤ)) (hs : s ∈ Set.Ico 0 (p₁ : ℤ)) (ht : t ∈ Set.Ico 0 (p₁ : ℤ))
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hmod : α * r - β * s ≡ γ * t [ZMOD (p₁ : ℤ)])
    (hlhs : α * r - β * s ∈ Set.Ico 0 (p₁ : ℤ))
    (hrhs : γ * t ∈ Set.Ico 0 (p₁ : ℤ)) :
    (r - s).natAbs.Coprime p₁ ∧ (r - t).natAbs.Coprime p₁ ∧ (s - t).natAbs.Coprime p₁ ∧
      r ∈ Set.Ico 0 (p₂ : ℤ) ∧ s ∈ Set.Ico 0 (p₂ : ℤ) ∧ t ∈ Set.Ico 0 (p₂ : ℤ) ∧
      (r - s).natAbs.Coprime p₂ ∧ (r - t).natAbs.Coprime p₂ ∧ (s - t).natAbs.Coprime p₂ ∧
      α * r - β * s = γ * t ∧ α * r - β * s ∈ Set.Ico 0 (p₂ : ℤ) ∧
      α * r - β * s ≡ γ * t [ZMOD (p₂ : ℤ)] := by
  have hltZ : (p₁ : ℤ) < (p₂ : ℤ) := Nat.cast_lt.mpr hlt
  have hr₂ : r ∈ Set.Ico 0 (p₂ : ℤ) := ⟨hr.1, lt_trans hr.2 hltZ⟩
  have hs₂ : s ∈ Set.Ico 0 (p₂ : ℤ) := ⟨hs.1, lt_trans hs.2 hltZ⟩
  have ht₂ : t ∈ Set.Ico 0 (p₂ : ℤ) := ⟨ht.1, lt_trans ht.2 hltZ⟩
  obtain ⟨heq, hlhs₂, _, hmod₂⟩ := Int.mem_Ico_and_modEq_of_lt hltZ hmod hlhs hrhs
  exact ⟨natAbs_sub_coprime_of_mem_Ico_of_prime hp₁ hr hs hrs,
    natAbs_sub_coprime_of_mem_Ico_of_prime hp₁ hr ht hrt,
    natAbs_sub_coprime_of_mem_Ico_of_prime hp₁ hs ht hst,
    hr₂, hs₂, ht₂,
    natAbs_sub_coprime_of_mem_Ico_of_prime hp₂ hr₂ hs₂ hrs,
    natAbs_sub_coprime_of_mem_Ico_of_prime hp₂ hr₂ ht₂ hrt,
    natAbs_sub_coprime_of_mem_Ico_of_prime hp₂ hs₂ ht₂ hst,
    heq, hlhs₂, hmod₂⟩

/-- Specialization of `prime_inherit_coprime_and_modEq` to the dihedral GRR linear
congruence $3r - 2s \equiv t \pmod{p_1}$: since $\gamma = 1$, the bound $t \in [0, p_1)$
automatically supplies $\gamma t \in [0, p_1)$, so $3r - 2s \in [0, p_1)$ alone suffices to lift
all residue, coprimality, and congruence conditions to every prime $p_2 > p_1$. -/
theorem prime_inherit_three_mul_sub_two_mul {p₁ p₂ : ℕ} {r s t : ℤ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hlt : p₁ < p₂)
    (hr : r ∈ Set.Ico 0 (p₁ : ℤ)) (hs : s ∈ Set.Ico 0 (p₁ : ℤ)) (ht : t ∈ Set.Ico 0 (p₁ : ℤ))
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hmod : 3 * r - 2 * s ≡ t [ZMOD (p₁ : ℤ)])
    (hlhs : 3 * r - 2 * s ∈ Set.Ico 0 (p₁ : ℤ)) :
    (r - s).natAbs.Coprime p₁ ∧ (r - t).natAbs.Coprime p₁ ∧ (s - t).natAbs.Coprime p₁ ∧
      r ∈ Set.Ico 0 (p₂ : ℤ) ∧ s ∈ Set.Ico 0 (p₂ : ℤ) ∧ t ∈ Set.Ico 0 (p₂ : ℤ) ∧
      (r - s).natAbs.Coprime p₂ ∧ (r - t).natAbs.Coprime p₂ ∧ (s - t).natAbs.Coprime p₂ ∧
      3 * r - 2 * s = t ∧ 3 * r - 2 * s ∈ Set.Ico 0 (p₂ : ℤ) ∧
      3 * r - 2 * s ≡ t [ZMOD (p₂ : ℤ)] := by
  have hmod' : (3 : ℤ) * r - 2 * s ≡ 1 * t [ZMOD (p₁ : ℤ)] := by simpa only [one_mul] using hmod
  have hrhs' : (1 : ℤ) * t ∈ Set.Ico 0 (p₁ : ℤ) := by simpa only [one_mul] using ht
  simpa only [one_mul] using
    prime_inherit_coprime_and_modEq hp₁ hp₂ hlt hr hs ht hrs hrt hst hmod' hlhs hrhs'

private lemma odd_of_prime_of_five_lt {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p) : Odd p :=
  hp.odd_of_ne_two (by omega)

/-- **Corollary 3.2.1**: if $p_1 < p_2$ are primes with $7 < p_2$ (which
holds automatically whenever $7 \le p_1$), and pairwise-distinct integers $r, s, t \in [0, p_1)$
satisfy $3r - 2s \equiv t \pmod{p_1}$ and $3r - 2s \in [0, p_1)$, then the inherited cubic Cayley
graph $\mathrm{Cay}(D_{p_2}, \{a_2 b_2^r, a_2 b_2^s, a_2 b_2^t\})$ is a GRR of `DihedralGroup p₂`.
-/
theorem isGRR_mulCayley_dihedralTripleSet_of_prime_inherit {p₁ p₂ : ℕ} {r s t : ℤ}
    (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂) (hlt : p₁ < p₂) (hp₂7 : 7 < p₂)
    (hr : r ∈ Set.Ico 0 (p₁ : ℤ)) (hs : s ∈ Set.Ico 0 (p₁ : ℤ)) (ht : t ∈ Set.Ico 0 (p₁ : ℤ))
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hmod : 3 * r - 2 * s ≡ t [ZMOD (p₁ : ℤ)])
    (hlhs : 3 * r - 2 * s ∈ Set.Ico 0 (p₁ : ℤ)) :
    (SimpleGraph.mulCayley (dihedralTripleSet p₂ r s t)).IsGRR (DihedralGroup p₂) := by
  obtain ⟨_, _, _, _, _, _, hrs₂, hrt₂, hst₂, _, _, hmod₂⟩ :=
    prime_inherit_three_mul_sub_two_mul hp₁ hp₂ hlt hr hs ht hrs hrt hst hmod hlhs
  exact isGRR_mulCayley_dihedralTripleSet_of_three_mul_sub_two_mul
    (odd_of_prime_of_five_lt hp₂ (by omega)) hp₂7 hrs₂ hrt₂ hst₂ hmod₂

/-- **Figure 4**: inheriting $(r, s, t) = (3, 4, 1)$ from $p_1 = 11$ to
$p_2 = 13$ via Corollary 3.2.1 establishes that
$\mathrm{Cay}(D_{13}, \{ab^3, ab^4, ab\})$ is a GRR of `DihedralGroup 13`. -/
theorem isGRR_mulCayley_dihedralTripleSet_thirteen_three_four_one :
    (SimpleGraph.mulCayley (dihedralTripleSet 13 3 4 1)).IsGRR (DihedralGroup 13) :=
  isGRR_mulCayley_dihedralTripleSet_of_prime_inherit (p₁ := 11) (p₂ := 13)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [Set.mem_Ico]) (by simp [Set.mem_Ico]) (by simp [Set.mem_Ico])
    (by decide) (by decide) (by decide) (by decide) (by simp [Set.mem_Ico])

/-! ### 4. Closed-Form Inheritable Prime Families and Prime Table Verification -/

/-- Every prime $p > 3$ satisfies $p \equiv 1 \pmod 6$ or $p \equiv 5 \pmod 6$. -/
theorem prime_mod_six_eq_one_or_five {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun h ↦ by
    rcases hp.eq_one_or_self_of_dvd 2 h with h' | h' <;> omega
  have h3 : ¬ 3 ∣ p := fun h ↦ by
    rcases hp.eq_one_or_self_of_dvd 3 h with h' | h' <;> omega
  have hm2 : p % 2 ≠ 0 := fun h ↦ h2 (Nat.dvd_of_mod_eq_zero h)
  have hm3 : p % 3 ≠ 0 := fun h ↦ h3 (Nat.dvd_of_mod_eq_zero h)
  omega

/-- Closed-form integer parameter triple $(r, s, t)$ for prime-order dihedral GRRs:
* when $p \equiv 1 \pmod 6$ ($p = 6k + 1$), $(r, s, t) = ((p - 1)/3, (p - 1)/2, 0) = (2k, 3k, 0)$;
* otherwise ($p = 6k + 5$ for primes $p > 3$), $(r, s, t) = ((p - 2)/3, (p - 3)/2, 1) =
  (2k + 1, 3k + 1, 1)$. -/
def tableRowParams (p : ℕ) : ℤ × ℤ × ℤ :=
  if p % 6 = 1 then (((p : ℤ) - 1) / 3, ((p : ℤ) - 1) / 2, 0)
  else (((p : ℤ) - 2) / 3, ((p : ℤ) - 3) / 2, 1)

/-- Definitional unfolding of `tableRowParams`. -/
lemma tableRowParams_def (p : ℕ) :
    tableRowParams p =
      if p % 6 = 1 then (((p : ℤ) - 1) / 3, ((p : ℤ) - 1) / 2, 0)
      else (((p : ℤ) - 2) / 3, ((p : ℤ) - 3) / 2, 1) := by rfl

@[simp, grind =]
theorem tableRowParams_six_mul_add_one (k : ℕ) :
    tableRowParams (6 * k + 1) = (2 * (k : ℤ), 3 * (k : ℤ), 0) := by
  rw [tableRowParams_def, ite_eq_left (by omega)]
  simp only [Prod.mk.injEq, and_true]
  push_cast
  omega

@[simp, grind =]
theorem tableRowParams_six_mul_add_five (k : ℕ) :
    tableRowParams (6 * k + 5) = (2 * (k : ℤ) + 1, 3 * (k : ℤ) + 1, 1) := by
  rw [tableRowParams_def, ite_eq_right (by omega)]
  simp only [Prod.mk.injEq, and_true]
  push_cast
  omega

/-- At $p = 5$, `tableRowParams 5` equals $(1, 1, 1)$, showing that $5 < p$ is sharp
for pairwise distinctness of the three parameters. -/
theorem tableRowParams_five : tableRowParams 5 = (1, 1, 1) := by decide

/-- For every prime $p > 3$, `(r, s, t) = tableRowParams p` lies in $[0, p)^3$ and
satisfies the exact integer identity $3r - 2s = t$. -/
theorem tableRowParams_mem_Ico_and_eq_of_three_lt {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 < p) :
    (tableRowParams p).1 ∈ Set.Ico 0 (p : ℤ) ∧
      (tableRowParams p).2.1 ∈ Set.Ico 0 (p : ℤ) ∧
      (tableRowParams p).2.2 ∈ Set.Ico 0 (p : ℤ) ∧
      3 * (tableRowParams p).1 - 2 * (tableRowParams p).2.1 = (tableRowParams p).2.2 := by
  rcases prime_mod_six_eq_one_or_five hp hp3 with h1 | h5
  · obtain ⟨k, rfl⟩ : ∃ k, p = 6 * k + 1 := ⟨p / 6, by omega⟩
    clear h1
    simp only [tableRowParams_six_mul_add_one, Set.mem_Ico, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, p = 6 * k + 5 := ⟨p / 6, by omega⟩
    clear h5
    simp only [tableRowParams_six_mul_add_five, Set.mem_Ico, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    omega

/-- For every prime $p > 5$, `(r, s, t) = tableRowParams p` satisfies
$0 \le t < r < s < p$ (in particular $r, s, t \in [0, p)$ are pairwise distinct) and the exact
integer identity $3r - 2s = t$. -/
theorem tableRowParams_strictMono_and_eq_of_five_lt {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p) :
    0 ≤ (tableRowParams p).2.2 ∧
      (tableRowParams p).2.2 < (tableRowParams p).1 ∧
      (tableRowParams p).1 < (tableRowParams p).2.1 ∧
      (tableRowParams p).2.1 < (p : ℤ) ∧
      (tableRowParams p).1 ≠ (tableRowParams p).2.1 ∧
      (tableRowParams p).1 ≠ (tableRowParams p).2.2 ∧
      (tableRowParams p).2.1 ≠ (tableRowParams p).2.2 ∧
      3 * (tableRowParams p).1 - 2 * (tableRowParams p).2.1 = (tableRowParams p).2.2 := by
  rcases prime_mod_six_eq_one_or_five hp (by omega) with h1 | h5
  · obtain ⟨k, rfl⟩ : ∃ k, p = 6 * k + 1 := ⟨p / 6, by omega⟩
    clear h1
    simp only [tableRowParams_six_mul_add_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, p = 6 * k + 5 := ⟨p / 6, by omega⟩
    clear h5
    simp only [tableRowParams_six_mul_add_five, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    omega

/-- For every prime $p > 5$ and every prime $p_2 \ge p$, the closed-form triple
`(r, s, t) = tableRowParams p` satisfies all dihedral GRR hypotheses at $p_2$:
$p_2$ is odd with $5 < p_2$, $r, s, t \in [0, p_2)$, all pairwise differences are coprime to $p_2$,
and $3r - 2s \equiv t \pmod{p_2}$. -/
theorem tableRowParams_prime_inherit_of_le {p p₂ : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p)
    (hp₂ : Nat.Prime p₂) (hle : p ≤ p₂) :
    Odd p₂ ∧ 5 < p₂ ∧
      (tableRowParams p).1 ∈ Set.Ico 0 (p₂ : ℤ) ∧
      (tableRowParams p).2.1 ∈ Set.Ico 0 (p₂ : ℤ) ∧
      (tableRowParams p).2.2 ∈ Set.Ico 0 (p₂ : ℤ) ∧
      ((tableRowParams p).1 - (tableRowParams p).2.1).natAbs.Coprime p₂ ∧
      ((tableRowParams p).1 - (tableRowParams p).2.2).natAbs.Coprime p₂ ∧
      ((tableRowParams p).2.1 - (tableRowParams p).2.2).natAbs.Coprime p₂ ∧
      3 * (tableRowParams p).1 - 2 * (tableRowParams p).2.1 ≡
        (tableRowParams p).2.2 [ZMOD (p₂ : ℤ)] := by
  obtain ⟨ht0, htr, hrs_lt, hsp, hrs, hrt, hst, heq⟩ :=
    tableRowParams_strictMono_and_eq_of_five_lt hp hp5
  have hp₂5 : 5 < p₂ := lt_of_lt_of_le hp5 hle
  have hleZ : (p : ℤ) ≤ (p₂ : ℤ) := Nat.cast_le.mpr hle
  have hr₂ : (tableRowParams p).1 ∈ Set.Ico 0 (p₂ : ℤ) := ⟨by omega, by omega⟩
  have hs₂ : (tableRowParams p).2.1 ∈ Set.Ico 0 (p₂ : ℤ) := ⟨by omega, by omega⟩
  have ht₂ : (tableRowParams p).2.2 ∈ Set.Ico 0 (p₂ : ℤ) := ⟨ht0, by omega⟩
  exact ⟨odd_of_prime_of_five_lt hp₂ hp₂5, hp₂5, hr₂, hs₂, ht₂,
    natAbs_sub_coprime_of_mem_Ico_of_prime hp₂ hr₂ hs₂ hrs,
    natAbs_sub_coprime_of_mem_Ico_of_prime hp₂ hr₂ ht₂ hrt,
    natAbs_sub_coprime_of_mem_Ico_of_prime hp₂ hs₂ ht₂ hst,
    heq ▸ _root_.Int.ModEq.refl _⟩

/-- For every prime $p > 5$ and every prime $p_2 \ge p$ with $p_2 > 7$ (which holds for all
$p_2 \ge p$ once $p > 7$), the closed-form connecting set `dihedralTripleSet p₂ r s t` for
`(r, s, t) = tableRowParams p` produces a cubic GRR of `DihedralGroup p₂`. -/
theorem isGRR_mulCayley_tableRowParams_of_le {p p₂ : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p)
    (hp₂ : Nat.Prime p₂) (hle : p ≤ p₂) (hp₂7 : 7 < p₂) :
    (SimpleGraph.mulCayley
      (dihedralTripleSet p₂ (tableRowParams p).1 (tableRowParams p).2.1
        (tableRowParams p).2.2)).IsGRR (DihedralGroup p₂) := by
  obtain ⟨hodd, _, _, _, _, hrs, hrt, hst, hmod⟩ :=
    tableRowParams_prime_inherit_of_le hp hp5 hp₂ hle
  exact isGRR_mulCayley_dihedralTripleSet_of_three_mul_sub_two_mul hodd hp₂7 hrs hrt hst hmod

/-- The 22 explicit `(p, (r, s, t))` parameter rows for all primes $7 \le p < 100$ listed in the
table of primes up to $100$. -/
def sectionThreePrimeTable : List (ℕ × ℤ × ℤ × ℤ) :=
  [(7, 2, 3, 0), (11, 3, 4, 1), (13, 4, 6, 0), (17, 5, 7, 1), (19, 6, 9, 0),
   (23, 7, 10, 1), (29, 9, 13, 1), (31, 10, 15, 0), (37, 12, 18, 0), (41, 13, 19, 1),
   (43, 14, 21, 0), (47, 15, 22, 1), (53, 17, 25, 1), (59, 19, 28, 1), (61, 20, 30, 0),
   (67, 22, 33, 0), (71, 23, 34, 1), (73, 24, 36, 0), (79, 26, 39, 0), (83, 27, 40, 1),
   (89, 29, 43, 1), (97, 32, 48, 0)]

/-- Definitional unfolding of `sectionThreePrimeTable`. -/
lemma sectionThreePrimeTable_def :
    sectionThreePrimeTable =
      [(7, 2, 3, 0), (11, 3, 4, 1), (13, 4, 6, 0), (17, 5, 7, 1), (19, 6, 9, 0),
       (23, 7, 10, 1), (29, 9, 13, 1), (31, 10, 15, 0), (37, 12, 18, 0), (41, 13, 19, 1),
       (43, 14, 21, 0), (47, 15, 22, 1), (53, 17, 25, 1), (59, 19, 28, 1), (61, 20, 30, 0),
       (67, 22, 33, 0), (71, 23, 34, 1), (73, 24, 36, 0), (79, 26, 39, 0), (83, 27, 40, 1),
       (89, 29, 43, 1), (97, 32, 48, 0)] := by rfl

/-- `sectionThreePrimeTable` equals the image of `(p, tableRowParams p)` over all
primes $p$ with $5 < p < 100$. -/
theorem sectionThreePrimeTable_eq_map_filter :
    sectionThreePrimeTable =
      ((List.range 100).filter fun p ↦ decide (Nat.Prime p ∧ 5 < p)).map
        fun p ↦ (p, tableRowParams p) := by decide

/-- Complete characterization of `sectionThreePrimeTable`: an entry `(p, r, s, t)`
belongs to the 22-row table if and only if $p < 100$, $p$ is prime, $5 < p$, and
`tableRowParams p = (r, s, t)`. -/
@[simp, grind =]
theorem mem_sectionThreePrimeTable_iff {p : ℕ} {r s t : ℤ} :
    (p, r, s, t) ∈ sectionThreePrimeTable ↔
      p < 100 ∧ Nat.Prime p ∧ 5 < p ∧ tableRowParams p = (r, s, t) := by
  rw [sectionThreePrimeTable_eq_map_filter, List.mem_map]
  constructor
  · rintro ⟨q, hq, hEq⟩
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
    injection hEq with hqp hparams
    subst hqp
    exact ⟨hq.1, hq.2.1, hq.2.2, hparams⟩
  · rintro ⟨hp100, hp, hp5, hparams⟩
    refine ⟨p, ?_, congrArg (p, ·) hparams⟩
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hp100, hp, hp5⟩

/-- Every row `(p, r, s, t)` in `sectionThreePrimeTable` produces a cubic GRR
$\mathrm{Cay}(D_{p_2}, \{ab^r, ab^s, ab^t\})$ for every prime $p_2 \ge p$ satisfying $p_2 > 7$
(i.e., for all primes $p_2 \ge p$ when $p > 7$, and for all primes $p_2 > 7$ when $p = 7$, while
`not_isGRR_mulCayley_dihedralTripleSet_seven_two_three_zero` shows $p_2 = 7$ is excluded). -/
theorem isGRR_mulCayley_of_mem_sectionThreePrimeTable {p p₂ : ℕ} {r s t : ℤ}
    (hmem : (p, r, s, t) ∈ sectionThreePrimeTable) (hp₂ : Nat.Prime p₂)
    (hle : p ≤ p₂) (hp₂7 : 7 < p₂) :
    (SimpleGraph.mulCayley (dihedralTripleSet p₂ r s t)).IsGRR (DihedralGroup p₂) := by
  obtain ⟨_, hp, hp5, hparams⟩ := mem_sectionThreePrimeTable_iff.mp hmem
  have hr : (tableRowParams p).1 = r := congrArg Prod.fst hparams
  have hs : (tableRowParams p).2.1 = s := congrArg (fun x ↦ x.2.1) hparams
  have ht : (tableRowParams p).2.2 = t := congrArg (fun x ↦ x.2.2) hparams
  rw [← hr, ← hs, ← ht]
  exact isGRR_mulCayley_tableRowParams_of_le hp hp5 hp₂ hle hp₂7

/-- At $p = 11$, `tableRowParams 11` recovers $(3, 4, 1)$. -/
theorem tableRowParams_eleven : tableRowParams 11 = (3, 4, 1) := by decide

/-- At $p = 67$, `tableRowParams 67` recovers the numerical table columns $(22, 33, 0)$. -/
theorem tableRowParams_sixty_seven : tableRowParams 67 = (22, 33, 0) := by decide

/-- At $p = 67$, the parameter triple $(22, 33, 0)$ satisfies
$3 \cdot 22 - 2 \cdot 33 \equiv 0 \pmod{67}$, whereas replacing $s = 33$ by $38$ violates
$3 \cdot 22 - 2 \cdot 38 \equiv 0 \pmod{67}$. -/
theorem sixty_seven_table_row_modEq_and_typo_not_modEq :
    (3 * 22 - 2 * 33 : ℤ) ≡ 0 [ZMOD 67] ∧
      ¬ ((3 * 22 - 2 * 38 : ℤ) ≡ 0 [ZMOD 67]) := by decide

/-- No permutation $(r, s, t)$ of $[22, 38, 0]$ satisfies either $3r - 2s \equiv t \pmod{67}$ or
$3r + s \equiv 4t \pmod{67}$. -/
theorem not_modEq_of_perm_sixty_seven_typo {r s t : ℤ}
    (hperm : [r, s, t].Perm [22, 38, 0]) :
    ¬ (3 * r - 2 * s ≡ t [ZMOD 67]) ∧ ¬ (3 * r + s ≡ 4 * t [ZMOD 67]) := by
  have hr : r ∈ ([22, 38, 0] : List ℤ) := hperm.subset (by simp)
  have hs : s ∈ ([22, 38, 0] : List ℤ) := hperm.subset (by simp)
  have ht : t ∈ ([22, 38, 0] : List ℤ) := hperm.subset (by simp)
  have hsum : r + s + t = 60 := by
    have h := hperm.sum_eq
    simpa [List.sum_cons, add_assoc] using h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hs ht
  rcases hr with rfl | rfl | rfl <;>
    rcases hs with rfl | rfl | rfl <;>
    rcases ht with rfl | rfl | rfl <;>
    try omega
  all_goals decide

/-! ### 5. Concrete Infinite Prime-Order Families and Section 4 GRR Theorems -/

/-- For every prime $p > 5$ (including $p = 11$ and $p = 13$), the triple $(r, s, t) = (3, 4, 1)$
satisfies $p$ odd, $r, s, t \in [0, p)$, pairwise difference coprimality to $p$, and
$3 \cdot 3 - 2 \cdot 4 \equiv 1 \pmod p$. -/
theorem three_four_one_prime_params {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p) :
    Odd p ∧
      (3 : ℤ) ∈ Set.Ico 0 (p : ℤ) ∧ (4 : ℤ) ∈ Set.Ico 0 (p : ℤ) ∧ (1 : ℤ) ∈ Set.Ico 0 (p : ℤ) ∧
      ((3 : ℤ) - 4).natAbs.Coprime p ∧ ((3 : ℤ) - 1).natAbs.Coprime p ∧
      ((4 : ℤ) - 1).natAbs.Coprime p ∧
      (3 * 3 - 2 * 4 : ℤ) ∈ Set.Ico 0 (p : ℤ) ∧
      (3 * 3 - 2 * 4 : ℤ) ≡ 1 [ZMOD (p : ℤ)] := by
  have hp7 : 7 ≤ p := by
    by_contra hlt
    have hp6 : p = 6 := by omega
    exact absurd (hp6 ▸ hp) (by decide)
  have hr : (3 : ℤ) ∈ Set.Ico 0 (p : ℤ) := ⟨by omega, by omega⟩
  have hs : (4 : ℤ) ∈ Set.Ico 0 (p : ℤ) := ⟨by omega, by omega⟩
  have ht : (1 : ℤ) ∈ Set.Ico 0 (p : ℤ) := ⟨by omega, by omega⟩
  exact ⟨odd_of_prime_of_five_lt hp hp5, hr, hs, ht,
    natAbs_sub_coprime_of_mem_Ico_of_prime hp hr hs (by decide),
    natAbs_sub_coprime_of_mem_Ico_of_prime hp hr ht (by decide),
    natAbs_sub_coprime_of_mem_Ico_of_prime hp hs ht (by decide),
    ⟨by omega, by omega⟩, rfl⟩

/-- For every prime $p > 7$ (including $p = 11$ and $p = 13$), the connecting set
$\{ab, ab^3, ab^4\}$ produces a cubic GRR of `DihedralGroup p`. -/
theorem isGRR_mulCayley_dihedralTripleSet_three_four_one_of_prime {p : ℕ}
    (hp : Nat.Prime p) (hp7 : 7 < p) :
    (SimpleGraph.mulCayley (dihedralTripleSet p 3 4 1)).IsGRR (DihedralGroup p) := by
  obtain ⟨hodd, _, _, _, hrs, hrt, hst, _, hmod⟩ := three_four_one_prime_params hp (by omega)
  exact isGRR_mulCayley_dihedralTripleSet_of_three_mul_sub_two_mul hodd hp7 hrs hrt hst hmod

/-- For every prime $p > 5$ (in particular every prime $p > 11$), the triple $(r, s, t) = (2, 3, 0)$
corresponding to $\{a, ab^2, ab^3\}$ satisfies $p$ odd, $r, s, t \in [0, p)$, pairwise difference
coprimality to $p$, and $3 \cdot 2 - 2 \cdot 3 \equiv 0 \pmod p$. -/
theorem two_three_zero_prime_params {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 < p) :
    Odd p ∧
      (2 : ℤ) ∈ Set.Ico 0 (p : ℤ) ∧ (3 : ℤ) ∈ Set.Ico 0 (p : ℤ) ∧ (0 : ℤ) ∈ Set.Ico 0 (p : ℤ) ∧
      ((2 : ℤ) - 3).natAbs.Coprime p ∧ ((2 : ℤ) - 0).natAbs.Coprime p ∧
      ((3 : ℤ) - 0).natAbs.Coprime p ∧
      (3 * 2 - 2 * 3 : ℤ) ∈ Set.Ico 0 (p : ℤ) ∧
      (3 * 2 - 2 * 3 : ℤ) ≡ 0 [ZMOD (p : ℤ)] := by
  have h := tableRowParams_prime_inherit_of_le (p := 7) (p₂ := p) (by decide) (by decide) hp
    (by
      by_contra hlt
      have hp6 : p = 6 := by omega
      exact absurd (hp6 ▸ hp) (by decide))
  have h7 : tableRowParams 7 = (2, 3, 0) := by decide
  rw [h7] at h
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, ⟨by omega, by omega⟩, h.2.2.2.2.2.2.2.2⟩

/-- **Section 4 infinite family $\{a, ab^2, ab^3\}$**: for every prime $p > 7$ (in particular every
prime $p > 11$), $\mathrm{Cay}(D_p, \{ab^2, ab^3, a\})$ is a cubic GRR of `DihedralGroup p`. -/
theorem isGRR_mulCayley_dihedralTripleSet_two_three_zero_of_prime {p : ℕ}
    (hp : Nat.Prime p) (hp7 : 7 < p) :
    (SimpleGraph.mulCayley (dihedralTripleSet p 2 3 0)).IsGRR (DihedralGroup p) := by
  obtain ⟨hodd, _, _, _, hrs, hrt, hst, _, hmod⟩ := two_three_zero_prime_params hp (by omega)
  exact isGRR_mulCayley_dihedralTripleSet_of_three_mul_sub_two_mul hodd hp7 hrs hrt hst hmod

/-- For every prime $p > 11$, the triple $(r, s, t) = (4, 0, 3)$ corresponding to
$\{a, ab^3, ab^4\}$ satisfies $p$ odd, $5 < p$, $r, s, t \in [0, p)$, pairwise difference
coprimality to $p$, $3 \cdot 4 + 0 = 4 \cdot 3 = 12 \in [0, p)$, and
$3 \cdot 4 + 0 \equiv 4 \cdot 3 \pmod p$. -/
theorem four_zero_three_prime_params {p : ℕ} (hp : Nat.Prime p) (hp11 : 11 < p) :
    Odd p ∧ 5 < p ∧
      (4 : ℤ) ∈ Set.Ico 0 (p : ℤ) ∧ (0 : ℤ) ∈ Set.Ico 0 (p : ℤ) ∧ (3 : ℤ) ∈ Set.Ico 0 (p : ℤ) ∧
      ((4 : ℤ) - 0).natAbs.Coprime p ∧ ((4 : ℤ) - 3).natAbs.Coprime p ∧
      ((0 : ℤ) - 3).natAbs.Coprime p ∧
      (3 * 4 + 0 : ℤ) ∈ Set.Ico 0 (p : ℤ) ∧ (4 * 3 : ℤ) ∈ Set.Ico 0 (p : ℤ) ∧
      (3 * 4 + 0 : ℤ) ≡ 4 * 3 [ZMOD (p : ℤ)] := by
  have hp13 : 13 ≤ p := by
    by_contra hlt
    have hp12 : p = 12 := by omega
    exact absurd (hp12 ▸ hp) (by decide)
  have hp5 : 5 < p := by omega
  have hr : (4 : ℤ) ∈ Set.Ico 0 (p : ℤ) := ⟨by omega, by omega⟩
  have hs : (0 : ℤ) ∈ Set.Ico 0 (p : ℤ) := ⟨by omega, by omega⟩
  have ht : (3 : ℤ) ∈ Set.Ico 0 (p : ℤ) := ⟨by omega, by omega⟩
  exact ⟨odd_of_prime_of_five_lt hp hp5, hp5, hr, hs, ht,
    natAbs_sub_coprime_of_mem_Ico_of_prime hp hr hs (by decide),
    natAbs_sub_coprime_of_mem_Ico_of_prime hp hr ht (by decide),
    natAbs_sub_coprime_of_mem_Ico_of_prime hp hs ht (by decide),
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, rfl⟩

/-- **Section 4 infinite family $\{a, ab^3, ab^4\}$ (sharp prime range $p > 13$)**: for every
prime $p > 13$, $\mathrm{Cay}(D_p, \{ab^4, a, ab^3\})$ is a cubic GRR of `DihedralGroup p`. -/
theorem isGRR_mulCayley_dihedralTripleSet_four_zero_three_of_prime {p : ℕ}
    (hp : Nat.Prime p) (hp13 : 13 < p) :
    (SimpleGraph.mulCayley (dihedralTripleSet p 4 0 3)).IsGRR (DihedralGroup p) := by
  obtain ⟨hodd, hp5, _, _, _, hrs, hrt, hst, _, _, hmod⟩ :=
    four_zero_three_prime_params hp (by omega)
  exact isGRR_mulCayley_dihedralTripleSet_of_three_mul_add_eq_four_mul
    hodd hp5 (by omega) (by omega) hrs hrt hst hmod

/-- Sharpness counterexample for Section 4 at the prime $p = 13 > 11$: for $\{a, ab^3, ab^4\}$,
the affine automorphism $r(i) \mapsto r(3i)$, $sr(i) \mapsto sr(3i + 4)$ cyclically permutes
$\{a, ab^4, ab^3\}$ while fixing $1$, so $\mathrm{Cay}(D_{13}, \{a, ab^3, ab^4\})$ is not a GRR
of `DihedralGroup 13`. -/
theorem not_isGRR_mulCayley_dihedralTripleSet_thirteen_four_zero_three :
    ¬ (SimpleGraph.mulCayley (dihedralTripleSet 13 4 0 3)).IsGRR (DihedralGroup 13) := by
  let α := DihedralGroup.autOfAffine 13 ⟨Multiplicative.ofAdd (4 : ZMod 13), ⟨3, 9, by decide,
    by decide⟩⟩
  refine SimpleGraph.not_isGRR_mulCayley_of_mulAut_ne_one (α := α) ?_ ?_
  · intro heq
    have h := congrArg (fun f : MulAut (DihedralGroup 13) ↦ f (DihedralGroup.r 1)) heq
    dsimp only [α] at h
    rw [DihedralGroup.autOfAffine_r] at h
    exact absurd h (by decide)
  · intro g
    rcases g with i | i
    · dsimp only [α]
      rw [DihedralGroup.autOfAffine_r]
      simp only [mem_dihedralTripleSet_iff]
      revert i; decide
    · dsimp only [α]
      rw [DihedralGroup.autOfAffine_sr]
      simp only [mem_dihedralTripleSet_iff]
      revert i; decide

/-- At $p = 11$, $\{a, ab^3, ab^4\}$ also yields a GRR of `DihedralGroup 11` via the permutation
$(r, s, t) = (0, 4, 3)$ satisfying $3 \cdot 0 - 2 \cdot 4 \equiv 3 \pmod{11}$. -/
theorem isGRR_mulCayley_dihedralTripleSet_eleven_four_zero_three :
    (SimpleGraph.mulCayley (dihedralTripleSet 11 4 0 3)).IsGRR (DihedralGroup 11) := by
  have hset : dihedralTripleSet 11 4 0 3 = dihedralTripleSet 11 0 4 3 := by
    ext g
    simp only [mem_dihedralTripleSet_iff]
    tauto
  rw [hset]
  exact isGRR_mulCayley_dihedralTripleSet_of_three_mul_sub_two_mul
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Papers.arxiv_2401_02305

end
