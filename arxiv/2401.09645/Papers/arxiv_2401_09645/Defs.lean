module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fawaz Aseeri and Julian Kaspczyk, "The
   conjugacy diameters of non-abelian finite $p$-groups with cyclic maximal subgroups",
   arXiv:2401.09645 (v1), https://arxiv.org/abs/2401.09645. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.ConjugacyDiameter
public import PaperLib.GroupTheory.PGroup.OddCyclicMaximalExt

/-!
# Canonical Group Families, Classification, and Pairwise Non-Isomorphism

This module connects the $n$-indexed group families of Aseeri--Kaspczyk (`arXiv:2401.09645v1`,
Section 1.2) and the conjugation-ball preliminaries (Section 2, Definition 2.1 and Lemma 2.2) to
the canonical carriers `Group.conjBall`, `DihedralGroup`, `SemidihedralGroup`, `QuaternionGroup`,
and `ModularMaximalCyclicGroup` inside `namespace Papers.«arxiv-2401.09645»`:

1. **Conjugation-ball recalls** (Section 2, Definition 2.1 and Lemma 2.2):
   - `conjBallOf`, `conjBallOf_zero_and_mono`, `conjBallOf_mul`.
2. **Order-exponent-indexed group abbreviations**:
   - `SemidihedralGroupOfOrderTwoPow n` ($SD_n = \mathrm{SemidihedralGroup}\ (n - 4)$, order $2^n$
     for $n \ge 4$).
   - `QuaternionGroupOfOrderTwoPow n` ($Q_n = \mathrm{QuaternionGroup}\ (2^{n - 2})$, order $2^n$
     for $n \ge 3$).
   - `ModularGroupOfOrderPrimePow p n` ($M_n(p) = \mathrm{ModularMaximalCyclicGroup}\ p\ (n - 3)$,
     order $p^n$ for prime $p$ and $n \ge 3$).
3. **Classification and pairwise non-isomorphism**:
   - `nonempty_mulEquiv_of_card_cyclic_pred`: classification of non-abelian groups of order $p^n$
     containing a cyclic subgroup of order $p^{n - 1}$.
   - Pairwise non-isomorphism across $D_{2^n}$, $Q_n$, $SD_n$, and $M_n(p)$
     (`twoGroupCyclicMaximalFamily_pairwise_nonisomorphic`, individual separation theorems, and
     prime/exponent injectivity for $M_n(p)$).
   - `closure_pair_eq_top_of_prime_pow`: in a group of order $p^n$, an element $a$ of order
     $p^{n - 1}$ and any $b \notin \langle a \rangle$ generate the whole group.

## Main declarations

- `Papers.«arxiv-2401.09645».conjBallOf`,
  `Papers.«arxiv-2401.09645».conjBallOf_zero_and_mono`,
  `Papers.«arxiv-2401.09645».conjBallOf_mul`.
- `Papers.«arxiv-2401.09645».SemidihedralGroupOfOrderTwoPow`,
  `Papers.«arxiv-2401.09645».natCard_semidihedralGroupOfOrderTwoPow`,
  `Papers.«arxiv-2401.09645».QuaternionGroupOfOrderTwoPow`,
  `Papers.«arxiv-2401.09645».natCard_quaternionGroupOfOrderTwoPow`,
  `Papers.«arxiv-2401.09645».ModularGroupOfOrderPrimePow`,
  `Papers.«arxiv-2401.09645».natCard_modularGroupOfOrderPrimePow`.
- `Papers.«arxiv-2401.09645».nonempty_mulEquiv_of_card_cyclic_pred`,
  `Papers.«arxiv-2401.09645».not_nonempty_mulEquiv_dihedral_quaternion`,
  `Papers.«arxiv-2401.09645».not_nonempty_mulEquiv_dihedral_semidihedral`,
  `Papers.«arxiv-2401.09645».not_nonempty_mulEquiv_dihedral_modular`,
  `Papers.«arxiv-2401.09645».not_nonempty_mulEquiv_quaternion_semidihedral`,
  `Papers.«arxiv-2401.09645».not_nonempty_mulEquiv_quaternion_modular`,
  `Papers.«arxiv-2401.09645».not_nonempty_mulEquiv_semidihedral_modular`,
  `Papers.«arxiv-2401.09645».twoGroupCyclicMaximalFamily`,
  `Papers.«arxiv-2401.09645».twoGroupCyclicMaximalFamily_pairwise_nonisomorphic`,
  `Papers.«arxiv-2401.09645».nonempty_mulEquiv_modularGroupOfOrderPrimePow_iff`,
  `Papers.«arxiv-2401.09645».not_nonempty_mulEquiv_two_pow_modular_odd`,
  `Papers.«arxiv-2401.09645».closure_pair_eq_top_of_prime_pow`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1.1 (conjugation-invariant norms, `B_X(n)`, conjugacy word length, and conjugacy
  diameter) is formalized directly in
  `PaperLib.GroupTheory.GeometricGroupTheory.ConjugacyDiameter`.
- Section 2 Definition 2.1 (`\label{defbxn}`) and Lemma 2.2 (`\label{lemma2.3}`) —
  `conjBallOf`, `conjBallOf_zero_and_mono`, `conjBallOf_mul` (recalling `Group.conjBall` and
  `Group.conjBall_mul_conjBall`).
- Section 1.2 Definition 1.2 (i)–(iii) — `SemidihedralGroupOfOrderTwoPow`,
  `QuaternionGroupOfOrderTwoPow`, `ModularGroupOfOrderPrimePow`.
- Section 1.2 Theorem 1.3 and pairwise non-isomorphism remark —
  `nonempty_mulEquiv_of_card_cyclic_pred` and `twoGroupCyclicMaximalFamily_pairwise_nonisomorphic`.
-/

public section

namespace Papers.arxiv_2401_09645

open IsPGroup
open scoped Pointwise

/-! ### 0. Conjugation-Ball Recalls (Section 2, Definition 2.1 and Lemma 2.2) -/

/-- For a subset $X \subseteq G$ and $n \in \mathbb{N}$, $B_X(n)$ is the set of elements of $G$
expressible as a product of at most $n$ conjugates of elements of $X$ and their inverses
(`arXiv:2401.09645v1`, Section 2, Definition 2.1, `\label{defbxn}`). -/
abbrev conjBallOf {G : Type*} [Group G] (X : Set G) (n : ℕ) : Set G :=
  Group.conjBall X n

/-- Definitional unfolding of `conjBallOf`. -/
lemma conjBallOf_def {G : Type*} [Group G] (X : Set G) (n : ℕ) :
    conjBallOf X n = Group.conjBall X n := rfl

/-- Base case and monotonicity $\{1\} = B_X(0) \subseteq B_X(1) \subseteq \cdots$
(`arXiv:2401.09645v1`, Section 2, following Definition 2.1). -/
theorem conjBallOf_zero_and_mono {G : Type*} [Group G] (X : Set G) :
    conjBallOf X 0 = {1} ∧ ∀ ⦃m n : ℕ⦄, m ≤ n → conjBallOf X m ⊆ conjBallOf X n :=
  ⟨Group.conjBall_zero X, fun _ _ h ↦ Group.conjBall_mono_nat h⟩

/-- Product law for conjugation balls: $B_X(n) B_X(m) = B_X(n + m)$ for every subset
$X \subseteq G$ and $n, m \in \mathbb{N}$ (`arXiv:2401.09645v1`, Section 2, Lemma 2.2,
`\label{lemma2.3}`). -/
theorem conjBallOf_mul {G : Type*} [Group G] (X : Set G) (n m : ℕ) :
    conjBallOf X n * conjBallOf X m = conjBallOf X (n + m) :=
  Group.conjBall_mul_conjBall X n m

/-! ### 1. Order-Exponent-Indexed Canonical Group Families -/

/-- For $n \ge 4$, the semidihedral $2$-group $SD_n$ of order $2^n$, realized as
`SemidihedralGroup (n - 4)`. -/
abbrev SemidihedralGroupOfOrderTwoPow (n : ℕ) : Type :=
  SemidihedralGroup (n - 4)

/-- Definitional unfolding of `SemidihedralGroupOfOrderTwoPow`. -/
lemma semidihedralGroupOfOrderTwoPow_def (n : ℕ) :
    SemidihedralGroupOfOrderTwoPow n = SemidihedralGroup (n - 4) := rfl

/-- For every $n \ge 4$, the semidihedral group `SemidihedralGroupOfOrderTwoPow n` has cardinality
$2^n$. -/
theorem natCard_semidihedralGroupOfOrderTwoPow {n : ℕ} (hn : 4 ≤ n) :
    Nat.card (SemidihedralGroupOfOrderTwoPow n) = 2 ^ n := by
  rw [SemidihedralGroup.nat_card, show n - 4 + 4 = n by omega]

/-- Every `SemidihedralGroupOfOrderTwoPow n` is non-commutative. -/
theorem not_isMulCommutative_semidihedralGroupOfOrderTwoPow (n : ℕ) :
    ¬ IsMulCommutative (SemidihedralGroupOfOrderTwoPow n) :=
  SemidihedralGroup.not_isMulCommutative (n - 4)

/-- For $n \ge 3$, the generalized quaternion group $Q_n$ of order $2^n$, realized as
`QuaternionGroup (2 ^ (n - 2))`. -/
abbrev QuaternionGroupOfOrderTwoPow (n : ℕ) : Type :=
  QuaternionGroup (2 ^ (n - 2))

/-- Definitional unfolding of `QuaternionGroupOfOrderTwoPow`. -/
lemma quaternionGroupOfOrderTwoPow_def (n : ℕ) :
    QuaternionGroupOfOrderTwoPow n = QuaternionGroup (2 ^ (n - 2)) := rfl

/-- For every $n \ge 3$, the generalized quaternion group `QuaternionGroupOfOrderTwoPow n` has
cardinality $2^n$. -/
theorem natCard_quaternionGroupOfOrderTwoPow {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (QuaternionGroupOfOrderTwoPow n) = 2 ^ n := by
  rw [QuaternionGroup.nat_card_two_pow, show n - 2 + 2 = n by omega]

/-- For every $n \ge 3$, `QuaternionGroupOfOrderTwoPow n` is non-commutative. -/
theorem not_isMulCommutative_quaternionGroupOfOrderTwoPow {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsMulCommutative (QuaternionGroupOfOrderTwoPow n) := by
  rw [QuaternionGroup.commutative_iff]
  have hgt : 1 < 2 ^ (n - 2) := Nat.one_lt_two_pow (by omega)
  omega

/-- For a prime $p$ and $n \ge 3$, the modular $p$-group $M_n(p)$ of order $p^n$, realized as
`ModularMaximalCyclicGroup p (n - 3)`. -/
abbrev ModularGroupOfOrderPrimePow (p n : ℕ) : Type :=
  ModularMaximalCyclicGroup p (n - 3)

/-- Definitional unfolding of `ModularGroupOfOrderPrimePow`. -/
lemma modularGroupOfOrderPrimePow_def (p n : ℕ) :
    ModularGroupOfOrderPrimePow p n = ModularMaximalCyclicGroup p (n - 3) := rfl

/-- For all $p \in \mathbb{N}$ and $n \ge 3$, `ModularGroupOfOrderPrimePow p n` has cardinality
$p^n$. -/
theorem natCard_modularGroupOfOrderPrimePow {p n : ℕ} (hn : 3 ≤ n) :
    Nat.card (ModularGroupOfOrderPrimePow p n) = p ^ n := by
  rw [ModularMaximalCyclicGroup.nat_card, show n - 3 + 3 = n by omega]

/-- For every prime $p$ and $n \in \mathbb{N}$, `ModularGroupOfOrderPrimePow p n` is finite. -/
theorem finite_modularGroupOfOrderPrimePow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Finite (ModularGroupOfOrderPrimePow p n) :=
  ModularMaximalCyclicGroup.finite hp (n - 3)

/-- For every prime $p$ and $n \in \mathbb{N}$, `ModularGroupOfOrderPrimePow p n` is
non-commutative. -/
theorem not_isMulCommutative_modularGroupOfOrderPrimePow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ¬ IsMulCommutative (ModularGroupOfOrderPrimePow p n) :=
  ModularMaximalCyclicGroup.not_isMulCommutative hp (n - 3)

/-! ### 2. Classification, Pairwise Non-Isomorphism, and Maximal Generation -/

/-- **Classification of non-abelian finite $p$-groups with a cyclic subgroup of index $p$**:
let $P$ be a non-commutative group of order $p^n$ ($p$ prime) containing a cyclic subgroup $H$ of
order $p^{n - 1}$. Then:
- if $p = 2$ and $n = 3$, $P$ is isomorphic to `DihedralGroup 4` or
  `QuaternionGroupOfOrderTwoPow 3`;
- if $p = 2$ and $3 < n$, $P$ is isomorphic to `ModularGroupOfOrderPrimePow 2 n`,
  `DihedralGroup (2 ^ (n - 1))`, `QuaternionGroupOfOrderTwoPow n`, or
  `SemidihedralGroupOfOrderTwoPow n`;
- if $p$ is odd, $P$ is isomorphic to `ModularGroupOfOrderPrimePow p n`. -/
theorem nonempty_mulEquiv_of_card_cyclic_pred {P : Type*} [Group P] {p n : ℕ}
    (hp : p.Prime) (hcard : Nat.card P = p ^ n) (hnc : ¬ IsMulCommutative P)
    {H : Subgroup P} [IsCyclic H] (hcardH : Nat.card H = p ^ (n - 1)) :
    (p = 2 ∧ n = 3 →
      Nonempty (P ≃* DihedralGroup 4) ∨ Nonempty (P ≃* QuaternionGroupOfOrderTwoPow 3)) ∧
    (p = 2 ∧ 3 < n →
      Nonempty (P ≃* ModularGroupOfOrderPrimePow 2 n) ∨
        Nonempty (P ≃* DihedralGroup (2 ^ (n - 1))) ∨
        Nonempty (P ≃* QuaternionGroupOfOrderTwoPow n) ∨
        Nonempty (P ≃* SemidihedralGroupOfOrderTwoPow n)) ∧
    (Odd p → Nonempty (P ≃* ModularGroupOfOrderPrimePow p n)) := by
  have hn3 : 3 ≤ n := three_le_of_card_pow_not_isMulCommutative hp hcard hnc
  have hidx : H.index = p := by
    have hmul := H.card_mul_index
    rw [hcardH, hcard, show p ^ n = p ^ (n - 1) * p by rw [← pow_succ]; congr 1; omega] at hmul
    exact Nat.mul_left_cancel (pow_pos hp.pos _) hmul
  obtain ⟨-, h23, h2gt, hodd⟩ :=
    nonempty_mulEquiv_of_card_prime_pow_not_isMulCommutative_of_index_eq_prime hp hcard hnc hidx
  refine ⟨fun ⟨hp2, hn⟩ ↦ h23 hp2 hn, fun ⟨hp2, hn⟩ ↦ h2gt hp2 hn, fun hp_odd ↦ ?_⟩
  exact hodd (by rintro rfl; exact Nat.not_even_iff_odd.mpr hp_odd even_two)

/-- For every $n \ge 3$, `DihedralGroup (2 ^ (n - 1))` and `QuaternionGroupOfOrderTwoPow n` are not
isomorphic. -/
theorem not_nonempty_mulEquiv_dihedral_quaternion {n : ℕ} (hn : 3 ≤ n) :
    ¬ Nonempty (DihedralGroup (2 ^ (n - 1)) ≃* QuaternionGroupOfOrderTwoPow n) := by
  rintro ⟨e⟩
  have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
  have he' : QuaternionGroup (2 ^ (n - 2)) ≃* DihedralGroup (2 * 2 ^ (n - 2)) :=
    hpow ▸ e.symm
  exact QuaternionGroup.not_nonempty_mulEquiv_dihedralGroup (pow_ne_zero (n - 2) two_ne_zero) ⟨he'⟩

/-- For every $n \ge 4$, `DihedralGroup (2 ^ (n - 1))` and `SemidihedralGroupOfOrderTwoPow n` are
not isomorphic. -/
theorem not_nonempty_mulEquiv_dihedral_semidihedral {n : ℕ} (hn : 4 ≤ n) :
    ¬ Nonempty (DihedralGroup (2 ^ (n - 1)) ≃* SemidihedralGroupOfOrderTwoPow n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  exact SemidihedralGroup.not_nonempty_mulEquiv_dihedral_semidihedral k

/-- For every $n \ge 4$, `DihedralGroup (2 ^ (n - 1))` and `ModularGroupOfOrderPrimePow 2 n` are
not isomorphic. -/
theorem not_nonempty_mulEquiv_dihedral_modular {n : ℕ} (hn : 4 ≤ n) :
    ¬ Nonempty (DihedralGroup (2 ^ (n - 1)) ≃* ModularGroupOfOrderPrimePow 2 n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  exact SemidihedralGroup.not_nonempty_mulEquiv_dihedral_modular k

/-- For every $n \ge 4$, `QuaternionGroupOfOrderTwoPow n` and `SemidihedralGroupOfOrderTwoPow n` are
not isomorphic. -/
theorem not_nonempty_mulEquiv_quaternion_semidihedral {n : ℕ} (hn : 4 ≤ n) :
    ¬ Nonempty (QuaternionGroupOfOrderTwoPow n ≃* SemidihedralGroupOfOrderTwoPow n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  exact SemidihedralGroup.not_nonempty_mulEquiv_quaternion_semidihedral k

/-- For every $n \ge 4$, `QuaternionGroupOfOrderTwoPow n` and `ModularGroupOfOrderPrimePow 2 n` are
not isomorphic. -/
theorem not_nonempty_mulEquiv_quaternion_modular {n : ℕ} (hn : 4 ≤ n) :
    ¬ Nonempty (QuaternionGroupOfOrderTwoPow n ≃* ModularGroupOfOrderPrimePow 2 n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  exact SemidihedralGroup.not_nonempty_mulEquiv_quaternion_modular k

/-- For every $n \ge 4$, `SemidihedralGroupOfOrderTwoPow n` and `ModularGroupOfOrderPrimePow 2 n`
are not isomorphic. -/
theorem not_nonempty_mulEquiv_semidihedral_modular {n : ℕ} (hn : 4 ≤ n) :
    ¬ Nonempty (SemidihedralGroupOfOrderTwoPow n ≃* ModularGroupOfOrderPrimePow 2 n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  exact SemidihedralGroup.not_nonempty_mulEquiv_semidihedral_modular k

/-- `Fin 4`-indexed family enumerating the four non-abelian $2$-groups of order $2^n$ ($n \ge 4$)
with a cyclic maximal subgroup:
`0 ↦ DihedralGroup (2 ^ (n - 1))`, `1 ↦ QuaternionGroupOfOrderTwoPow n`,
`2 ↦ SemidihedralGroupOfOrderTwoPow n`, `3 ↦ ModularGroupOfOrderPrimePow 2 n`. -/
@[expose] def twoGroupCyclicMaximalFamily (n : ℕ) : Fin 4 → Type
  | ⟨0, _⟩ => DihedralGroup (2 ^ (n - 1))
  | ⟨1, _⟩ => QuaternionGroupOfOrderTwoPow n
  | ⟨2, _⟩ => SemidihedralGroupOfOrderTwoPow n
  | ⟨3, _⟩ => ModularGroupOfOrderPrimePow 2 n

/-- Canonical `Group` instance on each member of `twoGroupCyclicMaximalFamily n`. -/
instance instGroupTwoGroupCyclicMaximalFamily (n : ℕ) :
    (i : Fin 4) → Group (twoGroupCyclicMaximalFamily n i)
  | ⟨0, _⟩ => inferInstanceAs (Group (DihedralGroup (2 ^ (n - 1))))
  | ⟨1, _⟩ => inferInstanceAs (Group (QuaternionGroupOfOrderTwoPow n))
  | ⟨2, _⟩ => inferInstanceAs (Group (SemidihedralGroupOfOrderTwoPow n))
  | ⟨3, _⟩ => inferInstanceAs (Group (ModularGroupOfOrderPrimePow 2 n))

/-- For every $n \ge 4$, the four groups `DihedralGroup (2 ^ (n - 1))`,
`QuaternionGroupOfOrderTwoPow n`, `SemidihedralGroupOfOrderTwoPow n`, and
`ModularGroupOfOrderPrimePow 2 n` are pairwise non-isomorphic. -/
theorem twoGroupCyclicMaximalFamily_pairwise_nonisomorphic {n : ℕ} (hn : 4 ≤ n) :
    Pairwise fun i j : Fin 4 ↦
      ¬ Nonempty (twoGroupCyclicMaximalFamily n i ≃* twoGroupCyclicMaximalFamily n j)
  | ⟨0, _⟩, ⟨0, _⟩, hij, _ => hij rfl
  | ⟨0, _⟩, ⟨1, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_dihedral_quaternion (by omega) ⟨e⟩
  | ⟨0, _⟩, ⟨2, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_dihedral_semidihedral hn ⟨e⟩
  | ⟨0, _⟩, ⟨3, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_dihedral_modular hn ⟨e⟩
  | ⟨1, _⟩, ⟨0, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_dihedral_quaternion (by omega) ⟨e.symm⟩
  | ⟨1, _⟩, ⟨1, _⟩, hij, _ => hij rfl
  | ⟨1, _⟩, ⟨2, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_quaternion_semidihedral hn ⟨e⟩
  | ⟨1, _⟩, ⟨3, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_quaternion_modular hn ⟨e⟩
  | ⟨2, _⟩, ⟨0, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_dihedral_semidihedral hn ⟨e.symm⟩
  | ⟨2, _⟩, ⟨1, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_quaternion_semidihedral hn ⟨e.symm⟩
  | ⟨2, _⟩, ⟨2, _⟩, hij, _ => hij rfl
  | ⟨2, _⟩, ⟨3, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_semidihedral_modular hn ⟨e⟩
  | ⟨3, _⟩, ⟨0, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_dihedral_modular hn ⟨e.symm⟩
  | ⟨3, _⟩, ⟨1, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_quaternion_modular hn ⟨e.symm⟩
  | ⟨3, _⟩, ⟨2, _⟩, _, ⟨e⟩ => not_nonempty_mulEquiv_semidihedral_modular hn ⟨e.symm⟩
  | ⟨3, _⟩, ⟨3, _⟩, hij, _ => hij rfl

/-- Two modular $p$-groups `ModularGroupOfOrderPrimePow p m` and
`ModularGroupOfOrderPrimePow q n` ($p, q$ prime, $m, n \ge 3$) are isomorphic if and only if
$p = q$ and $m = n$. -/
theorem nonempty_mulEquiv_modularGroupOfOrderPrimePow_iff {p q m n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    Nonempty (ModularGroupOfOrderPrimePow p m ≃* ModularGroupOfOrderPrimePow q n) ↔
      p = q ∧ m = n := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨hpq, hmn⟩ ↦ ⟨hpq ▸ hmn ▸ MulEquiv.refl _⟩⟩
  have hcard : p ^ m = q ^ n := by
    have h := Nat.card_congr e.toEquiv
    rwa [natCard_modularGroupOfOrderPrimePow hm, natCard_modularGroupOfOrderPrimePow hn] at h
  have hp_dvd_qn : p ∣ q ^ n := hcard ▸ dvd_pow_self p (by omega)
  have hpq : p = q := ((hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hp_dvd_qn)).symm
  subst hpq
  exact ⟨rfl, Nat.pow_right_injective hp.two_le hcard⟩

/-- No group of $2$-power order $2^n$ ($n \ge 1$) is isomorphic to
`ModularGroupOfOrderPrimePow p m` for odd $p$ and $m \ge 3$. -/
theorem not_nonempty_mulEquiv_two_pow_modular_odd {G : Type*} [Group G] {p m n : ℕ}
    (hp_odd : Odd p) (hm : 3 ≤ m) (hn : 1 ≤ n) (hcard : Nat.card G = 2 ^ n) :
    ¬ Nonempty (G ≃* ModularGroupOfOrderPrimePow p m) := by
  rintro ⟨e⟩
  have heq : 2 ^ n = p ^ m := by
    rw [← hcard, Nat.card_congr e.toEquiv, natCard_modularGroupOfOrderPrimePow hm]
  have heven : Even (2 ^ n) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  rw [heq] at heven
  exact (Nat.not_even_iff_odd.mpr (Odd.pow hp_odd)) heven

/-- In a group $G$ of prime-power order $p^n$ ($n \ge 1$), an element $a$ of order $p^{n - 1}$ and
any element $b \notin \langle a \rangle$ together generate $G$. -/
theorem closure_pair_eq_top_of_prime_pow {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (hcard : Nat.card G = p ^ n) {a b : G} (ha : orderOf a = p ^ (n - 1))
    (hb : b ∉ Subgroup.zpowers a) :
    Subgroup.closure ({a, b} : Set G) = ⊤ := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero n hp.ne_zero)
  let _ : Fintype G := Fintype.ofFinite G
  let K : Subgroup G := Subgroup.closure ({a, b} : Set G)
  have hAK : Subgroup.zpowers a < K := lt_of_le_of_ne
    (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
    (fun heq ↦ hb (heq ▸ Subgroup.subset_closure (by simp)))
  have hcard_lt : Nat.card (Subgroup.zpowers a) < Nat.card K := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hAK)
  rw [Nat.card_zpowers, ha] at hcard_lt
  obtain ⟨k, hkn, hk⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ Subgroup.card_subgroup_dvd_card K)
  have hlt : n - 1 < k := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hk ▸ hcard_lt)
  exact Subgroup.eq_top_of_card_eq K (by rw [hk, show k = n by omega, hcard])

end Papers.arxiv_2401_09645

end
