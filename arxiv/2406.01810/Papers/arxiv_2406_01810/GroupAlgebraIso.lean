module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Czesław Bagiński, Kamil Zabielski, "The
   Modular Isomorphism Problem – the alternative perspective on counterexamples",
   arXiv:2406.01810 (v1), https://arxiv.org/abs/2406.01810, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107826. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.MonoidAlgebra.Jennings
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2406_01810.GroupAlgebraUnits

import TauCeti.Data.ZMod.Two
import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basis

/-!
# Group Algebra Isomorphisms and MIP $2$-Group Counterexamples

We formalize Lemma 4 (`\label{lem:group-in-group-algebra}`), Theorem 5, and Remark 6(i)–(ii)
(`\label{rem:last-remarkable}`) of Bagiński and Zabielski's alternative perspective on the
García-Lucas–del Río–Margolis counterexamples to the Modular Isomorphism Problem for $p = 2$,
building on the unified unit construction in `Papers.«arxiv-2406.01810».GroupAlgebraUnits`.

Over any field $F$ of characteristic $2$ and parameters $3 \le k \le m < n$, inside $F[H]$ we
construct $\beta = 1 + x(1 + z)$, prove $\beta^2 \in Z(F[H])$ and $\mathrm{ord}(\beta) = 2^m$
(refuting the literal printed $2^k$ order for $m > k$), and prove $\tilde{G} = \langle x, \beta
\rangle \cong G$ spans $F[H]$, yielding $F[G] \cong_F F[H]$. Specializing to $\mathbb{F}_2$
proves Theorem 5, and over $\mathbb{F}_2$ we also establish the general Remark 6(i) family
$\tilde{\beta} = \zeta + \tilde{x}(1 + z)$ and its Remark 6(ii) specialization $d^2 + z x [z, x](1 +
z)$ at $k = 3$.

## Main declarations

* `Papers.«arxiv-2406.01810».betaElem`, `Papers.«arxiv-2406.01810».betaUnit`,
  `Papers.«arxiv-2406.01810».tildeGroupG`: the unit $\beta = 1 + x(1 + z)$ and subgroup
  $\tilde{G} = \langle x, \beta \rangle \le (F[H])^\times$.
* `Papers.«arxiv-2406.01810».betaElem_sq_mem_center`, `Papers.«arxiv-2406.01810».orderOf_betaUnit`,
  `Papers.«arxiv-2406.01810».orderOf_betaUnit_ne_two_pow_k`,
  `Papers.«arxiv-2406.01810».counterexample_literal_lemma4_part1`: Lemma 4(i) and counterexamples
  refuting literal order $2^k$ when $m > k$.
* `Papers.«arxiv-2406.01810».nonempty_mulEquiv_tildeGroupG_groupG`,
  `Papers.«arxiv-2406.01810».span_tildeGroupG_eq_top`,
  `Papers.«arxiv-2406.01810».groupAlgebraAlgEquiv`: Lemma 4(ii) and $F[G] \cong_F F[H]$.
* `Papers.«arxiv-2406.01810».nonempty_algEquiv_zmod_two_groupG_groupH`,
  `Papers.«arxiv-2406.01810».groupG_groupH_mip_counterexample_zmod_two`,
  `Papers.«arxiv-2406.01810».exists_nonisomorphic_two_groups_algEquiv_zmod_two`: Theorem 5.
* `Papers.«arxiv-2406.01810».tildeBetaGroupG_mulEquiv_and_span`,
  `Papers.«arxiv-2406.01810».tildeBetaGroupAlgebraAlgEquiv`,
  `Papers.«arxiv-2406.01810».glmdrBeta`, `Papers.«arxiv-2406.01810».glmdrGroupG`,
  `Papers.«arxiv-2406.01810».glmdrGroupG_mulEquiv_and_span`,
  `Papers.«arxiv-2406.01810».glmdrGroupAlgebraAlgEquiv`: Remark 6(i)–(ii).

## Source correspondence

* `main.tex` (`arXiv:2406.01810v1`):
  * `\label{lem:group-in-group-algebra}` (i)–(ii) (lines 255–309): `betaElem`, `betaUnit`,
    `betaElem_sq_mem_center`, `orderOf_betaUnit`, `nonempty_mulEquiv_tildeGroupG_groupG`,
    `span_tildeGroupG_eq_top`, `groupAlgebraAlgEquiv`.
  * Theorem 5 (lines 314–318): `nonempty_algEquiv_zmod_two_groupG_groupH`,
    `groupG_groupH_mip_counterexample_zmod_two`,
    `exists_nonisomorphic_two_groups_algEquiv_zmod_two`.
  * `\label{rem:last-remarkable}` (i)–(ii) (lines 320–325): `tildeBetaGroupG_mulEquiv_and_span`,
    `tildeBetaGroupAlgebraAlgEquiv`, `glmdrBeta`, `glmdrGroupG_mulEquiv_and_span`.

## Formalization notes

* `\label{lem:group-in-group-algebra}` (i) (`arXiv:2406.01810v1`, line 259): states that $\beta$
  has order $2^k$, whereas lines 279–284 compute $\beta^{2^{m-1}} \ne 1$ and $\beta^{2^m} = 1$, so
  the true order is $2^m$ (`orderOf_betaUnit`), refuted for $3 \le k < m < n$ by
  `orderOf_betaUnit_ne_two_pow_k` and `counterexample_literal_lemma4_part1`.
-/

public section

open Subgroup
open scoped commutatorElement

namespace Papers.arxiv_2406_01810

/-! ### 1. Definitions for Lemma 4 and Remark 6(ii) -/

section Definitions

/-- The element $\beta = 1 + x(1 + z)$ in the group algebra $F[H]$. -/
noncomputable def betaElem (F : Type*) [CommSemiring F] (k m n : ℕ) :
    MonoidAlgebra F ↥(groupH k m n) :=
  1 + MonoidAlgebra.single (xH k m n) 1 * (1 + MonoidAlgebra.single (zH k m n) 1)

/-- Unfolding equation for `betaElem`. -/
theorem betaElem_def (F : Type*) [CommSemiring F] (k m n : ℕ) :
    betaElem F k m n =
      1 + MonoidAlgebra.single (xH k m n) 1 * (1 + MonoidAlgebra.single (zH k m n) 1) := by rfl

/-- Over a commutative ring of characteristic $2$, `betaElem` has augmentation $1$. -/
theorem augmentation_betaElem (F : Type*) [CommRing F] [CharP F 2] (k m n : ℕ) :
    MonoidAlgebra.augmentation F ↥(groupH k m n) (betaElem F k m n) = 1 := by
  have h11 : (1 : F) + 1 = 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add]; exact CharP.cast_eq_zero F 2
  simp [betaElem, h11]

/-- Over any field $F$ of characteristic $2$, `betaElem F k m n` is a unit of $F[H]$. -/
theorem isUnit_betaElem (F : Type*) [Field F] [CharP F 2] (k m n : ℕ) :
    IsUnit (betaElem F k m n) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [MonoidAlgebra.isUnit_iff_augmentation_ne_zero (isPGroup_groupH k m n), augmentation_betaElem]
  exact one_ne_zero

/-- The normalized unit $\beta \in (F[H])^\times$ corresponding to `betaElem`. -/
noncomputable def betaUnit (F : Type*) [Field F] [CharP F 2] (k m n : ℕ) :
    (MonoidAlgebra F ↥(groupH k m n))ˣ :=
  (isUnit_betaElem F k m n).unit

/-- Coercion of `betaUnit` to `MonoidAlgebra F ↥(groupH k m n)`. -/
@[simp] theorem coe_betaUnit (F : Type*) [Field F] [CharP F 2] (k m n : ℕ) :
    ((betaUnit F k m n : (MonoidAlgebra F ↥(groupH k m n))ˣ) :
      MonoidAlgebra F ↥(groupH k m n)) = betaElem F k m n :=
  (isUnit_betaElem F k m n).unit_spec

/-- The unit subgroup $\tilde{G} = \langle x, \beta \rangle \le (F[H])^\times$. -/
noncomputable def tildeGroupG (F : Type*) [Field F] [CharP F 2] (k m n : ℕ) :
    Subgroup (MonoidAlgebra F ↥(groupH k m n))ˣ :=
  Subgroup.closure {xUnit F k m n, betaUnit F k m n}

/-- Unfolding equation for `tildeGroupG`. -/
theorem tildeGroupG_def (F : Type*) [Field F] [CharP F 2] (k m n : ℕ) :
    tildeGroupG F k m n = Subgroup.closure {xUnit F k m n, betaUnit F k m n} := by rfl

/-- The Remark 6(ii) element $\tilde{x} = z x [z, x] \in H$ at $k = 3$. -/
def glmdrX (m n : ℕ) : ↥(groupH 3 m n) := zH 3 m n * xH 3 m n * ⁅zH 3 m n, xH 3 m n⁆

/-- Unfolding equation for `glmdrX`. -/
theorem glmdrX_def (m n : ℕ) : glmdrX m n = zH 3 m n * xH 3 m n * ⁅zH 3 m n, xH 3 m n⁆ := by rfl

/-- The García-Lucas–del Río–Margolis element $d^2 + z x [z, x](1 + z) \in \mathbb{F}_2[H]$ at
$k = 3$ from Remark 6(ii). -/
noncomputable def glmdrBeta (m n : ℕ) : MonoidAlgebra (ZMod 2) ↥(groupH 3 m n) :=
  MonoidAlgebra.single (dSqH 3 m n) 1 +
    MonoidAlgebra.single (glmdrX m n) 1 * (1 + MonoidAlgebra.single (zH 3 m n) 1)

/-- Unfolding equation for `glmdrBeta`. -/
theorem glmdrBeta_def (m n : ℕ) : glmdrBeta m n = MonoidAlgebra.single (dSqH 3 m n) 1 +
    MonoidAlgebra.single (glmdrX m n) 1 * (1 + MonoidAlgebra.single (zH 3 m n) 1) := by rfl

/-- `glmdrBeta m n` coincides with `tildeBetaElem (dSqUnit (ZMod 2) 3 m n) (glmdrX m n)`. -/
theorem glmdrBeta_eq_tildeBetaElem (m n : ℕ) :
    glmdrBeta m n = tildeBetaElem (dSqUnit (ZMod 2) 3 m n) (glmdrX m n) := by
  rw [glmdrBeta_def, tildeBetaElem_def, coe_dSqUnit]

/-- `glmdrBeta m n` is a unit of $\mathbb{F}_2[H]$. -/
theorem isUnit_glmdrBeta (m n : ℕ) : IsUnit (glmdrBeta m n) := by
  rw [glmdrBeta_eq_tildeBetaElem]
  exact isUnit_tildeBetaElem (dSqUnit (ZMod 2) 3 m n) (glmdrX m n)

/-- The unit corresponding to `glmdrBeta m n`. -/
noncomputable def glmdrBetaUnit (m n : ℕ) : (MonoidAlgebra (ZMod 2) ↥(groupH 3 m n))ˣ :=
  (isUnit_glmdrBeta m n).unit

/-- Coercion of `glmdrBetaUnit` to `MonoidAlgebra (ZMod 2) ↥(groupH 3 m n)`. -/
@[simp] theorem coe_glmdrBetaUnit (m n : ℕ) :
    ((glmdrBetaUnit m n : (MonoidAlgebra (ZMod 2) ↥(groupH 3 m n))ˣ) :
      MonoidAlgebra (ZMod 2) ↥(groupH 3 m n)) = glmdrBeta m n :=
  (isUnit_glmdrBeta m n).unit_spec

/-- The García-Lucas–del Río–Margolis subgroup $\langle x, d^2 + z x [z, x](1 + z) \rangle \le
(\mathbb{F}_2[H])^\times$ at $k = 3$. -/
noncomputable def glmdrGroupG (m n : ℕ) : Subgroup (MonoidAlgebra (ZMod 2) ↥(groupH 3 m n))ˣ :=
  Subgroup.closure {xUnit (ZMod 2) 3 m n, glmdrBetaUnit m n}

/-- Unfolding equation for `glmdrGroupG`. -/
theorem glmdrGroupG_def (m n : ℕ) :
    glmdrGroupG m n = Subgroup.closure {xUnit (ZMod 2) 3 m n, glmdrBetaUnit m n} := by rfl

end Definitions

/-! ### 2. Lemma 4: Central Square, Order, Counterexample, Subgroup Isomorphism, and Span -/

section Lemma4

private lemma betaElem_eq_tildeBetaElem_one (F : Type*) [CommSemiring F] (k m n : ℕ) :
    betaElem F k m n =
      tildeBetaElem (1 : (MonoidAlgebra F ↥(groupH k m n))ˣ) (xH k m n) := by
  rw [betaElem_def, tildeBetaElem_def, Units.val_one]

private lemma betaUnit_eq_tildeBetaUnit_one (F : Type*) [Field F] [CharP F 2] (k m n : ℕ) :
    betaUnit F k m n = tildeBetaUnit (1 : (MonoidAlgebra F ↥(groupH k m n))ˣ) (xH k m n) :=
  Units.ext (by simp [betaElem_eq_tildeBetaElem_one])

private lemma tildeGroupG_eq_tildeBetaGroupG_one (F : Type*) [Field F] [CharP F 2] (k m n : ℕ) :
    tildeGroupG F k m n = tildeBetaGroupG (1 : (MonoidAlgebra F ↥(groupH k m n))ˣ) (xH k m n) := by
  rw [tildeGroupG_def, tildeBetaGroupG_def, betaUnit_eq_tildeBetaUnit_one]

/-- **Lemma 4(i), central square** (`\label{lem:group-in-group-algebra}` (i)):
over any field $F$ of characteristic $2$, $\beta^2 \in Z(F[H])$. -/
theorem betaElem_sq_mem_center (F : Type*) [Field F] [CharP F 2] (k m n : ℕ) :
    betaElem F k m n ^ 2 ∈ Subalgebra.center F (MonoidAlgebra F ↥(groupH k m n)) := by
  rw [betaElem_eq_tildeBetaElem_one]
  exact tildeBetaElem_sq_mem_center_of_conj
    (by simp [(Subalgebra.center F (MonoidAlgebra F ↥(groupH k m n))).one_mem])
    rfl (xH_sq_mem_center k m n)

/-- Coerced unit form of `betaElem_sq_mem_center`: $(\beta^2 : F[H]) \in Z(F[H])$. -/
theorem coe_betaUnit_sq_mem_center (F : Type*) [Field F] [CharP F 2] (k m n : ℕ) :
    ((betaUnit F k m n ^ 2 : (MonoidAlgebra F ↥(groupH k m n))ˣ) :
      MonoidAlgebra F ↥(groupH k m n)) ∈
      Subalgebra.center F (MonoidAlgebra F ↥(groupH k m n)) := by
  simpa using betaElem_sq_mem_center F k m n

/-- **Lemma 4(i), repaired order** (`\label{lem:group-in-group-algebra}` (i)):
for $3 \le k \le m < n$ and any field $F$ of characteristic $2$, the unit $\beta$ has
multiplicative order $2^m$ in $(F[H])^\times$. -/
theorem orderOf_betaUnit (F : Type*) [Field F] [CharP F 2] {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) : orderOf (betaUnit F k m n) = 2 ^ m := by
  rw [betaUnit_eq_tildeBetaUnit_one]
  exact orderOf_tildeBetaUnit_of_pow hk hmk hnm
    (by simp [(Subalgebra.center F (MonoidAlgebra F ↥(groupH k m n))).one_mem]) (one_pow _)
    (xH_conj_zH_ne (by omega))

/-- Specialization of `orderOf_betaUnit` at $m = k$: $\mathrm{orderOf}(\beta) = 2^k$. -/
theorem orderOf_betaUnit_eq_two_pow_k (F : Type*) [Field F] [CharP F 2] {k n : ℕ}
    (hk : 3 ≤ k) (hnk : k < n) : orderOf (betaUnit F k k n) = 2 ^ k :=
  orderOf_betaUnit F hk le_rfl hnk

/-- **Refutation of literal Lemma 4(i) for $m > k$**: whenever $3 \le k < m < n$, the unit $\beta$
has order $2^m \ne 2^k$. -/
theorem orderOf_betaUnit_ne_two_pow_k (F : Type*) [Field F] [CharP F 2] {k m n : ℕ}
    (hk : 3 ≤ k) (hkm : k < m) (hnm : m < n) : orderOf (betaUnit F k m n) ≠ 2 ^ k := by
  rw [orderOf_betaUnit F hk hkm.le hnm]
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hkm).ne'

/-- **Concrete counterexample to literal Lemma 4(i)** at $(k, m, n) = (3, 4, 5)$ over
$\mathbb{F}_2$: $\beta$ has order $16 \ne 2^3 = 8$. -/
theorem counterexample_literal_lemma4_part1 :
    orderOf (betaUnit (ZMod 2) 3 4 5) = 16 ∧ orderOf (betaUnit (ZMod 2) 3 4 5) ≠ 2 ^ 3 := by
  have h16 : orderOf (betaUnit (ZMod 2) 3 4 5) = 16 := by
    simpa using orderOf_betaUnit (ZMod 2) (k := 3) (m := 4) (n := 5)
      (by decide) (by decide) (by decide)
  exact ⟨h16, by rw [h16]; decide⟩

/-- **Lemma 4(ii), subgroup isomorphism** (`\label{lem:group-in-group-algebra}` (ii)):
for $3 \le k \le m < n$ and any field $F$ of characteristic $2$,
$\tilde{G} = \langle x, \beta \rangle$ is isomorphic to $G$. -/
theorem nonempty_mulEquiv_tildeGroupG_groupG (F : Type*) [Field F] [CharP F 2] {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    Nonempty (↥(tildeGroupG F k m n) ≃* ↥(groupG k m n)) := by
  rw [tildeGroupG_eq_tildeBetaGroupG_one]
  exact nonempty_mulEquiv_tildeBetaGroupG_of_pow hk hmk hnm
    (by simp [(Subalgebra.center F (MonoidAlgebra F ↥(groupH k m n))).one_mem])
    (by simp) (one_pow _) (xH_conj_zH_ne (by omega))

/-- **Lemma 4(ii), Jennings spanning** (`\label{lem:group-in-group-algebra}` (ii)):
over any field $F$ of characteristic $2$, the subgroup $\tilde{G} = \langle x, \beta \rangle$ spans
$F[H]$ as an $F$-vector space. -/
theorem span_tildeGroupG_eq_top (F : Type*) [Field F] [CharP F 2] (k m n : ℕ) :
    Submodule.span F
      ((Units.val : (MonoidAlgebra F ↥(groupH k m n))ˣ → MonoidAlgebra F ↥(groupH k m n)) ''
        (tildeGroupG F k m n : Set (MonoidAlgebra F ↥(groupH k m n))ˣ)) = ⊤ := by
  rw [tildeGroupG_eq_tildeBetaGroupG_one]; exact span_tildeBetaGroupG_of_mem_sq (by simp) _

/-- **Induced $F$-algebra isomorphism $F[G] \cong_F F[H]$** from Lemma 4(ii) for any field $F$ of
characteristic $2$ and $3 \le k \le m < n$. -/
noncomputable def groupAlgebraAlgEquiv (F : Type*) [Field F] [CharP F 2] {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    MonoidAlgebra F ↥(groupG k m n) ≃ₐ[F] MonoidAlgebra F ↥(groupH k m n) :=
  algEquivOfMulEquivAndSpan hk hmk hnm
    (Classical.choice (nonempty_mulEquiv_tildeGroupG_groupG F hk hmk hnm))
    (span_tildeGroupG_eq_top F k m n)

end Lemma4

/-! ### 3. Theorem 5: Non-Isomorphic $2$-Groups with Isomorphic $\mathbb{F}_2$-Group Algebras -/

section Theorem5

/-- **Theorem 5 (concrete $\mathbb{F}_2$-algebra isomorphism)**: for $3 \le k \le m < n$, the
group algebras $\mathbb{F}_2[G]$ and $\mathbb{F}_2[H]$ are isomorphic as $\mathbb{F}_2$-algebras. -/
theorem nonempty_algEquiv_zmod_two_groupG_groupH {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    Nonempty (MonoidAlgebra (ZMod 2) ↥(groupG k m n) ≃ₐ[ZMod 2]
      MonoidAlgebra (ZMod 2) ↥(groupH k m n)) :=
  ⟨groupAlgebraAlgEquiv (ZMod 2) hk hmk hnm⟩

/-- **Theorem 5 (full invariant package on `groupG` and `groupH`)**: for $3 \le k \le m < n$,
`groupG k m n` and `groupH k m n` are non-isomorphic finite $2$-groups of order $2^{m+n+k-1}$ with
cyclic commutator subgroups of order $2^{k-1}$ and isomorphic $\mathbb{F}_2$-group algebras. -/
theorem groupG_groupH_mip_counterexample_zmod_two {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    IsPGroup 2 ↥(groupG k m n) ∧ IsPGroup 2 ↥(groupH k m n) ∧
      IsEmpty (↥(groupG k m n) ≃* ↥(groupH k m n)) ∧
      Nat.card ↥(groupG k m n) = 2 ^ (m + n + k - 1) ∧
      Nat.card ↥(groupH k m n) = 2 ^ (m + n + k - 1) ∧
      IsCyclic ↥(commutator ↥(groupG k m n)) ∧
      Nat.card ↥(commutator ↥(groupG k m n)) = 2 ^ (k - 1) ∧
      IsCyclic ↥(commutator ↥(groupH k m n)) ∧
      Nat.card ↥(commutator ↥(groupH k m n)) = 2 ^ (k - 1) ∧
      Nonempty (MonoidAlgebra (ZMod 2) ↥(groupG k m n) ≃ₐ[ZMod 2]
        MonoidAlgebra (ZMod 2) ↥(groupH k m n)) := by
  have hord : n + m + k - 1 = m + n + k - 1 := by omega
  exact ⟨isPGroup_groupG k m n, isPGroup_groupH k m n,
    isEmpty_mulEquiv_groupG_groupH hk hmk hnm,
    (natCard_groupG hk hmk hnm).trans (by rw [hord]),
    (natCard_groupH hk hmk hnm).trans (by rw [hord]),
    isCyclic_commutator_groupG k m n, natCard_commutator_groupG hk,
    isCyclic_commutator_groupH k m n, natCard_commutator_groupH hk,
    nonempty_algEquiv_zmod_two_groupG_groupH hk hmk hnm⟩

/-- **Theorem 5** (`main.tex`, lines 314–318): for every $m, n, k$ with $n > m \ge k \ge 3$, there
exist non-isomorphic finite $2$-groups $G$ and $H$ of order $2^{m+n+k-1}$ with cyclic commutator
subgroups of order $2^{k-1}$ whose group algebras over $\mathbb{F}_2$ are isomorphic. -/
theorem exists_nonisomorphic_two_groups_algEquiv_zmod_two {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    ∃ G H : Type, ∃ (_ : Group G) (_ : Group H) (_ : Finite G) (_ : Finite H),
      IsPGroup 2 G ∧ IsPGroup 2 H ∧ IsEmpty (G ≃* H) ∧
        Nat.card G = 2 ^ (m + n + k - 1) ∧ Nat.card H = 2 ^ (m + n + k - 1) ∧
        IsCyclic ↥(commutator G) ∧ Nat.card ↥(commutator G) = 2 ^ (k - 1) ∧
        IsCyclic ↥(commutator H) ∧ Nat.card ↥(commutator H) = 2 ^ (k - 1) ∧
        Nonempty (MonoidAlgebra (ZMod 2) G ≃ₐ[ZMod 2] MonoidAlgebra (ZMod 2) H) :=
  ⟨↥(groupG k m n), ↥(groupH k m n), inferInstance, inferInstance, inferInstance, inferInstance,
    groupG_groupH_mip_counterexample_zmod_two hk hmk hnm⟩

end Theorem5

/-! ### 4. Remark 6(i)–(ii): General $\tilde{\beta}$ and García-Lucas–del Río–Margolis Case -/

section Remark6

private lemma augmentation_unit_zmod_two {k m n : ℕ}
    (u : (MonoidAlgebra (ZMod 2) ↥(groupH k m n))ˣ) :
    MonoidAlgebra.augmentation (ZMod 2) ↥(groupH k m n) u = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne := (MonoidAlgebra.isUnit_iff_augmentation_ne_zero (isPGroup_groupH k m n) _).mp u.isUnit
  generalize MonoidAlgebra.augmentation (ZMod 2) ↥(groupH k m n) u = c at hne ⊢
  revert c; decide

private lemma unit_zmod_two_pow_two_pow_sub_one {k m n : ℕ} (hm : 1 ≤ m)
    (ζ : (MonoidAlgebra (ZMod 2) ↥(groupH k m n))ˣ) (hζ_ord : orderOf ζ < 2 ^ m) :
    ζ ^ (2 ^ (m - 1)) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨M, hM⟩ := MonoidAlgebra.augmentationIdeal_pow_eq_bot_of_isPGroup (ZMod 2)
    ↥(groupH k m n) (isPGroup_groupH k m n)
  have hker : (ζ : MonoidAlgebra (ZMod 2) ↥(groupH k m n)) - 1 ∈
      RingHom.ker (MonoidAlgebra.augmentation (ZMod 2) ↥(groupH k m n)) := by
    rw [RingHom.mem_ker, map_sub, augmentation_unit_zmod_two, map_one, sub_self]
  have hpow0 : ((ζ : MonoidAlgebra (ZMod 2) ↥(groupH k m n)) - 1) ^ (2 ^ M) = 0 := by
    rw [← Ideal.mem_bot, ← hM]
    exact Ideal.pow_le_pow_right Nat.lt_two_pow_self.le (Ideal.pow_mem_pow hker (2 ^ M))
  have h2eq0 : (2 : MonoidAlgebra (ZMod 2) ↥(groupH k m n)) = 0 := by
    change ((2 : ℕ) : MonoidAlgebra (ZMod 2) ↥(groupH k m n)) = 0
    rw [← map_natCast (algebraMap (ZMod 2) (MonoidAlgebra (ZMod 2) ↥(groupH k m n)))]
    exact (congrArg (algebraMap (ZMod 2) _) (CharP.cast_eq_zero (ZMod 2) 2)).trans (map_zero _)
  have hsq : ∀ (a b : MonoidAlgebra (ZMod 2) ↥(groupH k m n)), Commute a b →
      (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b h ↦ by
    rw [sq, mul_add, add_mul, add_mul, h.eq, ← sq, ← sq]
    have hadd : b * a + b * a = 0 := by rw [← two_mul, h2eq0, zero_mul]
    calc a ^ 2 + b * a + (b * a + b ^ 2) = a ^ 2 + ((b * a + b * a) + b ^ 2) := by abel
      _ = a ^ 2 + b ^ 2 := by rw [hadd, zero_add]
  have htwo_pow : ∀ (a b : MonoidAlgebra (ZMod 2) ↥(groupH k m n)) (j : ℕ), Commute a b →
      (a + b) ^ (2 ^ j) = a ^ (2 ^ j) + b ^ (2 ^ j) := fun a b j h ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_mul, ih, hsq _ _ ((h.pow_left _).pow_right _), ← pow_mul, ← pow_mul,
        ← pow_succ]
  have hsub : ∀ a : MonoidAlgebra (ZMod 2) ↥(groupH k m n), a - 1 = a + 1 := fun a ↦ by
    have h11 : (1 : MonoidAlgebra (ZMod 2) ↥(groupH k m n)) + 1 = 0 := by
      rw [one_add_one_eq_two, h2eq0]
    rw [sub_eq_add_neg, neg_eq_iff_add_eq_zero.mpr h11]
  rw [hsub, htwo_pow _ _ M (Commute.one_right _), one_pow, ← hsub] at hpow0
  have hζM : ζ ^ (2 ^ M) = 1 := Units.ext (by simpa using sub_eq_zero.mp hpow0)
  obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_iff_pow_eq_one.mpr hζM)
  have htm : t ≤ m - 1 := by
    by_contra! hgt
    have hge : 2 ^ m ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact orderOf_dvd_iff_pow_eq_one.mp (ht ▸ pow_dvd_pow 2 htm)

private lemma center_groupH_le_dimensionSubgroup_two {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) :
    Subgroup.center ↥(groupH k m n) ≤
      MonoidAlgebra.dimensionSubgroup (ZMod 2) ↥(groupH k m n) 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let D2 := MonoidAlgebra.dimensionSubgroup (ZMod 2) ↥(groupH k m n) 2
  have hsq_mem (h : ↥(groupH k m n)) : h ^ 2 ∈ D2 := by
    simpa [D2] using MonoidAlgebra.pow_prime_mem_dimensionSubgroup
      (R := ZMod 2) (G := ↥(groupH k m n)) (p := 2) (n := 1)
      (by rw [MonoidAlgebra.dimensionSubgroup_one]; exact Subgroup.mem_top h)
  have huH_mem : uH k m n ∈ D2 := by
    have hcomm_le : commutator ↥(groupH k m n) ≤ D2 := by
      rw [_root_.commutator_def, ← MonoidAlgebra.dimensionSubgroup_one (R := ZMod 2)]
      exact MonoidAlgebra.commutator_dimensionSubgroup_le 1 1
    have hu_inv : (uH k m n)⁻¹ = ⁅zH k m n, xH k m n⁆ := Subtype.ext (by
      change (((tElem k m n * sElem k m n) ^ 2)⁻¹)⁻¹ = ⁅zElem k m n, xElem k m n⁆
      rw [inv_inv, commutatorElement_zElem_xElem])
    rw [← inv_inv (uH k m n), hu_inv]
    exact inv_mem (hcomm_le (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top _) (Subgroup.mem_top _)))
  have hdSq_mem : dSqH k m n ∈ D2 := by
    have heq : dSqH k m n = zH k m n ^ 2 * uH k m n := by
      refine Subtype.ext (prod3_ext ?_ (by simp [coe_uH_eq, sq]) (by simp [coe_uH_eq, sq]))
      simp only [coe_dSqH, Subgroup.coe_mul, coe_zH, coe_uH_eq, Prod.fst_mul, dElem_eq, zElem_eq,
        rK_def, sq, one_mul, DihedralGroup.r_mul_r]
      rw [show (1 : ZMod (2 ^ k)) + 1 + -2 = 0 by ring, DihedralGroup.r_zero]
    rw [heq]; exact mul_mem (hsq_mem _) huH_mem
  let Z0 := Subgroup.closure ({xH k m n ^ 2, dSqH k m n} : Set ↥(groupH k m n))
  have hZ0_cent : Z0 ≤ Subgroup.center ↥(groupH k m n) := by
    rw [Subgroup.closure_le]
    rintro t (rfl | rfl); exacts [xH_sq_mem_center k m n, dSqH_mem_center k m n]
  have hZ0_D2 : Z0 ≤ D2 := by
    rw [Subgroup.closure_le]; rintro t (rfl | rfl); exacts [hsq_mem _, hdSq_mem]
  have hdecomp : ∀ w ∈ Subgroup.closure {zElem k m n, cElem k m n ^ 2, dElem k m n ^ 2},
      ∃ q : ℤ, ∃ d0 ∈ Z0, (zH k m n ^ q * d0 : ↥(groupH k m n)).1 = w := fun w hw ↦
    Subgroup.closure_induction
      (by rintro t (rfl | rfl | rfl)
          · exact ⟨1, 1, one_mem Z0, by simp⟩
          · refine ⟨0, xH k m n ^ 2, Subgroup.subset_closure (by simp), ?_⟩
            simp only [zpow_zero, one_mul, Subgroup.coe_pow, coe_xH]
            exact prod3_ext (by simp [sq, tK_def]) (by simp [sq]) (by simp [sq])
          · exact ⟨0, dSqH k m n, Subgroup.subset_closure (by simp), by simp⟩)
      ⟨0, 1, one_mem Z0, by simp⟩
      (fun _ _ _ _ ⟨q1, d1, hd1, h1⟩ ⟨q2, d2, hd2, h2⟩ ↦
        ⟨q1 + q2, d1 * d2, mul_mem hd1 hd2, by
          have hc : zH k m n ^ q2 * d1 = d1 * zH k m n ^ q2 :=
            Subgroup.mem_center_iff.mp (hZ0_cent hd1) (zH k m n ^ q2)
          have hm : zH k m n ^ (q1 + q2) * (d1 * d2) =
              (zH k m n ^ q1 * d1) * (zH k m n ^ q2 * d2) := by
            rw [zpow_add, mul_assoc (zH k m n ^ q1), ← mul_assoc (zH k m n ^ q2), hc]
            simp only [mul_assoc]
          rw [hm, Subgroup.coe_mul, h1, h2]⟩)
      (fun _ _ ⟨q, d0, hd0, h0⟩ ↦
        ⟨-q, d0⁻¹, inv_mem hd0, by
          have hc := Subgroup.mem_center_iff.mp (hZ0_cent (inv_mem hd0)) (zH k m n ^ q)⁻¹
          rw [show zH k m n ^ (-q) * d0⁻¹ = (zH k m n ^ q * d0)⁻¹ by
            rw [zpow_neg, hc, ← mul_inv_rev], Subgroup.coe_inv, h0]⟩) hw
  intro g hg
  obtain ⟨i, hi⟩ := fst_eq_r_of_commute_zH (k := k) (m := m) (n := n) (by omega)
    (by rw [mul_assoc, Subgroup.mem_center_iff.mp hg (zH k m n), inv_mul_cancel_left])
  have hg_inf : (g : AmbientGroup k m n) ∈ groupH k m n ⊓ subgroupM k m n :=
    ⟨g.2, (prod3_ext hi rfl rfl : (g : AmbientGroup k m n) =
      (DihedralGroup.r i, g.1.2.1, g.1.2.2)) ▸ rotation_mem_subgroupM i _ _⟩
  rw [groupH_inf_subgroupM hk hmk hnm] at hg_inf
  obtain ⟨q, d0, hd0, hg_val⟩ := hdecomp g.1 hg_inf
  have hg_eq : zH k m n ^ q * d0 = g := Subtype.ext hg_val
  have hzq_cent : zH k m n ^ q ∈ Subgroup.center ↥(groupH k m n) := by
    rw [show zH k m n ^ q = g * d0⁻¹ by rw [← hg_eq]; group]
    exact mul_mem hg (hZ0_cent (inv_mem hd0))
  have hconj : ((xH k m n)⁻¹ * zH k m n * xH k m n) ^ q = zH k m n ^ q := by
    calc ((xH k m n)⁻¹ * zH k m n * xH k m n) ^ q
        = (xH k m n)⁻¹ * zH k m n ^ q * xH k m n := by simpa [mul_assoc] using
            (conj_zpow (a := (xH k m n)⁻¹) (b := zH k m n) (i := q))
      _ = (xH k m n)⁻¹ * (zH k m n ^ q * xH k m n) := mul_assoc _ _ _
      _ = (xH k m n)⁻¹ * (xH k m n * zH k m n ^ q) := by
          rw [← Subgroup.mem_center_iff.mp hzq_cent (xH k m n)]
      _ = zH k m n ^ q := by group
  rw [conj_zH_eq_zH_mul_uH, (commute_zH_uH k m n).mul_zpow] at hconj
  have huq : uH k m n ^ q = 1 := mul_left_cancel (hconj.trans (mul_one _).symm)
  have hdvd : ((2 ^ (k - 1) : ℕ) : ℤ) ∣ q := by
    rw [← orderOf_uH (by omega)]; exact orderOf_dvd_iff_zpow_eq_one.mpr huq
  obtain ⟨r, hr⟩ : (2 : ℤ) ∣ q := dvd_trans ⟨((2 ^ (k - 2) : ℕ) : ℤ), by
    exact_mod_cast (show 2 ^ (k - 1) = 2 * 2 ^ (k - 2) by
      rw [← pow_succ', show k - 2 + 1 = k - 1 by omega])⟩ hdvd
  rw [← hg_eq, hr, mul_comm, zpow_mul, zpow_two, ← sq]
  exact mul_mem (hsq_mem _) (hZ0_D2 hd0)

private lemma central_unit_sub_one_mem_sq {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) {ζ : (MonoidAlgebra (ZMod 2) ↥(groupH k m n))ˣ}
    (hζ : (ζ : MonoidAlgebra (ZMod 2) ↥(groupH k m n)) ∈
      Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) ↥(groupH k m n))) :
    (ζ : MonoidAlgebra (ZMod 2) ↥(groupH k m n)) - 1 ∈
      (RingHom.ker (MonoidAlgebra.augmentation (ZMod 2) ↥(groupH k m n))) ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let G := ↥(groupH k m n)
  let I := RingHom.ker (MonoidAlgebra.augmentation (ZMod 2) G)
  let D2 := MonoidAlgebra.dimensionSubgroup (ZMod 2) G 2
  have hcomm_D2 : commutator G ≤ D2 := by
    rw [_root_.commutator_def, ← MonoidAlgebra.dimensionSubgroup_one (R := ZMod 2)]
    exact MonoidAlgebra.commutator_dimensionSubgroup_le 1 1
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hclass (C : ConjClasses G) : TauCeti.classSum (ZMod 2) C -
      (MonoidAlgebra.augmentation (ZMod 2) G (TauCeti.classSum (ZMod 2) C)) •
        (1 : MonoidAlgebra (ZMod 2) G) ∈ I ^ 2 := by
    obtain ⟨g0, rfl⟩ := ConjClasses.mk_surjective C
    by_cases hg0 : g0 ∈ Subgroup.center G
    · have hcar : (ConjClasses.mk g0).carrier = {g0} := by
        ext x
        rw [ConjClasses.mem_carrier_iff_mk_eq, Set.mem_singleton_iff,
          ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
        refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ ⟨1, by simp [h]⟩⟩
        calc x = u⁻¹ * (u * x * u⁻¹) * u := by group
          _ = u⁻¹ * (g0 * u) := by rw [hu, mul_assoc]
          _ = g0 := by rw [← Subgroup.mem_center_iff.mp hg0 u, inv_mul_cancel_left]
      have huniq : Unique (ConjClasses.mk g0).carrier :=
        ⟨⟨⟨g0, by simp [hcar]⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (by simpa [hcar] using hx)⟩
      have hcs : TauCeti.classSum (ZMod 2) (ConjClasses.mk g0) = MonoidAlgebra.single g0 1 := by
        rw [TauCeti.classSum_eq_sum, Finset.univ_unique, Finset.sum_singleton,
          MonoidAlgebra.of_apply]
        congr 1; exact Set.mem_singleton_iff.mp (hcar ▸ (default : (ConjClasses.mk g0).carrier).2)
      rw [hcs, MonoidAlgebra.augmentation_single, one_smul]
      exact MonoidAlgebra.mem_dimensionSubgroup_iff.mp
        (center_groupH_le_dimensionSubgroup_two hk hmk hnm hg0)
    · let S := Subgroup.centralizer ({g0} : Set G)
      have hS_ne : S ≠ ⊤ := fun htop ↦ hg0 (Subgroup.mem_center_iff.mpr fun x ↦ by
        have hx_top : x ∈ S := htop.symm ▸ Subgroup.mem_top x
        exact Subgroup.mem_centralizer_singleton_iff.mp hx_top)
      have hmem_car (u : G) : u * g0 * u⁻¹ ∈ (ConjClasses.mk g0).carrier :=
        ConjClasses.mem_carrier_iff_mk_eq.mpr
          (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨u, rfl⟩).symm)
      let fbar : G ⧸ S → (ConjClasses.mk g0).carrier :=
        Quotient.lift (fun u ↦ ⟨u * g0 * u⁻¹, hmem_car u⟩) fun u v huv ↦ Subtype.ext (by
          have hc := Subgroup.mem_centralizer_singleton_iff.mp (QuotientGroup.leftRel_apply.mp huv)
          calc u * g0 * u⁻¹ = u * (g0 * (u⁻¹ * v)) * v⁻¹ := by group
            _ = v * g0 * v⁻¹ := by rw [← hc]; group)
      have hbij : Function.Bijective fbar :=
        ⟨Quotient.ind₂ fun u v huv ↦ Quotient.sound (QuotientGroup.leftRel_apply.mpr
          (Subgroup.mem_centralizer_singleton_iff.mpr (by
            have h1 : u * g0 * u⁻¹ = v * g0 * v⁻¹ := congrArg Subtype.val huv
            calc u⁻¹ * v * g0 = u⁻¹ * (v * g0 * v⁻¹) * v := by group
              _ = g0 * (u⁻¹ * v) := by rw [← h1]; group))),
          fun ⟨x, hx⟩ ↦ by
            obtain ⟨u, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
              (ConjClasses.mem_carrier_iff_mk_eq.mp hx).symm)
            exact ⟨QuotientGroup.mk u, rfl⟩⟩
      have hcard_idx : Fintype.card (ConjClasses.mk g0).carrier = S.index := by
        rw [← Nat.card_eq_fintype_card, Subgroup.index,
          Nat.card_congr (Equiv.ofBijective fbar hbij).symm]
      obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (natCard_groupH hk hmk hnm ▸ S.index_dvd_card)
      have ht_pos : 1 ≤ t := by
        by_contra! ht0; interval_cases t
        exact mt Subgroup.index_eq_one.mp hS_ne (by simpa using ht)
      have hcard_zero : ((Fintype.card (ConjClasses.mk g0).carrier : ℕ) : ZMod 2) = 0 := by
        rw [hcard_idx, ht, show t = (t - 1) + 1 by omega, pow_succ, Nat.cast_mul,
          CharP.cast_eq_zero (ZMod 2) 2, mul_zero]
      have haug0 : MonoidAlgebra.augmentation (ZMod 2) G
          (TauCeti.classSum (ZMod 2) (ConjClasses.mk g0)) = 0 := by
        rw [TauCeti.classSum_eq_sum, map_sum]
        simp only [MonoidAlgebra.of_apply, MonoidAlgebra.augmentation_single,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard_zero]
      rw [haug0, zero_smul, sub_zero, TauCeti.classSum_eq_sum]
      have hsum_g0 : (∑ _x : (ConjClasses.mk g0).carrier,
          MonoidAlgebra.single g0 (1 : ZMod 2)) = 0 := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul (ZMod 2),
          hcard_zero, zero_smul]
      rw [show (∑ x : (ConjClasses.mk g0).carrier, MonoidAlgebra.of (ZMod 2) G x) =
          ∑ x : (ConjClasses.mk g0).carrier,
            (MonoidAlgebra.single (x : G) (1 : ZMod 2) - MonoidAlgebra.single g0 1) by
        simp [MonoidAlgebra.of_apply, Finset.sum_sub_distrib, hsum_g0]]
      refine sum_mem fun ⟨x, hx⟩ _ ↦ ?_
      obtain ⟨u, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
        (ConjClasses.mem_carrier_iff_mk_eq.mp hx).symm)
      have hcomm_mem : g0⁻¹ * (u * g0 * u⁻¹) ∈ D2 := by
        rw [show g0⁻¹ * (u * g0 * u⁻¹) = ⁅g0⁻¹, u⁆ by simp [commutatorElement_def, mul_assoc]]
        exact hcomm_D2 (Subgroup.commutator_mem_commutator
          (Subgroup.mem_top _) (Subgroup.mem_top _))
      have hmul := Ideal.mul_mem_left (I ^ 2) (MonoidAlgebra.single g0 1)
        (MonoidAlgebra.mem_dimensionSubgroup_iff.mp hcomm_mem)
      rwa [mul_sub, mul_one, MonoidAlgebra.single_mul_single, mul_inv_cancel_left, mul_one] at hmul
  let Z := Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) G)
  let z : Z := ⟨ζ, hζ⟩
  let b := TauCeti.classSumBasis (k := ZMod 2) (G := G)
  have hz_eq : (ζ : MonoidAlgebra (ZMod 2) G) =
      ∑ C : ConjClasses G, (b.repr z C) • TauCeti.classSum (ZMod 2) C := by
    have h := (congrArg Z.val (b.sum_repr z)).symm
    rw [map_sum] at h
    simpa [Z, b, TauCeti.classSumBasis_apply, TauCeti.classSumCenter_coe] using h
  have hdiff : (ζ : MonoidAlgebra (ZMod 2) G) - 1 = ∑ C : ConjClasses G, (b.repr z C) •
      (TauCeti.classSum (ZMod 2) C -
        (MonoidAlgebra.augmentation (ZMod 2) G (TauCeti.classSum (ZMod 2) C)) • 1) := by
    have haug_sum : (1 : ZMod 2) = ∑ C : ConjClasses G, (b.repr z C) *
        MonoidAlgebra.augmentation (ZMod 2) G (TauCeti.classSum (ZMod 2) C) := by
      calc (1 : ZMod 2) = MonoidAlgebra.augmentationLinearMap (ZMod 2) G ζ := by
            rw [MonoidAlgebra.augmentationLinearMap_apply, augmentation_unit_zmod_two]
        _ = _ := by rw [hz_eq, map_sum]; simp [MonoidAlgebra.augmentationLinearMap_apply]
    calc (ζ : MonoidAlgebra (ZMod 2) G) - 1 = (ζ : MonoidAlgebra (ZMod 2) G) -
          (1 : ZMod 2) • 1 := by simp
      _ = _ := by
          rw [hz_eq, haug_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun C _ ↦ by rw [smul_sub, mul_smul]
  change (ζ : MonoidAlgebra (ZMod 2) G) - 1 ∈ (I ^ 2).restrictScalars (ZMod 2)
  rw [hdiff]; exact sum_mem fun C _ ↦ Submodule.smul_mem _ _ (hclass C)

/-- **Remark 6(i), unit order** (`\label{rem:last-remarkable}` (i)): over $\mathbb{F}_2$, for
$3 \le k \le m < n$, any central unit $\zeta$ of order $< 2^m$, and $\tilde{x} \in H$ with
$z^{\tilde{x}} \ne z$, $\tilde{\beta}$ has order $2^m$. -/
theorem orderOf_tildeBetaUnit {k m n : ℕ} (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n)
    {ζ : (MonoidAlgebra (ZMod 2) ↥(groupH k m n))ˣ}
    (hζ : (ζ : MonoidAlgebra (ZMod 2) ↥(groupH k m n)) ∈
      Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) ↥(groupH k m n)))
    (hζ_ord : orderOf ζ < 2 ^ m)
    {xTilde : ↥(groupH k m n)} (hx : xTilde⁻¹ * zH k m n * xTilde ≠ zH k m n) :
    orderOf (tildeBetaUnit ζ xTilde) = 2 ^ m :=
  orderOf_tildeBetaUnit_of_pow hk hmk hnm hζ
    (unit_zmod_two_pow_two_pow_sub_one (by omega) ζ hζ_ord) hx

/-- **Remark 6(i), subgroup isomorphism** (`\label{rem:last-remarkable}` (i)): over $\mathbb{F}_2$,
for $3 \le k \le m < n$, any central unit $\zeta$ of order $< 2^m$, and $\tilde{x} \in H$ with
$z^{\tilde{x}} \ne z$, $\langle x, \tilde{\beta} \rangle \cong G$. -/
theorem nonempty_mulEquiv_tildeBetaGroupG_groupG {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) {ζ : (MonoidAlgebra (ZMod 2) ↥(groupH k m n))ˣ}
    (hζ : (ζ : MonoidAlgebra (ZMod 2) ↥(groupH k m n)) ∈
      Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) ↥(groupH k m n)))
    (hζ_ord : orderOf ζ < 2 ^ m)
    {xTilde : ↥(groupH k m n)} (hx : xTilde⁻¹ * zH k m n * xTilde ≠ zH k m n) :
    Nonempty (↥(tildeBetaGroupG ζ xTilde) ≃* ↥(groupG k m n)) :=
  nonempty_mulEquiv_tildeBetaGroupG_of_pow hk hmk hnm hζ (augmentation_unit_zmod_two ζ)
    (unit_zmod_two_pow_two_pow_sub_one (by omega) ζ hζ_ord) hx

/-- **Remark 6(i), Jennings spanning** (`\label{rem:last-remarkable}` (i)): over $\mathbb{F}_2$,
for $3 \le k \le m < n$, any central unit $\zeta$ of $\mathbb{F}_2[H]$, and any $\tilde{x} \in H$,
$\langle x, \tilde{\beta} \rangle$ spans $\mathbb{F}_2[H]$. -/
theorem span_tildeBetaGroupG_eq_top {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) {ζ : (MonoidAlgebra (ZMod 2) ↥(groupH k m n))ˣ}
    (hζ : (ζ : MonoidAlgebra (ZMod 2) ↥(groupH k m n)) ∈
      Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) ↥(groupH k m n)))
    (xTilde : ↥(groupH k m n)) :
    Submodule.span (ZMod 2)
      ((Units.val : (MonoidAlgebra (ZMod 2) ↥(groupH k m n))ˣ →
          MonoidAlgebra (ZMod 2) ↥(groupH k m n)) ''
        (tildeBetaGroupG ζ xTilde : Set (MonoidAlgebra (ZMod 2) ↥(groupH k m n))ˣ)) = ⊤ :=
  span_tildeBetaGroupG_of_mem_sq (central_unit_sub_one_mem_sq hk hmk hnm hζ) xTilde

/-- **Remark 6(i)** (`\label{rem:last-remarkable}` (i), `main.tex`, lines 322–324): over
$\mathbb{F}_2$, for $3 \le k \le m < n$, if $\zeta$ is a central unit of $\mathbb{F}_2[H]$ of order
$< 2^m$ and $\tilde{x} \in H$ satisfies $z^{\tilde{x}} \ne z$, then $\tilde{\beta} = \zeta +
\tilde{x}(1 + z)$ generates with $x$ a subgroup isomorphic to $G$ spanning $\mathbb{F}_2[H]$. -/
theorem tildeBetaGroupG_mulEquiv_and_span {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) {ζ : (MonoidAlgebra (ZMod 2) ↥(groupH k m n))ˣ}
    (hζ : (ζ : MonoidAlgebra (ZMod 2) ↥(groupH k m n)) ∈
      Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) ↥(groupH k m n)))
    (hζ_ord : orderOf ζ < 2 ^ m)
    {xTilde : ↥(groupH k m n)} (hx : xTilde⁻¹ * zH k m n * xTilde ≠ zH k m n) :
    Nonempty (↥(tildeBetaGroupG ζ xTilde) ≃* ↥(groupG k m n)) ∧
      Submodule.span (ZMod 2)
        ((Units.val : (MonoidAlgebra (ZMod 2) ↥(groupH k m n))ˣ →
            MonoidAlgebra (ZMod 2) ↥(groupH k m n)) ''
          (tildeBetaGroupG ζ xTilde : Set (MonoidAlgebra (ZMod 2) ↥(groupH k m n))ˣ)) = ⊤ :=
  ⟨nonempty_mulEquiv_tildeBetaGroupG_groupG hk hmk hnm hζ hζ_ord hx,
    span_tildeBetaGroupG_eq_top hk hmk hnm hζ xTilde⟩

/-- Induced $\mathbb{F}_2$-algebra isomorphism $\mathbb{F}_2[G] \cong \mathbb{F}_2[H]$ from the
general Remark 6(i) unit $\tilde{\beta} = \zeta + \tilde{x}(1 + z)$. -/
noncomputable def tildeBetaGroupAlgebraAlgEquiv {k m n : ℕ}
    (hk : 3 ≤ k) (hmk : k ≤ m) (hnm : m < n) {ζ : (MonoidAlgebra (ZMod 2) ↥(groupH k m n))ˣ}
    (hζ : (ζ : MonoidAlgebra (ZMod 2) ↥(groupH k m n)) ∈
      Subalgebra.center (ZMod 2) (MonoidAlgebra (ZMod 2) ↥(groupH k m n)))
    (hζ_ord : orderOf ζ < 2 ^ m)
    {xTilde : ↥(groupH k m n)} (hx : xTilde⁻¹ * zH k m n * xTilde ≠ zH k m n) :
    MonoidAlgebra (ZMod 2) ↥(groupG k m n) ≃ₐ[ZMod 2] MonoidAlgebra (ZMod 2) ↥(groupH k m n) :=
  algEquivOfMulEquivAndSpan hk hmk hnm
    (Classical.choice (nonempty_mulEquiv_tildeBetaGroupG_groupG hk hmk hnm hζ hζ_ord hx))
    (span_tildeBetaGroupG_eq_top hk hmk hnm hζ xTilde)

/-- The unit `dSqUnit F k m n` lies in the center of $F[H]$. -/
theorem dSqUnit_mem_center (F : Type*) [CommSemiring F] (k m n : ℕ) :
    ((dSqUnit F k m n : (MonoidAlgebra F ↥(groupH k m n))ˣ) :
      MonoidAlgebra F ↥(groupH k m n)) ∈
      Subalgebra.center F (MonoidAlgebra F ↥(groupH k m n)) := by
  rw [coe_dSqUnit]
  exact single_mem_center_of_mem_center (F := F) (dSqH_mem_center k m n)

/-- For $m \ge 1$ and nontrivial $F$, `dSqUnit F k m n` has order $2^{m-1} < 2^m$. -/
theorem orderOf_dSqUnit_lt (F : Type*) [CommSemiring F] [Nontrivial F] {k m n : ℕ}
    (hm : 1 ≤ m) : orderOf (dSqUnit F k m n) < 2 ^ m := by
  have hord : orderOf (dSqUnit F k m n) = 2 ^ (m - 1) := by
    rw [dSqUnit_def, orderOf_injective _ (ofHomUnits_injective F _), orderOf_dSqH hm]
  rw [hord]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)

/-- At $k = 3$, the Remark 6(ii) element $\tilde{x} = z x [z, x]$ satisfies $z^{\tilde{x}} \ne z$.
-/
theorem glmdrX_conj_zH_ne (m n : ℕ) :
    (glmdrX m n)⁻¹ * zH 3 m n * glmdrX m n ≠ zH 3 m n := fun heq ↦ by
  have hf := congrArg (fun g : ↥(groupH 3 m n) ↦ (g : AmbientGroup 3 m n).1) heq
  simp only [glmdrX_def, commutatorElement_def, Subgroup.coe_mul, Subgroup.coe_inv, coe_zH,
    coe_xH, Prod.fst_mul, Prod.fst_inv, zElem_eq, xElem_eq] at hf
  revert hf; decide

/-- `glmdrGroupG m n` equals `tildeBetaGroupG (dSqUnit (ZMod 2) 3 m n) (glmdrX m n)`. -/
theorem glmdrGroupG_eq_tildeBetaGroupG (m n : ℕ) :
    glmdrGroupG m n = tildeBetaGroupG (dSqUnit (ZMod 2) 3 m n) (glmdrX m n) := by
  have hu : glmdrBetaUnit m n = tildeBetaUnit (dSqUnit (ZMod 2) 3 m n) (glmdrX m n) :=
    Units.ext (by simp [glmdrBeta_eq_tildeBetaElem])
  rw [glmdrGroupG_def, tildeBetaGroupG_def, hu]

/-- **Remark 6(ii)** (`\label{rem:last-remarkable}` (ii), `main.tex`, line 325): at $k = 3$ and
$3 \le m < n$, the García-Lucas–del Río–Margolis element $\beta = d^2 + z x [z, x](1 + z)$
generates with $x$ a subgroup of $(\mathbb{F}_2[H])^\times$ isomorphic to $G$ that spans
$\mathbb{F}_2[H]$. -/
theorem glmdrGroupG_mulEquiv_and_span {m n : ℕ} (hm : 3 ≤ m) (hnm : m < n) :
    Nonempty (↥(glmdrGroupG m n) ≃* ↥(groupG 3 m n)) ∧
      Submodule.span (ZMod 2)
        ((Units.val : (MonoidAlgebra (ZMod 2) ↥(groupH 3 m n))ˣ →
            MonoidAlgebra (ZMod 2) ↥(groupH 3 m n)) ''
          (glmdrGroupG m n : Set (MonoidAlgebra (ZMod 2) ↥(groupH 3 m n))ˣ)) = ⊤ := by
  rw [glmdrGroupG_eq_tildeBetaGroupG]
  exact tildeBetaGroupG_mulEquiv_and_span le_rfl hm hnm
    (dSqUnit_mem_center (ZMod 2) 3 m n)
    (orderOf_dSqUnit_lt (ZMod 2) (by omega))
    (glmdrX_conj_zH_ne m n)

/-- Induced $\mathbb{F}_2$-algebra isomorphism $\mathbb{F}_2[G] \cong \mathbb{F}_2[H]$ at $k = 3$
from the García-Lucas–del Río–Margolis unit $d^2 + z x [z, x](1 + z)$ of Remark 6(ii). -/
noncomputable def glmdrGroupAlgebraAlgEquiv {m n : ℕ} (hm : 3 ≤ m) (hnm : m < n) :
    MonoidAlgebra (ZMod 2) ↥(groupG 3 m n) ≃ₐ[ZMod 2] MonoidAlgebra (ZMod 2) ↥(groupH 3 m n) :=
  algEquivOfMulEquivAndSpan le_rfl hm hnm
    (Classical.choice (glmdrGroupG_mulEquiv_and_span hm hnm).1)
    (glmdrGroupG_mulEquiv_and_span hm hnm).2

end Remark6

end Papers.arxiv_2406_01810

end
