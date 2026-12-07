module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Priyanka Sharma, Ashutosh Singh, Om Prakash,
"DNA codes from (θ, d, γ)-constacyclic codes over Z_4 + ω Z_4", arXiv:2412.10212 (v2),
https://arxiv.org/abs/2412.10212. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Papers.arxiv_2412_10212.RingAndSkewPoly

import Mathlib.Tactic.Ring

/-!
# $(\text{\textbaro}, \mathfrak{d}, \gamma)$-Constacyclic Codes over $\mathfrak{R}$

This module formalizes the linear code preliminaries from Section 2 (lines 97–103), all of
Section 3 ($(\text{\textbaro}, \mathfrak{d}, \gamma)$-CC codes over $\mathfrak{R}$, lines 165–268),
and Section 5 Example 1 (lines 519–525) of Priyanka Sharma, Ashutosh Singh, and Om Prakash,
*"DNA codes from $(\text{\textbaro}, \mathfrak{d}, \gamma)$-constacyclic codes over
$\mathbb{Z}_4 + \omega\mathbb{Z}_4$"* (`arXiv:2412.10212v2`):

1. **Linear codes, Gray image of a code, and minimum Lee distance** (Section 2, lines 97–103):
   * Linear codes over $\mathfrak{R}$ (`LinearCodeR`) and over $\mathbb{Z}_4$ (`LinearCodeZ4`),
     the Gray image $\Phi(\mathfrak{C}) \subseteq \mathbb{Z}_4^{2n}$ (`grayImageCode`), its
     supremum and cardinality preservation (`grayImageCode_sup`, `natCard_grayImageCode`), and
     equality of minimum Lee distances $d_L(\Phi(\mathfrak{C})) = d_L(\mathfrak{C})$
     (`minLeeDistR`, `minLeeDistZ4`, `minLeeDistZ4_grayImageCode`).
2. **$(\text{\textbaro}, \mathfrak{d}, \gamma)$-constacyclic shift and codes**
   (Section 3, Definition 3, lines 168–172):
   * The $(\text{\textbaro}, \mathfrak{d}, \gamma)$-constacyclic shift
     $\tau_{\text{\textbaro}, \mathfrak{d}, \gamma} : \mathfrak{R}^n \to \mathfrak{R}^n$
     (`constacyclicShift`), $(\text{\textbaro}, \mathfrak{d}, \gamma)$-constacyclic codes
     (`IsSkewConstacyclicCode`), $(\text{\textbaro}, \mathfrak{d})$-cyclic codes
     (`IsSkewCyclicCode`, $\gamma = 1$), and $(\text{\textbaro}, \mathfrak{d})$-negacyclic codes
     (`IsSkewNegacyclicCode`, $\gamma = -1$).
3. **Skew polynomial representation, Lemma 3 (`\label{shift}`), and Theorem 2**
   (Section 3, lines 174–191):
   * Bijection between codewords in $\mathfrak{R}^n$ and skew polynomials of degree $< n$ in
     $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ (`vecToPoly`, `polyToVec`), the
     $\mathfrak{R}$-linear isomorphism
     $\mathfrak{R}^n \simeq_{\mathfrak{R}} \mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]/
     \langle x^n - \gamma \rangle$ (`vecToQuotLinearEquiv`), Lemma 3 relating left multiplication
     by $x$ modulo $x^n - \gamma$ to $\tau_{\text{\textbaro}, \mathfrak{d}, \gamma}$
     (`X_mul_vecToPoly`, `modByUnit_X_mul_vecToPoly`), and Theorem 2 characterizing
     $(\text{\textbaro}, \mathfrak{d}, \gamma)$-CC codes as left
     $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$-submodules of
     $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]/\langle x^n - \gamma \rangle$
     (`isSkewConstacyclicCode_iff_forall_mul_mod_mem`,
     `isSkewConstacyclicCode_iff_exists_leftSubmodule`).
4. **Right divisibility, Theorem 3, generator matrix $G$, and Proposition 4**
   (Section 3, lines 195–231):
   * Right divisibility $\mathfrak{g}(x) \mid_r \mathfrak{f}(x)$ (`RightDvd`), principal
     $(\text{\textbaro}, \mathfrak{d}, \gamma)$-CC codes $\langle \mathfrak{g}(x) \rangle$
     (`principalSkewCode`), Theorem 3 (`eq_principalSkewCode_and_rightDvd_of_min_degree`),
     the $(n - \deg \mathfrak{g}) \times n$ generator matrix $G$ (`skewGenMatrix`) with its
     explicit even and odd row coefficient formulas (`skewGenMatrix_even_row`,
     `skewGenMatrix_odd_row`), the $\mathfrak{R}$-linear equivalence and basis
     (`principalSkewCodeLinearEquiv`, `principalSkewCodeBasis`), and Proposition 4 establishing
     freeness and cardinality $|\mathfrak{C}| = |\mathfrak{R}^{n - \deg \mathfrak{g}}| =
     16^{n - \deg \mathfrak{g}}$ (`free_principalSkewCode`, `card_principalSkewCode`,
     `natCard_principalSkewCode`).
5. **Construction 1 / Algorithm 1 and Section 5 Example 1**
   (Section 3, lines 234–268; Section 5, lines 519–525):
   * Decomposition $G = M_1 + \omega M_2$ (`matPartA`, `matPartB`), the $2 \times 2$ block matrix
     $G_M = \begin{bmatrix} a M_1 & b M_1 \\ c M_2 & d M_2 \end{bmatrix}$
     (`constructionOneMatrix`), the resulting $\mathbb{Z}_4$-linear code $\mathfrak{C}_M$
     (`constructionOneCode`), the three matrices $N_1, N_2, N_3$
     (`matrixN1`, `matrixN2`, `matrixN3`), and the length-$14$
     $(\text{\textbaro}, \mathfrak{d})$-cyclic code of Example 1 with $\alpha = 1 + 2\omega$,
     generator $\mathfrak{g}(x)$ of degree $11$, quotient $\mathfrak{q}(x)$ of degree $3$,
     factorization $\mathfrak{q}(x)\mathfrak{g}(x) = x^{14} + 3 = x^{14} - 1$, and code cardinality
     $16^3 = 4^6 = 4096$ (`exampleOneG`, `exampleOneQ`, `exampleOneQ_mul_exampleOneG`,
     `rightDvd_exampleOneG`, `natCard_exampleOneCode`).

## Main declarations

* `Z4Omega.LinearCodeR`, `Z4Omega.LinearCodeZ4`, `Z4Omega.grayImageCode`,
  `Z4Omega.minLeeDistR`, `Z4Omega.minLeeDistZ4`, `Z4Omega.minLeeDistZ4_grayImageCode`
* `Z4Omega.constacyclicShift`, `Z4Omega.IsSkewConstacyclicCode`,
  `Z4Omega.IsSkewCyclicCode`, `Z4Omega.IsSkewNegacyclicCode`
* `Z4Omega.vecToPoly`, `Z4Omega.polyToVec`, `Z4Omega.X_mul_vecToPoly`,
  `Z4Omega.modByUnit_X_mul_vecToPoly`, `Z4Omega.SkewPolyQuot`,
  `Z4Omega.vecToQuotLinearEquiv`, `Z4Omega.isSkewConstacyclicCode_iff_forall_mul_mod_mem`,
  `Z4Omega.isSkewConstacyclicCode_iff_exists_leftSubmodule`
* `Z4Omega.RightDvd`, `Z4Omega.principalSkewCode`,
  `Z4Omega.eq_principalSkewCode_and_rightDvd_of_min_degree`,
  `Z4Omega.mem_principalSkewCode_iff_exists_natDegree_lt`,
  `Z4Omega.skewGenMatrix`, `Z4Omega.skewGenMatrix_even_row`, `Z4Omega.skewGenMatrix_odd_row`,
  `Z4Omega.principalSkewCodeLinearEquiv`, `Z4Omega.principalSkewCodeBasis`,
  `Z4Omega.free_principalSkewCode`, `Z4Omega.card_principalSkewCode`,
  `Z4Omega.natCard_principalSkewCode`
* `Z4Omega.matPartA`, `Z4Omega.matPartB`, `Z4Omega.constructionOneMatrix`,
  `Z4Omega.constructionOneCode`, `Z4Omega.matrixN1`, `Z4Omega.matrixN2`, `Z4Omega.matrixN3`,
  `Z4Omega.exampleOneG`, `Z4Omega.exampleOneQ`, `Z4Omega.exampleOneQ_mul_exampleOneG`,
  `Z4Omega.rightDvd_exampleOneG`, `Z4Omega.natCard_exampleOneCode`

## Source correspondence

* Section 2, Preliminaries (`main.tex`, lines 97–103):
  `LinearCodeR`, `LinearCodeZ4`, `grayImageCode`, `minLeeDistR`, `minLeeDistZ4`,
  `minLeeDistZ4_grayImageCode`.
* Section 3, $(\text{\textbaro}, \mathfrak{d}, \gamma)$-CC codes over $\mathfrak{R}$
  (`main.tex`, lines 165–268):
  * Definition 3 (lines 168–172): `constacyclicShift`, `IsSkewConstacyclicCode`,
    `IsSkewCyclicCode`, `IsSkewNegacyclicCode`.
  * Lemma 3 (`\label{shift}`, lines 176–181): `X_mul_vecToPoly`, `modByUnit_X_mul_vecToPoly`.
  * Theorem 2 (lines 184–191): `vecToQuotLinearEquiv`,
    `isSkewConstacyclicCode_iff_forall_mul_mod_mem`,
    `isSkewConstacyclicCode_iff_exists_leftSubmodule`.
  * Theorem 3 (lines 195–199): `RightDvd`, `principalSkewCode`,
    `eq_principalSkewCode_and_rightDvd_of_min_degree`.
  * Generator matrix $G$ and Proposition 4 (lines 200–231):
    `mem_principalSkewCode_iff_exists_natDegree_lt`, `skewGenMatrix`, `skewGenMatrix_even_row`,
    `skewGenMatrix_odd_row`, `principalSkewCodeLinearEquiv`, `principalSkewCodeBasis`,
    `free_principalSkewCode`, `card_principalSkewCode`, `natCard_principalSkewCode`.
  * Construction 1 and Algorithm 1 (lines 234–268): `matPartA`, `matPartB`,
    `matrix_eq_ofZ4_matPartA_add_omega_mul_ofZ4_matPartB`, `constructionOneMatrix`,
    `constructionOneCode`, `matrixN1`, `matrixN2`, `matrixN3`.
* Section 5, Example 1 (`main.tex`, lines 519–525):
  `exampleOneG`, `exampleOneQ`, `exampleOneQ_mul_exampleOneG`, `rightDvd_exampleOneG`,
  `natCard_exampleOneCode`.
-/

@[expose] public section

open Polynomial TauCeti

namespace Papers.arxiv_2412_10212

namespace Z4Omega

/-- `Z4Omega` is a nontrivial ring ($0 \neq 1$). -/
instance instNontrivialZ4Omega : Nontrivial Z4Omega :=
  ⟨⟨0, 1, by decide⟩⟩

/-- Left scalar multiplication `a • p = C a * p` on `SkewPoly α hα` forms a scalar tower with ring
multiplication, providing the `Module Z4Omega` structure on left-ideal quotients. -/
instance instIsScalarTowerZ4OmegaSkewPoly (α : Z4Omega) (hα : IsValidAlpha α) :
    IsScalarTower Z4Omega (SkewPoly α hα) (SkewPoly α hα) where
  smul_assoc a p q := by
    change (a • p) * q = a • (p * q)
    rw [OreExtension.smul_eq_C_mul, OreExtension.smul_eq_C_mul, mul_assoc]

/-! ### 1. Linear codes, Gray image of a code, and minimum Lee distance -/

/-- A linear code of length $n$ over $\mathfrak{R} = \mathbb{Z}_4 + \omega\mathbb{Z}_4$ is an
$\mathfrak{R}$-submodule of $\mathfrak{R}^n$. -/
abbrev LinearCodeR (n : ℕ) :=
  Submodule Z4Omega (Fin n → Z4Omega)

/-- A linear code of length $m$ over $\mathbb{Z}_4$ is a $\mathbb{Z}_4$-submodule of
$\mathbb{Z}_4^m$. -/
abbrev LinearCodeZ4 (m : ℕ) :=
  Submodule (ZMod 4) (Fin m → ZMod 4)

/-- The Gray image $\Phi(\mathfrak{C}) \subseteq \mathbb{Z}_4^{2n}$ of a linear code
$\mathfrak{C} \subseteq \mathfrak{R}^n$, obtained by restricting scalars to $\mathbb{Z}_4$ and
mapping under the $\mathbb{Z}_4$-linear Gray isomorphism
$\Phi : \mathfrak{R}^n \simeq_{\mathbb{Z}_4} \mathbb{Z}_4^{2n}$ (`grayMapVec`). -/
def grayImageCode {n : ℕ} (C : Submodule Z4Omega (Fin n → Z4Omega)) :
    Submodule (ZMod 4) (Fin (2 * n) → ZMod 4) :=
  (C.restrictScalars (ZMod 4)).map (grayMapVec n).toLinearMap

@[simp, grind =]
theorem mem_grayImageCode_iff {n : ℕ} (C : Submodule Z4Omega (Fin n → Z4Omega))
    (v : Fin (2 * n) → ZMod 4) :
    v ∈ grayImageCode C ↔ (grayMapVec n).symm v ∈ C := by
  unfold grayImageCode
  exact ⟨by rintro ⟨c, hc, rfl⟩; simpa using hc,
    fun hv ↦ ⟨(grayMapVec n).symm v, hv, (grayMapVec n).apply_symm_apply v⟩⟩

@[grind =]
theorem grayMapVec_mem_grayImageCode_iff {n : ℕ} (C : Submodule Z4Omega (Fin n → Z4Omega))
    (c : Fin n → Z4Omega) :
    grayMapVec n c ∈ grayImageCode C ↔ c ∈ C := by
  simp

/-- The Gray image preserves sums (suprema) of linear codes over $\mathfrak{R}$:
$\Phi(\mathfrak{C}_1 + \mathfrak{C}_2) = \Phi(\mathfrak{C}_1) + \Phi(\mathfrak{C}_2)$. -/
theorem grayImageCode_sup {n : ℕ} (C₁ C₂ : Submodule Z4Omega (Fin n → Z4Omega)) :
    grayImageCode (C₁ ⊔ C₂) = grayImageCode C₁ ⊔ grayImageCode C₂ := by
  ext v
  simp only [mem_grayImageCode_iff, Submodule.mem_sup]
  refine ⟨?_, ?_⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, hsum⟩
    refine ⟨grayMapVec n c₁, by simpa using hc₁, grayMapVec n c₂, by simpa using hc₂, ?_⟩
    rw [← map_add, hsum, LinearEquiv.apply_symm_apply]
  · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    exact ⟨(grayMapVec n).symm u₁, hu₁, (grayMapVec n).symm u₂, hu₂, (map_add _ _ _).symm⟩

/-- The Gray image $\Phi(\mathfrak{C})$ has the same cardinality as $\mathfrak{C}$. -/
theorem natCard_grayImageCode {n : ℕ} (C : Submodule Z4Omega (Fin n → Z4Omega)) :
    Nat.card (grayImageCode C) = Nat.card C :=
  Nat.card_congr
    { toFun := fun v ↦ ⟨(grayMapVec n).symm v.1, (mem_grayImageCode_iff C v.1).mp v.2⟩
      invFun := fun c ↦ ⟨grayMapVec n c.1, (grayMapVec_mem_grayImageCode_iff C c.1).mpr c.2⟩
      left_inv := fun v ↦ Subtype.ext ((grayMapVec n).apply_symm_apply v.1)
      right_inv := fun c ↦ Subtype.ext ((grayMapVec n).symm_apply_apply c.1) }

/-- The minimum Lee distance of a linear code $\mathfrak{C} \subseteq \mathfrak{R}^n$, defined as
the infimum of the Lee distances between pairs of distinct codewords in $\mathfrak{C}$. -/
noncomputable def minLeeDistR {n : ℕ} (C : Submodule Z4Omega (Fin n → Z4Omega)) : ℕ :=
  sInf {d : ℕ | ∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂ ∧ leeDistRVec c₁ c₂ = d}

/-- The minimum Lee distance of a linear code $\mathfrak{D} \subseteq \mathbb{Z}_4^m$, defined as
the infimum of the Lee distances between pairs of distinct codewords in $\mathfrak{D}$. -/
noncomputable def minLeeDistZ4 {m : ℕ} (D : Submodule (ZMod 4) (Fin m → ZMod 4)) : ℕ :=
  sInf {d : ℕ | ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ leeDistZ4Vec u v = d}

/-- Because the componentwise Gray map $\Phi : \mathfrak{R}^n \to \mathbb{Z}_4^{2n}$ is a
distance-preserving bijection, the Gray image $\Phi(\mathfrak{C})$ has the same minimum Lee
distance as $\mathfrak{C}$. -/
theorem minLeeDistZ4_grayImageCode {n : ℕ} (C : Submodule Z4Omega (Fin n → Z4Omega)) :
    minLeeDistZ4 (grayImageCode C) = minLeeDistR C := by
  unfold minLeeDistZ4 minLeeDistR
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    rw [mem_grayImageCode_iff] at hu hv
    refine ⟨(grayMapVec n).symm u, hu, (grayMapVec n).symm v, hv,
      fun h ↦ huv ((grayMapVec n).symm.injective h), ?_⟩
    rw [← leeDistZ4Vec_grayMapVec, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · rintro ⟨c₁, hc₁, c₂, hc₂, hne, rfl⟩
    exact ⟨grayMapVec n c₁, by simpa using hc₁, grayMapVec n c₂, by simpa using hc₂,
      fun h ↦ hne ((grayMapVec n).injective h), leeDistZ4Vec_grayMapVec c₁ c₂⟩

/-! ### 2. $(\text{\textbaro}, \mathfrak{d}, \gamma)$-constacyclic shift and codes -/

/-- The $(\text{\textbaro}, \mathfrak{d}, \gamma)$-constacyclic shift operator
$\tau_{\text{\textbaro}, \mathfrak{d}, \gamma} : \mathfrak{R}^n \to \mathfrak{R}^n$ from
Section 3, Definition 3 (line 170), mapping $(c_0, c_1, \dots, c_{n-1})$ to
$(\gamma \text{\textbaro}(c_{n-1}) + \mathfrak{d}(c_0),
\text{\textbaro}(c_0) + \mathfrak{d}(c_1), \dots,
\text{\textbaro}(c_{n-2}) + \mathfrak{d}(c_{n-1}))$. -/
def constacyclicShift (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ}
    (c : Fin n → Z4Omega) : Fin n → Z4Omega :=
  fun i ↦
    if i.1 = 0 then
      γ * thetaAlgHom (c ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by have := i.2; omega))
        Nat.one_pos⟩) +
        skewDeriv α hα (c ⟨0, by have := i.2; omega⟩)
    else
      thetaAlgHom (c ⟨i.1 - 1, by have := i.2; omega⟩) + skewDeriv α hα (c i)

theorem constacyclicShift_def (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ}
    (c : Fin n → Z4Omega) (i : Fin n) :
    constacyclicShift α hα γ c i =
      if i.1 = 0 then
        γ * thetaAlgHom (c ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by have := i.2; omega))
          Nat.one_pos⟩) +
          skewDeriv α hα (c ⟨0, by have := i.2; omega⟩)
      else
        thetaAlgHom (c ⟨i.1 - 1, by have := i.2; omega⟩) + skewDeriv α hα (c i) := rfl

@[simp, grind =]
theorem constacyclicShift_zero (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ}
    (hn : 0 < n) (c : Fin n → Z4Omega) :
    constacyclicShift α hα γ c ⟨0, hn⟩ =
      γ * thetaAlgHom (c ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) +
        skewDeriv α hα (c ⟨0, hn⟩) := rfl

@[simp, grind =]
theorem constacyclicShift_succ (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ}
    (c : Fin n → Z4Omega) (j : ℕ) (hj : j + 1 < n) :
    constacyclicShift α hα γ c ⟨j + 1, hj⟩ =
      thetaAlgHom (c ⟨j, Nat.lt_of_succ_lt hj⟩) + skewDeriv α hα (c ⟨j + 1, hj⟩) := by
  simp [constacyclicShift]

@[simp, grind =]
theorem constacyclicShift_zero_vec (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) (n : ℕ) :
    constacyclicShift α hα γ (0 : Fin n → Z4Omega) = 0 := by
  funext i
  simp only [constacyclicShift_def, Pi.zero_apply, map_zero, mul_zero, add_zero, ite_self]

theorem constacyclicShift_add (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ}
    (c₁ c₂ : Fin n → Z4Omega) :
    constacyclicShift α hα γ (c₁ + c₂) =
      constacyclicShift α hα γ c₁ + constacyclicShift α hα γ c₂ := by
  funext i
  simp only [constacyclicShift_def, Pi.add_apply, map_add]
  split_ifs <;> ring

/-- A linear code $\mathfrak{C} \subseteq \mathfrak{R}^n$ is a
$(\text{\textbaro}, \mathfrak{d}, \gamma)$-constacyclic code ($(\text{\textbaro}, \mathfrak{d},
\gamma)$-CC code, Section 3, Definition 3, lines 168–172) if it is invariant under the
$(\text{\textbaro}, \mathfrak{d}, \gamma)$-constacyclic shift
$\tau_{\text{\textbaro}, \mathfrak{d}, \gamma}$. -/
def IsSkewConstacyclicCode (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ}
    (C : Submodule Z4Omega (Fin n → Z4Omega)) : Prop :=
  ∀ c ∈ C, constacyclicShift α hα γ c ∈ C

@[simp, grind =]
theorem isSkewConstacyclicCode_iff (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ}
    (C : Submodule Z4Omega (Fin n → Z4Omega)) :
    IsSkewConstacyclicCode α hα γ C ↔ ∀ c ∈ C, constacyclicShift α hα γ c ∈ C :=
  Iff.rfl

/-- A linear code $\mathfrak{C} \subseteq \mathfrak{R}^n$ is a
$(\text{\textbaro}, \mathfrak{d})$-cyclic code (Section 3, Definition 3, line 171) if it is a
$(\text{\textbaro}, \mathfrak{d}, 1)$-constacyclic code. -/
def IsSkewCyclicCode (α : Z4Omega) (hα : IsValidAlpha α) {n : ℕ}
    (C : Submodule Z4Omega (Fin n → Z4Omega)) : Prop :=
  IsSkewConstacyclicCode α hα 1 C

@[simp, grind =]
theorem isSkewCyclicCode_iff (α : Z4Omega) (hα : IsValidAlpha α) {n : ℕ}
    (C : Submodule Z4Omega (Fin n → Z4Omega)) :
    IsSkewCyclicCode α hα C ↔ IsSkewConstacyclicCode α hα 1 C :=
  Iff.rfl

/-- A linear code $\mathfrak{C} \subseteq \mathfrak{R}^n$ is a
$(\text{\textbaro}, \mathfrak{d})$-negacyclic code (Section 3, Definition 3, line 171) if it is a
$(\text{\textbaro}, \mathfrak{d}, -1)$-constacyclic code. -/
def IsSkewNegacyclicCode (α : Z4Omega) (hα : IsValidAlpha α) {n : ℕ}
    (C : Submodule Z4Omega (Fin n → Z4Omega)) : Prop :=
  IsSkewConstacyclicCode α hα (-1) C

@[simp, grind =]
theorem isSkewNegacyclicCode_iff (α : Z4Omega) (hα : IsValidAlpha α) {n : ℕ}
    (C : Submodule Z4Omega (Fin n → Z4Omega)) :
    IsSkewNegacyclicCode α hα C ↔ IsSkewConstacyclicCode α hα (-1) C :=
  Iff.rfl

/-! ### 3. Skew polynomial representation and Lemma 3 (`\label{shift}`) -/

/-- The skew polynomial representation
$\mathfrak{r}(x) = \mathfrak{r}_0 + \mathfrak{r}_1 x + \dots + \mathfrak{r}_{n-1} x^{n-1} \in
\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ of a vector
$\mathfrak{r} = (\mathfrak{r}_0, \dots, \mathfrak{r}_{n-1}) \in \mathfrak{R}^n$
(Section 3, line 174). -/
noncomputable def vecToPoly {α : Z4Omega} {hα : IsValidAlpha α} {n : ℕ}
    (r : Fin n → Z4Omega) : SkewPoly α hα :=
  ∑ i : Fin n, OreExtension.monomial i.1 (r i)

/-- Extraction of the first $n$ coefficients
$(\mathfrak{p}_0, \mathfrak{p}_1, \dots, \mathfrak{p}_{n-1}) \in \mathfrak{R}^n$ from a skew
polynomial $\mathfrak{p}(x) \in \mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$. -/
noncomputable def polyToVec {α : Z4Omega} {hα : IsValidAlpha α} (n : ℕ)
    (p : SkewPoly α hα) : Fin n → Z4Omega :=
  fun i ↦ OreExtension.coeff p i.1

@[simp, grind =]
theorem coeff_vecToPoly {α : Z4Omega} {hα : IsValidAlpha α} {n : ℕ}
    (r : Fin n → Z4Omega) (j : ℕ) :
    OreExtension.coeff (vecToPoly (α := α) (hα := hα) r) j =
      if h : j < n then r ⟨j, h⟩ else 0 := by
  unfold vecToPoly
  rw [OreExtension.finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro i _ hij
      rw [OreExtension.coeff_monomial]
      have hne : i.1 ≠ j := fun heq ↦ hij (Fin.ext heq)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [OreExtension.coeff_monomial]
    have hne : i.1 ≠ j := by have := i.2; omega
    simp [hne]

@[simp, grind =]
theorem polyToVec_apply {α : Z4Omega} {hα : IsValidAlpha α} (n : ℕ)
    (p : SkewPoly α hα) (i : Fin n) :
    polyToVec n p i = OreExtension.coeff p i.1 := rfl

@[simp, grind =]
theorem polyToVec_vecToPoly {α : Z4Omega} {hα : IsValidAlpha α} {n : ℕ}
    (r : Fin n → Z4Omega) :
    polyToVec n (vecToPoly (α := α) (hα := hα) r) = r := by
  funext i
  simp [i.2]

theorem vecToPoly_injective (α : Z4Omega) (hα : IsValidAlpha α) (n : ℕ) :
    Function.Injective (vecToPoly (α := α) (hα := hα) (n := n)) :=
  Function.LeftInverse.injective polyToVec_vecToPoly

theorem natDegree_vecToPoly_lt {α : Z4Omega} {hα : IsValidAlpha α} {n : ℕ}
    (hn : 0 < n) (r : Fin n → Z4Omega) :
    (vecToPoly (α := α) (hα := hα) r).natDegree < n := by
  refine lt_of_le_of_lt (OreExtension.natDegree_le_iff.mpr fun j hj ↦ ?_)
    (Nat.sub_lt hn Nat.one_pos)
  rw [coeff_vecToPoly]
  have hnot : ¬ j < n := by omega
  simp [hnot]

theorem vecToPoly_polyToVec_of_natDegree_lt {α : Z4Omega} {hα : IsValidAlpha α} {n : ℕ}
    {p : SkewPoly α hα} (hp : p = 0 ∨ p.natDegree < n) :
    vecToPoly (polyToVec n p) = p := by
  apply OreExtension.ext
  intro j
  rw [coeff_vecToPoly]
  split_ifs with h
  · rfl
  · rcases hp with rfl | hlt
    · simp
    · symm
      exact OreExtension.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (not_lt.mp h))

@[simp, grind =]
theorem vecToPoly_zero {α : Z4Omega} {hα : IsValidAlpha α} (n : ℕ) :
    vecToPoly (α := α) (hα := hα) (0 : Fin n → Z4Omega) = 0 := by
  apply OreExtension.ext
  intro j
  simp

@[simp, grind =]
theorem vecToPoly_add {α : Z4Omega} {hα : IsValidAlpha α} {n : ℕ}
    (r₁ r₂ : Fin n → Z4Omega) :
    vecToPoly (α := α) (hα := hα) (r₁ + r₂) = vecToPoly r₁ + vecToPoly r₂ := by
  apply OreExtension.ext
  intro j
  rw [OreExtension.coeff_add, coeff_vecToPoly, coeff_vecToPoly, coeff_vecToPoly]
  split_ifs <;> simp

@[simp, grind =]
theorem vecToPoly_smul {α : Z4Omega} {hα : IsValidAlpha α} {n : ℕ}
    (a : Z4Omega) (r : Fin n → Z4Omega) :
    vecToPoly (α := α) (hα := hα) (a • r) = OreExtension.C a * vecToPoly r := by
  apply OreExtension.ext
  intro j
  rw [OreExtension.coeff_C_mul, coeff_vecToPoly, coeff_vecToPoly]
  split_ifs <;> simp

@[simp, grind =]
theorem polyToVec_zero {α : Z4Omega} {hα : IsValidAlpha α} (n : ℕ) :
    polyToVec n (0 : SkewPoly α hα) = 0 := by
  funext i
  simp

@[simp, grind =]
theorem polyToVec_add {α : Z4Omega} {hα : IsValidAlpha α} (n : ℕ)
    (p q : SkewPoly α hα) :
    polyToVec n (p + q) = polyToVec n p + polyToVec n q := by
  funext i
  simp

@[simp, grind =]
theorem polyToVec_smul {α : Z4Omega} {hα : IsValidAlpha α} (n : ℕ)
    (a : Z4Omega) (p : SkewPoly α hα) :
    polyToVec n (OreExtension.C a * p) = a • polyToVec n p := by
  funext i
  simp [OreExtension.coeff_C_mul]

/-- For $n > 0$ and $\gamma \in \mathfrak{R}$, the modulus polynomial $x^n - \gamma \in
\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ has natural degree $n$. -/
@[simp, grind =]
theorem natDegree_X_pow_sub_C {α : Z4Omega} {hα : IsValidAlpha α} {n : ℕ}
    (hn : 0 < n) (γ : Z4Omega) :
    ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ).natDegree = n := by
  refine le_antisymm ?_ (OreExtension.le_natDegree_of_ne_zero ?_)
  · refine (OreExtension.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [OreExtension.X_pow_eq_monomial]
      exact OreExtension.natDegree_monomial_le n 1
    · simp
  · rw [OreExtension.coeff_sub, OreExtension.X_pow_eq_monomial, OreExtension.coeff_monomial,
      OreExtension.coeff_C]
    have hne : n ≠ 0 := Nat.ne_of_gt hn
    simp [hne]

/-- For $n > 0$ and $\gamma \in \mathfrak{R}$, the modulus polynomial $x^n - \gamma \in
\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ is monic. -/
theorem monic_X_pow_sub_C {α : Z4Omega} {hα : IsValidAlpha α} {n : ℕ}
    (hn : 0 < n) (γ : Z4Omega) :
    ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ).Monic := by
  rw [OreExtension.monic_iff, OreExtension.leadingCoeff_def, natDegree_X_pow_sub_C hn γ,
    OreExtension.coeff_sub, OreExtension.X_pow_eq_monomial, OreExtension.coeff_monomial,
    OreExtension.coeff_C]
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  simp [hne]

/-- **Lemma 3** (`\label{shift}`, lines 176–181): for any codeword
$\mathfrak{r} = (\mathfrak{r}_0, \dots, \mathfrak{r}_{n-1}) \in \mathfrak{R}^n$ with skew
polynomial $\mathfrak{r}(x)$, left multiplication by $x$ satisfies
$x \mathfrak{r}(x) = \text{\textbaro}(\mathfrak{r}_{n-1})(x^n - \gamma) +
\tau_{\text{\textbaro}, \mathfrak{d}, \gamma}(\mathfrak{r})(x)$. -/
theorem X_mul_vecToPoly {α : Z4Omega} {hα : IsValidAlpha α} {n : ℕ}
    (hn : 0 < n) (γ : Z4Omega) (r : Fin n → Z4Omega) :
    (OreExtension.X : SkewPoly α hα) * vecToPoly r =
      OreExtension.C (thetaAlgHom (r ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) *
        (OreExtension.X ^ n - OreExtension.C γ) +
      vecToPoly (constacyclicShift α hα γ r) := by
  apply OreExtension.ext
  intro j
  rw [OreExtension.coeff_add, OreExtension.coeff_C_mul, OreExtension.coeff_sub,
    OreExtension.X_pow_eq_monomial, OreExtension.coeff_monomial, OreExtension.coeff_C,
    coeff_vecToPoly]
  cases j with
  | zero =>
    rw [OreExtension.coeff_X_mul_zero, coeff_vecToPoly]
    have hne : n ≠ 0 := Nat.ne_of_gt hn
    simp only [hn, ↓reduceDIte, hne, ↓reduceIte, zero_sub, mul_neg, constacyclicShift_zero]
    ring
  | succ k =>
    rw [OreExtension.coeff_X_mul_succ, coeff_vecToPoly, coeff_vecToPoly]
    by_cases hk : k + 1 < n
    · have hk0 : k < n := Nat.lt_of_succ_lt hk
      have hne : n ≠ k + 1 := Nat.ne_of_gt hk
      simp [hk, hk0, hne]
    · by_cases heq : n = k + 1
      · subst heq
        simp
      · have hk0 : ¬ k < n := by omega
        simp [hk, heq, hk0]

/-- **Lemma 3 (Remainder form)** (`\label{shift}`, lines 176–181): the remainder of
$x \mathfrak{r}(x)$ upon right division by $x^n - \gamma$ is the skew polynomial of the
$(\text{\textbaro}, \mathfrak{d}, \gamma)$-constacyclic shift
$\tau_{\text{\textbaro}, \mathfrak{d}, \gamma}(\mathfrak{r})$. -/
theorem modByUnit_X_mul_vecToPoly {α : Z4Omega} {hα : IsValidAlpha α} {n : ℕ}
    (hn : 0 < n) (γ : Z4Omega) (r : Fin n → Z4Omega) :
    OreExtension.modByUnit ((OreExtension.X : SkewPoly α hα) * vecToPoly r)
      (monic_X_pow_sub_C hn γ).isUnit_leadingCoeff =
      vecToPoly (constacyclicShift α hα γ r) :=
  (OreExtension.eq_divByUnit_and_modByUnit_of_eq
    (monic_X_pow_sub_C hn γ).isUnit_leadingCoeff
    (X_mul_vecToPoly hn γ r)
    (Or.inr (by
      rw [natDegree_X_pow_sub_C hn γ]
      exact natDegree_vecToPoly_lt hn _))).2.symm

/-! ### 4. Quotient module and Theorem 2 -/

/-- The quotient left $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$-module
$\mathfrak{R}_n = \mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]/\langle x^n - \gamma \rangle$
(Section 3, line 174). -/
abbrev SkewPolyQuot (α : Z4Omega) (hα : IsValidAlpha α) (n : ℕ) (γ : Z4Omega) :=
  SkewPoly α hα ⧸
    Ideal.span ({((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ)} :
      Set (SkewPoly α hα))

private theorem modByUnit_add {α : Z4Omega} {hα : IsValidAlpha α}
    (p₁ p₂ : SkewPoly α hα) {q : SkewPoly α hα} (hq : IsUnit q.leadingCoeff)
    (hdeg : 0 < q.natDegree) :
    OreExtension.modByUnit (p₁ + p₂) hq =
      OreExtension.modByUnit p₁ hq + OreExtension.modByUnit p₂ hq := by
  refine (OreExtension.eq_divByUnit_and_modByUnit_of_eq hq
    (s := OreExtension.divByUnit p₁ hq + OreExtension.divByUnit p₂ hq) ?_ ?_).2.symm
  · calc
      p₁ + p₂ = (OreExtension.divByUnit p₁ hq * q + OreExtension.modByUnit p₁ hq) +
          (OreExtension.divByUnit p₂ hq * q + OreExtension.modByUnit p₂ hq) := by
        rw [OreExtension.divByUnit_mul_add_modByUnit, OreExtension.divByUnit_mul_add_modByUnit]
      _ = (OreExtension.divByUnit p₁ hq + OreExtension.divByUnit p₂ hq) * q +
          (OreExtension.modByUnit p₁ hq + OreExtension.modByUnit p₂ hq) := by
        rw [add_mul]; abel
  · right
    have h₁ : (OreExtension.modByUnit p₁ hq).natDegree < q.natDegree :=
      (OreExtension.modByUnit_eq_zero_or_natDegree_lt p₁ hq).elim
        (fun h ↦ by simpa [h] using hdeg) id
    have h₂ : (OreExtension.modByUnit p₂ hq).natDegree < q.natDegree :=
      (OreExtension.modByUnit_eq_zero_or_natDegree_lt p₂ hq).elim
        (fun h ↦ by simpa [h] using hdeg) id
    exact (OreExtension.natDegree_add_le _ _).trans_lt (max_lt h₁ h₂)

private theorem modByUnit_C_mul {α : Z4Omega} {hα : IsValidAlpha α}
    (a : Z4Omega) (p : SkewPoly α hα) {q : SkewPoly α hα} (hq : IsUnit q.leadingCoeff)
    (hdeg : 0 < q.natDegree) :
    OreExtension.modByUnit (OreExtension.C a * p) hq =
      OreExtension.C a * OreExtension.modByUnit p hq := by
  refine (OreExtension.eq_divByUnit_and_modByUnit_of_eq hq
    (s := OreExtension.C a * OreExtension.divByUnit p hq) ?_ ?_).2.symm
  · rw [mul_assoc, ← mul_add, OreExtension.divByUnit_mul_add_modByUnit]
  · right
    have hp : (OreExtension.modByUnit p hq).natDegree < q.natDegree :=
      (OreExtension.modByUnit_eq_zero_or_natDegree_lt p hq).elim
        (fun h ↦ by simpa [h] using hdeg) id
    calc
      (OreExtension.C a * OreExtension.modByUnit p hq).natDegree ≤
          (OreExtension.C (σ := thetaAlgHom) (δ := skewDeriv α hα) a).natDegree +
            (OreExtension.modByUnit p hq).natDegree :=
        OreExtension.natDegree_mul_le _ _
      _ < q.natDegree := by simpa using hp

private theorem modByUnit_mul_modByUnit {α : Z4Omega} {hα : IsValidAlpha α}
    (a p : SkewPoly α hα) {q : SkewPoly α hα} (hq : IsUnit q.leadingCoeff) :
    OreExtension.modByUnit (a * OreExtension.modByUnit p hq) hq =
      OreExtension.modByUnit (a * p) hq := by
  refine (OreExtension.eq_divByUnit_and_modByUnit_of_eq hq
    (s := a * OreExtension.divByUnit p hq +
      OreExtension.divByUnit (a * OreExtension.modByUnit p hq) hq) ?_
    (OreExtension.modByUnit_eq_zero_or_natDegree_lt _ hq)).2
  calc
    a * p = a * (OreExtension.divByUnit p hq * q + OreExtension.modByUnit p hq) := by
      rw [OreExtension.divByUnit_mul_add_modByUnit]
    _ = a * OreExtension.divByUnit p hq * q +
        (OreExtension.divByUnit (a * OreExtension.modByUnit p hq) hq * q +
          OreExtension.modByUnit (a * OreExtension.modByUnit p hq) hq) := by
      rw [mul_add, mul_assoc, OreExtension.divByUnit_mul_add_modByUnit]
    _ = _ := by rw [add_mul, add_assoc]

/-- The $\mathfrak{R}$-linear equivalence
$\mathfrak{R}^n \simeq_{\mathfrak{R}} \mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]/
\langle x^n - \gamma \rangle$ identifying each vector $\mathfrak{r} \in \mathfrak{R}^n$ with the
coset of its skew polynomial $\mathfrak{r}(x)$ modulo $\langle x^n - \gamma \rangle$
(Section 3, line 174). -/
noncomputable def vecToQuotLinearEquiv (α : Z4Omega) (hα : IsValidAlpha α) {n : ℕ}
    (hn : 0 < n) (γ : Z4Omega) :
    (Fin n → Z4Omega) ≃ₗ[Z4Omega] SkewPolyQuot α hα n γ where
  toFun r := Submodule.Quotient.mk (vecToPoly r)
  map_add' r₁ r₂ := by rw [vecToPoly_add, Submodule.Quotient.mk_add]
  map_smul' a r := by
    rw [RingHom.id_apply, vecToPoly_smul, ← OreExtension.smul_eq_C_mul,
      Submodule.Quotient.mk_smul]
  invFun q :=
    Quotient.liftOn' q
      (fun p ↦ polyToVec n (OreExtension.modByUnit p
        (monic_X_pow_sub_C (α := α) (hα := hα) hn γ).isUnit_leadingCoeff))
      (fun p₁ p₂ h ↦ by
        have hmk : (Submodule.Quotient.mk p₁ : SkewPolyQuot α hα n γ) =
            Submodule.Quotient.mk p₂ := Quotient.sound' h
        rw [Submodule.Quotient.eq, Ideal.mem_span_singleton'] at hmk
        rcases hmk with ⟨s, hs⟩
        let hu := (monic_X_pow_sub_C (α := α) (hα := hα) hn γ).isUnit_leadingCoeff
        have hp₁ : p₁ = (s + OreExtension.divByUnit p₂ hu) *
            (OreExtension.X ^ n - OreExtension.C γ) +
            OreExtension.modByUnit p₂ hu := by
          calc
            p₁ = s * (OreExtension.X ^ n - OreExtension.C γ) + p₂ :=
              eq_add_of_sub_eq hs.symm
            _ = s * (OreExtension.X ^ n - OreExtension.C γ) +
                (OreExtension.divByUnit p₂ hu * (OreExtension.X ^ n - OreExtension.C γ) +
                  OreExtension.modByUnit p₂ hu) := by
              rw [OreExtension.divByUnit_mul_add_modByUnit]
            _ = _ := by rw [add_mul, add_assoc]
        rw [(OreExtension.eq_divByUnit_and_modByUnit_of_eq hu hp₁
          (OreExtension.modByUnit_eq_zero_or_natDegree_lt p₂ hu)).2])
  left_inv r := by
    let hu := (monic_X_pow_sub_C (α := α) (hα := hα) hn γ).isUnit_leadingCoeff
    change polyToVec n (OreExtension.modByUnit (vecToPoly r) hu) = r
    have hmod : OreExtension.modByUnit (vecToPoly (α := α) (hα := hα) r) hu = vecToPoly r :=
      (OreExtension.eq_divByUnit_and_modByUnit_of_eq hu (s := 0) (by simp)
        (Or.inr (by
          rw [natDegree_X_pow_sub_C hn γ]
          exact natDegree_vecToPoly_lt hn r))).2.symm
    rw [hmod, polyToVec_vecToPoly]
  right_inv q := by
    refine Quotient.inductionOn' q fun p ↦ ?_
    let hu := (monic_X_pow_sub_C (α := α) (hα := hα) hn γ).isUnit_leadingCoeff
    change (Submodule.Quotient.mk
        (vecToPoly (polyToVec n (OreExtension.modByUnit p hu))) : SkewPolyQuot α hα n γ) =
      Submodule.Quotient.mk p
    have hvec : vecToPoly (polyToVec n (OreExtension.modByUnit p hu)) =
        OreExtension.modByUnit p hu := by
      refine vecToPoly_polyToVec_of_natDegree_lt ?_
      rcases OreExtension.modByUnit_eq_zero_or_natDegree_lt p hu with h | h
      · exact Or.inl h
      · rw [natDegree_X_pow_sub_C hn γ] at h
        exact Or.inr h
    rw [hvec, Submodule.Quotient.eq, Ideal.mem_span_singleton']
    refine ⟨-OreExtension.divByUnit p hu, ?_⟩
    have hdiv := OreExtension.divByUnit_mul_add_modByUnit p hu
    rw [neg_mul, neg_eq_iff_add_eq_zero, ← add_sub_assoc, hdiv, sub_self]

@[simp, grind =]
theorem vecToQuotLinearEquiv_apply (α : Z4Omega) (hα : IsValidAlpha α) {n : ℕ}
    (hn : 0 < n) (γ : Z4Omega) (r : Fin n → Z4Omega) :
    vecToQuotLinearEquiv α hα hn γ r = Submodule.Quotient.mk (vecToPoly r) := rfl

@[simp, grind =]
theorem vecToQuotLinearEquiv_symm_mk (α : Z4Omega) (hα : IsValidAlpha α) {n : ℕ}
    (hn : 0 < n) (γ : Z4Omega) (p : SkewPoly α hα) :
    (vecToQuotLinearEquiv α hα hn γ).symm (Submodule.Quotient.mk p) =
      polyToVec n (OreExtension.modByUnit p
        (monic_X_pow_sub_C (α := α) (hα := hα) hn γ).isUnit_leadingCoeff) :=
  rfl

/-- **Theorem 2 (Polynomial multiplication form)** (lines 184–191): a linear code
$\mathfrak{C} \subseteq \mathfrak{R}^n$ of length $n > 0$ is
$(\text{\textbaro}, \mathfrak{d}, \gamma)$-constacyclic if and only if for every skew polynomial
$\mathfrak{a}(x) \in \mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ and every codeword
$\mathfrak{c} \in \mathfrak{C}$, the remainder of $\mathfrak{a}(x)\mathfrak{c}(x)$ modulo
$x^n - \gamma$ corresponds to a codeword in $\mathfrak{C}$. -/
theorem isSkewConstacyclicCode_iff_forall_mul_mod_mem
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ} (hn : 0 < n)
    (C : Submodule Z4Omega (Fin n → Z4Omega)) :
    IsSkewConstacyclicCode α hα γ C ↔
      ∀ (a : SkewPoly α hα), ∀ c ∈ C,
        polyToVec n (OreExtension.modByUnit (a * vecToPoly c)
          (monic_X_pow_sub_C (α := α) (hα := hα) hn γ).isUnit_leadingCoeff) ∈ C := by
  let hu := (monic_X_pow_sub_C (α := α) (hα := hα) hn γ).isUnit_leadingCoeff
  have hdeg : 0 < ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ).natDegree := by
    rw [natDegree_X_pow_sub_C hn γ]; exact hn
  refine ⟨fun hC a c hc ↦ ?_, fun h c hc ↦ ?_⟩
  · have hpow : ∀ k : ℕ, ∀ c ∈ C,
        polyToVec n (OreExtension.modByUnit
          ((OreExtension.X : SkewPoly α hα) ^ k * vecToPoly c) hu) ∈ C := by
      intro k
      induction k with
      | zero =>
        intro c hc
        have hmod : OreExtension.modByUnit (vecToPoly (α := α) (hα := hα) c) hu = vecToPoly c :=
          (OreExtension.eq_divByUnit_and_modByUnit_of_eq hu (s := 0) (by simp)
            (Or.inr (by
              rw [natDegree_X_pow_sub_C hn γ]
              exact natDegree_vecToPoly_lt hn c))).2.symm
        simpa [hmod] using hc
      | succ k ih =>
        intro c hc
        let c' := polyToVec n (OreExtension.modByUnit
          ((OreExtension.X : SkewPoly α hα) ^ k * vecToPoly c) hu)
        have hc' : c' ∈ C := ih c hc
        have hvec_c' : vecToPoly c' =
            OreExtension.modByUnit ((OreExtension.X : SkewPoly α hα) ^ k * vecToPoly c) hu := by
          refine vecToPoly_polyToVec_of_natDegree_lt ?_
          rcases OreExtension.modByUnit_eq_zero_or_natDegree_lt
              ((OreExtension.X : SkewPoly α hα) ^ k * vecToPoly c) hu with h | h
          · exact Or.inl h
          · rw [natDegree_X_pow_sub_C hn γ] at h; exact Or.inr h
        rw [pow_succ', mul_assoc, ← modByUnit_mul_modByUnit _ _ hu, ← hvec_c',
          modByUnit_X_mul_vecToPoly hn γ c', polyToVec_vecToPoly]
        exact hC c' hc'
    induction a using OreExtension.induction_on with
    | zero =>
      have h0 : OreExtension.modByUnit (0 : SkewPoly α hα) hu = 0 :=
        (OreExtension.eq_divByUnit_and_modByUnit_of_eq hu (s := 0) (by simp) (Or.inl rfl)).2.symm
      simp [h0]
    | add k r p _ _ ih =>
      rw [add_mul, modByUnit_add _ _ hu hdeg, polyToVec_add]
      refine C.add_mem ?_ ih
      rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, modByUnit_C_mul _ _ hu hdeg,
        polyToVec_smul]
      exact C.smul_mem r (hpow k c hc)
  · have hX := h OreExtension.X c hc
    rwa [modByUnit_X_mul_vecToPoly hn γ c, polyToVec_vecToPoly] at hX

/-- **Theorem 2** (Section 3, lines 184–191): a linear code $\mathfrak{C} \subseteq \mathfrak{R}^n$
of length $n > 0$ is $(\text{\textbaro}, \mathfrak{d}, \gamma)$-constacyclic if and only if its
image in $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]/\langle x^n - \gamma \rangle$ under
`vecToQuotLinearEquiv` is a left $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$-submodule. -/
theorem isSkewConstacyclicCode_iff_exists_leftSubmodule
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ} (hn : 0 < n)
    (C : Submodule Z4Omega (Fin n → Z4Omega)) :
    IsSkewConstacyclicCode α hα γ C ↔
      ∃ M : Submodule (SkewPoly α hα) (SkewPolyQuot α hα n γ),
        (M.restrictScalars Z4Omega).comap (vecToQuotLinearEquiv α hα hn γ).toLinearMap = C := by
  rw [isSkewConstacyclicCode_iff_forall_mul_mod_mem α hα γ hn C]
  let e := vecToQuotLinearEquiv α hα hn γ
  have hsmul_symm : ∀ (a : SkewPoly α hα) (c : Fin n → Z4Omega),
      e.symm (a • e c) =
        polyToVec n (OreExtension.modByUnit (a * vecToPoly c)
          (monic_X_pow_sub_C (α := α) (hα := hα) hn γ).isUnit_leadingCoeff) := fun a c ↦ by
    change e.symm (Submodule.Quotient.mk (a * vecToPoly c)) = _
    exact vecToQuotLinearEquiv_symm_mk α hα hn γ (a * vecToPoly c)
  refine ⟨fun hmod ↦ ?_, ?_⟩
  · refine ⟨
      { carrier := {q : SkewPolyQuot α hα n γ | e.symm q ∈ C}
        zero_mem' := by simp
        add_mem' := fun {q₁ q₂} h₁ h₂ ↦ by
          change e.symm (q₁ + q₂) ∈ C
          rw [map_add]
          exact C.add_mem h₁ h₂
        smul_mem' := fun a {q} hq ↦ by
          change e.symm (a • q) ∈ C
          have hq_eq : q = e (e.symm q) := (e.apply_symm_apply q).symm
          rw [hq_eq, hsmul_symm]
          exact hmod a (e.symm q) hq }, ?_⟩
    ext c
    change e.symm (e c) ∈ C ↔ c ∈ C
    rw [e.symm_apply_apply]
  · rintro ⟨M, rfl⟩ a c hc
    have hmem : e c ∈ M := hc
    have hsmul : a • e c ∈ M := M.smul_mem a hmem
    change e _ ∈ M
    rw [← hsmul_symm a c, e.apply_symm_apply]
    exact hsmul

/-! ### 5. Right divisibility, principal codes, Theorem 3, generator matrix, and Proposition 4 -/

/-- Right divisibility $\mathfrak{g}(x) \mid_r \mathfrak{f}(x)$ in
$\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ (Section 3, line 198): there exists
$\mathfrak{h}(x) \in \mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ such that
$\mathfrak{f}(x) = \mathfrak{h}(x)\mathfrak{g}(x)$. -/
def RightDvd {α : Z4Omega} {hα : IsValidAlpha α} (g f : SkewPoly α hα) : Prop :=
  ∃ h : SkewPoly α hα, f = h * g

@[simp, grind =]
theorem rightDvd_iff {α : Z4Omega} {hα : IsValidAlpha α} {g f : SkewPoly α hα} :
    RightDvd g f ↔ ∃ h : SkewPoly α hα, f = h * g :=
  Iff.rfl

/-- The principal $(\text{\textbaro}, \mathfrak{d}, \gamma)$-constacyclic code
$\mathfrak{C} = \langle \mathfrak{g}(x) \rangle \subseteq \mathfrak{R}^n$ generated by a skew
polynomial $\mathfrak{g}(x) \in \mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ modulo
$x^n - \gamma$ (Section 3, lines 192–199). -/
noncomputable def principalSkewCode (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega)
    (n : ℕ) (g : SkewPoly α hα) : Submodule Z4Omega (Fin n → Z4Omega) where
  carrier := {c : Fin n → Z4Omega |
    ∃ a q : SkewPoly α hα,
      vecToPoly c = a * g + q * ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' {c₁ c₂} := by
    rintro ⟨a₁, q₁, h₁⟩ ⟨a₂, q₂, h₂⟩
    exact ⟨a₁ + a₂, q₁ + q₂, by rw [vecToPoly_add, h₁, h₂, add_mul, add_mul]; abel⟩
  smul_mem' r {c} := by
    rintro ⟨a, q, h⟩
    exact ⟨OreExtension.C r * a, OreExtension.C r * q, by
      rw [vecToPoly_smul, h, mul_add, mul_assoc, mul_assoc]⟩

@[simp, grind =]
theorem mem_principalSkewCode_iff (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega)
    (n : ℕ) (g : SkewPoly α hα) (c : Fin n → Z4Omega) :
    c ∈ principalSkewCode α hα γ n g ↔
      ∃ a q : SkewPoly α hα,
        vecToPoly c = a * g + q * ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ) :=
  Iff.rfl

/-- For every $n > 0$ and $\mathfrak{g}(x) \in \mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$,
the principal code $\langle \mathfrak{g}(x) \rangle$ is a
$(\text{\textbaro}, \mathfrak{d}, \gamma)$-constacyclic code. -/
theorem isSkewConstacyclicCode_principalSkewCode
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ} (hn : 0 < n)
    (g : SkewPoly α hα) :
    IsSkewConstacyclicCode α hα γ (principalSkewCode α hα γ n g) := by
  rintro c ⟨a, q, hc⟩
  refine ⟨OreExtension.X * a,
    OreExtension.X * q -
      OreExtension.C (thetaAlgHom (c ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)), ?_⟩
  have hX := X_mul_vecToPoly (α := α) (hα := hα) hn γ c
  have hsub : vecToPoly (constacyclicShift α hα γ c) =
      (OreExtension.X : SkewPoly α hα) * vecToPoly c -
        OreExtension.C (thetaAlgHom (c ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) *
          (OreExtension.X ^ n - OreExtension.C γ) := by
    rw [hX, add_sub_cancel_left]
  rw [hsub, hc, mul_add, ← mul_assoc, ← mul_assoc, sub_mul]
  abel

/-- When $\mathfrak{g}(x) = 0$ or $\deg \mathfrak{g}(x) < n$, the vector `polyToVec n g` of
coefficients of $\mathfrak{g}(x)$ belongs to $\langle \mathfrak{g}(x) \rangle$. -/
theorem polyToVec_mem_principalSkewCode
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ}
    {g : SkewPoly α hα} (hg : g = 0 ∨ g.natDegree < n) :
    polyToVec n g ∈ principalSkewCode α hα γ n g :=
  ⟨1, 0, by simp [vecToPoly_polyToVec_of_natDegree_lt hg]⟩

/-- If $\mathfrak{c} \in \langle \mathfrak{g}(x) \rangle$ and $\deg(x^i \mathfrak{c}(x)) < n$, then
the coefficient vector of $x^i \mathfrak{c}(x)$ belongs to $\langle \mathfrak{g}(x) \rangle$. -/
theorem X_pow_mul_mem_principalSkewCode
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ} {g : SkewPoly α hα}
    {c : Fin n → Z4Omega} (hc : c ∈ principalSkewCode α hα γ n g) (i : ℕ)
    (hdeg : ((OreExtension.X : SkewPoly α hα) ^ i * vecToPoly c).natDegree < n) :
    polyToVec n ((OreExtension.X : SkewPoly α hα) ^ i * vecToPoly c) ∈
      principalSkewCode α hα γ n g := by
  rcases hc with ⟨a, q, h⟩
  refine ⟨OreExtension.X ^ i * a, OreExtension.X ^ i * q, ?_⟩
  rw [vecToPoly_polyToVec_of_natDegree_lt (Or.inr hdeg), h, mul_add, mul_assoc, mul_assoc]

/-- **Theorem 3** (Section 3, lines 195–199): if $\mathfrak{C} \subseteq \mathfrak{R}^n$ is a
$(\text{\textbaro}, \mathfrak{d}, \gamma)$-CC code of length $n > 0$ and $\mathfrak{g}(x)$ is a
minimum-degree polynomial in $\mathfrak{C}$ having unit leading coefficient in $\mathfrak{R}$, then
$\mathfrak{C} = \langle \mathfrak{g}(x) \rangle$ and $\mathfrak{g}(x) \mid_r (x^n - \gamma)$. -/
theorem eq_principalSkewCode_and_rightDvd_of_min_degree
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ} (hn : 0 < n)
    (C : Submodule Z4Omega (Fin n → Z4Omega))
    (hC : IsSkewConstacyclicCode α hα γ C)
    (g : SkewPoly α hα) (hg_deg : g.natDegree < n)
    (hg_mem : polyToVec n g ∈ C) (hg_unit : IsUnit g.leadingCoeff)
    (hg_min : ∀ c ∈ C, c ≠ 0 → g.natDegree ≤ (vecToPoly (α := α) (hα := hα) c).natDegree) :
    C = principalSkewCode α hα γ n g ∧
      RightDvd g ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ) := by
  let f : SkewPoly α hα := (OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ
  have hf_unit : IsUnit f.leadingCoeff :=
    (monic_X_pow_sub_C (α := α) (hα := hα) hn γ).isUnit_leadingCoeff
  have hf_deg : f.natDegree = n := natDegree_X_pow_sub_C hn γ
  have hg_vec : vecToPoly (polyToVec n g) = g :=
    vecToPoly_polyToVec_of_natDegree_lt (Or.inr hg_deg)
  have hmod_mem : ∀ a : SkewPoly α hα,
      polyToVec n (OreExtension.modByUnit (a * g) hf_unit) ∈ C := fun a ↦ by
    have h := (isSkewConstacyclicCode_iff_forall_mul_mod_mem α hα γ hn C).mp hC
      a (polyToVec n g) hg_mem
    rwa [hg_vec] at h
  have hrem_zero : ∀ r : SkewPoly α hα,
      (r = 0 ∨ r.natDegree < g.natDegree) → polyToVec n r ∈ C → r = 0 := by
    intro r hr hrmem
    rcases hr with rfl | hlt
    · rfl
    · by_contra hne
      have hr_vec : vecToPoly (polyToVec n r) = r :=
        vecToPoly_polyToVec_of_natDegree_lt (Or.inr (hlt.trans hg_deg))
      have hvec_ne : polyToVec n r ≠ 0 := fun h0 ↦ hne (by rw [← hr_vec, h0, vecToPoly_zero])
      have hle := hg_min (polyToVec n r) hrmem hvec_ne
      rw [hr_vec] at hle
      exact not_lt_of_ge hle hlt
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · intro c hc
    let q := OreExtension.divByUnit (vecToPoly (α := α) (hα := hα) c) hg_unit
    let r := OreExtension.modByUnit (vecToPoly (α := α) (hα := hα) c) hg_unit
    have hdiv : vecToPoly c = q * g + r :=
      (OreExtension.divByUnit_mul_add_modByUnit (vecToPoly c) hg_unit).symm
    have hr_deg : r = 0 ∨ r.natDegree < g.natDegree :=
      OreExtension.modByUnit_eq_zero_or_natDegree_lt (vecToPoly c) hg_unit
    have hqg_deg : (q * g).natDegree < f.natDegree := by
      have hqg_eq : q * g = vecToPoly c - r := eq_sub_of_add_eq hdiv.symm
      rw [hqg_eq, hf_deg]
      refine (OreExtension.natDegree_sub_le _ _).trans_lt (max_lt (natDegree_vecToPoly_lt hn c) ?_)
      rcases hr_deg with h0 | hlt
      · simpa [h0] using hn
      · exact hlt.trans hg_deg
    have hqg_mod : OreExtension.modByUnit (q * g) hf_unit = q * g :=
      (OreExtension.eq_divByUnit_and_modByUnit_of_eq hf_unit (s := 0) (by simp)
        (Or.inr hqg_deg)).2.symm
    have hqg_mem : polyToVec n (q * g) ∈ C := by
      rw [← hqg_mod]; exact hmod_mem q
    have hr_mem : polyToVec n r ∈ C := by
      have hr_eq : polyToVec n r = c - polyToVec n (q * g) :=
        eq_sub_of_add_eq' (by rw [← polyToVec_add, ← hdiv, polyToVec_vecToPoly])
      rw [hr_eq]
      exact C.sub_mem hc hqg_mem
    have hr0 : r = 0 := hrem_zero r hr_deg hr_mem
    rw [hr0, add_zero] at hdiv
    exact ⟨q, 0, by rw [hdiv, zero_mul, add_zero]⟩
  · rintro c ⟨a, q, hc⟩
    have hag : a * g = (-q) * f + vecToPoly c := by rw [hc, neg_mul]; abel
    have hmod : OreExtension.modByUnit (a * g) hf_unit = vecToPoly c :=
      (OreExtension.eq_divByUnit_and_modByUnit_of_eq hf_unit hag
        (Or.inr (by rw [hf_deg]; exact natDegree_vecToPoly_lt hn c))).2.symm
    have hmem := hmod_mem a
    rwa [hmod, polyToVec_vecToPoly] at hmem
  · let h := OreExtension.divByUnit f hg_unit
    let r := OreExtension.modByUnit f hg_unit
    have hdiv : f = h * g + r := (OreExtension.divByUnit_mul_add_modByUnit f hg_unit).symm
    have hr_deg : r = 0 ∨ r.natDegree < g.natDegree :=
      OreExtension.modByUnit_eq_zero_or_natDegree_lt f hg_unit
    have hhg : (-h) * g = (-1) * f + r := by rw [hdiv, neg_mul, neg_one_mul]; abel
    have hr_lt_f : r = 0 ∨ r.natDegree < f.natDegree :=
      hr_deg.elim Or.inl fun hlt ↦ Or.inr (by rw [hf_deg]; exact hlt.trans hg_deg)
    have hmod : OreExtension.modByUnit ((-h) * g) hf_unit = r :=
      (OreExtension.eq_divByUnit_and_modByUnit_of_eq hf_unit hhg hr_lt_f).2.symm
    have hr_mem : polyToVec n r ∈ C := by rw [← hmod]; exact hmod_mem (-h)
    have hr0 : r = 0 := hrem_zero r hr_deg hr_mem
    rw [hr0, add_zero] at hdiv
    exact ⟨h, hdiv⟩

/-- Right multiplication of a nonzero skew polynomial by a polynomial $\mathfrak{g}(x)$ with unit
leading coefficient preserves nonvanishing and adds natural degrees. -/
theorem mul_ne_zero_and_natDegree_mul_of_isUnit_leadingCoeff
    {α : Z4Omega} {hα : IsValidAlpha α} {p g : SkewPoly α hα}
    (hg : IsUnit g.leadingCoeff) (hp : p ≠ 0) :
    p * g ≠ 0 ∧ (p * g).natDegree = p.natDegree + g.natDegree := by
  rcases hg with ⟨u, hu⟩
  have h1 : ∀ k : ℕ, (thetaAlgHom : Z4Omega → Z4Omega)^[k] (u : Z4Omega) *
      (thetaAlgHom : Z4Omega → Z4Omega)^[k] (↑u⁻¹ : Z4Omega) = 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← map_mul, ih, map_one]
  have htop : OreExtension.coeff (p * g) (p.natDegree + g.natDegree) ≠ 0 := by
    rw [OreExtension.coeff_mul_degree_add_degree, ← hu]
    intro h0
    have hinv : p.leadingCoeff *
        ((thetaAlgHom : Z4Omega → Z4Omega)^[p.natDegree] (u : Z4Omega) *
          (thetaAlgHom : Z4Omega → Z4Omega)^[p.natDegree] (↑u⁻¹ : Z4Omega)) = 0 := by
      rw [← mul_assoc, h0, zero_mul]
    rw [h1 p.natDegree, mul_one] at hinv
    exact hp (OreExtension.leadingCoeff_eq_zero.mp hinv)
  refine ⟨fun hpg ↦ htop (by rw [hpg, OreExtension.coeff_zero]), ?_⟩
  exact (OreExtension.natDegree_mul_le p g).antisymm (OreExtension.le_natDegree_of_ne_zero htop)

/-- Every right divisor $\mathfrak{g}(x)$ of $x^n - \gamma$ ($n > 0$) with unit leading coefficient
has degree $\deg \mathfrak{g}(x) \le n$. -/
theorem natDegree_le_of_rightDvd_X_pow_sub_C
    {α : Z4Omega} {hα : IsValidAlpha α} {n : ℕ} (hn : 0 < n) {γ : Z4Omega}
    {g : SkewPoly α hα}
    (hdvd : RightDvd g ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ))
    (hg_unit : IsUnit g.leadingCoeff) :
    g.natDegree ≤ n := by
  rcases hdvd with ⟨h, hh⟩
  have hf_ne : ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ) ≠ 0 :=
    (monic_X_pow_sub_C (α := α) (hα := hα) hn γ).ne_zero
  have hh_ne : h ≠ 0 := fun h0 ↦ hf_ne (by rw [hh, h0, zero_mul])
  have hdeg := (mul_ne_zero_and_natDegree_mul_of_isUnit_leadingCoeff hg_unit hh_ne).2
  rw [← hh, natDegree_X_pow_sub_C hn γ] at hdeg
  omega

/-- When $\mathfrak{g}(x) \mid_r (x^n - \gamma)$ ($n > 0$) and $\mathfrak{g}(x)$ has unit leading
coefficient, a vector $\mathfrak{c} \in \mathfrak{R}^n$ belongs to the principal code
$\langle \mathfrak{g}(x) \rangle$ if and only if $\mathfrak{c}(x) = \mathfrak{a}(x)\mathfrak{g}(x)$
for some skew polynomial $\mathfrak{a}(x)$ with $\mathfrak{a}(x) = 0$ or
$\deg \mathfrak{a}(x) < n - \deg \mathfrak{g}(x)$ (Section 3, lines 200–231). -/
theorem mem_principalSkewCode_iff_exists_natDegree_lt
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ} (hn : 0 < n)
    {g : SkewPoly α hα}
    (hdvd : RightDvd g ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ))
    (hg_unit : IsUnit g.leadingCoeff) (c : Fin n → Z4Omega) :
    c ∈ principalSkewCode α hα γ n g ↔
      ∃ a : SkewPoly α hα,
        (a = 0 ∨ a.natDegree < n - g.natDegree) ∧ vecToPoly c = a * g := by
  have hg_le : g.natDegree ≤ n := natDegree_le_of_rightDvd_X_pow_sub_C hn hdvd hg_unit
  rcases hdvd with ⟨h, hh⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨a, q, hc⟩
    let a' := a + q * h
    have ha'_eq : vecToPoly (α := α) (hα := hα) c = a' * g := by
      rw [hc, hh, add_mul, mul_assoc]
    refine ⟨a', ?_, ha'_eq⟩
    by_cases ha'0 : a' = 0
    · exact Or.inl ha'0
    · right
      have hdeg := (mul_ne_zero_and_natDegree_mul_of_isUnit_leadingCoeff hg_unit ha'0).2
      have hlt : (vecToPoly (α := α) (hα := hα) c).natDegree < n :=
        natDegree_vecToPoly_lt (α := α) (hα := hα) hn c
      rw [ha'_eq, hdeg] at hlt
      omega
  · rintro ⟨a, _, ha⟩
    exact ⟨a, 0, by rw [ha, zero_mul, add_zero]⟩

private theorem coeff_X_pow_mul_of_even {α : Z4Omega} {hα : IsValidAlpha α}
    (g : SkewPoly α hα) {m : ℕ} (hm : Even m) (j : ℕ) :
    OreExtension.coeff ((OreExtension.X : SkewPoly α hα) ^ m * g) j =
      if m ≤ j then OreExtension.coeff g (j - m) else 0 := by
  induction g using OreExtension.induction_on with
  | zero => simp
  | add l r p _ _ ih =>
    have hmon : (OreExtension.X : SkewPoly α hα) ^ m * OreExtension.monomial l r =
        OreExtension.monomial (m + l) r := by
      rw [← OreExtension.C_mul_X_pow_eq_monomial, ← mul_assoc, X_pow_mul_C_of_even hm r,
        mul_assoc, ← pow_add, OreExtension.C_mul_X_pow_eq_monomial]
    rw [mul_add, OreExtension.coeff_add, ih, hmon, OreExtension.coeff_add,
      OreExtension.coeff_monomial, OreExtension.coeff_monomial]
    by_cases hmj : m ≤ j
    · have hiff : (m + l = j) ↔ (l = j - m) := by omega
      simp [hmj, hiff]
    · have hne : m + l ≠ j := by omega
      simp [hmj, hne]

private theorem coeff_X_pow_mul_of_odd {α : Z4Omega} {hα : IsValidAlpha α}
    (g : SkewPoly α hα) {m : ℕ} (hm : Odd m) (j : ℕ) :
    OreExtension.coeff ((OreExtension.X : SkewPoly α hα) ^ m * g) j =
      if j < m - 1 then 0
      else if j = m - 1 then skewDeriv α hα (OreExtension.coeff g 0)
      else thetaAlgHom (OreExtension.coeff g (j - m)) +
        skewDeriv α hα (OreExtension.coeff g (j + 1 - m)) := by
  rcases hm with ⟨k, rfl⟩
  have hsub : 2 * k + 1 - 1 = 2 * k := Nat.add_sub_cancel _ 1
  have heven : Even (2 * k) := even_two_mul k
  rw [hsub, pow_succ', mul_assoc]
  cases j with
  | zero =>
    rw [OreExtension.coeff_X_mul_zero, coeff_X_pow_mul_of_even g heven 0]
    by_cases hk : k = 0
    · subst hk; simp
    · have hpos : 0 < 2 * k := by omega
      have hnot : ¬ 2 * k ≤ 0 := by omega
      simp [hpos, hnot]
  | succ l =>
    rw [OreExtension.coeff_X_mul_succ, coeff_X_pow_mul_of_even g heven l,
      coeff_X_pow_mul_of_even g heven (l + 1)]
    by_cases hlt : l + 1 < 2 * k
    · have h1 : ¬ 2 * k ≤ l := by omega
      have h2 : ¬ 2 * k ≤ l + 1 := by omega
      simp [hlt, h1, h2]
    · by_cases heq : l + 1 = 2 * k
      · have h1 : ¬ 2 * k ≤ l := by omega
        simp [heq, h1]
      · have h1 : 2 * k ≤ l := by omega
        have h2 : 2 * k ≤ l + 1 := by omega
        simp [hlt, heq, h1, h2]

/-- The $(n - \deg \mathfrak{g}) \times n$ generator matrix $G$ of the principal
$(\text{\textbaro}, \mathfrak{d}, \gamma)$-CC code $\mathfrak{C} = \langle \mathfrak{g}(x) \rangle$
(Section 3, Equations in lines 201–226), whose $i$-th row consists of the coefficients of
$x^i \mathfrak{g}(x)$ for $0 \le i < n - \deg \mathfrak{g}(x)$. -/
noncomputable def skewGenMatrix (α : Z4Omega) (hα : IsValidAlpha α) (n : ℕ)
    (g : SkewPoly α hα) :
    Matrix (Fin (n - g.natDegree)) (Fin n) Z4Omega :=
  fun i j ↦ OreExtension.coeff ((OreExtension.X : SkewPoly α hα) ^ i.1 * g) j.1

@[simp, grind =]
theorem skewGenMatrix_apply (α : Z4Omega) (hα : IsValidAlpha α) (n : ℕ)
    (g : SkewPoly α hα) (i : Fin (n - g.natDegree)) (j : Fin n) :
    skewGenMatrix α hα n g i j =
      OreExtension.coeff ((OreExtension.X : SkewPoly α hα) ^ i.1 * g) j.1 := rfl

/-- Explicit entry formula for an even row $i$ (`Even i.1`) of the generator matrix $G$
(Section 3, lines 210–226): the row is the shifted coefficient vector
$(0, \dots, 0, \mathfrak{g}_0, \mathfrak{g}_1, \dots, \mathfrak{g}_m, 0, \dots, 0)$. -/
theorem skewGenMatrix_even_row (α : Z4Omega) (hα : IsValidAlpha α) (n : ℕ)
    (g : SkewPoly α hα) (i : Fin (n - g.natDegree)) (hi : Even i.1) (j : Fin n) :
    skewGenMatrix α hα n g i j =
      if i.1 ≤ j.1 then OreExtension.coeff g (j.1 - i.1) else 0 :=
  coeff_X_pow_mul_of_even g hi j.1

/-- Explicit entry formula for an odd row $i$ (`Odd i.1`) of the generator matrix $G$
(Section 3, lines 210–226): the row has $\mathfrak{d}(\mathfrak{g}_0)$ in column $i - 1$ and
$\text{\textbaro}(\mathfrak{g}_{j - i}) + \mathfrak{d}(\mathfrak{g}_{j + 1 - i})$ in columns
$j \ge i$. -/
theorem skewGenMatrix_odd_row (α : Z4Omega) (hα : IsValidAlpha α) (n : ℕ)
    (g : SkewPoly α hα) (i : Fin (n - g.natDegree)) (hi : Odd i.1) (j : Fin n) :
    skewGenMatrix α hα n g i j =
      if j.1 < i.1 - 1 then 0
      else if j.1 = i.1 - 1 then skewDeriv α hα (OreExtension.coeff g 0)
      else thetaAlgHom (OreExtension.coeff g (j.1 - i.1)) +
        skewDeriv α hα (OreExtension.coeff g (j.1 + 1 - i.1)) :=
  coeff_X_pow_mul_of_odd g hi j.1

private theorem vecToPoly_eq_zero_or_natDegree_lt
    {α : Z4Omega} {hα : IsValidAlpha α} {k : ℕ} (u : Fin k → Z4Omega) :
    vecToPoly (α := α) (hα := hα) u = 0 ∨
      (vecToPoly (α := α) (hα := hα) u).natDegree < k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · left; apply OreExtension.ext; intro j; simp
  · exact Or.inr (natDegree_vecToPoly_lt hk u)

private theorem vecToPoly_mul_eq_zero_or_natDegree_lt
    {α : Z4Omega} {hα : IsValidAlpha α} {n : ℕ} {g : SkewPoly α hα}
    (hg_le : g.natDegree ≤ n) (u : Fin (n - g.natDegree) → Z4Omega) :
    vecToPoly (α := α) (hα := hα) u * g = 0 ∨
      (vecToPoly (α := α) (hα := hα) u * g).natDegree < n := by
  rcases vecToPoly_eq_zero_or_natDegree_lt (α := α) (hα := hα) u with h0 | hlt
  · exact Or.inl (by rw [h0, zero_mul])
  · right
    calc
      (vecToPoly u * g).natDegree ≤ (vecToPoly u).natDegree + g.natDegree :=
        OreExtension.natDegree_mul_le _ _
      _ < (n - g.natDegree) + g.natDegree := Nat.add_lt_add_right hlt _
      _ = n := Nat.sub_add_cancel hg_le

/-- The $\mathfrak{R}$-linear isomorphism
$\mathfrak{R}^{n - \deg \mathfrak{g}} \simeq_{\mathfrak{R}} \langle \mathfrak{g}(x) \rangle$
mapping a coordinate vector $u \in \mathfrak{R}^{n - \deg \mathfrak{g}}$ to the codeword with skew
polynomial $u(x)\mathfrak{g}(x) = \sum_{i=0}^{n - \deg \mathfrak{g} - 1} u_i x^i \mathfrak{g}(x)$
(Section 3, lines 228–231). -/
noncomputable def principalSkewCodeLinearEquiv
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ} (hn : 0 < n)
    {g : SkewPoly α hα}
    (hdvd : RightDvd g ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ))
    (hg_unit : IsUnit g.leadingCoeff) :
    (Fin (n - g.natDegree) → Z4Omega) ≃ₗ[Z4Omega] principalSkewCode α hα γ n g where
  toFun u :=
    ⟨polyToVec n (vecToPoly (α := α) (hα := hα) u * g),
      ⟨vecToPoly u, 0, by
        have hg_le := natDegree_le_of_rightDvd_X_pow_sub_C hn hdvd hg_unit
        rw [vecToPoly_polyToVec_of_natDegree_lt
          (vecToPoly_mul_eq_zero_or_natDegree_lt hg_le u), zero_mul, add_zero]⟩⟩
  map_add' u₁ u₂ := by
    apply Subtype.ext
    change polyToVec n (vecToPoly (α := α) (hα := hα) (u₁ + u₂) * g) =
      polyToVec n (vecToPoly (α := α) (hα := hα) u₁ * g) +
        polyToVec n (vecToPoly (α := α) (hα := hα) u₂ * g)
    rw [vecToPoly_add, add_mul, polyToVec_add]
  map_smul' r u := by
    apply Subtype.ext
    change polyToVec n (vecToPoly (α := α) (hα := hα) (r • u) * g) =
      r • polyToVec n (vecToPoly (α := α) (hα := hα) u * g)
    rw [vecToPoly_smul, mul_assoc, polyToVec_smul]
  invFun c :=
    polyToVec (n - g.natDegree) (OreExtension.divByUnit (vecToPoly c.1) hg_unit)
  left_inv u := by
    dsimp only
    have hg_le := natDegree_le_of_rightDvd_X_pow_sub_C hn hdvd hg_unit
    have hvec : vecToPoly (polyToVec n (vecToPoly (α := α) (hα := hα) u * g)) =
        vecToPoly u * g :=
      vecToPoly_polyToVec_of_natDegree_lt (vecToPoly_mul_eq_zero_or_natDegree_lt hg_le u)
    have hdiv : OreExtension.divByUnit (vecToPoly u * g) hg_unit = vecToPoly u :=
      (OreExtension.eq_divByUnit_and_modByUnit_of_eq hg_unit (r := 0) (by simp)
        (Or.inl rfl)).1.symm
    rw [hvec, hdiv, polyToVec_vecToPoly]
  right_inv c := by
    obtain ⟨a, ha_deg, ha_eq⟩ :=
      (mem_principalSkewCode_iff_exists_natDegree_lt α hα γ hn hdvd hg_unit c.1).mp c.2
    have hdiv : OreExtension.divByUnit (vecToPoly c.1) hg_unit = a :=
      (OreExtension.eq_divByUnit_and_modByUnit_of_eq hg_unit (r := 0)
        (by rw [ha_eq, add_zero]) (Or.inl rfl)).1.symm
    apply Subtype.ext
    change polyToVec n (vecToPoly (polyToVec (n - g.natDegree)
      (OreExtension.divByUnit (vecToPoly c.1) hg_unit)) * g) = c.1
    rw [hdiv, vecToPoly_polyToVec_of_natDegree_lt ha_deg, ← ha_eq, polyToVec_vecToPoly]

/-- Every codeword produced by `principalSkewCodeLinearEquiv` is the linear combination of the rows
of the generator matrix `skewGenMatrix`:
$(u G)_j = \sum_{i=0}^{n - \deg \mathfrak{g} - 1} u_i G_{i, j}$. -/
theorem principalSkewCodeLinearEquiv_apply_coeff
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ} (hn : 0 < n)
    {g : SkewPoly α hα}
    (hdvd : RightDvd g ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ))
    (hg_unit : IsUnit g.leadingCoeff)
    (u : Fin (n - g.natDegree) → Z4Omega) (j : Fin n) :
    (principalSkewCodeLinearEquiv α hα γ hn hdvd hg_unit u).1 j =
      ∑ i : Fin (n - g.natDegree), u i * skewGenMatrix α hα n g i j := by
  change OreExtension.coeff (vecToPoly u * g) j.1 = _
  unfold vecToPoly
  rw [Finset.sum_mul, OreExtension.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← OreExtension.C_mul_X_pow_eq_monomial, mul_assoc, OreExtension.coeff_C_mul,
    skewGenMatrix_apply]

/-- The $\mathfrak{R}$-basis $\{ \mathfrak{g}(x), x\mathfrak{g}(x), \dots,
x^{n - \deg \mathfrak{g} - 1}\mathfrak{g}(x) \}$ of the principal
$(\text{\textbaro}, \mathfrak{d}, \gamma)$-CC code $\mathfrak{C} = \langle \mathfrak{g}(x) \rangle$
(Section 3, line 228). -/
noncomputable def principalSkewCodeBasis
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ} (hn : 0 < n)
    {g : SkewPoly α hα}
    (hdvd : RightDvd g ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ))
    (hg_unit : IsUnit g.leadingCoeff) :
    Module.Basis (Fin (n - g.natDegree)) Z4Omega (principalSkewCode α hα γ n g) :=
  Module.Basis.ofEquivFun (principalSkewCodeLinearEquiv α hα γ hn hdvd hg_unit).symm

/-- Finite type instance on the principal skew code $\langle \mathfrak{g}(x) \rangle \subseteq
\mathfrak{R}^n$. -/
noncomputable instance instFintypePrincipalSkewCode
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) (n : ℕ) (g : SkewPoly α hα) :
    Fintype (principalSkewCode α hα γ n g) :=
  Fintype.ofFinite _

/-- **Proposition 4 (Freeness)** (Section 3, lines 229–231): if $\mathfrak{g}(x) \mid_r
(x^n - \gamma)$ ($n > 0$) has unit leading coefficient, then the
$(\text{\textbaro}, \mathfrak{d}, \gamma)$-CC code $\mathfrak{C} = \langle \mathfrak{g}(x) \rangle$
is a free $\mathfrak{R}$-module. -/
theorem free_principalSkewCode
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ} (hn : 0 < n)
    {g : SkewPoly α hα}
    (hdvd : RightDvd g ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ))
    (hg_unit : IsUnit g.leadingCoeff) :
    Module.Free Z4Omega (principalSkewCode α hα γ n g) :=
  Module.Free.of_basis (principalSkewCodeBasis α hα γ hn hdvd hg_unit)

/-- **Proposition 4 (Cardinality)** (Section 3, lines 229–231): if $\mathfrak{g}(x) \mid_r
(x^n - \gamma)$ ($n > 0$) has unit leading coefficient, then
$|\mathfrak{C}| = |\mathfrak{R}^{n - \deg \mathfrak{g}(x)}|$. -/
theorem card_principalSkewCode
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ} (hn : 0 < n)
    {g : SkewPoly α hα}
    (hdvd : RightDvd g ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ))
    (hg_unit : IsUnit g.leadingCoeff) :
    Fintype.card (principalSkewCode α hα γ n g) =
      Fintype.card (Fin (n - g.natDegree) → Z4Omega) :=
  Fintype.card_congr (principalSkewCodeLinearEquiv α hα γ hn hdvd hg_unit).toEquiv.symm

/-- **Proposition 4 (Explicit size $16^{n - \deg \mathfrak{g}(x)}$)** (Section 3, lines 229–231):
if $\mathfrak{g}(x) \mid_r (x^n - \gamma)$ ($n > 0$) has unit leading coefficient, then
$|\langle \mathfrak{g}(x) \rangle| = 16^{n - \deg \mathfrak{g}(x)}$. -/
theorem natCard_principalSkewCode
    (α : Z4Omega) (hα : IsValidAlpha α) (γ : Z4Omega) {n : ℕ} (hn : 0 < n)
    {g : SkewPoly α hα}
    (hdvd : RightDvd g ((OreExtension.X : SkewPoly α hα) ^ n - OreExtension.C γ))
    (hg_unit : IsUnit g.leadingCoeff) :
    Nat.card (principalSkewCode α hα γ n g) = 16 ^ (n - g.natDegree) := by
  rw [Nat.card_eq_fintype_card, card_principalSkewCode α hα γ hn hdvd hg_unit,
    Fintype.card_fun, card_z4Omega, Fintype.card_fin]

/-! ### 6. Construction 1 / Algorithm 1 and Section 5 Example 1 -/

/-- The constant-part $\mathbb{Z}_4$-matrix $M_1$ in the decomposition $G = M_1 + \omega M_2$ of a
matrix $G$ over $\mathfrak{R} = \mathbb{Z}_4 + \omega\mathbb{Z}_4$ (Section 3, Construction 1,
line 234). -/
def matPartA {k n : ℕ} (G : Matrix (Fin k) (Fin n) Z4Omega) :
    Matrix (Fin k) (Fin n) (ZMod 4) :=
  fun i j ↦ (G i j).a

/-- The $\omega$-part $\mathbb{Z}_4$-matrix $M_2$ in the decomposition $G = M_1 + \omega M_2$ of a
matrix $G$ over $\mathfrak{R} = \mathbb{Z}_4 + \omega\mathbb{Z}_4$ (Section 3, Construction 1,
line 234). -/
def matPartB {k n : ℕ} (G : Matrix (Fin k) (Fin n) Z4Omega) :
    Matrix (Fin k) (Fin n) (ZMod 4) :=
  fun i j ↦ (G i j).b

@[simp, grind =]
theorem matPartA_apply {k n : ℕ} (G : Matrix (Fin k) (Fin n) Z4Omega)
    (i : Fin k) (j : Fin n) :
    matPartA G i j = (G i j).a := rfl

@[simp, grind =]
theorem matPartB_apply {k n : ℕ} (G : Matrix (Fin k) (Fin n) Z4Omega)
    (i : Fin k) (j : Fin n) :
    matPartB G i j = (G i j).b := rfl

/-- Decomposition $G = M_1 + \omega M_2$ entrywise for any matrix $G$ over $\mathfrak{R}$
(Section 3, Construction 1 / Algorithm 1 Step 3, lines 234 & 263). -/
theorem matrix_eq_ofZ4_matPartA_add_omega_mul_ofZ4_matPartB
    {k n : ℕ} (G : Matrix (Fin k) (Fin n) Z4Omega) (i : Fin k) (j : Fin n) :
    G i j = ofZ4 (matPartA G i j) + ω * ofZ4 (matPartB G i j) :=
  (eq_ofZ4_add_omega_mul_ofZ4 (G i j)).symm

/-- The $2k \times 2n$ block generator matrix
$G_M = \begin{bmatrix} a M_1 & b M_1 \\ c M_2 & d M_2 \end{bmatrix}$ over $\mathbb{Z}_4$ associated
to $N = \begin{bmatrix} a & b \\ c & d \end{bmatrix} \in M_{2 \times 2}(\mathbb{Z}_4)$ and
$G = M_1 + \omega M_2 \in M_{k \times n}(\mathfrak{R})$ (Section 3, Construction 1 / Algorithm 1
Step 4, lines 234–237 & 264). -/
def constructionOneMatrix {k n : ℕ} (N : Matrix (Fin 2) (Fin 2) (ZMod 4))
    (G : Matrix (Fin k) (Fin n) Z4Omega) :
    Matrix (Fin (2 * k)) (Fin (2 * n)) (ZMod 4) :=
  fun i j ↦
    if hi : i.1 < k then
      if hj : j.1 < n then
        N 0 0 * matPartA G ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else
        N 0 1 * matPartA G ⟨i.1, hi⟩ ⟨j.1 - n, by have := j.2; omega⟩
    else
      if hj : j.1 < n then
        N 1 0 * matPartB G ⟨i.1 - k, by have := i.2; omega⟩ ⟨j.1, hj⟩
      else
        N 1 1 * matPartB G ⟨i.1 - k, by have := i.2; omega⟩ ⟨j.1 - n, by have := j.2; omega⟩

/-- The linear code $\mathfrak{C}_M \subseteq \mathbb{Z}_4^{2n}$ over $\mathbb{Z}_4$ generated by
the rows of $G_M = \begin{bmatrix} a M_1 & b M_1 \\ c M_2 & d M_2 \end{bmatrix}$
(Section 3, Construction 1 / Algorithm 1 Step 5, lines 236 & 265). -/
def constructionOneCode {k n : ℕ} (N : Matrix (Fin 2) (Fin 2) (ZMod 4))
    (G : Matrix (Fin k) (Fin n) Z4Omega) :
    Submodule (ZMod 4) (Fin (2 * n) → ZMod 4) :=
  Submodule.span (ZMod 4) (Set.range (constructionOneMatrix N G))

theorem row_mem_constructionOneCode {k n : ℕ} (N : Matrix (Fin 2) (Fin 2) (ZMod 4))
    (G : Matrix (Fin k) (Fin n) Z4Omega) (i : Fin (2 * k)) :
    constructionOneMatrix N G i ∈ constructionOneCode N G :=
  Submodule.subset_span ⟨i, rfl⟩

/-- The matrix $N_1 = \begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix} \in
M_{2 \times 2}(\mathbb{Z}_4)$ used in Construction 1 (Section 3, lines 240–243). -/
def matrixN1 : Matrix (Fin 2) (Fin 2) (ZMod 4) :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else 1

/-- The matrix $N_2 = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix} \in
M_{2 \times 2}(\mathbb{Z}_4)$ used in Construction 1 (Section 3, lines 243–246). -/
def matrixN2 : Matrix (Fin 2) (Fin 2) (ZMod 4) :=
  Matrix.of fun i j ↦ if i = 0 then 1 else (if j = 0 then 0 else 1)

/-- The matrix $N_3 = \begin{bmatrix} 2 & 1 \\ 3 & 2 \end{bmatrix} \in
M_{2 \times 2}(\mathbb{Z}_4)$ used in Construction 1 (Section 3, lines 246–249). -/
def matrixN3 : Matrix (Fin 2) (Fin 2) (ZMod 4) :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 3 else 2)

/-- Coefficient table for the degree-$11$ generator polynomial
$\mathfrak{g}(x) = x^{11} + \omega x^{10} + 2x^9 + (2\omega + 1)x^8 + x^6 + x^5 + (\omega + 3)x^4
+ 3x^3 + (3\omega + 2)x^2 + x + \omega + 1$ of Section 5, Example 1 (lines 520–523). -/
def exampleOneGCoeff : ℕ → Z4Omega
  | 0 => ω + 1 | 1 => 1 | 2 => 3 * ω + 2 | 3 => 3 | 4 => ω + 3 | 5 => 1
  | 6 => 1 | 8 => 2 * ω + 1 | 9 => 2 | 10 => ω | 11 => 1 | _ => 0

/-- The degree-$11$ generator skew polynomial
$\mathfrak{g}(x) = x^{11} + \omega x^{10} + 2x^9 + (2\omega + 1)x^8 + x^6 + x^5 + (\omega + 3)x^4
+ 3x^3 + (3\omega + 2)x^2 + x + \omega + 1 \in
\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ with $\alpha = 1 + 2\omega$ from Section 5,
Example 1 (lines 520–523). -/
noncomputable def exampleOneG : SkewPoly (1 + 2 * ω) isValidAlpha_one_add_two_omega :=
  vecToPoly (n := 12) (fun i ↦ exampleOneGCoeff i.1)

/-- Coefficient table for the degree-$3$ quotient polynomial
$\mathfrak{q}(x) = x^3 + (\omega + 3)x^2 + x + \omega + 2$ of Section 5, Example 1
(lines 521–523). -/
def exampleOneQCoeff : ℕ → Z4Omega
  | 0 => ω + 2 | 1 => 1 | 2 => ω + 3 | 3 => 1 | _ => 0

/-- The degree-$3$ left quotient skew polynomial
$\mathfrak{q}(x) = x^3 + (\omega + 3)x^2 + x + \omega + 2 \in
\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ with $\alpha = 1 + 2\omega$ from Section 5,
Example 1 (lines 521–523). -/
noncomputable def exampleOneQ : SkewPoly (1 + 2 * ω) isValidAlpha_one_add_two_omega :=
  vecToPoly (n := 4) (fun i ↦ exampleOneQCoeff i.1)

@[simp, grind =]
theorem coeff_exampleOneG (j : ℕ) :
    OreExtension.coeff exampleOneG j = exampleOneGCoeff j := by
  unfold exampleOneG
  rw [coeff_vecToPoly]
  split_ifs with h
  · rfl
  · match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => omega
    | n + 12 => rfl

@[simp, grind =]
theorem coeff_exampleOneQ (j : ℕ) :
    OreExtension.coeff exampleOneQ j = exampleOneQCoeff j := by
  unfold exampleOneQ
  rw [coeff_vecToPoly]
  split_ifs with h
  · rfl
  · match j with
    | 0 | 1 | 2 | 3 => omega
    | n + 4 => rfl

@[simp, grind =]
theorem natDegree_exampleOneG : exampleOneG.natDegree = 11 := by
  refine le_antisymm ?_ (OreExtension.le_natDegree_of_ne_zero ?_)
  · refine OreExtension.natDegree_le_iff.mpr fun j hj ↦ ?_
    rw [coeff_exampleOneG]
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => omega
    | n + 12 => rfl
  · rw [coeff_exampleOneG]; decide

theorem monic_exampleOneG : exampleOneG.Monic := by
  rw [OreExtension.monic_iff, OreExtension.leadingCoeff_def, natDegree_exampleOneG,
    coeff_exampleOneG]
  rfl

/-- **Section 5, Example 1 (Factorization)** (lines 521–523): in
$\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ with $\alpha = 1 + 2\omega$,
$(x^3 + (\omega + 3)x^2 + x + \omega + 2)(x^{11} + \omega x^{10} + 2x^9 + (2\omega + 1)x^8 + x^6
+ x^5 + (\omega + 3)x^4 + 3x^3 + (3\omega + 2)x^2 + x + \omega + 1) = x^{14} + 3 = x^{14} - 1$. -/
theorem exampleOneQ_mul_exampleOneG :
    exampleOneQ * exampleOneG =
      (OreExtension.X : SkewPoly (1 + 2 * ω) isValidAlpha_one_add_two_omega) ^ 14 -
        OreExtension.C 1 := by
  have hQ_deg : exampleOneQ.natDegree ≤ 3 :=
    Nat.le_of_lt_succ (natDegree_vecToPoly_lt (by decide : 0 < 4) _)
  have hG_deg : exampleOneG.natDegree ≤ 11 := by rw [natDegree_exampleOneG]
  have hQ_expand : exampleOneQ =
      OreExtension.C (exampleOneQCoeff 0) * OreExtension.X ^ 0 +
      OreExtension.C (exampleOneQCoeff 1) * OreExtension.X ^ 1 +
      OreExtension.C (exampleOneQCoeff 2) * OreExtension.X ^ 2 +
      OreExtension.C (exampleOneQCoeff 3) * OreExtension.X ^ 3 := by
    unfold exampleOneQ vecToPoly
    rw [Fin.sum_univ_four]
    simp only [Fin.coe_ofNat_eq_mod, ← OreExtension.C_mul_X_pow_eq_monomial]
  apply OreExtension.ext
  intro j
  by_cases hj : j < 15
  · rw [hQ_expand, add_mul, add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
      OreExtension.coeff_add, OreExtension.coeff_add, OreExtension.coeff_add,
      OreExtension.coeff_C_mul, OreExtension.coeff_C_mul,
      OreExtension.coeff_C_mul, OreExtension.coeff_C_mul,
      coeff_X_pow_mul_of_even exampleOneG (by decide : Even 0),
      coeff_X_pow_mul_of_odd exampleOneG (by decide : Odd 1),
      coeff_X_pow_mul_of_even exampleOneG (by decide : Even 2),
      coeff_X_pow_mul_of_odd exampleOneG (by decide : Odd 3),
      OreExtension.coeff_sub, OreExtension.X_pow_eq_monomial, OreExtension.coeff_monomial,
      OreExtension.coeff_C]
    simp only [coeff_exampleOneG]
    generalize hfin : (⟨j, hj⟩ : Fin 15) = jfin
    have hj_eq : j = jfin.1 := by rw [← hfin]
    rw [hj_eq]
    clear hfin hj hj_eq j
    revert jfin
    decide
  · have hlt : 14 < j := by omega
    rw [OreExtension.coeff_mul_eq_zero_of_natDegree_le hQ_deg hG_deg hlt,
      OreExtension.coeff_eq_zero_of_natDegree_lt
        (by rwa [natDegree_X_pow_sub_C (by decide : 0 < 14) (1 : Z4Omega)])]

/-- In $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$, $x^{14} + 3 = x^{14} - 1$, so
`exampleOneQ * exampleOneG = X ^ 14 + C 3`. -/
theorem exampleOneQ_mul_exampleOneG_eq_add_three :
    exampleOneQ * exampleOneG =
      (OreExtension.X : SkewPoly (1 + 2 * ω) isValidAlpha_one_add_two_omega) ^ 14 +
        OreExtension.C 3 := by
  rw [exampleOneQ_mul_exampleOneG, sub_eq_add_neg, ← map_neg]
  rfl

/-- **Section 5, Example 1 (Right divisibility)** (line 520): $\mathfrak{g}(x)$ is a right divisor
of $x^{14} - 1 = x^{14} + 3$ in $\mathfrak{R}[x; \text{\textbaro}, \mathfrak{d}]$ with
$\alpha = 1 + 2\omega$. -/
theorem rightDvd_exampleOneG :
    RightDvd exampleOneG
      ((OreExtension.X : SkewPoly (1 + 2 * ω) isValidAlpha_one_add_two_omega) ^ 14 -
        OreExtension.C 1) :=
  ⟨exampleOneQ, exampleOneQ_mul_exampleOneG.symm⟩

/-- The $(\text{\textbaro}, \mathfrak{d})$-cyclic code $\mathfrak{C} = \langle \mathfrak{g}(x)
\rangle \subseteq \mathfrak{R}^{14}$ of length $n = 14$ from Section 5, Example 1 (line 520). -/
noncomputable def exampleOneCode : Submodule Z4Omega (Fin 14 → Z4Omega) :=
  principalSkewCode (1 + 2 * ω) isValidAlpha_one_add_two_omega 1 14 exampleOneG

/-- The code `exampleOneCode` of Section 5, Example 1 is a $(\text{\textbaro}, \mathfrak{d})$-cyclic
code of length $14$ over $\mathfrak{R}$. -/
theorem isSkewCyclicCode_exampleOneCode :
    IsSkewCyclicCode (1 + 2 * ω) isValidAlpha_one_add_two_omega exampleOneCode :=
  isSkewConstacyclicCode_principalSkewCode (1 + 2 * ω) isValidAlpha_one_add_two_omega 1
    (by decide) exampleOneG

/-- The $(\text{\textbaro}, \mathfrak{d})$-cyclic code $\mathfrak{C} = \langle \mathfrak{g}(x)
\rangle \subseteq \mathfrak{R}^{14}$ of Section 5, Example 1 has cardinality
$16^{14 - 11} = 16^3 = 4^6 = 4096$. -/
theorem natCard_exampleOneCode :
    Nat.card exampleOneCode = 16 ^ 3 := by
  unfold exampleOneCode
  rw [natCard_principalSkewCode (1 + 2 * ω) isValidAlpha_one_add_two_omega 1 (by decide)
    rightDvd_exampleOneG monic_exampleOneG.isUnit_leadingCoeff, natDegree_exampleOneG]

end Z4Omega

end Papers.arxiv_2412_10212
