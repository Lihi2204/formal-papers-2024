module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gedeana Pantoja da Silva, Alexandre
   Casassola Gonçalves, Ferreira da Silva Rafael, "On the Calculus of the Spectrum of the
   Laplacian for functions in Lens Spaces", arXiv:2411.03525, https://arxiv.org/abs/2411.03525.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Tactic.NormNum

/-!
# Congruence Lattices and Norm Slices for Lens Spaces

This module formalizes the first part of Section 2 (*Preliminaries and Notation*) of Gedeana
Pantoja da Silva, Alexandre Casassola Gonçalves, and Ferreira da Silva Rafael, *"On the Calculus
of the spectrum of the Laplacian for functions in Lens Spaces"* (`arXiv:2411.03525`, 2025-03-12
revision), under standard Lean axioms.

Given a modulus `p : ℕ`, ambient rank `m : ℕ`, and weights `q : Fin m → ℕ`, the index set
$M = \{1, \dots, m\}$ is represented by `(Finset.univ : Finset (Fin m))` and an arbitrary subset
$U \subseteq M$ by `U : Finset (Fin m)`. Integer tuples indexed by $U$ are functions `x : U → ℤ`,
linked at $U = M$ to full tuples `Fin m → ℤ` via the `ℤ`-linear isomorphism `univPiLinearEquiv`
(with underlying bijection `univPiEquiv`).

## Main declarations

- `Papers.arxiv_2411_03525.univPiLinearEquiv`, `Papers.arxiv_2411_03525.univPiEquiv`:
  canonical `ℤ`-linear and type equivalences `((Finset.univ : Finset (Fin m)) → ℤ) ≃ₗ[ℤ]
  (Fin m → ℤ)`.
- `Papers.arxiv_2411_03525.l1Norm`: the $\ell^1$-norm $\|x\|_1 = \sum_i |x_i|$ of a finite
  integer tuple `x : α → ℤ`, valued in `ℕ`.
- `Papers.arxiv_2411_03525.congruenceSubmodule`, `Papers.arxiv_2411_03525.congruenceLattice`:
  the congruence lattice $\mathcal{L}(U) = \{x \in \mathbb{Z}^U : \sum_{i \in U} x_i q_i \equiv 0
  \pmod{p}\}$ as a `ℤ`-submodule (`Submodule ℤ (U → ℤ)`) and its underlying `Set (U → ℤ)`,
  together with the full-space counterparts `fullCongruenceSubmodule` and `fullCongruenceLattice`.
- `Papers.arxiv_2411_03525.omegaSet`, `Papers.arxiv_2411_03525.omegaFinset`,
  `Papers.arxiv_2411_03525.fullOmegaSet`, `Papers.arxiv_2411_03525.fullOmegaFinset`: the
  $\ell^1$-norm slices $\Omega(U, k) = \{x \in \mathcal{L}(U) : \|x\|_1 = k\}$ and $\Omega(M, k)$
  on `Fin m → ℤ`, with unconditional set-to-finset coherence
  `(omegaFinset p q U k : Set (U → ℤ)) = omegaSet p q U k`.
- `Papers.arxiv_2411_03525.boundedSliceSet`, `Papers.arxiv_2411_03525.boundedSliceFinset`: the
  coordinate-bounded congruence slices $C(U, k) = \{x \in \Omega(U, k) : \forall i \in U,\;
  |x_i| < p\}$.
- `Papers.arxiv_2411_03525.congruenceCount`, `Papers.arxiv_2411_03525.totalCongruenceCount`,
  `Papers.arxiv_2411_03525.gammaCoeff`: the counting invariants
  $N_{\mathcal{L}}(U, k) = |\Omega(U, k)|$, $N_{\mathcal{L}}(k) = N_{\mathcal{L}}(M, k)$, and
  $\gamma(U, k) = |C(U, k)|$, with large-norm vanishing (`gammaCoeff_eq_zero_of_ge`) and
  negation-involution parity (`even_gammaCoeff_of_pos`, `even_congruenceCount_of_pos`,
  `even_totalCongruenceCount_of_pos`).

## Source correspondence

- Source file: `article-Gede-v5_4-3-2025.tex` (Section 2, lines
  93–129).
- Congruence lattice $\mathcal{L}(U)$ (`\label{lattice}`, Eq. (3)): `congruenceSubmodule`,
  `congruenceLattice`, `fullCongruenceSubmodule`, `fullCongruenceLattice`.
- Norm slices $\Omega(U, k)$ and $C(U, k)$ (`\label{L,Omega,C}`, Eq. (4)): `omegaSet`,
  `omegaFinset`, `boundedSliceSet`, `boundedSliceFinset`, `fullOmegaSet`, `fullOmegaFinset`.
- Counting invariants $N_{\mathcal{L}}(U, k)$, $N_{\mathcal{L}}(k)$, and $\gamma(U, k)$
  (`\label{NL(k)}`, Definition 2.1): `congruenceCount`, `totalCongruenceCount`, `gammaCoeff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_03525

/-! ### Full-space coordinate equivalences -/

section UnivPiEquiv

/-- The canonical `ℤ`-linear equivalence identifying integer tuples indexed by the ambient finset
`(Finset.univ : Finset (Fin m))` with functions `Fin m → ℤ`. -/
def univPiLinearEquiv {m : ℕ} :
    (↥(Finset.univ : Finset (Fin m)) → ℤ) ≃ₗ[ℤ] (Fin m → ℤ) where
  toFun x i := x ⟨i, Finset.mem_univ i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y i := y i.1
  left_inv x := by ext ⟨i, hi⟩; rfl
  right_inv y := by ext i; rfl

/-- The canonical bijection between `(↥(Finset.univ : Finset (Fin m)) → ℤ)` and `Fin m → ℤ`. -/
def univPiEquiv {m : ℕ} :
    (↥(Finset.univ : Finset (Fin m)) → ℤ) ≃ (Fin m → ℤ) :=
  univPiLinearEquiv.toEquiv

/-- Definitional unfolding of `univPiEquiv` as the underlying bijection of `univPiLinearEquiv`. -/
theorem univPiEquiv_def {m : ℕ} :
    (univPiEquiv (m := m)) = univPiLinearEquiv.toEquiv := rfl

@[simp, grind =]
theorem univPiLinearEquiv_apply {m : ℕ}
    (x : ↥(Finset.univ : Finset (Fin m)) → ℤ) (i : Fin m) :
    univPiLinearEquiv x i = x ⟨i, Finset.mem_univ i⟩ := rfl

@[simp, grind =]
theorem univPiLinearEquiv_symm_apply {m : ℕ}
    (y : Fin m → ℤ) (i : ↥(Finset.univ : Finset (Fin m))) :
    univPiLinearEquiv.symm y i = y i.1 := rfl

@[simp]
theorem coe_univPiLinearEquiv {m : ℕ} :
    (univPiLinearEquiv (m := m) :
        (↥(Finset.univ : Finset (Fin m)) → ℤ) → (Fin m → ℤ)) =
      univPiEquiv := rfl

@[simp]
theorem coe_univPiLinearEquiv_symm {m : ℕ} :
    (univPiLinearEquiv.symm :
        (Fin m → ℤ) → (↥(Finset.univ : Finset (Fin m)) → ℤ)) =
      univPiEquiv.symm := rfl

@[simp, grind =]
theorem univPiEquiv_apply {m : ℕ}
    (x : ↥(Finset.univ : Finset (Fin m)) → ℤ) (i : Fin m) :
    univPiEquiv x i = x ⟨i, Finset.mem_univ i⟩ := rfl

@[simp, grind =]
theorem univPiEquiv_symm_apply {m : ℕ}
    (y : Fin m → ℤ) (i : ↥(Finset.univ : Finset (Fin m))) :
    univPiEquiv.symm y i = y i.1 := rfl

@[simp]
theorem univPiEquiv_zero {m : ℕ} :
    univPiEquiv (0 : ↥(Finset.univ : Finset (Fin m)) → ℤ) = 0 := rfl

@[simp]
theorem univPiEquiv_neg {m : ℕ} (x : ↥(Finset.univ : Finset (Fin m)) → ℤ) :
    univPiEquiv (-x) = -univPiEquiv x := rfl

@[simp]
theorem univPiEquiv_symm_zero {m : ℕ} :
    univPiEquiv.symm (0 : Fin m → ℤ) = (0 : ↥(Finset.univ : Finset (Fin m)) → ℤ) := rfl

@[simp]
theorem univPiEquiv_symm_neg {m : ℕ} (y : Fin m → ℤ) :
    univPiEquiv.symm (-y) = -univPiEquiv.symm y := rfl

end UnivPiEquiv

/-! ### Discrete $\ell^1$-norm on integer tuples -/

section L1Norm

/-- The discrete $\ell^1$-norm $\|x\|_1 = \sum_i |x_i|$ of a finite integer tuple `x : α → ℤ`,
valued in `ℕ`. -/
def l1Norm {α : Type*} [Fintype α] (x : α → ℤ) : ℕ :=
  ∑ i : α, (x i).natAbs

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def {α : Type*} [Fintype α] (x : α → ℤ) :
    l1Norm x = ∑ i : α, (x i).natAbs := rfl

@[simp]
theorem l1Norm_zero {α : Type*} [Fintype α] :
    l1Norm (0 : α → ℤ) = 0 := by
  simp [l1Norm]

@[simp, grind =]
theorem l1Norm_neg {α : Type*} [Fintype α] (x : α → ℤ) :
    l1Norm (-x) = l1Norm x := by
  simp [l1Norm]

@[simp]
theorem l1Norm_eq_zero {α : Type*} [Fintype α] {x : α → ℤ} :
    l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm, Finset.sum_eq_zero_iff]
  simp [funext_iff]

@[simp]
theorem l1Norm_pos_iff {α : Type*} [Fintype α] {x : α → ℤ} :
    0 < l1Norm x ↔ x ≠ 0 :=
  Nat.pos_iff_ne_zero.trans l1Norm_eq_zero.not

/-- On an empty index type, every integer tuple has $\ell^1$-norm zero. -/
theorem l1Norm_subsingleton {α : Type*} [Fintype α] [IsEmpty α] (x : α → ℤ) :
    l1Norm x = 0 := by
  simp [l1Norm]

/-- The integer cast of `l1Norm x` equals the sum of integer absolute values $\sum_i |x_i|$. -/
theorem natCast_l1Norm {α : Type*} [Fintype α] (x : α → ℤ) :
    ((l1Norm x : ℕ) : ℤ) = ∑ i : α, |x i| := by
  rw [l1Norm, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Int.natCast_natAbs (x i)

/-- Triangle inequality for the discrete $\ell^1$-norm. -/
theorem l1Norm_add_le {α : Type*} [Fintype α] (x y : α → ℤ) :
    l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  rw [l1Norm, l1Norm, l1Norm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le (x i) (y i)

/-- Every coordinate's `natAbs` is bounded above by `l1Norm x`. -/
theorem natAbs_le_l1Norm {α : Type*} [Fintype α] (x : α → ℤ) (i : α) :
    (x i).natAbs ≤ l1Norm x :=
  Finset.single_le_sum (f := fun j : α ↦ (x j).natAbs) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)

/-- Every coordinate's integer absolute value is bounded above by `(l1Norm x : ℤ)`. -/
theorem abs_le_l1Norm {α : Type*} [Fintype α] (x : α → ℤ) (i : α) :
    |x i| ≤ (l1Norm x : ℤ) := by
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (natAbs_le_l1Norm x i)

/-- Every coordinate of `x` lies in `[-(l1Norm x : ℤ), (l1Norm x : ℤ)]`. -/
theorem neg_l1Norm_le_and_le_l1Norm {α : Type*} [Fintype α] (x : α → ℤ) (i : α) :
    -(l1Norm x : ℤ) ≤ x i ∧ x i ≤ (l1Norm x : ℤ) :=
  abs_le.mp (abs_le_l1Norm x i)

/-- Equivalence invariance of `l1Norm` along any bijection of finite index types. -/
theorem l1Norm_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (x : β → ℤ) :
    l1Norm (x ∘ e) = l1Norm x :=
  Fintype.sum_equiv e (fun i ↦ (x (e i)).natAbs) (fun j ↦ (x j).natAbs) (fun _ ↦ rfl)

/-- The canonical bijection between `(Finset.univ : Finset (Fin m))` and `Fin m`. -/
private def finsetUnivEquiv (m : ℕ) :
    ↥(Finset.univ : Finset (Fin m)) ≃ Fin m where
  toFun i := i.1
  invFun i := ⟨i, Finset.mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem l1Norm_univPiEquiv {m : ℕ} (x : ↥(Finset.univ : Finset (Fin m)) → ℤ) :
    l1Norm (univPiEquiv x) = l1Norm x :=
  (Fintype.sum_equiv (finsetUnivEquiv m)
    (fun j : ↥(Finset.univ : Finset (Fin m)) ↦ (x j).natAbs)
    (fun i : Fin m ↦ (univPiEquiv x i).natAbs) fun _ ↦ rfl).symm

@[simp, grind =]
theorem l1Norm_univPiEquiv_symm {m : ℕ} (y : Fin m → ℤ) :
    l1Norm (univPiEquiv.symm y) = l1Norm y := by
  rw [← l1Norm_univPiEquiv (univPiEquiv.symm y), Equiv.apply_symm_apply]

/-- Splitting `l1Norm` on `(Finset.univ : Finset (Fin m)) → ℤ` into complementary coordinates `N`
and `Nᶜ`. -/
theorem l1Norm_univ_eq_add_compl {m : ℕ} (N : Finset (Fin m))
    (x : ↥(Finset.univ : Finset (Fin m)) → ℤ) :
    l1Norm x =
      (∑ i : N, (x ⟨i.1, Finset.mem_univ i.1⟩).natAbs) +
        (∑ j : ↥(Nᶜ : Finset (Fin m)), (x ⟨j.1, Finset.mem_univ j.1⟩).natAbs) := by
  rw [← l1Norm_univPiEquiv x, l1Norm_def]
  rw [← Finset.sum_add_sum_compl N (fun i : Fin m ↦ (univPiEquiv x i).natAbs)]
  congr 1
  · exact (Finset.sum_coe_sort N (fun i : Fin m ↦ (x ⟨i, Finset.mem_univ i⟩).natAbs)).symm
  · exact (Finset.sum_coe_sort Nᶜ (fun j : Fin m ↦ (x ⟨j, Finset.mem_univ j⟩).natAbs)).symm

end L1Norm

/-! ### Congruence lattices $\mathcal{L}(U)$ and $\mathcal{L}(M)$ -/

section CongruenceLattice

/-- The weighted linear form $\sum_{i \in U} x_i q_i$ associated to weights `q : Fin m → ℕ` and
coordinate subset `U : Finset (Fin m)` as a `ℤ`-linear map `(U → ℤ) →ₗ[ℤ] ℤ`. -/
def weightedSumLinearMap {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) :
    (U → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ i : U, x i * (q i.1 : ℤ)
  map_add' x y := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]

@[simp, grind =]
theorem weightedSumLinearMap_apply {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) (x : U → ℤ) :
    weightedSumLinearMap q U x = ∑ i : U, x i * (q i.1 : ℤ) := rfl

/-- The congruence lattice $\mathcal{L}(U) = \{x \in \mathbb{Z}^U : p \mid \sum_{i \in U} x_i q_i\}$
as a `ℤ`-submodule of `U → ℤ`. -/
def congruenceSubmodule (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) :
    Submodule ℤ (U → ℤ) :=
  (Ideal.span {(p : ℤ)}).comap (weightedSumLinearMap q U)

/-- The congruence lattice $\mathcal{L}(U) = \{x \in \mathbb{Z}^U : p \mid \sum_{i \in U} x_i q_i\}$
as a subset of `U → ℤ`. -/
def congruenceLattice (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) :
    Set (U → ℤ) :=
  (congruenceSubmodule p q U : Set (U → ℤ))

/-- Explicit set comprehension formula for `congruenceLattice`. -/
theorem congruenceLattice_def (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) :
    congruenceLattice p q U = {x : U → ℤ | (p : ℤ) ∣ ∑ i : U, x i * (q i.1 : ℤ)} := by
  ext x
  simp [congruenceLattice, congruenceSubmodule, Ideal.mem_span_singleton]

@[simp, grind =]
theorem coe_congruenceSubmodule (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) :
    (congruenceSubmodule p q U : Set (U → ℤ)) = congruenceLattice p q U := rfl

@[simp, grind =]
theorem mem_congruenceSubmodule_iff {p m : ℕ} {q : Fin m → ℕ} {U : Finset (Fin m)} {x : U → ℤ} :
    x ∈ congruenceSubmodule p q U ↔ (p : ℤ) ∣ ∑ i : U, x i * (q i.1 : ℤ) := by
  simp [congruenceSubmodule, Ideal.mem_span_singleton]

@[simp, grind =]
theorem mem_congruenceLattice_iff {p m : ℕ} {q : Fin m → ℕ} {U : Finset (Fin m)} {x : U → ℤ} :
    x ∈ congruenceLattice p q U ↔ (p : ℤ) ∣ ∑ i : U, x i * (q i.1 : ℤ) :=
  mem_congruenceSubmodule_iff

/-- Characterization of `congruenceLattice p q U` via modular congruence modulo `p`:
$\sum_{i \in U} x_i q_i \equiv 0 \pmod{p}$. -/
theorem mem_congruenceLattice_iff_modEq {p m : ℕ} {q : Fin m → ℕ} {U : Finset (Fin m)}
    {x : U → ℤ} :
    x ∈ congruenceLattice p q U ↔ (∑ i : U, x i * (q i.1 : ℤ)) ≡ 0 [ZMOD (p : ℤ)] := by
  rw [mem_congruenceLattice_iff, Int.modEq_zero_iff_dvd]

/-- Characterization of `congruenceLattice p q U` in `ZMod p`. -/
theorem mem_congruenceLattice_iff_zmod {p m : ℕ} {q : Fin m → ℕ} {U : Finset (Fin m)}
    {x : U → ℤ} :
    x ∈ congruenceLattice p q U ↔ (∑ i : U, (x i : ZMod p) * (q i.1 : ZMod p)) = 0 := by
  rw [mem_congruenceLattice_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [Int.cast_sum]

/-- The zero tuple belongs to `congruenceLattice p q U`. -/
theorem zero_mem_congruenceLattice (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) :
    (0 : U → ℤ) ∈ congruenceLattice p q U :=
  (congruenceSubmodule p q U).zero_mem

/-- Closure of `congruenceLattice` under addition. -/
theorem add_mem_congruenceLattice {p m : ℕ} {q : Fin m → ℕ} {U : Finset (Fin m)}
    {x y : U → ℤ} (hx : x ∈ congruenceLattice p q U) (hy : y ∈ congruenceLattice p q U) :
    x + y ∈ congruenceLattice p q U :=
  (congruenceSubmodule p q U).add_mem hx hy

/-- Closure of `congruenceLattice` under negation. -/
theorem neg_mem_congruenceLattice {p m : ℕ} {q : Fin m → ℕ} {U : Finset (Fin m)}
    {x : U → ℤ} (hx : x ∈ congruenceLattice p q U) :
    -x ∈ congruenceLattice p q U :=
  (congruenceSubmodule p q U).neg_mem hx

@[grind =]
theorem neg_mem_congruenceLattice_iff {p m : ℕ} {q : Fin m → ℕ} {U : Finset (Fin m)}
    {x : U → ℤ} :
    -x ∈ congruenceLattice p q U ↔ x ∈ congruenceLattice p q U :=
  (congruenceSubmodule p q U).neg_mem_iff

/-- Closure of `congruenceLattice` under subtraction. -/
theorem sub_mem_congruenceLattice {p m : ℕ} {q : Fin m → ℕ} {U : Finset (Fin m)}
    {x y : U → ℤ} (hx : x ∈ congruenceLattice p q U) (hy : y ∈ congruenceLattice p q U) :
    x - y ∈ congruenceLattice p q U :=
  (congruenceSubmodule p q U).sub_mem hx hy

/-- Closure of `congruenceLattice` under integer scalar multiplication. -/
theorem smul_mem_congruenceLattice {p m : ℕ} {q : Fin m → ℕ} {U : Finset (Fin m)}
    (c : ℤ) {x : U → ℤ} (hx : x ∈ congruenceLattice p q U) :
    c • x ∈ congruenceLattice p q U :=
  (congruenceSubmodule p q U).smul_mem c hx

@[simp]
theorem congruenceLattice_empty (p : ℕ) {m : ℕ} (q : Fin m → ℕ) :
    congruenceLattice p q (∅ : Finset (Fin m)) = Set.univ := by
  ext x
  simp [congruenceLattice_def]

@[simp]
theorem congruenceLattice_one {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) :
    congruenceLattice 1 q U = Set.univ := by
  ext x
  simp [congruenceLattice_def]

/-- Splitting the full-space weighted sum $\sum_{i \in M} x_i q_i$ into complementary subsets `N`
and `Nᶜ`. -/
theorem weightedSum_univ_eq_add_compl {m : ℕ} (q : Fin m → ℕ) (N : Finset (Fin m))
    (x : ↥(Finset.univ : Finset (Fin m)) → ℤ) :
    (∑ i : ↥(Finset.univ : Finset (Fin m)), x i * (q i.1 : ℤ)) =
      (∑ i : N, x ⟨i.1, Finset.mem_univ i.1⟩ * (q i.1 : ℤ)) +
        (∑ j : ↥(Nᶜ : Finset (Fin m)), x ⟨j.1, Finset.mem_univ j.1⟩ * (q j.1 : ℤ)) := by
  have hfull : (∑ i : ↥(Finset.univ : Finset (Fin m)), x i * (q i.1 : ℤ)) =
      ∑ i : Fin m, x ⟨i, Finset.mem_univ i⟩ * (q i : ℤ) :=
    Fintype.sum_equiv (finsetUnivEquiv m)
      (fun i : ↥(Finset.univ : Finset (Fin m)) ↦ x i * (q i.1 : ℤ))
      (fun i : Fin m ↦ x ⟨i, Finset.mem_univ i⟩ * (q i : ℤ)) fun _ ↦ rfl
  rw [hfull, ← Finset.sum_add_sum_compl N (fun i : Fin m ↦ x ⟨i, Finset.mem_univ i⟩ * (q i : ℤ))]
  congr 1
  · exact (Finset.sum_coe_sort N (fun i : Fin m ↦ x ⟨i, Finset.mem_univ i⟩ * (q i : ℤ))).symm
  · exact (Finset.sum_coe_sort Nᶜ (fun j : Fin m ↦ x ⟨j, Finset.mem_univ j⟩ * (q j : ℤ))).symm

/-- The full-space weighted linear form $\sum_{i=1}^m x_i q_i$ on `Fin m → ℤ`. -/
def fullWeightedSumLinearMap {m : ℕ} (q : Fin m → ℕ) : (Fin m → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ i : Fin m, x i * (q i : ℤ)
  map_add' x y := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]

@[simp, grind =]
theorem fullWeightedSumLinearMap_apply {m : ℕ} (q : Fin m → ℕ) (x : Fin m → ℤ) :
    fullWeightedSumLinearMap q x = ∑ i : Fin m, x i * (q i : ℤ) := rfl

/-- The full congruence lattice $\mathcal{L}(p; q_1, \dots, q_m) \le \mathbb{Z}^m$ as a
`ℤ`-submodule of `Fin m → ℤ`. -/
def fullCongruenceSubmodule (p : ℕ) {m : ℕ} (q : Fin m → ℕ) :
    Submodule ℤ (Fin m → ℤ) :=
  (Ideal.span {(p : ℤ)}).comap (fullWeightedSumLinearMap q)

/-- The full congruence lattice $\mathcal{L}(p; q_1, \dots, q_m) \subseteq \mathbb{Z}^m$ on
`Fin m → ℤ`. -/
def fullCongruenceLattice (p : ℕ) {m : ℕ} (q : Fin m → ℕ) : Set (Fin m → ℤ) :=
  (fullCongruenceSubmodule p q : Set (Fin m → ℤ))

/-- Explicit set comprehension formula for `fullCongruenceLattice`. -/
theorem fullCongruenceLattice_def (p : ℕ) {m : ℕ} (q : Fin m → ℕ) :
    fullCongruenceLattice p q = {x : Fin m → ℤ | (p : ℤ) ∣ ∑ i : Fin m, x i * (q i : ℤ)} := by
  ext x
  simp [fullCongruenceLattice, fullCongruenceSubmodule, Ideal.mem_span_singleton]

@[simp, grind =]
theorem coe_fullCongruenceSubmodule (p : ℕ) {m : ℕ} (q : Fin m → ℕ) :
    (fullCongruenceSubmodule p q : Set (Fin m → ℤ)) = fullCongruenceLattice p q := rfl

@[simp, grind =]
theorem mem_fullCongruenceSubmodule_iff {p m : ℕ} {q : Fin m → ℕ} {x : Fin m → ℤ} :
    x ∈ fullCongruenceSubmodule p q ↔ (p : ℤ) ∣ ∑ i : Fin m, x i * (q i : ℤ) := by
  simp [fullCongruenceSubmodule, Ideal.mem_span_singleton]

@[simp, grind =]
theorem mem_fullCongruenceLattice_iff {p m : ℕ} {q : Fin m → ℕ} {x : Fin m → ℤ} :
    x ∈ fullCongruenceLattice p q ↔ (p : ℤ) ∣ ∑ i : Fin m, x i * (q i : ℤ) :=
  mem_fullCongruenceSubmodule_iff

/-- Characterization of `fullCongruenceLattice p q` in `ZMod p`. -/
theorem mem_fullCongruenceLattice_iff_zmod {p m : ℕ} {q : Fin m → ℕ} {x : Fin m → ℤ} :
    x ∈ fullCongruenceLattice p q ↔ (∑ i : Fin m, (x i : ZMod p) * (q i : ZMod p)) = 0 := by
  rw [mem_fullCongruenceLattice_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [Int.cast_sum]

theorem weightedSum_univ_eq_fullWeightedSum {m : ℕ} (q : Fin m → ℕ)
    (x : ↥(Finset.univ : Finset (Fin m)) → ℤ) :
    (∑ i : ↥(Finset.univ : Finset (Fin m)), x i * (q i.1 : ℤ)) =
      ∑ i : Fin m, univPiEquiv x i * (q i : ℤ) :=
  Fintype.sum_equiv (finsetUnivEquiv m)
    (fun i : ↥(Finset.univ : Finset (Fin m)) ↦ x i * (q i.1 : ℤ))
    (fun i : Fin m ↦ univPiEquiv x i * (q i : ℤ)) fun _ ↦ rfl

@[grind =]
theorem univPiEquiv_mem_fullCongruenceLattice_iff {p m : ℕ} {q : Fin m → ℕ}
    {x : ↥(Finset.univ : Finset (Fin m)) → ℤ} :
    univPiEquiv x ∈ fullCongruenceLattice p q ↔
      x ∈ congruenceLattice p q Finset.univ := by
  rw [mem_fullCongruenceLattice_iff, mem_congruenceLattice_iff, weightedSum_univ_eq_fullWeightedSum]

@[grind =]
theorem univPiEquiv_symm_mem_congruenceLattice_iff {p m : ℕ} {q : Fin m → ℕ} {y : Fin m → ℤ} :
    univPiEquiv.symm y ∈ congruenceLattice p q Finset.univ ↔
      y ∈ fullCongruenceLattice p q := by
  rw [← univPiEquiv_mem_fullCongruenceLattice_iff, Equiv.apply_symm_apply]

/-- When every weight `q j` is coprime to `p`, any congruence vector `x ∈ congruenceLattice p q U`
has its residue class `(x i : ZMod p)` at `i : U` uniquely determined by its remaining coordinates
on `Finset.univ.erase i`. -/
theorem zmod_coord_eq_of_mem_congruenceLattice {p m : ℕ} (q : Fin m → ℕ)
    (hq : ∀ j : Fin m, Nat.Coprime (q j) p) {U : Finset (Fin m)} {x : U → ℤ}
    (hx : x ∈ congruenceLattice p q U) (i : U) :
    (x i : ZMod p) =
      -((ZMod.unitOfCoprime (q i.1) (hq i.1))⁻¹ : (ZMod p)ˣ) *
        ∑ j ∈ Finset.univ.erase i, (x j : ZMod p) * (q j.1 : ZMod p) := by
  have hz : (∑ j : U, (x j : ZMod p) * (q j.1 : ZMod p)) = 0 :=
    mem_congruenceLattice_iff_zmod.mp hx
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hz
  have hsum : (x i : ZMod p) * (ZMod.unitOfCoprime (q i.1) (hq i.1) : ZMod p) =
      -(∑ j ∈ Finset.univ.erase i, (x j : ZMod p) * (q j.1 : ZMod p)) := by
    rw [ZMod.coe_unitOfCoprime]
    exact eq_neg_of_add_eq_zero_left hz
  calc
    (x i : ZMod p) =
        (x i : ZMod p) * (ZMod.unitOfCoprime (q i.1) (hq i.1) : ZMod p) *
          (((ZMod.unitOfCoprime (q i.1) (hq i.1))⁻¹ : (ZMod p)ˣ) : ZMod p) := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    _ = -((ZMod.unitOfCoprime (q i.1) (hq i.1))⁻¹ : (ZMod p)ˣ) *
          ∑ j ∈ Finset.univ.erase i, (x j : ZMod p) * (q j.1 : ZMod p) := by
      rw [hsum]
      ring

end CongruenceLattice

/-! ### Norm slices $\Omega(U, k)$ and coordinate-bounded slices $C(U, k)$ -/

section Slices

/-- The finite ambient box $[-k, k]^α$ containing all integer tuples of $\ell^1$-norm at most
`k`. -/
private def l1BoxFinset (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) : Finset (α → ℤ) :=
  Fintype.piFinset fun _ : α ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)

private theorem mem_l1BoxFinset_of_l1Norm_eq {α : Type*} [Fintype α] [DecidableEq α]
    {x : α → ℤ} {k : ℕ} (hk : l1Norm x = k) :
    x ∈ l1BoxFinset α k := by
  rw [l1BoxFinset, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc, ← hk]
  exact neg_l1Norm_le_and_le_l1Norm x i

/-- The $\ell^1$-norm slice $\Omega(U, k) = \{x \in \mathcal{L}(U) : \|x\|_1 = k\}$ as a `Set`. -/
def omegaSet (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) (k : ℕ) :
    Set (U → ℤ) :=
  {x : U → ℤ | x ∈ congruenceLattice p q U ∧ l1Norm x = k}

/-- The computable finite $\ell^1$-norm slice $\Omega(U, k) = \{x \in \mathcal{L}(U) : \|x\|_1 =
k\}$, filtered inside $[-k, k]^U$. -/
def omegaFinset (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) (k : ℕ) :
    Finset (U → ℤ) :=
  (Fintype.piFinset fun _ : U ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
    fun x ↦ (p : ℤ) ∣ (∑ i : U, x i * (q i.1 : ℤ)) ∧ l1Norm x = k

/-- Definitional unfolding of `omegaSet`. -/
theorem omegaSet_def (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) (k : ℕ) :
    omegaSet p q U k = {x : U → ℤ | x ∈ congruenceLattice p q U ∧ l1Norm x = k} := rfl

/-- Definitional unfolding of `omegaFinset`. -/
theorem omegaFinset_def (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) (k : ℕ) :
    omegaFinset p q U k =
      (Fintype.piFinset fun _ : U ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
        fun x ↦ (p : ℤ) ∣ (∑ i : U, x i * (q i.1 : ℤ)) ∧ l1Norm x = k := rfl

@[simp, grind =]
theorem mem_omegaSet_iff {p m : ℕ} {q : Fin m → ℕ} {U : Finset (Fin m)} {k : ℕ} {x : U → ℤ} :
    x ∈ omegaSet p q U k ↔ x ∈ congruenceLattice p q U ∧ l1Norm x = k := Iff.rfl

@[simp, grind =]
theorem mem_omegaFinset_iff {p m : ℕ} {q : Fin m → ℕ} {U : Finset (Fin m)} {k : ℕ} {x : U → ℤ} :
    x ∈ omegaFinset p q U k ↔ x ∈ congruenceLattice p q U ∧ l1Norm x = k := by
  rw [omegaFinset, Finset.mem_filter, mem_congruenceLattice_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hc, hn⟩ ↦ ⟨?_, hc, hn⟩⟩
  exact mem_l1BoxFinset_of_l1Norm_eq hn

/-- Unconditional set-to-finset coherence for $\Omega(U, k)$, valid for all `p, m, q, U, k`
(including `p = 0`). -/
@[simp]
theorem coe_omegaFinset (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) (k : ℕ) :
    (omegaFinset p q U k : Set (U → ℤ)) = omegaSet p q U k := by
  ext x
  simp

/-- Finiteness of `omegaSet p q U k` for arbitrary `p, m, q, U, k`. -/
theorem omegaSet_finite (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) (k : ℕ) :
    (omegaSet p q U k).Finite := by
  rw [← coe_omegaFinset]
  exact Finset.finite_toSet _

/-- The full-space $\ell^1$-norm slice $\Omega(M, k)$ on `Fin m → ℤ` as a `Set`. -/
def fullOmegaSet (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (k : ℕ) : Set (Fin m → ℤ) :=
  {x : Fin m → ℤ | x ∈ fullCongruenceLattice p q ∧ l1Norm x = k}

/-- The computable full-space $\ell^1$-norm slice $\Omega(M, k)$ on `Fin m → ℤ` as a `Finset`. -/
def fullOmegaFinset (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (k : ℕ) : Finset (Fin m → ℤ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
    fun x ↦ (p : ℤ) ∣ (∑ i : Fin m, x i * (q i : ℤ)) ∧ l1Norm x = k

/-- Definitional unfolding of `fullOmegaSet`. -/
theorem fullOmegaSet_def (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (k : ℕ) :
    fullOmegaSet p q k = {x : Fin m → ℤ | x ∈ fullCongruenceLattice p q ∧ l1Norm x = k} := rfl

/-- Definitional unfolding of `fullOmegaFinset`. -/
theorem fullOmegaFinset_def (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (k : ℕ) :
    fullOmegaFinset p q k =
      (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(k : ℤ)) (k : ℤ)).filter
        fun x ↦ (p : ℤ) ∣ (∑ i : Fin m, x i * (q i : ℤ)) ∧ l1Norm x = k := rfl

@[simp, grind =]
theorem mem_fullOmegaSet_iff {p m : ℕ} {q : Fin m → ℕ} {k : ℕ} {x : Fin m → ℤ} :
    x ∈ fullOmegaSet p q k ↔ x ∈ fullCongruenceLattice p q ∧ l1Norm x = k := Iff.rfl

@[simp, grind =]
theorem mem_fullOmegaFinset_iff {p m : ℕ} {q : Fin m → ℕ} {k : ℕ} {x : Fin m → ℤ} :
    x ∈ fullOmegaFinset p q k ↔ x ∈ fullCongruenceLattice p q ∧ l1Norm x = k := by
  rw [fullOmegaFinset, Finset.mem_filter, mem_fullCongruenceLattice_iff]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hc, hn⟩ ↦ ⟨?_, hc, hn⟩⟩
  exact mem_l1BoxFinset_of_l1Norm_eq hn

@[simp]
theorem coe_fullOmegaFinset (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (k : ℕ) :
    (fullOmegaFinset p q k : Set (Fin m → ℤ)) = fullOmegaSet p q k := by
  ext x
  simp

@[grind =]
theorem univPiEquiv_mem_fullOmegaFinset_iff {p m : ℕ} {q : Fin m → ℕ} {k : ℕ}
    {x : ↥(Finset.univ : Finset (Fin m)) → ℤ} :
    univPiEquiv x ∈ fullOmegaFinset p q k ↔ x ∈ omegaFinset p q Finset.univ k := by
  simp

@[grind =]
theorem univPiEquiv_symm_mem_omegaFinset_iff {p m : ℕ} {q : Fin m → ℕ} {k : ℕ} {y : Fin m → ℤ} :
    univPiEquiv.symm y ∈ omegaFinset p q Finset.univ k ↔ y ∈ fullOmegaFinset p q k := by
  simp

/-- `omegaFinset p q Finset.univ k` maps bijectively onto `fullOmegaFinset p q k` under
`univPiEquiv`. -/
theorem map_univPiEquiv_omegaFinset (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (k : ℕ) :
    (omegaFinset p q Finset.univ k).map univPiEquiv.toEmbedding = fullOmegaFinset p q k := by
  ext y
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact univPiEquiv_mem_fullOmegaFinset_iff.mpr hx
  · intro hy
    exact ⟨univPiEquiv.symm y, univPiEquiv_symm_mem_omegaFinset_iff.mpr hy,
      univPiEquiv.apply_symm_apply y⟩

/-- Explicit equivalence between the subtypes `omegaFinset p q Finset.univ k` and
`fullOmegaFinset p q k`. -/
def omegaUnivEquivFullOmega (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (k : ℕ) :
    omegaFinset p q Finset.univ k ≃ fullOmegaFinset p q k where
  toFun x := ⟨univPiEquiv x.1, univPiEquiv_mem_fullOmegaFinset_iff.mpr x.2⟩
  invFun y := ⟨univPiEquiv.symm y.1, univPiEquiv_symm_mem_omegaFinset_iff.mpr y.2⟩
  left_inv x := Subtype.ext (univPiEquiv.symm_apply_apply x.1)
  right_inv y := Subtype.ext (univPiEquiv.apply_symm_apply y.1)

@[simp]
theorem omegaUnivEquivFullOmega_apply_coe (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (k : ℕ)
    (x : omegaFinset p q Finset.univ k) :
    ((omegaUnivEquivFullOmega p q k x : fullOmegaFinset p q k) : Fin m → ℤ) =
      univPiEquiv x.1 := rfl

@[simp]
theorem omegaUnivEquivFullOmega_symm_apply_coe (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (k : ℕ)
    (y : fullOmegaFinset p q k) :
    ((omegaUnivEquivFullOmega p q k).symm y : omegaFinset p q Finset.univ k).1 =
      univPiEquiv.symm y.1 := rfl

/-- The coordinate-bounded congruence slice $C(U, k) = \{x \in \Omega(U, k) : \forall i \in U,\;
|x_i| < p\}$ as a `Set`. -/
def boundedSliceSet (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) (k : ℕ) :
    Set (U → ℤ) :=
  {x : U → ℤ | x ∈ omegaSet p q U k ∧ ∀ i : U, |x i| < (p : ℤ)}

/-- The computable coordinate-bounded congruence slice $C(U, k) = \{x \in \Omega(U, k) :
\forall i \in U,\; |x_i| < p\}$ as a `Finset`. -/
def boundedSliceFinset (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) (k : ℕ) :
    Finset (U → ℤ) :=
  (omegaFinset p q U k).filter fun x ↦ ∀ i : U, |x i| < (p : ℤ)

/-- Definitional unfolding of `boundedSliceSet`. -/
theorem boundedSliceSet_def (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) (k : ℕ) :
    boundedSliceSet p q U k =
      {x : U → ℤ | x ∈ omegaSet p q U k ∧ ∀ i : U, |x i| < (p : ℤ)} := rfl

/-- Definitional unfolding of `boundedSliceFinset`. -/
theorem boundedSliceFinset_def (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) (k : ℕ) :
    boundedSliceFinset p q U k =
      (omegaFinset p q U k).filter fun x ↦ ∀ i : U, |x i| < (p : ℤ) := rfl

@[simp, grind =]
theorem mem_boundedSliceSet_iff {p m : ℕ} {q : Fin m → ℕ} {U : Finset (Fin m)} {k : ℕ}
    {x : U → ℤ} :
    x ∈ boundedSliceSet p q U k ↔ x ∈ omegaSet p q U k ∧ ∀ i : U, |x i| < (p : ℤ) := Iff.rfl

@[simp, grind =]
theorem mem_boundedSliceFinset_iff {p m : ℕ} {q : Fin m → ℕ} {U : Finset (Fin m)} {k : ℕ}
    {x : U → ℤ} :
    x ∈ boundedSliceFinset p q U k ↔
      x ∈ omegaFinset p q U k ∧ ∀ i : U, |x i| < (p : ℤ) :=
  Finset.mem_filter

@[simp]
theorem coe_boundedSliceFinset (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) (k : ℕ) :
    (boundedSliceFinset p q U k : Set (U → ℤ)) = boundedSliceSet p q U k := by
  ext x
  simp

/-- Inclusion $C(U, k) \subseteq \Omega(U, k)$. -/
theorem boundedSliceFinset_subset_omegaFinset (p : ℕ) {m : ℕ} (q : Fin m → ℕ)
    (U : Finset (Fin m)) (k : ℕ) :
    boundedSliceFinset p q U k ⊆ omegaFinset p q U k :=
  Finset.filter_subset _ _

/-- When `k < p`, every tuple of $\ell^1$-norm `k` automatically has `|x i| ≤ k < p`, so
$C(U, k) = \Omega(U, k)$. -/
theorem boundedSliceFinset_eq_omegaFinset_of_lt {p m : ℕ} (q : Fin m → ℕ)
    (U : Finset (Fin m)) {k : ℕ} (hk : k < p) :
    boundedSliceFinset p q U k = omegaFinset p q U k := by
  ext x
  simp only [mem_boundedSliceFinset_iff, and_iff_left_iff_imp, mem_omegaFinset_iff]
  rintro ⟨_, rfl⟩ i
  exact lt_of_le_of_lt (abs_le_l1Norm x i) (Int.ofNat_lt.mpr hk)

/-! ### Zero-norm, empty-subset, large-norm, and negation properties of slices -/

@[simp]
theorem omegaFinset_zero (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) :
    omegaFinset p q U 0 = {0} := by
  ext x
  simp only [mem_omegaFinset_iff, l1Norm_eq_zero, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ zero_mem_congruenceLattice p q U, h⟩⟩

@[simp]
theorem fullOmegaFinset_zero (p : ℕ) {m : ℕ} (q : Fin m → ℕ) :
    fullOmegaFinset p q 0 = {0} := by
  ext x
  simp only [mem_fullOmegaFinset_iff, l1Norm_eq_zero, Finset.mem_singleton]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  subst h
  simp [mem_fullCongruenceLattice_iff]

/-- For `0 < p`, the norm-zero bounded slice $C(U, 0)$ is the singleton `{0}`. -/
theorem boundedSliceFinset_zero_of_pos {p m : ℕ} (hp : 0 < p) (q : Fin m → ℕ)
    (U : Finset (Fin m)) :
    boundedSliceFinset p q U 0 = {0} := by
  rw [boundedSliceFinset_eq_omegaFinset_of_lt q U hp, omegaFinset_zero]

@[simp]
theorem boundedSliceFinset_empty_zero (p : ℕ) {m : ℕ} (q : Fin m → ℕ) :
    boundedSliceFinset p q (∅ : Finset (Fin m)) 0 = {0} := by
  ext x
  simp [mem_boundedSliceFinset_iff]

@[simp]
theorem omegaFinset_empty_of_pos (p : ℕ) {m : ℕ} (q : Fin m → ℕ) {k : ℕ} (hk : 0 < k) :
    omegaFinset p q (∅ : Finset (Fin m)) k = ∅ := by
  ext x
  simp only [mem_omegaFinset_iff, Finset.notMem_empty, iff_false, not_and]
  intro _
  rw [l1Norm_subsingleton]
  exact hk.ne

@[simp]
theorem boundedSliceFinset_empty_of_pos (p : ℕ) {m : ℕ} (q : Fin m → ℕ) {k : ℕ} (hk : 0 < k) :
    boundedSliceFinset p q (∅ : Finset (Fin m)) k = ∅ := by
  rw [boundedSliceFinset_def, omegaFinset_empty_of_pos p q hk, Finset.filter_empty]

/-- Every element `x ∈ boundedSliceFinset p q U k` satisfies `k ≤ U.card * (p - 1)`. -/
theorem l1Norm_le_card_mul_pred_of_mem_boundedSliceFinset {p m : ℕ} {q : Fin m → ℕ}
    {U : Finset (Fin m)} {k : ℕ} {x : U → ℤ} (hx : x ∈ boundedSliceFinset p q U k) :
    k ≤ U.card * (p - 1) := by
  obtain ⟨hxΩ, hlt⟩ := mem_boundedSliceFinset_iff.mp hx
  obtain ⟨_, rfl⟩ := mem_omegaFinset_iff.mp hxΩ
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rcases U.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simp [l1Norm_subsingleton]
    · have h0 := hlt ⟨j, hj⟩
      exact absurd h0 (not_lt_of_ge (abs_nonneg _))
  · calc
      l1Norm x = ∑ i : U, (x i).natAbs := rfl
      _ ≤ ∑ _i : U, (p - 1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi : ((x i).natAbs : ℤ) < (p : ℤ) := by
          simpa [Int.natCast_natAbs] using hlt i
        have hi' : (x i).natAbs < p := Int.ofNat_lt.mp hi
        omega
      _ = U.card * (p - 1) := by
        simp

/-- If `U.card * (p - 1) < k`, then `boundedSliceFinset p q U k = ∅`. -/
theorem boundedSliceFinset_eq_empty_of_card_mul_pred_lt {p m : ℕ} (q : Fin m → ℕ)
    (U : Finset (Fin m)) {k : ℕ} (hk : U.card * (p - 1) < k) :
    boundedSliceFinset p q U k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  exact (not_le_of_gt hk) (l1Norm_le_card_mul_pred_of_mem_boundedSliceFinset hx)

/-- If `0 < p`, `0 < m`, and `m ≤ t`, then `boundedSliceFinset p q U (k + t * p) = ∅` for every
subset `U : Finset (Fin m)` and every `k : ℕ`. -/
theorem boundedSliceFinset_eq_empty_of_ge {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (q : Fin m → ℕ) (U : Finset (Fin m)) (k : ℕ) {t : ℕ} (ht : m ≤ t) :
    boundedSliceFinset p q U (k + t * p) = ∅ := by
  apply boundedSliceFinset_eq_empty_of_card_mul_pred_lt
  have hU : U.card ≤ m := by
    simpa using U.card_le_univ
  have h1 : U.card * (p - 1) ≤ m * (p - 1) := Nat.mul_le_mul_right (p - 1) hU
  have h2 : m * (p - 1) < m * p := by
    refine Nat.mul_lt_mul_of_pos_left ?_ hm
    omega
  have h3 : m * p ≤ t * p := Nat.mul_le_mul_right p ht
  omega

@[grind =]
theorem neg_mem_omegaFinset_iff {p m : ℕ} {q : Fin m → ℕ} {U : Finset (Fin m)} {k : ℕ}
    {x : U → ℤ} :
    -x ∈ omegaFinset p q U k ↔ x ∈ omegaFinset p q U k := by
  simp [mem_omegaFinset_iff]

@[grind =]
theorem neg_mem_fullOmegaFinset_iff {p m : ℕ} {q : Fin m → ℕ} {k : ℕ} {x : Fin m → ℤ} :
    -x ∈ fullOmegaFinset p q k ↔ x ∈ fullOmegaFinset p q k := by
  simp [mem_fullOmegaFinset_iff]

@[grind =]
theorem neg_mem_boundedSliceFinset_iff {p m : ℕ} {q : Fin m → ℕ} {U : Finset (Fin m)} {k : ℕ}
    {x : U → ℤ} :
    -x ∈ boundedSliceFinset p q U k ↔ x ∈ boundedSliceFinset p q U k := by
  simp [mem_boundedSliceFinset_iff]

/-- For positive norm `1 ≤ s`, no integer tuple of $\ell^1$-norm `s` is fixed by negation. -/
theorem neg_ne_self_of_l1Norm_eq {α : Type*} [Fintype α] {x : α → ℤ} {s : ℕ} (hs : 1 ≤ s)
    (hx : l1Norm x = s) :
    -x ≠ x := by
  intro hneg
  have hx0 : x = 0 := by
    ext i
    have hi : -(x i) = x i := congr_fun hneg i
    change -x i = x i at hi
    dsimp at hi ⊢
    omega
  rw [hx0, l1Norm_zero] at hx
  exact absurd hx (by omega)

end Slices

/-! ### Counting invariants $N_{\mathcal{L}}(U, k)$, $N_{\mathcal{L}}(k)$, and $\gamma(U, k)$ -/

section CountingInvariants

/-- The congruence slice count $N_{\mathcal{L}}(U, k) = |\Omega(U, k)|$. -/
def congruenceCount (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) (k : ℕ) : ℕ :=
  (omegaFinset p q U k).card

/-- The total congruence lattice count $N_{\mathcal{L}}(k) = N_{\mathcal{L}}(M, k) =
|\Omega(M, k)|$. -/
def totalCongruenceCount (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (k : ℕ) : ℕ :=
  congruenceCount p q Finset.univ k

/-- The coordinate-bounded congruence coefficient $\gamma(U, k) = |C(U, k)|$. -/
def gammaCoeff (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) (k : ℕ) : ℕ :=
  (boundedSliceFinset p q U k).card

/-- Definitional unfolding of `congruenceCount`. -/
theorem congruenceCount_def (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) (k : ℕ) :
    congruenceCount p q U k = (omegaFinset p q U k).card := rfl

/-- Definitional unfolding of `totalCongruenceCount`. -/
theorem totalCongruenceCount_def (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (k : ℕ) :
    totalCongruenceCount p q k = congruenceCount p q Finset.univ k := rfl

/-- Definitional unfolding of `gammaCoeff`. -/
theorem gammaCoeff_def (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) (k : ℕ) :
    gammaCoeff p q U k = (boundedSliceFinset p q U k).card := rfl

/-- Direct cardinality expression for `totalCongruenceCount` via `omegaFinset p q Finset.univ k`. -/
theorem totalCongruenceCount_eq_card_omegaFinset_univ (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (k : ℕ) :
    totalCongruenceCount p q k = (omegaFinset p q Finset.univ k).card := rfl

/-- `totalCongruenceCount p q k` coincides with the cardinality of `fullOmegaFinset p q k` on
`Fin m → ℤ`. -/
theorem totalCongruenceCount_eq_card_fullOmegaFinset (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (k : ℕ) :
    totalCongruenceCount p q k = (fullOmegaFinset p q k).card := by
  rw [totalCongruenceCount_eq_card_omegaFinset_univ, ← map_univPiEquiv_omegaFinset,
    Finset.card_map]

/-- `totalCongruenceCount p q k` equals `Set.ncard` of the full congruence norm-`k` set
$\{x \in \mathbb{Z}^m : p \mid \sum_i x_i q_i \text{ and } \|x\|_1 = k\}$. -/
theorem totalCongruenceCount_eq_ncard_fullOmegaSet (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (k : ℕ) :
    totalCongruenceCount p q k = (fullOmegaSet p q k).ncard := by
  rw [totalCongruenceCount_eq_card_fullOmegaFinset, ← coe_fullOmegaFinset, Set.ncard_coe_finset]

/-- Monotonicity $\gamma(U, k) \le N_{\mathcal{L}}(U, k)$. -/
theorem gammaCoeff_le_congruenceCount (p : ℕ) {m : ℕ} (q : Fin m → ℕ)
    (U : Finset (Fin m)) (k : ℕ) :
    gammaCoeff p q U k ≤ congruenceCount p q U k :=
  Finset.card_le_card (boundedSliceFinset_subset_omegaFinset p q U k)

/-- Equality $\gamma(U, k) = N_{\mathcal{L}}(U, k)$ when $k < p$. -/
theorem gammaCoeff_eq_congruenceCount_of_lt {p m : ℕ} (q : Fin m → ℕ)
    (U : Finset (Fin m)) {k : ℕ} (hk : k < p) :
    gammaCoeff p q U k = congruenceCount p q U k := by
  rw [gammaCoeff_def, congruenceCount_def, boundedSliceFinset_eq_omegaFinset_of_lt q U hk]

@[simp]
theorem congruenceCount_zero (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m)) :
    congruenceCount p q U 0 = 1 := by
  simp [congruenceCount]

@[simp]
theorem totalCongruenceCount_zero (p : ℕ) {m : ℕ} (q : Fin m → ℕ) :
    totalCongruenceCount p q 0 = 1 := by
  simp [totalCongruenceCount]

/-- Evaluation $\gamma(U, 0) = 1$ for $0 < p$. -/
theorem gammaCoeff_zero_of_pos {p m : ℕ} (hp : 0 < p) (q : Fin m → ℕ) (U : Finset (Fin m)) :
    gammaCoeff p q U 0 = 1 := by
  rw [gammaCoeff_def, boundedSliceFinset_zero_of_pos hp q U, Finset.card_singleton]

@[simp]
theorem gammaCoeff_empty_zero (p : ℕ) {m : ℕ} (q : Fin m → ℕ) :
    gammaCoeff p q (∅ : Finset (Fin m)) 0 = 1 := by
  simp [gammaCoeff]

@[simp]
theorem congruenceCount_empty_of_pos (p : ℕ) {m : ℕ} (q : Fin m → ℕ) {k : ℕ} (hk : 0 < k) :
    congruenceCount p q (∅ : Finset (Fin m)) k = 0 := by
  rw [congruenceCount_def, omegaFinset_empty_of_pos p q hk, Finset.card_empty]

@[simp]
theorem gammaCoeff_empty_of_pos (p : ℕ) {m : ℕ} (q : Fin m → ℕ) {k : ℕ} (hk : 0 < k) :
    gammaCoeff p q (∅ : Finset (Fin m)) k = 0 := by
  rw [gammaCoeff_def, boundedSliceFinset_empty_of_pos p q hk, Finset.card_empty]

/-- Vanishing of $\gamma(U, k)$ when $k > |U| (p - 1)$. -/
theorem gammaCoeff_eq_zero_of_card_mul_pred_lt {p m : ℕ} (q : Fin m → ℕ)
    (U : Finset (Fin m)) {k : ℕ} (hk : U.card * (p - 1) < k) :
    gammaCoeff p q U k = 0 := by
  rw [gammaCoeff_def, boundedSliceFinset_eq_empty_of_card_mul_pred_lt q U hk, Finset.card_empty]

/-- Vanishing of $\gamma(U, k + t p)$ for $0 < p$, $0 < m$, and $m \le t$. -/
theorem gammaCoeff_eq_zero_of_ge {p m : ℕ} (hp : 0 < p) (hm : 0 < m)
    (q : Fin m → ℕ) (U : Finset (Fin m)) (k : ℕ) {t : ℕ} (ht : m ≤ t) :
    gammaCoeff p q U (k + t * p) = 0 := by
  rw [gammaCoeff_def, boundedSliceFinset_eq_empty_of_ge hp hm q U k ht, Finset.card_empty]

/-- Any finite set with a fixed-point-free involution has even cardinality. -/
private theorem even_card_of_involutive_fixedPointFree {β : Type*}
    (f : β → β) (hf : Function.Involutive f) :
    ∀ (S : Finset β), (∀ x, f x ∈ S ↔ x ∈ S) → (∀ x ∈ S, f x ≠ x) → Even S.card := by
  classical
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    intro hmem hne
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp [← hn]
    · have hfx : f x ∈ S := (hmem x).mpr hx
      have hfx_ne : f x ≠ x := hne x hx
      let S' : Finset β := (S.erase x).erase (f x)
      have hfx_mem_erase : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfx⟩
      have hcard1 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
      have hcard2 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx_mem_erase
      have hcard_lt : S'.card < n := by omega
      have hmem' : ∀ y, f y ∈ S' ↔ y ∈ S' := by
        intro y
        simp only [S', Finset.mem_erase]
        refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, (hmem y).mp h3⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, (hmem y).mpr h3⟩⟩
        · intro hy
          rw [hy] at h2
          exact h2 (hf x)
        · intro hy
          rw [hy] at h1
          exact h1 rfl
        · intro hy
          apply h2
          rw [← hf y, hy, hf x]
        · intro hy
          apply h1
          rw [← hf y, hy]
      have hne' : ∀ y ∈ S', f y ≠ y := fun y hy ↦
        hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      obtain ⟨r, hr⟩ := ih S'.card hcard_lt S' rfl hmem' hne'
      refine ⟨r + 1, ?_⟩
      omega

/-- For every positive norm `1 ≤ s`, the bounded congruence count $\gamma(U, s)$ is even by the
fixed-point-free involution $x \mapsto -x$ on $C(U, s)$. -/
theorem even_gammaCoeff_of_pos (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m))
    {s : ℕ} (hs : 1 ≤ s) :
    Even (gammaCoeff p q U s) := by
  refine even_card_of_involutive_fixedPointFree Neg.neg neg_neg (boundedSliceFinset p q U s)
    (fun _ ↦ neg_mem_boundedSliceFinset_iff) fun x hx ↦ ?_
  exact neg_ne_self_of_l1Norm_eq hs (mem_omegaFinset_iff.mp (mem_boundedSliceFinset_iff.mp hx).1).2

/-- Divisibility form `2 ∣ gammaCoeff p q U s` for `1 ≤ s`. -/
theorem two_dvd_gammaCoeff_of_pos (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m))
    {s : ℕ} (hs : 1 ≤ s) :
    2 ∣ gammaCoeff p q U s :=
  even_iff_two_dvd.mp (even_gammaCoeff_of_pos p q U hs)

/-- For every positive norm `1 ≤ s`, the congruence slice count $N_{\mathcal{L}}(U, s)$ is even by
the fixed-point-free involution $x \mapsto -x$ on $\Omega(U, s)$. -/
theorem even_congruenceCount_of_pos (p : ℕ) {m : ℕ} (q : Fin m → ℕ) (U : Finset (Fin m))
    {s : ℕ} (hs : 1 ≤ s) :
    Even (congruenceCount p q U s) := by
  refine even_card_of_involutive_fixedPointFree Neg.neg neg_neg (omegaFinset p q U s)
    (fun _ ↦ neg_mem_omegaFinset_iff) fun x hx ↦ ?_
  exact neg_ne_self_of_l1Norm_eq hs (mem_omegaFinset_iff.mp hx).2

/-- For every positive norm `1 ≤ s`, the total congruence count $N_{\mathcal{L}}(s)$ is even. -/
theorem even_totalCongruenceCount_of_pos (p : ℕ) {m : ℕ} (q : Fin m → ℕ) {s : ℕ} (hs : 1 ≤ s) :
    Even (totalCongruenceCount p q s) :=
  even_congruenceCount_of_pos p q Finset.univ hs

end CountingInvariants

end Papers.arxiv_2411_03525

end
