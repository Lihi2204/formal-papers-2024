module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoshi Sogo, "Theory of general theta
   relations, addition formulas, and theta constants identities", arXiv:2412.06076 (v1),
   https://arxiv.org/abs/2412.06076. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06076.Defs
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.GroupTheory.Index

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Lattice Tower, Dual Characters, and Igusa's Lemma for General Theta Relations

This module formalizes the lattice-theoretic framework and Igusa's summation lemma in Section 2.3
of Kiyoshi Sogo's paper *Theory of general theta relations, addition formulas, and theta constants
identities* (`arXiv:2412.06076v1`) under standard Lean axioms:

1. **The Lattice Tower $L_1, L_2, L \le (\mathbb{Q}^g)^n$**:
   We define the integer lattice $L_1 = \mathbb{Z}^{ng}$ (`latticeL1`), its Smith–Sogo reflection
   image $L_2 = \mathbb{Z}^{ng} S_n$ (`latticeL2`), and their sum $L = L_1 + L_2$ (`latticeL`) as
   canonical `AddSubgroup (Fin n → Fin g → ℚ)` subgroups, together with explicit additive
   equivalences `intTupleEquivLatticeL1` and `intTupleEquivLatticeL2`.
2. **Explicit Structure of $L$, Diagonal Coset Transversals, and Relative Indices**:
   Using coset halving under $S_n$, we prove that $L = \mathbb{Z}^{ng} + \Delta(\frac{1}{\lambda}
   \mathbb{Z}^g)$ (`mem_latticeL_iff`), construct canonical additive equivalences
   $L / L_1 \simeq (\mathbb{Z}/\lambda\mathbb{Z})^g$ (`quotientL1AddEquiv`) and
   $L / L_2 \simeq (\mathbb{Z}/\lambda\mathbb{Z})^g$ (`quotientL2AddEquiv`), deduce
   $[L : L_1] = [L : L_2] = \lambda^g$ (`relIndex_latticeL1_latticeL`,
   `relIndex_latticeL2_latticeL`), and establish the direct coset decompositions
   `latticeL1ProdEquiv` and `latticeL2ProdEquiv` along the diagonal transversal `diagCosetRep`.
3. **Dual Character Group $(L / L_1)^\wedge$ and Igusa's Summation Lemma**:
   Using `dualCharMultiplier`, we parametrize the Pontryagin dual `AddChar (L / L_1) ℂ`
   bijectively by `Fin g → ZMod (cycleNumber n)` (`dualCharOfZMod`, `dualCharEquiv`), evaluate
   these characters explicitly on $L_2 + \zeta$ (`dualCharOfZMod_eval_reflection`), and prove
   Igusa's summation identity in both abstract character form (`igusa_lattice_lemma_abstract`) and
   explicit `ZMod (cycleNumber n)`-parametrized form (`igusa_lattice_lemma`).

## Main declarations

- `Papers.arxiv_2412_06076.latticeL1`, `Papers.arxiv_2412_06076.latticeL2`,
  `Papers.arxiv_2412_06076.latticeL`, `Papers.arxiv_2412_06076.reflectionAddEquiv`.
- `Papers.arxiv_2412_06076.diagRatCharVec`, `Papers.arxiv_2412_06076.diagCosetRep`,
  `Papers.arxiv_2412_06076.mem_latticeL_iff`.
- `Papers.arxiv_2412_06076.quotientL1AddEquiv`, `Papers.arxiv_2412_06076.quotientL2AddEquiv`,
  `Papers.arxiv_2412_06076.relIndex_latticeL1_latticeL`,
  `Papers.arxiv_2412_06076.relIndex_latticeL2_latticeL`,
  `Papers.arxiv_2412_06076.latticeL1ProdEquiv`, `Papers.arxiv_2412_06076.latticeL2ProdEquiv`.
- `Papers.arxiv_2412_06076.dualCharOfZMod`, `Papers.arxiv_2412_06076.dualCharEquiv`,
  `Papers.arxiv_2412_06076.dualCharOfZMod_eval_reflection`,
  `Papers.arxiv_2412_06076.igusa_lattice_lemma_abstract`,
  `Papers.arxiv_2412_06076.igusa_lattice_lemma`.

## Source correspondence

- `main.tex` (`arXiv:2412.06076v1`):
  - Section 2.3, lines 283–295 (`eq. (2.12)`–`(2.13)`): `latticeL1`, `latticeL2`,
    `latticeL`, `relIndex_latticeL1_latticeL`, `relIndex_latticeL2_latticeL`,
    `igusa_lattice_lemma_abstract`, `igusa_lattice_lemma`.
  - Section 2.3, lines 316–324 (`eq. (2.17)`, dual characters of $L / L_1$ and diagonal coset
    representatives of $L / L_2$): `diagRatCharVec`, `diagCosetRep`, `quotientL1AddEquiv`,
    `quotientL2AddEquiv`, `latticeL2ProdEquiv`, `dualCharOfZMod`, `dualCharEquiv`,
    `dualCharOfZMod_eval_reflection`.

## Formalization Notes

In `main.tex` line 318 (`eq. (2.17)`), the displayed formula
$\chi(\xi) = \mathbf{e}[\sum_{j=1}^n \xi_j \cdot a'']$ for $a'' \in \frac{1}{\lambda}\mathbb{Z}^g$
is not trivial on $L_1 = \mathbb{Z}^{ng}$ (for instance on a basis vector $\xi = (e_i, 0, \dots,
0)$), so it does not descend directly to $L / L_1$. The true characters of $L / L_1$ are given by
`dualCharOfZMod`, whose restriction to $\eta = p S_n \in L_2$ evaluates to
$\mathbf{e}[\sum_{j=1}^n p_j \cdot a'']$ (`dualCharOfZMod_eval_reflection`), matching the paper's
subsequent step on `L_2` while contributing the exact diagonal phase factor on `diagCosetRep`.
-/

public section

namespace Papers.arxiv_2412_06076

open scoped BigOperators

/-! ### The Lattice Tower `L_1`, `L_2`, and `L = L_1 + L_2` -/

section LatticeTower

/-- The integer lattice `L_1 = ℤ^{n g}` inside `(ℚ^g)^n`, realized as an `AddSubgroup` of
`Fin n → Fin g → ℚ`. -/
def latticeL1 (n g : ℕ) : AddSubgroup (Fin n → Fin g → ℚ) where
  carrier := {x | ∃ ξ : Fin n → Fin g → ℤ, x = fun j i ↦ (ξ j i : ℚ)}
  add_mem' := by
    rintro _ _ ⟨ξ₁, rfl⟩ ⟨ξ₂, rfl⟩
    exact ⟨ξ₁ + ξ₂, by ext j i; simp⟩
  zero_mem' := ⟨0, by ext j i; simp⟩
  neg_mem' := by
    rintro _ ⟨ξ, rfl⟩
    exact ⟨-ξ, by ext j i; simp⟩

/-- Carrier description of `latticeL1`. -/
theorem latticeL1_def (n g : ℕ) :
    (latticeL1 n g : Set (Fin n → Fin g → ℚ)) =
      {x | ∃ ξ : Fin n → Fin g → ℤ, x = fun j i ↦ (ξ j i : ℚ)} := by rfl

/-- Membership characterization for `latticeL1`. -/
@[simp, grind =]
lemma mem_latticeL1_iff {n g : ℕ} (x : Fin n → Fin g → ℚ) :
    x ∈ latticeL1 n g ↔ ∃ ξ : Fin n → Fin g → ℤ, x = fun j i ↦ (ξ j i : ℚ) := by rfl

/-- Canonical additive equivalence between `Fin n → Fin g → ℤ` and `latticeL1 n g`. -/
def intTupleEquivLatticeL1 (n g : ℕ) : (Fin n → Fin g → ℤ) ≃+ latticeL1 n g where
  toFun ξ := ⟨fun j i ↦ (ξ j i : ℚ), ⟨ξ, rfl⟩⟩
  invFun x j i := ⌊x.1 j i⌋
  left_inv ξ := by
    ext j i
    exact Int.floor_intCast (ξ j i)
  right_inv x := by
    rcases x.2 with ⟨ξ, hξ⟩
    ext j i
    simp [hξ, Int.floor_intCast]
  map_add' ξ₁ ξ₂ := by
    ext j i
    simp

@[simp, grind =]
lemma coe_intTupleEquivLatticeL1_apply (n g : ℕ) (ξ : Fin n → Fin g → ℤ) :
    (intTupleEquivLatticeL1 n g ξ : Fin n → Fin g → ℚ) = fun j i ↦ (ξ j i : ℚ) := by rfl

@[simp, grind =]
lemma intTupleEquivLatticeL1_symm_apply (n g : ℕ) (x : latticeL1 n g) (j : Fin n) (i : Fin g) :
    (intTupleEquivLatticeL1 n g).symm x j i = ⌊x.1 j i⌋ := by rfl

/-- Additive automorphism of `(ℚ^g)^n` induced by the involutive Smith–Sogo reflection `S_n`
for `0 < n`. -/
def reflectionAddEquiv (n g : ℕ) (hn : 0 < n) :
    (Fin n → Fin g → ℚ) ≃+ (Fin n → Fin g → ℚ) where
  toFun := reflectionAction ℚ n
  invFun := reflectionAction ℚ n
  left_inv := reflectionAction_involutive ℚ n (Nat.cast_ne_zero.mpr hn.ne')
  right_inv := reflectionAction_involutive ℚ n (Nat.cast_ne_zero.mpr hn.ne')
  map_add' := reflectionAction_add ℚ n

/-- Unfolding identity for the forward map of `reflectionAddEquiv`. -/
theorem reflectionAddEquiv_def (n g : ℕ) (hn : 0 < n) :
    (reflectionAddEquiv n g hn : (Fin n → Fin g → ℚ) → (Fin n → Fin g → ℚ)) =
      reflectionAction ℚ n := by rfl

@[simp, grind =]
lemma reflectionAddEquiv_apply (n g : ℕ) (hn : 0 < n) (x : Fin n → Fin g → ℚ) :
    reflectionAddEquiv n g hn x = reflectionAction ℚ n x := by rfl

@[simp, grind =]
lemma reflectionAddEquiv_symm_apply (n g : ℕ) (hn : 0 < n) (x : Fin n → Fin g → ℚ) :
    (reflectionAddEquiv n g hn).symm x = reflectionAction ℚ n x := by rfl

/-- The reflected lattice `L_2 = ℤ^{n g} S_n` inside `(ℚ^g)^n`, defined as the image of
`latticeL1 n g` under `reflectionAction ℚ n`. -/
def latticeL2 (n g : ℕ) : AddSubgroup (Fin n → Fin g → ℚ) :=
  (latticeL1 n g).map (AddMonoidHom.mk' (reflectionAction ℚ n) (reflectionAction_add ℚ n))

/-- Unfolding identity for `latticeL2`. -/
theorem latticeL2_def (n g : ℕ) :
    latticeL2 n g =
      (latticeL1 n g).map
        (AddMonoidHom.mk' (reflectionAction ℚ n) (reflectionAction_add ℚ n)) := by rfl

/-- Membership characterization for `latticeL2`. -/
@[simp, grind =]
lemma mem_latticeL2_iff {n g : ℕ} (x : Fin n → Fin g → ℚ) :
    x ∈ latticeL2 n g ↔
      ∃ ξ : Fin n → Fin g → ℤ, x = reflectionAction ℚ n (fun j i ↦ (ξ j i : ℚ)) := by
  rw [latticeL2_def, AddSubgroup.mem_map]
  constructor
  · rintro ⟨y, ⟨ξ, rfl⟩, rfl⟩
    exact ⟨ξ, rfl⟩
  · rintro ⟨ξ, rfl⟩
    exact ⟨fun j i ↦ (ξ j i : ℚ), ⟨ξ, rfl⟩, rfl⟩

/-- Canonical additive equivalence between `Fin n → Fin g → ℤ` and `latticeL2 n g` induced by
`reflectionAction ℚ n` when `0 < n`. -/
def intTupleEquivLatticeL2 {n g : ℕ} (hn : 0 < n) :
    (Fin n → Fin g → ℤ) ≃+ latticeL2 n g where
  toFun ξ := ⟨reflectionAction ℚ n (fun j i ↦ (ξ j i : ℚ)),
    (mem_latticeL2_iff _).mpr ⟨ξ, rfl⟩⟩
  invFun y j i := ⌊reflectionAction ℚ n y.1 j i⌋
  left_inv ξ := by
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    ext j i
    change ⌊reflectionAction ℚ n (reflectionAction ℚ n fun j' i' ↦ (ξ j' i' : ℚ)) j i⌋ = ξ j i
    rw [reflectionAction_involutive ℚ n hn0]
    exact Int.floor_intCast (ξ j i)
  right_inv y := by
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rcases (mem_latticeL2_iff y.1).mp y.2 with ⟨ξ, hξ⟩
    apply Subtype.ext
    change reflectionAction ℚ n (fun j' i' ↦ (⌊reflectionAction ℚ n y.1 j' i'⌋ : ℚ)) = y.1
    have hinv : reflectionAction ℚ n y.1 = fun j' i' ↦ (ξ j' i' : ℚ) := by
      rw [hξ, reflectionAction_involutive ℚ n hn0]
    have hfl : (fun j' i' ↦ (⌊reflectionAction ℚ n y.1 j' i'⌋ : ℚ)) =
        fun j' i' ↦ (ξ j' i' : ℚ) := by
      ext j' i'
      rw [hinv, Int.floor_intCast]
    rw [hfl, ← hξ]
  map_add' ξ₁ ξ₂ := by
    apply Subtype.ext
    have hcast : (fun j' i' ↦ ((ξ₁ + ξ₂) j' i' : ℚ)) =
        (fun j' i' ↦ (ξ₁ j' i' : ℚ)) + (fun j' i' ↦ (ξ₂ j' i' : ℚ)) := by
      ext j' i'; simp
    change reflectionAction ℚ n (fun j i ↦ ((ξ₁ + ξ₂) j i : ℚ)) =
      reflectionAction ℚ n (fun j i ↦ (ξ₁ j i : ℚ)) +
        reflectionAction ℚ n (fun j i ↦ (ξ₂ j i : ℚ))
    rw [hcast, reflectionAction_add]

@[simp, grind =]
lemma coe_intTupleEquivLatticeL2_apply {n g : ℕ} (hn : 0 < n) (ξ : Fin n → Fin g → ℤ) :
    (intTupleEquivLatticeL2 hn ξ : Fin n → Fin g → ℚ) =
      reflectionAction ℚ n (fun j i ↦ (ξ j i : ℚ)) := by rfl

/-- The sum lattice `L = L_1 + L_2` inside `(ℚ^g)^n`. -/
def latticeL (n g : ℕ) : AddSubgroup (Fin n → Fin g → ℚ) :=
  latticeL1 n g ⊔ latticeL2 n g

/-- Unfolding identity for `latticeL`. -/
theorem latticeL_def (n g : ℕ) : latticeL n g = latticeL1 n g ⊔ latticeL2 n g := by rfl

/-- Inclusion `L_1 ≤ L`. -/
theorem le_latticeL_left {n g : ℕ} : latticeL1 n g ≤ latticeL n g :=
  le_sup_left

/-- Inclusion `L_2 ≤ L`. -/
theorem le_latticeL_right {n g : ℕ} : latticeL2 n g ≤ latticeL n g :=
  le_sup_right

/-- Stability of `latticeL n g` under `reflectionAction ℚ n` when `0 < n`. -/
theorem reflectionAction_mem_latticeL {n g : ℕ} (hn : 0 < n) {x : Fin n → Fin g → ℚ}
    (hx : x ∈ latticeL n g) :
    reflectionAction ℚ n x ∈ latticeL n g := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [latticeL_def, AddSubgroup.mem_sup] at hx
  rcases hx with ⟨y, hy, z, hz, rfl⟩
  rw [reflectionAction_add]
  refine AddSubgroup.add_mem _ (le_latticeL_right ?_) (le_latticeL_left ?_)
  · rcases (mem_latticeL1_iff y).mp hy with ⟨ξ, rfl⟩
    exact (mem_latticeL2_iff _).mpr ⟨ξ, rfl⟩
  · rcases (mem_latticeL2_iff z).mp hz with ⟨ξ, rfl⟩
    rw [reflectionAction_involutive ℚ n hn0]
    exact ⟨ξ, rfl⟩

/-- Involutive additive equivalence on `latticeL n g` induced by `reflectionAction ℚ n`. -/
def reflectionLatticeLEquiv {n g : ℕ} (hn : 0 < n) : latticeL n g ≃+ latticeL n g where
  toFun x := ⟨reflectionAction ℚ n x.1, reflectionAction_mem_latticeL hn x.2⟩
  invFun x := ⟨reflectionAction ℚ n x.1, reflectionAction_mem_latticeL hn x.2⟩
  left_inv x := Subtype.ext (reflectionAction_involutive ℚ n (Nat.cast_ne_zero.mpr hn.ne') x.1)
  right_inv x := Subtype.ext (reflectionAction_involutive ℚ n (Nat.cast_ne_zero.mpr hn.ne') x.1)
  map_add' x y := Subtype.ext (reflectionAction_add ℚ n x.1 y.1)

@[simp, grind =]
lemma coe_reflectionLatticeLEquiv_apply {n g : ℕ} (hn : 0 < n) (x : latticeL n g) :
    (reflectionLatticeLEquiv hn x : Fin n → Fin g → ℚ) = reflectionAction ℚ n x.1 := by rfl

end LatticeTower

/-! ### Explicit Structure of `L`, Diagonal Transversals, and Relative Indices -/

section DiagonalTransversals

/-- Diagonal rational characteristic tuple `(a', ..., a') ∈ (ℚ^g)^n` associated with
`m : Fin g → ZMod (cycleNumber n)`. -/
def diagRatCharVec (n : ℕ) {g : ℕ} (m : Fin g → ZMod (cycleNumber n)) :
    Fin n → Fin g → ℚ :=
  fun _ i ↦ ((m i).val : ℚ) / (cycleNumber n : ℚ)

/-- Unfolding identity for `diagRatCharVec`. -/
theorem diagRatCharVec_def (n : ℕ) {g : ℕ} (m : Fin g → ZMod (cycleNumber n)) :
    diagRatCharVec n m = fun _ i ↦ ((m i).val : ℚ) / (cycleNumber n : ℚ) := by rfl

@[simp, grind =]
lemma diagRatCharVec_apply (n : ℕ) {g : ℕ} (m : Fin g → ZMod (cycleNumber n))
    (j : Fin n) (i : Fin g) :
    diagRatCharVec n m j i = ((m i).val : ℚ) / (cycleNumber n : ℚ) := by rfl

@[simp]
lemma diagRatCharVec_zero (n : ℕ) {g : ℕ} :
    diagRatCharVec n (0 : Fin g → ZMod (cycleNumber n)) = 0 := by
  ext j i
  simp [diagRatCharVec_apply]

/-- Complex-cast bridge identifying `diagRatCharVec n m j i` with
`ratCharVec (cycleNumber n) m i`. -/
theorem cast_diagRatCharVec_apply (n : ℕ) {g : ℕ} (m : Fin g → ZMod (cycleNumber n))
    (j : Fin n) (i : Fin g) :
    (diagRatCharVec n m j i : ℂ) = ratCharVec (cycleNumber n) m i := by
  simp [diagRatCharVec_apply, ratCharVec_apply]

/-- Every diagonal rational characteristic tuple `diagRatCharVec n m` belongs to `latticeL n g`
for `0 < n`. -/
theorem diagRatCharVec_mem_latticeL {n g : ℕ} (hn : 0 < n)
    (m : Fin g → ZMod (cycleNumber n)) :
    diagRatCharVec n m ∈ latticeL n g := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hlam0 : (cycleNumber n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (cycleNumber_pos hn).ne'
  let ξ : Fin n → Fin g → ℤ := fun j i ↦
    if j = ⟨0, hn⟩ then (dualCharMultiplier n : ℤ) * ((m i).val : ℤ) else 0
  let x₁ : Fin n → Fin g → ℚ := fun j i ↦ (ξ j i : ℚ)
  have hx₁ : x₁ ∈ latticeL n g := le_latticeL_left ⟨ξ, rfl⟩
  have hx₂ : reflectionAction ℚ n x₁ ∈ latticeL n g :=
    le_latticeL_right ((mem_latticeL2_iff _).mpr ⟨ξ, rfl⟩)
  have hsum_mem : x₁ + reflectionAction ℚ n x₁ ∈ latticeL n g :=
    AddSubgroup.add_mem _ hx₁ hx₂
  have hsum_val : ∀ j : Fin n, ∀ i : Fin g,
      (x₁ + reflectionAction ℚ n x₁) j i =
        (2 / (n : ℚ)) * ((dualCharMultiplier n : ℚ) * ((m i).val : ℚ)) := by
    intro j i
    have hsum_k : (∑ k : Fin n, x₁ k i) =
        (dualCharMultiplier n : ℚ) * ((m i).val : ℚ) := by
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [x₁, ξ]
      · intro k _ hk
        simp [x₁, ξ, hk]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    simp only [Pi.add_apply, reflectionAction_apply, Pi.sub_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, hsum_k]
    ring
  have h2c := two_mul_dualCharMultiplier_mul_cycleNumber n
  by_cases he : Even n
  · simp only [he, ↓reduceIte] at h2c
    have h2c_q : 2 * (dualCharMultiplier n : ℚ) * (cycleNumber n : ℚ) = (n : ℚ) := by
      exact_mod_cast h2c
    have heq : diagRatCharVec n m = x₁ + reflectionAction ℚ n x₁ := by
      ext j i
      rw [hsum_val j i, diagRatCharVec_apply]
      field_simp
      linear_combination -((m i).val : ℚ) * h2c_q
    rwa [heq]
  · simp only [he, ↓reduceIte] at h2c
    have h2c_q : 2 * (dualCharMultiplier n : ℚ) * (cycleNumber n : ℚ) =
        (n : ℚ) * ((cycleNumber n : ℚ) + 1) := by
      exact_mod_cast h2c
    let z₁ : Fin n → Fin g → ℚ := fun _ i ↦ (((m i).val : ℤ) : ℚ)
    have hz₁ : z₁ ∈ latticeL n g := le_latticeL_left ⟨fun _ i ↦ ((m i).val : ℤ), rfl⟩
    have heq : diagRatCharVec n m = x₁ + reflectionAction ℚ n x₁ - z₁ := by
      ext j i
      change diagRatCharVec n m j i = (x₁ + reflectionAction ℚ n x₁) j i - z₁ j i
      rw [hsum_val j i, diagRatCharVec_apply]
      simp only [z₁, Int.cast_natCast]
      field_simp
      linear_combination -((m i).val : ℚ) * h2c_q
    rw [heq]
    exact AddSubgroup.sub_mem _ hsum_mem hz₁

/-- Explicit decomposition of `latticeL n g` as `ℤ^{n g} + Δ((1 / λ) ℤ^g)` for `0 < n`. -/
theorem mem_latticeL_iff {n g : ℕ} (hn : 0 < n) (x : Fin n → Fin g → ℚ) :
    x ∈ latticeL n g ↔
      ∃ (ξ : Fin n → Fin g → ℤ) (m : Fin g → ZMod (cycleNumber n)),
        x = (fun j i ↦ (ξ j i : ℚ)) + diagRatCharVec n m := by
  have : NeZero (cycleNumber n) := ⟨(cycleNumber_pos hn).ne'⟩
  constructor
  · intro hx
    rw [latticeL_def, AddSubgroup.mem_sup] at hx
    rcases hx with ⟨y, ⟨ξ₁, rfl⟩, z, hz, rfl⟩
    rcases (mem_latticeL2_iff z).mp hz with ⟨ξ₂, rfl⟩
    have hcoset : ∀ i : Fin g, ∃ ℓ : ℕ, ℓ < cycleNumber n ∧ ∀ j : Fin n,
        reflectionAction ℚ n (fun k ↦ (ξ₂ k i : ℚ)) j ∈ cosetClass (cycleNumber n) ℓ :=
      fun i ↦ reflectionAction_int_coset hn (fun k ↦ ξ₂ k i)
    choose ℓ hℓ_lt hℓ_mem using hcoset
    have hq_ex : ∀ j : Fin n, ∀ i : Fin g, ∃ q : ℤ,
        reflectionAction ℚ n (fun k ↦ (ξ₂ k i : ℚ)) j =
          (q : ℚ) + (ℓ i : ℚ) / (cycleNumber n : ℚ) :=
      fun j i ↦ (mem_cosetClass_iff _ _ _).mp (hℓ_mem i j)
    choose q hq using hq_ex
    let m : Fin g → ZMod (cycleNumber n) := fun i ↦ (ℓ i : ZMod (cycleNumber n))
    refine ⟨fun j i ↦ ξ₁ j i + q j i, m, ?_⟩
    ext j i
    have hcoord : reflectionAction ℚ n (fun j' i' ↦ (ξ₂ j' i' : ℚ)) j i =
        reflectionAction ℚ n (fun k ↦ (ξ₂ k i : ℚ)) j := by
      simp [reflectionAction_apply]
    have hm_val : (m i).val = ℓ i := ZMod.val_natCast_of_lt (hℓ_lt i)
    simp only [Pi.add_apply, diagRatCharVec_apply, hm_val, hcoord, hq j i, Int.cast_add]
    ring
  · rintro ⟨ξ, m, rfl⟩
    exact AddSubgroup.add_mem _ (le_latticeL_left ⟨ξ, rfl⟩) (diagRatCharVec_mem_latticeL hn m)

/-- Diagonal coset representative `(a', ..., a')` viewed as an element of `latticeL n g`. -/
def diagCosetRep {n g : ℕ} (hn : 0 < n) (m : Fin g → ZMod (cycleNumber n)) : latticeL n g :=
  ⟨diagRatCharVec n m, diagRatCharVec_mem_latticeL hn m⟩

/-- Unfolding identity for `diagCosetRep`. -/
theorem diagCosetRep_def {n g : ℕ} (hn : 0 < n) (m : Fin g → ZMod (cycleNumber n)) :
    diagCosetRep hn m = ⟨diagRatCharVec n m, diagRatCharVec_mem_latticeL hn m⟩ := by rfl

@[simp, grind =]
lemma coe_diagCosetRep {n g : ℕ} (hn : 0 < n) (m : Fin g → ZMod (cycleNumber n)) :
    (diagCosetRep hn m : Fin n → Fin g → ℚ) = diagRatCharVec n m := by rfl

private lemma cycleNumber_mul_coord_eq_intCast {n g : ℕ} (hn : 0 < n)
    (ξ : Fin n → Fin g → ℤ) (m : Fin g → ZMod (cycleNumber n)) (j : Fin n) (i : Fin g) :
    (cycleNumber n : ℚ) * (((fun j' i' ↦ (ξ j' i' : ℚ)) + diagRatCharVec n m) j i) =
      (((cycleNumber n : ℤ) * ξ j i + ((m i).val : ℤ) : ℤ) : ℚ) := by
  have hlam0 : (cycleNumber n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (cycleNumber_pos hn).ne'
  simp only [Pi.add_apply, diagRatCharVec_apply, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  field_simp

private lemma floor_cycleNumber_mul_coord {n g : ℕ} (hn : 0 < n)
    (ξ : Fin n → Fin g → ℤ) (m : Fin g → ZMod (cycleNumber n)) (j : Fin n) (i : Fin g) :
    ⌊(cycleNumber n : ℚ) * (((fun j' i' ↦ (ξ j' i' : ℚ)) + diagRatCharVec n m) j i)⌋ =
      (cycleNumber n : ℤ) * ξ j i + ((m i).val : ℤ) := by
  rw [cycleNumber_mul_coord_eq_intCast hn ξ m j i, Int.floor_intCast]

private lemma zmod_floor_cycleNumber_mul_coord {n g : ℕ} (hn : 0 < n)
    (ξ : Fin n → Fin g → ℤ) (m : Fin g → ZMod (cycleNumber n)) (j : Fin n) (i : Fin g) :
    (⌊(cycleNumber n : ℚ) * (((fun j' i' ↦ (ξ j' i' : ℚ)) + diagRatCharVec n m) j i)⌋ :
      ZMod (cycleNumber n)) = m i := by
  have : NeZero (cycleNumber n) := ⟨(cycleNumber_pos hn).ne'⟩
  rw [floor_cycleNumber_mul_coord hn ξ m j i]
  simp

private def latticeLToZModHom {n g : ℕ} (hn : 0 < n) :
    latticeL n g →+ (Fin g → ZMod (cycleNumber n)) where
  toFun x i := (⌊(cycleNumber n : ℚ) * x.1 ⟨0, hn⟩ i⌋ : ZMod (cycleNumber n))
  map_zero' := by
    ext i
    simp
  map_add' x y := by
    rcases (mem_latticeL_iff hn x.1).mp x.2 with ⟨ξ₁, m₁, hx⟩
    rcases (mem_latticeL_iff hn y.1).mp y.2 with ⟨ξ₂, m₂, hy⟩
    ext i
    have h1 := cycleNumber_mul_coord_eq_intCast hn ξ₁ m₁ ⟨0, hn⟩ i
    have h2 := cycleNumber_mul_coord_eq_intCast hn ξ₂ m₂ ⟨0, hn⟩ i
    rw [← hx] at h1
    rw [← hy] at h2
    have hadd : (cycleNumber n : ℚ) * (x + y).1 ⟨0, hn⟩ i =
        ((((cycleNumber n : ℤ) * ξ₁ ⟨0, hn⟩ i + ((m₁ i).val : ℤ)) +
          ((cycleNumber n : ℤ) * ξ₂ ⟨0, hn⟩ i + ((m₂ i).val : ℤ)) : ℤ) : ℚ) := by
      change (cycleNumber n : ℚ) * (x.1 ⟨0, hn⟩ i + y.1 ⟨0, hn⟩ i) = _
      rw [mul_add, h1, h2]
      push_cast
      ring
    simp only [Pi.add_apply]
    rw [hadd, h1, h2, Int.floor_intCast, Int.floor_intCast, Int.floor_intCast, Int.cast_add]

/-- Canonical additive equivalence `L / L_1 ≃+ (ℤ / λℤ)^g` for `0 < n`. -/
noncomputable def quotientL1AddEquiv {n g : ℕ} (hn : 0 < n) :
    (latticeL n g ⧸ (latticeL1 n g).addSubgroupOf (latticeL n g)) ≃+
      (Fin g → ZMod (cycleNumber n)) := by
  refine AddEquiv.ofBijective
    (QuotientAddGroup.lift ((latticeL1 n g).addSubgroupOf (latticeL n g))
      (latticeLToZModHom hn) ?_) ⟨?_, ?_⟩
  · intro x hx
    rw [AddSubgroup.mem_addSubgroupOf, mem_latticeL1_iff] at hx
    rcases hx with ⟨ξ, hξ⟩
    ext i
    have h0 : x.1 = (fun j' i' ↦ (ξ j' i' : ℚ)) + diagRatCharVec n 0 := by
      simp [hξ]
    simpa [latticeLToZModHom, h0] using
      zmod_floor_cycleNumber_mul_coord hn ξ 0 ⟨0, hn⟩ i
  · intro q₁ q₂ hq
    induction q₁ using QuotientAddGroup.induction_on with | H x => ?_
    induction q₂ using QuotientAddGroup.induction_on with | H y => ?_
    rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf]
    have hsub : latticeLToZModHom hn (x - y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hq
    rcases (mem_latticeL_iff hn (x - y).1).mp (x - y).2 with ⟨ξ, m, hm⟩
    have hm0 : m = 0 := by
      ext i
      have hi : latticeLToZModHom hn (x - y) i = 0 := by
        simpa using congrFun hsub i
      have hi' : (⌊(cycleNumber n : ℚ) *
          (((fun j' i' ↦ (ξ j' i' : ℚ)) + diagRatCharVec n m) ⟨0, hn⟩ i)⌋ :
            ZMod (cycleNumber n)) = 0 := by
        simpa [latticeLToZModHom, hm] using hi
      exact (zmod_floor_cycleNumber_mul_coord hn ξ m ⟨0, hn⟩ i).symm.trans hi'
    subst hm0
    rw [hm, diagRatCharVec_zero, add_zero]
    exact ⟨ξ, rfl⟩
  · intro m
    refine ⟨QuotientAddGroup.mk (diagCosetRep hn m), ?_⟩
    ext i
    have h0 : (diagCosetRep hn m).1 = (fun _ _ ↦ ((0 : ℤ) : ℚ)) + diagRatCharVec n m := by
      ext j' i'
      simp
    simpa [latticeLToZModHom, h0] using
      zmod_floor_cycleNumber_mul_coord hn 0 m ⟨0, hn⟩ i

/-- Evaluation formula for `quotientL1AddEquiv` on a coset `QuotientAddGroup.mk x`. -/
theorem quotientL1AddEquiv_mk_apply {n g : ℕ} (hn : 0 < n) (x : latticeL n g) (i : Fin g) :
    quotientL1AddEquiv hn (QuotientAddGroup.mk x) i =
      (⌊(cycleNumber n : ℚ) * x.1 ⟨0, hn⟩ i⌋ : ZMod (cycleNumber n)) := by rfl

@[simp]
theorem quotientL1AddEquiv_mk_diagCosetRep {n g : ℕ} (hn : 0 < n)
    (m : Fin g → ZMod (cycleNumber n)) :
    quotientL1AddEquiv hn (QuotientAddGroup.mk (diagCosetRep hn m)) = m := by
  ext i
  rw [quotientL1AddEquiv_mk_apply]
  have h0 : (diagCosetRep hn m).1 = (fun _ _ ↦ ((0 : ℤ) : ℚ)) + diagRatCharVec n m := by
    ext j' i'
    simp
  rw [h0]
  exact zmod_floor_cycleNumber_mul_coord hn 0 m ⟨0, hn⟩ i

@[simp]
theorem quotientL1AddEquiv_symm_apply {n g : ℕ} (hn : 0 < n)
    (m : Fin g → ZMod (cycleNumber n)) :
    (quotientL1AddEquiv hn).symm m = QuotientAddGroup.mk (diagCosetRep hn m) := by
  apply (quotientL1AddEquiv hn).injective
  simp

/-- Finite-type structure on the quotient `L / L_1` for all `n` and `g`. -/
noncomputable scoped instance instFintypeQuotientL1 (n g : ℕ) :
    Fintype (latticeL n g ⧸ (latticeL1 n g).addSubgroupOf (latticeL n g)) := by
  by_cases hn : 0 < n
  · have : NeZero (cycleNumber n) := ⟨(cycleNumber_pos hn).ne'⟩
    exact Fintype.ofEquiv (Fin g → ZMod (cycleNumber n)) (quotientL1AddEquiv hn).symm.toEquiv
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have : Subsingleton (latticeL 0 g ⧸ (latticeL1 0 g).addSubgroupOf (latticeL 0 g)) :=
      ⟨fun a b ↦ by
        induction a using QuotientAddGroup.induction_on
        induction b using QuotientAddGroup.induction_on
        exact congrArg QuotientAddGroup.mk (Subsingleton.elim _ _)⟩
    exact Fintype.ofSubsingleton 0

/-- Relative index formula `[L : L_1] = λ(n)^g` for `0 < n`. -/
theorem relIndex_latticeL1_latticeL {n g : ℕ} (hn : 0 < n) :
    (latticeL1 n g).relIndex (latticeL n g) = (cycleNumber n) ^ g := by
  have : NeZero (cycleNumber n) := ⟨(cycleNumber_pos hn).ne'⟩
  rw [AddSubgroup.relIndex, AddSubgroup.index,
    Nat.card_congr (quotientL1AddEquiv hn).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

private lemma reflectionLatticeLEquiv_diagCosetRep {n g : ℕ} (hn : 0 < n)
    (m : Fin g → ZMod (cycleNumber n)) :
    reflectionLatticeLEquiv hn (diagCosetRep hn m) = diagCosetRep hn m := by
  apply Subtype.ext
  rw [coe_reflectionLatticeLEquiv_apply, coe_diagCosetRep, diagRatCharVec_def]
  exact reflectionAction_const ℚ n (Nat.cast_ne_zero.mpr hn.ne') _

/-- Canonical additive equivalence `L / L_2 ≃+ (ℤ / λℤ)^g` induced by `reflectionAction ℚ n` and
`quotientL1AddEquiv` when `0 < n`. -/
noncomputable def quotientL2AddEquiv {n g : ℕ} (hn : 0 < n) :
    (latticeL n g ⧸ (latticeL2 n g).addSubgroupOf (latticeL n g)) ≃+
      (Fin g → ZMod (cycleNumber n)) := by
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine AddEquiv.trans ?_ (quotientL1AddEquiv hn)
  refine QuotientAddGroup.congr ((latticeL2 n g).addSubgroupOf (latticeL n g))
    ((latticeL1 n g).addSubgroupOf (latticeL n g)) (reflectionLatticeLEquiv hn) ?_
  ext x
  simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases (mem_latticeL2_iff y.1).mp hy with ⟨ξ, hξ⟩
    change (reflectionLatticeLEquiv hn y).1 ∈ latticeL1 n g
    rw [coe_reflectionLatticeLEquiv_apply, hξ, reflectionAction_involutive ℚ n hn0]
    exact ⟨ξ, rfl⟩
  · intro hx
    refine ⟨reflectionLatticeLEquiv hn x, ?_, (reflectionLatticeLEquiv hn).symm_apply_apply x⟩
    rcases (mem_latticeL1_iff x.1).mp hx with ⟨ξ, hξ⟩
    rw [coe_reflectionLatticeLEquiv_apply, hξ]
    exact (mem_latticeL2_iff _).mpr ⟨ξ, rfl⟩

/-- Evaluation of `quotientL2AddEquiv` on a coset `QuotientAddGroup.mk x`. -/
theorem quotientL2AddEquiv_mk_apply {n g : ℕ} (hn : 0 < n) (x : latticeL n g) :
    quotientL2AddEquiv hn (QuotientAddGroup.mk x) =
      quotientL1AddEquiv hn (QuotientAddGroup.mk (reflectionLatticeLEquiv hn x)) := by rfl

/-- The diagonal representatives `diagCosetRep hn` form a complete irredundant set of coset
representatives of `L / L_2`. -/
@[simp]
theorem quotientL2AddEquiv_mk_diagCosetRep {n g : ℕ} (hn : 0 < n)
    (m : Fin g → ZMod (cycleNumber n)) :
    quotientL2AddEquiv hn (QuotientAddGroup.mk (diagCosetRep hn m)) = m := by
  rw [quotientL2AddEquiv_mk_apply, reflectionLatticeLEquiv_diagCosetRep,
    quotientL1AddEquiv_mk_diagCosetRep]

@[simp]
theorem quotientL2AddEquiv_symm_apply {n g : ℕ} (hn : 0 < n)
    (m : Fin g → ZMod (cycleNumber n)) :
    (quotientL2AddEquiv hn).symm m = QuotientAddGroup.mk (diagCosetRep hn m) := by
  apply (quotientL2AddEquiv hn).injective
  simp

/-- Relative index formula `[L : L_2] = λ(n)^g` for `0 < n`. -/
theorem relIndex_latticeL2_latticeL {n g : ℕ} (hn : 0 < n) :
    (latticeL2 n g).relIndex (latticeL n g) = (cycleNumber n) ^ g := by
  have : NeZero (cycleNumber n) := ⟨(cycleNumber_pos hn).ne'⟩
  rw [AddSubgroup.relIndex, AddSubgroup.index,
    Nat.card_congr (quotientL2AddEquiv hn).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Explicit coset decomposition `(Fin n → Fin g → ℤ) × (Fin g → ZMod (cycleNumber n)) ≃ L`
along `L_1` and the diagonal transversal `diagCosetRep` for `0 < n`. -/
noncomputable def latticeL1ProdEquiv {n g : ℕ} (hn : 0 < n) :
    (Fin n → Fin g → ℤ) × (Fin g → ZMod (cycleNumber n)) ≃ latticeL n g where
  toFun p :=
    ⟨(intTupleEquivLatticeL1 n g p.1).1,
      le_latticeL_left (intTupleEquivLatticeL1 n g p.1).2⟩ + diagCosetRep hn p.2
  invFun x :=
    let m := quotientL1AddEquiv hn (QuotientAddGroup.mk x)
    have hmem : (x - diagCosetRep hn m).1 ∈ latticeL1 n g := by
      rw [← AddSubgroup.mem_addSubgroupOf, ← QuotientAddGroup.eq_zero_iff]
      apply (quotientL1AddEquiv hn).injective
      rw [map_zero, QuotientAddGroup.mk_sub, map_sub, quotientL1AddEquiv_mk_diagCosetRep,
        sub_self]
    ((intTupleEquivLatticeL1 n g).symm ⟨(x - diagCosetRep hn m).1, hmem⟩, m)
  left_inv := by
    rintro ⟨ξ, m⟩
    have hm : quotientL1AddEquiv hn
        (QuotientAddGroup.mk
          (⟨(intTupleEquivLatticeL1 n g ξ).1,
            le_latticeL_left (intTupleEquivLatticeL1 n g ξ).2⟩ + diagCosetRep hn m)) = m := by
      have h0 : QuotientAddGroup.mk (s := (latticeL1 n g).addSubgroupOf (latticeL n g))
          ⟨(intTupleEquivLatticeL1 n g ξ).1,
            le_latticeL_left (intTupleEquivLatticeL1 n g ξ).2⟩ = 0 := by
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
        exact (intTupleEquivLatticeL1 n g ξ).2
      rw [QuotientAddGroup.mk_add, h0, zero_add, quotientL1AddEquiv_mk_diagCosetRep]
    ext : 1
    · dsimp only
      ext j i
      rw [intTupleEquivLatticeL1_symm_apply]
      have hsub : (⟨(intTupleEquivLatticeL1 n g ξ).1,
            le_latticeL_left (intTupleEquivLatticeL1 n g ξ).2⟩ + diagCosetRep hn m -
          diagCosetRep hn m).1 j i = (ξ j i : ℚ) := by
        simp
      simp only [hm]
      change ⌊(⟨(intTupleEquivLatticeL1 n g ξ).1,
            le_latticeL_left (intTupleEquivLatticeL1 n g ξ).2⟩ + diagCosetRep hn m -
          diagCosetRep hn m).1 j i⌋ = ξ j i
      rw [hsub, Int.floor_intCast]
    · exact hm
  right_inv x := by
    apply Subtype.ext
    simp only [AddSubgroup.coe_add, coe_intTupleEquivLatticeL1_apply]
    let m := quotientL1AddEquiv hn (QuotientAddGroup.mk x)
    have hmem : (x - diagCosetRep hn m).1 ∈ latticeL1 n g := by
      rw [← AddSubgroup.mem_addSubgroupOf, ← QuotientAddGroup.eq_zero_iff]
      apply (quotientL1AddEquiv hn).injective
      rw [map_zero, QuotientAddGroup.mk_sub, map_sub, quotientL1AddEquiv_mk_diagCosetRep,
        sub_self]
    have hfl : (fun j i ↦ ((intTupleEquivLatticeL1 n g).symm
        ⟨(x - diagCosetRep hn m).1, hmem⟩ j i : ℚ)) = (x - diagCosetRep hn m).1 :=
      congrArg Subtype.val ((intTupleEquivLatticeL1 n g).apply_symm_apply
        ⟨(x - diagCosetRep hn m).1, hmem⟩)
    rw [hfl]
    change (x.1 - (diagCosetRep hn m).1) + (diagCosetRep hn m).1 = x.1
    abel

@[simp, grind =]
lemma coe_latticeL1ProdEquiv_apply {n g : ℕ} (hn : 0 < n)
    (p : (Fin n → Fin g → ℤ) × (Fin g → ZMod (cycleNumber n))) :
    (latticeL1ProdEquiv hn p : Fin n → Fin g → ℚ) =
      (fun j i ↦ (p.1 j i : ℚ)) + diagRatCharVec n p.2 := by rfl

/-- Explicit coset decomposition `latticeL2 n g × (Fin g → ZMod (cycleNumber n)) ≃ latticeL n g`
sending `(η, m')` to `η + diagCosetRep hn m'` for `0 < n`. -/
noncomputable def latticeL2ProdEquiv {n g : ℕ} (hn : 0 < n) :
    latticeL2 n g × (Fin g → ZMod (cycleNumber n)) ≃ latticeL n g where
  toFun p := ⟨p.1.1, le_latticeL_right p.1.2⟩ + diagCosetRep hn p.2
  invFun x :=
    let m' := quotientL2AddEquiv hn (QuotientAddGroup.mk x)
    have hmem : (x - diagCosetRep hn m').1 ∈ latticeL2 n g := by
      rw [← AddSubgroup.mem_addSubgroupOf, ← QuotientAddGroup.eq_zero_iff]
      apply (quotientL2AddEquiv hn).injective
      rw [map_zero, QuotientAddGroup.mk_sub, map_sub, quotientL2AddEquiv_mk_diagCosetRep,
        sub_self]
    (⟨(x - diagCosetRep hn m').1, hmem⟩, m')
  left_inv := by
    rintro ⟨η, m'⟩
    have hm : quotientL2AddEquiv hn
        (QuotientAddGroup.mk (⟨η.1, le_latticeL_right η.2⟩ + diagCosetRep hn m')) = m' := by
      have h0 : QuotientAddGroup.mk (s := (latticeL2 n g).addSubgroupOf (latticeL n g))
          ⟨η.1, le_latticeL_right η.2⟩ = 0 := by
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
        exact η.2
      rw [QuotientAddGroup.mk_add, h0, zero_add, quotientL2AddEquiv_mk_diagCosetRep]
    ext : 1
    · apply Subtype.ext
      dsimp only
      simp only [hm]
      change (η.1 + (diagCosetRep hn m').1) - (diagCosetRep hn m').1 = η.1
      abel
    · exact hm
  right_inv x := by
    apply Subtype.ext
    dsimp only
    change (x.1 - (diagCosetRep hn (quotientL2AddEquiv hn (QuotientAddGroup.mk x))).1) +
        (diagCosetRep hn (quotientL2AddEquiv hn (QuotientAddGroup.mk x))).1 = x.1
    abel

@[simp, grind =]
lemma latticeL2ProdEquiv_apply {n g : ℕ} (hn : 0 < n)
    (p : latticeL2 n g × (Fin g → ZMod (cycleNumber n))) :
    latticeL2ProdEquiv hn p = ⟨p.1.1, le_latticeL_right p.1.2⟩ + diagCosetRep hn p.2 := by rfl

end DiagonalTransversals

/-! ### Dual Characters of `L / L_1` and Igusa's Summation Lemma -/

section DualCharactersAndIgusa

/-- Concrete additive character of `L / L_1` associated with `m'' : Fin g → ZMod (cycleNumber n)`
for nonzero `n`. -/
noncomputable def dualCharOfZMod {n g : ℕ} [NeZero n]
    (m'' : Fin g → ZMod (cycleNumber n)) :
    AddChar (latticeL n g ⧸ (latticeL1 n g).addSubgroupOf (latticeL n g)) ℂ where
  toFun q := ∏ i : Fin g,
    ZMod.stdAddChar ((dualCharMultiplier n : ZMod (cycleNumber n)) *
      quotientL1AddEquiv (Nat.pos_of_ne_zero (NeZero.ne n)) q i * m'' i)
  map_zero_eq_one' := by
    simp
  map_add_eq_mul' q₁ q₂ := by
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hlin : (dualCharMultiplier n : ZMod (cycleNumber n)) *
          quotientL1AddEquiv hn (q₁ + q₂) i * m'' i =
        (dualCharMultiplier n : ZMod (cycleNumber n)) * quotientL1AddEquiv hn q₁ i * m'' i +
          (dualCharMultiplier n : ZMod (cycleNumber n)) * quotientL1AddEquiv hn q₂ i * m'' i := by
      rw [map_add, Pi.add_apply]
      ring
    rw [hlin, AddChar.map_add_eq_mul]

/-- Pointwise product presentation of `dualCharOfZMod`. -/
theorem dualCharOfZMod_apply {n g : ℕ} [NeZero n] (m'' : Fin g → ZMod (cycleNumber n))
    (q : latticeL n g ⧸ (latticeL1 n g).addSubgroupOf (latticeL n g)) :
    dualCharOfZMod m'' q =
      ∏ i : Fin g,
        ZMod.stdAddChar ((dualCharMultiplier n : ZMod (cycleNumber n)) *
          quotientL1AddEquiv (Nat.pos_of_ne_zero (NeZero.ne n)) q i * m'' i) := by rfl

/-- Exponential evaluation formula for `dualCharOfZMod` on `QuotientAddGroup.mk x`. -/
theorem dualCharOfZMod_mk_apply {n g : ℕ} [NeZero n] (m'' : Fin g → ZMod (cycleNumber n))
    (x : latticeL n g) :
    dualCharOfZMod m'' (QuotientAddGroup.mk x) =
      cexpTwoPiI ((dualCharMultiplier n : ℂ) * (cycleNumber n : ℂ) *
        ∑ i : Fin g,
          (x.1 ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ i : ℂ) *
            ratCharVec (cycleNumber n) m'' i) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hlam0 : (cycleNumber n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (cycleNumber_pos hn).ne'
  rcases (mem_latticeL_iff hn x.1).mp x.2 with ⟨ξ, m, hx⟩
  rw [dualCharOfZMod_apply, Finset.mul_sum, cexpTwoPiI_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  set k : ℤ := ⌊(cycleNumber n : ℚ) * x.1 ⟨0, hn⟩ i⌋
  have hk_q : (k : ℚ) = (cycleNumber n : ℚ) * x.1 ⟨0, hn⟩ i := by
    have hcast := cycleNumber_mul_coord_eq_intCast hn ξ m ⟨0, hn⟩ i
    rw [← hx] at hcast
    dsimp only [k]
    rw [hcast, Int.floor_intCast]
  have hk_c : (k : ℂ) = (cycleNumber n : ℂ) * (x.1 ⟨0, hn⟩ i : ℂ) := by
    exact_mod_cast hk_q
  have hzmod : (dualCharMultiplier n : ZMod (cycleNumber n)) *
      quotientL1AddEquiv hn (QuotientAddGroup.mk x) i * m'' i =
      (((dualCharMultiplier n : ℤ) * k * ((m'' i).val : ℤ) : ℤ) : ZMod (cycleNumber n)) := by
    conv_lhs => rw [quotientL1AddEquiv_mk_apply, ← ZMod.natCast_zmod_val (m'' i)]
    push_cast
    rfl
  rw [hzmod, ZMod.stdAddChar_coe, cexpTwoPiI_apply, ratCharVec_apply]
  congr 1
  push_cast
  rw [hk_c]
  field_simp

/-- Bijection `(Fin g → ZMod (cycleNumber n)) ≃ AddChar (L / L_1) ℂ` parametrizing the dual
group of `L / L_1` for nonzero `n`. -/
noncomputable def dualCharEquiv (n g : ℕ) [NeZero n] :
    (Fin g → ZMod (cycleNumber n)) ≃
      AddChar (latticeL n g ⧸ (latticeL1 n g).addSubgroupOf (latticeL n g)) ℂ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine Equiv.ofBijective dualCharOfZMod ?_
  rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq,
    Fintype.card_congr (quotientL1AddEquiv hn).toEquiv]
  refine ⟨?_, rfl⟩
  intro m₁ m₂ hm
  have hunit : IsUnit (dualCharMultiplier n : ZMod (cycleNumber n)) :=
    (ZMod.isUnit_iff_coprime (dualCharMultiplier n) (cycleNumber n)).mpr
      (coprime_dualCharMultiplier_cycleNumber n)
  rcases hunit.exists_right_inv with ⟨cinv, hcinv⟩
  ext i₀
  classical
  let u : Fin g → ZMod (cycleNumber n) := Pi.single i₀ cinv
  let q := (quotientL1AddEquiv hn).symm u
  have hq_eval := DFunLike.congr_fun hm q
  have hprod : ∀ m'' : Fin g → ZMod (cycleNumber n),
      dualCharOfZMod m'' q = ZMod.stdAddChar (m'' i₀) := by
    intro m''
    rw [dualCharOfZMod_apply, (quotientL1AddEquiv hn).apply_symm_apply u]
    rw [Finset.prod_eq_single i₀]
    · simp [u, hcinv]
    · intro i _ hi
      simp [u, Pi.single_eq_of_ne hi]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hprod m₁, hprod m₂] at hq_eval
  exact ZMod.injective_stdAddChar hq_eval

@[simp, grind =]
lemma dualCharEquiv_apply {n g : ℕ} [NeZero n] (m'' : Fin g → ZMod (cycleNumber n)) :
    dualCharEquiv n g m'' = dualCharOfZMod m'' := by
  rw [dualCharEquiv, Equiv.ofBijective_apply]

/-- Evaluation of `dualCharOfZMod m''` on a coset element `η + diagCosetRep hn m'` with
`η = intTupleEquivLatticeL2 hn p`. -/
theorem dualCharOfZMod_eval_reflection {n g : ℕ} [NeZero n] (p : Fin n → Fin g → ℤ)
    (m' m'' : Fin g → ZMod (cycleNumber n)) :
    let hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    dualCharOfZMod m''
        (QuotientAddGroup.mk
          (⟨(intTupleEquivLatticeL2 hn p).1,
            le_latticeL_right (intTupleEquivLatticeL2 hn p).2⟩ + diagCosetRep hn m')) =
      cexpTwoPiI
        ((∑ j : Fin n,
            AlgebraicGeometry.complexDot g (fun i ↦ (p j i : ℂ))
              (ratCharVec (cycleNumber n) m'')) +
          (dualCharMultiplier n : ℂ) * (cycleNumber n : ℂ) *
            AlgebraicGeometry.complexDot g (ratCharVec (cycleNumber n) m')
              (ratCharVec (cycleNumber n) m'')) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hlam0 : (cycleNumber n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (cycleNumber_pos hn).ne'
  dsimp only
  rw [dualCharOfZMod_mk_apply]
  let b : ℤ := if Even n then 0 else 1
  have hb_mul : 2 * (dualCharMultiplier n : ℂ) * (cycleNumber n : ℂ) =
      (n : ℂ) * (1 + (b : ℂ) * (cycleNumber n : ℂ)) := by
    have h2c := two_mul_dualCharMultiplier_mul_cycleNumber n
    by_cases he : Even n
    · simp only [he, ↓reduceIte] at h2c
      simp only [b, he, ↓reduceIte, Int.cast_zero, zero_mul, add_zero, mul_one]
      exact_mod_cast h2c
    · simp only [he, ↓reduceIte] at h2c
      simp only [b, he, ↓reduceIte, Int.cast_one, one_mul]
      have hcast : 2 * (dualCharMultiplier n : ℂ) * (cycleNumber n : ℂ) =
          (n : ℂ) * ((cycleNumber n : ℂ) + 1) := by
        exact_mod_cast h2c
      linear_combination hcast
  let k : ℤ := ∑ i : Fin g,
    (b * (∑ j : Fin n, p j i) - (dualCharMultiplier n : ℤ) * p ⟨0, hn⟩ i) * ((m'' i).val : ℤ)
  have hexp :
      (dualCharMultiplier n : ℂ) * (cycleNumber n : ℂ) *
          ∑ i : Fin g,
            ((⟨(intTupleEquivLatticeL2 hn p).1,
                le_latticeL_right (intTupleEquivLatticeL2 hn p).2⟩ + diagCosetRep hn m').1
              ⟨0, hn⟩ i : ℂ) * ratCharVec (cycleNumber n) m'' i =
        ((∑ j : Fin n,
            AlgebraicGeometry.complexDot g (fun i ↦ (p j i : ℂ))
              (ratCharVec (cycleNumber n) m'')) +
          (dualCharMultiplier n : ℂ) * (cycleNumber n : ℂ) *
            AlgebraicGeometry.complexDot g (ratCharVec (cycleNumber n) m')
              (ratCharVec (cycleNumber n) m'')) + (k : ℂ) := by
    have hcoord : ∀ i : Fin g,
        ((⟨(intTupleEquivLatticeL2 hn p).1,
            le_latticeL_right (intTupleEquivLatticeL2 hn p).2⟩ + diagCosetRep hn m').1
          ⟨0, hn⟩ i : ℂ) =
          (2 / (n : ℂ)) * (∑ j : Fin n, (p j i : ℂ)) - (p ⟨0, hn⟩ i : ℂ) +
            ratCharVec (cycleNumber n) m' i := by
      intro i
      change ((reflectionAction ℚ n (fun j i' ↦ (p j i' : ℚ)) ⟨0, hn⟩ i +
        diagRatCharVec n m' ⟨0, hn⟩ i : ℚ) : ℂ) = _
      simp only [reflectionAction_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul, diagRatCharVec_apply, ratCharVec_apply]
      push_cast
      ring
    simp_rw [hcoord]
    simp only [AlgebraicGeometry.complexDot_apply]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have hk_cast : (k : ℂ) = ∑ i : Fin g,
        ((b : ℂ) * (∑ j : Fin n, (p j i : ℂ)) -
          (dualCharMultiplier n : ℂ) * (p ⟨0, hn⟩ i : ℂ)) * ((m'' i).val : ℂ) := by
      dsimp only [k]
      push_cast
      rfl
    rw [hk_cast, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul]
    set S : ℂ := ∑ j : Fin n, (p j i : ℂ)
    simp only [ratCharVec_apply]
    field_simp
    linear_combination S * ((m'' i).val : ℂ) * hb_mul
  rw [hexp, cexpTwoPiI_add_int]

/-- Igusa's summation lemma on the lattice tower `L_1, L_2 ≤ L` in canonical abstract character
form. -/
theorem igusa_lattice_lemma_abstract {n g : ℕ} [NeZero n]
    (Φ : (Fin n → Fin g → ℚ) → ℂ) (hΦ : Summable (fun x : latticeL n g ↦ Φ x.1)) :
    let hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    ((latticeL1 n g).relIndex (latticeL n g) : ℂ) * ∑' ξ : latticeL1 n g, Φ ξ.1 =
      ∑ χ : AddChar (latticeL n g ⧸ (latticeL1 n g).addSubgroupOf (latticeL n g)) ℂ,
        ∑ m' : Fin g → ZMod (cycleNumber n),
          ∑' η : latticeL2 n g,
            χ (QuotientAddGroup.mk (⟨η.1, le_latticeL_right η.2⟩ + diagCosetRep hn m')) *
              Φ (η.1 + (diagCosetRep hn m').1) := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  dsimp only
  let Q := latticeL n g ⧸ (latticeL1 n g).addSubgroupOf (latticeL n g)
  let f : latticeL n g → ℂ := fun x ↦ (∑ χ : AddChar Q ℂ, χ (QuotientAddGroup.mk x)) * Φ x.1
  have hcard : (Fintype.card Q : ℂ) = ((latticeL1 n g).relIndex (latticeL n g) : ℂ) := by
    rw [AddSubgroup.relIndex, AddSubgroup.index, Nat.card_eq_fintype_card]
  have hlhs : (∑' x : latticeL n g, f x) =
      ((latticeL1 n g).relIndex (latticeL n g) : ℂ) * ∑' ξ : latticeL1 n g, Φ ξ.1 := by
    let ι : latticeL1 n g → latticeL n g := fun ξ ↦ ⟨ξ.1, le_latticeL_left ξ.2⟩
    have hι : Function.Injective ι :=
      fun a b h ↦ Subtype.ext (congrArg (Subtype.val : latticeL n g → _) h)
    rw [← hι.tsum_eq]
    · have hval : ∀ ξ : latticeL1 n g,
          f (ι ξ) = ((latticeL1 n g).relIndex (latticeL n g) : ℂ) * Φ ξ.1 := by
        intro ξ
        have h0 : (QuotientAddGroup.mk (ι ξ) : Q) = 0 := by
          rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
          exact ξ.2
        simp [f, ι, h0, AddChar.sum_apply_eq_ite, hcard]
      simp_rw [hval]
      exact tsum_mul_left
    · intro x hx
      rw [Function.mem_support] at hx
      have h0 : (QuotientAddGroup.mk x : Q) = 0 := by
        by_contra hne
        exact hx (by simp [f, AddChar.sum_apply_eq_ite, hne])
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
      exact ⟨⟨x.1, h0⟩, rfl⟩
  rw [← hlhs]
  have hf_eq : ∀ x : latticeL n g,
      f x = ∑ χ : AddChar Q ℂ, χ (QuotientAddGroup.mk x) * Φ x.1 :=
    fun x ↦ Finset.sum_mul _ _ _
  simp_rw [hf_eq]
  have hsum_χ : ∀ χ : AddChar Q ℂ,
      Summable (fun x : latticeL n g ↦ χ (QuotientAddGroup.mk x) * Φ x.1) := by
    intro χ
    refine Summable.of_norm_bounded hΦ.norm fun x ↦ ?_
    rw [norm_mul, AddChar.norm_apply, one_mul]
  rw [Summable.tsum_finsetSum fun χ _ ↦ hsum_χ χ]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  let e : (Fin g → ZMod (cycleNumber n)) × latticeL2 n g ≃ latticeL n g :=
    (Equiv.prodComm (Fin g → ZMod (cycleNumber n)) (latticeL2 n g)).trans (latticeL2ProdEquiv hn)
  let gχ : latticeL n g → ℂ := fun x ↦ χ (QuotientAddGroup.mk x) * Φ x.1
  have hge : Summable (fun p ↦ gχ (e p)) := (Equiv.summable_iff e).mpr (hsum_χ χ)
  have hge_fiber : ∀ m' : Fin g → ZMod (cycleNumber n),
      Summable (fun η : latticeL2 n g ↦ gχ (e (m', η))) :=
    fun m' ↦ hge.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2)
  calc
    (∑' x : latticeL n g, gχ x)
      = ∑' p : (Fin g → ZMod (cycleNumber n)) × latticeL2 n g, gχ (e p) := (e.tsum_eq gχ).symm
    _ = ∑' m' : Fin g → ZMod (cycleNumber n), ∑' η : latticeL2 n g, gχ (e (m', η)) :=
          hge.tsum_prod' hge_fiber
    _ = ∑ m' : Fin g → ZMod (cycleNumber n), ∑' η : latticeL2 n g, gχ (e (m', η)) :=
          tsum_fintype _
    _ = _ := rfl

/-- Igusa's summation lemma on the lattice tower `L_1, L_2 ≤ L` in explicit
`ZMod (cycleNumber n)`-parametrized form. -/
theorem igusa_lattice_lemma {n g : ℕ} [NeZero n]
    (Φ : (Fin n → Fin g → ℚ) → ℂ) (hΦ : Summable (fun x : latticeL n g ↦ Φ x.1)) :
    let hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    ((cycleNumber n : ℂ) ^ g) * ∑' ξ : Fin n → Fin g → ℤ, Φ (fun j i ↦ (ξ j i : ℚ)) =
      ∑ m'' : Fin g → ZMod (cycleNumber n),
        ∑ m' : Fin g → ZMod (cycleNumber n),
          ∑' p : Fin n → Fin g → ℤ,
            dualCharOfZMod m''
              (QuotientAddGroup.mk
                (⟨(intTupleEquivLatticeL2 hn p).1,
                  le_latticeL_right (intTupleEquivLatticeL2 hn p).2⟩ + diagCosetRep hn m')) *
              Φ (reflectionAction ℚ n (fun j i ↦ (p j i : ℚ)) + diagRatCharVec n m') := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have habs := igusa_lattice_lemma_abstract Φ hΦ
  dsimp only at habs ⊢
  rw [relIndex_latticeL1_latticeL hn, Nat.cast_pow] at habs
  have hlhs : (∑' ξ : Fin n → Fin g → ℤ, Φ (fun j i ↦ (ξ j i : ℚ))) =
      ∑' ξ : latticeL1 n g, Φ ξ.1 :=
    (intTupleEquivLatticeL1 n g).toEquiv.tsum_eq (fun ξ : latticeL1 n g ↦ Φ ξ.1)
  rw [hlhs, habs, ← (dualCharEquiv n g).sum_comp]
  refine Finset.sum_congr rfl fun m'' _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
  rw [dualCharEquiv_apply]
  exact ((intTupleEquivLatticeL2 hn).toEquiv.tsum_eq fun η : latticeL2 n g ↦
    dualCharOfZMod m''
      (QuotientAddGroup.mk (⟨η.1, le_latticeL_right η.2⟩ + diagCosetRep hn m')) *
      Φ (η.1 + (diagCosetRep hn m').1)).symm

end DualCharactersAndIgusa

end Papers.arxiv_2412_06076
