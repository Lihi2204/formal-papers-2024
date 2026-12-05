module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Nikolay Poluyanenko,
   Emanuele Frontoni, Marco Arnesano, Oleksii Smirnov, "Evolutionary Approach to S-box
   Generation: Optimizing Nonlinear Substitutions in Symmetric Ciphers", arXiv:2407.03510,
   https://arxiv.org/abs/2407.03510. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.RingTheory.Ideal.Span

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Core S-Box Definitions, Cryptographic Criteria, Swap Mutation, and WHS Objective

Formalizes the foundational definitions of Oleksandr Kuznetsov, Nikolay Poluyanenko,
Emanuele Frontoni, Marco Arnesano, and Oleksii Smirnov, *"Evolutionary Approach to S-box
Generation: Optimizing Nonlinear Substitutions in Symmetric Ciphers"* (`arXiv:2407.03510`),
covering Sections 3.1, 4.2, and 4.3 (`paper.md`).

## Main definitions

- `Papers.arxiv_2407_03510.SBox`: an `n × m` substitution box
  `S : (Fin n → ZMod 2) → (Fin m → ZMod 2)` (`paper.md:68-72`).
- `Papers.arxiv_2407_03510.f2EquivBitString`: canonical coordinate equivalence between
  `Fin n → ZMod 2` and `Cslib.BitString n`.
- `Papers.arxiv_2407_03510.walshHadamard`, `Papers.arxiv_2407_03510.maxAbsWalsh`,
  `Papers.arxiv_2407_03510.nonlinearity`: Walsh-Hadamard transform and S-box nonlinearity
  (`paper.md:75-79`).
- `Papers.arxiv_2407_03510.diffCount`, `Papers.arxiv_2407_03510.differentialUniformity`:
  differential uniformity (`paper.md:80-83`).
- `Papers.arxiv_2407_03510.anfPoly`, `Papers.arxiv_2407_03510.boolAlgDegree`,
  `Papers.arxiv_2407_03510.algebraicDegree`: Algebraic Normal Form and algebraic degree
  built on `Cslib.BitString.multilinearExtension` (`paper.md:84-87`).
- `Papers.arxiv_2407_03510.IsBalanced`: S-box balancedness (`paper.md:88`).
- `Papers.arxiv_2407_03510.sboxBooleanIdeal`, `Papers.arxiv_2407_03510.sboxPolyIdeal`,
  `Papers.arxiv_2407_03510.sboxLiftedIdeal`, `Papers.arxiv_2407_03510.graphIndicator`,
  `Papers.arxiv_2407_03510.literalGraphIndicator`, `Papers.arxiv_2407_03510.annihilatorIdeal`,
  `Papers.arxiv_2407_03510.algebraicImmunity`: algebraic immunity and graph-indicator ideals
  built on `Cslib.BitString.boolIdeal` (`paper.md:89-121`).
- `Papers.arxiv_2407_03510.swapMutate`: bijectivity-preserving swap mutation (`paper.md:248-257`).
- `Papers.arxiv_2407_03510.whsObjective`, `Papers.arxiv_2407_03510.whsPaperObjective`:
  Clark et al. Walsh-Hadamard Spectrum objective function (`paper.md:258-271`).
-/

public section

namespace Papers.arxiv_2407_03510

open Finset MvPolynomial

/-- An `n × m` substitution box (vectorial Boolean function) `S : 𝔽₂ⁿ → 𝔽₂ᵐ`
(`paper.md:68-72`). -/
abbrev SBox (n m : ℕ) : Type := (Fin n → ZMod 2) → (Fin m → ZMod 2)

/-- Coordinatewise equivalence between a single bit in `ZMod 2` and `Bool`. -/
def zmod2EquivBool : ZMod 2 ≃ Bool where
  toFun a := a == 1
  invFun b := if b then 1 else 0
  left_inv a := by fin_cases a <;> rfl
  right_inv b := by cases b <;> rfl

/-- `zmod2EquivBool` maps `0` to `false`. -/
@[simp]
theorem zmod2EquivBool_zero : zmod2EquivBool 0 = false := by rfl

/-- `zmod2EquivBool` maps `1` to `true`. -/
@[simp]
theorem zmod2EquivBool_one : zmod2EquivBool 1 = true := by rfl

/-- `zmod2EquivBool.symm` maps `false` to `0`. -/
@[simp]
theorem zmod2EquivBool_symm_false : zmod2EquivBool.symm false = 0 := by rfl

/-- `zmod2EquivBool.symm` maps `true` to `1`. -/
@[simp]
theorem zmod2EquivBool_symm_true : zmod2EquivBool.symm true = 1 := by rfl

/-- `zmod2EquivBool` translates addition in `ZMod 2` to Boolean exclusive-or. -/
theorem zmod2EquivBool_add (a b : ZMod 2) :
    zmod2EquivBool (a + b) = xor (zmod2EquivBool a) (zmod2EquivBool b) := by
  fin_cases a <;> fin_cases b <;> decide

/-- `zmod2EquivBool` translates multiplication in `ZMod 2` to Boolean conjunction. -/
theorem zmod2EquivBool_mul (a b : ZMod 2) :
    zmod2EquivBool (a * b) = (zmod2EquivBool a && zmod2EquivBool b) := by
  fin_cases a <;> fin_cases b <;> decide

/-- `Cslib.BitString.bitVal (ZMod 2)` agrees with `zmod2EquivBool.symm`. -/
@[simp]
theorem bitVal_zmod2_eq_symm (b : Bool) :
    Cslib.BitString.bitVal (ZMod 2) b = zmod2EquivBool.symm b := by
  cases b <;> rfl

/-- The natural-number value of `a : ZMod 2` equals `(zmod2EquivBool a).toNat`. -/
theorem zmod2_val_eq_toNat (a : ZMod 2) : a.val = (zmod2EquivBool a).toNat := by
  fin_cases a <;> decide

/-- Canonical coordinate equivalence between `𝔽₂ⁿ` and `Cslib.BitString n`. -/
def f2EquivBitString (n : ℕ) : (Fin n → ZMod 2) ≃ Cslib.BitString n :=
  Equiv.piCongrRight fun _ ↦ zmod2EquivBool

/-- Pointwise evaluation of `f2EquivBitString`. -/
@[simp]
theorem f2EquivBitString_apply {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    f2EquivBitString n x i = zmod2EquivBool (x i) := by rfl

/-- Pointwise evaluation of `(f2EquivBitString n).symm`. -/
@[simp]
theorem f2EquivBitString_symm_apply {n : ℕ} (x : Cslib.BitString n) (i : Fin n) :
    (f2EquivBitString n).symm x i = zmod2EquivBool.symm (x i) := by rfl

/-- `Cslib.BitString.bitPoint` over `ZMod 2` is the inverse of `f2EquivBitString`. -/
theorem bitPoint_f2EquivBitString {n : ℕ} (x : Fin n → ZMod 2) :
    Cslib.BitString.bitPoint (R := ZMod 2) (f2EquivBitString n x) = x := by
  ext i
  change Cslib.BitString.bitVal (ZMod 2) (zmod2EquivBool (x i)) = x i
  simp

/-- `Cslib.BitString.bitPoint` over `ZMod 2` equals `(f2EquivBitString n).symm`. -/
@[simp]
theorem bitPoint_eq_f2EquivBitString_symm {n : ℕ} (x : Cslib.BitString n) :
    Cslib.BitString.bitPoint (R := ZMod 2) x = (f2EquivBitString n).symm x := by
  ext i
  change Cslib.BitString.bitVal (ZMod 2) (x i) = zmod2EquivBool.symm (x i)
  simp

/-- The support of a vector `a : Fin n → ZMod 2` as a finset of active bit positions. -/
def maskSupport {n : ℕ} (a : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ a i = 1

/-- Membership in `maskSupport a`. -/
@[simp]
theorem mem_maskSupport_iff {n : ℕ} {a : Fin n → ZMod 2} {i : Fin n} :
    i ∈ maskSupport a ↔ a i = 1 := by
  simp [maskSupport]

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `maskSupport a = ∅` if and only if `a = 0`. -/
theorem maskSupport_eq_empty_iff {n : ℕ} {a : Fin n → ZMod 2} :
    maskSupport a = ∅ ↔ a = 0 := by
  constructor
  · intro h
    ext i
    have hi : i ∉ maskSupport a := by simp [h]
    rw [mem_maskSupport_iff] at hi
    rcases zmod2_eq_zero_or_one (a i) with h0 | h1
    · exact h0
    · exact absurd h1 hi
  · rintro rfl
    ext i
    simp

/-- `maskSupport` is a bijection between `Fin n → ZMod 2` and `Finset (Fin n)`. -/
def maskSupportEquiv (n : ℕ) : (Fin n → ZMod 2) ≃ Finset (Fin n) where
  toFun := maskSupport
  invFun s i := if i ∈ s then 1 else 0
  left_inv a := by
    ext i
    simp only [mem_maskSupport_iff]
    rcases zmod2_eq_zero_or_one (a i) with h0 | h1
    · simp [h0]
    · simp [h1]
  right_inv s := by
    ext i
    simp

/-- `maskSupportEquiv` applies `maskSupport`. -/
@[simp]
theorem maskSupportEquiv_apply {n : ℕ} (a : Fin n → ZMod 2) :
    maskSupportEquiv n a = maskSupport a := by rfl

/-- Pointwise evaluation of `(maskSupportEquiv n).symm`. -/
@[simp]
theorem maskSupportEquiv_symm_apply {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    (maskSupportEquiv n).symm s i = if i ∈ s then 1 else 0 := by rfl

/-- The `b`-component Boolean function `x ↦ b ⬝ᵥ S x` of an S-box `S`. -/
def componentFunc {n m : ℕ} (S : SBox n m) (b : Fin m → ZMod 2) :
    (Fin n → ZMod 2) → ZMod 2 :=
  fun x ↦ b ⬝ᵥ S x

/-- Pointwise evaluation of `componentFunc`. -/
@[simp]
theorem componentFunc_apply {n m : ℕ} (S : SBox n m) (b : Fin m → ZMod 2)
    (x : Fin n → ZMod 2) :
    componentFunc S b x = b ⬝ᵥ S x := by rfl

/-- The Walsh-Hadamard transform coefficient
`WHT_S(b, a) = ∑_{x ∈ 𝔽₂ⁿ} (-1)^{b · S(x) ⊕ a · x}` (`paper.md:77, 265`). -/
def walshHadamard {n m : ℕ} (S : SBox n m) (b : Fin m → ZMod 2)
    (a : Fin n → ZMod 2) : ℤ :=
  ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (b ⬝ᵥ S x + a ⬝ᵥ x).val

/-- Formula for `walshHadamard` as an explicit finite sum. -/
theorem walshHadamard_eq_sum {n m : ℕ} (S : SBox n m) (b : Fin m → ZMod 2)
    (a : Fin n → ZMod 2) :
    walshHadamard S b a = ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (b ⬝ᵥ S x + a ⬝ᵥ x).val := by rfl

/-- Maximum absolute Walsh-Hadamard coefficient over all `a ∈ 𝔽₂ⁿ` and nonzero `b ∈ 𝔽₂ᵐ \ {0}`. -/
def maxAbsWalsh {n m : ℕ} (S : SBox n m) : ℕ :=
  ((Finset.univ.erase (0 : Fin m → ZMod 2)) ×ˢ (Finset.univ : Finset (Fin n → ZMod 2))).sup
    fun p ↦ (walshHadamard S p.1 p.2).natAbs

/-- Characterization of upper bounds on `maxAbsWalsh`. -/
theorem maxAbsWalsh_le_iff {n m : ℕ} (S : SBox n m) {M : ℕ} :
    maxAbsWalsh S ≤ M ↔
      ∀ b : Fin m → ZMod 2, b ≠ 0 → ∀ a : Fin n → ZMod 2,
        (walshHadamard S b a).natAbs ≤ M := by
  simp only [maxAbsWalsh, Finset.sup_le_iff, Finset.mem_product, Finset.mem_erase,
    Finset.mem_univ, and_true, Prod.forall]
  exact ⟨fun h b hb a ↦ h b a hb, fun h b a hb ↦ h b hb a⟩

/-- Every nonzero output mask `b` and input mask `a` satisfies
`|WHT_S(b, a)| ≤ maxAbsWalsh S`. -/
theorem walshHadamard_natAbs_le_maxAbsWalsh {n m : ℕ} (S : SBox n m)
    {b : Fin m → ZMod 2} (hb : b ≠ 0) (a : Fin n → ZMod 2) :
    (walshHadamard S b a).natAbs ≤ maxAbsWalsh S :=
  (maxAbsWalsh_le_iff S).mp le_rfl b hb a

/-- For `1 ≤ m`, `maxAbsWalsh S` is attained at some pair `(b, a)` with `b ≠ 0`. -/
theorem exists_walshHadamard_natAbs_eq_maxAbsWalsh {n m : ℕ} (hm : 1 ≤ m) (S : SBox n m) :
    ∃ b : Fin m → ZMod 2, b ≠ 0 ∧ ∃ a : Fin n → ZMod 2,
      (walshHadamard S b a).natAbs = maxAbsWalsh S := by
  have hne :
      ((Finset.univ.erase (0 : Fin m → ZMod 2)) ×ˢ
        (Finset.univ : Finset (Fin n → ZMod 2))).Nonempty := by
    refine ⟨(fun _ ↦ 1, 0), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
      Finset.mem_univ _⟩⟩
    intro h0
    have h1 := congrFun h0 ⟨0, hm⟩
    exact one_ne_zero h1
  obtain ⟨⟨b, a⟩, hba, hmax⟩ := Finset.exists_mem_eq_sup _ hne
    (fun p : (Fin m → ZMod 2) × (Fin n → ZMod 2) ↦ (walshHadamard S p.1 p.2).natAbs)
  exact ⟨b, (Finset.mem_erase.mp (Finset.mem_product.mp hba).1).1, a, hmax.symm⟩

/-- Nonlinearity of an S-box `S : 𝔽₂ⁿ → 𝔽₂ᵐ`:
`NL(S) = 2^{n - 1} - (1 / 2) * max_{a, b ≠ 0} |WHT_S(b, a)|` (`paper.md:75-79`). -/
noncomputable def nonlinearity {n m : ℕ} (S : SBox n m) : ℝ :=
  (2 : ℝ) ^ (n - 1) - (maxAbsWalsh S : ℝ) / 2

/-- Definitional formula for `nonlinearity`. -/
theorem nonlinearity_eq_sub {n m : ℕ} (S : SBox n m) :
    nonlinearity S = (2 : ℝ) ^ (n - 1) - (maxAbsWalsh S : ℝ) / 2 := by rfl

/-- Number of inputs `x ∈ 𝔽₂ⁿ` satisfying the differential equation `S(x) ⊕ S(x ⊕ a) = b`
(`paper.md:82`). -/
def diffCount {n m : ℕ} (S : SBox n m) (a : Fin n → ZMod 2) (b : Fin m → ZMod 2) : ℕ :=
  (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ S x + S (x + a) = b).card

/-- Explicit cardinality formula for `diffCount`. -/
theorem diffCount_eq_card {n m : ℕ} (S : SBox n m) (a : Fin n → ZMod 2)
    (b : Fin m → ZMod 2) :
    diffCount S a b = (Finset.univ.filter fun x : Fin n → ZMod 2 ↦ S x + S (x + a) = b).card := by
  rfl

/-- Differential uniformity `δ(S) = max_{a ≠ 0, b} |{x ∈ 𝔽₂ⁿ : S(x) ⊕ S(x ⊕ a) = b}|`
(`paper.md:80-83`). -/
def differentialUniformity {n m : ℕ} (S : SBox n m) : ℕ :=
  ((Finset.univ.erase (0 : Fin n → ZMod 2)) ×ˢ (Finset.univ : Finset (Fin m → ZMod 2))).sup
    fun p ↦ diffCount S p.1 p.2

/-- Upper-bound characterization of `differentialUniformity`. -/
theorem differentialUniformity_le_iff {n m : ℕ} (S : SBox n m) {d : ℕ} :
    differentialUniformity S ≤ d ↔
      ∀ a : Fin n → ZMod 2, a ≠ 0 → ∀ b : Fin m → ZMod 2, diffCount S a b ≤ d := by
  simp only [differentialUniformity, Finset.sup_le_iff, Finset.mem_product, Finset.mem_erase,
    Finset.mem_univ, and_true, Prod.forall]
  exact ⟨fun h a ha b ↦ h a b ha, fun h a b ha ↦ h a ha b⟩

/-- Every nonzero input difference `a` and output difference `b` satisfies
`diffCount S a b ≤ differentialUniformity S`. -/
theorem diffCount_le_differentialUniformity {n m : ℕ} (S : SBox n m)
    {a : Fin n → ZMod 2} (ha : a ≠ 0) (b : Fin m → ZMod 2) :
    diffCount S a b ≤ differentialUniformity S :=
  (differentialUniformity_le_iff S).mp le_rfl a ha b

/-- For `1 ≤ n`, `differentialUniformity S` is attained at some `(a, b)` with `a ≠ 0`. -/
theorem exists_diffCount_eq_differentialUniformity {n m : ℕ} (hn : 1 ≤ n) (S : SBox n m) :
    ∃ a : Fin n → ZMod 2, a ≠ 0 ∧ ∃ b : Fin m → ZMod 2,
      diffCount S a b = differentialUniformity S := by
  have hne :
      ((Finset.univ.erase (0 : Fin n → ZMod 2)) ×ˢ
        (Finset.univ : Finset (Fin m → ZMod 2))).Nonempty := by
    refine ⟨(fun _ ↦ 1, 0), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩,
      Finset.mem_univ _⟩⟩
    intro h0
    exact one_ne_zero (congrFun h0 ⟨0, hn⟩)
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := Finset.exists_mem_eq_sup _ hne
    (fun p : (Fin n → ZMod 2) × (Fin m → ZMod 2) ↦ diffCount S p.1 p.2)
  exact ⟨a, (Finset.mem_erase.mp (Finset.mem_product.mp hab).1).1, b, hmax.symm⟩

/-- Unique square-free Algebraic Normal Form (ANF) polynomial in `𝔽₂[x₁, ..., xₖ]` of a
Boolean function `f : 𝔽₂ᵏ → 𝔽₂`, defined via `Cslib.BitString.multilinearExtension`. -/
noncomputable def anfPoly {k : ℕ} (f : (Fin k → ZMod 2) → ZMod 2) :
    MvPolynomial (Fin k) (ZMod 2) :=
  Cslib.BitString.multilinearExtension (fun x : Cslib.BitString k ↦ f ((f2EquivBitString k).symm x))

/-- `anfPoly f` lies in the square-free submodule `MvPolynomial.restrictDegree (Fin k) (ZMod 2) 1`.
-/
theorem anfPoly_mem_restrictDegree {k : ℕ} (f : (Fin k → ZMod 2) → ZMod 2) :
    anfPoly f ∈ MvPolynomial.restrictDegree (Fin k) (ZMod 2) 1 :=
  Cslib.BitString.multilinearExtension_mem_restrictDegree _

/-- Evaluating `anfPoly f` at any `x ∈ 𝔽₂ᵏ` recovers `f x`. -/
@[simp]
theorem eval_anfPoly {k : ℕ} (f : (Fin k → ZMod 2) → ZMod 2) (x : Fin k → ZMod 2) :
    MvPolynomial.eval x (anfPoly f) = f x := by
  have hx := Cslib.BitString.eval_multilinearExtension
    (fun y : Cslib.BitString k ↦ f ((f2EquivBitString k).symm y)) (f2EquivBitString k x)
  have hpt : (fun i ↦ Cslib.BitString.bitVal (ZMod 2) (f2EquivBitString k x i)) = x := by
    simp
  calc
    MvPolynomial.eval x (anfPoly f)
        = MvPolynomial.eval (fun i ↦ Cslib.BitString.bitVal (ZMod 2) (f2EquivBitString k x i))
            (Cslib.BitString.multilinearExtension
              (fun y : Cslib.BitString k ↦ f ((f2EquivBitString k).symm y))) := by
            rw [anfPoly, hpt]
    _ = f ((f2EquivBitString k).symm (f2EquivBitString k x)) := hx
    _ = f x := by rw [Equiv.symm_apply_apply]

/-- Uniqueness of the square-free polynomial representation: any multilinear polynomial
evaluating to `f` equals `anfPoly f`. -/
theorem eq_anfPoly_of_mem_restrictDegree {k : ℕ} {p : MvPolynomial (Fin k) (ZMod 2)}
    (hp : p ∈ MvPolynomial.restrictDegree (Fin k) (ZMod 2) 1)
    {f : (Fin k → ZMod 2) → ZMod 2} (heval : ∀ x, MvPolynomial.eval x p = f x) :
    p = anfPoly f := by
  apply Cslib.BitString.eq_of_mem_restrictDegree_of_forall_eval_bitPoint hp
    (anfPoly_mem_restrictDegree f)
  intro y
  rw [bitPoint_eq_f2EquivBitString_symm, heval, eval_anfPoly]

/-- `anfPoly` is additive. -/
@[simp]
theorem anfPoly_add {k : ℕ} (f g : (Fin k → ZMod 2) → ZMod 2) :
    anfPoly (f + g) = anfPoly f + anfPoly g := by
  symm
  refine eq_anfPoly_of_mem_restrictDegree
    (Submodule.add_mem _ (anfPoly_mem_restrictDegree f) (anfPoly_mem_restrictDegree g)) ?_
  intro x
  simp

/-- `anfPoly` preserves zero. -/
@[simp]
theorem anfPoly_zero {k : ℕ} : anfPoly (0 : (Fin k → ZMod 2) → ZMod 2) = 0 := by
  symm
  refine eq_anfPoly_of_mem_restrictDegree (Submodule.zero_mem _) ?_
  intro x
  simp

/-- `anfPoly` is injective. -/
theorem anfPoly_injective {k : ℕ} : Function.Injective (anfPoly (k := k)) := by
  intro f g h
  ext x
  have hx := congrArg (MvPolynomial.eval x) h
  simpa using hx

/-- `anfPoly f = 0` if and only if `f = 0`. -/
@[simp]
theorem anfPoly_eq_zero_iff {k : ℕ} {f : (Fin k → ZMod 2) → ZMod 2} :
    anfPoly f = 0 ↔ f = 0 := by
  constructor
  · intro h
    exact anfPoly_injective (h.trans anfPoly_zero.symm)
  · rintro rfl
    exact anfPoly_zero

/-- Algebraic degree of a Boolean function `f : 𝔽₂ᵏ → 𝔽₂`, defined as the total degree of its
unique square-free ANF polynomial. -/
noncomputable def boolAlgDegree {k : ℕ} (f : (Fin k → ZMod 2) → ZMod 2) : ℕ :=
  (anfPoly f).totalDegree

/-- Algebraic degree equals `(anfPoly f).totalDegree`. -/
theorem boolAlgDegree_eq_totalDegree {k : ℕ} (f : (Fin k → ZMod 2) → ZMod 2) :
    boolAlgDegree f = (anfPoly f).totalDegree := by rfl

/-- Algebraic degree of the zero Boolean function is `0`. -/
@[simp]
theorem boolAlgDegree_zero {k : ℕ} :
    boolAlgDegree (0 : (Fin k → ZMod 2) → ZMod 2) = 0 := by
  simp [boolAlgDegree]

/-- Algebraic degree of a sum is at most the maximum of the algebraic degrees. -/
theorem boolAlgDegree_add_le {k : ℕ} (f g : (Fin k → ZMod 2) → ZMod 2) :
    boolAlgDegree (f + g) ≤ max (boolAlgDegree f) (boolAlgDegree g) := by
  simpa [boolAlgDegree] using MvPolynomial.totalDegree_add (anfPoly f) (anfPoly g)

/-- Algebraic degree of an `n × m` S-box:
`deg(S) = max_{v ∈ 𝔽₂ᵐ \ {0}} deg(v · S)` (`paper.md:84-87`). -/
noncomputable def algebraicDegree {n m : ℕ} (S : SBox n m) : ℕ :=
  (Finset.univ.erase (0 : Fin m → ZMod 2)).sup fun v ↦ boolAlgDegree (componentFunc S v)

/-- Upper-bound characterization of `algebraicDegree`. -/
theorem algebraicDegree_le_iff {n m : ℕ} (S : SBox n m) {d : ℕ} :
    algebraicDegree S ≤ d ↔
      ∀ v : Fin m → ZMod 2, v ≠ 0 → boolAlgDegree (componentFunc S v) ≤ d := by
  simp [algebraicDegree, Finset.sup_le_iff]

/-- Every nonzero component function has algebraic degree at most `algebraicDegree S`. -/
theorem boolAlgDegree_componentFunc_le {n m : ℕ} (S : SBox n m)
    {v : Fin m → ZMod 2} (hv : v ≠ 0) :
    boolAlgDegree (componentFunc S v) ≤ algebraicDegree S :=
  (algebraicDegree_le_iff S).mp le_rfl v hv

/-- Balancedness of an S-box `S : 𝔽₂ⁿ → 𝔽₂ᵐ`: every output value occurs with the same
preimage cardinality (`paper.md:88`). -/
def IsBalanced {n m : ℕ} (S : SBox n m) : Prop :=
  ∀ y₁ y₂ : Fin m → ZMod 2,
    (Finset.univ.filter fun x ↦ S x = y₁).card = (Finset.univ.filter fun x ↦ S x = y₂).card

/-- Characterization of `IsBalanced`. -/
theorem isBalanced_iff {n m : ℕ} {S : SBox n m} :
    IsBalanced S ↔
      ∀ y₁ y₂ : Fin m → ZMod 2,
        (Finset.univ.filter fun x ↦ S x = y₁).card =
          (Finset.univ.filter fun x ↦ S x = y₂).card := by
  rfl

/-- Equivalence splitting an `(n + m)`-bit vector into its `n`-bit input and `m`-bit output
blocks. -/
def splitInputOutput (n m : ℕ) :
    (Fin (n + m) → ZMod 2) ≃ (Fin n → ZMod 2) × (Fin m → ZMod 2) where
  toFun z := (fun i ↦ z (Fin.castAdd m i), fun j ↦ z (Fin.natAdd n j))
  invFun p := Fin.append p.1 p.2
  left_inv z := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

/-- First projection of `splitInputOutput`. -/
@[simp]
theorem splitInputOutput_fst {n m : ℕ} (z : Fin (n + m) → ZMod 2) (i : Fin n) :
    (splitInputOutput n m z).1 i = z (Fin.castAdd m i) := by rfl

/-- Second projection of `splitInputOutput`. -/
@[simp]
theorem splitInputOutput_snd {n m : ℕ} (z : Fin (n + m) → ZMod 2) (j : Fin m) :
    (splitInputOutput n m z).2 j = z (Fin.natAdd n j) := by rfl

/-- Evaluation of `(splitInputOutput n m).symm` on input indices. -/
@[simp]
theorem splitInputOutput_symm_castAdd {n m : ℕ} (x : Fin n → ZMod 2) (y : Fin m → ZMod 2)
    (i : Fin n) :
    (splitInputOutput n m).symm (x, y) (Fin.castAdd m i) = x i := by
  simp [splitInputOutput, Fin.append_left]

/-- Evaluation of `(splitInputOutput n m).symm` on output indices. -/
@[simp]
theorem splitInputOutput_symm_natAdd {n m : ℕ} (x : Fin n → ZMod 2) (y : Fin m → ZMod 2)
    (j : Fin m) :
    (splitInputOutput n m).symm (x, y) (Fin.natAdd n j) = y j := by
  simp [splitInputOutput, Fin.append_right]

/-- The `j`-th defining Boolean relation `y_j - f_j(x)` of an S-box `S` in the Boolean
function ring `(Fin (n + m) → ZMod 2) → ZMod 2`. -/
def sboxRelationFunc {n m : ℕ} (S : SBox n m) (j : Fin m) :
    (Fin (n + m) → ZMod 2) → ZMod 2 :=
  fun z ↦ (splitInputOutput n m z).2 j - S (splitInputOutput n m z).1 j

/-- Pointwise evaluation of `sboxRelationFunc`. -/
@[simp]
theorem sboxRelationFunc_apply {n m : ℕ} (S : SBox n m) (j : Fin m)
    (z : Fin (n + m) → ZMod 2) :
    sboxRelationFunc S j z = (splitInputOutput n m z).2 j - S (splitInputOutput n m z).1 j := by
  rfl

/-- The ideal `I(S)` generated by `{y_j - f_j(x) : j ∈ Fin m}` inside the Boolean function ring
`(Fin (n + m) → ZMod 2) → ZMod 2` (`paper.md:95-100`, reduced modulo field equations). -/
def sboxBooleanIdeal {n m : ℕ} (S : SBox n m) :
    Ideal ((Fin (n + m) → ZMod 2) → ZMod 2) :=
  Ideal.span (Set.range (sboxRelationFunc S))

/-- Span formula for `sboxBooleanIdeal`. -/
theorem sboxBooleanIdeal_eq_span {n m : ℕ} (S : SBox n m) :
    sboxBooleanIdeal S = Ideal.span (Set.range (sboxRelationFunc S)) := by rfl

/-- The graph indicator Boolean function `f_S : 𝔽₂^{n+m} → 𝔽₂` equal to `1` iff `S(x) = y`
(`paper.md:108-114`, matching coordinate indices `i = j`). -/
def graphIndicator {n m : ℕ} (S : SBox n m) : (Fin (n + m) → ZMod 2) → ZMod 2 :=
  fun z ↦ if S (splitInputOutput n m z).1 = (splitInputOutput n m z).2 then 1 else 0

/-- Pointwise evaluation of `graphIndicator`. -/
@[simp]
theorem graphIndicator_apply {n m : ℕ} (S : SBox n m) (z : Fin (n + m) → ZMod 2) :
    graphIndicator S z =
      if S (splitInputOutput n m z).1 = (splitInputOutput n m z).2 then 1 else 0 := by rfl

/-- The literal quantifier formula printed in `paper.md:111`, which checks
`∀ i j, S(x)_i = y_j` across all index pairs `(i, j)` rather than matching `i = j`.
Defined to formalize the counterexample in `AlgebraicImmunity.lean`. -/
def literalGraphIndicator {n m : ℕ} (S : SBox n m) : (Fin (n + m) → ZMod 2) → ZMod 2 :=
  fun z ↦ if ∀ (i j : Fin m), S (splitInputOutput n m z).1 i = (splitInputOutput n m z).2 j
    then 1 else 0

/-- Pointwise evaluation of `literalGraphIndicator`. -/
@[simp]
theorem literalGraphIndicator_apply {n m : ℕ} (S : SBox n m) (z : Fin (n + m) → ZMod 2) :
    literalGraphIndicator S z =
      if ∀ (i j : Fin m), S (splitInputOutput n m z).1 i = (splitInputOutput n m z).2 j
      then 1 else 0 := by rfl

/-- Annihilator ideal `Ann(f) = {g : g * f = 0}` of a Boolean function `f : 𝔽₂ᵏ → 𝔽₂`
(`paper.md:118`). -/
def annihilatorIdeal {k : ℕ} (f : (Fin k → ZMod 2) → ZMod 2) :
    Ideal ((Fin k → ZMod 2) → ZMod 2) where
  carrier := {g | g * f = 0}
  add_mem' {g₁ g₂} h₁ h₂ := by
    change (g₁ + g₂) * f = 0
    rw [add_mul, h₁, h₂, add_zero]
  zero_mem' := zero_mul f
  smul_mem' c {g} hg := by
    change (c * g) * f = 0
    rw [mul_assoc, hg, mul_zero]

/-- Membership characterization for `annihilatorIdeal`. -/
theorem mem_annihilatorIdeal_iff {k : ℕ} {f g : (Fin k → ZMod 2) → ZMod 2} :
    g ∈ annihilatorIdeal f ↔ g * f = 0 := by rfl

/-- Minimum algebraic degree among nonzero Boolean functions in an ideal `I`. -/
noncomputable def minIdealBoolDegree {k : ℕ} (I : Ideal ((Fin k → ZMod 2) → ZMod 2)) : ℕ :=
  sInf {d : ℕ | ∃ g ∈ I, g ≠ 0 ∧ boolAlgDegree g = d}

/-- Explicit `sInf` formula for `minIdealBoolDegree`. -/
theorem minIdealBoolDegree_eq_sInf {k : ℕ} (I : Ideal ((Fin k → ZMod 2) → ZMod 2)) :
    minIdealBoolDegree I = sInf {d : ℕ | ∃ g ∈ I, g ≠ 0 ∧ boolAlgDegree g = d} := by rfl

/-- Algebraic immunity `AI(S) = min {deg(P) : P ∈ I(S), P ≠ 0}` of an S-box `S`
(`paper.md:89-101`). -/
noncomputable def algebraicImmunity {n m : ℕ} (S : SBox n m) : ℕ :=
  minIdealBoolDegree (sboxBooleanIdeal S)

/-- Formula relating `algebraicImmunity` to `minIdealBoolDegree`. -/
theorem algebraicImmunity_eq_minIdealBoolDegree {n m : ℕ} (S : SBox n m) :
    algebraicImmunity S = minIdealBoolDegree (sboxBooleanIdeal S) := by rfl

/-- Minimum algebraic degree among nonzero annihilators of a Boolean function `f`
(`paper.md:118`). -/
noncomputable def minAnnihilatorDegree {k : ℕ} (f : (Fin k → ZMod 2) → ZMod 2) : ℕ :=
  minIdealBoolDegree (annihilatorIdeal f)

/-- Formula relating `minAnnihilatorDegree` to `minIdealBoolDegree`. -/
theorem minAnnihilatorDegree_eq_minIdealBoolDegree {k : ℕ} (f : (Fin k → ZMod 2) → ZMod 2) :
    minAnnihilatorDegree f = minIdealBoolDegree (annihilatorIdeal f) := by rfl

/-- Field-equation ideal `⟨X_i^2 - X_i : i ∈ Fin k⟩ ⊆ 𝔽₂[x₁, ..., xₖ]`, reusing
`Cslib.BitString.boolIdeal`. -/
noncomputable abbrev fieldIdeal (k : ℕ) : Ideal (MvPolynomial (Fin k) (ZMod 2)) :=
  Cslib.BitString.boolIdeal (Fin k) (ZMod 2)

/-- The `j`-th generator polynomial `y_j - f_j(x)` of an S-box in `𝔽₂[x₁, ..., xₙ, y₁, ..., yₘ]`. -/
noncomputable def sboxGenPoly {n m : ℕ} (S : SBox n m) (j : Fin m) :
    MvPolynomial (Fin (n + m)) (ZMod 2) :=
  MvPolynomial.X (Fin.natAdd n j) -
    MvPolynomial.rename (Fin.castAdd m) (anfPoly fun x ↦ S x j)

/-- Explicit formula for `sboxGenPoly`. -/
theorem sboxGenPoly_eq {n m : ℕ} (S : SBox n m) (j : Fin m) :
    sboxGenPoly S j =
      MvPolynomial.X (Fin.natAdd n j) -
        MvPolynomial.rename (Fin.castAdd m) (anfPoly fun x ↦ S x j) := by rfl

/-- Raw polynomial ideal `⟨y_1 - f_1(x), ..., y_m - f_m(x)⟩ ⊆ 𝔽₂[x, y]` without field equations
(`paper.md:95-100`). -/
noncomputable def sboxPolyIdeal {n m : ℕ} (S : SBox n m) :
    Ideal (MvPolynomial (Fin (n + m)) (ZMod 2)) :=
  Ideal.span (Set.range (sboxGenPoly S))

/-- Span formula for `sboxPolyIdeal`. -/
theorem sboxPolyIdeal_eq_span {n m : ℕ} (S : SBox n m) :
    sboxPolyIdeal S = Ideal.span (Set.range (sboxGenPoly S)) := by rfl

/-- Lifted polynomial ideal `⟨y_j - f_j(x), x_i^2 - x_i, y_j^2 - y_j⟩ ⊆ 𝔽₂[x, y]` whose
quotient modulo `fieldIdeal (n + m)` is `sboxBooleanIdeal S` (`paper.md:103`). -/
noncomputable def sboxLiftedIdeal {n m : ℕ} (S : SBox n m) :
    Ideal (MvPolynomial (Fin (n + m)) (ZMod 2)) :=
  sboxPolyIdeal S ⊔ fieldIdeal (n + m)

/-- Join formula for `sboxLiftedIdeal`. -/
theorem sboxLiftedIdeal_eq_sup {n m : ℕ} (S : SBox n m) :
    sboxLiftedIdeal S = sboxPolyIdeal S ⊔ fieldIdeal (n + m) := by rfl

/-- Swap mutation operator `S'[i] = S[j]`, `S'[j] = S[i]` leaving all other entries unchanged
(`paper.md:248-257`). -/
def swapMutate {n m : ℕ} (S : SBox n m) (i j : Fin n → ZMod 2) : SBox n m :=
  S ∘ Equiv.swap i j

/-- Composition formula for `swapMutate`. -/
theorem swapMutate_eq_comp {n m : ℕ} (S : SBox n m) (i j : Fin n → ZMod 2) :
    swapMutate S i j = S ∘ Equiv.swap i j := by rfl

/-- `swapMutate S i j` evaluates at `i` to `S j`. -/
@[simp]
theorem swapMutate_apply_left {n m : ℕ} (S : SBox n m) (i j : Fin n → ZMod 2) :
    swapMutate S i j i = S j := by
  simp [swapMutate]

/-- `swapMutate S i j` evaluates at `j` to `S i`. -/
@[simp]
theorem swapMutate_apply_right {n m : ℕ} (S : SBox n m) (i j : Fin n → ZMod 2) :
    swapMutate S i j j = S i := by
  simp [swapMutate]

/-- `swapMutate S i j` leaves entries outside `{i, j}` unchanged. -/
theorem swapMutate_apply_of_ne {n m : ℕ} (S : SBox n m) {i j x : Fin n → ZMod 2}
    (hxi : x ≠ i) (hxj : x ≠ j) :
    swapMutate S i j x = S x := by
  simp [swapMutate, Equiv.swap_apply_of_ne_of_ne hxi hxj]

/-- Clark et al. Walsh-Hadamard Spectrum (WHS) objective function
`WHS(S; X, R) = ∑_{b ≠ 0} ∑_a ||WHT_S(b, a)| - X|^R` (`paper.md:258-268`). -/
noncomputable def whsObjective {n m : ℕ} (S : SBox n m) (X R : ℝ) : ℝ :=
  ∑ b ∈ Finset.univ.erase (0 : Fin m → ZMod 2),
    ∑ a : Fin n → ZMod 2, |(|(walshHadamard S b a : ℝ)| - X)| ^ R

/-- Explicit double-sum formula for `whsObjective`. -/
theorem whsObjective_eq_sum {n m : ℕ} (S : SBox n m) (X R : ℝ) :
    whsObjective S X R =
      ∑ b ∈ Finset.univ.erase (0 : Fin m → ZMod 2),
        ∑ a : Fin n → ZMod 2, |(|(walshHadamard S b a : ℝ)| - X)| ^ R := by rfl

/-- The paper's empirically optimal WHS objective function for `8 × 8` S-boxes with
`X = 0` and `R = 12` (`paper.md:270`). -/
noncomputable def whsPaperObjective (S : SBox 8 8) : ℝ :=
  whsObjective S 0 12

/-- `whsPaperObjective S` equals `whsObjective S 0 12`. -/
theorem whsPaperObjective_eq (S : SBox 8 8) :
    whsPaperObjective S = whsObjective S 0 12 := by rfl

end Papers.arxiv_2407_03510

end
