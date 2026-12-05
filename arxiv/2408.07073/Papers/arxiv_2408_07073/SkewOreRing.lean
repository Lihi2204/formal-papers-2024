module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Higuera, Armando Reyes, "Uniform
   and couniform dimensions of inverse polynomial modules over skew Ore polynomials",
   arXiv:2408.07073v1, https://arxiv.org/abs/2408.07073v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Data.Nat.Choose.Basic
public import TauCeti.Algebra.OreExtension.Basic

import Mathlib.Algebra.GroupWithZero.Action.Opposite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Skew Ore Polynomial Rings $A = R(x; \sigma, \delta)$

This module formalizes the skew Ore polynomial ring $A = R(x; \sigma, \delta)$ and the word-sum
endomorphisms $f_j^i$ from Section 2 (`\label{Definitions}`, `\label{importantdefinition}`,
`\eqref{eq:our}`, `\label{relacion2}`) of Sebastián Higuera and Armando Reyes, *Uniform and
couniform dimensions of inverse polynomial modules over skew Ore polynomials*, `arXiv:2408.07073`
(`math.RA`).

Following the paper's standing convention, right $R$-modules are modeled via `Module Rᵐᵒᵖ M`
with right scalar action `rsmul m r := MulOpposite.op r • m`.

## Main declarations

- `Papers.«arxiv-2408.07073».rsmul`: right scalar multiplication `m · r = op r • m`.
- `Papers.«arxiv-2408.07073».IsLocallyNilpotent`, `Papers.«arxiv-2408.07073».nilIndex`: local
  nilpotency of an endomorphism ($\forall r \in R,\, \exists n \ge 1,\, \delta^{[n]}(r) = 0$).
- `Papers.«arxiv-2408.07073».invSigma`, `Papers.«arxiv-2408.07073».invDelta`: inverse twist
  $\sigma' = \sigma^{-1}$ and associated map $\delta'(r) = -\delta(\sigma^{-1}(r))$.
- `Papers.«arxiv-2408.07073».IsSkewOreCompatible`: compatibility condition ensuring associativity
  of $R(x; \sigma, \delta)$ and of the right $R(x; \sigma, \delta)$-module action on $M[x^{-1}]$.
- `Papers.«arxiv-2408.07073».wordSum`: endomorphisms $f_j^i$ summing all length-$j$ words in
  $\sigma'$ and $\delta'$ with $i$ factors of $\sigma'$ and $j - i$ factors of $\delta'$, with
  left/right recurrences, binomial specialization (`\label{relacion2}`), multiplicative expansion,
  and left-action telescoping.
- `Papers.«arxiv-2408.07073».SkewOrePoly`: the skew Ore polynomial ring $A = R(x; \sigma, \delta)$
  with $x r = \sigma(r) x + x \delta(r) x$ (`\label{importantdefinition}`).

## Source correspondence

- `\label{importantdefinition}`: `SkewOrePoly`, `SkewOrePoly.ringInstance`, `SkewOrePoly.X_mul_C`,
  `SkewOrePoly.X_mul_C_eq_sum` (`\eqref{eq:our}`).
- `\label{relacion2}`: `wordSum`, `wordSum_commute_eq_choose`.

## Formalization notes

- Definition `\label{importantdefinition}` requires `IsSkewOreCompatible σ δ`
  ($\delta'(rs) = \sigma'(r)\delta'(s) + \delta'(r)s$, equivalently
  $\delta(rs) = r\delta(s) + \delta(r)\sigma(s)$) for associativity of $R(x;\sigma,\delta)$.
-/

@[expose] public section

namespace Papers.arxiv_2408_07073

open MulOpposite

universe u v

/-! ### 1. Right scalar multiplication, local nilpotency, and `wordSum` -/

section SkewDerivationWordSum

variable {R : Type u} [Ring R]

/-- Right scalar multiplication `rsmul m r := op r • m` on a right `R`-module `M`. -/
abbrev rsmul {M : Type v} [AddCommMonoid M] [Module Rᵐᵒᵖ M] (m : M) (r : R) : M :=
  op r • m

lemma rsmul_def {M : Type v} [AddCommMonoid M] [Module Rᵐᵒᵖ M] (m : M) (r : R) :
    rsmul m r = op r • m := rfl

@[simp]
lemma rsmul_zero {M : Type v} [AddCommMonoid M] [Module Rᵐᵒᵖ M] (m : M) :
    rsmul m (0 : R) = 0 := by simp [rsmul]

lemma zero_rsmul {M : Type v} [AddCommMonoid M] [Module Rᵐᵒᵖ M] (r : R) :
    rsmul (0 : M) r = 0 := by simp [rsmul]

@[simp]
lemma rsmul_one {M : Type v} [AddCommMonoid M] [Module Rᵐᵒᵖ M] (m : M) :
    rsmul m (1 : R) = m := by simp [rsmul]

lemma rsmul_mul {M : Type v} [AddCommMonoid M] [Module Rᵐᵒᵖ M] (m : M) (r s : R) :
    rsmul m (r * s) = rsmul (rsmul m r) s := by simp [rsmul, op_mul, mul_smul]

lemma rsmul_add {M : Type v} [AddCommMonoid M] [Module Rᵐᵒᵖ M] (m : M) (r s : R) :
    rsmul m (r + s) = rsmul m r + rsmul m s := by simp [rsmul, op_add, add_smul]

lemma add_rsmul {M : Type v} [AddCommMonoid M] [Module Rᵐᵒᵖ M] (m₁ m₂ : M) (r : R) :
    rsmul (m₁ + m₂) r = rsmul m₁ r + rsmul m₂ r := by simp [rsmul, smul_add]

lemma sub_rsmul {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M] (m₁ m₂ : M) (r : R) :
    rsmul (m₁ - m₂) r = rsmul m₁ r - rsmul m₂ r := by simp [rsmul, smul_sub]

lemma rsmul_sub {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M] (m : M) (r s : R) :
    rsmul m (r - s) = rsmul m r - rsmul m s := by simp [rsmul, op_sub, sub_smul]

lemma rsmul_neg {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M] (m : M) (r : R) :
    rsmul m (-r) = -rsmul m r := by simp [rsmul, op_neg, neg_smul]

/-- An endomorphism `δ : R → R` is **locally nilpotent** if for every `r : R` there exists `n ≥ 1`
such that `δ^[n] r = 0`. -/
def IsLocallyNilpotent (δ : R → R) : Prop :=
  ∀ r : R, ∃ n : ℕ, 1 ≤ n ∧ δ^[n] r = 0

lemma isLocallyNilpotent_iff (δ : R → R) :
    IsLocallyNilpotent δ ↔ ∀ r : R, ∃ n : ℕ, 1 ≤ n ∧ δ^[n] r = 0 := Iff.rfl

/-- An additive map with `δ^[n] r = 0` vanishes at all `m ≥ n`. -/
lemma iterate_eq_zero_of_le {δ : R → R} (h0 : δ 0 = 0) {r : R} {n m : ℕ}
    (hn : δ^[n] r = 0) (hnm : n ≤ m) : δ^[m] r = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction k with
  | zero => simpa using hn
  | succ k ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, h0]

/-- Canonical nilpotency index `nilIndex hδ r ≥ 1` with `δ^[nilIndex hδ r] r = 0`. -/
noncomputable def nilIndex {δ : R → R} (hδ : IsLocallyNilpotent δ) (r : R) : ℕ := by
  classical exact Nat.find (hδ r)

lemma one_le_nilIndex {δ : R → R} (hδ : IsLocallyNilpotent δ) (r : R) :
    1 ≤ nilIndex hδ r := by
  classical
  simp [nilIndex]

lemma iterate_nilIndex_eq_zero {δ : R → R} (hδ : IsLocallyNilpotent δ) (r : R) :
    δ^[nilIndex hδ r] r = 0 := by
  classical
  simpa [nilIndex] using (Nat.find_spec (hδ r)).2

lemma iterate_eq_zero_of_nilIndex_le {δ : R → R} (hδ : IsLocallyNilpotent δ) (h0 : δ 0 = 0)
    (r : R) {m : ℕ} (hm : nilIndex hδ r ≤ m) : δ^[m] r = 0 :=
  iterate_eq_zero_of_le h0 (iterate_nilIndex_eq_zero hδ r) hm

lemma nilIndex_eq_one_of_apply_eq_zero {δ : R → R} (hδ : IsLocallyNilpotent δ)
    {r : R} (hr : δ r = 0) : nilIndex hδ r = 1 := by
  classical
  have hle : nilIndex hδ r ≤ 1 := by
    simpa [nilIndex] using Nat.find_min' (hδ r) ⟨le_rfl, by simpa using hr⟩
  exact le_antisymm hle (one_le_nilIndex hδ r)

lemma nilIndex_apply_le_of_ne_zero {δ : R → R} (hδ : IsLocallyNilpotent δ)
    {r : R} (hdr : δ r ≠ 0) : nilIndex hδ (δ r) + 1 ≤ nilIndex hδ r := by
  classical
  have h1 : 1 ≤ nilIndex hδ r := one_le_nilIndex hδ r
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h1
  have hmr : nilIndex hδ r = m + 1 := by omega
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    have hzero := iterate_nilIndex_eq_zero hδ r
    rw [hmr, hm_zero] at hzero
    exact hdr (by simpa using hzero)
  have hspec : 1 ≤ m ∧ δ^[m] (δ r) = 0 := by
    refine ⟨hm_pos, ?_⟩
    have hzero := iterate_nilIndex_eq_zero hδ r
    rw [hmr, Function.iterate_succ_apply] at hzero
    exact hzero
  have hfind : nilIndex hδ (δ r) ≤ m := by
    simpa [nilIndex] using Nat.find_min' (hδ (δ r)) hspec
  omega

/-- Given a ring automorphism `σ : R ≃+* R`, `invSigma σ` is the inverse automorphism `σ' = σ⁻¹`. -/
def invSigma (σ : R ≃+* R) : R ≃+* R := σ.symm

@[simp]
lemma invSigma_apply (σ : R ≃+* R) (r : R) : invSigma σ r = σ.symm r := rfl

/-- Given a ring automorphism `σ : R ≃+* R` and a `σ`-derivation `δ`, `invDelta σ δ` is the
additive map `δ'(r) = -δ(σ⁻¹(r))`. -/
def invDelta (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) : R →+ R where
  toFun r := -δ (σ.symm r)
  map_zero' := by rw [map_zero, map_zero, neg_zero]
  map_add' a b := by rw [map_add, map_add]; abel

@[simp]
lemma invDelta_apply (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) (r : R) :
    invDelta σ δ r = -δ (σ.symm r) := rfl

/-- Compatibility condition ensuring associativity of the skew Ore polynomial ring
$R(x; \sigma, \delta)$ and of the right $R(x; \sigma, \delta)$-module action on $M[x^{-1}]$:
$\delta'$ is a $\sigma'$-derivation, equivalently $\delta(rs) = r\delta(s) + \delta(r)\sigma(s)$. -/
structure IsSkewOreCompatible (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) : Prop where
  /-- `δ'` satisfies the `σ'`-Leibniz rule `δ'(rs) = σ'(r)δ'(s) + δ'(r)s`. -/
  delta_inv_leibniz :
    ∀ r s : R, invDelta σ δ (r * s) = σ.symm r * invDelta σ δ s + invDelta σ δ r * s

lemma isSkewOreCompatible_of_sigma_eq_refl
    (δ : TauCeti.SigmaDerivation (RingEquiv.refl R).toRingHom.toIntAlgHom) :
    IsSkewOreCompatible (RingEquiv.refl R) δ where
  delta_inv_leibniz r s := by
    change -(δ (r * s)) = r * -(δ s) + -(δ r) * s
    rw [δ.leibniz]
    change -(r * δ s + δ r * s) = r * -δ s + -δ r * s
    rw [neg_add, neg_mul_eq_mul_neg, neg_mul_eq_neg_mul]

lemma isSkewOreCompatible_of_delta_eq_zero (σ : R ≃+* R) :
    IsSkewOreCompatible σ (0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) where
  delta_inv_leibniz r s := by
    change -((0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) (σ.symm r * σ.symm s)) =
      σ.symm r * -((0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) (σ.symm s)) +
        -((0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) (σ.symm r)) * s
    have hz : ∀ x : R, (0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) x = 0 := fun _ ↦ rfl
    rw [hz, hz, hz]
    simp

lemma isSkewOreCompatible_of_inner_central (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) (c : R)
    (hc : ∀ r : R, c * r = r * c) (hδ : ∀ r : R, δ r = c * (σ r - r)) :
    IsSkewOreCompatible σ δ where
  delta_inv_leibniz r s := by
    simp only [invDelta_apply, hδ, map_mul, σ.apply_symm_apply]
    have h1 : -(c * (r * s - σ.symm r * σ.symm s)) =
        c * (σ.symm r * σ.symm s - r * s) := by noncomm_ring
    have h2 : σ.symm r * -(c * (s - σ.symm s)) + -(c * (r - σ.symm r)) * s =
        -(σ.symm r * c) * (s - σ.symm s) - c * (r - σ.symm r) * s := by noncomm_ring
    rw [h1, h2, ← hc (σ.symm r)]
    noncomm_ring

/-- Over a commutative ring, whenever `(σ r - r) * δ s = δ r * (σ s - s)`, `IsSkewOreCompatible`
holds. -/
lemma isSkewOreCompatible_of_comm_skew {K : Type u} [CommRing K] (σ : K ≃+* K)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hskew : ∀ r s : K, (σ r - r) * δ s = δ r * (σ s - s)) :
    IsSkewOreCompatible σ δ where
  delta_inv_leibniz r s := by
    simp only [invDelta_apply, map_mul, δ.leibniz]
    have h := hskew (σ.symm r) (σ.symm s)
    simp only [σ.apply_symm_apply] at h
    change -(σ (σ.symm r) * δ (σ.symm s) + δ (σ.symm r) * σ.symm s) =
      σ.symm r * -δ (σ.symm s) + -δ (σ.symm r) * s
    rw [σ.apply_symm_apply]
    linear_combination -h

/-- `IsSkewOreCompatible` implies the dual identity `δ(rs) = r * δ(s) + δ(r) * σ(s)`. -/
lemma IsSkewOreCompatible.delta_mul_alt {σ : R ≃+* R}
    {δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom}
    (hcompat : IsSkewOreCompatible σ δ) (r s : R) :
    δ (r * s) = r * δ s + δ r * σ s := by
  have h := hcompat.delta_inv_leibniz (σ r) (σ s)
  simp only [invDelta_apply, ← map_mul, σ.symm_apply_apply] at h
  have hneg : -(-δ (r * s)) = -(r * -δ s + -δ r * σ s) := congrArg Neg.neg h
  simpa [neg_add, add_comm] using hneg

/-- `wordSum σ δ j i` is the additive endomorphism $f_j^i : R \to_+ R$ defined as the sum of all
words of length $j$ built from $i$ factors of $\sigma'$ and $j - i$ factors of $\delta'$. -/
def wordSum (σ : R ≃+* R) (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) :
    ℕ → ℕ → (R →+ R)
  | 0, 0 => AddMonoidHom.id R
  | 0, _ + 1 => 0
  | j + 1, 0 => (invDelta σ δ).comp (wordSum σ δ j 0)
  | j + 1, i + 1 =>
    (σ.symm.toAddMonoidHom).comp (wordSum σ δ j i) +
      (invDelta σ δ).comp (wordSum σ δ j (i + 1))

@[simp]
lemma wordSum_zero_zero (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) :
    wordSum σ δ 0 0 = AddMonoidHom.id R := rfl

@[simp]
lemma wordSum_zero_succ (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) (i : ℕ) :
    wordSum σ δ 0 (i + 1) = 0 := rfl

lemma wordSum_succ_zero (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) (j : ℕ) :
    wordSum σ δ (j + 1) 0 = (invDelta σ δ).comp (wordSum σ δ j 0) := rfl

lemma wordSum_succ_succ (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) (j i : ℕ) :
    wordSum σ δ (j + 1) (i + 1) =
      (σ.symm.toAddMonoidHom).comp (wordSum σ δ j i) +
        (invDelta σ δ).comp (wordSum σ δ j (i + 1)) := rfl

lemma wordSum_eq_zero_of_lt (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) {j i : ℕ} (h : j < i) :
    wordSum σ δ j i = 0 := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => omega
    | succ i => rfl
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [wordSum_succ_succ, ih (by omega), ih (by omega)]
      simp

lemma wordSum_diag (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) (j : ℕ) (r : R) :
    wordSum σ δ j j r = (σ.symm^[j]) r := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
    rw [wordSum_succ_succ, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply, wordSum_eq_zero_of_lt σ δ (Nat.lt_succ_self j),
      AddMonoidHom.zero_apply, map_zero, add_zero, ih]
    change σ.symm ((⇑σ.symm)^[j] r) = (⇑σ.symm)^[j + 1] r
    exact (Function.iterate_succ_apply' (⇑σ.symm) j r).symm

lemma wordSum_zero_col (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) (j : ℕ) (r : R) :
    wordSum σ δ j 0 r = ((invDelta σ δ)^[j]) r := by
  induction j generalizing r with
  | zero => simp
  | succ j ih =>
    rw [wordSum_succ_zero, AddMonoidHom.comp_apply, ih, Function.iterate_succ_apply']

private lemma sigmaDerivation_map_one {σ : R ≃+* R}
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) :
    δ 1 = 0 := by
  have h := δ.leibniz 1 1
  simp only [mul_one, RingEquiv.toRingHom_eq_coe, map_one, one_mul, left_eq_add] at h
  exact h

@[simp]
lemma wordSum_one (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) (j i : ℕ) :
    wordSum σ δ j i 1 = if i = j then 1 else 0 := by
  have hd0 : invDelta σ δ 0 = 0 := by
    rw [invDelta_apply, map_zero, map_zero, neg_zero]
  have hd1 : invDelta σ δ 1 = 0 := by
    rw [invDelta_apply, map_one, sigmaDerivation_map_one δ, neg_zero]
  induction j generalizing i with
  | zero => cases i <;> simp
  | succ j ih =>
    cases i with
    | zero =>
      rw [wordSum_succ_zero, AddMonoidHom.comp_apply, ih 0]
      by_cases h0 : 0 = j
      · subst h0; simp [hd1]
      · simp [h0, hd0]
    | succ i =>
      rw [wordSum_succ_succ, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
        AddMonoidHom.comp_apply, ih i, ih (i + 1)]
      by_cases hij : i = j
      · subst hij
        simp [hd0]
      · by_cases hij1 : i + 1 = j
        · subst hij1
          simp [hd1]
        · have hne1 : i + 1 ≠ j + 1 := by omega
          simp [hij, hij1, hd0]

/-- Right-factor recurrence for `wordSum`: `f_{j+1}^{i+1}(r) = f_j^i(σ'(r)) + f_j^{i+1}(δ'(r))`. -/
lemma wordSum_succ_succ_right (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) (j i : ℕ) (r : R) :
    wordSum σ δ (j + 1) (i + 1) r =
      wordSum σ δ j i (σ.symm r) + wordSum σ δ j (i + 1) (invDelta σ δ r) := by
  induction j generalizing i r with
  | zero =>
    cases i with
    | zero => simp [wordSum_succ_succ]
    | succ i => simp [wordSum_succ_succ]
  | succ j ih =>
    cases i with
    | zero =>
      rw [wordSum_succ_succ, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
        AddMonoidHom.comp_apply, wordSum_succ_zero, AddMonoidHom.comp_apply, ih 0 r]
      simp only [AddMonoidHom.comp_apply, map_add, wordSum_succ_succ, AddMonoidHom.add_apply]
      have hcomm0 : (invDelta σ δ) ((wordSum σ δ j 0) r) = (wordSum σ δ j 0) (invDelta σ δ r) := by
        simp only [wordSum_zero_col]
        rw [← Function.iterate_succ_apply' (⇑(invDelta σ δ)) j r,
          Function.iterate_succ_apply (⇑(invDelta σ δ)) j r]
      rw [hcomm0]
      abel
    | succ i =>
      rw [wordSum_succ_succ, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
        AddMonoidHom.comp_apply, ih i r, ih (i + 1) r]
      simp only [map_add, wordSum_succ_succ, AddMonoidHom.add_apply, AddMonoidHom.comp_apply]
      abel

/-- Binomial formula (`\label{relacion2}`, Remark 2.2): when `δ` and `σ` commute,
`f_j^i(r) = Nat.choose j i • (σ'^[i] (δ'^[j - i] r))` for `i ≤ j`. -/
theorem wordSum_commute_eq_choose (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hcomm : ∀ r : R, δ (σ r) = σ (δ r)) {j i : ℕ} (hij : i ≤ j) (r : R) :
    wordSum σ δ j i r = Nat.choose j i • ((σ.symm^[i]) (((invDelta σ δ)^[j - i]) r)) := by
  have hcomm' : ∀ x : R, σ.symm (invDelta σ δ x) = invDelta σ δ (σ.symm x) := by
    intro x
    have h1 : σ (δ (σ.symm (σ.symm x))) = δ (σ (σ.symm (σ.symm x))) :=
      (hcomm (σ.symm (σ.symm x))).symm
    rw [σ.apply_symm_apply] at h1
    have h2 : σ.symm (δ (σ.symm x)) = δ (σ.symm (σ.symm x)) := by
      apply σ.injective
      rw [σ.apply_symm_apply, h1]
    simp only [invDelta_apply, map_neg, h2]
  have hcomm_iter : ∀ a b : ℕ, ∀ x : R,
      (σ.symm^[a]) (((invDelta σ δ)^[b]) x) = ((invDelta σ δ)^[b]) ((σ.symm^[a]) x) := by
    intro a b
    clear hcomm
    induction a with
    | zero => intro x; rfl
    | succ a iha =>
      intro x
      rw [Function.iterate_succ_apply', iha, Function.iterate_succ_apply']
      clear iha
      induction b generalizing x with
      | zero => rfl
      | succ b ihb =>
        rw [Function.iterate_succ_apply' (⇑(invDelta σ δ)) b ((⇑σ.symm)^[a] x),
          hcomm' ((⇑(invDelta σ δ))^[b] ((⇑σ.symm)^[a] x)), ihb x,
          ← Function.iterate_succ_apply' (⇑(invDelta σ δ)) b (σ.symm ((⇑σ.symm)^[a] x))]
  induction j generalizing i r with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    simp
  | succ j ih =>
    cases i with
    | zero => simp [wordSum_zero_col]
    | succ i =>
      by_cases hij' : i + 1 ≤ j
      · rw [wordSum_succ_succ, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
          AddMonoidHom.comp_apply, ih (Nat.le_of_succ_le_succ hij) r, ih hij' r]
        have hsub1 : j - i = (j - (i + 1)) + 1 := by omega
        have hsub2 : j + 1 - (i + 1) = j - i := by omega
        change σ.symm (j.choose i • (⇑σ.symm)^[i] ((⇑(invDelta σ δ))^[j - i] r)) +
          (invDelta σ δ)
            (j.choose (i + 1) • (⇑σ.symm)^[i + 1] ((⇑(invDelta σ δ))^[j - (i + 1)] r)) =
          (j + 1).choose (i + 1) • (⇑σ.symm)^[i + 1] ((⇑(invDelta σ δ))^[j + 1 - (i + 1)] r)
        rw [hsub2, Nat.choose_succ_succ, add_nsmul, map_nsmul, map_nsmul,
          ← Function.iterate_succ_apply' (f := ⇑σ.symm) i, hsub1,
          Function.iterate_succ_apply' (f := ⇑(invDelta σ δ)) (j - (i + 1)),
          hcomm_iter (i + 1) (j - (i + 1)),
          ← Function.iterate_succ_apply' (f := ⇑(invDelta σ δ)) (j - (i + 1))
            ((⇑σ.symm)^[i + 1] r),
          ← hcomm_iter (i + 1) (j - (i + 1) + 1) r,
          Function.iterate_succ_apply' (f := ⇑(invDelta σ δ)) (j - (i + 1)) r,
          Nat.succ_eq_add_one]
      · have heq : i = j := by omega
        subst heq
        simp [wordSum_diag]

/-- Multiplicative expansion of `wordSum` under `IsSkewOreCompatible`. -/
theorem wordSum_mul (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hcompat : IsSkewOreCompatible σ δ) (k i : ℕ) (r s : R) :
    wordSum σ δ k i (r * s) =
      ∑ u ∈ Finset.range (k + 1), wordSum σ δ k u r * wordSum σ δ u i s := by
  induction k generalizing i r s with
  | zero => cases i <;> simp
  | succ k ih =>
    cases i with
    | zero =>
      rw [wordSum_succ_zero, AddMonoidHom.comp_apply, ih 0 r s, map_sum]
      simp only [hcompat.delta_inv_leibniz]
      have hsum :
          ∑ x ∈ Finset.range (k + 1),
              (σ.symm (wordSum σ δ k x r) * invDelta σ δ (wordSum σ δ x 0 s) +
                invDelta σ δ (wordSum σ δ k x r) * wordSum σ δ x 0 s) =
            ∑ x ∈ Finset.range (k + 1),
              (σ.symm (wordSum σ δ k x r) * wordSum σ δ (x + 1) 0 s +
                invDelta σ δ (wordSum σ δ k x r) * wordSum σ δ x 0 s) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [wordSum_succ_zero, AddMonoidHom.comp_apply]
      rw [hsum, Finset.sum_add_distrib,
        Finset.sum_range_succ'
          (fun x ↦ invDelta σ δ (wordSum σ δ k x r) * wordSum σ δ x 0 s),
        Finset.sum_range_succ
          (fun x ↦ σ.symm (wordSum σ δ k x r) * wordSum σ δ (x + 1) 0 s),
        Finset.sum_range_succ'
          (fun u ↦ wordSum σ δ (k + 1) u r * wordSum σ δ u 0 s),
        Finset.sum_range_succ
          (fun x ↦ wordSum σ δ (k + 1) (x + 1) r * wordSum σ δ (x + 1) 0 s)]
      have hbot : invDelta σ δ (wordSum σ δ k 0 r) * wordSum σ δ 0 0 s =
          wordSum σ δ (k + 1) 0 r * wordSum σ δ 0 0 s := by
        rw [wordSum_succ_zero, AddMonoidHom.comp_apply]
      have htop : σ.symm (wordSum σ δ k k r) * wordSum σ δ (k + 1) 0 s =
          wordSum σ δ (k + 1) (k + 1) r * wordSum σ δ (k + 1) 0 s := by
        congr 1
        rw [wordSum_succ_succ, AddMonoidHom.add_apply,
          AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
          wordSum_eq_zero_of_lt σ δ (Nat.lt_succ_self k), AddMonoidHom.zero_apply,
          map_zero, add_zero]
        rfl
      rw [hbot, htop]
      have hmid :
          ∑ x ∈ Finset.range k, σ.symm (wordSum σ δ k x r) * wordSum σ δ (x + 1) 0 s +
              ∑ x ∈ Finset.range k,
                invDelta σ δ (wordSum σ δ k (x + 1) r) * wordSum σ δ (x + 1) 0 s =
            ∑ x ∈ Finset.range k, wordSum σ δ (k + 1) (x + 1) r * wordSum σ δ (x + 1) 0 s := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← add_mul]
        rfl
      rw [← hmid]
      abel
    | succ i =>
      rw [wordSum_succ_succ, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
        AddMonoidHom.comp_apply, ih i r s, ih (i + 1) r s, map_sum, map_sum,
        ← Finset.sum_add_distrib]
      simp only [hcompat.delta_inv_leibniz]
      have hsum :
          ∑ x ∈ Finset.range (k + 1),
              (σ.symm.toAddMonoidHom (wordSum σ δ k x r * wordSum σ δ x i s) +
                (σ.symm (wordSum σ δ k x r) * invDelta σ δ (wordSum σ δ x (i + 1) s) +
                  invDelta σ δ (wordSum σ δ k x r) * wordSum σ δ x (i + 1) s)) =
            ∑ x ∈ Finset.range (k + 1),
              (σ.symm (wordSum σ δ k x r) * wordSum σ δ (x + 1) (i + 1) s +
                invDelta σ δ (wordSum σ δ k x r) * wordSum σ δ x (i + 1) s) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        change σ.symm (wordSum σ δ k x r * wordSum σ δ x i s) + _ = _
        rw [map_mul σ.symm, wordSum_succ_succ, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
          AddMonoidHom.comp_apply]
        change σ.symm (wordSum σ δ k x r) * σ.symm (wordSum σ δ x i s) +
            (σ.symm (wordSum σ δ k x r) * invDelta σ δ (wordSum σ δ x (i + 1) s) +
              invDelta σ δ (wordSum σ δ k x r) * wordSum σ δ x (i + 1) s) =
          σ.symm (wordSum σ δ k x r) *
              (σ.symm (wordSum σ δ x i s) + invDelta σ δ (wordSum σ δ x (i + 1) s)) +
            invDelta σ δ (wordSum σ δ k x r) * wordSum σ δ x (i + 1) s
        rw [mul_add]
        abel
      rw [hsum, Finset.sum_add_distrib,
        Finset.sum_range_succ'
          (fun x ↦ invDelta σ δ (wordSum σ δ k x r) * wordSum σ δ x (i + 1) s),
        Finset.sum_range_succ
          (fun x ↦ σ.symm (wordSum σ δ k x r) * wordSum σ δ (x + 1) (i + 1) s),
        Finset.sum_range_succ'
          (fun u ↦ wordSum σ δ (k + 1) u r * wordSum σ δ u (i + 1) s),
        Finset.sum_range_succ
          (fun x ↦ wordSum σ δ (k + 1) (x + 1) r * wordSum σ δ (x + 1) (i + 1) s)]
      have hbot : invDelta σ δ (wordSum σ δ k 0 r) * wordSum σ δ 0 (i + 1) s =
          wordSum σ δ (k + 1) 0 r * wordSum σ δ 0 (i + 1) s := by simp
      have htop : σ.symm (wordSum σ δ k k r) * wordSum σ δ (k + 1) (i + 1) s =
          wordSum σ δ (k + 1) (k + 1) r * wordSum σ δ (k + 1) (i + 1) s := by
        congr 1
        rw [wordSum_succ_succ, AddMonoidHom.add_apply,
          AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
          wordSum_eq_zero_of_lt σ δ (Nat.lt_succ_self k), AddMonoidHom.zero_apply,
          map_zero, add_zero]
        rfl
      rw [hbot, htop]
      have hmid :
          ∑ x ∈ Finset.range k, σ.symm (wordSum σ δ k x r) * wordSum σ δ (x + 1) (i + 1) s +
              ∑ x ∈ Finset.range k,
                invDelta σ δ (wordSum σ δ k (x + 1) r) * wordSum σ δ (x + 1) (i + 1) s =
            ∑ x ∈ Finset.range k,
              wordSum σ δ (k + 1) (x + 1) r * wordSum σ δ (x + 1) (i + 1) s := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← add_mul]
        rfl
      rw [← hmid]
      abel

/-- Left-action telescoping identity for `wordSum` with `σ ∘ δ^[n]`. -/
theorem sum_wordSum_sigma_delta_iterate (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    {i v : ℕ} (hvi : v < i) (r : R) :
    ∑ n ∈ Finset.range (i - v),
      wordSum σ δ i (v + n + 1) (σ ((δ^[n]) r)) = wordSum σ δ (i - 1) v r := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hvi)
  have hi_eq : i = v + 1 + d := by omega
  subst hi_eq
  have hsub : v + 1 + d - v = d + 1 := by omega
  have hsub1 : v + 1 + d - 1 = v + d := by omega
  rw [hsub, hsub1]
  clear hvi hd hsub hsub1
  induction d generalizing v r with
  | zero =>
    rw [Finset.sum_range_one]
    simp [wordSum_succ_succ_right, σ.symm_apply_apply, invDelta_apply,
      wordSum_eq_zero_of_lt σ δ (Nat.lt_succ_self v)]
  | succ d ih =>
    rw [Finset.sum_range_succ', Nat.add_zero, Function.iterate_zero_apply]
    have hstep : wordSum σ δ (v + 1 + (d + 1)) (v + 1) (σ r) =
        wordSum σ δ (v + (d + 1)) v r - wordSum σ δ (v + (d + 1)) (v + 1) (δ r) := by
      have h1 := wordSum_succ_succ_right σ δ (v + (d + 1)) v (σ r)
      have hv_eq : v + (d + 1) + 1 = v + 1 + (d + 1) := by omega
      rw [hv_eq, σ.symm_apply_apply] at h1
      have h2 : invDelta σ δ (σ r) = -δ r := by simp [invDelta_apply]
      rw [h2, map_neg, ← sub_eq_add_neg] at h1
      exact h1
    rw [hstep]
    have ih' := ih (v := v + 1) (r := δ r)
    have ha : v + 1 + 1 + d = v + 1 + (d + 1) := by omega
    have hb : v + 1 + d = v + (d + 1) := by omega
    rw [ha, hb] at ih'
    have hsum_eq :
        ∑ k ∈ Finset.range (d + 1),
          wordSum σ δ (v + 1 + (d + 1)) (v + (k + 1) + 1) (σ ((δ^[k + 1]) r)) =
        wordSum σ δ (v + (d + 1)) (v + 1) (δ r) := by
      rw [← ih']
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hc : v + (k + 1) + 1 = v + 1 + k + 1 := by omega
      rw [hc, Function.iterate_succ_apply ⇑δ k r]
    rw [hsum_eq, add_sub_cancel]

end SkewDerivationWordSum

/-! ### 2. The skew Ore polynomial ring $A = R(x; \sigma, \delta)$ (`\label{importantdefinition}`)
-/

section SkewOrePoly

/-- The skew Ore polynomial ring $A = R(x; \sigma, \delta)$ (`\label{importantdefinition}`), whose
elements are uniquely represented as finite left-coefficient sums $\sum_{i \ge 0} r_i x^i$
(`Finsupp ℕ R`) subject to the commutation rule $x r = \sigma(r) x + x \delta(r) x$. -/
structure SkewOrePoly (R : Type u) [Ring R] (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) where
  /-- Left coefficient sequence `toFinsupp i = r_i` of `∑ i, r_i x^i`. -/
  toFinsupp : ℕ →₀ R

namespace SkewOrePoly

variable {R : Type u} [Ring R] {σ : R ≃+* R} {δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom}

@[ext]
theorem ext {p q : SkewOrePoly R σ δ} (h : ∀ i, p.toFinsupp i = q.toFinsupp i) : p = q := by
  cases p; cases q; congr; exact Finsupp.ext h

/-- The `i`-th left coefficient `r_i` of `p = ∑ i, r_i x^i`. -/
def coeff (p : SkewOrePoly R σ δ) (i : ℕ) : R := p.toFinsupp i

@[simp]
lemma coeff_mk (f : ℕ →₀ R) (i : ℕ) : (mk f : SkewOrePoly R σ δ).coeff i = f i := rfl

instance : Zero (SkewOrePoly R σ δ) := ⟨⟨0⟩⟩
noncomputable instance : Add (SkewOrePoly R σ δ) := ⟨fun p q ↦ ⟨p.toFinsupp + q.toFinsupp⟩⟩
noncomputable instance : Neg (SkewOrePoly R σ δ) := ⟨fun p ↦ ⟨-p.toFinsupp⟩⟩
noncomputable instance : Sub (SkewOrePoly R σ δ) := ⟨fun p q ↦ ⟨p.toFinsupp - q.toFinsupp⟩⟩

noncomputable instance : AddCommGroup (SkewOrePoly R σ δ) where
  add_assoc a b c := by ext i; exact add_assoc _ _ _
  zero_add a := by ext i; exact zero_add _
  add_zero a := by ext i; exact add_zero _
  nsmul n a := ⟨Finsupp.mapRange (n • ·) (nsmul_zero _) a.toFinsupp⟩
  nsmul_zero a := by ext i; change 0 • a.toFinsupp i = (0 : ℕ →₀ R) i; simp
  nsmul_succ n a := by
    ext i
    change (n + 1) • a.toFinsupp i = n • a.toFinsupp i + a.toFinsupp i
    simp [add_smul]
  zsmul z a := ⟨Finsupp.mapRange (z • ·) (zsmul_zero _) a.toFinsupp⟩
  zsmul_zero' a := by ext i; change (0 : ℤ) • a.toFinsupp i = (0 : ℕ →₀ R) i; simp
  zsmul_succ' n a := by
    ext i
    change (Int.ofNat n.succ) • a.toFinsupp i = ((n : ℤ) • a.toFinsupp i) + a.toFinsupp i
    simp [Nat.cast_succ, add_smul]
  zsmul_neg' n a := by
    ext i
    change (Int.negSucc n • a.toFinsupp i) = -(((n + 1 : ℕ) : ℤ) • a.toFinsupp i)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel a := by ext i; exact neg_add_cancel _
  add_comm a b := by ext i; exact add_comm _ _
  sub_eq_add_neg a b := by ext i; exact sub_eq_add_neg _ _

@[simp] lemma coeff_zero (i : ℕ) : (0 : SkewOrePoly R σ δ).coeff i = 0 := rfl
@[simp] lemma coeff_add (p q : SkewOrePoly R σ δ) (i : ℕ) :
    (p + q).coeff i = p.coeff i + q.coeff i := rfl
@[simp] lemma coeff_neg (p : SkewOrePoly R σ δ) (i : ℕ) : (-p).coeff i = -p.coeff i := rfl
@[simp] lemma coeff_sub (p q : SkewOrePoly R σ δ) (i : ℕ) :
    (p - q).coeff i = p.coeff i - q.coeff i := rfl

/-- Monomial `monomial i r = r x^i`. -/
noncomputable def monomial (i : ℕ) (r : R) : SkewOrePoly R σ δ :=
  ⟨Finsupp.single i r⟩

lemma monomial_def (i : ℕ) (r : R) :
    (monomial i r : SkewOrePoly R σ δ) = ⟨Finsupp.single i r⟩ := rfl

@[simp]
lemma coeff_monomial (i : ℕ) (r : R) (j : ℕ) [DecidableEq ℕ] :
    (monomial i r : SkewOrePoly R σ δ).coeff j = if i = j then r else 0 := by
  simp [monomial, coeff, Finsupp.single_apply]

lemma coeff_monomial_self (i : ℕ) (r : R) :
    (monomial i r : SkewOrePoly R σ δ).coeff i = r := by
  simp [monomial, coeff]

lemma coeff_monomial_of_ne (i : ℕ) (r : R) {j : ℕ} (hij : i ≠ j) :
    (monomial i r : SkewOrePoly R σ δ).coeff j = 0 := by
  simp [monomial, coeff, hij]

@[simp]
lemma monomial_zero_right (i : ℕ) : (monomial i (0 : R) : SkewOrePoly R σ δ) = 0 := by
  ext j; change (Finsupp.single i (0 : R)) j = (0 : ℕ →₀ R) j; simp

lemma monomial_add (i : ℕ) (r s : R) :
    (monomial i (r + s) : SkewOrePoly R σ δ) = monomial i r + monomial i s := by
  ext j
  change (Finsupp.single i (r + s)) j = (Finsupp.single i r) j + (Finsupp.single i s) j
  simp [Finsupp.single_add]

lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → SkewOrePoly R σ δ) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma sum_monomial_eq (p : SkewOrePoly R σ δ) :
    ∑ i ∈ p.toFinsupp.support, monomial i (p.coeff i) = p := by
  ext j
  classical
  change (∑ i ∈ p.toFinsupp.support, monomial i (p.coeff i)).coeff j = p.coeff j
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hj : j ∈ p.toFinsupp.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro hnot; exact absurd hj hnot
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hj).symm
    · intro b hb
      have hbj : b ≠ j := fun h ↦ hj (h ▸ hb)
      simp [hbj]

/-- Constant embedding `C r = r x^0`. -/
noncomputable def C (r : R) : SkewOrePoly R σ δ := monomial 0 r

lemma C_def (r : R) : (C r : SkewOrePoly R σ δ) = monomial 0 r := rfl

/-- Indeterminate `X = 1 x^1`. -/
noncomputable def X : SkewOrePoly R σ δ := monomial 1 1

/-- Shift every exponent up by 1 (`∑ r_i x^i ↦ ∑ r_i x^{i+1}`). -/
noncomputable def shiftX (p : SkewOrePoly R σ δ) : SkewOrePoly R σ δ :=
  ⟨p.toFinsupp.mapDomain Nat.succ⟩

@[simp]
lemma coeff_shiftX_zero (p : SkewOrePoly R σ δ) : (shiftX p).coeff 0 = 0 := by
  simp only [shiftX, coeff_mk]
  exact Finsupp.mapDomain_of_notMem_range p.toFinsupp 0 (by simp)

@[simp]
lemma coeff_shiftX_succ (p : SkewOrePoly R σ δ) (d : ℕ) :
    (shiftX p).coeff (d + 1) = p.coeff d := by
  simp only [shiftX, coeff, Finsupp.mapDomain_apply, Finsupp.sum]
  classical
  simp only [Finsupp.single_apply]
  by_cases hd : d ∈ p.toFinsupp.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hbd
      simp [hbd]
    · intro hnot; exact absurd hd hnot
  · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hd]
    intro b hb
    have hbd : b ≠ d := fun h ↦ hd (h ▸ hb)
    simp [hbd]

@[simp]
lemma shiftX_zero : shiftX (0 : SkewOrePoly R σ δ) = 0 := by
  ext d
  cases d with
  | zero => change (shiftX (0 : SkewOrePoly R σ δ)).coeff 0 = (0 : SkewOrePoly R σ δ).coeff 0; simp
  | succ d =>
    change (shiftX (0 : SkewOrePoly R σ δ)).coeff (d + 1) = (0 : SkewOrePoly R σ δ).coeff (d + 1)
    simp

lemma shiftX_add (p q : SkewOrePoly R σ δ) :
    shiftX (p + q) = shiftX p + shiftX q := by
  ext d
  cases d with
  | zero =>
    change (shiftX (p + q)).coeff 0 = (shiftX p).coeff 0 + (shiftX q).coeff 0; simp
  | succ d =>
    change (shiftX (p + q)).coeff (d + 1) = (shiftX p).coeff (d + 1) + (shiftX q).coeff (d + 1)
    simp

lemma shiftX_monomial (i : ℕ) (r : R) :
    shiftX (monomial i r : SkewOrePoly R σ δ) = monomial (i + 1) r := by
  ext d
  cases d with
  | zero =>
    change (shiftX (monomial i r : SkewOrePoly R σ δ)).coeff 0 =
      (monomial (i + 1) r : SkewOrePoly R σ δ).coeff 0
    classical simp [coeff_monomial]
  | succ d =>
    change (shiftX (monomial i r : SkewOrePoly R σ δ)).coeff (d + 1) =
      (monomial (i + 1) r : SkewOrePoly R σ δ).coeff (d + 1)
    classical simp [coeff_monomial]

/-- Left multiplication by `X` on a monomial `r x^m` via `\eqref{eq:our}`. -/
noncomputable def mulXMonomial (hδ : IsLocallyNilpotent δ) (m : ℕ) (r : R) : SkewOrePoly R σ δ :=
  ∑ n ∈ Finset.range (nilIndex hδ r), monomial (n + 1 + m) (σ ((δ^[n]) r))

lemma mulXMonomial_def (hδ : IsLocallyNilpotent δ) (m : ℕ) (r : R) :
    mulXMonomial hδ m r =
      ∑ n ∈ Finset.range (nilIndex hδ r), monomial (n + 1 + m) (σ ((δ^[n]) r)) := rfl

lemma mulXMonomial_eq_of_le (hδ : IsLocallyNilpotent δ) (m : ℕ) (r : R) {N : ℕ}
    (hN : nilIndex hδ r ≤ N) :
    mulXMonomial hδ m r = ∑ n ∈ Finset.range N, monomial (n + 1 + m) (σ ((δ^[n]) r)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [mulXMonomial, Finset.sum_range_add]
  refine (add_zero _).symm.trans (congrArg (mulXMonomial hδ m r + ·) ?_)
  symm
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hzero := iterate_eq_zero_of_nilIndex_le hδ δ.map_zero r (Nat.le_add_right _ i)
  rw [hzero, map_zero, monomial_zero_right]

lemma coeff_mulXMonomial (hδ : IsLocallyNilpotent δ) (m : ℕ) (r : R) (d : ℕ) :
    (mulXMonomial hδ m r).coeff d = if m + 1 ≤ d then σ ((δ^[d - m - 1]) r) else 0 := by
  rw [mulXMonomial_eq_of_le hδ m r (le_max_left (nilIndex hδ r) d)]
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hmd : m + 1 ≤ d
  · rw [Finset.sum_eq_single (d - m - 1)]
    · have heq : d - m - 1 + 1 + m = d := by omega
      simp [hmd, heq]
    · intro b _ hbd
      have hne : b + 1 + m ≠ d := by omega
      simp [hne]
    · intro hnot
      exfalso; apply hnot
      rw [Finset.mem_range]
      omega
  · have h0 : ∑ x ∈ Finset.range (max (nilIndex hδ r) d),
        (if x + 1 + m = d then σ ((⇑δ)^[x] r) else 0) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : b + 1 + m ≠ d := by omega
      simp [hne]
    rw [h0]
    simp [hmd]

lemma mulXMonomial_zero (hδ : IsLocallyNilpotent δ) (m : ℕ) :
    mulXMonomial hδ m 0 = 0 := by
  ext d
  change (mulXMonomial hδ m 0).coeff d = (0 : SkewOrePoly R σ δ).coeff d
  simp only [coeff_mulXMonomial, coeff_zero]
  split_ifs with hmd
  · have hiter (k : ℕ) : (δ^[k]) (0 : R) = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [hiter, map_zero]
  · rfl

lemma mulXMonomial_add (hδ : IsLocallyNilpotent δ) (m : ℕ) (r s : R) :
    mulXMonomial hδ m (r + s) = mulXMonomial hδ m r + mulXMonomial hδ m s := by
  ext d
  change (mulXMonomial hδ m (r + s)).coeff d =
    (mulXMonomial hδ m r).coeff d + (mulXMonomial hδ m s).coeff d
  simp only [coeff_mulXMonomial]
  split_ifs with hmd
  · have hiter : (δ^[d - m - 1]) (r + s) = (δ^[d - m - 1]) r + (δ^[d - m - 1]) s := by
      induction d - m - 1 with
      | zero => rfl
      | succ k ih => simp only [Function.iterate_succ_apply', ih, map_add]
    rw [hiter, map_add]
  · simp

lemma mulXMonomial_succ (hδ : IsLocallyNilpotent δ) (m : ℕ) (r : R) :
    mulXMonomial hδ (m + 1) r = shiftX (mulXMonomial hδ m r) := by
  ext d
  cases d with
  | zero =>
    change (mulXMonomial hδ (m + 1) r).coeff 0 = (shiftX (mulXMonomial hδ m r)).coeff 0
    simp [coeff_mulXMonomial]
  | succ d =>
    change (mulXMonomial hδ (m + 1) r).coeff (d + 1) = (shiftX (mulXMonomial hδ m r)).coeff (d + 1)
    simp only [coeff_shiftX_succ, coeff_mulXMonomial]
    split_ifs with h1 h2 h2
    · have hsub : d + 1 - (m + 1) - 1 = d - m - 1 := by omega
      rw [hsub]
    · omega
    · omega
    · rfl

/-- Left multiplication by `X` on `SkewOrePoly R σ δ`. -/
noncomputable def mulX (hδ : IsLocallyNilpotent δ) (p : SkewOrePoly R σ δ) : SkewOrePoly R σ δ :=
  p.toFinsupp.sum fun m r ↦ mulXMonomial hδ m r

lemma mulX_zero (hδ : IsLocallyNilpotent δ) : mulX hδ 0 = 0 := by
  rw [mulX]
  exact Finsupp.sum_zero_index

lemma mulX_add (hδ : IsLocallyNilpotent δ) (p q : SkewOrePoly R σ δ) :
    mulX hδ (p + q) = mulX hδ p + mulX hδ q := by
  simp only [mulX]
  exact Finsupp.sum_add_index' (fun m ↦ mulXMonomial_zero hδ m)
    (fun m r s ↦ mulXMonomial_add hδ m r s)

lemma mulX_monomial (hδ : IsLocallyNilpotent δ) (m : ℕ) (r : R) :
    mulX hδ (monomial m r) = mulXMonomial hδ m r := by
  rw [mulX, monomial]
  exact Finsupp.sum_single_index (mulXMonomial_zero hδ m)

lemma mulX_shiftX (hδ : IsLocallyNilpotent δ) (p : SkewOrePoly R σ δ) :
    mulX hδ (shiftX p) = shiftX (mulX hδ p) := by
  rw [← sum_monomial_eq p]
  induction p.toFinsupp.support using Finset.induction_on with
  | empty => rw [Finset.sum_empty, shiftX_zero, mulX_zero, shiftX_zero]
  | insert m s hm ih =>
    rw [Finset.sum_insert hm, shiftX_add, mulX_add, mulX_add, shiftX_add, ih,
      shiftX_monomial, mulX_monomial, mulX_monomial, mulXMonomial_succ]

lemma mulX_C_decomp (hδ : IsLocallyNilpotent δ) (a : R) :
    mulX hδ (C a) = monomial 1 (σ a) + shiftX (mulX hδ (C (δ a))) := by
  rw [C, C, mulX_monomial, mulX_monomial]
  ext d
  cases d with
  | zero =>
    change (mulXMonomial hδ 0 a).coeff 0 =
      (monomial 1 (σ a)).coeff 0 + (shiftX (mulXMonomial hδ 0 (δ a))).coeff 0
    simp only [coeff_mulXMonomial, coeff_shiftX_zero, add_zero]
    classical simp [coeff_monomial]
  | succ d =>
    cases d with
    | zero =>
      change (mulXMonomial hδ 0 a).coeff 1 =
        (monomial 1 (σ a)).coeff 1 + (shiftX (mulXMonomial hδ 0 (δ a))).coeff 1
      simp only [coeff_mulXMonomial, coeff_shiftX_succ]
      classical simp [coeff_monomial]
    | succ d =>
      change (mulXMonomial hδ 0 a).coeff (d + 2) =
        (monomial 1 (σ a)).coeff (d + 2) + (shiftX (mulXMonomial hδ 0 (δ a))).coeff (d + 2)
      classical
      simp only [coeff_monomial, coeff_shiftX_succ, coeff_mulXMonomial]
      have hne : (1 : ℕ) ≠ d + 2 := by omega
      have hsub : d + 2 - 0 - 1 = d + 1 := by omega
      have hsub2 : d + 1 - 0 - 1 = d := by omega
      simp only [hne, ↓reduceIte, zero_add, show 1 ≤ d + 2 by omega, show 1 ≤ d + 1 by omega,
        hsub, hsub2, Function.iterate_succ_apply]

/-- Left multiplication by `X^k` on `SkewOrePoly R σ δ`. -/
noncomputable def mulXPow (hδ : IsLocallyNilpotent δ) (k : ℕ) (p : SkewOrePoly R σ δ) :
    SkewOrePoly R σ δ :=
  (mulX hδ)^[k] p

@[simp]
lemma mulXPow_zero (hδ : IsLocallyNilpotent δ) (p : SkewOrePoly R σ δ) :
    mulXPow hδ 0 p = p := rfl

lemma mulXPow_succ (hδ : IsLocallyNilpotent δ) (k : ℕ) (p : SkewOrePoly R σ δ) :
    mulXPow hδ (k + 1) p = mulX hδ (mulXPow hδ k p) :=
  Function.iterate_succ_apply' (mulX hδ) k p

lemma mulXPow_add (hδ : IsLocallyNilpotent δ) (a b : ℕ) (p : SkewOrePoly R σ δ) :
    mulXPow hδ (a + b) p = mulXPow hδ a (mulXPow hδ b p) :=
  Function.iterate_add_apply (mulX hδ) a b p

lemma mulXPow_zero_right (hδ : IsLocallyNilpotent δ) (k : ℕ) :
    mulXPow hδ k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mulXPow_succ, ih, mulX_zero]

lemma mulXPow_add_right (hδ : IsLocallyNilpotent δ) (k : ℕ) (p q : SkewOrePoly R σ δ) :
    mulXPow hδ k (p + q) = mulXPow hδ k p + mulXPow hδ k q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mulXPow_succ, ih, mulX_add, ← mulXPow_succ, ← mulXPow_succ]

lemma mulXPow_shiftX (hδ : IsLocallyNilpotent δ) (k : ℕ) (p : SkewOrePoly R σ δ) :
    mulXPow hδ k (shiftX p) = shiftX (mulXPow hδ k p) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mulXPow_succ, ih, mulX_shiftX, ← mulXPow_succ]

/-- Left scalar action of `R` on `SkewOrePoly R σ δ`: `r • (∑ s_i x^i) = ∑ (r * s_i) x^i`. -/
noncomputable def lsmul (r : R) (p : SkewOrePoly R σ δ) : SkewOrePoly R σ δ :=
  ⟨r • p.toFinsupp⟩

lemma lsmul_zero_right (r : R) : lsmul r (0 : SkewOrePoly R σ δ) = 0 := by
  ext i; change r * (0 : ℕ →₀ R) i = (0 : ℕ →₀ R) i; simp

lemma lsmul_zero_left (p : SkewOrePoly R σ δ) : lsmul (0 : R) p = 0 := by
  ext i; change (0 : R) * p.toFinsupp i = (0 : ℕ →₀ R) i; simp

lemma lsmul_one_left (p : SkewOrePoly R σ δ) : lsmul (1 : R) p = p := by
  ext i; change (1 : R) * p.toFinsupp i = p.toFinsupp i; simp

lemma lsmul_add_right (r : R) (p q : SkewOrePoly R σ δ) :
    lsmul r (p + q) = lsmul r p + lsmul r q := by
  ext i
  change r * (p.toFinsupp + q.toFinsupp) i = r * p.toFinsupp i + r * q.toFinsupp i
  simp [mul_add]

lemma lsmul_add_left (r s : R) (p : SkewOrePoly R σ δ) :
    lsmul (r + s) p = lsmul r p + lsmul s p := by
  ext i
  change (r + s) * p.toFinsupp i = r * p.toFinsupp i + s * p.toFinsupp i
  simp [add_mul]

lemma lsmul_mul (r s : R) (p : SkewOrePoly R σ δ) :
    lsmul (r * s) p = lsmul r (lsmul s p) := by
  ext i
  change (r * s) * p.toFinsupp i = r * (s * p.toFinsupp i)
  simp [mul_assoc]

lemma lsmul_monomial (r s : R) (i : ℕ) :
    lsmul r (monomial i s : SkewOrePoly R σ δ) = monomial i (r * s) := by
  ext j
  classical
  change r * (Finsupp.single i s) j = (Finsupp.single i (r * s)) j
  simp [Finsupp.single_apply, mul_ite]

lemma lsmul_shiftX (r : R) (p : SkewOrePoly R σ δ) :
    lsmul r (shiftX p) = shiftX (lsmul r p) := by
  ext d
  cases d with
  | zero =>
    change r * (shiftX p).coeff 0 = (shiftX (lsmul r p)).coeff 0
    simp
  | succ d =>
    change r * (shiftX p).coeff (d + 1) = (shiftX (lsmul r p)).coeff (d + 1)
    simp only [coeff_shiftX_succ]
    rfl

private lemma mulX_lsmul_C_decomp (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (r a : R) :
    mulX hδ (lsmul r (C a)) =
      monomial 1 (σ r * σ a) +
        shiftX (mulX hδ (lsmul r (C (δ a)))) +
        shiftX (mulX hδ (lsmul (δ r) (C (σ a)))) := by
  simp only [C, lsmul_monomial, mulX_monomial]
  ext d
  cases d with
  | zero =>
    change (mulXMonomial hδ 0 (r * a)).coeff 0 =
      (monomial 1 (σ r * σ a)).coeff 0 +
        (shiftX (mulXMonomial hδ 0 (r * δ a))).coeff 0 +
        (shiftX (mulXMonomial hδ 0 (δ r * σ a))).coeff 0
    simp only [coeff_mulXMonomial, coeff_shiftX_zero, add_zero]
    classical simp [coeff_monomial]
  | succ d =>
    cases d with
    | zero =>
      change (mulXMonomial hδ 0 (r * a)).coeff 1 =
        (monomial 1 (σ r * σ a)).coeff 1 +
          (shiftX (mulXMonomial hδ 0 (r * δ a))).coeff 1 +
          (shiftX (mulXMonomial hδ 0 (δ r * σ a))).coeff 1
      simp only [coeff_mulXMonomial, coeff_shiftX_succ]
      classical simp [coeff_monomial, map_mul]
    | succ d =>
      change (mulXMonomial hδ 0 (r * a)).coeff (d + 2) =
        (monomial 1 (σ r * σ a)).coeff (d + 2) +
          (shiftX (mulXMonomial hδ 0 (r * δ a))).coeff (d + 2) +
          (shiftX (mulXMonomial hδ 0 (δ r * σ a))).coeff (d + 2)
      classical
      simp only [coeff_monomial, coeff_shiftX_succ, coeff_mulXMonomial]
      have hiter : (δ^[d]) (r * δ a + δ r * σ a) =
          (δ^[d]) (r * δ a) + (δ^[d]) (δ r * σ a) := by
        induction d with
        | zero => rfl
        | succ k ih => simp only [Function.iterate_succ_apply', ih, map_add]
      have hne : (1 : ℕ) ≠ d + 2 := by omega
      have hsub : d + 2 - 0 - 1 = d + 1 := by omega
      have hsub2 : d + 1 - 0 - 1 = d := by omega
      simp only [hne, ↓reduceIte, zero_add, show 1 ≤ d + 2 by omega, show 1 ≤ d + 1 by omega,
        hsub, hsub2, Function.iterate_succ_apply, hcompat.delta_mul_alt, hiter, map_add]

private lemma mulX_lsmul_C_aux (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ) :
    ∀ (N : ℕ) (r a : R), nilIndex hδ a ≤ N →
      mulX hδ (lsmul r (C a)) =
        lsmul (σ r) (mulX hδ (C a)) + mulX hδ (lsmul (δ r) (mulX hδ (C a)))
  | 0, r, a, hN => by
    exfalso; have := one_le_nilIndex hδ a; omega
  | N + 1, r, a, hN => by
    rw [mulX_lsmul_C_decomp hδ hcompat r a, mulX_C_decomp hδ a]
    simp only [lsmul_add_right, mulX_add, lsmul_monomial, lsmul_shiftX, mulX_shiftX,
      mulX_monomial, mulXMonomial_succ]
    by_cases hda : δ a = 0
    · simp only [hda, mul_zero, mulXMonomial_zero, lsmul_zero_right, mulX_zero,
        shiftX_zero, add_zero, C, lsmul_monomial, mulX_monomial]
    · have hle : nilIndex hδ (δ a) ≤ N := by
        have h1 := nilIndex_apply_le_of_ne_zero hδ hda
        omega
      have ih := mulX_lsmul_C_aux hδ hcompat N r (δ a) hle
      rw [ih]
      simp only [C, lsmul_monomial, mulX_monomial, shiftX_add]
      abel

/-- Operator commutation law `X * (r • q) = σ(r) • (X * q) + X * (δ(r) • (X * q))`. -/
lemma mulX_lsmul (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (r : R) (q : SkewOrePoly R σ δ) :
    mulX hδ (lsmul r q) =
      lsmul (σ r) (mulX hδ q) + mulX hδ (lsmul (δ r) (mulX hδ q)) := by
  rw [← sum_monomial_eq q]
  induction q.toFinsupp.support using Finset.induction_on with
  | empty =>
    simp [Finset.sum_empty, lsmul_zero_right, mulX_zero]
  | insert m s hm ih =>
    simp only [Finset.sum_insert hm, lsmul_add_right, mulX_add, ih]
    have hmon : ∀ k : ℕ, (monomial k (q.coeff m) : SkewOrePoly R σ δ) =
        (shiftX^[k]) (C (q.coeff m)) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply' (shiftX : SkewOrePoly R σ δ → SkewOrePoly R σ δ) k
          (C (q.coeff m)), ← ihk]
        exact (shiftX_monomial k (q.coeff m)).symm
    have hshift_lsmul : ∀ (k : ℕ) (c : R) (p : SkewOrePoly R σ δ),
        lsmul c ((shiftX^[k]) p) = (shiftX^[k]) (lsmul c p) := by
      intro k c p
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply' (shiftX : SkewOrePoly R σ δ → SkewOrePoly R σ δ) k p,
          Function.iterate_succ_apply' (shiftX : SkewOrePoly R σ δ → SkewOrePoly R σ δ) k
            (lsmul c p), ← ihk]
        exact lsmul_shiftX c ((shiftX^[k]) p)
    have hshift_mulX : ∀ (k : ℕ) (p : SkewOrePoly R σ δ),
        mulX hδ ((shiftX^[k]) p) = (shiftX^[k]) (mulX hδ p) := by
      intro k p
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply' (shiftX : SkewOrePoly R σ δ → SkewOrePoly R σ δ) k p,
          Function.iterate_succ_apply' (shiftX : SkewOrePoly R σ δ → SkewOrePoly R σ δ) k
            (mulX hδ p), ← ihk]
        exact mulX_shiftX hδ ((shiftX^[k]) p)
    have hshift_add : ∀ (k : ℕ) (p₁ p₂ : SkewOrePoly R σ δ),
        (shiftX^[k]) (p₁ + p₂) = (shiftX^[k]) p₁ + (shiftX^[k]) p₂ := by
      intro k p₁ p₂
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [Function.iterate_succ_apply' (shiftX : SkewOrePoly R σ δ → SkewOrePoly R σ δ) k
            (p₁ + p₂),
          Function.iterate_succ_apply' (shiftX : SkewOrePoly R σ δ → SkewOrePoly R σ δ) k p₁,
          Function.iterate_succ_apply' (shiftX : SkewOrePoly R σ δ → SkewOrePoly R σ δ) k p₂, ihk]
        exact shiftX_add ((shiftX^[k]) p₁) ((shiftX^[k]) p₂)
    have hsingle : mulX hδ (lsmul r (monomial m (q.coeff m))) =
        lsmul (σ r) (mulX hδ (monomial m (q.coeff m))) +
          mulX hδ (lsmul (δ r) (mulX hδ (monomial m (q.coeff m)))) := by
      let hidx := nilIndex hδ (q.coeff m)
      rw [hmon m, hshift_lsmul, hshift_mulX, hshift_mulX, hshift_lsmul, hshift_lsmul, hshift_mulX,
        ← hshift_add, mulX_lsmul_C_aux hδ hcompat hidx r (q.coeff m) (le_refl _)]
    rw [hsingle]
    abel

/-- Multiplication on `SkewOrePoly R σ δ` defined by `(∑_m r_m x^m) * q = ∑_m r_m • (X^m * q)`. -/
noncomputable def mul (hδ : IsLocallyNilpotent δ) (p q : SkewOrePoly R σ δ) :
    SkewOrePoly R σ δ :=
  p.toFinsupp.sum fun m r ↦ lsmul r (mulXPow hδ m q)

lemma mul_zero_left (hδ : IsLocallyNilpotent δ) (q : SkewOrePoly R σ δ) :
    mul hδ 0 q = 0 := by
  rw [mul]
  exact Finsupp.sum_zero_index

lemma mul_zero_right (hδ : IsLocallyNilpotent δ) (p : SkewOrePoly R σ δ) :
    mul hδ p 0 = 0 := by
  simp [mul, mulXPow_zero_right, lsmul_zero_right, Finsupp.sum]

lemma add_mul_left (hδ : IsLocallyNilpotent δ) (p₁ p₂ q : SkewOrePoly R σ δ) :
    mul hδ (p₁ + p₂) q = mul hδ p₁ q + mul hδ p₂ q := by
  simp only [mul]
  exact Finsupp.sum_add_index' (fun _ ↦ lsmul_zero_left _) (fun _ r s ↦ lsmul_add_left r s _)

lemma mul_add_right (hδ : IsLocallyNilpotent δ) (p q₁ q₂ : SkewOrePoly R σ δ) :
    mul hδ p (q₁ + q₂) = mul hδ p q₁ + mul hδ p q₂ := by
  simp only [mul, mulXPow_add_right, lsmul_add_right]
  exact Finsupp.sum_add

lemma monomial_mul (hδ : IsLocallyNilpotent δ) (m : ℕ) (r : R) (q : SkewOrePoly R σ δ) :
    mul hδ (monomial m r) q = lsmul r (mulXPow hδ m q) := by
  rw [mul, monomial]
  exact Finsupp.sum_single_index (lsmul_zero_left _)

lemma lsmul_mul_left (hδ : IsLocallyNilpotent δ) (r : R) (p q : SkewOrePoly R σ δ) :
    lsmul r (mul hδ p q) = mul hδ (lsmul r p) q := by
  rw [← sum_monomial_eq p]
  induction p.toFinsupp.support using Finset.induction_on with
  | empty => rw [Finset.sum_empty, mul_zero_left, lsmul_zero_right, mul_zero_left]
  | insert m s hm ih =>
    rw [Finset.sum_insert hm, add_mul_left, lsmul_add_right, lsmul_add_right, add_mul_left, ih,
      monomial_mul, lsmul_monomial, monomial_mul, lsmul_mul]

private lemma iterate_comm_self {α : Type*} (f : α → α) (k : ℕ) (x : α) :
    (f^[k]) (f x) = f ((f^[k]) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Function.iterate_succ_apply' f k x]

private lemma mulX_lsmul_eq_sum_aux (hδ : IsLocallyNilpotent δ)
    (hcompat : IsSkewOreCompatible σ δ) :
    ∀ (N : ℕ) (r : R) (q : SkewOrePoly R σ δ), nilIndex hδ r ≤ N →
      mulX hδ (lsmul r q) =
        ∑ n ∈ Finset.range N, lsmul (σ ((δ^[n]) r)) (mulXPow hδ (n + 1) q)
  | 0, r, q, hN => by
    exfalso; have := one_le_nilIndex hδ r; omega
  | N + 1, r, q, hN => by
    rw [mulX_lsmul hδ hcompat r q, Finset.sum_range_succ']
    simp only [Function.iterate_zero_apply, mulXPow_succ, mulXPow_zero]
    rw [add_comm]
    congr 1
    by_cases hdr : δ r = 0
    · simp only [hdr, lsmul_zero_left, mulX_zero]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      clear hk
      have hiter : (δ^[k + 1]) r = 0 := by
        rw [Function.iterate_succ_apply, hdr]
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', ihk, map_zero]
      rw [hiter, map_zero, lsmul_zero_left]
    · have hle : nilIndex hδ (δ r) ≤ N := by
        have h1 := nilIndex_apply_le_of_ne_zero hδ hdr
        omega
      rw [mulX_lsmul_eq_sum_aux hδ hcompat N (δ r) (mulX hδ q) hle]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [mulXPow]
      rw [Function.iterate_succ_apply]
      congr 1
      rw [iterate_comm_self (mulX hδ) k (mulX hδ q), iterate_comm_self (mulX hδ) k q]

lemma mulX_mul (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (p q : SkewOrePoly R σ δ) :
    mulX hδ (mul hδ p q) = mul hδ (mulX hδ p) q := by
  rw [← sum_monomial_eq p]
  induction p.toFinsupp.support using Finset.induction_on with
  | empty => rw [Finset.sum_empty, mul_zero_left, mulX_zero, mul_zero_left]
  | insert m s hm ih =>
    rw [Finset.sum_insert hm, add_mul_left, mulX_add, mulX_add, add_mul_left, ih]
    congr 1
    let r := p.coeff m
    rw [monomial_mul, mulX_monomial, mulXMonomial]
    have hsum : mul hδ
        (∑ n ∈ Finset.range (nilIndex hδ r), monomial (n + 1 + m) (σ ((δ^[n]) r))) q =
        ∑ n ∈ Finset.range (nilIndex hδ r),
          lsmul (σ ((δ^[n]) r)) (mulXPow hδ (n + 1) (mulXPow hδ m q)) := by
      induction nilIndex hδ r with
      | zero => simp [Finset.sum_empty, mul_zero_left]
      | succ t iht =>
        rw [Finset.sum_range_succ, add_mul_left, iht, monomial_mul, mulXPow_add,
          Finset.sum_range_succ]
    rw [hsum, mulX_lsmul_eq_sum_aux hδ hcompat (nilIndex hδ r) r (mulXPow hδ m q) (le_refl _)]

lemma mulXPow_mul (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (k : ℕ) (p q : SkewOrePoly R σ δ) :
    mulXPow hδ k (mul hδ p q) = mul hδ (mulXPow hδ k p) q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mulXPow_succ, ih, mulX_mul hδ hcompat, ← mulXPow_succ]

lemma mul_assoc (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (a p q : SkewOrePoly R σ δ) :
    mul hδ (mul hδ a p) q = mul hδ a (mul hδ p q) := by
  rw [← sum_monomial_eq a]
  induction a.toFinsupp.support using Finset.induction_on with
  | empty => simp [Finset.sum_empty, mul_zero_left]
  | insert m s hm ih =>
    simp only [Finset.sum_insert hm, add_mul_left, ih, monomial_mul, ← lsmul_mul_left hδ,
      mulXPow_mul hδ hcompat]

lemma one_mul (hδ : IsLocallyNilpotent δ) (p : SkewOrePoly R σ δ) :
    mul hδ (C 1) p = p := by
  rw [C, monomial_mul, mulXPow_zero, lsmul_one_left]

lemma mul_one (hδ : IsLocallyNilpotent δ) (p : SkewOrePoly R σ δ) :
    mul hδ p (C 1) = p := by
  have hXPow1 : ∀ m : ℕ, mulXPow hδ m (C 1) = monomial m (1 : R) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm =>
      rw [mulXPow_succ, ihm, mulX_monomial, mulXMonomial,
        nilIndex_eq_one_of_apply_eq_zero hδ δ.map_one]
      simp [Nat.add_comm 1 m]
  suffices hsum : ∀ (s : Finset ℕ) (f : ℕ → R),
      mul hδ (∑ i ∈ s, monomial i (f i)) (C 1) = ∑ i ∈ s, monomial i (f i) by
    have hp := sum_monomial_eq p
    conv_lhs => rw [← hp]
    conv_rhs => rw [← hp]
    exact hsum p.toFinsupp.support p.coeff
  intro s f
  classical
  induction s using Finset.induction_on with
  | empty => simp [Finset.sum_empty, mul_zero_left]
  | insert m s hm ih =>
    rw [Finset.sum_insert hm, add_mul_left, ih, monomial_mul, hXPow1, lsmul_monomial,
      _root_.mul_one]

/-- Ring instance on `SkewOrePoly R σ δ` (`\label{importantdefinition}`) given local nilpotency
of `δ` and `IsSkewOreCompatible σ δ`. -/
@[instance_reducible]
noncomputable def ringInstance (hδ : IsLocallyNilpotent δ)
    (hcompat : IsSkewOreCompatible σ δ) : Ring (SkewOrePoly R σ δ) where
  mul := mul hδ
  mul_assoc := mul_assoc hδ hcompat
  one := C 1
  one_mul := one_mul hδ
  mul_one := mul_one hδ
  left_distrib := mul_add_right hδ
  right_distrib := add_mul_left hδ
  zero_mul := mul_zero_left hδ
  mul_zero := mul_zero_right hδ

/-- Skew Ore commutation rule $x r = \sigma(r) x + x \delta(r) x$
(`\label{importantdefinition}`). -/
theorem X_mul_C (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ) (r : R) :
    let _ := ringInstance hδ hcompat
    (X : SkewOrePoly R σ δ) * C r = C (σ r) * X + X * C (δ r) * X := by
  let _ := ringInstance hδ hcompat
  have hXC : ∀ s : R, (X : SkewOrePoly R σ δ) * C s = mulX hδ (C s) := by
    intro s
    change mul hδ (monomial 1 1) (C s) = mulX hδ (C s)
    rw [monomial_mul, lsmul_one_left]
    rfl
  have hCX : ∀ s : R, C s * (X : SkewOrePoly R σ δ) = monomial 1 s := by
    intro s
    change mul hδ (monomial 0 s) (monomial 1 1) = monomial 1 s
    rw [monomial_mul, mulXPow_zero, lsmul_monomial, _root_.mul_one]
  have hmulX_X : ∀ s : R, mulX hδ (monomial 1 s) = shiftX (mulX hδ (C s)) := by
    intro s
    rw [mulX_monomial, C, mulX_monomial, mulXMonomial_succ]
  rw [hXC r, mulX_C_decomp hδ r, hCX (σ r), hXC (δ r),
    show mulX hδ (C (δ r)) * (X : SkewOrePoly R σ δ) = mulX hδ (C (δ r) * X) from
      (mulX_mul hδ hcompat (C (δ r)) X).symm, hCX (δ r), hmulX_X (δ r)]

/-- Expanded commutation formula `\eqref{eq:our}`:
$x r = \sum_{n=0}^{n(r)-1} \sigma(\delta^n(r)) x^{n+1}$. -/
theorem X_mul_C_eq_sum (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ) (r : R) :
    let _ := ringInstance hδ hcompat
    (X : SkewOrePoly R σ δ) * C r =
      ∑ n ∈ Finset.range (nilIndex hδ r), monomial (n + 1) (σ ((δ^[n]) r)) := by
  let _ := ringInstance hδ hcompat
  change mul hδ (monomial 1 1) (C r) = _
  rw [monomial_mul, lsmul_one_left]
  change mulX hδ (C r) = _
  rw [C, mulX_monomial, mulXMonomial]

end SkewOrePoly

end SkewOrePoly

end Papers.arxiv_2408_07073
