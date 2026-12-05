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

public import Mathlib.LinearAlgebra.Isomorphisms
public import Papers.arxiv_2408_07073.SkewOreRing

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Action.Opposite
import Mathlib.Tactic.Abel

/-!
# Inverse Polynomial Modules over Skew Ore Polynomial Rings

This module formalizes the inverse polynomial module $M[x^{-1}]$ as both a right $R$-module
(Section 2, `\eqref{relacion2}`, Remark 2.3) and a right $A$-module over the skew Ore polynomial
ring $A = R(x; \sigma, \delta)$ (Section 3, `\eqref{eqn:(3.1)}`–`\eqref{eqn:(3.2)}`), from
Sebastián Higuera and Armando Reyes, *Uniform and couniform dimensions of inverse polynomial
modules over skew Ore polynomials*, `arXiv:2408.07073` (`math.RA`).

## Main declarations

- `Papers.«arxiv-2408.07073».InversePolyModule`: inverse polynomials $\sum_{i=0}^k m_i x^{-i}$
  modeled as `ℕ →₀ M`.
- `Papers.«arxiv-2408.07073».InversePolyModule.topDeg`, `negDeg`, `leadingCoeff`, `leadingTerm`,
  `coeffSet`: degree, negative degree, leading coefficient, leading term, and coefficient set
  (Remark 2.3).
- `Papers.«arxiv-2408.07073».InversePolyModule.moduleOpR`: right $R$-module structure via
  `m x^{-k} · r = ∑_{i=0}^k (m · f_k^i(r)) x^{-i}` (`\eqref{relacion2}`).
- `Papers.«arxiv-2408.07073».InversePolyModule.moduleOpSkewOre`: right $A$-module structure via
  `\eqref{eqn:(3.1)}`–`\eqref{eqn:(3.2)}`.
- `Papers.«arxiv-2408.07073».InversePolyModule.inversePolySubmodule`: submodule lift $N[x^{-1}]_A$
  of an $R$-submodule $N_R \le M_R$ when $M_R$ is completely $(\sigma, \delta)$-compatible.
- `Papers.«arxiv-2408.07073».InversePolyModule.quotientEquiv`: canonical $A$-linear equivalence
  $(M[x^{-1}] \⧸ N[x^{-1}]) \simeq_{A^{\mathrm{op}}} (M \⧸ N)[x^{-1}]$.

## Source correspondence

- `\eqref{relacion2}`: `InversePolyModule.moduleOpR`, `InversePolyModule.monomial_rsmul_C`.
- Remark 2.3: `InversePolyModule.topDeg`, `InversePolyModule.negDeg`,
  `InversePolyModule.leadingCoeff`, `InversePolyModule.leadingTerm`,
  `InversePolyModule.coeffSet`.
- `\eqref{eqn:(3.1)}`–`\eqref{eqn:(3.2)}`: `InversePolyModule.moduleOpSkewOre`,
  `InversePolyModule.monomial_one_rsmul_C`, `InversePolyModule.monomial_rsmul_X_pow`,
  `InversePolyModule.monomial_rsmul_delta_eq_zero`.

## Formalization notes

- Equations `\eqref{eqn:(3.1)}`–`\eqref{eqn:(3.2)}` require `IsSkewOreCompatible σ δ` for
  associativity of the right $A$-action on $M[x^{-1}]$.
- In Remark 2.3, negative degree $\deg(m(x)) = \max\{\deg(x^{-i})\}_{i=0}^k$ is guarded at $0$ via
  `WithBot ℤ` (`⊥` at $0$, `-(topDeg f : ℤ)` for $f \neq 0$).
-/

@[expose] public section

namespace Papers.arxiv_2408_07073

open MulOpposite

universe u v

/-- The inverse polynomial module $M[x^{-1}]$ whose elements are finite sums
$\sum_{i=0}^k m_i x^{-i}$ (`Finsupp ℕ M`). -/
structure InversePolyModule (R : Type u) (M : Type v) [AddCommMonoid M] where
  /-- Coefficient sequence `toFinsupp i = m_i` of `∑ i, m_i x^{-i}`. -/
  toFinsupp : ℕ →₀ M

namespace InversePolyModule

section AddCommGroup

variable {R : Type u} {M : Type v} [AddCommGroup M]

@[ext]
theorem ext {f g : InversePolyModule R M} (h : ∀ i, f.toFinsupp i = g.toFinsupp i) : f = g := by
  cases f; cases g; congr; exact Finsupp.ext h

lemma toFinsupp_injective : Function.Injective (@toFinsupp R M _) := by
  rintro ⟨f⟩ ⟨g⟩ h; exact congrArg mk h

/-- The `i`-th coefficient `m_i` of `f = ∑ i, m_i x^{-i}`. -/
def coeff (f : InversePolyModule R M) (i : ℕ) : M := f.toFinsupp i

@[simp]
lemma coeff_mk (s : ℕ →₀ M) (i : ℕ) : (mk s : InversePolyModule R M).coeff i = s i := rfl

noncomputable instance : Zero (InversePolyModule R M) := ⟨⟨0⟩⟩
noncomputable instance : Add (InversePolyModule R M) := ⟨fun f g ↦ ⟨f.toFinsupp + g.toFinsupp⟩⟩
noncomputable instance : Neg (InversePolyModule R M) := ⟨fun f ↦ ⟨-f.toFinsupp⟩⟩
noncomputable instance : Sub (InversePolyModule R M) := ⟨fun f g ↦ ⟨f.toFinsupp - g.toFinsupp⟩⟩

noncomputable instance : AddCommGroup (InversePolyModule R M) where
  add_assoc a b c := by ext i; exact add_assoc _ _ _
  zero_add a := by ext i; exact zero_add _
  add_zero a := by ext i; exact add_zero _
  nsmul n a := ⟨Finsupp.mapRange (n • ·) (nsmul_zero _) a.toFinsupp⟩
  nsmul_zero a := by ext i; change 0 • a.toFinsupp i = (0 : ℕ →₀ M) i; simp
  nsmul_succ n a := by
    ext i
    change (n + 1) • a.toFinsupp i = n • a.toFinsupp i + a.toFinsupp i
    simp [add_smul]
  zsmul z a := ⟨Finsupp.mapRange (z • ·) (zsmul_zero _) a.toFinsupp⟩
  zsmul_zero' a := by ext i; change (0 : ℤ) • a.toFinsupp i = (0 : ℕ →₀ M) i; simp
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

@[simp] lemma toFinsupp_zero : (0 : InversePolyModule R M).toFinsupp = 0 := rfl
@[simp] lemma toFinsupp_add (f g : InversePolyModule R M) :
    (f + g).toFinsupp = f.toFinsupp + g.toFinsupp := rfl

lemma toFinsupp_sum {ι : Type*} (s : Finset ι) (f : ι → InversePolyModule R M) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp] lemma coeff_zero (i : ℕ) : (0 : InversePolyModule R M).coeff i = 0 := rfl
@[simp] lemma coeff_add (f g : InversePolyModule R M) (i : ℕ) :
    (f + g).coeff i = f.coeff i + g.coeff i := rfl
@[simp] lemma coeff_neg (f : InversePolyModule R M) (i : ℕ) : (-f).coeff i = -f.coeff i := rfl
@[simp] lemma coeff_sub (f g : InversePolyModule R M) (i : ℕ) :
    (f - g).coeff i = f.coeff i - g.coeff i := rfl

/-- Inverse monomial `monomial i m = m x^{-i}`. -/
noncomputable def monomial (i : ℕ) (m : M) : InversePolyModule R M :=
  ⟨Finsupp.single i m⟩

lemma monomial_def (i : ℕ) (m : M) :
    (monomial i m : InversePolyModule R M) = ⟨Finsupp.single i m⟩ := rfl

@[simp]
lemma coeff_monomial (i : ℕ) (m : M) (j : ℕ) [DecidableEq ℕ] :
    (monomial i m : InversePolyModule R M).coeff j = if i = j then m else 0 := by
  simp [monomial, coeff, Finsupp.single_apply]

lemma coeff_monomial_self (i : ℕ) (m : M) :
    (monomial i m : InversePolyModule R M).coeff i = m := by
  simp [monomial, coeff]

lemma coeff_monomial_of_ne (i : ℕ) (m : M) {j : ℕ} (hij : i ≠ j) :
    (monomial i m : InversePolyModule R M).coeff j = 0 := by
  simp [monomial, coeff, hij]

@[simp]
lemma monomial_zero_right (i : ℕ) : (monomial i (0 : M) : InversePolyModule R M) = 0 := by
  ext j; change (Finsupp.single i (0 : M)) j = (0 : ℕ →₀ M) j; simp

lemma monomial_add (i : ℕ) (m₁ m₂ : M) :
    (monomial i (m₁ + m₂) : InversePolyModule R M) = monomial i m₁ + monomial i m₂ := by
  ext j
  change (Finsupp.single i (m₁ + m₂)) j = (Finsupp.single i m₁) j + (Finsupp.single i m₂) j
  simp [Finsupp.single_add]

lemma monomial_neg (i : ℕ) (m : M) :
    (monomial i (-m) : InversePolyModule R M) = -monomial i m := by
  ext j
  change (Finsupp.single i (-m)) j = -(Finsupp.single i m) j
  simp [Finsupp.single_neg]

lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → InversePolyModule R M) (j : ℕ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma sum_monomial_eq (f : InversePolyModule R M) :
    ∑ i ∈ f.toFinsupp.support, monomial i (f.coeff i) = f := by
  ext j
  classical
  change (∑ i ∈ f.toFinsupp.support, monomial i (f.coeff i)).coeff j = f.coeff j
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hj : j ∈ f.toFinsupp.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro hnot; exact absurd hj hnot
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hj).symm
    · intro b hb
      have hbj : b ≠ j := fun h ↦ hj (h ▸ hb)
      simp [hbj]

/-- Highest `x^{-k}` exponent `k` of `f = ∑_{i=0}^k m_i x^{-i}` (`0` when `f = 0`). -/
noncomputable def topDeg (f : InversePolyModule R M) : ℕ :=
  if h : f.toFinsupp.support.Nonempty then f.toFinsupp.support.max' h else 0

/-- Negative degree `deg(f) = -k` in `WithBot ℤ` (`⊥` at `0`, Remark 2.3). -/
noncomputable def negDeg (f : InversePolyModule R M) : WithBot ℤ :=
  if h : f.toFinsupp.support.Nonempty then ↑(-(f.toFinsupp.support.max' h : ℤ)) else ⊥

/-- Leading coefficient `lc(f) = m_k` at `k = topDeg f` (Remark 2.3). -/
noncomputable def leadingCoeff (f : InversePolyModule R M) : M :=
  f.coeff (topDeg f)

/-- Leading term `lt(f) = m_k x^{-k}` at `k = topDeg f` (Remark 2.3). -/
noncomputable def leadingTerm (f : InversePolyModule R M) : InversePolyModule R M :=
  monomial (topDeg f) (leadingCoeff f)

/-- Set `C_f` of coefficients of `f` (Remark 2.3). -/
def coeffSet (f : InversePolyModule R M) : Set M :=
  Set.range f.coeff

lemma support_nonempty_of_ne_zero {f : InversePolyModule R M} (hf : f ≠ 0) :
    f.toFinsupp.support.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  apply hf
  ext i
  exact Finsupp.notMem_support_iff.mp (by rw [hemp]; exact Finset.notMem_empty i)

@[simp]
lemma topDeg_zero : topDeg (0 : InversePolyModule R M) = 0 := by
  simp [topDeg]

@[simp]
lemma negDeg_zero : negDeg (0 : InversePolyModule R M) = ⊥ := by
  simp [negDeg]

@[simp]
lemma leadingCoeff_zero : leadingCoeff (0 : InversePolyModule R M) = 0 := by
  simp [leadingCoeff]

lemma leadingCoeff_ne_zero {f : InversePolyModule R M} (hf : f ≠ 0) :
    leadingCoeff f ≠ 0 := by
  have hne := support_nonempty_of_ne_zero hf
  have hmem : topDeg f ∈ f.toFinsupp.support := by
    simp only [topDeg, hne, ↓reduceDIte]
    exact Finset.max'_mem _ hne
  exact Finsupp.mem_support_iff.mp hmem

lemma coeff_eq_zero_of_topDeg_lt {f : InversePolyModule R M} {i : ℕ} (hi : topDeg f < i) :
    f.coeff i = 0 := by
  by_cases hf : f = 0
  · subst hf; simp
  · have hne := support_nonempty_of_ne_zero hf
    simp only [topDeg, hne, ↓reduceDIte] at hi
    by_contra hci
    have hmem : i ∈ f.toFinsupp.support := Finsupp.mem_support_iff.mpr hci
    exact Nat.not_lt_of_ge (Finset.le_max' _ i hmem) hi

lemma le_topDeg_of_coeff_ne_zero {f : InversePolyModule R M} {i : ℕ} (hi : f.coeff i ≠ 0) :
    i ≤ topDeg f := by
  by_contra hlt
  exact hi (coeff_eq_zero_of_topDeg_lt (Nat.not_le.mp hlt))

lemma topDeg_monomial {k : ℕ} {m : M} (hm : m ≠ 0) :
    topDeg (monomial k m : InversePolyModule R M) = k := by
  have hsupp : (monomial k m : InversePolyModule R M).toFinsupp.support = {k} :=
    Finsupp.support_single k hm
  simp [topDeg, hsupp]

lemma leadingCoeff_monomial {k : ℕ} {m : M} (hm : m ≠ 0) :
    leadingCoeff (monomial k m : InversePolyModule R M) = m := by
  simp [leadingCoeff, topDeg_monomial hm]

lemma eq_sum_range_topDeg (f : InversePolyModule R M) :
    f = ∑ i ∈ Finset.range (topDeg f + 1), monomial i (f.coeff i) := by
  ext j
  classical
  change f.coeff j = (∑ i ∈ Finset.range (topDeg f + 1), monomial i (f.coeff i)).coeff j
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hj : j ≤ topDeg f
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
  · rw [Finset.sum_eq_zero, coeff_eq_zero_of_topDeg_lt (Nat.not_le.mp hj)]
    intro b hb
    have hbj : b ≠ j := by
      have hb' := Finset.mem_range.mp hb
      omega
    simp [hbj]

end AddCommGroup

/-! ### 1. Right $R$-module structure on $M[x^{-1}]$ (`\eqref{relacion2}`) -/

section RightRModule

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- Right `R`-scalar multiplication on `InversePolyModule R M` given on `m x^{-k}` by
`∑_{i=0}^k (m · f_k^i(r)) x^{-i}` (`\eqref{relacion2}`). -/
noncomputable def rsmulR (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (f : InversePolyModule R M) (r : R) : InversePolyModule R M :=
  f.toFinsupp.sum fun k m ↦
    ∑ i ∈ Finset.range (k + 1), monomial i (rsmul m (wordSum σ δ k i r))

lemma rsmulR_zero_left (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) (r : R) :
    rsmulR σ δ (0 : InversePolyModule R M) r = 0 := by
  simp [rsmulR]

lemma rsmulR_zero_right (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) (f : InversePolyModule R M) :
    rsmulR σ δ f 0 = 0 := by
  simp [rsmulR]

lemma rsmulR_one_right (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) (f : InversePolyModule R M) :
    rsmulR σ δ f 1 = f := by
  conv_rhs => rw [← sum_monomial_eq f]
  simp only [rsmulR, Finsupp.sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_range_succ]
  have hzero : ∑ i ∈ Finset.range k,
      (monomial i (rsmul (f.toFinsupp k) (wordSum σ δ k i 1)) : InversePolyModule R M) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≠ k := by have := Finset.mem_range.mp hi; omega
    simp [wordSum_one, hik]
  rw [hzero, zero_add]
  simp [coeff]

lemma add_rsmulR (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (f g : InversePolyModule R M) (r : R) :
    rsmulR σ δ (f + g) r = rsmulR σ δ f r + rsmulR σ δ g r := by
  simp only [rsmulR, toFinsupp_add]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun k m₁ m₂ ↦ by
    simp only [add_rsmul, monomial_add, Finset.sum_add_distrib])

lemma rsmulR_add (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (f : InversePolyModule R M) (r s : R) :
    rsmulR σ δ f (r + s) = rsmulR σ δ f r + rsmulR σ δ f s := by
  simp only [rsmulR, Finsupp.sum, map_add, rsmul_add, monomial_add, Finset.sum_add_distrib]

lemma monomial_rsmulR (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (k : ℕ) (m : M) (r : R) :
    rsmulR σ δ (monomial k m) r =
      ∑ i ∈ Finset.range (k + 1), monomial i (rsmul m (wordSum σ δ k i r)) := by
  rw [rsmulR]
  exact Finsupp.sum_single_index (by simp)

lemma rsmulR_mul (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hcompat : IsSkewOreCompatible σ δ)
    (f : InversePolyModule R M) (r s : R) :
    rsmulR σ δ f (r * s) = rsmulR σ δ (rsmulR σ δ f r) s := by
  rw [← sum_monomial_eq f]
  induction f.toFinsupp.support using Finset.induction_on with
  | empty => simp [rsmulR_zero_left]
  | insert k _ hk ih =>
    rw [Finset.sum_insert hk, add_rsmulR, add_rsmulR, add_rsmulR, ih]
    congr 1
    let m := f.coeff k
    rw [monomial_rsmulR, monomial_rsmulR]
    have hlin : ∀ (N : ℕ) (g : ℕ → InversePolyModule R M),
        rsmulR σ δ (∑ u ∈ Finset.range N, g u) s =
          ∑ u ∈ Finset.range N, rsmulR σ δ (g u) s := by
      intro N g
      induction N with
      | zero => simp [rsmulR_zero_left]
      | succ t iht => rw [Finset.sum_range_succ, add_rsmulR, iht, Finset.sum_range_succ]
    rw [hlin]
    simp only [monomial_rsmulR, wordSum_mul σ δ hcompat]
    have hcoeff : ∀ (i : ℕ) (h : i ∈ Finset.range (k + 1)),
        (monomial i (rsmul m (∑ u ∈ Finset.range (k + 1),
          wordSum σ δ k u r * wordSum σ δ u i s)) : InversePolyModule R M) =
        ∑ u ∈ Finset.range (k + 1),
          (monomial i (rsmul (rsmul m (wordSum σ δ k u r)) (wordSum σ δ u i s)) :
            InversePolyModule R M) := by
      intro i _
      induction k + 1 with
      | zero => simp
      | succ t iht =>
        rw [Finset.sum_range_succ, rsmul_add, monomial_add, iht, rsmul_mul,
          Finset.sum_range_succ]
    rw [Finset.sum_congr rfl hcoeff, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have huk : u ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le huk
    have hk_eq : k + 1 = (u + 1) + d := by omega
    rw [hk_eq, Finset.sum_range_add]
    refine (congrArg (fun z ↦
      (∑ x ∈ Finset.range (u + 1),
        (monomial x (rsmul (rsmul (f.coeff k) (wordSum σ δ k u r))
          (wordSum σ δ u x s)) : InversePolyModule R M)) + z) ?_).trans (add_zero _)
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hlt : u < u + 1 + j := by omega
    simp [wordSum_eq_zero_of_lt σ δ hlt]

/-- Right `R`-module structure on `InversePolyModule R M`
(`Module Rᵐᵒᵖ (InversePolyModule R M)`). -/
@[instance_reducible]
noncomputable def moduleOpR (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hcompat : IsSkewOreCompatible σ δ) : Module Rᵐᵒᵖ (InversePolyModule R M) where
  smul r f := rsmulR σ δ f (unop r)
  one_smul f := rsmulR_one_right σ δ f
  mul_smul r s f := rsmulR_mul σ δ hcompat f (unop s) (unop r)
  smul_zero r := rsmulR_zero_left σ δ (unop r)
  smul_add r f g := add_rsmulR σ δ f g (unop r)
  add_smul r s f := rsmulR_add σ δ f (unop r) (unop s)
  zero_smul f := rsmulR_zero_right σ δ f

/-- Display `\eqref{relacion2}`: `(m x^{-k}) · r = ∑_{i=0}^k (m · f_k^i(r)) x^{-i}`. -/
theorem monomial_rsmul_C (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hcompat : IsSkewOreCompatible σ δ) (k : ℕ) (m : M) (r : R) :
    let _ := moduleOpR (M := M) σ δ hcompat
    rsmul (monomial k m : InversePolyModule R M) r =
      ∑ i ∈ Finset.range (k + 1), monomial i (rsmul m (wordSum σ δ k i r)) := by
  let _ := moduleOpR (M := M) σ δ hcompat
  exact monomial_rsmulR σ δ k m r

@[simp]
lemma monomial_zero_rsmul_C (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hcompat : IsSkewOreCompatible σ δ) (m : M) (r : R) :
    let _ := moduleOpR (M := M) σ δ hcompat
    rsmul (monomial 0 m : InversePolyModule R M) r = monomial 0 (rsmul m r) := by
  dsimp only
  let _ := moduleOpR (M := M) σ δ hcompat
  rw [monomial_rsmul_C σ δ hcompat 0 m r]
  simp

/-- Canonical embedding `m ↦ m x^0` of `M_R` into `M[x^{-1}]_R`. -/
noncomputable def constLinearMap (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hcompat : IsSkewOreCompatible σ δ) :
    let _ := moduleOpR (M := M) σ δ hcompat
    M →ₗ[Rᵐᵒᵖ] InversePolyModule R M :=
  let _ := moduleOpR (M := M) σ δ hcompat
  { toFun m := monomial 0 m
    map_add' m₁ m₂ := monomial_add 0 m₁ m₂
    map_smul' r m := by
      change monomial 0 (rsmul m (unop r)) = rsmul (monomial 0 m) (unop r)
      exact (monomial_zero_rsmul_C σ δ hcompat m (unop r)).symm }

lemma constLinearMap_injective (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hcompat : IsSkewOreCompatible σ δ) :
    let _ := moduleOpR (M := M) σ δ hcompat
    Function.Injective (constLinearMap (M := M) σ δ hcompat) := by
  dsimp only
  intro m₁ m₂ h
  simpa [constLinearMap, coeff_monomial_self] using
    congrArg (fun f : InversePolyModule R M ↦ f.coeff 0) h

end RightRModule

/-! ### 2. Right $A$-module structure on $M[x^{-1}]$ (`\eqref{eqn:(3.1)}`–`\eqref{eqn:(3.2)}`) -/

section RightAModule

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- Right action of `x^j` on `InversePolyModule R M` (`\eqref{eqn:(3.2)}`):
`m x^{-i} · x^j = m x^{-(i - j)}` if `j ≤ i` and `0` otherwise. -/
noncomputable def rsmulXPow (f : InversePolyModule R M) (j : ℕ) : InversePolyModule R M :=
  f.toFinsupp.sum fun i m ↦ if j ≤ i then monomial (i - j) m else 0

omit [Ring R] [Module Rᵐᵒᵖ M] in
lemma rsmulXPow_zero_left (j : ℕ) : rsmulXPow (0 : InversePolyModule R M) j = 0 := by
  simp [rsmulXPow]

omit [Ring R] [Module Rᵐᵒᵖ M] in
lemma rsmulXPow_zero_right (f : InversePolyModule R M) : rsmulXPow f 0 = f := by
  conv_rhs => rw [← sum_monomial_eq f]
  simp [rsmulXPow, Finsupp.sum, coeff]

omit [Ring R] [Module Rᵐᵒᵖ M] in
lemma add_rsmulXPow (f g : InversePolyModule R M) (j : ℕ) :
    rsmulXPow (f + g) j = rsmulXPow f j + rsmulXPow g j := by
  simp only [rsmulXPow, toFinsupp_add]
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun i m₁ m₂ ↦ ?_)
  split_ifs
  · exact monomial_add _ _ _
  · simp

omit [Ring R] [Module Rᵐᵒᵖ M] in
lemma monomial_rsmulXPow (k : ℕ) (m : M) (j : ℕ) :
    rsmulXPow (monomial k m : InversePolyModule R M) j =
      if j ≤ k then monomial (k - j) m else 0 := by
  rw [rsmulXPow, monomial]
  exact Finsupp.sum_single_index (by simp)

omit [Ring R] [Module Rᵐᵒᵖ M] in
lemma rsmulXPow_add (f : InversePolyModule R M) (a b : ℕ) :
    rsmulXPow (rsmulXPow f a) b = rsmulXPow f (a + b) := by
  rw [← sum_monomial_eq f]
  induction f.toFinsupp.support using Finset.induction_on with
  | empty => simp [rsmulXPow_zero_left]
  | insert k _ hk ih =>
    rw [Finset.sum_insert hk, add_rsmulXPow, add_rsmulXPow, add_rsmulXPow, ih]
    congr 1
    simp only [monomial_rsmulXPow]
    split_ifs with h1 h2 h3
    · have hle : b ≤ k - a := by omega
      simp [monomial_rsmulXPow, hle, Nat.sub_sub]
    · have hgt : ¬ b ≤ k - a := by omega
      simp [monomial_rsmulXPow, hgt]
    · omega
    · simp [rsmulXPow_zero_left]

omit [Ring R] [Module Rᵐᵒᵖ M] in
lemma rsmulXPow_eq_zero_of_topDeg_lt {f : InversePolyModule R M} {j : ℕ} (hj : topDeg f < j) :
    rsmulXPow f j = 0 := by
  rw [eq_sum_range_topDeg f]
  have hsum : ∀ k : ℕ, k ≤ j →
      rsmulXPow (∑ i ∈ Finset.range k, (monomial i (f.coeff i) : InversePolyModule R M)) j = 0 := by
    intro k
    induction k with
    | zero => intro _; simp [rsmulXPow_zero_left]
    | succ k ihk =>
      intro hk
      rw [Finset.sum_range_succ, add_rsmulXPow, ihk (by omega), zero_add,
        monomial_rsmulXPow, ite_eq_right]
      intro hle; omega
  exact hsum (topDeg f + 1) hj

omit [Ring R] [Module Rᵐᵒᵖ M] in
lemma rsmulXPow_topDeg_eq_monomial_leadingCoeff (f : InversePolyModule R M) :
    rsmulXPow f (topDeg f) = monomial 0 (leadingCoeff f) := by
  by_cases hf : f = 0
  · subst hf; simp [rsmulXPow_zero_left]
  · have hsplit : f = (∑ i ∈ Finset.range (topDeg f),
        (monomial i (f.coeff i) : InversePolyModule R M)) +
        monomial (topDeg f) (f.coeff (topDeg f)) :=
      (eq_sum_range_topDeg f).trans (Finset.sum_range_succ _ _)
    have hlow : rsmulXPow
        (∑ i ∈ Finset.range (topDeg f),
          (monomial i (f.coeff i) : InversePolyModule R M)) (topDeg f) = 0 := by
      have hsub : ∀ s : ℕ, s ≤ topDeg f →
          rsmulXPow (∑ i ∈ Finset.range s,
            (monomial i (f.coeff i) : InversePolyModule R M)) (topDeg f) = 0 := by
        intro s
        induction s with
        | zero => intro _; simp [rsmulXPow_zero_left]
        | succ s ihs =>
          intro hs
          rw [Finset.sum_range_succ, add_rsmulXPow, ihs (by omega), zero_add,
            monomial_rsmulXPow, ite_eq_right]
          intro hle; omega
      exact hsub (topDeg f) (le_refl _)
    have h1 : rsmulXPow f (topDeg f) =
        rsmulXPow ((∑ i ∈ Finset.range (topDeg f),
          (monomial i (f.coeff i) : InversePolyModule R M)) +
          monomial (topDeg f) (f.coeff (topDeg f))) (topDeg f) :=
      congrArg (fun g ↦ rsmulXPow g (topDeg f)) hsplit
    calc rsmulXPow f (topDeg f)
        = rsmulXPow ((∑ i ∈ Finset.range (topDeg f),
            (monomial i (f.coeff i) : InversePolyModule R M)) +
            monomial (topDeg f) (f.coeff (topDeg f))) (topDeg f) := h1
      _ = rsmulXPow (∑ i ∈ Finset.range (topDeg f),
            (monomial i (f.coeff i) : InversePolyModule R M)) (topDeg f) +
          rsmulXPow (monomial (topDeg f) (f.coeff (topDeg f))) (topDeg f) :=
          add_rsmulXPow _ _ _
      _ = monomial 0 (leadingCoeff f) := by
          simp [hlow, monomial_rsmulXPow, leadingCoeff]

private lemma rsmulX_rsmulR (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (f : InversePolyModule R M) (r : R) :
    rsmulXPow (rsmulR σ δ f (σ r)) 1 =
      rsmulR σ δ (rsmulXPow f 1) r -
        rsmulXPow (rsmulR σ δ (rsmulXPow f 1) (δ r)) 1 := by
  rw [← sum_monomial_eq f]
  induction f.toFinsupp.support using Finset.induction_on with
  | empty => simp [rsmulR_zero_left, rsmulXPow_zero_left]
  | insert k _ hk ih =>
    rw [Finset.sum_insert hk, add_rsmulR, add_rsmulXPow, add_rsmulXPow, add_rsmulR,
      add_rsmulR, add_rsmulXPow, ih]
    suffices hmon :
        rsmulXPow (rsmulR σ δ (monomial k (f.coeff k)) (σ r)) 1 =
          rsmulR σ δ (rsmulXPow (monomial k (f.coeff k)) 1) r -
            rsmulXPow (rsmulR σ δ (rsmulXPow (monomial k (f.coeff k)) 1) (δ r)) 1 by
      rw [hmon]; abel
    let m := f.coeff k
    cases k with
    | zero =>
      simp [monomial_rsmulR, monomial_rsmulXPow, rsmulR_zero_left, rsmulXPow_zero_left]
    | succ i =>
      simp only [monomial_rsmulXPow, show 1 ≤ i + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
        monomial_rsmulR]
      have hlin : ∀ (N : ℕ) (g : ℕ → InversePolyModule R M),
          rsmulXPow (∑ u ∈ Finset.range N, g u) 1 =
            ∑ u ∈ Finset.range N, rsmulXPow (g u) 1 := by
        intro N g
        induction N with
        | zero => simp [rsmulXPow_zero_left]
        | succ t iht => rw [Finset.sum_range_succ, add_rsmulXPow, iht, Finset.sum_range_succ]
      rw [hlin, hlin, Finset.sum_range_succ']
      simp only [monomial_rsmulXPow, Nat.not_le_of_gt Nat.zero_lt_one, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [Finset.sum_range_succ (fun v ↦
        monomial v (rsmul m (wordSum σ δ i v r)))]
      have hsum1 : ∑ x ∈ Finset.range (i + 1),
          (if 1 ≤ x + 1 then (monomial x (rsmul (f.coeff (i + 1))
            (wordSum σ δ (i + 1) (x + 1) (σ r))) : InversePolyModule R M)
          else (0 : InversePolyModule R M)) =
          ∑ x ∈ Finset.range (i + 1),
            (monomial x (rsmul m (wordSum σ δ (i + 1) (x + 1) (σ r))) :
              InversePolyModule R M) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [m]
      rw [hsum1, Finset.sum_range_succ (fun v ↦
        monomial v (rsmul m (wordSum σ δ (i + 1) (v + 1) (σ r))))]
      have htop : wordSum σ δ (i + 1) (i + 1) (σ r) = wordSum σ δ i i r := by
        rw [wordSum_diag, wordSum_diag, Function.iterate_succ_apply, σ.symm_apply_apply]
      rw [htop]
      cases i with
      | zero => simp [m]
      | succ i =>
        rw [Finset.sum_range_succ' (fun x ↦ if 1 ≤ x then
          (monomial (x - 1) (rsmul (f.coeff (i + 1 + 1)) (wordSum σ δ (i + 1) x (δ r))) :
            InversePolyModule R M) else (0 : InversePolyModule R M))]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, ↓reduceIte,
          show ∀ k : ℕ, 1 ≤ k + 1 by intro; omega, Nat.add_sub_cancel, add_zero]
        have hdiff : ∀ v ∈ Finset.range (i + 1),
            (monomial (R := R) v (rsmul m (wordSum σ δ (i + 2) (v + 1) (σ r)))) =
              (monomial (R := R) v (rsmul m (wordSum σ δ (i + 1) v r))) -
                (monomial (R := R) v (rsmul (f.coeff (i + 2))
                  (wordSum σ δ (i + 1) (v + 1) (δ r)))) := by
          intro v _
          have hw := wordSum_succ_succ_right σ δ (i + 1) v (σ r)
          rw [σ.symm_apply_apply, invDelta_apply, σ.symm_apply_apply, map_neg,
            ← sub_eq_add_neg] at hw
          dsimp only [m]
          rw [hw, rsmul_sub, sub_eq_add_neg, monomial_add, monomial_neg, ← sub_eq_add_neg]
        rw [Finset.sum_congr rfl hdiff, Finset.sum_sub_distrib]
        abel

private lemma rsmulX_rsmulR_eq_sum (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) :
    ∀ (N : ℕ) (f : InversePolyModule R M) (r : R), nilIndex hδ r ≤ N →
      rsmulR σ δ (rsmulXPow f 1) r =
        ∑ n ∈ Finset.range N, rsmulXPow (rsmulR σ δ f (σ ((δ^[n]) r))) (n + 1)
  | 0, f, r, hN => by
    exfalso; have := one_le_nilIndex hδ r; omega
  | N + 1, f, r, hN => by
    have h1 := rsmulX_rsmulR σ δ f r
    have h1' : rsmulR σ δ (rsmulXPow f 1) r =
        rsmulXPow (rsmulR σ δ f (σ r)) 1 +
          rsmulXPow (rsmulR σ δ (rsmulXPow f 1) (δ r)) 1 :=
      sub_eq_iff_eq_add.mp h1.symm
    rw [h1', Finset.sum_range_succ']
    simp only [Function.iterate_zero_apply, add_comm]
    congr 1
    by_cases hdr : δ r = 0
    · simp only [hdr, rsmulR_zero_right, rsmulXPow_zero_left]
      symm
      have hiter : ∀ k : ℕ, (δ^[k + 1]) r = 0 := by
        intro k
        rw [Function.iterate_succ_apply, hdr]
        induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply', ihk, map_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hiter k, map_zero, rsmulR_zero_right, rsmulXPow_zero_left]
    · have hle : nilIndex hδ (δ r) ≤ N := by
        have := nilIndex_apply_le_of_ne_zero hδ hdr
        omega
      rw [rsmulX_rsmulR_eq_sum σ δ hδ N f (δ r) hle]
      have hlin : ∀ (K : ℕ) (g : ℕ → InversePolyModule R M),
          rsmulXPow (∑ n ∈ Finset.range K, g n) 1 =
            ∑ n ∈ Finset.range K, rsmulXPow (g n) 1 := by
        intro K g
        induction K with
        | zero => simp [rsmulXPow_zero_left]
        | succ t iht => rw [Finset.sum_range_succ, add_rsmulXPow, iht, Finset.sum_range_succ]
      rw [hlin]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [rsmulXPow_add, Function.iterate_succ_apply, Nat.add_comm]

/-- Right action of `SkewOrePoly R σ δ` on `InversePolyModule R M`:
`f · (∑_j r_j x^j) = ∑_j (f · C r_j) · X^j`. -/
noncomputable def rsmulA (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (f : InversePolyModule R M) (p : SkewOrePoly R σ δ) : InversePolyModule R M :=
  p.toFinsupp.sum fun j r ↦ rsmulXPow (rsmulR σ δ f r) j

lemma rsmulA_zero_right (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) (f : InversePolyModule R M) :
    rsmulA σ δ f 0 = 0 := by
  have h0 : (0 : SkewOrePoly R σ δ).toFinsupp = 0 := rfl
  simp [rsmulA, h0]

lemma rsmulA_zero_left (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) (p : SkewOrePoly R σ δ) :
    rsmulA σ δ (0 : InversePolyModule R M) p = 0 := by
  simp only [rsmulA, Finsupp.sum, rsmulR_zero_left, rsmulXPow_zero_left, Finset.sum_const_zero]

lemma add_rsmulA (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (f g : InversePolyModule R M) (p : SkewOrePoly R σ δ) :
    rsmulA σ δ (f + g) p = rsmulA σ δ f p + rsmulA σ δ g p := by
  simp only [rsmulA, add_rsmulR, add_rsmulXPow]
  exact Finsupp.sum_add

lemma rsmulA_add (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (f : InversePolyModule R M) (p q : SkewOrePoly R σ δ) :
    rsmulA σ δ f (p + q) = rsmulA σ δ f p + rsmulA σ δ f q := by
  simp only [rsmulA]
  exact Finsupp.sum_add_index' (fun _ ↦ by rw [rsmulR_zero_right, rsmulXPow_zero_left])
    (fun _ _ _ ↦ by rw [rsmulR_add, add_rsmulXPow])

lemma rsmulA_monomial (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (f : InversePolyModule R M) (j : ℕ) (r : R) :
    rsmulA σ δ f (SkewOrePoly.monomial j r) = rsmulXPow (rsmulR σ δ f r) j := by
  rw [rsmulA, SkewOrePoly.monomial_def]
  exact Finsupp.sum_single_index (by rw [rsmulR_zero_right, rsmulXPow_zero_left])

lemma rsmulA_C (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (f : InversePolyModule R M) (r : R) :
    rsmulA σ δ f (SkewOrePoly.C r) = rsmulR σ δ f r := by
  rw [SkewOrePoly.C_def, rsmulA_monomial, rsmulXPow_zero_right]

lemma rsmulA_X_pow (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (f : InversePolyModule R M) (j : ℕ) :
    rsmulA σ δ f (SkewOrePoly.monomial j 1) = rsmulXPow f j := by
  rw [rsmulA_monomial, rsmulR_one_right]

lemma rsmulA_shiftX (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (f : InversePolyModule R M) (p : SkewOrePoly R σ δ) :
    rsmulA σ δ f (SkewOrePoly.shiftX p) = rsmulXPow (rsmulA σ δ f p) 1 := by
  rw [← SkewOrePoly.sum_monomial_eq p]
  induction p.toFinsupp.support using Finset.induction_on with
  | empty => simp [SkewOrePoly.shiftX_zero, rsmulA_zero_right, rsmulXPow_zero_left]
  | insert j _ hj ih =>
    rw [Finset.sum_insert hj, SkewOrePoly.shiftX_add, rsmulA_add, rsmulA_add, add_rsmulXPow, ih,
      SkewOrePoly.shiftX_monomial, rsmulA_monomial, rsmulA_monomial, rsmulXPow_add]

lemma rsmulA_mulX (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (f : InversePolyModule R M) (p : SkewOrePoly R σ δ) :
    rsmulA σ δ f (SkewOrePoly.mulX hδ p) = rsmulA σ δ (rsmulXPow f 1) p := by
  rw [← SkewOrePoly.sum_monomial_eq p]
  induction p.toFinsupp.support using Finset.induction_on with
  | empty => simp [SkewOrePoly.mulX_zero, rsmulA_zero_right]
  | insert j _ hj ih =>
    rw [Finset.sum_insert hj, SkewOrePoly.mulX_add, rsmulA_add, rsmulA_add, ih]
    congr 1
    let r := p.coeff j
    rw [SkewOrePoly.mulX_monomial, rsmulA_monomial, rsmulX_rsmulR_eq_sum σ δ hδ
      (nilIndex hδ r) f r (le_refl _), SkewOrePoly.mulXMonomial_def]
    have hsum_eq : ∀ n : ℕ,
        rsmulA σ δ f (∑ i ∈ Finset.range n,
          SkewOrePoly.monomial (i + 1 + j) (σ ((δ^[i]) r))) =
        rsmulXPow (∑ i ∈ Finset.range n,
          rsmulXPow (rsmulR σ δ f (σ ((δ^[i]) r))) (i + 1)) j := by
      intro n
      induction n with
      | zero =>
        rw [Finset.sum_range_zero, Finset.sum_range_zero, rsmulA_zero_right]
        symm
        exact rsmulXPow_zero_left j
      | succ t iht =>
        rw [Finset.sum_range_succ, rsmulA_add, iht, rsmulA_monomial, Finset.sum_range_succ,
          add_rsmulXPow, rsmulXPow_add]
    exact hsum_eq (nilIndex hδ r)

lemma rsmulA_mulXPow (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (k : ℕ) (f : InversePolyModule R M) (p : SkewOrePoly R σ δ) :
    rsmulA σ δ f (SkewOrePoly.mulXPow hδ k p) = rsmulA σ δ (rsmulXPow f k) p := by
  induction k generalizing f with
  | zero => rw [SkewOrePoly.mulXPow_zero, rsmulXPow_zero_right]
  | succ k ih =>
    rw [SkewOrePoly.mulXPow_succ, rsmulA_mulX, ih, rsmulXPow_add, Nat.add_comm]

lemma rsmulA_lsmul (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hcompat : IsSkewOreCompatible σ δ)
    (r : R) (f : InversePolyModule R M) (p : SkewOrePoly R σ δ) :
    rsmulA σ δ f (SkewOrePoly.lsmul r p) = rsmulA σ δ (rsmulR σ δ f r) p := by
  rw [← SkewOrePoly.sum_monomial_eq p]
  induction p.toFinsupp.support using Finset.induction_on with
  | empty => simp [SkewOrePoly.lsmul_zero_right, rsmulA_zero_right]
  | insert j _ hj ih =>
    rw [Finset.sum_insert hj, SkewOrePoly.lsmul_add_right, rsmulA_add, rsmulA_add, ih,
      SkewOrePoly.lsmul_monomial, rsmulA_monomial, rsmulA_monomial,
      rsmulR_mul σ δ hcompat]

lemma rsmulA_mul (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (f : InversePolyModule R M) (p q : SkewOrePoly R σ δ) :
    rsmulA σ δ f (SkewOrePoly.mul hδ p q) = rsmulA σ δ (rsmulA σ δ f p) q := by
  rw [← SkewOrePoly.sum_monomial_eq p]
  induction p.toFinsupp.support using Finset.induction_on with
  | empty => simp [SkewOrePoly.mul_zero_left, rsmulA_zero_right, rsmulA_zero_left]
  | insert j _ hj ih =>
    rw [Finset.sum_insert hj, SkewOrePoly.add_mul_left, rsmulA_add, rsmulA_add, add_rsmulA, ih,
      SkewOrePoly.monomial_mul, rsmulA_lsmul σ δ hcompat, rsmulA_mulXPow σ δ hδ, rsmulA_monomial]

/-- Right `SkewOrePoly R σ δ`-module structure on `InversePolyModule R M`
(`\eqref{eqn:(3.1)}`–`\eqref{eqn:(3.2)}`). -/
@[instance_reducible]
noncomputable def moduleOpSkewOre (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    Module (SkewOrePoly R σ δ)ᵐᵒᵖ (InversePolyModule R M) :=
  let _ := SkewOrePoly.ringInstance hδ hcompat
  { smul a f := rsmulA σ δ f (unop a)
    one_smul f := by
      change rsmulA σ δ f (SkewOrePoly.C 1) = f
      rw [rsmulA_C, rsmulR_one_right]
    mul_smul a b f := by exact rsmulA_mul σ δ hδ hcompat f (unop b) (unop a)
    smul_zero a := by exact rsmulA_zero_left σ δ (unop a)
    smul_add a f g := by exact add_rsmulA σ δ f g (unop a)
    add_smul a b f := by exact rsmulA_add σ δ f (unop a) (unop b)
    zero_smul f := by exact rsmulA_zero_right σ δ f }

/-- Display `\eqref{eqn:(3.1)}`: `(m x^{-1}) · C r = (m · σ'(r)) x^{-1} + (m · δ'(r)) x^0`. -/
theorem monomial_one_rsmul_C (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ) (m : M) (r : R) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    rsmul (monomial 1 m : InversePolyModule R M) (SkewOrePoly.C (σ := σ) (δ := δ) r) =
      monomial 1 (rsmul m (invSigma σ r)) + monomial 0 (rsmul m (invDelta σ δ r)) := by
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  change rsmulA σ δ (monomial 1 m) (SkewOrePoly.C (σ := σ) (δ := δ) r) = _
  rw [rsmulA_C, monomial_rsmulR, Finset.sum_range_succ, Finset.sum_range_one]
  simp [wordSum_diag, wordSum_zero_col, add_comm]

/-- Display `\eqref{eqn:(3.2)}`:
`(m x^{-i}) · X^j = m x^{-(i - j)}` if `j ≤ i` and `0` otherwise. -/
theorem monomial_rsmul_X_pow (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ) (i j : ℕ) (m : M) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    rsmul (monomial i m : InversePolyModule R M)
        (SkewOrePoly.monomial (σ := σ) (δ := δ) j (1 : R)) =
      if j ≤ i then monomial (i - j) m else 0 := by
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  change rsmulA σ δ (monomial i m) (SkewOrePoly.monomial (σ := σ) (δ := δ) j (1 : R)) = _
  rw [rsmulA_X_pow, monomial_rsmulXPow]

/-- Specialization when `δ = 0` (Section 3, line 221):
`(m x^{-i}) · (r x^j) = (m · σ'^[i](r)) x^{-(i - j)}` for `j ≤ i` and `0` otherwise. -/
theorem monomial_rsmul_delta_eq_zero (σ : R ≃+* R) (i j : ℕ) (m : M) (r : R) :
    let _ := @SkewOrePoly.ringInstance R _ σ
      (0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
      (fun _ ↦ ⟨1, le_rfl, rfl⟩) (isSkewOreCompatible_of_delta_eq_zero σ)
    let _ := @moduleOpSkewOre R M _ _ _ σ
      (0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
      (fun _ ↦ ⟨1, le_rfl, rfl⟩) (isSkewOreCompatible_of_delta_eq_zero σ)
    rsmul (monomial i m : InversePolyModule R M)
        (SkewOrePoly.monomial (σ := σ)
          (δ := (0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)) j r) =
      if j ≤ i then monomial (i - j) (rsmul m ((invSigma σ)^[i] r)) else 0 := by
  let hδ0 : IsLocallyNilpotent (0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) :=
    fun _ ↦ ⟨1, le_rfl, rfl⟩
  let hcomp0 := isSkewOreCompatible_of_delta_eq_zero σ
  let _ := @SkewOrePoly.ringInstance R _ σ 0 hδ0 hcomp0
  let _ := @moduleOpSkewOre R M _ _ _ σ 0 hδ0 hcomp0
  change rsmulA σ 0 (monomial i m)
    (SkewOrePoly.monomial (σ := σ)
      (δ := (0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)) j r) = _
  rw [rsmulA_monomial, monomial_rsmulR, Finset.sum_range_succ]
  have hlow : ∑ u ∈ Finset.range i,
      (monomial u (rsmul m (wordSum σ 0 i u r)) : InversePolyModule R M) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hui : u < i := Finset.mem_range.mp hu
    have hw0 : ∀ a b : ℕ, b < a → wordSum σ 0 a b r = 0 := by
      intro a
      induction a with
      | zero => intro b hb; omega
      | succ a iha =>
        intro b hb
        cases b with
        | zero =>
          simp only [wordSum_succ_zero]
          change -(0 : R → R) (σ.symm (wordSum σ 0 a 0 r)) = 0
          simp
        | succ b =>
          rw [wordSum_succ_succ, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
            AddMonoidHom.comp_apply, iha b (by omega), map_zero, zero_add]
          simp only [invDelta_apply]
          change -(0 : R → R) (σ.symm (wordSum σ 0 a (b + 1) r)) = 0
          simp
    rw [hw0 i u hui, rsmul_zero, monomial_zero_right]
  rw [hlow, zero_add, wordSum_diag, monomial_rsmulXPow]
  rfl

end RightAModule

/-! ### 3. Submodule lift $N[x^{-1}]_A$, degree filtration, and quotients -/

section SubmodulesAndQuotients

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- The `R`-submodule `N[x^{-1}]_R` of `M[x^{-1}]_R` consisting of inverse polynomials with all
coefficients in `N`. -/
noncomputable def inversePolySubmoduleR (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hcompat : IsSkewOreCompatible σ δ) (N : Submodule Rᵐᵒᵖ M) :
    let _ := moduleOpR (M := M) σ δ hcompat
    Submodule Rᵐᵒᵖ (InversePolyModule R M) :=
  let _ := moduleOpR (M := M) σ δ hcompat
  { carrier := {f : InversePolyModule R M | ∀ i : ℕ, f.coeff i ∈ N}
    zero_mem' _ := by simp [N.zero_mem]
    add_mem' {f g} hf hg i := by
      change (f + g).coeff i ∈ N
      rw [coeff_add]
      exact N.add_mem (hf i) (hg i)
    smul_mem' r {f} hf i := by
      change (rsmulR σ δ f (unop r)).coeff i ∈ N
      rw [← sum_monomial_eq f]
      induction f.toFinsupp.support using Finset.induction_on with
      | empty => simp [rsmulR_zero_left, N.zero_mem]
      | insert k _ hk ih =>
        rw [Finset.sum_insert hk, add_rsmulR, coeff_add]
        refine N.add_mem ?_ ih
        rw [monomial_rsmulR, coeff_sum]
        refine N.sum_mem fun u _ ↦ ?_
        classical
        simp only [coeff_monomial]
        split_ifs
        · exact N.smul_mem (op (wordSum σ δ k u (unop r))) (hf k)
        · exact N.zero_mem }

/-- For any `R`-submodule `N` of `M`, `N[x^{-1}]_A` is an `A`-submodule of `M[x^{-1}]_A`
(used in Lemma 3.1, Lemma 3.2, and Lemma 4.3). -/
noncomputable def inversePolySubmodule (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (N : Submodule Rᵐᵒᵖ M) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    Submodule (SkewOrePoly R σ δ)ᵐᵒᵖ (InversePolyModule R M) :=
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  { carrier := {f : InversePolyModule R M | ∀ i : ℕ, f.coeff i ∈ N}
    zero_mem' _ := by simp [N.zero_mem]
    add_mem' {f g} hf hg i := by
      change (f + g).coeff i ∈ N
      rw [coeff_add]
      exact N.add_mem (hf i) (hg i)
    smul_mem' a {f} hf i := by
      change (rsmulA σ δ f (unop a)).coeff i ∈ N
      rw [← SkewOrePoly.sum_monomial_eq (unop a)]
      induction (unop a).toFinsupp.support using Finset.induction_on with
      | empty => simp [rsmulA_zero_right, N.zero_mem]
      | insert j _ hj ih =>
        rw [Finset.sum_insert hj, rsmulA_add, coeff_add]
        refine N.add_mem ?_ ih
        rw [rsmulA_monomial]
        let g := rsmulR σ δ f ((unop a).coeff j)
        have hg : ∀ d : ℕ, g.coeff d ∈ N := by
          let _ := moduleOpR (M := M) σ δ hcompat
          exact (inversePolySubmoduleR σ δ hcompat N).smul_mem (op ((unop a).coeff j)) hf
        change (rsmulXPow g j).coeff i ∈ N
        rw [← sum_monomial_eq g]
        induction g.toFinsupp.support using Finset.induction_on with
        | empty => simp [rsmulXPow_zero_left, N.zero_mem]
        | insert k _ hk' ih' =>
          rw [Finset.sum_insert hk', add_rsmulXPow, coeff_add]
          refine N.add_mem ?_ ih'
          simp only [monomial_rsmulXPow]
          split_ifs
          · classical
            simp only [coeff_monomial]
            split_ifs
            · exact hg k
            · exact N.zero_mem
          · simp [N.zero_mem] }

lemma mem_inversePolySubmodule_iff (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (N : Submodule Rᵐᵒᵖ M) (f : InversePolyModule R M) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    f ∈ inversePolySubmodule (M := M) σ δ hδ hcompat N ↔ ∀ i : ℕ, f.coeff i ∈ N :=
  Iff.rfl

lemma monomial_mem_inversePolySubmodule_iff (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (N : Submodule Rᵐᵒᵖ M) (k : ℕ) (m : M) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    (monomial k m : InversePolyModule R M) ∈ inversePolySubmodule (M := M) σ δ hδ hcompat N ↔
      m ∈ N := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  change (∀ i : ℕ, (monomial k m : InversePolyModule R M).coeff i ∈ N) ↔ m ∈ N
  refine ⟨fun h ↦ by simpa [coeff_monomial_self] using h k, fun hm i ↦ ?_⟩
  classical
  simp only [coeff_monomial]
  split_ifs
  · exact hm
  · exact N.zero_mem

/-- The `R`-submodule `M_{\le d}` of inverse polynomials of degree at most `d`. -/
noncomputable def truncSubmodule (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hcompat : IsSkewOreCompatible σ δ) (d : ℕ) :
    let _ := moduleOpR (M := M) σ δ hcompat
    Submodule Rᵐᵒᵖ (InversePolyModule R M) :=
  let _ := moduleOpR (M := M) σ δ hcompat
  { carrier := {f : InversePolyModule R M | ∀ i : ℕ, d < i → f.coeff i = 0}
    zero_mem' _ _ := by simp
    add_mem' {f g} hf hg i hi := by
      change (f + g).coeff i = 0
      rw [coeff_add, hf i hi, hg i hi, add_zero]
    smul_mem' r {f} hf i hi := by
      change (rsmulR σ δ f (unop r)).coeff i = 0
      rw [← sum_monomial_eq f]
      induction f.toFinsupp.support using Finset.induction_on with
      | empty => simp [rsmulR_zero_left]
      | insert k _ hk ih =>
        rw [Finset.sum_insert hk, add_rsmulR, coeff_add, ih, add_zero]
        by_cases hkd : k ≤ d
        · rw [monomial_rsmulR, coeff_sum]
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          have huk : u ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
          have hui : u ≠ i := by omega
          classical simp [coeff_monomial, hui]
        · have hfk0 : f.coeff k = 0 := hf k (Nat.not_le.mp hkd)
          have hmon0 : (monomial k (f.coeff k) : InversePolyModule R M) = 0 := by
            rw [hfk0, monomial_zero_right]
          rw [hmon0, rsmulR_zero_left]
          simp }

/-- Coefficientwise quotient map `M[x^{-1}]_A → (M ⧸ N)[x^{-1}]_A`. -/
noncomputable def mkQHom (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (N : Submodule Rᵐᵒᵖ M) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    let _ := moduleOpSkewOre (M := M ⧸ N) σ δ hδ hcompat
    InversePolyModule R M →ₗ[(SkewOrePoly R σ δ)ᵐᵒᵖ] InversePolyModule R (M ⧸ N) :=
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  let _ := moduleOpSkewOre (M := M ⧸ N) σ δ hδ hcompat
  { toFun f :=
      ⟨f.toFinsupp.mapRange (Submodule.Quotient.mk (p := N)) (Submodule.Quotient.mk_zero N)⟩
    map_add' f g := by ext i; simp
    map_smul' a f := by
      change (⟨(rsmulA σ δ f (unop a)).toFinsupp.mapRange
          (Submodule.Quotient.mk (p := N)) (Submodule.Quotient.mk_zero N)⟩ :
          InversePolyModule R (M ⧸ N)) =
        rsmulA σ δ ⟨f.toFinsupp.mapRange
          (Submodule.Quotient.mk (p := N)) (Submodule.Quotient.mk_zero N)⟩ (unop a)
      rw [← SkewOrePoly.sum_monomial_eq (unop a)]
      induction (unop a).toFinsupp.support using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, rsmulA_zero_right, rsmulA_zero_right]
        ext i; simp
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, rsmulA_add, rsmulA_add]
        have hadd : (⟨(rsmulA σ δ f (SkewOrePoly.monomial j ((unop a).coeff j)) +
            rsmulA σ δ f (∑ x ∈ s, SkewOrePoly.monomial x ((unop a).coeff x))).toFinsupp.mapRange
              (Submodule.Quotient.mk (p := N)) (Submodule.Quotient.mk_zero N)⟩ :
              InversePolyModule R (M ⧸ N)) =
            ⟨(rsmulA σ δ f (SkewOrePoly.monomial j ((unop a).coeff j))).toFinsupp.mapRange
              (Submodule.Quotient.mk (p := N)) (Submodule.Quotient.mk_zero N)⟩ +
            ⟨(rsmulA σ δ f (∑ x ∈ s, SkewOrePoly.monomial x ((unop a).coeff x))).toFinsupp.mapRange
              (Submodule.Quotient.mk (p := N)) (Submodule.Quotient.mk_zero N)⟩ := by ext i; simp
        rw [hadd, ih]
        congr 1
        rw [rsmulA_monomial, rsmulA_monomial]
        let r := (unop a).coeff j
        rw [← sum_monomial_eq f]
        induction f.toFinsupp.support using Finset.induction_on with
        | empty =>
          rw [Finset.sum_empty, rsmulR_zero_left, rsmulXPow_zero_left]
          have h0 : (⟨(0 : InversePolyModule R M).toFinsupp.mapRange
              (Submodule.Quotient.mk (p := N)) (Submodule.Quotient.mk_zero N)⟩ :
              InversePolyModule R (M ⧸ N)) = 0 := by ext i; simp
          rw [h0, rsmulR_zero_left, rsmulXPow_zero_left]
        | insert k s' hk' ih' =>
          rw [Finset.sum_insert hk', add_rsmulR, add_rsmulXPow]
          have hfadd : (⟨(((monomial k (f.coeff k) : InversePolyModule R M) +
              ∑ x ∈ s', (monomial x (f.coeff x) : InversePolyModule R M)).toFinsupp.mapRange
                (Submodule.Quotient.mk (p := N)) (Submodule.Quotient.mk_zero N))⟩ :
                InversePolyModule R (M ⧸ N)) =
              monomial k (Submodule.Quotient.mk (p := N) (f.coeff k)) +
              ⟨(∑ x ∈ s', (monomial x (f.coeff x) : InversePolyModule R M)).toFinsupp.mapRange
                (Submodule.Quotient.mk (p := N)) (Submodule.Quotient.mk_zero N)⟩ := by
            ext i
            by_cases hik : k = i
            · subst hik; simp [monomial]
            · simp [monomial, hik]
          rw [hfadd, add_rsmulR, add_rsmulXPow]
          have hmapadd : (⟨(rsmulXPow (rsmulR σ δ (monomial k (f.coeff k)) r) j +
              rsmulXPow (rsmulR σ δ (∑ x ∈ s', monomial x (f.coeff x)) r) j).toFinsupp.mapRange
                (Submodule.Quotient.mk (p := N)) (Submodule.Quotient.mk_zero N)⟩ :
                InversePolyModule R (M ⧸ N)) =
              ⟨(rsmulXPow (rsmulR σ δ (monomial k (f.coeff k)) r) j).toFinsupp.mapRange
                (Submodule.Quotient.mk (p := N)) (Submodule.Quotient.mk_zero N)⟩ +
              ⟨(rsmulXPow (rsmulR σ δ (∑ x ∈ s', monomial x (f.coeff x)) r) j).toFinsupp.mapRange
                (Submodule.Quotient.mk (p := N)) (Submodule.Quotient.mk_zero N)⟩ := by
            ext i; simp
          rw [hmapadd, ih']
          congr 1
          rw [monomial_rsmulR, monomial_rsmulR]
          ext i
          classical
          simp only [Finsupp.mapRange_apply]
          change Submodule.Quotient.mk (p := N)
            ((rsmulXPow (∑ u ∈ Finset.range (k + 1),
              monomial u (rsmul (f.coeff k) (wordSum σ δ k u r))) j).coeff i) =
            (rsmulXPow (∑ u ∈ Finset.range (k + 1),
              monomial u (rsmul (Submodule.Quotient.mk (p := N) (f.coeff k))
                (wordSum σ δ k u r))) j).coeff i
          have hlin : ∀ (K : ℕ) (g : ℕ → InversePolyModule R M),
              rsmulXPow (∑ u ∈ Finset.range K, g u) j =
                ∑ u ∈ Finset.range K, rsmulXPow (g u) j := by
            intro K g
            induction K with
            | zero => simp [rsmulXPow_zero_left]
            | succ t iht => rw [Finset.sum_range_succ, add_rsmulXPow, iht, Finset.sum_range_succ]
          have hlin' : ∀ (K : ℕ) (g : ℕ → InversePolyModule R (M ⧸ N)),
              rsmulXPow (∑ u ∈ Finset.range K, g u) j =
                ∑ u ∈ Finset.range K, rsmulXPow (g u) j := by
            intro K g
            induction K with
            | zero => simp [rsmulXPow_zero_left]
            | succ t iht => rw [Finset.sum_range_succ, add_rsmulXPow, iht, Finset.sum_range_succ]
          simp only [hlin, hlin', coeff_sum, ← Submodule.mkQ_apply, map_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp only [monomial_rsmulXPow]
          split_ifs
          · simp only [coeff_monomial]
            split_ifs
            · rfl
            · rfl
          · simp }

lemma mkQHom_surjective (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (N : Submodule Rᵐᵒᵖ M) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    let _ := moduleOpSkewOre (M := M ⧸ N) σ δ hδ hcompat
    Function.Surjective (mkQHom (M := M) σ δ hδ hcompat N) := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  let _ := moduleOpSkewOre (M := M ⧸ N) σ δ hδ hcompat
  classical
  intro g
  let liftElem (q : M ⧸ N) : M :=
    if q = 0 then 0 else (Submodule.Quotient.mk_surjective N q).choose
  have hlift0 : liftElem 0 = 0 := by simp [liftElem]
  have hlift_spec (q : M ⧸ N) : Submodule.Quotient.mk (p := N) (liftElem q) = q := by
    by_cases hq : q = 0
    · subst hq; simp [hlift0]
    · simp only [liftElem, hq, ↓reduceIte]
      exact (Submodule.Quotient.mk_surjective N q).choose_spec
  refine ⟨⟨g.toFinsupp.mapRange liftElem hlift0⟩, ?_⟩
  ext i
  simp [mkQHom, hlift_spec]

lemma ker_mkQHom (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (N : Submodule Rᵐᵒᵖ M) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    let _ := moduleOpSkewOre (M := M ⧸ N) σ δ hδ hcompat
    LinearMap.ker (mkQHom (M := M) σ δ hδ hcompat N) =
      inversePolySubmodule (M := M) σ δ hδ hcompat N := by
  dsimp only
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  let _ := moduleOpSkewOre (M := M ⧸ N) σ δ hδ hcompat
  ext f
  simp [LinearMap.mem_ker, mkQHom, mem_inversePolySubmodule_iff,
    InversePolyModule.ext_iff, coeff, Submodule.Quotient.mk_eq_zero]

/-- Canonical `A`-linear isomorphism `(M[x^{-1}] ⧸ N[x^{-1}]) ≃_{A^{op}} (M ⧸ N)[x^{-1}]`
used in Lemma 4.5 (`\label{AnninLemma2.9}`). -/
noncomputable def quotientEquiv (σ : R ≃+* R)
    (δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom)
    (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (N : Submodule Rᵐᵒᵖ M) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
    let _ := moduleOpSkewOre (M := M ⧸ N) σ δ hδ hcompat
    (InversePolyModule R M ⧸ inversePolySubmodule (M := M) σ δ hδ hcompat N)
      ≃ₗ[(SkewOrePoly R σ δ)ᵐᵒᵖ] InversePolyModule R (M ⧸ N) :=
  let _ := SkewOrePoly.ringInstance hδ hcompat
  let _ := moduleOpSkewOre (M := M) σ δ hδ hcompat
  let _ := moduleOpSkewOre (M := M ⧸ N) σ δ hδ hcompat
  (Submodule.quotEquivOfEq _ _ (ker_mkQHom (M := M) σ δ hδ hcompat N)).symm.trans
    (LinearMap.quotKerEquivOfSurjective (mkQHom (M := M) σ δ hδ hcompat N)
      (mkQHom_surjective (M := M) σ δ hδ hcompat N))

end SubmodulesAndQuotients

end InversePolyModule

end Papers.arxiv_2408_07073
