module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, "Toda field theories and
   Calogero models associated to infinite Weyl groups", arXiv:2409.19161 (v1),
   https://arxiv.org/abs/2409.19161, DOI: https://doi.org/10.1088/1742-6596/2912/1/012021.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.PrincipalSubalgebra
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2409_19161.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Lorentzian Toda Field Theories, Non-Integrability, and Classical Mass Spectra

Formalization of Section 1 Eq. (1) and Section 3 (with `masses.png` and `eigenv.png`) of Andreas
Fring (2024), *Toda field theories and Calogero models associated to infinite Weyl groups*
(`arXiv:2409.19161v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_19161

open scoped Matrix

/-! ### 1. Toda Lagrangian, Nondegeneracy, and Equilibrium -/

private lemma lorentzDot_nullK_eq {ℓ m : ℕ} (i : Fin m) (v : Fin (ℓ + 2 * m) → ℝ) :
    lorentzDot ℓ m (nullK ℓ m i) v = -v ⟨ℓ + 2 * i.1 + 1, by omega⟩ := by
  simp only [lorentzDot_apply, nullK_euc, nullK_even, nullK_odd, zero_mul, Finset.sum_const_zero,
    zero_sub, ite_mul, one_mul, add_zero, eq_comm (a := i), Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private lemma lorentzDot_nullKBar_eq {ℓ m : ℕ} (i : Fin m) (v : Fin (ℓ + 2 * m) → ℝ) :
    lorentzDot ℓ m (nullKBar ℓ m i) v = v ⟨ℓ + 2 * i.1, by omega⟩ := by
  simp only [lorentzDot_apply, nullKBar_euc, nullKBar_even, nullKBar_odd, zero_mul,
    Finset.sum_const_zero, zero_sub, ite_mul, zero_add, eq_comm (a := i), Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, neg_mul, one_mul, neg_neg]

/-- Nondegeneracy of `lorentzDot ℓ m` on `Fin (ℓ + 2 * m) → ℝ`. -/
theorem lorentzDot_nondegenerate (ℓ m : ℕ) {x : Fin (ℓ + 2 * m) → ℝ}
    (hx : ∀ y, lorentzDot ℓ m x y = 0) : x = 0 := by
  refine lorentzVec_ext (fun k ↦ ?_) (fun p ↦ ?_) (fun p ↦ ?_)
  · simpa [lorentzDot_apply, embedEuc_euc, embedEuc_even, embedEuc_odd, Pi.single_apply] using
      hx (embedEuc ℓ m (Pi.single k 1))
  · have h := hx (nullKBar ℓ m p); rwa [lorentzDot_comm, lorentzDot_nullKBar_eq] at h
  · have h := hx (nullK ℓ m p); rwa [lorentzDot_comm, lorentzDot_nullK_eq, neg_eq_zero] at h

/-- Continuous linear functional `y ↦ lorentzDot ℓ m v y` on `Fin (ℓ + 2 * m) → ℝ`. -/
noncomputable def lorentzDotCLM (ℓ m : ℕ) (v : Fin (ℓ + 2 * m) → ℝ) :
    (Fin (ℓ + 2 * m) → ℝ) →L[ℝ] ℝ := (lorentzDot ℓ m v).toContinuousLinearMap
@[simp] theorem lorentzDotCLM_apply (ℓ m : ℕ) (v y : Fin (ℓ + 2 * m) → ℝ) :
    lorentzDotCLM ℓ m v y = lorentzDot ℓ m v y := by rw [lorentzDotCLM]; rfl

section Toda
variable {ι : Type*} [Fintype ι] (ℓ m : ℕ) (roots : ι → Fin (ℓ + 2 * m) → ℝ) (coeff : ι → ℝ)

/-- Exponential Toda potential `∑ i, coeff i * exp (β * (roots i · φ))`. -/
noncomputable def todaPotential (β : ℝ) (phi : Fin (ℓ + 2 * m) → ℝ) : ℝ :=
  ∑ i : ι, coeff i * Real.exp (β * lorentzDot ℓ m (roots i) phi)
theorem todaPotential_def (β : ℝ) (phi : Fin (ℓ + 2 * m) → ℝ) : todaPotential ℓ m roots coeff β
    phi = ∑ i : ι, coeff i * Real.exp (β * lorentzDot ℓ m (roots i) phi) := by rw [todaPotential]

/-- Toda Lagrangian `(1/2) ∂_μ φ · ∂^μ φ - (g / β²) ∑ n_i exp(β α_i · φ)`. -/
noncomputable def todaLagrangian (g β : ℝ) (phi dphi₀ dphi₁ : Fin (ℓ + 2 * m) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (lorentzDot ℓ m dphi₀ dphi₀ - lorentzDot ℓ m dphi₁ dphi₁) -
    (g / β ^ 2) * todaPotential ℓ m roots coeff β phi
theorem todaLagrangian_def (g β : ℝ) (phi dphi₀ dphi₁ : Fin (ℓ + 2 * m) → ℝ) :
    todaLagrangian ℓ m roots coeff g β phi dphi₀ dphi₁ = (1 / 2 : ℝ) *
      (lorentzDot ℓ m dphi₀ dphi₀ - lorentzDot ℓ m dphi₁ dphi₁) -
      (g / β ^ 2) * todaPotential ℓ m roots coeff β phi := by rw [todaLagrangian]

/-- Fréchet derivative of `todaPotential` at `φ = 0`. -/
theorem hasFDerivAt_todaPotential_zero (β : ℝ) :
    HasFDerivAt (todaPotential ℓ m roots coeff β)
      (β • lorentzDotCLM ℓ m (∑ i : ι, coeff i • roots i)) 0 := by
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset ι)) ↦ by
    have hfn : (fun phi ↦ β * lorentzDot ℓ m (roots i) phi) =
        ⇑(β • lorentzDotCLM ℓ m (roots i)) := funext fun _ ↦ by simp
    have he := (hfn ▸ (β • lorentzDotCLM ℓ m (roots i)).hasFDerivAt (x := 0)).exp
    simp only [lorentzDot_zero_right, mul_zero, Real.exp_zero, one_smul] at he
    exact (by simpa [smul_smul] using he.const_mul (coeff i) : HasFDerivAt
      (fun phi ↦ coeff i * Real.exp (β * lorentzDot ℓ m (roots i) phi))
      ((coeff i * β) • lorentzDotCLM ℓ m (roots i)) 0)
  rw [show (∑ i : ι, fun phi ↦ coeff i * Real.exp (β * lorentzDot ℓ m (roots i) phi)) =
      todaPotential ℓ m roots coeff β from funext fun _ ↦ by simp [todaPotential_def]] at hsum
  convert hsum using 1; ext v
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, lorentzDotCLM_apply, smul_eq_mul,
    lorentzDot_sum_left, lorentzDot_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Fréchet derivative of `todaLagrangian` in `φ` at `φ = 0` (for fixed `dphi₀, dphi₁`). -/
theorem hasFDerivAt_todaLagrangian_zero {g β : ℝ} (hβ : β ≠ 0)
    (dphi₀ dphi₁ : Fin (ℓ + 2 * m) → ℝ) :
    HasFDerivAt (fun phi ↦ todaLagrangian ℓ m roots coeff g β phi dphi₀ dphi₁)
      (-(g / β) • lorentzDotCLM ℓ m (∑ i : ι, coeff i • roots i)) 0 := by
  have hp := (hasFDerivAt_todaPotential_zero ℓ m roots coeff β).const_mul (g / β ^ 2)
  rw [show (fun phi ↦ todaLagrangian ℓ m roots coeff g β phi dphi₀ dphi₁) = fun phi ↦
      (1 / 2 : ℝ) * (lorentzDot ℓ m dphi₀ dphi₀ - lorentzDot ℓ m dphi₁ dphi₁) -
        (g / β ^ 2) * todaPotential ℓ m roots coeff β phi
      from funext fun _ ↦ todaLagrangian_def ..]
  convert (hasFDerivAt_const (𝕜 := ℝ) _ (0 : Fin (ℓ + 2 * m) → ℝ)).sub hp using 1
  rw [zero_sub, ← neg_smul, smul_smul]; congr 1; field_simp

/-- Linear-term vanishing around `φ = 0` holds iff `∑ i, coeff i • roots i = 0`. -/
theorem todaLagrangian_linearTerm_eq_zero_iff {g β : ℝ} (hg : g ≠ 0) (hβ : β ≠ 0)
    (dphi₀ dphi₁ : Fin (ℓ + 2 * m) → ℝ) :
    fderiv ℝ (fun phi ↦ todaLagrangian ℓ m roots coeff g β phi dphi₀ dphi₁) 0 = 0 ↔
      ∑ i : ι, coeff i • roots i = 0 := by
  rw [(hasFDerivAt_todaLagrangian_zero ℓ m roots coeff hβ dphi₀ dphi₁).fderiv, smul_eq_zero,
    or_iff_right (neg_ne_zero.mpr (div_ne_zero hg hβ))]
  exact ⟨fun h ↦ lorentzDot_nondegenerate ℓ m fun y ↦ by simpa using DFunLike.congr_fun h y,
    fun hv ↦ by ext y; simp [hv]⟩

/-- Second directional derivative of `todaPotential` along `v` at `φ = 0`. -/
theorem hasDerivAt_todaPotential_dir_zero (β : ℝ) (v : Fin (ℓ + 2 * m) → ℝ) :
    HasDerivAt (fun t : ℝ ↦ deriv (fun s : ℝ ↦ todaPotential ℓ m roots coeff β (s • v)) t)
      (β ^ 2 * ∑ i : ι, coeff i * (lorentzDot ℓ m (roots i) v) ^ 2) 0 := by
  have hd : ∀ t : ℝ, deriv (fun s : ℝ ↦ todaPotential ℓ m roots coeff β (s • v)) t =
      ∑ i : ι, (coeff i * (β * lorentzDot ℓ m (roots i) v)) *
        Real.exp (t * (β * lorentzDot ℓ m (roots i) v)) := fun t ↦ by
    simpa only [todaPotential_def] using (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      ((((hasDerivAt_id' t).mul_const (β * lorentzDot ℓ m (roots i) v)).exp).const_mul
        (coeff i)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
          rw [lorentzDot_smul_right]; ring_nf) |>.congr_deriv (by ring)).deriv
  simp_rw [hd]
  refine (HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (((hasDerivAt_id' (0 : ℝ)).mul_const (β * lorentzDot ℓ m (roots i) v)).exp).const_mul
      (coeff i * (β * lorentzDot ℓ m (roots i) v))).congr_deriv ?_
  simp only [zero_mul, Real.exp_zero, one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
end Toda

/-- Finite Toda (`a = 1`) fails equilibrium; affine Toda (`a = 0`) satisfies equilibrium. -/
theorem finite_toda_equilibrium_ne_zero {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) :
    ∑ i : Fin r, (D.kacLabel i : ℝ) • D.alpha i ≠ 0 := by
  intro h; have h2 := D.theta_sq; rw [h] at h2; simp at h2
theorem affine_toda_equilibrium_eq_zero {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) :
    (1 : ℝ) • (-D.theta) + ∑ i : Fin r, (D.kacLabel i : ℝ) • D.alpha i = 0 := by
  rw [ExtendedRootDatum.theta_def, one_smul, neg_add_cancel]

/-! ### 2. Alternating `\mathring{g}_{1-2n}` and `\mathring{g}_{-2n}` Series -/

/-- Index set for `\mathring{g}_{1-2n}` (`r + 2 * n` roots). -/
inductive RingMasslessIdx (r n : ℕ) : Type
  | finite : Fin r → RingMasslessIdx r n | even : Fin n → RingMasslessIdx r n
  | odd : Fin n → RingMasslessIdx r n
  deriving DecidableEq, Repr

/-- Equivalence between `RingMasslessIdx r n` and `Fin (r + 2 * n)`. -/
def ringMasslessIdxEquivFin (r n : ℕ) : RingMasslessIdx r n ≃ Fin (r + 2 * n) where
  toFun | .finite i => ⟨i.1, by omega⟩ | .even j => ⟨r + 2 * j.1, by omega⟩
        | .odd j => ⟨r + 2 * j.1 + 1, by omega⟩
  invFun k := if h : k.1 < r then .finite ⟨k.1, h⟩
    else if (k.1 - r) % 2 = 0 then .even ⟨(k.1 - r) / 2, by omega⟩
    else .odd ⟨(k.1 - r) / 2, by omega⟩
  left_inv x := by
    cases x with
    | finite i => simp [i.isLt]
    | even j => simp [show ¬ r + 2 * j.1 < r by omega]
    | odd j => simp [show ¬ r + 2 * j.1 + 1 < r by omega,
        show (r + 2 * j.1 + 1 - r) % 2 ≠ 0 by omega, Fin.ext_iff]; omega
  right_inv k := by
    ext; by_cases h1 : k.1 < r <;> [simp [h1];
      (by_cases h2 : (k.1 - r) % 2 = 0 <;> simp [h1, h2] <;> omega)]

instance instFintypeRingMasslessIdx (r n : ℕ) : Fintype (RingMasslessIdx r n) :=
  Fintype.ofEquiv (Fin (r + 2 * n)) (ringMasslessIdxEquivFin r n).symm

/-- Decomposition of a sum over `RingMasslessIdx r n`. -/
theorem sum_ringMasslessIdx {M : Type*} [AddCommMonoid M] (r n : ℕ)
    (f : RingMasslessIdx r n → M) : (∑ x : RingMasslessIdx r n, f x) =
      (∑ i : Fin r, f (.finite i)) + ∑ j : Fin n, (f (.even j) + f (.odd j)) := by
  let e : RingMasslessIdx r n ≃ Fin r ⊕ (Fin n ⊕ Fin n) :=
    { toFun := fun | .finite i => .inl i | .even j => .inr (.inl j) | .odd j => .inr (.inr j)
      invFun := fun | .inl i => .finite i | .inr (.inl j) => .even j | .inr (.inr j) => .odd j
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun x ↦ by rcases x with i | j | j <;> rfl }
  rw [Fintype.sum_equiv e f (Sum.elim (fun i ↦ f (.finite i))
    (Sum.elim (fun j ↦ f (.even j)) (fun j ↦ f (.odd j)))) (fun x ↦ by cases x <;> rfl)]
  simp [Fintype.sum_sum_type, Finset.sum_add_distrib]

/-- Index set for `\mathring{g}_{-2n}` (`r + 2 * n + 1` roots). -/
inductive RingMassiveIdx (r n : ℕ) : Type
  | massless : RingMasslessIdx r n → RingMassiveIdx r n | top : RingMassiveIdx r n
  deriving DecidableEq, Repr

/-- Equivalence between `RingMassiveIdx r n` and `RingMasslessIdx r n ⊕ Unit`. -/
def ringMassiveIdxEquivSum (r n : ℕ) : RingMassiveIdx r n ≃ RingMasslessIdx r n ⊕ Unit where
  toFun | .massless x => .inl x | .top => .inr ()
  invFun | .inl x => .massless x | .inr () => .top
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with x | ⟨⟩ <;> rfl
instance instFintypeRingMassiveIdx (r n : ℕ) : Fintype (RingMassiveIdx r n) :=
  Fintype.ofEquiv (RingMasslessIdx r n ⊕ Unit) (ringMassiveIdxEquivSum r n).symm

/-- Decomposition of a sum over `RingMassiveIdx r n`. -/
theorem sum_ringMassiveIdx {M : Type*} [AddCommMonoid M] (r n : ℕ) (f : RingMassiveIdx r n → M) :
    (∑ x : RingMassiveIdx r n, f x) = f .top + ∑ x : RingMasslessIdx r n, f (.massless x) := by
  rw [Fintype.sum_equiv (ringMassiveIdxEquivSum r n) f
    (Sum.elim (fun x ↦ f (.massless x)) (fun _ ↦ f .top)) (fun x ↦ by cases x <;> rfl)]
  simp [Fintype.sum_sum_type, add_comm]

/-- Finite simple root `α_i`. -/
def ringAlphaFinite {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) (i : Fin r) :
    Fin (ℓ + 2 * n) → ℝ := embedEuc ℓ n (D.alpha i)
/-- Even extended root `α_{-2j}`. -/
def ringAlphaEven {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) (j : Fin n) :
    Fin (ℓ + 2 * n) → ℝ :=
  if _ : j.1 = 0 then nullK ℓ n ⟨0, j.pos⟩ - embedEuc ℓ n D.theta
  else nullK ℓ n j + nullKBar ℓ n ⟨j.1 - 1, by omega⟩
/-- Odd extended root `α_{-(2j+1)}`. -/
def ringAlphaOdd {r ℓ : ℕ} (_D : ExtendedRootDatum r ℓ) (n : ℕ) (j : Fin n) :
    Fin (ℓ + 2 * n) → ℝ := -(nullK ℓ n j + nullKBar ℓ n j)
/-- Closing massive root `α_{-2n}`. -/
def ringAlphaTop {r ℓ : ℕ} (_D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n] :
    Fin (ℓ + 2 * n) → ℝ := nullKBar ℓ n ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩

section RingSeries
variable {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ)

@[simp] theorem ringAlphaFinite_apply (i : Fin r) :
    ringAlphaFinite D n i = embedEuc ℓ n (D.alpha i) := by rw [ringAlphaFinite]
@[simp] theorem ringAlphaEven_zero [NeZero n] :
    ringAlphaEven D n 0 = nullK ℓ n 0 - embedEuc ℓ n D.theta := by rw [ringAlphaEven]; simp
@[simp] theorem ringAlphaEven_of_pos {j : Fin n} (hj : 1 ≤ j.1) :
    ringAlphaEven D n j = nullK ℓ n j + nullKBar ℓ n ⟨j.1 - 1, by omega⟩ := by
  rw [ringAlphaEven]; simp [show j.1 ≠ 0 by omega]
@[simp] theorem ringAlphaOdd_apply (j : Fin n) :
    ringAlphaOdd D n j = -(nullK ℓ n j + nullKBar ℓ n j) := by rw [ringAlphaOdd]
@[simp] theorem ringAlphaTop_apply [NeZero n] :
    ringAlphaTop D n = nullKBar ℓ n ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ := by
  rw [ringAlphaTop]

/-- Simple roots of `\mathring{g}_{1-2n}`. -/
def ringMasslessRoot : RingMasslessIdx r n → Fin (ℓ + 2 * n) → ℝ
  | .finite i => ringAlphaFinite D n i | .even j => ringAlphaEven D n j
  | .odd j => ringAlphaOdd D n j
/-- Simple roots of `\mathring{g}_{-2n}`. -/
def ringMassiveRoot [NeZero n] : RingMassiveIdx r n → Fin (ℓ + 2 * n) → ℝ
  | .massless x => ringMasslessRoot D n x | .top => ringAlphaTop D n
/-- Kac marks of `\mathring{g}_{1-2n}`. -/
def ringCoeff : RingMasslessIdx r n → ℝ
  | .finite i => D.kacLabel i | .even _ => 1 | .odd _ => 1
/-- Kac marks of `\mathring{g}_{-2n}`. -/
def ringMassiveCoeff : RingMassiveIdx r n → ℝ
  | .massless x => ringCoeff D n x | .top => 1

@[simp] theorem ringMasslessRoot_finite (i : Fin r) :
    ringMasslessRoot D n (.finite i) = ringAlphaFinite D n i := by rw [ringMasslessRoot]
@[simp] theorem ringMasslessRoot_even (j : Fin n) :
    ringMasslessRoot D n (.even j) = ringAlphaEven D n j := by rw [ringMasslessRoot]
@[simp] theorem ringMasslessRoot_odd (j : Fin n) :
    ringMasslessRoot D n (.odd j) = ringAlphaOdd D n j := by rw [ringMasslessRoot]
@[simp] theorem ringMassiveRoot_massless [NeZero n] (x : RingMasslessIdx r n) :
    ringMassiveRoot D n (.massless x) = ringMasslessRoot D n x := by rw [ringMassiveRoot]
@[simp] theorem ringMassiveRoot_top [NeZero n] :
    ringMassiveRoot D n .top = ringAlphaTop D n := by rw [ringMassiveRoot]
@[simp] theorem ringCoeff_finite (i : Fin r) :
    ringCoeff D n (.finite i) = D.kacLabel i := by rw [ringCoeff]
@[simp] theorem ringCoeff_even (j : Fin n) : ringCoeff D n (.even j) = 1 := by rw [ringCoeff]
@[simp] theorem ringCoeff_odd (j : Fin n) : ringCoeff D n (.odd j) = 1 := by rw [ringCoeff]
@[simp] theorem ringMassiveCoeff_massless (x : RingMasslessIdx r n) :
    ringMassiveCoeff D n (.massless x) = ringCoeff D n x := by rw [ringMassiveCoeff]
@[simp] theorem ringMassiveCoeff_top : ringMassiveCoeff D n .top = 1 := by rw [ringMassiveCoeff]

/-- Weighted partial sum `∑_{j=-(2m-1)}^r n_j α_j` up to step `m ≤ n`. -/
def ringPartialSum (m : ℕ) (hm : m ≤ n) : Fin (ℓ + 2 * n) → ℝ :=
  (∑ i : Fin r, (D.kacLabel i : ℝ) • ringAlphaFinite D n i) +
    ∑ j : Fin m, (ringAlphaEven D n ⟨j.1, by omega⟩ + ringAlphaOdd D n ⟨j.1, by omega⟩)
theorem ringPartialSum_def (m : ℕ) (hm : m ≤ n) : ringPartialSum D n m hm =
    (∑ i : Fin r, (D.kacLabel i : ℝ) • ringAlphaFinite D n i) +
      ∑ j : Fin m, (ringAlphaEven D n ⟨j.1, by omega⟩ + ringAlphaOdd D n ⟨j.1, by omega⟩) := by
  rw [ringPartialSum]

/-- Telescoping evaluation: `ringPartialSum D n m` equals `θ` (`m = 0`) and `-\bar{k}_{m-1}`. -/
theorem ringPartialSum_eq (m : ℕ) (hm : m ≤ n) : ringPartialSum D n m hm =
    if _ : m = 0 then embedEuc ℓ n D.theta else -nullKBar ℓ n ⟨m - 1, by omega⟩ := by
  induction m with
  | zero => simp [ringPartialSum_def, ExtendedRootDatum.theta_def, map_sum, map_smul]
  | succ m ih =>
    rw [ringPartialSum_def, Fin.sum_univ_castSucc, ← add_assoc]
    change ringPartialSum D n m (Nat.le_of_lt hm) + _ = _
    rw [ih (Nat.le_of_lt hm)]
    by_cases hm0 : m = 0
    · subst hm0; have : NeZero n := ⟨by omega⟩
      simp only [↓reduceDIte, Fin.val_last, Nat.succ_ne_zero, Nat.add_sub_cancel]
      rw [show (⟨0, hm⟩ : Fin n) = 0 from rfl, ringAlphaEven_zero, ringAlphaOdd_apply]; abel
    · simp only [hm0, ↓reduceDIte, Fin.val_last, Nat.succ_ne_zero, Nat.add_sub_cancel]
      rw [ringAlphaEven_of_pos D n (Nat.pos_of_ne_zero hm0), ringAlphaOdd_apply]; abel

/-- Inductive even root identity `α_{-2j} = k_{j+1} - ∑_{m=-(2j-1)}^r n_m α_m`. -/
theorem ringAlphaEven_eq_sub_partialSum (j : Fin n) :
    ringAlphaEven D n j = nullK ℓ n j - ringPartialSum D n j.1 (Nat.le_of_lt j.isLt) := by
  rw [ringPartialSum_eq]
  by_cases hj : j.1 = 0
  · have : NeZero n := ⟨by omega⟩; have hj0 : j = 0 := Fin.ext hj; subst hj0; simp
  · simp [hj, ringAlphaEven_of_pos D n (Nat.pos_of_ne_zero hj), sub_neg_eq_add]

/-- Closing massive root `α_{-2n} = - ∑_{j=-(2n-1)}^r n_j α_j`. -/
theorem ringAlphaTop_eq_neg_partialSum [NeZero n] :
    ringAlphaTop D n = -ringPartialSum D n n le_rfl := by
  simp [ringPartialSum_eq, NeZero.ne n, ringAlphaTop_apply]

/-- Balancing equilibrium `∑ n_j α_j = 0` for `\mathring{g}_{-2n}`. -/
theorem ringMassive_equilibrium_eq_zero [NeZero n] :
    ∑ x : RingMassiveIdx r n, ringMassiveCoeff D n x • ringMassiveRoot D n x = 0 := by
  rw [sum_ringMassiveIdx, ringMassiveCoeff_top, one_smul, ringMassiveRoot_top,
    ringAlphaTop_eq_neg_partialSum, neg_add_eq_zero]
  simp only [ringMassiveCoeff_massless, ringMassiveRoot_massless, sum_ringMasslessIdx,
    ringCoeff_finite, ringCoeff_even, ringCoeff_odd, one_smul, ringMasslessRoot_finite,
    ringMasslessRoot_even, ringMasslessRoot_odd]; rw [ringPartialSum_def]

/-- Non-vanishing root-sum excess for `\mathring{g}_{1-2n}`. -/
theorem ringMassless_equilibrium_ne_zero [NeZero n] :
    ∑ x : RingMasslessIdx r n, ringCoeff D n x • ringMasslessRoot D n x =
        -nullKBar ℓ n ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ ∧
      ∑ x : RingMasslessIdx r n, ringCoeff D n x • ringMasslessRoot D n x ≠ 0 := by
  have hsum : ∑ x : RingMasslessIdx r n, ringCoeff D n x • ringMasslessRoot D n x =
      -nullKBar ℓ n ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩ := by
    rw [sum_ringMasslessIdx]
    simp only [ringCoeff_finite, ringCoeff_even, ringCoeff_odd, one_smul, ringMasslessRoot_finite,
      ringMasslessRoot_even, ringMasslessRoot_odd, ← ringPartialSum_def D n n le_rfl,
      ringPartialSum_eq, NeZero.ne n, ↓reduceDIte]
  refine ⟨hsum, fun hz ↦ ?_⟩
  rw [hsum, neg_eq_zero] at hz
  have hc := congrFun hz ⟨ℓ + 2 * (n - 1) + 1, by have := NeZero.pos n; omega⟩
  simp [nullKBar_apply] at hc

/-- Gram / extended Cartan matrix of `\mathring{g}_{1-2n}`. -/
def ringMasslessGram (x y : RingMasslessIdx r n) : ℝ :=
  lorentzDot ℓ n (ringMasslessRoot D n x) (ringMasslessRoot D n y)
/-- Gram / extended Cartan matrix of `\mathring{g}_{-2n}`. -/
def ringMassiveGram [NeZero n] (x y : RingMassiveIdx r n) : ℝ :=
  lorentzDot ℓ n (ringMassiveRoot D n x) (ringMassiveRoot D n y)
theorem ringMasslessGram_apply (x y : RingMasslessIdx r n) : ringMasslessGram D n x y =
    lorentzDot ℓ n (ringMasslessRoot D n x) (ringMasslessRoot D n y) := by rw [ringMasslessGram]
theorem ringMassiveGram_apply [NeZero n] (x y : RingMassiveIdx r n) : ringMassiveGram D n x y =
    lorentzDot ℓ n (ringMassiveRoot D n x) (ringMassiveRoot D n y) := by rw [ringMassiveGram]
theorem ringMasslessGram_comm (x y : RingMasslessIdx r n) :
    ringMasslessGram D n x y = ringMasslessGram D n y x := lorentzDot_comm ..
theorem ringMassiveGram_comm [NeZero n] (x y : RingMassiveIdx r n) :
    ringMassiveGram D n x y = ringMassiveGram D n y x := lorentzDot_comm ..
@[simp] theorem ringMassiveGram_massless [NeZero n] (x y : RingMasslessIdx r n) :
    ringMassiveGram D n (.massless x) (.massless y) = ringMasslessGram D n x y := by
  simp [ringMassiveGram_apply, ringMasslessGram_apply]
@[simp] theorem ringMasslessGram_finite_finite (i j : Fin r) :
    ringMasslessGram D n (.finite i) (.finite j) = eucDot ℓ (D.alpha i) (D.alpha j) := by
  simp [ringMasslessGram_apply]
@[simp] theorem ringMasslessGram_finite_even_zero [NeZero n] (i : Fin r) :
    ringMasslessGram D n (.finite i) (.even 0) = -eucDot ℓ (D.alpha i) D.theta := by
  simp [ringMasslessGram_apply]
@[simp] theorem ringMasslessGram_finite_even_pos (i : Fin r) {j : Fin n} (hj : 1 ≤ j.1) :
    ringMasslessGram D n (.finite i) (.even j) = 0 := by
  simp [ringMasslessGram_apply, ringAlphaEven_of_pos D n hj]
@[simp] theorem ringMasslessGram_finite_odd (i : Fin r) (j : Fin n) :
    ringMasslessGram D n (.finite i) (.odd j) = 0 := by simp [ringMasslessGram_apply]
@[simp] theorem ringMasslessGram_even_zero_self [NeZero n] :
    ringMasslessGram D n (.even 0) (.even 0) = 2 := by simp [ringMasslessGram_apply]
@[simp] theorem ringMasslessGram_even_pos_self {j : Fin n} (hj : 1 ≤ j.1) :
    ringMasslessGram D n (.even j) (.even j) = 0 := by
  have hne : j ≠ ⟨j.1 - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [ringMasslessGram_apply, ringAlphaEven_of_pos D n hj, hne, hne.symm]
@[simp] theorem ringMasslessGram_odd_self (j : Fin n) :
    ringMasslessGram D n (.odd j) (.odd j) = 2 := by simp [ringMasslessGram_apply]; ring

private lemma ringAlphaEven_eq (j : Fin n) : ringAlphaEven D n j =
    (if j.1 = 0 then -embedEuc ℓ n D.theta else nullKBar ℓ n ⟨j.1 - 1, by omega⟩) +
      nullK ℓ n j := by
  by_cases hj : j.1 = 0
  · have : NeZero n := ⟨by have := j.pos; omega⟩; have hj0 : j = 0 := Fin.ext hj
    subst hj0; simp [sub_eq_neg_add]
  · simp [hj, ringAlphaEven_of_pos D n (Nat.pos_of_ne_zero hj), add_comm]

theorem ringMasslessGram_even_even (j k : Fin n) :
    ringMasslessGram D n (.even j) (.even k) =
      if j.1 = 0 ∧ k.1 = 0 then 2 else if j.1 + 1 = k.1 ∨ k.1 + 1 = j.1 then 1 else 0 := by
  rw [ringMasslessGram_apply, ringMasslessRoot_even, ringMasslessRoot_even,
    ringAlphaEven_eq, ringAlphaEven_eq]
  by_cases hj : j.1 = 0 <;> by_cases hk : k.1 = 0 <;>
    simp only [hj, hk, ↓reduceIte, lorentzDot_add_left, lorentzDot_add_right, lorentzDot_neg_left,
      lorentzDot_neg_right, lorentzDot_eq_euclidean, ExtendedRootDatum.eucDot_theta_theta,
      lorentzDot_embedEuc_nullK, lorentzDot_nullK_embedEuc, lorentzDot_embedEuc_nullKBar,
      lorentzDot_nullKBar_embedEuc, lorentzDot_nullK_nullK, lorentzDot_nullKBar_nullKBar,
      lorentzDot_nullKBar_nullK, lorentzDot_nullK_nullKBar, Fin.ext_iff, neg_zero, add_zero,
      zero_add, neg_neg] <;>
    split_ifs <;> first | (norm_num; done) | omega | simp_all

theorem ringMasslessGram_even_odd (j k : Fin n) :
    ringMasslessGram D n (.even j) (.odd k) = if k = j ∨ k.1 + 1 = j.1 then -1 else 0 := by
  rw [ringMasslessGram_apply, ringMasslessRoot_even, ringMasslessRoot_odd,
    ringAlphaEven_eq, ringAlphaOdd_apply]
  by_cases hj : j.1 = 0 <;>
    simp only [hj, ↓reduceIte, lorentzDot_add_left, lorentzDot_add_right, lorentzDot_neg_left,
      lorentzDot_neg_right, lorentzDot_embedEuc_nullK, lorentzDot_embedEuc_nullKBar,
      lorentzDot_nullK_nullK, lorentzDot_nullKBar_nullKBar, lorentzDot_nullKBar_nullK,
      lorentzDot_nullK_nullKBar, Fin.ext_iff, neg_zero, add_zero, zero_add] <;>
    split_ifs <;> first | (norm_num; done) | omega | simp_all

theorem ringMasslessGram_odd_odd (j k : Fin n) :
    ringMasslessGram D n (.odd j) (.odd k) = if j = k then 2 else 0 := by
  rw [ringMasslessGram_apply, ringMasslessRoot_odd, ringMasslessRoot_odd, ringAlphaOdd_apply,
    ringAlphaOdd_apply]
  by_cases hjk : j = k <;> simp [hjk]; ring

@[simp] theorem ringMassiveGram_top_self [NeZero n] :
    ringMassiveGram D n .top .top = 0 := by simp [ringMassiveGram_apply]
@[simp] theorem ringMassiveGram_top_finite [NeZero n] (i : Fin r) :
    ringMassiveGram D n .top (.massless (.finite i)) = 0 := by simp [ringMassiveGram_apply]
theorem ringMassiveGram_top_even [NeZero n] (j : Fin n) :
    ringMassiveGram D n .top (.massless (.even j)) = if j.1 + 1 = n then 1 else 0 := by
  have hn := NeZero.pos n; have hjlt := j.isLt
  rw [ringMassiveGram_apply, ringMassiveRoot_top, ringMassiveRoot_massless, ringMasslessRoot_even,
    ringAlphaTop_apply, ringAlphaEven_eq]
  by_cases hj : j.1 = 0 <;>
    simp only [hj, ↓reduceIte, lorentzDot_add_right, lorentzDot_neg_right,
      lorentzDot_nullKBar_embedEuc, lorentzDot_nullKBar_nullKBar, lorentzDot_nullKBar_nullK,
      Fin.ext_iff, neg_zero, zero_add] <;> split_ifs <;> first | (norm_num; done) | omega
theorem ringMassiveGram_top_odd [NeZero n] (j : Fin n) :
    ringMassiveGram D n .top (.massless (.odd j)) = if j.1 + 1 = n then -1 else 0 := by
  have hn := NeZero.pos n; have hjlt := j.isLt
  rw [ringMassiveGram_apply, ringMassiveRoot_top, ringMassiveRoot_massless, ringMasslessRoot_odd,
    ringAlphaTop_apply, ringAlphaOdd_apply]
  simp only [lorentzDot_neg_right, lorentzDot_add_right, lorentzDot_nullKBar_nullK,
    lorentzDot_nullKBar_nullKBar, Fin.ext_iff, add_zero]
  split_ifs <;> first | (norm_num; done) | omega

end RingSeries

/-! ### 3. Integrability Criterion `P = 2 D K` (`eigenv.png`) -/

/-- `D`-vector `(46, 68, 91, 135, 110, 84, 57, 29)` of `E₈` satisfying `D_E8 ᵥ* K_E8 = 1`. -/
def dVecE8 : Fin 8 → ℤ := ![46, 68, 91, 135, 110, 84, 57, 29]
theorem dVecE8_def : dVecE8 = ![46, 68, 91, 135, 110, 84, 57, 29] := by rw [dVecE8]
theorem dVecE8_vecMul_cartanE8 : dVecE8 ᵥ* CartanMatrix.E 8 = 1 := by
  rw [dVecE8_def, CartanMatrix.E_eight_eq]; decide

/-- Affine `E₈` integrability matrix `P₀ = 2 D_E8 K_E8`. -/
def integrabilityMatE8 : Matrix (Fin 8) (Fin 8) ℤ :=
  2 • Matrix.diagonal dVecE8 * CartanMatrix.E 8
theorem integrabilityMatE8_def :
    integrabilityMatE8 = 2 • Matrix.diagonal dVecE8 * CartanMatrix.E 8 := by
  rw [integrabilityMatE8]
/-- `E₈` exponents `{1, 7, 11, 13, 17, 19, 23, 29}`. -/
def e8Exponents : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}

private def e8EigBasis : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 46, -299,  5635, -690,  -4186,  299,  -1911,   7774;
      68, -255, -1530, 1020, -23820,  306,   2907, -34884;
      91, -416,  3185,  -15,   5551, -637,   7644, -57967;
     135, -405, -1575,  675,   5955, -243,  -5985, 153387;
     110,  -55, -4035, -110,  23430,  187, -10285, -94622;
      84,  309, -4074, -804,   8316,  294,  11221,  31556;
      57,  570,  -912, -627, -21945, -264,  -4142,  -5681;
      29,  551,  3306,  551,   6699,   58,    551,    437]

private def e8EigScaledInv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![     1,       1,       1,       1,       1,      1,      1,      1;
       -182,    -105,    -128,     -84,     -14,    103,    280,    532;
       8085,   -1485,    2310,    -770,   -2421,  -3201,  -1056,   7524;
      -1365,    1365,     -15,     455,     -91,   -871,  -1001,   1729;
     -13923,  -53595,    9333,    6749,   32589,  15147, -58905,  35343;
       1235,     855,   -1330,    -342,     323,    665,   -880,    380;
     -11466,   11799,   23184,  -12236,  -25806,  36869, -20056,   5244;
      73515, -223155, -277095,  494247, -374187, 163415, -43355,   6555]

/-- Exact characteristic polynomial of `2 D_E8 K_E8` with eigenvalues `m(m + 1)`. -/
theorem integrabilityMatE8_charpoly :
    integrabilityMatE8.charpoly =
      ∏ m ∈ e8Exponents, (Polynomial.X - Polynomial.C ((m * (m + 1) : ℕ) : ℤ)) := by
  let s : Fin 8 → ℤ :=
    ![620, 653790, 105048150, 4932100, 3845868060, 2071482, 1071745330, 141041685428]
  let c : Fin 8 → ℤ := ![2, 56, 132, 182, 306, 380, 552, 870]
  have hm : e8EigScaledInv * e8EigBasis = Matrix.diagonal s := by decide
  have hdet : e8EigBasis.det ≠ 0 := fun hd ↦ by
    have h := congrArg Matrix.det hm
    rw [Matrix.det_mul, hd, mul_zero, Matrix.det_diagonal] at h
    exact (by decide : (∏ i : Fin 8, s i) ≠ 0) h.symm
  have heig : integrabilityMatE8 * e8EigBasis = e8EigBasis * Matrix.diagonal c := by
    rw [integrabilityMatE8_def, dVecE8_def, CartanMatrix.E_eight_eq]; decide
  rw [Matrix.charpoly_eq_of_mul_eq_mul hdet heig, Matrix.charpoly_diagonal, Fin.prod_univ_eight]
  simp [e8Exponents, c]; ring

/-- `(8 + 2n) × (8 + 2n)` Cartan/Gram matrix `G_n` of `(\mathring{E}_8)_{1-2n}`. -/
noncomputable def e8MasslessMatrix (n : ℕ) : Matrix (Fin (8 + 2 * n)) (Fin (8 + 2 * n)) ℝ :=
  Matrix.of fun i j ↦ ringMasslessGram e8RootDatum n
    ((ringMasslessIdxEquivFin 8 n).symm i) ((ringMasslessIdxEquivFin 8 n).symm j)
theorem e8MasslessMatrix_apply (n : ℕ) (i j : Fin (8 + 2 * n)) :
    e8MasslessMatrix n i j = ringMasslessGram e8RootDatum n
      ((ringMasslessIdxEquivFin 8 n).symm i) ((ringMasslessIdxEquivFin 8 n).symm j) := by
  rw [e8MasslessMatrix]; rfl

private noncomputable def e8ExtendedDIdx (n : ℕ) : RingMasslessIdx 8 n → ℝ
  | .even j => -(2 * ((n : ℝ) ^ 2 - (j.1 : ℝ) ^ 2) + 59 * ((n : ℝ) - (j.1 : ℝ)))
  | .odd j => -(2 * ((n : ℝ) ^ 2 - (j.1 : ℝ) ^ 2) + 59 * ((n : ℝ) - (j.1 : ℝ))) +
      31 + 2 * (j.1 : ℝ)
  | .finite k => (dVecE8 k : ℝ) - (2 * (n : ℝ) ^ 2 + 59 * (n : ℝ)) * (e8RootDatum.kacLabel k : ℝ)

/-- Closed-form `D`-vector of `(\mathring{E}_8)_{1-2n}` for `n ≥ 1`. -/
noncomputable def e8ExtendedDVec (n : ℕ) : Fin (8 + 2 * n) → ℝ :=
  fun i ↦ e8ExtendedDIdx n ((ringMasslessIdxEquivFin 8 n).symm i)
theorem e8ExtendedDVec_finite (n : ℕ) (k : Fin 8) :
    e8ExtendedDVec n (ringMasslessIdxEquivFin 8 n (.finite k)) =
      (dVecE8 k : ℝ) - (2 * (n : ℝ) ^ 2 + 59 * (n : ℝ)) * (e8RootDatum.kacLabel k : ℝ) := by
  rw [e8ExtendedDVec, Equiv.symm_apply_apply]; rfl
theorem e8ExtendedDVec_even (n : ℕ) (j : Fin n) :
    e8ExtendedDVec n (ringMasslessIdxEquivFin 8 n (.even j)) =
      -(2 * ((n : ℝ) ^ 2 - (j.1 : ℝ) ^ 2) + 59 * ((n : ℝ) - (j.1 : ℝ))) := by
  rw [e8ExtendedDVec, Equiv.symm_apply_apply]; rfl
theorem e8ExtendedDVec_odd (n : ℕ) (j : Fin n) :
    e8ExtendedDVec n (ringMasslessIdxEquivFin 8 n (.odd j)) =
      -(2 * ((n : ℝ) ^ 2 - (j.1 : ℝ) ^ 2) + 59 * ((n : ℝ) - (j.1 : ℝ))) + 31 + 2 * (j.1 : ℝ) := by
  rw [e8ExtendedDVec, Equiv.symm_apply_apply]; rfl

private lemma sum_fin_ite_pred {n : ℕ} (p : Fin n) (f : Fin n → ℝ) :
    (∑ j : Fin n, if j.1 + 1 = p.1 then f j else 0) =
      if h : 1 ≤ p.1 then f ⟨p.1 - 1, by omega⟩ else 0 := by
  by_cases h : 1 ≤ p.1
  · simp [h, show ∀ j : Fin n, j.1 + 1 = p.1 ↔ j = ⟨p.1 - 1, by omega⟩ from
      fun j ↦ by rw [Fin.ext_iff]; dsimp; omega]
  · simp [h, show ∀ j : Fin n, j.1 + 1 ≠ p.1 from fun j hm ↦ h (by omega)]

private lemma sum_fin_ite_succ {n : ℕ} (p : Fin n) (f : Fin n → ℝ) :
    (∑ j : Fin n, if p.1 + 1 = j.1 then f j else 0) =
      if h : p.1 + 1 < n then f ⟨p.1 + 1, h⟩ else 0 := by
  by_cases h : p.1 + 1 < n
  · simp [h, show ∀ j : Fin n, p.1 + 1 = j.1 ↔ j = ⟨p.1 + 1, h⟩ from
      fun j ↦ by rw [Fin.ext_iff]; dsimp; omega]
  · simp [h, show ∀ j : Fin n, p.1 + 1 ≠ j.1 from fun j hm ↦ h (hm ▸ j.isLt)]

/-- Exact `D ᵥ* G_n = 1` for EVERY `n ≥ 1` of `(\mathring{E}_8)_{1-2n}`. -/
theorem e8ExtendedDVec_vecMul (n : ℕ) [NeZero n] :
    e8ExtendedDVec n ᵥ* e8MasslessMatrix n = 1 := by
  ext col; obtain ⟨y, rfl⟩ := (ringMasslessIdxEquivFin 8 n).surjective col
  have hcol : (e8ExtendedDVec n ᵥ* e8MasslessMatrix n) (ringMasslessIdxEquivFin 8 n y) =
      ∑ x : RingMasslessIdx 8 n, e8ExtendedDIdx n x * ringMasslessGram e8RootDatum n x y := by
    rw [Matrix.vecMul_apply_eq_sum]
    exact Fintype.sum_equiv (ringMasslessIdxEquivFin 8 n).symm _ _ fun i ↦ by
      simp [e8ExtendedDVec, e8MasslessMatrix_apply]
  rw [hcol, Pi.one_apply, sum_ringMasslessIdx]
  cases y with
  | finite k =>
    have hkac : ∑ m : Fin 8, (e8RootDatum.kacLabel m : ℝ) * (CartanMatrix.E 8 m k : ℝ) =
        eucDot 8 (e8RootDatum.alpha k) e8RootDatum.theta := by
      rw [eucDot_comm, ExtendedRootDatum.theta_def, map_sum, LinearMap.sum_apply]
      simp [e8RootDatum_cartan_eq]
    have hdk : (∑ m : Fin 8, (dVecE8 m : ℝ) * (CartanMatrix.E 8 m k : ℝ)) = 1 := by
      have h := congr_fun dVecE8_vecMul_cartanE8 k
      rw [Matrix.vecMul_apply_eq_sum] at h; exact_mod_cast h
    have hext : (∑ j : Fin n, (e8ExtendedDIdx n (.even j) *
        ringMasslessGram e8RootDatum n (.even j) (.finite k) + e8ExtendedDIdx n (.odd j) *
        ringMasslessGram e8RootDatum n (.odd j) (.finite k))) =
        (2 * (n : ℝ) ^ 2 + 59 * (n : ℝ)) *
          eucDot 8 (e8RootDatum.alpha k) e8RootDatum.theta := by
      rw [Finset.sum_eq_single 0 (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
      · rw [ringMasslessGram_comm (x := .even 0), ringMasslessGram_comm (x := .odd 0),
          ringMasslessGram_finite_even_zero, ringMasslessGram_finite_odd]
        simp [e8ExtendedDIdx]; ring
      · rw [ringMasslessGram_comm (x := .odd j), ringMasslessGram_comm (x := .even j),
          ringMasslessGram_finite_odd, ringMasslessGram_finite_even_pos e8RootDatum n k
            (Nat.pos_of_ne_zero (fun h ↦ hj (Fin.ext h)))]
        simp
    have hfin : (∑ m : Fin 8, e8ExtendedDIdx n (.finite m) *
        ringMasslessGram e8RootDatum n (.finite m) (.finite k)) =
        1 - (2 * (n : ℝ) ^ 2 + 59 * (n : ℝ)) *
          eucDot 8 (e8RootDatum.alpha k) e8RootDatum.theta := by
      simp only [e8ExtendedDIdx, ringMasslessGram_finite_finite, e8RootDatum_cartan_eq, sub_mul,
        Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hkac, hdk]
    rw [hfin, hext, sub_add_cancel]
  | even p =>
    have hfin : (∑ m : Fin 8, e8ExtendedDIdx n (.finite m) *
        ringMasslessGram e8RootDatum n (.finite m) (.even p)) =
        if p = 0 then -29 + 2 * (2 * (n : ℝ) ^ 2 + 59 * (n : ℝ)) else 0 := by
      by_cases hp : p.1 = 0
      · have hp0 : p = 0 := Fin.ext hp; subst hp0
        have he8 : ∀ m : Fin 8, eucDot 8 (e8RootDatum.alpha m) e8RootDatum.theta =
            if m = 7 then 1 else 0 := fun m ↦ by
          fin_cases m <;> simp [eucDot_apply, e8RootDatum_alpha_def, Fin.sum_univ_eight]; norm_num
        simp only [↓reduceIte, e8ExtendedDIdx, ringMasslessGram_finite_even_zero, he8,
          Fin.sum_univ_eight, Fin.ext_iff, dVecE8_def, e8RootDatum_kacLabel]
        norm_num; ring
      · have hz := fun m ↦ ringMasslessGram_finite_even_pos e8RootDatum n m (Nat.pos_of_ne_zero hp)
        simp [show p ≠ 0 from fun h ↦ hp (congrArg Fin.val h), hz]
    have hsum_odd : (∑ j : Fin n, e8ExtendedDIdx n (.odd j) *
        ringMasslessGram e8RootDatum n (.odd j) (.even p)) = -e8ExtendedDIdx n (.odd p) -
        if hp1 : 1 ≤ p.1 then e8ExtendedDIdx n (.odd ⟨p.1 - 1, by omega⟩) else 0 := by
      have hcomm : ∀ j : Fin n, ringMasslessGram e8RootDatum n (.odd j) (.even p) =
          ringMasslessGram e8RootDatum n (.even p) (.odd j) := fun _ ↦ ringMasslessGram_comm ..
      simp_rw [hcomm, ringMasslessGram_even_odd]
      trans ∑ j : Fin n, (-(if j = p then e8ExtendedDIdx n (.odd j) else 0) -
          if j.1 + 1 = p.1 then e8ExtendedDIdx n (.odd j) else 0)
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h1 : j = p <;> by_cases h2 : j.1 + 1 = p.1 <;> simp [h1, h2]
      · simp [sum_fin_ite_pred]
    have hsum_even : (∑ j : Fin n, e8ExtendedDIdx n (.even j) *
        ringMasslessGram e8RootDatum n (.even j) (.even p)) =
        (if p = 0 then 2 * e8ExtendedDIdx n (.even 0) else 0) +
          (if hp1 : 1 ≤ p.1 then e8ExtendedDIdx n (.even ⟨p.1 - 1, by omega⟩) else 0) +
          (if hpn : p.1 + 1 < n then e8ExtendedDIdx n (.even ⟨p.1 + 1, hpn⟩) else 0) := by
      simp_rw [ringMasslessGram_even_even]
      trans ∑ j : Fin n, ((if j = 0 ∧ p = 0 then 2 * e8ExtendedDIdx n (.even j) else 0) +
          (if j.1 + 1 = p.1 then e8ExtendedDIdx n (.even j) else 0) +
          (if p.1 + 1 = j.1 then e8ExtendedDIdx n (.even j) else 0))
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h0 : j.1 = 0 ∧ p.1 = 0
        · have hjz : j = 0 := Fin.ext h0.1; have hpz : p = 0 := Fin.ext h0.2
          subst hjz; subst hpz; simp; ring
        · have hjp : ¬ (j = 0 ∧ p = 0) :=
            fun ⟨hj, hp⟩ ↦ h0 ⟨congrArg Fin.val hj, congrArg Fin.val hp⟩
          rw [ite_eq_right h0, ite_eq_right hjp]
          split_ifs <;> first | (ring; done) | omega
      · have h0 : (∑ j : Fin n, if j = 0 ∧ p = 0 then 2 * e8ExtendedDIdx n (.even j) else 0) =
            if p = 0 then 2 * e8ExtendedDIdx n (.even 0) else 0 := by
          by_cases hp0 : p = 0 <;> simp [hp0]
        simp_rw [Finset.sum_add_distrib, h0, sum_fin_ite_pred, sum_fin_ite_succ]
    rw [Finset.sum_add_distrib, hfin, hsum_even, hsum_odd]
    by_cases hp0 : p.1 = 0
    · have hpz : p = 0 := Fin.ext hp0; subst hpz
      by_cases h1n : 1 < n
      · simp [e8ExtendedDIdx, h1n]; ring
      · have hn1 : n = 1 := by have := NeZero.pos n; omega
        subst hn1; simp [e8ExtendedDIdx]; ring
    · have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero hp0
      have hcast : ((p.1 - 1 : ℕ) : ℝ) = (p.1 : ℝ) - 1 := by rw [Nat.cast_sub hp1, Nat.cast_one]
      by_cases hpn : p.1 + 1 < n
      · simp [e8ExtendedDIdx, Fin.ext_iff, hp0, hp1, hpn, hcast]; ring
      · have hn_eq : (n : ℝ) = (p.1 : ℝ) + 1 := by
          exact_mod_cast show n = p.1 + 1 by have := p.isLt; omega
        simp [e8ExtendedDIdx, Fin.ext_iff, hp0, hp1, hpn, hcast, hn_eq]; ring
  | odd p =>
    have hodd : (∑ j : Fin n, e8ExtendedDIdx n (.odd j) *
        ringMasslessGram e8RootDatum n (.odd j) (.odd p)) = 2 * e8ExtendedDIdx n (.odd p) := by
      simp_rw [ringMasslessGram_odd_odd, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ p]; simp [mul_comm]
    have heven : (∑ j : Fin n, e8ExtendedDIdx n (.even j) *
        ringMasslessGram e8RootDatum n (.even j) (.odd p)) = -e8ExtendedDIdx n (.even p) -
        if hpn : p.1 + 1 < n then e8ExtendedDIdx n (.even ⟨p.1 + 1, hpn⟩) else 0 := by
      simp_rw [ringMasslessGram_even_odd]
      trans ∑ j : Fin n, (-(if j = p then e8ExtendedDIdx n (.even j) else 0) -
          if p.1 + 1 = j.1 then e8ExtendedDIdx n (.even j) else 0)
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h1 : j = p <;> by_cases h2 : p.1 + 1 = j.1 <;> simp [h1, h2, Ne.symm]
        subst h1; omega
      · simp [sum_fin_ite_succ]
    rw [Finset.sum_add_distrib, show (∑ m : Fin 8, e8ExtendedDIdx n (.finite m) *
        ringMasslessGram e8RootDatum n (.finite m) (.odd p)) = 0 by simp, zero_add, heven, hodd]
    by_cases hpn : p.1 + 1 < n
    · simp [e8ExtendedDIdx, hpn]; ring
    · have hn_eq : (n : ℝ) = (p.1 : ℝ) + 1 := by
        exact_mod_cast show n = p.1 + 1 by have := p.isLt; omega
      simp [e8ExtendedDIdx, hpn, hn_eq]; ring

/-- Every entry of `e8ExtendedDVec n` is strictly negative (`≤ -30 < 0`) for ALL `n ≥ 1`. -/
theorem e8ExtendedDVec_neg (n : ℕ) [NeZero n] (i : Fin (8 + 2 * n)) :
    e8ExtendedDVec n i < 0 := by
  obtain ⟨x, rfl⟩ := (ringMasslessIdxEquivFin 8 n).surjective i
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  cases x with
  | finite k =>
    rw [e8ExtendedDVec_finite]; have hbase : 61 ≤ 2 * (n : ℝ) ^ 2 + 59 * (n : ℝ) := by nlinarith
    fin_cases k <;> simp [dVecE8_def, e8RootDatum_kacLabel] <;> nlinarith
  | even j =>
    rw [e8ExtendedDVec_even]; have hj : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
    have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1; nlinarith
  | odd j =>
    rw [e8ExtendedDVec_odd]; have hj : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
    have hj0 : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1; nlinarith

/-- For EVERY `n ≥ 1`, `e8MasslessMatrix n` is not positive semidefinite. -/
theorem e8MasslessMatrix_not_posSemidef (n : ℕ) [NeZero n] : ¬ (e8MasslessMatrix n).PosSemidef :=
  Matrix.not_posSemidef_of_vecMul_eq_one_of_neg (e8ExtendedDVec_vecMul n) (e8ExtendedDVec_neg n)

/-- Integrability matrix `P_n = 2 D_n G_n` for `(\mathring{E}_8)_{1-2n}` (`n ≥ 1`). -/
noncomputable def integrabilityMatE8Ext (n : ℕ) :
    Matrix (Fin (8 + 2 * n)) (Fin (8 + 2 * n)) ℝ :=
  (2 : ℝ) • Matrix.diagonal (e8ExtendedDVec n) * e8MasslessMatrix n

/-- For EVERY `n ≥ 1`, `(2 D_n G_n).trace < 0`. -/
theorem integrabilityMatE8Ext_trace_lt_zero (n : ℕ) [NeZero n] :
    (integrabilityMatE8Ext n).trace < 0 := by
  rw [integrabilityMatE8Ext, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_mul]
  have hnonpos : ∀ i : Fin (8 + 2 * n), e8ExtendedDVec n i * e8MasslessMatrix n i i ≤ 0 :=
    fun i ↦ by
      have hd := (e8ExtendedDVec_neg n i).le
      obtain ⟨x, rfl⟩ := (ringMasslessIdxEquivFin 8 n).surjective i
      rw [e8MasslessMatrix_apply, Equiv.symm_apply_apply]
      cases x with
      | finite k =>
        rw [ringMasslessGram_finite_finite, e8RootDatum_cartan_eq, CartanMatrix.E_diag]
        norm_num; nlinarith
      | even j =>
        by_cases hj : j.1 = 0
        · have hj0 : j = 0 := Fin.ext hj; subst hj0
          rw [ringMasslessGram_even_zero_self]; nlinarith
        · rw [ringMasslessGram_even_pos_self e8RootDatum n (Nat.pos_of_ne_zero hj)]; simp
      | odd j => rw [ringMasslessGram_odd_self]; nlinarith
  let i0 := ringMasslessIdxEquivFin 8 n (.finite 0)
  have hi0 : e8ExtendedDVec n i0 * e8MasslessMatrix n i0 i0 < 0 := by
    have hd := e8ExtendedDVec_neg n i0
    have hG : e8MasslessMatrix n i0 i0 = 2 := by
      simp [i0, e8MasslessMatrix_apply, e8RootDatum_cartan_eq, CartanMatrix.E_diag]
    rw [hG]; linarith
  have hsum := Finset.sum_neg' (fun i _ ↦ hnonpos i) ⟨i0, Finset.mem_univ _, hi0⟩
  linarith

/-- Non-integrability for EVERY `n ≥ 1`: `2 D_n G_n` has no all-positive-integer spectrum. -/
theorem integrabilityMatE8Ext_not_pos_int_spectrum (n : ℕ) [NeZero n] :
    ¬ ∃ lam : Fin (8 + 2 * n) → ℕ, (∀ i, 0 < lam i) ∧
      (integrabilityMatE8Ext n).charpoly =
        ∏ i : Fin (8 + 2 * n), (Polynomial.X - Polynomial.C (lam i : ℝ)) := by
  rintro ⟨lam, _, hcp⟩
  have htr := Matrix.trace_eq_neg_charpoly_nextCoeff (integrabilityMatE8Ext n)
  rw [hcp, Polynomial.prod_X_sub_C_nextCoeff, neg_neg] at htr
  have hnonneg : 0 ≤ (integrabilityMatE8Ext n).trace := by
    rw [htr]; exact Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (lam i)
  exact hnonneg.not_gt (integrabilityMatE8Ext_trace_lt_zero n)

/-! ### 4. Classical Mass Hessian, `PosDef`, Trace, and `H₄` Doublet Pairing (`masses.png`) -/

private lemma sum_lorentz_split {ℓ m : ℕ} (f : Fin (ℓ + 2 * m) → ℝ) :
    (∑ i : Fin (ℓ + 2 * m), f i) = (∑ k : Fin ℓ, f ⟨k.1, by omega⟩) +
      ∑ p : Fin m, (f ⟨ℓ + 2 * p.1, by omega⟩ + f ⟨ℓ + 2 * p.1 + 1, by omega⟩) := by
  rw [← Fintype.sum_equiv (ringMasslessIdxEquivFin ℓ m) _ f fun _ ↦ rfl, sum_ringMasslessIdx]; rfl

/-- Involutive metric sign map `v ↦ η v`. -/
def lorentzSign (ℓ m : ℕ) : (Fin (ℓ + 2 * m) → ℝ) →ₗ[ℝ] (Fin (ℓ + 2 * m) → ℝ) where
  toFun v idx := if _ : idx.1 < ℓ then v idx
    else if _ : (idx.1 - ℓ) % 2 = 0 then -v ⟨idx.1 + 1, by have := idx.isLt; omega⟩
    else -v ⟨idx.1 - 1, by omega⟩
  map_add' x y := by
    ext idx; by_cases h1 : idx.1 < ℓ
    · simp [h1]
    · by_cases h2 : (idx.1 - ℓ) % 2 = 0 <;> simp [h1, h2] <;> ring
  map_smul' c x := by
    ext idx; by_cases h1 : idx.1 < ℓ
    · simp [h1]
    · by_cases h2 : (idx.1 - ℓ) % 2 = 0 <;> simp [h1, h2]

theorem lorentzSign_euc (ℓ m : ℕ) (v : Fin (ℓ + 2 * m) → ℝ) (k : Fin ℓ) :
    lorentzSign ℓ m v ⟨k.1, by omega⟩ = v ⟨k.1, by omega⟩ := by
  change (if _ : k.1 < ℓ then _ else _) = _; simp [k.isLt]
theorem lorentzSign_even (ℓ m : ℕ) (v : Fin (ℓ + 2 * m) → ℝ) (p : Fin m) :
    lorentzSign ℓ m v ⟨ℓ + 2 * p.1, by omega⟩ = -v ⟨ℓ + 2 * p.1 + 1, by omega⟩ := by
  change (if _ : ℓ + 2 * p.1 < ℓ then _ else _) = _; simp [show ¬ ℓ + 2 * p.1 < ℓ by omega]
theorem lorentzSign_odd (ℓ m : ℕ) (v : Fin (ℓ + 2 * m) → ℝ) (p : Fin m) :
    lorentzSign ℓ m v ⟨ℓ + 2 * p.1 + 1, by omega⟩ = -v ⟨ℓ + 2 * p.1, by omega⟩ := by
  change (if _ : ℓ + 2 * p.1 + 1 < ℓ then _ else _) = _
  simp [show ¬ ℓ + 2 * p.1 + 1 < ℓ by omega, show (ℓ + 2 * p.1 + 1 - ℓ) % 2 ≠ 0 by omega]

@[simp] theorem lorentzSign_dotProduct_eq (ℓ m : ℕ) (u v : Fin (ℓ + 2 * m) → ℝ) :
    lorentzSign ℓ m u ⬝ᵥ v = lorentzDot ℓ m u v := by
  rw [lorentzDot_apply, dotProduct, sum_lorentz_split]
  simp only [lorentzSign_euc, lorentzSign_even, lorentzSign_odd, neg_mul, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `lorentzSign ℓ m` preserves the Euclidean dot-product norm squared. -/
theorem lorentzSign_dotProduct_self (ℓ m : ℕ) (u : Fin (ℓ + 2 * m) → ℝ) :
    lorentzSign ℓ m u ⬝ᵥ lorentzSign ℓ m u = u ⬝ᵥ u := by
  rw [dotProduct, dotProduct, sum_lorentz_split, sum_lorentz_split]
  simp only [lorentzSign_euc, lorentzSign_even, lorentzSign_odd, neg_mul, mul_neg, neg_neg]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Classical Toda mass Hessian `M = ∑ n_i (η α_i) (η α_i)ᵀ`. -/
def massHessian {ι : Type*} [Fintype ι] (ℓ m : ℕ)
    (roots : ι → Fin (ℓ + 2 * m) → ℝ) (coeff : ι → ℝ) :
    Matrix (Fin (ℓ + 2 * m)) (Fin (ℓ + 2 * m)) ℝ :=
  ∑ i : ι, coeff i • Matrix.vecMulVec (lorentzSign ℓ m (roots i)) (lorentzSign ℓ m (roots i))

theorem massHessian_isHermitian {ι : Type*} [Fintype ι] (ℓ m : ℕ)
    (roots : ι → Fin (ℓ + 2 * m) → ℝ) (coeff : ι → ℝ) :
    (massHessian ℓ m roots coeff).IsHermitian := by
  ext i j
  simp only [massHessian, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, star_trivial]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem massHessian_dotProduct_mulVec {ι : Type*} [Fintype ι] (ℓ m : ℕ)
    (roots : ι → Fin (ℓ + 2 * m) → ℝ) (coeff : ι → ℝ) (v : Fin (ℓ + 2 * m) → ℝ) :
    v ⬝ᵥ (massHessian ℓ m roots coeff *ᵥ v) =
      ∑ i : ι, coeff i * (lorentzDot ℓ m (roots i) v) ^ 2 := by
  simp only [massHessian, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Matrix.vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, dotProduct_comm v, lorentzSign_dotProduct_eq, sq]

private lemma massHessian_posDef_of_pos {ι : Type*} [Fintype ι] (ℓ m : ℕ)
    (r : ι → Fin (ℓ + 2 * m) → ℝ) (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (hker : ∀ v, (∀ i, lorentzDot ℓ m (r i) v = 0) → v = 0) :
    (massHessian ℓ m r c).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (massHessian_isHermitian ℓ m r c) fun v hv ↦ ?_
  simp only [star_trivial, massHessian_dotProduct_mulVec]
  have hnn : ∀ i : ι, 0 ≤ c i * (lorentzDot ℓ m (r i) v) ^ 2 :=
    fun i ↦ mul_nonneg (hc i).le (sq_nonneg _)
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hnn i) fun h0 ↦ hv ?_
  have hs := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp h0.symm
  exact hker v fun i ↦
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (hs i (Finset.mem_univ i))).resolve_left (hc i).ne')

/-- Mass Hessian `massMatrixE8 n` for `(E₈)_0` (`n = 0`) and `(\mathring{E}_8)_{-2n}`. -/
noncomputable def massMatrixE8 : (n : ℕ) → Matrix (Fin (8 + 2 * n)) (Fin (8 + 2 * n)) ℝ
  | 0 => massHessian 8 0 (Sum.elim e8RootDatum.alpha (fun _ : Unit ↦ -e8RootDatum.theta))
      (Sum.elim (fun i ↦ (e8RootDatum.kacLabel i : ℝ)) (fun _ ↦ 1))
  | n + 1 => massHessian 8 (n + 1) (ringMassiveRoot e8RootDatum (n + 1))
      (ringMassiveCoeff e8RootDatum (n + 1))

theorem massMatrixE8_isSymm (n : ℕ) : (massMatrixE8 n).IsSymm := by
  cases n with
  | zero => exact (massHessian_isHermitian 8 0 _ _).isSymm
  | succ n => exact (massHessian_isHermitian 8 (n + 1) _ _).isSymm

private lemma e8Alpha_orth_zero {x : Fin 8 → ℝ}
    (hx : ∀ i : Fin 8, eucDot 8 (e8RootDatum.alpha i) x = 0) : x = 0 := by
  have h : ∀ i : Fin 8, ∑ k : Fin 8, e8RootDatum.alpha i k * x k = 0 := fun i ↦ by
    simpa [eucDot_apply] using hx i
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  simp only [e8RootDatum_alpha_def, Fin.sum_univ_eight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7
  ext k; fin_cases k <;> dsimp <;> linarith

/-- `massMatrixE8 n` is positive definite for ALL `n : ℕ`. -/
theorem massMatrixE8_posDef (n : ℕ) : (massMatrixE8 n).PosDef := by
  cases n with
  | zero =>
    refine massHessian_posDef_of_pos 8 0 _ _ (fun x ↦ ?_) fun v hdot ↦ ?_
    · rcases x with i | ⟨⟩
      · fin_cases i <;> simp [e8RootDatum_kacLabel]
      · exact zero_lt_one
    · refine e8Alpha_orth_zero fun i ↦ ?_
      have h := hdot (.inl i); dsimp at h; rw [lorentzDot_apply] at h
      simpa [eucDot_apply] using h
  | succ n =>
    refine massHessian_posDef_of_pos 8 (n + 1) _ _ (fun x ↦ ?_) fun v hdot0 ↦ ?_
    · rcases x with ⟨i | j | j⟩ | ⟨⟩ <;>
        simp only [ringMassiveCoeff_massless, ringMassiveCoeff_top, ringCoeff_finite,
          ringCoeff_even, ringCoeff_odd, e8RootDatum_kacLabel, zero_lt_one]
      fin_cases i <;> norm_num
    · have heuc : ∀ k : Fin 8, v ⟨k.1, by omega⟩ = 0 := fun k ↦
        congrFun (e8Alpha_orth_zero fun i ↦ by
          simpa [lorentzDot_apply, eucDot_apply, embedEuc_euc] using
            hdot0 (.massless (.finite i))) k
      have htheta : lorentzDot 8 (n + 1) (embedEuc 8 (n + 1) e8RootDatum.theta) v = 0 := by
        simp [lorentzDot_apply, heuc]
      have hodd : ∀ m : Fin (n + 1),
          v ⟨8 + 2 * m.1 + 1, by omega⟩ = 0 → v ⟨8 + 2 * m.1, by omega⟩ = 0 := fun m hm ↦ by
        simpa [lorentzDot_neg_left, lorentzDot_add_left, lorentzDot_nullK_eq,
          lorentzDot_nullKBar_eq, hm] using hdot0 (.massless (.odd m))
      have hhyp : ∀ m : ℕ, (hm : m < n + 1) →
          v ⟨8 + 2 * m + 1, by omega⟩ = 0 ∧ v ⟨8 + 2 * m, by omega⟩ = 0 := by
        intro m; induction m with
        | zero =>
          intro hm
          have ha0 := hdot0 (.massless (.even 0))
          rw [ringMassiveRoot_massless, ringMasslessRoot_even, ringAlphaEven_zero,
            lorentzDot_sub_left, htheta, sub_zero, lorentzDot_nullK_eq, neg_eq_zero] at ha0
          exact ⟨ha0, hodd 0 ha0⟩
        | succ m ih =>
          intro hm
          have hev := hdot0 (.massless (.even ⟨m + 1, hm⟩))
          rw [ringMassiveRoot_massless, ringMasslessRoot_even,
            ringAlphaEven_of_pos e8RootDatum (n + 1) (by simp), lorentzDot_add_left,
            lorentzDot_nullK_eq, lorentzDot_nullKBar_eq] at hev
          dsimp at hev; rw [(ih (by omega)).2, add_zero, neg_eq_zero] at hev
          exact ⟨hev, hodd ⟨m + 1, hm⟩ hev⟩
      exact lorentzVec_ext heuc (fun p ↦ (hhyp p.1 p.isLt).2) (fun p ↦ (hhyp p.1 p.isLt).1)

private lemma massHessian_trace {ι : Type*} [Fintype ι] (ℓ m : ℕ)
    (r : ι → Fin (ℓ + 2 * m) → ℝ) (c : ι → ℝ) :
    (massHessian ℓ m r c).trace = ∑ i : ι, c i * (r i ⬝ᵥ r i) := by
  simp only [massHessian, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.trace_vecMulVec, lorentzSign_dotProduct_self]

/-- Explicit trace identity `Tr(massMatrixE8 n) = 60 + 4 * n` for ALL `n : ℕ`. -/
theorem massMatrixE8_trace (n : ℕ) : (massMatrixE8 n).trace = 60 + 4 * (n : ℝ) := by
  cases n with
  | zero =>
    rw [massMatrixE8, massHessian_trace, Fintype.sum_sum_type]
    have hf : ∀ i : Fin 8, e8RootDatum.alpha i ⬝ᵥ e8RootDatum.alpha i = 2 := fun i ↦ by
      simpa [dotProduct, eucDot_apply] using e8RootDatum.alpha_sq i
    have ht : (-e8RootDatum.theta) ⬝ᵥ (-e8RootDatum.theta) = 2 := by
      simpa [dotProduct, eucDot_apply] using e8RootDatum.eucDot_theta_theta
    have hsum : ∑ i : Fin 8, (e8RootDatum.kacLabel i : ℝ) = 29 := by
      simp [e8RootDatum_kacLabel, Fin.sum_univ_eight]; norm_num
    simp only [Sum.elim_inl, Sum.elim_inr, hf, ht, Fintype.sum_unique, one_mul, ← Finset.sum_mul,
      hsum]; norm_num
  | succ n =>
    rw [massMatrixE8, massHessian_trace, sum_ringMassiveIdx, sum_ringMasslessIdx]
    have hemb : ∀ v : Fin 8 → ℝ, embedEuc 8 (n + 1) v ⬝ᵥ embedEuc 8 (n + 1) v = v ⬝ᵥ v :=
      fun _ ↦ by simp [dotProduct, sum_lorentz_split]
    have hnk : ∀ j : Fin (n + 1), nullK 8 (n + 1) j ⬝ᵥ nullK 8 (n + 1) j = 1 := fun j ↦ by
      simp [dotProduct, sum_lorentz_split, mul_ite, eq_comm (a := j)]
    have hnkb : ∀ j : Fin (n + 1), nullKBar 8 (n + 1) j ⬝ᵥ nullKBar 8 (n + 1) j = 1 := fun j ↦ by
      simp [dotProduct, sum_lorentz_split, mul_ite, eq_comm (a := j)]
    have hke : ∀ j v, nullK 8 (n + 1) j ⬝ᵥ embedEuc 8 (n + 1) v = 0 := fun _ _ ↦ by
      simp [dotProduct, sum_lorentz_split]
    have hkkb : ∀ j k, nullK 8 (n + 1) j ⬝ᵥ nullKBar 8 (n + 1) k = 0 := fun _ _ ↦ by
      simp [dotProduct, sum_lorentz_split]
    have hpair : ∀ a b : Fin (n + 1), (nullK 8 (n + 1) a + nullKBar 8 (n + 1) b) ⬝ᵥ
        (nullK 8 (n + 1) a + nullKBar 8 (n + 1) b) = 2 := fun a b ↦ by
      rw [dotProduct_add, add_dotProduct, add_dotProduct, hnk, hnkb, hkkb,
        dotProduct_comm (nullKBar _ _ _), hkkb]; norm_num
    have hfin : ∀ i : Fin 8, ringAlphaFinite e8RootDatum (n + 1) i ⬝ᵥ
        ringAlphaFinite e8RootDatum (n + 1) i = 2 := fun i ↦ by
      rw [ringAlphaFinite_apply, hemb]
      simpa [dotProduct, eucDot_apply] using e8RootDatum.alpha_sq i
    have hev0 : ringAlphaEven e8RootDatum (n + 1) 0 ⬝ᵥ
        ringAlphaEven e8RootDatum (n + 1) 0 = 3 := by
      have hth : embedEuc 8 (n + 1) e8RootDatum.theta ⬝ᵥ
          embedEuc 8 (n + 1) e8RootDatum.theta = 2 := by
        rw [hemb]; simpa [dotProduct, eucDot_apply] using e8RootDatum.eucDot_theta_theta
      rw [ringAlphaEven_zero, dotProduct_sub, sub_dotProduct, sub_dotProduct, hnk, hth, hke,
        dotProduct_comm (embedEuc _ _ _), hke]; norm_num
    have hev_sum : (∑ j : Fin (n + 1), ringAlphaEven e8RootDatum (n + 1) j ⬝ᵥ
        ringAlphaEven e8RootDatum (n + 1) j) = 3 + 2 * (n : ℝ) := by
      rw [Fin.sum_univ_succ, hev0]
      simp only [Fin.val_succ, Nat.le_add_left, ringAlphaEven_of_pos, Nat.add_sub_cancel, hpair,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hodd : ∀ j : Fin (n + 1), ringAlphaOdd e8RootDatum (n + 1) j ⬝ᵥ
        ringAlphaOdd e8RootDatum (n + 1) j = 2 := fun j ↦ by
      rw [ringAlphaOdd_apply, dotProduct_neg, neg_dotProduct, neg_neg, hpair]
    have hfin_sum : (∑ i : Fin 8, (e8RootDatum.kacLabel i : ℝ) * 2) = 58 := by
      simp [e8RootDatum_kacLabel, Fin.sum_univ_eight]; norm_num
    simp only [ringMassiveCoeff_top, ringMassiveRoot_top, one_mul, ringAlphaTop_apply, hnkb,
      ringMassiveCoeff_massless, ringMassiveRoot_massless, ringMasslessRoot_finite,
      ringMasslessRoot_even, ringMasslessRoot_odd, ringCoeff_finite, ringCoeff_even, ringCoeff_odd,
      hfin, hfin_sum, Finset.sum_add_distrib, hev_sum, hodd, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

private def e8MassMatZeroTwoZ : Matrix (Fin 8) (Fin 8) ℤ :=
  !![15, -3, -1, -1, -1, -1, -1,  1; -3, 27,-11,  1,  1,  1,  1, -1;
     -1,-11, 23, -9,  1,  1,  1, -1; -1,  1, -9, 19, -7,  1,  1, -1;
     -1,  1,  1, -7, 15, -5,  1, -1; -1,  1,  1,  1, -5, 11, -3, -1;
     -1,  1,  1,  1,  1, -3,  7,  1;  1, -1, -1, -1, -1, -1,  1,  3]

private def e8MassQTwoZ : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 1,   18,   348,   6780, -1, -12, -144, -1740;
     -9, -174, -3384, -65892,  3,  36,  444,  5556;
      9,  176,  3432,  66876,  1,  10,  108,  1212;
     -5, -100, -1956, -38124, -3, -38, -480, -6108;
      2,   32,   600,  11604,  2,  28,  384,  5148;
      0,   -8,  -180,  -3588,  0,  -4,  -84, -1356;
      0,   -2,   -36,   -660,  0,   2,   36,   540;
      0,    2,    48,    972,  0,  -2,  -24,  -276]

private def e8MassQInvScaledZ : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-4320, -5040, -8280, -7560, -1800,  5400,  5040,  6480;
      3300,  3540,  5820,  5340,  1440, -3120, -2160, -4200;
      -645,  -675, -1095,  -975,  -225,   555,   195,   705;
        25,    26,    42,    37,     8,   -21,    -5,   -26;
     -2340,   180,  1260,  1980,  1260,  -180,  -540,  3420;
      3180,   240,  -840, -1620,  -780,   480,  -480,  -900;
      -555,   -45,   135,   255,   105,   -75,   105,    75;
        25,     2,    -6,   -11,    -4,     3,    -5,    -2]

private def h4Comp1Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, -720; 1, 0, 0, 720; 0, 1, 0, -240; 0, 0, 1, 30]
private def h4Comp2Z : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, -720; 1, 0, 0, 1080; 0, 1, 0, -300; 0, 0, 1, 30]

private def sumFourEquivFinEight : Fin 4 ⊕ Fin 4 ≃ Fin 8 where
  toFun | .inl i => ⟨i.1, by omega⟩ | .inr i => ⟨4 + i.1, by omega⟩
  invFun k := if h : k.1 < 4 then .inl ⟨k.1, h⟩ else .inr ⟨k.1 - 4, by omega⟩
  left_inv x := by rcases x with i | i <;> simp [i.isLt]
  right_inv k := by ext; by_cases h : k.1 < 4 <;> simp [h]; omega

private def h4CompBlocksZ : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.reindex sumFourEquivFinEight sumFourEquivFinEight
    (Matrix.fromBlocks h4Comp1Z 0 0 h4Comp2Z)

/-- Exact characteristic polynomial of `massMatrixE8 0`. -/
theorem massMatrixE8_zero_charpoly :
    (massMatrixE8 0).charpoly =
      (Polynomial.X ^ 4 - 30 * Polynomial.X ^ 3 + 240 * Polynomial.X ^ 2 - 720 * Polynomial.X +
          720) *
        (Polynomial.X ^ 4 - 30 * Polynomial.X ^ 3 + 300 * Polynomial.X ^ 2 - 1080 * Polynomial.X +
          720) := by
  let A : Matrix (Fin 8) (Fin 8) ℤ :=
    !![ 1, -1, -1, -1, -1, -1, -1,  1;  2,  2,  0,  0,  0,  0,  0,  0;
       -2,  2,  0,  0,  0,  0,  0,  0;  0, -2,  2,  0,  0,  0,  0,  0;
        0,  0, -2,  2,  0,  0,  0,  0;  0,  0,  0, -2,  2,  0,  0,  0;
        0,  0,  0,  0, -2,  2,  0,  0;  0,  0,  0,  0,  0, -2,  2,  0]
  have hint : ∀ i j : Fin 8, (∑ x : Fin 8, A x i *
      (![2, 3, 4, 6, 5, 4, 3, 2] : Fin 8 → ℤ) x * A x j) + 4 *
      ((![0, 0, 0, 0, 0, 0, 1, 1] : Fin 8 → ℤ) i *
      (![0, 0, 0, 0, 0, 0, 1, 1] : Fin 8 → ℤ) j) = 2 * e8MassMatZeroTwoZ i j := by decide
  have h2M : (2 : ℝ) • massMatrixE8 0 = e8MassMatZeroTwoZ.map (Int.castRingHom ℝ) := by
    have he8 : ∀ i j : Fin 8, e8RootDatum.alpha i j = (A i j : ℝ) / 2 := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [e8RootDatum_alpha_def, A]
    have hth : ∀ i : Fin 8, e8RootDatum.theta i =
        ((![0, 0, 0, 0, 0, 0, 1, 1] : Fin 8 → ℤ) i : ℝ) := fun i ↦ by fin_cases i <;> simp
    have hmk : ∀ i : Fin 8, (e8RootDatum.kacLabel i : ℝ) =
        ((![2, 3, 4, 6, 5, 4, 3, 2] : Fin 8 → ℤ) i : ℝ) := fun i ↦ by
      fin_cases i <;> simp [e8RootDatum_kacLabel]
    have hls : ∀ v : Fin 8 → ℝ, lorentzSign 8 0 v = v := fun _ ↦ by
      ext k; exact lorentzSign_euc 8 0 _ k
    ext i j; have h := congrArg (Int.cast (R := ℝ)) (hint i j)
    simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_ofNat] at h
    simp only [massMatrixE8, massHessian, hls, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
      Matrix.vecMulVec_apply, Pi.neg_apply, neg_mul, mul_neg, neg_neg, smul_eq_mul,
      Matrix.map_apply, Int.coe_castRingHom, he8, hth, hmk]
    have hs : ∀ f : Fin 8 → ℝ, (∑ x : Fin 8, f x * ((A x i : ℝ) / 2 * ((A x j : ℝ) / 2))) =
        (1 / 4 : ℝ) * ∑ x : Fin 8, (A x i : ℝ) * f x * (A x j : ℝ) := fun f ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs]; linarith [h]
  let Q : Matrix (Fin 8) (Fin 8) ℝ := e8MassQTwoZ.map (Int.castRingHom ℝ)
  let C : Matrix (Fin 8) (Fin 8) ℝ := h4CompBlocksZ.map (Int.castRingHom ℝ)
  have hQi : e8MassQTwoZ * e8MassQInvScaledZ = (720 : ℤ) • 1 := by decide
  have hQdetZ : e8MassQTwoZ.det ≠ 0 := fun hd ↦ by
    have h := congrArg Matrix.det hQi
    rw [Matrix.det_mul, hd, zero_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_one] at h
    norm_num at h
  have hQdet : Q.det ≠ 0 := by
    rw [show Q.det = ((e8MassQTwoZ.det : ℤ) : ℝ) from
      (RingHom.map_det (Int.castRingHom ℝ) _).symm]
    exact_mod_cast hQdetZ
  have hMQ : e8MassMatZeroTwoZ * e8MassQTwoZ = e8MassQTwoZ * ((2 : ℤ) • h4CompBlocksZ) := by decide
  have hmul : (2 : ℝ) • (massMatrixE8 0 * Q) = (2 : ℝ) • (Q * C) := by
    have h2 : ((2 : ℤ) • h4CompBlocksZ).map (Int.castRingHom ℝ) = (2 : ℝ) • C := by
      ext i j; simp [C, two_smul]; ring
    rw [← Matrix.smul_mul, h2M, ← Matrix.map_mul, hMQ, Matrix.map_mul, h2, ← Matrix.mul_smul]
  rw [Matrix.charpoly_eq_of_mul_eq_mul hQdet (smul_right_injective _ two_ne_zero hmul)]
  change (h4CompBlocksZ.map (Int.castRingHom ℝ)).charpoly = _
  have hc1 : h4Comp1Z.charpoly = Polynomial.X ^ 4 - 30 * Polynomial.X ^ 3 +
      240 * Polynomial.X ^ 2 - 720 * Polynomial.X + 720 := by
    rw [Matrix.charpoly, Matrix.det_fin_four]; simp [h4Comp1Z]; ring
  have hc2 : h4Comp2Z.charpoly = Polynomial.X ^ 4 - 30 * Polynomial.X ^ 3 +
      300 * Polynomial.X ^ 2 - 1080 * Polynomial.X + 720 := by
    rw [Matrix.charpoly, Matrix.det_fin_four]; simp [h4Comp2Z]; ring
  rw [Matrix.charpoly_map, h4CompBlocksZ, Matrix.charpoly_reindex,
    Matrix.charpoly_fromBlocks_zero₂₁, hc1, hc2]; simp

/-- First quartic factor `P₁ = X⁴ - 30 X³ + 240 X² - 720 X + 720`. -/
noncomputable def h4QuarticP1 : Polynomial ℝ :=
  Polynomial.X ^ 4 - 30 * Polynomial.X ^ 3 + 240 * Polynomial.X ^ 2 - 720 * Polynomial.X + 720
/-- Second quartic factor `P₂ = X⁴ - 30 X³ + 300 X² - 1080 X + 720`. -/
noncomputable def h4QuarticP2 : Polynomial ℝ :=
  Polynomial.X ^ 4 - 30 * Polynomial.X ^ 3 + 300 * Polynomial.X ^ 2 - 1080 * Polynomial.X + 720
/-- Golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def goldenRatio : ℝ := (1 + √5) / 2
theorem goldenRatio_sq : goldenRatio ^ 2 = (3 + √5) / 2 := by
  rw [goldenRatio]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
/-- Large `H₄` doublet quartic factor `Q_big`. -/
noncomputable def h4QuarticBig : Polynomial ℝ :=
  (Polynomial.X ^ 2 - Polynomial.C (15 + 3 * √5) * Polynomial.X + Polynomial.C (30 + 6 * √5)) *
    (Polynomial.X ^ 2 - Polynomial.C (15 + 3 * √5) * Polynomial.X + Polynomial.C (60 + 24 * √5))
/-- Small `H₄` doublet quartic factor `Q_small`. -/
noncomputable def h4QuarticSmall : Polynomial ℝ :=
  (Polynomial.X ^ 2 - Polynomial.C (15 - 3 * √5) * Polynomial.X + Polynomial.C (60 - 24 * √5)) *
    (Polynomial.X ^ 2 - Polynomial.C (15 - 3 * √5) * Polynomial.X + Polynomial.C (30 - 6 * √5))

/-- Exact `H₄` factorization `P₁ * P₂ = Q_big * Q_small` over `ℝ`. -/
theorem h4Quartic_prod_eq : h4QuarticP1 * h4QuarticP2 = h4QuarticBig * h4QuarticSmall := by
  have hs : Polynomial.C √5 ^ 2 = (5 : Polynomial ℝ) := by
    rw [← Polynomial.C_pow, Real.sq_sqrt (by norm_num)]; simp only [map_ofNat]
  have hp1 : h4QuarticP1 =
      (Polynomial.X ^ 2 - Polynomial.C (15 + 3 * √5) * Polynomial.X +
        Polynomial.C (30 + 6 * √5)) *
      (Polynomial.X ^ 2 - Polynomial.C (15 - 3 * √5) * Polynomial.X +
        Polynomial.C (30 - 6 * √5)) := by
    rw [h4QuarticP1]; simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul,
      Polynomial.C_ofNat]; ring_nf; rw [hs]; ring
  have hp2 : h4QuarticP2 =
      (Polynomial.X ^ 2 - Polynomial.C (15 + 3 * √5) * Polynomial.X +
        Polynomial.C (60 + 24 * √5)) *
      (Polynomial.X ^ 2 - Polynomial.C (15 - 3 * √5) * Polynomial.X +
        Polynomial.C (60 - 24 * √5)) := by
    rw [h4QuarticP2]; simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul,
      Polynomial.C_ofNat]; ring_nf; rw [hs]; ring
  rw [hp1, hp2, h4QuarticBig, h4QuarticSmall]; ring

/-- Characteristic polynomial of `massMatrixE8 0` as the `H₄` product `Q_big * Q_small`. -/
theorem massMatrixE8_zero_charpoly_doublets :
    (massMatrixE8 0).charpoly = h4QuarticBig * h4QuarticSmall := by
  rw [massMatrixE8_zero_charpoly, ← h4QuarticP1, ← h4QuarticP2, h4Quartic_prod_eq]

private lemma quad_comp_phiSq {a b c d : ℝ}
    (ha : a * goldenRatio ^ 2 = goldenRatio ^ 4 * c) (hb : b = goldenRatio ^ 4 * d) :
    (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C b).comp
        (Polynomial.C (goldenRatio ^ 2) * Polynomial.X) =
      Polynomial.C (goldenRatio ^ 4) *
        (Polynomial.X ^ 2 - Polynomial.C c * Polynomial.X + Polynomial.C d) := by
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.pow_comp, Polynomial.mul_comp,
    Polynomial.C_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow,
    show (goldenRatio ^ 2) ^ 2 = goldenRatio ^ 4 by ring, ← mul_assoc, ← Polynomial.C_mul]
  rw [ha, hb]; simp only [Polynomial.C_mul]; ring

/-- Golden-ratio `φ²` rescaling identity `Q_big(φ² X) = φ⁸ Q_small(X)`. -/
theorem h4QuarticBig_comp_phiSq :
    h4QuarticBig.comp (Polynomial.C (goldenRatio ^ 2) * Polynomial.X) =
      Polynomial.C (goldenRatio ^ 8) * h4QuarticSmall := by
  have hsq : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have h4 : goldenRatio ^ 4 = (7 + 3 * √5) / 2 := by
    rw [show goldenRatio ^ 4 = (goldenRatio ^ 2) ^ 2 by ring, goldenRatio_sq]
    ring_nf; rw [hsq]; ring
  have h1 := quad_comp_phiSq (a := 15 + 3 * √5) (b := 30 + 6 * √5)
    (c := 15 - 3 * √5) (d := 60 - 24 * √5) (by rw [goldenRatio_sq, h4]; nlinarith [hsq])
    (by rw [h4]; nlinarith [hsq])
  have h2 := quad_comp_phiSq (a := 15 + 3 * √5) (b := 60 + 24 * √5)
    (c := 15 - 3 * √5) (d := 30 - 6 * √5) (by rw [goldenRatio_sq, h4]; nlinarith [hsq])
    (by rw [h4]; nlinarith [hsq])
  rw [h4QuarticBig, Polynomial.mul_comp, h1, h2, h4QuarticSmall, mul_mul_mul_comm,
    ← Polynomial.C_mul, show goldenRatio ^ 4 * goldenRatio ^ 4 = goldenRatio ^ 8 by ring]

/-- Golden-ratio `H₄` doublet root pairing. -/
theorem h4QuarticSmall_isRoot_iff (x : ℝ) :
    h4QuarticSmall.IsRoot x ↔ h4QuarticBig.IsRoot (goldenRatio ^ 2 * x) := by
  have hev := congrArg (Polynomial.eval x) h4QuarticBig_comp_phiSq
  simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X] at hev
  have hphi : goldenRatio ^ 8 ≠ 0 := pow_ne_zero 8 (by rw [goldenRatio]; positivity)
  rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, hev, mul_eq_zero, or_iff_right hphi]

/-- Complete splitting of `Q_small` (and `Q_big` via `φ²`) into four positive `H₄` doublets. -/
theorem h4Quartic_exists_four_positive_doublets :
    ∃ r : Fin 4 → ℝ, (∀ i, 0 < r i) ∧ StrictMono r ∧
      (∀ i, h4QuarticSmall.IsRoot (r i)) ∧
      (∀ i, h4QuarticBig.IsRoot (goldenRatio ^ 2 * r i)) := by
  let a := 15 - 3 * √5
  let d1 := √(a ^ 2 - 4 * (60 - 24 * √5)); let d2 := √(a ^ 2 - 4 * (30 - 6 * √5))
  have hsq : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs5_lo : (2.23 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs5_hi : √5 < (2.24 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hd1_sq : d1 ^ 2 = a ^ 2 - 4 * (60 - 24 * √5) :=
    Real.sq_sqrt (by dsimp [a]; nlinarith [hsq])
  have hd2_sq : d2 ^ 2 = a ^ 2 - 4 * (30 - 6 * √5) :=
    Real.sq_sqrt (by dsimp [a]; nlinarith [hsq, hs5_hi])
  have hd2_lt_d1 : d2 < d1 :=
    Real.sqrt_lt_sqrt (by dsimp [a]; nlinarith [hsq, hs5_hi]) (by dsimp [a]; nlinarith [hsq])
  have hd2_pos : 0 < d2 := Real.sqrt_pos.mpr (by dsimp [a]; nlinarith [hsq, hs5_hi])
  have hd1_lt_a : d1 < a := by
    rw [Real.sqrt_lt' (by dsimp [a]; nlinarith [hs5_hi])]; nlinarith [hs5_lo]
  let r : Fin 4 → ℝ := ![(a - d1) / 2, (a - d2) / 2, (a + d2) / 2, (a + d1) / 2]
  have hr : ∀ i : Fin 4, h4QuarticSmall.IsRoot (r i) := fun i ↦ by
    have hq : ∀ b, (b = 60 - 24 * √5 ∨ b = 30 - 6 * √5) →
        ∀ x, x ^ 2 - a * x + b = 0 → h4QuarticSmall.IsRoot x := by
      rintro b (rfl | rfl) x h <;> rw [h4QuarticSmall, Polynomial.IsRoot.def, Polynomial.eval_mul]
      · exact mul_eq_zero.mpr (Or.inl (by simpa [a] using h))
      · exact mul_eq_zero.mpr (Or.inr (by simpa [a] using h))
    fin_cases i
    · exact hq _ (Or.inl rfl) _ (by dsimp [r]; nlinarith [hd1_sq])
    · exact hq _ (Or.inr rfl) _ (by dsimp [r]; nlinarith [hd2_sq])
    · exact hq _ (Or.inr rfl) _ (by dsimp [r]; nlinarith [hd2_sq])
    · exact hq _ (Or.inl rfl) _ (by dsimp [r]; nlinarith [hd1_sq])
  refine ⟨r, fun i ↦ ?_, fun i j hij ↦ ?_, hr, fun i ↦ (h4QuarticSmall_isRoot_iff (r i)).mp (hr i)⟩
  · fin_cases i <;> dsimp [r] <;> linarith
  · fin_cases i <;> fin_cases j <;> simp_all [r] <;> linarith

end Papers.arxiv_2409_19161
