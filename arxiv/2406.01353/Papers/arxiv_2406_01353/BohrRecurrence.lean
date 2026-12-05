module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikos Frantzikinakis, Bernard Host, Bryna
   Kra, "Bohr recurrence and density of non-lacunary semigroups of ℕ", arXiv:2406.01353,
   https://arxiv.org/abs/2406.01353, DOI: https://doi.org/10.1090/proc/17006. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Torus.Furstenberg
public import PaperLib.NumberTheory.Equidistribution.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Group.AddCircle

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Prod

/-!
# Bohr Recurrence for Non-Lacunary Semigroups and Polynomial Images

This module formalizes the positive Bohr-recurrence results of `arxiv-2406.01353` (Section 1.2,
Section 2, and Section 3.1):

- **Sets of Bohr recurrence** (`IsBohrRecurrence`): definition via simultaneous nearest-integer
  approximation `Real.distInt`, basic monotonicity and universal-set properties, and topological
  equivalence with $0$ lying in the closure of the nonzero $R$-orbit on `UnitAddTorus (Fin d)`
  for every dimension $d \ge 0$ and every base point $x$.
- **Rational torus points with denominators coprime to a semigroup**
  (`IsRationalWithDenominatorsCoprimeTo` and `exists_rat_coprime_mem_of_isClosed_pow_invariant`):
  by induction on dimension using Furstenberg's theorem on `UnitAddCircle`, any nonempty closed
  subset of `UnitAddTorus (Fin d)` invariant under $(s^{\ell_0}, \dots, s^{\ell_{d-1}})$ for
  all $s$ in a non-lacunary subsemigroup $\Sigma \le \mathbb{N}_+$ contains a rational point
  whose coordinate denominators are coprime to every element of $\Sigma$.
- **Simultaneous polynomial approximation and Bohr recurrence of polynomial images**
  (`exists_simultaneous_polynomial_distInt_le`, `exists_polynomial_eval_distInt_le`,
  `isBohrRecurrence_polynomial_image`, `isBohrRecurrence_polynomial_factorial_mul_pow_mul_pow`,
  `isBohrRecurrence_factorial_mul_pow_mul_pow`, and
  `isBohrRecurrence_factorial_mul_pow_mul_pow_nat`): whenever $\Sigma \le \mathbb{N}_+$ is
  non-lacunary, $K \subseteq \mathbb{N}_+$ contains a multiple of every positive integer, and
  $P \in \mathbb{Z}[t]$ is non-constant with $P(0) = 0$, the image
  $\{P(ks) : k \in K, s \in \Sigma\}$ is a set of Bohr recurrence; specializing to
  $K = \{k! : k \in \mathbb{N}_+\}$ and $\Sigma = \{p^m q^n : m, n \in \mathbb{N}_+\}$ yields
  Bohr recurrence of $\{P(k! p^m q^n)\}$ and $\{k! p^m q^n\}$.

## Main declarations

- `Papers.arxiv_2406_01353.IsBohrRecurrence`,
  `Papers.arxiv_2406_01353.isBohrRecurrence_def`,
  `Papers.arxiv_2406_01353.isBohrRecurrence_iff`,
  `Papers.arxiv_2406_01353.isBohrRecurrence_mono`,
  `Papers.arxiv_2406_01353.isBohrRecurrence_univ`,
  `Papers.arxiv_2406_01353.isBohrRecurrence_iff_zero_mem_closure`: definition and basic
  characterizations of sets of Bohr recurrence.
- `Papers.arxiv_2406_01353.IsRationalWithDenominatorsCoprimeTo`,
  `Papers.arxiv_2406_01353.isRationalWithDenominatorsCoprimeTo_def`,
  `Papers.arxiv_2406_01353.isRationalWithDenominatorsCoprimeTo_iff`,
  `Papers.arxiv_2406_01353.isRationalWithDenominatorsCoprimeTo_zero`,
  `Papers.arxiv_2406_01353.exists_rat_coprime_mem_of_isClosed_pow_invariant`: higher-dimensional
  existence of rational points with coprime denominators in closed invariant torus subsets.
- `Papers.arxiv_2406_01353.exists_simultaneous_polynomial_distInt_le`,
  `Papers.arxiv_2406_01353.exists_polynomial_eval_distInt_le`,
  `Papers.arxiv_2406_01353.isBohrRecurrence_polynomial_image`,
  `Papers.arxiv_2406_01353.isBohrRecurrence_polynomial_factorial_mul_pow_mul_pow`,
  `Papers.arxiv_2406_01353.isBohrRecurrence_factorial_mul_pow_mul_pow`,
  `Papers.arxiv_2406_01353.isBohrRecurrence_factorial_mul_pow_mul_pow_nat`: simultaneous
  polynomial approximation and Bohr recurrence for non-lacunary semigroup polynomial images.

## Source correspondence

Corresponds to `main.tex`:

- Section 1.1: `IsBohrRecurrence`, `isBohrRecurrence_def`, `isBohrRecurrence_iff`,
  `isBohrRecurrence_mono`, `isBohrRecurrence_univ`, `isBohrRecurrence_iff_zero_mem_closure`.
- Section 1.2 (Theorem 1): `isBohrRecurrence_factorial_mul_pow_mul_pow`,
  `isBohrRecurrence_factorial_mul_pow_mul_pow_nat`.
- Section 1.2 (Theorem 2): `isBohrRecurrence_polynomial_image`,
  `isBohrRecurrence_polynomial_factorial_mul_pow_mul_pow`,
  `exists_simultaneous_polynomial_distInt_le`.
- Section 2 (Proposition 4): `IsRationalWithDenominatorsCoprimeTo`,
  `isRationalWithDenominatorsCoprimeTo_def`, `isRationalWithDenominatorsCoprimeTo_iff`,
  `isRationalWithDenominatorsCoprimeTo_zero`,
  `exists_rat_coprime_mem_of_isClosed_pow_invariant`.
- Section 3.1 (Equation (1)): `exists_polynomial_eval_distInt_le`,
  `isBohrRecurrence_polynomial_image`.
-/

@[expose] public section

namespace Papers.arxiv_2406_01353

open Filter Set
open scoped Topology

/-! ### Sets of Bohr recurrence -/

section BohrRecurrenceDefs

/-- A subset `R : Set ℤ` is a *set of Bohr recurrence* if for every dimension `d : ℕ`, every
frequency vector `α : Fin d → ℝ`, and every `ε > 0`, there exists a nonzero `r ∈ R` such that
`Real.distInt (r * α j) ≤ ε` for all `j : Fin d`. -/
def IsBohrRecurrence (R : Set ℤ) : Prop :=
  ∀ (d : ℕ) (α : Fin d → ℝ) (ε : ℝ), 0 < ε →
    ∃ r ∈ R, r ≠ 0 ∧ ∀ j : Fin d, Real.distInt ((r : ℝ) * α j) ≤ ε

/-- Definitional equality for `IsBohrRecurrence`. -/
lemma isBohrRecurrence_def (R : Set ℤ) :
    IsBohrRecurrence R =
      (∀ (d : ℕ) (α : Fin d → ℝ) (ε : ℝ), 0 < ε →
        ∃ r ∈ R, r ≠ 0 ∧ ∀ j : Fin d, Real.distInt ((r : ℝ) * α j) ≤ ε) := rfl

/-- Characterization of `IsBohrRecurrence R`. -/
@[simp, grind =] lemma isBohrRecurrence_iff {R : Set ℤ} :
    IsBohrRecurrence R ↔
      ∀ (d : ℕ) (α : Fin d → ℝ) (ε : ℝ), 0 < ε →
        ∃ r ∈ R, r ≠ 0 ∧ ∀ j : Fin d, Real.distInt ((r : ℝ) * α j) ≤ ε := Iff.rfl

/-- Bohr recurrence is upward-closed under set inclusion. -/
theorem isBohrRecurrence_mono {R₁ R₂ : Set ℤ} (h : IsBohrRecurrence R₁) (hle : R₁ ⊆ R₂) :
    IsBohrRecurrence R₂ := fun d α ε hε ↦
  let ⟨r, hr, hr0, hdist⟩ := h d α ε hε
  ⟨r, hle hr, hr0, hdist⟩

private lemma dist_zero_unitAddCircle_coe (x : ℝ) :
    dist (0 : UnitAddCircle) (x : UnitAddCircle) = Real.distInt x := by
  rw [dist_zero_left, AddCircle.norm_eq]
  simp [Real.distInt_def]

private lemma dist_unitAddCircle_coe (x y : ℝ) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) = Real.distInt (x - y) := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]
  simp [Real.distInt_def]

/-- `R : Set ℤ` is a set of Bohr recurrence if and only if for every `d : ℕ` and every
`x : UnitAddTorus (Fin d)`, `0` lies in the closure of `{r • x | r ∈ R, r ≠ 0}`. -/
theorem isBohrRecurrence_iff_zero_mem_closure (R : Set ℤ) :
    IsBohrRecurrence R ↔
      ∀ (d : ℕ) (x : UnitAddTorus (Fin d)),
        (0 : UnitAddTorus (Fin d)) ∈
          closure {z : UnitAddTorus (Fin d) | ∃ r ∈ R, r ≠ 0 ∧ z = r • x} := by
  constructor
  · intro hR d x
    choose α hα using fun j : Fin d ↦ QuotientAddGroup.mk_surjective (x j)
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, hrR, hr0, hdist⟩ := hR d α (ε / 2) (half_pos hε)
    refine ⟨r • x, ⟨r, hrR, hr0, rfl⟩, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro j
    rw [Pi.zero_apply, Pi.smul_apply, ← hα j, ← AddCircle.coe_zsmul, zsmul_eq_mul,
      dist_zero_unitAddCircle_coe]
    exact lt_of_le_of_lt (hdist j) (half_lt_self hε)
  · intro hcl d α ε hε
    let x : UnitAddTorus (Fin d) := fun j ↦ (α j : UnitAddCircle)
    obtain ⟨_, ⟨r, hrR, hr0, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hcl d x) ε hε
    rw [dist_pi_lt_iff hε] at hdist
    refine ⟨r, hrR, hr0, fun j ↦ ?_⟩
    have hj := hdist j
    rw [Pi.zero_apply, Pi.smul_apply] at hj
    dsimp only [x] at hj
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, dist_zero_unitAddCircle_coe] at hj
    exact hj.le

end BohrRecurrenceDefs

/-! ### Rational torus points with denominators coprime to a semigroup -/

section RationalPoints

/-- A point `x : UnitAddTorus (Fin d)` is *rational with denominators coprime to `S : Set ℕ+`*
if every coordinate `x j` is of the form `((a / c : ℝ) : UnitAddCircle)` with `a : ℤ` and
`c : ℕ+` coprime to every `s ∈ S` (taking `c = 1` for `0`). -/
def IsRationalWithDenominatorsCoprimeTo {d : ℕ} (S : Set ℕ+)
    (x : UnitAddTorus (Fin d)) : Prop :=
  ∀ j : Fin d, ∃ (a : ℤ) (c : ℕ+),
    (∀ s ∈ S, Nat.Coprime (c : ℕ) (s : ℕ)) ∧
      x j = (((a : ℝ) / ((c : ℕ) : ℝ) : ℝ) : UnitAddCircle)

/-- Definitional equality for `IsRationalWithDenominatorsCoprimeTo`. -/
lemma isRationalWithDenominatorsCoprimeTo_def {d : ℕ} (S : Set ℕ+)
    (x : UnitAddTorus (Fin d)) :
    IsRationalWithDenominatorsCoprimeTo S x =
      (∀ j : Fin d, ∃ (a : ℤ) (c : ℕ+),
        (∀ s ∈ S, Nat.Coprime (c : ℕ) (s : ℕ)) ∧
          x j = (((a : ℝ) / ((c : ℕ) : ℝ) : ℝ) : UnitAddCircle)) := rfl

/-- Characterization of `IsRationalWithDenominatorsCoprimeTo S x`. -/
@[simp, grind =] lemma isRationalWithDenominatorsCoprimeTo_iff {d : ℕ} {S : Set ℕ+}
    {x : UnitAddTorus (Fin d)} :
    IsRationalWithDenominatorsCoprimeTo S x ↔
      ∀ j : Fin d, ∃ (a : ℤ) (c : ℕ+),
        (∀ s ∈ S, Nat.Coprime (c : ℕ) (s : ℕ)) ∧
          x j = (((a : ℝ) / ((c : ℕ) : ℝ) : ℝ) : UnitAddCircle) := Iff.rfl

/-- `0 : UnitAddTorus (Fin d)` is rational with denominators coprime to any `S : Set ℕ+`
(witnessed by denominator `1`). -/
lemma isRationalWithDenominatorsCoprimeTo_zero {d : ℕ} (S : Set ℕ+) :
    IsRationalWithDenominatorsCoprimeTo S (0 : UnitAddTorus (Fin d)) := fun _ ↦
  ⟨0, 1, fun _ _ ↦ Nat.coprime_one_left _, by simp⟩

private lemma pow_nsmul_rat_eq_self {a : ℤ} {m ℓ : ℕ+} {s : ℕ+}
    (hs : (s : ℕ) ≡ 1 [MOD (m : ℕ)]) :
    ((s : ℕ) ^ (ℓ : ℕ)) • (((a : ℝ) / ((m : ℕ) : ℝ) : ℝ) : UnitAddCircle) =
      (((a : ℝ) / ((m : ℕ) : ℝ) : ℝ) : UnitAddCircle) := by
  have hpow_mod : (s : ℕ) ^ (ℓ : ℕ) ≡ 1 [MOD (m : ℕ)] := by
    simpa using hs.pow (ℓ : ℕ)
  have hpow_pos : 1 ≤ (s : ℕ) ^ (ℓ : ℕ) := Nat.one_le_pow _ _ s.pos
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_dvd' hpow_pos).mp hpow_mod.symm
  have heq : (s : ℕ) ^ (ℓ : ℕ) = (m : ℕ) * u + 1 := by omega
  have hmy : (m : ℕ) • (((a : ℝ) / ((m : ℕ) : ℝ) : ℝ) : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr m.ne_zero), ← zsmul_one, AddCircle.coe_zsmul,
      AddCircle.coe_period, smul_zero]
  rw [heq, add_nsmul, mul_comm (m : ℕ) u, mul_nsmul', hmy, smul_zero, zero_add, one_nsmul]

private lemma continuous_snoc_unitAddTorus {d : ℕ} (y : UnitAddCircle) :
    Continuous (fun z : UnitAddTorus (Fin d) ↦ Fin.snoc (α := fun _ ↦ UnitAddCircle) z y) := by
  refine continuous_pi fun j ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp only [Fin.snoc_last]; exact continuous_const
  · simp only [Fin.snoc_castSucc]; exact continuous_apply i

/-- Every nonempty closed subset `A ⊆ UnitAddTorus (Fin d)` invariant under coordinatewise
multiplication by `((s : ℕ) ^ (ℓ j : ℕ))` for all `s` in a non-lacunary subsemigroup
`S : Subsemigroup ℕ+` contains a rational point whose denominators are coprime to `S`. -/
theorem exists_rat_coprime_mem_of_isClosed_pow_invariant
    {S : Subsemigroup ℕ+} (hS : S.IsNonLacunary) {d : ℕ} (ℓ : Fin d → ℕ+)
    {A : Set (UnitAddTorus (Fin d))} (hA_ne : A.Nonempty) (hA_closed : IsClosed A)
    (hA_inv : ∀ s ∈ S, ∀ x ∈ A, (fun j : Fin d ↦ ((s : ℕ) ^ (ℓ j : ℕ)) • x j) ∈ A) :
    ∃ x ∈ A, IsRationalWithDenominatorsCoprimeTo (S : Set ℕ+) x := by
  induction d generalizing S with
  | zero =>
    obtain ⟨x, hxA⟩ := hA_ne
    exact ⟨x, hxA, fun j ↦ Fin.elim0 j⟩
  | succ d ih =>
    let projLast : UnitAddTorus (Fin (d + 1)) → UnitAddCircle := fun x ↦ x (Fin.last d)
    let B : Set UnitAddCircle := projLast '' A
    have hB_ne : B.Nonempty := hA_ne.image projLast
    have hB_closed : IsClosed B :=
      (hA_closed.isCompact.image (continuous_apply (Fin.last d))).isClosed
    have hB_inv : ∀ t ∈ S.powSemigroup (ℓ (Fin.last d)), ∀ y ∈ B, (t : ℕ) • y ∈ B := by
      rintro t ht y ⟨x, hxA, rfl⟩
      obtain ⟨s, hs, rfl⟩ := Subsemigroup.mem_powSemigroup_iff.mp ht
      exact ⟨fun j : Fin (d + 1) ↦ ((s : ℕ) ^ (ℓ j : ℕ)) • x j, hA_inv s hs x hxA, rfl⟩
    obtain ⟨a, m, hm_cop_pow, hyB⟩ :=
      UnitAddCircle.exists_rat_coprime_mem_of_isClosed_mul_invariant
        (hS.powSemigroup (ℓ (Fin.last d))) hB_ne hB_closed hB_inv
    have hm_cop_S : ∀ s ∈ S, Nat.Coprime (s : ℕ) (m : ℕ) := by
      intro s hs
      have hcop := hm_cop_pow (s ^ (ℓ (Fin.last d) : ℕ)) ⟨s, hs, rfl⟩
      rw [PNat.pow_coe, Nat.coprime_pow_right_iff (ℓ (Fin.last d)).pos] at hcop
      exact hcop.symm
    let y : UnitAddCircle := (((a : ℝ) / ((m : ℕ) : ℝ) : ℝ) : UnitAddCircle)
    let C : Set (UnitAddTorus (Fin d)) :=
      {z : UnitAddTorus (Fin d) | Fin.snoc (α := fun _ ↦ UnitAddCircle) z y ∈ A}
    have hC_ne : C.Nonempty := by
      obtain ⟨x₀, hx₀A, hx₀_last⟩ := hyB
      refine ⟨fun i : Fin d ↦ x₀ i.castSucc, ?_⟩
      have hsnoc :
          Fin.snoc (α := fun _ ↦ UnitAddCircle) (fun i : Fin d ↦ x₀ i.castSucc) y = x₀ := by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ by simp) j
        simp [y, projLast, hx₀_last]
      change Fin.snoc (α := fun _ ↦ UnitAddCircle) _ y ∈ A
      rwa [hsnoc]
    have hC_closed : IsClosed C := hA_closed.preimage (continuous_snoc_unitAddTorus y)
    have hC_inv : ∀ s ∈ S.congrOneSemigroup m, ∀ z ∈ C,
        (fun i : Fin d ↦ ((s : ℕ) ^ (ℓ i.castSucc : ℕ)) • z i) ∈ C := by
      intro s hs z hz
      obtain ⟨hsS, hs_mod⟩ := Subsemigroup.mem_congrOneSemigroup_iff.mp hs
      have hstep := hA_inv s hsS (Fin.snoc (α := fun _ ↦ UnitAddCircle) z y) hz
      have hsnoc_eq :
          (fun j : Fin (d + 1) ↦
            ((s : ℕ) ^ (ℓ j : ℕ)) • (Fin.snoc (α := fun _ ↦ UnitAddCircle) z y j)) =
          Fin.snoc (α := fun _ ↦ UnitAddCircle)
            (fun i : Fin d ↦ ((s : ℕ) ^ (ℓ i.castSucc : ℕ)) • z i) y := by
        ext j
        refine Fin.lastCases ?_ (fun i ↦ by simp) j
        simp only [Fin.snoc_last]
        exact pow_nsmul_rat_eq_self hs_mod
      change Fin.snoc (α := fun _ ↦ UnitAddCircle) _ y ∈ A
      rwa [← hsnoc_eq]
    obtain ⟨z, hzC, hz_rat⟩ := ih (hS.congrOneSemigroup_of_coprime hm_cop_S)
      (fun i : Fin d ↦ ℓ i.castSucc) hC_ne hC_closed hC_inv
    refine ⟨Fin.snoc (α := fun _ ↦ UnitAddCircle) z y, hzC, fun j ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · exact ⟨a, m, fun s hs ↦ (hm_cop_S s hs).symm, by simp [y]⟩
    · obtain ⟨aᵢ, cᵢ, hcᵢ_cop, hzᵢ⟩ := hz_rat i
      refine ⟨aᵢ, cᵢ, Subsemigroup.coprime_of_coprime_congrOneSemigroup hm_cop_S hcᵢ_cop, ?_⟩
      simpa using hzᵢ

end RationalPoints

/-! ### Simultaneous polynomial approximation and Bohr recurrence -/

section PolynomialRecurrence

private lemma distInt_natMul_le (k : ℕ) (t : ℝ) :
    Real.distInt ((k : ℝ) * t) ≤ (k : ℝ) * Real.distInt t := by
  calc Real.distInt ((k : ℝ) * t)
      ≤ |(k : ℝ) * t - (((k : ℤ) * round t : ℤ) : ℝ)| := Real.distInt_le_abs_sub_int _ _
    _ = |(k : ℝ) * (t - round t)| := by push_cast; ring_nf
    _ = (k : ℝ) * |t - round t| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    _ = (k : ℝ) * Real.distInt t := by rw [Real.distInt_def]

private lemma distInt_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Real.distInt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.distInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd := Real.distInt_add_le (f a) (∑ x ∈ s, f x)
    linarith

private lemma poly_eval_eq_sum_fin {r : ℕ} {Q : Polynomial ℤ} (hdeg : Q.natDegree < r)
    (hzero : Q.eval 0 = 0) (n : ℤ) :
    Q.eval n = ∑ i : Fin r, Q.coeff (i.1 + 1) * n ^ (i.1 + 1) := by
  rw [Polynomial.eval_eq_sum_range' (n := r + 1) (by omega), Finset.sum_range_succ']
  have hc0 : Q.coeff 0 = 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  simp only [hc0, zero_mul, add_zero]
  exact (Fin.sum_univ_eq_sum_range (fun m ↦ Q.coeff (m + 1) * n ^ (m + 1)) r).symm

/-- For any non-lacunary subsemigroup `S : Subsemigroup ℕ+`, any `K : Set ℕ+` containing a
multiple of every positive integer, any finite family `P : Fin ℓ → Polynomial ℤ` of integer
polynomials vanishing at `0`, any `α : Fin ℓ → ℝ`, and any `ε > 0`, there exist `k ∈ K` and
`s ∈ S` such that `Real.distInt ((P j).eval (k * s) * α j) ≤ ε` for all `j : Fin ℓ`. -/
theorem exists_simultaneous_polynomial_distInt_le
    {S : Subsemigroup ℕ+} (hS : S.IsNonLacunary)
    {K : Set ℕ+} (hK : ∀ m : ℕ+, ∃ k ∈ K, (m : ℕ) ∣ (k : ℕ))
    {ℓ : ℕ} (P : Fin ℓ → Polynomial ℤ) (hP_zero : ∀ j : Fin ℓ, (P j).eval 0 = 0)
    (α : Fin ℓ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ∈ K, ∃ s ∈ S, ∀ j : Fin ℓ,
      Real.distInt ((((P j).eval (((k : ℕ) * (s : ℕ) : ℕ) : ℤ) : ℤ) : ℝ) * α j) ≤ ε := by
  let r : ℕ := 1 + Finset.sup Finset.univ fun j : Fin ℓ ↦ (P j).natDegree
  have hr_pos : 1 ≤ r := Nat.le_add_right 1 _
  have hdeg_lt : ∀ j : Fin ℓ, (P j).natDegree < r := fun j ↦ by
    have hsup := Finset.le_sup (f := fun j : Fin ℓ ↦ (P j).natDegree) (Finset.mem_univ j)
    omega
  let expIdx : Fin (r * ℓ) → ℕ+ := fun idx ↦
    ⟨(finProdFinEquiv.symm idx).1.1 + 1, Nat.succ_pos _⟩
  let ptR : ℕ+ → Fin (r * ℓ) → ℝ := fun s idx ↦
    let ij := finProdFinEquiv.symm idx
    (((s : ℕ) ^ (ij.1.1 + 1) : ℕ) : ℝ) * (((P ij.2).coeff (ij.1.1 + 1) : ℝ) * α ij.2)
  let pt : ℕ+ → UnitAddTorus (Fin (r * ℓ)) := fun s idx ↦ (ptR s idx : UnitAddCircle)
  let O : Set (UnitAddTorus (Fin (r * ℓ))) := {z | ∃ s ∈ S, z = pt s}
  have hcl_ne : (closure O).Nonempty := by
    obtain ⟨p, hp, _, _, _⟩ := hS
    exact ⟨pt p, subset_closure ⟨p, hp, rfl⟩⟩
  have hcl_inv : ∀ s ∈ S, ∀ x ∈ closure O,
      (fun idx : Fin (r * ℓ) ↦ ((s : ℕ) ^ (expIdx idx : ℕ)) • x idx) ∈ closure O := by
    intro s hs x hx
    let T : UnitAddTorus (Fin (r * ℓ)) → UnitAddTorus (Fin (r * ℓ)) :=
      fun z idx ↦ ((s : ℕ) ^ (expIdx idx : ℕ)) • z idx
    have hT_cont : Continuous T :=
      continuous_pi fun idx ↦ (continuous_const_smul _).comp (continuous_apply idx)
    have hT_sub : T '' O ⊆ O := by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨s * t, S.mul_mem hs ht, ?_⟩
      ext idx
      dsimp only [T, pt, ptR, expIdx]
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
      congr 1
      simp only [PNat.mk_coe, PNat.mul_coe, mul_pow, Nat.cast_mul]
      ring
    exact Set.mem_of_subset_of_mem (closure_mono hT_sub)
      (image_closure_subset_closure_image hT_cont ⟨x, hx, rfl⟩)
  obtain ⟨y, hy_cl, hy_rat⟩ :=
    exists_rat_coprime_mem_of_isClosed_pow_invariant hS expIdx hcl_ne isClosed_closure hcl_inv
  choose a c _ hy_eq using hy_rat
  let m : ℕ+ := ∏ idx : Fin (r * ℓ), c idx
  obtain ⟨k, hkK, hk_dvd⟩ := hK m
  have hc_dvd : ∀ idx : Fin (r * ℓ), (c idx : ℕ) ∣ (k : ℕ) := by
    intro idx
    obtain ⟨w, hw⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ idx)
    exact dvd_trans ⟨(w : ℕ), congrArg PNat.val hw⟩ hk_dvd
  choose u hu using hc_dvd
  let yR : Fin (r * ℓ) → ℝ := fun idx ↦ (a idx : ℝ) / ((c idx : ℕ) : ℝ)
  have hky_int : ∀ idx : Fin (r * ℓ), (k : ℝ) * yR idx = (((u idx : ℤ) * a idx : ℤ) : ℝ) := by
    intro idx
    dsimp only [yR]
    have hcR : ((c idx : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (c idx).ne_zero
    have hkR : ((k : ℕ) : ℝ) = ((c idx : ℕ) : ℝ) * ((u idx : ℕ) : ℝ) := by exact_mod_cast hu idx
    rw [hkR]
    push_cast
    field_simp [hcR]
  let δ : ℝ := ε / (((k : ℕ) ^ r * r : ℕ) : ℝ)
  have hkr_pos : (0 : ℝ) < (((k : ℕ) ^ r * r : ℕ) : ℝ) := by
    have : 0 < (k : ℕ) ^ r * r := Nat.mul_pos (Nat.pow_pos k.pos) (by omega)
    exact Nat.cast_pos.mpr this
  have hδ_pos : 0 < δ := div_pos hε hkr_pos
  obtain ⟨_, ⟨s, hsS, rfl⟩, hdist_y⟩ := Metric.mem_closure_iff.mp hy_cl δ hδ_pos
  refine ⟨k, hkK, s, hsS, fun j ↦ ?_⟩
  have hterm_le : ∀ i : Fin r,
      Real.distInt ((((k : ℕ) ^ (i.1 + 1) : ℕ) : ℝ) * ptR s (finProdFinEquiv (i, j))) ≤
        (((k : ℕ) ^ r : ℕ) : ℝ) * δ := by
    intro i
    let idx : Fin (r * ℓ) := finProdFinEquiv (i, j)
    have hidx_dist : Real.distInt (ptR s idx - yR idx) < δ := by
      have hle := dist_le_pi_dist y (pt s) idx
      have hy_idx : y idx = (yR idx : UnitAddCircle) := hy_eq idx
      rw [hy_idx] at hle
      dsimp only [pt] at hle
      rw [dist_unitAddCircle_coe, Real.distInt_sub_comm] at hle
      exact lt_of_le_of_lt hle hdist_y
    have hshift :
        (((k : ℕ) ^ (i.1 + 1) : ℕ) : ℝ) * ptR s idx -
          ((((((k : ℕ) ^ i.1 : ℕ) : ℤ) * ((u idx : ℤ) * a idx) : ℤ)) : ℝ) =
        (((k : ℕ) ^ (i.1 + 1) : ℕ) : ℝ) * (ptR s idx - yR idx) := by
      rw [mul_sub]
      congr 1
      have hpow_split : (((k : ℕ) ^ (i.1 + 1) : ℕ) : ℝ) =
          (((k : ℕ) ^ i.1 : ℕ) : ℝ) * (k : ℝ) := by
        rw [pow_succ, Nat.cast_mul]
      rw [hpow_split, mul_assoc, hky_int idx]
      push_cast
      ring
    have hpow_le : (((k : ℕ) ^ (i.1 + 1) : ℕ) : ℝ) ≤ (((k : ℕ) ^ r : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right k.pos (by omega : i.1 + 1 ≤ r)
    calc Real.distInt ((((k : ℕ) ^ (i.1 + 1) : ℕ) : ℝ) * ptR s idx)
        = Real.distInt ((((k : ℕ) ^ (i.1 + 1) : ℕ) : ℝ) * ptR s idx -
            ((((((k : ℕ) ^ i.1 : ℕ) : ℤ) * ((u idx : ℤ) * a idx) : ℤ)) : ℝ)) :=
          (Real.distInt_sub_intCast _ _).symm
      _ = Real.distInt ((((k : ℕ) ^ (i.1 + 1) : ℕ) : ℝ) * (ptR s idx - yR idx)) := by rw [hshift]
      _ ≤ (((k : ℕ) ^ (i.1 + 1) : ℕ) : ℝ) * Real.distInt (ptR s idx - yR idx) :=
          distInt_natMul_le _ _
      _ ≤ (((k : ℕ) ^ (i.1 + 1) : ℕ) : ℝ) * δ :=
          mul_le_mul_of_nonneg_left hidx_dist.le (Nat.cast_nonneg _)
      _ ≤ (((k : ℕ) ^ r : ℕ) : ℝ) * δ :=
          mul_le_mul_of_nonneg_right hpow_le hδ_pos.le
  have hsum_eq :
      (((P j).eval (↑((k : ℕ) * (s : ℕ)) : ℤ) : ℤ) : ℝ) * α j =
        ∑ i : Fin r, (((k : ℕ) ^ (i.1 + 1) : ℕ) : ℝ) * ptR s (finProdFinEquiv (i, j)) := by
    rw [poly_eval_eq_sum_fin (hdeg_lt j) (hP_zero j)]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [ptR]
    rw [Equiv.symm_apply_apply]
    simp only [mul_pow, Nat.cast_pow]
    ring
  calc Real.distInt ((((P j).eval (((k : ℕ) * (s : ℕ) : ℕ) : ℤ) : ℤ) : ℝ) * α j)
      = Real.distInt
          (∑ i : Fin r, (((k : ℕ) ^ (i.1 + 1) : ℕ) : ℝ) * ptR s (finProdFinEquiv (i, j))) := by
        rw [hsum_eq]
    _ ≤ ∑ i : Fin r,
          Real.distInt ((((k : ℕ) ^ (i.1 + 1) : ℕ) : ℝ) * ptR s (finProdFinEquiv (i, j))) :=
        distInt_finset_sum_le Finset.univ _
    _ ≤ ∑ _ : Fin r, (((k : ℕ) ^ r : ℕ) : ℝ) * δ :=
        Finset.sum_le_sum fun i _ ↦ hterm_le i
    _ = (r : ℝ) * ((((k : ℕ) ^ r : ℕ) : ℝ) * δ) := by simp
    _ = ε := by
        dsimp only [δ]
        have hk_ne : (((k : ℕ) ^ r : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (pow_ne_zero r k.ne_zero)
        have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hk_ne, hr_ne]

/-- For any non-lacunary subsemigroup `S : Subsemigroup ℕ+`, any `K : Set ℕ+` containing a
multiple of every positive integer, any integer polynomial `P` with `P.eval 0 = 0`, any
`d : ℕ`, any `α : Fin d → ℝ`, and any `ε > 0`, there exist `k ∈ K` and `s ∈ S` such that
`Real.distInt (P.eval (k * s) * α j) ≤ ε` for all `j : Fin d`. -/
theorem exists_polynomial_eval_distInt_le
    {S : Subsemigroup ℕ+} (hS : S.IsNonLacunary)
    {K : Set ℕ+} (hK : ∀ m : ℕ+, ∃ k ∈ K, (m : ℕ) ∣ (k : ℕ))
    {P : Polynomial ℤ} (hP_zero : P.eval 0 = 0)
    {d : ℕ} (α : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ∈ K, ∃ s ∈ S, ∀ j : Fin d,
      Real.distInt (((P.eval (((k : ℕ) * (s : ℕ) : ℕ) : ℤ) : ℤ) : ℝ) * α j) ≤ ε :=
  exists_simultaneous_polynomial_distInt_le hS hK (fun _ : Fin d ↦ P) (fun _ ↦ hP_zero) α hε

/-- If `S : Subsemigroup ℕ+` is non-lacunary, `K : Set ℕ+` contains a multiple of every positive
integer, and `P : Polynomial ℤ` is non-constant (`1 ≤ P.natDegree`) with `P.eval 0 = 0`, then
`{P(k * s) | k ∈ K, s ∈ S}` is a set of Bohr recurrence. -/
theorem isBohrRecurrence_polynomial_image
    {S : Subsemigroup ℕ+} (hS : S.IsNonLacunary)
    {K : Set ℕ+} (hK : ∀ m : ℕ+, ∃ k ∈ K, (m : ℕ) ∣ (k : ℕ))
    {P : Polynomial ℤ} (hP_deg : 1 ≤ P.natDegree) (hP_zero : P.eval 0 = 0) :
    IsBohrRecurrence {r : ℤ | ∃ k ∈ K, ∃ s ∈ S, r = P.eval (((k : ℕ) * (s : ℕ) : ℕ) : ℤ)} := by
  classical
  have hP_ne : P ≠ 0 := by
    intro h0
    simp [h0] at hP_deg
  let N : ℕ := Finset.sup P.roots.toFinset Int.natAbs
  have hroot_le : ∀ z : ℤ, P.eval z = 0 → z.natAbs ≤ N := by
    intro z hz
    have hmem : z ∈ P.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hz)
    exact Finset.le_sup (f := Int.natAbs) hmem
  intro d α ε hε
  obtain ⟨k, hkK, s, hs_gt, hdist⟩ :=
    exists_polynomial_eval_distInt_le (hS.gtSemigroup N) hK hP_zero α hε
  obtain ⟨hsS, hsN⟩ := Subsemigroup.mem_gtSemigroup_iff.mp hs_gt
  refine ⟨P.eval (↑((k : ℕ) * (s : ℕ)) : ℤ), ⟨k, hkK, s, hsS, rfl⟩, fun heval0 ↦ ?_, hdist⟩
  have habs_le := hroot_le (↑((k : ℕ) * (s : ℕ)) : ℤ) heval0
  rw [Int.natAbs_natCast] at habs_le
  have hs_le : (s : ℕ) ≤ (k : ℕ) * (s : ℕ) := Nat.le_mul_of_pos_left _ k.pos
  omega

/-- For multiplicatively independent `p, q : ℕ+` and any non-constant integer polynomial `P`
with `P.eval 0 = 0`, the set `{P(k! * p^m * q^n) | k, m, n : ℕ+}` is a set of Bohr recurrence. -/
theorem isBohrRecurrence_polynomial_factorial_mul_pow_mul_pow {p q : ℕ+}
    (hpq : Nat.IsMultiplicativelyIndependent (p : ℕ) (q : ℕ))
    {P : Polynomial ℤ} (hP_deg : 1 ≤ P.natDegree) (hP_zero : P.eval 0 = 0) :
    IsBohrRecurrence {r : ℤ | ∃ k m n : ℕ+,
      r = P.eval (((Nat.factorial (k : ℕ) * (p : ℕ) ^ (m : ℕ) * (q : ℕ) ^ (n : ℕ) : ℕ) : ℤ))} := by
  let K : Set ℕ+ := {k : ℕ+ | ∃ l : ℕ+, k = ⟨Nat.factorial (l : ℕ), Nat.factorial_pos _⟩}
  have hK : ∀ m : ℕ+, ∃ k ∈ K, (m : ℕ) ∣ (k : ℕ) := fun m ↦
    ⟨⟨Nat.factorial (m : ℕ), Nat.factorial_pos _⟩, ⟨m, rfl⟩,
      Nat.dvd_factorial m.pos (le_refl _)⟩
  have hrec := isBohrRecurrence_polynomial_image
    (Subsemigroup.isNonLacunary_mulGenPNat hpq) hK hP_deg hP_zero
  refine isBohrRecurrence_mono hrec ?_
  rintro r ⟨_, ⟨l, rfl⟩, s, hsS, rfl⟩
  obtain ⟨m, n, rfl⟩ := Subsemigroup.mem_mulGenPNat_iff.mp hsS
  refine ⟨l, m, n, ?_⟩
  simp [mul_assoc]

/-- For multiplicatively independent `p, q : ℕ+`, the set `{k! * p^m * q^n | k, m, n : ℕ+}` is
a set of Bohr recurrence. -/
theorem isBohrRecurrence_factorial_mul_pow_mul_pow {p q : ℕ+}
    (hpq : Nat.IsMultiplicativelyIndependent (p : ℕ) (q : ℕ)) :
    IsBohrRecurrence {r : ℤ | ∃ k m n : ℕ+,
      r = ((Nat.factorial (k : ℕ) * (p : ℕ) ^ (m : ℕ) * (q : ℕ) ^ (n : ℕ) : ℕ) : ℤ)} := by
  simpa using isBohrRecurrence_polynomial_factorial_mul_pow_mul_pow hpq
    (P := Polynomial.X) (by simp) (by simp)

/-- `ℕ`-exponent version: for multiplicatively independent `p, q : ℕ`, the set
`{k! * p^m * q^n | k, m, n : ℕ}` is a set of Bohr recurrence. -/
theorem isBohrRecurrence_factorial_mul_pow_mul_pow_nat {p q : ℕ}
    (hpq : Nat.IsMultiplicativelyIndependent p q) :
    IsBohrRecurrence {r : ℤ | ∃ k m n : ℕ,
      r = ((Nat.factorial k * p ^ m * q ^ n : ℕ) : ℤ)} := by
  have hp_pos : 0 < p := by have := hpq.two_le_left; omega
  have hq_pos : 0 < q := by have := hpq.two_le_right; omega
  refine isBohrRecurrence_mono
    (isBohrRecurrence_factorial_mul_pow_mul_pow
      (p := ⟨p, hp_pos⟩) (q := ⟨q, hq_pos⟩) hpq) ?_
  rintro r ⟨k, m, n, rfl⟩
  exact ⟨(k : ℕ), (m : ℕ), (n : ℕ), rfl⟩

/-- `Set.univ : Set ℤ` is a set of Bohr recurrence. -/
theorem isBohrRecurrence_univ : IsBohrRecurrence Set.univ :=
  isBohrRecurrence_mono
    (isBohrRecurrence_factorial_mul_pow_mul_pow_nat Nat.isMultiplicativelyIndependent_two_three)
    (Set.subset_univ _)

end PolynomialRecurrence

end Papers.arxiv_2406_01353
