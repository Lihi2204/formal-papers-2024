module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Hideto Nakashima'], "An example of
   homogeneous cones whose basic relative invariant has maximal degree", arXiv:2405.09089 (v1),
   https://arxiv.org/abs/2405.09089. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09089.TailSchur
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Existence and Uniqueness of Basic Relative Invariants of Ishi Cones

This module constructs the canonical basic relative invariants `Δ_1, ..., Δ_r` and degree matrix
`σ = (σ_{jk})` of an arbitrary Ishi system `S : IshiSystem r` (Nakashima, arXiv:2405.09089v1,
Section 2, eqs. (2.1)–(2.3)) and proves existence and uniqueness under `IsBasicRelativeInvariants`
using standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`).
-/

public section

namespace Papers.arxiv_2405_09089

open Matrix
open scoped BigOperators Matrix Polynomial

/-! ### Section 1: Polynomial UFD and Trailing-Degree Helpers -/

section PolyUFDHelpers

private noncomputable def polyShiftDown {A : Type*} [CommRing A] (p : A[X]) (a : ℕ) : A[X] :=
  ∑ i ∈ p.support, Polynomial.monomial (i - a) (p.coeff i)

private lemma coeff_polyShiftDown {A : Type*} [CommRing A] (p : A[X]) (k : ℕ) :
    (polyShiftDown p p.natTrailingDegree).coeff k = p.coeff (p.natTrailingDegree + k) := by
  classical
  have hsum_coeff : ∀ (s : Finset ℕ) (g : ℕ → A[X]),
      (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := fun s g => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Polynomial.coeff_add, Finset.sum_insert hi, ih]
  rw [polyShiftDown, hsum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hk : p.natTrailingDegree + k ∈ p.support
  · rw [Finset.sum_eq_single (p.natTrailingDegree + k)]
    · simp
    · intro i hi hne
      have hle : p.natTrailingDegree ≤ i :=
        Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hi)
      have hne' : i - p.natTrailingDegree ≠ k := by omega
      simp [hne']
    · intro habs; exact absurd hk habs
  · rw [Polynomial.mem_support_iff, not_not] at hk
    rw [hk]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : p.natTrailingDegree ≤ i :=
      Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hi)
    have hne' : i - p.natTrailingDegree ≠ k := by
      intro heq
      have hi_eq : i = p.natTrailingDegree + k := by omega
      exact Polynomial.mem_support_iff.mp hi (hi_eq ▸ hk)
    simp [hne']

private lemma coeff_X_pow_mul_eq {A : Type*} [CommRing A] :
    ∀ (m : ℕ) (q : A[X]) (n : ℕ),
      (Polynomial.X ^ m * q).coeff n = if m ≤ n then q.coeff (n - m) else 0
  | 0, q, n => by simp
  | m + 1, q, 0 => by
    rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul_zero]
    simp
  | m + 1, q, n + 1 => by
    rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul, coeff_X_pow_mul_eq m q n]
    split_ifs with h1 h2
    · congr 1; omega
    · omega
    · omega
    · rfl

private lemma poly_eval_zero {A : Type*} [CommRing A] (p : A[X]) : p.eval 0 = p.coeff 0 := by
  refine Polynomial.induction_on' p (fun f g hf hg => by simp [hf, hg]) (fun n a => ?_)
  cases n <;> simp

private lemma X_pow_mul_polyShiftDown {A : Type*} [CommRing A] (p : A[X]) :
    Polynomial.X ^ p.natTrailingDegree * polyShiftDown p p.natTrailingDegree = p := by
  ext n
  rw [coeff_X_pow_mul_eq]
  by_cases hle : p.natTrailingDegree ≤ n
  · simp only [hle, ↓reduceIte, coeff_polyShiftDown, Nat.add_sub_of_le hle]
  · simp only [hle, ↓reduceIte]
    symm
    by_contra hne
    exact hle (Polynomial.natTrailingDegree_le_of_ne_zero hne)

private lemma coeff_zero_polyShiftDown_ne_zero {A : Type*} [CommRing A] {p : A[X]} (hp : p ≠ 0) :
    (polyShiftDown p p.natTrailingDegree).coeff 0 ≠ 0 := by
  rw [coeff_polyShiftDown, add_zero]
  exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp

private lemma poly_X_dvd_iff_coeff_zero {A : Type*} [CommRing A] (q : A[X]) :
    Polynomial.X ∣ q ↔ q.coeff 0 = 0 := by
  constructor
  · rintro ⟨r, rfl⟩
    simp
  · intro h0
    by_cases hq : q = 0
    · subst hq; exact dvd_zero _
    · have hpos : 1 ≤ q.natTrailingDegree := by
        have hne : q.natTrailingDegree ≠ 0 :=
          Polynomial.natTrailingDegree_ne_zero.mpr ⟨hq, h0⟩
        omega
      refine ⟨Polynomial.X ^ (q.natTrailingDegree - 1) * polyShiftDown q q.natTrailingDegree, ?_⟩
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos, X_pow_mul_polyShiftDown]

private lemma prime_poly_X {A : Type*} [CommRing A] [IsDomain A] :
    Prime (Polynomial.X : A[X]) := by
  refine ⟨Polynomial.X_ne_zero, ?_, fun f g hfg => ?_⟩
  · rintro ⟨u, hu⟩
    have hmul : (Polynomial.X * (u⁻¹ : A[X]ˣ).1).coeff 0 = 0 := by simp
    have hu' := congrArg (fun q : A[X] => q.coeff 0)
      (show (u : A[X]) * (u⁻¹ : A[X]ˣ).1 = 1 from Units.mul_inv u)
    rw [hu, hmul, AddMonoidAlgebra.coeff_one_zero] at hu'
    exact zero_ne_one hu'
  · rw [poly_X_dvd_iff_coeff_zero] at hfg ⊢
    rw [poly_X_dvd_iff_coeff_zero, Polynomial.mul_coeff_zero] at *
    exact mul_eq_zero.mp hfg

private lemma prime_X_none {σ : Type*} :
    Prime (MvPolynomial.X none : MvPolynomial (Option σ) ℝ) := by
  rw [← MulEquiv.prime_iff (MvPolynomial.optionEquivLeft ℝ σ)]
  simpa using (prime_poly_X (A := MvPolynomial σ ℝ))

private lemma option_X_none_dvd_iff {σ : Type*} (P : MvPolynomial (Option σ) ℝ) :
    (MvPolynomial.X none : MvPolynomial (Option σ) ℝ) ∣ P ↔
      (MvPolynomial.optionEquivLeft ℝ σ P).coeff 0 = 0 := by
  have h1 : (MvPolynomial.X none : MvPolynomial (Option σ) ℝ) ∣ P ↔
      Polynomial.X ∣ MvPolynomial.optionEquivLeft ℝ σ P := by
    constructor
    · rintro ⟨Q, rfl⟩
      exact ⟨MvPolynomial.optionEquivLeft ℝ σ Q, by simp [map_mul]⟩
    · rintro ⟨q, hq⟩
      refine ⟨(MvPolynomial.optionEquivLeft ℝ σ).symm q, ?_⟩
      apply (MvPolynomial.optionEquivLeft ℝ σ).injective
      simpa [map_mul] using hq
  rw [h1, poly_X_dvd_iff_coeff_zero]

private lemma isUnit_mvPoly_fin :
    ∀ {n : ℕ} (p : MvPolynomial (Fin n) ℝ),
      IsUnit p ↔ ∃ c : ℝ, c ≠ 0 ∧ MvPolynomial.C c = p
  | 0, p => by
    constructor
    · intro hp
      let c : ℝ := MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0) p
      have hc : IsUnit c := hp.map (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).toRingHom.toMonoidHom
      refine ⟨c, IsUnit.ne_zero hc, ?_⟩
      apply (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0)).injective
      simp [c]
    · rintro ⟨c, hc, rfl⟩
      exact (IsUnit.mk0 c hc).map MvPolynomial.C
  | n + 1, p => by
    constructor
    · intro hp
      have hp' : IsUnit (MvPolynomial.finSuccEquiv ℝ n p) :=
        hp.map (MvPolynomial.finSuccEquiv ℝ n).toRingHom.toMonoidHom
      obtain ⟨q, hq, hqp⟩ := Polynomial.isUnit_iff.mp hp'
      obtain ⟨c, hc, rfl⟩ := (isUnit_mvPoly_fin q).mp hq
      refine ⟨c, hc, ?_⟩
      apply (MvPolynomial.finSuccEquiv ℝ n).injective
      rw [← hqp]
      simp [MvPolynomial.finSuccEquiv_apply]
    · rintro ⟨c, hc, rfl⟩
      exact (IsUnit.mk0 c hc).map MvPolynomial.C

private lemma isUnit_mvPoly_iff {σ : Type*} [Finite σ] (p : MvPolynomial σ ℝ) :
    IsUnit p ↔ ∃ c : ℝ, c ≠ 0 ∧ MvPolynomial.C c = p := by
  cases nonempty_fintype σ
  let e := MvPolynomial.renameEquiv ℝ (Fintype.equivFin σ)
  constructor
  · intro hp
    obtain ⟨c, hc, hce⟩ := (isUnit_mvPoly_fin (e p)).mp (hp.map e.toRingHom.toMonoidHom)
    refine ⟨c, hc, e.injective ?_⟩
    simpa [e] using hce
  · rintro ⟨c, hc, rfl⟩
    exact (IsUnit.mk0 c hc).map MvPolynomial.C

private lemma eq_C_mul_X_pow_of_mul_eq_X_pow {σ : Type*} [Finite σ] :
    ∀ {m : ℕ} {f g : MvPolynomial (Option σ) ℝ},
      f * g = (MvPolynomial.X none) ^ m →
      ∃ (c : ℝ) (b : ℕ), c ≠ 0 ∧ f = MvPolynomial.C c * (MvPolynomial.X none) ^ b
  | 0, f, g, h => by
    rw [pow_zero] at h
    have hf : IsUnit f := ⟨⟨f, g, h, mul_comm f g ▸ h⟩, rfl⟩
    obtain ⟨c, hc, rfl⟩ := (isUnit_mvPoly_iff f).mp hf
    exact ⟨c, 0, hc, by simp⟩
  | m + 1, f, g, h => by
    have hX : (MvPolynomial.X none : MvPolynomial (Option σ) ℝ) ∣ f * g := by
      rw [h, pow_succ']
      exact dvd_mul_right _ _
    rcases (prime_X_none (σ := σ)).dvd_or_dvd hX with ⟨f', rfl⟩ | ⟨g', rfl⟩
    · have h' : f' * g = (MvPolynomial.X none) ^ m := by
        apply mul_left_cancel₀ (prime_X_none (σ := σ)).ne_zero
        calc MvPolynomial.X none * (f' * g)
            = (MvPolynomial.X none * f') * g := (mul_assoc _ _ _).symm
          _ = (MvPolynomial.X none) ^ (m + 1) := h
          _ = MvPolynomial.X none * (MvPolynomial.X none) ^ m := pow_succ' _ _
      obtain ⟨c, b, hc, rfl⟩ := eq_C_mul_X_pow_of_mul_eq_X_pow h'
      exact ⟨c, b + 1, hc, by rw [pow_succ']; ring⟩
    · have h' : f * g' = (MvPolynomial.X none) ^ m := by
        apply mul_left_cancel₀ (prime_X_none (σ := σ)).ne_zero
        calc MvPolynomial.X none * (f * g') = f * (MvPolynomial.X none * g') := by ring
          _ = (MvPolynomial.X none) ^ (m + 1) := h
          _ = MvPolynomial.X none * (MvPolynomial.X none) ^ m := pow_succ' _ _
      exact eq_C_mul_X_pow_of_mul_eq_X_pow h'

private lemma prime_pow_cancel_of_not_dvd {R : Type*} [CommRing R] [IsDomain R] {p M Q : R}
    (hp : Prime p) (hndvd : ¬ p ∣ Q) :
    ∀ {a b : ℕ}, p ^ a * M = p ^ b * Q → a ≤ b ∧ M = p ^ (b - a) * Q
  | 0, b, heq => ⟨Nat.zero_le b, by simpa using heq⟩
  | a + 1, 0, heq => by
    exfalso
    apply hndvd
    refine ⟨p ^ a * M, ?_⟩
    simpa [pow_succ', mul_assoc] using heq.symm
  | a + 1, b + 1, heq => by
    have heq' : p ^ a * M = p ^ b * Q := by
      apply mul_left_cancel₀ hp.ne_zero
      simpa [pow_succ', mul_assoc] using heq
    obtain ⟨hle, hM⟩ := prime_pow_cancel_of_not_dvd hp hndvd heq'
    exact ⟨Nat.succ_le_succ hle, by simpa using hM⟩

private lemma isHomogeneous_of_X_pow_mul {σ : Type*} (c₀ : σ)
    {D : MvPolynomial σ ℝ} {a N : ℕ} (hD0 : D ≠ 0)
    (hH : (MvPolynomial.X c₀ ^ a * D).IsHomogeneous N) :
    a ≤ N ∧ D.IsHomogeneous (N - a) := by
  classical
  have hs : (MvPolynomial.X c₀ : MvPolynomial σ ℝ) ^ a =
      MvPolynomial.monomial (Finsupp.single c₀ a) 1 := by
    rw [MvPolynomial.X_pow_eq_monomial]
  have hwt : ∀ m ∈ D.support, a + (Finsupp.weight 1) m = N := by
    intro m hm
    have hm_ne : D.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    have hmul_mem : Finsupp.single c₀ a + m ∈ (MvPolynomial.X c₀ ^ a * D).support := by
      rw [hs, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul, one_mul]
      exact hm_ne
    have hw := hH (MvPolynomial.mem_support_iff.mp hmul_mem)
    rw [map_add] at hw
    have hsingle : (Finsupp.weight (1 : σ → ℕ)) (Finsupp.single c₀ a) = a := by
      simp [Finsupp.weight_apply]
    rwa [hsingle] at hw
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hD0
  have hle : a ≤ N := by
    have := hwt m₀ hm₀
    omega
  refine ⟨hle, fun m hm => ?_⟩
  have hm' : m ∈ D.support := MvPolynomial.mem_support_iff.mpr hm
  have := hwt m hm'
  omega

end PolyUFDHelpers

namespace IshiSystem

/-! ### Section 3: Recursive Definition of `basicRelInv` and `basicSigma` -/

section Construction

/-- Extract the `X_0`-exponent and primitive quotient on `S : IshiSystem (r + 1)`. -/
private noncomputable def cancelXZero {r : ℕ} (S : IshiSystem (r + 1))
    (F : MvPolynomial S.CoordIdx ℝ) : ℕ × MvPolynomial S.CoordIdx ℝ :=
  let p := MvPolynomial.optionEquivLeft ℝ S.RestIdx (MvPolynomial.rename S.coordSplitEquiv F)
  let a := p.natTrailingDegree
  (a, MvPolynomial.rename S.coordSplitEquiv.symm
    ((MvPolynomial.optionEquivLeft ℝ S.RestIdx).symm (polyShiftDown p a)))

private lemma cancelXZero_mul {r : ℕ} (S : IshiSystem (r + 1)) (F : MvPolynomial S.CoordIdx ℝ) :
    MvPolynomial.X (Sum.inl 0) ^ (S.cancelXZero F).1 * (S.cancelXZero F).2 = F := by
  dsimp only [cancelXZero]
  set p := MvPolynomial.optionEquivLeft ℝ S.RestIdx (MvPolynomial.rename S.coordSplitEquiv F)
  apply (MvPolynomial.renameEquiv ℝ S.coordSplitEquiv).injective
  apply (MvPolynomial.optionEquivLeft ℝ S.RestIdx).injective
  simp only [map_mul, map_pow, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
    S.coordSplitEquiv_inl_zero, MvPolynomial.optionEquivLeft_X_none, MvPolynomial.rename_rename,
    S.coordSplitEquiv.self_comp_symm, MvPolynomial.rename_id_apply, AlgEquiv.apply_symm_apply]
  exact X_pow_mul_polyShiftDown p

private lemma cancelXZero_not_dvd {r : ℕ} (S : IshiSystem (r + 1))
    {F : MvPolynomial S.CoordIdx ℝ} (hF : F ≠ 0) :
    ¬ (MvPolynomial.X (Sum.inl 0) ∣ (S.cancelXZero F).2) := by
  dsimp only [cancelXZero]
  set p := MvPolynomial.optionEquivLeft ℝ S.RestIdx (MvPolynomial.rename S.coordSplitEquiv F)
  have hp : p ≠ 0 := by
    intro h0
    apply hF
    apply (MvPolynomial.renameEquiv ℝ S.coordSplitEquiv).injective
    apply (MvPolynomial.optionEquivLeft ℝ S.RestIdx).injective
    simpa [p] using h0
  rintro ⟨Q, hQ⟩
  have hQ' := congrArg (MvPolynomial.rename S.coordSplitEquiv) hQ
  simp only [map_mul, MvPolynomial.rename_X, S.coordSplitEquiv_inl_zero,
    MvPolynomial.rename_rename, S.coordSplitEquiv.self_comp_symm,
    MvPolynomial.rename_id_apply] at hQ'
  have hdvd : (MvPolynomial.X none : MvPolynomial (Option S.RestIdx) ℝ) ∣
      (MvPolynomial.optionEquivLeft ℝ S.RestIdx).symm (polyShiftDown p p.natTrailingDegree) :=
    ⟨MvPolynomial.rename S.coordSplitEquiv Q, hQ'⟩
  rw [option_X_none_dvd_iff, AlgEquiv.apply_symm_apply] at hdvd
  exact coeff_zero_polyShiftDown_ne_zero hp hdvd

/-- Canonical recursive construction of `(basicRelInv, basicSigma)` for any `S : IshiSystem r`. -/
noncomputable def basicData :
    ∀ {r : ℕ} (S : IshiSystem r),
      (Fin r → MvPolynomial S.CoordIdx ℝ) × Matrix (Fin r) (Fin r) ℕ
  | 0, _ => (fun j => Fin.elim0 j, fun j => Fin.elim0 j)
  | _ + 1, S =>
    let (Δ', σ') := S.tail.basicData
    let pair := fun k => S.cancelXZero (S.tailSchurAlgHom (Δ' k))
    let Δ : Fin (_ + 1) → MvPolynomial S.CoordIdx ℝ :=
      Fin.cases (MvPolynomial.X (Sum.inl 0)) (fun k => (pair k).2)
    let σ : Matrix (Fin (_ + 1)) (Fin (_ + 1)) ℕ := fun j i =>
      Fin.cases
        (Fin.cases 1 (fun _ => 0) i)
        (fun k => Fin.cases ((∑ m, σ' k m) - (pair k).1) (fun m => σ' k m) i)
        j
    (Δ, σ)

/-- The canonical basic relative invariants `Δ_1, ..., Δ_r` of `S : IshiSystem r`. -/
noncomputable def basicRelInv {r : ℕ} (S : IshiSystem r) :
    Fin r → MvPolynomial S.CoordIdx ℝ :=
  S.basicData.1

/-- The canonical degree matrix `σ` of `S : IshiSystem r`. -/
noncomputable def basicSigma {r : ℕ} (S : IshiSystem r) : Matrix (Fin r) (Fin r) ℕ :=
  S.basicData.2

/-- The exact power `a_k` of `X_0` cancelled in forming `S.basicRelInv k.succ`. -/
noncomputable def basicCancelExp {r : ℕ} (S : IshiSystem (r + 1)) (k : Fin r) : ℕ :=
  (S.cancelXZero (S.tailSchurAlgHom (S.tail.basicRelInv k))).1

@[simp]
theorem basicRelInv_zero {r : ℕ} (S : IshiSystem (r + 1)) :
    S.basicRelInv 0 = MvPolynomial.X (Sum.inl 0) := by
  rfl

theorem mul_basicRelInv_succ {r : ℕ} (S : IshiSystem (r + 1)) (k : Fin r) :
    MvPolynomial.X (Sum.inl 0) ^ S.basicCancelExp k * S.basicRelInv k.succ =
      S.tailSchurAlgHom (S.tail.basicRelInv k) := by
  exact S.cancelXZero_mul (S.tailSchurAlgHom (S.tail.basicRelInv k))

theorem evalPoly_basicRelInv_succ_mul {r : ℕ} (S : IshiSystem (r + 1)) (k : Fin r)
    (x : S.ambientSpace) :
    (S.diagVal x 0) ^ S.basicCancelExp k * S.evalPoly (S.basicRelInv k.succ) x =
      S.tail.evalPoly (S.tail.basicRelInv k) (S.tailSchurMap x) := by
  have h := congrArg (fun P => S.evalPoly P x) (S.mul_basicRelInv_succ k)
  simpa [S.evalPoly_tailSchurAlgHom] using h

@[simp]
theorem basicSigma_zero_zero {r : ℕ} (S : IshiSystem (r + 1)) :
    S.basicSigma 0 0 = 1 := by
  rfl

@[simp]
theorem basicSigma_zero_succ {r : ℕ} (S : IshiSystem (r + 1)) (m : Fin r) :
    S.basicSigma 0 m.succ = 0 := by
  rfl

@[simp]
theorem basicSigma_succ_zero {r : ℕ} (S : IshiSystem (r + 1)) (k : Fin r) :
    S.basicSigma k.succ 0 = (∑ m : Fin r, S.tail.basicSigma k m) - S.basicCancelExp k := by
  rfl

@[simp]
theorem basicSigma_succ_succ {r : ℕ} (S : IshiSystem (r + 1)) (k m : Fin r) :
    S.basicSigma k.succ m.succ = S.tail.basicSigma k m := by
  rfl

end Construction

/-! ### Section 4: Irreducibility, Principal Minors, Existence, and Uniqueness -/

section MainProofs

private lemma prime_rename_tail {r : ℕ} (S : IshiSystem (r + 1))
    {P₀ : MvPolynomial S.TailCoordIdx ℝ} (hP₀ : Irreducible P₀) :
    Prime (MvPolynomial.rename (some ∘ Sum.inr) P₀ : MvPolynomial (Option S.RestIdx) ℝ) := by
  have hp : Prime P₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP₀
  let eVar : Option S.RestIdx ≃ Option S.ColZeroIdx ⊕ S.TailCoordIdx :=
    { toFun
        | none => Sum.inl none
        | some (Sum.inl z) => Sum.inl (some z)
        | some (Sum.inr w) => Sum.inr w
      invFun
        | Sum.inl none => none
        | Sum.inl (some z) => some (Sum.inl z)
        | Sum.inr w => some (Sum.inr w)
      left_inv := fun o => by rcases o with _ | (z | w) <;> rfl
      right_inv := fun s => by rcases s with (_ | z) | w <;> rfl }
  let eAlg : MvPolynomial (Option S.RestIdx) ℝ ≃ₐ[ℝ]
      MvPolynomial (Option S.ColZeroIdx) (MvPolynomial S.TailCoordIdx ℝ) :=
    (MvPolynomial.renameEquiv ℝ eVar).trans
      (MvPolynomial.sumAlgEquiv ℝ (Option S.ColZeroIdx) S.TailCoordIdx)
  have himg : eAlg (MvPolynomial.rename (some ∘ Sum.inr) P₀) = MvPolynomial.C P₀ := by
    have hcomp : eAlg.toAlgHom.comp (MvPolynomial.rename (some ∘ Sum.inr)) =
        IsScalarTower.toAlgHom ℝ (MvPolynomial S.TailCoordIdx ℝ) _ := by
      apply MvPolynomial.algHom_ext
      intro w
      simp [eAlg, eVar]
    exact AlgHom.congr_fun hcomp P₀
  rw [← MulEquiv.prime_iff eAlg, himg]
  exact (MvPolynomial.prime_C_iff (Option S.ColZeroIdx)).mpr hp

private lemma not_X_none_dvd_rename_tail {r : ℕ} (S : IshiSystem (r + 1))
    {P₀ : MvPolynomial S.TailCoordIdx ℝ} (hP₀ : P₀ ≠ 0) :
    ¬ ((MvPolynomial.X none : MvPolynomial (Option S.RestIdx) ℝ) ∣
      MvPolynomial.rename (some ∘ Sum.inr) P₀) := by
  rw [option_X_none_dvd_iff]
  have hcomp : (MvPolynomial.optionEquivLeft ℝ S.RestIdx).toAlgHom.comp
      (MvPolynomial.rename (some ∘ Sum.inr)) =
      (Algebra.algHom ℝ (MvPolynomial S.RestIdx ℝ) _).comp (MvPolynomial.rename Sum.inr) := by
    apply MvPolynomial.algHom_ext
    intro w
    simp [Algebra.algHom]
  have heq : MvPolynomial.optionEquivLeft ℝ S.RestIdx (MvPolynomial.rename (some ∘ Sum.inr) P₀) =
      Polynomial.C (MvPolynomial.rename Sum.inr P₀) :=
    AlgHom.congr_fun hcomp P₀
  rw [heq, Polynomial.coeff_C_zero]
  exact (MvPolynomial.rename_eq_zero_iff_of_injective P₀ Sum.inr_injective).not.mpr hP₀

private lemma irreducible_basicRelInv_succ {r : ℕ} (S : IshiSystem (r + 1)) (k : Fin r)
    (hirr : Irreducible (S.tail.basicRelInv k))
    {d : ℕ} (hhom : (S.tail.basicRelInv k).IsHomogeneous d) :
    Irreducible (S.basicRelInv k.succ) := by
  let P₀ : MvPolynomial S.TailCoordIdx ℝ :=
    basisChangeAlgEquiv S.tail.coordBasis S.inheritedTailBasis (S.tail.basicRelInv k)
  have hP₀_irr : Irreducible P₀ :=
    (irreducible_basisChangeAlgEquiv_iff S.tail.coordBasis S.inheritedTailBasis _).mpr hirr
  have hP₀_hom : P₀.IsHomogeneous d :=
    (isHomogeneous_basisChangeAlgEquiv_iff S.tail.coordBasis S.inheritedTailBasis _ d).mpr hhom
  let F := S.tailSchurAlgHom (S.tail.basicRelInv k)
  have hF_ne : F ≠ 0 :=
    (map_ne_zero_iff S.tailSchurAlgHom S.tailSchurAlgHom_injective).mpr hirr.ne_zero
  let D : MvPolynomial (Option S.RestIdx) ℝ :=
    MvPolynomial.rename S.coordSplitEquiv (S.basicRelInv k.succ)
  suffices Irreducible D by
    have heq : S.basicRelInv k.succ = MvPolynomial.renameEquiv ℝ S.coordSplitEquiv.symm D := by
      simp [D, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename,
        S.coordSplitEquiv.symm_comp_self]
    rw [heq]
    exact (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv ℝ S.coordSplitEquiv.symm)).mpr this
  let a := S.basicCancelExp k
  have hmulD : (MvPolynomial.X none : MvPolynomial (Option S.RestIdx) ℝ) ^ a * D =
      S.splitSchurPhi (MvPolynomial.rename (some ∘ Sum.inr) P₀) := by
    have h1 := congrArg (MvPolynomial.rename S.coordSplitEquiv) (S.mul_basicRelInv_succ k)
    rw [S.tailSchurAlgHom_apply] at h1
    simpa [a, D, P₀, MvPolynomial.rename_rename, S.coordSplitEquiv.self_comp_symm] using h1
  have hndvdD : ¬ ((MvPolynomial.X none : MvPolynomial (Option S.RestIdx) ℝ) ∣ D) := by
    rintro ⟨Q, hQ⟩
    apply S.cancelXZero_not_dvd hF_ne
    refine ⟨MvPolynomial.rename S.coordSplitEquiv.symm Q, ?_⟩
    have h1 := congrArg (MvPolynomial.rename S.coordSplitEquiv.symm) hQ
    have h2 : S.basicRelInv k.succ =
        MvPolynomial.X (Sum.inl 0) * MvPolynomial.rename S.coordSplitEquiv.symm Q := by
      simpa [D, MvPolynomial.rename_rename, S.coordSplitEquiv.symm_comp_self] using h1
    exact h2
  have hPsi_eq : (MvPolynomial.X none) ^ a * S.splitSchurPsi D =
      (MvPolynomial.X none) ^ (2 * d) * MvPolynomial.rename (some ∘ Sum.inr) P₀ := by
    calc (MvPolynomial.X none) ^ a * S.splitSchurPsi D
        = S.splitSchurPsi ((MvPolynomial.X none) ^ a * D) := by simp
      _ = S.splitSchurTheta (MvPolynomial.rename (some ∘ Sum.inr) P₀) := by
          rw [hmulD, ← AlgHom.comp_apply, S.splitSchurPsi_comp_Phi]
      _ = (MvPolynomial.X none) ^ (2 * d) * MvPolynomial.rename (some ∘ Sum.inr) P₀ :=
          S.splitSchurTheta_rename_tail_homog hP₀_hom
  obtain ⟨hle_2d, hPsiD⟩ := prime_pow_cancel_of_not_dvd prime_X_none
    (S.not_X_none_dvd_rename_tail hP₀_irr.ne_zero) hPsi_eq
  have hnotUnitD : ¬ IsUnit D := by
    intro huD
    have huPsi : IsUnit (S.splitSchurPsi D) := huD.map S.splitSchurPsi.toRingHom.toMonoidHom
    rw [hPsiD] at huPsi
    have huRen : IsUnit
        (MvPolynomial.rename (some ∘ Sum.inr) P₀ : MvPolynomial (Option S.RestIdx) ℝ) :=
      isUnit_of_mul_isUnit_right huPsi
    let projW : MvPolynomial (Option S.RestIdx) ℝ →ₐ[ℝ] MvPolynomial S.TailCoordIdx ℝ :=
      MvPolynomial.aeval fun o => match o with
        | none => 0
        | some (Sum.inl _) => 0
        | some (Sum.inr w) => MvPolynomial.X w
    have hproj : projW (MvPolynomial.rename (some ∘ Sum.inr) P₀) = P₀ := by
      have hc : projW.comp (MvPolynomial.rename (some ∘ Sum.inr)) = AlgHom.id ℝ _ := by
        apply MvPolynomial.algHom_ext; intro w; simp [projW]
      exact AlgHom.congr_fun hc P₀
    have huP₀ : IsUnit P₀ := by
      rw [← hproj]
      exact huRen.map projW.toRingHom.toMonoidHom
    exact hP₀_irr.not_isUnit huP₀
  refine ⟨hnotUnitD, fun G H hGH => ?_⟩
  have hprod : S.splitSchurPsi G * S.splitSchurPsi H =
      (MvPolynomial.X none) ^ (2 * d - a) * MvPolynomial.rename (some ∘ Sum.inr) P₀ := by
    rw [← map_mul, ← hGH, hPsiD]
  have hprimeW : Prime (MvPolynomial.rename (some ∘ Sum.inr) P₀ :
      MvPolynomial (Option S.RestIdx) ℝ) := S.prime_rename_tail hP₀_irr
  have hunit_of_mul_X_pow : ∀ {U V : MvPolynomial (Option S.RestIdx) ℝ},
      U ∣ D → S.splitSchurPsi U * V = (MvPolynomial.X none) ^ (2 * d - a) → IsUnit U := by
    intro U V hUD hUV
    obtain ⟨c, b, hc, hPsiU⟩ := eq_C_mul_X_pow_of_mul_eq_X_pow hUV
    have hU : U = MvPolynomial.C c * (MvPolynomial.X none) ^ b := by
      apply S.splitSchurTheta_injective
      calc S.splitSchurTheta U = S.splitSchurPhi (S.splitSchurPsi U) := by
            rw [← AlgHom.comp_apply, S.splitSchurPhi_comp_Psi]
        _ = MvPolynomial.C c * (MvPolynomial.X none) ^ b := by
            rw [hPsiU]; simp
        _ = S.splitSchurTheta (MvPolynomial.C c * (MvPolynomial.X none) ^ b) := by
            simp
    cases b with
    | zero =>
      rw [hU, pow_zero, mul_one]
      exact (IsUnit.mk0 c hc).map MvPolynomial.C
    | succ b' =>
      exfalso
      apply hndvdD
      refine dvd_trans ?_ hUD
      rw [hU, pow_succ']
      exact ⟨MvPolynomial.C c * (MvPolynomial.X none) ^ b', by ring⟩
  have hdvd : MvPolynomial.rename (some ∘ Sum.inr) P₀ ∣ S.splitSchurPsi G * S.splitSchurPsi H :=
    ⟨(MvPolynomial.X none) ^ (2 * d - a), by rw [hprod, mul_comm]⟩
  rcases hprimeW.dvd_or_dvd hdvd with ⟨Q, hQ⟩ | ⟨Q, hQ⟩
  · right
    have hHQ : S.splitSchurPsi H * Q = (MvPolynomial.X none) ^ (2 * d - a) := by
      apply mul_left_cancel₀ hprimeW.ne_zero
      calc MvPolynomial.rename (some ∘ Sum.inr) P₀ * (S.splitSchurPsi H * Q)
          = S.splitSchurPsi G * S.splitSchurPsi H := by rw [hQ]; ring
        _ = MvPolynomial.rename (some ∘ Sum.inr) P₀ * (MvPolynomial.X none) ^ (2 * d - a) := by
            rw [hprod, mul_comm]
    exact hunit_of_mul_X_pow ⟨G, by rw [hGH, mul_comm]⟩ hHQ
  · left
    have hGQ : S.splitSchurPsi G * Q = (MvPolynomial.X none) ^ (2 * d - a) := by
      apply mul_left_cancel₀ hprimeW.ne_zero
      calc MvPolynomial.rename (some ∘ Sum.inr) P₀ * (S.splitSchurPsi G * Q)
          = S.splitSchurPsi G * S.splitSchurPsi H := by rw [hQ]; ring
        _ = MvPolynomial.rename (some ∘ Sum.inr) P₀ * (MvPolynomial.X none) ^ (2 * d - a) := by
            rw [hprod, mul_comm]
    exact hunit_of_mul_X_pow ⟨H, hGH⟩ hGQ

private lemma blockPrincipalMinorPoly_zero_eq {r : ℕ} (S : IshiSystem (r + 1)) :
    S.blockPrincipalMinorPoly 0 = MvPolynomial.X (Sum.inl 0) ^ (S.n 0) := by
  apply MvPolynomial.funext
  intro f
  let x : S.ambientSpace := S.coordBasis.equivFun.symm f
  have hrepr : (S.coordBasis.repr x : S.CoordIdx → ℝ) = f :=
    S.coordBasis.equivFun.apply_symm_apply f
  rw [← hrepr, ← S.evalPoly_def, ← S.evalPoly_def, S.evalPoly_blockPrincipalMinorPoly,
    S.evalPoly_pow, S.evalPoly_X_inl]
  let e0 : {idx : S.BlockIdx // idx.1 ≤ (0 : Fin (r + 1))} ≃ Fin (S.n 0) :=
    { toFun := fun ⟨⟨i, a⟩, hi⟩ =>
        have hi0 : i = 0 := Fin.le_zero_iff.mp hi
        hi0 ▸ a
      invFun := fun a => ⟨⟨0, a⟩, le_refl 0⟩
      left_inv := fun ⟨⟨i, a⟩, hi⟩ => by
        have hi0 : i = 0 := Fin.le_zero_iff.mp hi
        subst hi0; rfl
      right_inv := fun a => rfl }
  rw [← Matrix.det_reindex_self e0]
  have hmat : Matrix.reindex e0 e0 (x.1.submatrix Subtype.val Subtype.val) =
      S.diagVal x 0 • (1 : Matrix (Fin (S.n 0)) (Fin (S.n 0)) ℝ) := by
    rw [← S.blockMat_diag_eq x 0]
    ext a b
    exact (blockMat_apply x.1 0 0 a b).symm
  rw [hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]

private lemma blockPrincipalMinorPoly_succ_schur {r : ℕ} (S : IshiSystem (r + 1)) (k : Fin r) :
    MvPolynomial.X (Sum.inl 0) ^ Fintype.card {idx : S.tail.BlockIdx // idx.1 ≤ k} *
        S.blockPrincipalMinorPoly k.succ =
      MvPolynomial.X (Sum.inl 0) ^ (S.n 0) *
        S.tailSchurAlgHom (S.tail.blockPrincipalMinorPoly k) := by
  let s : S.CoordIdx → Set ℝ := fun c => if c = Sum.inl 0 then Set.Ioi 0 else Set.univ
  have hs : ∀ c, (s c).Infinite := by
    intro c
    by_cases hc : c = Sum.inl 0
    · simp only [s, hc, ↓reduceIte]
      exact Set.Ioi_infinite 0
    · simp only [s, hc, ↓reduceIte, Set.infinite_univ]
  refine MvPolynomial.funext_set s hs fun f hf => ?_
  let x : S.ambientSpace := S.coordBasis.equivFun.symm f
  have hrepr : (S.coordBasis.repr x : S.CoordIdx → ℝ) = f :=
    S.coordBasis.equivFun.apply_symm_apply f
  have hx0_pos : 0 < S.diagVal x 0 := by
    have hmem := hf (Sum.inl 0) (Set.mem_univ _)
    simp only [s, ↓reduceIte, Set.mem_Ioi] at hmem
    rw [← S.coordBasis_repr_inl, hrepr]
    exact hmem
  rw [← hrepr, ← S.evalPoly_def, ← S.evalPoly_def]
  simp only [S.evalPoly_mul, S.evalPoly_pow, S.evalPoly_X_inl,
    S.evalPoly_blockPrincipalMinorPoly, S.evalPoly_tailSchurAlgHom,
    S.tail.evalPoly_blockPrincipalMinorPoly]
  let SubT := {idx : S.tail.BlockIdx // idx.1 ≤ k}
  let SubS := {idx : S.BlockIdx // idx.1 ≤ k.succ}
  let eBlock : SubS ≃ Fin (S.n 0) ⊕ SubT :=
    { toFun := fun ⟨⟨i, a⟩, hi⟩ =>
        Fin.cases (motive := fun i => Fin (S.n i) → i ≤ k.succ → Fin (S.n 0) ⊕ SubT)
          (fun a0 _ => Sum.inl a0)
          (fun i' ai hi' => Sum.inr ⟨⟨i', ai⟩, Fin.succ_le_succ_iff.mp hi'⟩)
          i a hi
      invFun
        | Sum.inl a0 => ⟨⟨0, a0⟩, Fin.zero_le _⟩
        | Sum.inr ⟨⟨i', ai⟩, hi'⟩ => ⟨⟨i'.succ, ai⟩, Fin.succ_le_succ_iff.mpr hi'⟩
      left_inv := fun ⟨⟨i, a⟩, hi⟩ => by
        cases i using Fin.cases <;> rfl
      right_inv := fun s' => by
        rcases s' with a0 | ⟨⟨i', ai⟩, hi'⟩ <;> rfl }
  let x0 := S.diagVal x 0
  let A : Matrix (Fin (S.n 0)) (Fin (S.n 0)) ℝ := x0 • 1
  let B : Matrix (Fin (S.n 0)) SubT ℝ := fun a0 ⟨⟨j', b⟩, _⟩ => x.1 ⟨0, a0⟩ ⟨j'.succ, b⟩
  let C : Matrix SubT (Fin (S.n 0)) ℝ := fun ⟨⟨i', a⟩, _⟩ b0 => x.1 ⟨i'.succ, a⟩ ⟨0, b0⟩
  let D : Matrix SubT SubT ℝ := fun ⟨⟨i', a⟩, _⟩ ⟨⟨j', b⟩, _⟩ => x.1 ⟨i'.succ, a⟩ ⟨j'.succ, b⟩
  have hreind : Matrix.reindex eBlock eBlock (x.1.submatrix Subtype.val Subtype.val) =
      Matrix.fromBlocks A B C D := by
    ext p q
    rcases p with a0 | ⟨⟨i', a⟩, hi'⟩ <;> rcases q with b0 | ⟨⟨j', b⟩, hj'⟩
    · have h00 := congrFun (congrFun (S.blockMat_diag_eq x 0) a0) b0
      simpa [eBlock, A, x0, blockMat_apply] using h00
    · rfl
    · rfl
    · rfl
  let _ : Invertible A :=
    ⟨x0⁻¹ • 1,
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hx0_pos.ne', one_smul, one_mul],
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ hx0_pos.ne', one_smul, one_mul]⟩
  have hinvA : ⅟A = x0⁻¹ • (1 : Matrix (Fin (S.n 0)) (Fin (S.n 0)) ℝ) := rfl
  rw [← Matrix.det_reindex_self eBlock, hreind, Matrix.det_fromBlocks₁₁]
  have hdetA : A.det = x0 ^ (S.n 0) := by simp [A]
  have hschur : x0 • (D - C * ⅟A * B) =
      (S.tailSchurMap x).1.submatrix (Subtype.val : SubT → S.tail.BlockIdx) Subtype.val := by
    have hsym := (S.mem_ambientSpace_iff.mp x.2).1
    have hBT : B = Cᵀ := by
      ext a0 ⟨⟨m, bm⟩, _⟩
      exact congrFun (congrFun hsym ⟨m.succ, bm⟩) ⟨0, a0⟩
    rw [hinvA, hBT, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_sub, smul_smul,
      mul_inv_cancel₀ hx0_pos.ne', one_smul]
    ext ⟨⟨i', a⟩, hi'⟩ ⟨⟨j', b⟩, hj'⟩
    have hblk := congrFun (congrFun (S.blockMat_tailSchurMap x i' j') a) b
    have hL : (x0 • D - C * Cᵀ) ⟨⟨i', a⟩, hi'⟩ ⟨⟨j', b⟩, hj'⟩ =
        x0 * x.1 ⟨i'.succ, a⟩ ⟨j'.succ, b⟩ -
          ∑ b0 : Fin (S.n 0), x.1 ⟨i'.succ, a⟩ ⟨0, b0⟩ * x.1 ⟨j'.succ, b⟩ ⟨0, b0⟩ := rfl
    have hR : (S.diagVal x 0 • blockMat x.1 i'.succ j'.succ -
          blockMat x.1 i'.succ 0 * (blockMat x.1 j'.succ 0)ᵀ) a b =
        x0 * x.1 ⟨i'.succ, a⟩ ⟨j'.succ, b⟩ -
          ∑ b0 : Fin (S.n 0), x.1 ⟨i'.succ, a⟩ ⟨0, b0⟩ * x.1 ⟨j'.succ, b⟩ ⟨0, b0⟩ := by
      let a' : Fin (S.n i'.succ) := a
      let b' : Fin (S.n j'.succ) := b
      change x0 * blockMat x.1 i'.succ j'.succ a' b' -
        ∑ b0 : Fin (S.n 0),
          blockMat x.1 i'.succ 0 a' b0 * blockMat x.1 j'.succ 0 b' b0 = _
      rw [blockMat_apply]
      refine congrArg (x0 * x.1 ⟨i'.succ, a'⟩ ⟨j'.succ, b'⟩ - ·)
        (Finset.sum_congr rfl fun b0 _ => ?_)
      rw [blockMat_apply, blockMat_apply]
    exact hL.trans
      (hR.symm.trans (hblk.symm.trans (blockMat_apply (S.tailSchurMap x).1 i' j' a b)))
  rw [hdetA, ← mul_assoc, mul_comm (x0 ^ Fintype.card SubT), mul_assoc,
    ← Matrix.det_smul, hschur]

private lemma prime_X_inl_zero {r : ℕ} (S : IshiSystem (r + 1)) :
    Prime (MvPolynomial.X (Sum.inl 0) : MvPolynomial S.CoordIdx ℝ) := by
  have heq : (MvPolynomial.X (Sum.inl 0) : MvPolynomial S.CoordIdx ℝ) =
      MvPolynomial.renameEquiv ℝ S.coordSplitEquiv.symm (MvPolynomial.X none) := by
    simp [MvPolynomial.renameEquiv_apply]
  rw [heq]
  exact (MulEquiv.prime_iff (MvPolynomial.renameEquiv ℝ S.coordSplitEquiv.symm)).mpr prime_X_none

private lemma eval_homog_smul {σ : Type*} {P : MvPolynomial σ ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) (c : ℝ) (f : σ → ℝ) :
    MvPolynomial.eval (c • f) P = c ^ d * MvPolynomial.eval f P := by
  classical
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i ∈ m.support, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP (MvPolynomial.mem_support_iff.mp hm)
  simp only [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow]
  have hprod : (m.prod fun i e => c ^ e * f i ^ e) = c ^ d * (m.prod fun i e => f i ^ e) := by
    change (∏ i ∈ m.support, c ^ m i * f i ^ m i) = c ^ d * ∏ i ∈ m.support, f i ^ m i
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]
  ring

private theorem basicData_spec :
    ∀ {r : ℕ} (S : IshiSystem r),
      S.IsBasicRelativeInvariants S.basicRelInv S.basicSigma ∧
      (∀ j : Fin r, ∀ h (_hh : S.IsLowerMat h) (x : S.ambientSpace)
        (hx : h * x.1 * hᵀ ∈ S.ambientSpace),
        S.evalPoly (S.basicRelInv j) ⟨h * x.1 * hᵀ, hx⟩ =
          (∏ i : Fin r, (S.diagCoeff h i) ^ (2 * S.basicSigma j i)) *
            S.evalPoly (S.basicRelInv j) x) ∧
      (∀ j : Fin r, ∃ (c : ℝ) (e : Fin r → ℕ),
        c ≠ 0 ∧ 0 < e j ∧ (∀ m : Fin r, j < m → e m = 0) ∧
        S.blockPrincipalMinorPoly j =
          MvPolynomial.C c * ∏ m : Fin r, S.basicRelInv m ^ e m)
  | 0, S => by
    refine ⟨?_, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
    rw [S.isBasicRelativeInvariants_iff]
    refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun x => ?_,
      fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun j => Fin.elim0 j, fun hr => (Nat.not_lt_zero 0 hr).elim, fun j => Fin.elim0 j⟩
    simp only [IsEmpty.forall_iff, iff_true, S.mem_cone_iff, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w hw => (hw (funext fun ⟨i, _⟩ => Fin.elim0 i)).elim⟩
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (S.mem_ambientSpace_iff.mp x.2).1
  | r + 1, S => by
    obtain ⟨hTail, hTailChar, hTailMinor⟩ := basicData_spec S.tail
    have hTail' := S.tail.isBasicRelativeInvariants_iff.mp hTail
    have hTailIrr := hTail'.1
    have hTailCone := hTail'.2.2.1
    have hTailDiag := hTail'.2.2.2.1
    have hTailHom := hTail'.2.2.2.2.1
    have hTailUnit := hTail'.2.2.2.2.2.1
    have hTailUpper := hTail'.2.2.2.2.2.2.1
    have hCancelNotDvd : ∀ k : Fin r, ¬ (MvPolynomial.X (Sum.inl 0) ∣ S.basicRelInv k.succ) :=
      fun k => S.cancelXZero_not_dvd
        ((map_ne_zero_iff S.tailSchurAlgHom S.tailSchurAlgHom_injective).mpr (hTailIrr k).ne_zero)
    have hIrr : ∀ j : Fin (r + 1), Irreducible (S.basicRelInv j) := by
      intro j
      cases j using Fin.cases with
      | zero => exact (S.prime_X_inl_zero).irreducible
      | succ k => exact S.irreducible_basicRelInv_succ k (hTailIrr k) (hTailHom k)
    have hExpLe : ∀ k : Fin r, S.basicCancelExp k ≤ ∑ m : Fin r, S.tail.basicSigma k m := by
      intro k
      let d_k := ∑ m : Fin r, S.tail.basicSigma k m
      let q : ℝ[X] := (MvPolynomial.aeval fun c : S.CoordIdx =>
        if c = Sum.inl 0 then (Polynomial.X : ℝ[X])
        else if ∃ m : Fin r, c = Sum.inl m.succ then 1 else 0) (S.basicRelInv k.succ)
      have hq_eval : ∀ t : ℝ,
          Polynomial.eval t (Polynomial.X ^ S.basicCancelExp k * q) = t ^ d_k := by
        intro t
        let d : Fin (r + 1) → ℝ := Fin.cases t (fun _ => 1)
        have hd_eval : Polynomial.eval t q = S.evalPoly (S.basicRelInv k.succ) (S.diagElem d) := by
          rw [S.evalPoly_def]
          let f₁ : MvPolynomial S.CoordIdx ℝ →ₐ[ℝ] ℝ :=
            (Polynomial.aeval t).comp (MvPolynomial.aeval fun c : S.CoordIdx =>
              if c = Sum.inl 0 then (Polynomial.X : ℝ[X])
              else if ∃ m : Fin r, c = Sum.inl m.succ then 1 else 0)
          let f₂ : MvPolynomial S.CoordIdx ℝ →ₐ[ℝ] ℝ :=
            MvPolynomial.aeval (S.coordBasis.repr (S.diagElem d))
          have hf : f₁ = f₂ := by
            apply MvPolynomial.algHom_ext
            intro c
            rcases c with i | ⟨p, ν⟩
            · cases i using Fin.cases with
              | zero => simp [f₁, f₂, d]
              | succ m =>
                have hne : (Sum.inl m.succ : S.CoordIdx) ≠ Sum.inl 0 := by simp
                simp [f₁, f₂, d, hne]
            · have hne : (Sum.inr ⟨p, ν⟩ : S.CoordIdx) ≠ Sum.inl 0 := by simp
              simp [f₁, f₂, hne]
          exact AlgHom.congr_fun hf (S.basicRelInv k.succ)
        have ht_diag : t = S.diagVal (S.diagElem d) 0 := by simp [d]
        rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hd_eval, ht_diag,
          S.evalPoly_basicRelInv_succ_mul, S.tailSchurMap_diagElem, hTailDiag k]
        simp [d, d_k, Finset.prod_pow_eq_pow_sum]
      have hpoly_eq : Polynomial.X ^ S.basicCancelExp k * q = (Polynomial.X : ℝ[X]) ^ d_k := by
        apply Polynomial.funext
        intro t
        rw [hq_eval t, Polynomial.eval_pow, Polynomial.eval_X]
      by_contra hgt
      have hlt : d_k < S.basicCancelExp k := not_le.mp hgt
      have hcoeff := congrArg (fun P : ℝ[X] => P.coeff d_k) hpoly_eq
      have hnot : ¬ S.basicCancelExp k ≤ d_k := not_le.mpr hlt
      rw [coeff_X_pow_mul_eq, Polynomial.coeff_X_pow_self] at hcoeff
      simp only [hnot, ↓reduceIte] at hcoeff
      exact zero_ne_one hcoeff
    have hHom : ∀ j : Fin (r + 1),
        (S.basicRelInv j).IsHomogeneous (∑ i : Fin (r + 1), S.basicSigma j i) := by
      intro j
      cases j using Fin.cases with
      | zero =>
        rw [Fin.sum_univ_succ, S.basicSigma_zero_zero]
        simp only [S.basicSigma_zero_succ, Finset.sum_const_zero, add_zero, S.basicRelInv_zero]
        exact MvPolynomial.isHomogeneous_X ℝ (Sum.inl 0)
      | succ k =>
        have hF_hom : (S.tailSchurAlgHom (S.tail.basicRelInv k)).IsHomogeneous
            (2 * ∑ m : Fin r, S.tail.basicSigma k m) :=
          S.isHomogeneous_tailSchurAlgHom (hTailHom k)
        rw [← S.mul_basicRelInv_succ k] at hF_hom
        obtain ⟨_, hD_hom⟩ := isHomogeneous_of_X_pow_mul (Sum.inl 0) (hIrr k.succ).ne_zero hF_hom
        have hdeg_eq : 2 * (∑ m : Fin r, S.tail.basicSigma k m) - S.basicCancelExp k =
            ∑ i : Fin (r + 1), S.basicSigma k.succ i := by
          rw [Fin.sum_univ_succ, S.basicSigma_succ_zero]
          simp only [S.basicSigma_succ_succ]
          have hle := hExpLe k
          omega
        rwa [hdeg_eq] at hD_hom
    have hDiag : ∀ j : Fin (r + 1), ∀ d : Fin (r + 1) → ℝ,
        S.evalPoly (S.basicRelInv j) (S.diagElem d) =
          ∏ i : Fin (r + 1), d i ^ S.basicSigma j i := by
      intro j
      cases j using Fin.cases with
      | zero =>
        intro d
        rw [Fin.prod_univ_succ, S.basicSigma_zero_zero, pow_one]
        simp [S.basicSigma_zero_succ]
      | succ k =>
        let Pdiag : MvPolynomial (Fin (r + 1)) ℝ :=
          (MvPolynomial.aeval fun c : S.CoordIdx => match c with
            | Sum.inl i => MvPolynomial.X i
            | Sum.inr _ => 0) (S.basicRelInv k.succ)
        let Qdiag : MvPolynomial (Fin (r + 1)) ℝ :=
          ∏ i : Fin (r + 1), MvPolynomial.X i ^ S.basicSigma k.succ i
        have hPeval : ∀ d : Fin (r + 1) → ℝ,
            MvPolynomial.eval d Pdiag = S.evalPoly (S.basicRelInv k.succ) (S.diagElem d) := by
          intro d
          rw [S.evalPoly_def]
          let f₁ : MvPolynomial S.CoordIdx ℝ →ₐ[ℝ] ℝ :=
            (MvPolynomial.aeval d).comp (MvPolynomial.aeval fun c : S.CoordIdx =>
              match c with
              | Sum.inl i => (MvPolynomial.X i : MvPolynomial (Fin (r + 1)) ℝ)
              | Sum.inr _ => 0)
          let f₂ : MvPolynomial S.CoordIdx ℝ →ₐ[ℝ] ℝ :=
            MvPolynomial.aeval (S.coordBasis.repr (S.diagElem d))
          have hf : f₁ = f₂ := by
            apply MvPolynomial.algHom_ext
            intro c; rcases c with i | ⟨p, ν⟩ <;> simp [f₁, f₂]
          exact AlgHom.congr_fun hf _
        have hPQ : Pdiag = Qdiag := by
          let s : Fin (r + 1) → Set ℝ := fun i => if i = 0 then Set.Ioi 0 else Set.univ
          have hs : ∀ i, (s i).Infinite := fun i => by
            by_cases hi : i = 0
            · simp only [s, hi, ↓reduceIte]; exact Set.Ioi_infinite 0
            · simp only [s, hi, ↓reduceIte, Set.infinite_univ]
          refine MvPolynomial.funext_set s hs fun d hd => ?_
          have hd0 : 0 < d 0 := by
            have := hd 0 (Set.mem_univ 0)
            simpa [s] using this
          have hQd : MvPolynomial.eval d Qdiag =
              ∏ i : Fin (r + 1), d i ^ S.basicSigma k.succ i := by
            simp [Qdiag]
          rw [hPeval d, hQd]
          apply mul_left_cancel₀ (pow_ne_zero (S.basicCancelExp k) hd0.ne')
          have hd0_eq : d 0 = S.diagVal (S.diagElem d) 0 := (S.diagVal_diagElem d 0).symm
          conv_lhs => rw [hd0_eq]
          rw [S.evalPoly_basicRelInv_succ_mul, S.tailSchurMap_diagElem, hTailDiag k,
            Fin.prod_univ_succ, S.basicSigma_succ_zero]
          simp only [S.basicSigma_succ_succ, mul_pow, Finset.prod_mul_distrib,
            Finset.prod_pow_eq_pow_sum]
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (hExpLe k)]
        intro d
        rw [← hPeval d, hPQ]
        simp [Qdiag]
    have hCone : ∀ x : S.ambientSpace,
        x ∈ S.cone ↔ ∀ j : Fin (r + 1), 0 < S.evalPoly (S.basicRelInv j) x := by
      intro x
      rw [S.mem_cone_iff_tailSchurMap, hTailCone, Fin.forall_fin_succ]
      rw [S.basicRelInv_zero, S.evalPoly_X_inl]
      constructor
      · rintro ⟨hx0, htail⟩
        refine ⟨hx0, fun k => ?_⟩
        have hpos := htail k
        rw [← S.evalPoly_basicRelInv_succ_mul] at hpos
        exact (mul_pos_iff_of_pos_left (pow_pos hx0 _)).mp hpos
      · rintro ⟨hx0, hsucc⟩
        refine ⟨hx0, fun k => ?_⟩
        rw [← S.evalPoly_basicRelInv_succ_mul]
        exact mul_pos (pow_pos hx0 _) (hsucc k)
    have hCharExplicit : ∀ j : Fin (r + 1), ∀ h (hh : S.IsLowerMat h) (x : S.ambientSpace)
        (hx : h * x.1 * hᵀ ∈ S.ambientSpace),
        S.evalPoly (S.basicRelInv j) ⟨h * x.1 * hᵀ, hx⟩ =
          (∏ i : Fin (r + 1), (S.diagCoeff h i) ^ (2 * S.basicSigma j i)) *
            S.evalPoly (S.basicRelInv j) x := by
      intro j h hh
      let L : S.ambientSpace →ₗ[ℝ] S.ambientSpace :=
        { toFun := fun x => ⟨h * x.1 * hᵀ, S.mul_ambient_mul_transpose_mem hh x.2⟩
          map_add' := fun x y => by apply Subtype.ext; simp [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c x => by apply Subtype.ext; simp }
      cases j using Fin.cases with
      | zero =>
        intro x hx
        have hsub : (⟨h * x.1 * hᵀ, hx⟩ : S.ambientSpace) = L x := rfl
        rw [hsub, S.basicRelInv_zero, S.evalPoly_X_inl, S.evalPoly_X_inl,
          Fin.prod_univ_succ, S.basicSigma_zero_zero, mul_one]
        simp only [S.basicSigma_zero_succ, mul_zero, pow_zero, Finset.prod_const_one, mul_one]
        have hh' := S.isLowerMat_iff.mp hh
        have hblk : blockMat (h * x.1 * hᵀ) 0 0 =
            ((S.diagCoeff h 0) ^ 2 * S.diagVal x 0) • 1 := by
          rw [blockMat_mul, Fin.sum_univ_succ, Finset.sum_eq_zero (fun m _ => by
            rw [blockMat_transpose, hh'.2.1 0 m.succ (Fin.succ_pos m), Matrix.transpose_zero,
              Matrix.mul_zero]), add_zero]
          rw [blockMat_mul, Fin.sum_univ_succ, Finset.sum_eq_zero (fun m _ => by
            rw [hh'.2.1 0 m.succ (Fin.succ_pos m), Matrix.zero_mul]), add_zero]
          rw [S.blockMat_diag_eq_of_isLowerMat hh 0, S.blockMat_diag_eq x 0, blockMat_transpose,
            S.blockMat_diag_eq_of_isLowerMat hh 0, Matrix.transpose_smul, Matrix.transpose_one,
            Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
          ext a b
          simp only [Matrix.smul_apply, smul_eq_mul]
          ring
        rw [S.diagVal_def]; change blockMat (h * x.1 * hᵀ) 0 0 ⟨0, S.hn 0⟩ ⟨0, S.hn 0⟩ = _
        rw [hblk]; simp
      | succ k =>
        let χval : ℝ := ∏ i : Fin (r + 1), (S.diagCoeff h i) ^ (2 * S.basicSigma k.succ i)
        let P_lhs : MvPolynomial S.CoordIdx ℝ :=
          (MvPolynomial.aeval fun c : S.CoordIdx =>
            ∑ c' : S.CoordIdx,
              MvPolynomial.C (S.coordBasis.repr (L (S.coordBasis c')) c) * MvPolynomial.X c')
            (S.basicRelInv k.succ)
        have hP_lhs_eval : ∀ x : S.ambientSpace,
            S.evalPoly P_lhs x = S.evalPoly (S.basicRelInv k.succ) (L x) := by
          intro x
          rw [S.evalPoly_def, S.evalPoly_def]
          let f₁ : MvPolynomial S.CoordIdx ℝ →ₐ[ℝ] ℝ :=
            (MvPolynomial.aeval (S.coordBasis.repr x)).comp
              (MvPolynomial.aeval fun c : S.CoordIdx =>
                ∑ c' : S.CoordIdx,
                  MvPolynomial.C (S.coordBasis.repr (L (S.coordBasis c')) c) *
                    (MvPolynomial.X c' : MvPolynomial S.CoordIdx ℝ))
          let f₂ : MvPolynomial S.CoordIdx ℝ →ₐ[ℝ] ℝ :=
            MvPolynomial.aeval (S.coordBasis.repr (L x))
          have hf : f₁ = f₂ := by
            apply MvPolynomial.algHom_ext
            intro c
            simp only [f₁, f₂, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_mul,
              MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
            have hfs : ∀ (s : Finset S.CoordIdx) (g : S.CoordIdx → (S.CoordIdx →₀ ℝ))
                (i : S.CoordIdx), (∑ a ∈ s, g a) i = ∑ a ∈ s, g a i := fun s g i => by
              classical
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha _ih => simp [Finset.sum_insert ha]
            have hlin := congrArg (fun v => S.coordBasis.repr (L v) c) (S.coordBasis.sum_repr x)
            simp only [map_sum, map_smul, hfs, Finsupp.coe_smul, Pi.smul_apply,
              smul_eq_mul] at hlin
            rw [← hlin]
            exact Finset.sum_congr rfl fun c' _ => mul_comm _ _
          exact AlgHom.congr_fun hf _
        have hPolyEq : P_lhs - MvPolynomial.C χval * S.basicRelInv k.succ = 0 := by
          refine S.eq_zero_of_evalPoly_eq_zero_on_open S.isOpen_cone
            ⟨S.idElem, S.idElem_mem_cone⟩ fun x hx_cone => ?_
          rw [S.evalPoly_sub, S.evalPoly_mul, S.evalPoly_C, hP_lhs_eval, sub_eq_zero]
          have hx0_pos : 0 < S.diagVal x 0 := (S.mem_cone_iff_tailSchurMap x).mp hx_cone |>.1
          let t0 := S.diagCoeff h 0
          have ht0_ne : t0 ≠ 0 := S.diagCoeff_ne_zero_of_isLowerMat hh 0
          have hLx0 : S.diagVal (L x) 0 = t0 ^ 2 * S.diagVal x 0 := by
            have hh' := S.isLowerMat_iff.mp hh
            have hblk : blockMat (h * x.1 * hᵀ) 0 0 = (t0 ^ 2 * S.diagVal x 0) • 1 := by
              rw [blockMat_mul, Fin.sum_univ_succ, Finset.sum_eq_zero (fun m _ => by
                rw [blockMat_transpose, hh'.2.1 0 m.succ (Fin.succ_pos m), Matrix.transpose_zero,
                  Matrix.mul_zero]), add_zero]
              rw [blockMat_mul, Fin.sum_univ_succ, Finset.sum_eq_zero (fun m _ => by
                rw [hh'.2.1 0 m.succ (Fin.succ_pos m), Matrix.zero_mul]), add_zero]
              rw [S.blockMat_diag_eq_of_isLowerMat hh 0, S.blockMat_diag_eq x 0,
                blockMat_transpose, S.blockMat_diag_eq_of_isLowerMat hh 0, Matrix.transpose_smul,
                Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
                Matrix.mul_one, smul_smul]
              ext a b
              simp only [Matrix.smul_apply, smul_eq_mul]
              ring
            rw [S.diagVal_def]
            change blockMat (h * x.1 * hᵀ) 0 0 ⟨0, S.hn 0⟩ ⟨0, S.hn 0⟩ = _
            rw [hblk]; simp
          have hLx0_ne : S.diagVal (L x) 0 ≠ 0 :=
            by rw [hLx0]; exact mul_ne_zero (pow_ne_zero 2 ht0_ne) hx0_pos.ne'
          apply mul_left_cancel₀ (pow_ne_zero (S.basicCancelExp k) hLx0_ne)
          rw [S.evalPoly_basicRelInv_succ_mul]
          let h' := S.tailLowerOf h
          have hh' : S.tail.IsLowerMat h' := S.isLowerMat_tailLowerOf hh
          let y_conj : S.tail.ambientSpace :=
            ⟨h' * (S.tailSchurMap x).1 * h'ᵀ,
              S.tail.mul_ambient_mul_transpose_mem hh' (S.tailSchurMap x).2⟩
          have hschur_eq : S.tailSchurMap (L x) = t0 ^ 2 • y_conj := by
            apply Subtype.ext
            exact S.tailSchurMap_conj_isLowerMat hh x
          have hsmul_eval : S.tail.evalPoly (S.tail.basicRelInv k) (t0 ^ 2 • y_conj) =
              (t0 ^ 2) ^ (∑ m : Fin r, S.tail.basicSigma k m) *
                S.tail.evalPoly (S.tail.basicRelInv k) y_conj := by
            rw [S.tail.evalPoly_def, S.tail.evalPoly_def, map_smul]
            exact eval_homog_smul (hTailHom k) (t0 ^ 2) (S.tail.coordBasis.repr y_conj)
          rw [hschur_eq, hsmul_eval, hTailChar k h' hh' (S.tailSchurMap x) _,
            ← S.evalPoly_basicRelInv_succ_mul, hLx0]
          dsimp only [χval, h']
          rw [Fin.prod_univ_succ, S.basicSigma_succ_zero]
          simp only [S.basicSigma_succ_succ, S.diagCoeff_tailLowerOf, mul_pow, ← pow_mul]
          have hexp : 2 * S.basicCancelExp k +
              2 * ((∑ m : Fin r, S.tail.basicSigma k m) - S.basicCancelExp k) =
              2 * ∑ m : Fin r, S.tail.basicSigma k m := by
            have := hExpLe k; omega
          calc t0 ^ (2 * ∑ m : Fin r, S.tail.basicSigma k m) *
                ((∏ m : Fin r, S.diagCoeff h m.succ ^ (2 * S.tail.basicSigma k m)) *
                  (S.diagVal x 0 ^ S.basicCancelExp k * S.evalPoly (S.basicRelInv k.succ) x))
              = t0 ^ (2 * ∑ m : Fin r, S.tail.basicSigma k m) *
                  (∏ m : Fin r, S.diagCoeff h m.succ ^ (2 * S.tail.basicSigma k m)) *
                  S.diagVal x 0 ^ S.basicCancelExp k * S.evalPoly (S.basicRelInv k.succ) x := by
                ring
            _ = t0 ^ (2 * S.basicCancelExp k) * S.diagVal x 0 ^ S.basicCancelExp k *
                  ((t0 ^ (2 * ((∑ m : Fin r, S.tail.basicSigma k m) - S.basicCancelExp k)) *
                    ∏ m : Fin r, S.diagCoeff h m.succ ^ (2 * S.tail.basicSigma k m)) *
                  S.evalPoly (S.basicRelInv k.succ) x) := by
                rw [← hexp, pow_add]; ring
        intro x hx
        have hpt := congrArg (fun Q => S.evalPoly Q x) (sub_eq_zero.mp hPolyEq)
        rw [S.evalPoly_mul, S.evalPoly_C, hP_lhs_eval] at hpt
        exact hpt
    have hMinorFact : ∀ j : Fin (r + 1), ∃ (c : ℝ) (e : Fin (r + 1) → ℕ),
        c ≠ 0 ∧ 0 < e j ∧ (∀ m : Fin (r + 1), j < m → e m = 0) ∧
        S.blockPrincipalMinorPoly j =
          MvPolynomial.C c * ∏ m : Fin (r + 1), S.basicRelInv m ^ e m := by
      intro j
      cases j using Fin.cases with
      | zero =>
        refine ⟨1, (Fin.cases (S.n 0) (fun _ => 0) : Fin (r + 1) → ℕ),
          one_ne_zero, by simpa using S.hn 0, ?_, ?_⟩
        · intro m hm
          cases m using Fin.cases with
          | zero => exact (lt_irrefl 0 hm).elim
          | succ m' => rfl
        · rw [S.blockPrincipalMinorPoly_zero_eq, Fin.prod_univ_succ]
          simp [S.basicRelInv_zero]
      | succ k =>
        obtain ⟨c', e', hc', he'k, he'gt, htk⟩ := hTailMinor k
        have hmap := congrArg S.tailSchurAlgHom htk
        simp only [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
          map_prod, map_pow, ← S.mul_basicRelInv_succ] at hmap
        have hprod_split :
            (∏ m : Fin r, (MvPolynomial.X (Sum.inl 0) ^ S.basicCancelExp m *
              S.basicRelInv m.succ) ^ e' m) =
            MvPolynomial.X (Sum.inl 0) ^ (∑ m : Fin r, S.basicCancelExp m * e' m) *
              ∏ m : Fin r, S.basicRelInv m.succ ^ e' m := by
          simp_rw [mul_pow, ← pow_mul]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        rw [hprod_split] at hmap
        have hschur := S.blockPrincipalMinorPoly_succ_schur k
        rw [hmap] at hschur
        let Qprod : MvPolynomial S.CoordIdx ℝ :=
          MvPolynomial.C c' * ∏ m : Fin r, S.basicRelInv m.succ ^ e' m
        have hrew : MvPolynomial.X (Sum.inl 0) ^ (S.n 0) *
            (MvPolynomial.C c' *
              (MvPolynomial.X (Sum.inl 0) ^ (∑ m : Fin r, S.basicCancelExp m * e' m) *
                ∏ m : Fin r, S.basicRelInv m.succ ^ e' m)) =
            MvPolynomial.X (Sum.inl 0) ^
              (S.n 0 + ∑ m : Fin r, S.basicCancelExp m * e' m) * Qprod := by
          dsimp only [Qprod]; rw [pow_add]; ring
        rw [hrew] at hschur
        have hndvdQ : ¬ (MvPolynomial.X (Sum.inl 0) ∣ Qprod) := by
          intro hdvd
          rcases S.prime_X_inl_zero.dvd_or_dvd hdvd with hC | hP
          · exact S.prime_X_inl_zero.not_isUnit
              (isUnit_of_dvd_unit hC ((IsUnit.mk0 c' hc').map MvPolynomial.C))
          · obtain ⟨m, _, hm_dvd⟩ := Prime.exists_mem_finset_dvd S.prime_X_inl_zero hP
            exact hCancelNotDvd m (S.prime_X_inl_zero.dvd_of_dvd_pow hm_dvd)
        obtain ⟨_, hM_eq⟩ := prime_pow_cancel_of_not_dvd S.prime_X_inl_zero hndvdQ hschur
        let e0 := (S.n 0 + ∑ m : Fin r, S.basicCancelExp m * e' m) -
          Fintype.card {idx : S.tail.BlockIdx // idx.1 ≤ k}
        refine ⟨c', (Fin.cases e0 e' : Fin (r + 1) → ℕ), hc', by simpa using he'k, ?_, ?_⟩
        · intro m hm
          cases m using Fin.cases with
          | zero => exact (Fin.not_lt_zero k.succ hm).elim
          | succ m' => exact he'gt m' (Fin.succ_lt_succ_iff.mp hm)
        · rw [hM_eq, Fin.prod_univ_succ]
          dsimp only [Qprod, e0]
          simp only [Fin.cases_zero, Fin.cases_succ, S.basicRelInv_zero]
          ring
    refine ⟨?_, hCharExplicit, hMinorFact⟩
    rw [S.isBasicRelativeInvariants_iff]
    refine ⟨hIrr, fun j => ?_, hCone, hDiag, hHom, fun j => ?_, fun j m hjm => ?_,
      fun _ => rfl, fun j => ?_⟩
    · refine ⟨fun h _ => ∏ i : Fin (r + 1), (S.diagCoeff h i) ^ (2 * S.basicSigma j i),
        fun h hh => Finset.prod_ne_zero_iff.mpr fun i _ =>
          pow_ne_zero _ (S.diagCoeff_ne_zero_of_isLowerMat hh i),
        hCharExplicit j⟩
    · cases j using Fin.cases with
      | zero => rfl
      | succ k => exact hTailUnit k
    · cases j using Fin.cases with
      | zero =>
        cases m using Fin.cases with
        | zero => exact (lt_irrefl 0 hjm).elim
        | succ m' => rfl
      | succ k =>
        cases m using Fin.cases with
        | zero => exact (Fin.not_lt_zero k.succ hjm).elim
        | succ m' => exact hTailUpper k m' (Fin.succ_lt_succ_iff.mp hjm)
    · obtain ⟨c, e, _, hej, _, hfact⟩ := hMinorFact j
      rw [hfact]
      refine dvd_mul_of_dvd_right ?_ _
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
      exact dvd_pow_self _ (Nat.ne_of_gt hej)

/-- Existence of basic relative invariants: `(S.basicRelInv, S.basicSigma)` satisfies
`S.IsBasicRelativeInvariants`. -/
theorem isBasicRelativeInvariants_basicRelInv {r : ℕ} (S : IshiSystem r) :
    S.IsBasicRelativeInvariants S.basicRelInv S.basicSigma := by
  exact (basicData_spec S).1

/-- Every Ishi system `S : IshiSystem r` admits basic relative invariants. -/
theorem exists_isBasicRelativeInvariants {r : ℕ} (S : IshiSystem r) :
    ∃ (Δ : Fin r → MvPolynomial S.CoordIdx ℝ) (σ : Matrix (Fin r) (Fin r) ℕ),
      S.IsBasicRelativeInvariants Δ σ := by
  exact ⟨S.basicRelInv, S.basicSigma, S.isBasicRelativeInvariants_basicRelInv⟩

/-- Explicit relative-invariance character formula for `S.basicRelInv`. -/
theorem evalPoly_basicRelInv_conj {r : ℕ} (S : IshiSystem r) (j : Fin r)
    {h : Matrix S.BlockIdx S.BlockIdx ℝ} (hh : S.IsLowerMat h) (x : S.ambientSpace)
    (hx : h * x.1 * hᵀ ∈ S.ambientSpace) :
    S.evalPoly (S.basicRelInv j) ⟨h * x.1 * hᵀ, hx⟩ =
      (∏ i : Fin r, (S.diagCoeff h i) ^ (2 * S.basicSigma j i)) *
        S.evalPoly (S.basicRelInv j) x := by
  exact (basicData_spec S).2.1 j h hh x hx

/-- `S.basicCancelExp k` never exceeds `∑ m, S.tail.basicSigma k m`. -/
theorem basicCancelExp_le_tailDegree {r : ℕ} (S : IshiSystem (r + 1)) (k : Fin r) :
    S.basicCancelExp k ≤ ∑ m : Fin r, S.tail.basicSigma k m := by
  have hS := S.isBasicRelativeInvariants_iff.mp S.isBasicRelativeInvariants_basicRelInv
  have hT := S.tail.isBasicRelativeInvariants_iff.mp S.tail.isBasicRelativeInvariants_basicRelInv
  have h1 := IsBasicRelativeInvariants.totalDegree_eq S S.isBasicRelativeInvariants_basicRelInv
    k.succ
  have hF_hom : (S.tailSchurAlgHom (S.tail.basicRelInv k)).IsHomogeneous
      (2 * ∑ m : Fin r, S.tail.basicSigma k m) :=
    S.isHomogeneous_tailSchurAlgHom (hT.2.2.2.2.1 k)
  rw [← S.mul_basicRelInv_succ k] at hF_hom
  obtain ⟨_, hD_hom⟩ := isHomogeneous_of_X_pow_mul (Sum.inl 0) (hS.1 k.succ).ne_zero hF_hom
  have h2 := hD_hom.totalDegree (hS.1 k.succ).ne_zero
  rw [h1, Fin.sum_univ_succ, S.basicSigma_succ_zero] at h2
  simp only [S.basicSigma_succ_succ] at h2
  omega

/-- `X_0` does not divide `S.basicRelInv k.succ`. -/
theorem not_X_zero_dvd_basicRelInv_succ {r : ℕ} (S : IshiSystem (r + 1)) (k : Fin r) :
    ¬ (MvPolynomial.X (Sum.inl 0) ∣ S.basicRelInv k.succ) := by
  have hT := S.tail.isBasicRelativeInvariants_iff.mp S.tail.isBasicRelativeInvariants_basicRelInv
  exact S.cancelXZero_not_dvd
    ((map_ne_zero_iff S.tailSchurAlgHom S.tailSchurAlgHom_injective).mpr (hT.1 k).ne_zero)

/-- Non-vanishing of `S.basicRelInv k.succ` on the hyperplane `S.diagVal x 0 = 0`. -/
theorem exists_diagVal_zero_evalPoly_basicRelInv_succ_ne_zero {r : ℕ} (S : IshiSystem (r + 1))
    (k : Fin r) :
    ∃ x : S.ambientSpace, S.diagVal x 0 = 0 ∧ S.evalPoly (S.basicRelInv k.succ) x ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_and, not_ne_iff] at hall
  let D : MvPolynomial (Option S.RestIdx) ℝ :=
    MvPolynomial.rename S.coordSplitEquiv (S.basicRelInv k.succ)
  let c0 : MvPolynomial S.RestIdx ℝ := (MvPolynomial.optionEquivLeft ℝ S.RestIdx D).coeff 0
  have hc0_zero : c0 = 0 := by
    apply MvPolynomial.funext
    intro g
    rw [map_zero]
    let f : S.CoordIdx → ℝ := fun c =>
      match S.coordSplitEquiv c with
      | none => 0
      | some w => g w
    let x : S.ambientSpace := S.coordBasis.equivFun.symm f
    have hrepr : (S.coordBasis.repr x : S.CoordIdx → ℝ) = f :=
      S.coordBasis.equivFun.apply_symm_apply f
    have hx0 : S.diagVal x 0 = 0 := by
      rw [← S.coordBasis_repr_inl, hrepr]
      simp [f]
    have hval0 := hall x hx0
    rw [S.evalPoly_def, hrepr] at hval0
    have hD_eval : MvPolynomial.eval (fun o : Option S.RestIdx => Option.elim o 0 g) D = 0 := by
      rw [MvPolynomial.eval_rename]
      have hfg : ((fun o : Option S.RestIdx => Option.elim o 0 g) ∘ S.coordSplitEquiv) = f := by
        ext c; dsimp only [Function.comp_apply, f]; cases S.coordSplitEquiv c <;> rfl
      rwa [hfg]
    rw [MvPolynomial.optionEquivLeft_elim_eval, poly_eval_zero,
      Polynomial.coeff_map] at hD_eval
    exact hD_eval
  have hdvd : (MvPolynomial.X none : MvPolynomial (Option S.RestIdx) ℝ) ∣ D :=
    (option_X_none_dvd_iff D).mpr hc0_zero
  rcases hdvd with ⟨Q, hQ⟩
  apply S.not_X_zero_dvd_basicRelInv_succ k
  refine ⟨MvPolynomial.rename S.coordSplitEquiv.symm Q, ?_⟩
  have h1 := congrArg (MvPolynomial.rename S.coordSplitEquiv.symm) hQ
  simpa [D, MvPolynomial.rename_rename, S.coordSplitEquiv.symm_comp_self] using h1

/-- Uniqueness of `(Δ, σ)` against the canonical `(S.basicRelInv, S.basicSigma)`. -/
theorem IsBasicRelativeInvariants.eq_basicRelInv {r : ℕ} {S : IshiSystem r}
    {Δ : Fin r → MvPolynomial S.CoordIdx ℝ} {σ : Matrix (Fin r) (Fin r) ℕ}
    (h : S.IsBasicRelativeInvariants Δ σ) :
    Δ = S.basicRelInv ∧ σ = S.basicSigma := by
  have h' := S.isBasicRelativeInvariants_iff.mp h
  have hCanon := S.isBasicRelativeInvariants_iff.mp S.isBasicRelativeInvariants_basicRelInv
  have hΔ_eq : ∀ j : Fin r, Δ j = S.basicRelInv j := by
    intro j
    obtain ⟨c, e, hc, _, he_gt, hminor⟩ := (basicData_spec S).2.2 j
    have hdvd := h'.2.2.2.2.2.2.2.2 j
    rw [hminor] at hdvd
    have hp : Prime (Δ j) := UniqueFactorizationMonoid.irreducible_iff_prime.mp (h'.1 j)
    rcases hp.dvd_or_dvd hdvd with hC | hprod
    · exfalso
      exact hp.not_isUnit (isUnit_of_dvd_unit hC ((IsUnit.mk0 c hc).map MvPolynomial.C))
    · obtain ⟨m, _, hm_pow⟩ := Prime.exists_mem_finset_dvd hp hprod
      have hm_le : m ≤ j := by
        by_contra hgt
        have hzero : e m = 0 := he_gt m (not_le.mp hgt)
        rw [hzero, pow_zero] at hm_pow
        exact hp.not_isUnit (isUnit_of_dvd_one hm_pow)
      have hm_dvd : Δ j ∣ S.basicRelInv m := hp.dvd_of_dvd_pow hm_pow
      rcases hm_dvd with ⟨U, hU⟩
      have hu : IsUnit U := by
        rcases (hCanon.1 m).isUnit_or_isUnit hU with huΔ | huU
        · exact ((h'.1 j).not_isUnit huΔ).elim
        · exact huU
      obtain ⟨α, hα, rfl⟩ := (isUnit_mvPoly_iff U).mp hu
      have hα1 : α = 1 := by
        have hpt := congrArg (fun P => S.evalPoly P (S.diagElem (fun _ => 1))) hU
        simp only [S.evalPoly_mul, S.evalPoly_C, h'.2.2.2.1 j, hCanon.2.2.2.1 m,
          one_pow, Finset.prod_const_one, one_mul] at hpt
        exact hpt.symm
      subst hα1
      rw [map_one, mul_one] at hU
      have hmj : m = j := by
        by_contra hne
        have hlt : m < j := lt_of_le_of_ne hm_le hne
        let d : Fin r → ℝ := fun k => if k = j then 2 else 1
        have hpt := congrArg (fun P => S.evalPoly P (S.diagElem d)) hU
        rw [hCanon.2.2.2.1 m, h'.2.2.2.1 j] at hpt
        have hLHS : (∏ k : Fin r, d k ^ S.basicSigma m k) = 1 := by
          refine Finset.prod_eq_one fun k _ => ?_
          by_cases hkj : k = j
          · subst hkj; rw [hCanon.2.2.2.2.2.2.1 m k hlt, pow_zero]
          · simp [d, hkj]
        have hRHS : (∏ k : Fin r, d k ^ σ j k) = 2 := by
          rw [Finset.prod_eq_single j]
          · simp [d, h'.2.2.2.2.2.1 j]
          · intro k _ hkj; simp [d, hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hLHS, hRHS] at hpt
        norm_num at hpt
      subst hmj
      exact hU.symm
  refine ⟨funext hΔ_eq, ?_⟩
  ext j p
  let d : Fin r → ℝ := fun k => if k = p then 2 else 1
  have hpt := congrArg (fun P => S.evalPoly P (S.diagElem d)) (hΔ_eq j)
  rw [h'.2.2.2.1 j, hCanon.2.2.2.1 j] at hpt
  have h1 : (∏ k : Fin r, d k ^ σ j k) = (2 : ℝ) ^ σ j p := by
    rw [Finset.prod_eq_single p]
    · simp [d]
    · intro k _ hkp; simp [d, hkp]
    · intro hp'; exact absurd (Finset.mem_univ p) hp'
  have h2 : (∏ k : Fin r, d k ^ S.basicSigma j k) = (2 : ℝ) ^ S.basicSigma j p := by
    rw [Finset.prod_eq_single p]
    · simp [d]
    · intro k _ hkp; simp [d, hkp]
    · intro hp'; exact absurd (Finset.mem_univ p) hp'
  rw [h1, h2] at hpt
  have hnat : (2 : ℕ) ^ σ j p = (2 : ℕ) ^ S.basicSigma j p := by exact_mod_cast hpt
  exact Nat.pow_right_injective (by decide : 1 < 2) hnat

/-- Full uniqueness of basic relative invariants and their degree matrix. -/
theorem IsBasicRelativeInvariants.unique {r : ℕ} {S : IshiSystem r}
    {Δ₁ Δ₂ : Fin r → MvPolynomial S.CoordIdx ℝ} {σ₁ σ₂ : Matrix (Fin r) (Fin r) ℕ}
    (h₁ : S.IsBasicRelativeInvariants Δ₁ σ₁) (h₂ : S.IsBasicRelativeInvariants Δ₂ σ₂) :
    Δ₁ = Δ₂ ∧ σ₁ = σ₂ := by
  obtain ⟨rfl, rfl⟩ := h₁.eq_basicRelInv
  obtain ⟨rfl, rfl⟩ := h₂.eq_basicRelInv
  exact ⟨rfl, rfl⟩

end MainProofs

end IshiSystem

end Papers.arxiv_2405_09089
