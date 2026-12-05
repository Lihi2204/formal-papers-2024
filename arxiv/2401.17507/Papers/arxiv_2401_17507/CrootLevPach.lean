module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Dmitrii Zakharov, "On skew corner-free sets", arXiv:2401.17507v1,
https://arxiv.org/abs/2401.17507v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_17507/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Croot–Lev–Pach Polynomial Method and Chernoff Exponent for Skew Corner-Free Sets

This module develops the polynomial-method, monomial-duality, and analytic Chernoff-bound
infrastructure over finite fields `ZMod q` used to bound skew corner-free subsets of
`(Fin n → ZMod q) × (Fin n → ZMod q)`:

1. **`q`-Power-Free Monomials and Polynomial Function Spaces**: Multi-indices
   `powerFreeMonomials q n d`, their cardinalities `monomialCount q n d`, multivariate monomials
   `monomialMvPoly`, polynomial evaluation functions `monomialFun`, and the spanned subspace
   `polyFunSubspace q n d`, together with its characterization as the `MvPolynomial.evalₗ` image
   of `MvPolynomial.restrictDegree (Fin n) (ZMod q) (q - 1) ⊓
   MvPolynomial.restrictTotalDegree (Fin n) (ZMod q) d`, linear independence of `monomialFun` over
   `ZMod q` for prime `q`, and the exact dimension formula
   `Module.finrank (ZMod q) (polyFunSubspace q n d) = monomialCount q n d`.
2. **Croot–Lev–Pach Rank Bound and Shift-Difference Stability**: The bivariate power-free subspace
   `bivarPolyFunSubspace q n d`, the Croot–Lev–Pach matrix rank bound
   `rank_matrix_le_two_mul_monomialCount`, invariance under `(y, z) ↦ P (x + y - z)`
   (`translate_sub_mem_bivarPolyFunSubspace`), and the resulting rank bound
   `rank_translateSubMatrix_le`.
3. **Maximum-Support Subspace Vector**: Existence of a vector `P ∈ V` in any subspace
   `V : Submodule K (I → K)` whose support has cardinality at least `Module.finrank K V`
   (`Submodule.exists_mem_finrank_le_card_support`).
4. **Degree-Complement Monomial Duality**: Bijective identification of `q ^ n - monomialCount q n d`
   with monomials of degree strictly less than `(q - 1) * n - d`
   (`pow_sub_monomialCount_eq_card_lt`), the exact identity `pow_sub_monomialCount_eq_sub_one` for
   `d < (q - 1) * n`, the unconditional upper bound `pow_sub_monomialCount_le`, and the sharp
   three-monomial bound `two_mul_monomialCount_add_pow_sub_le` at `d = 2 * ((q - 1) * n) / 3`.
5. **Chernoff Exponent `c_q` and Exponential Monomial Decay**: The generating-function ratio
   `skewCornerChernoffFun`, its infimum `skewCornerChernoffInf` on `Set.Ioo 0 1`, and the positive
   exponent `skewCornerExp`, satisfying `(q : ℝ) ^ (1 - skewCornerExp q) = skewCornerChernoffInf q`,
   `0 < skewCornerExp q ≤ 1`, and
   `(monomialCount q n (((q - 1) * n) / 3) : ℝ) ≤ (q : ℝ) ^ ((1 - skewCornerExp q) * (n : ℝ))` for
   every integer `q ≥ 2`.

## Main declarations

* `powerFreeMonomials`, `powerFreeMonomials_def`, `mem_powerFreeMonomials`
* `monomialCount`, `monomialCount_def`, `monomialCount_zero_vars`, `monomialCount_mono`,
  `monomialCount_le_pow`
* `monomialMvPoly`, `monomialMvPoly_def`, `monomialFun`, `monomialFun_def`, `eval_monomialMvPoly`
* `polyFunSubspace`, `polyFunSubspace_def`, `monomialFun_mem_polyFunSubspace`,
  `polyFunSubspace_eq_map_evalₗ`, `linearIndependent_monomialFun`, `finrank_polyFunSubspace`
* `bivarPolyFunSubspace`, `bivarPolyFunSubspace_def`, `rank_matrix_le_two_mul_monomialCount`,
  `translate_sub_mem_bivarPolyFunSubspace`, `rank_translateSubMatrix_le`
* `Submodule.exists_mem_finrank_le_card_support`
* `pow_sub_monomialCount_eq_card_lt`, `pow_sub_monomialCount_eq_sub_one`,
  `pow_sub_monomialCount_le`, `two_mul_monomialCount_add_pow_sub_le`,
  `monomialCount_three_three_two`, `monomialCount_three_three_four`,
  `pow_sub_monomialCount_three_three_four_ne`
* `skewCornerChernoffFun`, `skewCornerChernoffFun_def`, `skewCornerChernoffInf`,
  `skewCornerChernoffInf_def`, `skewCornerExp`, `skewCornerExp_def`,
  `bddBelow_image_skewCornerChernoffFun`, `one_le_skewCornerChernoffInf`,
  `skewCornerChernoffInf_lt_natCast`, `rpow_one_sub_skewCornerExp`, `skewCornerExp_pos`,
  `skewCornerExp_le_one`, `sInf_image_chernoffPow_eq_rpow_one_sub_skewCornerExp`,
  `monomialCount_le_rpow_one_sub_skewCornerExp`,
  `sInf_image_unexpChernoff_three_three_lt_monomialCount`

## Source correspondence

Corresponds to `arXiv:2401.17507v1`, Section 1 (`\label{skewCLP}`, lines 147–153) and Section 3
(lines 189–219):

* Section 3 monomial space `M_d(q, n)`, `m_d(q, n)`, `\mathcal{V}_d(q, n)` (lines 189–191):
  `powerFreeMonomials`, `monomialCount`, `polyFunSubspace`, `polyFunSubspace_eq_map_evalₗ`,
  `finrank_polyFunSubspace`.
* `\label{CLP}` and `\label{C_x}` (lines 193–195, 205–208): `bivarPolyFunSubspace`,
  `rank_matrix_le_two_mul_monomialCount`, `translate_sub_mem_bivarPolyFunSubspace`,
  `rank_translateSubMatrix_le`.
* `\label{support}` maximum-support polynomial step (lines 199–203):
  `Submodule.exists_mem_finrank_le_card_support`.
* Section 3 degree-complement duality and `d = 2(q - 1)n / 3` specialization (lines 213–216):
  `pow_sub_monomialCount_eq_card_lt`, `pow_sub_monomialCount_eq_sub_one`,
  `pow_sub_monomialCount_le`, `two_mul_monomialCount_add_pow_sub_le`.
* `\label{skewCLP}` exponent `c_q` and Section 3 Chernoff bound (lines 151–152, 218–219):
  `skewCornerExp`, `rpow_one_sub_skewCornerExp`, `skewCornerExp_pos`,
  `sInf_image_chernoffPow_eq_rpow_one_sub_skewCornerExp`,
  `monomialCount_le_rpow_one_sub_skewCornerExp`.
-/

@[expose] public section

namespace Papers.arxiv_2401_17507

/-! ### 1. `q`-Power-Free Monomials and Polynomial Function Spaces -/

section MonomialSpaces

/-- The finite set of `q`-power-free multi-indices `a : Fin n → Fin q` in `n` variables of total
degree at most `d`. -/
def powerFreeMonomials (q n d : ℕ) : Finset (Fin n → Fin q) :=
  Finset.univ.filter fun a : Fin n → Fin q ↦ (∑ i : Fin n, (a i : ℕ)) ≤ d

theorem powerFreeMonomials_def (q n d : ℕ) :
    powerFreeMonomials q n d =
      Finset.univ.filter fun a : Fin n → Fin q ↦ (∑ i : Fin n, (a i : ℕ)) ≤ d :=
  rfl

@[simp, grind =]
theorem mem_powerFreeMonomials {q n d : ℕ} {a : Fin n → Fin q} :
    a ∈ powerFreeMonomials q n d ↔ (∑ i : Fin n, (a i : ℕ)) ≤ d := by
  simp [powerFreeMonomials_def]

/-- The number `m_d(q, n)` of `q`-power-free monomials in `n` variables of total degree at
most `d`. -/
def monomialCount (q n d : ℕ) : ℕ :=
  (powerFreeMonomials q n d).card

theorem monomialCount_def (q n d : ℕ) :
    monomialCount q n d = (powerFreeMonomials q n d).card :=
  rfl

/-- In `0` variables, there is a unique empty multi-index of total degree `0 ≤ d`. -/
@[simp]
theorem monomialCount_zero_vars (q d : ℕ) : monomialCount q 0 d = 1 := by
  have heq : powerFreeMonomials q 0 d = Finset.univ := by
    ext a
    simp only [mem_powerFreeMonomials, Finset.mem_univ, iff_true]
    simp
  rw [monomialCount_def, heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, pow_zero]

/-- Monomial counts are monotone in the degree bound `d`. -/
theorem monomialCount_mono {q n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    monomialCount q n d₁ ≤ monomialCount q n d₂ := by
  rw [monomialCount_def, monomialCount_def]
  exact Finset.card_le_card fun a ha ↦
    mem_powerFreeMonomials.mpr ((mem_powerFreeMonomials.mp ha).trans h)

/-- Every `q`-power-free monomial count in `n` variables is at most `q ^ n`. -/
theorem monomialCount_le_pow (q n d : ℕ) : monomialCount q n d ≤ q ^ n := by
  rw [monomialCount_def]
  exact (Finset.card_le_univ _).trans_eq
    (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin])

/-- The multivariate polynomial `∏ i, X_i^{a_i}` in `MvPolynomial (Fin n) (ZMod q)` attached to a
multi-index `a : Fin n → Fin q`. -/
noncomputable def monomialMvPoly {q n : ℕ} (a : Fin n → Fin q) :
    MvPolynomial (Fin n) (ZMod q) :=
  ∏ i : Fin n, MvPolynomial.X i ^ (a i : ℕ)

theorem monomialMvPoly_def {q n : ℕ} (a : Fin n → Fin q) :
    monomialMvPoly a = ∏ i : Fin n, MvPolynomial.X i ^ (a i : ℕ) :=
  rfl

/-- The monomial evaluation function `x ↦ ∏ i, x_i^{a_i}` on `Fin n → ZMod q`. -/
def monomialFun {q n : ℕ} (a : Fin n → Fin q) (x : Fin n → ZMod q) : ZMod q :=
  ∏ i : Fin n, x i ^ (a i : ℕ)

theorem monomialFun_def {q n : ℕ} (a : Fin n → Fin q) (x : Fin n → ZMod q) :
    monomialFun a x = ∏ i : Fin n, x i ^ (a i : ℕ) :=
  rfl

/-- Evaluating `monomialMvPoly a` at `x` yields `monomialFun a x`. -/
@[simp, grind =]
theorem eval_monomialMvPoly {q n : ℕ} (a : Fin n → Fin q) (x : Fin n → ZMod q) :
    MvPolynomial.eval x (monomialMvPoly a) = monomialFun a x := by
  simp [monomialMvPoly_def, monomialFun_def, map_prod]

private noncomputable def multiIndexFinsupp {q n : ℕ} (a : Fin n → Fin q) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (a i : ℕ)

@[simp]
private lemma multiIndexFinsupp_apply {q n : ℕ} (a : Fin n → Fin q) (i : Fin n) :
    multiIndexFinsupp a i = (a i : ℕ) :=
  rfl

private lemma multiIndexFinsupp_injective {q n : ℕ} :
    Function.Injective (multiIndexFinsupp (q := q) (n := n)) := by
  intro a b hab
  ext i
  exact congrFun (congrArg Finsupp.equivFunOnFinite hab) i

private lemma monomialMvPoly_eq_monomial {q n : ℕ} (a : Fin n → Fin q) :
    monomialMvPoly a = MvPolynomial.monomial (multiIndexFinsupp a) (1 : ZMod q) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, monomialMvPoly_def, Finsupp.prod]
  refine (Finset.prod_subset (Finset.subset_univ _) ?_).symm
  intro i _ hi
  have hzero : multiIndexFinsupp a i = 0 := by
    simpa [Finsupp.mem_support_iff] using hi
  rw [multiIndexFinsupp_apply] at hzero
  rw [hzero, pow_zero]

private lemma multiIndexFinsupp_sum {q n : ℕ} (a : Fin n → Fin q) :
    (multiIndexFinsupp a).sum (fun _ e ↦ e) = ∑ i : Fin n, (a i : ℕ) := by
  rw [Finsupp.sum]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro i _ hi
  simpa [Finsupp.mem_support_iff] using hi

/-- The `ZMod q`-subspace `\mathcal{V}_d(q, n)` of functions `(Fin n → ZMod q) → ZMod q` spanned by
`q`-power-free monomial functions of total degree at most `d`. -/
def polyFunSubspace (q n d : ℕ) : Submodule (ZMod q) ((Fin n → ZMod q) → ZMod q) :=
  Submodule.span (ZMod q) (monomialFun '' (powerFreeMonomials q n d : Set (Fin n → Fin q)))

theorem polyFunSubspace_def (q n d : ℕ) :
    polyFunSubspace q n d =
      Submodule.span (ZMod q) (monomialFun '' (powerFreeMonomials q n d : Set (Fin n → Fin q))) :=
  rfl

/-- Every `q`-power-free monomial function of total degree at most `d` lies in
`polyFunSubspace q n d`. -/
theorem monomialFun_mem_polyFunSubspace {q n d : ℕ} {a : Fin n → Fin q}
    (ha : a ∈ powerFreeMonomials q n d) :
    monomialFun a ∈ polyFunSubspace q n d :=
  Submodule.subset_span ⟨a, ha, rfl⟩

/-- Over a prime field `ZMod q`, `polyFunSubspace q n d` coincides with the polynomial-evaluation
image of multivariate polynomials of individual degree at most `q - 1` and total degree at
most `d`. -/
theorem polyFunSubspace_eq_map_evalₗ (q n d : ℕ) [Fact q.Prime] :
    polyFunSubspace q n d =
      (MvPolynomial.restrictDegree (Fin n) (ZMod q) (q - 1) ⊓
          MvPolynomial.restrictTotalDegree (Fin n) (ZMod q) d).map
        (MvPolynomial.evalₗ (ZMod q) (Fin n)) := by
  have hq_pos : 0 < q := (Fact.out : q.Prime).pos
  let S : Set (Fin n →₀ ℕ) :=
    {s | ∀ i : Fin n, s i ≤ q - 1} ∩ {s | (s.sum fun _ e ↦ e) ≤ d}
  have hinf :
      MvPolynomial.restrictDegree (Fin n) (ZMod q) (q - 1) ⊓
          MvPolynomial.restrictTotalDegree (Fin n) (ZMod q) d =
        MvPolynomial.restrictSupport (ZMod q) S := by
    ext p
    simp [MvPolynomial.restrictDegree, MvPolynomial.restrictTotalDegree,
      MvPolynomial.mem_restrictSupport_iff, S, Set.subset_inter_iff]
  rw [hinf, MvPolynomial.restrictSupport_eq_span, Submodule.map_span, polyFunSubspace_def]
  congr 1
  ext f
  simp only [Set.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have ha_deg : (∑ i : Fin n, (a i : ℕ)) ≤ d := mem_powerFreeMonomials.mp (by simpa using ha)
    refine ⟨MvPolynomial.monomial (multiIndexFinsupp a) 1,
      ⟨multiIndexFinsupp a, ⟨fun i ↦ ?_, ?_⟩, rfl⟩, ?_⟩
    · have hi := (a i).isLt
      simp only [multiIndexFinsupp_apply]
      omega
    · simpa [multiIndexFinsupp_sum] using ha_deg
    · ext x
      rw [MvPolynomial.evalₗ_apply, ← monomialMvPoly_eq_monomial, eval_monomialMvPoly]
  · rintro ⟨_, ⟨s, ⟨hs_ind, hs_tot⟩, rfl⟩, rfl⟩
    let a : Fin n → Fin q := fun i ↦ ⟨s i, by have hi := hs_ind i; omega⟩
    have hs_eq : multiIndexFinsupp a = s := by
      ext i
      simp [a]
    have ha_mem : a ∈ (powerFreeMonomials q n d : Set (Fin n → Fin q)) := by
      refine Finset.mem_coe.mpr (mem_powerFreeMonomials.mpr ?_)
      rw [← multiIndexFinsupp_sum, hs_eq]
      exact hs_tot
    refine ⟨a, ha_mem, ?_⟩
    ext x
    rw [MvPolynomial.evalₗ_apply, ← hs_eq, ← monomialMvPoly_eq_monomial, eval_monomialMvPoly]

/-- Over a prime field `ZMod q`, the `q`-power-free monomial evaluation functions
`monomialFun : (Fin n → Fin q) → ((Fin n → ZMod q) → ZMod q)` are linearly independent. -/
theorem linearIndependent_monomialFun (q n : ℕ) [Fact q.Prime] :
    LinearIndependent (ZMod q) (monomialFun (q := q) (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a₀
  let p : MvPolynomial (Fin n) (ZMod q) := ∑ a : Fin n → Fin q, g a • monomialMvPoly a
  have hp_deg : p ∈ MvPolynomial.restrictDegree (Fin n) (ZMod q) (Fintype.card (ZMod q) - 1) := by
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ (g a) ?_
    rw [monomialMvPoly_eq_monomial, MvPolynomial.restrictDegree,
      MvPolynomial.monomial_mem_restrictSupport]
    refine Or.inl fun i ↦ ?_
    have hi := (a i).isLt
    rw [ZMod.card q, multiIndexFinsupp_apply]
    omega
  have hp_eval : ∀ v : Fin n → ZMod q, MvPolynomial.eval v p = 0 := by
    intro v
    have hv : (∑ a : Fin n → Fin q, g a • monomialFun a) v = 0 := congrFun hg v
    simpa [p, map_sum, MvPolynomial.smul_eval, eval_monomialMvPoly, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using hv
  have hp_zero : p = 0 := MvPolynomial.eq_zero_of_eval_eq_zero _ _ p hp_eval hp_deg
  have hcoeff : MvPolynomial.lcoeff (ZMod q) (multiIndexFinsupp a₀) p = g a₀ := by
    simp only [p, monomialMvPoly_eq_monomial, map_sum, map_smul, MvPolynomial.lcoeff_apply,
      MvPolynomial.coeff_monomial, smul_eq_mul]
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro a _ ha
      have hne : multiIndexFinsupp a ≠ multiIndexFinsupp a₀ := fun h ↦
        ha (multiIndexFinsupp_injective h)
      simp [hne]
    · intro ha₀
      exact absurd (Finset.mem_univ a₀) ha₀
  rw [hp_zero, map_zero] at hcoeff
  exact hcoeff.symm

/-- Over a prime field `ZMod q`, the subspace `polyFunSubspace q n d` has dimension equal to
`monomialCount q n d`. -/
theorem finrank_polyFunSubspace (q n d : ℕ) [Fact q.Prime] :
    Module.finrank (ZMod q) (polyFunSubspace q n d) = monomialCount q n d := by
  let S := powerFreeMonomials q n d
  have hli : LinearIndependent (ZMod q) (fun a : S ↦ monomialFun a.1) :=
    (linearIndependent_monomialFun q n).comp Subtype.val Subtype.val_injective
  have hrange : Set.range (fun a : S ↦ monomialFun a.1) =
      monomialFun '' (S : Set (Fin n → Fin q)) := by
    ext f
    simp
  rw [polyFunSubspace_def, ← hrange, finrank_span_eq_card hli, Fintype.card_coe, monomialCount_def]

end MonomialSpaces

/-! ### 2. Croot–Lev–Pach Rank Lemma and Shift-Difference Stability -/

section CrootLevPach

private lemma matrix_rank_add_le {I K : Type*} [Field K] [Fintype I]
    (A B : Matrix I I K) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have hle : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono := Submodule.finrank_mono hle
  omega

private lemma matrix_rank_sum_le {I K α : Type*} [Field K] [Fintype I]
    (s : Finset α) (F : α → Matrix I I K) :
    (∑ a ∈ s, F a).rank ≤ ∑ a ∈ s, (F a).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (matrix_rank_add_le (F a) (∑ b ∈ s, F b)).trans (Nat.add_le_add_left ih _)

/-- The `ZMod q`-subspace of bivariate functions `((Fin n → ZMod q) × (Fin n → ZMod q)) → ZMod q`
spanned by products `(y, z) ↦ monomialFun a y * monomialFun b z` of `q`-power-free monomials of
combined total degree `(∑ i, a_i) + (∑ i, b_i) ≤ d`. -/
def bivarPolyFunSubspace (q n d : ℕ) :
    Submodule (ZMod q) (((Fin n → ZMod q) × (Fin n → ZMod q)) → ZMod q) :=
  Submodule.span (ZMod q)
    ((fun ab : (Fin n → Fin q) × (Fin n → Fin q) ↦
        fun yz : (Fin n → ZMod q) × (Fin n → ZMod q) ↦
          monomialFun ab.1 yz.1 * monomialFun ab.2 yz.2) ''
      {ab : (Fin n → Fin q) × (Fin n → Fin q) |
        (∑ i : Fin n, (ab.1 i : ℕ)) + (∑ i : Fin n, (ab.2 i : ℕ)) ≤ d})

theorem bivarPolyFunSubspace_def (q n d : ℕ) :
    bivarPolyFunSubspace q n d =
      Submodule.span (ZMod q)
        ((fun ab : (Fin n → Fin q) × (Fin n → Fin q) ↦
            fun yz : (Fin n → ZMod q) × (Fin n → ZMod q) ↦
              monomialFun ab.1 yz.1 * monomialFun ab.2 yz.2) ''
          {ab : (Fin n → Fin q) × (Fin n → Fin q) |
            (∑ i : Fin n, (ab.1 i : ℕ)) + (∑ i : Fin n, (ab.2 i : ℕ)) ≤ d}) :=
  rfl

private lemma exists_low_deg_bivar_decomp {q n d : ℕ}
    {f : ((Fin n → ZMod q) × (Fin n → ZMod q)) → ZMod q}
    (hf : f ∈ bivarPolyFunSubspace q n d) :
    ∃ u v : (Fin n → Fin q) → (Fin n → ZMod q) → ZMod q,
      ∀ y z : Fin n → ZMod q,
        f (y, z) =
          (∑ a ∈ powerFreeMonomials q n (d / 2), monomialFun a y * u a z) +
            (∑ b ∈ powerFreeMonomials q n (d / 2), v b y * monomialFun b z) := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    simp only [Set.mem_ofPred_eq] at hab
    by_cases ha : (∑ i : Fin n, (a i : ℕ)) ≤ d / 2
    · have ha_mem : a ∈ powerFreeMonomials q n (d / 2) := mem_powerFreeMonomials.mpr ha
      refine ⟨fun a' z ↦ if a' = a then monomialFun b z else 0, 0, fun y z ↦ ?_⟩
      simp [ha_mem]
    · have hb : (∑ i : Fin n, (b i : ℕ)) ≤ d / 2 := by omega
      have hb_mem : b ∈ powerFreeMonomials q n (d / 2) := mem_powerFreeMonomials.mpr hb
      refine ⟨0, fun b' y ↦ if b' = b then monomialFun a y else 0, fun y z ↦ ?_⟩
      simp [hb_mem]
  · refine ⟨0, 0, fun y z ↦ ?_⟩
    simp
  · rintro f₁ f₂ - - ⟨u₁, v₁, h₁⟩ ⟨u₂, v₂, h₂⟩
    refine ⟨u₁ + u₂, v₁ + v₂, fun y z ↦ ?_⟩
    simp only [Pi.add_apply, h₁ y z, h₂ y z, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  · rintro c f₁ - ⟨u₁, v₁, h₁⟩
    refine ⟨c • u₁, c • v₁, fun y z ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, h₁ y z, mul_add, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Croot–Lev–Pach Lemma**: over a prime field `ZMod q`, for every bivariate polynomial function
`f ∈ bivarPolyFunSubspace q n d`, the `(Fin n → ZMod q) × (Fin n → ZMod q)` evaluation matrix
`(y, z) ↦ f (y, z)` has rank at most `2 * monomialCount q n (d / 2)`. -/
theorem rank_matrix_le_two_mul_monomialCount {q n d : ℕ} [Fact q.Prime]
    {f : ((Fin n → ZMod q) × (Fin n → ZMod q)) → ZMod q}
    (hf : f ∈ bivarPolyFunSubspace q n d) :
    (Matrix.of fun y z : Fin n → ZMod q ↦ f (y, z)).rank ≤ 2 * monomialCount q n (d / 2) := by
  obtain ⟨u, v, hdecomp⟩ := exists_low_deg_bivar_decomp hf
  let Mlow := powerFreeMonomials q n (d / 2)
  have hmat :
      (Matrix.of fun y z : Fin n → ZMod q ↦ f (y, z)) =
        (∑ a ∈ Mlow, Matrix.vecMulVec (monomialFun a) (u a)) +
          (∑ b ∈ Mlow, Matrix.vecMulVec (v b) (monomialFun b)) := by
    ext y z
    simp [Mlow, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, hdecomp y z]
  rw [hmat]
  have hleft :
      (∑ a ∈ Mlow, Matrix.vecMulVec (monomialFun a) (u a)).rank ≤ monomialCount q n (d / 2) :=
    (matrix_rank_sum_le Mlow _).trans <|
      (Finset.sum_le_sum fun a _ ↦ Matrix.rank_vecMulVec_le (monomialFun a) (u a)).trans_eq
        (by simp [Mlow, monomialCount_def])
  have hright :
      (∑ b ∈ Mlow, Matrix.vecMulVec (v b) (monomialFun b)).rank ≤ monomialCount q n (d / 2) :=
    (matrix_rank_sum_le Mlow _).trans <|
      (Finset.sum_le_sum fun b _ ↦ Matrix.rank_vecMulVec_le (v b) (monomialFun b)).trans_eq
        (by simp [Mlow, monomialCount_def])
  have hadd := matrix_rank_add_le
    (∑ a ∈ Mlow, Matrix.vecMulVec (monomialFun a) (u a))
    (∑ b ∈ Mlow, Matrix.vecMulVec (v b) (monomialFun b))
  omega

private def bivarCoordBoundedSubspace {q n : ℕ} (a : Fin n → Fin q) :
    Submodule (ZMod q) (((Fin n → ZMod q) × (Fin n → ZMod q)) → ZMod q) :=
  Submodule.span (ZMod q)
    ((fun bc : (Fin n → Fin q) × (Fin n → Fin q) ↦
        fun yz : (Fin n → ZMod q) × (Fin n → ZMod q) ↦
          monomialFun bc.1 yz.1 * monomialFun bc.2 yz.2) ''
      {bc : (Fin n → Fin q) × (Fin n → Fin q) |
        ∀ i : Fin n, (bc.1 i : ℕ) + (bc.2 i : ℕ) ≤ (a i : ℕ)})

private lemma bivarCoordBoundedSubspace_le {q n d : ℕ} {a : Fin n → Fin q}
    (ha : (∑ i : Fin n, (a i : ℕ)) ≤ d) :
    bivarCoordBoundedSubspace a ≤ bivarPolyFunSubspace q n d := by
  rw [bivarCoordBoundedSubspace, bivarPolyFunSubspace_def, Submodule.span_le]
  rintro _ ⟨bc, hbc, rfl⟩
  simp only [Set.mem_ofPred_eq] at hbc
  refine Submodule.subset_span ⟨bc, ?_, rfl⟩
  simp only [Set.mem_ofPred_eq]
  rw [← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum fun i _ ↦ hbc i).trans ha

private lemma monomialFun_update_succ {q n : ℕ} (b : Fin n → Fin q) (i₀ : Fin n)
    (hbi₀ : (b i₀ : ℕ) + 1 < q) (w : Fin n → ZMod q) :
    w i₀ * monomialFun b w =
      monomialFun (Function.update b i₀ ⟨(b i₀ : ℕ) + 1, hbi₀⟩) w := by
  rw [monomialFun_def, monomialFun_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hhead : w i₀ * w i₀ ^ (b i₀ : ℕ) =
      w i₀ ^ ((Function.update b i₀ ⟨(b i₀ : ℕ) + 1, hbi₀⟩ i₀ : Fin q) : ℕ) := by
    simp [pow_succ']
  have htail :
      (∏ i ∈ Finset.univ.erase i₀, w i ^ (b i : ℕ)) =
        ∏ i ∈ Finset.univ.erase i₀,
          w i ^ ((Function.update b i₀ ⟨(b i₀ : ℕ) + 1, hbi₀⟩ i : Fin q) : ℕ) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    simp [hne]
  rw [← mul_assoc, hhead, htail]

private def mulCoordLinearMap {q n : ℕ} (i₀ : Fin n) (x : Fin n → ZMod q) :
    (((Fin n → ZMod q) × (Fin n → ZMod q)) → ZMod q) →ₗ[ZMod q]
      (((Fin n → ZMod q) × (Fin n → ZMod q)) → ZMod q) where
  toFun g yz := (x i₀ + yz.1 i₀ - yz.2 i₀) * g yz
  map_add' g₁ g₂ := by
    ext yz
    simp [mul_add]
  map_smul' r g := by
    ext yz
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma mul_coord_mem_bivarCoordBoundedSubspace {q n : ℕ} {a a' : Fin n → Fin q}
    (i₀ : Fin n) (x : Fin n → ZMod q)
    (hle : ∀ i : Fin n, (a' i : ℕ) ≤ (a i : ℕ))
    (hi₀ : (a' i₀ : ℕ) + 1 ≤ (a i₀ : ℕ))
    {g : ((Fin n → ZMod q) × (Fin n → ZMod q)) → ZMod q}
    (hg : g ∈ bivarCoordBoundedSubspace a') :
    mulCoordLinearMap i₀ x g ∈ bivarCoordBoundedSubspace a := by
  have hle_comap :
      bivarCoordBoundedSubspace a' ≤
        (bivarCoordBoundedSubspace a).comap (mulCoordLinearMap i₀ x) := by
    rw [bivarCoordBoundedSubspace, Submodule.span_le]
    rintro _ ⟨⟨b, c⟩, hbc, rfl⟩
    simp only [Set.mem_ofPred_eq] at hbc
    rw [SetLike.mem_coe, Submodule.mem_comap]
    have hai₀_lt : (a i₀ : ℕ) < q := (a i₀).isLt
    have hb_succ_lt : (b i₀ : ℕ) + 1 < q := by
      have hbc₀ := hbc i₀
      omega
    have hc_succ_lt : (c i₀ : ℕ) + 1 < q := by
      have hbc₀ := hbc i₀
      omega
    let b' : Fin n → Fin q := Function.update b i₀ ⟨(b i₀ : ℕ) + 1, hb_succ_lt⟩
    let c' : Fin n → Fin q := Function.update c i₀ ⟨(c i₀ : ℕ) + 1, hc_succ_lt⟩
    have hmem1 :
        (fun yz : (Fin n → ZMod q) × (Fin n → ZMod q) ↦ monomialFun b yz.1 * monomialFun c yz.2) ∈
          bivarCoordBoundedSubspace a :=
      Submodule.subset_span ⟨(b, c), fun i ↦ (hbc i).trans (hle i), rfl⟩
    have hmem2 :
        (fun yz : (Fin n → ZMod q) × (Fin n → ZMod q) ↦ monomialFun b' yz.1 * monomialFun c yz.2) ∈
          bivarCoordBoundedSubspace a := by
      refine Submodule.subset_span ⟨(b', c), fun i ↦ ?_, rfl⟩
      by_cases hi : i = i₀
      · subst hi
        have hbc₀ := hbc i
        simp only [b', Function.update_self]
        omega
      · simp only [b', Function.update_of_ne hi]
        exact (hbc i).trans (hle i)
    have hmem3 :
        (fun yz : (Fin n → ZMod q) × (Fin n → ZMod q) ↦ monomialFun b yz.1 * monomialFun c' yz.2) ∈
          bivarCoordBoundedSubspace a := by
      refine Submodule.subset_span ⟨(b, c'), fun i ↦ ?_, rfl⟩
      by_cases hi : i = i₀
      · subst hi
        have hbc₀ := hbc i
        simp only [c', Function.update_self]
        omega
      · simp only [c', Function.update_of_ne hi]
        exact (hbc i).trans (hle i)
    have hsplit :
        mulCoordLinearMap i₀ x
            (fun yz : (Fin n → ZMod q) × (Fin n → ZMod q) ↦
              monomialFun b yz.1 * monomialFun c yz.2) =
          x i₀ • (fun yz ↦ monomialFun b yz.1 * monomialFun c yz.2) +
            (fun yz ↦ monomialFun b' yz.1 * monomialFun c yz.2) -
            (fun yz ↦ monomialFun b yz.1 * monomialFun c' yz.2) := by
      ext ⟨y, z⟩
      change (x i₀ + y i₀ - z i₀) * (monomialFun b y * monomialFun c z) = _
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, b', c',
        ← monomialFun_update_succ]
      ring
    rw [hsplit]
    exact Submodule.sub_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ (x i₀) hmem1) hmem2) hmem3
  exact hle_comap hg

private lemma translate_monomialFun_mem_bivarCoordBoundedSubspace {q n : ℕ}
    (x : Fin n → ZMod q) :
    ∀ (D : ℕ) (a : Fin n → Fin q),
      (∑ i : Fin n, (a i : ℕ)) = D →
      (fun yz : (Fin n → ZMod q) × (Fin n → ZMod q) ↦ monomialFun a (x + yz.1 - yz.2)) ∈
        bivarCoordBoundedSubspace a
  | 0, a, hD => by
    have hall : ∀ i : Fin n, (a i : ℕ) = 0 := fun i ↦
      Finset.sum_eq_zero_iff.mp hD i (Finset.mem_univ i)
    have hconst :
        (fun yz : (Fin n → ZMod q) × (Fin n → ZMod q) ↦ monomialFun a (x + yz.1 - yz.2)) =
          fun yz ↦ monomialFun a yz.1 * monomialFun a yz.2 := by
      ext ⟨y, z⟩
      simp [monomialFun_def, hall]
    rw [hconst]
    exact Submodule.subset_span ⟨(a, a), fun i ↦ by simp [hall i], rfl⟩
  | D + 1, a, hD => by
    have hpos_sum : 0 < ∑ i : Fin n, (a i : ℕ) := by omega
    obtain ⟨i₀, _, hi₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_sum.ne'
    have hi₀_pos : 0 < (a i₀ : ℕ) := Nat.pos_of_ne_zero hi₀_ne
    have hai₀_lt : (a i₀ : ℕ) < q := (a i₀).isLt
    have hpred_lt : (a i₀ : ℕ) - 1 < q := by omega
    let a' : Fin n → Fin q := Function.update a i₀ ⟨(a i₀ : ℕ) - 1, hpred_lt⟩
    have ha'_sum : (∑ i : Fin n, (a' i : ℕ)) = D := by
      have h1 := Finset.add_sum_erase Finset.univ (fun i ↦ (a i : ℕ)) (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ (a' i : ℕ)) (Finset.mem_univ i₀)
      have herase :
          (∑ i ∈ Finset.univ.erase i₀, (a' i : ℕ)) =
            ∑ i ∈ Finset.univ.erase i₀, (a i : ℕ) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [a', Finset.ne_of_mem_erase hi]
      have ha'i₀ : (a' i₀ : ℕ) = (a i₀ : ℕ) - 1 := by simp [a']
      omega
    have hih := translate_monomialFun_mem_bivarCoordBoundedSubspace x D a' ha'_sum
    have hle : ∀ i : Fin n, (a' i : ℕ) ≤ (a i : ℕ) := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        simp only [a', Function.update_self]
        omega
      · simp [a', hi]
    have hi₀_step : (a' i₀ : ℕ) + 1 ≤ (a i₀ : ℕ) := by
      simp only [a', Function.update_self]
      omega
    have hmul := mul_coord_mem_bivarCoordBoundedSubspace i₀ x hle hi₀_step hih
    have ha'_succ_lt : (a' i₀ : ℕ) + 1 < q := by
      simp only [a', Function.update_self]
      omega
    have hupd_eq : Function.update a' i₀ ⟨(a' i₀ : ℕ) + 1, ha'_succ_lt⟩ = a := by
      ext i
      by_cases hi : i = i₀
      · subst hi
        simp only [a', Function.update_self]
        omega
      · simp [a', hi]
    have hfun_eq :
        (fun yz : (Fin n → ZMod q) × (Fin n → ZMod q) ↦ monomialFun a (x + yz.1 - yz.2)) =
          mulCoordLinearMap i₀ x
            (fun yz ↦ monomialFun a' (x + yz.1 - yz.2)) := by
      ext ⟨y, z⟩
      have hstep := monomialFun_update_succ a' i₀ ha'_succ_lt (x + y - z)
      rw [hupd_eq] at hstep
      exact hstep.symm
    rwa [hfun_eq]

private def translateSubLinearMap {q n : ℕ} (x : Fin n → ZMod q) :
    ((Fin n → ZMod q) → ZMod q) →ₗ[ZMod q]
      (((Fin n → ZMod q) × (Fin n → ZMod q)) → ZMod q) where
  toFun P yz := P (x + yz.1 - yz.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For every `P ∈ polyFunSubspace q n d` and shift `x : Fin n → ZMod q`, the bivariate function
`(y, z) ↦ P (x + y - z)` belongs to `bivarPolyFunSubspace q n d`. -/
theorem translate_sub_mem_bivarPolyFunSubspace {q n d : ℕ}
    {P : (Fin n → ZMod q) → ZMod q} (hP : P ∈ polyFunSubspace q n d) (x : Fin n → ZMod q) :
    (fun yz : (Fin n → ZMod q) × (Fin n → ZMod q) ↦ P (x + yz.1 - yz.2)) ∈
      bivarPolyFunSubspace q n d := by
  have hle :
      polyFunSubspace q n d ≤
        (bivarPolyFunSubspace q n d).comap (translateSubLinearMap x) := by
    rw [polyFunSubspace_def, Submodule.span_le]
    rintro _ ⟨a, ha_set, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    have ha : (∑ i : Fin n, (a i : ℕ)) ≤ d :=
      mem_powerFreeMonomials.mp (Finset.mem_coe.mp ha_set)
    exact bivarCoordBoundedSubspace_le ha
      (translate_monomialFun_mem_bivarCoordBoundedSubspace x _ a rfl)
  exact hle hP

/-- Over a prime field `ZMod q`, for every `P ∈ polyFunSubspace q n d` and `x : Fin n → ZMod q`,
the matrix `(y, z) ↦ P (x + y - z)` has rank at most `2 * monomialCount q n (d / 2)`. -/
theorem rank_translateSubMatrix_le {q n d : ℕ} [Fact q.Prime]
    {P : (Fin n → ZMod q) → ZMod q} (hP : P ∈ polyFunSubspace q n d) (x : Fin n → ZMod q) :
    (Matrix.of fun y z : Fin n → ZMod q ↦ P (x + y - z)).rank ≤
      2 * monomialCount q n (d / 2) :=
  rank_matrix_le_two_mul_monomialCount
    (f := fun yz ↦ P (x + yz.1 - yz.2)) (translate_sub_mem_bivarPolyFunSubspace hP x)

end CrootLevPach

/-! ### 3. Maximum-Support Vector in a Function Subspace -/

/-- Every `K`-linear subspace `V` of functions `I → K` on a finite domain `I` over a field `K`
contains a vector `P ∈ V` whose support `{x : I | P x ≠ 0}` has cardinality at least
`Module.finrank K V`. -/
theorem Submodule.exists_mem_finrank_le_card_support {K I : Type*} [Field K] [Fintype I]
    [DecidableEq K] (V : Submodule K (I → K)) :
    ∃ P ∈ V, Module.finrank K V ≤ (Finset.univ.filter fun x : I ↦ P x ≠ 0).card := by
  classical
  let Q : ℕ → Prop := fun k ↦ ∃ P ∈ V, (Finset.univ.filter fun x : I ↦ P x ≠ 0).card = k
  have hQ0 : Q 0 := ⟨0, V.zero_mem, by simp⟩
  let k₀ : ℕ := Nat.findGreatest Q (Fintype.card I)
  have hk₀ : Q k₀ := Nat.findGreatest_spec (P := Q) (Nat.zero_le _) hQ0
  rcases hk₀ with ⟨P, hPV, hP_card⟩
  have hP_max : ∀ P' ∈ V, (Finset.univ.filter fun x : I ↦ P' x ≠ 0).card ≤ k₀ := fun P' hP' ↦
    Nat.le_findGreatest ((Finset.card_filter_le _ _).trans_eq Finset.card_univ) ⟨P', hP', rfl⟩
  let S : Finset I := Finset.univ.filter fun x : I ↦ P x ≠ 0
  refine ⟨P, hPV, ?_⟩
  change Module.finrank K V ≤ S.card
  by_contra hlt
  push Not at hlt
  let ρ : V →ₗ[K] ({x // x ∈ S} → K) :=
    { toFun := fun v s ↦ v.1 s.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_pos : 0 < Module.finrank K (LinearMap.ker ρ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ρ
    have h2 : Module.finrank K (LinearMap.range ρ) ≤ S.card :=
      (Submodule.finrank_le _).trans_eq <|
        (Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_coe S)
    omega
  have hker_ne : LinearMap.ker ρ ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hker_pos
    simp at hker_pos
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hv_zero_on_S : ∀ x ∈ S, v.1 x = 0 := fun x hx ↦ congrFun hv_ker ⟨x, hx⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : I, v.1 x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (Subtype.ext (funext hall))
  have hx₀_notMem : x₀ ∉ S := fun hx₀S ↦ hx₀ (hv_zero_on_S x₀ hx₀S)
  have hP_x₀ : P x₀ = 0 := by
    by_contra hne
    exact hx₀_notMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  let S' : Finset I := Finset.univ.filter fun x : I ↦ (P + v.1) x ≠ 0
  have hsub : S ⊂ S' := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨x₀, ?_, hx₀_notMem⟩
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, hP_x₀, zero_add]
      exact hx₀
    · intro x hx
      simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
        hv_zero_on_S x hx, add_zero]
      exact (Finset.mem_filter.mp hx).2
  have hcard_lt : S.card < S'.card := Finset.card_lt_card hsub
  have hcard_le : S'.card ≤ S.card := hP_card.symm ▸ hP_max (P + v.1) (V.add_mem hPV v.2)
  omega

/-! ### 4. Degree-Complement Monomial Duality -/

section MonomialDuality

private def complementMultiIndex {q n : ℕ} (hq : 0 < q) :
    (Fin n → Fin q) ≃ (Fin n → Fin q) where
  toFun a i := ⟨q - 1 - (a i : ℕ), Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hq zero_lt_one)⟩
  invFun a i := ⟨q - 1 - (a i : ℕ), Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hq zero_lt_one)⟩
  left_inv a := by
    ext i
    have hi := (a i).isLt
    simp only
    omega
  right_inv a := by
    ext i
    have hi := (a i).isLt
    simp only
    omega

private lemma sum_complementMultiIndex_add {q n : ℕ} (hq : 0 < q) (a : Fin n → Fin q) :
    (∑ i : Fin n, (complementMultiIndex hq a i : ℕ)) + (∑ i : Fin n, (a i : ℕ)) =
      (q - 1) * n := by
  rw [← Finset.sum_add_distrib]
  have hpoint :
      ∀ i : Fin n, (complementMultiIndex hq a i : ℕ) + (a i : ℕ) = q - 1 := fun i ↦ by
    have hi := (a i).isLt
    change (q - 1 - (a i : ℕ)) + (a i : ℕ) = q - 1
    omega
  simp [hpoint, mul_comm]

/-- For `0 < q`, the number `q ^ n - monomialCount q n d` of `q`-power-free monomials of total
degree strictly greater than `d` equals the number of `q`-power-free monomials of total degree
strictly less than `(q - 1) * n - d`. -/
theorem pow_sub_monomialCount_eq_card_lt {q n d : ℕ} (hq : 0 < q) :
    q ^ n - monomialCount q n d =
      (Finset.univ.filter fun a : Fin n → Fin q ↦
        ∑ i : Fin n, (a i : ℕ) < (q - 1) * n - d).card := by
  have huniv_card : (Finset.univ : Finset (Fin n → Fin q)).card = q ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hsdiff :
      q ^ n - monomialCount q n d =
        (Finset.univ.filter fun a : Fin n → Fin q ↦ ¬ (∑ i : Fin n, (a i : ℕ)) ≤ d).card := by
    rw [← huniv_card, monomialCount_def, ← Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    congr 1
    ext a
    simp
  rw [hsdiff]
  refine Finset.card_bij (fun a _ ↦ complementMultiIndex hq a) ?_ ?_ ?_
  · intro a ha
    have hgt : ¬ (∑ i : Fin n, (a i : ℕ)) ≤ d := (Finset.mem_filter.mp ha).2
    have hsum := sum_complementMultiIndex_add hq a
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by omega⟩
  · intro a₁ _ a₂ _ heq
    exact (complementMultiIndex hq).injective heq
  · intro b hb
    refine ⟨(complementMultiIndex hq).symm b, ?_, (complementMultiIndex hq).apply_symm_apply b⟩
    have hlt : ∑ i : Fin n, (b i : ℕ) < (q - 1) * n - d := (Finset.mem_filter.mp hb).2
    have hsum := sum_complementMultiIndex_add hq ((complementMultiIndex hq).symm b)
    rw [(complementMultiIndex hq).apply_symm_apply b] at hsum
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by omega⟩

/-- For `0 < q` and `d < (q - 1) * n`, the complement count `q ^ n - monomialCount q n d` equals
`monomialCount q n ((q - 1) * n - 1 - d)`. -/
theorem pow_sub_monomialCount_eq_sub_one {q n d : ℕ} (hq : 0 < q) (hd : d < (q - 1) * n) :
    q ^ n - monomialCount q n d = monomialCount q n ((q - 1) * n - 1 - d) := by
  rw [pow_sub_monomialCount_eq_card_lt hq, monomialCount_def, powerFreeMonomials_def]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- For `0 < q` and any `d : ℕ`, `q ^ n - monomialCount q n d` is at most
`monomialCount q n ((q - 1) * n - d)`. -/
theorem pow_sub_monomialCount_le {q n d : ℕ} (hq : 0 < q) :
    q ^ n - monomialCount q n d ≤ monomialCount q n ((q - 1) * n - d) := by
  rw [pow_sub_monomialCount_eq_card_lt hq, monomialCount_def, powerFreeMonomials_def]
  exact Finset.card_le_card fun a ha ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact Nat.le_of_lt ha

/-- Specializing `d = 2 * ((q - 1) * n) / 3` bounds `2 * m_{d / 2}(q, n) + (q ^ n - m_d(q, n))` by
`3 * m_{((q - 1) * n) / 3}(q, n)` across all residue classes of `(q - 1) * n` modulo `3`. -/
theorem two_mul_monomialCount_add_pow_sub_le {q n : ℕ} (hq : 0 < q) :
    2 * monomialCount q n ((2 * ((q - 1) * n) / 3) / 2) +
      (q ^ n - monomialCount q n (2 * ((q - 1) * n) / 3)) ≤
      3 * monomialCount q n (((q - 1) * n) / 3) := by
  have hhalf :
      monomialCount q n ((2 * ((q - 1) * n) / 3) / 2) ≤
        monomialCount q n (((q - 1) * n) / 3) :=
    monomialCount_mono (by omega)
  have hcomp :
      q ^ n - monomialCount q n (2 * ((q - 1) * n) / 3) ≤
        monomialCount q n (((q - 1) * n) / 3) := by
    by_cases hM : (q - 1) * n = 0
    · rw [hM]
      have hzero : q ^ n - monomialCount q n 0 = 0 := by
        simpa [hM] using pow_sub_monomialCount_eq_card_lt (n := n) (d := 0) hq
      simp [hzero]
    · have hd : 2 * ((q - 1) * n) / 3 < (q - 1) * n := by omega
      rw [pow_sub_monomialCount_eq_sub_one hq hd]
      exact monomialCount_mono (by omega)
  omega

/-- In `3` variables over `{0, 1, 2}`, there are `10` monomials of total degree at most `2`. -/
theorem monomialCount_three_three_two : monomialCount 3 3 2 = 10 := by
  decide

/-- In `3` variables over `{0, 1, 2}`, there are `23` monomials of total degree at most `4`. -/
theorem monomialCount_three_three_four : monomialCount 3 3 4 = 23 := by
  decide

/-- At `(q, n, d) = (3, 3, 4)`, the complement count `3 ^ 3 - monomialCount 3 3 4 = 4` differs from
the unshifted count `monomialCount 3 3 ((3 - 1) * 3 - 4) = 10`. -/
theorem pow_sub_monomialCount_three_three_four_ne :
    3 ^ 3 - monomialCount 3 3 4 ≠ monomialCount 3 3 ((3 - 1) * 3 - 4) := by
  rw [monomialCount_three_three_four]
  change 3 ^ 3 - 23 ≠ monomialCount 3 3 2
  rw [monomialCount_three_three_two]
  decide

end MonomialDuality

/-! ### 5. Chernoff Exponent `c_q` and Exponential Monomial Bound -/

section ChernoffBound

/-- Single-coordinate Chernoff ratio `x ↦ x ^ (-((q - 1) / 3)) * ∑ j ∈ range q, x ^ j`. -/
noncomputable def skewCornerChernoffFun (q : ℕ) (x : ℝ) : ℝ :=
  x ^ (-(((q : ℝ) - 1) / 3)) * ∑ j ∈ Finset.range q, x ^ j

theorem skewCornerChernoffFun_def (q : ℕ) (x : ℝ) :
    skewCornerChernoffFun q x =
      x ^ (-(((q : ℝ) - 1) / 3)) * ∑ j ∈ Finset.range q, x ^ j :=
  rfl

/-- Infimum of `skewCornerChernoffFun q` over the open interval `Set.Ioo 0 1`. -/
noncomputable def skewCornerChernoffInf (q : ℕ) : ℝ :=
  sInf (skewCornerChernoffFun q '' Set.Ioo 0 1)

theorem skewCornerChernoffInf_def (q : ℕ) :
    skewCornerChernoffInf q = sInf (skewCornerChernoffFun q '' Set.Ioo 0 1) :=
  rfl

/-- The positive exponent `c_q = 1 - log (skewCornerChernoffInf q) / log q` governing the
exponential saving `q ^ ((2 - c_q) * n)` for skew corner-free sets over `ZMod q`. -/
noncomputable def skewCornerExp (q : ℕ) : ℝ :=
  1 - Real.log (skewCornerChernoffInf q) / Real.log q

theorem skewCornerExp_def (q : ℕ) :
    skewCornerExp q = 1 - Real.log (skewCornerChernoffInf q) / Real.log q :=
  rfl

private lemma one_le_skewCornerChernoffFun {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    1 ≤ skewCornerChernoffFun q x := by
  rw [skewCornerChernoffFun_def]
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  have hexp_nonpos : -(((q : ℝ) - 1) / 3) ≤ 0 := by linarith
  have hrpow : 1 ≤ x ^ (-(((q : ℝ) - 1) / 3)) := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hexp_nonpos
  have hsum : 1 ≤ ∑ j ∈ Finset.range q, x ^ j := by
    have hmem : 0 ∈ Finset.range q := Finset.mem_range.mpr (by omega)
    calc (1 : ℝ) = x ^ 0 := (pow_zero x).symm
      _ ≤ ∑ j ∈ Finset.range q, x ^ j :=
        Finset.single_le_sum (fun j _ ↦ pow_nonneg hx.1.le j) hmem
  nlinarith

/-- For `2 ≤ q`, the image `skewCornerChernoffFun q '' Set.Ioo 0 1` is bounded below. -/
theorem bddBelow_image_skewCornerChernoffFun {q : ℕ} (hq : 2 ≤ q) :
    BddBelow (skewCornerChernoffFun q '' Set.Ioo 0 1) :=
  ⟨1, by
    rintro _ ⟨x, hx, rfl⟩
    exact one_le_skewCornerChernoffFun hq hx⟩

/-- For `2 ≤ q`, `1 ≤ skewCornerChernoffInf q`. -/
theorem one_le_skewCornerChernoffInf {q : ℕ} (hq : 2 ≤ q) :
    1 ≤ skewCornerChernoffInf q := by
  rw [skewCornerChernoffInf_def]
  refine le_csInf ((Set.nonempty_Ioo.mpr zero_lt_one).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact one_le_skewCornerChernoffFun hq hx

private lemma sum_range_cast_real (q : ℕ) :
    (∑ j ∈ Finset.range q, (j : ℝ)) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
  induction q with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma one_sub_mul_le_pow_sub {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * ε ≤ (1 - ε) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_mul_le_pow_sub hε₀ hε₁ k
    have hmul : (1 - ε) * (1 - (k : ℝ) * ε) ≤ (1 - ε) * (1 - ε) ^ k :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have hk_sq : 0 ≤ (k : ℝ) * ε ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg ε)
    have hexp : 1 - ((k : ℝ) + 1) * ε + (k : ℝ) * ε ^ 2 = (1 - ε) * (1 - (k : ℝ) * ε) := by ring
    rw [pow_succ', Nat.cast_succ]
    linarith

private lemma pow_one_sub_le_quad {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    ∀ m : ℕ, (1 - ε) ^ m ≤ 1 - (m : ℝ) * ε + (m : ℝ) ^ 2 * ε ^ 2
  | 0 => by simp
  | m + 1 => by
    have ih := pow_one_sub_le_quad hε₀ hε₁ m
    have hmul : (1 - ε) * (1 - ε) ^ m ≤ (1 - ε) * (1 - (m : ℝ) * ε + (m : ℝ) ^ 2 * ε ^ 2) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hε3_nonneg : 0 ≤ (m : ℝ) ^ 2 * ε ^ 3 := by positivity
    rw [pow_succ', Nat.cast_succ]
    nlinarith

/-- For `2 ≤ q`, the infimum `skewCornerChernoffInf q` on `Set.Ioo 0 1` is strictly less
than `q`. -/
theorem skewCornerChernoffInf_lt_natCast {q : ℕ} (hq : 2 ≤ q) :
    skewCornerChernoffInf q < (q : ℝ) := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq
  let ε : ℝ := 1 / (36 * (q : ℝ) ^ 2)
  have hε_pos : 0 < ε := by positivity
  have hε_lt_one : ε < 1 := by
    have hdenom : (1 : ℝ) < 36 * (q : ℝ) ^ 2 := by nlinarith
    exact (div_lt_one (by positivity)).mpr hdenom
  let t : ℝ := 1 - ε
  have ht_pos : 0 < t := by linarith
  have ht_lt_one : t < 1 := by linarith
  have hx_mem : t ^ 3 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨pow_pos ht_pos 3, pow_lt_one₀ ht_pos.le ht_lt_one (by decide)⟩
  have hrpow_cube :
      (t ^ 3) ^ (-(((q : ℝ) - 1) / 3)) * t ^ (q - 1) = 1 := by
    have h1 : (t ^ 3) ^ (-(((q : ℝ) - 1) / 3)) = t ^ (-((q : ℝ) - 1)) := by
      rw [← Real.rpow_natCast t 3, ← Real.rpow_mul ht_pos.le]
      congr 1
      ring
    have h2 : (t ^ (q - 1) : ℝ) = t ^ ((q : ℝ) - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [h1, h2, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero]
  have hsum_le :
      (∑ j ∈ Finset.range q, (t ^ 3) ^ j) ≤
        (q : ℝ) - 3 * ((q : ℝ) * ((q : ℝ) - 1) / 2) * ε + 9 * (q : ℝ) ^ 3 * ε ^ 2 := by
    have hterm :
        ∀ j ∈ Finset.range q,
          (t ^ 3) ^ j ≤ 1 - 3 * (j : ℝ) * ε + 9 * (q : ℝ) ^ 2 * ε ^ 2 := by
      intro j hj
      have hj_lt : (j : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt (Finset.mem_range.mp hj))
      have hpow : (t ^ 3) ^ j = (1 - ε) ^ (3 * j) := by
        rw [← pow_mul]
      rw [hpow]
      have hquad := pow_one_sub_le_quad hε_pos.le hε_lt_one.le (3 * j)
      have hcast : ((3 * j : ℕ) : ℝ) = 3 * (j : ℝ) := by push_cast; ring
      rw [hcast] at hquad
      have hj_sq : (3 * (j : ℝ)) ^ 2 ≤ 9 * (q : ℝ) ^ 2 := by
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        nlinarith
      have hsq_mul : (3 * (j : ℝ)) ^ 2 * ε ^ 2 ≤ 9 * (q : ℝ) ^ 2 * ε ^ 2 :=
        mul_le_mul_of_nonneg_right hj_sq (sq_nonneg ε)
      linarith
    calc (∑ j ∈ Finset.range q, (t ^ 3) ^ j)
        ≤ ∑ j ∈ Finset.range q, (1 - 3 * (j : ℝ) * ε + 9 * (q : ℝ) ^ 2 * ε ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (∑ _j ∈ Finset.range q, (1 : ℝ)) -
            3 * ε * (∑ j ∈ Finset.range q, (j : ℝ)) +
            (∑ _j ∈ Finset.range q, (9 * (q : ℝ) ^ 2 * ε ^ 2)) := by
          simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
          congr 2
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (q : ℝ) - 3 * ((q : ℝ) * ((q : ℝ) - 1) / 2) * ε + 9 * (q : ℝ) ^ 3 * ε ^ 2 := by
          rw [sum_range_cast_real]
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hrhs_ge : (q : ℝ) - (q : ℝ) * ((q : ℝ) - 1) * ε ≤ (q : ℝ) * t ^ (q - 1) := by
    have hbern := one_sub_mul_le_pow_sub hε_pos.le hε_lt_one.le (q - 1)
    have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [hq1] at hbern
    have hmul := mul_le_mul_of_nonneg_left hbern (by linarith : (0 : ℝ) ≤ (q : ℝ))
    linarith [show (q : ℝ) * (1 - ((q : ℝ) - 1) * ε) =
      (q : ℝ) - (q : ℝ) * ((q : ℝ) - 1) * ε by ring]
  have hstrict : (∑ j ∈ Finset.range q, (t ^ 3) ^ j) < (q : ℝ) * t ^ (q - 1) := by
    have hε_quad : 9 * (q : ℝ) ^ 3 * ε ^ 2 = (q : ℝ) * ε / 4 := by
      have hq_ne : (q : ℝ) ≠ 0 := by linarith
      simp only [ε]
      field_simp
      ring
    have hqε_pos : 0 < (q : ℝ) * ε := mul_pos (by linarith) hε_pos
    have hq_gap : (q : ℝ) * ε ≤ (q : ℝ) * ((q : ℝ) - 1) * ε := by
      have h1 : 1 ≤ (q : ℝ) - 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hqε_pos.le
      linarith [show ((q : ℝ) - 1) * ((q : ℝ) * ε) = (q : ℝ) * ((q : ℝ) - 1) * ε by ring,
        show (1 : ℝ) * ((q : ℝ) * ε) = (q : ℝ) * ε by ring]
    linarith
  have hval_lt : skewCornerChernoffFun q (t ^ 3) < (q : ℝ) := by
    have hpos_pow : 0 < t ^ (q - 1) := pow_pos ht_pos (q - 1)
    have hmul_eq :
        skewCornerChernoffFun q (t ^ 3) * t ^ (q - 1) =
          ∑ j ∈ Finset.range q, (t ^ 3) ^ j := by
      calc skewCornerChernoffFun q (t ^ 3) * t ^ (q - 1)
          = ((t ^ 3) ^ (-(((q : ℝ) - 1) / 3)) * t ^ (q - 1)) *
              ∑ j ∈ Finset.range q, (t ^ 3) ^ j := by
            rw [skewCornerChernoffFun_def]
            ring
        _ = ∑ j ∈ Finset.range q, (t ^ 3) ^ j := by
            rw [hrpow_cube, one_mul]
    exact lt_of_mul_lt_mul_right (hmul_eq.trans_lt hstrict) hpos_pow.le
  exact (csInf_le (bddBelow_image_skewCornerChernoffFun hq) ⟨t ^ 3, hx_mem, rfl⟩).trans_lt hval_lt

/-- Defining identity `(q : ℝ) ^ (1 - skewCornerExp q) = inf_{0 < x < 1} x^{-(q - 1) / 3}
(1 + x + ⋯ + x^{q - 1})` for every integer `q ≥ 2`. -/
theorem rpow_one_sub_skewCornerExp {q : ℕ} (hq : 2 ≤ q) :
    (q : ℝ) ^ (1 - skewCornerExp q) =
      sInf ((fun x : ℝ ↦ x ^ (-(((q : ℝ) - 1) / 3)) * ∑ j ∈ Finset.range q, x ^ j) ''
        Set.Ioo 0 1) := by
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt_one
  have hinf_pos : 0 < skewCornerChernoffInf q :=
    lt_of_lt_of_le zero_lt_one (one_le_skewCornerChernoffInf hq)
  have hsub : 1 - skewCornerExp q = Real.log (skewCornerChernoffInf q) / Real.log (q : ℝ) := by
    rw [skewCornerExp_def]
    ring
  rw [hsub, Real.rpow_def_of_pos hq_pos, mul_div_cancel₀ _ hlog_pos.ne', Real.exp_log hinf_pos]
  rfl

/-- For every integer `q ≥ 2`, the skew-corner exponent `skewCornerExp q` is strictly positive. -/
theorem skewCornerExp_pos {q : ℕ} (hq : 2 ≤ q) : 0 < skewCornerExp q := by
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt_one
  have hinf_pos : 0 < skewCornerChernoffInf q :=
    lt_of_lt_of_le zero_lt_one (one_le_skewCornerChernoffInf hq)
  have hlog_lt : Real.log (skewCornerChernoffInf q) < Real.log (q : ℝ) :=
    Real.log_lt_log hinf_pos (skewCornerChernoffInf_lt_natCast hq)
  have hdiv_lt : Real.log (skewCornerChernoffInf q) / Real.log (q : ℝ) < 1 :=
    (div_lt_one hlog_pos).mpr hlog_lt
  rw [skewCornerExp_def]
  linarith

/-- For every integer `q ≥ 2`, `skewCornerExp q ≤ 1`. -/
theorem skewCornerExp_le_one {q : ℕ} (hq : 2 ≤ q) : skewCornerExp q ≤ 1 := by
  have hq_gt_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq_gt_one
  have hlog_nonneg : 0 ≤ Real.log (skewCornerChernoffInf q) :=
    Real.log_nonneg (one_le_skewCornerChernoffInf hq)
  have hdiv_nonneg : 0 ≤ Real.log (skewCornerChernoffInf q) / Real.log (q : ℝ) :=
    div_nonneg hlog_nonneg hlog_pos.le
  rw [skewCornerExp_def]
  linarith

private lemma chernoffPow_eq {q n : ℕ} {x : ℝ} (hx : 0 < x) :
    x ^ (-(((q : ℝ) - 1) * (n : ℝ) / 3)) * (∑ j ∈ Finset.range q, x ^ j) ^ n =
      (skewCornerChernoffFun q x) ^ n := by
  rw [skewCornerChernoffFun_def, mul_pow, ← Real.rpow_natCast (x ^ (-(((q : ℝ) - 1) / 3))) n,
    ← Real.rpow_mul hx.le]
  congr 2
  ring

/-- For `2 ≤ q` and any `n : ℕ`, the `n`-th power Chernoff infimum over `Set.Ioo 0 1` equals
`(q : ℝ) ^ ((1 - skewCornerExp q) * (n : ℝ))`. -/
theorem sInf_image_chernoffPow_eq_rpow_one_sub_skewCornerExp {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    sInf ((fun x : ℝ ↦
        x ^ (-(((q : ℝ) - 1) * (n : ℝ) / 3)) * (∑ j ∈ Finset.range q, x ^ j) ^ n) ''
      Set.Ioo 0 1) =
      (q : ℝ) ^ ((1 - skewCornerExp q) * (n : ℝ)) := by
  let Fn : ℝ → ℝ := fun x ↦
    x ^ (-(((q : ℝ) - 1) * (n : ℝ) / 3)) * (∑ j ∈ Finset.range q, x ^ j) ^ n
  change sInf (Fn '' Set.Ioo 0 1) = (q : ℝ) ^ ((1 - skewCornerExp q) * (n : ℝ))
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hrhs :
      (q : ℝ) ^ ((1 - skewCornerExp q) * (n : ℝ)) = (skewCornerChernoffInf q) ^ n := by
    rw [Real.rpow_mul hq_nonneg, Real.rpow_natCast, rpow_one_sub_skewCornerExp hq]
    rfl
  rw [hrhs]
  have hne_ioo : (Set.Ioo (0 : ℝ) 1).Nonempty := Set.nonempty_Ioo.mpr zero_lt_one
  have hinf_nonneg : 0 ≤ skewCornerChernoffInf q :=
    zero_le_one.trans (one_le_skewCornerChernoffInf hq)
  have hbdd_Fn : BddBelow (Fn '' Set.Ioo 0 1) := by
    refine ⟨(skewCornerChernoffInf q) ^ n, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only [Fn]
    rw [chernoffPow_eq hx.1]
    exact pow_le_pow_left₀ hinf_nonneg
      (csInf_le (bddBelow_image_skewCornerChernoffFun hq) ⟨x, hx, rfl⟩) n
  have hge : (skewCornerChernoffInf q) ^ n ≤ sInf (Fn '' Set.Ioo 0 1) := by
    refine le_csInf (hne_ioo.image Fn) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only [Fn]
    rw [chernoffPow_eq hx.1]
    exact pow_le_pow_left₀ hinf_nonneg
      (csInf_le (bddBelow_image_skewCornerChernoffFun hq) ⟨x, hx, rfl⟩) n
  by_cases hn : n = 0
  · subst hn
    have himg : Fn '' Set.Ioo 0 1 = {(1 : ℝ)} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, _, rfl⟩
        simp [Fn]
      · rintro rfl
        exact ⟨1 / 2, by norm_num, by simp [Fn]⟩
    rw [himg, csInf_singleton, pow_zero]
  · refine le_antisymm ?_ hge
    let B : ℝ := sInf (Fn '' Set.Ioo 0 1)
    have hB_nonneg : 0 ≤ B := (pow_nonneg hinf_nonneg n).trans hge
    have hn_real_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hroot_le : B ^ (1 / (n : ℝ)) ≤ skewCornerChernoffInf q := by
      rw [skewCornerChernoffInf_def]
      refine le_csInf (hne_ioo.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hB_le : B ≤ (skewCornerChernoffFun q x) ^ n := by
        have hcs : B ≤ Fn x := csInf_le hbdd_Fn ⟨x, hx, rfl⟩
        dsimp only [Fn] at hcs
        rwa [chernoffPow_eq hx.1] at hcs
      have hfx_nonneg : 0 ≤ skewCornerChernoffFun q x :=
        zero_le_one.trans (one_le_skewCornerChernoffFun hq hx)
      calc B ^ (1 / (n : ℝ))
          ≤ (((skewCornerChernoffFun q x) ^ n : ℝ)) ^ (1 / (n : ℝ)) :=
            Real.rpow_le_rpow hB_nonneg hB_le (by positivity)
        _ = skewCornerChernoffFun q x := by
            rw [← Real.rpow_natCast (skewCornerChernoffFun q x) n, ← Real.rpow_mul hfx_nonneg,
              mul_one_div_cancel hn_real_ne, Real.rpow_one]
    calc B = (B ^ (1 / (n : ℝ))) ^ n := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hB_nonneg, one_div_mul_cancel hn_real_ne,
            Real.rpow_one]
      _ ≤ (skewCornerChernoffInf q) ^ n :=
          pow_le_pow_left₀ (Real.rpow_nonneg hB_nonneg _) hroot_le n

/-- **Ellenberg–Gijswijt Chernoff Bound**: for every integer `q ≥ 2` and dimension `n : ℕ`,
`(monomialCount q n (((q - 1) * n) / 3) : ℝ) ≤ (q : ℝ) ^ ((1 - skewCornerExp q) * (n : ℝ))`. -/
theorem monomialCount_le_rpow_one_sub_skewCornerExp {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (monomialCount q n (((q - 1) * n) / 3) : ℝ) ≤
      (q : ℝ) ^ ((1 - skewCornerExp q) * (n : ℝ)) := by
  rw [← sInf_image_chernoffPow_eq_rpow_one_sub_skewCornerExp hq n]
  refine le_csInf ((Set.nonempty_Ioo.mpr zero_lt_one).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  let Mlow := powerFreeMonomials q n (((q - 1) * n) / 3)
  have hsum_all :
      (∑ a : Fin n → Fin q, x ^ (∑ i : Fin n, (a i : ℕ))) =
        (∑ j ∈ Finset.range q, x ^ j) ^ n := by
    have hprod :
        ∀ a : Fin n → Fin q, x ^ (∑ i : Fin n, (a i : ℕ)) = ∏ i : Fin n, x ^ (a i : ℕ) :=
      fun a ↦ (Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ (a i : ℕ)) x).symm
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (j : Fin q) ↦ x ^ (j : ℕ))]
    simp_rw [Fin.sum_univ_eq_sum_range, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpoint :
      ∀ a ∈ Mlow,
        (1 : ℝ) ≤ x ^ (-(((q : ℝ) - 1) * (n : ℝ) / 3)) * x ^ (∑ i : Fin n, (a i : ℕ)) := by
    intro a ha
    have ha_le : ∑ i : Fin n, (a i : ℕ) ≤ ((q - 1) * n) / 3 := mem_powerFreeMonomials.mp ha
    have hnat_mul : 3 * (∑ i : Fin n, (a i : ℕ)) ≤ (q - 1) * n := by omega
    have hreal_mul : (3 : ℝ) * (∑ i : Fin n, (a i : ℕ) : ℕ) ≤ ((q : ℝ) - 1) * (n : ℝ) := by
      have hcast : ((3 * (∑ i : Fin n, (a i : ℕ)) : ℕ) : ℝ) ≤ (((q - 1) * n : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat_mul
      have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      simpa [Nat.cast_mul, hq1] using hcast
    have hexp_nonpos :
        -(((q : ℝ) - 1) * (n : ℝ) / 3) + ((∑ i : Fin n, (a i : ℕ) : ℕ) : ℝ) ≤ 0 := by linarith
    calc (1 : ℝ)
        = x ^ (0 : ℝ) := (Real.rpow_zero x).symm
      _ ≤ x ^ (-(((q : ℝ) - 1) * (n : ℝ) / 3) + ((∑ i : Fin n, (a i : ℕ) : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hexp_nonpos
      _ = x ^ (-(((q : ℝ) - 1) * (n : ℝ) / 3)) * x ^ (∑ i : Fin n, (a i : ℕ)) := by
          rw [Real.rpow_add hx.1, Real.rpow_natCast]
  calc (monomialCount q n (((q - 1) * n) / 3) : ℝ)
      = ∑ _a ∈ Mlow, (1 : ℝ) := by simp [Mlow, monomialCount_def]
    _ ≤ ∑ a ∈ Mlow, x ^ (-(((q : ℝ) - 1) * (n : ℝ) / 3)) * x ^ (∑ i : Fin n, (a i : ℕ)) :=
        Finset.sum_le_sum hpoint
    _ ≤ ∑ a : Fin n → Fin q,
          x ^ (-(((q : ℝ) - 1) * (n : ℝ) / 3)) * x ^ (∑ i : Fin n, (a i : ℕ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Mlow)
          (fun a _ _ ↦ mul_nonneg (Real.rpow_nonneg hx.1.le _) (pow_nonneg hx.1.le _))
    _ = x ^ (-(((q : ℝ) - 1) * (n : ℝ) / 3)) * (∑ j ∈ Finset.range q, x ^ j) ^ n := by
        rw [← Finset.mul_sum, hsum_all]

/-- Counterexample at `(q, n) = (3, 3)` (`x = 1 / 2`) showing that omitting the exponent `n` on
`∑ j ∈ range q, x ^ j` makes the infimum strictly smaller than
`monomialCount 3 3 (((3 - 1) * 3) / 3) = 10`. -/
theorem sInf_image_unexpChernoff_three_three_lt_monomialCount :
    sInf ((fun x : ℝ ↦ x ^ (-(((3 : ℝ) - 1) * 3 / 3)) * ∑ j ∈ Finset.range 3, x ^ j) ''
        Set.Ioo 0 1) <
      (monomialCount 3 3 (((3 - 1) * 3) / 3) : ℝ) := by
  let f : ℝ → ℝ := fun x ↦ x ^ (-(((3 : ℝ) - 1) * 3 / 3)) * ∑ j ∈ Finset.range 3, x ^ j
  change sInf (f '' Set.Ioo 0 1) < (monomialCount 3 3 (((3 - 1) * 3) / 3) : ℝ)
  have hbdd : BddBelow (f '' Set.Ioo 0 1) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact mul_nonneg (Real.rpow_nonneg hx.1.le _)
      (Finset.sum_nonneg fun j _ ↦ pow_nonneg hx.1.le j)
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hval : f (1 / 2) = 7 := by
    have hexp : -(((3 : ℝ) - 1) * 3 / 3) = (-2 : ℝ) := by norm_num
    have hrpow : (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      norm_num
    simp only [f, hexp, hrpow, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hle : sInf (f '' Set.Ioo 0 1) ≤ 7 :=
    (csInf_le hbdd ⟨1 / 2, hmem, rfl⟩).trans_eq hval
  have hcount : (monomialCount 3 3 (((3 - 1) * 3) / 3) : ℝ) = 10 := by
    change (monomialCount 3 3 2 : ℝ) = 10
    rw [monomialCount_three_three_two]
    norm_num
  rw [hcount]
  linarith

end ChernoffBound

end Papers.arxiv_2401_17507

end
