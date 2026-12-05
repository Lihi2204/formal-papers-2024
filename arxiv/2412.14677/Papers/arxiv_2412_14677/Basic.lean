module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Clifford geometric
   algebra: Real and complex spinor data tables", arXiv:2412.14677 (v1),
   https://arxiv.org/abs/2412.14677. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14677.Idempotents
public import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.ScalarTrace.Basic

/-!
# Canonical Blade Calculus, Section I Ring Examples, and Left-Ideal Dimension

This module develops the canonical basis-blade calculus on $Cl_{p,q}$ and
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{p,q}$ and proves the Section I ring/ideal examples, natural
idempotent partial order, and $2^{n-k}$ left-ideal dimension formula from A. Acus and A. Dargys,
*"Clifford geometric algebra: Real and complex spinor data tables"*, `arXiv:2412.14677v1`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_14677.IdempotentElem`,
  `Papers.arxiv_2412_14677.instPartialOrderIdempotentElem`,
  `Papers.arxiv_2412_14677.quaternion_mul_not_comm`,
  `Papers.arxiv_2412_14677.matrix_real_mul_not_comm`,
  `Papers.arxiv_2412_14677.mem_evenIntIdeal_iff`, and
  `Papers.arxiv_2412_14677.commRing_left_iff_right_ideal`: bundled idempotents equipped with
  the natural partial order $e_2 \le e_1 \iff e_1 e_2 = e_2 \land e_2 e_1 = e_2$ and the Section I
  noncommutative division-ring, matrix-ring, and ideal examples.
* `Papers.arxiv_2412_14677.realBasis`, `Papers.arxiv_2412_14677.complexBasis`, and
  `Papers.arxiv_2412_14677.bladeMulSign`: canonical multivector bases and signed blade
  multiplication laws on `RealCl p q` and `ComplexCl p q`.
* `Papers.arxiv_2412_14677.involute_realBlade`, `Papers.arxiv_2412_14677.reverse_realBlade`,
  `Papers.arxiv_2412_14677.star_realBlade`, `Papers.arxiv_2412_14677.scalarTrace_realBlade`,
  `Papers.arxiv_2412_14677.realSharp_realBlade` (and complex counterparts): exact action of all
  Clifford involutions, scalar trace, and index-raising on canonical basis blades.
* `Papers.arxiv_2412_14677.finrank_span_realCl_of_scalarTrace` and
  `Papers.arxiv_2412_14677.finrank_span_complexCl_of_scalarTrace`: an idempotent $P$ with scalar
  part $2^{-k}$ generates a left ideal of dimension $2^{p+q-k}$.

## Source correspondence

* `AlgebraicSpinors.tex` Section I (`\label{definitions}`, lines 141–216): division-ring and
  matrix noncommutativity, even-integer ideal, idempotent partial order, $Cl_{3,0}$ idempotent
  examples, and $2^{n-k}$ left-ideal dimension.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate Quaternion symmDiff TensorProduct

/-! ### Scoped `Invertible 2` instances on real and complex Clifford algebras -/

/-- Scoped `Invertible 2` instance on `RealCl p q` with `⅟2 = algebraMap ℝ _ 2⁻¹`. -/
noncomputable scoped instance instInvertibleTwoRealCl (p q : ℕ) :
    Invertible (2 : RealCl p q) where
  invOf := algebraMap ℝ (RealCl p q) (2⁻¹ : ℝ)
  invOf_mul_self := by
    have h2 : (2 : RealCl p q) = algebraMap ℝ (RealCl p q) 2 := (map_ofNat _ 2).symm
    rw [h2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  mul_invOf_self := by
    have h2 : (2 : RealCl p q) = algebraMap ℝ (RealCl p q) 2 := (map_ofNat _ 2).symm
    rw [h2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]

theorem invOf_two_realCl (p q : ℕ) :
    ⅟(2 : RealCl p q) = algebraMap ℝ (RealCl p q) (2⁻¹ : ℝ) := by
  rfl

/-- Scoped `Invertible 2` instance on `ComplexCl p q` with `⅟2 = algebraMap ℂ _ 2⁻¹`. -/
noncomputable scoped instance instInvertibleTwoComplexCl (p q : ℕ) :
    Invertible (2 : ComplexCl p q) where
  invOf := algebraMap ℂ (ComplexCl p q) (2⁻¹ : ℂ)
  invOf_mul_self := by
    have h2 : (2 : ComplexCl p q) = algebraMap ℂ (ComplexCl p q) 2 := (map_ofNat _ 2).symm
    rw [h2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  mul_invOf_self := by
    have h2 : (2 : ComplexCl p q) = algebraMap ℂ (ComplexCl p q) 2 := (map_ofNat _ 2).symm
    rw [h2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]

theorem invOf_two_complexCl (p q : ℕ) :
    ⅟(2 : ComplexCl p q) = algebraMap ℂ (ComplexCl p q) (2⁻¹ : ℂ) := by
  rfl

/-! ### Section I: Ring/ideal examples and partial order on idempotents -/

/-- Bundled idempotent element of a multiplicative type, used to equip the idempotent locus with
the natural partial order `IdempotentOrderLE`. -/
@[ext]
structure IdempotentElem (R : Type*) [Mul R] where
  /-- Underlying ring or semigroup element. -/
  val : R
  /-- Proof that `val * val = val`. -/
  idem : IsIdempotentElem val

/-- `IdempotentOrderLE` defines a genuine partial order on the idempotents of any multiplicative
semigroup (`AlgebraicSpinors.tex` line 190). -/
instance instPartialOrderIdempotentElem {R : Type*} [Semigroup R] :
    PartialOrder (IdempotentElem R) where
  le a b := IdempotentOrderLE a.val b.val
  le_refl a := idempotentOrderLE_iff.mpr ⟨a.idem.eq, a.idem.eq⟩
  le_trans a b c hab hbc := by
    obtain ⟨hba, hab'⟩ := idempotentOrderLE_iff.mp hab
    obtain ⟨hcb, hbc'⟩ := idempotentOrderLE_iff.mp hbc
    refine idempotentOrderLE_iff.mpr ⟨?_, ?_⟩
    · calc c.val * a.val = c.val * (b.val * a.val) := by rw [hba]
        _ = (c.val * b.val) * a.val := (mul_assoc _ _ _).symm
        _ = b.val * a.val := by rw [hcb]
        _ = a.val := hba
    · calc a.val * c.val = (a.val * b.val) * c.val := by rw [hab']
        _ = a.val * (b.val * c.val) := mul_assoc _ _ _
        _ = a.val * b.val := by rw [hbc']
        _ = a.val := hab'
  le_antisymm a b hab hba := IdempotentElem.ext ((idempotentOrderLE_iff.mp hab).2.symm.trans
    (idempotentOrderLE_iff.mp hba).1)

@[simp]
theorem idempotentElem_le_iff {R : Type*} [Semigroup R] {a b : IdempotentElem R} :
    a ≤ b ↔ IdempotentOrderLE a.val b.val := by
  rfl

/-- The quaternion division ring $\mathbb{H}$ is noncommutative (`AlgebraicSpinors.tex`
lines 144–146, Table I). -/
theorem quaternion_mul_not_comm : ∃ a b : ℍ[ℝ], a * b ≠ b * a := by
  refine ⟨quatQ1, quatQ2, ?_⟩
  rw [quatQ1_mul_quatQ2, quatQ2_mul_quatQ1]
  intro h
  have hre : (quatQ3 : ℍ[ℝ]).imK = (-quatQ3 : ℍ[ℝ]).imK := congrArg QuaternionAlgebra.imK h
  simp [quatQ3_def] at hre
  norm_num at hre

/-- Real $n \times n$ matrix rings are noncommutative for all $n \ge 2$ (`AlgebraicSpinors.tex`
lines 169–170). -/
theorem matrix_real_mul_not_comm (n : ℕ) :
    ∃ A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, A * B ≠ B * A := by
  refine ⟨matE 0 1, matE 1 0, ?_⟩
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [matE_def] at h00

/-- Even integers form an ideal of $\mathbb{Z}$ (`AlgebraicSpinors.tex` lines 179–180). -/
theorem mem_evenIntIdeal_iff (m : ℤ) :
    m ∈ (Ideal.span {(2 : ℤ)} : Ideal ℤ) ↔ Even m := by
  rw [Ideal.mem_span_singleton, even_iff_two_dvd]

/-- In a commutative ring, left-ideal absorption and right-ideal absorption coincide
(`AlgebraicSpinors.tex` line 181). -/
theorem commRing_left_iff_right_ideal {R : Type*} [CommRing R] (S : Set R) :
    (∀ r : R, ∀ a ∈ S, r * a ∈ S) ↔ (∀ r : R, ∀ a ∈ S, a * r ∈ S) := by
  simp_rw [mul_comm]

/-! ### Canonical multivector bases and signed blade multiplication -/

/-- Canonical $2^{p+q}$-element blade basis of `RealCl p q`. -/
noncomputable def realBasis (p q : ℕ) :
    Module.Basis (Finset (Fin (p + q))) ℝ (RealCl p q) :=
  CliffordAlgebra.basis (TauCeti.realCliffordForm p q) (Pi.basisFun ℝ (Fin (p + q)))

theorem realBasis_def (p q : ℕ) :
    realBasis p q =
      CliffordAlgebra.basis (TauCeti.realCliffordForm p q) (Pi.basisFun ℝ (Fin (p + q))) := by
  rfl

@[simp]
theorem realBasis_apply (p q : ℕ) (s : Finset (Fin (p + q))) :
    realBasis p q s = realBlade p q s := by
  rw [realBasis_def, realBlade_def]

/-- Canonical $2^{p+q}$-element $\mathbb{C}$-blade basis of `ComplexCl p q`. -/
noncomputable def complexBasis (p q : ℕ) :
    Module.Basis (Finset (Fin (p + q))) ℂ (ComplexCl p q) :=
  CliffordAlgebra.basis ((TauCeti.realCliffordForm p q).baseChange ℂ)
    ((Pi.basisFun ℝ (Fin (p + q))).baseChange ℂ)

theorem complexBasis_def (p q : ℕ) :
    complexBasis p q =
      CliffordAlgebra.basis ((TauCeti.realCliffordForm p q).baseChange ℂ)
        ((Pi.basisFun ℝ (Fin (p + q))).baseChange ℂ) := by
  rfl

@[simp]
theorem complexBasis_apply (p q : ℕ) (s : Finset (Fin (p + q))) :
    complexBasis p q s = complexBlade p q s := by
  rw [complexBasis_def, complexBlade_def]

/-- Complex dimension of `ComplexCl p q` is $2^{p+q}$. -/
theorem finrank_complexCl (p q : ℕ) :
    Module.finrank ℂ (ComplexCl p q) = 2 ^ (p + q) := by
  rw [Module.finrank_eq_card_basis (complexBasis p q), Fintype.card_finset, Fintype.card_fin]

/-- Orthogonality of the base-changed standard basis of $\mathbb{C}^{p+q}$. -/
theorem isOrtho_associated_baseChange_realCliffordForm (p q : ℕ) :
    (QuadraticMap.associated ((TauCeti.realCliffordForm p q).baseChange ℂ)).IsOrthoᵢ
      ((Pi.basisFun ℝ (Fin (p + q))).baseChange ℂ) := by
  intro i j hij
  change (QuadraticMap.associated ((TauCeti.realCliffordForm p q).baseChange ℂ))
      (((Pi.basisFun ℝ (Fin (p + q))).baseChange ℂ) i)
      (((Pi.basisFun ℝ (Fin (p + q))).baseChange ℂ) j) = 0
  rw [QuadraticForm.associated_baseChange, Module.Basis.baseChange_apply,
    Module.Basis.baseChange_apply, LinearMap.BilinForm.baseChange_tmul]
  have hortho : (QuadraticMap.associated (TauCeti.realCliffordForm p q))
      (Pi.basisFun ℝ (Fin (p + q)) i) (Pi.basisFun ℝ (Fin (p + q)) j) = 0 :=
    TauCeti.isOrthoᵢ_associated_realCliffordForm p q hij
  rw [hortho, zero_smul]

/-- Value of the base-changed quadratic form on the $i$-th standard $\mathbb{C}$-basis vector. -/
theorem baseChange_realCliffordForm_basis_apply (p q : ℕ) (i : Fin (p + q)) :
    ((TauCeti.realCliffordForm p q).baseChange ℂ)
      (((Pi.basisFun ℝ (Fin (p + q))).baseChange ℂ) i) =
      (TauCeti.realCliffordWeight p q i : ℂ) := by
  rw [Module.Basis.baseChange_apply, Pi.basisFun_apply, QuadraticForm.baseChange_tmul,
    TauCeti.realCliffordForm_apply_single]
  simp [Algebra.smul_def]

/-- Square of the $i$-th canonical generator in `RealCl p q`. -/
@[simp]
theorem realGen_mul_self (p q : ℕ) (i : Fin (p + q)) :
    realGen p q i * realGen p q i =
      algebraMap ℝ (RealCl p q) (TauCeti.realCliffordWeight p q i) := by
  rw [realGen_def, CliffordAlgebra.ι_sq_scalar, TauCeti.realCliffordForm_apply_single, one_pow,
    mul_one]

/-- Distinct canonical generators in `RealCl p q` anticommute. -/
theorem realGen_mul_realGen_of_ne {p q : ℕ} {i j : Fin (p + q)} (hij : i ≠ j) :
    realGen p q i * realGen p q j = -(realGen p q j * realGen p q i) := by
  rw [realGen_def, realGen_def]
  exact eq_neg_of_add_eq_zero_left
    (CliffordAlgebra.ι_mul_ι_add_swap_of_isOrtho
      (TauCeti.isOrtho_realCliffordForm_single hij 1 1))

/-- Canonical embedding `ofBaseChangeAux ℂ` maps `realGen p q i` to `complexGen p q i`. -/
@[simp]
theorem ofBaseChangeAux_realGen (p q : ℕ) (i : Fin (p + q)) :
    CliffordAlgebra.ofBaseChangeAux ℂ (TauCeti.realCliffordForm p q) (realGen p q i) =
      complexGen p q i := by
  rw [realGen_def, complexGen_def,
    CliffordAlgebra.ι_baseChange_tmul_eq_smul_ofBaseChangeAux, one_smul]

/-- Square of the $i$-th canonical generator in `ComplexCl p q`. -/
@[simp]
theorem complexGen_mul_self (p q : ℕ) (i : Fin (p + q)) :
    complexGen p q i * complexGen p q i =
      algebraMap ℂ (ComplexCl p q) (TauCeti.realCliffordWeight p q i : ℂ) := by
  rw [← ofBaseChangeAux_realGen, ← map_mul, realGen_mul_self, AlgHom.commutes]
  rfl

/-- Distinct canonical generators in `ComplexCl p q` anticommute. -/
theorem complexGen_mul_complexGen_of_ne {p q : ℕ} {i j : Fin (p + q)} (hij : i ≠ j) :
    complexGen p q i * complexGen p q j = -(complexGen p q j * complexGen p q i) := by
  rw [← ofBaseChangeAux_realGen, ← ofBaseChangeAux_realGen, ← map_mul,
    realGen_mul_realGen_of_ne hij, map_neg, map_mul]

/-- Exact sign $(-1)^{\mathrm{inv}(s,t)} \prod_{i \in s \cap t} w_i$ in the product
$\mathbf{e}_s \mathbf{e}_t = \mathrm{bladeMulSign}(s, t)\, \mathbf{e}_{s \Delta t}$. -/
def bladeMulSign (p q : ℕ) (s t : Finset (Fin (p + q))) : ℝ :=
  (-1 : ℝ) ^ (∑ i ∈ s, (t.filter (· < i)).card) *
    ∏ i ∈ s ∩ t, TauCeti.realCliffordWeight p q i

theorem bladeMulSign_def (p q : ℕ) (s t : Finset (Fin (p + q))) :
    bladeMulSign p q s t =
      (-1 : ℝ) ^ (∑ i ∈ s, (t.filter (· < i)).card) *
        ∏ i ∈ s ∩ t, TauCeti.realCliffordWeight p q i := by
  rfl

/-- Exact product formula for two canonical basis blades in `RealCl p q`. -/
theorem realBlade_mul_realBlade (p q : ℕ) (s t : Finset (Fin (p + q))) :
    realBlade p q s * realBlade p q t =
      bladeMulSign p q s t • realBlade p q (s ∆ t) := by
  rw [realBlade_def, realBlade_def, realBlade_def,
    CliffordAlgebra.basis_mul_basis (TauCeti.isOrthoᵢ_associated_realCliffordForm p q),
    bladeMulSign_def]
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.basisFun_apply, TauCeti.realCliffordForm_apply_single, one_pow, mul_one]

/-- Exact product formula for two canonical basis blades in `ComplexCl p q`. -/
theorem complexBlade_mul_complexBlade (p q : ℕ) (s t : Finset (Fin (p + q))) :
    complexBlade p q s * complexBlade p q t =
      (bladeMulSign p q s t : ℂ) • complexBlade p q (s ∆ t) := by
  rw [complexBlade_def, complexBlade_def, complexBlade_def,
    CliffordAlgebra.basis_mul_basis (isOrtho_associated_baseChange_realCliffordForm p q),
    bladeMulSign_def]
  congr 1
  simp

/-- Canonical embedding `ofBaseChangeAux ℂ` maps `realBlade p q s` to `complexBlade p q s`. -/
@[simp]
theorem ofBaseChangeAux_realBlade (p q : ℕ) (s : Finset (Fin (p + q))) :
    CliffordAlgebra.ofBaseChangeAux ℂ (TauCeti.realCliffordForm p q) (realBlade p q s) =
      complexBlade p q s := by
  rw [realBlade_def, complexBlade_def,
    CliffordAlgebra.basis_eq_prod_map_sort (TauCeti.isOrthoᵢ_associated_realCliffordForm p q),
    CliffordAlgebra.basis_eq_prod_map_sort (isOrtho_associated_baseChange_realCliffordForm p q),
    map_list_prod]
  congr 1
  simp only [List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply, Pi.basisFun_apply, Module.Basis.baseChange_apply]
  rw [← realGen_def, ofBaseChangeAux_realGen, complexGen_def]

/-- Scalar complex conjugation fixes every real-coefficient basis blade `complexBlade p q s`. -/
@[simp]
theorem complexConj_complexBlade (p q : ℕ) (s : Finset (Fin (p + q))) :
    CliffordAlgebra.complexConj (TauCeti.realCliffordForm p q) (complexBlade p q s) =
      complexBlade p q s := by
  rw [← ofBaseChangeAux_realBlade, CliffordAlgebra.complexConj_ofBaseChangeAux]

/-- Scalar complex conjugation fixes `complexGen p q i`. -/
@[simp]
theorem complexConj_complexGen (p q : ℕ) (i : Fin (p + q)) :
    CliffordAlgebra.complexConj (TauCeti.realCliffordForm p q) (complexGen p q i) =
      complexGen p q i := by
  rw [← complexBlade_singleton, complexConj_complexBlade]

/-- Grade inversion on a canonical real blade multiplies by $(-1)^{|s|}$. -/
@[simp]
theorem involute_realBlade (p q : ℕ) (s : Finset (Fin (p + q))) :
    CliffordAlgebra.involute (realBlade p q s) = (-1 : ℝ) ^ s.card • realBlade p q s := by
  rw [realBlade_def,
    CliffordAlgebra.involute_basis (TauCeti.isOrthoᵢ_associated_realCliffordForm p q)]

/-- Grade inversion on a canonical complex blade multiplies by $(-1)^{|s|}$. -/
@[simp]
theorem involute_complexBlade (p q : ℕ) (s : Finset (Fin (p + q))) :
    CliffordAlgebra.involute (complexBlade p q s) = (-1 : ℂ) ^ s.card • complexBlade p q s := by
  rw [complexBlade_def,
    CliffordAlgebra.involute_basis (isOrtho_associated_baseChange_realCliffordForm p q)]

private lemma prod_map_ι_reverse_sign {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {Q : QuadraticForm R M} :
    ∀ l : List M, l.Pairwise Q.IsOrtho →
      CliffordAlgebra.reverse ((l.map (CliffordAlgebra.ι Q)).prod) =
        (-1 : R) ^ (l.length * (l.length - 1) / 2) • (l.map (CliffordAlgebra.ι Q)).prod
  | [], _ => by simp
  | [m], _ => by simp
  | m :: n :: rest, hpw => by
    obtain ⟨hm, htail⟩ := List.pairwise_cons.mp hpw
    have ih := prod_map_ι_reverse_sign (n :: rest) htail
    set k := (n :: rest).length
    have hcomm : ∀ l' : List M, (∀ x ∈ l', Q.IsOrtho m x) →
        (l'.map (CliffordAlgebra.ι Q)).prod * CliffordAlgebra.ι Q m =
          (-1 : R) ^ l'.length • (CliffordAlgebra.ι Q m * (l'.map (CliffordAlgebra.ι Q)).prod) := by
      intro l' hl'
      induction l' with
      | nil => simp
      | cons y ys ihys =>
        have hmy : CliffordAlgebra.ι Q y * CliffordAlgebra.ι Q m =
            -(CliffordAlgebra.ι Q m * CliffordAlgebra.ι Q y) :=
          eq_neg_of_add_eq_zero_left
            (CliffordAlgebra.ι_mul_ι_add_swap_of_isOrtho (hl' y List.mem_cons_self).symm)
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        rw [mul_assoc, ihys fun z hz ↦ hl' z (List.mem_cons_of_mem y hz), mul_smul_comm,
          ← mul_assoc (CliffordAlgebra.ι Q y), hmy, neg_mul,
          ← neg_one_smul R (CliffordAlgebra.ι Q m * _ * _), smul_smul, pow_succ, mul_assoc]
    have hhead : ((m :: n :: rest).map (CliffordAlgebra.ι Q)).prod =
        CliffordAlgebra.ι Q m * ((n :: rest).map (CliffordAlgebra.ι Q)).prod := rfl
    rw [hhead, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, ih, smul_mul_assoc,
      hcomm (n :: rest) hm, smul_smul]
    congr 1
    have hlen : (m :: n :: rest).length = k + 1 := rfl
    have hdiv : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
      cases rest with
      | nil => norm_num [k]
      | cons r rs =>
        set m' := rs.length + 1
        change (m' + 2) * (m' + 1) / 2 = (m' + 1) * m' / 2 + (m' + 1)
        have hmul : (m' + 2) * (m' + 1) = (m' + 1) * m' + 2 * (m' + 1) := by ring
        rw [hmul, Nat.add_mul_div_left _ _ (by norm_num)]
    rw [hlen, Nat.add_sub_cancel, hdiv, pow_add]

/-- Reversion on a canonical real blade multiplies by $(-1)^{|s|(|s|-1)/2}$. -/
@[simp]
theorem reverse_realBlade (p q : ℕ) (s : Finset (Fin (p + q))) :
    CliffordAlgebra.reverse (realBlade p q s) =
      (-1 : ℝ) ^ (s.card * (s.card - 1) / 2) • realBlade p q s := by
  have hortho :=
    (TauCeti.isOrthoᵢ_associated_realCliffordForm p q).pairwise_isOrtho_map_sort s
  rw [realBlade_def,
    CliffordAlgebra.basis_eq_prod_map_sort (TauCeti.isOrthoᵢ_associated_realCliffordForm p q),
    prod_map_ι_reverse_sign _ hortho]
  simp

/-- Reversion on a canonical complex blade multiplies by $(-1)^{|s|(|s|-1)/2}$. -/
@[simp]
theorem reverse_complexBlade (p q : ℕ) (s : Finset (Fin (p + q))) :
    CliffordAlgebra.reverse (complexBlade p q s) =
      (-1 : ℂ) ^ (s.card * (s.card - 1) / 2) • complexBlade p q s := by
  rw [← ofBaseChangeAux_realBlade, ← CliffordAlgebra.ofBaseChangeAux_reverse, reverse_realBlade]
  change CliffordAlgebra.ofBaseChangeAux ℂ _
      (algebraMap ℝ _ ((-1 : ℝ) ^ (s.card * (s.card - 1) / 2)) * realBlade p q s) = _
  rw [map_mul, AlgHom.commutes, ofBaseChangeAux_realBlade, Algebra.smul_def]
  simp

/-- Clifford conjugation (`star`) on a canonical real blade multiplies by $(-1)^{|s|(|s|+1)/2}$. -/
@[simp]
theorem star_realBlade (p q : ℕ) (s : Finset (Fin (p + q))) :
    star (realBlade p q s) = (-1 : ℝ) ^ (s.card * (s.card + 1) / 2) • realBlade p q s := by
  rw [CliffordAlgebra.star_def, involute_realBlade, map_smul, reverse_realBlade, smul_smul]
  congr 1
  rw [← pow_add]
  congr 1
  cases hs : s.card with
  | zero => simp
  | succ m =>
    have hmul : (m + 1) * (m + 1 + 1) = (m + 1) * m + 2 * (m + 1) := by ring
    rw [Nat.add_sub_cancel, hmul, Nat.add_mul_div_left _ _ (by norm_num), Nat.add_comm]

/-- Clifford conjugation (`star`) on a canonical complex blade multiplies by
$(-1)^{|s|(|s|+1)/2}$. -/
@[simp]
theorem star_complexBlade (p q : ℕ) (s : Finset (Fin (p + q))) :
    star (complexBlade p q s) = (-1 : ℂ) ^ (s.card * (s.card + 1) / 2) • complexBlade p q s := by
  rw [← ofBaseChangeAux_realBlade, ← CliffordAlgebra.ofBaseChangeAux_star, star_realBlade]
  change CliffordAlgebra.ofBaseChangeAux ℂ _
      (algebraMap ℝ _ ((-1 : ℝ) ^ (s.card * (s.card + 1) / 2)) * realBlade p q s) = _
  rw [map_mul, AlgHom.commutes, ofBaseChangeAux_realBlade, Algebra.smul_def]
  simp

/-- Scalar trace of a canonical real blade is $1$ on $\emptyset$ and $0$ on nonempty subsets. -/
@[simp]
theorem scalarTrace_realBlade (p q : ℕ) (s : Finset (Fin (p + q))) :
    CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) (realBlade p q s) =
      if s = ∅ then 1 else 0 := by
  have h := CliffordAlgebra.scalarTrace_reverse_basis_mul_basis
    (TauCeti.isOrthoᵢ_associated_realCliffordForm p q) ∅ s
  simpa [realBlade_def, eq_comm] using h

/-- Scalar trace of a canonical complex blade is $1$ on $\emptyset$ and $0$ on nonempty subsets. -/
@[simp]
theorem scalarTrace_complexBlade (p q : ℕ) (s : Finset (Fin (p + q))) :
    CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ)
      (complexBlade p q s) = if s = ∅ then 1 else 0 := by
  have h := CliffordAlgebra.scalarTrace_reverse_basis_mul_basis
    (isOrtho_associated_baseChange_realCliffordForm p q) ∅ s
  simpa [complexBlade_def, eq_comm] using h

/-- Coordinate at $\emptyset$ in `realBasis p q` is `scalarTrace`. -/
theorem realBasis_repr_empty (p q : ℕ) (x : RealCl p q) :
    (realBasis p q).repr x ∅ = CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) x := by
  rw [realBasis_def, CliffordAlgebra.basis_repr_empty]

/-- Coordinate at $\emptyset$ in `complexBasis p q` is `scalarTrace`. -/
theorem complexBasis_repr_empty (p q : ℕ) (x : ComplexCl p q) :
    (complexBasis p q).repr x ∅ =
      CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ) x := by
  rw [complexBasis_def, CliffordAlgebra.basis_repr_empty]

/-- Reciprocal-basis automorphism `realSharp p q` multiplies `realBlade p q s` by
$\prod_{i \in s} w_i$. -/
@[simp]
theorem realSharp_realBlade (p q : ℕ) (s : Finset (Fin (p + q))) :
    realSharp p q (realBlade p q s) =
      (∏ i ∈ s, TauCeti.realCliffordWeight p q i) • realBlade p q s := by
  rw [realBlade_def,
    CliffordAlgebra.basis_eq_prod_map_sort (TauCeti.isOrthoᵢ_associated_realCliffordForm p q),
    map_list_prod]
  have hmap : ((s.sort.map (Pi.basisFun ℝ (Fin (p + q)))).map
        (CliffordAlgebra.ι (TauCeti.realCliffordForm p q))).map (realSharp p q) =
      s.sort.map fun i ↦ TauCeti.realCliffordWeight p q i • realGen p q i := by
    simp only [List.map_map]
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, Pi.basisFun_apply]
    rw [← realGen_def, realSharp_gen]
  rw [hmap]
  have hprod : ∀ l : List (Fin (p + q)),
      (l.map fun i ↦ TauCeti.realCliffordWeight p q i • realGen p q i).prod =
        (l.map (TauCeti.realCliffordWeight p q)).prod • (l.map (realGen p q)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]
  have hsort_prod : (s.sort.map (TauCeti.realCliffordWeight p q)).prod =
      ∏ i ∈ s, TauCeti.realCliffordWeight p q i := by
    change ((s.sort : Multiset (Fin (p + q))).map (TauCeti.realCliffordWeight p q)).prod = _
    rw [Finset.sort_eq]
    rfl
  rw [hprod, hsort_prod]
  congr 1
  simp only [List.map_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  rw [Function.comp_apply, Pi.basisFun_apply, realGen_def]

/-- Reciprocal-basis automorphism `complexSharp p q` multiplies `complexBlade p q s` by
$\prod_{i \in s} w_i$. -/
@[simp]
theorem complexSharp_complexBlade (p q : ℕ) (s : Finset (Fin (p + q))) :
    complexSharp p q (complexBlade p q s) =
      (∏ i ∈ s, (TauCeti.realCliffordWeight p q i : ℂ)) • complexBlade p q s := by
  rw [complexBlade_def,
    CliffordAlgebra.basis_eq_prod_map_sort (isOrtho_associated_baseChange_realCliffordForm p q),
    map_list_prod]
  have hmap :
      ((s.sort.map ((Pi.basisFun ℝ (Fin (p + q))).baseChange ℂ)).map
        (CliffordAlgebra.ι ((TauCeti.realCliffordForm p q).baseChange ℂ))).map
        (complexSharp p q) =
      s.sort.map fun i ↦ (TauCeti.realCliffordWeight p q i : ℂ) • complexGen p q i := by
    simp only [List.map_map]
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, Module.Basis.baseChange_apply, Pi.basisFun_apply]
    rw [← complexGen_def, complexSharp_gen]
  rw [hmap]
  have hprod : ∀ l : List (Fin (p + q)),
      (l.map fun i ↦ (TauCeti.realCliffordWeight p q i : ℂ) • complexGen p q i).prod =
        (l.map fun i ↦ (TauCeti.realCliffordWeight p q i : ℂ)).prod •
          (l.map (complexGen p q)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]
  have hsort_prod : (s.sort.map fun i ↦ (TauCeti.realCliffordWeight p q i : ℂ)).prod =
      ∏ i ∈ s, (TauCeti.realCliffordWeight p q i : ℂ) := by
    change ((s.sort : Multiset (Fin (p + q))).map
      fun i ↦ (TauCeti.realCliffordWeight p q i : ℂ)).prod = _
    rw [Finset.sort_eq]
    rfl
  rw [hprod, hsort_prod]
  congr 1
  simp only [List.map_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  rw [Function.comp_apply, Module.Basis.baseChange_apply, Pi.basisFun_apply, complexGen_def]

/-- Reciprocal-basis automorphism `complexSharp p q` commutes with `ofBaseChangeAux ℂ`. -/
theorem complexSharp_ofBaseChangeAux (p q : ℕ) (x : RealCl p q) :
    complexSharp p q (CliffordAlgebra.ofBaseChangeAux ℂ (TauCeti.realCliffordForm p q) x) =
      CliffordAlgebra.ofBaseChangeAux ℂ (TauCeti.realCliffordForm p q) (realSharp p q x) := by
  rw [complexSharp_def, realSharp_def, CliffordAlgebra.equivOfIsometry_apply,
    CliffordAlgebra.equivOfIsometry_apply]
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp; rfl
  | ι m => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | mul z w hz hw => simp only [map_mul, hz, hw]

/-! ### Section I: Left-ideal dimension $2^{n-k}$ and $Cl_{3,0}$ examples -/

private lemma finrank_span_cliffordAlgebra_of_scalarTrace {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    {k : ℕ} (hk : k ≤ Module.finrank K V) {P : CliffordAlgebra Q} (hP : IsIdempotentElem P)
    (htr : CliffordAlgebra.scalarTrace Q P = (2 : K)⁻¹ ^ k) :
    Module.finrank K (Ideal.span {P} : Ideal (CliffordAlgebra Q)) =
      2 ^ (Module.finrank K V - k) := by
  let proj : CliffordAlgebra Q →ₗ[K] CliffordAlgebra Q := LinearMap.mulRight K P
  have hproj_idem : ∀ x : CliffordAlgebra Q, proj (proj x) = proj x := by
    intro x
    simpa [proj, mul_assoc] using congrArg (x * ·) hP.eq
  have hrange : LinearMap.range proj =
      (Ideal.span {P} : Ideal (CliffordAlgebra Q)).restrictScalars K := by
    ext x
    simp only [LinearMap.mem_range, Submodule.restrictScalars_mem,
      TauCeti.mem_span_singleton_iff_mul_eq_self hP, proj, LinearMap.mulRight_apply]
    exact ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, mul_assoc, hP.eq], fun hx ↦ ⟨x, hx⟩⟩
  have hisProj : LinearMap.IsProj (LinearMap.range proj) proj :=
    ⟨fun x ↦ ⟨x, rfl⟩, fun x hx ↦ by rcases hx with ⟨y, rfl⟩; exact hproj_idem y⟩
  let revEquiv : CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q :=
    { toLinearMap := CliffordAlgebra.reverse
      invFun := CliffordAlgebra.reverse
      left_inv := CliffordAlgebra.reverse_reverse
      right_inv := CliffordAlgebra.reverse_reverse }
  have hconj_eq : revEquiv.conj proj = LinearMap.mulLeft K (CliffordAlgebra.reverse P) := by
    ext x
    simp [revEquiv, proj, LinearEquiv.conj_apply]
  have htr_eq : LinearMap.trace K (CliffordAlgebra Q) proj =
      (2 : K) ^ Module.finrank K V * CliffordAlgebra.scalarTrace Q P := by
    rw [← LinearMap.trace_conj' proj revEquiv, hconj_eq,
      CliffordAlgebra.trace_mulLeft_eq_two_pow_mul_scalarTrace,
      CliffordAlgebra.scalarTrace_reverse]
  have hcast : (Module.finrank K (Ideal.span {P} : Ideal (CliffordAlgebra Q)) : K) =
      ((2 ^ (Module.finrank K V - k) : ℕ) : K) := by
    have hrf : Module.finrank K (Ideal.span {P} : Ideal (CliffordAlgebra Q)) =
        Module.finrank K (LinearMap.range proj) := by
      rw [hrange]; rfl
    rw [hrf, ← hisProj.trace, htr_eq, htr, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : K) ^ Module.finrank K V =
        (2 : K) ^ (Module.finrank K V - k) * (2 : K) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    rw [hpow, mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
  exact Nat.cast_injective hcast

/-- Any idempotent $P \in Cl_{p,q}$ whose scalar part is $2^{-k}$ ($k \le p + q$) generates a
left ideal $Cl_{p,q} P$ of real vector-space dimension $2^{p+q-k}$ (`AlgebraicSpinors.tex`
lines 211–212). -/
theorem finrank_span_realCl_of_scalarTrace {p q k : ℕ} (hk : k ≤ p + q) {P : RealCl p q}
    (hP : IsIdempotentElem P)
    (htr : CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p q) P = (2 : ℝ)⁻¹ ^ k) :
    Module.finrank ℝ (Ideal.span {P} : Ideal (RealCl p q)) = 2 ^ (p + q - k) := by
  have hfin : Module.finrank ℝ (Fin (p + q) → ℝ) = p + q := by
    rw [Module.finrank_pi, Fintype.card_fin]
  simpa [hfin] using finrank_span_cliffordAlgebra_of_scalarTrace (by omega) hP htr

/-- Complex counterpart of `finrank_span_realCl_of_scalarTrace`: an idempotent
$P \in \mathbb{C} \otimes_{\mathbb{R}} Cl_{p,q}$ whose scalar part is $2^{-k}$ ($k \le p + q$)
generates a left ideal of complex dimension $2^{p+q-k}$. -/
theorem finrank_span_complexCl_of_scalarTrace {p q k : ℕ} (hk : k ≤ p + q) {P : ComplexCl p q}
    (hP : IsIdempotentElem P)
    (htr : CliffordAlgebra.scalarTrace ((TauCeti.realCliffordForm p q).baseChange ℂ) P =
      (2 : ℂ)⁻¹ ^ k) :
    Module.finrank ℂ (Ideal.span {P} : Ideal (ComplexCl p q)) = 2 ^ (p + q - k) := by
  have hfin : Module.finrank ℂ (ℂ ⊗[ℝ] (Fin (p + q) → ℝ)) = p + q := by
    rw [Module.finrank_eq_card_basis ((Pi.basisFun ℝ (Fin (p + q))).baseChange ℂ),
      Fintype.card_fin]
  simpa [hfin] using finrank_span_cliffordAlgebra_of_scalarTrace (by omega) hP htr

/-- Section I example (`AlgebraicSpinors.tex` line 184): $\frac{1}{2}(1 + \mathbf{e}_3)$ is an
idempotent in $Cl_{3,0}$. -/
theorem isIdempotentElem_cl30_half_one_add_e3 :
    IsIdempotentElem (involutionFactor (realGen 3 0 2) true) := by
  apply isIdempotentElem_involutionFactor
  rw [realGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), map_one]

/-- Section I example (`AlgebraicSpinors.tex` lines 185–186): $\frac{1}{2}(1 + \mathbf{e}_1)$ and
$\frac{1}{2}(1 - \mathbf{e}_1)$ are annihilating idempotents in $Cl_{3,0}$. -/
theorem cl30_half_one_pm_e1_annihilating :
    IsIdempotentElem (involutionFactor (realGen 3 0 0) true) ∧
      IsIdempotentElem (involutionFactor (realGen 3 0 0) false) ∧
      involutionFactor (realGen 3 0 0) true * involutionFactor (realGen 3 0 0) false = 0 ∧
      involutionFactor (realGen 3 0 0) false * involutionFactor (realGen 3 0 0) true = 0 := by
  have hsq : realGen 3 0 0 * realGen 3 0 0 = 1 := by
    rw [realGen_mul_self, TauCeti.realCliffordWeight_of_lt (by decide), map_one]
  exact ⟨isIdempotentElem_involutionFactor hsq true,
    isIdempotentElem_involutionFactor hsq false,
    involutionFactor_mul_of_ne hsq Bool.noConfusion,
    involutionFactor_mul_of_ne hsq Bool.noConfusion⟩

end Papers.arxiv_2412_14677
