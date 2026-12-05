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

public import Papers.arxiv_2412_14677.Basic

/-!
# Universal Hermitian Spinor Norms and Signature-Blade Involution Identities

This module establishes the universal coordinate expansion, nonnegativity, and
positive-definiteness of the reciprocal-basis squared spinor norm
$\|\Psi\|^2 = \langle\Psi^\dagger\Psi\rangle_0$ on both $Cl_{p,q}$ and
$\mathbb{C} \otimes_{\mathbb{R}} Cl_{p,q}$, together with the general signature-blade sandwich
formulas rewriting $\Psi^\dagger$ in terms of reversion $\widetilde{\Psi}$ and Clifford
conjugation $\widetilde{\widehat{\Psi}}$, following Sections III, IV.B, and V of A. Acus and
A. Dargys, `arXiv:2412.14677v1`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_14677.realSpinorNormSq_eq_sum_sq`,
  `Papers.arxiv_2412_14677.realSpinorNormSq_nonneg`,
  `Papers.arxiv_2412_14677.realSpinorNormSq_eq_zero_iff`, and
  `Papers.arxiv_2412_14677.realSpinorNormSq_pos_iff`: universal sum-of-squares expansion and
  positive-definiteness of $\|\Psi\|^2$ in `RealCl p q`.
* `Papers.arxiv_2412_14677.realSpinorNormSq_zero_right`: Euclidean specialization
  $\|\Psi\|^2 = \langle\widetilde{\Psi}\Psi\rangle_0$ in $Cl_{p,0}$.
* `Papers.arxiv_2412_14677.complexSpinorNormSq_eq_sum_normSq`,
  `Papers.arxiv_2412_14677.im_complexSpinorNormSq`,
  `Papers.arxiv_2412_14677.re_complexSpinorNormSq_nonneg`, and
  `Papers.arxiv_2412_14677.complexSpinorNormSq_eq_zero_iff`: universal complex norm theorem
  $\langle\Psi^\dagger\Psi\rangle_0 = \sum_s |c_s|^2$.
* `Papers.arxiv_2412_14677.realDagger_eq_posBlade_reverse`,
  `Papers.arxiv_2412_14677.realDagger_eq_posBlade_star`,
  `Papers.arxiv_2412_14677.realDagger_eq_negBlade_reverse`,
  `Papers.arxiv_2412_14677.realDagger_eq_negBlade_star` (and complex counterparts): signature-
  blade sandwich formulas for $\Psi^\dagger$.

## Source correspondence

* `AlgebraicSpinors.tex` Section III item 7 (`\label{realGAspinors}`, lines 412–415).
* `AlgebraicSpinors.tex` Section IV.B (`\label{spinorNorm}`, lines 615–627).
* `AlgebraicSpinors.tex` Section V (`\label{complexGAspinors}`, lines 630–654).

## Formalization Notes

None in the general norm theory; table-specific norm typos in $Cl_{2,3}$, $Cl_{1,4}$, and
complex $Cl_{2,0}, Cl_{1,1}$ are documented in `README.md#formalization-notes` and proved with
counterexamples in the corresponding table modules.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate Quaternion symmDiff TensorProduct

/-! ### Universal Hermitian spinor norms on `RealCl p q` and `ComplexCl p q` -/

/-- `realDagger p q` is an $\mathbb{R}$-linear anti-homomorphism of `RealCl p q`. -/
theorem realDagger_mul (p q : ℕ) (x y : RealCl p q) :
    realDagger p q (x * y) = realDagger p q y * realDagger p q x := by
  rw [realDagger_apply, map_mul, CliffordAlgebra.reverse.map_mul, ← realDagger_apply,
    ← realDagger_apply]

theorem realDagger_one (p q : ℕ) : realDagger p q 1 = 1 := by
  simp [realDagger_apply]

theorem realDagger_algebraMap (p q : ℕ) (r : ℝ) :
    realDagger p q (algebraMap ℝ (RealCl p q) r) = algebraMap ℝ (RealCl p q) r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, realDagger_one]

theorem realDagger_gen (p q : ℕ) (i : Fin (p + q)) :
    realDagger p q (realGen p q i) = TauCeti.realCliffordWeight p q i • realGen p q i := by
  rw [realDagger_apply, realSharp_gen, map_smul, realGen_def, CliffordAlgebra.reverse_ι]

theorem realDagger_realBlade (p q : ℕ) (s : Finset (Fin (p + q))) :
    realDagger p q (realBlade p q s) =
      ((-1 : ℝ) ^ (s.card * (s.card - 1) / 2) *
        ∏ i ∈ s, TauCeti.realCliffordWeight p q i) • realBlade p q s := by
  rw [realDagger_apply, realSharp_realBlade, map_smul, reverse_realBlade, smul_smul, mul_comm]

/-- Universal coordinate expansion of the real spinor norm squared (`AlgebraicSpinors.tex`
lines 413–415 and 616–619): $\|\Psi\|^2 = \langle\Psi^\dagger\Psi\rangle_0 = \sum_s c_s^2$. -/
theorem realSpinorNormSq_eq_sum_sq (p q : ℕ) (Ψ : RealCl p q) :
    realSpinorNormSq p q Ψ =
      ∑ s : Finset (Fin (p + q)), ((realBasis p q).repr Ψ s) ^ 2 := by
  rw [realSpinorNormSq_def, realDagger_apply,
    CliffordAlgebra.scalarTrace_reverse_mul (TauCeti.isOrthoᵢ_associated_realCliffordForm p q),
    ← realBasis_def, Finsupp.sum_fintype _ _ (by simp)]
  have hsharp : ∀ s : Finset (Fin (p + q)),
      (realBasis p q).repr (realSharp p q Ψ) s =
        (∏ i ∈ s, TauCeti.realCliffordWeight p q i) * (realBasis p q).repr Ψ s := by
    intro s
    let ev := (Finsupp.lapply s : (Finset (Fin (p + q)) →₀ ℝ) →ₗ[ℝ] ℝ).comp
      (realBasis p q).repr.toLinearMap
    change ev (realSharp p q Ψ) = _
    conv_lhs => rw [← (realBasis p q).sum_repr Ψ]
    rw [map_sum, map_sum]
    rw [Finset.sum_eq_single s]
    · simp only [ev, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply]
      rw [map_smul, realBasis_apply, realSharp_realBlade, ← realBasis_apply, map_smul,
         map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
    · intro t _ hts
      simp only [ev, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply]
      rw [map_smul, realBasis_apply, realSharp_realBlade, ← realBasis_apply, map_smul,
        map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hts.symm, smul_zero, smul_zero]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hsharp s]
  have hprod : (∏ i ∈ s, TauCeti.realCliffordWeight p q i) *
      (∏ i ∈ s, TauCeti.realCliffordForm p q (Pi.basisFun ℝ (Fin (p + q)) i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Pi.basisFun_apply, TauCeti.realCliffordForm_apply_single, one_pow, mul_one,
      TauCeti.realCliffordWeight_mul_self]
  calc ((∏ i ∈ s, TauCeti.realCliffordWeight p q i) * (realBasis p q).repr Ψ s) *
        ((∏ i ∈ s, TauCeti.realCliffordForm p q (Pi.basisFun ℝ (Fin (p + q)) i)) *
          (realBasis p q).repr Ψ s)
      = ((∏ i ∈ s, TauCeti.realCliffordWeight p q i) *
          (∏ i ∈ s, TauCeti.realCliffordForm p q (Pi.basisFun ℝ (Fin (p + q)) i))) *
          ((realBasis p q).repr Ψ s) ^ 2 := by ring
    _ = ((realBasis p q).repr Ψ s) ^ 2 := by rw [hprod, one_mul]

/-- The universal real spinor norm squared is nonnegative for every multivector $\Psi$. -/
theorem realSpinorNormSq_nonneg (p q : ℕ) (Ψ : RealCl p q) :
    0 ≤ realSpinorNormSq p q Ψ := by
  rw [realSpinorNormSq_eq_sum_sq]
  exact Finset.sum_nonneg fun s _ ↦ sq_nonneg _

/-- Positive-definiteness of the universal real spinor norm: $\|\Psi\|^2 = 0 \iff \Psi = 0$. -/
@[simp]
theorem realSpinorNormSq_eq_zero_iff (p q : ℕ) {Ψ : RealCl p q} :
    realSpinorNormSq p q Ψ = 0 ↔ Ψ = 0 := by
  rw [realSpinorNormSq_eq_sum_sq,
    Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ (realBasis p q).repr.injective ?_, fun h ↦ by subst h; simp⟩
  ext s
  rw [map_zero, Finsupp.zero_apply]
  exact sq_eq_zero_iff.mp (h s (Finset.mem_univ s))

/-- Strict positivity of the universal real spinor norm on nonzero spinors (`AlgebraicSpinors.tex`
line 413). -/
theorem realSpinorNormSq_pos_iff (p q : ℕ) {Ψ : RealCl p q} :
    0 < realSpinorNormSq p q Ψ ↔ Ψ ≠ 0 := by
  refine ⟨fun h h0 ↦ ?_, fun h ↦ lt_of_le_of_ne (realSpinorNormSq_nonneg p q Ψ) ?_⟩
  · subst h0
    simp [(realSpinorNormSq_eq_zero_iff p q).mpr rfl] at h
  · exact Ne.symm ((realSpinorNormSq_eq_zero_iff p q).not.mpr h)

/-- In Euclidean signature $(p, 0)$, index raising has no effect (`realSharp p 0 = refl`). -/
@[simp]
theorem realSharp_zero_right (p : ℕ) (x : RealCl p 0) :
    realSharp p 0 x = x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v =>
    rw [← (Pi.basisFun ℝ (Fin (p + 0))).sum_repr v, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, Pi.basisFun_apply, ← realGen_def, realSharp_gen,
      TauCeti.realCliffordWeight_of_lt i.isLt, one_smul]
  | add y z hy hz => simp only [map_add, hy, hz]
  | mul y z hy hz => simp only [map_mul, hy, hz]

/-- In Euclidean spaces $Cl_{p,0}$, the universal spinor norm reduces to Hestenes' formula
$\|\Psi\|^2 = \langle\widetilde{\Psi}\Psi\rangle_0$ (`AlgebraicSpinors.tex` lines 625–626). -/
theorem realSpinorNormSq_zero_right (p : ℕ) (Ψ : RealCl p 0) :
    realSpinorNormSq p 0 Ψ =
      CliffordAlgebra.scalarTrace (TauCeti.realCliffordForm p 0)
        (CliffordAlgebra.reverse Ψ * Ψ) := by
  rw [realSpinorNormSq_def, realDagger_apply, realSharp_zero_right]

/-- `complexDagger p q` is additive, conjugate-linear, and anti-multiplicative. -/
theorem complexDagger_add (p q : ℕ) (x y : ComplexCl p q) :
    complexDagger p q (x + y) = complexDagger p q x + complexDagger p q y := by
  simp [complexDagger_def]

theorem complexDagger_zero (p q : ℕ) : complexDagger p q 0 = 0 := by
  simp [complexDagger_def]

theorem complexDagger_smul (p q : ℕ) (z : ℂ) (x : ComplexCl p q) :
    complexDagger p q (z • x) = conj z • complexDagger p q x := by
  rw [complexDagger_def, map_smul, LinearMap.map_smul, CliffordAlgebra.complexConj_smul,
    ← complexDagger_def]

theorem complexDagger_mul (p q : ℕ) (x y : ComplexCl p q) :
    complexDagger p q (x * y) = complexDagger p q y * complexDagger p q x := by
  rw [complexDagger_def, map_mul, CliffordAlgebra.reverse.map_mul, map_mul,
    ← complexDagger_def, ← complexDagger_def]

@[simp]
theorem complexDagger_one (p q : ℕ) : complexDagger p q 1 = 1 := by
  simp [complexDagger_def]

@[simp]
theorem complexDagger_gen (p q : ℕ) (i : Fin (p + q)) :
    complexDagger p q (complexGen p q i) =
      (TauCeti.realCliffordWeight p q i : ℂ) • complexGen p q i := by
  rw [complexDagger_def, complexSharp_gen, LinearMap.map_smul,
    CliffordAlgebra.complexConj_smul]
  have hrev : CliffordAlgebra.reverse (complexGen p q i) = complexGen p q i := by
    rw [complexGen_def, CliffordAlgebra.reverse_ι]
  rw [hrev, complexConj_complexGen, Complex.conj_ofReal]

/-- Universal coordinate expansion of the complex spinor norm squared (`AlgebraicSpinors.tex`
lines 413–415): $\langle\Psi^\dagger\Psi\rangle_0 = \sum_s |c_s|^2$. -/
theorem complexSpinorNormSq_eq_sum_normSq (p q : ℕ) (Ψ : ComplexCl p q) :
    complexSpinorNormSq p q Ψ =
      ((∑ s : Finset (Fin (p + q)),
          Complex.normSq ((complexBasis p q).repr Ψ s) : ℝ) : ℂ) := by
  rw [complexSpinorNormSq_def, complexDagger_def, CliffordAlgebra.complexConj_reverse,
    CliffordAlgebra.scalarTrace_reverse_mul (isOrtho_associated_baseChange_realCliffordForm p q),
    ← complexBasis_def, Finsupp.sum_fintype _ _ (by simp)]
  have hcoeff : ∀ s : Finset (Fin (p + q)),
      (complexBasis p q).repr
          (CliffordAlgebra.complexConj (TauCeti.realCliffordForm p q) (complexSharp p q Ψ)) s =
        (∏ i ∈ s, (TauCeti.realCliffordWeight p q i : ℂ)) *
          conj ((complexBasis p q).repr Ψ s) := by
    intro s
    let ev := (Finsupp.lapply s : (Finset (Fin (p + q)) →₀ ℂ) →ₗ[ℂ] ℂ).comp
      (complexBasis p q).repr.toLinearMap
    change ev (CliffordAlgebra.complexConj (TauCeti.realCliffordForm p q) (complexSharp p q Ψ)) = _
    conv_lhs => rw [← (complexBasis p q).sum_repr Ψ]
    rw [map_sum, map_sum, map_sum]
    rw [Finset.sum_eq_single s]
    · simp only [ev, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply]
      rw [map_smul, CliffordAlgebra.complexConj_smul, complexBasis_apply,
        complexSharp_complexBlade, CliffordAlgebra.complexConj_smul, complexConj_complexBlade,
        ← complexBasis_apply, map_smul, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one,
        map_prod]
      simp [Complex.conj_ofReal, mul_comm]
    · intro t _ hts
      simp only [ev, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply]
      rw [map_smul, CliffordAlgebra.complexConj_smul, complexBasis_apply,
        complexSharp_complexBlade, CliffordAlgebra.complexConj_smul, complexConj_complexBlade,
        ← complexBasis_apply, map_smul, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.smul_apply, Finsupp.single_eq_of_ne hts.symm, smul_zero, smul_zero]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hcoeff s]
  have hprod : (∏ i ∈ s, (TauCeti.realCliffordWeight p q i : ℂ)) *
      (∏ i ∈ s, ((TauCeti.realCliffordForm p q).baseChange ℂ)
        (((Pi.basisFun ℝ (Fin (p + q))).baseChange ℂ) i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [baseChange_realCliffordForm_basis_apply, ← Complex.ofReal_mul,
      TauCeti.realCliffordWeight_mul_self, Complex.ofReal_one]
  calc ((∏ i ∈ s, (TauCeti.realCliffordWeight p q i : ℂ)) *
          conj ((complexBasis p q).repr Ψ s)) *
        ((∏ i ∈ s, ((TauCeti.realCliffordForm p q).baseChange ℂ)
          (((Pi.basisFun ℝ (Fin (p + q))).baseChange ℂ) i)) *
          (complexBasis p q).repr Ψ s)
      = ((∏ i ∈ s, (TauCeti.realCliffordWeight p q i : ℂ)) *
          (∏ i ∈ s, ((TauCeti.realCliffordForm p q).baseChange ℂ)
            (((Pi.basisFun ℝ (Fin (p + q))).baseChange ℂ) i))) *
          (conj ((complexBasis p q).repr Ψ s) * (complexBasis p q).repr Ψ s) := by ring
    _ = ↑(Complex.normSq ((complexBasis p q).repr Ψ s)) := by
        rw [hprod, one_mul, mul_comm, Complex.mul_conj]

/-- Imaginary part of `complexSpinorNormSq p q Ψ` vanishes identically. -/
@[simp]
theorem im_complexSpinorNormSq (p q : ℕ) (Ψ : ComplexCl p q) :
    (complexSpinorNormSq p q Ψ).im = 0 := by
  rw [complexSpinorNormSq_eq_sum_normSq, Complex.ofReal_im]

/-- Real part of `complexSpinorNormSq p q Ψ` is nonnegative. -/
theorem re_complexSpinorNormSq_nonneg (p q : ℕ) (Ψ : ComplexCl p q) :
    0 ≤ (complexSpinorNormSq p q Ψ).re := by
  rw [complexSpinorNormSq_eq_sum_normSq, Complex.ofReal_re]
  exact Finset.sum_nonneg fun s _ ↦ Complex.normSq_nonneg _

/-- Positive-definiteness of the universal complex spinor norm. -/
@[simp]
theorem complexSpinorNormSq_eq_zero_iff (p q : ℕ) {Ψ : ComplexCl p q} :
    complexSpinorNormSq p q Ψ = 0 ↔ Ψ = 0 := by
  rw [complexSpinorNormSq_eq_sum_normSq, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ Complex.normSq_nonneg _]
  refine ⟨fun h ↦ (complexBasis p q).repr.injective ?_, fun h ↦ by subst h; simp⟩
  ext s
  rw [map_zero, Finsupp.zero_apply]
  exact Complex.normSq_eq_zero.mp (h s (Finset.mem_univ s))

/-! ### Signature-blade involution rewrites for `realDagger` and `complexDagger` -/

/-- Subset $\{0, \dots, p-1\}$ of positive-signature generator indices in $\mathrm{Fin}(p+q)$. -/
def posIndexFinset (p q : ℕ) : Finset (Fin (p + q)) :=
  Finset.univ.filter fun i ↦ (i : ℕ) < p

/-- Subset $\{p, \dots, p+q-1\}$ of negative-signature generator indices in $\mathrm{Fin}(p+q)$. -/
def negIndexFinset (p q : ℕ) : Finset (Fin (p + q)) :=
  Finset.univ.filter fun i ↦ p ≤ (i : ℕ)

@[simp]
theorem card_posIndexFinset (p q : ℕ) : (posIndexFinset p q).card = p := by
  have heq : posIndexFinset p q = Finset.univ.map (Fin.castAddEmb q) := by
    ext i
    simp only [posIndexFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castAddEmb_apply]
    refine ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, ?_⟩
    rintro ⟨j, rfl⟩
    exact j.isLt
  rw [heq, Finset.card_map, Finset.card_fin]

@[simp]
theorem card_negIndexFinset (p q : ℕ) : (negIndexFinset p q).card = q := by
  have heq : negIndexFinset p q = Finset.univ.map (Fin.natAddEmb p) := by
    ext i
    simp only [negIndexFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.natAddEmb_apply]
    refine ⟨fun hi ↦ ⟨⟨i - p, by omega⟩, by ext; simp; omega⟩, ?_⟩
    rintro ⟨j, rfl⟩
    simp
  rw [heq, Finset.card_map, Finset.card_fin]

@[simp]
theorem mem_posIndexFinset {p q : ℕ} (i : Fin (p + q)) :
    i ∈ posIndexFinset p q ↔ (i : ℕ) < p := by
  simp [posIndexFinset]

@[simp]
theorem mem_negIndexFinset {p q : ℕ} (i : Fin (p + q)) :
    i ∈ negIndexFinset p q ↔ p ≤ (i : ℕ) := by
  simp [negIndexFinset]

private lemma realBlade_pos_sq (p q : ℕ) :
    realBlade p q (posIndexFinset p q) * realBlade p q (posIndexFinset p q) =
      (-1 : ℝ) ^ (p * (p - 1) / 2) • (1 : RealCl p q) := by
  have h := CliffordAlgebra.reverse_prod_map_ι_mul_prod_map_ι
    (Q := TauCeti.realCliffordForm p q)
    ((posIndexFinset p q).sort.map (Pi.basisFun ℝ (Fin (p + q))))
  have hb : realBlade p q (posIndexFinset p q) =
      (((posIndexFinset p q).sort.map (Pi.basisFun ℝ (Fin (p + q)))).map
        (CliffordAlgebra.ι (TauCeti.realCliffordForm p q))).prod := by
    rw [realBlade_def]
    exact CliffordAlgebra.basis_eq_prod_map_sort
      (TauCeti.isOrthoᵢ_associated_realCliffordForm p q) _
  rw [← hb, reverse_realBlade, card_posIndexFinset, smul_mul_assoc] at h
  have hprod1 : (((posIndexFinset p q).sort.map (Pi.basisFun ℝ (Fin (p + q)))).map
      (TauCeti.realCliffordForm p q)).prod = 1 := by
    rw [List.map_map]
    refine List.prod_eq_one fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    have hip : (i : ℕ) < p := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hi)).2
    rw [Function.comp_apply, Pi.basisFun_apply, TauCeti.realCliffordForm_apply_single,
      TauCeti.realCliffordWeight_of_lt hip, one_pow, mul_one]
  rw [hprod1, map_one] at h
  calc realBlade p q (posIndexFinset p q) * realBlade p q (posIndexFinset p q)
      = (-1 : ℝ) ^ (p * (p - 1) / 2) • ((-1 : ℝ) ^ (p * (p - 1) / 2) •
          (realBlade p q (posIndexFinset p q) * realBlade p q (posIndexFinset p q))) := by
        rw [smul_smul, ← mul_pow, mul_neg_one, neg_neg, one_pow, one_smul]
    _ = (-1 : ℝ) ^ (p * (p - 1) / 2) • 1 := by rw [h]

private lemma realBlade_neg_sq (p q : ℕ) :
    realBlade p q (negIndexFinset p q) * realBlade p q (negIndexFinset p q) =
      (-1 : ℝ) ^ (q * (q + 1) / 2) • (1 : RealCl p q) := by
  have h := CliffordAlgebra.reverse_prod_map_ι_mul_prod_map_ι
    (Q := TauCeti.realCliffordForm p q)
    ((negIndexFinset p q).sort.map (Pi.basisFun ℝ (Fin (p + q))))
  have hb : realBlade p q (negIndexFinset p q) =
      (((negIndexFinset p q).sort.map (Pi.basisFun ℝ (Fin (p + q)))).map
        (CliffordAlgebra.ι (TauCeti.realCliffordForm p q))).prod := by
    rw [realBlade_def]
    exact CliffordAlgebra.basis_eq_prod_map_sort
      (TauCeti.isOrthoᵢ_associated_realCliffordForm p q) _
  rw [← hb, reverse_realBlade, card_negIndexFinset, smul_mul_assoc] at h
  have hprod : (((negIndexFinset p q).sort.map (Pi.basisFun ℝ (Fin (p + q)))).map
      (TauCeti.realCliffordForm p q)).prod = (-1 : ℝ) ^ q := by
    rw [List.map_map]
    have hconst : List.map (TauCeti.realCliffordForm p q ∘ Pi.basisFun ℝ (Fin (p + q)))
        (negIndexFinset p q).sort = List.replicate q (-1 : ℝ) := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp, fun x hx ↦ ?_⟩
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      have hip : p ≤ (i : ℕ) := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hi)).2
      rw [Function.comp_apply, Pi.basisFun_apply, TauCeti.realCliffordForm_apply_single,
        TauCeti.realCliffordWeight_of_le hip, one_pow, mul_one]
    rw [hconst, List.prod_replicate]
  rw [hprod, Algebra.algebraMap_eq_smul_one] at h
  have hcomb : (-1 : ℝ) ^ (q * (q - 1) / 2) * (-1 : ℝ) ^ q = (-1 : ℝ) ^ (q * (q + 1) / 2) := by
    rw [← pow_add]
    congr 1
    cases q with
    | zero => simp
    | succ m =>
      have hmul : (m + 1) * (m + 1 + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      rw [Nat.add_sub_cancel, hmul, Nat.add_mul_div_left _ _ (by norm_num)]
  calc realBlade p q (negIndexFinset p q) * realBlade p q (negIndexFinset p q)
      = (-1 : ℝ) ^ (q * (q - 1) / 2) • ((-1 : ℝ) ^ (q * (q - 1) / 2) •
          (realBlade p q (negIndexFinset p q) * realBlade p q (negIndexFinset p q))) := by
        rw [smul_smul, ← mul_pow, mul_neg_one, neg_neg, one_pow, one_smul]
    _ = (-1 : ℝ) ^ (q * (q - 1) / 2) • ((-1 : ℝ) ^ q • 1) := by rw [h]
    _ = (-1 : ℝ) ^ (q * (q + 1) / 2) • 1 := by rw [smul_smul, hcomb]

private lemma realDagger_eq_blade_sandwich {p q : ℕ} {c : ℝ} (hc2 : c * c = 1)
    {B : RealCl p q} (hBB : B * B = c • (1 : RealCl p q))
    (τ : RealCl p q →ₗ[ℝ] RealCl p q) (hτ1 : τ 1 = 1)
    (hτmul : ∀ x y : RealCl p q, τ (x * y) = τ y * τ x)
    (hgen : ∀ i : Fin (p + q), realDagger p q (realGen p q i) = c • (B * τ (realGen p q i) * B))
    (Ψ : RealCl p q) :
    realDagger p q Ψ = c • (B * τ Ψ * B) := by
  induction Ψ using CliffordAlgebra.induction with
  | algebraMap r =>
    rw [realDagger_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, hτ1, mul_smul_comm,
      mul_one, smul_mul_assoc, hBB, smul_comm c r, smul_smul, smul_smul, mul_assoc, hc2, mul_one]
  | ι v =>
    rw [← (Pi.basisFun ℝ (Fin (p + q))).sum_repr v, map_sum, map_sum, map_sum,
      Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, map_smul, Pi.basisFun_apply, ← realGen_def, hgen i, mul_smul_comm,
      smul_mul_assoc, smul_comm]
  | add x y hx hy =>
    rw [map_add, map_add, mul_add, add_mul, smul_add, hx, hy]
  | mul x y hx hy =>
    rw [realDagger_mul, hx, hy, hτmul, smul_mul_smul_comm, hc2, one_smul]
    calc (B * τ y * B) * (B * τ x * B)
        = B * τ y * (B * B) * τ x * B := by simp [mul_assoc]
      _ = c • (B * (τ y * τ x) * B) := by
          rw [hBB, mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc]
          simp [mul_assoc]

private noncomputable def realStarLinearMap (p q : ℕ) : RealCl p q →ₗ[ℝ] RealCl p q :=
  CliffordAlgebra.reverse.comp CliffordAlgebra.involute.toLinearMap

/-- When $p$ is odd, $\Psi^\dagger = (-1)^{p(p-1)/2} B_+ \widetilde{\Psi} B_+$ where
$B_+ = \mathbf{e}_{1\dots p}$ (covers $p = 1$ and $p = 3$ in the spinor tables). -/
theorem realDagger_eq_posBlade_reverse {p q : ℕ} (hp : Odd p) (Ψ : RealCl p q) :
    realDagger p q Ψ =
      (-1 : ℝ) ^ (p * (p - 1) / 2) •
        (realBlade p q (posIndexFinset p q) * CliffordAlgebra.reverse Ψ *
          realBlade p q (posIndexFinset p q)) := by
  let B := realBlade p q (posIndexFinset p q)
  let c : ℝ := (-1 : ℝ) ^ (p * (p - 1) / 2)
  have hc2 : c * c = 1 := by simp [c, ← mul_pow]
  refine realDagger_eq_blade_sandwich hc2 (realBlade_pos_sq p q) CliffordAlgebra.reverse
    (CliffordAlgebra.reverse.map_one) (fun x y ↦ CliffordAlgebra.reverse.map_mul x y)
    (fun i ↦ ?_) Ψ
  rw [realDagger_gen, realGen_def, CliffordAlgebra.reverse_ι, ← realGen_def]
  change _ = c • (B * realGen p q i * B)
  by_cases hip : (i : ℕ) < p
  · have himem : i ∈ posIndexFinset p q := by simp [posIndexFinset, hip]
    have hcomm : B * realGen p q i = (-1 : ℝ) ^ (p - 1) • (realGen p q i * B) := by
      simpa [B, realBlade_def, realGen_def] using
        CliffordAlgebra.basis_mul_ι_of_mem (TauCeti.isOrthoᵢ_associated_realCliffordForm p q)
          himem
    rcases hp with ⟨k, rfl⟩
    have hev : (-1 : ℝ) ^ (2 * k + 1 - 1) = 1 := by simp [pow_mul]
    rw [hcomm, hev, one_smul, mul_assoc, realBlade_pos_sq, mul_smul_comm, mul_one,
      smul_smul, hc2, one_smul, TauCeti.realCliffordWeight_of_lt hip, one_smul]
  · have hinot : i ∉ posIndexFinset p q := by simp [posIndexFinset, hip]
    have hcomm : B * realGen p q i = (-1 : ℝ) ^ p • (realGen p q i * B) := by
      simpa [B, realBlade_def, realGen_def] using
        CliffordAlgebra.basis_mul_ι_of_notMem (TauCeti.isOrthoᵢ_associated_realCliffordForm p q)
          hinot
    rw [hcomm, hp.neg_one_pow, neg_one_smul, neg_mul, mul_assoc, realBlade_pos_sq,
      mul_smul_comm, mul_one, smul_neg, smul_smul, hc2, one_smul,
      TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hip), neg_one_smul]

/-- When $p$ is even, $\Psi^\dagger = (-1)^{p(p-1)/2} B_+ \cliffordconjugate{\Psi} B_+$ where
$B_+ = \mathbf{e}_{1\dots p}$ (covers $p = 0$ and $p = 2$). -/
theorem realDagger_eq_posBlade_star {p q : ℕ} (hp : Even p) (Ψ : RealCl p q) :
    realDagger p q Ψ =
      (-1 : ℝ) ^ (p * (p - 1) / 2) •
        (realBlade p q (posIndexFinset p q) * star Ψ *
          realBlade p q (posIndexFinset p q)) := by
  let B := realBlade p q (posIndexFinset p q)
  let c : ℝ := (-1 : ℝ) ^ (p * (p - 1) / 2)
  have hc2 : c * c = 1 := by simp [c, ← mul_pow]
  have hstar_eq : ∀ x : RealCl p q, realStarLinearMap p q x = star x :=
    fun x ↦ (CliffordAlgebra.star_def x).symm
  have h := realDagger_eq_blade_sandwich hc2 (realBlade_pos_sq p q) (realStarLinearMap p q)
    (by rw [hstar_eq, star_one]) (fun x y ↦ by rw [hstar_eq, hstar_eq, hstar_eq, star_mul])
    (fun i ↦ ?_) Ψ
  · simpa only [hstar_eq] using h
  · rw [hstar_eq]
    change _ = c • (B * star (realGen p q i) * B)
    have hstar : star (realGen p q i) = -realGen p q i := by
      rw [realGen_def, CliffordAlgebra.star_ι]
    rw [realDagger_gen, hstar, mul_neg, neg_mul, smul_neg]
    by_cases hip : (i : ℕ) < p
    · have himem : i ∈ posIndexFinset p q := by simp [posIndexFinset, hip]
      have hodd : Odd (p - 1) := by
        rcases hp with ⟨k, rfl⟩
        exact ⟨k - 1, by omega⟩
      have hcomm : B * realGen p q i = (-1 : ℝ) ^ (p - 1) • (realGen p q i * B) := by
        simpa [B, realBlade_def, realGen_def] using
          CliffordAlgebra.basis_mul_ι_of_mem (TauCeti.isOrthoᵢ_associated_realCliffordForm p q)
            himem
      rw [hcomm, hodd.neg_one_pow, neg_one_smul, neg_mul, smul_neg, neg_neg, mul_assoc,
        realBlade_pos_sq, mul_smul_comm, mul_one, smul_smul, hc2, one_smul,
        TauCeti.realCliffordWeight_of_lt hip, one_smul]
    · have hinot : i ∉ posIndexFinset p q := by simp [posIndexFinset, hip]
      have hcomm : B * realGen p q i = (-1 : ℝ) ^ p • (realGen p q i * B) := by
        simpa [B, realBlade_def, realGen_def] using
          CliffordAlgebra.basis_mul_ι_of_notMem (TauCeti.isOrthoᵢ_associated_realCliffordForm p q)
            hinot
      rw [hcomm, hp.neg_one_pow, one_smul, mul_assoc, realBlade_pos_sq, mul_smul_comm, mul_one,
        smul_smul, hc2, one_smul, TauCeti.realCliffordWeight_of_le (Nat.le_of_not_lt hip),
        neg_one_smul]

/-- When $q$ is even, $\Psi^\dagger = (-1)^{q(q+1)/2} B_- \widetilde{\Psi} B_-$ where
$B_- = \mathbf{e}_{p+1\dots p+q}$ (covers $q = 0$ and $q = 2$). -/
theorem realDagger_eq_negBlade_reverse {p q : ℕ} (hq : Even q) (Ψ : RealCl p q) :
    realDagger p q Ψ =
      (-1 : ℝ) ^ (q * (q + 1) / 2) •
        (realBlade p q (negIndexFinset p q) * CliffordAlgebra.reverse Ψ *
          realBlade p q (negIndexFinset p q)) := by
  let B := realBlade p q (negIndexFinset p q)
  let c : ℝ := (-1 : ℝ) ^ (q * (q + 1) / 2)
  have hc2 : c * c = 1 := by simp [c, ← mul_pow]
  refine realDagger_eq_blade_sandwich hc2 (realBlade_neg_sq p q) CliffordAlgebra.reverse
    (CliffordAlgebra.reverse.map_one) (fun x y ↦ CliffordAlgebra.reverse.map_mul x y)
    (fun i ↦ ?_) Ψ
  rw [realDagger_gen, realGen_def, CliffordAlgebra.reverse_ι, ← realGen_def]
  change _ = c • (B * realGen p q i * B)
  by_cases hip : (i : ℕ) < p
  · have hinot : i ∉ negIndexFinset p q := by simp [negIndexFinset]; omega
    have hcomm : B * realGen p q i = (-1 : ℝ) ^ q • (realGen p q i * B) := by
      simpa [B, realBlade_def, realGen_def] using
        CliffordAlgebra.basis_mul_ι_of_notMem (TauCeti.isOrthoᵢ_associated_realCliffordForm p q)
          hinot
    rw [hcomm, hq.neg_one_pow, one_smul, mul_assoc, realBlade_neg_sq, mul_smul_comm, mul_one,
      smul_smul, hc2, one_smul, TauCeti.realCliffordWeight_of_lt hip, one_smul]
  · have hle : p ≤ (i : ℕ) := Nat.le_of_not_lt hip
    have himem : i ∈ negIndexFinset p q := by simp [negIndexFinset, hle]
    have hodd : Odd (q - 1) := by
      rcases hq with ⟨k, rfl⟩
      exact ⟨k - 1, by omega⟩
    have hcomm : B * realGen p q i = (-1 : ℝ) ^ (q - 1) • (realGen p q i * B) := by
      simpa [B, realBlade_def, realGen_def] using
        CliffordAlgebra.basis_mul_ι_of_mem (TauCeti.isOrthoᵢ_associated_realCliffordForm p q)
          himem
    rw [hcomm, hodd.neg_one_pow, neg_one_smul, neg_mul, mul_assoc, realBlade_neg_sq,
      mul_smul_comm, mul_one, smul_neg, smul_smul, hc2, one_smul,
      TauCeti.realCliffordWeight_of_le hle, neg_one_smul]

/-- When $q$ is odd, $\Psi^\dagger = (-1)^{q(q+1)/2} B_- \cliffordconjugate{\Psi} B_-$ where
$B_- = \mathbf{e}_{p+1\dots p+q}$ (covers $q = 1$). -/
theorem realDagger_eq_negBlade_star {p q : ℕ} (hq : Odd q) (Ψ : RealCl p q) :
    realDagger p q Ψ =
      (-1 : ℝ) ^ (q * (q + 1) / 2) •
        (realBlade p q (negIndexFinset p q) * star Ψ *
          realBlade p q (negIndexFinset p q)) := by
  let B := realBlade p q (negIndexFinset p q)
  let c : ℝ := (-1 : ℝ) ^ (q * (q + 1) / 2)
  have hc2 : c * c = 1 := by simp [c, ← mul_pow]
  have hstar_eq : ∀ x : RealCl p q, realStarLinearMap p q x = star x :=
    fun x ↦ (CliffordAlgebra.star_def x).symm
  have h := realDagger_eq_blade_sandwich hc2 (realBlade_neg_sq p q) (realStarLinearMap p q)
    (by rw [hstar_eq, star_one]) (fun x y ↦ by rw [hstar_eq, hstar_eq, hstar_eq, star_mul])
    (fun i ↦ ?_) Ψ
  · simpa only [hstar_eq] using h
  · rw [hstar_eq]
    change _ = c • (B * star (realGen p q i) * B)
    have hstar : star (realGen p q i) = -realGen p q i := by
      rw [realGen_def, CliffordAlgebra.star_ι]
    rw [realDagger_gen, hstar, mul_neg, neg_mul, smul_neg]
    by_cases hip : (i : ℕ) < p
    · have hinot : i ∉ negIndexFinset p q := by simp [negIndexFinset]; omega
      have hcomm : B * realGen p q i = (-1 : ℝ) ^ q • (realGen p q i * B) := by
        simpa [B, realBlade_def, realGen_def] using
          CliffordAlgebra.basis_mul_ι_of_notMem (TauCeti.isOrthoᵢ_associated_realCliffordForm p q)
            hinot
      rw [hcomm, hq.neg_one_pow, neg_one_smul, neg_mul, smul_neg, neg_neg, mul_assoc,
        realBlade_neg_sq, mul_smul_comm, mul_one, smul_smul, hc2, one_smul,
        TauCeti.realCliffordWeight_of_lt hip, one_smul]
    · have hle : p ≤ (i : ℕ) := Nat.le_of_not_lt hip
      have himem : i ∈ negIndexFinset p q := by simp [negIndexFinset, hle]
      have hev : (-1 : ℝ) ^ (q - 1) = 1 := by
        rcases hq with ⟨k, rfl⟩
        simp [pow_mul]
      have hcomm : B * realGen p q i = (-1 : ℝ) ^ (q - 1) • (realGen p q i * B) := by
        simpa [B, realBlade_def, realGen_def] using
          CliffordAlgebra.basis_mul_ι_of_mem (TauCeti.isOrthoᵢ_associated_realCliffordForm p q)
            himem
      rw [hcomm, hev, one_smul, mul_assoc, realBlade_neg_sq, mul_smul_comm, mul_one,
        smul_smul, hc2, one_smul, TauCeti.realCliffordWeight_of_le hle, neg_one_smul]

private noncomputable def complexDaggerAddHom (p q : ℕ) :
    ComplexCl p q →+ ComplexCl p q where
  toFun := complexDagger p q
  map_zero' := complexDagger_zero p q
  map_add' := complexDagger_add p q

private lemma complexDagger_ofBaseChangeAux (p q : ℕ) (x : RealCl p q) :
    complexDagger p q (CliffordAlgebra.ofBaseChangeAux ℂ (TauCeti.realCliffordForm p q) x) =
      CliffordAlgebra.ofBaseChangeAux ℂ (TauCeti.realCliffordForm p q) (realDagger p q x) := by
  rw [complexDagger_def, complexSharp_ofBaseChangeAux, ← CliffordAlgebra.ofBaseChangeAux_reverse,
    CliffordAlgebra.complexConj_ofBaseChangeAux, realDagger_apply]

/-- Complex counterpart of `realDagger_eq_posBlade_reverse` for odd $p$. -/
theorem complexDagger_eq_posBlade_reverse {p q : ℕ} (hp : Odd p) (Ψ : ComplexCl p q) :
    complexDagger p q Ψ =
      (-1 : ℂ) ^ (p * (p - 1) / 2) •
        (complexBlade p q (posIndexFinset p q) *
          CliffordAlgebra.complexConj (TauCeti.realCliffordForm p q)
            (CliffordAlgebra.reverse Ψ) *
          complexBlade p q (posIndexFinset p q)) := by
  change complexDaggerAddHom p q Ψ = _
  rw [← (complexBasis p q).sum_repr Ψ, map_sum, map_sum, map_sum, Finset.mul_sum,
    Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change complexDagger p q _ = _
  rw [complexBasis_apply, ← ofBaseChangeAux_realBlade, complexDagger_smul,
    complexDagger_ofBaseChangeAux, realDagger_eq_posBlade_reverse hp, LinearMap.map_smul,
    CliffordAlgebra.complexConj_smul, ← CliffordAlgebra.ofBaseChangeAux_reverse,
    CliffordAlgebra.complexConj_ofBaseChangeAux, mul_smul_comm, smul_mul_assoc, smul_comm]
  congr 1
  rw [Algebra.smul_def, map_mul, map_mul, map_mul, AlgHom.commutes, Algebra.smul_def]
  simp

/-- Complex counterpart of `realDagger_eq_posBlade_star` for even $p$. -/
theorem complexDagger_eq_posBlade_star {p q : ℕ} (hp : Even p) (Ψ : ComplexCl p q) :
    complexDagger p q Ψ =
      (-1 : ℂ) ^ (p * (p - 1) / 2) •
        (complexBlade p q (posIndexFinset p q) *
          CliffordAlgebra.complexConj (TauCeti.realCliffordForm p q) (star Ψ) *
          complexBlade p q (posIndexFinset p q)) := by
  rw [← CliffordAlgebra.conjStar_apply]
  change complexDaggerAddHom p q Ψ = _
  rw [← (complexBasis p q).sum_repr Ψ, map_sum, map_sum, Finset.mul_sum,
    Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change complexDagger p q _ = _
  rw [complexBasis_apply, ← ofBaseChangeAux_realBlade, complexDagger_smul,
    complexDagger_ofBaseChangeAux, realDagger_eq_posBlade_star hp,
    (CliffordAlgebra.conjStar (TauCeti.realCliffordForm p q)).map_smulₛₗ,
    CliffordAlgebra.conjStar_ofBaseChangeAux, mul_smul_comm, smul_mul_assoc, smul_comm]
  congr 1
  rw [Algebra.smul_def, map_mul, map_mul, map_mul, AlgHom.commutes, Algebra.smul_def]
  simp

/-- Complex counterpart of `realDagger_eq_negBlade_reverse` for even $q$. -/
theorem complexDagger_eq_negBlade_reverse {p q : ℕ} (hq : Even q) (Ψ : ComplexCl p q) :
    complexDagger p q Ψ =
      (-1 : ℂ) ^ (q * (q + 1) / 2) •
        (complexBlade p q (negIndexFinset p q) *
          CliffordAlgebra.complexConj (TauCeti.realCliffordForm p q)
            (CliffordAlgebra.reverse Ψ) *
          complexBlade p q (negIndexFinset p q)) := by
  change complexDaggerAddHom p q Ψ = _
  rw [← (complexBasis p q).sum_repr Ψ, map_sum, map_sum, map_sum, Finset.mul_sum,
    Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change complexDagger p q _ = _
  rw [complexBasis_apply, ← ofBaseChangeAux_realBlade, complexDagger_smul,
    complexDagger_ofBaseChangeAux, realDagger_eq_negBlade_reverse hq, LinearMap.map_smul,
    CliffordAlgebra.complexConj_smul, ← CliffordAlgebra.ofBaseChangeAux_reverse,
    CliffordAlgebra.complexConj_ofBaseChangeAux, mul_smul_comm, smul_mul_assoc, smul_comm]
  congr 1
  rw [Algebra.smul_def, map_mul, map_mul, map_mul, AlgHom.commutes, Algebra.smul_def]
  simp

/-- Complex counterpart of `realDagger_eq_negBlade_star` for odd $q$. -/
theorem complexDagger_eq_negBlade_star {p q : ℕ} (hq : Odd q) (Ψ : ComplexCl p q) :
    complexDagger p q Ψ =
      (-1 : ℂ) ^ (q * (q + 1) / 2) •
        (complexBlade p q (negIndexFinset p q) *
          CliffordAlgebra.complexConj (TauCeti.realCliffordForm p q) (star Ψ) *
          complexBlade p q (negIndexFinset p q)) := by
  rw [← CliffordAlgebra.conjStar_apply]
  change complexDaggerAddHom p q Ψ = _
  rw [← (complexBasis p q).sum_repr Ψ, map_sum, map_sum, Finset.mul_sum,
    Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  change complexDagger p q _ = _
  rw [complexBasis_apply, ← ofBaseChangeAux_realBlade, complexDagger_smul,
    complexDagger_ofBaseChangeAux, realDagger_eq_negBlade_star hq,
    (CliffordAlgebra.conjStar (TauCeti.realCliffordForm p q)).map_smulₛₗ,
    CliffordAlgebra.conjStar_ofBaseChangeAux, mul_smul_comm, smul_mul_assoc, smul_comm]
  congr 1
  rw [Algebra.smul_def, map_mul, map_mul, map_mul, AlgHom.commutes, Algebra.smul_def]
  simp

end Papers.arxiv_2412_14677
