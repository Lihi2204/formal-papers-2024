module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florentin Münch, Melchior Wirth, Haonan Zhang, "Intertwining Curvature Bounds for Graphs and
Quantum Markov Semigroups", arXiv:2401.05179 (v1), https://arxiv.org/abs/2401.05179v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2401_05179.QMS.AlickiFODC

/-!
# Weighted Gradient Norms in the Alicki Differential Calculus

Formalizes the Hilbert–Schmidt inner product space `HilbertSchmidt ι`, left and right matrix
multiplication operators `hsMulLeft` and `hsMulRight`, and the operator-mean formula for
$\Vert \partial A \Vert_{\Lambda, \rho}^2$ (`lem:Alicki_fodc`, second part), together with
counterexamples on $M_2(\mathbb{C})$ illustrating the sign in $\mathcal{J}$ and the argument
order of $\Lambda$.

## Main declarations

- `QuantumMarkovSemigroup.HilbertSchmidt`, `QuantumMarkovSemigroup.hsMulLeft`,
  `QuantumMarkovSemigroup.hsMulRight`: Hilbert–Schmidt space on $M_n(\mathbb{C})$ and left/right
  multiplication operators $L(\rho)$ and $R(\rho)$.
- `QuantumMarkovSemigroup.alicki_weightedNormSq_eq_symm_arg`,
  `QuantumMarkovSemigroup.alicki_weightedNormSq_eq_symm_arg_of_fodc`: unconditional formula
  $\Vert \partial A \Vert_{\Lambda, \rho}^2 = \sum_{j=1}^d \tau([v_j, A]^\ast
  \Lambda(e^{-\omega_j/2} R(\rho), e^{\omega_j/2} L(\rho))[v_j, A])$ for `alickiSubFODC` and any
  `FirstOrderDiffCalc hσ (alickiGenerator v ω)`.
- `QuantumMarkovSemigroup.alicki_weightedNormSq_eq`,
  `QuantumMarkovSemigroup.alicki_weightedNormSq_eq_of_fodc`,
  `QuantumMarkovSemigroup.alicki_weightedNormSq_eq_of_alicki`: equality with
  $\sum_{j=1}^d \tau([v_j, A]^\ast \Lambda(e^{\omega_j/2} L(\rho),
  e^{-\omega_j/2} R(\rho))[v_j, A])$ when $\Lambda$ is symmetric or $A$ is self-adjoint,
  including directly from Alicki's conditions `(a)–(d)`.
- `QuantumMarkovSemigroup.alicki_J_sign_counterexample`,
  `QuantumMarkovSemigroup.alicki_weightedNormSq_nonsymmetric_counterexample`,
  `QuantumMarkovSemigroup.alicki_weightedNormSq_nonvacuous`: concrete $M_2(\mathbb{C})$ witnesses
  illustrating the sign in $\mathcal{J}$, the argument order of $\Lambda$, and non-vacuity of
  Alicki's conditions `(a)–(d)` with non-tracial $\sigma$ and $\omega \ne 0$.

## Source correspondence

Formalizes `Draft_2024_01_09_f.tex`, Section 3 (lines 1020–1044):
second part of `lem:Alicki_fodc`.

## Formalization notes

* `Draft_2024_01_09_f.tex`, Lemma `lem:Alicki_fodc` (line 1023, arXiv:2401.05179v1): the text
  writes $(\mathcal{J}\xi)_j = \sigma^{1/2}\xi_{j^*}^*\sigma^{-1/2}$ without the minus sign
  required for $\partial(\sigma^{1/2}A^*\sigma^{-1/2}) = \mathcal{J}\partial A$;
  `alicki_J_sign_counterexample` gives an explicit $M_2(\mathbb{C})$ witness for the unsigned
  expression, while `alickiJ` carries the minus sign.
* `Draft_2024_01_09_f.tex`, Lemma `lem:Alicki_fodc` (line 1027 vs. line 1041,
  arXiv:2401.05179v1): the proof calculation produces
  $\Lambda(e^{-\omega_j/2}R(\rho), e^{\omega_j/2}L(\rho))$, while the displayed formula writes
  $\Lambda(e^{\omega_j/2}L(\rho), e^{-\omega_j/2}R(\rho))$; both agree when $\Lambda$ is
  symmetric or $A$ is self-adjoint (`alicki_weightedNormSq_eq`,
  `alicki_weightedNormSq_eq_of_fodc`, `alicki_weightedNormSq_eq_of_alicki`), and differ otherwise
  (`alicki_weightedNormSq_nonsymmetric_counterexample`).
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Matrix InnerProductSpace

namespace Papers.arxiv_2401_05179

namespace QuantumMarkovSemigroup

section HilbertSchmidtSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Wrapper over `Matrix ι ι ℂ` equipped with the normalized Hilbert–Schmidt inner product
`⟪X, Y⟫_ℂ = normTrace (X.toMatᴴ * Y.toMat)`. -/
@[ext] structure HilbertSchmidt (ι : Type*) where
  /-- The underlying complex matrix. -/
  toMat : Matrix ι ι ℂ

noncomputable instance instAddCommGroupHilbertSchmidt : AddCommGroup (HilbertSchmidt ι) where
  zero := ⟨0⟩
  add x y := ⟨x.toMat + y.toMat⟩
  neg x := ⟨-x.toMat⟩
  sub x y := ⟨x.toMat - y.toMat⟩
  nsmul n x := ⟨n • x.toMat⟩
  zsmul n x := ⟨n • x.toMat⟩
  add_assoc x y z := by
    cases x; cases y; cases z; exact congrArg HilbertSchmidt.mk (add_assoc _ _ _)
  zero_add x := by cases x; exact congrArg HilbertSchmidt.mk (zero_add _)
  add_zero x := by cases x; exact congrArg HilbertSchmidt.mk (add_zero _)
  nsmul_zero x := by cases x; exact congrArg HilbertSchmidt.mk (zero_nsmul _)
  nsmul_succ n x := by cases x; exact congrArg HilbertSchmidt.mk (succ_nsmul _ _)
  zsmul_zero' x := by cases x; exact congrArg HilbertSchmidt.mk (zero_zsmul _)
  zsmul_succ' n x := by
    cases x; refine congrArg HilbertSchmidt.mk ?_
    change ((n + 1 : ℕ) : ℤ) • _ = (n : ℤ) • _ + _
    push_cast; rw [add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    cases x; refine congrArg HilbertSchmidt.mk ?_
    change Int.negSucc n • _ = -(((n + 1 : ℕ) : ℤ) • _)
    rw [negSucc_zsmul, natCast_zsmul]
  add_comm x y := by cases x; cases y; exact congrArg HilbertSchmidt.mk (add_comm _ _)
  sub_eq_add_neg x y := by
    cases x; cases y; exact congrArg HilbertSchmidt.mk (sub_eq_add_neg _ _)
  neg_add_cancel x := by cases x; exact congrArg HilbertSchmidt.mk (neg_add_cancel _)

noncomputable instance instModuleHilbertSchmidt : Module ℂ (HilbertSchmidt ι) where
  smul c x := ⟨c • x.toMat⟩
  one_smul x := by cases x; exact congrArg HilbertSchmidt.mk (one_smul _ _)
  mul_smul a b x := by cases x; exact congrArg HilbertSchmidt.mk (mul_smul _ _ _)
  smul_zero a := congrArg HilbertSchmidt.mk (smul_zero _)
  smul_add a x y := by cases x; cases y; exact congrArg HilbertSchmidt.mk (smul_add _ _ _)
  add_smul a b x := by cases x; exact congrArg HilbertSchmidt.mk (add_smul _ _ _)
  zero_smul x := by cases x; exact congrArg HilbertSchmidt.mk (zero_smul ℂ _)

/-- Canonical `ℂ`-linear equivalence `HilbertSchmidt ι ≃ₗ[ℂ] Matrix ι ι ℂ`. -/
def hilbertSchmidtEquiv (ι : Type*) : HilbertSchmidt ι ≃ₗ[ℂ] Matrix ι ι ℂ where
  toFun := HilbertSchmidt.toMat
  invFun := HilbertSchmidt.mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

omit [Fintype ι] [DecidableEq ι] in
noncomputable instance instFiniteDimensionalHilbertSchmidt [Finite ι] :
    FiniteDimensional ℂ (HilbertSchmidt ι) :=
  (hilbertSchmidtEquiv ι).symm.finiteDimensional

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma hilbertSchmidt_zero_toMat : (0 : HilbertSchmidt ι).toMat = 0 := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma hilbertSchmidt_add_toMat (X Y : HilbertSchmidt ι) :
    (X + Y).toMat = X.toMat + Y.toMat := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma hilbertSchmidt_smul_toMat (c : ℂ) (X : HilbertSchmidt ι) :
    (c • X).toMat = c • X.toMat := rfl

/-- Inner product space core on `HilbertSchmidt ι` given by the normalized Hilbert–Schmidt
inner product `normTrace (X.toMatᴴ * Y.toMat)`. -/
@[instance_reducible]
noncomputable def hilbertSchmidtCore [Nonempty ι] :
    InnerProductSpace.Core ℂ (HilbertSchmidt ι) where
  inner X Y := normTrace (X.toMatᴴ * Y.toMat)
  conj_inner_symm X Y := by
    change star (normTrace (Y.toMatᴴ * X.toMat)) = normTrace (X.toMatᴴ * Y.toMat)
    rw [← normTrace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  re_inner_nonneg X :=
    (Complex.nonneg_iff.mp
      (normTrace_posSemidef_nonneg (Matrix.posSemidef_conjTranspose_mul_self X.toMat))).1
  definite X h := HilbertSchmidt.ext (normTrace_conjTranspose_mul_self_eq_zero_iff.mp h)
  add_left X₁ X₂ Y := by
    change normTrace ((X₁.toMat + X₂.toMat)ᴴ * Y.toMat) = _
    simp [Matrix.conjTranspose_add, add_mul, normTrace_add]
  smul_left X Y c := by
    change normTrace ((c • X.toMat)ᴴ * Y.toMat) = _
    simp [Matrix.conjTranspose_smul, normTrace_smul]

noncomputable instance [Nonempty ι] : NormedAddCommGroup (HilbertSchmidt ι) :=
  (hilbertSchmidtCore (ι := ι)).toNormedAddCommGroup

noncomputable instance [Nonempty ι] : InnerProductSpace ℂ (HilbertSchmidt ι) :=
  InnerProductSpace.ofCore (hilbertSchmidtCore (ι := ι)).toCore

@[simp] lemma hilbertSchmidt_inner_eq [Nonempty ι] (X Y : HilbertSchmidt ι) :
    ⟪X, Y⟫_ℂ = normTrace (X.toMatᴴ * Y.toMat) := rfl

/-- Left multiplication operator $L(\rho)(X) = \rho X$ on `HilbertSchmidt ι`. -/
def hsMulLeft (ρ : Matrix ι ι ℂ) : HilbertSchmidt ι →ₗ[ℂ] HilbertSchmidt ι where
  toFun X := ⟨ρ * X.toMat⟩
  map_add' _ _ := HilbertSchmidt.ext (mul_add _ _ _)
  map_smul' _ _ := HilbertSchmidt.ext (Matrix.mul_smul _ _ _)

/-- Right multiplication operator $R(\rho)(X) = X \rho$ on `HilbertSchmidt ι`. -/
def hsMulRight (ρ : Matrix ι ι ℂ) : HilbertSchmidt ι →ₗ[ℂ] HilbertSchmidt ι where
  toFun X := ⟨X.toMat * ρ⟩
  map_add' _ _ := HilbertSchmidt.ext (add_mul _ _ _)
  map_smul' _ _ := HilbertSchmidt.ext (Matrix.smul_mul _ _ _)

lemma hsMulLeft_isPositive [Nonempty ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) :
    (hsMulLeft ρ).IsPositive := by
  refine ⟨fun X Y ↦ ?_, fun X ↦ ?_⟩
  · change normTrace ((ρ * X.toMat)ᴴ * Y.toMat) = normTrace (X.toMatᴴ * (ρ * Y.toMat))
    rw [Matrix.conjTranspose_mul, hρ.isHermitian.eq, Matrix.mul_assoc]
  · let A := matrixCpow ρ (1 / 2)
    have hA : Aᴴ * A = ρ := by
      rw [(matrixCpow_half_posDef hρ).isHermitian.eq]
      exact matrixCpow_half_sq hρ
    have hnn : 0 ≤ normTrace ((A * X.toMat)ᴴ * (A * X.toMat)) :=
      normTrace_posSemidef_nonneg (Matrix.posSemidef_conjTranspose_mul_self _)
    have heq : ⟪hsMulLeft ρ X, X⟫_ℂ = normTrace ((A * X.toMat)ᴴ * (A * X.toMat)) := by
      change normTrace ((ρ * X.toMat)ᴴ * X.toMat) = _
      rw [← hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc]
      congr 1; rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [heq]
    exact (Complex.nonneg_iff.mp hnn).1

lemma hsMulRight_isPositive [Nonempty ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) :
    (hsMulRight ρ).IsPositive := by
  refine ⟨fun X Y ↦ ?_, fun X ↦ ?_⟩
  · change normTrace ((X.toMat * ρ)ᴴ * Y.toMat) = normTrace (X.toMatᴴ * (Y.toMat * ρ))
    rw [Matrix.conjTranspose_mul, hρ.isHermitian.eq, Matrix.mul_assoc, normTrace_mul_comm ρ,
      ← Matrix.mul_assoc]
  · have hnn : 0 ≤ normTrace (ρ * (X.toMatᴴ * X.toMat)) :=
      normTrace_posSemidef_mul_posSemidef_nonneg hρ.posSemidef
        (Matrix.posSemidef_conjTranspose_mul_self _)
    have heq : ⟪hsMulRight ρ X, X⟫_ℂ = normTrace (ρ * (X.toMatᴴ * X.toMat)) := by
      change normTrace ((X.toMat * ρ)ᴴ * X.toMat) = _
      rw [Matrix.conjTranspose_mul, hρ.isHermitian.eq, Matrix.mul_assoc]
    rw [heq]
    exact (Complex.nonneg_iff.mp hnn).1

lemma hsMulLeft_pos_of_ne_zero [Nonempty ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef)
    {X : HilbertSchmidt ι} (hX : X ≠ 0) :
    0 < RCLike.re ⟪X, hsMulLeft ρ X⟫_ℂ := by
  have hnn : 0 ≤ RCLike.re ⟪X, hsMulLeft ρ X⟫_ℂ :=
    (hsMulLeft_isPositive hρ).re_inner_nonneg_right X
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ hX ?_)
  let A := matrixCpow ρ (1 / 2)
  have hA : Aᴴ * A = ρ := by
    rw [(matrixCpow_half_posDef hρ).isHermitian.eq]
    exact matrixCpow_half_sq hρ
  have heq : ⟪X, hsMulLeft ρ X⟫_ℂ = normTrace ((A * X.toMat)ᴴ * (A * X.toMat)) := by
    change normTrace (X.toMatᴴ * (ρ * X.toMat)) = _
    rw [← hA, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  have him : (⟪X, hsMulLeft ρ X⟫_ℂ).im = 0 := by
    have hnnC : 0 ≤ ⟪X, hsMulLeft ρ X⟫_ℂ := by
      rw [heq]
      exact normTrace_posSemidef_nonneg (Matrix.posSemidef_conjTranspose_mul_self _)
    exact (Complex.nonneg_iff.mp hnnC).2.symm
  have hzero : normTrace ((A * X.toMat)ᴴ * (A * X.toMat)) = 0 := by
    rw [← heq]
    exact Complex.ext h0 him
  have hAX : A * X.toMat = 0 := normTrace_conjTranspose_mul_self_eq_zero_iff.mp hzero
  have hAinv : matrixCpow ρ (-1 / 2) * A = 1 := by
    rw [← matrixCpow_add hρ]; norm_num; exact matrixCpow_zero hρ
  have hXm : X.toMat = 0 := by
    calc X.toMat = 1 * X.toMat := (Matrix.one_mul _).symm
      _ = (matrixCpow ρ (-1 / 2) * A) * X.toMat := by rw [hAinv]
      _ = matrixCpow ρ (-1 / 2) * (A * X.toMat) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hAX, Matrix.mul_zero]
  exact HilbertSchmidt.ext hXm

lemma hsMulRight_pos_of_ne_zero [Nonempty ι] {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef)
    {X : HilbertSchmidt ι} (hX : X ≠ 0) :
    0 < RCLike.re ⟪X, hsMulRight ρ X⟫_ℂ := by
  have hnn : 0 ≤ RCLike.re ⟪X, hsMulRight ρ X⟫_ℂ :=
    (hsMulRight_isPositive hρ).re_inner_nonneg_right X
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ hX ?_)
  let A := matrixCpow ρ (1 / 2)
  have hA : Aᴴ * A = ρ := by
    rw [(matrixCpow_half_posDef hρ).isHermitian.eq]
    exact matrixCpow_half_sq hρ
  have heq : ⟪X, hsMulRight ρ X⟫_ℂ = normTrace ((A * X.toMatᴴ)ᴴ * (A * X.toMatᴴ)) := by
    change normTrace (X.toMatᴴ * (X.toMat * ρ)) = _
    calc normTrace (X.toMatᴴ * (X.toMat * ρ))
        = normTrace ((X.toMatᴴ * (X.toMat * Aᴴ)) * A) := by
          rw [← hA]; simp only [Matrix.mul_assoc]
      _ = normTrace (A * (X.toMatᴴ * (X.toMat * Aᴴ))) := normTrace_mul_comm _ A
      _ = normTrace ((X.toMat * Aᴴ) * (A * X.toMatᴴ)) := by
          rw [← Matrix.mul_assoc, normTrace_mul_comm (A * X.toMatᴴ)]
      _ = normTrace ((A * X.toMatᴴ)ᴴ * (A * X.toMatᴴ)) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have him : (⟪X, hsMulRight ρ X⟫_ℂ).im = 0 := by
    have hnnC : 0 ≤ ⟪X, hsMulRight ρ X⟫_ℂ := by
      rw [heq]
      exact normTrace_posSemidef_nonneg (Matrix.posSemidef_conjTranspose_mul_self _)
    exact (Complex.nonneg_iff.mp hnnC).2.symm
  have hzero : normTrace ((A * X.toMatᴴ)ᴴ * (A * X.toMatᴴ)) = 0 := by
    rw [← heq]
    exact Complex.ext h0 him
  have hAX : A * X.toMatᴴ = 0 := normTrace_conjTranspose_mul_self_eq_zero_iff.mp hzero
  have hAinv : matrixCpow ρ (-1 / 2) * A = 1 := by
    rw [← matrixCpow_add hρ]; norm_num; exact matrixCpow_zero hρ
  have hXmH : X.toMatᴴ = 0 := by
    calc X.toMatᴴ = 1 * X.toMatᴴ := (Matrix.one_mul _).symm
      _ = (matrixCpow ρ (-1 / 2) * A) * X.toMatᴴ := by rw [hAinv]
      _ = matrixCpow ρ (-1 / 2) * (A * X.toMatᴴ) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hAX, Matrix.mul_zero]
  have hXm : X.toMat = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose X.toMat, hXmH, Matrix.conjTranspose_zero]
  exact HilbertSchmidt.ext hXm

end HilbertSchmidtSpace

section EigenbasisAndWeightedNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def eigUnitMat {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (p q : ι) :
    Matrix ι ι ℂ :=
  Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hρ.isHermitian.eigenvectorUnitary (Matrix.single p q 1)

private lemma mul_eigUnitMat_left {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (p q : ι) :
    ρ * eigUnitMat hρ p q = ((hρ.isHermitian.eigenvalues p : ℝ) : ℂ) • eigUnitMat hρ p q := by
  let u := hρ.isHermitian.eigenvectorUnitary
  let lam := hρ.isHermitian.eigenvalues
  have hspec : ρ = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u
      (Matrix.diagonal (RCLike.ofReal ∘ lam)) := hρ.isHermitian.spectral_theorem
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ lam : ι → ℂ) * Matrix.single p q (1 : ℂ) =
      ((lam p : ℝ) : ℂ) • Matrix.single p q (1 : ℂ) := by
    ext i j; simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply,
      Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hip : i = p
    · subst hip; by_cases hjq : j = q
      · subst hjq; simp
      · simp [Ne.symm hjq]
    · have h0 : (∑ x : ι, (if i = x then (lam i : ℂ) else 0) *
          if p = x ∧ q = j then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          by_cases hpx : p = x
          · subst hpx; simp [hip]
          · simp [hpx]
      simp only [Ne.symm hip, false_and, ↓reduceIte, mul_zero]
      exact h0
  calc ρ * eigUnitMat hρ p q
      = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u
          (Matrix.diagonal (RCLike.ofReal ∘ lam) * Matrix.single p q (1 : ℂ)) := by
        conv_lhs => arg 1; rw [hspec]
        exact (map_mul (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u) _ _).symm
    _ = ((lam p : ℝ) : ℂ) • eigUnitMat hρ p q := by rw [hdiag, map_smul]; rfl

private lemma mul_eigUnitMat_right {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (p q : ι) :
    eigUnitMat hρ p q * ρ = ((hρ.isHermitian.eigenvalues q : ℝ) : ℂ) • eigUnitMat hρ p q := by
  let u := hρ.isHermitian.eigenvectorUnitary
  let lam := hρ.isHermitian.eigenvalues
  have hspec : ρ = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u
      (Matrix.diagonal (RCLike.ofReal ∘ lam)) := hρ.isHermitian.spectral_theorem
  have hdiag : Matrix.single p q (1 : ℂ) * Matrix.diagonal (RCLike.ofReal ∘ lam : ι → ℂ) =
      ((lam q : ℝ) : ℂ) • Matrix.single p q (1 : ℂ) := by
    ext i j; simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply,
      Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hjq : j = q
    · subst hjq; by_cases hip : i = p
      · subst hip; simp
      · simp [Ne.symm hip]
    · have h0 : (∑ x : ι, (if p = i ∧ q = x then (1 : ℂ) else 0) *
          if x = j then (lam x : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          by_cases hqx : q = x
          · subst hqx; simp [Ne.symm hjq]
          · simp [hqx]
      simp only [Ne.symm hjq, and_false, ↓reduceIte, mul_zero]
      exact h0
  calc eigUnitMat hρ p q * ρ
      = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u
          (Matrix.single p q (1 : ℂ) * Matrix.diagonal (RCLike.ofReal ∘ lam)) := by
        conv_lhs => arg 2; rw [hspec]
        exact (map_mul (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u) _ _).symm
    _ = ((lam q : ℝ) : ℂ) • eigUnitMat hρ p q := by rw [hdiag, map_smul]; rfl

private lemma eigUnitMat_mul_inv {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (p q : ι) :
    eigUnitMat hρ p q * ρ⁻¹ = ((hρ.isHermitian.eigenvalues q : ℝ) : ℂ)⁻¹ • eigUnitMat hρ p q := by
  have hdet : IsUnit ρ.det := (Matrix.isUnit_iff_isUnit_det ρ).mp hρ.isUnit
  have hne : ((hρ.isHermitian.eigenvalues q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hρ.eigenvalues_pos q).ne'
  have h1 := congrArg (fun M ↦ M * ρ⁻¹) (mul_eigUnitMat_right hρ p q)
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv ρ hdet, Matrix.mul_one,
    Matrix.smul_mul] at h1
  have h2 := congrArg (fun M ↦ ((hρ.isHermitian.eigenvalues q : ℝ) : ℂ)⁻¹ • M) h1.symm
  rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at h2
  exact h2

private lemma conjTranspose_eigUnitMat {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (p q : ι) :
    (eigUnitMat hρ p q)ᴴ = eigUnitMat hρ q p := by
  let u := hρ.isHermitian.eigenvectorUnitary
  change star (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u (Matrix.single p q 1)) =
    Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u (Matrix.single q p 1)
  rw [← map_star]
  congr 1
  ext i j; simp [Matrix.single_apply, and_comm]

private lemma normTrace_eigUnitMat_mul {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef)
    (p q r s : ι) :
    normTrace ((eigUnitMat hρ p q)ᴴ * eigUnitMat hρ r s) =
      if p = r ∧ q = s then (Fintype.card ι : ℂ)⁻¹ else 0 := by
  let u := hρ.isHermitian.eigenvectorUnitary
  rw [conjTranspose_eigUnitMat]
  change normTrace (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u (Matrix.single q p 1) *
    Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u (Matrix.single r s 1)) = _
  rw [← map_mul, Unitary.conjStarAlgAut_apply,
    normTrace_mul_comm ((u : Matrix ι ι ℂ) * (Matrix.single q p 1 * Matrix.single r s 1))
      (star (u : Matrix ι ι ℂ)),
    ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul, normTrace_def, Matrix.trace]
  have hsingle : Matrix.single q p (1 : ℂ) * Matrix.single r s 1 =
      if p = r then Matrix.single q s 1 else 0 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.single_apply]
    by_cases hpr : p = r
    · subst hpr
      rw [Finset.sum_eq_single p (fun x _ hx ↦ by simp [Ne.symm hx])
        (fun hp ↦ absurd (Finset.mem_univ p) hp)]
      by_cases hqi : q = i <;> by_cases hsj : s = j <;> simp [hqi, hsj]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpr)]; simp only [Matrix.zero_apply]
      exact Finset.sum_eq_zero fun x _ ↦ by
        by_cases hpx : p = x
        · by_cases hxr : x = r
          · exact absurd (hpx.trans hxr) hpr
          · simp [Ne.symm hxr]
        · simp [hpx]
  rw [hsingle]
  by_cases hpr : p = r
  · subst hpr
    by_cases hqs : q = s
    · subst hqs
      simp
    · simp [hqs]
  · simp [hpr]

private noncomputable def eigHS {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (p q : ι) :
    HilbertSchmidt ι :=
  ⟨eigUnitMat hρ p q⟩

private lemma operatorMean_hsMul_eigHS [Nonempty ι] {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q : ι) :
    LinearMap.operatorMean Λ ((a : ℂ) • hsMulLeft ρ) ((b : ℂ) • hsMulRight ρ) (eigHS hρ p q) =
      ((Λ (a * hρ.isHermitian.eigenvalues p) (b * hρ.isHermitian.eigenvalues q) : ℝ) : ℂ) •
        eigHS hρ p q := by
  let L : HilbertSchmidt ι →ₗ[ℂ] HilbertSchmidt ι := (a : ℂ) • hsMulLeft ρ
  let R : HilbertSchmidt ι →ₗ[ℂ] HilbertSchmidt ι := (b : ℂ) • hsMulRight ρ
  have hL_pos : L.IsPositive := by
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [L, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, (hsMulLeft_isPositive hρ).isSymmetric x y]
    · simp only [L, LinearMap.smul_apply, inner_smul_left, Complex.conj_ofReal,
        RCLike.re_to_complex, Complex.re_ofReal_mul]
      exact mul_nonneg ha.le ((hsMulLeft_isPositive hρ).re_inner_nonneg_left x)
  have hR_pos : R.IsPositive := by
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [R, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, (hsMulRight_isPositive hρ).isSymmetric x y]
    · simp only [R, LinearMap.smul_apply, inner_smul_left, Complex.conj_ofReal,
        RCLike.re_to_complex, Complex.re_ofReal_mul]
      exact mul_nonneg hb.le ((hsMulRight_isPositive hρ).re_inner_nonneg_left x)
  let lam := hρ.isHermitian.eigenvalues
  have hLeig : L (eigHS hρ p q) = ((a * lam p : ℝ) : ℂ) • eigHS hρ p q := by
    apply HilbertSchmidt.ext
    change (a : ℂ) • (ρ * eigUnitMat hρ p q) = ((a * lam p : ℝ) : ℂ) • eigUnitMat hρ p q
    rw [mul_eigUnitMat_left, smul_smul, Complex.ofReal_mul]
  have hReig : R (eigHS hρ p q) = ((b * lam q : ℝ) : ℂ) • eigHS hρ p q := by
    apply HilbertSchmidt.ext
    change (b : ℂ) • (eigUnitMat hρ p q * ρ) = ((b * lam q : ℝ) : ℂ) • eigUnitMat hρ p q
    rw [mul_eigUnitMat_right, smul_smul, Complex.ofReal_mul]
  let hL_half := hL_pos.isSymmetric.cfc Real.sqrt
  let hL_half_inv := hL_pos.isSymmetric.cfc (fun t ↦ (Real.sqrt t)⁻¹)
  let M := hL_half_inv.comp (R.comp hL_half_inv)
  have hM_pos : M.IsPositive :=
    LinearMap.isPositive_cfc_conj hL_pos hR_pos (fun t ↦ (Real.sqrt t)⁻¹)
  have hhalf_eig : hL_half (eigHS hρ p q) = ((Real.sqrt (a * lam p) : ℝ) : ℂ) • eigHS hρ p q :=
    hL_pos.isSymmetric.cfc_apply_of_apply_eq_smul Real.sqrt hLeig
  have hinv_eig : hL_half_inv (eigHS hρ p q) =
      (((Real.sqrt (a * lam p))⁻¹ : ℝ) : ℂ) • eigHS hρ p q :=
    hL_pos.isSymmetric.cfc_apply_of_apply_eq_smul (fun t ↦ (Real.sqrt t)⁻¹) hLeig
  have hMeig : M (eigHS hρ p q) = (((b * lam q) / (a * lam p) : ℝ) : ℂ) • eigHS hρ p q := by
    simp only [M, LinearMap.comp_apply, hinv_eig, map_smul, hReig, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hap_pos : 0 < a * lam p := mul_pos ha (hρ.eigenvalues_pos p)
    have hsq : Real.sqrt (a * lam p) * Real.sqrt (a * lam p) = a * lam p :=
      Real.mul_self_sqrt hap_pos.le
    rw [div_eq_mul_inv]
    calc (Real.sqrt (a * lam p))⁻¹ * (b * lam q) * (Real.sqrt (a * lam p))⁻¹
        = (b * lam q) * ((Real.sqrt (a * lam p))⁻¹ * (Real.sqrt (a * lam p))⁻¹) := by ring
      _ = (b * lam q) * (Real.sqrt (a * lam p) * Real.sqrt (a * lam p))⁻¹ := by rw [mul_inv]
      _ = (b * lam q) * (a * lam p)⁻¹ := by rw [hsq]
  rw [LinearMap.operatorMean_def Λ hL_pos hR_pos]
  simp only [LinearMap.comp_apply]
  change hL_half (hM_pos.isSymmetric.cfc (fun t ↦ Λ 1 t) (hL_half (eigHS hρ p q))) = _
  rw [hhalf_eig, LinearMap.map_smul (hM_pos.isSymmetric.cfc (fun t ↦ Λ 1 t)),
    hM_pos.isSymmetric.cfc_apply_of_apply_eq_smul (fun t ↦ Λ 1 t) hMeig]
  simp only [map_smul, hhalf_eig, smul_smul]
  congr 1
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul]
  congr 1
  have hap_pos : 0 < a * lam p := mul_pos ha (hρ.eigenvalues_pos p)
  have hbq_pos : 0 < b * lam q := mul_pos hb (hρ.eigenvalues_pos q)
  calc Real.sqrt (a * lam p) * Λ 1 ((b * lam q) / (a * lam p)) * Real.sqrt (a * lam p)
      = (Real.sqrt (a * lam p) * Real.sqrt (a * lam p)) *
          Λ 1 ((b * lam q) / (a * lam p)) := by ring
    _ = (a * lam p) * Λ 1 ((b * lam q) / (a * lam p)) := by rw [Real.mul_self_sqrt hap_pos.le]
    _ = Λ (a * lam p) (b * lam q) := (hΛ.mul_representingFun hap_pos hbq_pos.le).symm

private lemma inner_operatorMean_hsMul_eq [Nonempty ι] {Λ : ℝ → ℝ → ℝ}
    (hΛ : Matrix.IsOperatorMean Λ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (X : Matrix ι ι ℂ) :
    (⟪(⟨X⟩ : HilbertSchmidt ι),
      LinearMap.operatorMean Λ ((a : ℂ) • hsMulLeft ρ) ((b : ℂ) • hsMulRight ρ) ⟨X⟩⟫_ℂ).re =
    ∑ p : ι, ∑ q : ι, (Fintype.card ι : ℝ)⁻¹ *
      Complex.normSq (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ)
        (star hρ.isHermitian.eigenvectorUnitary) X p q) *
      Λ (a * hρ.isHermitian.eigenvalues p) (b * hρ.isHermitian.eigenvalues q) := by
  let u := hρ.isHermitian.eigenvectorUnitary
  let lam := hρ.isHermitian.eigenvalues
  let c : ι → ι → ℂ := fun p q ↦ Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u) X p q
  have hsum_toMat : ∀ (s : Finset ι) (f : ι → HilbertSchmidt ι),
      (∑ i ∈ s, f i).toMat = ∑ i ∈ s, (f i).toMat := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih => simp [Finset.sum_insert hx, hilbertSchmidt_add_toMat, ih]
  have hX : (⟨X⟩ : HilbertSchmidt ι) = ∑ p : ι, ∑ q : ι, c p q • eigHS hρ p q := by
    apply HilbertSchmidt.ext
    have hA : X = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u
        (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u) X) := by
      rw [← Unitary.conjStarAlgAut_mul_apply]; simp
    conv_lhs => rw [hA, matrix_eq_sum_single (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u) X)]
    simp only [map_sum, map_smul]
    rw [hsum_toMat]
    simp only [hsum_toMat, hilbertSchmidt_smul_toMat]
    rfl
  let T := LinearMap.operatorMean Λ ((a : ℂ) • hsMulLeft ρ) ((b : ℂ) • hsMulRight ρ)
  have hTX : T ⟨X⟩ = ∑ p : ι, ∑ q : ι,
      (c p q * ((Λ (a * lam p) (b * lam q) : ℝ) : ℂ)) • eigHS hρ p q := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, operatorMean_hsMul_eigHS hΛ hρ ha hb p q, smul_smul]
  have hinn : ⟪(⟨X⟩ : HilbertSchmidt ι), T ⟨X⟩⟫_ℂ =
      ∑ p : ι, ∑ q : ι, ((Fintype.card ι : ℂ)⁻¹ *
        ((Complex.normSq (c p q) : ℝ) : ℂ) * ((Λ (a * lam p) (b * lam q) : ℝ) : ℂ)) := by
    rw [hTX]
    conv_lhs => rw [hX]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      hilbertSchmidt_inner_eq, eigHS, normTrace_eigUnitMat_mul hρ]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_eq_single p (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ by simp [hr])
      (fun hp ↦ absurd (Finset.mem_univ p) hp)]
    rw [Finset.sum_eq_single q (fun s _ hs ↦ by simp [hs])
      (fun hq ↦ absurd (Finset.mem_univ q) hq)]
    simp only [and_self, ↓reduceIte]
    calc c p q * ((Λ (a * lam p) (b * lam q) : ℝ) : ℂ) *
          (starRingEnd ℂ (c p q) * (Fintype.card ι : ℂ)⁻¹)
        = (Fintype.card ι : ℂ)⁻¹ * (c p q * starRingEnd ℂ (c p q)) *
            ((Λ (a * lam p) (b * lam q) : ℝ) : ℂ) := by ring
      _ = _ := by rw [Complex.mul_conj]
  rw [hinn]
  simp only [Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  rfl

private noncomputable def alickiAmbOp {d : ℕ} (ω : Fin d → ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) :
    GNSBimodule (AlickiTuple d ι) hρ →ₗ[ℂ] GNSBimodule (AlickiTuple d ι) hρ where
  toFun ξ := toGNSBimodule (AlickiTuple d ι) hρ
    ⟨fun j ↦ ((Real.exp (ω j) : ℝ) : ℂ) • (ρ * ξ.toVal.val j * ρ⁻¹)⟩
  map_add' x y := by
    apply GNSBimodule.ext; apply AlickiTuple.ext; funext j
    change ((Real.exp (ω j) : ℝ) : ℂ) • (ρ * (x.toVal.val j + y.toVal.val j) * ρ⁻¹) =
      ((Real.exp (ω j) : ℝ) : ℂ) • (ρ * x.toVal.val j * ρ⁻¹) +
      ((Real.exp (ω j) : ℝ) : ℂ) • (ρ * y.toVal.val j * ρ⁻¹)
    rw [mul_add, add_mul, smul_add]
  map_smul' c x := by
    apply GNSBimodule.ext; apply AlickiTuple.ext; funext j
    change ((Real.exp (ω j) : ℝ) : ℂ) • (ρ * (c • x.toVal.val j) * ρ⁻¹) =
      c • (((Real.exp (ω j) : ℝ) : ℂ) • (ρ * x.toVal.val j * ρ⁻¹))
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]

private lemma alickiAmbOp_isPositive [Nonempty ι] {d : ℕ} (ω : Fin d → ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) :
    (alickiAmbOp ω hρ).IsPositive := by
  have hdet : IsUnit ρ.det := (Matrix.isUnit_iff_isUnit_det ρ).mp hρ.isUnit
  have hadj : ∀ x y : GNSBimodule (AlickiTuple d ι) hρ,
      ⟪alickiAmbOp ω hρ x, y⟫_ℂ = ⟪x, alickiAmbOp ω hρ y⟫_ℂ := fun x y ↦ by
    change normTrace ((∑ j : Fin d,
        (((Real.exp (ω j) : ℝ) : ℂ) • (ρ * x.toVal.val j * ρ⁻¹))ᴴ * y.toVal.val j) * ρ) =
      normTrace ((∑ j : Fin d,
        (x.toVal.val j)ᴴ * (((Real.exp (ω j) : ℝ) : ℂ) • (ρ * y.toVal.val j * ρ⁻¹))) * ρ)
    simp only [Finset.sum_mul, normTrace_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_mul, hρ.isHermitian.eq, hρ.isHermitian.inv.eq,
      Matrix.smul_mul, Matrix.mul_smul, normTrace_smul]
    congr 1
    calc normTrace (ρ⁻¹ * ((x.toVal.val j)ᴴ * ρ) * y.toVal.val j * ρ)
        = normTrace (ρ⁻¹ * ((x.toVal.val j)ᴴ * ρ * y.toVal.val j * ρ)) := by
          simp only [Matrix.mul_assoc]
      _ = normTrace ((x.toVal.val j)ᴴ * ρ * y.toVal.val j * ρ * ρ⁻¹) :=
          normTrace_mul_comm ρ⁻¹ _
      _ = normTrace ((x.toVal.val j)ᴴ * (ρ * y.toVal.val j * ρ⁻¹) * ρ) := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv ρ hdet,
            Matrix.nonsing_inv_mul ρ hdet]
  refine ⟨hadj, fun x ↦ ?_⟩
  let A := matrixCpow ρ (1 / 2)
  have hA : Aᴴ * A = ρ := by
    rw [(matrixCpow_half_posDef hρ).isHermitian.eq]
    exact matrixCpow_half_sq hρ
  have hnn : 0 ≤ normTrace ((∑ j : Fin d,
      (x.toVal.val j)ᴴ * (((Real.exp (ω j) : ℝ) : ℂ) • (ρ * x.toVal.val j * ρ⁻¹))) * ρ) := by
    simp only [Finset.sum_mul, normTrace_sum]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul, normTrace_smul]
    refine mul_nonneg (Complex.nonneg_iff.mpr ⟨(Real.exp_pos _).le, rfl⟩) ?_
    have hid : (x.toVal.val j)ᴴ * (ρ * x.toVal.val j * ρ⁻¹) * ρ =
        (A * x.toVal.val j)ᴴ * (A * x.toVal.val j) := by
      calc (x.toVal.val j)ᴴ * (ρ * x.toVal.val j * ρ⁻¹) * ρ
          = (x.toVal.val j)ᴴ * ρ * x.toVal.val j * (ρ⁻¹ * ρ) := by simp only [Matrix.mul_assoc]
        _ = (x.toVal.val j)ᴴ * (Aᴴ * A) * x.toVal.val j := by
            rw [Matrix.nonsing_inv_mul ρ hdet, Matrix.mul_one, hA]
        _ = (A * x.toVal.val j)ᴴ * (A * x.toVal.val j) := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hid]
    exact normTrace_posSemidef_nonneg (Matrix.posSemidef_conjTranspose_mul_self _)
  rw [hadj]
  exact (Complex.nonneg_iff.mp hnn).1

private lemma alickiAmbOp_apply_eig {d : ℕ} (ω : Fin d → ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (j : Fin d) (p q : ι) :
    alickiAmbOp ω hρ (toGNSBimodule (AlickiTuple d ι) hρ
        ⟨fun k ↦ if k = j then eigUnitMat hρ p q else 0⟩) =
      (((Real.exp (ω j) * hρ.isHermitian.eigenvalues p /
          hρ.isHermitian.eigenvalues q : ℝ) : ℂ)) •
        toGNSBimodule (AlickiTuple d ι) hρ
          ⟨fun k ↦ if k = j then eigUnitMat hρ p q else 0⟩ := by
  apply GNSBimodule.ext; apply AlickiTuple.ext; funext k
  change ((Real.exp (ω k) : ℝ) : ℂ) •
      (ρ * (if k = j then eigUnitMat hρ p q else 0) * ρ⁻¹) =
    (((Real.exp (ω j) * hρ.isHermitian.eigenvalues p /
        hρ.isHermitian.eigenvalues q : ℝ) : ℂ)) •
      (if k = j then eigUnitMat hρ p q else 0)
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte, mul_eigUnitMat_left, Matrix.smul_mul, eigUnitMat_mul_inv, smul_smul]
    congr 1
    rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  · simp [hkj]

attribute [local instance] FirstOrderDiffCalc.addCommGroup FirstOrderDiffCalc.moduleC
  FirstOrderDiffCalc.finiteDim FirstOrderDiffCalc.bimodule

private lemma twistedV_zero [Nonempty ι] {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {σ : Matrix ι ι ℂ}
    {hσ : σ.PosDef} (C : FirstOrderDiffCalc hσ L) (ρ : Matrix ι ι ℂ) (z : ℂ) :
    twistedV C ρ z 0 = 0 := by
  rw [twistedV_def, map_zero, leftAct_zero_right, rightAct_zero_left]

private lemma twistedV_add [Nonempty ι] {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {σ : Matrix ι ι ℂ}
    {hσ : σ.PosDef} (C : FirstOrderDiffCalc hσ L) (ρ : Matrix ι ι ℂ) (z : ℂ) (x y : C.F) :
    twistedV C ρ z (x + y) = twistedV C ρ z x + twistedV C ρ z y := by
  rw [twistedV_def, map_add, HilbertCStarBimodule.leftAct_add_right,
    HilbertCStarBimodule.rightAct_add_left]; rfl

private lemma twistedV_smul [Nonempty ι] {L : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ} {σ : Matrix ι ι ℂ}
    {hσ : σ.PosDef} (C : FirstOrderDiffCalc hσ L) (ρ : Matrix ι ι ℂ) (z : ℂ) (c : ℂ) (x : C.F) :
    twistedV C ρ z (c • x) = c • twistedV C ρ z x := by
  rw [twistedV_def, map_smul, HilbertCStarBimodule.leftAct_smul_right,
    HilbertCStarBimodule.rightAct_smul_left]; rfl

private lemma operatorMean_hsMul_swap_eigHS [Nonempty ι] {Λ : ℝ → ℝ → ℝ}
    (hΛ : Matrix.IsOperatorMean Λ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p q : ι) :
    LinearMap.operatorMean Λ ((a : ℂ) • hsMulRight ρ) ((b : ℂ) • hsMulLeft ρ) (eigHS hρ p q) =
      ((Λ (a * hρ.isHermitian.eigenvalues q) (b * hρ.isHermitian.eigenvalues p) : ℝ) : ℂ) •
        eigHS hρ p q := by
  let L : HilbertSchmidt ι →ₗ[ℂ] HilbertSchmidt ι := (a : ℂ) • hsMulRight ρ
  let R : HilbertSchmidt ι →ₗ[ℂ] HilbertSchmidt ι := (b : ℂ) • hsMulLeft ρ
  have hL_pos : L.IsPositive := by
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [L, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, (hsMulRight_isPositive hρ).isSymmetric x y]
    · simp only [L, LinearMap.smul_apply, inner_smul_left, Complex.conj_ofReal,
        RCLike.re_to_complex, Complex.re_ofReal_mul]
      rw [(hsMulRight_isPositive hρ).isSymmetric x x]
      exact mul_nonneg ha.le ((hsMulRight_isPositive hρ).re_inner_nonneg_right x)
  have hR_pos : R.IsPositive := by
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [R, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, (hsMulLeft_isPositive hρ).isSymmetric x y]
    · simp only [R, LinearMap.smul_apply, inner_smul_left, Complex.conj_ofReal,
        RCLike.re_to_complex, Complex.re_ofReal_mul]
      rw [(hsMulLeft_isPositive hρ).isSymmetric x x]
      exact mul_nonneg hb.le ((hsMulLeft_isPositive hρ).re_inner_nonneg_right x)
  let lam := hρ.isHermitian.eigenvalues
  have hLeig : L (eigHS hρ p q) = ((a * lam q : ℝ) : ℂ) • eigHS hρ p q := by
    apply HilbertSchmidt.ext
    change (a : ℂ) • (eigUnitMat hρ p q * ρ) = ((a * lam q : ℝ) : ℂ) • eigUnitMat hρ p q
    rw [mul_eigUnitMat_right, smul_smul, Complex.ofReal_mul]
  have hReig : R (eigHS hρ p q) = ((b * lam p : ℝ) : ℂ) • eigHS hρ p q := by
    apply HilbertSchmidt.ext
    change (b : ℂ) • (ρ * eigUnitMat hρ p q) = ((b * lam p : ℝ) : ℂ) • eigUnitMat hρ p q
    rw [mul_eigUnitMat_left, smul_smul, Complex.ofReal_mul]
  let hL_half := hL_pos.isSymmetric.cfc Real.sqrt
  let hL_half_inv := hL_pos.isSymmetric.cfc (fun t ↦ (Real.sqrt t)⁻¹)
  let M := hL_half_inv.comp (R.comp hL_half_inv)
  have hM_pos : M.IsPositive :=
    LinearMap.isPositive_cfc_conj hL_pos hR_pos (fun t ↦ (Real.sqrt t)⁻¹)
  have hhalf_eig : hL_half (eigHS hρ p q) = ((Real.sqrt (a * lam q) : ℝ) : ℂ) • eigHS hρ p q :=
    hL_pos.isSymmetric.cfc_apply_of_apply_eq_smul Real.sqrt hLeig
  have hinv_eig : hL_half_inv (eigHS hρ p q) =
      (((Real.sqrt (a * lam q))⁻¹ : ℝ) : ℂ) • eigHS hρ p q :=
    hL_pos.isSymmetric.cfc_apply_of_apply_eq_smul (fun t ↦ (Real.sqrt t)⁻¹) hLeig
  have hMeig : M (eigHS hρ p q) = (((b * lam p) / (a * lam q) : ℝ) : ℂ) • eigHS hρ p q := by
    simp only [M, LinearMap.comp_apply, hinv_eig, map_smul, hReig, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have haq_pos : 0 < a * lam q := mul_pos ha (hρ.eigenvalues_pos q)
    have hsq : Real.sqrt (a * lam q) * Real.sqrt (a * lam q) = a * lam q :=
      Real.mul_self_sqrt haq_pos.le
    rw [div_eq_mul_inv]
    calc (Real.sqrt (a * lam q))⁻¹ * (b * lam p) * (Real.sqrt (a * lam q))⁻¹
        = (b * lam p) * ((Real.sqrt (a * lam q))⁻¹ * (Real.sqrt (a * lam q))⁻¹) := by ring
      _ = (b * lam p) * (Real.sqrt (a * lam q) * Real.sqrt (a * lam q))⁻¹ := by rw [mul_inv]
      _ = (b * lam p) * (a * lam q)⁻¹ := by rw [hsq]
  rw [LinearMap.operatorMean_def Λ hL_pos hR_pos]
  simp only [LinearMap.comp_apply]
  change hL_half (hM_pos.isSymmetric.cfc (fun t ↦ Λ 1 t) (hL_half (eigHS hρ p q))) = _
  rw [hhalf_eig, LinearMap.map_smul (hM_pos.isSymmetric.cfc (fun t ↦ Λ 1 t)),
    hM_pos.isSymmetric.cfc_apply_of_apply_eq_smul (fun t ↦ Λ 1 t) hMeig]
  simp only [map_smul, hhalf_eig, smul_smul]
  congr 1
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul]
  congr 1
  have haq_pos : 0 < a * lam q := mul_pos ha (hρ.eigenvalues_pos q)
  have hbp_pos : 0 < b * lam p := mul_pos hb (hρ.eigenvalues_pos p)
  calc Real.sqrt (a * lam q) * Λ 1 ((b * lam p) / (a * lam q)) * Real.sqrt (a * lam q)
      = (Real.sqrt (a * lam q) * Real.sqrt (a * lam q)) *
          Λ 1 ((b * lam p) / (a * lam q)) := by ring
    _ = (a * lam q) * Λ 1 ((b * lam p) / (a * lam q)) := by rw [Real.mul_self_sqrt haq_pos.le]
    _ = Λ (a * lam q) (b * lam p) := (hΛ.mul_representingFun haq_pos hbp_pos.le).symm

private lemma inner_operatorMean_hsMul_swap_eq [Nonempty ι] {Λ : ℝ → ℝ → ℝ}
    (hΛ : Matrix.IsOperatorMean Λ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (X : Matrix ι ι ℂ) :
    (⟪(⟨X⟩ : HilbertSchmidt ι),
      LinearMap.operatorMean Λ ((a : ℂ) • hsMulRight ρ) ((b : ℂ) • hsMulLeft ρ) ⟨X⟩⟫_ℂ).re =
    ∑ p : ι, ∑ q : ι, (Fintype.card ι : ℝ)⁻¹ *
      Complex.normSq (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ)
        (star hρ.isHermitian.eigenvectorUnitary) X p q) *
      Λ (a * hρ.isHermitian.eigenvalues q) (b * hρ.isHermitian.eigenvalues p) := by
  let u := hρ.isHermitian.eigenvectorUnitary
  let lam := hρ.isHermitian.eigenvalues
  let c : ι → ι → ℂ := fun p q ↦ Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u) X p q
  have hsum_toMat : ∀ (s : Finset ι) (f : ι → HilbertSchmidt ι),
      (∑ i ∈ s, f i).toMat = ∑ i ∈ s, (f i).toMat := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih => simp [Finset.sum_insert hx, hilbertSchmidt_add_toMat, ih]
  have hX : (⟨X⟩ : HilbertSchmidt ι) = ∑ p : ι, ∑ q : ι, c p q • eigHS hρ p q := by
    apply HilbertSchmidt.ext
    have hA : X = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u
        (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u) X) := by
      rw [← Unitary.conjStarAlgAut_mul_apply]; simp
    conv_lhs => rw [hA, matrix_eq_sum_single (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u) X)]
    simp only [map_sum, map_smul]
    rw [hsum_toMat]
    simp only [hsum_toMat, hilbertSchmidt_smul_toMat]
    rfl
  let T := LinearMap.operatorMean Λ ((a : ℂ) • hsMulRight ρ) ((b : ℂ) • hsMulLeft ρ)
  have hTX : T ⟨X⟩ = ∑ p : ι, ∑ q : ι,
      (c p q * ((Λ (a * lam q) (b * lam p) : ℝ) : ℂ)) • eigHS hρ p q := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, operatorMean_hsMul_swap_eigHS hΛ hρ ha hb p q, smul_smul]
  have hinn : ⟪(⟨X⟩ : HilbertSchmidt ι), T ⟨X⟩⟫_ℂ =
      ∑ p : ι, ∑ q : ι, ((Fintype.card ι : ℂ)⁻¹ *
        ((Complex.normSq (c p q) : ℝ) : ℂ) * ((Λ (a * lam q) (b * lam p) : ℝ) : ℂ)) := by
    rw [hTX]
    conv_lhs => rw [hX]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      hilbertSchmidt_inner_eq, eigHS, normTrace_eigUnitMat_mul hρ]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_eq_single p (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ by simp [hr])
      (fun hp ↦ absurd (Finset.mem_univ p) hp)]
    rw [Finset.sum_eq_single q (fun s _ hs ↦ by simp [hs])
      (fun hq ↦ absurd (Finset.mem_univ q) hq)]
    simp only [and_self, ↓reduceIte]
    calc c p q * ((Λ (a * lam q) (b * lam p) : ℝ) : ℂ) *
          (starRingEnd ℂ (c p q) * (Fintype.card ι : ℂ)⁻¹)
        = (Fintype.card ι : ℂ)⁻¹ * (c p q * starRingEnd ℂ (c p q)) *
            ((Λ (a * lam q) (b * lam p) : ℝ) : ℂ) := by ring
      _ = _ := by rw [Complex.mul_conj]
  rw [hinn]
  simp only [Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  rfl

private lemma alickiSub_twistedVNegI_eq [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ) (inv : Equiv.Perm (Fin d))
    (hv_star : ∀ j, v (inv j) = (v j)ᴴ)
    (hω_neg : ∀ j, ω (inv j) = -ω j)
    (hmod : ∀ j, σ * v j * σ⁻¹ = ((Real.exp (-ω j) : ℝ) : ℂ) • v j)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef)
    (ζ : (alickiSubFODC hσ v ω inv hv_star hω_neg hmod).F) (j : Fin d) :
    (twistedV (alickiSubFODC hσ v ω inv hv_star hω_neg hmod) ρ (-Complex.I) ζ).1.val j =
      ((Real.exp (ω j) : ℝ) : ℂ) • (ρ * ζ.1.val j * ρ⁻¹) := by
  let C := alickiSubFODC hσ v ω inv hv_star hω_neg hmod
  let mkC : ∀ x, x ∈ alickiSubmodule v ω → C.F := fun x hx ↦ ⟨x, hx⟩
  have hI : Complex.I * (-Complex.I) = 1 := by simp
  have hdetσ : IsUnit σ.det := (Matrix.isUnit_iff_isUnit_det σ).mp hσ.isUnit
  have hσvσ : ∀ i, σ⁻¹ * v i * σ = ((Real.exp (ω i) : ℝ) : ℂ) • v i := fun i ↦ by
    have h1 := congrArg (fun M ↦ σ⁻¹ * M * σ) (hmod i)
    simp only [Matrix.mul_smul, Matrix.smul_mul] at h1
    have hlhs : σ⁻¹ * (σ * v i * σ⁻¹) * σ = v i := by
      calc σ⁻¹ * (σ * v i * σ⁻¹) * σ
          = (σ⁻¹ * σ) * v i * (σ⁻¹ * σ) := by simp only [Matrix.mul_assoc]
        _ = v i := by rw [Matrix.nonsing_inv_mul σ hdetσ, Matrix.one_mul, Matrix.mul_one]
    rw [hlhs] at h1
    have h2 := congrArg (fun M ↦ ((Real.exp (ω i) : ℝ) : ℂ) • M) h1.symm
    rw [smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, one_smul] at h2
    exact h2
  have hmem : ζ.1 ∈ alickiSubmodule v ω := ζ.2
  refine Submodule.span_induction (p := fun x (hx : x ∈ alickiSubmodule v ω) ↦
      (twistedV C ρ (-Complex.I) (mkC x hx)).1.val j =
        ((Real.exp (ω j) : ℝ) : ℂ) • (ρ * x.val j * ρ⁻¹))
    (fun _ ⟨A, B, h⟩ ↦ ?_)
    (by
      have h0 : mkC 0 (Submodule.zero_mem _) = (0 : C.F) := rfl
      rw [h0, twistedV_zero C ρ (-Complex.I)]
      simp only [alickiTuple_zero_val, Matrix.mul_zero, Matrix.zero_mul, smul_zero]; rfl)
    (fun x y (hx : x ∈ alickiSubmodule v ω) (hy : y ∈ alickiSubmodule v ω) ihx ihy ↦ by
      have hadd : mkC (x + y) (Submodule.add_mem _ hx hy) = mkC x hx + mkC y hy := rfl
      rw [hadd, twistedV_add C ρ (-Complex.I)]
      change (twistedV C ρ (-Complex.I) (mkC x hx)).1.val j +
        (twistedV C ρ (-Complex.I) (mkC y hy)).1.val j = _
      rw [ihx, ihy, alickiTuple_add_val, mul_add, add_mul, smul_add])
    (fun c x (hx : x ∈ alickiSubmodule v ω) ih ↦ by
      have hsmul : mkC (c • x) (Submodule.smul_mem _ c hx) = c • mkC x hx := rfl
      rw [hsmul, twistedV_smul C ρ (-Complex.I)]
      change c • (twistedV C ρ (-Complex.I) (mkC x hx)).1.val j = _
      rw [ih, alickiTuple_smul_val, Matrix.mul_smul, Matrix.smul_mul, smul_comm]) hmem
  subst h
  let g : C.F := HilbertCStarBimodule.rightAct (C.partialMap A) B
  have hmk_g : ∀ hmem_g,
      mkC (HilbertCStarBimodule.rightAct (alickiPartial v ω A) B) hmem_g = g := fun _ ↦ rfl
  refine (congrArg (fun ξ : C.F ↦ (twistedV C ρ (-Complex.I) ξ).1.val j) (hmk_g _)).trans ?_
  have hana_g : analyticExtension C (-Complex.I) g =
      HilbertCStarBimodule.rightAct (C.partialMap (modularPower σ 1 A)) (modularPower σ 1 B) := by
    have hb := analyticExtension_bimod C (-Complex.I) 1 (C.partialMap A) B
    rw [HilbertCStarBimodule.leftAct_one, hI, modularPower_one_mat hσ,
      HilbertCStarBimodule.leftAct_one,
      ← analyticExtension_partialMap C (-Complex.I) A, hI] at hb
    exact hb
  have hnI : -Complex.I * (-Complex.I) = -1 := by simp
  rw [twistedV_def, hana_g, hI, hnI, matrixCpow_one hρ, matrixCpow_neg_one hρ,
    matrixCpow_one hσ, matrixCpow_neg_one hσ]
  have hmod1 : ∀ X : Matrix ι ι ℂ, modularPower σ 1 X = σ * X * σ⁻¹ := fun X ↦ by
    rw [modularPower_def, matrixCpow_one hσ, matrixCpow_neg_one hσ]
  rw [hmod1 A, hmod1 B]
  change (ρ * σ⁻¹) * (((Real.exp (-ω j / 4) : ℝ) : ℂ) •
      (v j * (σ * A * σ⁻¹) - (σ * A * σ⁻¹) * v j) * (σ * B * σ⁻¹)) * (σ * ρ⁻¹) =
    ((Real.exp (ω j) : ℝ) : ℂ) • (ρ * (((Real.exp (-ω j / 4) : ℝ) : ℂ) •
      (v j * A - A * v j) * B) * ρ⁻¹)
  have hcomm : v j * (σ * A * σ⁻¹) - (σ * A * σ⁻¹) * v j =
      ((Real.exp (ω j) : ℝ) : ℂ) • (σ * (v j * A - A * v j) * σ⁻¹) := by
    have hv1 : v j * σ = ((Real.exp (ω j) : ℝ) : ℂ) • (σ * v j) := by
      calc v j * σ = σ * (σ⁻¹ * v j * σ) := by
            simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv σ hdetσ, Matrix.one_mul]
        _ = ((Real.exp (ω j) : ℝ) : ℂ) • (σ * v j) := by
            rw [hσvσ j, Matrix.mul_smul]
    have hv2 : σ⁻¹ * v j = ((Real.exp (ω j) : ℝ) : ℂ) • (v j * σ⁻¹) := by
      calc σ⁻¹ * v j = (σ⁻¹ * v j * σ) * σ⁻¹ := by
            simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv σ hdetσ, Matrix.mul_one]
        _ = ((Real.exp (ω j) : ℝ) : ℂ) • (v j * σ⁻¹) := by
            rw [hσvσ j, Matrix.smul_mul]
    calc v j * (σ * A * σ⁻¹) - (σ * A * σ⁻¹) * v j
        = (v j * σ) * (A * σ⁻¹) - (σ * A) * (σ⁻¹ * v j) := by simp only [Matrix.mul_assoc]
      _ = ((Real.exp (ω j) : ℝ) : ℂ) • (σ * (v j * A - A * v j) * σ⁻¹) := by
          rw [hv1, hv2, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
          congr 1; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hcomm]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm ((Real.exp (-ω j / 4) : ℝ) : ℂ)]
  congr 1
  calc ρ * σ⁻¹ * (σ * (v j * A - A * v j) * σ⁻¹ * (σ * B * σ⁻¹)) * (σ * ρ⁻¹)
      = ρ * (σ⁻¹ * σ) * (v j * A - A * v j) * (σ⁻¹ * σ) * B * (σ⁻¹ * σ) * ρ⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = ρ * ((v j * A - A * v j) * B) * ρ⁻¹ := by
        simp only [Matrix.nonsing_inv_mul σ hdetσ, Matrix.mul_one, Matrix.mul_assoc]

/-- Unconditional formula for the weighted gradient norm in the Alicki differential calculus
(`lem:Alicki_fodc`, second part):
$\Vert \partial A \Vert_{\Lambda, \rho}^2 = \sum_{j=1}^d \tau([v_j, A]^\ast
\Lambda(e^{-\omega_j/2} R(\rho), e^{\omega_j/2} L(\rho))[v_j, A])$. -/
theorem alicki_weightedNormSq_eq_symm_arg [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ) (inv : Equiv.Perm (Fin d))
    (hv_star : ∀ j, v (inv j) = (v j)ᴴ)
    (hω_neg : ∀ j, ω (inv j) = -ω j)
    (hmod : ∀ j, σ * v j * σ⁻¹ = ((Real.exp (-ω j) : ℝ) : ℂ) • v j)
    {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (A : Matrix ι ι ℂ) :
    weightedNormSq (alickiSubFODC hσ v ω inv hv_star hω_neg hmod) Λ hρ
        ((alickiSubFODC hσ v ω inv hv_star hω_neg hmod).partialMap A) =
      ∑ j : Fin d, (⟪(⟨v j * A - A * v j⟩ : HilbertSchmidt ι),
        LinearMap.operatorMean Λ
          (((Real.exp (-ω j / 2) : ℝ) : ℂ) • hsMulRight ρ)
          (((Real.exp (ω j / 2) : ℝ) : ℂ) • hsMulLeft ρ)
          ⟨v j * A - A * v j⟩⟫_ℂ).re := by
  let C := alickiSubFODC hσ v ω inv hv_star hω_neg hmod
  let ι_sub : GNSBimodule C.F hρ →ₗ[ℂ] GNSBimodule (AlickiTuple d ι) hρ :=
    { toFun := fun x ↦ toGNSBimodule (AlickiTuple d ι) hρ x.toVal.1
      map_add' := fun _ _ ↦ GNSBimodule.ext rfl
      map_smul' := fun _ _ ↦ GNSBimodule.ext rfl }
  have hcomm : ι_sub.comp (twistedVNegI C hρ) = (alickiAmbOp ω hρ).comp ι_sub := by
    refine LinearMap.ext fun x ↦ GNSBimodule.ext (AlickiTuple.ext (funext fun j ↦ ?_))
    exact alickiSub_twistedVNegI_eq hσ v ω inv hv_star hω_neg hmod hρ x.toVal j
  have hcfc :=
    (twistedVNegI_isPositive C hρ).isSymmetric.comp_cfc_eq_cfc_comp
      (alickiAmbOp_isPositive ω hρ).isSymmetric hcomm (fun t ↦ Λ 1 t)
  have hι_inn : ∀ x y : GNSBimodule C.F hρ, ⟪ι_sub x, ι_sub y⟫_ℂ = ⟪x, y⟫_ℂ := fun _ _ ↦ rfl
  let x₀ : GNSBimodule C.F hρ := toGNSBimodule C.F hρ (C.partialMap A)
  let ξ₀ : GNSBimodule (AlickiTuple d ι) hρ := ι_sub x₀
  have hLHS : weightedNormSq C Λ hρ (C.partialMap A) =
      (⟪ξ₀, (alickiAmbOp_isPositive ω hρ).isSymmetric.cfc (fun t ↦ Λ 1 t) ξ₀⟫_ℂ).re := by
    rw [weightedNormSq_def, weightedInner_def, ← hι_inn, ← LinearMap.comp_apply,
      hcfc, LinearMap.comp_apply]
  let u := hρ.isHermitian.eigenvectorUnitary
  let lam := hρ.isHermitian.eigenvalues
  let emb : Fin d → ι → ι → GNSBimodule (AlickiTuple d ι) hρ := fun j p q ↦
    toGNSBimodule (AlickiTuple d ι) hρ ⟨fun k ↦ if k = j then eigUnitMat hρ p q else 0⟩
  let c : Fin d → ι → ι → ℂ := fun j p q ↦
    ((Real.exp (-ω j / 4) : ℝ) : ℂ) *
      Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u) (v j * A - A * v j) p q
  have hξ₀_sum : ξ₀ = ∑ j : Fin d, ∑ p : ι, ∑ q : ι, c j p q • emb j p q := by
    apply GNSBimodule.ext; apply AlickiTuple.ext; funext k
    have hM : v k * A - A * v k = ∑ p : ι, ∑ q : ι,
        Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u) (v k * A - A * v k) p q •
          eigUnitMat hρ p q := by
      have hA : v k * A - A * v k = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) u
          (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u) (v k * A - A * v k)) := by
        rw [← Unitary.conjStarAlgAut_mul_apply]; simp
      conv_lhs => rw [hA, matrix_eq_sum_single
        (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u) (v k * A - A * v k))]
      simp only [map_sum, map_smul]; rfl
    let evalK : GNSBimodule (AlickiTuple d ι) hρ →ₗ[ℂ] Matrix ι ι ℂ :=
      { toFun := fun ξ ↦ ξ.toVal.val k
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    change evalK ξ₀ = evalK (∑ j : Fin d, ∑ p : ι, ∑ q : ι, c j p q • emb j p q)
    simp only [map_sum, map_smul]
    change ((Real.exp (-ω k / 4) : ℝ) : ℂ) • (v k * A - A * v k) =
      ∑ j : Fin d, ∑ p : ι, ∑ q : ι, c j p q • (if k = j then eigUnitMat hρ p q else 0)
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [↓reduceIte, c, ← smul_smul, ← Finset.smul_sum]
    congr 1
  have hcfc_emb : ∀ j p q,
      (alickiAmbOp_isPositive ω hρ).isSymmetric.cfc (fun t ↦ Λ 1 t) (emb j p q) =
        ((Λ 1 (Real.exp (ω j) * lam p / lam q) : ℝ) : ℂ) • emb j p q := fun j p q ↦
    (alickiAmbOp_isPositive ω hρ).isSymmetric.cfc_apply_of_apply_eq_smul
      (fun t ↦ Λ 1 t) (alickiAmbOp_apply_eig ω hρ j p q)
  have hemb_inn : ∀ j p q j' p' q',
      ⟪emb j p q, emb j' p' q'⟫_ℂ =
        if j = j' ∧ p = p' ∧ q = q' then
          (Fintype.card ι : ℂ)⁻¹ * ((lam q : ℝ) : ℂ)
        else 0 := fun j p q j' p' q' ↦ by
    simp only [emb, gnsBimodule_inner_eq, gnsBimoduleInner_def, alickiTuple_modInner,
      Finset.sum_mul, normTrace_sum]
    by_cases hjj : j = j'
    · subst hjj
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
      simp only [↓reduceIte, true_and, Matrix.mul_assoc, mul_eigUnitMat_right, Matrix.mul_smul,
        normTrace_smul, normTrace_eigUnitMat_mul hρ]
      by_cases hpq : p = p' ∧ q = q'
      · rcases hpq with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte]; ring
      · simp [hpq]
    · simp only [hjj, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp [hjj]
      · simp [hkj]
  have hinn_ξ₀ : ⟪ξ₀, (alickiAmbOp_isPositive ω hρ).isSymmetric.cfc (fun t ↦ Λ 1 t) ξ₀⟫_ℂ =
      ∑ j : Fin d, ∑ p : ι, ∑ q : ι,
        ((Fintype.card ι : ℂ)⁻¹ * ((lam q : ℝ) : ℂ) *
          ((Complex.normSq (c j p q) : ℝ) : ℂ) *
          ((Λ 1 (Real.exp (ω j) * lam p / lam q) : ℝ) : ℂ)) := by
    have hcfc_ξ : (alickiAmbOp_isPositive ω hρ).isSymmetric.cfc (fun t ↦ Λ 1 t) ξ₀ =
        ∑ j : Fin d, ∑ p : ι, ∑ q : ι,
          (c j p q * ((Λ 1 (Real.exp (ω j) * lam p / lam q) : ℝ) : ℂ)) • emb j p q := by
      conv_lhs => rw [hξ₀_sum]
      simp only [map_sum, map_smul, hcfc_emb, smul_smul]
    conv_lhs => rw [hcfc_ξ, hξ₀_sum]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hemb_inn]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_eq_single j (fun j' _ hj' ↦ Finset.sum_eq_zero fun p' _ ↦
        Finset.sum_eq_zero fun q' _ ↦ by simp [hj'])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    rw [Finset.sum_eq_single p (fun p' _ hp' ↦ Finset.sum_eq_zero fun q' _ ↦ by simp [hp'])
      (fun hp ↦ absurd (Finset.mem_univ p) hp)]
    rw [Finset.sum_eq_single q (fun q' _ hq' ↦ by simp [hq'])
      (fun hq ↦ absurd (Finset.mem_univ q) hq)]
    simp only [and_self, ↓reduceIte]
    rw [← Complex.mul_conj (c j p q)]
    ring
  change weightedNormSq C Λ hρ (C.partialMap A) = _
  rw [hLHS, hinn_ξ₀]
  simp only [Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_operatorMean_hsMul_swap_eq hΛ hρ (Real.exp_pos _) (Real.exp_pos _) (v j * A - A * v j)]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have h1_pos : 0 < Real.exp (-ω j / 2) * lam q :=
    mul_pos (Real.exp_pos _) (hρ.eigenvalues_pos q)
  have h2_pos : 0 < Real.exp (ω j / 2) * lam p :=
    mul_pos (Real.exp_pos _) (hρ.eigenvalues_pos p)
  have hmean := hΛ.mul_representingFun h1_pos h2_pos.le
  have hratio : (Real.exp (ω j / 2) * lam p) / (Real.exp (-ω j / 2) * lam q) =
      Real.exp (ω j) * lam p / lam q := by
    rw [div_eq_mul_inv, mul_inv, ← Real.exp_neg, neg_div, neg_neg]
    calc Real.exp (ω j / 2) * lam p * (Real.exp (ω j / 2) * (lam q)⁻¹)
        = (Real.exp (ω j / 2) * Real.exp (ω j / 2)) * lam p * (lam q)⁻¹ := by ring
      _ = Real.exp (ω j) * lam p / lam q := by
          rw [← Real.exp_add, add_halves, div_eq_mul_inv]
  rw [hratio] at hmean
  have hnsq : Complex.normSq (c j p q) = Real.exp (-ω j / 2) *
      Complex.normSq (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u)
        (v j * A - A * v j) p q) := by
    dsimp [c]
    rw [map_mul, Complex.normSq_ofReal, ← Real.exp_add, show -ω j / 4 + -ω j / 4 = -ω j / 2 by ring]
  rw [hnsq, hmean]
  ring

/-- Equality with the statement in `lem:Alicki_fodc` using $\Lambda(e^{\omega_j/2} L(\rho),
e^{-\omega_j/2} R(\rho))$ whenever $\Lambda$ is symmetric or $A$ is self-adjoint. -/
theorem alicki_weightedNormSq_eq [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ) (inv : Equiv.Perm (Fin d))
    (hv_star : ∀ j, v (inv j) = (v j)ᴴ)
    (hω_neg : ∀ j, ω (inv j) = -ω j)
    (hmod : ∀ j, σ * v j * σ⁻¹ = ((Real.exp (-ω j) : ℝ) : ℂ) • v j)
    {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (A : Matrix ι ι ℂ)
    (hcond : (∀ s t : ℝ, Λ s t = Λ t s) ∨ A.IsHermitian) :
    weightedNormSq (alickiSubFODC hσ v ω inv hv_star hω_neg hmod) Λ hρ
        ((alickiSubFODC hσ v ω inv hv_star hω_neg hmod).partialMap A) =
      ∑ j : Fin d, (⟪(⟨v j * A - A * v j⟩ : HilbertSchmidt ι),
        LinearMap.operatorMean Λ
          (((Real.exp (ω j / 2) : ℝ) : ℂ) • hsMulLeft ρ)
          (((Real.exp (-ω j / 2) : ℝ) : ℂ) • hsMulRight ρ)
          ⟨v j * A - A * v j⟩⟫_ℂ).re := by
  rw [alicki_weightedNormSq_eq_symm_arg hσ v ω inv hv_star hω_neg hmod hΛ hρ A]
  rcases hcond with hsymm | hA
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_operatorMean_hsMul_swap_eq hΛ hρ (Real.exp_pos _) (Real.exp_pos _),
      inner_operatorMean_hsMul_eq hΛ hρ (Real.exp_pos _) (Real.exp_pos _)]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hsymm]
  · rw [← Equiv.sum_comp inv (fun k ↦ (⟪(⟨v k * A - A * v k⟩ : HilbertSchmidt ι),
      LinearMap.operatorMean Λ
        (((Real.exp (-ω k / 2) : ℝ) : ℂ) • hsMulRight ρ)
        (((Real.exp (ω k / 2) : ℝ) : ℂ) • hsMulLeft ρ)
        ⟨v k * A - A * v k⟩⟫_ℂ).re)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_operatorMean_hsMul_swap_eq hΛ hρ (Real.exp_pos _) (Real.exp_pos _),
      inner_operatorMean_hsMul_eq hΛ hρ (Real.exp_pos _) (Real.exp_pos _)]
    have hcomm_inv : v (inv j) * A - A * v (inv j) = -(v j * A - A * v j)ᴴ := by
      rw [hv_star j, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hA.eq]
      abel
    let u := hρ.isHermitian.eigenvectorUnitary
    have hconj_eq : ∀ M : Matrix ι ι ℂ,
        Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u) M =
          (u : Matrix ι ι ℂ)ᴴ * M * (u : Matrix ι ι ℂ) :=
      fun M ↦ by
        rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, Matrix.star_eq_conjTranspose]
    have hcoeff : ∀ p q : ι,
        Complex.normSq (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u)
          (v (inv j) * A - A * v (inv j)) p q) =
        Complex.normSq (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u)
          (v j * A - A * v j) q p) := fun p q ↦ by
      rw [hcomm_inv, map_neg, hconj_eq, hconj_eq]
      have hentry :
          (-((u : Matrix ι ι ℂ)ᴴ * (v j * A - A * v j)ᴴ * (u : Matrix ι ι ℂ))) p q =
            -starRingEnd ℂ
              (((u : Matrix ι ι ℂ)ᴴ * (v j * A - A * v j) * (u : Matrix ι ι ℂ)) q p) := by
        have hmat : (u : Matrix ι ι ℂ)ᴴ * (v j * A - A * v j)ᴴ * (u : Matrix ι ι ℂ) =
            ((u : Matrix ι ι ℂ)ᴴ * (v j * A - A * v j) * (u : Matrix ι ι ℂ))ᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [Matrix.neg_apply, hmat, Matrix.conjTranspose_apply, RCLike.star_def]
      rw [hentry, Complex.normSq_neg, Complex.normSq_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hcoeff q p, hω_neg j, neg_neg]

end EigenbasisAndWeightedNorm

/-- Unconditional formula for the weighted gradient norm in any first-order differential calculus
`C` for `alickiGenerator v ω` (`lem:Alicki_fodc`, second part):
$\Vert \partial A \Vert_{\Lambda, \rho}^2 = \sum_{j=1}^d \tau([v_j, A]^\ast
\Lambda(e^{-\omega_j/2} R(\rho), e^{\omega_j/2} L(\rho))[v_j, A])$. -/
theorem alicki_weightedNormSq_eq_symm_arg_of_fodc {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ) (inv : Equiv.Perm (Fin d))
    (hv_star : ∀ j, v (inv j) = (v j)ᴴ)
    (hω_neg : ∀ j, ω (inv j) = -ω j)
    (hmod : ∀ j, σ * v j * σ⁻¹ = ((Real.exp (-ω j) : ℝ) : ℂ) • v j)
    (C : FirstOrderDiffCalc hσ (alickiGenerator v ω))
    {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (A : Matrix ι ι ℂ) :
    weightedNormSq C Λ hρ (C.partialMap A) =
      ∑ j : Fin d, (⟪(⟨v j * A - A * v j⟩ : HilbertSchmidt ι),
        LinearMap.operatorMean Λ
          (((Real.exp (-ω j / 2) : ℝ) : ℂ) • hsMulRight ρ)
          (((Real.exp (ω j / 2) : ℝ) : ℂ) • hsMulLeft ρ)
          ⟨v j * A - A * v j⟩⟫_ℂ).re := by
  rw [weightedNormSq_partialMap_eq (alickiSubFODC hσ v ω inv hv_star hω_neg hmod) C Λ hρ A]
  exact alicki_weightedNormSq_eq_symm_arg hσ v ω inv hv_star hω_neg hmod hΛ hρ A

/-- Equality with the statement in `lem:Alicki_fodc` for any first-order differential calculus `C`
for `alickiGenerator v ω`, using $\Lambda(e^{\omega_j/2} L(\rho), e^{-\omega_j/2} R(\rho))$
whenever $\Lambda$ is symmetric or $A$ is self-adjoint. -/
theorem alicki_weightedNormSq_eq_of_fodc {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ) (inv : Equiv.Perm (Fin d))
    (hv_star : ∀ j, v (inv j) = (v j)ᴴ)
    (hω_neg : ∀ j, ω (inv j) = -ω j)
    (hmod : ∀ j, σ * v j * σ⁻¹ = ((Real.exp (-ω j) : ℝ) : ℂ) • v j)
    (C : FirstOrderDiffCalc hσ (alickiGenerator v ω))
    {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (A : Matrix ι ι ℂ)
    (hcond : (∀ s t : ℝ, Λ s t = Λ t s) ∨ A.IsHermitian) :
    weightedNormSq C Λ hρ (C.partialMap A) =
      ∑ j : Fin d, (⟪(⟨v j * A - A * v j⟩ : HilbertSchmidt ι),
        LinearMap.operatorMean Λ
          (((Real.exp (ω j / 2) : ℝ) : ℂ) • hsMulLeft ρ)
          (((Real.exp (-ω j / 2) : ℝ) : ℂ) • hsMulRight ρ)
          ⟨v j * A - A * v j⟩⟫_ℂ).re := by
  rw [weightedNormSq_partialMap_eq (alickiSubFODC hσ v ω inv hv_star hω_neg hmod) C Λ hρ A]
  exact alicki_weightedNormSq_eq hσ v ω inv hv_star hω_neg hmod hΛ hρ A hcond

/-- Weighted gradient norm formula (`lem:Alicki_fodc`, second part) directly from Alicki's raw
conditions `(a)–(d)` (`hv_ne`, `hv_orth`, `hv_tr`, `hv_star`, `hmod`) for any first-order
differential calculus `C` for `alickiGenerator v ω`, whenever $\Lambda$ is symmetric or $A$ is
self-adjoint. -/
theorem alicki_weightedNormSq_eq_of_alicki {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ)
    (hv_ne : ∀ j, v j ≠ 0)
    (hv_orth : ∀ j k, j ≠ k → normTrace ((v j)ᴴ * v k) = 0)
    (hv_tr : ∀ j, normTrace (v j) = 0)
    (hv_star : ∀ j, ∃ j', (v j)ᴴ = v j')
    (hmod : ∀ j, σ * v j * σ⁻¹ = ((Real.exp (-ω j) : ℝ) : ℂ) • v j)
    (C : FirstOrderDiffCalc hσ (alickiGenerator v ω))
    {Λ : ℝ → ℝ → ℝ} (hΛ : Matrix.IsOperatorMean Λ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (A : Matrix ι ι ℂ)
    (hcond : (∀ s t : ℝ, Λ s t = Λ t s) ∨ A.IsHermitian) :
    weightedNormSq C Λ hρ (C.partialMap A) =
      ∑ j : Fin d, (⟪(⟨v j * A - A * v j⟩ : HilbertSchmidt ι),
        LinearMap.operatorMean Λ
          (((Real.exp (ω j / 2) : ℝ) : ℂ) • hsMulLeft ρ)
          (((Real.exp (-ω j / 2) : ℝ) : ℂ) • hsMulRight ρ)
          ⟨v j * A - A * v j⟩⟫_ℂ).re := by
  let inv := alickiInvOfOrth v hv_ne hv_orth hv_star
  have hinv_star : ∀ j, v (inv j) = (v j)ᴴ :=
    alickiInvOfOrth_apply v hv_ne hv_orth hv_star
  have hω_neg : ∀ j, ω (inv j) = -ω j :=
    alicki_omega_neg_of_mod hσ v ω inv hv_ne hinv_star hmod
  let C' := alickiFullFODC_of_alicki hσ v ω hv_ne hv_orth hv_tr hv_star hmod
  rw [weightedNormSq_partialMap_eq C' C Λ hρ A]
  exact alicki_weightedNormSq_eq_of_fodc hσ v ω inv hinv_star hω_neg hmod C' hΛ hρ A hcond

section AlickiCounterexamples

/-- Concrete $M_2(\mathbb{C})$ counterexample showing that the unsigned formula
$(\mathcal{J}_{\mathrm{paper}}\xi)_j = \sigma^{1/2}\xi_{j^*}^*\sigma^{-1/2}$ printed in
`lem:Alicki_fodc` (line 1023) fails $\partial(\sigma^{1/2}A^*\sigma^{-1/2}) = \mathcal{J}\partial A$
under all Alicki conditions `(a)–(e)` (the minus sign in `alickiJ` is required). -/
theorem alicki_J_sign_counterexample :
    ∃ (v : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (ω : Fin 2 → ℝ) (inv : Equiv.Perm (Fin 2))
      (A : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ j, v j ≠ 0) ∧
      (∀ j, normTrace (v j) = 0) ∧
      (∀ j k, j ≠ k → normTrace ((v j)ᴴ * v k) = 0) ∧
      (∀ j, inv (inv j) = j) ∧
      (∀ j, v (inv j) = (v j)ᴴ) ∧
      (∀ j, ω (inv j) = -ω j) ∧
      (∀ j, (1 : Matrix (Fin 2) (Fin 2) ℂ) * v j * (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
        ((Real.exp (-ω j) : ℝ) : ℂ) • v j) ∧
      (⟨fun j ↦ modularPower (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 / 2)
          ((alickiPartial v ω A).val (inv j))ᴴ⟩ : AlickiTuple 2 (Fin 2)) ≠
        alickiPartial v ω (modularPower (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 / 2) Aᴴ) := by
  let v : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![Matrix.single 0 1 1, Matrix.single 1 0 1]
  let ω : Fin 2 → ℝ := 0
  let inv : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  refine ⟨v, ω, inv, A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> intro h
    · have := congrFun (congrFun h 0) 1; simp [v] at this
    · have := congrFun (congrFun h 1) 0; simp [v] at this
  · intro j; fin_cases j <;> simp [v, normTrace_def, Matrix.trace, Matrix.diag]
  · intro j k hjk; fin_cases j <;> fin_cases k <;> simp_all [v, normTrace_def, Matrix.trace,
      Matrix.diag]
  · intro j; simp [inv]
  · intro j; fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;> simp [v, inv]
  · intro j; simp [ω]
  · intro j; simp [ω]
  · intro h
    have hcpow1 : ∀ z : ℂ, matrixCpow (1 : Matrix (Fin 2) (Fin 2) ℂ) z = 1 := fun z ↦ by
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosDef := Matrix.PosDef.one
      have heig : ∀ i, h1.isHermitian.eigenvalues i = 1 := fun i ↦ by
        have hspec := h1.isHermitian.spectral_theorem
        have hdiag :
            Matrix.diagonal (RCLike.ofReal ∘ h1.isHermitian.eigenvalues : Fin 2 → ℂ) = 1 := by
          calc Matrix.diagonal (RCLike.ofReal ∘ h1.isHermitian.eigenvalues : Fin 2 → ℂ)
              = Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ)
                  (star h1.isHermitian.eigenvectorUnitary)
                  (Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ)
                    h1.isHermitian.eigenvectorUnitary
                    (Matrix.diagonal
                      (RCLike.ofReal ∘ h1.isHermitian.eigenvalues : Fin 2 → ℂ))) := by
                  rw [← Unitary.conjStarAlgAut_mul_apply]; simp
            _ = Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ)
                  (star h1.isHermitian.eigenvectorUnitary) 1 := by rw [← hspec]
            _ = 1 := map_one _
        have hi := congrFun (congrFun hdiag i) i
        simpa [Matrix.diagonal_apply] using hi
      rw [matrixCpow_eq_of_posDef h1]
      simp [heig]
    have h0 := congrFun (congrFun (congrArg (fun ξ : AlickiTuple 2 (Fin 2) ↦ ξ.val 0) h) 0) 1
    simp [v, ω, inv, A, alickiPartial_apply, modularPower_def, hcpow1,
      Matrix.mul_apply, Matrix.single_apply] at h0
    norm_num at h0

private lemma operatorMean_apply_of_eig {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {Λ : ℝ → ℝ → ℝ}
    (hΛ : Matrix.IsOperatorMean Λ) {L R : E →ₗ[ℂ] E}
    (hL : L.IsPositive) (hR : R.IsPositive) {x : E} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hLx : L x = (a : ℂ) • x) (hRx : R x = (b : ℂ) • x) :
    LinearMap.operatorMean Λ L R x = ((Λ a b : ℝ) : ℂ) • x := by
  let hL_half := hL.isSymmetric.cfc Real.sqrt
  let hL_half_inv := hL.isSymmetric.cfc (fun t ↦ (Real.sqrt t)⁻¹)
  let M := hL_half_inv.comp (R.comp hL_half_inv)
  have hM_pos : M.IsPositive :=
    LinearMap.isPositive_cfc_conj hL hR (fun t ↦ (Real.sqrt t)⁻¹)
  have hhalf_x : hL_half x = ((Real.sqrt a : ℝ) : ℂ) • x :=
    hL.isSymmetric.cfc_apply_of_apply_eq_smul Real.sqrt hLx
  have hinv_x : hL_half_inv x = (((Real.sqrt a)⁻¹ : ℝ) : ℂ) • x :=
    hL.isSymmetric.cfc_apply_of_apply_eq_smul (fun t ↦ (Real.sqrt t)⁻¹) hLx
  have hMx : M x = ((b / a : ℝ) : ℂ) • x := by
    simp only [M, LinearMap.comp_apply, hinv_x, map_smul, hRx, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
    rw [div_eq_mul_inv]
    calc (Real.sqrt a)⁻¹ * b * (Real.sqrt a)⁻¹
        = b * ((Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹) := by ring
      _ = b * (Real.sqrt a * Real.sqrt a)⁻¹ := by rw [mul_inv]
      _ = b * a⁻¹ := by rw [hsq]
  rw [LinearMap.operatorMean_def Λ hL hR]
  simp only [LinearMap.comp_apply]
  change hL_half (hM_pos.isSymmetric.cfc (fun t ↦ Λ 1 t) (hL_half x)) = _
  rw [hhalf_x, LinearMap.map_smul (hM_pos.isSymmetric.cfc (fun t ↦ Λ 1 t)),
    hM_pos.isSymmetric.cfc_apply_of_apply_eq_smul (fun t ↦ Λ 1 t) hMx]
  simp only [map_smul, hhalf_x, smul_smul]
  congr 1
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul]
  congr 1
  calc Real.sqrt a * Λ 1 (b / a) * Real.sqrt a
      = (Real.sqrt a * Real.sqrt a) * Λ 1 (b / a) := by ring
    _ = a * Λ 1 (b / a) := by rw [Real.mul_self_sqrt ha.le]
    _ = Λ a b := (hΛ.mul_representingFun ha hb.le).symm

/-- Concrete $M_2(\mathbb{C})$ counterexample showing that for a non-symmetric operator mean
$\Lambda(s, t) = s$ and a non-self-adjoint matrix $A = E_{01}$, the argument order
$\Lambda(e^{\omega_j/2}L(\rho), e^{-\omega_j/2}R(\rho))$ printed in `lem:Alicki_fodc` (line 1027)
gives $2$ instead of $\Vert \partial A \Vert_{\Lambda, \rho}^2 = 4$ (whereas the swapped argument
order $\Lambda(e^{-\omega_j/2}R(\rho), e^{\omega_j/2}L(\rho))$ from line 1041 gives $4$). -/
theorem alicki_weightedNormSq_nonsymmetric_counterexample :
    ∃ (v : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ) (ω : Fin 1 → ℝ) (inv : Equiv.Perm (Fin 1))
      (hv_star : ∀ j, v (inv j) = (v j)ᴴ)
      (hω_neg : ∀ j, ω (inv j) = -ω j)
      (hmod : ∀ j, (1 : Matrix (Fin 2) (Fin 2) ℂ) * v j * (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
        ((Real.exp (-ω j) : ℝ) : ℂ) • v j)
      (Λ : ℝ → ℝ → ℝ)
      (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosDef) (A : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ j, inv (inv j) = j) ∧
      Matrix.IsOperatorMean Λ ∧
      (∀ j, v j ≠ 0) ∧
      (∀ j, normTrace (v j) = 0) ∧
      weightedNormSq (alickiSubFODC Matrix.PosDef.one v ω inv hv_star hω_neg hmod) Λ hρ
        ((alickiSubFODC Matrix.PosDef.one v ω inv hv_star hω_neg hmod).partialMap A) ≠
      ∑ j : Fin 1, (⟪(⟨v j * A - A * v j⟩ : HilbertSchmidt (Fin 2)),
        LinearMap.operatorMean Λ
          (((Real.exp (ω j / 2) : ℝ) : ℂ) • hsMulLeft ρ)
          (((Real.exp (-ω j / 2) : ℝ) : ℂ) • hsMulRight ρ)
          ⟨v j * A - A * v j⟩⟫_ℂ).re := by
  let v : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := ![Matrix.diagonal ![(1 : ℂ), -1]]
  let ω : Fin 1 → ℝ := 0
  let inv : Equiv.Perm (Fin 1) := 1
  have hinv : ∀ j, inv (inv j) = j := fun _ ↦ rfl
  have hv_star : ∀ j, v (inv j) = (v j)ᴴ := fun j ↦ by
    fin_cases j; ext i k; fin_cases i <;> fin_cases k <;> simp [v, inv]
  have hω_neg : ∀ j, ω (inv j) = -ω j := fun j ↦ by fin_cases j; simp [ω]
  have hmod : ∀ j, (1 : Matrix (Fin 2) (Fin 2) ℂ) * v j * (1 : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      ((Real.exp (-ω j) : ℝ) : ℂ) • v j := fun j ↦ by fin_cases j; simp [ω]
  let Λ : ℝ → ℝ → ℝ := fun s _ ↦ s
  have hΛ : Matrix.IsOperatorMean Λ := Matrix.isOperatorMean_leftTrivial
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 2]
  have hρ : ρ.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  refine ⟨v, ω, inv, hv_star, hω_neg, hmod, Λ, ρ, hρ, A, hinv, hΛ, ?_, ?_, ?_⟩
  · intro j; fin_cases j; intro h
    have := congrFun (congrFun h 0) 0; simp [v] at this
  · intro j; fin_cases j; simp [v, normTrace_def, Matrix.trace, Matrix.diag]
  · let Y : HilbertSchmidt (Fin 2) := ⟨Matrix.single 0 1 1⟩
    have hcomm : (⟨v 0 * A - A * v 0⟩ : HilbertSchmidt (Fin 2)) = (2 : ℂ) • Y := by
      apply HilbertSchmidt.ext
      ext i k; fin_cases i <;> fin_cases k <;>
        simp [Y, v, A, Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply]; norm_num
    have hLY : hsMulLeft ρ Y = ((1 : ℝ) : ℂ) • Y := by
      apply HilbertSchmidt.ext
      ext i k; fin_cases i <;> fin_cases k <;>
        simp [hsMulLeft, Y, ρ, Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply]
    have hRY : hsMulRight ρ Y = ((2 : ℝ) : ℂ) • Y := by
      apply HilbertSchmidt.ext
      ext i k; fin_cases i <;> fin_cases k <;>
        simp [hsMulRight, Y, ρ, Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply]
    have hL_op : LinearMap.operatorMean Λ
          (((Real.exp (-ω 0 / 2) : ℝ) : ℂ) • hsMulRight ρ)
          (((Real.exp (ω 0 / 2) : ℝ) : ℂ) • hsMulLeft ρ) Y = ((Λ 2 1 : ℝ) : ℂ) • Y := by
      have h0 : ω 0 = 0 := rfl
      simp only [h0, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one, one_smul]
      exact operatorMean_apply_of_eig hΛ (hsMulRight_isPositive hρ) (hsMulLeft_isPositive hρ)
        zero_lt_two zero_lt_one hRY hLY
    have hR_op : LinearMap.operatorMean Λ
          (((Real.exp (ω 0 / 2) : ℝ) : ℂ) • hsMulLeft ρ)
          (((Real.exp (-ω 0 / 2) : ℝ) : ℂ) • hsMulRight ρ) Y = ((Λ 1 2 : ℝ) : ℂ) • Y := by
      have h0 : ω 0 = 0 := rfl
      simp only [h0, neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one, one_smul]
      exact operatorMean_apply_of_eig hΛ (hsMulLeft_isPositive hρ) (hsMulRight_isPositive hρ)
        zero_lt_one zero_lt_two hLY hRY
    rw [alicki_weightedNormSq_eq_symm_arg Matrix.PosDef.one v ω inv hv_star hω_neg hmod
      hΛ hρ A]
    simp only [Fin.sum_univ_one, hcomm, map_smul, hL_op, hR_op]
    have hYY : ⟪Y, Y⟫_ℂ = (2 : ℂ)⁻¹ := by
      rw [hilbertSchmidt_inner_eq]
      simp [Y, normTrace_def, Matrix.trace, Matrix.diag, Matrix.single_apply]
    simp only [inner_smul_left, inner_smul_right]
    rw [hYY]
    simp only [Λ, Complex.ofReal_ofNat, Complex.ofReal_one]
    norm_num

/-- Non-vacuity witness on `Fin 2` for Alicki's conditions `(a)–(d)` with non-tracial density
state $\sigma = \mathrm{diag}(2/3, 4/3)$, nonzero modular frequencies
$\omega = (\log 2, -\log 2)$, Hermitian observable $A = E_{01} + E_{10}$, non-tracial state
$\rho = \mathrm{diag}(2, 3)$, and strictly positive logarithmic-mean gradient norm
$\Vert \partial A \Vert_{\Lambda_{\log}, \rho}^2 > 0$. -/
theorem alicki_weightedNormSq_nonvacuous :
    let σ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 / 3 : ℂ), 4 / 3]
    let v : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![Matrix.single 0 1 1, Matrix.single 1 0 1]
    let ω : Fin 2 → ℝ := ![Real.log 2, -Real.log 2]
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(0 : ℂ), 1], ![1, 0]]
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(2 : ℂ), 3]
    ∃ (hσ : σ.PosDef) (hρ : ρ.PosDef)
      (hv_ne : ∀ j, v j ≠ 0)
      (hv_orth : ∀ j k, j ≠ k → normTrace ((v j)ᴴ * v k) = 0)
      (hv_tr : ∀ j, normTrace (v j) = 0)
      (hv_star : ∀ j, ∃ j', (v j)ᴴ = v j')
      (hmod : ∀ j, σ * v j * σ⁻¹ = ((Real.exp (-ω j) : ℝ) : ℂ) • v j),
      normTrace σ = 1 ∧ (∀ c : ℂ, σ ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ω ≠ 0 ∧ A.IsHermitian ∧
      let C := alickiFullFODC_of_alicki hσ v ω hv_ne hv_orth hv_tr hv_star hmod
      0 < weightedNormSq C Real.logMeanExt hρ (C.partialMap A) ∧
      weightedNormSq C Real.logMeanExt hρ (C.partialMap A) =
        ∑ j : Fin 2, (⟪(⟨v j * A - A * v j⟩ : HilbertSchmidt (Fin 2)),
          LinearMap.operatorMean Real.logMeanExt
            (((Real.exp (ω j / 2) : ℝ) : ℂ) • hsMulLeft ρ)
            (((Real.exp (-ω j / 2) : ℝ) : ℂ) • hsMulRight ρ)
            ⟨v j * A - A * v j⟩⟫_ℂ).re := by
  intro σ v ω A ρ
  have hσ : σ.PosDef := (Matrix.posDef_diagonal_iff).mpr fun i ↦ by fin_cases i <;> norm_num
  have hρ : ρ.PosDef := (Matrix.posDef_diagonal_iff).mpr fun i ↦ by fin_cases i <;> norm_num
  have hv_ne : ∀ j, v j ≠ 0 := fun j h ↦ by
    fin_cases j
    · have := congrFun (congrFun h 0) 1; simp [v] at this
    · have := congrFun (congrFun h 1) 0; simp [v] at this
  have hv_orth : ∀ j k, j ≠ k → normTrace ((v j)ᴴ * v k) = 0 := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> simp_all [v, normTrace_def, Matrix.trace, Matrix.diag]
  have hv_tr : ∀ j, normTrace (v j) = 0 := fun j ↦ by
    fin_cases j <;> simp [v, normTrace_def, Matrix.trace, Matrix.diag]
  have hv_star : ∀ j, ∃ j', (v j)ᴴ = v j' := fun j ↦ by
    fin_cases j
    · exact ⟨1, by ext i k; fin_cases i <;> fin_cases k <;> simp [v]⟩
    · exact ⟨0, by ext i k; fin_cases i <;> fin_cases k <;> simp [v]⟩
  have hσ_inv : σ⁻¹ = Matrix.diagonal ![(3 / 2 : ℂ), 3 / 4] := Matrix.inv_eq_right_inv <| by
    ext i k; fin_cases i <;> fin_cases k <;>
      simp [σ, Matrix.mul_apply, Fin.sum_univ_two]
  have hmod : ∀ j, σ * v j * σ⁻¹ = ((Real.exp (-ω j) : ℝ) : ℂ) • v j := fun j ↦ by
    have h0 : ((Real.exp (-ω 0) : ℝ) : ℂ) = 1 / 2 := by
      rw [show ω 0 = Real.log 2 from rfl, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have h1 : ((Real.exp (-ω 1) : ℝ) : ℂ) = 2 := by
      rw [show ω 1 = -Real.log 2 from rfl, neg_neg, Real.exp_log (by norm_num)]; norm_num
    fin_cases j
    · change σ * v 0 * σ⁻¹ = ((Real.exp (-ω 0) : ℝ) : ℂ) • v 0; rw [h0]
      ext i k; (fin_cases i <;> fin_cases k <;>
        simp [σ, hσ_inv, v, Matrix.mul_apply, Fin.sum_univ_two]); norm_num
    · change σ * v 1 * σ⁻¹ = ((Real.exp (-ω 1) : ℝ) : ℂ) • v 1; rw [h1]
      ext i k; (fin_cases i <;> fin_cases k <;>
        simp [σ, hσ_inv, v, Matrix.mul_apply, Fin.sum_univ_two]); norm_num
  refine ⟨hσ, hρ, hv_ne, hv_orth, hv_tr, hv_star, hmod, ?_, ?_, ?_, ?_, ?_⟩
  · simp [σ, normTrace_def, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
  · intro c hc
    have h0 : (2 / 3 : ℂ) = c := by simpa [σ] using congrFun (congrFun hc 0) 0
    have h1 : (4 / 3 : ℂ) = c := by simpa [σ] using congrFun (congrFun hc 1) 1
    rw [← h0] at h1; norm_num at h1
  · intro h; have h0 := congrFun h 0; simp only [ω, Pi.zero_apply, Matrix.cons_val_zero] at h0
    exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' h0
  · ext i k; fin_cases i <;> fin_cases k <;> simp [A]
  · let C := alickiFullFODC_of_alicki hσ v ω hv_ne hv_orth hv_tr hv_star hmod
    have hA : A.IsHermitian := by ext i k; fin_cases i <;> fin_cases k <;> simp [A]
    have heq := alicki_weightedNormSq_eq_of_alicki hσ v ω hv_ne hv_orth hv_tr hv_star hmod C
      Matrix.isOperatorMean_logMeanExt hρ A (Or.inr hA)
    let lam := hρ.isHermitian.eigenvalues
    let φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin 2) (Fin 2) ℂ)
      (star hρ.isHermitian.eigenvectorUnitary)
    let f : Fin 2 → Fin 2 → Fin 2 → ℝ := fun j p q ↦
      (2 : ℝ)⁻¹ * Complex.normSq (φ (v j * A - A * v j) p q) *
        Real.logMeanExt (Real.exp (ω j / 2) * lam p) (Real.exp (-ω j / 2) * lam q)
    have hf_nn : ∀ j p q, 0 ≤ f j p q := fun j p q ↦
      mul_nonneg (mul_nonneg (by positivity) (Complex.normSq_nonneg _))
        (Real.logMeanExt_nonneg _ _)
    have hcomm0 : v 0 * A - A * v 0 ≠ 0 := fun h ↦ by
      have h00 := congrFun (congrFun h 0) 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_two] at h00
      simp [v, A] at h00
    have hM0 : φ (v 0 * A - A * v 0) ≠ 0 := fun h ↦ hcomm0 (φ.map_eq_zero_iff.mp h)
    obtain ⟨p₀, q₀, hne⟩ : ∃ p₀ q₀ : Fin 2, φ (v 0 * A - A * v 0) p₀ q₀ ≠ 0 := by
      by_contra h; push Not at h; exact hM0 (Matrix.ext fun p q ↦ h p q)
    have hpos : 0 < f 0 p₀ q₀ :=
      mul_pos (mul_pos (by norm_num) (Complex.normSq_pos.mpr hne))
        (Real.logMeanExt_pos (mul_pos (Real.exp_pos _) (hρ.eigenvalues_pos p₀))
          (mul_pos (Real.exp_pos _) (hρ.eigenvalues_pos q₀)))
    have hterm_eq : ∀ j : Fin 2,
        (⟪(⟨v j * A - A * v j⟩ : HilbertSchmidt (Fin 2)),
          LinearMap.operatorMean Real.logMeanExt
            (((Real.exp (ω j / 2) : ℝ) : ℂ) • hsMulLeft ρ)
            (((Real.exp (-ω j / 2) : ℝ) : ℂ) • hsMulRight ρ)
            ⟨v j * A - A * v j⟩⟫_ℂ).re = ∑ p : Fin 2, ∑ q : Fin 2, f j p q := fun j ↦
      inner_operatorMean_hsMul_eq Matrix.isOperatorMean_logMeanExt hρ
        (Real.exp_pos _) (Real.exp_pos _) (v j * A - A * v j)
    refine ⟨?_, heq⟩
    rw [heq]; simp_rw [hterm_eq]
    exact Finset.sum_pos' (fun j _ ↦ Finset.sum_nonneg fun p _ ↦
        Finset.sum_nonneg fun q _ ↦ hf_nn j p q)
      ⟨0, Finset.mem_univ 0, Finset.sum_pos' (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hf_nn 0 p q)
        ⟨p₀, Finset.mem_univ p₀, Finset.sum_pos' (fun q _ ↦ hf_nn 0 p₀ q)
          ⟨q₀, Finset.mem_univ q₀, hpos⟩⟩⟩

end AlickiCounterexamples

end QuantumMarkovSemigroup

end Papers.arxiv_2401_05179
