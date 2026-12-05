module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florentin Münch, Melchior Wirth, Haonan Zhang, "Intertwining Curvature Bounds for Graphs and
Quantum Markov Semigroups", arXiv:2401.05179 (v1), https://arxiv.org/abs/2401.05179v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2401_05179.QMS.AlickiGenerator

import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Alicki First-Order Differential Calculus

Constructs the Hilbert $C^*$-bimodule `AlickiTuple d ι` ($M_n(\mathbb{C})^d$) and the Alicki
first-order differential calculus $(F, (V_t), \mathcal{J}, \partial)$ (`lem:Alicki_fodc`, first
part):
- `QuantumMarkovSemigroup.alickiSubFODC`: valid for any Alicki jump family without linear
  independence on the generated sub-bimodule `alickiSubmodule`.
- `QuantumMarkovSemigroup.alickiFullFODC`: valid on the full space `AlickiTuple d ι` whenever
  `{1, v_0, ..., v_{d-1}}` is linearly independent (in particular, under Alicki's orthogonality and
  tracelessness conditions).

## Main declarations

- `QuantumMarkovSemigroup.AlickiTuple`,
  `QuantumMarkovSemigroup.HilbertCStarBimodule.exists_bimoduleEquiv_alickiTuple`,
  `QuantumMarkovSemigroup.alickiPartial`, `QuantumMarkovSemigroup.alickiV`,
  `QuantumMarkovSemigroup.alickiJ`: bimodule carrier, representation theorem, and differential
  calculus operations.
- `QuantumMarkovSemigroup.alickiSubmodule`, `QuantumMarkovSemigroup.alickiSubFODC`:
  submodule first-order differential calculus for `alickiGenerator v ω`.
- `QuantumMarkovSemigroup.linearIndependent_option_of_alicki`,
  `QuantumMarkovSemigroup.alickiInvOfOrth`, `QuantumMarkovSemigroup.alicki_omega_neg_of_mod`,
  `QuantumMarkovSemigroup.alickiFullFODC`, `QuantumMarkovSemigroup.alickiFullFODC_of_alicki`:
  canonical involution, frequency antisymmetry, and full-space calculus on `AlickiTuple d ι`.

## Source correspondence

Formalizes `Draft_2024_01_09_f.tex`, Section 3 (line 959 and lines
1022–1031): the finite-dimensional Hilbert $C^*$-bimodule representation theorem and the first part
of `lem:Alicki_fodc`.

## Formalization notes

* `Draft_2024_01_09_f.tex`, Lemma `lem:Alicki_fodc` (line 1023, arXiv:2401.05179v1): the paper
  writes $(\mathcal{J}\xi)_j = \sigma^{1/2}\xi_{j^*}^*\sigma^{-1/2}$, omitting the minus sign
  required by $\partial(\sigma^{1/2}A^*\sigma^{-1/2}) = \mathcal{J}\partial(A)$; `alickiJ` uses
  the corrected sign $-\sigma^{1/2}\xi_{j^*}^*\sigma^{-1/2}$ (see `AlickiWeighted.lean` for a
  concrete `Fin 2` counterexample).
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder Matrix InnerProductSpace

namespace Papers.arxiv_2401_05179

namespace QuantumMarkovSemigroup

/-- Auxiliary tuple wrapper over `Fin d → Matrix ι ι ℂ` carrying the Hilbert $C^*$-bimodule
structure and Hilbert-Schmidt inner product without polluting global matrix/function instances. -/
@[ext] structure AlickiTuple (d : ℕ) (ι : Type*) where
  /-- Component matrices indexed by `j : Fin d`. -/
  val : Fin d → Matrix ι ι ℂ

@[ext] lemma alickiTuple_ext {d : ℕ} {ι : Type*} {ξ η : AlickiTuple d ι}
    (h : ∀ j, ξ.val j = η.val j) : ξ = η := AlickiTuple.ext (funext h)

noncomputable instance instAddCommGroupAlickiTuple (d : ℕ) (ι : Type*) :
    AddCommGroup (AlickiTuple d ι) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc x y z := by cases x; cases y; cases z; exact congrArg AlickiTuple.mk (add_assoc _ _ _)
  zero_add x := by cases x; exact congrArg AlickiTuple.mk (zero_add _)
  add_zero x := by cases x; exact congrArg AlickiTuple.mk (add_zero _)
  nsmul_zero x := by cases x; exact congrArg AlickiTuple.mk (zero_nsmul _)
  nsmul_succ n x := by cases x; exact congrArg AlickiTuple.mk (succ_nsmul _ _)
  zsmul_zero' x := by cases x; exact congrArg AlickiTuple.mk (zero_zsmul _)
  zsmul_succ' n x := by
    cases x; refine congrArg AlickiTuple.mk ?_
    change ((n + 1 : ℕ) : ℤ) • _ = (n : ℤ) • _ + _
    push_cast; rw [add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    cases x; refine congrArg AlickiTuple.mk ?_
    change Int.negSucc n • _ = -(((n + 1 : ℕ) : ℤ) • _)
    rw [negSucc_zsmul, natCast_zsmul]
  add_comm x y := by cases x; cases y; exact congrArg AlickiTuple.mk (add_comm _ _)
  sub_eq_add_neg x y := by cases x; cases y; exact congrArg AlickiTuple.mk (sub_eq_add_neg _ _)
  neg_add_cancel x := by cases x; exact congrArg AlickiTuple.mk (neg_add_cancel _)

noncomputable instance instModuleAlickiTuple (d : ℕ) (ι : Type*) :
    Module ℂ (AlickiTuple d ι) where
  smul c x := ⟨c • x.val⟩
  one_smul x := by cases x; exact congrArg AlickiTuple.mk (one_smul _ _)
  mul_smul a b x := by cases x; exact congrArg AlickiTuple.mk (mul_smul _ _ _)
  smul_zero a := congrArg AlickiTuple.mk (smul_zero _)
  smul_add a x y := by cases x; cases y; exact congrArg AlickiTuple.mk (smul_add _ _ _)
  add_smul a b x := by cases x; exact congrArg AlickiTuple.mk (add_smul _ _ _)
  zero_smul x := by cases x; exact congrArg AlickiTuple.mk (zero_smul ℂ _)

/-- Canonical `ℂ`-linear equivalence `AlickiTuple d ι ≃ₗ[ℂ] (Fin d → Matrix ι ι ℂ)`. -/
def alickiTupleEquiv (d : ℕ) (ι : Type*) : AlickiTuple d ι ≃ₗ[ℂ] (Fin d → Matrix ι ι ℂ) where
  toFun := AlickiTuple.val
  invFun := AlickiTuple.mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

noncomputable instance instFiniteDimensionalAlickiTuple (d : ℕ) (ι : Type*) [Finite ι] :
    FiniteDimensional ℂ (AlickiTuple d ι) :=
  Module.Finite.equiv (alickiTupleEquiv d ι).symm

@[simp] lemma alickiTuple_zero_val {d : ℕ} {ι : Type*} (j : Fin d) :
    (0 : AlickiTuple d ι).val j = 0 := rfl
@[simp] lemma alickiTuple_add_val {d : ℕ} {ι : Type*} (ξ η : AlickiTuple d ι) (j : Fin d) :
    (ξ + η).val j = ξ.val j + η.val j := rfl
@[simp] lemma alickiTuple_smul_val {d : ℕ} {ι : Type*} (c : ℂ) (ξ : AlickiTuple d ι) (j : Fin d) :
    (c • ξ).val j = c • ξ.val j := rfl

section AlickiBimodule

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable instance instHilbertCStarBimoduleAlickiTuple [Nonempty ι] (d : ℕ) :
    HilbertCStarBimodule ι (AlickiTuple d ι) where
  leftAct A ξ := ⟨fun j ↦ A * ξ.val j⟩
  rightAct ξ B := ⟨fun j ↦ ξ.val j * B⟩
  leftAct_add_left _ _ _ := by ext j i k; simp [add_mul]
  leftAct_add_right _ _ _ := by ext j i k; simp [mul_add]
  leftAct_one _ := by ext j i k; simp
  leftAct_mul _ _ _ := by ext j i k; simp [Matrix.mul_assoc]
  leftAct_smul_left _ _ _ := by ext j i k; simp
  leftAct_smul_right _ _ _ := by ext j i k; simp
  rightAct_add_left _ _ _ := by ext j i k; simp [add_mul]
  rightAct_add_right _ _ _ := by ext j i k; simp [mul_add]
  rightAct_one _ := by ext j i k; simp
  rightAct_mul _ _ _ := by ext j i k; simp [Matrix.mul_assoc]
  rightAct_smul_left _ _ _ := by ext j i k; simp
  rightAct_smul_right _ _ _ := by ext j i k; simp
  bimod_assoc _ _ _ := by ext j i k; simp [Matrix.mul_assoc]
  modInner ξ η := ∑ j : Fin d, (ξ.val j)ᴴ * η.val j
  modInner_add_left _ _ _ := by
    simp only [alickiTuple_add_val, Matrix.conjTranspose_add, add_mul, Finset.sum_add_distrib]
  modInner_add_right _ _ _ := by
    simp only [alickiTuple_add_val, mul_add, Finset.sum_add_distrib]
  modInner_smul_left _ _ _ := by
    simp only [alickiTuple_smul_val, Matrix.conjTranspose_smul, Matrix.smul_mul, Finset.smul_sum]
  modInner_smul_right _ _ _ := by
    simp only [alickiTuple_smul_val, Matrix.mul_smul, Finset.smul_sum]
  modInner_bimod ξ A η B := by
    change ∑ j : Fin d, (ξ.val j)ᴴ * (A * η.val j * B) =
      (∑ j : Fin d, (Aᴴ * ξ.val j)ᴴ * η.val j) * B
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      Finset.sum_mul]
  modInner_self_posSemidef ξ :=
    Matrix.posSemidef_sum Finset.univ fun j _ ↦ Matrix.posSemidef_conjTranspose_mul_self (ξ.val j)
  modInner_self_eq_zero_iff ξ := by
    refine ⟨fun h ↦ alickiTuple_ext fun j ↦ ?_, fun h ↦ by subst h; simp⟩
    have htr : normTrace (∑ k : Fin d, (ξ.val k)ᴴ * ξ.val k) = 0 := by rw [h, normTrace_zero]
    rw [normTrace_sum] at htr
    have hj_nn : ∀ k ∈ Finset.univ, 0 ≤ normTrace ((ξ.val k)ᴴ * ξ.val k) := fun k _ ↦
      normTrace_posSemidef_nonneg (Matrix.posSemidef_conjTranspose_mul_self (ξ.val k))
    have hre_sum : ∑ k : Fin d, (normTrace ((ξ.val k)ᴴ * ξ.val k)).re = 0 := by
      have h0 := congrArg Complex.re htr; simpa [Complex.re_sum] using h0
    have hj0 : normTrace ((ξ.val j)ᴴ * ξ.val j) = 0 := by
      have hre0 : (normTrace ((ξ.val j)ᴴ * ξ.val j)).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k hk ↦ (Complex.nonneg_iff.mp (hj_nn k hk)).1)).mp
          hre_sum j (Finset.mem_univ j)
      have him0 : (normTrace ((ξ.val j)ᴴ * ξ.val j)).im = 0 :=
        (Complex.nonneg_iff.mp (hj_nn j (Finset.mem_univ j))).2.symm
      exact Complex.ext hre0 him0
    exact normTrace_conjTranspose_mul_self_eq_zero_iff.mp hj0

@[simp] lemma alickiTuple_leftAct_val [Nonempty ι] {d : ℕ} (A : Matrix ι ι ℂ)
    (ξ : AlickiTuple d ι) (j : Fin d) :
    (HilbertCStarBimodule.leftAct A ξ).val j = A * ξ.val j := rfl

@[simp] lemma alickiTuple_rightAct_val [Nonempty ι] {d : ℕ} (ξ : AlickiTuple d ι)
    (B : Matrix ι ι ℂ) (j : Fin d) :
    (HilbertCStarBimodule.rightAct ξ B).val j = ξ.val j * B := rfl

@[simp] lemma alickiTuple_modInner [Nonempty ι] {d : ℕ} (ξ η : AlickiTuple d ι) :
    HilbertCStarBimodule.modInner ξ η = ∑ j : Fin d, (ξ.val j)ᴴ * η.val j := rfl

end AlickiBimodule

section BimoduleRepresentation

private def bimodCorner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Type*) [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [HilbertCStarBimodule ι F] (i₀ : ι) : Submodule ℂ F where
  carrier := {v : F |
    HilbertCStarBimodule.leftAct (Matrix.single i₀ i₀ (1 : ℂ)) v = v ∧
      HilbertCStarBimodule.rightAct v (Matrix.single i₀ i₀ (1 : ℂ)) = v}
  zero_mem' := by simp
  add_mem' {u v} hu hv := ⟨by rw [HilbertCStarBimodule.leftAct_add_right, hu.1, hv.1],
    by rw [HilbertCStarBimodule.rightAct_add_left, hu.2, hv.2]⟩
  smul_mem' c {v} hv := ⟨by rw [HilbertCStarBimodule.leftAct_smul_right, hv.1],
    by rw [HilbertCStarBimodule.rightAct_smul_left, hv.2]⟩

private lemma bimodCorner_modInner_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [HilbertCStarBimodule ι F] {i₀ : ι} (u v : bimodCorner F i₀) :
    HilbertCStarBimodule.modInner (u : F) (v : F) =
      Matrix.single i₀ i₀ (HilbertCStarBimodule.modInner (u : F) (v : F) i₀ i₀) := by
  have hsingleH : (Matrix.single i₀ i₀ (1 : ℂ))ᴴ = Matrix.single i₀ i₀ (1 : ℂ) := by
    simp [Matrix.conjTranspose_single]
  have hmul : Matrix.single i₀ i₀ (1 : ℂ) * HilbertCStarBimodule.modInner (u : F) (v : F) *
      Matrix.single i₀ i₀ (1 : ℂ) = HilbertCStarBimodule.modInner (u : F) (v : F) := by
    calc Matrix.single i₀ i₀ (1 : ℂ) * HilbertCStarBimodule.modInner (u : F) (v : F) *
          Matrix.single i₀ i₀ (1 : ℂ)
        = (Matrix.single i₀ i₀ (1 : ℂ))ᴴ * HilbertCStarBimodule.modInner (u : F) (v : F) *
            Matrix.single i₀ i₀ (1 : ℂ) := by rw [hsingleH]
      _ = HilbertCStarBimodule.modInner
            (HilbertCStarBimodule.rightAct (u : F) (Matrix.single i₀ i₀ (1 : ℂ))) (v : F) *
            Matrix.single i₀ i₀ (1 : ℂ) := by rw [modInner_rightAct_left]
      _ = HilbertCStarBimodule.modInner (u : F) (v : F) * Matrix.single i₀ i₀ (1 : ℂ) := by
            rw [u.2.2]
      _ = HilbertCStarBimodule.modInner (u : F)
            (HilbertCStarBimodule.rightAct (v : F) (Matrix.single i₀ i₀ (1 : ℂ))) := by
            rw [← modInner_rightAct_right]
      _ = HilbertCStarBimodule.modInner (u : F) (v : F) := by rw [v.2.2]
  conv_lhs => rw [← hmul, Matrix.single_mul_mul_single, one_mul, mul_one]

@[instance_reducible]
private noncomputable def bimodCornerCore {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Type*) [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [HilbertCStarBimodule ι F] (i₀ : ι) :
    InnerProductSpace.Core ℂ (bimodCorner F i₀) where
  inner u v := (2 : ℂ) * HilbertCStarBimodule.modInner (u : F) (v : F) i₀ i₀
  conj_inner_symm u v := by
    change star ((2 : ℂ) * HilbertCStarBimodule.modInner (v : F) (u : F) i₀ i₀) =
      (2 : ℂ) * HilbertCStarBimodule.modInner (u : F) (v : F) i₀ i₀
    have h := congrFun (congrFun (modInner_conjTranspose (v : F) (u : F)) i₀) i₀
    simp only [Matrix.conjTranspose_apply] at h
    rw [star_mul, h, mul_comm, Complex.star_def, Complex.conj_ofNat]
  re_inner_nonneg u := by
    change 0 ≤ ((2 : ℂ) * HilbertCStarBimodule.modInner (u : F) (u : F) i₀ i₀).re
    have hnn := Complex.nonneg_iff.mp
      ((HilbertCStarBimodule.modInner_self_posSemidef (u : F)).diag_nonneg (i := i₀))
    have him0 : (HilbertCStarBimodule.modInner (u : F) (u : F) i₀ i₀).im = 0 := hnn.2.symm
    rw [Complex.mul_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, him0, mul_zero, sub_zero]
    exact mul_nonneg (by positivity) hnn.1
  definite u hu := by
    have hu' : (2 : ℂ) * HilbertCStarBimodule.modInner (u : F) (u : F) i₀ i₀ = 0 := hu
    have h0 : HilbertCStarBimodule.modInner (u : F) (u : F) i₀ i₀ = 0 :=
      (mul_eq_zero.mp hu').resolve_left two_ne_zero
    have hmat : HilbertCStarBimodule.modInner (u : F) (u : F) = 0 := by
      rw [bimodCorner_modInner_eq u u, h0, Matrix.single_zero]
    exact Subtype.ext ((HilbertCStarBimodule.modInner_self_eq_zero_iff (u : F)).mp hmat)
  add_left u₁ u₂ v := by
    change (2 : ℂ) * HilbertCStarBimodule.modInner ((u₁ : F) + (u₂ : F)) (v : F) i₀ i₀ = _
    rw [HilbertCStarBimodule.modInner_add_left, Matrix.add_apply, mul_add]
  smul_left u v c := by
    change (2 : ℂ) * HilbertCStarBimodule.modInner (c • (u : F)) (v : F) i₀ i₀ = _
    rw [HilbertCStarBimodule.modInner_smul_left, Matrix.smul_apply, smul_eq_mul]
    change (2 : ℂ) * (star c * HilbertCStarBimodule.modInner (u : F) (v : F) i₀ i₀) =
      star c * ((2 : ℂ) * HilbertCStarBimodule.modInner (u : F) (v : F) i₀ i₀)
    ring

private lemma matrix_mul_single_col {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (p i₀ : ι) :
    A * Matrix.single p i₀ (1 : ℂ) = ∑ r : ι, A r p • Matrix.single r i₀ (1 : ℂ) := by
  ext a b; rw [Matrix.sum_apply]
  by_cases hb : b = i₀
  · subst hb; rw [Matrix.mul_single_apply_same, mul_one, Finset.sum_eq_single a]
    · simp
    · intro r _ hra; simp [hra]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · rw [Matrix.mul_single_apply_of_ne (1 : ℂ) p i₀ a b hb]
    exact (Finset.sum_eq_zero fun r _ ↦ by simp [Ne.symm hb]).symm

private lemma matrix_single_row_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ q : ι) (B : Matrix ι ι ℂ) :
    Matrix.single i₀ q (1 : ℂ) * B = ∑ s : ι, B q s • Matrix.single i₀ s (1 : ℂ) := by
  ext a b; rw [Matrix.sum_apply]
  by_cases ha : a = i₀
  · subst ha; rw [Matrix.single_mul_apply_same, one_mul, Finset.sum_eq_single b]
    · simp
    · intro s _ hsb; simp [hsb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · rw [Matrix.single_mul_apply_of_ne (1 : ℂ) i₀ q a b ha]
    exact (Finset.sum_eq_zero fun s _ ↦ by simp [Ne.symm ha]).symm

private lemma bimodAtom_leftAct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [HilbertCStarBimodule ι F] (i₀ : ι) (e₀ : F) (A M : Matrix ι ι ℂ) :
    (∑ p : ι, ∑ q : ι, (A * M) p q •
      HilbertCStarBimodule.rightAct
        (HilbertCStarBimodule.leftAct (Matrix.single p i₀ (1 : ℂ)) e₀)
        (Matrix.single i₀ q (1 : ℂ))) =
    HilbertCStarBimodule.leftAct A
      (∑ p : ι, ∑ q : ι, M p q •
        HilbertCStarBimodule.rightAct
          (HilbertCStarBimodule.leftAct (Matrix.single p i₀ (1 : ℂ)) e₀)
          (Matrix.single i₀ q (1 : ℂ))) := by
  let atom : ι → ι → F := fun p q ↦ HilbertCStarBimodule.rightAct
    (HilbertCStarBimodule.leftAct (Matrix.single p i₀ (1 : ℂ)) e₀) (Matrix.single i₀ q (1 : ℂ))
  change (∑ p : ι, ∑ q : ι, (A * M) p q • atom p q) =
    HilbertCStarBimodule.leftAct A (∑ p : ι, ∑ q : ι, M p q • atom p q)
  rw [leftAct_sum_right]
  have hrhs : (∑ p : ι, HilbertCStarBimodule.leftAct A (∑ q : ι, M p q • atom p q)) =
      ∑ p : ι, ∑ q : ι, M p q • ∑ r : ι, A r p • atom r q := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [leftAct_sum_right]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [HilbertCStarBimodule.leftAct_smul_right]; congr 1
    dsimp [atom]; rw [← HilbertCStarBimodule.bimod_assoc, ← HilbertCStarBimodule.leftAct_mul,
      matrix_mul_single_col A p i₀, leftAct_sum_left, rightAct_sum_left]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [HilbertCStarBimodule.leftAct_smul_left, HilbertCStarBimodule.rightAct_smul_left]
  rw [hrhs]
  have hswap : (∑ p : ι, ∑ q : ι, M p q • ∑ r : ι, A r p • atom r q) =
      ∑ q : ι, ∑ r : ι, (∑ p : ι, A r p * M p q) • atom r q := by
    simp_rw [Finset.smul_sum, smul_smul, mul_comm (M _ _)]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_smul.symm
  rw [hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_; rw [Matrix.mul_apply]

private lemma bimodAtom_rightAct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [HilbertCStarBimodule ι F] (i₀ : ι) (e₀ : F) (M B : Matrix ι ι ℂ) :
    (∑ p : ι, ∑ q : ι, (M * B) p q •
      HilbertCStarBimodule.rightAct
        (HilbertCStarBimodule.leftAct (Matrix.single p i₀ (1 : ℂ)) e₀)
        (Matrix.single i₀ q (1 : ℂ))) =
    HilbertCStarBimodule.rightAct
      (∑ p : ι, ∑ q : ι, M p q •
        HilbertCStarBimodule.rightAct
          (HilbertCStarBimodule.leftAct (Matrix.single p i₀ (1 : ℂ)) e₀)
          (Matrix.single i₀ q (1 : ℂ))) B := by
  let atom : ι → ι → F := fun p q ↦ HilbertCStarBimodule.rightAct
    (HilbertCStarBimodule.leftAct (Matrix.single p i₀ (1 : ℂ)) e₀) (Matrix.single i₀ q (1 : ℂ))
  change (∑ p : ι, ∑ q : ι, (M * B) p q • atom p q) =
    HilbertCStarBimodule.rightAct (∑ p : ι, ∑ q : ι, M p q • atom p q) B
  rw [rightAct_sum_left]; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [rightAct_sum_left]
  have hrhs : (∑ q : ι, HilbertCStarBimodule.rightAct (M p q • atom p q) B) =
      ∑ q : ι, M p q • ∑ s : ι, B q s • atom p s := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [HilbertCStarBimodule.rightAct_smul_left]; congr 1
    dsimp [atom]; rw [← HilbertCStarBimodule.rightAct_mul, matrix_single_row_mul i₀ q B,
      rightAct_sum_right]
    refine Finset.sum_congr rfl fun s _ ↦ HilbertCStarBimodule.rightAct_smul_right _ _ _
  rw [hrhs]
  have hswap : (∑ q : ι, M p q • ∑ s : ι, B q s • atom p s) =
      ∑ s : ι, ∑ q : ι, (M p q * B q s) • atom p s := by
    simp_rw [Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_smul]

private lemma bimodAtom_sum_modInner {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [HilbertCStarBimodule ι F] (i₀ : ι) {d : ℕ} (e : Fin d → bimodCorner F i₀)
    (he : ∀ j k : Fin d,
      HilbertCStarBimodule.modInner (e j : F) (e k : F) =
        if j = k then (1 / 2 : ℂ) • Matrix.single i₀ i₀ (1 : ℂ) else 0)
    (A B : AlickiTuple d ι) :
    HilbertCStarBimodule.modInner
      (∑ j : Fin d, ∑ p : ι, ∑ q : ι, A.val j p q •
        HilbertCStarBimodule.rightAct
          (HilbertCStarBimodule.leftAct (Matrix.single p i₀ (1 : ℂ)) (e j : F))
          (Matrix.single i₀ q (1 : ℂ)))
      (∑ k : Fin d, ∑ r : ι, ∑ s : ι, B.val k r s •
        HilbertCStarBimodule.rightAct
          (HilbertCStarBimodule.leftAct (Matrix.single r i₀ (1 : ℂ)) (e k : F))
          (Matrix.single i₀ s (1 : ℂ))) =
      (1 / 2 : ℂ) • HilbertCStarBimodule.modInner A B := by
  let atom : Fin d → ι → ι → F := fun j p q ↦ HilbertCStarBimodule.rightAct
    (HilbertCStarBimodule.leftAct (Matrix.single p i₀ (1 : ℂ)) (e j : F))
      (Matrix.single i₀ q (1 : ℂ))
  have hatom : ∀ (j k : Fin d) (p q r s : ι),
      HilbertCStarBimodule.modInner (atom j p q) (atom k r s) =
        if j = k ∧ p = r then (1 / 2 : ℂ) • Matrix.single q s (1 : ℂ) else 0 := by
    intro j k p q r s; dsimp [atom]
    rw [modInner_rightAct_right, modInner_rightAct_left, modInner_leftAct_right,
      ← HilbertCStarBimodule.leftAct_mul, Matrix.conjTranspose_single, star_one,
      Matrix.conjTranspose_single, star_one]
    by_cases hpr : p = r
    · subst hpr
      rw [Matrix.single_mul_single_same, one_mul, (e j).2.1, he j k]
      by_cases hjk : j = k
      · subst hjk
        rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h ⟨rfl, rfl⟩).elim),
          Matrix.mul_smul, Matrix.smul_mul, Matrix.single_mul_single_same,
          Matrix.single_mul_single_same, one_mul, mul_one]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hjk h.1).elim), Matrix.mul_zero, Matrix.zero_mul]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hpr),
        ite_eq_right_iff.mpr (fun h ↦ (hpr h.2).elim),
        leftAct_zero_left, modInner_zero_left, Matrix.mul_zero, Matrix.zero_mul]
  change HilbertCStarBimodule.modInner
      (∑ j : Fin d, ∑ p : ι, ∑ q : ι, A.val j p q • atom j p q)
      (∑ k : Fin d, ∑ r : ι, ∑ s : ι, B.val k r s • atom k r s) =
    (1 / 2 : ℂ) • HilbertCStarBimodule.modInner A B
  simp_rw [modInner_sum_left, modInner_sum_right, HilbertCStarBimodule.modInner_smul_left,
    HilbertCStarBimodule.modInner_smul_right, hatom]
  ext a b
  rw [alickiTuple_modInner, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hsum_single : ∀ (j : Fin d) (p q : ι) (k : Fin d) (r : ι),
      (∑ s : ι, (star (A.val j p q) • B.val k r s •
        (if j = k ∧ p = r then (1 / 2 : ℂ) • Matrix.single q s (1 : ℂ) else 0)) a b) =
        if j = k ∧ p = r ∧ q = a then
          (1 / 2 : ℂ) * (star (A.val j p q) * B.val k r b)
        else 0 := by
    intro j p q k r
    by_cases h : j = k ∧ p = r ∧ q = a
    · rcases h with ⟨rfl, rfl, rfl⟩
      rw [ite_eq_left_iff.mpr (fun h' ↦ (h' ⟨rfl, rfl, rfl⟩).elim),
        Finset.sum_eq_single b (fun s _ hsb ↦ by simp [hsb])
          (fun hb ↦ absurd (Finset.mem_univ b) hb)]
      simp; ring
    · rw [ite_eq_right_iff.mpr (fun h' ↦ (h h').elim)]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hjk : j = k <;> by_cases hpr : p = r <;> by_cases hqa : q = a
      · exact False.elim (h ⟨hjk, hpr, hqa⟩)
      · simp [hjk, hpr, hqa]
      · simp [hjk, hpr]
      · simp [hjk, hpr]
      · simp [hjk]
      · simp [hjk]
      · simp [hjk]
      · simp [hjk]
  simp_rw [Matrix.sum_apply, hsum_single]
  have hsum_qrk : ∀ (j : Fin d) (p : ι),
      (∑ q : ι, ∑ k : Fin d, ∑ r : ι, if j = k ∧ p = r ∧ q = a then
          (1 / 2 : ℂ) * (star (A.val j p q) * B.val k r b) else 0) =
        (1 / 2 : ℂ) * (star (A.val j p a) * B.val j p b) := by
    intro j p
    rw [Finset.sum_eq_single a
      (fun q _ hqa ↦ Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun r _ ↦
        ite_eq_right_iff.mpr (fun h' ↦ (hqa h'.2.2).elim))
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    rw [Finset.sum_eq_single j
      (fun k _ hkj ↦ Finset.sum_eq_zero fun r _ ↦
        ite_eq_right_iff.mpr (fun h' ↦ (hkj h'.1.symm).elim))
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    rw [Finset.sum_eq_single p
      (fun r _ hrp ↦ ite_eq_right_iff.mpr (fun h' ↦ (hrp h'.2.1.symm).elim))
      (fun hp ↦ absurd (Finset.mem_univ p) hp)]
    simp
  have hsum_all : (∑ j : Fin d, ∑ p : ι, ∑ q : ι, ∑ k : Fin d, ∑ r : ι,
      if j = k ∧ p = r ∧ q = a then
        (1 / 2 : ℂ) * (star (A.val j p q) * B.val k r b) else 0) =
      ∑ j : Fin d, ∑ p : ι, (1 / 2 : ℂ) * (star (A.val j p a) * B.val j p b) :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ hsum_qrk j p
  rw [hsum_all]
  simp only [← Finset.mul_sum]
  congr 1

/-- Representation theorem for finite-dimensional Hilbert $C^*$-bimodules over $M_n(\mathbb{C})$
(`Draft_2024_01_09_f.tex`, line 959): every such bimodule $F$ is bimodule-isomorphic to
$M_n(\mathbb{C})^d$ (`AlickiTuple d ι`) with $(\xi \mid \eta) = \frac{1}{2}\sum_{j=1}^d
\Phi(\xi)_j^\ast \Phi(\eta)_j$. -/
theorem HilbertCStarBimodule.exists_bimoduleEquiv_alickiTuple
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [HilbertCStarBimodule ι F] :
    ∃ (d : ℕ) (Φ : F ≃ₗ[ℂ] AlickiTuple d ι),
      (∀ (A : Matrix ι ι ℂ) (ξ : F),
        Φ (HilbertCStarBimodule.leftAct A ξ) = HilbertCStarBimodule.leftAct A (Φ ξ)) ∧
      (∀ (ξ : F) (B : Matrix ι ι ℂ),
        Φ (HilbertCStarBimodule.rightAct ξ B) = HilbertCStarBimodule.rightAct (Φ ξ) B) ∧
      (∀ ξ η : F,
        HilbertCStarBimodule.modInner ξ η =
          (1 / 2 : ℂ) • HilbertCStarBimodule.modInner (Φ ξ) (Φ η)) := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  let V := bimodCorner F i₀
  let coreV := bimodCornerCore F i₀
  let _ : NormedAddCommGroup V := coreV.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore coreV.toCore
  let d : ℕ := Module.finrank ℂ V
  let e : OrthonormalBasis (Fin d) ℂ V := stdOrthonormalBasis ℂ V
  have he_inner : ∀ j k : Fin d,
      HilbertCStarBimodule.modInner (e j : F) (e k : F) =
        if j = k then (1 / 2 : ℂ) • Matrix.single i₀ i₀ (1 : ℂ) else 0 := by
    intro j k
    rw [bimodCorner_modInner_eq (e j) (e k)]
    have hjk : (2 : ℂ) * HilbertCStarBimodule.modInner (e j : F) (e k : F) i₀ i₀ =
        if j = k then 1 else 0 := e.inner_eq_ite j k
    by_cases h : j = k
    · subst h; rw [ite_eq_left_iff.mpr (fun h' ↦ (h' rfl).elim)] at hjk
      have hval : HilbertCStarBimodule.modInner (e j : F) (e j : F) i₀ i₀ = (1 / 2 : ℂ) := by
        linear_combination (1 / 2 : ℂ) * hjk
      rw [hval, Matrix.smul_single, smul_eq_mul, mul_one,
        ite_eq_left_iff.mpr (fun h' ↦ (h' rfl).elim)]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ (h h').elim)] at hjk
      have hval : HilbertCStarBimodule.modInner (e j : F) (e k : F) i₀ i₀ = 0 :=
        (mul_eq_zero.mp hjk).resolve_left two_ne_zero
      rw [hval, Matrix.single_zero, ite_eq_right_iff.mpr (fun h' ↦ (h h').elim)]
  let atom : Fin d → ι → ι → F := fun j p q ↦ HilbertCStarBimodule.rightAct
    (HilbertCStarBimodule.leftAct (Matrix.single p i₀ (1 : ℂ)) (e j : F))
    (Matrix.single i₀ q (1 : ℂ))
  let Ψ : AlickiTuple d ι →ₗ[ℂ] F :=
    { toFun := fun A ↦ ∑ j : Fin d, ∑ p : ι, ∑ q : ι, (A.val j p q) • atom j p q
      map_add' := fun A B ↦ by
        simp only [alickiTuple_add_val, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by
        simp only [alickiTuple_smul_val, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.smul_sum, smul_smul] }
  have hΨ_left : ∀ (A : Matrix ι ι ℂ) (ξ : AlickiTuple d ι),
      Ψ (HilbertCStarBimodule.leftAct A ξ) = HilbertCStarBimodule.leftAct A (Ψ ξ) := by
    intro A ξ
    change (∑ j : Fin d, ∑ p : ι, ∑ q : ι, (A * ξ.val j) p q • atom j p q) =
      HilbertCStarBimodule.leftAct A
        (∑ j : Fin d, ∑ p : ι, ∑ q : ι, ξ.val j p q • atom j p q)
    rw [leftAct_sum_right]
    exact Finset.sum_congr rfl fun j _ ↦ bimodAtom_leftAct i₀ (e j : F) A (ξ.val j)
  have hΨ_right : ∀ (ξ : AlickiTuple d ι) (B : Matrix ι ι ℂ),
      Ψ (HilbertCStarBimodule.rightAct ξ B) = HilbertCStarBimodule.rightAct (Ψ ξ) B := by
    intro ξ B
    change (∑ j : Fin d, ∑ p : ι, ∑ q : ι, (ξ.val j * B) p q • atom j p q) =
      HilbertCStarBimodule.rightAct
        (∑ j : Fin d, ∑ p : ι, ∑ q : ι, ξ.val j p q • atom j p q) B
    rw [rightAct_sum_left]
    exact Finset.sum_congr rfl fun j _ ↦ bimodAtom_rightAct i₀ (e j : F) (ξ.val j) B
  have hΨ_inner : ∀ A B : AlickiTuple d ι,
      HilbertCStarBimodule.modInner (Ψ A) (Ψ B) =
        (1 / 2 : ℂ) • HilbertCStarBimodule.modInner A B :=
    fun A B ↦ bimodAtom_sum_modInner i₀ e he_inner A B
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro A hA
    have h0 : HilbertCStarBimodule.modInner (Ψ A) (Ψ A) = 0 := by rw [hA, modInner_zero_left]
    rw [hΨ_inner A A] at h0
    exact (HilbertCStarBimodule.modInner_self_eq_zero_iff A).mp
      ((smul_eq_zero.mp h0).resolve_left (by norm_num))
  have hΨ_surj : Function.Surjective Ψ := by
    intro ξ
    have hmem : ∀ p q : ι, HilbertCStarBimodule.rightAct
        (HilbertCStarBimodule.leftAct (Matrix.single i₀ p (1 : ℂ)) ξ)
        (Matrix.single q i₀ (1 : ℂ)) ∈ V := fun p q ↦
      ⟨by rw [HilbertCStarBimodule.bimod_assoc, ← HilbertCStarBimodule.leftAct_mul,
          Matrix.single_mul_single_same, one_mul, ← HilbertCStarBimodule.bimod_assoc],
       by rw [← HilbertCStarBimodule.rightAct_mul, Matrix.single_mul_single_same, mul_one]⟩
    let v : ι → ι → V := fun p q ↦ ⟨HilbertCStarBimodule.rightAct
      (HilbertCStarBimodule.leftAct (Matrix.single i₀ p (1 : ℂ)) ξ)
      (Matrix.single q i₀ (1 : ℂ)), hmem p q⟩
    let A : AlickiTuple d ι := ⟨fun j ↦ Matrix.of fun p q ↦ ⟪e j, v p q⟫_ℂ⟩
    refine ⟨A, ?_⟩
    have hA_eq : Ψ A = ∑ p : ι, ∑ q : ι, HilbertCStarBimodule.rightAct
        (HilbertCStarBimodule.leftAct (Matrix.single p i₀ (1 : ℂ)) (v p q : F))
        (Matrix.single i₀ q (1 : ℂ)) := by
      dsimp [Ψ, A]; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hv_repr : (v p q : F) = ∑ j : Fin d, ⟪e j, v p q⟫_ℂ • (e j : F) := by
        simpa [V.coe_sum, SetLike.val_smul] using (congrArg Subtype.val (e.sum_repr' (v p q))).symm
      conv_rhs => rw [hv_repr, leftAct_sum_right, rightAct_sum_left]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [atom]
      rw [HilbertCStarBimodule.leftAct_smul_right, HilbertCStarBimodule.rightAct_smul_left]
    rw [hA_eq]
    have hterm : ∀ p q : ι, HilbertCStarBimodule.rightAct
        (HilbertCStarBimodule.leftAct (Matrix.single p i₀ (1 : ℂ)) (v p q : F))
        (Matrix.single i₀ q (1 : ℂ)) = HilbertCStarBimodule.rightAct
        (HilbertCStarBimodule.leftAct (Matrix.single p p (1 : ℂ)) ξ)
        (Matrix.single q q (1 : ℂ)) := fun p q ↦ by
      dsimp [v]
      rw [HilbertCStarBimodule.bimod_assoc (Matrix.single i₀ p (1 : ℂ)) ξ
          (Matrix.single q i₀ (1 : ℂ)),
        ← HilbertCStarBimodule.leftAct_mul, Matrix.single_mul_single_same, one_mul,
        ← HilbertCStarBimodule.bimod_assoc (Matrix.single p p (1 : ℂ)) ξ
          (Matrix.single q i₀ (1 : ℂ)),
        ← HilbertCStarBimodule.rightAct_mul, Matrix.single_mul_single_same, mul_one]
    simp_rw [hterm]
    have hsum_q : ∀ p : ι, (∑ q : ι, HilbertCStarBimodule.rightAct
        (HilbertCStarBimodule.leftAct (Matrix.single p p (1 : ℂ)) ξ)
        (Matrix.single q q (1 : ℂ))) =
        HilbertCStarBimodule.leftAct (Matrix.single p p (1 : ℂ)) ξ := fun p ↦ by
      rw [← rightAct_sum_right, Matrix.sum_single_one, HilbertCStarBimodule.rightAct_one]
    simp_rw [hsum_q, ← leftAct_sum_left, Matrix.sum_single_one, HilbertCStarBimodule.leftAct_one]
  let Φ : F ≃ₗ[ℂ] AlickiTuple d ι := (LinearEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩).symm
  have hΦ_symm : ∀ A : AlickiTuple d ι, Φ.symm A = Ψ A := fun _ ↦ rfl
  refine ⟨d, Φ, ?_, ?_, ?_⟩
  · intro A ξ; apply Φ.symm.injective
    rw [Φ.symm_apply_apply, hΦ_symm, hΨ_left, ← hΦ_symm, Φ.symm_apply_apply]
  · intro ξ B; apply Φ.symm.injective
    rw [Φ.symm_apply_apply, hΦ_symm, hΨ_right, ← hΦ_symm, Φ.symm_apply_apply]
  · intro ξ η; have h := hΨ_inner (Φ ξ) (Φ η)
    rw [← hΦ_symm, ← hΦ_symm, Φ.symm_apply_apply, Φ.symm_apply_apply] at h; exact h

end BimoduleRepresentation

section AlickiBimodule

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Alicki derivation $(\partial A)_j = e^{-\omega_j / 4} [v_j, A]$ into `AlickiTuple d ι`. -/
noncomputable def alickiPartial {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ) :
    Matrix ι ι ℂ →ₗ[ℂ] AlickiTuple d ι where
  toFun A := ⟨fun j ↦ ((Real.exp (-ω j / 4) : ℝ) : ℂ) • (v j * A - A * v j)⟩
  map_add' A B := alickiTuple_ext fun j ↦ by
    simp only [alickiTuple_add_val, mul_add, add_mul, ← smul_add]
    congr 1; abel
  map_smul' c A := alickiTuple_ext fun j ↦ by
    simp only [alickiTuple_smul_val, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_comm c,
      RingHom.id_apply]

lemma alickiPartial_apply {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ)
    (A : Matrix ι ι ℂ) (j : Fin d) :
    (alickiPartial v ω A).val j = ((Real.exp (-ω j / 4) : ℝ) : ℂ) • (v j * A - A * v j) := rfl

/-- The modular unitary group $(V_t \xi)_j = e^{i \omega_j t} \sigma^{it} \xi_j \sigma^{-it}$ on
`AlickiTuple d ι`. -/
noncomputable def alickiV (σ : Matrix ι ι ℂ) {d : ℕ} (ω : Fin d → ℝ) (t : ℝ) :
    AlickiTuple d ι →ₗ[ℂ] AlickiTuple d ι where
  toFun ξ := ⟨fun j ↦
    Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) • modularPower σ (Complex.I * t) (ξ.val j)⟩
  map_add' ξ η := alickiTuple_ext fun j ↦ by
    simp only [alickiTuple_add_val, ← modularPowerLin_apply, map_add, smul_add]
  map_smul' c ξ := alickiTuple_ext fun j ↦ by
    simp only [alickiTuple_smul_val, ← modularPowerLin_apply, map_smul, smul_comm c,
      RingHom.id_apply]

lemma alickiV_apply (σ : Matrix ι ι ℂ) {d : ℕ} (ω : Fin d → ℝ) (t : ℝ)
    (ξ : AlickiTuple d ι) (j : Fin d) :
    (alickiV σ ω t ξ).val j =
      Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) •
        modularPower σ (Complex.I * t) (ξ.val j) := rfl

/-- The anti-linear conjugation $(\mathcal{J} \xi)_j = -\sigma^{1/2} \xi_{j^\ast}^\ast
\sigma^{-1/2}$ on `AlickiTuple d ι` (with the corrected minus sign for `partialMap_J`). -/
noncomputable def alickiJ (σ : Matrix ι ι ℂ) {d : ℕ} (inv : Equiv.Perm (Fin d)) :
    AlickiTuple d ι →ₛₗ[starRingEnd ℂ] AlickiTuple d ι where
  toFun ξ := ⟨fun j ↦ -modularPower σ (1 / 2) (ξ.val (inv j))ᴴ⟩
  map_add' ξ η := alickiTuple_ext fun j ↦ by
    simp only [alickiTuple_add_val, Matrix.conjTranspose_add, ← modularPowerLin_apply, map_add]
    abel
  map_smul' c ξ := alickiTuple_ext fun j ↦ by
    simp only [alickiTuple_smul_val, Matrix.conjTranspose_smul, ← modularPowerLin_apply]
    rw [map_smul]
    simp only [modularPowerLin_apply, smul_neg, Complex.star_def]

lemma alickiJ_apply (σ : Matrix ι ι ℂ) {d : ℕ} (inv : Equiv.Perm (Fin d))
    (ξ : AlickiTuple d ι) (j : Fin d) :
    (alickiJ σ inv ξ).val j = -modularPower σ (1 / 2) (ξ.val (inv j))ᴴ := rfl

lemma alickiPartial_mul [Nonempty ι] {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ)
    (A B : Matrix ι ι ℂ) :
    alickiPartial v ω (A * B) =
      HilbertCStarBimodule.leftAct A (alickiPartial v ω B) +
        HilbertCStarBimodule.rightAct (alickiPartial v ω A) B := by
  refine alickiTuple_ext fun j ↦ ?_
  change _ = A * (alickiPartial v ω B).val j + (alickiPartial v ω A).val j * B
  simp only [alickiPartial_apply, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
  congr 1; noncomm_ring

lemma alicki_modInner_partialMap [Nonempty ι] {d : ℕ} (v : Fin d → Matrix ι ι ℂ)
    (ω : Fin d → ℝ) (inv : Equiv.Perm (Fin d))
    (hv_star : ∀ j, v (inv j) = (v j)ᴴ) (hω_neg : ∀ j, ω (inv j) = -ω j)
    (A B : Matrix ι ι ℂ) :
    HilbertCStarBimodule.modInner (alickiPartial v ω A) (alickiPartial v ω B) =
      carreDuChamp (alickiGenerator v ω) A B := by
  have hstar : IsStarPreserving (alickiGenerator v ω) :=
    (alickiGenerator_isQMSGenerator v ω inv hv_star hω_neg).isStarPreserving
  have hinvj : ∀ j : Fin d, (v (inv j))ᴴ = v j := fun j ↦ by
    rw [hv_star j, Matrix.conjTranspose_conjTranspose]
  have hlhs : HilbertCStarBimodule.modInner (alickiPartial v ω A) (alickiPartial v ω B) =
      ∑ j : Fin d, ((Real.exp (-ω j / 2) : ℝ) : ℂ) •
        ((v j * A - A * v j)ᴴ * (v j * B - B * v j)) := by
    rw [show HilbertCStarBimodule.modInner (alickiPartial v ω A) (alickiPartial v ω B) =
        ∑ j : Fin d, ((alickiPartial v ω A).val j)ᴴ * (alickiPartial v ω B).val j from rfl]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [alickiPartial_apply, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
      ← Real.exp_add]
    congr 2; ring_nf
  rw [hlhs, carreDuChamp_def, ← hstar A]
  have h1 : alickiGenerator v ω Aᴴ * B + Aᴴ * alickiGenerator v ω B -
      alickiGenerator v ω (Aᴴ * B) =
      (∑ j : Fin d, ((Real.exp (-ω j / 2) : ℝ) : ℂ) •
        ((v j * A - A * v j)ᴴ * (v j * B - B * v j))) +
      (∑ j : Fin d, -((Real.exp (ω j / 2) : ℝ) : ℂ) •
        ((v j * Aᴴ - Aᴴ * v j) * ((v j)ᴴ * B - B * (v j)ᴴ))) := by
    simp only [alickiGenerator_apply, Finset.sum_sub_distrib]
    rw [sub_mul, Matrix.mul_sub, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    simp only [Matrix.smul_mul, Matrix.mul_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [neg_add, neg_neg, neg_smul, smul_add, Matrix.conjTranspose_add,
      Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, mul_add, add_mul, mul_neg, neg_mul,
      smul_neg, Matrix.mul_assoc]
    abel
  have h2 : (∑ j : Fin d, -((Real.exp (ω j / 2) : ℝ) : ℂ) •
      ((v j * Aᴴ - Aᴴ * v j) * ((v j)ᴴ * B - B * (v j)ᴴ))) =
      ∑ j : Fin d, ((Real.exp (-ω j / 2) : ℝ) : ℂ) •
        ((v j * A - A * v j)ᴴ * (v j * B - B * v j)) := by
    rw [← Equiv.sum_comp inv (fun j ↦ -((Real.exp (ω j / 2) : ℝ) : ℂ) •
      ((v j * Aᴴ - Aᴴ * v j) * ((v j)ᴴ * B - B * (v j)ᴴ)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hω_neg j, hv_star j, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, neg_smul, ← smul_neg]
    congr 1; noncomm_ring
  rw [h1, h2, ← two_smul ℂ, smul_smul]; norm_num

lemma alickiV_zero (σ : Matrix ι ι ℂ) (hσ : σ.PosDef) {d : ℕ} (ω : Fin d → ℝ) :
    alickiV σ ω 0 = LinearMap.id := LinearMap.ext fun ξ ↦ alickiTuple_ext fun j ↦ by
  simp [alickiV_apply, modularPower_zero hσ]

lemma alickiV_add (σ : Matrix ι ι ℂ) (hσ : σ.PosDef) {d : ℕ} (ω : Fin d → ℝ) (s t : ℝ) :
    alickiV σ ω (s + t) = (alickiV σ ω s).comp (alickiV σ ω t) :=
  LinearMap.ext fun ξ ↦ alickiTuple_ext fun j ↦ by
    simp only [alickiV_apply, LinearMap.comp_apply]
    rw [← modularPowerLin_apply (z := Complex.I * s), map_smul, modularPowerLin_apply, smul_smul,
      show Complex.I * ((ω j * (s + t) : ℝ) : ℂ) =
        Complex.I * ((ω j * s : ℝ) : ℂ) + Complex.I * ((ω j * t : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_add, show Complex.I * ((s + t : ℝ) : ℂ) =
        Complex.I * (s : ℂ) + Complex.I * (t : ℂ) by push_cast; ring,
      modularPower_add hσ]

lemma alickiV_continuous [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {d : ℕ} (ω : Fin d → ℝ) (ξ : AlickiTuple d ι) :
    Continuous (fun t : ℝ ↦ toGNSBimodule (AlickiTuple d ι) hσ (alickiV σ ω t ξ)) := by
  let toGNS : (Fin d → Matrix ι ι ℂ) →L[ℂ] GNSBimodule (AlickiTuple d ι) hσ :=
    LinearMap.toContinuousLinearMap
      ((toGNSBimodule (AlickiTuple d ι) hσ).toLinearMap.comp
        (alickiTupleEquiv d ι).symm.toLinearMap)
  have hcont : Continuous (fun t : ℝ ↦ fun j : Fin d ↦
      Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) •
        modularPower σ (Complex.I * t) (ξ.val j)) := by
    refine continuous_pi fun j ↦ ?_
    refine (Complex.continuous_exp.comp ?_).smul
      ((continuous_modularPower hσ (ξ.val j)).comp
        (continuous_const.mul Complex.continuous_ofReal))
    exact continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  exact toGNS.continuous.comp hcont

lemma alickiV_isometry [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) {d : ℕ} (ω : Fin d → ℝ)
    (t : ℝ) (ξ η : AlickiTuple d ι) :
    gnsBimoduleInner σ (alickiV σ ω t ξ) (alickiV σ ω t η) = gnsBimoduleInner σ ξ η := by
  have hlhs : gnsBimoduleInner σ (alickiV σ ω t ξ) (alickiV σ ω t η) =
      ∑ j : Fin d, normTrace (((alickiV σ ω t ξ).val j)ᴴ * (alickiV σ ω t η).val j * σ) := by
    rw [gnsBimoduleInner_def, alickiTuple_modInner, Finset.sum_mul, normTrace_sum]
  have hrhs : gnsBimoduleInner σ ξ η =
      ∑ j : Fin d, normTrace ((ξ.val j)ᴴ * η.val j * σ) := by
    rw [gnsBimoduleInner_def, alickiTuple_modInner, Finset.sum_mul, normTrace_sum]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [alickiV_apply, alickiV_apply, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.smul_mul, normTrace_smul]
  have hunit : star (Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    simp
  rw [hunit, one_mul, modularPower_conjTranspose_it hσ, ← modularPower_mul hσ]
  have hcomm : matrixCpow σ (-(Complex.I * (t : ℂ))) * σ = σ * matrixCpow σ (-(Complex.I * t)) := by
    simpa only [matrixCpow_one hσ] using (matrixCpow_commute hσ (-(Complex.I * t)) 1).eq
  rw [modularPower_def]
  calc normTrace ((matrixCpow σ (Complex.I * ↑t) * ((ξ.val j)ᴴ * η.val j) *
        matrixCpow σ (-(Complex.I * ↑t))) * σ)
      = normTrace (matrixCpow σ (Complex.I * ↑t) *
          (((ξ.val j)ᴴ * η.val j) * (matrixCpow σ (-(Complex.I * ↑t)) * σ))) := by
        simp only [Matrix.mul_assoc]
    _ = normTrace (matrixCpow σ (Complex.I * ↑t) *
          (((ξ.val j)ᴴ * η.val j) * (σ * matrixCpow σ (-(Complex.I * ↑t))))) := by
        rw [hcomm]
    _ = normTrace ((((ξ.val j)ᴴ * η.val j) * σ * matrixCpow σ (-(Complex.I * ↑t))) *
          matrixCpow σ (Complex.I * ↑t)) := by
        rw [normTrace_mul_comm (matrixCpow σ (Complex.I * ↑t)) _]; simp only [Matrix.mul_assoc]
    _ = normTrace ((ξ.val j)ᴴ * η.val j * σ) := by
        rw [Matrix.mul_assoc _ (matrixCpow σ (-(Complex.I * ↑t))) _, ← matrixCpow_add hσ,
          neg_add_cancel, matrixCpow_zero hσ, Matrix.mul_one]

lemma alickiV_bimod [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) {d : ℕ} (ω : Fin d → ℝ)
    (t : ℝ) (A : Matrix ι ι ℂ) (ξ : AlickiTuple d ι) (B : Matrix ι ι ℂ) :
    alickiV σ ω t (HilbertCStarBimodule.rightAct (HilbertCStarBimodule.leftAct A ξ) B) =
      HilbertCStarBimodule.rightAct
        (HilbertCStarBimodule.leftAct (modularPower σ (Complex.I * t) A) (alickiV σ ω t ξ))
        (modularPower σ (Complex.I * t) B) := by
  refine alickiTuple_ext fun j ↦ ?_
  rw [show (alickiV σ ω t
        (HilbertCStarBimodule.rightAct (HilbertCStarBimodule.leftAct A ξ) B)).val j =
      Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) •
        modularPower σ (Complex.I * t) (A * ξ.val j * B) from rfl,
    show (HilbertCStarBimodule.rightAct
        (HilbertCStarBimodule.leftAct (modularPower σ (Complex.I * t) A) (alickiV σ ω t ξ))
        (modularPower σ (Complex.I * t) B)).val j =
      modularPower σ (Complex.I * t) A *
        (Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) •
          modularPower σ (Complex.I * t) (ξ.val j)) *
        modularPower σ (Complex.I * t) B from rfl,
    modularPower_mul hσ, modularPower_mul hσ, Matrix.mul_smul, Matrix.smul_mul]

lemma alickiJ_bimod [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) {d : ℕ}
    (inv : Equiv.Perm (Fin d)) (A : Matrix ι ι ℂ) (ξ : AlickiTuple d ι) (B : Matrix ι ι ℂ) :
    alickiJ σ inv (HilbertCStarBimodule.rightAct (HilbertCStarBimodule.leftAct A ξ) B) =
      HilbertCStarBimodule.rightAct
        (HilbertCStarBimodule.leftAct (modularPower σ (1 / 2) Bᴴ) (alickiJ σ inv ξ))
        (modularPower σ (1 / 2) Aᴴ) := by
  refine alickiTuple_ext fun j ↦ ?_
  rw [show (alickiJ σ inv
        (HilbertCStarBimodule.rightAct (HilbertCStarBimodule.leftAct A ξ) B)).val j =
      -modularPower σ (1 / 2) (A * ξ.val (inv j) * B)ᴴ from rfl,
    show (HilbertCStarBimodule.rightAct
        (HilbertCStarBimodule.leftAct (modularPower σ (1 / 2) Bᴴ) (alickiJ σ inv ξ))
        (modularPower σ (1 / 2) Aᴴ)).val j =
      modularPower σ (1 / 2) Bᴴ * (-modularPower σ (1 / 2) (ξ.val (inv j))ᴴ) *
        modularPower σ (1 / 2) Aᴴ from rfl,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, modularPower_mul hσ,
    modularPower_mul hσ, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

lemma alickiJ_inner [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) {d : ℕ}
    (inv : Equiv.Perm (Fin d)) (ξ η : AlickiTuple d ι) :
    gnsBimoduleInner σ (alickiJ σ inv ξ) (alickiJ σ inv η) = gnsBimoduleInner σ η ξ := by
  have hlhs : gnsBimoduleInner σ (alickiJ σ inv ξ) (alickiJ σ inv η) =
      ∑ j : Fin d, normTrace (((alickiJ σ inv ξ).val j)ᴴ * (alickiJ σ inv η).val j * σ) := by
    rw [gnsBimoduleInner_def, alickiTuple_modInner, Finset.sum_mul, normTrace_sum]
  have hrhs : gnsBimoduleInner σ η ξ =
      ∑ j : Fin d, normTrace ((η.val j)ᴴ * ξ.val j * σ) := by
    rw [gnsBimoduleInner_def, alickiTuple_modInner, Finset.sum_mul, normTrace_sum]
  rw [hlhs, hrhs, ← Equiv.sum_comp inv (fun j ↦ normTrace ((η.val j)ᴴ * ξ.val j * σ))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [alickiJ_apply, alickiJ_apply, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg,
    neg_neg, h12, modularPower_conjTranspose_real hσ, Matrix.conjTranspose_conjTranspose]
  simp only [modularPower_def, show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num, neg_neg]
  have hmid : matrixCpow σ (1 / 2 : ℂ) * matrixCpow σ (1 / 2 : ℂ) = σ := matrixCpow_half_sq hσ
  have h1 : matrixCpow σ (-(1 / 2 : ℂ)) * ξ.val (inv j) * matrixCpow σ (1 / 2 : ℂ) *
      (matrixCpow σ (1 / 2 : ℂ) * (η.val (inv j))ᴴ * matrixCpow σ (-(1 / 2 : ℂ))) * σ =
      matrixCpow σ (-(1 / 2 : ℂ)) *
        (ξ.val (inv j) * σ * (η.val (inv j))ᴴ * matrixCpow σ (-(1 / 2 : ℂ)) * σ) := by
    calc matrixCpow σ (-(1 / 2 : ℂ)) * ξ.val (inv j) * matrixCpow σ (1 / 2 : ℂ) *
          (matrixCpow σ (1 / 2 : ℂ) * (η.val (inv j))ᴴ * matrixCpow σ (-(1 / 2 : ℂ))) * σ
        = matrixCpow σ (-(1 / 2 : ℂ)) *
            (ξ.val (inv j) * (matrixCpow σ (1 / 2 : ℂ) * matrixCpow σ (1 / 2 : ℂ)) *
              (η.val (inv j))ᴴ * matrixCpow σ (-(1 / 2 : ℂ)) * σ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hmid]
  have hr : matrixCpow σ (-(1 / 2 : ℂ)) * σ * matrixCpow σ (-(1 / 2 : ℂ)) = 1 := by
    conv_lhs => lhs; rhs; rw [← matrixCpow_one hσ]
    rw [← matrixCpow_add hσ, ← matrixCpow_add hσ]
    norm_num; exact matrixCpow_zero hσ
  rw [h1, normTrace_mul_comm (matrixCpow σ (-(1 / 2 : ℂ))) _]
  calc normTrace (ξ.val (inv j) * σ * (η.val (inv j))ᴴ * matrixCpow σ (-(1 / 2 : ℂ)) * σ *
        matrixCpow σ (-(1 / 2 : ℂ)))
      = normTrace (ξ.val (inv j) * σ * (η.val (inv j))ᴴ *
          (matrixCpow σ (-(1 / 2 : ℂ)) * σ * matrixCpow σ (-(1 / 2 : ℂ)))) := by
        simp only [Matrix.mul_assoc]
    _ = normTrace (ξ.val (inv j) * σ * (η.val (inv j))ᴴ) := by rw [hr, Matrix.mul_one]
    _ = normTrace ((η.val (inv j))ᴴ * ξ.val (inv j) * σ) := by
        rw [normTrace_mul_comm (ξ.val (inv j) * σ) _, Matrix.mul_assoc]

lemma alickiJ_comm_V {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) {d : ℕ}
    (ω : Fin d → ℝ) (inv : Equiv.Perm (Fin d)) (hω_neg : ∀ j, ω (inv j) = -ω j)
    (t : ℝ) (ξ : AlickiTuple d ι) :
    alickiJ σ inv (alickiV σ ω t ξ) = alickiV σ ω t (alickiJ σ inv ξ) := by
  refine alickiTuple_ext fun j ↦ ?_
  have hrhs_neg : modularPower σ (Complex.I * t) (-modularPower σ (1 / 2) (ξ.val (inv j))ᴴ) =
      -modularPower σ (Complex.I * t) (modularPower σ (1 / 2) (ξ.val (inv j))ᴴ) :=
    map_neg (modularPowerLin σ (Complex.I * t)) _
  rw [alickiJ_apply, alickiV_apply, alickiV_apply, alickiJ_apply, hrhs_neg,
    Matrix.conjTranspose_smul, modularPower_conjTranspose_it hσ,
    ← modularPowerLin_apply (z := 1 / 2), map_smul, modularPowerLin_apply,
    ← modularPower_add hσ, add_comm (1 / 2 : ℂ) (Complex.I * t),
    modularPower_add hσ, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, hω_neg j]
  simp only [neg_mul, smul_neg, neg_inj]
  congr 2; push_cast; ring

lemma alickiPartial_modular {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) {d : ℕ}
    (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ)
    (hmod : ∀ j, σ * v j * σ⁻¹ = ((Real.exp (-ω j) : ℝ) : ℂ) • v j)
    (t : ℝ) (A : Matrix ι ι ℂ) :
    alickiPartial v ω (modularPower σ (Complex.I * t) A) = alickiV σ ω t (alickiPartial v ω A) := by
  refine alickiTuple_ext fun j ↦ ?_
  rw [alickiPartial_apply, alickiV_apply, alickiPartial_apply]
  have hvmod := modularPower_conj_eq_exp_smul hσ (hmod j) (Complex.I * t)
  have hveq : v j = Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) •
      modularPower σ (Complex.I * t) (v j) := by
    rw [hvmod, smul_smul, ← Complex.exp_add, show Complex.I * ((ω j * t : ℝ) : ℂ) +
      -((ω j : ℂ) * (Complex.I * (t : ℂ))) = 0 by push_cast; ring, Complex.exp_zero, one_smul]
  conv_lhs => rhs; rw [hveq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_comm
    ((Real.exp (-ω j / 4) : ℝ) : ℂ) (Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ))),
    ← modularPowerLin_apply, map_smul, map_sub]
  rw [modularPowerLin_apply, modularPowerLin_apply, modularPowerLin_apply,
    modularPowerLin_apply, modularPower_mul hσ, modularPower_mul hσ]

lemma alickiPartial_J {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) {d : ℕ}
    (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ) (inv : Equiv.Perm (Fin d))
    (hv_star : ∀ j, v (inv j) = (v j)ᴴ) (hω_neg : ∀ j, ω (inv j) = -ω j)
    (hmod : ∀ j, σ * v j * σ⁻¹ = ((Real.exp (-ω j) : ℝ) : ℂ) • v j)
    (A : Matrix ι ι ℂ) :
    alickiPartial v ω (modularPower σ (1 / 2) Aᴴ) = alickiJ σ inv (alickiPartial v ω A) := by
  refine alickiTuple_ext fun j ↦ ?_
  rw [alickiPartial_apply, alickiJ_apply, alickiPartial_apply, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, hω_neg j, neg_neg]
  have hinvj : (v (inv j))ᴴ = v j := by rw [hv_star j, Matrix.conjTranspose_conjTranspose]
  have hvmod := modularPower_conj_eq_exp_smul hσ (hmod j) (1 / 2 : ℂ)
  have hveq : v j = ((Real.exp (ω j / 2) : ℝ) : ℂ) • modularPower σ (1 / 2 : ℂ) (v j) := by
    rw [hvmod, show -((ω j : ℂ) * (1 / 2 : ℂ)) = ((-ω j / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
      show ω j / 2 + -ω j / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_smul]
  have hstar_comm : (v (inv j) * A - A * v (inv j))ᴴ = -(v j * Aᴴ - Aᴴ * v j) := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hinvj]; abel
  rw [hstar_comm, ← modularPowerLin_apply (z := 1 / 2)
      (A := ((Real.exp (ω j / 4) : ℝ) : ℂ) • _), map_smul, map_neg]
  simp only [modularPowerLin_apply, smul_neg, neg_neg]
  conv_lhs => rhs; rw [hveq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_smul,
    ← Complex.ofReal_mul, ← Real.exp_add, ← modularPowerLin_apply, map_sub]
  rw [modularPowerLin_apply, modularPowerLin_apply, modularPowerLin_apply,
    modularPowerLin_apply, modularPower_mul hσ, modularPower_mul hσ]
  congr 2; ring_nf

end AlickiBimodule

section AlickiCalculi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Generated sub-bimodule `span { ∂(A) B | A, B ∈ M_n(ℂ) } ⊆ AlickiTuple d ι`. -/
noncomputable def alickiSubmodule [Nonempty ι] {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ) :
    Submodule ℂ (AlickiTuple d ι) :=
  Submodule.span ℂ {ξ : AlickiTuple d ι | ∃ A B : Matrix ι ι ℂ,
    ξ = HilbertCStarBimodule.rightAct (alickiPartial v ω A) B}

lemma mem_alickiSubmodule_rightAct_partial [Nonempty ι] {d : ℕ} (v : Fin d → Matrix ι ι ℂ)
    (ω : Fin d → ℝ) (A B : Matrix ι ι ℂ) :
    HilbertCStarBimodule.rightAct (alickiPartial v ω A) B ∈ alickiSubmodule v ω :=
  Submodule.subset_span ⟨A, B, rfl⟩

lemma alickiSubmodule_leftAct_mem [Nonempty ι] {d : ℕ} (v : Fin d → Matrix ι ι ℂ)
    (ω : Fin d → ℝ) (A : Matrix ι ι ℂ) {ξ : AlickiTuple d ι} (hξ : ξ ∈ alickiSubmodule v ω) :
    HilbertCStarBimodule.leftAct A ξ ∈ alickiSubmodule v ω := by
  refine Submodule.span_induction (fun _ ⟨X, Y, h⟩ ↦ ?_) (by simp)
    (fun u v _ _ ihu ihv ↦ by rw [HilbertCStarBimodule.leftAct_add_right]; exact add_mem ihu ihv)
    (fun c u _ ih ↦ by
      rw [HilbertCStarBimodule.leftAct_smul_right]; exact Submodule.smul_mem _ c ih) hξ
  subst h
  have h1 : HilbertCStarBimodule.leftAct A (HilbertCStarBimodule.rightAct (alickiPartial v ω X) Y) =
      HilbertCStarBimodule.rightAct (alickiPartial v ω (A * X)) Y -
        HilbertCStarBimodule.rightAct (alickiPartial v ω A) (X * Y) := by
    rw [alickiPartial_mul, HilbertCStarBimodule.rightAct_add_left,
      HilbertCStarBimodule.rightAct_mul, HilbertCStarBimodule.bimod_assoc, add_sub_cancel_right]
  rw [h1]
  exact sub_mem (mem_alickiSubmodule_rightAct_partial v ω (A * X) Y)
    (mem_alickiSubmodule_rightAct_partial v ω A (X * Y))

lemma alickiSubmodule_rightAct_mem [Nonempty ι] {d : ℕ} (v : Fin d → Matrix ι ι ℂ)
    (ω : Fin d → ℝ) {ξ : AlickiTuple d ι} (hξ : ξ ∈ alickiSubmodule v ω) (B : Matrix ι ι ℂ) :
    HilbertCStarBimodule.rightAct ξ B ∈ alickiSubmodule v ω := by
  refine Submodule.span_induction (fun _ ⟨X, Y, h⟩ ↦ ?_) (by simp)
    (fun u v _ _ ihu ihv ↦ by rw [HilbertCStarBimodule.rightAct_add_left]; exact add_mem ihu ihv)
    (fun c u _ ih ↦ by
      rw [HilbertCStarBimodule.rightAct_smul_left]; exact Submodule.smul_mem _ c ih) hξ
  subst h
  rw [← HilbertCStarBimodule.rightAct_mul]
  exact mem_alickiSubmodule_rightAct_partial v ω X (Y * B)

lemma alickiSubmodule_alickiV_mem [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) {d : ℕ}
    (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ)
    (hmod : ∀ j, σ * v j * σ⁻¹ = ((Real.exp (-ω j) : ℝ) : ℂ) • v j)
    (t : ℝ) {ξ : AlickiTuple d ι} (hξ : ξ ∈ alickiSubmodule v ω) :
    alickiV σ ω t ξ ∈ alickiSubmodule v ω := by
  refine Submodule.span_induction (fun _ ⟨X, Y, h⟩ ↦ ?_) (by simp)
    (fun u v _ _ ihu ihv ↦ by rw [map_add]; exact add_mem ihu ihv)
    (fun c u _ ih ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ih) hξ
  subst h
  have h1 : alickiV σ ω t (HilbertCStarBimodule.rightAct (alickiPartial v ω X) Y) =
      HilbertCStarBimodule.rightAct (alickiPartial v ω (modularPower σ (Complex.I * t) X))
        (modularPower σ (Complex.I * t) Y) := by
    have hv := alickiV_bimod hσ ω t 1 (alickiPartial v ω X) Y
    rw [HilbertCStarBimodule.leftAct_one, modularPower_one_mat hσ,
      HilbertCStarBimodule.leftAct_one, ← alickiPartial_modular hσ v ω hmod t X] at hv
    exact hv
  rw [h1]
  exact mem_alickiSubmodule_rightAct_partial v ω _ _

lemma alickiSubmodule_alickiJ_mem [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) {d : ℕ}
    (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ) (inv : Equiv.Perm (Fin d))
    (hv_star : ∀ j, v (inv j) = (v j)ᴴ) (hω_neg : ∀ j, ω (inv j) = -ω j)
    (hmod : ∀ j, σ * v j * σ⁻¹ = ((Real.exp (-ω j) : ℝ) : ℂ) • v j)
    {ξ : AlickiTuple d ι} (hξ : ξ ∈ alickiSubmodule v ω) :
    alickiJ σ inv ξ ∈ alickiSubmodule v ω := by
  refine Submodule.span_induction (fun _ ⟨X, Y, h⟩ ↦ ?_) (by simp)
    (fun u v _ _ ihu ihv ↦ by rw [map_add]; exact add_mem ihu ihv)
    (fun c u _ ih ↦ by rw [map_smulₛₗ]; exact Submodule.smul_mem _ (star c) ih) hξ
  subst h
  have h1 : alickiJ σ inv (HilbertCStarBimodule.rightAct (alickiPartial v ω X) Y) =
      HilbertCStarBimodule.leftAct (modularPower σ (1 / 2) Yᴴ)
        (alickiPartial v ω (modularPower σ (1 / 2) Xᴴ)) := by
    have hj := alickiJ_bimod hσ inv 1 (alickiPartial v ω X) Y
    rw [HilbertCStarBimodule.leftAct_one, Matrix.conjTranspose_one, modularPower_one_mat hσ,
      HilbertCStarBimodule.rightAct_one, ← alickiPartial_J hσ v ω inv hv_star hω_neg hmod X] at hj
    exact hj
  rw [h1]
  exact alickiSubmodule_leftAct_mem v ω _
    (by simpa [HilbertCStarBimodule.rightAct_one] using
      mem_alickiSubmodule_rightAct_partial v ω (modularPower σ (1 / 2) Xᴴ) 1)

/-- Induced Hilbert $C^*$-bimodule structure on the sub-bimodule `alickiSubmodule v ω`. -/
noncomputable local instance instHilbertCStarBimoduleAlickiSubmodule [Nonempty ι] {d : ℕ}
    (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ) :
    HilbertCStarBimodule ι (alickiSubmodule v ω) where
  leftAct A ξ := ⟨HilbertCStarBimodule.leftAct A ξ.1, alickiSubmodule_leftAct_mem v ω A ξ.2⟩
  rightAct ξ B := ⟨HilbertCStarBimodule.rightAct ξ.1 B, alickiSubmodule_rightAct_mem v ω ξ.2 B⟩
  leftAct_add_left _ _ _ := Subtype.ext (HilbertCStarBimodule.leftAct_add_left _ _ _)
  leftAct_add_right _ _ _ := Subtype.ext (HilbertCStarBimodule.leftAct_add_right _ _ _)
  leftAct_one _ := Subtype.ext (HilbertCStarBimodule.leftAct_one _)
  leftAct_mul _ _ _ := Subtype.ext (HilbertCStarBimodule.leftAct_mul _ _ _)
  leftAct_smul_left _ _ _ := Subtype.ext (HilbertCStarBimodule.leftAct_smul_left _ _ _)
  leftAct_smul_right _ _ _ := Subtype.ext (HilbertCStarBimodule.leftAct_smul_right _ _ _)
  rightAct_add_left _ _ _ := Subtype.ext (HilbertCStarBimodule.rightAct_add_left _ _ _)
  rightAct_add_right _ _ _ := Subtype.ext (HilbertCStarBimodule.rightAct_add_right _ _ _)
  rightAct_one _ := Subtype.ext (HilbertCStarBimodule.rightAct_one _)
  rightAct_mul _ _ _ := Subtype.ext (HilbertCStarBimodule.rightAct_mul _ _ _)
  rightAct_smul_left _ _ _ := Subtype.ext (HilbertCStarBimodule.rightAct_smul_left _ _ _)
  rightAct_smul_right _ _ _ := Subtype.ext (HilbertCStarBimodule.rightAct_smul_right _ _ _)
  bimod_assoc _ _ _ := Subtype.ext (HilbertCStarBimodule.bimod_assoc _ _ _)
  modInner ξ η := HilbertCStarBimodule.modInner ξ.1 η.1
  modInner_add_left _ _ _ := HilbertCStarBimodule.modInner_add_left _ _ _
  modInner_add_right _ _ _ := HilbertCStarBimodule.modInner_add_right _ _ _
  modInner_smul_left _ _ _ := HilbertCStarBimodule.modInner_smul_left _ _ _
  modInner_smul_right _ _ _ := HilbertCStarBimodule.modInner_smul_right _ _ _
  modInner_bimod _ _ _ _ := HilbertCStarBimodule.modInner_bimod _ _ _ _
  modInner_self_posSemidef ξ := HilbertCStarBimodule.modInner_self_posSemidef ξ.1
  modInner_self_eq_zero_iff ξ := by
    rw [HilbertCStarBimodule.modInner_self_eq_zero_iff, Subtype.ext_iff]; rfl

/-- First-order differential calculus for `alickiGenerator v ω` on the generated sub-bimodule
`alickiSubmodule v ω ⊆ AlickiTuple d ι`, requiring no linear independence on `(v_j)`. -/
noncomputable def alickiSubFODC [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ) (inv : Equiv.Perm (Fin d))
    (hv_star : ∀ j, v (inv j) = (v j)ᴴ)
    (hω_neg : ∀ j, ω (inv j) = -ω j)
    (hmod : ∀ j, σ * v j * σ⁻¹ = ((Real.exp (-ω j) : ℝ) : ℂ) • v j) :
    FirstOrderDiffCalc hσ (alickiGenerator v ω) where
  F := alickiSubmodule v ω
  bimodule := instHilbertCStarBimoduleAlickiSubmodule v ω
  V t :=
    { toFun := fun ξ ↦ ⟨alickiV σ ω t ξ.1, alickiSubmodule_alickiV_mem hσ v ω hmod t ξ.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  V_zero := LinearMap.ext fun ξ ↦ Subtype.ext <| by
    change alickiV σ ω 0 ξ.1 = ξ.1; rw [alickiV_zero σ hσ]; rfl
  V_add s t := LinearMap.ext fun ξ ↦ Subtype.ext <| by
    change alickiV σ ω (s + t) ξ.1 = alickiV σ ω s (alickiV σ ω t ξ.1)
    rw [alickiV_add σ hσ]; rfl
  V_continuous ξ := by
    let b := stdOrthonormalBasis ℂ (GNSBimodule (alickiSubmodule v ω) hσ)
    let γ : ℝ → GNSBimodule (alickiSubmodule v ω) hσ := fun t ↦
      toGNSBimodule (alickiSubmodule v ω) hσ
        ⟨alickiV σ ω t ξ.1, alickiSubmodule_alickiV_mem hσ v ω hmod t ξ.2⟩
    change Continuous γ
    have hrepr : γ = fun t ↦ b.repr.symm (b.repr (γ t)) :=
      funext fun t ↦ (b.repr.symm_apply_apply (γ t)).symm
    rw [hrepr]
    refine b.repr.symm.continuous.comp ?_
    refine (EuclideanSpace.equiv (Fin _) ℂ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    have hcoeff : Continuous (fun t : ℝ ↦ (b.repr (γ t)).ofLp i) := by
      have heq : (fun t : ℝ ↦ (b.repr (γ t)).ofLp i) = fun t : ℝ ↦
          normTrace ((∑ j : Fin d, ((b i).toVal.1.val j)ᴴ *
            (Complex.exp (Complex.I * ((ω j * t : ℝ) : ℂ)) •
              modularPower σ (Complex.I * t) (ξ.1.val j))) * σ) := by
        ext t
        rw [b.repr_apply_apply]
        exact gnsBimodule_inner_eq hσ (b i).toVal _
      rw [heq]
      let trCLM : Matrix ι ι ℂ →L[ℂ] ℂ :=
        LinearMap.toContinuousLinearMap
          { toFun := normTrace
            map_add' := normTrace_add
            map_smul' := fun c X ↦ by simp [normTrace_smul] }
      refine trCLM.continuous.comp (Continuous.matrix_mul ?_ continuous_const)
      refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun j s hj ih ↦ ?_
      simp only [Finset.sum_insert hj]
      refine (Continuous.matrix_mul continuous_const ?_).add ih
      refine (Complex.continuous_exp.comp ?_).smul
        ((continuous_modularPower hσ (ξ.1.val j)).comp
          (continuous_const.mul Complex.continuous_ofReal))
      exact continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
    exact hcoeff
  V_isometry t ξ η := alickiV_isometry hσ ω t ξ.1 η.1
  V_bimod t A ξ B := Subtype.ext (alickiV_bimod hσ ω t A ξ.1 B)
  J :=
    { toFun := fun ξ ↦
        ⟨alickiJ σ inv ξ.1, alickiSubmodule_alickiJ_mem hσ v ω inv hv_star hω_neg hmod ξ.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smulₛₗ _ _ _) }
  J_bimod A ξ B := Subtype.ext (alickiJ_bimod hσ inv A ξ.1 B)
  J_inner ξ η := alickiJ_inner hσ inv ξ.1 η.1
  J_comm_V t ξ := Subtype.ext (alickiJ_comm_V hσ ω inv hω_neg t ξ.1)
  partialMap :=
    { toFun := fun A ↦ ⟨alickiPartial v ω A, by
        simpa [HilbertCStarBimodule.rightAct_one] using
          mem_alickiSubmodule_rightAct_partial v ω A 1⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  partialMap_mul A B := Subtype.ext (alickiPartial_mul v ω A B)
  partialMap_modular t A := Subtype.ext (alickiPartial_modular hσ v ω hmod t A)
  partialMap_J A := Subtype.ext (alickiPartial_J hσ v ω inv hv_star hω_neg hmod A)
  span_eq_top := by
    rw [eq_top_iff]; intro ξ _
    let S : Set (alickiSubmodule v ω) := {ζ : alickiSubmodule v ω |
      ∃ A B : Matrix ι ι ℂ, ζ = HilbertCStarBimodule.rightAct ⟨alickiPartial v ω A,
        by simpa [HilbertCStarBimodule.rightAct_one] using
          mem_alickiSubmodule_rightAct_partial v ω A 1⟩ B}
    change ξ ∈ Submodule.span ℂ S
    have hmem : ξ.1 ∈ alickiSubmodule v ω := ξ.2
    refine Submodule.span_induction (p := fun x hx ↦ (⟨x, hx⟩ : alickiSubmodule v ω) ∈
        Submodule.span ℂ S)
      (fun _ ⟨A, B, h⟩ ↦ Submodule.subset_span ⟨A, B, Subtype.ext h⟩)
      (by convert Submodule.zero_mem _)
      (fun x y hx hy ihx ihy ↦ by convert Submodule.add_mem _ ihx ihy)
      (fun c x hx ih ↦ by convert Submodule.smul_mem _ c ih) hmem
  modInner_partialMap A B := alicki_modInner_partialMap v ω inv hv_star hω_neg A B

/-- Under Alicki's orthogonality and tracelessness conditions `(a)-(c)` on nonzero jump operators,
the family `{1, v_0, ..., v_{d-1}}` is linearly independent in `Matrix ι ι ℂ`. -/
lemma linearIndependent_option_of_alicki [Nonempty ι] {d : ℕ} (v : Fin d → Matrix ι ι ℂ)
    (hv_ne : ∀ j, v j ≠ 0) (hv_tr : ∀ j, normTrace (v j) = 0)
    (hv_orth : ∀ j k, j ≠ k → normTrace ((v j)ᴴ * v k) = 0) :
    LinearIndependent ℂ (fun x : Option (Fin d) ↦ x.elim (1 : Matrix ι ι ℂ) v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc x
  have hc' : c none • (1 : Matrix ι ι ℂ) + ∑ j : Fin d, c (some j) • v j = 0 := by
    simpa [Fintype.sum_option] using hc
  cases x with
  | none =>
    have h0 := congrArg normTrace hc'
    simp only [normTrace_add, normTrace_smul, normTrace_one, mul_one, normTrace_sum, hv_tr,
      mul_zero, Finset.sum_const_zero, add_zero, normTrace_zero] at h0
    exact h0
  | some k =>
    have h0 := congrArg (fun M ↦ normTrace ((v k)ᴴ * M)) hc'
    simp only [Matrix.mul_add, Matrix.mul_smul, normTrace_add, normTrace_smul, Matrix.mul_one,
      Matrix.mul_sum, normTrace_sum, Matrix.mul_zero, normTrace_zero] at h0
    have htr_star : normTrace (v k)ᴴ = 0 := by rw [normTrace_conjTranspose, hv_tr, star_zero]
    rw [htr_star, mul_zero, zero_add] at h0
    have hsum : (∑ j : Fin d, c (some j) * normTrace ((v k)ᴴ * v j)) =
        c (some k) * normTrace ((v k)ᴴ * v k) :=
      Finset.sum_eq_single k (fun j _ hj ↦ by rw [hv_orth k j hj.symm, mul_zero])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)
    rw [hsum] at h0
    have hne : normTrace ((v k)ᴴ * v k) ≠ 0 := by
      rw [ne_eq, normTrace_conjTranspose_mul_self_eq_zero_iff]; exact hv_ne k
    exact (mul_eq_zero.mp h0).resolve_right hne

lemma alickiSubmodule_eq_top_of_linearIndependent [Nonempty ι] {d : ℕ}
    (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ)
    (hli : LinearIndependent ℂ (fun x : Option (Fin d) ↦ x.elim (1 : Matrix ι ι ℂ) v)) :
    alickiSubmodule v ω = ⊤ := by
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x : AlickiTuple d ι, x ∉ alickiSubmodule v ω := by
    by_contra h_all; apply hne; rw [eq_top_iff]; intro y _; push Not at h_all; exact h_all y
  let hOne : (1 : Matrix ι ι ℂ).PosDef := Matrix.PosDef.one
  let U : Submodule ℂ (GNSBimodule (AlickiTuple d ι) hOne) :=
    (alickiSubmodule v ω).map (toGNSBimodule (AlickiTuple d ι) hOne).toLinearMap
  let _ : CompleteSpace U := FiniteDimensional.completeSpace ℂ U
  let ξg : GNSBimodule (AlickiTuple d ι) hOne :=
    toGNSBimodule (AlickiTuple d ι) hOne x -
      U.starProjection (toGNSBimodule (AlickiTuple d ι) hOne x)
  have hξ_ne : ξg ≠ 0 := by
    intro h0
    have hin : toGNSBimodule (AlickiTuple d ι) hOne x ∈ U := by
      rw [sub_eq_zero.mp h0]; exact Submodule.coe_mem _
    rcases hin with ⟨y, hy, hyx⟩
    have hxy : y = x := (toGNSBimodule (AlickiTuple d ι) hOne).injective hyx
    exact hx (hxy ▸ hy)
  let ξ : AlickiTuple d ι := ξg.toVal
  have horth : ∀ A B : Matrix ι ι ℂ,
      gnsBimoduleInner 1 ξ (HilbertCStarBimodule.rightAct (alickiPartial v ω A) B) = 0 := by
    intro A B
    have hmem : toGNSBimodule (AlickiTuple d ι) hOne
        (HilbertCStarBimodule.rightAct (alickiPartial v ω A) B) ∈ U :=
      ⟨_, mem_alickiSubmodule_rightAct_partial v ω A B, rfl⟩
    have hperp := Submodule.starProjection_inner_eq_zero
      (toGNSBimodule (AlickiTuple d ι) hOne x) _ hmem
    dsimp [ξ, ξg] at hperp ⊢
    exact hperp
  have hsum_zero : ∀ A : Matrix ι ι ℂ,
      ∑ j : Fin d, ((Real.exp (-ω j / 4) : ℝ) : ℂ) • ((ξ.val j)ᴴ * (v j * A - A * v j)) = 0 := by
    intro A
    refine eq_zero_of_forall_normTrace_mul_eq_zero fun B ↦ ?_
    have ho : normTrace ((∑ j : Fin d,
        (ξ.val j)ᴴ * (((Real.exp (-ω j / 4) : ℝ) : ℂ) • (v j * A - A * v j) * B)) * 1) = 0 := by
      have ho' := horth A B
      rw [gnsBimoduleInner_def] at ho'
      exact ho'
    rw [Matrix.mul_one, normTrace_sum] at ho
    rw [normTrace_mul_comm B _, Finset.sum_mul, normTrace_sum]
    convert ho using 2 with j _
    rw [Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_smul, ← Matrix.smul_mul]
  let ξ' : Fin d → Matrix ι ι ℂ := fun j ↦ ((Real.exp (-ω j / 4) : ℝ) : ℂ) • (ξ.val j)ᴴ
  let C : Matrix ι ι ℂ := ∑ j : Fin d, ξ' j * v j
  have hCA : ∀ A : Matrix ι ι ℂ, C * A - ∑ j : Fin d, ξ' j * A * v j = 0 := by
    intro A
    have h := hsum_zero A
    simp only [ξ', Matrix.smul_mul, Matrix.mul_sub, smul_sub, C, Finset.sum_mul,
      Matrix.mul_assoc] at h ⊢
    rw [← Finset.sum_sub_distrib]
    exact h
  have hξ_zero : ∀ j : Fin d, ξ.val j = 0 := by
    intro j; ext k r
    have hmat : C r k • (1 : Matrix ι ι ℂ) + ∑ i : Fin d, (-ξ' i r k) • v i = 0 := by
      ext l s
      have he := congrFun (congrFun (hCA (Matrix.single k l (1 : ℂ))) r) s
      have h1 : (C * Matrix.single k l (1 : ℂ)) r s = C r k * if l = s then (1 : ℂ) else 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single k (fun x _ hx ↦ by
            simp [Ne.symm hx]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
        simp [Matrix.single_apply]
      have h2 : ∀ i : Fin d,
          (ξ' i * Matrix.single k l (1 : ℂ) * v i) r s = ξ' i r k * v i l s := by
        intro i
        rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single k (fun x _ hx ↦ by
            simp [Matrix.mul_apply, Ne.symm hx])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]
        simp [Matrix.mul_apply, Matrix.single_apply]
      simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, h1, h2, neg_mul, Finset.sum_neg_distrib, Matrix.zero_apply]
        at he ⊢
      exact he
    have hcoeff : ∀ x : Option (Fin d),
        x.elim (C r k) (fun i ↦ -ξ' i r k) = 0 := by
      refine Fintype.linearIndependent_iff.mp hli (fun x ↦ x.elim (C r k) (fun i ↦ -ξ' i r k)) ?_
      simpa [Fintype.sum_option] using hmat
    have h0 := neg_eq_zero.mp (hcoeff (some j))
    dsimp [ξ'] at h0
    simp only [mul_eq_zero, Complex.ofReal_eq_zero, (Real.exp_pos (-ω j / 4)).ne', false_or,
      map_eq_zero] at h0
    exact h0
  exact hξ_ne (GNSBimodule.ext (alickiTuple_ext hξ_zero))

/-- Full-space first-order differential calculus for `alickiGenerator v ω` on `AlickiTuple d ι`
(`lem:Alicki_fodc`, first part) under linear independence of `{1, v_0, ..., v_{d-1}}`. -/
noncomputable def alickiFullFODC [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ) (inv : Equiv.Perm (Fin d))
    (hv_star : ∀ j, v (inv j) = (v j)ᴴ)
    (hω_neg : ∀ j, ω (inv j) = -ω j)
    (hmod : ∀ j, σ * v j * σ⁻¹ = ((Real.exp (-ω j) : ℝ) : ℂ) • v j)
    (hli : LinearIndependent ℂ (fun x : Option (Fin d) ↦ x.elim (1 : Matrix ι ι ℂ) v)) :
    FirstOrderDiffCalc hσ (alickiGenerator v ω) where
  F := AlickiTuple d ι
  bimodule := instHilbertCStarBimoduleAlickiTuple d
  V := alickiV σ ω
  V_zero := alickiV_zero σ hσ ω
  V_add := alickiV_add σ hσ ω
  V_continuous := alickiV_continuous hσ ω
  V_isometry := alickiV_isometry hσ ω
  V_bimod := alickiV_bimod hσ ω
  J := alickiJ σ inv
  J_bimod := alickiJ_bimod hσ inv
  J_inner := alickiJ_inner hσ inv
  J_comm_V := alickiJ_comm_V hσ ω inv hω_neg
  partialMap := alickiPartial v ω
  partialMap_mul := alickiPartial_mul v ω
  partialMap_modular := alickiPartial_modular hσ v ω hmod
  partialMap_J := alickiPartial_J hσ v ω inv hv_star hω_neg hmod
  span_eq_top := alickiSubmodule_eq_top_of_linearIndependent v ω hli
  modInner_partialMap := alicki_modInner_partialMap v ω inv hv_star hω_neg

omit [DecidableEq ι] in
/-- Canonical involutive permutation on `Fin d` pairing each jump operator $v_j$ with its adjoint
$v_{j^\ast} = v_j^\ast$, uniquely determined by Alicki's orthogonality condition `(a)` and
non-vanishing (`hv_ne`). -/
noncomputable def alickiInvOfOrth [Nonempty ι] {d : ℕ} (v : Fin d → Matrix ι ι ℂ)
    (hv_ne : ∀ j, v j ≠ 0)
    (hv_orth : ∀ j k, j ≠ k → normTrace ((v j)ᴴ * v k) = 0)
    (hv_star : ∀ j, ∃ j', (v j)ᴴ = v j') :
    Equiv.Perm (Fin d) :=
  let f : Fin d → Fin d := fun j ↦ Classical.choose (hv_star j)
  have hf_spec : ∀ j, v (f j) = (v j)ᴴ := fun j ↦ (Classical.choose_spec (hv_star j)).symm
  have huniq : ∀ j k₁ k₂, v k₁ = (v j)ᴴ → v k₂ = (v j)ᴴ → k₁ = k₂ := by
    intro j k₁ k₂ hk₁ hk₂
    by_contra hne
    have horth := hv_orth k₁ k₂ hne
    rw [hk₁, hk₂, ← hk₁, normTrace_conjTranspose_mul_self_eq_zero_iff] at horth
    exact hv_ne k₁ horth
  have hff : ∀ j, f (f j) = j := fun j ↦ by
    refine huniq (f j) (f (f j)) j (hf_spec (f j)) ?_
    rw [hf_spec j, Matrix.conjTranspose_conjTranspose]
  ⟨f, f, hff, hff⟩

omit [DecidableEq ι] in
lemma alickiInvOfOrth_apply [Nonempty ι] {d : ℕ} (v : Fin d → Matrix ι ι ℂ)
    (hv_ne : ∀ j, v j ≠ 0)
    (hv_orth : ∀ j k, j ≠ k → normTrace ((v j)ᴴ * v k) = 0)
    (hv_star : ∀ j, ∃ j', (v j)ᴴ = v j') (j : Fin d) :
    v (alickiInvOfOrth v hv_ne hv_orth hv_star j) = (v j)ᴴ :=
  (Classical.choose_spec (hv_star j)).symm

omit [DecidableEq ι] in
lemma alickiInvOfOrth_unique [Nonempty ι] {d : ℕ} (v : Fin d → Matrix ι ι ℂ)
    (hv_ne : ∀ j, v j ≠ 0)
    (hv_orth : ∀ j k, j ≠ k → normTrace ((v j)ᴴ * v k) = 0)
    (hv_star : ∀ j, ∃ j', (v j)ᴴ = v j') {j k : Fin d} (hk : v k = (v j)ᴴ) :
    k = alickiInvOfOrth v hv_ne hv_orth hv_star j := by
  by_contra hne
  have horth := hv_orth k (alickiInvOfOrth v hv_ne hv_orth hv_star j) hne
  rw [alickiInvOfOrth_apply v hv_ne hv_orth hv_star j, ← hk,
    normTrace_conjTranspose_mul_self_eq_zero_iff] at horth
  exact hv_ne k horth

omit [DecidableEq ι] in
lemma alickiInvOfOrth_involutive [Nonempty ι] {d : ℕ} (v : Fin d → Matrix ι ι ℂ)
    (hv_ne : ∀ j, v j ≠ 0)
    (hv_orth : ∀ j k, j ≠ k → normTrace ((v j)ᴴ * v k) = 0)
    (hv_star : ∀ j, ∃ j', (v j)ᴴ = v j') (j : Fin d) :
    alickiInvOfOrth v hv_ne hv_orth hv_star
      (alickiInvOfOrth v hv_ne hv_orth hv_star j) = j :=
  (alickiInvOfOrth_unique v hv_ne hv_orth hv_star
    (by rw [alickiInvOfOrth_apply v hv_ne hv_orth hv_star j,
      Matrix.conjTranspose_conjTranspose])).symm

/-- Under `hσ : σ.PosDef`, Alicki's modular eigenoperator condition `(d)` forces
$\omega_{j^\ast} = -\omega_j$ whenever $v_{j^\ast} = v_j^\ast$ and $v_j \ne 0$. -/
lemma alicki_omega_neg_of_mod {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ) (inv : Fin d → Fin d)
    (hv_ne : ∀ j, v j ≠ 0)
    (hv_star : ∀ j, v (inv j) = (v j)ᴴ)
    (hmod : ∀ j, σ * v j * σ⁻¹ = ((Real.exp (-ω j) : ℝ) : ℂ) • v j) :
    ∀ j, ω (inv j) = -ω j := by
  intro j
  have hdet : IsUnit σ.det := (Matrix.isUnit_iff_isUnit_det σ).mp hσ.isUnit
  have hσ_herm : σᴴ = σ := hσ.isHermitian.eq
  have hσ_inv_herm : (σ⁻¹)ᴴ = σ⁻¹ := by
    rw [Matrix.conjTranspose_nonsing_inv, hσ_herm]
  have hconj := congrArg Matrix.conjTranspose (hmod j)
  simp only [Matrix.conjTranspose_mul, hσ_inv_herm, hσ_herm, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, ← hv_star j, Matrix.mul_assoc] at hconj
  have hconj' : σ⁻¹ * v (inv j) * σ = ((Real.exp (-ω j) : ℝ) : ℂ) • v (inv j) := by
    simpa only [Matrix.mul_assoc] using hconj
  have hback := congrArg (fun M ↦ σ * M * σ⁻¹) hconj'
  have hlhs : σ * (σ⁻¹ * v (inv j) * σ) * σ⁻¹ = v (inv j) := by
    calc σ * (σ⁻¹ * v (inv j) * σ) * σ⁻¹
        = (σ * σ⁻¹) * v (inv j) * (σ * σ⁻¹) := by simp only [Matrix.mul_assoc]
      _ = v (inv j) := by rw [Matrix.mul_nonsing_inv σ hdet, Matrix.one_mul, Matrix.mul_one]
  rw [hlhs, Matrix.mul_smul, Matrix.smul_mul, hmod (inv j), smul_smul, ← Complex.ofReal_mul,
    ← Real.exp_add] at hback
  have hzero : ((Real.exp (-ω j + -ω (inv j)) - 1 : ℝ) : ℂ) • v (inv j) = 0 := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, ← hback, sub_self]
  rcases smul_eq_zero.mp hzero with hc | hv0
  · have hexp : Real.exp (-ω j + -ω (inv j)) = Real.exp 0 := by
      simpa [Real.exp_zero] using sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hc)
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp, Real.log_exp] at hlog
    linarith
  · exact absurd hv0 (hv_ne (inv j))

/-- Full-space first-order differential calculus for `alickiGenerator v ω` on `AlickiTuple d ι`
constructed directly from Alicki's conditions `(a)–(d)` (`hv_ne`, `hv_orth`, `hv_tr`,
`hv_star`, `hmod`), without requiring a pre-supplied involution, frequency symmetry, or linear
independence witness. -/
noncomputable def alickiFullFODC_of_alicki [Nonempty ι] {σ : Matrix ι ι ℂ} (hσ : σ.PosDef)
    {d : ℕ} (v : Fin d → Matrix ι ι ℂ) (ω : Fin d → ℝ)
    (hv_ne : ∀ j, v j ≠ 0)
    (hv_orth : ∀ j k, j ≠ k → normTrace ((v j)ᴴ * v k) = 0)
    (hv_tr : ∀ j, normTrace (v j) = 0)
    (hv_star : ∀ j, ∃ j', (v j)ᴴ = v j')
    (hmod : ∀ j, σ * v j * σ⁻¹ = ((Real.exp (-ω j) : ℝ) : ℂ) • v j) :
    FirstOrderDiffCalc hσ (alickiGenerator v ω) :=
  let inv := alickiInvOfOrth v hv_ne hv_orth hv_star
  have hinv_star : ∀ j, v (inv j) = (v j)ᴴ :=
    alickiInvOfOrth_apply v hv_ne hv_orth hv_star
  have hω_neg : ∀ j, ω (inv j) = -ω j :=
    alicki_omega_neg_of_mod hσ v ω inv hv_ne hinv_star hmod
  have hli : LinearIndependent ℂ (fun x : Option (Fin d) ↦ x.elim (1 : Matrix ι ι ℂ) v) :=
    linearIndependent_option_of_alicki v hv_ne hv_tr hv_orth
  alickiFullFODC hσ v ω inv hinv_star hω_neg hmod hli

end AlickiCalculi

end QuantumMarkovSemigroup

end Papers.arxiv_2401_05179
