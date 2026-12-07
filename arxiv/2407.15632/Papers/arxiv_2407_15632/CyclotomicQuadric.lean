module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjun Bao, Qing Xiang, Meng Zhao,
   "Partial Difference Sets with Denniston Parameters in Elementary Abelian $p$-Groups",
   arXiv:2407.15632, https://arxiv.org/abs/2407.15632. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15632.EllipticQuadric
public import TauCeti.LinearAlgebra.QuadraticForm.TotallyIsotropic

import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.LinearAlgebra.QuadraticForm.Isometry
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.UInvariant

/-!
# Nonsingular Quadric Character Sums and Cyclotomic Decomposition of Elliptic Quadrics

This module formalizes Section 2 (`arXiv:2407.15632v1`, lines 195–275) of Bao, Xiang, and Zhao,
*Partial Difference Sets with Denniston Parameters in Elementary Abelian $p$-Groups*, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Zero counts and two-valued character sums of nonsingular quadrics**
   (`IsHyperbolicQuadraticForm`, `IsEllipticQuadraticForm`, Lemma 2.3 part 3,
   Lemma 2.4): characteristic-free zero count
   $(q^m - \varepsilon)(q^{m-1} + \varepsilon)$ and Riesz-polar two-valued character sum
   evaluation on $2m$-dimensional finite-field quadratic spaces, specialization to
   `ellipticTraceNormForm` ($\varepsilon = -1$), and concrete boundary and non-self-dual
   counterexamples ($m = 1$ giving $\lambda = -q < 0$, and $x_0 x_1 + x_2^2 + 2 x_3^2$ over
   $\mathbb{F}_5$).
2. **Cyclotomic decomposition of the elliptic quadric** (`cyclotomicClass`,
   `ellipticZeroIndexSet`, `ellipticCyclotomicUnion`, Definition 2.2, Lemma 2.5,
   Lemma 2.6): partition of the nonzero zeros of `ellipticTraceNormForm` into
   $(q^{m-1} - 1)/(q - 1)$ cyclotomic classes of order $(q^m - 1)/(q - 1)$ and evaluation of its
   nontrivial additive character sums.

## Main declarations

* `IsHyperbolicQuadraticForm`, `IsEllipticQuadraticForm`, `stdHyperbolicForm`,
  `isElliptic_ellipticTraceNormForm`: hyperbolic and elliptic quadratic forms in even dimension
  and Lemma 2.3 (part 3).
* `card_zeros_of_isNonsingular`, `sum_polar_char_zeros_of_isNonsingular`,
  `sum_mulAddChar_zeros_ellipticTraceNormForm`: Lemma 2.4.
* `elliptic_m_one_lambda_neg`, `nonSelfDualCounterexampleForm`,
  `nonSelfDualCounterexample_witness`: boundary and non-self-dual counterexamples to Lemma 2.4.
* `cyclotomicClass`, `ellipticZeroIndexSet`, `ellipticCyclotomicUnion`,
  `zeros_ellipticTraceNormForm_eq_ellipticCyclotomicUnion`, `card_ellipticZeroIndexSet`,
  `card_and_symm_ellipticCyclotomicUnion`, `sum_mulAddChar_ellipticCyclotomicUnion`:
  Definition 2.2, Lemma 2.5, and Lemma 2.6.

## Source correspondence

* `main.tex` lines 195–199 (Lemma 2.3, part 3):
  `isElliptic_ellipticTraceNormForm`.
* `main.tex` lines 206–220 (Lemma 2.4):
  `IsHyperbolicQuadraticForm`, `IsEllipticQuadraticForm`, `card_zeros_of_isNonsingular`,
  `sum_polar_char_zeros_of_isNonsingular`, `sum_mulAddChar_zeros_ellipticTraceNormForm`.
* `main.tex` lines 227–275 (Definition 2.2, Lemma 2.5,
  Lemma 2.6): `cyclotomicClass`, `ellipticZeroIndexSet`,
  `ellipticCyclotomicUnion`, `zeros_ellipticTraceNormForm_eq_ellipticCyclotomicUnion`,
  `card_ellipticZeroIndexSet`, `card_and_symm_ellipticCyclotomicUnion`,
  `sum_mulAddChar_ellipticCyclotomicUnion`.
-/

public section

namespace Papers.arxiv_2407_15632

open Finset QuadraticMap

/-! ### 4. Nonsingular Quadrics in Dimension `2m` and Lemma 2.4 -/

section NonsingularQuadricsPDS1

private theorem algebraMap_norm_eq_mul_pow' {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (hEF : Module.finrank F E = 2) (x : E) :
    algebraMap F E (Algebra.norm F x) = x * x ^ Fintype.card F := by
  let _ := Fintype.ofFinite E
  rw [FiniteField.algebraMap_norm_eq_prod_pow F E x, hEF, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.card_eq_fintype_card,
    pow_zero, pow_one, pow_one, one_mul]

private theorem algebraMap_trace_eq_add_pow' {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (hEF : Module.finrank F E = 2) (x : E) :
    algebraMap F E (Algebra.trace F E x) = x + x ^ Fintype.card F := by
  let _ := Fintype.ofFinite E
  rw [FiniteField.algebraMap_trace_eq_sum_pow F E x, hEF, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.card_eq_fintype_card,
    pow_zero, pow_one, pow_one, zero_add]

private theorem pow_card_pow_card_eq_self' {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (hEF : Module.finrank F E = 2) (x : E) :
    (x ^ Fintype.card F) ^ Fintype.card F = x := by
  let _ := Fintype.ofFinite E
  have hcard : Fintype.card E = Fintype.card F ^ 2 := by
    simp only [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E), hEF]
  rw [← pow_mul, ← _root_.sq, ← hcard, FiniteField.pow_card]

private theorem add_pow_card_eq' {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (x y : E) :
    (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F := by
  let _ := Fintype.ofFinite E; exact map_add (FiniteField.frobeniusAlgHom F E) x y

private theorem neg_pow_card_eq' {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (x : E) :
    (-x) ^ Fintype.card F = -(x ^ Fintype.card F) := by
  let _ := Fintype.ofFinite E; exact map_neg (FiniteField.frobeniusAlgHom F E) x

/-- A quadratic form `Q` on a finite-dimensional `K`-space `V` is of *hyperbolic type* if it
admits a totally isotropic subspace `W` of half the ambient dimension (`2 * dim W = dim V`). -/
@[expose] def IsHyperbolicQuadraticForm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) : Prop :=
  ∃ W : Submodule K V, QuadraticMap.IsTotallyIsotropic Q W ∧
    2 * Module.finrank K W = Module.finrank K V

/-- A quadratic form `Q` on a finite-dimensional `K`-space `V` is of *elliptic type* if every
totally isotropic subspace `W` satisfies `2 * dim W + 2 ≤ dim V` and equality holds for some `W`. -/
@[expose] def IsEllipticQuadraticForm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) : Prop :=
  (∀ W : Submodule K V, QuadraticMap.IsTotallyIsotropic Q W →
    2 * Module.finrank K W + 2 ≤ Module.finrank K V) ∧
  ∃ W : Submodule K V, QuadraticMap.IsTotallyIsotropic Q W ∧
    2 * Module.finrank K W + 2 = Module.finrank K V

/-- Characteristic-free standard hyperbolic plane `(x, y) ↦ x * y` on `K × K`. -/
def stdHyperbolicForm (K : Type*) [Field K] : QuadraticForm K (K × K) :=
  QuadraticMap.linMulLin (LinearMap.fst K K K) (LinearMap.snd K K K)

/-- Evaluation formula for `stdHyperbolicForm`. -/
@[simp]
theorem stdHyperbolicForm_apply (K : Type*) [Field K] (p : K × K) :
    stdHyperbolicForm K p = p.1 * p.2 := by rfl

/-- Polar form formula for `stdHyperbolicForm`. -/
@[simp]
theorem polar_stdHyperbolicForm (K : Type*) [Field K] (p q : K × K) :
    QuadraticMap.polar (stdHyperbolicForm K) p q = p.1 * q.2 + p.2 * q.1 := by
  rw [QuadraticMap.polar, stdHyperbolicForm_apply, stdHyperbolicForm_apply,
    stdHyperbolicForm_apply]; dsimp; ring

/-- The standard hyperbolic plane `stdHyperbolicForm K` is nonsingular. -/
theorem isNonsingular_stdHyperbolicForm (K : Type*) [Field K] :
    IsNonsingularQuadraticForm (stdHyperbolicForm K) := by
  intro p _ hpol
  have h1 := hpol (0, 1); have h2 := hpol (1, 0)
  simp only [polar_stdHyperbolicForm, mul_one, mul_zero, add_zero, zero_add] at h1 h2
  ext <;> assumption

private theorem finrank_le_half_of_isTotallyIsotropic {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hB : (QuadraticMap.polarBilin Q).Nondegenerate)
    {W : Submodule K V} (hW : QuadraticMap.IsTotallyIsotropic Q W) :
    2 * Module.finrank K W ≤ Module.finrank K V := by
  let f : W →ₗ[K] Submodule.dualAnnihilator W :=
    { toFun := fun w ↦
        ⟨Q.polarBilin w, (Submodule.mem_dualAnnihilator _).mpr fun v hv ↦ hW.polar_eq_zero w.2 hv⟩
      map_add' := fun _ _ ↦ by ext v; simp
      map_smul' := fun _ _ ↦ by ext v; simp }
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw; rw [LinearMap.mem_ker] at hw
    apply Subtype.ext; apply hB.1 w; intro v
    simpa [f] using congrArg (fun g : Submodule.dualAnnihilator W ↦ (g : Module.Dual K V) v) hw
  have hle := LinearMap.finrank_le_finrank_of_injective hf_inj
  have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq W; omega

private def submoduleProdEquiv {K M₁ M₂ : Type*} [CommRing K] [AddCommGroup M₁] [Module K M₁]
    [AddCommGroup M₂] [Module K M₂] (A : Submodule K M₁) (B : Submodule K M₂) :
    A.prod B ≃ₗ[K] A × B where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun y := ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

private theorem exists_isotropic_partner_of_isNonsingular {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} (hQ : IsNonsingularQuadraticForm Q)
    {w : V} (hw0 : w ≠ 0) (hwQ : Q w = 0) :
    ∃ f : V, Q f = 0 ∧ QuadraticMap.polar Q w f = 1 := by
  have hex : ∃ v₀ : V, QuadraticMap.polar Q w v₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hw0 (hQ w hwQ hall)
  obtain ⟨v₀, hv₀⟩ := hex
  let f₀ : V := (QuadraticMap.polar Q w v₀)⁻¹ • v₀
  have hwf₀ : QuadraticMap.polar Q w f₀ = 1 := by
    rw [QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hv₀]
  refine ⟨f₀ - Q f₀ • w, ?_, ?_⟩
  · rw [sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg, Q.map_smul (Q f₀) w, hwQ,
      smul_zero, add_zero, QuadraticMap.polar_neg_right,
      QuadraticMap.polar_smul_right, QuadraticMap.polar_comm, hwf₀, smul_eq_mul, mul_one,
      add_neg_cancel]
  · rw [QuadraticMap.polar_sub_right, hwf₀, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_self, hwQ, smul_zero, smul_zero, sub_zero]

private theorem exists_isometryEquiv_stdHyperbolicForm_prod {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hQ : IsNonsingularQuadraticForm Q) {w : V} (hw0 : w ≠ 0) (hwQ : Q w = 0) :
    ∃ (U : Submodule K V), Module.finrank K U + 2 = Module.finrank K V ∧
      IsNonsingularQuadraticForm (Q.restrict U) ∧
      Nonempty (Q.IsometryEquiv ((stdHyperbolicForm K).prod (Q.restrict U))) := by
  obtain ⟨f, hfQ, hwf⟩ := exists_isotropic_partner_of_isNonsingular hQ hw0 hwQ
  have hfw : QuadraticMap.polar Q f w = 1 := by rw [QuadraticMap.polar_comm, hwf]
  have hpol_lin : ∀ (a b : K) (z : V),
      QuadraticMap.polar Q (a • w + b • f) z =
        a * QuadraticMap.polar Q w z + b * QuadraticMap.polar Q f z := fun a b z ↦ by
    rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
      QuadraticMap.polar_smul_left, smul_eq_mul, smul_eq_mul]
  let P : Submodule K V := Submodule.span K ({w, f} : Set V)
  let U : Submodule K V := LinearMap.BilinForm.orthogonal Q.polarBilin P
  have hPU_inf : P ⊓ U = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x ⟨hxP, hxU⟩
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hxP
    have hxw := hxU w (Submodule.subset_span (by simp))
    have hxf := hxU f (Submodule.subset_span (by simp))
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, hpol_lin,
      QuadraticMap.polar_self, hwQ, hfw] at hxw
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, hpol_lin,
      hwf, QuadraticMap.polar_self, hfQ] at hxf
    have ha0 : a = 0 := by linear_combination hxf
    have hb0 : b = 0 := by linear_combination hxw
    simp [ha0, hb0]
  have hPU_sup : P ⊔ U = ⊤ := by
    rw [eq_top_iff]; intro v _
    let p : V := QuadraticMap.polar Q f v • w + QuadraticMap.polar Q w v • f
    have hp : p ∈ P := Submodule.add_mem P
      (Submodule.smul_mem P _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem P _ (Submodule.subset_span (by simp)))
    have hv_sub : v - p ∈ U := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro y hy
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
      simp only [p, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_add_left,
        QuadraticMap.polar_sub_right, QuadraticMap.polar_add_right,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
        QuadraticMap.polar_self, hwQ, hfQ, hwf, hfw, smul_zero, smul_eq_mul, mul_one]; ring
    rw [← add_sub_cancel p v]; exact Submodule.add_mem_sup hp hv_sub
  have hP_dim : Module.finrank K P = 2 := by
    have hli : LinearIndependent K ![w, f] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      rw [Fin.sum_univ_two] at hc; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have hcw := congrArg (fun z ↦ QuadraticMap.polar Q z w) hc
      have hcf := congrArg (fun z ↦ QuadraticMap.polar Q z f) hc
      rw [hpol_lin, QuadraticMap.polar_self, hwQ, hfw, QuadraticMap.polar_zero_left] at hcw
      rw [hpol_lin, hwf, QuadraticMap.polar_self, hfQ, QuadraticMap.polar_zero_left] at hcf
      intro i; fin_cases i <;> dsimp
      · linear_combination hcf
      · linear_combination hcw
    have hsp : Submodule.span K (Set.range ![w, f]) = P := by
      have hr : Set.range ![w, f] = ({w, f} : Set V) := by ext x; simp [or_comm]
      rw [hr]
    rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
  have hU_ns : IsNonsingularQuadraticForm (Q.restrict U) := by
    intro u hQu hpol
    apply Subtype.ext; apply hQ u hQu; intro v
    obtain ⟨p, hp, u', hu', hv_eq⟩ :=
      Submodule.mem_sup.mp (hPU_sup ▸ Submodule.mem_top (x := v))
    have hup : QuadraticMap.polar Q u p = 0 := by
      rw [QuadraticMap.polar_comm]; exact u.2 p hp
    have hup' : QuadraticMap.polar Q u u' = 0 := hpol ⟨u', hu'⟩
    rw [← hv_eq, QuadraticMap.polar_add_right, hup, hup', add_zero]
  have hsum := Submodule.finrank_add_eq_of_isCompl
    ⟨disjoint_iff.mpr hPU_inf, codisjoint_iff.mpr hPU_sup⟩
  refine ⟨U, by omega, hU_ns, ⟨?_⟩⟩
  refine
    { toFun := fun v ↦ ((QuadraticMap.polar Q f v, QuadraticMap.polar Q w v),
        ⟨v - (QuadraticMap.polar Q f v • w + QuadraticMap.polar Q w v • f), ?_⟩)
      invFun := fun q ↦ q.1.1 • w + q.1.2 • f + (q.2 : V)
      map_add' := fun _ _ ↦ by ext <;> simp [QuadraticMap.polar_add_right, add_smul]; module
      map_smul' := fun _ _ ↦ by ext <;> simp [QuadraticMap.polar_smul_right, mul_smul]; module
      left_inv := fun v ↦ add_sub_cancel _ v
      right_inv := fun ⟨⟨a, b⟩, ⟨u, hu⟩⟩ ↦ by
        have huw : QuadraticMap.polar Q w u = 0 := hu w (Submodule.subset_span (by simp))
        have huf : QuadraticMap.polar Q f u = 0 := hu f (Submodule.subset_span (by simp))
        ext
        · simp [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
            QuadraticMap.polar_self, hfQ, hfw, huf]
        · simp [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
            QuadraticMap.polar_self, hwQ, hwf, huw]
        · simp [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
            QuadraticMap.polar_self, hwQ, hfQ, hwf, hfw, huw, huf]
      map_app' := fun v ↦ ?_ }
  · rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_add_left,
      QuadraticMap.polar_sub_right, QuadraticMap.polar_add_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_self, hwQ, hfQ, hwf, hfw, smul_zero, smul_eq_mul, mul_one]; ring
  · set a := QuadraticMap.polar Q f v; set b := QuadraticMap.polar Q w v
    set u := v - (a • w + b • f)
    have huw : QuadraticMap.polar Q w u = 0 := by
      simp only [u, a, b, QuadraticMap.polar_sub_right, QuadraticMap.polar_add_right,
        QuadraticMap.polar_smul_right, QuadraticMap.polar_self, hwQ, hwf, smul_zero,
        smul_eq_mul, mul_one]; ring
    have huf : QuadraticMap.polar Q f u = 0 := by
      simp only [u, a, b, QuadraticMap.polar_sub_right, QuadraticMap.polar_add_right,
        QuadraticMap.polar_smul_right, QuadraticMap.polar_self, hfQ, hfw, smul_zero,
        smul_eq_mul, mul_one]; ring
    have hu_orth : u ∈ U := by
      rw [LinearMap.BilinForm.mem_orthogonal_iff]
      intro y hy; obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hy
      simp only [u, a, b, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_add_left,
        QuadraticMap.polar_sub_right, QuadraticMap.polar_add_right,
        QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
        QuadraticMap.polar_self, hwQ, hfQ, hwf, hfw, smul_zero, smul_eq_mul, mul_one]; ring
    calc ((stdHyperbolicForm K).prod (Q.restrict U)) ((a, b), ⟨u, hu_orth⟩)
        = a * b + Q u := rfl
      _ = Q (a • w + b • f) + Q u + QuadraticMap.polar Q (a • w + b • f) u := by
        rw [QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, hwQ, hfQ, smul_zero, smul_zero,
          zero_add, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hwf,
          smul_eq_mul, smul_eq_mul, mul_one, QuadraticMap.polar_add_left,
          QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left, huw, huf]; ring
      _ = Q ((a • w + b • f) + u) := (QuadraticMap.map_add Q _ _).symm
      _ = Q v := congrArg Q (by simp [u])

private theorem card_fiber_of_anisotropic_finrank_two {K U : Type*} [Field K] [Fintype K]
    [DecidableEq K] [AddCommGroup U] [Module K U] [FiniteDimensional K U] [Fintype U]
    (hU : Module.finrank K U = 2) {Q : QuadraticForm K U} (hani : Q.Anisotropic)
    {c : K} (hc : c ≠ 0) :
    (Finset.univ.filter fun u : U ↦ Q u = c).card =
      Fintype.card K + 1 := by
  classical
  let B : Module.Basis (Fin 2) K U := Module.finBasisOfFinrankEq K U hU
  have hd₁ : Q (B 0) ≠ 0 := fun h0 ↦ B.ne_zero 0 (hani (B 0) h0)
  let t : K := QuadraticMap.polar Q (B 0) (B 1); let d₂ : K := Q (B 1)
  let P : Polynomial K :=
    Polynomial.C (Q (B 0)) * Polynomial.X ^ 2 + Polynomial.C t * Polynomial.X + Polynomial.C d₂
  have hP_deg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  have hP_noroot : ∀ r : K, Polynomial.eval r P ≠ 0 := by
    intro r hr
    have hv : r • B 0 + B 1 ≠ 0 := fun h0 ↦ by
      have hc1 := congrArg (fun v ↦ B.repr v 1) h0; simp at hc1
    have hQv : Q (r • B 0 + B 1) = 0 := by
      rw [QuadraticMap.map_add Q, Q.map_smul, QuadraticMap.polar_smul_left,
        smul_eq_mul, smul_eq_mul]
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X] at hr
      dsimp only [t, d₂] at hr; linear_combination hr
    exact hv (hani _ hQv)
  have hP_irred : Irreducible P := by
    refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
    have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hP_deg
    have ha0 : a ≠ 0 := fun h0 ↦ hP0 (by simp [hab, h0])
    have hb0 : b ≠ 0 := fun h0 ↦ hP0 (by simp [hab, h0])
    have hdeg := Polynomial.natDegree_mul ha0 hb0; rw [← hab, hP_deg] at hdeg
    by_cases hadeg : a.natDegree = 0
    · exact Or.inl (Polynomial.isUnit_iff_degree_eq_zero.mpr
        ((Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp hadeg).antisymm
          (Polynomial.zero_le_degree_iff.mpr ha0)))
    · by_cases hbdeg : b.natDegree = 0
      · exact Or.inr (Polynomial.isUnit_iff_degree_eq_zero.mpr
          ((Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp hbdeg).antisymm
            (Polynomial.zero_le_degree_iff.mpr hb0)))
      · exfalso
        obtain ⟨r, hr⟩ :=
          Polynomial.exists_root_of_natDegree_eq_one (by omega : a.natDegree = 1)
        apply hP_noroot r; rw [hab, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hr, zero_mul]
  let _ : Fact (Irreducible P) := ⟨hP_irred⟩; let L := AdjoinRoot P
  have hL_fin : Module.finrank K L = 2 := by
    rw [← hP_deg]; exact (AdjoinRoot.powerBasis hP_irred.ne_zero).finrank
  have _ : Module.Finite K L := (AdjoinRoot.powerBasis hP_irred.ne_zero).finite
  have _ : Finite K := Finite.of_fintype K; have _ : Finite L := Module.finite_of_finite (R := K)
  let _ := Fintype.ofFinite L; let ι := algebraMap K L; let α : L := AdjoinRoot.root P
  have hα_not_mem : α ∉ Set.range ι := by
    rintro ⟨r, hr⟩; apply hP_noroot r
    have hmap : ι (Polynomial.eval r P) = 0 := by
      rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, hr, ← Polynomial.aeval_def,
        AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    exact ι.injective (hmap.trans (map_zero _).symm)
  have hα_pow_ne : α ^ Fintype.card K ≠ α := fun heq ↦ hα_not_mem <| by
    have hmem : α ∈ IntermediateField.frobeniusPow K L 1 := by
      rw [IntermediateField.mem_frobeniusPow, pow_one, Nat.card_eq_fintype_card]; exact heq
    rwa [IntermediateField.frobeniusPow_one, IntermediateField.mem_bot] at hmem
  have hq1 : ι (Q (B 0)) * α ^ 2 + ι t * α + ι d₂ = 0 := by
    have hrt : Polynomial.aeval (AdjoinRoot.root P) P = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simpa only [P, ι, Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X] using hrt
  have hq2 : ι (Q (B 0)) * (α ^ Fintype.card K) ^ 2 + ι t * α ^ Fintype.card K + ι d₂ = 0 := by
    have h1 := congrArg (fun z : L ↦ z ^ Fintype.card K) hq1
    rw [zero_pow Fintype.card_ne_zero, add_pow_card_eq', add_pow_card_eq', mul_pow, mul_pow,
      ← map_pow, FiniteField.pow_card, ← map_pow, FiniteField.pow_card,
      ← map_pow, FiniteField.pow_card, ← pow_mul, mul_comm 2, pow_mul] at h1; exact h1
  have hd1L : ι (Q (B 0)) ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ ι.injective (mem_nonZeroDivisors_of_ne_zero hd₁)
  have hd1_map : ι (Q (B 0))⁻¹ * ι (Q (B 0)) = 1 := by rw [← map_mul, inv_mul_cancel₀ hd₁, map_one]
  have hsum_α : α ^ Fintype.card K + α = -ι ((Q (B 0))⁻¹ * t) := by
    have hdiff : ι (Q (B 0)) * (α ^ Fintype.card K - α) *
        (α ^ Fintype.card K + α + ι ((Q (B 0))⁻¹ * t)) = 0 := by
      calc ι (Q (B 0)) * (α ^ Fintype.card K - α) *
            (α ^ Fintype.card K + α + ι ((Q (B 0))⁻¹ * t))
          = (ι (Q (B 0)) * (α ^ Fintype.card K) ^ 2 + ι t * α ^ Fintype.card K + ι d₂) -
            (ι (Q (B 0)) * α ^ 2 + ι t * α + ι d₂) +
            (α ^ Fintype.card K - α) * ι t * (ι (Q (B 0))⁻¹ * ι (Q (B 0)) - 1) := by
            rw [map_mul]; ring
        _ = 0 := by rw [hq2, hq1, hd1_map]; ring
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hd1L (sub_ne_zero.mpr hα_pow_ne)))
  have hprod_α : α * α ^ Fintype.card K = ι ((Q (B 0))⁻¹ * d₂) := by
    have h1 : α * α ^ Fintype.card K = α * (-ι ((Q (B 0))⁻¹ * t) - α) := by
      linear_combination α * hsum_α
    rw [h1, map_mul, map_mul]
    calc α * (-(ι (Q (B 0))⁻¹ * ι t) - α)
        = -(ι (Q (B 0))⁻¹ * (ι (Q (B 0)) * α ^ 2 + ι t * α + ι d₂)) +
          ι (Q (B 0))⁻¹ * ι d₂ + α ^ 2 * (ι (Q (B 0))⁻¹ * ι (Q (B 0)) - 1) := by ring
      _ = ι (Q (B 0))⁻¹ * ι d₂ := by rw [hq1, hd1_map]; ring
  let φ : U →ₗ[K] L :=
    { toFun := fun u ↦ ι (B.repr u 0) - ι (B.repr u 1) * α
      map_add' := fun _ _ ↦ by simp [ι, map_add]; ring
      map_smul' := fun _ _ ↦ by simp [ι, Algebra.smul_def, map_mul]; ring }
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu; rw [LinearMap.mem_ker] at hu
    dsimp [φ] at hu
    have h1 : B.repr u 1 = 0 := by
      by_contra hne; apply hα_not_mem; refine ⟨B.repr u 0 * (B.repr u 1)⁻¹, ?_⟩
      rw [map_mul]
      have hmul : ι (B.repr u 1) * α = ι (B.repr u 0) := sub_eq_zero.mp hu |>.symm
      rw [← hmul, mul_comm (ι (B.repr u 1)) α, mul_assoc, ← map_mul,
        mul_inv_cancel₀ hne, map_one, mul_one]
    have h0 : B.repr u 0 = 0 := by
      simp only [h1, map_zero, zero_mul, sub_zero] at hu
      exact ι.injective (hu.trans (map_zero _).symm)
    apply B.repr.injective; ext i; fin_cases i <;> simp [h0, h1]
  let equivUL : U ≃ₗ[K] L := LinearEquiv.ofBijective φ
    ⟨hφ_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hU.trans hL_fin.symm)).mp hφ_inj⟩
  have hnorm_eq : ∀ u : U, Algebra.norm K (equivUL u) = (Q (B 0))⁻¹ * Q u := by
    intro u
    have hu_exp : u = B.repr u 0 • B 0 + B.repr u 1 • B 1 := by
      have hsum := B.sum_repr u; rw [Fin.sum_univ_two] at hsum; exact hsum.symm
    have hQu : Q u =
        Q (B 0) * B.repr u 0 ^ 2 + t * B.repr u 0 * B.repr u 1 + d₂ * B.repr u 1 ^ 2 := by
      conv_lhs => rw [hu_exp]
      rw [QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      dsimp [t, d₂]; ring
    change Algebra.norm K (φ u) = _; rw [hQu]; apply ι.injective; dsimp [φ]
    rw [map_mul, algebraMap_norm_eq_mul_pow' hL_fin, sub_eq_add_neg, add_pow_card_eq',
      neg_pow_card_eq', mul_pow, ← map_pow, FiniteField.pow_card, ← map_pow, FiniteField.pow_card]
    calc (ι (B.repr u 0) + -(ι (B.repr u 1) * α)) *
          (ι (B.repr u 0) + -(ι (B.repr u 1) * α ^ Fintype.card K))
        = (ι (B.repr u 0)) ^ 2 - ι (B.repr u 0) * ι (B.repr u 1) * (α ^ Fintype.card K + α) +
            (ι (B.repr u 1)) ^ 2 * (α * α ^ Fintype.card K) := by ring
      _ = (ι (B.repr u 0)) ^ 2 - ι (B.repr u 0) * ι (B.repr u 1) * (-ι ((Q (B 0))⁻¹ * t)) +
            (ι (B.repr u 1)) ^ 2 * ι ((Q (B 0))⁻¹ * d₂) := by rw [hsum_α, hprod_α]
      _ = ι (Q (B 0))⁻¹ *
            ι (Q (B 0) * B.repr u 0 ^ 2 + t * B.repr u 0 * B.repr u 1 + d₂ * B.repr u 1 ^ 2) +
          (ι (B.repr u 0)) ^ 2 * (1 - ι (Q (B 0))⁻¹ * ι (Q (B 0))) := by
          simp only [map_add, map_mul, map_pow]; ring
      _ = ι (Q (B 0))⁻¹ *
            ι (Q (B 0) * B.repr u 0 ^ 2 + t * B.repr u 0 * B.repr u 1 + d₂ * B.repr u 1 ^ 2) := by
          rw [hd1_map]; ring
  have hcard_eq : (Finset.univ.filter fun u : U ↦ Q u = c).card =
      Nat.card {z : L // Algebra.norm K z = (Q (B 0))⁻¹ * c} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun u _ ↦ equivUL u)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hnorm_eq, (Finset.mem_filter.mp hu).2]⟩)
      (fun _ _ _ _ h ↦ equivUL.injective h)
      (fun z hz ↦ ⟨equivUL.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hn := hnorm_eq (equivUL.symm z)
        rw [equivUL.apply_symm_apply, (Finset.mem_filter.mp hz).2] at hn
        exact mul_left_cancel₀ (inv_ne_zero hd₁) hn.symm⟩, equivUL.apply_symm_apply z⟩)
  rw [hcard_eq, FiniteField.natCard_norm_fiber_of_ne_zero (mul_ne_zero (inv_ne_zero hd₁) hc)]
  have hcardL : Nat.card L = Fintype.card K ^ 2 := by
    simp only [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K) (V := L), hL_fin]
  rw [hcardL, Nat.card_eq_fintype_card]
  set q := Fintype.card K; have hq : 1 < q := Fintype.one_lt_card
  have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
  rw [hfac, Nat.mul_div_cancel _ (by omega)]

private theorem gaussSum_stdHyperbolicForm {K : Type*} [Field K] [Fintype K]
    {a : K} (ha : a ≠ 0) :
    ∑ p : K × K, canonicalAddChar K (a * stdHyperbolicForm K p) = (Fintype.card K : ℂ) := by
  classical
  rw [Fintype.sum_prod_type]
  have hstd : ∀ p : K × K, stdHyperbolicForm K p = p.1 * p.2 := stdHyperbolicForm_apply K
  have hinner : ∀ x : K,
      (∑ y : K, canonicalAddChar K (a * (x * y))) =
        if x = 0 then (Fintype.card K : ℂ) else 0 := by
    intro x; split_ifs with hx
    · subst hx; simp
    · rw [canonicalAddChar_def]
      simpa only [AddChar.mulShift_apply, mul_assoc] using AddChar.sum_eq_zero_of_ne_one
        (AddChar.FiniteField.isPrimitive_stdAddChar K (mul_ne_zero ha hx))
  simp_rw [hstd, hinner]; simp

private theorem gaussSum_anisotropic_finrank_two {K U : Type*} [Field K] [Fintype K]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U] [Fintype U]
    (hU : Module.finrank K U = 2) {Q : QuadraticForm K U} (hani : Q.Anisotropic)
    {a : K} (ha : a ≠ 0) :
    ∑ u : U, canonicalAddChar K (a * Q u) = -(Fintype.card K : ℂ) := by
  classical
  have hpart : (Finset.univ : Finset U) =
      insert 0 ((Finset.univ.erase 0).biUnion fun c ↦ Finset.univ.filter fun u : U ↦ Q u = c) := by
    ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_erase,
      Finset.mem_filter, true_and, true_iff]
    by_cases hu0 : u = 0
    · exact Or.inl hu0
    · exact Or.inr ⟨Q u, ⟨fun hQu ↦ hu0 (hani u hQu), trivial⟩, rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.erase (0 : K)) : Set K)
      (fun c ↦ Finset.univ.filter fun u : U ↦ Q u = c) := by
    intro c₁ _ c₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro u hu₁ hu₂
    exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  rw [hpart, Finset.sum_insert (by simp), Finset.sum_biUnion hdisj]
  have hterm : ∀ c ∈ Finset.univ.erase (0 : K),
      (∑ u ∈ Finset.univ.filter fun u : U ↦ Q u = c, canonicalAddChar K (a * Q u)) =
        ((Fintype.card K + 1 : ℕ) : ℂ) * canonicalAddChar K (a * c) := by
    intro c hc
    have hcongr : ∑ u ∈ Finset.univ.filter fun u : U ↦ Q u = c, canonicalAddChar K (a * Q u) =
        ∑ _u ∈ Finset.univ.filter fun u : U ↦ Q u = c, canonicalAddChar K (a * c) :=
      Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul,
      card_fiber_of_anisotropic_finrank_two hU hani (Finset.mem_erase.mp hc).1]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hpunc' : ∑ c ∈ Finset.univ.erase (0 : K), canonicalAddChar K (a * c) = -1 := by
    rw [canonicalAddChar_def]; simpa only [mul_comm a] using
      AddChar.sum_mulShift_erase_zero_of_ne_zero (AddChar.FiniteField.isPrimitive_stdAddChar K) ha
  rw [hpunc', map_zero, mul_zero, AddChar.map_zero_eq_one, Nat.cast_add, Nat.cast_one]; ring

private theorem liftHyperbolicSubspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {U : Submodule K V} {Q : QuadraticForm K V}
    (e : Q.IsometryEquiv ((stdHyperbolicForm K).prod (Q.restrict U)))
    {W₀ : Submodule K U} (hW₀_ti : (Q.restrict U).IsTotallyIsotropic W₀) :
    ∃ W : Submodule K V, QuadraticMap.IsTotallyIsotropic Q W ∧
      Module.finrank K W = Module.finrank K W₀ + 1 := by
  let L0 : Submodule K (K × K) := Submodule.span K ({(1, 0)} : Set (K × K))
  let W' : Submodule K ((K × K) × U) := L0.prod W₀
  refine ⟨W'.map e.symm.toLinearMap, ?_, ?_⟩
  · rw [QuadraticMap.isTotallyIsotropic_iff]; intro v hv
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hv
    change Q (e.symm z) = 0; rw [e.symm.map_app, QuadraticMap.prod_apply, stdHyperbolicForm_apply]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz.1
    rw [← hc, hW₀_ti.apply_eq_zero hz.2]; simp
  · have hspan1 : Module.finrank K L0 = 1 := finrank_span_singleton (by simp)
    rw [LinearEquiv.finrank_map_eq, (submoduleProdEquiv L0 W₀).finrank_eq,
      Module.finrank_prod, hspan1]; omega

private theorem exists_normalForm_of_isNonsingular {K : Type*} [Field K] [Fintype K] :
    ∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V],
      Module.finrank K V = 2 * m → ∀ {Q : QuadraticForm K V},
        IsNonsingularQuadraticForm Q →
        ∃ (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
          (ε = 1 ↔ IsHyperbolicQuadraticForm Q) ∧
          (ε = -1 ↔ IsEllipticQuadraticForm Q) ∧
          ∀ {a : K}, a ≠ 0 →
            (let _ := Fintype.ofFinite V
             ∑ x : V, canonicalAddChar K (a * Q x) = (ε : ℂ) * (Fintype.card K : ℂ) ^ m) := by
  intro m; induction m with
  | zero =>
    intro V _ _ _ _ hdim Q _
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hdim
    refine ⟨1, Or.inl rfl,
      ⟨fun _ ↦ ⟨⊥, QuadraticMap.isTotallyIsotropic_bot, by simp [hdim]⟩, fun _ ↦ rfl⟩,
      ⟨fun h ↦ by omega, fun ⟨_, _, _, h2⟩ ↦ by omega⟩,
      fun _ ↦ by
        let _ : Unique V := uniqueOfSubsingleton 0
        simp [Subsingleton.elim (default : V) 0, AddChar.map_zero_eq_one]⟩
  | succ m ih =>
    intro V _ _ _ _ hdim Q hQ
    classical
    have _ : Finite K := Finite.of_fintype K
    by_cases hani : Q.Anisotropic
    · have hm0 : m = 0 := by
        by_contra hm
        obtain ⟨w, hw0, hwQ⟩ := QuadraticForm.exists_ne_zero_eq_zero_of_finite_of_finrank_ge_three
          Q (by omega : 3 ≤ Module.finrank K V)
        exact hw0 (hani w hwQ)
      subst hm0; simp only [Nat.zero_add, mul_one] at hdim
      refine ⟨-1, Or.inr rfl, ?_, ?_, ?_⟩
      · refine ⟨fun h ↦ by omega, fun ⟨W, hW, hWdim⟩ ↦ ?_⟩
        have hWne : W ≠ ⊥ := fun hbot ↦ by subst hbot; simp [hdim] at hWdim
        obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
        exact False.elim (hw0 (hani w (hW.apply_eq_zero hwW)))
      · refine ⟨fun _ ↦ ⟨fun W hW ↦ ?_,
          ⟨⊥, QuadraticMap.isTotallyIsotropic_bot, by simp [hdim]⟩⟩, fun _ ↦ rfl⟩
        have hWbot : W = ⊥ :=
          (Submodule.eq_bot_iff W).mpr fun w hw ↦ hani w (hW.apply_eq_zero hw)
        simp [hWbot, hdim]
      · intro a ha
        let _ := Fintype.ofFinite V
        simpa using gaussSum_anisotropic_finrank_two hdim hani ha
    · rw [QuadraticMap.not_anisotropic_iff_exists] at hani
      obtain ⟨w, hw0, hwQ⟩ := hani
      obtain ⟨U, hUdim, hUns, ⟨e⟩⟩ := exists_isometryEquiv_stdHyperbolicForm_prod hQ hw0 hwQ
      have _ : Finite U := Module.finite_of_finite (R := K)
      obtain ⟨ε, hε_pm, hε_hyp, hε_ell, hε_gauss⟩ :=
        ih (by omega : Module.finrank K U = 2 * m) hUns
      have h_hyp_iff : ε = 1 ↔ IsHyperbolicQuadraticForm Q := by
        constructor
        · intro h1; obtain ⟨W₀, hW₀_ti, hW₀_dim⟩ := hε_hyp.mp h1
          obtain ⟨W, hW_ti, hW_dim⟩ := liftHyperbolicSubspace e hW₀_ti; exact ⟨W, hW_ti, by omega⟩
        · rintro ⟨W, hW_ti, hW_dim⟩; refine hε_hyp.mpr ?_
          let W' : Submodule K ((K × K) × U) := W.map e.toLinearMap
          have hW'_ti : ((stdHyperbolicForm K).prod (Q.restrict U)).IsTotallyIsotropic W' := by
            rw [QuadraticMap.isTotallyIsotropic_iff]; rintro z hz
            obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hz
            change ((stdHyperbolicForm K).prod (Q.restrict U)) (e v) = 0
            rw [e.map_app]; exact hW_ti.apply_eq_zero hv
          have hW'_dim : Module.finrank K W' = m + 1 := by rw [LinearEquiv.finrank_map_eq]; omega
          let proj1 : ((K × K) × U) →ₗ[K] (K × K) := LinearMap.fst K (K × K) U
          let Wker : Submodule K ((K × K) × U) := W' ⊓ LinearMap.ker proj1
          let K₀ : Submodule K U := Wker.comap (LinearMap.inr K (K × K) U)
          have hK₀_ti : (Q.restrict U).IsTotallyIsotropic K₀ := by
            rw [QuadraticMap.isTotallyIsotropic_iff]; intro u hu
            simpa using hW'_ti.apply_eq_zero hu.1
          let φK : Wker →ₗ[K] K₀ :=
            { toFun := fun x ↦ ⟨x.1.2, ⟨by
                have hx_eq : ((0 : K × K), x.1.2) = x.1 := Prod.ext x.2.2.symm rfl
                change ((0 : K × K), x.1.2) ∈ W'; rw [hx_eq]; exact x.2.1, rfl⟩⟩
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl }
          have hφK_bij : Function.Bijective φK :=
            ⟨fun x y hxy ↦
                Subtype.ext (Prod.ext (x.2.2.trans y.2.2.symm) (congrArg Subtype.val hxy)),
             fun ⟨u, hu⟩ ↦ ⟨⟨((0, 0), u), ⟨hu.1, rfl⟩⟩, rfl⟩⟩
          have hK₀_fin : Module.finrank K K₀ = Module.finrank K Wker :=
            (LinearEquiv.ofBijective φK hφK_bij).finrank_eq.symm
          have hndU := (isNonsingular_iff_polar_nondegenerate_of_even_finrank_of_finite
            (Q.restrict U) ⟨m, by omega⟩).mp hUns
          have hK₀_le := finrank_le_half_of_isTotallyIsotropic hndU hK₀_ti
          have hrank := LinearMap.finrank_range_add_finrank_ker (proj1.domRestrict W')
          have hker_eq : LinearMap.ker (proj1.domRestrict W') = Wker.comap W'.subtype := by
            ext x; simp [Wker, proj1]
          have hker_fin : Module.finrank K (LinearMap.ker (proj1.domRestrict W')) =
              Module.finrank K Wker := by
            rw [hker_eq, ← Submodule.finrank_map_subtype_eq W' (Wker.comap W'.subtype),
              Submodule.map_comap_eq_of_le ((Submodule.range_subtype W').symm ▸ inf_le_left)]
          have hrange_bound : Module.finrank K (LinearMap.range (proj1.domRestrict W')) ≤ 2 := by
            have hle := Submodule.finrank_le (LinearMap.range (proj1.domRestrict W'))
            simp only [Module.finrank_prod, Module.finrank_self] at hle; omega
          by_cases hWker_ge : m ≤ Module.finrank K Wker
          · exact ⟨K₀, hK₀_ti, by omega⟩
          · have h2 : Module.finrank K (LinearMap.range (proj1.domRestrict W')) = 2 := by omega
            have htop : LinearMap.range (proj1.domRestrict W') = ⊤ :=
              Submodule.eq_top_of_finrank_eq (by simp [h2])
            obtain ⟨⟨z₁, hz₁W⟩, hz₁p⟩ :=
              LinearMap.mem_range.mp (htop ▸ Submodule.mem_top (x := (1, 0)))
            obtain ⟨⟨z₂, hz₂W⟩, hz₂p⟩ :=
              LinearMap.mem_range.mp (htop ▸ Submodule.mem_top (x := (0, 1)))
            have hz₁_fst : z₁.1 = (1, 0) := hz₁p; have hz₂_fst : z₂.1 = (0, 1) := hz₂p
            let u₁ : U := z₁.2
            have hQu₁ : (Q.restrict U) u₁ = 0 := by
              have hq1 := hW'_ti.apply_eq_zero hz₁W
              simpa [QuadraticMap.prod_apply, stdHyperbolicForm_apply, hz₁_fst, u₁] using hq1
            have horth_u₁ : ∀ u ∈ K₀, QuadraticMap.polar (Q.restrict U) u₁ u = 0 := by
              intro u hu
              have hpol := hW'_ti.polar_eq_zero hz₁W hu.1
              simpa [QuadraticMap.polar, QuadraticMap.prod_apply, stdHyperbolicForm_apply,
                hz₁_fst, u₁] using hpol
            let L₁ : Submodule K U := Submodule.span K ({u₁} : Set U)
            have hu₁_not_mem : u₁ ∉ K₀ := by
              intro hu₁K
              have hz₁_ker : ((0, 0), u₁) ∈ W' := hu₁K.1
              have h10 : ((1, 0), (0 : U)) ∈ W' := by
                have heq : z₁ - ((0, 0), u₁) = ((1, 0), (0 : U)) := by
                  ext <;> simp [hz₁_fst, u₁]
                rw [← heq]; exact W'.sub_mem hz₁W hz₁_ker
              have hpol12 := hW'_ti.polar_eq_zero h10 hz₂W
              simp only [QuadraticMap.polar, QuadraticMap.prod_apply, stdHyperbolicForm_apply,
                hz₂_fst, Prod.fst_add, Prod.snd_add, mul_one, mul_zero, add_zero, zero_add,
                map_zero] at hpol12
              exact one_ne_zero (by linear_combination hpol12 : (1 : K) = 0)
            have hK₀L₁_inf : K₀ ⊓ L₁ = ⊥ := by
              rw [Submodule.eq_bot_iff]; intro u ⟨huK, huL⟩
              obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp huL
              by_cases hc0 : c = 0
              · simp [hc0]
              · exact absurd (by simpa [hc0] using K₀.smul_mem c⁻¹ huK) hu₁_not_mem
            have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ hu₁_not_mem (h0 ▸ K₀.zero_mem)
            have hL₁_dim : Module.finrank K L₁ = 1 := finrank_span_singleton hu₁_ne
            have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq K₀ L₁
            rw [hK₀L₁_inf, finrank_bot, add_zero] at hsup_dim
            have hK₀L₁_ti : (Q.restrict U).IsTotallyIsotropic (K₀ ⊔ L₁) := by
              rw [QuadraticMap.isTotallyIsotropic_iff]; intro x hx
              obtain ⟨k, hk, l, hl, rfl⟩ := Submodule.mem_sup.mp hx
              obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hl
              rw [QuadraticMap.map_add (f := Q.restrict U) k (c • u₁), hK₀_ti.apply_eq_zero hk,
                QuadraticMap.map_smul, hQu₁, smul_zero, zero_add, zero_add,
                QuadraticMap.polar_smul_right, QuadraticMap.polar_comm, horth_u₁ k hk, smul_zero]
            exact ⟨K₀ ⊔ L₁, hK₀L₁_ti, by omega⟩
      refine ⟨ε, hε_pm, h_hyp_iff, ?_, ?_⟩
      · constructor
        · intro hm1
          have hnot_hyp : ¬ IsHyperbolicQuadraticForm Q := fun hh ↦ by
            have h1 := h_hyp_iff.mpr hh; omega
          obtain ⟨W₀, hW₀_ti, hW₀_dim⟩ := (hε_ell.mp hm1).2
          obtain ⟨W, hW_ti, hW_dim⟩ := liftHyperbolicSubspace e hW₀_ti
          refine ⟨fun T hT ↦ ?_, ⟨W, hW_ti, by omega⟩⟩
          by_contra hgt
          have hndV := (isNonsingular_iff_polar_nondegenerate_of_even_finrank_of_finite
            Q ⟨m + 1, by omega⟩).mp hQ
          have hle := finrank_le_half_of_isTotallyIsotropic hndV hT
          exact hnot_hyp ⟨T, hT, by omega⟩
        · intro hell
          rcases hε_pm with rfl | rfl
          · exfalso; obtain ⟨W₀, hW₀_ti, _⟩ := hε_hyp.mp rfl
            obtain ⟨W, hW_ti, hW_dim⟩ := liftHyperbolicSubspace e hW₀_ti
            have := hell.1 W hW_ti; omega
          · rfl
      · intro a ha
        dsimp only
        let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite U
        have hbij : ∑ x : V, canonicalAddChar K (a * Q x) =
            ∑ z : (K × K) × U,
              canonicalAddChar K (a * ((stdHyperbolicForm K).prod (Q.restrict U)) z) :=
          Fintype.sum_bijective e e.bijective _ _ fun x ↦ by rw [e.map_app]
        rw [hbij, Fintype.sum_prod_type]
        simp_rw [QuadraticMap.prod_apply, mul_add, AddChar.map_add_eq_mul, ← Finset.mul_sum,
          ← Finset.sum_mul, gaussSum_stdHyperbolicForm ha, hε_gauss ha]; ring

private theorem sum_polar_char_all_of_isNonsingular {K V : Type*} [Field K] [Fintype K]
    [DecidableEq K] [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 1 ≤ m) (hdim : Module.finrank K V = 2 * m)
    {Q : QuadraticForm K V} (hQ : IsNonsingularQuadraticForm Q)
    {ε : ℤ} (hgauss : ∀ {a : K}, a ≠ 0 →
      (let _ := Fintype.ofFinite V
       ∑ x : V, canonicalAddChar K (a * Q x) = (ε : ℂ) * (Fintype.card K : ℂ) ^ m))
    (b : V) :
    ∑ x : V, (if Q x = 0 then canonicalAddChar K (QuadraticMap.polar Q b x) else 0) =
      (if b = 0 then (Fintype.card K : ℂ) ^ (2 * m - 1) else 0) +
        (ε : ℂ) * (Fintype.card K : ℂ) ^ (m - 1) *
          (if Q b = 0 then (Fintype.card K : ℂ) - 1 else -1) := by
  classical
  have hq_ne : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hind : ∀ x : V,
      (if Q x = 0 then (Fintype.card K : ℂ) else 0) = ∑ a : K, canonicalAddChar K (a * Q x) := by
    intro x; split_ifs with hQx
    · simp [hQx]
    · rw [canonicalAddChar_def]; simpa only [AddChar.mulShift_apply, mul_comm (Q x)] using
        (AddChar.sum_eq_zero_of_ne_one (AddChar.FiniteField.isPrimitive_stdAddChar K hQx)).symm
  have hmul : (Fintype.card K : ℂ) *
      (∑ x : V, if Q x = 0 then canonicalAddChar K (QuadraticMap.polar Q b x) else 0) =
      ∑ x : V, (∑ a : K, canonicalAddChar K (a * Q x)) *
        canonicalAddChar K (QuadraticMap.polar Q b x) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [← hind x]; split_ifs <;> ring
  have hswap :
      (∑ x : V, (∑ a : K, canonicalAddChar K (a * Q x)) *
        canonicalAddChar K (QuadraticMap.polar Q b x)) =
      (∑ x : V, canonicalAddChar K (QuadraticMap.polar Q b x)) +
        ∑ a ∈ Finset.univ.erase (0 : K),
          ∑ x : V, canonicalAddChar K (a * Q x + QuadraticMap.polar Q b x) := by
    simp_rw [Finset.sum_mul, ← AddChar.map_add_eq_mul]
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]; simp
  have hlin : (∑ x : V, canonicalAddChar K (QuadraticMap.polar Q b x)) =
      if b = 0 then (Fintype.card K : ℂ) ^ (2 * m) else 0 := by
    split_ifs with hb0
    · subst hb0
      have hcardV : Fintype.card V = Fintype.card K ^ (2 * m) := by
        simp only [← Nat.card_eq_fintype_card,
          Module.natCard_eq_pow_finrank (K := K) (V := V), hdim]
      simp [hcardV]
    · have hnd :=
        (isNonsingular_iff_polar_nondegenerate_of_even_finrank_of_finite Q ⟨m, by omega⟩).mp hQ
      have hex : ∃ v₀' : V, QuadraticMap.polar Q b v₀' ≠ 0 := by
        by_contra hall; push Not at hall; exact hb0 (hnd.1 b hall)
      have ha_ex : ∃ a : K, canonicalAddChar K a ≠ 1 := by
        by_contra hall; push Not at hall
        exact AddChar.FiniteField.isPrimitive_stdAddChar K one_ne_zero
          (DFunLike.ext _ _ fun x ↦ by
            simp only [AddChar.mulShift_one, one_apply]
            rw [← canonicalAddChar_apply]
            exact hall x)
      obtain ⟨a, ha⟩ := ha_ex
      obtain ⟨v₀', hv₀'⟩ := hex
      let v₀ : V := (a * (QuadraticMap.polar Q b v₀')⁻¹) • v₀'
      have hv₀ : QuadraticMap.polar Q b v₀ = a := by
        simp [v₀, QuadraticMap.polar_smul_right, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀']
      have hbij : ∑ x : V, canonicalAddChar K (QuadraticMap.polar Q b x) =
          ∑ x : V, canonicalAddChar K (QuadraticMap.polar Q b (x + v₀)) :=
        (Fintype.sum_bijective (fun x ↦ x + v₀) (Equiv.addRight v₀).bijective _ _ fun _ ↦ rfl).symm
      simp_rw [QuadraticMap.polar_add_right, AddChar.map_add_eq_mul, ← Finset.sum_mul,
        hv₀] at hbij
      exact eq_zero_of_mul_eq_self_right ha hbij.symm
  have hquad : ∀ a ∈ Finset.univ.erase (0 : K),
      (∑ x : V, canonicalAddChar K (a * Q x + QuadraticMap.polar Q b x)) =
        (ε : ℂ) * (Fintype.card K : ℂ) ^ m * canonicalAddChar K (-a⁻¹ * Q b) := by
    intro a ha; have ha0 := (Finset.mem_erase.mp ha).1
    have hshift : ∀ x : V,
        a * Q x + QuadraticMap.polar Q b x = -a⁻¹ * Q b + a * Q (x + a⁻¹ • b) := fun x ↦ by
      rw [QuadraticMap.map_add Q, Q.map_smul, QuadraticMap.polar_smul_right,
        QuadraticMap.polar_comm Q x b, smul_eq_mul, smul_eq_mul]
      have ha_inv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
      calc a * Q x + QuadraticMap.polar Q b x
          = -a⁻¹ * Q b + a * (Q x + a⁻¹ * a⁻¹ * Q b + a⁻¹ * QuadraticMap.polar Q b x) +
              (1 - a * a⁻¹) * (a⁻¹ * Q b + QuadraticMap.polar Q b x) := by ring
        _ = -a⁻¹ * Q b + a * (Q x + a⁻¹ * a⁻¹ * Q b + a⁻¹ * QuadraticMap.polar Q b x) := by
            rw [ha_inv]; ring
    simp_rw [hshift, AddChar.map_add_eq_mul, ← Finset.mul_sum]
    have hsum_y : ∑ x : V, canonicalAddChar K (a * Q (x + a⁻¹ • b)) =
        ∑ y : V, canonicalAddChar K (a * Q y) :=
      Fintype.sum_bijective (fun x ↦ x + a⁻¹ • b) (Equiv.addRight _).bijective _ _ fun _ ↦ rfl
    have hg : ∑ y : V, canonicalAddChar K (a * Q y) = (ε : ℂ) * (Fintype.card K : ℂ) ^ m := by
      have hinst : ‹Fintype V› = Fintype.ofFinite V := Subsingleton.elim _ _
      rw [hinst]; exact hgauss ha0
    rw [hsum_y, hg, mul_comm]
  have hsum_a :
      (∑ a ∈ Finset.univ.erase (0 : K),
        ∑ x : V, canonicalAddChar K (a * Q x + QuadraticMap.polar Q b x)) =
      (ε : ℂ) * (Fintype.card K : ℂ) ^ m * (if Q b = 0 then (Fintype.card K : ℂ) - 1 else -1) := by
    rw [Finset.sum_congr rfl hquad, ← Finset.mul_sum]; congr 1
    have hinv_bij : ∑ a ∈ Finset.univ.erase (0 : K), canonicalAddChar K (-a⁻¹ * Q b) =
        ∑ z ∈ Finset.univ.erase (0 : K), canonicalAddChar K (z * Q b) :=
      Finset.sum_bij (fun a _ ↦ -a⁻¹)
        (fun a ha ↦ Finset.mem_erase.mpr
          ⟨neg_ne_zero.mpr (inv_ne_zero (Finset.mem_erase.mp ha).1), Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ inv_injective (neg_injective h))
        (fun z hz ↦ ⟨-z⁻¹, Finset.mem_erase.mpr
          ⟨neg_ne_zero.mpr (inv_ne_zero (Finset.mem_erase.mp hz).1), Finset.mem_univ _⟩, by simp⟩)
        (fun _ _ ↦ rfl)
    rw [hinv_bij]; split_ifs with hQb
    · simp [hQb, Finset.card_erase_of_mem (Finset.mem_univ (0 : K)),
        Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero)]
    · rw [canonicalAddChar_def]; simpa only [mul_comm (Q b)] using
        AddChar.sum_mulShift_erase_zero_of_ne_zero
          (AddChar.FiniteField.isPrimitive_stdAddChar K) hQb
  apply mul_left_cancel₀ hq_ne; rw [hmul, hswap, hlin, hsum_a]
  have hm1 : 2 * m = (2 * m - 1) + 1 := by omega
  have hm2 : m = (m - 1) + 1 := by omega
  have hq2m : (Fintype.card K : ℂ) ^ (2 * m) =
      (Fintype.card K : ℂ) * (Fintype.card K : ℂ) ^ (2 * m - 1) := by
    conv_lhs => rw [hm1]
    rw [pow_succ']
  have hqm : (Fintype.card K : ℂ) ^ m =
      (Fintype.card K : ℂ) * (Fintype.card K : ℂ) ^ (m - 1) := by
    conv_lhs => rw [hm2]
    rw [pow_succ']
  split_ifs with hb0 hQb
  · rw [hq2m, hqm]; ring
  · subst hb0; simp at hQb
  · rw [hqm]; ring
  · rw [hqm]; ring

/-- Lemma 2.4 (zero count): for any nonsingular quadratic form `Q` on a
`2 * m`-dimensional space `V` (`1 ≤ m`) over a finite field `K` (`q = Fintype.card K`), the
nonzero zero-locus `X = {x ∈ V | x ≠ 0 ∧ Q x = 0}` has cardinality
`(q ^ m - ε) * (q ^ (m - 1) + ε)`, where `ε = 1` if `Q` is hyperbolic and `ε = -1` if `Q` is
elliptic. -/
theorem card_zeros_of_isNonsingular {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 1 ≤ m) (hdim : Module.finrank K V = 2 * m)
    {Q : QuadraticForm K V} [Decidable (IsHyperbolicQuadraticForm Q)]
    (hQ : IsNonsingularQuadraticForm Q) :
    let ε : ℤ := if IsHyperbolicQuadraticForm Q then 1 else -1
    ((Finset.univ.filter fun x : V ↦ x ≠ 0 ∧ Q x = 0).card : ℤ) =
      ((Fintype.card K : ℤ) ^ m - ε) * ((Fintype.card K : ℤ) ^ (m - 1) + ε) := by
  classical
  have _ : Finite V := Finite.of_fintype V
  obtain ⟨ε₀, hε_pm, hε_hyp, _, hε_gauss⟩ := exists_normalForm_of_isNonsingular m hdim hQ
  have hε_eq : (if IsHyperbolicQuadraticForm Q then (1 : ℤ) else -1) = ε₀ := by
    split_ifs with hh
    · exact (hε_hyp.mpr hh).symm
    · rcases hε_pm with rfl | rfl
      · exact absurd (hε_hyp.mp rfl) hh
      · rfl
  rw [hε_eq]
  have hall := sum_polar_char_all_of_isNonsingular hm hdim hQ hε_gauss 0
  simp only [QuadraticMap.polar_zero_left, AddChar.map_zero_eq_one, ↓reduceIte, map_zero] at hall
  have hcard_all :
      (∑ x : V, if Q x = 0 then (1 : ℂ) else 0) =
        ((Finset.univ.filter fun x : V ↦ x ≠ 0 ∧ Q x = 0).card : ℂ) + 1 := by
    have hsplit : (Finset.univ.filter fun x : V ↦ Q x = 0) =
        insert 0 (Finset.univ.filter fun x : V ↦ x ≠ 0 ∧ Q x = 0) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hx0 : x = 0 <;> simp [hx0]
    rw [← Finset.sum_filter, hsplit, Finset.sum_insert (by simp), Finset.sum_const, nsmul_eq_mul,
      mul_one, add_comm]
  rw [hcard_all] at hall
  have hε_sq : (ε₀ : ℂ) ^ 2 = 1 := by rcases hε_pm with rfl | rfl <;> norm_num
  have hqm : (Fintype.card K : ℂ) ^ (2 * m - 1) =
      (Fintype.card K : ℂ) ^ m * (Fintype.card K : ℂ) ^ (m - 1) := by
    rw [← pow_add]; congr 1; omega
  have hqm' : (Fintype.card K : ℂ) * (Fintype.card K : ℂ) ^ (m - 1) =
      (Fintype.card K : ℂ) ^ m := by
    conv_rhs => rw [← Nat.sub_add_cancel hm]
    rw [pow_succ']
  have hcast : (((Finset.univ.filter fun x : V ↦ x ≠ 0 ∧ Q x = 0).card : ℤ) : ℂ) =
      ((((Fintype.card K : ℤ) ^ m - ε₀) * ((Fintype.card K : ℤ) ^ (m - 1) + ε₀) : ℤ) : ℂ) := by
    push_cast; linear_combination hall + hqm + hε_sq + (ε₀ : ℂ) * hqm'
  exact Int.cast_injective hcast

/-- Lemma 2.4 (character sum): for any nonsingular quadratic form `Q` on a
`2 * m`-dimensional space `V` (`1 ≤ m`) over a finite field `K` (`q = Fintype.card K`) and any
nonzero `b : V`, the Riesz-polar additive character `x ↦ canonicalAddChar K (polar Q b x)` summed
over `X = {x ∈ V | x ≠ 0 ∧ Q x = 0}` equals `ε * q ^ (m - 1) * (q - 1) - 1` if `Q b = 0`, and
`-ε * q ^ (m - 1) - 1` otherwise. -/
theorem sum_polar_char_zeros_of_isNonsingular {K V : Type*} [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
    {m : ℕ} (hdim : Module.finrank K V = 2 * m)
    {Q : QuadraticForm K V} [Decidable (IsHyperbolicQuadraticForm Q)]
    (hQ : IsNonsingularQuadraticForm Q) {b : V} (hb : b ≠ 0) :
    let ε : ℤ := if IsHyperbolicQuadraticForm Q then 1 else -1
    ∑ x ∈ Finset.univ.filter (fun x : V ↦ x ≠ 0 ∧ Q x = 0),
        canonicalAddChar K (QuadraticMap.polar Q b x) =
      if Q b = 0 then
        ((ε * (Fintype.card K : ℤ) ^ (m - 1) * ((Fintype.card K : ℤ) - 1) - 1 : ℤ) : ℂ)
      else
        ((-ε * (Fintype.card K : ℤ) ^ (m - 1) - 1 : ℤ) : ℂ) := by
  classical
  have _ : Finite V := Finite.of_fintype V
  have hm : 1 ≤ m := by
    have _ : Nontrivial V := ⟨⟨b, 0, hb⟩⟩
    have := Module.finrank_pos (R := K) (M := V); omega
  obtain ⟨ε₀, hε_pm, hε_hyp, _, hε_gauss⟩ := exists_normalForm_of_isNonsingular m hdim hQ
  have hε_eq : (if IsHyperbolicQuadraticForm Q then (1 : ℤ) else -1) = ε₀ := by
    split_ifs with hh
    · exact (hε_hyp.mpr hh).symm
    · rcases hε_pm with rfl | rfl
      · exact absurd (hε_hyp.mp rfl) hh
      · rfl
  rw [hε_eq]
  have hall := sum_polar_char_all_of_isNonsingular hm hdim hQ hε_gauss b
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb), zero_add] at hall
  have hsplit : (Finset.univ.filter fun x : V ↦ Q x = 0) =
      insert 0 (Finset.univ.filter fun x : V ↦ x ≠ 0 ∧ Q x = 0) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hx0 : x = 0 <;> simp [hx0]
  have hall' :
      (∑ x : V, if Q x = 0 then canonicalAddChar K (QuadraticMap.polar Q b x) else 0) =
        1 + ∑ x ∈ Finset.univ.filter (fun x : V ↦ x ≠ 0 ∧ Q x = 0),
          canonicalAddChar K (QuadraticMap.polar Q b x) := by
    rw [← Finset.sum_filter, hsplit, Finset.sum_insert (by simp), QuadraticMap.polar_zero_right,
      AddChar.map_zero_eq_one]
  rw [hall'] at hall
  by_cases hQb : Q b = 0
  · simp only [hQb, ↓reduceIte] at hall ⊢; push_cast; linear_combination hall
  · simp only [hQb, ↓reduceIte] at hall ⊢; push_cast; linear_combination hall

/-- Lemma 2.3 (part 3): `ellipticTraceNormForm K F E hEF` is of elliptic type. -/
theorem isElliptic_ellipticTraceNormForm (K F E : Type*) [Field K]
    [Field F] [Fintype F] [Field E] [Fintype E] [Algebra K F] [Algebra F E]
    [Algebra K E] [IsScalarTower K F E] (hEF : Module.finrank F E = 2) :
    IsEllipticQuadraticForm (ellipticTraceNormForm K F E hEF) := by
  classical
  have _ : Finite K := Finite.of_injective _ (algebraMap K E).injective
  have _ : Finite E := Finite.of_fintype E
  let _ := Fintype.ofFinite K; let q := Fintype.card K; let m := Module.finrank K F
  have hm : 1 ≤ m := Module.finrank_pos
  have hdim : Module.finrank K E = 2 * m := by
    rw [← Module.finrank_mul_finrank K F E, hEF, mul_comm]
  have hns := isNonsingular_ellipticTraceNormForm K F E hEF
  obtain ⟨ε, hε_pm, hε_hyp, hε_ell, _⟩ := exists_normalForm_of_isNonsingular m hdim hns
  refine hε_ell.mp ?_
  rcases hε_pm with rfl | rfl
  · exfalso
    have hcard1 := card_zeros_of_isNonsingular hm hdim hns
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hε_hyp.mp rfl) h)] at hcard1
    have hcard2 := card_zeros_ellipticTraceNormForm K F E hEF
    have hpow_gt : (q : ℤ) ^ (m - 1) < (q : ℤ) ^ m := by
      exact_mod_cast Nat.pow_lt_pow_right Fintype.one_lt_card (by omega : m - 1 < m)
    have hcast2 : (((Finset.univ.filter fun x : E ↦
        x ≠ 0 ∧ ellipticTraceNormForm K F E hEF x = 0).card : ℤ)) =
        ((q : ℤ) ^ m + 1) * ((q : ℤ) ^ (m - 1) - 1) := by
      have h1 : 1 ≤ Fintype.card K ^ (Module.finrank K F - 1) :=
        Nat.one_le_pow _ _ Fintype.card_pos
      rw [hcard2]; push_cast [h1]; rfl
    linarith
  · rfl

/-- Lemma 2.4 (specialized to `ellipticTraceNormForm` where `ε = -1`): for any
nonzero `b : E`, `∑ x ∈ X, mulAddChar E b x` equals `q ^ (m - 1) - 1 - q ^ m` if `Q b = 0`, and
`q ^ (m - 1) - 1` otherwise. -/
theorem sum_mulAddChar_zeros_ellipticTraceNormForm (K F E : Type*) [Field K] [Fintype K]
    [DecidableEq K] [Field F] [Fintype F] [Field E] [Fintype E] [DecidableEq E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (hEF : Module.finrank F E = 2) {b : E} (hb : b ≠ 0) :
    ∑ x ∈ Finset.univ.filter (fun x : E ↦ x ≠ 0 ∧ ellipticTraceNormForm K F E hEF x = 0),
        mulAddChar E b x =
      if ellipticTraceNormForm K F E hEF b = 0 then
        (((Fintype.card K : ℤ) ^ (Module.finrank K F - 1) - 1 -
          (Fintype.card K : ℤ) ^ Module.finrank K F : ℤ) : ℂ)
      else
        (((Fintype.card K : ℤ) ^ (Module.finrank K F - 1) - 1 : ℤ) : ℂ) := by
  classical
  let q := Fintype.card K; let m := Module.finrank K F
  have hdim : Module.finrank K E = 2 * m := by
    rw [← Module.finrank_mul_finrank K F E, hEF, mul_comm]
  have hns := isNonsingular_ellipticTraceNormForm K F E hEF
  have hell := isElliptic_ellipticTraceNormForm K F E hEF
  have hnot_hyp : ¬ IsHyperbolicQuadraticForm (ellipticTraceNormForm K F E hEF) := by
    rintro ⟨W, hW, _⟩; have := hell.1 W hW; omega
  let b' : E := b ^ Fintype.card F
  have hQb' : ellipticTraceNormForm K F E hEF b' = ellipticTraceNormForm K F E hEF b := by
    dsimp [b']; rw [ellipticTraceNormForm_def, ellipticTraceNormForm_def]; congr 1
    apply (algebraMap F E).injective
    rw [algebraMap_norm_eq_mul_pow' hEF, algebraMap_norm_eq_mul_pow' hEF,
      pow_card_pow_card_eq_self' hEF, mul_comm]
  have hchar_eq : ∀ x : E,
      mulAddChar E b x =
        canonicalAddChar K (QuadraticMap.polar (ellipticTraceNormForm K F E hEF) b' x) := by
    intro x; rw [mulAddChar_apply, polar_ellipticTraceNormForm]
    have htr_bx : Algebra.trace K E (b * x) = Algebra.trace K E (b' * x ^ Fintype.card F) := by
      dsimp [b']
      rw [← mul_pow, ← Algebra.trace_trace (R := K) (S := F) (T := E) (b * x),
        ← Algebra.trace_trace (R := K) (S := F) (T := E) ((b * x) ^ Fintype.card F)]
      congr 1; apply (algebraMap F E).injective
      rw [algebraMap_trace_eq_add_pow' hEF, algebraMap_trace_eq_add_pow' hEF,
        pow_card_pow_card_eq_self' hEF, add_comm]
    rw [canonicalAddChar_def, stdAddChar_eq_stdAddChar_trace (K := K), htr_bx,
      ← canonicalAddChar_def]
  simp_rw [hchar_eq]
  have hgen := sum_polar_char_zeros_of_isNonsingular hdim hns (pow_ne_zero (Fintype.card F) hb)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_hyp), hQb'] at hgen
  dsimp only [q, m] at hgen
  have hqm' : (Fintype.card K : ℂ) * (Fintype.card K : ℂ) ^ (Module.finrank K F - 1) =
      (Fintype.card K : ℂ) ^ Module.finrank K F := by
    conv_rhs => rw [← Nat.sub_add_cancel Module.finrank_pos]
    rw [pow_succ']
  rw [hgen]
  by_cases hQb : ellipticTraceNormForm K F E hEF b = 0
  · simp only [hQb, ↓reduceIte]; push_cast; linear_combination -hqm'
  · simp only [hQb, ↓reduceIte]; push_cast; ring

/-- Boundary witness (i) for Lemma 2.4: at `m = 1, ε = -1`, the formal parameter
expression `q^(2m - 2) - q^(m - 1) * (q - 1) - 2` evaluates to `-q < 0` while `X = ∅`. -/
theorem elliptic_m_one_lambda_neg (K F E : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field F] [Fintype F] [Field E] [Fintype E] [DecidableEq E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (hm : Module.finrank K F = 1) (hEF : Module.finrank F E = 2) :
    ((Fintype.card K : ℤ) ^ (2 * 1 - 2) -
      (Fintype.card K : ℤ) ^ (1 - 1) * ((Fintype.card K : ℤ) - 1) - 2) =
      -(Fintype.card K : ℤ) ∧
    (Finset.univ.filter fun x : E ↦ x ≠ 0 ∧ ellipticTraceNormForm K F E hEF x = 0) = ∅ := by
  classical
  refine ⟨by simp; ring, ?_⟩
  rw [← Finset.card_eq_zero, card_zeros_ellipticTraceNormForm, hm]; simp

/-- Discrepancy witness (ii) for Lemma 2.4: for the non-self-dual nonsingular
elliptic quadratic form `Q(x) = x₀ * x₁ + x₂ ^ 2 + 2 * x₃ ^ 2` on `Fin 4 → ZMod 5` (`m = 2`,
`ε = -1`), `b = ![1, 1, 1, 2] ≠ 0` satisfies `Q b = 0`, yet the Euclidean inner-product character
sum `∑ x ∈ X, ψ(b · x)` equals `4` rather than `-21`. -/
def nonSelfDualCounterexampleForm : QuadraticForm (ZMod 5) (Fin 4 → ZMod 5) :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  (QuadraticMap.prod (stdHyperbolicForm (ZMod 5))
    (QuadraticMap.weightedSumSquares (ZMod 5) ![(1 : ZMod 5), 2])).comp
      { toFun := fun x ↦ ((x 0, x 1), ![x 2, x 3])
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp }

/-- Verification of the non-self-dual counterexample `nonSelfDualCounterexampleForm` on
`Fin 4 → ZMod 5`. -/
theorem nonSelfDualCounterexample_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let Q := nonSelfDualCounterexampleForm
    let b : Fin 4 → ZMod 5 := ![1, 1, 1, 2]
    IsNonsingularQuadraticForm Q ∧ b ≠ 0 ∧ Q b = 0 ∧
      ∑ x ∈ Finset.univ.filter (fun x : Fin 4 → ZMod 5 ↦ x ≠ 0 ∧ Q x = 0),
        canonicalAddChar (ZMod 5) (∑ i : Fin 4, b i * x i) = 4 := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  dsimp only
  let Q := nonSelfDualCounterexampleForm; let b : Fin 4 → ZMod 5 := ![1, 1, 1, 2]
  have hvec : ∀ a₀ a₁ a₂ a₃ : ZMod 5,
      (![a₀, a₁, a₂, a₃] : Fin 4 → ZMod 5) 0 = a₀ ∧
      (![a₀, a₁, a₂, a₃] : Fin 4 → ZMod 5) 1 = a₁ ∧
      (![a₀, a₁, a₂, a₃] : Fin 4 → ZMod 5) 2 = a₂ ∧
      (![a₀, a₁, a₂, a₃] : Fin 4 → ZMod 5) 3 = a₃ := fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩
  have hQ_eval : ∀ x : Fin 4 → ZMod 5, Q x = x 0 * x 1 + x 2 ^ 2 + 2 * x 3 ^ 2 := fun x ↦ by
    dsimp [Q, nonSelfDualCounterexampleForm]
    simp [QuadraticMap.prod_apply, stdHyperbolicForm_apply,
      QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]; ring
  have hns : IsNonsingularQuadraticForm Q := by
    intro w _ hpol
    have h0 := hpol ![0, 1, 0, 0]; have h1 := hpol ![1, 0, 0, 0]
    have h2 := hpol ![0, 0, 1, 0]; have h3 := hpol ![0, 0, 0, 1]
    dsimp [QuadraticMap.polar] at h0 h1 h2 h3; rw [hQ_eval, hQ_eval, hQ_eval] at h0 h1 h2 h3
    simp only [Pi.add_apply, hvec] at h0 h1 h2 h3
    ext i; fin_cases i <;> dsimp
    · linear_combination h0
    · linear_combination h1
    · exact (mul_eq_zero.mp (by linear_combination h2 : (2 : ZMod 5) * w 2 = 0)).resolve_left
        (by decide)
    · exact (mul_eq_zero.mp (by linear_combination h3 : (4 : ZMod 5) * w 3 = 0)).resolve_left
        (by decide)
  have hb0 : b ≠ 0 := fun h ↦ by have := congrFun h 0; simp [b] at this
  have hQb : Q b = 0 := by rw [hQ_eval]; decide
  let u : Fin 4 → ZMod 5 := ![1, 1, 3, 3]
  have hu0 : u ≠ 0 := fun h ↦ by have := congrFun h 0; simp [u] at this
  have hQu : Q u ≠ 0 := by rw [hQ_eval]; decide
  have hpol_eq : ∀ x : Fin 4 → ZMod 5, QuadraticMap.polar Q u x = ∑ i : Fin 4, b i * x i :=
    fun x ↦ by
      dsimp [QuadraticMap.polar]; rw [hQ_eval, hQ_eval, hQ_eval]
      simp only [u, b, Fin.sum_univ_four, Pi.add_apply, hvec]
      have h6 : (6 : ZMod 5) = 1 := rfl; have h12 : (12 : ZMod 5) = 2 := rfl
      linear_combination x 2 * h6 + x 3 * h12
  have hdim : Module.finrank (ZMod 5) (Fin 4 → ZMod 5) = 2 * 2 := by simp
  have haniso2 : ∀ a c : ZMod 5, a ^ 2 + 2 * c ^ 2 = 0 → a = 0 ∧ c = 0 := by decide
  have hnot_hyp : ¬ IsHyperbolicQuadraticForm Q := by
    rintro ⟨W, hW, hWdim⟩; rw [hdim] at hWdim
    let π : W →ₗ[ZMod 5] (ZMod 5 × ZMod 5) :=
      { toFun := fun w ↦ (w.1 0, w.1 1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hπ_inj : Function.Injective π := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw; rw [LinearMap.mem_ker] at hw
      have hw01 : w.1 0 = 0 ∧ w.1 1 = 0 := Prod.mk.inj hw
      have hQw : Q w.1 = 0 := hW.apply_eq_zero w.2
      rw [hQ_eval, hw01.1, hw01.2, zero_mul, zero_add] at hQw
      have hw23 := haniso2 (w.1 2) (w.1 3) hQw
      ext i; fin_cases i <;> simp [hw01, hw23]
    have hWdim2 : Module.finrank (ZMod 5) W = 2 := by omega
    have hπ_surj : Function.Surjective π :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hWdim2])).mp hπ_inj
    obtain ⟨w₁, hw₁⟩ := hπ_surj (1, 0); obtain ⟨w₂, hw₂⟩ := hπ_surj (0, 1)
    have h1_01 : w₁.1 0 = 1 ∧ w₁.1 1 = 0 := Prod.mk.inj hw₁
    have h2_01 : w₂.1 0 = 0 ∧ w₂.1 1 = 1 := Prod.mk.inj hw₂
    have hQ1 : Q w₁.1 = 0 := hW.apply_eq_zero w₁.2; have hQ2 : Q w₂.1 = 0 := hW.apply_eq_zero w₂.2
    rw [hQ_eval, h1_01.1, h1_01.2, mul_zero, zero_add] at hQ1
    rw [hQ_eval, h2_01.1, h2_01.2, zero_mul, zero_add] at hQ2
    have h1_23 := haniso2 (w₁.1 2) (w₁.1 3) hQ1; have h2_23 := haniso2 (w₂.1 2) (w₂.1 3) hQ2
    have hpol12 := hW.polar_eq_zero w₁.2 w₂.2
    dsimp [QuadraticMap.polar] at hpol12; rw [hQ_eval, hQ_eval, hQ_eval] at hpol12
    simp only [Pi.add_apply, h1_01, h2_01, h1_23, h2_23] at hpol12
    exact one_ne_zero (by linear_combination hpol12 : (1 : ZMod 5) = 0)
  have hsum := sum_polar_char_zeros_of_isNonsingular hdim hns hu0
  dsimp only at hsum
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_hyp),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hQu), ZMod.card,
    Finset.sum_congr rfl fun x _ ↦ congrArg (canonicalAddChar (ZMod 5)) (hpol_eq x)] at hsum
  dsimp only [Q, b] at hsum
  refine ⟨hns, hb0, hQb, ?_⟩
  rw [hsum]
  norm_num

end NonsingularQuadricsPDS1

/-! ### 5. Cyclotomic Classes and Elliptic Quadric Decomposition (Def. 2.2, Lemmas 2.5 & 2.6) -/

section CyclotomicEllipticQuadric

@[simp]
private theorem natCast_natMod (i N : ℕ) : (i : ℤ).natMod N = i % N := by
  rw [Int.natMod, ← Int.natCast_emod, Int.toNat_natCast]

@[simp]
private theorem natMod_add_natCast_self (i : ℤ) (N : ℕ) : (i + N).natMod N = i.natMod N := by
  simp [Int.natMod]

/-- Definition 2.2: The `i`-th `N`-th cyclotomic class `C_i^{(N, |E|)}` in `Eˣ`. -/
noncomputable def cyclotomicClass {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (α : Eˣ) (N : ℕ) (i : ℤ) : Finset E :=
  (Finset.range ((Fintype.card E - 1) / N)).image fun j ↦ (α : E) ^ (i.natMod N + N * j)

/-- Membership criterion for `cyclotomicClass`. -/
theorem mem_cyclotomicClass {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {α : Eˣ} {N : ℕ} {i : ℤ} {x : E} :
    x ∈ cyclotomicClass α N i ↔
      ∃ j < (Fintype.card E - 1) / N, x = (α : E) ^ (i.natMod N + N * j) := by
  simp only [cyclotomicClass, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, h.symm⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, hj, h.symm⟩⟩

/-- `cyclotomicClass` depends only on `i.natMod N`. -/
@[simp]
theorem cyclotomicClass_natMod {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (α : Eˣ) (N : ℕ) (i : ℤ) :
    cyclotomicClass α N (i.natMod N) = cyclotomicClass α N i := by
  ext x; simp only [mem_cyclotomicClass, natCast_natMod]
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [Int.natMod]
  · simp [Nat.mod_eq_of_lt (Int.natMod_lt hN0)]

/-- Periodicity of `cyclotomicClass` in the index `i` modulo `N`. -/
theorem cyclotomicClass_add_period {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (α : Eˣ) (N : ℕ) (i : ℤ) :
    cyclotomicClass α N (i + N) = cyclotomicClass α N i := by
  ext x; simp only [mem_cyclotomicClass, natMod_add_natCast_self]

/-- Zero never belongs to any cyclotomic class. -/
theorem zero_notMem_cyclotomicClass {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (α : Eˣ) (N : ℕ) (i : ℤ) :
    (0 : E) ∉ cyclotomicClass α N i := by
  rw [mem_cyclotomicClass]; rintro ⟨j, _, hj⟩; exact pow_ne_zero _ α.ne_zero hj.symm

/-- When `α` is primitive (`orderOf α = |E| - 1`), `0 < N`, and `N ∣ |E| - 1`, the `i`-th
cyclotomic class has cardinality `(|E| - 1) / N`. -/
theorem card_cyclotomicClass {E : Type*} [Field E] [Fintype E] [DecidableEq E] {α : Eˣ}
    (hα : orderOf α = Fintype.card E - 1) {N : ℕ} (hN0 : 0 < N)
    (hNdvd : N ∣ Fintype.card E - 1) (i : ℤ) :
    (cyclotomicClass α N i).card = (Fintype.card E - 1) / N := by
  rw [cyclotomicClass, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
  have hu : α ^ (i.natMod N + N * j₁) = α ^ (i.natMod N + N * j₂) := Units.ext heq
  rw [pow_add, pow_add] at hu
  have hpow_eq : α ^ (N * j₁) = α ^ (N * j₂) := mul_left_cancel hu
  wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
  · exact (this hj₂ hj₁ heq.symm hu.symm hpow_eq.symm (by omega)).symm
  have hdiff : α ^ (N * (j₂ - j₁)) = 1 := by
    rw [Nat.mul_sub_left_distrib, pow_sub α (Nat.mul_le_mul_left N hle), hpow_eq, mul_inv_cancel]
  rw [← orderOf_dvd_iff_pow_eq_one, hα, ← Nat.mul_div_cancel' hNdvd] at hdiff
  have hlt : j₂ - j₁ < (Fintype.card E - 1) / N := by omega
  have hsub0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mul_dvd_mul_left hN0 hdiff) hlt
  omega

/-- Distinct cyclotomic classes modulo `N` are disjoint. -/
theorem disjoint_cyclotomicClass {E : Type*} [Field E] [Fintype E] [DecidableEq E] {α : Eˣ}
    (hα : orderOf α = Fintype.card E - 1) {N : ℕ} (hN0 : 0 < N)
    (hNdvd : N ∣ Fintype.card E - 1) {i₁ i₂ : ℤ} (hne : i₁.natMod N ≠ i₂.natMod N) :
    Disjoint (cyclotomicClass α N i₁) (cyclotomicClass α N i₂) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨j₁, hj₁, rfl⟩ := mem_cyclotomicClass.mp hx₁
  obtain ⟨j₂, hj₂, heq⟩ := mem_cyclotomicClass.mp hx₂
  clear hx₁ hx₂
  have hu : α ^ (i₁.natMod N + N * j₁) = α ^ (i₂.natMod N + N * j₂) := Units.ext heq
  have hmod1 : i₁.natMod N < N := Int.natMod_lt hN0.ne'
  have hmod2 : i₂.natMod N < N := Int.natMod_lt hN0.ne'
  wlog hle : i₁.natMod N + N * j₁ ≤ i₂.natMod N + N * j₂ generalizing i₁ i₂ j₁ j₂
  · exact this (i₁ := i₂) (i₂ := i₁) (j₁ := j₂) (j₂ := j₁) hne.symm hj₂ hj₁ heq.symm hu.symm
      hmod2 hmod1 (Nat.le_of_not_le hle)
  have hdiff : α ^ ((i₂.natMod N + N * j₂) - (i₁.natMod N + N * j₁)) = 1 := by
    rw [pow_sub α hle, hu, mul_inv_cancel]
  rw [← orderOf_dvd_iff_pow_eq_one, hα] at hdiff
  have hrem := congrArg (· % N)
    (Nat.sub_add_cancel hle : ((i₂.natMod N + N * j₂) - (i₁.natMod N + N * j₁)) +
      (i₁.natMod N + N * j₁) = i₂.natMod N + N * j₂)
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_trans hNdvd hdiff), zero_add, Nat.mod_mod,
    Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod1,
    Nat.mod_eq_of_lt hmod2] at hrem
  exact hne hrem

/-- The `N` cyclotomic classes partition `E \ {0}`. -/
theorem biUnion_cyclotomicClass {E : Type*} [Field E] [Fintype E] [DecidableEq E] {α : Eˣ}
    (hα : orderOf α = Fintype.card E - 1) {N : ℕ} (hN0 : 0 < N)
    (hNdvd : N ∣ Fintype.card E - 1) :
    (Finset.range N).biUnion (fun i : ℕ ↦ cyclotomicClass α N i) = Finset.univ.erase 0 := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_cyclotomicClass, Finset.mem_erase,
    Finset.mem_univ, and_true]
  refine ⟨fun ⟨_, _, _, _, h⟩ ↦ h ▸ pow_ne_zero _ α.ne_zero, fun hx0 ↦ ?_⟩
  let u : Eˣ := Units.mk0 x hx0
  have htop : Subgroup.zpowers α = ⊤ := Subgroup.eq_top_of_card_eq _
    (by rw [Nat.card_zpowers, hα, Nat.card_eq_fintype_card, Fintype.card_units])
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top (x := u))
  let M : ℕ := Fintype.card E - 1
  have hposE : 0 < M := by dsimp [M]; rw [← hα]; exact orderOf_pos α
  let r : ℕ := k.natMod M
  have hr_lt : r < M := Int.natMod_lt hposE.ne'
  have hpow_r : α ^ r = u := by
    have hdiv : (k - (r : ℤ)) = (M : ℤ) * (k / (M : ℤ)) := by
      dsimp [r, Int.natMod]
      rw [Int.toNat_of_nonneg (Int.emod_nonneg k (Nat.cast_ne_zero.mpr hposE.ne'))]
      linarith [Int.emod_add_mul_ediv k (M : ℤ)]
    have h1 : α ^ k = α ^ ((r : ℤ) + (M : ℤ) * (k / (M : ℤ))) := by congr 1; linarith
    rw [h1, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, show M = Fintype.card E - 1 from rfl,
      ← hα, pow_orderOf_eq_one, one_zpow, mul_one] at hk; exact hk
  refine ⟨r % N, Nat.mod_lt r hN0, r / N,
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hNdvd]; exact hr_lt), ?_⟩
  rw [natCast_natMod, Nat.mod_eq_of_lt (Nat.mod_lt r hN0), Nat.mod_add_div,
    ← Units.val_pow_eq_pow_val, hpow_r]; rfl

/-- The index set `I = {0 ≤ i < (q^m - 1)/(q - 1) | Tr_{F/K}(ω^i) = 0}` (Lemma 2.5). -/
noncomputable def ellipticZeroIndexSet (K F : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field F] [Fintype F] [Algebra K F] (ω : Fˣ) : Finset ℕ :=
  (Finset.range ((Fintype.card F - 1) / (Fintype.card K - 1))).filter fun i ↦
    Algebra.trace K F ((ω : F) ^ i) = 0

/-- The union `⋃_{i ∈ I} C_i^{((q^m - 1)/(q - 1), q^{2m})}` of cyclotomic classes. -/
noncomputable def ellipticCyclotomicUnion (K F E : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field F] [Fintype F] [Field E] [Fintype E] [DecidableEq E]
    [Algebra K F] (α : Eˣ) (ω : Fˣ) : Finset E :=
  (ellipticZeroIndexSet K F ω).biUnion fun i ↦
    cyclotomicClass α ((Fintype.card F - 1) / (Fintype.card K - 1)) i

/-- Membership characterization for `ellipticZeroIndexSet`. -/
theorem mem_ellipticZeroIndexSet (K F : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field F] [Fintype F] [Algebra K F] (ω : Fˣ) (i : ℕ) :
    i ∈ ellipticZeroIndexSet K F ω ↔
      i < (Fintype.card F - 1) / (Fintype.card K - 1) ∧ Algebra.trace K F ((ω : F) ^ i) = 0 := by
  exact Finset.mem_filter.trans (and_congr_left' Finset.mem_range)

/-- Defining equation of `ellipticCyclotomicUnion`. -/
theorem ellipticCyclotomicUnion_def (K F E : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field F] [Fintype F] [Field E] [Fintype E] [DecidableEq E]
    [Algebra K F] (α : Eˣ) (ω : Fˣ) :
    ellipticCyclotomicUnion K F E α ω = (ellipticZeroIndexSet K F ω).biUnion fun i ↦
      cyclotomicClass α ((Fintype.card F - 1) / (Fintype.card K - 1)) i := by rfl

private theorem ellipticCyclotomicParams (K F E : Type*) [Field K] [Fintype K]
    [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra K F] [Algebra F E]
    (hEF : Module.finrank F E = 2) :
    let q := Fintype.card K; let m := Module.finrank K F
    let N := (Fintype.card F - 1) / (Fintype.card K - 1)
    Fintype.card F = q ^ m ∧ Fintype.card E = Fintype.card F ^ 2 ∧
    N * (q - 1) = Fintype.card F - 1 ∧ 0 < N ∧ N ∣ Fintype.card E - 1 ∧
    (Fintype.card E - 1) / N = (q ^ m + 1) * (q - 1) := by
  let q := Fintype.card K; let m := Module.finrank K F
  let N := (Fintype.card F - 1) / (Fintype.card K - 1)
  have hF_card : Fintype.card F = q ^ m := by
    simp only [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K) (V := F), q, m]
  have hE_card : Fintype.card E = Fintype.card F ^ 2 := by
    simp only [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := E), hEF]
  have hq : 1 < q := Fintype.one_lt_card; have hF_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hq_dvd : q - 1 ∣ Fintype.card F - 1 := by
    rw [hF_card]; simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 m
  have hN_mul : N * (q - 1) = Fintype.card F - 1 := Nat.div_mul_cancel hq_dvd
  have hN_pos : 0 < N := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) (by omega)
  have hfacE : Fintype.card E - 1 = N * ((q ^ m + 1) * (q - 1)) := by
    rw [hE_card]
    have h1 : Fintype.card F ^ 2 - 1 = (Fintype.card F - 1) * (Fintype.card F + 1) := by
      zify [show 1 ≤ Fintype.card F by omega, show 1 ≤ Fintype.card F ^ 2 by nlinarith]; ring
    rw [h1, ← hN_mul, hF_card]; ring
  exact ⟨hF_card, hE_card, hN_mul, hN_pos, ⟨_, hfacE⟩,
    by rw [hfacE, Nat.mul_div_cancel_left _ hN_pos]⟩

/-- Lemma 2.5 (part 1): for primitive `α : Eˣ` and `ω = α ^ (q ^ m + 1)`, the
nonzero zero-locus of `ellipticTraceNormForm` equals `ellipticCyclotomicUnion K F E α ω`. -/
theorem zeros_ellipticTraceNormForm_eq_ellipticCyclotomicUnion (K F E : Type*) [Field K]
    [Fintype K] [DecidableEq K] [Field F] [Fintype F] [Field E] [Fintype E] [DecidableEq E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (hEF : Module.finrank F E = 2) {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1)) :
    (Finset.univ.filter fun x : E ↦ x ≠ 0 ∧ ellipticTraceNormForm K F E hEF x = 0) =
      ellipticCyclotomicUnion K F E α ω := by
  classical
  let N := (Fintype.card F - 1) / (Fintype.card K - 1)
  obtain ⟨_, hE_card, hN_mul, hN_pos, hN_dvd_E, _⟩ := ellipticCyclotomicParams K F E hEF
  have hF_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hωN_pow : ((ω : F) ^ N) ^ (Fintype.card K - 1) = 1 := by
    apply (algebraMap F E).injective
    rw [map_one, map_pow, map_pow, hω, ← pow_mul, ← pow_mul, hN_mul]
    have hE_sub : (Fintype.card F + 1) * (Fintype.card F - 1) = Fintype.card E - 1 := by
      rw [hE_card]
      zify [show 1 ≤ Fintype.card F by omega, show 1 ≤ Fintype.card F ^ 2 by nlinarith]; ring
    rw [hE_sub, ← hα, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  have hωN_mem : (ω : F) ^ N ∈ Set.range (algebraMap K F) := by
    have hmem : (ω : F) ^ N ∈ IntermediateField.frobeniusPow K F 1 := by
      rw [IntermediateField.mem_frobeniusPow, pow_one, Nat.card_eq_fintype_card]
      have hq_eq : Fintype.card K = (Fintype.card K - 1) + 1 := by
        have := Fintype.one_lt_card (α := K); omega
      conv_lhs => rw [hq_eq, pow_succ, hωN_pow, one_mul]
    rwa [IntermediateField.frobeniusPow_one, IntermediateField.mem_bot] at hmem
  obtain ⟨c, hc⟩ := hωN_mem
  have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hc; exact pow_ne_zero _ ω.ne_zero hc.symm
  have hQ_pow : ∀ (i j : ℕ),
      ellipticTraceNormForm K F E hEF ((α : E) ^ (i + N * j)) =
        c ^ j * Algebra.trace K F ((ω : F) ^ i) := by
    intro i j; rw [ellipticTraceNormForm_def]
    have hnorm : Algebra.norm F ((α : E) ^ (i + N * j)) = (ω : F) ^ i * ((ω : F) ^ N) ^ j := by
      apply (algebraMap F E).injective
      rw [algebraMap_norm_eq_mul_pow' hEF, map_mul, map_pow, map_pow, map_pow, hω]
      simp only [← pow_mul, ← pow_add]; congr 1; ring
    rw [hnorm, ← hc, ← map_pow, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext x
  simp only [Finset.mem_filter, ellipticCyclotomicUnion, Finset.mem_biUnion,
    ellipticZeroIndexSet, Finset.mem_range, mem_cyclotomicClass]
  constructor
  · rintro ⟨_, hx0, hQx⟩
    have hmemU : x ∈ Finset.univ.erase (0 : E) := Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ _⟩
    rw [← biUnion_cyclotomicClass hα hN_pos hN_dvd_E, Finset.mem_biUnion] at hmemU
    obtain ⟨i, hiN_mem, hxCi⟩ := hmemU
    have hiN : i < N := Finset.mem_range.mp hiN_mem
    obtain ⟨j, hjN, rfl⟩ := mem_cyclotomicClass.mp hxCi
    rw [natCast_natMod, Nat.mod_eq_of_lt hiN, hQ_pow, mul_eq_zero] at hQx
    exact ⟨i, ⟨hiN, hQx.resolve_left (pow_ne_zero j hc0)⟩, j, hjN,
      by rw [natCast_natMod, Nat.mod_eq_of_lt hiN]⟩
  · rintro ⟨i, ⟨hiN, htr0⟩, j, _, rfl⟩
    rw [natCast_natMod, Nat.mod_eq_of_lt hiN]
    exact ⟨Finset.mem_univ _, pow_ne_zero _ α.ne_zero, by rw [hQ_pow, htr0, mul_zero]⟩

/-- Lemma 2.5 (part 2): the index set `ellipticZeroIndexSet K F ω` has
cardinality `(q ^ (m - 1) - 1) / (q - 1)`. -/
theorem card_ellipticZeroIndexSet (K F E : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (hEF : Module.finrank F E = 2) {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1)) :
    (ellipticZeroIndexSet K F ω).card =
      (Fintype.card K ^ (Module.finrank K F - 1) - 1) / (Fintype.card K - 1) := by
  classical
  let q := Fintype.card K; let m := Module.finrank K F
  let N := (Fintype.card F - 1) / (Fintype.card K - 1)
  obtain ⟨_, _, _, hN_pos, hN_dvd_E, hdiv_E⟩ := ellipticCyclotomicParams K F E hEF
  have hdisj : Set.PairwiseDisjoint (↑(ellipticZeroIndexSet K F ω) : Set ℕ)
      (fun i : ℕ ↦ cyclotomicClass α N i) := by
    intro i₁ hi₁ i₂ hi₂ hne; rw [Finset.mem_coe] at hi₁ hi₂
    dsimp [ellipticZeroIndexSet] at hi₁ hi₂; rw [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
    refine disjoint_cyclotomicClass hα hN_pos hN_dvd_E ?_
    rw [natCast_natMod, natCast_natMod, Nat.mod_eq_of_lt hi₁.1, Nat.mod_eq_of_lt hi₂.1]
    exact hne
  have hunion_card : (ellipticCyclotomicUnion K F E α ω).card =
      (ellipticZeroIndexSet K F ω).card * ((q ^ m + 1) * (q - 1)) := by
    rw [ellipticCyclotomicUnion, Finset.card_biUnion hdisj]
    have hterm : ∀ i ∈ ellipticZeroIndexSet K F ω,
        (cyclotomicClass α N i).card = (q ^ m + 1) * (q - 1) := fun i _ ↦ by
      rw [card_cyclotomicClass hα hN_pos hN_dvd_E, hdiv_E]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have heq_card := congrArg Finset.card
    (zeros_ellipticTraceNormForm_eq_ellipticCyclotomicUnion K F E hEF hα hω)
  rw [card_zeros_ellipticTraceNormForm, hunion_card] at heq_card
  have hq : 1 < q := Fintype.one_lt_card
  have hcancel : (ellipticZeroIndexSet K F ω).card * (q - 1) = q ^ (m - 1) - 1 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q ^ m + 1)
    calc (q ^ m + 1) * ((ellipticZeroIndexSet K F ω).card * (q - 1))
        = (ellipticZeroIndexSet K F ω).card * ((q ^ m + 1) * (q - 1)) := by ring
      _ = (q ^ m + 1) * (q ^ (m - 1) - 1) := heq_card.symm
  rw [← hcancel, Nat.mul_div_cancel _ (by omega : 0 < q - 1)]

/-- Lemma 2.6 (cardinality and symmetry): `ellipticCyclotomicUnion K F E α ω` has
size `(q ^ m + 1) * (q ^ (m - 1) - 1)`, excludes `0`, and is closed under negation. -/
theorem card_and_symm_ellipticCyclotomicUnion (K F E : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field F] [Fintype F] [Field E] [Fintype E] [DecidableEq E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (hEF : Module.finrank F E = 2) {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1)) :
    (ellipticCyclotomicUnion K F E α ω).card =
      (Fintype.card K ^ Module.finrank K F + 1) *
        (Fintype.card K ^ (Module.finrank K F - 1) - 1) ∧
    (0 : E) ∉ ellipticCyclotomicUnion K F E α ω ∧
    ∀ x : E, -x ∈ ellipticCyclotomicUnion K F E α ω ↔ x ∈ ellipticCyclotomicUnion K F E α ω := by
  classical
  have heq := zeros_ellipticTraceNormForm_eq_ellipticCyclotomicUnion K F E hEF hα hω
  rw [← heq]
  refine ⟨card_zeros_ellipticTraceNormForm K F E hEF, by simp, fun x ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_ne_zero, QuadraticMap.map_neg]

/-- Lemma 2.6 (character sum): for any nonzero `b : E`, the additive character
sum of `ellipticCyclotomicUnion K F E α ω` under `φ_b = mulAddChar E b` equals
`(q ^ (m - 1) - 1) - q ^ m` if `b ∈ ellipticCyclotomicUnion K F E α ω`, and `q ^ (m - 1) - 1`
otherwise. -/
theorem sum_mulAddChar_ellipticCyclotomicUnion (K F E : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Field F] [Fintype F] [Field E] [Fintype E] [DecidableEq E]
    [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    (hEF : Module.finrank F E = 2) {α : Eˣ} (hα : orderOf α = Fintype.card E - 1)
    {ω : Fˣ} (hω : algebraMap F E (ω : F) = (α : E) ^ (Fintype.card F + 1))
    {b : E} (hb : b ≠ 0) :
    ∑ x ∈ ellipticCyclotomicUnion K F E α ω, mulAddChar E b x =
      if b ∈ ellipticCyclotomicUnion K F E α ω then
        (((Fintype.card K : ℤ) ^ (Module.finrank K F - 1) - 1 -
          (Fintype.card K : ℤ) ^ Module.finrank K F : ℤ) : ℂ)
      else
        (((Fintype.card K : ℤ) ^ (Module.finrank K F - 1) - 1 : ℤ) : ℂ) := by
  classical
  have heq := zeros_ellipticTraceNormForm_eq_ellipticCyclotomicUnion K F E hEF hα hω
  rw [← heq, sum_mulAddChar_zeros_ellipticTraceNormForm K F E hEF hb]
  simp [hb]

end CyclotomicEllipticQuadric

end Papers.arxiv_2407_15632
