module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Fernández Ouaridi, Rosa María Navarro, and David A. Towers, "Abelian Subalgebras and Ideals of
Maximal Dimension in Poisson algebras", arXiv:2405.05859, https://arxiv.org/abs/2405.05859
(Journal of Algebra, 2024, https://doi.org/10.1016/j.jalgebra.2024.07.032). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2405_05859.Defs

/-!
# Oscillator Poisson Algebras

Abelian subalgebra and ideal dimension invariants for the real and complex $(2n + 2)$-dimensional
oscillator Poisson algebras $\mathfrak{P}_{\lambda, \mu}^n$ (`PoissonAlgebra.Oscillator`,
`PoissonAlgebra.oscillatorBracket`):
- Real oscillator Poisson algebras with $n \geq 1$ and $\lambda_i > 0$: $\alpha = n + 1$,
  $\beta = 1$, and hence $\beta < \alpha$.
- Complex oscillator Poisson algebras with $n \geq 1$ and $\lambda_i > 0$: $\alpha = \beta = n + 1$,
  while $\alpha_L < \alpha_A$ and $\beta_L < \beta_A$.

## Main declarations

- `PoissonAlgebra.Oscillator`, `PoissonAlgebra.oscillatorBracket`,
  `PoissonAlgebra.isPoissonBracket_oscillatorBracket`
- `PoissonAlgebra.oscillator_alphaL_le`, `PoissonAlgebra.oscillator_real_alpha`,
  `PoissonAlgebra.oscillator_real_beta`, `PoissonAlgebra.oscillator_real_beta_lt_alpha`
- `PoissonAlgebra.oscillator_complex_alpha_eq_beta`,
  `PoissonAlgebra.oscillator_complex_alphaL_lt_alphaA`,
  `PoissonAlgebra.oscillator_complex_betaL_lt_betaA`

## Source correspondence

- Section 5.1, Remark `\label{realoscillator}`, and the complex oscillator theorem:
  `PoissonAlgebra.Oscillator`, `PoissonAlgebra.oscillator_real_alpha`,
  `PoissonAlgebra.oscillator_real_beta`, `PoissonAlgebra.oscillator_complex_alpha_eq_beta`.
- Section 4, introductory remark on $\mathfrak{P}_{1,\mu}^1$:
  `PoissonAlgebra.oscillator_complex_alphaL_lt_alphaA`,
  `PoissonAlgebra.oscillator_complex_betaL_lt_betaA`,
  `PoissonAlgebra.oscillator_real_beta_lt_alpha`,
  `PoissonAlgebra.oscillator_real_counterexample_alpha_lt_beta`.

## Formalization notes

- In the introductory remark of Section 4, the inequality for the real oscillator Poisson algebra is
  printed as $\alpha(\mathfrak{P}_{1,\mu}^1) < \beta(\mathfrak{P}_{1,\mu}^1)$; since $\beta \leq
  \alpha$ always holds and Remark `\label{realoscillator}` establishes $\alpha = n + 1$ and
  $\beta = 1$, the strict inequality goes in the direction $\beta(\mathfrak{P}_{\lambda,\mu}^n) <
  \alpha(\mathfrak{P}_{\lambda,\mu}^n)$ (`PoissonAlgebra.oscillator_real_beta_lt_alpha`,
  `PoissonAlgebra.oscillator_real_counterexample_alpha_lt_beta`).
-/

@[expose] public section

namespace Papers.arxiv_2405_05859

section LinearAlgebraHelpers

private lemma linearIndependent_of_coord {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Finite ι] {v : ι → V} (coord : ι → V →ₗ[F] F)
    (hdiag : ∀ i, coord i (v i) = 1) (hoff : ∀ i j, i ≠ j → coord i (v j) = 0) :
    LinearIndependent F v := by
  let _ := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hi := congrArg (coord i) hg
  rw [map_sum, map_zero, Finset.sum_eq_single i] at hi
  · simpa [map_smul, hdiag i] using hi
  · intro j _ hji
    rw [map_smul, hoff i j hji.symm, smul_zero]
  · intro hi_mem
    exact absurd (Finset.mem_univ i) hi_mem

private lemma finrank_span_of_coord {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Fintype ι] {v : ι → V} (coord : ι → V →ₗ[F] F)
    (hdiag : ∀ i, coord i (v i) = 1) (hoff : ∀ i j, i ≠ j → coord i (v j) = 0) :
    Module.finrank F (Submodule.span F (Set.range v)) = Fintype.card ι :=
  finrank_span_eq_card (linearIndependent_of_coord coord hdiag hoff)

private lemma bilinear_zero_on_span {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    (f : P →ₗ[R] P →ₗ[R] P) {s : Set P} (h : ∀ x ∈ s, ∀ y ∈ s, f x y = 0) :
    ∀ x ∈ Submodule.span R s, ∀ y ∈ Submodule.span R s, f x y = 0 := by
  intro x hx
  refine Submodule.span_induction (fun u hu y hy ↦ ?_) (fun _ _ ↦ by simp)
    (fun u₁ u₂ _ _ ih₁ ih₂ y hy ↦ by
      rw [map_add, LinearMap.add_apply, ih₁ y hy, ih₂ y hy, add_zero])
    (fun r u _ ih y hy ↦ by rw [map_smul, LinearMap.smul_apply, ih y hy, smul_zero]) hx
  exact Submodule.span_induction (fun v hv ↦ h u hu v hv) (by simp)
    (fun v₁ v₂ _ _ hv₁ hv₂ ↦ by rw [map_add, hv₁, hv₂, add_zero])
    (fun r v _ hv ↦ by rw [map_smul, hv, smul_zero]) hy

private lemma bilinear_mem_on_span_top {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    (f : P →ₗ[R] P →ₗ[R] P) {s t : Set P} (ht : Submodule.span R t = ⊤)
    (h : ∀ x ∈ s, ∀ y ∈ t, f x y ∈ Submodule.span R s) :
    ∀ x ∈ Submodule.span R s, ∀ y : P, f x y ∈ Submodule.span R s := by
  intro x hx y
  have hy : y ∈ Submodule.span R t := ht.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
    (fun u₁ u₂ _ _ ih₁ ih₂ ↦ by
      rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ih₁ ih₂)
    (fun r u _ ih ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ih) hx
  exact Submodule.span_induction (fun v hv ↦ h u hu v hv) (by simp)
    (fun v₁ v₂ _ _ hv₁ hv₂ ↦ by rw [map_add]; exact Submodule.add_mem _ hv₁ hv₂)
    (fun r v _ hv ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hv) hy

private lemma finrank_eq_finrank_map_add_inf_ker {F P V : Type*} [Field F]
    [AddCommGroup P] [Module F P] [FiniteDimensional F P]
    [AddCommGroup V] [Module F V]
    (A : Submodule F P) (f : P →ₗ[F] V) :
    Module.finrank F A =
      Module.finrank F (A.map f) + Module.finrank F ↥(A ⊓ LinearMap.ker f) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict A)
  have hrange : LinearMap.range (f.domRestrict A) = A.map f := by
    ext v; simp [Submodule.mem_map]
  let eKer : LinearMap.ker (f.domRestrict A) ≃ₗ[F] ↥(A ⊓ LinearMap.ker f) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, LinearMap.mem_ker.mp x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, LinearMap.mem_ker.mpr y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [hrange, eKer.finrank_eq] at h1
  exact h1.symm

private def sympForm (F : Type*) [CommRing F] (n : ℕ) :
    ((Fin n → F) × (Fin n → F)) →ₗ[F] ((Fin n → F) × (Fin n → F)) →ₗ[F] F where
  toFun x :=
    { toFun := fun y ↦ ∑ i : Fin n, (x.1 i * y.2 i - x.2 i * y.1 i)
      map_add' := fun y₁ y₂ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      map_smul' := fun r y ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  map_smul' r x := LinearMap.ext fun y ↦ by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk,
      AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sympForm_apply {F : Type*} [CommRing F] {n : ℕ}
    (x y : (Fin n → F) × (Fin n → F)) :
    sympForm F n x y = ∑ i : Fin n, (x.1 i * y.2 i - x.2 i * y.1 i) := rfl

private lemma finrank_le_of_isotropic_sympForm {F : Type*} [Field F] {n : ℕ}
    (W : Submodule F ((Fin n → F) × (Fin n → F)))
    (hW : ∀ x ∈ W, ∀ y ∈ W, sympForm F n x y = 0) :
    Module.finrank F W ≤ n := by
  classical
  let m := Module.finrank F W
  let b : Module.Basis (Fin m) F W := Module.finBasis F W
  let ψ : ((Fin n → F) × (Fin n → F)) →ₗ[F] (Fin m → F) :=
    LinearMap.pi fun k ↦ (sympForm F n).flip (b k).1
  have hker : W ≤ LinearMap.ker ψ := by
    intro x hx
    rw [LinearMap.mem_ker]
    ext k
    exact hW x hx (b k).1 (b k).2
  obtain ⟨retr, hretr⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  have hsurj : Function.Surjective ψ := by
    intro g
    let f : ((Fin n → F) × (Fin n → F)) →ₗ[F] F := (b.constr F g).comp retr
    let x : (Fin n → F) × (Fin n → F) :=
      (fun i ↦ f (0, Pi.single i 1), fun i ↦ -f (Pi.single i 1, 0))
    have hfx : ∀ y : (Fin n → F) × (Fin n → F), sympForm F n x y = f y := by
      intro y
      have hy : y = (∑ i : Fin n, y.1 i • (Pi.single i 1, (0 : Fin n → F))) +
          (∑ i : Fin n, y.2 i • ((0 : Fin n → F), Pi.single i 1)) := by
        apply Prod.ext
        · ext i; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · ext i; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hy]
      simp only [sympForm_apply, x, map_add, map_sum, map_smul, smul_eq_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    refine ⟨x, funext fun k ↦ ?_⟩
    change sympForm F n x (b k).1 = g k
    rw [hfx]
    have hbk : retr (b k).1 = b k := LinearMap.congr_fun hretr (b k)
    simp [f, hbk]
  have hrange : LinearMap.range ψ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hrange, finrank_top, Module.finrank_fin_fun] at hrn
  have hv : Module.finrank F ((Fin n → F) × (Fin n → F)) = 2 * n := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]; omega
  have hle : m ≤ Module.finrank F (LinearMap.ker ψ) := Submodule.finrank_mono hker
  omega

end LinearAlgebraHelpers

namespace PoissonAlgebra

/-! ### Section 5.1: Poisson algebras on the oscillator algebra -/

/-- Carrier of the $(2n + 2)$-dimensional oscillator Poisson algebra $\mathfrak{P}_{\lambda,\mu}^n$
over `R`, with basis coordinates along $e_{-1}$, $e_0$, $e_1, \dots, e_n$, and
$\hat{e}_1, \dots, \hat{e}_n$. -/
@[ext]
structure Oscillator (R : Type*) (n : ℕ) (lam : Fin n → R) (mu : R) where
  /-- Coordinate along $e_{-1}$. -/
  cNeg1 : R
  /-- Coordinate along $e_0$. -/
  c0 : R
  /-- Coordinates along $e_1, \dots, e_n$. -/
  ce : Fin n → R
  /-- Coordinates along $\hat{e}_1, \dots, \hat{e}_n$. -/
  ceHat : Fin n → R

namespace Oscillator

section CommRing

variable {R : Type*} [CommRing R] {n : ℕ} {lam : Fin n → R} {mu : R}

/-- Zero element of `Oscillator`. -/
instance : Zero (Oscillator R n lam mu) := ⟨⟨0, 0, 0, 0⟩⟩
/-- Addition on `Oscillator`. -/
instance : Add (Oscillator R n lam mu) :=
  ⟨fun x y ↦ ⟨x.cNeg1 + y.cNeg1, x.c0 + y.c0, x.ce + y.ce, x.ceHat + y.ceHat⟩⟩
/-- Negation on `Oscillator`. -/
instance : Neg (Oscillator R n lam mu) := ⟨fun x ↦ ⟨-x.cNeg1, -x.c0, -x.ce, -x.ceHat⟩⟩
/-- Subtraction on `Oscillator`. -/
instance : Sub (Oscillator R n lam mu) :=
  ⟨fun x y ↦ ⟨x.cNeg1 - y.cNeg1, x.c0 - y.c0, x.ce - y.ce, x.ceHat - y.ceHat⟩⟩
/-- Natural scalar multiplication on `Oscillator`. -/
instance : SMul ℕ (Oscillator R n lam mu) :=
  ⟨fun k x ↦ ⟨k • x.cNeg1, k • x.c0, k • x.ce, k • x.ceHat⟩⟩
/-- Integer scalar multiplication on `Oscillator`. -/
instance : SMul ℤ (Oscillator R n lam mu) :=
  ⟨fun k x ↦ ⟨k • x.cNeg1, k • x.c0, k • x.ce, k • x.ceHat⟩⟩
/-- Base-ring scalar multiplication on `Oscillator`. -/
instance : SMul R (Oscillator R n lam mu) :=
  ⟨fun r x ↦ ⟨r • x.cNeg1, r • x.c0, r • x.ce, r • x.ceHat⟩⟩
/-- Associative multiplication $e_{-1} \circ e_{-1} = \mu e_0$ on `Oscillator`. -/
instance : Mul (Oscillator R n lam mu) :=
  ⟨fun x y ↦ ⟨0, mu * x.cNeg1 * y.cNeg1, 0, 0⟩⟩

@[simp] lemma zero_cNeg1 : (0 : Oscillator R n lam mu).cNeg1 = 0 := rfl
@[simp] lemma zero_c0 : (0 : Oscillator R n lam mu).c0 = 0 := rfl
@[simp] lemma zero_ce : (0 : Oscillator R n lam mu).ce = 0 := rfl
@[simp] lemma zero_ceHat : (0 : Oscillator R n lam mu).ceHat = 0 := rfl
@[simp] lemma add_cNeg1 (x y : Oscillator R n lam mu) : (x + y).cNeg1 = x.cNeg1 + y.cNeg1 := rfl
@[simp] lemma add_c0 (x y : Oscillator R n lam mu) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_ce (x y : Oscillator R n lam mu) : (x + y).ce = x.ce + y.ce := rfl
@[simp] lemma add_ceHat (x y : Oscillator R n lam mu) : (x + y).ceHat = x.ceHat + y.ceHat := rfl
@[simp] lemma neg_cNeg1 (x : Oscillator R n lam mu) : (-x).cNeg1 = -x.cNeg1 := rfl
@[simp] lemma neg_c0 (x : Oscillator R n lam mu) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_ce (x : Oscillator R n lam mu) : (-x).ce = -x.ce := rfl
@[simp] lemma neg_ceHat (x : Oscillator R n lam mu) : (-x).ceHat = -x.ceHat := rfl
@[simp] lemma sub_cNeg1 (x y : Oscillator R n lam mu) : (x - y).cNeg1 = x.cNeg1 - y.cNeg1 := rfl
@[simp] lemma sub_c0 (x y : Oscillator R n lam mu) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_ce (x y : Oscillator R n lam mu) : (x - y).ce = x.ce - y.ce := rfl
@[simp] lemma sub_ceHat (x y : Oscillator R n lam mu) : (x - y).ceHat = x.ceHat - y.ceHat := rfl
@[simp] lemma smul_cNeg1 (r : R) (x : Oscillator R n lam mu) : (r • x).cNeg1 = r * x.cNeg1 := rfl
@[simp] lemma smul_c0 (r : R) (x : Oscillator R n lam mu) : (r • x).c0 = r * x.c0 := rfl
@[simp] lemma smul_ce (r : R) (x : Oscillator R n lam mu) : (r • x).ce = r • x.ce := rfl
@[simp] lemma smul_ceHat (r : R) (x : Oscillator R n lam mu) : (r • x).ceHat = r • x.ceHat := rfl
@[simp] lemma mul_cNeg1 (x y : Oscillator R n lam mu) : (x * y).cNeg1 = 0 := rfl
@[simp] lemma mul_c0 (x y : Oscillator R n lam mu) : (x * y).c0 = mu * x.cNeg1 * y.cNeg1 := rfl
@[simp] lemma mul_ce (x y : Oscillator R n lam mu) : (x * y).ce = 0 := rfl
@[simp] lemma mul_ceHat (x y : Oscillator R n lam mu) : (x * y).ceHat = 0 := rfl

/-- Commutative additive group structure on `Oscillator`. -/
instance : AddCommGroup (Oscillator R n lam mu) :=
  Function.Injective.addCommGroup
    (fun x : Oscillator R n lam mu ↦ (x.cNeg1, x.c0, x.ce, x.ceHat))
    (fun x y h ↦ by
      injection h with h1 hr1; injection hr1 with h2 hr2; injection hr2 with h3 h4
      exact Oscillator.ext h1 h2 h3 h4)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Non-unital commutative associative ring structure on `Oscillator` given by
$e_{-1} \circ e_{-1} = \mu e_0$. -/
instance : NonUnitalCommRing (Oscillator R n lam mu) :=
  { (inferInstance : AddCommGroup (Oscillator R n lam mu)) with
    mul := (· * ·)
    left_distrib := fun x y z ↦ by ext <;> simp [mul_add]
    right_distrib := fun x y z ↦ by ext <;> simp [mul_add, add_mul]
    zero_mul := fun x ↦ by ext <;> simp
    mul_zero := fun x ↦ by ext <;> simp
    mul_assoc := fun x y z ↦ by ext <;> simp
    mul_comm := fun x y ↦ by
      ext i
      · rfl
      · simp only [mul_c0]; ring
      · rfl
      · rfl }

/-- `R`-module structure on `Oscillator`. -/
instance : Module R (Oscillator R n lam mu) :=
  Function.Injective.module R
    { toFun := fun x : Oscillator R n lam mu ↦ (x.cNeg1, x.c0, x.ce, x.ceHat)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun x y h ↦ by
      injection h with h1 hr1; injection hr1 with h2 hr2; injection hr2 with h3 h4
      exact Oscillator.ext h1 h2 h3 h4)
    (fun _ _ ↦ rfl)

/-- Scalar tower compatibility for the associative product on `Oscillator`. -/
instance : IsScalarTower R (Oscillator R n lam mu) (Oscillator R n lam mu) where
  smul_assoc r x y := by ext <;> simp [mul_assoc, mul_left_comm]

end CommRing

/-- Canonical `R`-linear equivalence between `Oscillator R n lam mu` and
`R × R × (Fin n → R) × (Fin n → R)`. -/
def toProdEquiv (R : Type*) [CommRing R] (n : ℕ) (lam : Fin n → R) (mu : R) :
    Oscillator R n lam mu ≃ₗ[R] R × R × (Fin n → R) × (Fin n → R) where
  toFun x := (x.cNeg1, x.c0, x.ce, x.ceHat)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Basis vector $e_{-1}$ of `Oscillator`. -/
def eNeg1 (R : Type*) [CommRing R] (n : ℕ) (lam : Fin n → R) (mu : R) :
    Oscillator R n lam mu := ⟨1, 0, 0, 0⟩
/-- Central basis vector $e_0$ of `Oscillator`. -/
def e0 (R : Type*) [CommRing R] (n : ℕ) (lam : Fin n → R) (mu : R) :
    Oscillator R n lam mu := ⟨0, 1, 0, 0⟩
/-- Basis vector $e_i$ ($1 \leq i \leq n$) of `Oscillator`. -/
def e (R : Type*) [CommRing R] (n : ℕ) (lam : Fin n → R) (mu : R) (i : Fin n) :
    Oscillator R n lam mu := ⟨0, 0, Pi.single i 1, 0⟩
/-- Basis vector $\hat{e}_i$ ($1 \leq i \leq n$) of `Oscillator`. -/
def eHat (R : Type*) [CommRing R] (n : ℕ) (lam : Fin n → R) (mu : R) (i : Fin n) :
    Oscillator R n lam mu := ⟨0, 0, 0, Pi.single i 1⟩

section BasisLemmas

variable {R : Type*} [CommRing R] {n : ℕ} {lam : Fin n → R} {mu : R}

@[simp] lemma toProdEquiv_apply (x : Oscillator R n lam mu) :
    toProdEquiv R n lam mu x = (x.cNeg1, x.c0, x.ce, x.ceHat) := rfl
@[simp] lemma toProdEquiv_symm_apply (p : R × R × (Fin n → R) × (Fin n → R)) :
    (toProdEquiv R n lam mu).symm p = ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩ := rfl
@[simp] lemma eNeg1_cNeg1 : (eNeg1 R n lam mu).cNeg1 = 1 := rfl
@[simp] lemma eNeg1_c0 : (eNeg1 R n lam mu).c0 = 0 := rfl
@[simp] lemma eNeg1_ce : (eNeg1 R n lam mu).ce = 0 := rfl
@[simp] lemma eNeg1_ceHat : (eNeg1 R n lam mu).ceHat = 0 := rfl
@[simp] lemma e0_cNeg1 : (e0 R n lam mu).cNeg1 = 0 := rfl
@[simp] lemma e0_c0 : (e0 R n lam mu).c0 = 1 := rfl
@[simp] lemma e0_ce : (e0 R n lam mu).ce = 0 := rfl
@[simp] lemma e0_ceHat : (e0 R n lam mu).ceHat = 0 := rfl
@[simp] lemma e_cNeg1 (i : Fin n) : (e R n lam mu i).cNeg1 = 0 := rfl
@[simp] lemma e_c0 (i : Fin n) : (e R n lam mu i).c0 = 0 := rfl
@[simp] lemma e_ce (i : Fin n) : (e R n lam mu i).ce = Pi.single i 1 := rfl
@[simp] lemma e_ceHat (i : Fin n) : (e R n lam mu i).ceHat = 0 := rfl
@[simp] lemma eHat_cNeg1 (i : Fin n) : (eHat R n lam mu i).cNeg1 = 0 := rfl
@[simp] lemma eHat_c0 (i : Fin n) : (eHat R n lam mu i).c0 = 0 := rfl
@[simp] lemma eHat_ce (i : Fin n) : (eHat R n lam mu i).ce = 0 := rfl
@[simp] lemma eHat_ceHat (i : Fin n) : (eHat R n lam mu i).ceHat = Pi.single i 1 := rfl

private lemma sum_cNeg1 {ι : Type*} (s : Finset ι) (f : ι → Oscillator R n lam mu) :
    (∑ i ∈ s, f i).cNeg1 = ∑ i ∈ s, (f i).cNeg1 :=
  map_sum ({ toFun := Oscillator.cNeg1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    Oscillator R n lam mu →+ R) f s

private lemma sum_c0 {ι : Type*} (s : Finset ι) (f : ι → Oscillator R n lam mu) :
    (∑ i ∈ s, f i).c0 = ∑ i ∈ s, (f i).c0 :=
  map_sum ({ toFun := Oscillator.c0, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    Oscillator R n lam mu →+ R) f s

private lemma sum_ce {ι : Type*} (s : Finset ι) (f : ι → Oscillator R n lam mu) :
    (∑ i ∈ s, f i).ce = ∑ i ∈ s, (f i).ce :=
  map_sum ({ toFun := Oscillator.ce, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    Oscillator R n lam mu →+ (Fin n → R)) f s

private lemma sum_ceHat {ι : Type*} (s : Finset ι) (f : ι → Oscillator R n lam mu) :
    (∑ i ∈ s, f i).ceHat = ∑ i ∈ s, (f i).ceHat :=
  map_sum ({ toFun := Oscillator.ceHat, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    Oscillator R n lam mu →+ (Fin n → R)) f s

private lemma eq_sum_basis (x : Oscillator R n lam mu) :
    x = x.cNeg1 • eNeg1 R n lam mu + x.c0 • e0 R n lam mu +
      ∑ i : Fin n, x.ce i • e R n lam mu i + ∑ i : Fin n, x.ceHat i • eHat R n lam mu i := by
  ext i <;>
    simp [sum_cNeg1, sum_c0, sum_ce, sum_ceHat, Finset.sum_apply, Pi.single_apply]

private lemma span_basis_eq_top :
    Submodule.span R ({eNeg1 R n lam mu, e0 R n lam mu} ∪
      Set.range (e R n lam mu) ∪ Set.range (eHat R n lam mu)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  rw [eq_sum_basis x]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inl (Or.inl rfl))))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inl (Or.inr rfl))))
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩)))
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inr ⟨i, rfl⟩))

end BasisLemmas

section Field

variable (K : Type*) [Field K] (n : ℕ) (lam : Fin n → K) (mu : K)

/-- `Oscillator K n lam mu` is finite-dimensional over `K`. -/
instance : FiniteDimensional K (Oscillator K n lam mu) :=
  (toProdEquiv K n lam mu).symm.finiteDimensional

/-- The dimension of `Oscillator K n lam mu` over `K` is $2n + 2$. -/
@[simp]
theorem finrank_oscillator : Module.finrank K (Oscillator K n lam mu) = 2 * n + 2 := by
  rw [(toProdEquiv K n lam mu).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
  omega

end Field

end Oscillator

/-- The oscillator Lie bracket on `Oscillator R n lam mu`, determined by
$[e_{-1}, e_i] = \lambda_i \hat{e}_i$, $[e_{-1}, \hat{e}_i] = -\lambda_i e_i$, and
$[e_i, \hat{e}_i] = e_0$. -/
def oscillatorBracket (R : Type*) [CommRing R] (n : ℕ) (lam : Fin n → R) (mu : R) :
    Oscillator R n lam mu →ₗ[R] Oscillator R n lam mu →ₗ[R] Oscillator R n lam mu where
  toFun x :=
    { toFun := fun y ↦
        { cNeg1 := 0
          c0 := ∑ i : Fin n, (x.ce i * y.ceHat i - x.ceHat i * y.ce i)
          ce := fun i ↦ -(lam i) * (x.cNeg1 * y.ceHat i - x.ceHat i * y.cNeg1)
          ceHat := fun i ↦ lam i * (x.cNeg1 * y.ce i - x.ce i * y.cNeg1) }
      map_add' := fun y₁ y₂ ↦ by
        ext i
        · simp
        · simp only [Oscillator.add_ce, Oscillator.add_ceHat, Pi.add_apply, Oscillator.add_c0,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp only [Oscillator.add_cNeg1, Oscillator.add_ceHat, Pi.add_apply, Oscillator.add_ce]
          ring
        · simp only [Oscillator.add_cNeg1, Oscillator.add_ce, Pi.add_apply, Oscillator.add_ceHat]
          ring
      map_smul' := fun r y ↦ by
        ext i
        · simp
        · simp only [Oscillator.smul_ce, Oscillator.smul_ceHat, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, Oscillator.smul_c0, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp only [Oscillator.smul_cNeg1, Oscillator.smul_ceHat, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, Oscillator.smul_ce]
          ring
        · simp only [Oscillator.smul_cNeg1, Oscillator.smul_ce, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply, Oscillator.smul_ceHat]
          ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    ext i
    · simp
    · simp only [Oscillator.add_ce, Oscillator.add_ceHat, Pi.add_apply, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.add_apply, Oscillator.add_c0, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [Oscillator.add_cNeg1, Oscillator.add_ceHat, Pi.add_apply, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.add_apply, Oscillator.add_ce]
      ring
    · simp only [Oscillator.add_cNeg1, Oscillator.add_ce, Pi.add_apply, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.add_apply, Oscillator.add_ceHat]
      ring
  map_smul' r x := LinearMap.ext fun y ↦ by
    ext i
    · simp
    · simp only [Oscillator.smul_ce, Oscillator.smul_ceHat, Pi.smul_apply, smul_eq_mul,
        LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply, Oscillator.smul_c0,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [Oscillator.smul_cNeg1, Oscillator.smul_ceHat, LinearMap.coe_mk, AddHom.coe_mk,
        RingHom.id_apply, LinearMap.smul_apply, Oscillator.smul_ce, Pi.smul_apply, smul_eq_mul]
      ring
    · simp only [Oscillator.smul_cNeg1, Oscillator.smul_ce, LinearMap.coe_mk, AddHom.coe_mk,
        RingHom.id_apply, LinearMap.smul_apply, Oscillator.smul_ceHat, Pi.smul_apply, smul_eq_mul]
      ring

@[simp] lemma oscillatorBracket_cNeg1 {R : Type*} [CommRing R] {n : ℕ} {lam : Fin n → R} {mu : R}
    (x y : Oscillator R n lam mu) : (oscillatorBracket R n lam mu x y).cNeg1 = 0 := rfl
@[simp] lemma oscillatorBracket_c0 {R : Type*} [CommRing R] {n : ℕ} {lam : Fin n → R} {mu : R}
    (x y : Oscillator R n lam mu) :
    (oscillatorBracket R n lam mu x y).c0 =
      ∑ i : Fin n, (x.ce i * y.ceHat i - x.ceHat i * y.ce i) := rfl
@[simp] lemma oscillatorBracket_ce {R : Type*} [CommRing R] {n : ℕ} {lam : Fin n → R} {mu : R}
    (x y : Oscillator R n lam mu) (i : Fin n) :
    (oscillatorBracket R n lam mu x y).ce i =
      -(lam i) * (x.cNeg1 * y.ceHat i - x.ceHat i * y.cNeg1) := rfl
@[simp] lemma oscillatorBracket_ceHat {R : Type*} [CommRing R] {n : ℕ} {lam : Fin n → R} {mu : R}
    (x y : Oscillator R n lam mu) (i : Fin n) :
    (oscillatorBracket R n lam mu x y).ceHat i =
      lam i * (x.cNeg1 * y.ce i - x.ce i * y.cNeg1) := rfl

section OscillatorBasisBrackets

variable {R : Type*} [CommRing R] {n : ℕ} {lam : Fin n → R} {mu : R}

@[simp] lemma oscillatorBracket_e0_left (y : Oscillator R n lam mu) :
    oscillatorBracket R n lam mu (Oscillator.e0 R n lam mu) y = 0 := by
  ext <;> simp

@[simp] lemma oscillatorBracket_e0_right (x : Oscillator R n lam mu) :
    oscillatorBracket R n lam mu x (Oscillator.e0 R n lam mu) = 0 := by
  ext <;> simp

@[simp] lemma oscillatorBracket_eNeg1_e (i : Fin n) :
    oscillatorBracket R n lam mu (Oscillator.eNeg1 R n lam mu) (Oscillator.e R n lam mu i) =
      lam i • Oscillator.eHat R n lam mu i := by
  ext k
  · simp
  · simp
  · simp
  · by_cases hki : k = i
    · subst hki; simp
    · simp [Pi.single_eq_of_ne hki]

@[simp] lemma oscillatorBracket_eNeg1_eHat (i : Fin n) :
    oscillatorBracket R n lam mu (Oscillator.eNeg1 R n lam mu) (Oscillator.eHat R n lam mu i) =
      (-lam i) • Oscillator.e R n lam mu i := by
  ext k
  · simp
  · simp
  · by_cases hki : k = i
    · subst hki; simp
    · simp [Pi.single_eq_of_ne hki]
  · simp

@[simp] lemma oscillatorBracket_e_e (i j : Fin n) :
    oscillatorBracket R n lam mu (Oscillator.e R n lam mu i) (Oscillator.e R n lam mu j) = 0 := by
  ext k <;> simp

@[simp] lemma oscillatorBracket_eHat_eHat (i j : Fin n) :
    oscillatorBracket R n lam mu (Oscillator.eHat R n lam mu i)
      (Oscillator.eHat R n lam mu j) = 0 := by
  ext k <;> simp

@[simp] lemma oscillatorBracket_e_eHat (i j : Fin n) :
    oscillatorBracket R n lam mu (Oscillator.e R n lam mu i) (Oscillator.eHat R n lam mu j) =
      if i = j then Oscillator.e0 R n lam mu else 0 := by
  by_cases hij : i = j
  · subst hij; ext k <;> simp [Pi.single_apply]
  · ext k
    · simp [hij]
    · simp only [oscillatorBracket_c0, Oscillator.e_ce, Oscillator.eHat_ceHat,
        Oscillator.e_ceHat, Oscillator.eHat_ce, Pi.zero_apply, zero_mul, sub_zero, hij,
        ↓reduceIte, Oscillator.zero_c0]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hmi : m = i
      · subst hmi; simp [Pi.single_eq_of_ne hij]
      · simp [Pi.single_eq_of_ne hmi]
    · simp [hij]
    · simp [hij]

end OscillatorBasisBrackets

/-- The oscillator bracket `oscillatorBracket R n lam mu` is a Poisson bracket on
`Oscillator R n lam mu`. -/
theorem isPoissonBracket_oscillatorBracket (R : Type*) [CommRing R] (n : ℕ) (lam : Fin n → R)
    (mu : R) : IsPoissonBracket (oscillatorBracket R n lam mu) := by
  rw [isPoissonBracket_iff]
  refine ⟨fun x ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · ext i
    · simp
    · simp only [oscillatorBracket_c0, Oscillator.zero_c0]
      exact Finset.sum_eq_zero fun _ _ ↦ by ring
    · simp only [oscillatorBracket_ce, Oscillator.zero_ce, Pi.zero_apply]; ring
    · simp only [oscillatorBracket_ceHat, Oscillator.zero_ceHat, Pi.zero_apply]; ring
  · ext i
    · simp
    · simp only [Oscillator.add_c0, oscillatorBracket_c0, oscillatorBracket_ce,
        oscillatorBracket_ceHat, Oscillator.zero_c0, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun _ _ ↦ by ring
    · simp only [Oscillator.add_ce, Pi.add_apply, oscillatorBracket_ce, oscillatorBracket_cNeg1,
        oscillatorBracket_ceHat, Oscillator.zero_ce, Pi.zero_apply]
      ring
    · simp only [Oscillator.add_ceHat, Pi.add_apply, oscillatorBracket_ceHat,
        oscillatorBracket_cNeg1, oscillatorBracket_ce, Oscillator.zero_ceHat, Pi.zero_apply]
      ring
  · ext i <;> simp

section OscillatorInvariants

private def oscCNeg1LM (K : Type*) [CommRing K] (n : ℕ) (lam : Fin n → K) (mu : K) :
    Oscillator K n lam mu →ₗ[K] K where
  toFun x := x.cNeg1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def oscSympProj (K : Type*) [CommRing K] (n : ℕ) (lam : Fin n → K) (mu : K) :
    Oscillator K n lam mu →ₗ[K] (Fin n → K) × (Fin n → K) where
  toFun x := (x.ce, x.ceHat)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma osc_e0_ne_zero (K : Type*) [Field K] (n : ℕ) (lam : Fin n → K) (mu : K) :
    Oscillator.e0 K n lam mu ≠ 0 := by
  intro h
  have h0 : (1 : K) = 0 := by simpa using congrArg Oscillator.c0 h
  exact one_ne_zero h0

private lemma finrank_le_one_of_le_span_e0 {K : Type*} [Field K] {n : ℕ} {lam : Fin n → K} {mu : K}
    (S : Submodule K (Oscillator K n lam mu))
    (hS : ∀ x ∈ S, x.cNeg1 = 0 ∧ x.ce = 0 ∧ x.ceHat = 0) :
    Module.finrank K S ≤ 1 := by
  have hle : S ≤ K ∙ Oscillator.e0 K n lam mu := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hS x hx
    rw [Submodule.mem_span_singleton]
    refine ⟨x.c0, ?_⟩
    ext i <;> simp [h1, h2, h3]
  have hdim : Module.finrank K (K ∙ Oscillator.e0 K n lam mu) = 1 :=
    finrank_span_singleton (osc_e0_ne_zero K n lam mu)
  exact hdim ▸ Submodule.finrank_mono hle

/-- Over any field `K`, if $n \geq 1$ and $\lambda_i \neq 0$ for all $i$, every Lie-abelian
subspace of the oscillator algebra has dimension at most $n + 1$. -/
theorem oscillator_alphaL_le (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → K}
    (hlam : ∀ i, lam i ≠ 0) (mu : K) :
    alphaL K (oscillatorBracket K n lam mu) ≤ n + 1 := by
  obtain ⟨A, hA, hfin⟩ := exists_isLieAbelian_finrank_eq_alphaL K (oscillatorBracket K n lam mu)
  rw [← hfin]
  by_cases hex : ∃ x ∈ A, x.cNeg1 ≠ 0
  · obtain ⟨x, hxA, hx0⟩ := hex
    rw [finrank_eq_finrank_map_add_inf_ker A (oscCNeg1LM K n lam mu)]
    have hmap : Module.finrank K (A.map (oscCNeg1LM K n lam mu)) ≤ 1 :=
      (Submodule.finrank_le _).trans (by simp)
    have hker : Module.finrank K ↥(A ⊓ LinearMap.ker (oscCNeg1LM K n lam mu)) ≤ 1 := by
      refine finrank_le_one_of_le_span_e0 _ fun y hy ↦ ?_
      have hy0 : y.cNeg1 = 0 := LinearMap.mem_ker.mp hy.2
      have hbr : oscillatorBracket K n lam mu x y = 0 := hA x hxA y hy.1
      refine ⟨hy0, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · have h1 : lam i * (x.cNeg1 * y.ce i) = 0 := by
          simpa [hy0] using congrArg (fun z ↦ z.ceHat i) hbr
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (hlam i))).resolve_left hx0
      · have h1 : -(lam i) * (x.cNeg1 * y.ceHat i) = 0 := by
          simpa [hy0] using congrArg (fun z ↦ z.ce i) hbr
        have h2 := (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr (hlam i))
        exact (mul_eq_zero.mp h2).resolve_left hx0
    omega
  · push Not at hex
    rw [finrank_eq_finrank_map_add_inf_ker A (oscSympProj K n lam mu)]
    have hiso : ∀ u ∈ A.map (oscSympProj K n lam mu), ∀ v ∈ A.map (oscSympProj K n lam mu),
        sympForm K n u v = 0 := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hbr := congrArg Oscillator.c0 (hA x hx y hy)
      simpa [sympForm_apply, oscSympProj] using hbr
    have hmap := finrank_le_of_isotropic_sympForm (A.map (oscSympProj K n lam mu)) hiso
    have hker : Module.finrank K ↥(A ⊓ LinearMap.ker (oscSympProj K n lam mu)) ≤ 1 := by
      refine finrank_le_one_of_le_span_e0 _ fun y hy ↦ ?_
      have hyk : (y.ce, y.ceHat) = (0, 0) := LinearMap.mem_ker.mp hy.2
      exact ⟨hex y hy.1, congrArg Prod.fst hyk, congrArg Prod.snd hyk⟩
    omega

private def oscCoordOption (K : Type*) [CommRing K] (n : ℕ) (lam : Fin n → K) (mu : K) :
    Option (Fin n) → Oscillator K n lam mu →ₗ[K] K
  | none => { toFun := Oscillator.c0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  | some i =>
    { toFun := fun x ↦ x.ce i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- For the real oscillator Poisson algebra $\mathfrak{P}_{\lambda,\mu}^n$ with $n \geq 1$ and
$\lambda_i > 0$, the maximal dimension of an abelian subalgebra is $\alpha = n + 1$. -/
theorem oscillator_real_alpha {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (mu : ℝ) : alpha ℝ (oscillatorBracket ℝ n lam mu) = n + 1 := by
  apply le_antisymm
  · exact (alpha_le_alphaL ℝ (oscillatorBracket ℝ n lam mu)).trans
      (oscillator_alphaL_le ℝ hn (fun i ↦ ne_of_gt (hlam i)) mu)
  · let v : Option (Fin n) → Oscillator ℝ n lam mu
      | none => Oscillator.e0 ℝ n lam mu
      | some i => Oscillator.e ℝ n lam mu i
    let A := Submodule.span ℝ (Set.range v)
    have hAb : IsAbelian (oscillatorBracket ℝ n lam mu) A := by
      rw [isAbelian_iff]
      refine fun x hx y hy ↦ ⟨?_, ?_⟩
      · exact bilinear_zero_on_span (mulBil ℝ _)
          (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; cases a <;> cases b <;> ext <;> simp [v]) x hx y hy
      · exact bilinear_zero_on_span (oscillatorBracket ℝ n lam mu)
          (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; cases a <;> cases b <;> simp [v]) x hx y hy
    have hdim : Module.finrank ℝ A = n + 1 := by
      rw [finrank_span_of_coord (oscCoordOption ℝ n lam mu)]
      · simp
      · intro a; cases a <;> simp [oscCoordOption, v]
      · intro a b hab
        cases a <;> cases b
        · exact absurd rfl hab
        · simp [oscCoordOption, v]
        · simp [oscCoordOption, v]
        · rename_i i j
          have hij : i ≠ j := fun h ↦ hab (congrArg some h)
          simp [oscCoordOption, v, Pi.single_eq_of_ne hij]
    exact hdim ▸ finrank_le_alpha ℝ hAb

private lemma osc_e0_isIdeal_and_isAbelian (K : Type*) [Field K] (n : ℕ) (lam : Fin n → K)
    (mu : K) :
    IsIdeal (oscillatorBracket K n lam mu) (K ∙ Oscillator.e0 K n lam mu) ∧
      IsAbelian (oscillatorBracket K n lam mu) (K ∙ Oscillator.e0 K n lam mu) := by
  have hB := isPoissonBracket_oscillatorBracket K n lam mu
  refine ⟨(isIdeal_iff_of_isPoissonBracket hB).mpr fun x hx y ↦ ?_,
    isAbelian_iff.mpr fun x hx y _ ↦ ?_⟩
  · rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨r, rfl⟩
    have hm : (r • Oscillator.e0 K n lam mu) * y = 0 := by ext <;> simp
    rw [hm, map_smul, LinearMap.smul_apply, oscillatorBracket_e0_left, smul_zero]
    exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  · rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨r, rfl⟩
    refine ⟨by ext <;> simp, ?_⟩
    rw [map_smul, LinearMap.smul_apply, oscillatorBracket_e0_left, smul_zero]

/-- For the real oscillator Poisson algebra $\mathfrak{P}_{\lambda,\mu}^n$ with $n \geq 1$ and
$\lambda_i > 0$, the maximal dimension of an abelian ideal is $\beta = 1$. -/
theorem oscillator_real_beta {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (mu : ℝ) : beta ℝ (oscillatorBracket ℝ n lam mu) = 1 := by
  apply le_antisymm
  · obtain ⟨I, hI, hAb, hfin⟩ := exists_isIdeal_finrank_eq_beta ℝ (oscillatorBracket ℝ n lam mu)
    rw [← hfin]
    have hzero_of_cNeg1 : ∀ y ∈ I, y.cNeg1 = 0 → y.ce = 0 ∧ y.ceHat = 0 := by
      intro y hy hy0
      have hzI : oscillatorBracket ℝ n lam mu (Oscillator.eNeg1 ℝ n lam mu) y ∈ I :=
        (hI y hy _).2.2.2
      have hbr0 :
          (oscillatorBracket ℝ n lam mu y
            (oscillatorBracket ℝ n lam mu (Oscillator.eNeg1 ℝ n lam mu) y)).c0 = 0 :=
        congrArg Oscillator.c0 ((hAb y hy _ hzI).2)
      have hsum : ∑ i : Fin n, lam i * (y.ce i ^ 2 + y.ceHat i ^ 2) = 0 := by
        rw [← hbr0, oscillatorBracket_c0]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [oscillatorBracket_ceHat, oscillatorBracket_ce, Oscillator.eNeg1_cNeg1, hy0]
        ring
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (le_of_lt (hlam i)) (add_nonneg (sq_nonneg _) (sq_nonneg _))).mp hsum
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · have hi := (mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_left
          (ne_of_gt (hlam i))
        have hle : y.ce i ^ 2 ≤ 0 := by linarith [sq_nonneg (y.ceHat i)]
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg (y.ce i)))
      · have hi := (mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_left
          (ne_of_gt (hlam i))
        have hle : y.ceHat i ^ 2 ≤ 0 := by linarith [sq_nonneg (y.ce i)]
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg (y.ceHat i)))
    refine finrank_le_one_of_le_span_e0 I fun x hx ↦ ?_
    have hx0 : x.cNeg1 = 0 := by
      let i₀ : Fin n := ⟨0, hn⟩
      let y := oscillatorBracket ℝ n lam mu x (Oscillator.e ℝ n lam mu i₀)
      have hyI : y ∈ I := (hI x hx _).2.2.1
      have hy_ceHat : y.ceHat = 0 := (hzero_of_cNeg1 y hyI rfl).2
      have hval : y.ceHat i₀ = 0 := congrFun hy_ceHat i₀
      simp only [y, oscillatorBracket_ceHat, Oscillator.e_ce, Oscillator.e_cNeg1, Pi.single_eq_same,
        mul_one, mul_zero, sub_zero, mul_eq_zero] at hval
      exact hval.resolve_left (ne_of_gt (hlam i₀))
    exact ⟨hx0, (hzero_of_cNeg1 x hx hx0).1, (hzero_of_cNeg1 x hx hx0).2⟩
  · obtain ⟨hId, hAb⟩ := osc_e0_isIdeal_and_isAbelian ℝ n lam mu
    have hdim : Module.finrank ℝ (ℝ ∙ Oscillator.e0 ℝ n lam mu) = 1 :=
      finrank_span_singleton (osc_e0_ne_zero ℝ n lam mu)
    exact hdim ▸ finrank_le_beta ℝ hId hAb

/-- On the real oscillator Poisson algebra $\mathfrak{P}_{\lambda,\mu}^n$ with $n \geq 1$ and
$\lambda_i > 0$, $\beta(\mathfrak{P}_{\lambda,\mu}^n) < \alpha(\mathfrak{P}_{\lambda,\mu}^n)$. -/
theorem oscillator_real_beta_lt_alpha {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (mu : ℝ) :
    beta ℝ (oscillatorBracket ℝ n lam mu) < alpha ℝ (oscillatorBracket ℝ n lam mu) := by
  rw [oscillator_real_beta hn hlam mu, oscillator_real_alpha hn hlam mu]
  omega

/-- Counterexample to the printed Section 4 remark inequality
$\alpha(\mathfrak{P}_{1,\mu}^1) < \beta(\mathfrak{P}_{1,\mu}^1)$: for every $\mu \in \mathbb{R}$,
the 4-dimensional real oscillator Poisson algebra $\mathfrak{P}_{1,\mu}^1$ satisfies
$\alpha = 2$ and $\beta = 1$, so $\neg (\alpha < \beta)$. -/
theorem oscillator_real_counterexample_alpha_lt_beta (mu : ℝ) :
    IsPoissonBracket (oscillatorBracket ℝ 1 (fun _ ↦ 1) mu) ∧
      Module.finrank ℝ (Oscillator ℝ 1 (fun _ ↦ 1) mu) = 4 ∧
      alpha ℝ (oscillatorBracket ℝ 1 (fun _ ↦ 1) mu) = 2 ∧
      beta ℝ (oscillatorBracket ℝ 1 (fun _ ↦ 1) mu) = 1 ∧
      ¬ (alpha ℝ (oscillatorBracket ℝ 1 (fun _ ↦ 1) mu) <
        beta ℝ (oscillatorBracket ℝ 1 (fun _ ↦ 1) mu)) := by
  have hlam : ∀ i : Fin 1, (0 : ℝ) < (fun _ ↦ 1) i := fun _ ↦ zero_lt_one
  have ha := oscillator_real_alpha (le_refl 1) hlam mu
  have hb := oscillator_real_beta (le_refl 1) hlam mu
  exact ⟨isPoissonBracket_oscillatorBracket ℝ 1 (fun _ ↦ 1) mu,
    Oscillator.finrank_oscillator ℝ 1 (fun _ ↦ 1) mu, ha, hb, by omega⟩

/-- For the complex oscillator Poisson algebra $\mathfrak{P}_{\lambda,\mu}^n$ with $n \geq 1$ and
$\lambda_i > 0$, both $\alpha(\mathfrak{P}_{\lambda,\mu}^n)$ and
$\beta(\mathfrak{P}_{\lambda,\mu}^n)$ equal $n + 1$. -/
theorem oscillator_complex_alpha_eq_beta {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (mu : ℝ) :
    alpha ℂ (oscillatorBracket ℂ n (fun i ↦ (lam i : ℂ)) (mu : ℂ)) = n + 1 ∧
      beta ℂ (oscillatorBracket ℂ n (fun i ↦ (lam i : ℂ)) (mu : ℂ)) = n + 1 := by
  let lamC : Fin n → ℂ := fun i ↦ (lam i : ℂ)
  let muC : ℂ := (mu : ℂ)
  let B := oscillatorBracket ℂ n lamC muC
  have hB := isPoissonBracket_oscillatorBracket ℂ n lamC muC
  have hlamC : ∀ i, lamC i ≠ 0 := fun i ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt (hlam i))
  have hupper : alpha ℂ B ≤ n + 1 :=
    (alpha_le_alphaL ℂ B).trans (oscillator_alphaL_le ℂ hn hlamC muC)
  let v : Option (Fin n) → Oscillator ℂ n lamC muC
    | none => Oscillator.e0 ℂ n lamC muC
    | some i => Oscillator.e ℂ n lamC muC i + Complex.I • Oscillator.eHat ℂ n lamC muC i
  let I := Submodule.span ℂ (Set.range v)
  have hv_none : Oscillator.e0 ℂ n lamC muC ∈ I := Submodule.subset_span ⟨none, rfl⟩
  have hv_some : ∀ i : Fin n,
      Oscillator.e ℂ n lamC muC i + Complex.I • Oscillator.eHat ℂ n lamC muC i ∈ I :=
    fun i ↦ Submodule.subset_span ⟨some i, rfl⟩
  have hAb : IsAbelian B I := by
    rw [isAbelian_iff]
    refine fun x hx y hy ↦ ⟨?_, ?_⟩
    · exact bilinear_zero_on_span (mulBil ℂ _)
        (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; cases a <;> cases b <;> ext <;> simp [v]) x hx y hy
    · refine bilinear_zero_on_span B (fun _ ha _ hb ↦ ?_) x hx y hy
      rcases ha with ⟨a, rfl⟩; rcases hb with ⟨b, rfl⟩
      cases a with
      | none => simp [B, v]
      | some i =>
        cases b with
        | none => simp [B, v]
        | some j =>
          simp only [B, v, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            oscillatorBracket_e_e, oscillatorBracket_eHat_eHat, oscillatorBracket_e_eHat,
            hB.skew (Oscillator.eHat ℂ n lamC muC i) (Oscillator.e ℂ n lamC muC j),
            oscillatorBracket_e_eHat j i]
          by_cases hij : i = j
          · subst hij; simp
          · have hji : j ≠ i := Ne.symm hij
            simp [hij, hji]
  have hId : IsIdeal B I := by
    rw [isIdeal_iff_of_isPoissonBracket hB]
    refine fun x hx y ↦ ⟨?_, ?_⟩
    · refine bilinear_mem_on_span_top (mulBil ℂ _) Oscillator.span_basis_eq_top
        (fun u hu w _ ↦ ?_) x hx y
      rcases hu with ⟨a, rfl⟩
      have hmul : v a * w = 0 := by
        cases a <;> ext <;> simp [v]
      rw [mulBil_apply, hmul]; exact I.zero_mem
    · refine bilinear_mem_on_span_top B Oscillator.span_basis_eq_top (fun u hu w hw ↦ ?_) x hx y
      rcases hu with ⟨a, rfl⟩
      cases a with
      | none => simp [B, v]
      | some i =>
        rcases hw with ((rfl | rfl) | ⟨j, rfl⟩) | ⟨j, rfl⟩
        · have heq : B (v (some i)) (Oscillator.eNeg1 ℂ n lamC muC) =
              (Complex.I * lamC i) • v (some i) := by
            rw [hB.skew]
            simp only [v, map_add, map_smul, oscillatorBracket_eNeg1_e,
              oscillatorBracket_eNeg1_eHat, smul_add, smul_smul, neg_add_rev, ← neg_smul]
            have h1 : -(Complex.I * -lamC i) = Complex.I * lamC i := by ring
            have h2 : -(lamC i) = Complex.I * lamC i * Complex.I := by
              rw [show Complex.I * lamC i * Complex.I = lamC i * (Complex.I * Complex.I) by ring,
                Complex.I_mul_I]
              ring
            rw [h1, h2, add_comm]
          rw [heq]; exact I.smul_mem _ (hv_some i)
        · simp [B, v]
        · rw [hB.skew]
          simp only [v, map_add, map_smul, oscillatorBracket_e_e, oscillatorBracket_e_eHat]
          by_cases hij : j = i
          · subst hij; simp only [↓reduceIte, zero_add, neg_mem_iff]
            exact I.smul_mem Complex.I hv_none
          · simp [hij]
        · simp only [B, v, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            oscillatorBracket_eHat_eHat, oscillatorBracket_e_eHat]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte, smul_zero, add_zero]; exact hv_none
          · simp [hij]
  have hdim : Module.finrank ℂ I = n + 1 := by
    rw [finrank_span_of_coord (oscCoordOption ℂ n lamC muC)]
    · simp
    · intro a; cases a <;> simp [oscCoordOption, v]
    · intro a b hab
      cases a <;> cases b
      · exact absurd rfl hab
      · simp [oscCoordOption, v]
      · simp [oscCoordOption, v]
      · rename_i i j
        have hij : i ≠ j := fun h ↦ hab (congrArg some h)
        simp [oscCoordOption, v, Pi.single_eq_of_ne hij]
  have hlow : n + 1 ≤ beta ℂ B := hdim ▸ finrank_le_beta ℂ hId hAb
  have hba : beta ℂ B ≤ alpha ℂ B := beta_le_alpha ℂ B
  exact ⟨le_antisymm hupper (hlow.trans hba), le_antisymm (hba.trans hupper) hlow⟩

private lemma oscillator_finrank_ker_cNeg1 (K : Type*) [Field K] (n : ℕ) (lam : Fin n → K)
    (mu : K) :
    2 * n + 1 ≤ betaA K (Oscillator K n lam mu) := by
  have hId : IsAssocIdeal (LinearMap.ker (oscCNeg1LM K n lam mu)) :=
    fun _ _ _ ↦ LinearMap.mem_ker.mpr rfl
  have hAb : IsAssocAbelian (LinearMap.ker (oscCNeg1LM K n lam mu)) := fun x hx y _ ↦ by
    have hx0 : x.cNeg1 = 0 := LinearMap.mem_ker.mp hx
    ext <;> simp [hx0]
  have hrn := LinearMap.finrank_range_add_finrank_ker (oscCNeg1LM K n lam mu)
  have hr : Module.finrank K (LinearMap.range (oscCNeg1LM K n lam mu)) ≤ 1 :=
    (Submodule.finrank_le _).trans (by simp)
  rw [Oscillator.finrank_oscillator] at hrn
  have hI : 2 * n + 1 ≤ Module.finrank K (LinearMap.ker (oscCNeg1LM K n lam mu)) := by omega
  exact hI.trans (finrank_le_betaA K hId hAb)

/-- On the complex oscillator Poisson algebra $\mathfrak{P}_{\lambda,\mu}^n$ with $n \geq 1$ and
$\lambda_i > 0$, $\alpha_L(\mathfrak{P}_{\lambda,\mu}^n) <
\alpha_A(\mathfrak{P}_{\lambda,\mu}^n)$ (in particular for $\mathfrak{P}_{1,\mu}^1$). -/
theorem oscillator_complex_alphaL_lt_alphaA {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (mu : ℝ) :
    alphaL ℂ (oscillatorBracket ℂ n (fun i ↦ (lam i : ℂ)) (mu : ℂ)) <
      alphaA ℂ (Oscillator ℂ n (fun i ↦ (lam i : ℂ)) (mu : ℂ)) := by
  have h1 := oscillator_alphaL_le ℂ hn
    (fun i ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt (hlam i))) (mu : ℂ)
  have h2 := (oscillator_finrank_ker_cNeg1 ℂ n (fun i ↦ (lam i : ℂ)) (mu : ℂ)).trans
    (betaA_le_alphaA ℂ)
  omega

/-- On the complex oscillator Poisson algebra $\mathfrak{P}_{\lambda,\mu}^n$ with $n \geq 1$ and
$\lambda_i > 0$, $\beta_L(\mathfrak{P}_{\lambda,\mu}^n) <
\beta_A(\mathfrak{P}_{\lambda,\mu}^n)$ (in particular for $\mathfrak{P}_{1,\mu}^1$). -/
theorem oscillator_complex_betaL_lt_betaA {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) (mu : ℝ) :
    betaL ℂ (oscillatorBracket ℂ n (fun i ↦ (lam i : ℂ)) (mu : ℂ)) <
      betaA ℂ (Oscillator ℂ n (fun i ↦ (lam i : ℂ)) (mu : ℂ)) := by
  have h1 := (betaL_le_alphaL ℂ _).trans (oscillator_alphaL_le ℂ hn
    (fun i ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt (hlam i))) (mu : ℂ))
  have h2 := oscillator_finrank_ker_cNeg1 ℂ n (fun i ↦ (lam i : ℂ)) (mu : ℂ)
  omega

end OscillatorInvariants

end PoissonAlgebra

end Papers.arxiv_2405_05859
