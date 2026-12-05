module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H.
   Bueno-Carreño, Juan Jacobo Simón, "Constructions of Abelian Codes multiplying dimension of
   cyclic codes", arXiv:2402.04295 (v1), https://arxiv.org/abs/2402.04295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04295.RootsAndOrbits

/-!
# Section 2 (Part 3): Discrete Fourier Transform, Afforded Matrices, and Matrix Ordering

This module formalizes the discrete Fourier transform, hypercolumns, $q$-orbit matrices, supports,
and the partial ordering of Section 2 (`\label{preliminares}`, lines 119–133) of José Joaquín
Bernal, Diana H. Bueno-Carreño, and Juan Jacobo Simón, *"Constructions of Abelian Codes
multiplying dimension of cyclic codes"* (`arXiv:2402.04295v1`):

1. **Discrete Fourier transform (Mattson–Solomon polynomial)**:
   the 1D and 2D discrete Fourier transforms `dft1D` and `dft2D` ($\varphi_{\alpha, f}$ and
   $\varphi_{\hat\alpha, f}$), explicit inverse transforms `invDft1D` and `invDft2D`, and the
   $\mathbb{L}$-algebra isomorphisms `dftAlgEquiv1D` and `dftAlgEquiv2D` in the semisimple case.
2. **Hypercolumns, matrices afforded by defining sets, support, and partial ordering**:
   rows `matrixRow` ($H_M(1, i)$) and columns `matrixCol` ($H_M(2, j)$), vectors `affordedVector1D`
   and matrices `affordedMatrix2D` ($M(D)$) afforded by subsets $D$, supports `vecSupport1D` and
   `matrixSupport2D` ($\mathrm{supp}(M)$), complements `vecZeroSet1D` and `matrixZeroSet2D`
   ($\mathcal{D}(M(D)) = D$), and partial orderings `qOrbitVecLe` and `qOrbitMatrixLe`
   ($M(D) \le M(D') \iff \mathrm{supp}(M(D)) \subseteq \mathrm{supp}(M(D')) \iff D' \subseteq D$,
   Equation `\label{matrixordering}`).

## Main declarations

* `Papers.arxiv_2402_04295.dft1D`, `Papers.arxiv_2402_04295.invDft1D`,
  `Papers.arxiv_2402_04295.dftAlgEquiv1D`, `Papers.arxiv_2402_04295.dft2D`,
  `Papers.arxiv_2402_04295.invDft2D`, `Papers.arxiv_2402_04295.dftAlgEquiv2D`.
* `Papers.arxiv_2402_04295.matrixRow`, `Papers.arxiv_2402_04295.matrixCol`,
  `Papers.arxiv_2402_04295.affordedVector1D`, `Papers.arxiv_2402_04295.affordedMatrix2D`,
  `Papers.arxiv_2402_04295.vecSupport1D`, `Papers.arxiv_2402_04295.vecZeroSet1D`,
  `Papers.arxiv_2402_04295.matrixSupport2D`, `Papers.arxiv_2402_04295.matrixZeroSet2D`,
  `Papers.arxiv_2402_04295.qOrbitVecLe`, `Papers.arxiv_2402_04295.qOrbitMatrixLe`,
  `Papers.arxiv_2402_04295.qOrbitMatrixLe_affordedMatrix2D_iff`.

## Source correspondence

* `main.tex` (`arXiv:2402.04295v1`):
  * Section 2 (`\label{preliminares}`, lines 119–133): discrete Fourier transform
    $\varphi_{\hat\alpha, f}$, rows $H_M(1, i)$ and columns $H_M(2, j)$, $q$-orbit matrix $M(D)$,
    support $\mathrm{supp}(M)$ and complement $\mathcal{D}(M)$, and matrix partial ordering.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2402_04295

/-! ### Discrete Fourier transform (Mattson–Solomon polynomial) -/

section DiscreteFourierTransform

variable {F L : Type*} [CommRing F] [Field L] [Algebra F L] {r r₁ r₂ : ℕ}

theorem IsBivariatePrimitiveRoot.fst {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp) : IsPrimitiveRoot αp.1 r₁ :=
  ((isBivariatePrimitiveRoot_def r₁ r₂ αp).mp hα).1

theorem IsBivariatePrimitiveRoot.snd {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp) : IsPrimitiveRoot αp.2 r₂ :=
  ((isBivariatePrimitiveRoot_def r₁ r₂ αp).mp hα).2

/-- The univariate discrete Fourier transform (Mattson–Solomon polynomial)
$\varphi_{\alpha, f} = \sum_{i \in \mathbb{Z}_r} f(\alpha^i) X^i \in \mathbb{L}(r)$ of
$f \in F(r)$. -/
noncomputable def dft1D [NeZero r] (α : L) (f : CyclicGroupAlg F r) : CyclicGroupAlg L r :=
  ofCoeffVec1D (fun a ↦ evalAtRoot1D f α a)

/-- Defining equation for `dft1D`. -/
theorem dft1D_def [NeZero r] (α : L) (f : CyclicGroupAlg F r) :
    dft1D α f = ofCoeffVec1D (fun a ↦ evalAtRoot1D f α a) := (rfl)

@[simp, grind =]
theorem coeff_dft1D [NeZero r] (α : L) (f : CyclicGroupAlg F r) (a : ZMod r) :
    (dft1D α f).coeff a = evalAtRoot1D f α a := by
  simp [dft1D_def]

theorem coeffVec1D_dft1D [NeZero r] (α : L) (f : CyclicGroupAlg F r) (a : ZMod r) :
    coeffVec1D (dft1D α f) a = evalAtRoot1D f α a := by
  simp [dft1D_def]

/-- The inverse univariate discrete Fourier transform $\varphi_\alpha^{-1}(g) \in \mathbb{L}(r)$ of
a vector $g : \mathbb{Z}_r \to \mathbb{L}$. -/
noncomputable def invDft1D [NeZero r] (α : L) (g : ZMod r → L) : CyclicGroupAlg L r :=
  ofCoeffVec1D (fun i ↦ (r : L)⁻¹ * ∑ a : ZMod r, g a * zmodPow α (-(i * a)))

/-- Defining equation for `invDft1D`. -/
theorem invDft1D_def [NeZero r] (α : L) (g : ZMod r → L) :
    invDft1D α g =
      ofCoeffVec1D (fun i ↦ (r : L)⁻¹ * ∑ a : ZMod r, g a * zmodPow α (-(i * a))) := (rfl)

@[simp, grind =]
theorem coeff_invDft1D [NeZero r] (α : L) (g : ZMod r → L) (i : ZMod r) :
    (invDft1D α g).coeff i = (r : L)⁻¹ * ∑ a : ZMod r, g a * zmodPow α (-(i * a)) := by
  simp [invDft1D_def]

theorem coeff_invDft1D_dft1D [NeZero r] {α : L} (hα : IsPrimitiveRoot α r) (hr : (r : L) ≠ 0)
    (f : CyclicGroupAlg F r) (i : ZMod r) :
    (invDft1D α (coeffVec1D (dft1D α f))).coeff i = algebraMap F L (f.coeff i) := by
  rw [coeff_invDft1D]
  simp only [coeffVec1D_dft1D, evalAtRoot1D_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ j : ZMod r,
      (∑ a : ZMod r, algebraMap F L (f.coeff j) * zmodPow α (j * a) * zmodPow α (-(i * a))) =
        algebraMap F L (f.coeff j) * if j = i then (r : L) else 0 := by
    intro j
    have hrew : ∀ a : ZMod r,
        algebraMap F L (f.coeff j) * zmodPow α (j * a) * zmodPow α (-(i * a)) =
          algebraMap F L (f.coeff j) * zmodPow α ((j - i) * a) := by
      intro a
      rw [mul_assoc, ← zmodPow_add hα.pow_eq_one, sub_mul, sub_eq_add_neg]
    simp_rw [hrew, ← Finset.mul_sum, sum_zmodPow_mul hα (j - i), sub_eq_zero]
  simp_rw [hinner]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [mul_comm _ (r : L), inv_mul_cancel_left₀ hr]

theorem evalAtRoot1D_invDft1D [NeZero r] {α : L} (hα : IsPrimitiveRoot α r) (hr : (r : L) ≠ 0)
    (g : ZMod r → L) (a : ZMod r) :
    evalAtRoot1D (invDft1D α g) α a = g a := by
  rw [evalAtRoot1D_def]
  simp only [coeff_invDft1D, Algebra.algebraMap_self, RingHom.id_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ b : ZMod r,
      (∑ i : ZMod r, (r : L)⁻¹ * (g b * zmodPow α (-(i * b))) * zmodPow α (i * a)) =
        (r : L)⁻¹ * g b * if a = b then (r : L) else 0 := by
    intro b
    have hrew : ∀ i : ZMod r,
        (r : L)⁻¹ * (g b * zmodPow α (-(i * b))) * zmodPow α (i * a) =
          ((r : L)⁻¹ * g b) * zmodPow α ((a - b) * i) := by
      intro i
      have hexp : -(i * b) + i * a = (a - b) * i := by ring
      rw [mul_assoc, mul_assoc, ← zmodPow_add hα.pow_eq_one, hexp, ← mul_assoc]
    simp_rw [hrew, ← Finset.mul_sum, sum_zmodPow_mul hα (a - b), sub_eq_zero]
  simp_rw [hinner]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [mul_comm ((r : L)⁻¹) (g a), mul_assoc, inv_mul_cancel₀ hr, mul_one]

/-- The 1D discrete Fourier transform as an $\mathbb{L}$-algebra isomorphism
$\varphi_\alpha : \mathbb{L}(r) \simeq_{\mathbb{L}} (\mathbb{Z}_r \to \mathbb{L})$ when
$\alpha \in U_r$ and $r \ne 0$ in $\mathbb{L}$. -/
noncomputable def dftAlgEquiv1D [NeZero r] {α : L} (hα : IsPrimitiveRoot α r) (hr : (r : L) ≠ 0) :
    CyclicGroupAlg L r ≃ₐ[L] (ZMod r → L) :=
  AlgEquiv.ofBijective
    { toFun := fun f a ↦ evalAtRoot1D f α a
      map_one' := by
        ext a
        change evalAtRoot1D (AddMonoidAlgebra.single 0 1) α a = 1
        simp
      map_mul' := fun f g ↦ by
        ext a
        exact evalAtRoot1D_mul hα.pow_eq_one f g a
      map_zero' := by
        ext a
        exact evalAtRoot1D_zero α a
      map_add' := fun f g ↦ by
        ext a
        exact evalAtRoot1D_add f g α a
      commutes' := fun c ↦ by
        ext a
        change evalAtRoot1D (AddMonoidAlgebra.single 0 c) α a = c
        simp }
    ⟨fun f g hfg ↦ by
      ext i
      have h1 := coeff_invDft1D_dft1D hα hr f i
      have h2 := coeff_invDft1D_dft1D hα hr g i
      have heq : coeffVec1D (dft1D α f) = coeffVec1D (dft1D α g) := by
        ext a
        rw [coeffVec1D_dft1D, coeffVec1D_dft1D]
        exact congr_fun hfg a
      rw [heq] at h1
      simpa using h1.symm.trans h2,
    fun g ↦ ⟨invDft1D α g, funext fun a ↦ evalAtRoot1D_invDft1D hα hr g a⟩⟩

@[simp]
theorem dftAlgEquiv1D_apply [NeZero r] {α : L} (hα : IsPrimitiveRoot α r) (hr : (r : L) ≠ 0)
    (f : CyclicGroupAlg L r) (a : ZMod r) :
    dftAlgEquiv1D hα hr f a = evalAtRoot1D f α a := (rfl)

@[simp]
theorem dftAlgEquiv1D_symm_apply [NeZero r] {α : L} (hα : IsPrimitiveRoot α r) (hr : (r : L) ≠ 0)
    (g : ZMod r → L) :
    (dftAlgEquiv1D hα hr).symm g = invDft1D α g := by
  apply (dftAlgEquiv1D hα hr).injective
  rw [AlgEquiv.apply_symm_apply]
  ext a
  exact (evalAtRoot1D_invDft1D hα hr g a).symm

/-- The bivariate discrete Fourier transform (Mattson–Solomon polynomial, Section 2, line 119):
$\varphi_{\hat\alpha, f}(X, Y) = \sum_{(i, j) \in I} f(\alpha^i, \beta^j) X^i Y^j \in
\mathbb{L}(r_1, r_2)$. -/
noncomputable def dft2D [NeZero r₁] [NeZero r₂] (αp : L × L)
    (f : AbelianGroupAlg F r₁ r₂) : AbelianGroupAlg L r₁ r₂ :=
  ofCoeffMatrix2D (fun p ↦ evalAtRoot2D f αp p)

/-- Defining equation for `dft2D`. -/
theorem dft2D_def [NeZero r₁] [NeZero r₂] (αp : L × L)
    (f : AbelianGroupAlg F r₁ r₂) :
    dft2D αp f = ofCoeffMatrix2D (fun p ↦ evalAtRoot2D f αp p) := (rfl)

@[simp, grind =]
theorem coeff_dft2D [NeZero r₁] [NeZero r₂] (αp : L × L)
    (f : AbelianGroupAlg F r₁ r₂) (p : ZMod r₁ × ZMod r₂) :
    (dft2D αp f).coeff p = evalAtRoot2D f αp p := by
  simp [dft2D_def]

theorem coeffMatrix2D_dft2D [NeZero r₁] [NeZero r₂] (αp : L × L)
    (f : AbelianGroupAlg F r₁ r₂) (p : ZMod r₁ × ZMod r₂) :
    coeffMatrix2D (dft2D αp f) p = evalAtRoot2D f αp p := by
  simp [dft2D_def]

/-- The inverse bivariate discrete Fourier transform
$\varphi_{\hat\alpha}^{-1}(g) \in \mathbb{L}(r_1, r_2)$ of an $I$-matrix
$g : \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2} \to \mathbb{L}$. -/
noncomputable def invDft2D [NeZero r₁] [NeZero r₂] (αp : L × L)
    (g : ZMod r₁ × ZMod r₂ → L) : AbelianGroupAlg L r₁ r₂ :=
  ofCoeffMatrix2D (fun ij ↦
    ((r₁ : L) * (r₂ : L))⁻¹ *
      ∑ p : ZMod r₁ × ZMod r₂,
        g p * zmodPow αp.1 (-(ij.1 * p.1)) * zmodPow αp.2 (-(ij.2 * p.2)))

/-- Defining equation for `invDft2D`. -/
theorem invDft2D_def [NeZero r₁] [NeZero r₂] (αp : L × L)
    (g : ZMod r₁ × ZMod r₂ → L) :
    invDft2D αp g =
      ofCoeffMatrix2D (fun ij ↦
        ((r₁ : L) * (r₂ : L))⁻¹ *
          ∑ p : ZMod r₁ × ZMod r₂,
            g p * zmodPow αp.1 (-(ij.1 * p.1)) * zmodPow αp.2 (-(ij.2 * p.2))) := (rfl)

@[simp, grind =]
theorem coeff_invDft2D [NeZero r₁] [NeZero r₂] (αp : L × L)
    (g : ZMod r₁ × ZMod r₂ → L) (ij : ZMod r₁ × ZMod r₂) :
    (invDft2D αp g).coeff ij =
      ((r₁ : L) * (r₂ : L))⁻¹ *
        ∑ p : ZMod r₁ × ZMod r₂,
          g p * zmodPow αp.1 (-(ij.1 * p.1)) * zmodPow αp.2 (-(ij.2 * p.2)) := by
  simp [invDft2D_def]

private lemma sum_zmodPow_mul_2D [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp) (x y : ZMod r₁ × ZMod r₂) :
    (∑ p : ZMod r₁ × ZMod r₂,
        zmodPow αp.1 ((x.1 - y.1) * p.1) * zmodPow αp.2 ((x.2 - y.2) * p.2)) =
      if x = y then (r₁ : L) * (r₂ : L) else 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_zmodPow_mul hα.fst (x.1 - y.1), sum_zmodPow_mul hα.snd (x.2 - y.2)]
  simp only [sub_eq_zero, Prod.ext_iff]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> simp [h1, h2]

theorem coeff_invDft2D_dft2D [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp) (hr₁ : (r₁ : L) ≠ 0) (hr₂ : (r₂ : L) ≠ 0)
    (f : AbelianGroupAlg F r₁ r₂) (ij : ZMod r₁ × ZMod r₂) :
    (invDft2D αp (coeffMatrix2D (dft2D αp f))).coeff ij = algebraMap F L (f.coeff ij) := by
  rw [coeff_invDft2D]
  simp only [coeffMatrix2D_dft2D, evalAtRoot2D_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ kl : ZMod r₁ × ZMod r₂,
      (∑ p : ZMod r₁ × ZMod r₂,
          algebraMap F L (f.coeff kl) * zmodPow αp.1 (kl.1 * p.1) * zmodPow αp.2 (kl.2 * p.2) *
            zmodPow αp.1 (-(ij.1 * p.1)) * zmodPow αp.2 (-(ij.2 * p.2))) =
        algebraMap F L (f.coeff kl) * if kl = ij then (r₁ : L) * (r₂ : L) else 0 := by
    intro kl
    have hrew : ∀ p : ZMod r₁ × ZMod r₂,
        algebraMap F L (f.coeff kl) * zmodPow αp.1 (kl.1 * p.1) * zmodPow αp.2 (kl.2 * p.2) *
            zmodPow αp.1 (-(ij.1 * p.1)) * zmodPow αp.2 (-(ij.2 * p.2)) =
          algebraMap F L (f.coeff kl) *
            (zmodPow αp.1 ((kl.1 - ij.1) * p.1) * zmodPow αp.2 ((kl.2 - ij.2) * p.2)) := by
      intro p
      have h1 : zmodPow αp.1 (kl.1 * p.1) * zmodPow αp.1 (-(ij.1 * p.1)) =
          zmodPow αp.1 ((kl.1 - ij.1) * p.1) := by
        rw [← zmodPow_add hα.fst.pow_eq_one, sub_mul, sub_eq_add_neg]
      have h2 : zmodPow αp.2 (kl.2 * p.2) * zmodPow αp.2 (-(ij.2 * p.2)) =
          zmodPow αp.2 ((kl.2 - ij.2) * p.2) := by
        rw [← zmodPow_add hα.snd.pow_eq_one, sub_mul, sub_eq_add_neg]
      calc
        algebraMap F L (f.coeff kl) * zmodPow αp.1 (kl.1 * p.1) * zmodPow αp.2 (kl.2 * p.2) *
            zmodPow αp.1 (-(ij.1 * p.1)) * zmodPow αp.2 (-(ij.2 * p.2))
          = algebraMap F L (f.coeff kl) *
              ((zmodPow αp.1 (kl.1 * p.1) * zmodPow αp.1 (-(ij.1 * p.1))) *
                (zmodPow αp.2 (kl.2 * p.2) * zmodPow αp.2 (-(ij.2 * p.2)))) := by ring
        _ = algebraMap F L (f.coeff kl) *
              (zmodPow αp.1 ((kl.1 - ij.1) * p.1) * zmodPow αp.2 ((kl.2 - ij.2) * p.2)) := by
          rw [h1, h2]
    simp_rw [hrew, ← Finset.mul_sum, sum_zmodPow_mul_2D hα kl ij]
  simp_rw [hinner]
  have hr12 : (r₁ : L) * (r₂ : L) ≠ 0 := mul_ne_zero hr₁ hr₂
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [mul_comm _ ((r₁ : L) * (r₂ : L)), inv_mul_cancel_left₀ hr12]

theorem evalAtRoot2D_invDft2D [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp) (hr₁ : (r₁ : L) ≠ 0) (hr₂ : (r₂ : L) ≠ 0)
    (g : ZMod r₁ × ZMod r₂ → L) (p : ZMod r₁ × ZMod r₂) :
    evalAtRoot2D (invDft2D αp g) αp p = g p := by
  rw [evalAtRoot2D_def]
  simp only [coeff_invDft2D, Algebra.algebraMap_self, RingHom.id_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ q : ZMod r₁ × ZMod r₂,
      (∑ ij : ZMod r₁ × ZMod r₂,
          ((r₁ : L) * (r₂ : L))⁻¹ *
            (g q * zmodPow αp.1 (-(ij.1 * q.1)) * zmodPow αp.2 (-(ij.2 * q.2))) *
            zmodPow αp.1 (ij.1 * p.1) * zmodPow αp.2 (ij.2 * p.2)) =
        ((r₁ : L) * (r₂ : L))⁻¹ * g q * if p = q then (r₁ : L) * (r₂ : L) else 0 := by
    intro q
    have hrew : ∀ ij : ZMod r₁ × ZMod r₂,
        ((r₁ : L) * (r₂ : L))⁻¹ *
            (g q * zmodPow αp.1 (-(ij.1 * q.1)) * zmodPow αp.2 (-(ij.2 * q.2))) *
            zmodPow αp.1 (ij.1 * p.1) * zmodPow αp.2 (ij.2 * p.2) =
          (((r₁ : L) * (r₂ : L))⁻¹ * g q) *
            (zmodPow αp.1 ((p.1 - q.1) * ij.1) * zmodPow αp.2 ((p.2 - q.2) * ij.2)) := by
      intro ij
      have h1 : zmodPow αp.1 (-(ij.1 * q.1)) * zmodPow αp.1 (ij.1 * p.1) =
          zmodPow αp.1 ((p.1 - q.1) * ij.1) := by
        rw [← zmodPow_add hα.fst.pow_eq_one]
        congr 1; ring
      have h2 : zmodPow αp.2 (-(ij.2 * q.2)) * zmodPow αp.2 (ij.2 * p.2) =
          zmodPow αp.2 ((p.2 - q.2) * ij.2) := by
        rw [← zmodPow_add hα.snd.pow_eq_one]
        congr 1; ring
      calc
        ((r₁ : L) * (r₂ : L))⁻¹ *
            (g q * zmodPow αp.1 (-(ij.1 * q.1)) * zmodPow αp.2 (-(ij.2 * q.2))) *
            zmodPow αp.1 (ij.1 * p.1) * zmodPow αp.2 (ij.2 * p.2)
          = (((r₁ : L) * (r₂ : L))⁻¹ * g q) *
              ((zmodPow αp.1 (-(ij.1 * q.1)) * zmodPow αp.1 (ij.1 * p.1)) *
                (zmodPow αp.2 (-(ij.2 * q.2)) * zmodPow αp.2 (ij.2 * p.2))) := by ring
        _ = (((r₁ : L) * (r₂ : L))⁻¹ * g q) *
              (zmodPow αp.1 ((p.1 - q.1) * ij.1) * zmodPow αp.2 ((p.2 - q.2) * ij.2)) := by
          rw [h1, h2]
    simp_rw [hrew, ← Finset.mul_sum, sum_zmodPow_mul_2D hα p q]
  simp_rw [hinner]
  have hr12 : (r₁ : L) * (r₂ : L) ≠ 0 := mul_ne_zero hr₁ hr₂
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [mul_comm (((r₁ : L) * (r₂ : L))⁻¹) (g p), mul_assoc, inv_mul_cancel₀ hr12, mul_one]

/-- The 2D discrete Fourier transform as an $\mathbb{L}$-algebra isomorphism
$\varphi_{\hat\alpha} : \mathbb{L}(r_1, r_2) \simeq_{\mathbb{L}} (\mathbb{L}^{|I|}, \star)$
when $\hat\alpha \in U$ and $r_1, r_2 \ne 0$ in $\mathbb{L}$ (Section 2, line 121). -/
noncomputable def dftAlgEquiv2D [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp) (hr₁ : (r₁ : L) ≠ 0) (hr₂ : (r₂ : L) ≠ 0) :
    AbelianGroupAlg L r₁ r₂ ≃ₐ[L] (ZMod r₁ × ZMod r₂ → L) :=
  AlgEquiv.ofBijective
    { toFun := fun f p ↦ evalAtRoot2D f αp p
      map_one' := by
        ext p
        change evalAtRoot2D (AddMonoidAlgebra.single (0, 0) 1) αp p = 1
        simp
      map_mul' := fun f g ↦ by
        ext p
        exact evalAtRoot2D_mul hα.fst.pow_eq_one hα.snd.pow_eq_one f g p
      map_zero' := by
        ext p
        exact evalAtRoot2D_zero αp p
      map_add' := fun f g ↦ by
        ext p
        exact evalAtRoot2D_add f g αp p
      commutes' := fun c ↦ by
        ext p
        change evalAtRoot2D (AddMonoidAlgebra.single (0, 0) c) αp p = c
        simp }
    ⟨fun f g hfg ↦ by
      ext ij
      have h1 := coeff_invDft2D_dft2D hα hr₁ hr₂ f ij
      have h2 := coeff_invDft2D_dft2D hα hr₁ hr₂ g ij
      have heq : coeffMatrix2D (dft2D αp f) = coeffMatrix2D (dft2D αp g) := by
        ext p
        rw [coeffMatrix2D_dft2D, coeffMatrix2D_dft2D]
        exact congr_fun hfg p
      rw [heq] at h1
      simpa using h1.symm.trans h2,
    fun g ↦ ⟨invDft2D αp g, funext fun p ↦ evalAtRoot2D_invDft2D hα hr₁ hr₂ g p⟩⟩

@[simp]
theorem dftAlgEquiv2D_apply [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp) (hr₁ : (r₁ : L) ≠ 0) (hr₂ : (r₂ : L) ≠ 0)
    (f : AbelianGroupAlg L r₁ r₂) (p : ZMod r₁ × ZMod r₂) :
    dftAlgEquiv2D hα hr₁ hr₂ f p = evalAtRoot2D f αp p := (rfl)

@[simp]
theorem dftAlgEquiv2D_symm_apply [NeZero r₁] [NeZero r₂] {αp : L × L}
    (hα : IsBivariatePrimitiveRoot r₁ r₂ αp) (hr₁ : (r₁ : L) ≠ 0) (hr₂ : (r₂ : L) ≠ 0)
    (g : ZMod r₁ × ZMod r₂ → L) :
    (dftAlgEquiv2D hα hr₁ hr₂).symm g = invDft2D αp g := by
  apply (dftAlgEquiv2D hα hr₁ hr₂).injective
  rw [AlgEquiv.apply_symm_apply]
  ext p
  exact (evalAtRoot2D_invDft2D hα hr₁ hr₂ g p).symm

end DiscreteFourierTransform

/-! ### Hypercolumns, matrices afforded by defining sets, support, and partial ordering -/

section AffordedMatricesAndOrdering

variable {R : Type*} {r r₁ r₂ : ℕ}

/-- The $i$-th row $H_M(1, i)$ of an $I$-matrix $M : \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2} \to R$
(Section 2, line 123). -/
def matrixRow (M : ZMod r₁ × ZMod r₂ → R) (i : ZMod r₁) : ZMod r₂ → R :=
  fun j ↦ M (i, j)

/-- Defining equation for `matrixRow`. -/
theorem matrixRow_def (M : ZMod r₁ × ZMod r₂ → R) (i : ZMod r₁) :
    matrixRow M i = fun j ↦ M (i, j) := (rfl)

@[simp, grind =]
theorem matrixRow_apply (M : ZMod r₁ × ZMod r₂ → R) (i : ZMod r₁) (j : ZMod r₂) :
    matrixRow M i j = M (i, j) := (rfl)

/-- The $j$-th column $H_M(2, j)$ of an $I$-matrix
$M : \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2} \to R$ (Section 2, line 123). -/
def matrixCol (M : ZMod r₁ × ZMod r₂ → R) (j : ZMod r₂) : ZMod r₁ → R :=
  fun i ↦ M (i, j)

/-- Defining equation for `matrixCol`. -/
theorem matrixCol_def (M : ZMod r₁ × ZMod r₂ → R) (j : ZMod r₂) :
    matrixCol M j = fun i ↦ M (i, j) := (rfl)

@[simp, grind =]
theorem matrixCol_apply (M : ZMod r₁ × ZMod r₂ → R) (j : ZMod r₂) (i : ZMod r₁) :
    matrixCol M j i = M (i, j) := (rfl)

/-- The vector $M(D) = (a_i)_{i \in \mathbb{Z}_r}$ afforded by a subset $D \subseteq \mathbb{Z}_r$,
where $a_i = 1$ if $i \notin D$ and $a_i = 0$ if $i \in D$. -/
noncomputable def affordedVector1D (R : Type*) [Zero R] [One R]
    (D : Finset (ZMod r)) : ZMod r → R := by
  classical
  exact fun i ↦ if i ∈ D then 0 else 1

/-- Defining equation for `affordedVector1D`. -/
theorem affordedVector1D_def (R : Type*) [Zero R] [One R] (D : Finset (ZMod r)) :
    affordedVector1D R D = by classical exact fun i ↦ if i ∈ D then 0 else 1 := (rfl)

@[simp, grind =]
theorem affordedVector1D_apply [Zero R] [One R] (D : Finset (ZMod r)) (i : ZMod r) :
    affordedVector1D R D i = by classical exact if i ∈ D then 0 else 1 := (rfl)

/-- The matrix $M(D) = (a_{ij})_{(i, j) \in I}$ afforded by a subset $D \subseteq I$, where
$a_{ij} = 1$ if $(i, j) \notin D$ and $a_{ij} = 0$ otherwise (Section 2, line 125). -/
noncomputable def affordedMatrix2D (R : Type*) [Zero R] [One R]
    (D : Finset (ZMod r₁ × ZMod r₂)) : ZMod r₁ × ZMod r₂ → R := by
  classical
  exact fun p ↦ if p ∈ D then 0 else 1

/-- Defining equation for `affordedMatrix2D`. -/
theorem affordedMatrix2D_def (R : Type*) [Zero R] [One R]
    (D : Finset (ZMod r₁ × ZMod r₂)) :
    affordedMatrix2D R D = by classical exact fun p ↦ if p ∈ D then 0 else 1 := (rfl)

@[simp, grind =]
theorem affordedMatrix2D_apply [Zero R] [One R]
    (D : Finset (ZMod r₁ × ZMod r₂)) (p : ZMod r₁ × ZMod r₂) :
    affordedMatrix2D R D p = by classical exact if p ∈ D then 0 else 1 := (rfl)

/-- The support $\mathrm{supp}(v) = \{i \in \mathbb{Z}_r \mid v_i \ne 0\}$ of a vector
$v : \mathbb{Z}_r \to R$. -/
noncomputable def vecSupport1D [Zero R] [NeZero r] (v : ZMod r → R) : Finset (ZMod r) := by
  classical
  exact Finset.univ.filter (fun i : ZMod r ↦ v i ≠ 0)

/-- Defining equation for `vecSupport1D`. -/
theorem vecSupport1D_def [Zero R] [NeZero r] (v : ZMod r → R) :
    vecSupport1D v = by classical exact Finset.univ.filter (fun i : ZMod r ↦ v i ≠ 0) := (rfl)

@[simp, grind =]
theorem mem_vecSupport1D_iff [Zero R] [NeZero r] {v : ZMod r → R} {i : ZMod r} :
    i ∈ vecSupport1D v ↔ v i ≠ 0 := by
  classical simp [vecSupport1D_def]

/-- The zero set $\mathcal{D}(v) = \mathbb{Z}_r \setminus \mathrm{supp}(v) =
\{i \in \mathbb{Z}_r \mid v_i = 0\}$ of a vector $v : \mathbb{Z}_r \to R$. -/
noncomputable def vecZeroSet1D [Zero R] [NeZero r] (v : ZMod r → R) : Finset (ZMod r) := by
  classical
  exact Finset.univ.filter (fun i : ZMod r ↦ v i = 0)

/-- Defining equation for `vecZeroSet1D`. -/
theorem vecZeroSet1D_def [Zero R] [NeZero r] (v : ZMod r → R) :
    vecZeroSet1D v = by classical exact Finset.univ.filter (fun i : ZMod r ↦ v i = 0) := (rfl)

@[simp, grind =]
theorem mem_vecZeroSet1D_iff [Zero R] [NeZero r] {v : ZMod r → R} {i : ZMod r} :
    i ∈ vecZeroSet1D v ↔ v i = 0 := by
  classical simp [vecZeroSet1D_def]

@[simp]
theorem vecZeroSet1D_affordedVector1D [Zero R] [One R] [NeZero (1 : R)] [NeZero r]
    (D : Finset (ZMod r)) :
    vecZeroSet1D (affordedVector1D R D) = D := by
  ext i
  simp [one_ne_zero]

@[simp]
theorem vecSupport1D_affordedVector1D [Zero R] [One R] [NeZero (1 : R)] [NeZero r]
    (D : Finset (ZMod r)) :
    vecSupport1D (affordedVector1D R D) = Dᶜ := by
  ext i
  simp [one_ne_zero]

/-- The support $\mathrm{supp}(M) = \{(i, j) \in I \mid a_{ij} \ne 0\}$ of an $I$-matrix $M$
(Section 2, line 125). -/
noncomputable def matrixSupport2D [Zero R] [NeZero r₁] [NeZero r₂]
    (M : ZMod r₁ × ZMod r₂ → R) : Finset (ZMod r₁ × ZMod r₂) := by
  classical
  exact Finset.univ.filter (fun p : ZMod r₁ × ZMod r₂ ↦ M p ≠ 0)

/-- Defining equation for `matrixSupport2D`. -/
theorem matrixSupport2D_def [Zero R] [NeZero r₁] [NeZero r₂]
    (M : ZMod r₁ × ZMod r₂ → R) :
    matrixSupport2D M =
      by classical exact Finset.univ.filter (fun p : ZMod r₁ × ZMod r₂ ↦ M p ≠ 0) := (rfl)

@[simp, grind =]
theorem mem_matrixSupport2D_iff [Zero R] [NeZero r₁] [NeZero r₂]
    {M : ZMod r₁ × ZMod r₂ → R} {p : ZMod r₁ × ZMod r₂} :
    p ∈ matrixSupport2D M ↔ M p ≠ 0 := by
  classical simp [matrixSupport2D_def]

/-- The complement $\mathcal{D}(M) = I \setminus \mathrm{supp}(M) =
\{(i, j) \in I \mid a_{ij} = 0\}$ of the support of an $I$-matrix $M$ (Section 2, line 125). -/
noncomputable def matrixZeroSet2D [Zero R] [NeZero r₁] [NeZero r₂]
    (M : ZMod r₁ × ZMod r₂ → R) : Finset (ZMod r₁ × ZMod r₂) := by
  classical
  exact Finset.univ.filter (fun p : ZMod r₁ × ZMod r₂ ↦ M p = 0)

/-- Defining equation for `matrixZeroSet2D`. -/
theorem matrixZeroSet2D_def [Zero R] [NeZero r₁] [NeZero r₂]
    (M : ZMod r₁ × ZMod r₂ → R) :
    matrixZeroSet2D M =
      by classical exact Finset.univ.filter (fun p : ZMod r₁ × ZMod r₂ ↦ M p = 0) := (rfl)

@[simp, grind =]
theorem mem_matrixZeroSet2D_iff [Zero R] [NeZero r₁] [NeZero r₂]
    {M : ZMod r₁ × ZMod r₂ → R} {p : ZMod r₁ × ZMod r₂} :
    p ∈ matrixZeroSet2D M ↔ M p = 0 := by
  classical simp [matrixZeroSet2D_def]

/-- For any subset $D \subseteq I$, the matrix $M(D)$ afforded by $D$ satisfies
$\mathcal{D}(M(D)) = D$ (Section 2, line 125). -/
@[simp]
theorem matrixZeroSet2D_affordedMatrix2D [Zero R] [One R] [NeZero (1 : R)]
    [NeZero r₁] [NeZero r₂] (D : Finset (ZMod r₁ × ZMod r₂)) :
    matrixZeroSet2D (affordedMatrix2D R D) = D := by
  ext p
  simp [one_ne_zero]

@[simp]
theorem matrixSupport2D_affordedMatrix2D [Zero R] [One R] [NeZero (1 : R)]
    [NeZero r₁] [NeZero r₂] (D : Finset (ZMod r₁ × ZMod r₂)) :
    matrixSupport2D (affordedMatrix2D R D) = Dᶜ := by
  ext p
  simp [one_ne_zero]

theorem card_matrixSupport2D_affordedMatrix2D [Zero R] [One R] [NeZero (1 : R)]
    [NeZero r₁] [NeZero r₂] (D : Finset (ZMod r₁ × ZMod r₂)) :
    (matrixSupport2D (affordedMatrix2D R D)).card = r₁ * r₂ - D.card := by
  rw [matrixSupport2D_affordedMatrix2D, Finset.card_compl, Fintype.card_prod, ZMod.card, ZMod.card]

theorem card_vecSupport1D_affordedVector1D [Zero R] [One R] [NeZero (1 : R)]
    [NeZero r] (D : Finset (ZMod r)) :
    (vecSupport1D (affordedVector1D R D)).card = r - D.card := by
  rw [vecSupport1D_affordedVector1D, Finset.card_compl, ZMod.card]

/-- Partial ordering on $1$-dimensional $q$-orbit vectors:
$M(D) \le M(D') \iff \mathrm{supp}(M(D)) \subseteq \mathrm{supp}(M(D'))$. -/
def qOrbitVecLe [Zero R] [NeZero r] (v₁ v₂ : ZMod r → R) : Prop :=
  vecSupport1D v₁ ⊆ vecSupport1D v₂

/-- Defining equation for `qOrbitVecLe`. -/
theorem qOrbitVecLe_def [Zero R] [NeZero r] (v₁ v₂ : ZMod r → R) :
    qOrbitVecLe v₁ v₂ ↔ vecSupport1D v₁ ⊆ vecSupport1D v₂ := Iff.rfl

@[simp]
theorem qOrbitVecLe_affordedVector1D_iff [Zero R] [One R] [NeZero (1 : R)] [NeZero r]
    (D D' : Finset (ZMod r)) :
    qOrbitVecLe (affordedVector1D R D) (affordedVector1D R D') ↔ D' ⊆ D := by
  rw [qOrbitVecLe_def, vecSupport1D_affordedVector1D, vecSupport1D_affordedVector1D,
    Finset.compl_subset_compl]

/-- Partial ordering on $q$-orbit matrices (Section 2, Equation (2.1),
lines 128–131):
$M(D) \le M(D') \iff \mathrm{supp}(M(D)) \subseteq \mathrm{supp}(M(D'))$. -/
def qOrbitMatrixLe [Zero R] [NeZero r₁] [NeZero r₂]
    (M₁ M₂ : ZMod r₁ × ZMod r₂ → R) : Prop :=
  matrixSupport2D M₁ ⊆ matrixSupport2D M₂

/-- Defining equation for `qOrbitMatrixLe`. -/
theorem qOrbitMatrixLe_def [Zero R] [NeZero r₁] [NeZero r₂]
    (M₁ M₂ : ZMod r₁ × ZMod r₂ → R) :
    qOrbitMatrixLe M₁ M₂ ↔ matrixSupport2D M₁ ⊆ matrixSupport2D M₂ := Iff.rfl

/-- Equation (2.1) (`\label{matrixordering}`, lines 128–131):
$M(D) \le M(D') \iff D' \subseteq D$. -/
@[simp]
theorem qOrbitMatrixLe_affordedMatrix2D_iff [Zero R] [One R] [NeZero (1 : R)]
    [NeZero r₁] [NeZero r₂] (D D' : Finset (ZMod r₁ × ZMod r₂)) :
    qOrbitMatrixLe (affordedMatrix2D R D) (affordedMatrix2D R D') ↔ D' ⊆ D := by
  rw [qOrbitMatrixLe_def, matrixSupport2D_affordedMatrix2D, matrixSupport2D_affordedMatrix2D,
    Finset.compl_subset_compl]

end AffordedMatricesAndOrdering

end Papers.arxiv_2402_04295
