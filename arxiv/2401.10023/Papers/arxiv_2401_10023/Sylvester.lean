module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arturo Niño, María Camila Ramírez, and Armando Reyes, "A first approach to the Burchnall-Chaundy
theory for quadratic algebras having PBW bases", arXiv:2401.10023 (v1),
https://arxiv.org/abs/2401.10023. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2401.10023/README.md. -/
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2401_10023.PBWBases

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Papers.arxiv_2401_10023.Products

/-!
# Sylvester Matrices, Resultants, and Common Right Factors in $Q(a, b, c)$

This module formalizes Section 3 of `arXiv:2401.10023v1`: the Sylvester linear map
$\phi : H_{n - 1} \times H_{m - 1} \to H_{m + n - 1}$, its ordered domain and codomain PBW bases,
the $(m + n) \times (m + n)$ Sylvester matrix $\mathrm{Syl}_{Q(a, b, c)}(f, g)$ and resultant
$\mathrm{Res}_{Q(a, b, c)}(f, g)$, explicit Sylvester matrix formulas for the families $Q(a, 0, 0)$,
$Q(0, b, 0)$, and $Q(a, -1, c)$, homogeneous common right factors, and the vanishing of equal-degree
Sylvester resultants in $Q(a, 0, 0)$ for degree $n \ge 2$.

## Main declarations

- `QuadraticSkewAlgebra.sylvesterHom`, `QuadraticSkewAlgebra.sylvesterDomBasis`,
  `QuadraticSkewAlgebra.sylvesterCodBasis`: the left $R$-linear map $(u, v) \mapsto u f + v g$ and
  the ordered PBW bases of $H_{n - 1} \times H_{m - 1}$ and $H_{m + n - 1}$.
- `QuadraticSkewAlgebra.sylvesterMatrix`, `QuadraticSkewAlgebra.sylvesterResultant`,
  `QuadraticSkewAlgebra.sylvesterMatrix_eq_toMatrix`,
  `QuadraticSkewAlgebra.sylvesterResultant_eq_zero_iff_nontrivial_ker`: the Sylvester matrix and
  resultant, their identification with `LinearMap.toMatrix`, and the kernel criterion over an
  integral domain.
- `QuadraticSkewAlgebra.sylvesterMatrix_a_zero_zero`,
  `QuadraticSkewAlgebra.sylvesterMatrix_zero_b_zero`,
  `QuadraticSkewAlgebra.aNegOneCColEntry`, `QuadraticSkewAlgebra.sylvesterMatrix_a_negOne_c`,
  `QuadraticSkewAlgebra.sylvesterMatrix_x_sq_add_y_sq_x_mul_y`,
  `QuadraticSkewAlgebra.sylvesterResultant_x_sq_add_y_sq_x_mul_y`: explicit entry formulas for the
  Sylvester matrices in $Q(a, 0, 0)$, $Q(0, b, 0)$, and $Q(a, -1, c)$.
- `QuadraticSkewAlgebra.HasHomogCommonRightFactor`: existence of a nonzero homogeneous common right
  factor of total degree at least $1$.
- `QuadraticSkewAlgebra.sub_mul_add_zero_b_zero`, `QuadraticSkewAlgebra.add_sq_zero_b_zero`,
  `QuadraticSkewAlgebra.hasHomogCommonRightFactor_sub_mul_add_add_sq_zero_b_zero`,
  `QuadraticSkewAlgebra.mul_sub_mul_add_add_mul_add_sq_zero_b_zero`,
  `QuadraticSkewAlgebra.sylvesterMatrix_sub_mul_add_add_sq_zero_b_zero`,
  `QuadraticSkewAlgebra.sylvesterResultant_sub_mul_add_add_sq_zero_b_zero`: Example 3.4(i) in the
  quantum plane $Q(0, b, 0)$.
- `QuadraticSkewAlgebra.sylvesterResultant_diag_quad_a_zero_zero`,
  `QuadraticSkewAlgebra.not_hasHomogCommonRightFactor_diag_quad_a_zero_zero`: Example 3.4(ii) in
  $Q(a, 0, 0)$, exhibiting resultant zero without a homogeneous common right factor.
- `QuadraticSkewAlgebra.add_sq_a_negOne_c`, `QuadraticSkewAlgebra.sub_mul_add_a_negOne_c`,
  `QuadraticSkewAlgebra.sylvesterResultant_add_sq_sub_mul_add_a_negOne_c`,
  `QuadraticSkewAlgebra.sylvesterMatrix_x_sq_x_mul_y_a_negOne_c`,
  `QuadraticSkewAlgebra.sylvesterResultant_x_sq_x_mul_y_a_negOne_c`,
  `QuadraticSkewAlgebra.hasHomogCommonRightFactor_x_sq_x_mul_y_a_negOne_c`: Example 3.4(iii) in
  $Q(a, -1, c)$ when $1 - a c$ is invertible.
- `QuadraticSkewAlgebra.sylvesterResultant_eq_zero_a_zero_zero`: equal-degree Sylvester resultants
  vanish in $Q(a, 0, 0)$ for all $n \ge 2$ (Theorem 3.5).

## Source correspondence

- Section 3.1 (Definition 3.1, Eqs. (3.1)–(3.8), Example 3.2): `sylvesterHom`,
  `sylvesterDomBasis`, `sylvesterCodBasis`, `sylvesterMatrix`, `sylvesterResultant`,
  `sylvesterMatrix_eq_toMatrix`, `sylvesterResultant_eq_zero_iff_nontrivial_ker`,
  `sylvesterMatrix_a_negOne_c`, `sylvesterMatrix_x_sq_add_y_sq_x_mul_y`,
  `sylvesterMatrix_a_zero_zero`, `sylvesterMatrix_zero_b_zero`.
- Section 3.2: `HasHomogCommonRightFactor`, Example 3.4(i)–(iii) declarations, and
  `sylvesterResultant_eq_zero_a_zero_zero` (Theorem 3.5).

## Formalization notes

Several statement and computation discrepancies in Section 3 of `arXiv:2401.10023v1` are repaired
here (with formal counterexamples to the misstated forms in `Papers/arxiv-2401.10023/Errata.lean`):
- Theorem 3.5 (Section 3.2) requires $2 \le n$ (at $n = 1$, $f = x$ and $g = y$ satisfy
  $\mathrm{Res}_{Q(a, 0, 0)}(x, y) = 1 \ne 0$); in its proof, subtracting $a$ times columns $1$ and
  $n + 1$ from columns $2$ and $n + 2$ also introduces $-a e_n$ and $-a l_n$ in row $n + 1$, and
  dividing by $l_n$ is unnecessary. Here `sylvesterResultant_eq_zero_a_zero_zero` proves the sharp
  $2 \le n$ result over every commutative ring by adding
  $\sum_{k = 1}^{n - 1} a^k \mathrm{row}_{n + k}$ to $\mathrm{row}_n$ so that rows $0$, $1$, and
  $n$ lie in a rank-$2$ span.
- In Example 3.4(i) (Section 3.2, $Q(0, b, 0)$), the columns for $y f$ and $y g$ in the displayed
  matrix record $(0, b, (1 - b) b, -b)^\top$ and $(0, b, (1 + b) b, b)^\top$ rather than the true
  PBW coordinate vectors $(0, b^2, (1 - b) b, -1)^\top$ and $(0, b^2, (1 + b) b, 1)^\top$; for the
  true polynomials $f = (x - y)(x + y)$ and $g = (x + y)^2$, $(b x + y) f + (-b x + y) g = 0$ and
  $\mathrm{Res}_{Q(0, b, 0)}(f, g) = 0$.
- In Example 3.4(iii) (Section 3.2, $Q(a, -1, c)$), $(x - y)(x + y)$ expands to
  $(1 - a) x^2 + 2 x y - (1 + c) y^2$ rather than $(1 - a) x^2 + 2 x y + (1 - c) y^2$, and the true
  resultant $\mathrm{Res}_{Q(a, -1, c)}((x + y)^2, (x - y)(x + y))$ is $0$; moreover, when $1 - a c$
  is a unit, $x^2$ and $x y$ share the common right factor $x - c y$ via
  $x^2 = (1 - a c)^{-1}(x - c y)(x - c y)$ and $x y = (1 - a c)^{-1}(a x - y)(x - c y)$.
- In Example 3.2 (Section 3.1.1, $f = x^2 + y^2$, $g = x y$ in $Q(a, -1, c)$), the product
  $x g = x^2 y$ places a $1$ in entry $(2, 3)$ (matching $d g = (d_1 + d_2 a) x^2 y - \dots$ in the
  preceding line, whereas the displayed matrix writes $0$), giving
  $\mathrm{Res}_{Q(a, -1, c)}(x^2 + y^2, x y) = -1$.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2401_10023

namespace QuadraticSkewAlgebra

/-! ### Homogeneous PBW expansion helpers -/

section HomogeneousHelpers

variable {R : Type*} [CommRing R] {a b c : R}

/-- Every element `f` of the $m$-th homogeneous component $H_m$ expands uniquely as
$\sum_{i = 0}^m \gamma_{m - i, i}(f) x^{m - i} y^i$. -/
theorem eq_sum_range_gamma_of_mem_totalDegSubmodule (hpbw : HasPBWBasis R a b c)
    {m : ℕ} {f : QuadraticSkewAlgebra R a b c} (hf : f ∈ totalDegSubmodule R a b c m) :
    f = ∑ i ∈ Finset.range (m + 1),
      gamma hpbw (m - i) i f • (x R a b c ^ (m - i) * y R a b c ^ i) := by
  have hlin := congrArg Subtype.val ((homogeneousBasis hpbw m).sum_repr ⟨f, hf⟩)
  rw [Submodule.coe_sum] at hlin
  simp only [SetLike.val_smul, homogeneousBasis_apply, homogeneousBasis_repr_apply] at hlin
  rw [← Fin.sum_univ_eq_sum_range
    (fun i ↦ gamma hpbw (m - i) i f • (x R a b c ^ (m - i) * y R a b c ^ i)) (m + 1)]
  exact hlin.symm

/-- A linear combination $\sum_{i = 0}^m e_i x^{m - i} y^i$ belongs to the $m$-th homogeneous
component $H_m$. -/
theorem sum_range_mem_totalDegSubmodule (a b c : R) (m : ℕ) (e : ℕ → R) :
    (∑ i ∈ Finset.range (m + 1), e i • (x R a b c ^ (m - i) * y R a b c ^ i)) ∈
      totalDegSubmodule R a b c m := by
  refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
  have hexp : m - i + i = m := Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  simpa only [hexp] using x_pow_mul_y_pow_mem_totalDegSubmodule a b c (m - i) i

private theorem gamma_gen_x (hpbw : HasPBWBasis R a b c) (i j : ℕ) :
    gamma hpbw i j (x R a b c) = if i = 1 ∧ j = 0 then 1 else 0 := by
  simpa using gamma_pbwMonomial hpbw i j 1 0

private theorem gamma_gen_y (hpbw : HasPBWBasis R a b c) (i j : ℕ) :
    gamma hpbw i j (y R a b c) = if i = 0 ∧ j = 1 then 1 else 0 := by
  simpa using gamma_pbwMonomial hpbw i j 0 1

private theorem gamma_gen_x_sq (hpbw : HasPBWBasis R a b c) (i j : ℕ) :
    gamma hpbw i j (x R a b c ^ 2) = if i = 2 ∧ j = 0 then 1 else 0 := by
  simpa using gamma_pbwMonomial hpbw i j 2 0

private theorem gamma_gen_y_sq (hpbw : HasPBWBasis R a b c) (i j : ℕ) :
    gamma hpbw i j (y R a b c ^ 2) = if i = 0 ∧ j = 2 then 1 else 0 := by
  simpa using gamma_pbwMonomial hpbw i j 0 2

private theorem gamma_quad_comb (hpbw : HasPBWBasis R a b c) (p₀ p₁ p₂ : R) :
    gamma hpbw 2 0
        (p₀ • x R a b c ^ 2 + p₁ • (x R a b c * y R a b c) + p₂ • y R a b c ^ 2) = p₀ ∧
      gamma hpbw 1 1
        (p₀ • x R a b c ^ 2 + p₁ • (x R a b c * y R a b c) + p₂ • y R a b c ^ 2) = p₁ ∧
      gamma hpbw 0 2
        (p₀ • x R a b c ^ 2 + p₁ • (x R a b c * y R a b c) + p₂ • y R a b c ^ 2) = p₂ := by
  have hxy : ∀ i j, gamma hpbw i j (x R a b c * y R a b c) = if i = 1 ∧ j = 1 then 1 else 0 :=
    fun i j ↦ by simpa using gamma_pbwMonomial hpbw i j 1 1
  simp [map_add, map_smul, gamma_gen_x_sq, gamma_gen_y_sq, hxy]

private theorem homogProj_mul_eq (hpbw : HasPBWBasis R a b c) {m d : ℕ}
    {f h u : QuadraticSkewAlgebra R a b c}
    (hf : f ∈ totalDegSubmodule R a b c m) (hh : h ∈ totalDegSubmodule R a b c d)
    (hfu : f = u * h) :
    if d ≤ m then
      f = (∑ k ∈ Finset.range (m - d + 1),
        gamma hpbw (m - d - k) k u • (x R a b c ^ (m - d - k) * y R a b c ^ k)) * h
    else f = 0 := by
  have hvanish : ∀ p q i j : ℕ, i + j = m → p + q + d ≠ m →
      gamma hpbw i j ((x R a b c ^ p * y R a b c ^ q) * h) = 0 := by
    intro p q i j hij hpq
    by_contra hne
    have hmem := totalDegSubmodule_mul_mem a b c
      (x_pow_mul_y_pow_mem_totalDegSubmodule a b c p q) hh
    have heq := (mem_totalDegSubmodule_iff hpbw (p + q + d) _).mp hmem i j hne
    omega
  split_ifs with hdm
  · let uProj := ∑ k ∈ Finset.range (m - d + 1),
      gamma hpbw (m - d - k) k u • (x R a b c ^ (m - d - k) * y R a b c ^ k)
    have hrhs_mem : uProj * h ∈ totalDegSubmodule R a b c m := by
      have hdeg : m - d + d = m := Nat.sub_add_cancel hdm
      simpa only [hdeg] using
        totalDegSubmodule_mul_mem a b c (sum_range_mem_totalDegSubmodule a b c (m - d) _) hh
    rw [eq_iff_gamma_eq hpbw]
    intro i j
    by_cases hij : i + j = m
    · rw [← sub_eq_zero, ← map_sub, hfu, ← sub_mul]
      let w := u - uProj
      change gamma hpbw i j (w * h) = 0
      conv_lhs => rw [← repr_sum_eq hpbw w]
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun mn _ ↦ ?_
      rw [pbwBasis_apply, smul_mul_assoc, map_smul, smul_eq_mul, ← gamma_apply]
      by_cases hdeg : mn.1 + mn.2 = m - d
      · have hw0 : gamma hpbw mn.1 mn.2 w = 0 := by
          change gamma hpbw mn.1 mn.2 (u - uProj) = 0
          rw [map_sub, map_sum, Finset.sum_eq_single mn.2]
          · have hm1 : m - d - mn.2 = mn.1 := by omega
            simp [hm1]
          · intro k _ hk
            rw [map_smul, gamma_pbwMonomial]
            have hne : ¬ (mn.1 = m - d - k ∧ mn.2 = k) := fun h ↦ hk h.2.symm
            simp [hne]
          · intro hnot
            exact absurd (Finset.mem_range.mpr (by omega)) hnot
        rw [hw0, zero_mul]
      · rw [hvanish mn.1 mn.2 i j hij (by omega), mul_zero]
    · have hf0 : gamma hpbw i j f = 0 := by
        by_contra hne
        exact hij ((mem_totalDegSubmodule_iff hpbw m f).mp hf i j hne)
      have hr0 : gamma hpbw i j (uProj * h) = 0 := by
        by_contra hne
        exact hij ((mem_totalDegSubmodule_iff hpbw m _).mp hrhs_mem i j hne)
      rw [hf0, hr0]
  · rw [eq_iff_gamma_eq hpbw]
    intro i j
    rw [map_zero]
    by_cases hij : i + j = m
    · rw [hfu]
      conv_lhs => rw [← repr_sum_eq hpbw u]
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun mn _ ↦ ?_
      rw [pbwBasis_apply, smul_mul_assoc, map_smul, smul_eq_mul,
        hvanish mn.1 mn.2 i j hij (by omega), mul_zero]
    · by_contra hne
      exact hij ((mem_totalDegSubmodule_iff hpbw m f).mp hf i j hne)

end HomogeneousHelpers

/-! ### Sylvester linear map and ordered PBW bases -/

section SylvesterMap

/-- The Sylvester left `R`-module homomorphism
$\phi : H_{n - 1} \times H_{m - 1} \to H_{m + n - 1}$ sending $(u, v) \mapsto u f + v g$ for
homogeneous elements $f \in H_m$ and $g \in H_n$ with $m, n \ge 1$. -/
@[expose]
def sylvesterHom (R : Type*) [CommRing R] (a b c : R) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : totalDegSubmodule R a b c m) (g : totalDegSubmodule R a b c n) :
    (totalDegSubmodule R a b c (n - 1) × totalDegSubmodule R a b c (m - 1)) →ₗ[R]
      totalDegSubmodule R a b c (m + n - 1) where
  toFun uv :=
    ⟨(uv.1 : QuadraticSkewAlgebra R a b c) * (f : QuadraticSkewAlgebra R a b c) +
        (uv.2 : QuadraticSkewAlgebra R a b c) * (g : QuadraticSkewAlgebra R a b c), by
      have h1 : (uv.1 : QuadraticSkewAlgebra R a b c) * (f : QuadraticSkewAlgebra R a b c) ∈
          totalDegSubmodule R a b c (m + n - 1) := by
        have hdeg : n - 1 + m = m + n - 1 := by omega
        simpa only [hdeg] using totalDegSubmodule_mul_mem a b c uv.1.2 f.2
      have h2 : (uv.2 : QuadraticSkewAlgebra R a b c) * (g : QuadraticSkewAlgebra R a b c) ∈
          totalDegSubmodule R a b c (m + n - 1) := by
        have hdeg : m - 1 + n = m + n - 1 := by omega
        simpa only [hdeg] using totalDegSubmodule_mul_mem a b c uv.2.2 g.2
      exact Submodule.add_mem _ h1 h2⟩
  map_add' uv₁ uv₂ := by
    ext
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_mul]
    abel
  map_smul' r uv := by
    ext
    simp [smul_add]

@[simp, grind =]
theorem sylvesterHom_apply {R : Type*} [CommRing R] {a b c : R} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : totalDegSubmodule R a b c m) (g : totalDegSubmodule R a b c n)
    (uv : totalDegSubmodule R a b c (n - 1) × totalDegSubmodule R a b c (m - 1)) :
    (sylvesterHom R a b c hm hn f g uv : QuadraticSkewAlgebra R a b c) =
      (uv.1 : QuadraticSkewAlgebra R a b c) * (f : QuadraticSkewAlgebra R a b c) +
        (uv.2 : QuadraticSkewAlgebra R a b c) * (g : QuadraticSkewAlgebra R a b c) :=
  rfl

/-- The ordered PBW basis
$\mathcal{B} = ((x^{n - 1}, 0), \dots, (y^{n - 1}, 0), (0, x^{m - 1}), \dots, (0, y^{m - 1}))$
of $H_{n - 1} \times H_{m - 1}$ indexed by `Fin (m + n)`. -/
def sylvesterDomBasis {R : Type*} [CommRing R] {a b c : R} (hpbw : HasPBWBasis R a b c)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Module.Basis (Fin (m + n)) R
      (totalDegSubmodule R a b c (n - 1) × totalDegSubmodule R a b c (m - 1)) :=
  ((homogeneousBasis hpbw (n - 1)).prod (homogeneousBasis hpbw (m - 1))).reindex
    (((finCongr (Nat.sub_add_cancel hn)).sumCongr (finCongr (Nat.sub_add_cancel hm))).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_comm n m))))

private theorem finSumFinEquiv_symm_of_lt {n m : ℕ} (k : Fin (n + m)) (hk : k.1 < n) :
    finSumFinEquiv.symm k = Sum.inl ⟨k.1, hk⟩ :=
  finSumFinEquiv.injective (by rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]; rfl)

private theorem finSumFinEquiv_symm_of_ge {n m : ℕ} (k : Fin (n + m)) (hk : n ≤ k.1) :
    finSumFinEquiv.symm k = Sum.inr ⟨k.1 - n, by omega⟩ :=
  finSumFinEquiv.injective (by
    rw [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
    ext
    simp [Nat.add_sub_of_le hk])

theorem sylvesterDomBasis_fst_of_lt {R : Type*} [CommRing R] {a b c : R}
    (hpbw : HasPBWBasis R a b c) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {col : Fin (m + n)} (hcol : col.1 < n) :
    ((sylvesterDomBasis hpbw hm hn col).1 : QuadraticSkewAlgebra R a b c) =
      x R a b c ^ (n - 1 - col.1) * y R a b c ^ col.1 := by
  rw [sylvesterDomBasis, Module.Basis.reindex_apply]
  simp only [Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
  rw [finSumFinEquiv_symm_of_lt (Fin.cast (Nat.add_comm n m).symm col) hcol]
  simp [homogeneousBasis_apply]

theorem sylvesterDomBasis_snd_of_lt {R : Type*} [CommRing R] {a b c : R}
    (hpbw : HasPBWBasis R a b c) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {col : Fin (m + n)} (hcol : col.1 < n) :
    (sylvesterDomBasis hpbw hm hn col).2 = 0 := by
  rw [sylvesterDomBasis, Module.Basis.reindex_apply]
  simp only [Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
  rw [finSumFinEquiv_symm_of_lt (Fin.cast (Nat.add_comm n m).symm col) hcol]
  simp

theorem sylvesterDomBasis_fst_of_ge {R : Type*} [CommRing R] {a b c : R}
    (hpbw : HasPBWBasis R a b c) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {col : Fin (m + n)} (hcol : n ≤ col.1) :
    (sylvesterDomBasis hpbw hm hn col).1 = 0 := by
  rw [sylvesterDomBasis, Module.Basis.reindex_apply]
  simp only [Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
  rw [finSumFinEquiv_symm_of_ge (Fin.cast (Nat.add_comm n m).symm col) hcol]
  simp

theorem sylvesterDomBasis_snd_of_ge {R : Type*} [CommRing R] {a b c : R}
    (hpbw : HasPBWBasis R a b c) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {col : Fin (m + n)} (hcol : n ≤ col.1) :
    ((sylvesterDomBasis hpbw hm hn col).2 : QuadraticSkewAlgebra R a b c) =
      x R a b c ^ (m - 1 - (col.1 - n)) * y R a b c ^ (col.1 - n) := by
  rw [sylvesterDomBasis, Module.Basis.reindex_apply]
  simp only [Equiv.symm_trans_apply, finCongr_symm, finCongr_apply]
  rw [finSumFinEquiv_symm_of_ge (Fin.cast (Nat.add_comm n m).symm col) hcol]
  simp [homogeneousBasis_apply]

/-- The ordered PBW basis $(x^{m + n - 1}, x^{m + n - 2} y, \dots, y^{m + n - 1})$ of
$H_{m + n - 1}$ indexed by `Fin (m + n)`. -/
def sylvesterCodBasis {R : Type*} [CommRing R] {a b c : R} (hpbw : HasPBWBasis R a b c)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Module.Basis (Fin (m + n)) R (totalDegSubmodule R a b c (m + n - 1)) :=
  (homogeneousBasis hpbw (m + n - 1)).reindex
    (finCongr (Nat.sub_add_cancel (le_trans (by omega : 1 ≤ 1 + 1) (Nat.add_le_add hm hn))))

@[simp, grind =]
theorem sylvesterCodBasis_apply {R : Type*} [CommRing R] {a b c : R}
    (hpbw : HasPBWBasis R a b c) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (row : Fin (m + n)) :
    (sylvesterCodBasis hpbw hm hn row : QuadraticSkewAlgebra R a b c) =
      x R a b c ^ (m + n - 1 - row.1) * y R a b c ^ row.1 := by
  rw [sylvesterCodBasis, Module.Basis.reindex_apply]
  simp [homogeneousBasis_apply]

@[simp, grind =]
theorem sylvesterCodBasis_repr_apply {R : Type*} [CommRing R] {a b c : R}
    (hpbw : HasPBWBasis R a b c) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (v : totalDegSubmodule R a b c (m + n - 1)) (row : Fin (m + n)) :
    (sylvesterCodBasis hpbw hm hn).repr v row =
      gamma hpbw (m + n - 1 - row.1) row.1 (v : QuadraticSkewAlgebra R a b c) := by
  rw [sylvesterCodBasis, Module.Basis.repr_reindex_apply]
  simp [homogeneousBasis_repr_apply]

/-! ### Sylvester matrix and resultant -/

/-- The $(m + n) \times (m + n)$ Sylvester matrix $\mathrm{Syl}_{Q(a, b, c)}(f, g)$ of elements
$f, g \in Q(a, b, c)$ at degrees $m, n \ge 1$ with respect to the PBW basis. -/
@[expose]
def sylvesterMatrix {R : Type*} [CommRing R] {a b c : R} (hpbw : HasPBWBasis R a b c)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f g : QuadraticSkewAlgebra R a b c) :
    Matrix (Fin (m + n)) (Fin (m + n)) R :=
  Matrix.of fun row col ↦
    let uv := sylvesterDomBasis hpbw hm hn col
    gamma hpbw (m + n - 1 - row.1) row.1
      ((uv.1 : QuadraticSkewAlgebra R a b c) * f + (uv.2 : QuadraticSkewAlgebra R a b c) * g)

theorem sylvesterMatrix_def {R : Type*} [CommRing R] {a b c : R} (hpbw : HasPBWBasis R a b c)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f g : QuadraticSkewAlgebra R a b c) :
    sylvesterMatrix hpbw hm hn f g =
      Matrix.of fun row col ↦
        let uv := sylvesterDomBasis hpbw hm hn col
        gamma hpbw (m + n - 1 - row.1) row.1
          ((uv.1 : QuadraticSkewAlgebra R a b c) * f +
            (uv.2 : QuadraticSkewAlgebra R a b c) * g) :=
  rfl

@[simp, grind =]
theorem sylvesterMatrix_apply {R : Type*} [CommRing R] {a b c : R} (hpbw : HasPBWBasis R a b c)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f g : QuadraticSkewAlgebra R a b c)
    (row col : Fin (m + n)) :
    sylvesterMatrix hpbw hm hn f g row col =
      if col.1 < n then
        gamma hpbw (m + n - 1 - row.1) row.1
          ((x R a b c ^ (n - 1 - col.1) * y R a b c ^ col.1) * f)
      else
        gamma hpbw (m + n - 1 - row.1) row.1
          ((x R a b c ^ (m - 1 - (col.1 - n)) * y R a b c ^ (col.1 - n)) * g) := by
  rw [sylvesterMatrix, Matrix.of_apply]
  dsimp only
  split_ifs with hcol
  · rw [sylvesterDomBasis_fst_of_lt hpbw hm hn hcol,
      sylvesterDomBasis_snd_of_lt hpbw hm hn hcol, ZeroMemClass.coe_zero, zero_mul, add_zero]
  · have hge : n ≤ col.1 := Nat.le_of_not_lt hcol
    rw [sylvesterDomBasis_fst_of_ge hpbw hm hn hge,
      sylvesterDomBasis_snd_of_ge hpbw hm hn hge, ZeroMemClass.coe_zero, zero_mul, zero_add]

theorem sylvesterMatrix_apply_of_lt {R : Type*} [CommRing R] {a b c : R}
    (hpbw : HasPBWBasis R a b c) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f g : QuadraticSkewAlgebra R a b c) (row : Fin (m + n)) {col : Fin (m + n)}
    (hcol : col.1 < n) :
    sylvesterMatrix hpbw hm hn f g row col =
      gamma hpbw (m + n - 1 - row.1) row.1
        ((x R a b c ^ (n - 1 - col.1) * y R a b c ^ col.1) * f) := by
  rw [sylvesterMatrix_apply, ite_eq_left_iff.mpr (absurd hcol)]

theorem sylvesterMatrix_apply_of_ge {R : Type*} [CommRing R] {a b c : R}
    (hpbw : HasPBWBasis R a b c) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f g : QuadraticSkewAlgebra R a b c) (row : Fin (m + n)) {col : Fin (m + n)}
    (hcol : n ≤ col.1) :
    sylvesterMatrix hpbw hm hn f g row col =
      gamma hpbw (m + n - 1 - row.1) row.1
        ((x R a b c ^ (m - 1 - (col.1 - n)) * y R a b c ^ (col.1 - n)) * g) := by
  rw [sylvesterMatrix_apply, ite_eq_right_iff.mpr (absurd · (Nat.not_lt.mpr hcol))]

/-- The Sylvester resultant $\mathrm{Res}_{Q(a, b, c)}(f, g) = \det \mathrm{Syl}_{Q(a, b, c)}(f, g)$
of elements $f, g \in Q(a, b, c)$ at degrees $m, n \ge 1$. -/
@[expose]
def sylvesterResultant {R : Type*} [CommRing R] {a b c : R} (hpbw : HasPBWBasis R a b c)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f g : QuadraticSkewAlgebra R a b c) : R :=
  (sylvesterMatrix hpbw hm hn f g).det

theorem sylvesterResultant_def {R : Type*} [CommRing R] {a b c : R} (hpbw : HasPBWBasis R a b c)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (f g : QuadraticSkewAlgebra R a b c) :
    sylvesterResultant hpbw hm hn f g = (sylvesterMatrix hpbw hm hn f g).det :=
  rfl

/-- For homogeneous polynomials $f \in H_m$ and $g \in H_n$, `sylvesterMatrix` is the matrix of
`sylvesterHom` with respect to `sylvesterDomBasis` and `sylvesterCodBasis`. -/
theorem sylvesterMatrix_eq_toMatrix {R : Type*} [CommRing R] {a b c : R}
    (hpbw : HasPBWBasis R a b c) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {f g : QuadraticSkewAlgebra R a b c}
    (hf : f ∈ totalDegSubmodule R a b c m) (hg : g ∈ totalDegSubmodule R a b c n) :
    sylvesterMatrix hpbw hm hn f g =
      LinearMap.toMatrix (sylvesterDomBasis hpbw hm hn) (sylvesterCodBasis hpbw hm hn)
        (sylvesterHom R a b c hm hn ⟨f, hf⟩ ⟨g, hg⟩) := by
  ext row col
  rw [LinearMap.toMatrix_apply, sylvesterCodBasis_repr_apply, sylvesterHom_apply]
  rfl

/-- Over an integral domain `R`, the Sylvester resultant of homogeneous polynomials $f \in H_m$ and
$g \in H_n$ vanishes if and only if the Sylvester homomorphism $\phi$ has a nontrivial kernel. -/
theorem sylvesterResultant_eq_zero_iff_nontrivial_ker {R : Type*} [CommRing R] [IsDomain R]
    {a b c : R} (hpbw : HasPBWBasis R a b c) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {f g : QuadraticSkewAlgebra R a b c}
    (hf : f ∈ totalDegSubmodule R a b c m) (hg : g ∈ totalDegSubmodule R a b c n) :
    sylvesterResultant hpbw hm hn f g = 0 ↔
      LinearMap.ker (sylvesterHom R a b c hm hn ⟨f, hf⟩ ⟨g, hg⟩) ≠ ⊥ := by
  let b₁ := sylvesterDomBasis hpbw hm hn
  let b₂ := sylvesterCodBasis hpbw hm hn
  let φ := sylvesterHom R a b c hm hn ⟨f, hf⟩ ⟨g, hg⟩
  rw [sylvesterResultant_def, sylvesterMatrix_eq_toMatrix hpbw hm hn hf hg,
    ← Matrix.exists_mulVec_eq_zero_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv_ne, hv_zero⟩
    let uv := b₁.equivFun.symm v
    refine ⟨uv, ?_, fun huv ↦ hv_ne ?_⟩
    · rw [LinearMap.mem_ker]
      have hmul := LinearMap.toMatrix_mulVec_repr b₁ b₂ φ uv
      have hrepr : (b₁.repr uv : Fin (m + n) → R) = v := b₁.equivFun.apply_symm_apply v
      rw [hrepr, hv_zero] at hmul
      exact b₂.equivFun.injective (hmul.symm.trans (map_zero _).symm)
    · rw [← b₁.equivFun.apply_symm_apply v]
      change b₁.equivFun uv = 0
      rw [huv, map_zero]
  · rintro ⟨uv, huv_ker, huv_ne⟩
    rw [LinearMap.mem_ker] at huv_ker
    refine ⟨b₁.equivFun uv, fun hv ↦ huv_ne (b₁.equivFun.injective (hv.trans (map_zero _).symm)),
      ?_⟩
    have hmul := LinearMap.toMatrix_mulVec_repr b₁ b₂ φ uv
    rwa [huv_ker, map_zero] at hmul

end SylvesterMap

/-! ### Explicit Sylvester matrices in $Q(a, 0, 0)$, $Q(0, b, 0)$, and $Q(a, -1, c)$ -/

section ExplicitMatrices

private theorem sylvesterMatrix_homog_dispatch {R : Type*} [CommRing R] {a b c : R}
    (hpbw : HasPBWBasis R a b c) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (e l : ℕ → R)
    (F : ℕ → (ℕ → R) → ℕ → ℕ → R)
    (hF : ∀ {p d k r : ℕ}, k ≤ d → r ≤ p + d → ∀ coeff : ℕ → R,
      gamma hpbw (p + d - r) r
        ((x R a b c ^ (d - k) * y R a b c ^ k) *
          ∑ i ∈ Finset.range (p + 1), coeff i • (x R a b c ^ (p - i) * y R a b c ^ i)) =
        F p coeff k r)
    (row col : Fin (m + n)) :
    sylvesterMatrix hpbw hm hn
        (∑ i ∈ Finset.range (m + 1), e i • (x R a b c ^ (m - i) * y R a b c ^ i))
        (∑ j ∈ Finset.range (n + 1), l j • (x R a b c ^ (n - j) * y R a b c ^ j)) row col =
      if col.1 < n then F m e col.1 row.1 else F n l (col.1 - n) row.1 := by
  have hrow := row.2
  have hcol_lt := col.2
  rw [sylvesterMatrix_apply]
  by_cases hcol : col.1 < n
  · rw [ite_eq_left_iff.mpr (absurd hcol), ite_eq_left_iff.mpr (absurd hcol)]
    have hdeg : m + n - 1 = m + (n - 1) := by omega
    rw [hdeg]
    exact hF (by omega) (by omega) e
  · rw [ite_eq_right_iff.mpr (absurd · hcol), ite_eq_right_iff.mpr (absurd · hcol)]
    have hdeg : m + n - 1 = n + (m - 1) := by omega
    rw [hdeg]
    exact hF (by omega) (by omega) l

private theorem gamma_monomial_mul_a_zero_zero {R : Type*} [CommRing R] (a : R)
    {m d k r : ℕ} (hk : k ≤ d) (hr : r ≤ m + d) (e : ℕ → R) :
    gamma (hasPBWBasis_a_zero_zero R a) (m + d - r) r
        ((x R a 0 0 ^ (d - k) * y R a 0 0 ^ k) *
          ∑ i ∈ Finset.range (m + 1), e i • (x R a 0 0 ^ (m - i) * y R a 0 0 ^ i)) =
      if r < m then a ^ k * e r
      else if r = m + k then e m else 0 := by
  rw [monomial_mul_homogeneous_a_zero_zero a hk m e, map_add, map_sum, map_smul,
    gamma_pbwMonomial, smul_eq_mul]
  by_cases hrm : r < m
  · have hsum :
        ∑ j ∈ Finset.range m,
          gamma (hasPBWBasis_a_zero_zero R a) (m + d - r) r
            ((e j * a ^ k) • (x R a 0 0 ^ (d + m - j) * y R a 0 0 ^ j)) = a ^ k * e r := by
      rw [Finset.sum_eq_single r]
      · rw [map_smul, gamma_pbwMonomial, smul_eq_mul]
        have heq : m + d - r = d + m - r ∧ r = r := ⟨by omega, rfl⟩
        simp [heq, mul_comm]
      · intro j _ hjr
        rw [map_smul, gamma_pbwMonomial]
        have hne : ¬ (m + d - r = d + m - j ∧ r = j) := fun h ↦ hjr h.2.symm
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hrm) hnot
    have hbd : ¬ (m + d - r = d - k ∧ r = k + m) := by omega
    rw [hsum]
    simp [hrm, hbd]
  · have hsum :
        ∑ j ∈ Finset.range m,
          gamma (hasPBWBasis_a_zero_zero R a) (m + d - r) r
            ((e j * a ^ k) • (x R a 0 0 ^ (d + m - j) * y R a 0 0 ^ j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjm : j < m := Finset.mem_range.mp hj
      rw [map_smul, gamma_pbwMonomial]
      have hne : ¬ (m + d - r = d + m - j ∧ r = j) := by omega
      simp [hne]
    rw [hsum, zero_add]
    have hiff : (m + d - r = d - k ∧ r = k + m) ↔ r = m + k := by omega
    simp [hrm, hiff]

/-- Explicit entry formula for the Sylvester matrix $\mathrm{Syl}_{Q(a, 0, 0)}(f, g)$ of homogeneous
polynomials $f = \sum_{i = 0}^m e_i x^{m - i} y^i$ and $g = \sum_{j = 0}^n l_j x^{n - j} y^j$ in
$Q(a, 0, 0)$. -/
theorem sylvesterMatrix_a_zero_zero {R : Type*} [CommRing R] (a : R) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (e l : ℕ → R) (row col : Fin (m + n)) :
    sylvesterMatrix (hasPBWBasis_a_zero_zero R a) hm hn
        (∑ i ∈ Finset.range (m + 1), e i • (x R a 0 0 ^ (m - i) * y R a 0 0 ^ i))
        (∑ j ∈ Finset.range (n + 1), l j • (x R a 0 0 ^ (n - j) * y R a 0 0 ^ j)) row col =
      if col.1 < n then
        if row.1 < m then a ^ col.1 * e row.1
        else if row.1 = m + col.1 then e m else 0
      else
        if row.1 < n then a ^ (col.1 - n) * l row.1
        else if row.1 = n + (col.1 - n) then l n else 0 :=
  sylvesterMatrix_homog_dispatch (hasPBWBasis_a_zero_zero R a) hm hn e l
    (fun p coeff k r ↦ if r < p then a ^ k * coeff r else if r = p + k then coeff p else 0)
    (fun hk hr coeff ↦ gamma_monomial_mul_a_zero_zero a hk hr coeff) row col

private theorem gamma_monomial_mul_zero_b_zero {R : Type*} [CommRing R] (b : R)
    {m d k r : ℕ} (hk : k ≤ d) (hr : r ≤ m + d) (e : ℕ → R) :
    gamma (hasPBWBasis_zero_b_zero R b) (m + d - r) r
        ((x R 0 b 0 ^ (d - k) * y R 0 b 0 ^ k) *
          ∑ i ∈ Finset.range (m + 1), e i • (x R 0 b 0 ^ (m - i) * y R 0 b 0 ^ i)) =
      if k ≤ r ∧ r ≤ k + m then e (r - k) * b ^ (k * (m - (r - k))) else 0 := by
  rw [monomial_mul_homogeneous_zero_b_zero b hk m e, map_sum]
  by_cases hkr : k ≤ r ∧ r ≤ k + m
  · rw [ite_eq_left_iff.mpr (absurd hkr), Finset.sum_eq_single (r - k)]
    · rw [map_smul, gamma_pbwMonomial, smul_eq_mul]
      have h2 : k + (r - k) = r := by omega
      simp [h2, Nat.add_comm d m]
    · intro j _ hj
      rw [map_smul, gamma_pbwMonomial]
      have hne : ¬ (m + d - r = d + m - (k + j) ∧ r = k + j) := by omega
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right_iff.mpr (absurd · hkr)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [map_smul, gamma_pbwMonomial]
    have hne : ¬ (m + d - r = d + m - (k + j) ∧ r = k + j) := by omega
    simp [hne]

/-- Explicit entry formula for the Sylvester matrix $\mathrm{Syl}_{Q(0, b, 0)}(f, g)$ of homogeneous
polynomials $f = \sum_{i = 0}^m e_i x^{m - i} y^i$ and $g = \sum_{j = 0}^n l_j x^{n - j} y^j$ in
the quantum plane $Q(0, b, 0)$. -/
theorem sylvesterMatrix_zero_b_zero {R : Type*} [CommRing R] (b : R) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (e l : ℕ → R) (row col : Fin (m + n)) :
    sylvesterMatrix (hasPBWBasis_zero_b_zero R b) hm hn
        (∑ i ∈ Finset.range (m + 1), e i • (x R 0 b 0 ^ (m - i) * y R 0 b 0 ^ i))
        (∑ j ∈ Finset.range (n + 1), l j • (x R 0 b 0 ^ (n - j) * y R 0 b 0 ^ j)) row col =
      if col.1 < n then
        if col.1 ≤ row.1 ∧ row.1 ≤ col.1 + m then
          e (row.1 - col.1) * b ^ (col.1 * (m - (row.1 - col.1)))
        else 0
      else
        if col.1 - n ≤ row.1 ∧ row.1 ≤ (col.1 - n) + n then
          l (row.1 - (col.1 - n)) * b ^ ((col.1 - n) * (n - (row.1 - (col.1 - n))))
        else 0 :=
  sylvesterMatrix_homog_dispatch (hasPBWBasis_zero_b_zero R b) hm hn e l
    (fun p coeff k r ↦ if k ≤ r ∧ r ≤ k + p then coeff (r - k) * b ^ (k * (p - (r - k))) else 0)
    (fun hk hr coeff ↦ gamma_monomial_mul_zero_b_zero b hk hr coeff) row col

/-- Entry at row `r` of the PBW coordinate vector of
$(x^{d - k} y^k) \sum_{i = 0}^m e_i x^{m - i} y^i$ in $Q(a, -1, c)$ when $1 - a c$ is a unit,
unifying the four degree-parity cases of Section 3.1.1. -/
@[expose]
def aNegOneCColEntry {R : Type*} [CommRing R] (a c : R) (m : ℕ) (e : ℕ → R) (k r : ℕ) : R :=
  if Even k then
    if k ≤ r ∧ r ≤ k + m then e (r - k) else 0
  else if Even (m + k + r) then
    (if k + 1 ≤ r ∧ r ≤ k + m then c * e (r - 1 - k) else 0) +
      (if k ≤ r ∧ r ≤ k + m then e (r - k) else 0) +
      (if k ≤ r + 1 ∧ r + 1 ≤ k + m then a * e (r + 1 - k) else 0)
  else
    if k ≤ r ∧ r < k + m then -e (r - k) else 0

theorem aNegOneCColEntry_def {R : Type*} [CommRing R] (a c : R) (m : ℕ) (e : ℕ → R) (k r : ℕ) :
    aNegOneCColEntry a c m e k r =
      if Even k then
        if k ≤ r ∧ r ≤ k + m then e (r - k) else 0
      else if Even (m + k + r) then
        (if k + 1 ≤ r ∧ r ≤ k + m then c * e (r - 1 - k) else 0) +
          (if k ≤ r ∧ r ≤ k + m then e (r - k) else 0) +
          (if k ≤ r + 1 ∧ r + 1 ≤ k + m then a * e (r + 1 - k) else 0)
      else
        if k ≤ r ∧ r < k + m then -e (r - k) else 0 :=
  rfl

theorem aNegOneCColEntry_of_even {R : Type*} [CommRing R] (a c : R) (m : ℕ) (e : ℕ → R)
    {k : ℕ} (hk : Even k) (r : ℕ) :
    aNegOneCColEntry a c m e k r = if k ≤ r ∧ r ≤ k + m then e (r - k) else 0 := by
  simp [aNegOneCColEntry, hk]

theorem aNegOneCColEntry_of_odd {R : Type*} [CommRing R] (a c : R) (m : ℕ) (e : ℕ → R)
    {k : ℕ} (hk : Odd k) (r : ℕ) :
    aNegOneCColEntry a c m e k r =
      if Even (m + k + r) then
        (if k + 1 ≤ r ∧ r ≤ k + m then c * e (r - 1 - k) else 0) +
          (if k ≤ r ∧ r ≤ k + m then e (r - k) else 0) +
          (if k ≤ r + 1 ∧ r + 1 ≤ k + m then a * e (r + 1 - k) else 0)
      else
        if k ≤ r ∧ r < k + m then -e (r - k) else 0 := by
  simp [aNegOneCColEntry, Nat.not_even_iff_odd.mpr hk]

private theorem monomial_mul_term_a_negOne_c_comm {R : Type*} [CommRing R] {a c : R}
    (hac : IsUnit (1 - a * c)) {m d k i : ℕ} (hk : k ≤ d) (hi : i ≤ m)
    (hpar : Even (m - i) ∨ Even k) (s : R) :
    (x R a (-1) c ^ (d - k) * y R a (-1) c ^ k) *
        (s • (x R a (-1) c ^ (m - i) * y R a (-1) c ^ i)) =
      s • (x R a (-1) c ^ (m + d - (k + i)) * y R a (-1) c ^ (k + i)) := by
  have hexp : d - k + (m - i) = m + d - (k + i) := by omega
  calc
    (x R a (-1) c ^ (d - k) * y R a (-1) c ^ k) *
        (s • (x R a (-1) c ^ (m - i) * y R a (-1) c ^ i))
      = s • (x R a (-1) c ^ (d - k) * (y R a (-1) c ^ k * x R a (-1) c ^ (m - i)) *
          y R a (-1) c ^ i) := by simp only [mul_smul_comm, mul_assoc]
    _ = s • ((x R a (-1) c ^ (d - k) * x R a (-1) c ^ (m - i)) *
          (y R a (-1) c ^ k * y R a (-1) c ^ i)) := by
        rw [y_pow_mul_x_pow_of_even hac hpar]; simp only [mul_assoc]
    _ = s • (x R a (-1) c ^ (m + d - (k + i)) * y R a (-1) c ^ (k + i)) := by
        rw [← pow_add, ← pow_add, hexp]

private theorem monomial_mul_term_a_negOne_c_odd {R : Type*} [CommRing R] {a c : R}
    (hac : IsUnit (1 - a * c)) {m d k i : ℕ} (hk : k ≤ d) (hi : i ≤ m)
    (hmi : Odd (m - i)) (hk_odd : Odd k) (s : R) :
    (x R a (-1) c ^ (d - k) * y R a (-1) c ^ k) *
        (s • (x R a (-1) c ^ (m - i) * y R a (-1) c ^ i)) =
      (a * s) • (x R a (-1) c ^ (m + d - (k + i - 1)) * y R a (-1) c ^ (k + i - 1)) -
        s • (x R a (-1) c ^ (m + d - (k + i)) * y R a (-1) c ^ (k + i)) +
        (c * s) • (x R a (-1) c ^ (m + d - (k + i + 1)) * y R a (-1) c ^ (k + i + 1)) := by
  have := Nat.odd_iff.mp hmi
  have := Nat.odd_iff.mp hk_odd
  have hx1 : d - k + (m - i + 1) = m + d - (k + i - 1) := by omega
  have hx2 : d - k + (m - i) = m + d - (k + i) := by omega
  have hx3 : d - k + (m - i - 1) = m + d - (k + i + 1) := by omega
  have hy1 : k - 1 + i = k + i - 1 := by omega
  have hy3 : k + 1 + i = k + i + 1 := by omega
  calc
    (x R a (-1) c ^ (d - k) * y R a (-1) c ^ k) *
        (s • (x R a (-1) c ^ (m - i) * y R a (-1) c ^ i))
      = s • (x R a (-1) c ^ (d - k) * (y R a (-1) c ^ k * x R a (-1) c ^ (m - i)) *
          y R a (-1) c ^ i) := by simp only [mul_smul_comm, mul_assoc]
    _ = s • (x R a (-1) c ^ (d - k) *
          (a • (x R a (-1) c ^ (m - i + 1) * y R a (-1) c ^ (k - 1)) -
            x R a (-1) c ^ (m - i) * y R a (-1) c ^ k +
            c • (x R a (-1) c ^ (m - i - 1) * y R a (-1) c ^ (k + 1))) *
          y R a (-1) c ^ i) := by rw [y_pow_mul_x_pow_of_odd hac hmi hk_odd]
    _ = (a * s) • ((x R a (-1) c ^ (d - k) * x R a (-1) c ^ (m - i + 1)) *
          (y R a (-1) c ^ (k - 1) * y R a (-1) c ^ i)) -
          s • ((x R a (-1) c ^ (d - k) * x R a (-1) c ^ (m - i)) *
            (y R a (-1) c ^ k * y R a (-1) c ^ i)) +
          (c * s) • ((x R a (-1) c ^ (d - k) * x R a (-1) c ^ (m - i - 1)) *
            (y R a (-1) c ^ (k + 1) * y R a (-1) c ^ i)) := by
        simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc,
          smul_add, smul_sub, smul_smul, mul_comm s a, mul_comm s c, mul_assoc]
    _ = (a * s) • (x R a (-1) c ^ (m + d - (k + i - 1)) * y R a (-1) c ^ (k + i - 1)) -
          s • (x R a (-1) c ^ (m + d - (k + i)) * y R a (-1) c ^ (k + i)) +
          (c * s) • (x R a (-1) c ^ (m + d - (k + i + 1)) * y R a (-1) c ^ (k + i + 1)) := by
        simp only [← pow_add, hx1, hx2, hx3, hy1, hy3]

private theorem sum_range_ite_single {M : Type*} [AddCommMonoid M] (m : ℕ)
    (P : ℕ → Prop) [DecidablePred P] (val : ℕ → M) (cond : Prop) [Decidable cond] (idx : ℕ)
    (h_pos : cond → idx ≤ m ∧ P idx ∧ ∀ i ≤ m, i ≠ idx → ¬ P i)
    (h_neg : ¬ cond → ∀ i ≤ m, ¬ P i) :
    (∑ i ∈ Finset.range (m + 1), if P i then val i else 0) = if cond then val idx else 0 := by
  by_cases hc : cond
  · obtain ⟨hle, hp, huniq⟩ := h_pos hc
    rw [ite_eq_left_iff.mpr (absurd hc), Finset.sum_eq_single idx]
    · exact ite_eq_left_iff.mpr (absurd hp)
    · intro i hi hne
      exact ite_eq_right_iff.mpr
        (absurd · (huniq i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hne))
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
  · rw [ite_eq_right_iff.mpr (absurd · hc)]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact ite_eq_right_iff.mpr (absurd · (h_neg hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))

private theorem gamma_monomial_mul_a_negOne_c {R : Type*} [CommRing R] {a c : R}
    (hac : IsUnit (1 - a * c)) {m d k r : ℕ} (hk : k ≤ d) (hr : r ≤ m + d) (e : ℕ → R) :
    gamma (hasPBWBasis_a_negOne_c hac) (m + d - r) r
        ((x R a (-1) c ^ (d - k) * y R a (-1) c ^ k) *
          ∑ i ∈ Finset.range (m + 1), e i • (x R a (-1) c ^ (m - i) * y R a (-1) c ^ i)) =
      aNegOneCColEntry a c m e k r := by
  let hpbw := hasPBWBasis_a_negOne_c hac
  rw [Finset.mul_sum, map_sum]
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · rw [aNegOneCColEntry_of_even a c m e hk_even r]
    have hterm : ∀ i ∈ Finset.range (m + 1),
        gamma hpbw (m + d - r) r
          ((x R a (-1) c ^ (d - k) * y R a (-1) c ^ k) *
            (e i • (x R a (-1) c ^ (m - i) * y R a (-1) c ^ i))) =
          if r = k + i then e i else 0 := by
      intro i hi
      have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [monomial_mul_term_a_negOne_c_comm hac hk him (Or.inr hk_even), map_smul,
        gamma_pbwMonomial, smul_eq_mul]
      have hiff : (m + d - r = m + d - (k + i) ∧ r = k + i) ↔ r = k + i := by omega
      simp [hiff]
    rw [Finset.sum_congr rfl hterm]
    exact sum_range_ite_single m (fun i ↦ r = k + i) e (k ≤ r ∧ r ≤ k + m) (r - k)
      (fun h ↦ ⟨by omega, by omega, fun i _ hne ↦ by omega⟩) (fun h i _ ↦ by omega)
  · rw [aNegOneCColEntry_of_odd a c m e hk_odd r]
    have hk_mod : k % 2 = 1 := Nat.odd_iff.mp hk_odd
    have hterm : ∀ i ∈ Finset.range (m + 1),
        gamma hpbw (m + d - r) r
          ((x R a (-1) c ^ (d - k) * y R a (-1) c ^ k) *
            (e i • (x R a (-1) c ^ (m - i) * y R a (-1) c ^ i))) =
          ((if Odd (m - i) ∧ r = k + i + 1 then c * e i else 0) +
            (if Even (m - i) ∧ r = k + i then e i else 0) +
            (if Odd (m - i) ∧ r + 1 = k + i then a * e i else 0)) +
            (if Odd (m - i) ∧ r = k + i then -e i else 0) := by
      intro i hi
      have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rcases Nat.even_or_odd (m - i) with hmi_even | hmi_odd
      · have hnot_odd : ¬ Odd (m - i) := Nat.not_odd_iff_even.mpr hmi_even
        rw [monomial_mul_term_a_negOne_c_comm hac hk him (Or.inl hmi_even), map_smul,
          gamma_pbwMonomial, smul_eq_mul]
        have hiff : (m + d - r = m + d - (k + i) ∧ r = k + i) ↔ r = k + i := by omega
        simp [hmi_even, hnot_odd, hiff]
      · have hnot_even : ¬ Even (m - i) := Nat.not_even_iff_odd.mpr hmi_odd
        have := Nat.odd_iff.mp hmi_odd
        rw [monomial_mul_term_a_negOne_c_odd hac hk him hmi_odd hk_odd, map_add, map_sub,
          map_smul, map_smul, map_smul, gamma_pbwMonomial, gamma_pbwMonomial, gamma_pbwMonomial,
          smul_eq_mul, smul_eq_mul, smul_eq_mul]
        have h1 : (m + d - r = m + d - (k + i - 1) ∧ r = k + i - 1) ↔ r + 1 = k + i := by omega
        have h2 : (m + d - r = m + d - (k + i) ∧ r = k + i) ↔ r = k + i := by omega
        have h3 : (m + d - r = m + d - (k + i + 1) ∧ r = k + i + 1) ↔ r = k + i + 1 := by omega
        simp only [h1, h2, h3, hmi_odd, hnot_even, true_and, false_and, ↓reduceIte, mul_ite,
          mul_one, mul_zero]
        split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    by_cases hpar : Even (m + k + r)
    · rw [ite_eq_left_iff.mpr (absurd hpar)]
      have hpar_mod : (m + k + r) % 2 = 0 := Nat.even_iff.mp hpar
      have hs1 := sum_range_ite_single m (fun i ↦ Odd (m - i) ∧ r = k + i + 1) (fun i ↦ c * e i)
        (k + 1 ≤ r ∧ r ≤ k + m) (r - 1 - k)
        (fun h ↦ ⟨by omega, ⟨Nat.odd_iff.mpr (by omega), by omega⟩, fun i _ hne ⟨_, hr_eq⟩ ↦
          hne (by omega)⟩)
        (fun h i _ ⟨ho, hr_eq⟩ ↦ by have := Nat.odd_iff.mp ho; omega)
      have hs2 := sum_range_ite_single m (fun i ↦ Even (m - i) ∧ r = k + i) e
        (k ≤ r ∧ r ≤ k + m) (r - k)
        (fun h ↦ ⟨by omega, ⟨Nat.even_iff.mpr (by omega), by omega⟩, fun i _ hne ⟨_, hr_eq⟩ ↦
          hne (by omega)⟩)
        (fun h i _ ⟨_, hr_eq⟩ ↦ by omega)
      have hs3 := sum_range_ite_single m (fun i ↦ Odd (m - i) ∧ r + 1 = k + i) (fun i ↦ a * e i)
        (k ≤ r + 1 ∧ r + 1 ≤ k + m) (r + 1 - k)
        (fun h ↦ ⟨by omega, ⟨Nat.odd_iff.mpr (by omega), by omega⟩, fun i _ hne ⟨_, hr_eq⟩ ↦
          hne (by omega)⟩)
        (fun h i _ ⟨_, hr_eq⟩ ↦ by omega)
      have hs4 : (∑ i ∈ Finset.range (m + 1), if Odd (m - i) ∧ r = k + i then -e i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr (absurd · ?_)
        rintro ⟨ho, rfl⟩
        have := Finset.mem_range.mp hi
        have := Nat.odd_iff.mp ho
        omega
      rw [hs1, hs2, hs3, hs4, add_zero]
    · rw [ite_eq_right_iff.mpr (absurd · hpar)]
      have hpar_mod : (m + k + r) % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hpar)
      have hs1 : (∑ i ∈ Finset.range (m + 1),
          if Odd (m - i) ∧ r = k + i + 1 then c * e i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr (absurd · ?_)
        rintro ⟨ho, rfl⟩; have := Finset.mem_range.mp hi; have := Nat.odd_iff.mp ho; omega
      have hs2 : (∑ i ∈ Finset.range (m + 1),
          if Even (m - i) ∧ r = k + i then e i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr (absurd · ?_)
        rintro ⟨he, rfl⟩; have := Finset.mem_range.mp hi; have := Nat.even_iff.mp he; omega
      have hs3 : (∑ i ∈ Finset.range (m + 1),
          if Odd (m - i) ∧ r + 1 = k + i then a * e i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr (absurd · ?_)
        rintro ⟨ho, hr_eq⟩; have := Finset.mem_range.mp hi; have := Nat.odd_iff.mp ho; omega
      have hs4 := sum_range_ite_single m (fun i ↦ Odd (m - i) ∧ r = k + i) (fun i ↦ -e i)
        (k ≤ r ∧ r < k + m) (r - k)
        (fun h ↦ ⟨by omega, ⟨Nat.odd_iff.mpr (by omega), by omega⟩, fun i _ hne ⟨_, hr_eq⟩ ↦
          hne (by omega)⟩)
        (fun h i _ ⟨ho, rfl⟩ ↦ by have := Nat.odd_iff.mp ho; omega)
      rw [hs1, hs2, hs3, hs4, add_zero, add_zero, zero_add]

/-- Explicit entry formula for the Sylvester matrix $\mathrm{Syl}_{Q(a, -1, c)}(f, g)$ of
homogeneous polynomials $f = \sum_{i = 0}^m e_i x^{m - i} y^i$ and
$g = \sum_{j = 0}^n l_j x^{n - j} y^j$ in $Q(a, -1, c)$ when $1 - a c$ is a unit. -/
theorem sylvesterMatrix_a_negOne_c {R : Type*} [CommRing R] {a c : R}
    (hac : IsUnit (1 - a * c)) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (e l : ℕ → R) (row col : Fin (m + n)) :
    sylvesterMatrix (hasPBWBasis_a_negOne_c hac) hm hn
        (∑ i ∈ Finset.range (m + 1), e i • (x R a (-1) c ^ (m - i) * y R a (-1) c ^ i))
        (∑ j ∈ Finset.range (n + 1), l j • (x R a (-1) c ^ (n - j) * y R a (-1) c ^ j)) row col =
      if col.1 < n then
        aNegOneCColEntry a c m e col.1 row.1
      else
        aNegOneCColEntry a c n l (col.1 - n) row.1 :=
  sylvesterMatrix_homog_dispatch (hasPBWBasis_a_negOne_c hac) hm hn e l (aNegOneCColEntry a c)
    (fun hk hr coeff ↦ gamma_monomial_mul_a_negOne_c hac hk hr coeff) row col

private theorem det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
        A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) + A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
        A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) + A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) -
        A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) + A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) -
        A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) + A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  have h00 : Fin.succAbove (0 : Fin 4) 0 = 1 := rfl
  have h01 : Fin.succAbove (0 : Fin 4) 1 = 2 := rfl
  have h02 : Fin.succAbove (0 : Fin 4) 2 = 3 := rfl
  have h10 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
  have h11 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
  have h12 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  have h20 : Fin.succAbove (2 : Fin 4) 0 = 0 := rfl
  have h21 : Fin.succAbove (2 : Fin 4) 1 = 1 := rfl
  have h22 : Fin.succAbove (2 : Fin 4) 2 = 3 := rfl
  have h30 : Fin.succAbove (3 : Fin 4) 0 = 0 := rfl
  have h31 : Fin.succAbove (3 : Fin 4) 1 = 1 := rfl
  have h32 : Fin.succAbove (3 : Fin 4) 2 = 2 := rfl
  have hs2 : Fin.succ (2 : Fin 3) = 3 := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, hs2, Fin.val_zero,
    Fin.val_one, Fin.val_two, hv3, pow_zero, pow_one, one_mul]
  ring

/-- In $Q(a, -1, c)$ with $1 - a c$ invertible, the Sylvester matrix of $f = x^2 + y^2$ and
$g = x y$ at degrees $m = n = 2$ has columns $(1, 0, 1, 0)^\top$, $(0, 1, 0, 1)^\top$,
$(0, 1, 0, 0)^\top$, and $(0, a, -1, c)^\top$. -/
theorem sylvesterMatrix_x_sq_add_y_sq_x_mul_y {R : Type*} [CommRing R] {a c : R}
    (hac : IsUnit (1 - a * c)) :
    sylvesterMatrix (hasPBWBasis_a_negOne_c hac) (m := 2) (n := 2) (by omega) (by omega)
        (x R a (-1) c ^ 2 + y R a (-1) c ^ 2) (x R a (-1) c * y R a (-1) c) =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 1, a], ![1, 0, 0, -1], ![0, 1, 0, c]] := by
  let e : ℕ → R := fun i ↦ match i with | 0 => 1 | 2 => 1 | _ => 0
  let l : ℕ → R := fun j ↦ match j with | 1 => 1 | _ => 0
  have hf : x R a (-1) c ^ 2 + y R a (-1) c ^ 2 =
      ∑ i ∈ Finset.range 3, e i • (x R a (-1) c ^ (2 - i) * y R a (-1) c ^ i) := by
    simp [Finset.sum_range_succ, e]
  have hg : x R a (-1) c * y R a (-1) c =
      ∑ j ∈ Finset.range 3, l j • (x R a (-1) c ^ (2 - j) * y R a (-1) c ^ j) := by
    simp [Finset.sum_range_succ, l]
  rw [hf, hg]
  ext row col
  rw [sylvesterMatrix_a_negOne_c hac (by omega) (by omega) e l row col]
  fin_cases row <;> fin_cases col <;> simp [aNegOneCColEntry, Nat.even_iff, e, l]

/-- In $Q(a, -1, c)$ with $1 - a c$ invertible, the Sylvester resultant of $f = x^2 + y^2$ and
$g = x y$ at degrees $m = n = 2$ equals $-1$. -/
theorem sylvesterResultant_x_sq_add_y_sq_x_mul_y {R : Type*} [CommRing R] {a c : R}
    (hac : IsUnit (1 - a * c)) :
    sylvesterResultant (hasPBWBasis_a_negOne_c hac) (m := 2) (n := 2) (by omega) (by omega)
        (x R a (-1) c ^ 2 + y R a (-1) c ^ 2) (x R a (-1) c * y R a (-1) c) = -1 := by
  rw [sylvesterResultant_def, sylvesterMatrix_x_sq_add_y_sq_x_mul_y hac, det_fin_four]
  simp

end ExplicitMatrices

/-! ### Common right factors and Section 3.2 examples -/

section CommonRightFactors

/-- Predicate that `f` and `g` in $Q(a, b, c)$ share a nonzero homogeneous common right factor of
total degree at least $1$. -/
@[expose]
def HasHomogCommonRightFactor (R : Type*) [CommRing R] (a b c : R)
    (f g : QuadraticSkewAlgebra R a b c) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∃ h ∈ totalDegSubmodule R a b c d, h ≠ 0 ∧
    ∃ u v : QuadraticSkewAlgebra R a b c, f = u * h ∧ g = v * h

theorem hasHomogCommonRightFactor_def (R : Type*) [CommRing R] (a b c : R)
    (f g : QuadraticSkewAlgebra R a b c) :
    HasHomogCommonRightFactor R a b c f g =
      (∃ d : ℕ, 1 ≤ d ∧ ∃ h ∈ totalDegSubmodule R a b c d, h ≠ 0 ∧
        ∃ u v : QuadraticSkewAlgebra R a b c, f = u * h ∧ g = v * h) :=
  rfl

@[simp, grind =]
theorem hasHomogCommonRightFactor_iff {R : Type*} [CommRing R] {a b c : R}
    {f g : QuadraticSkewAlgebra R a b c} :
    HasHomogCommonRightFactor R a b c f g ↔
      ∃ d : ℕ, 1 ≤ d ∧ ∃ h ∈ totalDegSubmodule R a b c d, h ≠ 0 ∧
        ∃ u v : QuadraticSkewAlgebra R a b c, f = u * h ∧ g = v * h :=
  Iff.rfl

/-! #### Example 3.4(i): quantum plane $Q(0, b, 0)$ -/

/-- In the quantum plane $Q(0, b, 0)$, $(x - y)(x + y) = x^2 + (1 - b) x y - y^2$. -/
theorem sub_mul_add_zero_b_zero {R : Type*} [CommRing R] (b : R) :
    (x R 0 b 0 - y R 0 b 0) * (x R 0 b 0 + y R 0 b 0) =
      x R 0 b 0 ^ 2 + (1 - b) • (x R 0 b 0 * y R 0 b 0) - y R 0 b 0 ^ 2 := by
  have hyx : y R 0 b 0 * x R 0 b 0 = b • (x R 0 b 0 * y R 0 b 0) := by
    simpa using y_mul_x R 0 b 0
  rw [sub_mul, mul_add, mul_add, ← sq, ← sq, hyx, sub_smul, one_smul]
  abel

/-- In the quantum plane $Q(0, b, 0)$, $(x + y)^2 = x^2 + (1 + b) x y + y^2$. -/
theorem add_sq_zero_b_zero {R : Type*} [CommRing R] (b : R) :
    (x R 0 b 0 + y R 0 b 0) ^ 2 =
      x R 0 b 0 ^ 2 + (1 + b) • (x R 0 b 0 * y R 0 b 0) + y R 0 b 0 ^ 2 := by
  have hyx : y R 0 b 0 * x R 0 b 0 = b • (x R 0 b 0 * y R 0 b 0) := by
    simpa using y_mul_x R 0 b 0
  rw [sq, add_mul, mul_add, mul_add, ← sq, ← sq, hyx, add_smul, one_smul]
  abel

/-- Over any nontrivial commutative ring `R`, $f = (x - y)(x + y)$ and $g = (x + y)^2$ share the
degree-$1$ homogeneous common right factor $x + y$ in $Q(0, b, 0)$. -/
theorem hasHomogCommonRightFactor_sub_mul_add_add_sq_zero_b_zero {R : Type*} [CommRing R]
    [Nontrivial R] (b : R) :
    HasHomogCommonRightFactor R 0 b 0
      ((x R 0 b 0 - y R 0 b 0) * (x R 0 b 0 + y R 0 b 0))
      ((x R 0 b 0 + y R 0 b 0) ^ 2) := by
  rw [hasHomogCommonRightFactor_iff]
  refine ⟨1, le_rfl, x R 0 b 0 + y R 0 b 0,
    Submodule.add_mem _ (x_mem_totalDegSubmodule_one 0 b 0) (y_mem_totalDegSubmodule_one 0 b 0),
    ?_, x R 0 b 0 - y R 0 b 0, x R 0 b 0 + y R 0 b 0, rfl, sq _⟩
  intro hzero
  have h1 := congrArg (gamma (hasPBWBasis_zero_b_zero R b) 1 0) hzero
  rw [map_add, map_zero, gamma_gen_x, gamma_gen_y] at h1
  simp at h1

/-- Left-multiplier syzygy $(b x + y)(x - y)(x + y) + (-b x + y)(x + y)^2 = 0$ in $Q(0, b, 0)$. -/
theorem mul_sub_mul_add_add_mul_add_sq_zero_b_zero {R : Type*} [CommRing R] (b : R) :
    (b • x R 0 b 0 + y R 0 b 0) * ((x R 0 b 0 - y R 0 b 0) * (x R 0 b 0 + y R 0 b 0)) +
      (-b • x R 0 b 0 + y R 0 b 0) * (x R 0 b 0 + y R 0 b 0) ^ 2 = 0 := by
  have hyx : y R 0 b 0 * x R 0 b 0 = b • (x R 0 b 0 * y R 0 b 0) := by
    simpa using y_mul_x R 0 b 0
  have hleft :
      (b • x R 0 b 0 + y R 0 b 0) * (x R 0 b 0 - y R 0 b 0) +
        (-b • x R 0 b 0 + y R 0 b 0) * (x R 0 b 0 + y R 0 b 0) = 0 := by
    simp only [add_mul, mul_sub, mul_add, neg_smul, neg_mul, smul_mul_assoc, hyx]
    abel
  rw [sq, ← mul_assoc, ← mul_assoc, ← add_mul, hleft, zero_mul]

/-- Exact $4 \times 4$ Sylvester matrix of $f = (x - y)(x + y)$ and $g = (x + y)^2$ in
$Q(0, b, 0)$ (correcting the second and fourth columns of Example 3.4(i)). -/
theorem sylvesterMatrix_sub_mul_add_add_sq_zero_b_zero {R : Type*} [CommRing R] (b : R) :
    sylvesterMatrix (hasPBWBasis_zero_b_zero R b) (m := 2) (n := 2) (by omega) (by omega)
        ((x R 0 b 0 - y R 0 b 0) * (x R 0 b 0 + y R 0 b 0))
        ((x R 0 b 0 + y R 0 b 0) ^ 2) =
      Matrix.of
        ![![1, 0, 1, 0],
          ![1 - b, b ^ 2, 1 + b, b ^ 2],
          ![-1, (1 - b) * b, 1, (1 + b) * b],
          ![0, -1, 0, 1]] := by
  let e : ℕ → R := fun i ↦ match i with | 0 => 1 | 1 => 1 - b | 2 => -1 | _ => 0
  let l : ℕ → R := fun j ↦ match j with | 0 => 1 | 1 => 1 + b | 2 => 1 | _ => 0
  have hf : (x R 0 b 0 - y R 0 b 0) * (x R 0 b 0 + y R 0 b 0) =
      ∑ i ∈ Finset.range 3, e i • (x R 0 b 0 ^ (2 - i) * y R 0 b 0 ^ i) := by
    rw [sub_mul_add_zero_b_zero]
    simp [Finset.sum_range_succ, e, sub_eq_add_neg]
  have hg : (x R 0 b 0 + y R 0 b 0) ^ 2 =
      ∑ j ∈ Finset.range 3, l j • (x R 0 b 0 ^ (2 - j) * y R 0 b 0 ^ j) := by
    rw [add_sq_zero_b_zero]
    simp [Finset.sum_range_succ, l]
  rw [hf, hg]
  ext row col
  rw [sylvesterMatrix_zero_b_zero b (by omega) (by omega) e l row col]
  fin_cases row <;> fin_cases col <;> simp [e, l, sq]

/-- For the true products $f = (x - y)(x + y)$ and $g = (x + y)^2$ in $Q(0, b, 0)$, the Sylvester
resultant $\mathrm{Res}_{Q(0, b, 0)}(f, g)$ vanishes identically. -/
theorem sylvesterResultant_sub_mul_add_add_sq_zero_b_zero {R : Type*} [CommRing R] (b : R) :
    sylvesterResultant (hasPBWBasis_zero_b_zero R b) (m := 2) (n := 2) (by omega) (by omega)
        ((x R 0 b 0 - y R 0 b 0) * (x R 0 b 0 + y R 0 b 0))
        ((x R 0 b 0 + y R 0 b 0) ^ 2) = 0 := by
  rw [sylvesterResultant_def, sylvesterMatrix_sub_mul_add_add_sq_zero_b_zero b, det_fin_four]
  simp
  ring

/-! #### Example 3.4(ii): resultant zero without a common right factor in $Q(a, 0, 0)$ -/

/-- In $Q(a, 0, 0)$, the Sylvester resultant of $f = e_0 x^2 + e_2 y^2$ and
$g = l_0 x^2 + l_2 y^2$ at degrees $m = n = 2$ vanishes because its second row is identically
zero. -/
theorem sylvesterResultant_diag_quad_a_zero_zero {R : Type*} [CommRing R] (a e₀ e₂ l₀ l₂ : R) :
    sylvesterResultant (hasPBWBasis_a_zero_zero R a) (m := 2) (n := 2) (by omega) (by omega)
        (e₀ • x R a 0 0 ^ 2 + e₂ • y R a 0 0 ^ 2)
        (l₀ • x R a 0 0 ^ 2 + l₂ • y R a 0 0 ^ 2) = 0 := by
  let e : ℕ → R := fun i ↦ match i with | 0 => e₀ | 2 => e₂ | _ => 0
  let l : ℕ → R := fun j ↦ match j with | 0 => l₀ | 2 => l₂ | _ => 0
  have hf : e₀ • x R a 0 0 ^ 2 + e₂ • y R a 0 0 ^ 2 =
      ∑ i ∈ Finset.range 3, e i • (x R a 0 0 ^ (2 - i) * y R a 0 0 ^ i) := by
    simp [Finset.sum_range_succ, e]
  have hg : l₀ • x R a 0 0 ^ 2 + l₂ • y R a 0 0 ^ 2 =
      ∑ j ∈ Finset.range 3, l j • (x R a 0 0 ^ (2 - j) * y R a 0 0 ^ j) := by
    simp [Finset.sum_range_succ, l]
  rw [sylvesterResultant_def, hf, hg]
  refine Matrix.det_eq_zero_of_row_eq_zero (1 : Fin 4) fun col ↦ ?_
  rw [sylvesterMatrix_a_zero_zero a (by omega) (by omega) e l 1 col]
  fin_cases col <;> simp [e, l]

/-- Over an integral domain `R`, the diagonal quadratic polynomials $f = e_0 x^2 + e_2 y^2$ and
$g = l_0 x^2 + l_2 y^2$ in $Q(a, 0, 0)$ have no homogeneous common right factor whenever
$e_0 l_2 \ne e_2 l_0$. -/
theorem not_hasHomogCommonRightFactor_diag_quad_a_zero_zero {R : Type*} [CommRing R] [IsDomain R]
    (a : R) {e₀ e₂ l₀ l₂ : R} (hne : e₀ * l₂ ≠ e₂ * l₀) :
    ¬ HasHomogCommonRightFactor R a 0 0
      (e₀ • x R a 0 0 ^ 2 + e₂ • y R a 0 0 ^ 2)
      (l₀ • x R a 0 0 ^ 2 + l₂ • y R a 0 0 ^ 2) := by
  let hpbw := hasPBWBasis_a_zero_zero R a
  let X := x R a 0 0
  let Y := y R a 0 0
  let f := e₀ • X ^ 2 + e₂ • Y ^ 2
  let g := l₀ • X ^ 2 + l₂ • Y ^ 2
  have hx2 : X ^ 2 ∈ totalDegSubmodule R a 0 0 2 := by
    simpa [X] using x_pow_mul_y_pow_mem_totalDegSubmodule a 0 0 2 0
  have hy2 : Y ^ 2 ∈ totalDegSubmodule R a 0 0 2 := by
    simpa [Y] using x_pow_mul_y_pow_mem_totalDegSubmodule a 0 0 0 2
  have hf_mem : f ∈ totalDegSubmodule R a 0 0 2 :=
    Submodule.add_mem _ (Submodule.smul_mem _ e₀ hx2) (Submodule.smul_mem _ e₂ hy2)
  have hg_mem : g ∈ totalDegSubmodule R a 0 0 2 :=
    Submodule.add_mem _ (Submodule.smul_mem _ l₀ hx2) (Submodule.smul_mem _ l₂ hy2)
  have ⟨hgf20, hgf11, hgf02⟩ : gamma hpbw 2 0 f = e₀ ∧ gamma hpbw 1 1 f = 0 ∧
      gamma hpbw 0 2 f = e₂ := by simpa [f, X, Y] using gamma_quad_comb hpbw e₀ 0 e₂
  have ⟨hgg20, hgg11, hgg02⟩ : gamma hpbw 2 0 g = l₀ ∧ gamma hpbw 1 1 g = 0 ∧
      gamma hpbw 0 2 g = l₂ := by simpa [g, X, Y] using gamma_quad_comb hpbw l₀ 0 l₂
  have he₂_or_hl₂ : e₂ ≠ 0 ∨ l₂ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact hne (by rw [hboth.1, hboth.2, mul_zero, zero_mul])
  rintro ⟨d, hd1, h, hh_mem, -, u, v, hfu, hgv⟩
  have hpf := homogProj_mul_eq hpbw hf_mem hh_mem hfu
  have hpg := homogProj_mul_eq hpbw hg_mem hh_mem hgv
  by_cases hd2 : d ≤ 2
  · rw [ite_eq_left_iff.mpr (absurd hd2)] at hpf hpg
    have hd_cases : d = 1 ∨ d = 2 := by omega
    rcases hd_cases with rfl | rfl
    · have hh_eq := eq_sum_range_gamma_of_mem_totalDegSubmodule hpbw hh_mem
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one, one_mul] at hh_eq
      simp only [show 2 - 1 = 1 by rfl, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, Nat.sub_self, pow_zero, pow_one, mul_one, one_mul] at hpf hpg
      let b₀ := gamma hpbw 1 0 h
      let b₁ := gamma hpbw 0 1 h
      let a₀ := gamma hpbw 1 0 u
      let a₁ := gamma hpbw 0 1 u
      let c₀ := gamma hpbw 1 0 v
      let c₁ := gamma hpbw 0 1 v
      have hyx : Y * X = a • X ^ 2 := by simpa [X, Y] using y_mul_x R a 0 0
      have hmul_lin : ∀ p₀ p₁ : R,
          (p₀ • X + p₁ • Y) * (b₀ • X + b₁ • Y) =
            ((p₀ + a * p₁) * b₀) • X ^ 2 + (p₀ * b₁) • (X * Y) + (p₁ * b₁) • Y ^ 2 := by
        intro p₀ p₁
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hyx, ← sq,
          smul_add, add_smul, smul_smul]
        have hsc : b₀ * (p₁ * a) = a * p₁ * b₀ := by ring
        have hsc0 : b₀ * p₀ = p₀ * b₀ := by ring
        have hsc1 : b₁ * p₀ = p₀ * b₁ := by ring
        have hsc2 : b₁ * p₁ = p₁ * b₁ := by ring
        rw [hsc, hsc0, hsc1, hsc2]
        abel
      have hf_prod : f = ((a₀ + a * a₁) * b₀) • X ^ 2 + (a₀ * b₁) • (X * Y) +
          (a₁ * b₁) • Y ^ 2 := by rw [hpf, hh_eq]; exact hmul_lin a₀ a₁
      have hg_prod : g = ((c₀ + a * c₁) * b₀) • X ^ 2 + (c₀ * b₁) • (X * Y) +
          (c₁ * b₁) • Y ^ 2 := by rw [hpg, hh_eq]; exact hmul_lin c₀ c₁
      have hc_f := gamma_quad_comb hpbw ((a₀ + a * a₁) * b₀) (a₀ * b₁) (a₁ * b₁)
      rw [← hf_prod, hgf20, hgf11, hgf02] at hc_f
      have hc_g := gamma_quad_comb hpbw ((c₀ + a * c₁) * b₀) (c₀ * b₁) (c₁ * b₁)
      rw [← hg_prod, hgg20, hgg11, hgg02] at hc_g
      have hb₁_ne : b₁ ≠ 0 := fun hb₁ ↦ by
        rcases he₂_or_hl₂ with he₂ | hl₂
        · exact he₂ (by rw [hc_f.2.2, hb₁, mul_zero])
        · exact hl₂ (by rw [hc_g.2.2, hb₁, mul_zero])
      have ha₀ : a₀ = 0 := (mul_eq_zero.mp hc_f.2.1.symm).resolve_right hb₁_ne
      have hc₀ : c₀ = 0 := (mul_eq_zero.mp hc_g.2.1.symm).resolve_right hb₁_ne
      apply hne
      rw [hc_f.1, hc_f.2.2, hc_g.1, hc_g.2.2, ha₀, hc₀]
      ring
    · have h2 : 2 - 2 = 0 := rfl
      rw [h2, Finset.sum_range_one] at hpf hpg
      simp only [Nat.sub_zero, pow_zero, mul_one, smul_mul_assoc, one_mul] at hpf hpg
      have he₀_eq : e₀ = gamma hpbw 0 0 u * gamma hpbw 2 0 h := by
        rw [← hgf20]; simpa [f, map_smul] using congrArg (gamma hpbw 2 0) hpf
      have he₂_eq : e₂ = gamma hpbw 0 0 u * gamma hpbw 0 2 h := by
        rw [← hgf02]; simpa [f, map_smul] using congrArg (gamma hpbw 0 2) hpf
      have hl₀_eq : l₀ = gamma hpbw 0 0 v * gamma hpbw 2 0 h := by
        rw [← hgg20]; simpa [g, map_smul] using congrArg (gamma hpbw 2 0) hpg
      have hl₂_eq : l₂ = gamma hpbw 0 0 v * gamma hpbw 0 2 h := by
        rw [← hgg02]; simpa [g, map_smul] using congrArg (gamma hpbw 0 2) hpg
      apply hne
      rw [he₀_eq, he₂_eq, hl₀_eq, hl₂_eq]
      ring
  · rw [ite_eq_right_iff.mpr (absurd · hd2)] at hpf hpg
    rcases he₂_or_hl₂ with he₂ | hl₂
    · exact he₂ (by rw [← hgf02]; simpa [f] using congrArg (gamma hpbw 0 2) hpf)
    · exact hl₂ (by rw [← hgg02]; simpa [g] using congrArg (gamma hpbw 0 2) hpg)

/-! #### Example 3.4(iii): $Q(a, -1, c)$ with $1 - a c$ invertible -/

/-- In $Q(a, -1, c)$, $(x + y)^2 = (1 + a) x^2 + (1 + c) y^2$. -/
theorem add_sq_a_negOne_c {R : Type*} [CommRing R] (a c : R) :
    (x R a (-1) c + y R a (-1) c) ^ 2 =
      (1 + a) • x R a (-1) c ^ 2 + (1 + c) • y R a (-1) c ^ 2 := by
  have hyx : y R a (-1) c * x R a (-1) c =
      a • x R a (-1) c ^ 2 - x R a (-1) c * y R a (-1) c + c • y R a (-1) c ^ 2 := by
    rw [y_mul_x R a (-1) c, neg_one_smul, ← sub_eq_add_neg]
  rw [sq, add_mul, mul_add, mul_add, ← sq, ← sq, hyx, add_smul, add_smul, one_smul, one_smul]
  abel

/-- In $Q(a, -1, c)$, $(x - y)(x + y) = (1 - a) x^2 + 2 x y - (1 + c) y^2$ (correcting the
$+(1 - c) y^2$ sign slip in Example 3.4(iii)). -/
theorem sub_mul_add_a_negOne_c {R : Type*} [CommRing R] (a c : R) :
    (x R a (-1) c - y R a (-1) c) * (x R a (-1) c + y R a (-1) c) =
      (1 - a) • x R a (-1) c ^ 2 + (2 : R) • (x R a (-1) c * y R a (-1) c) -
        (1 + c) • y R a (-1) c ^ 2 := by
  have hyx : y R a (-1) c * x R a (-1) c =
      a • x R a (-1) c ^ 2 - x R a (-1) c * y R a (-1) c + c • y R a (-1) c ^ 2 := by
    rw [y_mul_x R a (-1) c, neg_one_smul, ← sub_eq_add_neg]
  have htwo : (2 : R) • (x R a (-1) c * y R a (-1) c) =
      x R a (-1) c * y R a (-1) c + x R a (-1) c * y R a (-1) c := two_smul R _
  rw [sub_mul, mul_add, mul_add, ← sq, ← sq, hyx, htwo, sub_smul, add_smul, one_smul, one_smul]
  abel

/-- In $Q(a, -1, c)$ with $1 - a c$ invertible, the Sylvester resultant of the true products
$(x + y)^2$ and $(x - y)(x + y)$ at degrees $m = n = 2$ vanishes identically. -/
theorem sylvesterResultant_add_sq_sub_mul_add_a_negOne_c {R : Type*} [CommRing R] {a c : R}
    (hac : IsUnit (1 - a * c)) :
    sylvesterResultant (hasPBWBasis_a_negOne_c hac) (m := 2) (n := 2) (by omega) (by omega)
        ((x R a (-1) c + y R a (-1) c) ^ 2)
        ((x R a (-1) c - y R a (-1) c) * (x R a (-1) c + y R a (-1) c)) = 0 := by
  let e : ℕ → R := fun i ↦ match i with | 0 => 1 + a | 2 => 1 + c | _ => 0
  let l : ℕ → R := fun j ↦ match j with | 0 => 1 - a | 1 => 2 | 2 => -(1 + c) | _ => 0
  have hf : (x R a (-1) c + y R a (-1) c) ^ 2 =
      ∑ i ∈ Finset.range 3, e i • (x R a (-1) c ^ (2 - i) * y R a (-1) c ^ i) := by
    rw [add_sq_a_negOne_c]
    simp [Finset.sum_range_succ, e]
  have hg : (x R a (-1) c - y R a (-1) c) * (x R a (-1) c + y R a (-1) c) =
      ∑ j ∈ Finset.range 3, l j • (x R a (-1) c ^ (2 - j) * y R a (-1) c ^ j) := by
    rw [sub_mul_add_a_negOne_c]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by rfl, pow_zero, pow_one, mul_one, one_mul, l,
      neg_smul]
    abel
  have hmat :
      sylvesterMatrix (hasPBWBasis_a_negOne_c hac) (m := 2) (n := 2) (by omega) (by omega)
        ((x R a (-1) c + y R a (-1) c) ^ 2)
        ((x R a (-1) c - y R a (-1) c) * (x R a (-1) c + y R a (-1) c)) =
      Matrix.of
        ![![1 + a, 0, 1 - a, 0],
          ![0, 1 + a, 2, 1 + a],
          ![1 + c, 0, -(1 + c), -2],
          ![0, 1 + c, 0, c - 1]] := by
    rw [hf, hg]
    ext row col
    rw [sylvesterMatrix_a_negOne_c hac (by omega) (by omega) e l row col]
    fin_cases row <;> fin_cases col <;> simp [aNegOneCColEntry, Nat.even_iff, e, l] <;> ring
  rw [sylvesterResultant_def, hmat, det_fin_four]
  simp
  ring

/-- In $Q(a, -1, c)$ with $1 - a c$ invertible, the Sylvester matrix of $x^2$ and $x y$ at degrees
$m = n = 2$ has equal second and third columns $(0, 1, 0, 0)^\top$. -/
theorem sylvesterMatrix_x_sq_x_mul_y_a_negOne_c {R : Type*} [CommRing R] {a c : R}
    (hac : IsUnit (1 - a * c)) :
    sylvesterMatrix (hasPBWBasis_a_negOne_c hac) (m := 2) (n := 2) (by omega) (by omega)
        (x R a (-1) c ^ 2) (x R a (-1) c * y R a (-1) c) =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 1, a], ![0, 0, 0, -1], ![0, 0, 0, c]] := by
  let e : ℕ → R := fun i ↦ match i with | 0 => 1 | _ => 0
  let l : ℕ → R := fun j ↦ match j with | 1 => 1 | _ => 0
  have hf : x R a (-1) c ^ 2 =
      ∑ i ∈ Finset.range 3, e i • (x R a (-1) c ^ (2 - i) * y R a (-1) c ^ i) := by
    simp [Finset.sum_range_succ, e]
  have hg : x R a (-1) c * y R a (-1) c =
      ∑ j ∈ Finset.range 3, l j • (x R a (-1) c ^ (2 - j) * y R a (-1) c ^ j) := by
    simp [Finset.sum_range_succ, l]
  rw [hf, hg]
  ext row col
  rw [sylvesterMatrix_a_negOne_c hac (by omega) (by omega) e l row col]
  fin_cases row <;> fin_cases col <;> simp [aNegOneCColEntry, Nat.even_iff, e, l]

/-- In $Q(a, -1, c)$ with $1 - a c$ invertible, $\mathrm{Res}_{Q(a, -1, c)}(x^2, x y) = 0$. -/
theorem sylvesterResultant_x_sq_x_mul_y_a_negOne_c {R : Type*} [CommRing R] {a c : R}
    (hac : IsUnit (1 - a * c)) :
    sylvesterResultant (hasPBWBasis_a_negOne_c hac) (m := 2) (n := 2) (by omega) (by omega)
        (x R a (-1) c ^ 2) (x R a (-1) c * y R a (-1) c) = 0 := by
  rw [sylvesterResultant_def, sylvesterMatrix_x_sq_x_mul_y_a_negOne_c hac]
  refine Matrix.det_zero_of_column_eq (i := (1 : Fin 4)) (j := (2 : Fin 4)) (by decide) fun k ↦ ?_
  fin_cases k <;> rfl

/-- Over any nontrivial commutative ring `R` with $1 - a c$ invertible, $x^2$ and $x y$ share the
nonzero degree-$1$ homogeneous common right factor $x - c y$ in $Q(a, -1, c)$. -/
theorem hasHomogCommonRightFactor_x_sq_x_mul_y_a_negOne_c {R : Type*} [CommRing R] [Nontrivial R]
    {a c : R} (hac : IsUnit (1 - a * c)) :
    HasHomogCommonRightFactor R a (-1) c (x R a (-1) c ^ 2) (x R a (-1) c * y R a (-1) c) := by
  let X := x R a (-1) c
  let Y := y R a (-1) c
  let r : R := ↑hac.unit⁻¹
  have hr : r * (1 - a * c) = 1 := by simp [r]
  have hyx : Y * X = a • X ^ 2 - X * Y + c • Y ^ 2 := by
    rw [y_mul_x R a (-1) c, neg_one_smul, ← sub_eq_add_neg]
  rw [hasHomogCommonRightFactor_iff]
  refine ⟨1, le_rfl, X - c • Y,
    Submodule.sub_mem _ (x_mem_totalDegSubmodule_one a (-1) c)
      (Submodule.smul_mem _ c (y_mem_totalDegSubmodule_one a (-1) c)),
    ?_, r • X - (c * r) • Y, (a * r) • X - r • Y, ?_, ?_⟩
  · intro hzero
    have h1 := congrArg (gamma (hasPBWBasis_a_negOne_c hac) 1 0) hzero
    rw [map_sub, map_smul, map_zero, gamma_gen_x, gamma_gen_y] at h1
    simp at h1
  · have hcalc : (r • X - (c * r) • Y) * (X - c • Y) = (r * (1 - a * c)) • X ^ 2 := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hyx, ← sq, smul_add, smul_sub,
        smul_smul, sub_smul, mul_one]
      have h1 : c * (c * r) = c * r * c := by ring
      have h2 : c * r * a = r * (a * c) := by ring
      rw [h1, h2]; abel
    rw [hcalc, hr, one_smul]
  · have hcalc : ((a * r) • X - r • Y) * (X - c • Y) = (r * (1 - a * c)) • (X * Y) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hyx, ← sq, smul_add, smul_sub,
        smul_smul, sub_smul, mul_one]
      have h1 : r * a = a * r := by ring
      have h2 : c * (a * r) = r * (a * c) := by ring
      have h3 : c * r = r * c := by ring
      rw [h1, h2, h3]; abel
    rw [hcalc, hr, one_smul]

end CommonRightFactors

/-! ### Vanishing of equal-degree Sylvester resultants in $Q(a, 0, 0)$ -/

section EqualDegreeVanishing

private theorem det_updateRow_linComb {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (r : n) (c d : R) (u₁ u₂ : n → R) (hr : M r = c • u₁ + d • u₂) :
    M.det = c * (M.updateRow r u₁).det + d * (M.updateRow r u₂).det := by
  have hupd : M = M.updateRow r (c • u₁ + d • u₂) := by
    ext i j; by_cases hi : i = r <;> [subst hi; skip] <;> simp [*]
  conv_lhs => rw [hupd]
  rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]

private theorem det_eq_zero_of_three_rows_in_span_two {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] (B : Matrix n n R) {r₀ r₁ r₂ : n}
    (h01 : r₀ ≠ r₁) (h02 : r₀ ≠ r₂) (h12 : r₁ ≠ r₂)
    (u₁ u₂ : n → R) (c₀ d₀ c₁ d₁ c₂ d₂ : R)
    (hr₀ : B r₀ = c₀ • u₁ + d₀ • u₂)
    (hr₁ : B r₁ = c₁ • u₁ + d₁ • u₂)
    (hr₂ : B r₂ = c₂ • u₁ + d₂ • u₂) :
    B.det = 0 := by
  have h_r₂ : ∀ M : Matrix n n R,
      (M r₀ = u₁ ∧ M r₁ = u₂ ∨ M r₀ = u₂ ∧ M r₁ = u₁) →
      M r₂ = c₂ • u₁ + d₂ • u₂ → M.det = 0 := fun M h01_eq hM2 ↦ by
    rw [det_updateRow_linComb M r₂ c₂ d₂ u₁ u₂ hM2]
    rcases h01_eq with ⟨hM0, hM1⟩ | ⟨hM0, hM1⟩
    · simp [Matrix.det_zero_of_row_eq (M := M.updateRow r₂ u₁) h02 (by simp [h02, hM0]),
        Matrix.det_zero_of_row_eq (M := M.updateRow r₂ u₂) h12 (by simp [h12, hM1])]
    · simp [Matrix.det_zero_of_row_eq (M := M.updateRow r₂ u₁) h12 (by simp [h12, hM1]),
        Matrix.det_zero_of_row_eq (M := M.updateRow r₂ u₂) h02 (by simp [h02, hM0])]
  have h_r₁ : ∀ M : Matrix n n R, (M r₀ = u₁ ∨ M r₀ = u₂) →
      M r₁ = c₁ • u₁ + d₁ • u₂ → M r₂ = c₂ • u₁ + d₂ • u₂ → M.det = 0 :=
    fun M h0_eq hM1 hM2 ↦ by
      rw [det_updateRow_linComb M r₁ c₁ d₁ u₁ u₂ hM1]
      rcases h0_eq with hM0 | hM0
      · simp [Matrix.det_zero_of_row_eq (M := M.updateRow r₁ u₁) h01 (by simp [h01, hM0]),
          h_r₂ (M.updateRow r₁ u₂) (Or.inl ⟨by simp [h01, hM0], by simp⟩) (by simp [h12.symm, hM2])]
      · simp [h_r₂ (M.updateRow r₁ u₁) (Or.inr ⟨by simp [h01, hM0], by simp⟩)
          (by simp [h12.symm, hM2]),
          Matrix.det_zero_of_row_eq (M := M.updateRow r₁ u₂) h01 (by simp [h01, hM0])]
  rw [det_updateRow_linComb B r₀ c₀ d₀ u₁ u₂ hr₀]
  simp [h_r₁ (B.updateRow r₀ u₁) (Or.inl (by simp)) (by simp [h01.symm, hr₁])
      (by simp [h02.symm, hr₂]),
    h_r₁ (B.updateRow r₀ u₂) (Or.inr (by simp)) (by simp [h01.symm, hr₁])
      (by simp [h02.symm, hr₂])]

/-- Over any commutative ring `R`, any two homogeneous polynomials $f, g \in Q(a, 0, 0)$ of the
same total degree $n \ge 2$ satisfy $\mathrm{Res}_{Q(a, 0, 0)}(f, g) = 0$. -/
theorem sylvesterResultant_eq_zero_a_zero_zero {R : Type*} [CommRing R] (a : R) {n : ℕ}
    (hn : 2 ≤ n) {f g : QuadraticSkewAlgebra R a 0 0}
    (hf : f ∈ totalDegSubmodule R a 0 0 n) (hg : g ∈ totalDegSubmodule R a 0 0 n) :
    sylvesterResultant (hasPBWBasis_a_zero_zero R a)
      (show 1 ≤ n by omega) (show 1 ≤ n by omega) f g = 0 := by
  let hpbw := hasPBWBasis_a_zero_zero R a
  let e : ℕ → R := fun i ↦ gamma hpbw (n - i) i f
  let l : ℕ → R := fun j ↦ gamma hpbw (n - j) j g
  have hf_sum := eq_sum_range_gamma_of_mem_totalDegSubmodule hpbw hf
  have hg_sum := eq_sum_range_gamma_of_mem_totalDegSubmodule hpbw hg
  rw [sylvesterResultant_def, hf_sum, hg_sum]
  let M := sylvesterMatrix hpbw (show 1 ≤ n by omega) (show 1 ≤ n by omega)
    (∑ i ∈ Finset.range (n + 1), e i • (x R a 0 0 ^ (n - i) * y R a 0 0 ^ i))
    (∑ j ∈ Finset.range (n + 1), l j • (x R a 0 0 ^ (n - j) * y R a 0 0 ^ j))
  change M.det = 0
  let r₀ : Fin (n + n) := ⟨0, by omega⟩
  let r₁ : Fin (n + n) := ⟨1, by omega⟩
  let r₂ : Fin (n + n) := ⟨n, by omega⟩
  let u₁ : Fin (n + n) → R := fun col ↦ if col.1 < n then a ^ col.1 else 0
  let u₂ : Fin (n + n) → R := fun col ↦ if col.1 < n then 0 else a ^ (col.1 - n)
  have hrow_lt : ∀ (r : Fin (n + n)), r.1 < n → M r = e r.1 • u₁ + l r.1 • u₂ := by
    intro r hr
    ext col
    change sylvesterMatrix hpbw (show 1 ≤ n by omega) (show 1 ≤ n by omega) _ _ r col = _
    rw [sylvesterMatrix_a_zero_zero a (show 1 ≤ n by omega) (show 1 ≤ n by omega) e l r col]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₁, u₂]
    by_cases hcol : col.1 < n
    · simp [hcol, hr, mul_comm]
    · simp [hcol, hr, mul_comm]
  have hdet_upd : ∀ (t : ℕ), 1 ≤ t → ∀ (htn : t ≤ n),
      (M.updateRow r₂ (∑ k : Fin t, a ^ k.1 • M ⟨n + k.1, by have := k.2; omega⟩)).det = M.det := by
    intro t
    induction t with
    | zero => intro ht1 _; omega
    | succ t ih =>
      intro ht1 htn
      rcases eq_or_lt_of_le (Nat.zero_le t) with ht0 | ht_pos
      · subst ht0
        have hsame : M.updateRow r₂
            (∑ k : Fin 1, a ^ k.1 • M ⟨n + k.1, by have := k.2; omega⟩) = M := by
          ext i j
          by_cases hi : i = r₂
          · subst hi; simp [r₂]
          · simp [hi]
        rw [hsame]
      · let N := M.updateRow r₂ (∑ k : Fin t, a ^ k.1 • M ⟨n + k.1, by have := k.2; omega⟩)
        let rk : Fin (n + n) := ⟨n + t, by omega⟩
        have hr_ne : r₂ ≠ rk := by
          intro h; have hv := congrArg Fin.val h; dsimp [r₂, rk] at hv; omega
        have hN_rk : N rk = M rk := Matrix.updateRow_ne hr_ne.symm
        have hstep :
            M.updateRow r₂ (∑ k : Fin (t + 1), a ^ k.1 • M ⟨n + k.1, by have := k.2; omega⟩) =
              N.updateRow r₂ (N r₂ + a ^ t • N rk) := by
          ext i j
          by_cases hi : i = r₂
          · subst hi
            rw [Fin.sum_univ_castSucc]
            simp [N, rk, hN_rk]
          · simp [N, hi]
        rw [hstep, Matrix.det_updateRow_add_smul_self N hr_ne (a ^ t)]
        exact ih ht_pos (by omega)
  have hsum_eq :
      (∑ k : Fin n, a ^ k.1 • M ⟨n + k.1, by have := k.2; omega⟩) = e n • u₁ + l n • u₂ := by
    ext col
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₁, u₂]
    by_cases hcol : col.1 < n
    · rw [Finset.sum_eq_single ⟨col.1, hcol⟩]
      · simp only [hcol, ↓reduceIte, mul_zero, add_zero]
        change a ^ col.1 * sylvesterMatrix hpbw _ _ _ _ ⟨n + col.1, _⟩ col = e n * a ^ col.1
        rw [sylvesterMatrix_a_zero_zero a (show 1 ≤ n by omega) (show 1 ≤ n by omega) e l
          ⟨n + col.1, by omega⟩ col]
        have hnot : ¬ n + col.1 < n := by omega
        simp [hcol, hnot, mul_comm]
      · intro k _ hkc_fin
        have hkc : k.1 ≠ col.1 := fun h ↦ hkc_fin (Fin.ext h)
        change a ^ k.1 * sylvesterMatrix hpbw _ _ _ _ ⟨n + k.1, _⟩ col = 0
        rw [sylvesterMatrix_a_zero_zero a (show 1 ≤ n by omega) (show 1 ≤ n by omega) e l
          ⟨n + k.1, by have := k.2; omega⟩ col]
        have hnot : ¬ n + k.1 < n := by omega
        simp [hcol, hnot, hkc]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · have hcol_sub : col.1 - n < n := by have := col.2; omega
      rw [Finset.sum_eq_single ⟨col.1 - n, hcol_sub⟩]
      · simp only [hcol, ↓reduceIte, mul_zero, zero_add]
        change a ^ (col.1 - n) * sylvesterMatrix hpbw _ _ _ _ ⟨n + (col.1 - n), _⟩ col =
          l n * a ^ (col.1 - n)
        rw [sylvesterMatrix_a_zero_zero a (show 1 ≤ n by omega) (show 1 ≤ n by omega) e l
          ⟨n + (col.1 - n), by omega⟩ col]
        have hnot : ¬ n + (col.1 - n) < n := by omega
        simp [hcol, hnot, mul_comm]
      · intro k _ hkc_fin
        have hkc : k.1 ≠ col.1 - n := fun h ↦ hkc_fin (Fin.ext h)
        change a ^ k.1 * sylvesterMatrix hpbw _ _ _ _ ⟨n + k.1, _⟩ col = 0
        rw [sylvesterMatrix_a_zero_zero a (show 1 ≤ n by omega) (show 1 ≤ n by omega) e l
          ⟨n + k.1, by have := k.2; omega⟩ col]
        have hnot : ¬ n + k.1 < n := by omega
        simp [hcol, hnot, hkc]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
  have hB_det : (M.updateRow r₂ (e n • u₁ + l n • u₂)).det = M.det := by
    rw [← hsum_eq]
    exact hdet_upd n (by omega) le_rfl
  rw [← hB_det]
  have h01 : r₀ ≠ r₁ := by intro h; have hv := congrArg Fin.val h; dsimp [r₀, r₁] at hv; omega
  have h02 : r₀ ≠ r₂ := by intro h; have hv := congrArg Fin.val h; dsimp [r₀, r₂] at hv; omega
  have h12 : r₁ ≠ r₂ := by intro h; have hv := congrArg Fin.val h; dsimp [r₁, r₂] at hv; omega
  exact det_eq_zero_of_three_rows_in_span_two (M.updateRow r₂ (e n • u₁ + l n • u₂))
    h01 h02 h12 u₁ u₂ (e 0) (l 0) (e 1) (l 1) (e n) (l n)
    (by rw [Matrix.updateRow_ne h02]; exact hrow_lt r₀ (by dsimp [r₀]; omega))
    (by rw [Matrix.updateRow_ne h12]; exact hrow_lt r₁ (by dsimp [r₁]; omega))
    Matrix.updateRow_self

end EqualDegreeVanishing

end QuadraticSkewAlgebra

end Papers.arxiv_2401_10023

end
