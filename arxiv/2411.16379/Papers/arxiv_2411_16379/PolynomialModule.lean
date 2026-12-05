module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Parker, Martin van Beek, "Lifting
   polynomial representations of $\mathrm{SL}_2(p^r)$ from $\mathbb{F}_p$ to
   $\mathbb{Z}/p^s\mathbb{Z}$", arXiv:2411.16379, https://arxiv.org/abs/2411.16379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2411_16379.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.AlgebraTower

/-!
# Bases, Dimensions, and Generator Block Matrices for $V_n(p^r)$

Monomial and $\mathbb{F}_p$-coordinate bases of the homogeneous polynomial modules $V_n(p^r)$,
$\mathrm{SL}_2(p^r)$ transvection-generator induction, the canonical Borel generators
$\alpha, \gamma \in \mathrm{SL}_2(p^r)$, and their block Pascal and block-diagonal matrices
over $\mathbb{F}_p$.

## Main declarations

- `Papers.arxiv_2411_16379.polyMonomialBasis`, `Papers.arxiv_2411_16379.finrank_polySpace`,
  `Papers.arxiv_2411_16379.galoisFieldBasis`, `Papers.arxiv_2411_16379.polySpaceProdBasis`,
  `Papers.arxiv_2411_16379.polySpaceZModBasis`, `Papers.arxiv_2411_16379.polySpaceZModEquiv`,
  and `Papers.arxiv_2411_16379.finrank_zmod_polySpace`: monomial and $\mathbb{F}_p$-bases and
  dimensions of $V_n(p^r)$.
- `Papers.arxiv_2411_16379.alphaSL`, `Papers.arxiv_2411_16379.gammaSL`,
  `Papers.arxiv_2411_16379.fieldMulMatrixHom`, `Papers.arxiv_2411_16379.fieldMulMatrixGL`,
  `Papers.arxiv_2411_16379.exists_primitive_fieldMulMatrixGL`,
  `Papers.arxiv_2411_16379.polyRepFp_alphaSL_inv_toMatrix_transpose`, and
  `Papers.arxiv_2411_16379.polyRepFp_gammaSL_inv_toMatrix_transpose`: block matrices for
  $\alpha^{-1}$ and $\gamma^{-1}$.

## Source correspondence

- `LiftingRepresentations.tex` (`arXiv:2411.16379`), Section 3 (`\label{sec:structureV}`,
  lines 307--319) and Section 4 (`\alpha`, `\gamma`, block-matrix action, lines 331--338).
-/

public section

namespace Papers.arxiv_2411_16379

open Matrix MvPolynomial

noncomputable section

section BasesAndDimension

private def expVec (n : ℕ) (k : Fin (n + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (n - k.1) + Finsupp.single 1 k.1

private lemma expVec_inj (n : ℕ) : Function.Injective (expVec n) := fun _ _ h ↦
  Fin.ext (by simpa [expVec] using congrFun (congrArg DFunLike.coe h) 1)

private lemma polyMonomial_val_eq_monomial (p r n : ℕ) [Fact p.Prime] (k : Fin (n + 1)) :
    (polyMonomial p r n k).1 = MvPolynomial.monomial (expVec n k) (1 : GaloisField p r) := by
  rw [polyMonomial_val, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]; rfl

private def polyMonomialFunEquiv (p r n : ℕ) [Fact p.Prime] :
    PolySpace p r n ≃ₗ[GaloisField p r] (Fin (n + 1) → GaloisField p r) where
  toFun f k := f.1.coeff (expVec n k)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  invFun v := ∑ k : Fin (n + 1), v k • polyMonomial p r n k
  left_inv f := by
    ext1; ext d
    simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_smul, polyMonomial_val_eq_monomial, MvPolynomial.coeff_monomial,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hdeg : d 0 + d 1 = n
    · have hexp : expVec n ⟨d 1, Nat.lt_succ_of_le (by omega)⟩ = d := by
        ext i; fin_cases i
        · dsimp [expVec]; simp; omega
        · dsimp [expVec]; simp
      rw [Finset.sum_eq_single ⟨d 1, Nat.lt_succ_of_le (by omega)⟩]
      · simp [hexp]
      · exact fun b _ hb ↦ ite_eq_right_iff.mpr fun hbd ↦
          absurd (expVec_inj n (hbd.trans hexp.symm)) hb
      · exact fun hm ↦ absurd (Finset.mem_univ _) hm
    · have hf0 : f.1.coeff d = 0 := by
        by_contra hc
        exact hdeg
          (by simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using f.2 hc)
      rw [hf0, Finset.sum_eq_zero]; intro b _; rw [ite_eq_right_iff]; intro hbd; exfalso; apply hdeg
      have h0 := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 0) hbd
      have h1 := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 1) hbd
      have hbn : b.1 ≤ n := Nat.lt_succ_iff.mp b.2
      simp only [expVec, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte, add_zero, zero_add] at h0 h1; omega
  right_inv v := by
    ext k
    simp only [Submodule.coe_sum, SetLike.val_smul, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_smul, polyMonomial_val_eq_monomial, MvPolynomial.coeff_monomial,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single k]
    · simp
    · exact fun b _ hb ↦ ite_eq_right_iff.mpr fun hbk ↦ absurd (expVec_inj n hbk) hb
    · exact fun hm ↦ absurd (Finset.mem_univ _) hm

/-- The monomial basis $\{e_k = x^{n-k} y^k \mid 0 \le k \le n\}$ of $V_n(p^r)$ over
$\mathbb{F}_{p^r}$. -/
def polyMonomialBasis (p r n : ℕ) [Fact p.Prime] :
    Module.Basis (Fin (n + 1)) (GaloisField p r) (PolySpace p r n) :=
  Module.Basis.ofEquivFun (polyMonomialFunEquiv p r n)

@[simp]
theorem polyMonomialBasis_apply (p r n : ℕ) [Fact p.Prime] (k : Fin (n + 1)) :
    polyMonomialBasis p r n k = polyMonomial p r n k := by
  classical
  rw [polyMonomialBasis, Module.Basis.coe_ofEquivFun]
  change ∑ j : Fin (n + 1),
      (Pi.single k (1 : GaloisField p r) : Fin (n + 1) → GaloisField p r) j •
        polyMonomial p r n j = polyMonomial p r n k
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm

@[simp]
theorem polyMonomialBasis_repr_apply (p r n : ℕ) [Fact p.Prime]
    (f : PolySpace p r n) (k : Fin (n + 1)) :
    (polyMonomialBasis p r n).repr f k =
      f.1.coeff (Finsupp.single 0 (n - k.1) + Finsupp.single 1 k.1) := by
  rw [polyMonomialBasis, Module.Basis.ofEquivFun_repr_apply]; rfl

/-- Decomposition of any $w \in V_n(p^r)$ in the monomial basis. -/
theorem polySpace_sum_repr (p r n : ℕ) [Fact p.Prime] (w : PolySpace p r n) :
    w = ∑ i : Fin (n + 1), (polyMonomialBasis p r n).repr w i • polyMonomial p r n i := by
  conv_lhs => rw [← (polyMonomialBasis p r n).sum_repr w]; simp only [polyMonomialBasis_apply]

/-- Dimension of $V_n(p^r)$ over $\mathbb{F}_{p^r}$ (`LiftingRepresentations.tex`, line 311). -/
theorem finrank_polySpace (p r n : ℕ) [Fact p.Prime] :
    Module.finrank (GaloisField p r) (PolySpace p r n) = n + 1 := by
  rw [Module.finrank_eq_card_basis (polyMonomialBasis p r n), Fintype.card_fin]

/-- A chosen $\mathbb{F}_p$-basis of $\mathbb{F}_{p^r}$ for $r \ge 1$. -/
def galoisFieldBasis (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    Module.Basis (Fin r) (ZMod p) (GaloisField p r) :=
  Module.finBasisOfFinrankEq (ZMod p) (GaloisField p r)
    (GaloisField.finrank p (Nat.ne_zero_of_lt hr))

/-- The product $\mathbb{F}_p$-basis of $V_n(p^r)$ indexed by
$\mathrm{Fin}(n+1) \times \mathrm{Fin}\,r$. -/
def polySpaceProdBasis (p r n : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    Module.Basis (Fin (n + 1) × Fin r) (ZMod p) (PolySpace p r n) :=
  (galoisFieldBasis p r hr).smulTower' (polyMonomialBasis p r n)

@[simp]
theorem polySpaceProdBasis_apply (p r n : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (ij : Fin (n + 1) × Fin r) :
    polySpaceProdBasis p r n hr ij =
      galoisFieldBasis p r hr ij.2 • polyMonomial p r n ij.1 := by
  rw [polySpaceProdBasis, Module.Basis.smulTower'_apply, polyMonomialBasis_apply]

@[simp]
theorem polySpaceProdBasis_repr_apply (p r n : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (f : PolySpace p r n) (ij : Fin (n + 1) × Fin r) :
    (polySpaceProdBasis p r n hr).repr f ij =
      (galoisFieldBasis p r hr).repr ((polyMonomialBasis p r n).repr f ij.1) ij.2 := by
  rw [polySpaceProdBasis, Module.Basis.smulTower'_repr]

/-- The $\mathbb{F}_p$-basis of $V_n(p^r)$ indexed by $\mathrm{Fin}((n + 1) r)$ via
`finProdFinEquiv`. -/
def polySpaceZModBasis (p r n : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    Module.Basis (Fin ((n + 1) * r)) (ZMod p) (PolySpace p r n) :=
  (polySpaceProdBasis p r n hr).reindex finProdFinEquiv

@[simp]
theorem polySpaceZModBasis_apply_finProdFinEquiv (p r n : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (i : Fin (n + 1)) (u : Fin r) :
    polySpaceZModBasis p r n hr (finProdFinEquiv (i, u)) =
      galoisFieldBasis p r hr u • polyMonomial p r n i := by
  simp [polySpaceZModBasis]

@[simp]
theorem polySpaceZModBasis_repr_finProdFinEquiv (p r n : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (f : PolySpace p r n) (i : Fin (n + 1)) (u : Fin r) :
    (polySpaceZModBasis p r n hr).repr f (finProdFinEquiv (i, u)) =
      (galoisFieldBasis p r hr).repr ((polyMonomialBasis p r n).repr f i) u := by
  simp [polySpaceZModBasis]

/-- Coordinate $\mathbb{F}_p$-linear equivalence
$V_n(p^r) \simeq_{\mathbb{F}_p} \mathbb{F}_p^{(n+1)r}$. -/
def polySpaceZModEquiv (p r n : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    PolySpace p r n ≃ₗ[ZMod p] (Fin ((n + 1) * r) → ZMod p) :=
  (polySpaceZModBasis p r n hr).equivFun

@[simp]
theorem polySpaceZModEquiv_apply (p r n : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (f : PolySpace p r n) (k : Fin ((n + 1) * r)) :
    polySpaceZModEquiv p r n hr f k = (polySpaceZModBasis p r n hr).repr f k := (rfl)

/-- Dimension of $V_n(p^r)$ over $\mathbb{F}_p$ for $r \ge 1$. -/
theorem finrank_zmod_polySpace (p r n : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    Module.finrank (ZMod p) (PolySpace p r n) = (n + 1) * r := by
  rw [Module.finrank_eq_card_basis (polySpaceZModBasis p r n hr), Fintype.card_fin]

end BasesAndDimension

section AlphaAndGamma

/-- The Weyl element $S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in \mathrm{SL}_2(p^r)$. -/
def sl2S (p r : ℕ) [Fact p.Prime] : SL2 p r :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩

@[simp]
theorem sl2S_coe (p r : ℕ) [Fact p.Prime] :
    (sl2S p r : Matrix (Fin 2) (Fin 2) (GaloisField p r)) = !![0, -1; 1, 0] := (rfl)

/-- The lower-triangular transvection $\begin{pmatrix} 1 & 0 \\ t & 1 \end{pmatrix}
\in \mathrm{SL}_2(p^r)$. -/
def sl2L (p r : ℕ) [Fact p.Prime] (t : GaloisField p r) : SL2 p r :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two_of]⟩

@[simp]
theorem sl2L_coe (p r : ℕ) [Fact p.Prime] (t : GaloisField p r) :
    (sl2L p r t : Matrix (Fin 2) (Fin 2) (GaloisField p r)) = !![1, 0; t, 1] := (rfl)

@[simp]
theorem sl2L_zero (p r : ℕ) [Fact p.Prime] : sl2L p r 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2L_coe]

theorem sl2L_inv (p r : ℕ) [Fact p.Prime] (t : GaloisField p r) :
    (sl2L p r t)⁻¹ = sl2L p r (-t) := by
  apply Subtype.ext; rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl2L_coe]

theorem sl2S_inv (p r : ℕ) [Fact p.Prime] :
    (sl2S p r)⁻¹ = sl2S p r * sl2S p r * sl2S p r := by
  apply Subtype.ext; rw [Matrix.SpecialLinearGroup.SL2_inv_expl,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl2S_coe]

/-- Induction principle on $\mathrm{SL}_2(p^r)$ using the Weyl element `sl2S` and lower-triangular
transvections `sl2L`. -/
theorem sl2_gen_induction (p r : ℕ) [Fact p.Prime] (P : SL2 p r → Prop)
    (hS : P (sl2S p r)) (hL : ∀ t : GaloisField p r, P (sl2L p r t))
    (hmul : ∀ A B, P A → P B → P (A * B)) (g : SL2 p r) : P g := by
  refine Matrix.SL2.transvection_induction P (fun i j hij c ↦ ?_) hmul g
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · have hu : Matrix.SpecialLinearGroup.transvection hij c =
        sl2S p r * sl2L p r (-c) * (sl2S p r)⁻¹ := by
      apply Subtype.ext; rw [Matrix.SpecialLinearGroup.transvection_coe,
        Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.SpecialLinearGroup.SL2_inv_expl]
      ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> simp [sl2S_coe, sl2L_coe]
    rw [hu, sl2S_inv]
    exact hmul _ _ (hmul _ _ hS (hL (-c))) (hmul _ _ (hmul _ _ hS hS) hS)
  · have hl : Matrix.SpecialLinearGroup.transvection hij c = sl2L p r c := by
      apply Subtype.ext; rw [Matrix.SpecialLinearGroup.transvection_coe]
      ext a b; fin_cases a <;> fin_cases b <;> simp [sl2L_coe]
    rw [hl]; exact hL c
  · exact absurd rfl hij

/-- Action of `sl2S` on monomial basis vectors $e_k$ of $V_n(p^r)$. -/
theorem polyRep_sl2S_monomial (p r n : ℕ) [Fact p.Prime] (k : Fin (n + 1)) :
    polyRep p r n (sl2S p r) (polyMonomial p r n k) =
      (-1 : GaloisField p r) ^ k.1 • polyMonomial p r n ⟨n - k.1, by omega⟩ := by
  apply Subtype.ext
  have hSinv : ((sl2S p r)⁻¹).1 = !![0, 1; -1, 0] := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    ext a b; fin_cases a <;> fin_cases b <;> simp [sl2S]
  rw [polyRep_apply_val, polyMonomial_val, map_mul, map_pow, map_pow,
    polyAlgHom_X_zero, polyAlgHom_X_one, hSinv]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, one_smul,
    zero_add, add_zero, SetLike.val_smul, polyMonomial_val, MvPolynomial.smul_eq_C_mul]
  rw [neg_pow, mul_pow, show n - (n - k.1) = k.1 by have := k.isLt; omega,
    ← MvPolynomial.C_pow]
  ring

/-- Action of `(sl2L p r t)⁻¹` on monomial basis vectors $e_k$ of $V_n(p^r)$. -/
theorem polyRep_sl2L_inv_monomial (p r n : ℕ) [Fact p.Prime] (t : GaloisField p r)
    (k : Fin (n + 1)) :
    polyRep p r n (sl2L p r t)⁻¹ (polyMonomial p r n k) =
      ∑ j : Fin (n + 1),
        ((Nat.choose k.1 j.1 : GaloisField p r) * t ^ (k.1 - j.1)) • polyMonomial p r n j := by
  apply Subtype.ext
  rw [polyRep_apply_val, polyMonomial_val, map_mul, map_pow, map_pow,
    polyAlgHom_X_zero, polyAlgHom_X_one, inv_inv]
  simp only [sl2L, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
    zero_smul, add_zero, MvPolynomial.smul_eq_C_mul, Submodule.coe_sum, SetLike.val_smul,
    polyMonomial_val]
  rw [add_comm (C t * X 0) (X 1), add_pow, Finset.mul_sum]; symm
  trans ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 ≤ k.1),
      C ((k.1.choose j.1 : GaloisField p r) * t ^ (k.1 - j.1)) * (X 0 ^ (n - j.1) * X 1 ^ j.1)
  · exact (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
      have hjk : ¬ j.1 ≤ k.1 := by simpa using hj
      simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hjk)]).symm
  · refine Finset.sum_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; have := k.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp hm)⟩, rfl⟩)
      fun j hj ↦ ?_
    have hjk : j.1 ≤ k.1 := (Finset.mem_filter.mp hj).2
    have hX : (X 0 : MvPolynomial (Fin 2) (GaloisField p r)) ^ (n - j.1) =
        X 0 ^ (n - k.1) * X 0 ^ (k.1 - j.1) := by
      rw [← pow_add, show n - k.1 + (k.1 - j.1) = n - j.1 by have := k.isLt; omega]
    rw [mul_pow, ← MvPolynomial.C_pow, MvPolynomial.C_mul, MvPolynomial.C_eq_natCast, hX]; ring

/-- Action of `sl2L p r t` on monomial basis vectors $e_k$ of $V_n(p^r)$. -/
theorem polyRep_sl2L_monomial (p r n : ℕ) [Fact p.Prime] (t : GaloisField p r)
    (k : Fin (n + 1)) :
    polyRep p r n (sl2L p r t) (polyMonomial p r n k) =
      ∑ j : Fin (n + 1),
        ((Nat.choose k.1 j.1 : GaloisField p r) * (-t) ^ (k.1 - j.1)) • polyMonomial p r n j := by
  have h := polyRep_sl2L_inv_monomial p r n (-t) k; rwa [sl2L_inv, neg_neg] at h

/-- The lower-triangular unipotent element $\alpha = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}
\in \mathrm{SL}_2(p^r)$ (`LiftingRepresentations.tex`, line 333). -/
def alphaSL (p r : ℕ) [Fact p.Prime] : SL2 p r := sl2L p r 1

@[simp]
theorem alphaSL_coe (p r : ℕ) [Fact p.Prime] :
    (alphaSL p r : Matrix (Fin 2) (Fin 2) (GaloisField p r)) = !![1, 0; 1, 1] := (rfl)

theorem alphaSL_inv_coe (p r : ℕ) [Fact p.Prime] :
    (((alphaSL p r)⁻¹ : SL2 p r) : Matrix (Fin 2) (Fin 2) (GaloisField p r)) = !![1, 0; -1, 1] := by
  rw [alphaSL, sl2L_inv]; rfl

theorem alphaSL_ne_one (p r : ℕ) [Fact p.Prime] : alphaSL p r ≠ 1 := fun h ↦ by
  have h10 := congrArg (fun g : SL2 p r ↦ g 1 0) h; simp at h10

theorem alphaSL_pow_coe (p r m : ℕ) [Fact p.Prime] :
    ((alphaSL p r ^ m : SL2 p r) : Matrix (Fin 2) (Fin 2) (GaloisField p r)) =
      !![1, 0; (m : GaloisField p r), 1] := by
  induction m with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ m ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, alphaSL_coe, Matrix.mul_fin_two]
    simp [Nat.cast_succ]

/-- $\alpha^p = 1$ in $\mathrm{SL}_2(p^r)$ (`LiftingRepresentations.tex`, line 333). -/
theorem alphaSL_pow_prime (p r : ℕ) [Fact p.Prime] : alphaSL p r ^ p = 1 := by
  ext i j; rw [alphaSL_pow_coe, CharP.cast_eq_zero, Matrix.SpecialLinearGroup.coe_one]
  fin_cases i <;> fin_cases j <;> simp

/-- Order of $\alpha$ in $\mathrm{SL}_2(p^r)$ is $p$. -/
theorem orderOf_alphaSL (p r : ℕ) [Fact p.Prime] : orderOf (alphaSL p r) = p :=
  orderOf_eq_prime (alphaSL_pow_prime p r) (alphaSL_ne_one p r)

/-- The diagonal toral element $\gamma = \begin{pmatrix} \lambda & 0 \\ 0 & \lambda^{-1}
\end{pmatrix} \in \mathrm{SL}_2(p^r)$ for $\lambda \in \mathbb{F}_{p^r}^\times$
(`LiftingRepresentations.tex`, line 333). -/
def gammaSL (p r : ℕ) [Fact p.Prime] (lam : (GaloisField p r)ˣ) : SL2 p r :=
  ⟨!![lam.1, 0; 0, (lam⁻¹).1], by simp [Matrix.det_fin_two_of]⟩

@[simp]
theorem gammaSL_coe (p r : ℕ) [Fact p.Prime] (lam : (GaloisField p r)ˣ) :
    (gammaSL p r lam : Matrix (Fin 2) (Fin 2) (GaloisField p r)) =
      !![lam.1, 0; 0, (lam⁻¹).1] := (rfl)

@[simp]
theorem gammaSL_inv (p r : ℕ) [Fact p.Prime] (lam : (GaloisField p r)ˣ) :
    (gammaSL p r lam)⁻¹ = gammaSL p r lam⁻¹ := by
  apply Subtype.ext; rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- $\alpha$ commutes with $\gamma \alpha \gamma^{-1}$ in $\mathrm{SL}_2(p^r)$
(`LiftingRepresentations.tex`, line 333). -/
theorem alphaSL_comm_conj_gammaSL (p r : ℕ) [Fact p.Prime] (lam : (GaloisField p r)ˣ) :
    Commute (alphaSL p r) (gammaSL p r lam * alphaSL p r * (gammaSL p r lam)⁻¹) := by
  rw [commute_iff_eq]; apply Subtype.ext; simp [Matrix.SpecialLinearGroup.coe_mul]; ring

/-- $\alpha^{-1}$ commutes with $\gamma^{-1} \alpha^{-1} \gamma$ in $\mathrm{SL}_2(p^r)$. -/
theorem alphaSL_inv_comm_conj_gammaSL_inv (p r : ℕ) [Fact p.Prime] (lam : (GaloisField p r)ˣ) :
    Commute (alphaSL p r)⁻¹ ((gammaSL p r lam)⁻¹ * (alphaSL p r)⁻¹ * gammaSL p r lam) := by
  simpa [mul_assoc, gammaSL_inv] using (alphaSL_comm_conj_gammaSL p r lam⁻¹).inv_left.inv_right

/-- Action of $\alpha^{-1}$ on the monomial basis $e_k = x^{n-k} y^k$ of $V_n(p^r)$
(`LiftingRepresentations.tex`, lines 333--335). -/
theorem polyRep_alphaSL_inv_monomial (p r n : ℕ) [Fact p.Prime] (k : Fin (n + 1)) :
    polyRep p r n (alphaSL p r)⁻¹ (polyMonomial p r n k) =
      ∑ j : Fin (n + 1), (Nat.choose k.1 j.1 : GaloisField p r) • polyMonomial p r n j := by
  simpa [alphaSL] using polyRep_sl2L_inv_monomial p r n (1 : GaloisField p r) k

/-- Action of $\gamma^{-1}$ on the monomial basis $e_k = x^{n-k} y^k$ of $V_n(p^r)$
(`LiftingRepresentations.tex`, lines 335--336). -/
theorem polyRep_gammaSL_inv_monomial (p r n : ℕ) [Fact p.Prime]
    (lam : (GaloisField p r)ˣ) (k : Fin (n + 1)) :
    polyRep p r n (gammaSL p r lam)⁻¹ (polyMonomial p r n k) =
      ((lam ^ ((n : ℤ) - 2 * (k.1 : ℤ)) : (GaloisField p r)ˣ) : GaloisField p r) •
        polyMonomial p r n k := by
  apply Subtype.ext
  rw [polyRep_apply_val, polyMonomial_val, map_mul, map_pow, map_pow,
    polyAlgHom_X_zero, polyAlgHom_X_one, inv_inv, gammaSL_coe]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero,
    zero_add, SetLike.val_smul, polyMonomial_val, MvPolynomial.smul_eq_C_mul]
  rw [mul_pow, mul_pow, ← MvPolynomial.C_pow, ← MvPolynomial.C_pow]
  have hkn : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
  have hexp : ((lam ^ ((n : ℤ) - 2 * (k.1 : ℤ)) : (GaloisField p r)ˣ) : GaloisField p r) =
      lam.1 ^ (n - k.1) * (lam⁻¹).1 ^ k.1 := by
    rw [show (n : ℤ) - 2 * (k.1 : ℤ) = ((n - k.1 : ℕ) : ℤ) + -(k.1 : ℤ) by omega,
      zpow_add, zpow_natCast, zpow_neg, zpow_natCast, Units.val_mul,
      Units.val_pow_eq_pow_val, ← inv_pow, Units.val_pow_eq_pow_val]
  rw [hexp, MvPolynomial.C_mul]; ring

/-- The transpose of left multiplication $x \mapsto a x$ on $\mathbb{F}_{p^r}$ in the basis
`galoisFieldBasis`, forming a ring homomorphism $\mathbb{F}_{p^r} \to M_r(\mathbb{F}_p)$. -/
def fieldMulMatrixHom (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    GaloisField p r →+* Matrix (Fin r) (Fin r) (ZMod p) where
  toFun a :=
    (LinearMap.toMatrix (galoisFieldBasis p r hr) (galoisFieldBasis p r hr)
      (LinearMap.mulLeft (ZMod p) a))ᵀ
  map_one' := by
    rw [show LinearMap.mulLeft (ZMod p) (1 : GaloisField p r) = LinearMap.id from by ext x; simp,
      LinearMap.toMatrix_id, Matrix.transpose_one]
  map_mul' a b := by
    have hm : LinearMap.mulLeft (ZMod p) (a * b) =
        (LinearMap.mulLeft (ZMod p) b).comp (LinearMap.mulLeft (ZMod p) a) := by
      ext x; simp [mul_left_comm]
    rw [hm, LinearMap.toMatrix_comp _ (galoisFieldBasis p r hr) _, Matrix.transpose_mul]
  map_zero' := by
    rw [show LinearMap.mulLeft (ZMod p) (0 : GaloisField p r) = 0 from by ext x; simp,
      map_zero, Matrix.transpose_zero]
  map_add' a b := by
    have ha : LinearMap.mulLeft (ZMod p) (a + b) =
        LinearMap.mulLeft (ZMod p) a + LinearMap.mulLeft (ZMod p) b := by ext x; simp [add_mul]
    rw [ha, map_add, Matrix.transpose_add]

@[simp]
theorem fieldMulMatrixHom_apply (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (a : GaloisField p r) (u v : Fin r) :
    fieldMulMatrixHom p r hr a u v =
      (galoisFieldBasis p r hr).repr (a * galoisFieldBasis p r hr u) v := by
  change ((LinearMap.toMatrix (galoisFieldBasis p r hr) (galoisFieldBasis p r hr)
    (LinearMap.mulLeft (ZMod p) a))ᵀ) u v = _
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]

theorem fieldMulMatrixHom_injective (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    Function.Injective (fieldMulMatrixHom p r hr) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact RingHom.injective (fieldMulMatrixHom p r hr)

/-- Embedding $\mathbb{F}_{p^r}^\times \to \mathrm{GL}_r(\mathbb{F}_p)$ induced by
`fieldMulMatrixHom`. -/
def fieldMulMatrixGL (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (lam : (GaloisField p r)ˣ) : Matrix.GeneralLinearGroup (Fin r) (ZMod p) :=
  Units.map (fieldMulMatrixHom p r hr).toMonoidHom lam

@[simp]
theorem fieldMulMatrixGL_coe (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) (lam : (GaloisField p r)ˣ) :
    (fieldMulMatrixGL p r hr lam : Matrix (Fin r) (Fin r) (ZMod p)) =
      fieldMulMatrixHom p r hr lam.1 := (rfl)

theorem orderOf_fieldMulMatrixGL (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (lam : (GaloisField p r)ˣ) :
    orderOf (fieldMulMatrixGL p r hr lam) = orderOf lam :=
  orderOf_injective (Units.map (fieldMulMatrixHom p r hr).toMonoidHom)
    (Units.map_injective (fieldMulMatrixHom_injective p r hr)) lam

/-- Existence of a primitive element $\lambda \in \mathbb{F}_{p^r}^\times$ whose image
$\overline{C} \in \mathrm{GL}_r(\mathbb{F}_p)$ has order $p^r - 1$
(`LiftingRepresentations.tex`, lines 333, 337). -/
theorem exists_primitive_fieldMulMatrixGL (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r) :
    ∃ lam : (GaloisField p r)ˣ,
      orderOf lam = p ^ r - 1 ∧ orderOf (fieldMulMatrixGL p r hr lam) = p ^ r - 1 := by
  classical
  have : Fintype (GaloisField p r) := Fintype.ofFinite (GaloisField p r)
  obtain ⟨lam, hlam⟩ := IsCyclic.exists_generator (α := (GaloisField p r)ˣ)
  have hord : orderOf lam = p ^ r - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hlam, Nat.card_eq_fintype_card,
      Fintype.card_units, Fintype.card_eq_nat_card, GaloisField.card p r (Nat.ne_zero_of_lt hr)]
  exact ⟨lam, hord, (orderOf_fieldMulMatrixGL p r hr lam).trans hord⟩

/-- Transpose of the $\mathbb{F}_p$-matrix of $\alpha^{-1}$ on $V_n(p^r)$ is the $r \times r$
block Pascal matrix (`LiftingRepresentations.tex`, lines 333--335). -/
theorem polyRepFp_alphaSL_inv_toMatrix_transpose (p r n : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (i j : Fin (n + 1)) (u v : Fin r) :
    ((LinearMap.toMatrix (polySpaceZModBasis p r n hr) (polySpaceZModBasis p r n hr)
      (polyRepFp p r n (alphaSL p r)⁻¹))ᵀ)
      (finProdFinEquiv (i, u)) (finProdFinEquiv (j, v)) =
      if u = v then (Nat.choose i.1 j.1 : ZMod p) else 0 := by
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, polySpaceZModBasis_apply_finProdFinEquiv,
    polyRepFp_apply, map_smul, polyRep_alphaSL_inv_monomial,
    polySpaceZModBasis_repr_finProdFinEquiv, map_smul, Finsupp.smul_apply, map_sum]
  have hsum : (∑ x : Fin (n + 1), (polyMonomialBasis p r n).repr
      ((Nat.choose i.1 x.1 : GaloisField p r) • polyMonomial p r n x)) j =
      (Nat.choose i.1 j.1 : GaloisField p r) := by
    change (Finsupp.applyAddHom j) _ = _; rw [map_sum]
    simp only [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, ← polyMonomialBasis_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum, smul_eq_mul, mul_comm, show (Nat.choose i.1 j.1 : GaloisField p r) =
      algebraMap (ZMod p) (GaloisField p r) (Nat.choose i.1 j.1 : ZMod p) by simp,
    ← Algebra.smul_def, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul]
  by_cases huv : u = v <;> simp [huv]

/-- Transpose of the $\mathbb{F}_p$-matrix of $\gamma^{-1}$ on $V_n(p^r)$ is the block-diagonal
matrix $\mathrm{diag}(\overline{C}^n, \overline{C}^{n-2}, \dots, \overline{C}^{-n})$
(`LiftingRepresentations.tex`, lines 335--336). -/
theorem polyRepFp_gammaSL_inv_toMatrix_transpose (p r n : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (lam : (GaloisField p r)ˣ) (i j : Fin (n + 1)) (u v : Fin r) :
    ((LinearMap.toMatrix (polySpaceZModBasis p r n hr) (polySpaceZModBasis p r n hr)
      (polyRepFp p r n (gammaSL p r lam)⁻¹))ᵀ)
      (finProdFinEquiv (i, u)) (finProdFinEquiv (j, v)) =
      if i = j then
        ((fieldMulMatrixGL p r hr lam ^ ((n : ℤ) - 2 * (i.1 : ℤ)) :
          Matrix.GeneralLinearGroup (Fin r) (ZMod p)) : Matrix (Fin r) (Fin r) (ZMod p)) u v
      else 0 := by
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, polySpaceZModBasis_apply_finProdFinEquiv,
    polyRepFp_apply, map_smul, polyRep_gammaSL_inv_monomial,
    polySpaceZModBasis_repr_finProdFinEquiv, smul_smul, mul_comm (galoisFieldBasis p r hr u),
    ← polyMonomialBasis_apply, LinearEquiv.map_smul, Finsupp.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have hm := map_zpow (Units.map (fieldMulMatrixHom p r hr).toMonoidHom)
      lam ((n : ℤ) - 2 * (i.1 : ℤ))
    have hpow : ((fieldMulMatrixGL p r hr lam ^ ((n : ℤ) - 2 * (i.1 : ℤ)) :
        Matrix.GeneralLinearGroup (Fin r) (ZMod p)) : Matrix (Fin r) (Fin r) (ZMod p)) =
        fieldMulMatrixHom p r hr
          ((lam ^ ((n : ℤ) - 2 * (i.1 : ℤ)) : (GaloisField p r)ˣ) : GaloisField p r) := by
      change (Units.map (fieldMulMatrixHom p r hr).toMonoidHom lam ^
        ((n : ℤ) - 2 * (i.1 : ℤ)) : Matrix.GeneralLinearGroup (Fin r) (ZMod p)).1 = _
      rw [← hm]; rfl
    simp [hpow, fieldMulMatrixHom_apply]
  · simp [hij]

end AlphaAndGamma

end

end Papers.arxiv_2411_16379
