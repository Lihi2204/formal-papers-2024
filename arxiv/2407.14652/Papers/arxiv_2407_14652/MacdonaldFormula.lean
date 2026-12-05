module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritra Bhattacharya, "The monomial
   expansion formula for Hall-Littlewood $P$-polynomials", arXiv:2407.14652,
   https://arxiv.org/abs/2407.14652. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14652.KlostermannRecursions
public import Papers.arxiv_2407_14652.PsiRecursions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 7 Recursions for $\widetilde{\psi}_T$, Equality $\widetilde{\psi}_T = \psi_T$, and
Macdonald's Formula

This module formalizes Section 7 and Theorem 4.3 (`ThMacformula`) of `arXiv:2407.14652`:
the rational projection $\widetilde{\psi}_T \in \mathbb{Z}(t^{\pm 1})$ defined by
$\widetilde{\psi}_T \mathbf{1}_0 = \frac{1}{W_\lambda(t)} \Psi_T \mathbf{1}_0$,
the Hall--Littlewood expansion $P_\lambda(t) = \sum_{T \in B(\lambda)} \widetilde{\psi}_T X^T$,
the projected $r$-column sign-change recursion, the main factorization and two-column recursion
theorem for $\widetilde{\psi}_T$, the non-multiplicativity counterexample for $\Psi_T$ at $n = 3$,
the equality $\widetilde{\psi}_T = \psi_T$ (and consequent integrality
$\widetilde{\psi}_T \in \mathbb{Z}[t]$), and Macdonald's monomial expansion formula for
Hall--Littlewood $P$-polynomials both in the affine Hecke algebra Laurent ring and directly on
canonical `TauCeti.hallLittlewoodP` summed over `TauCeti.BoundedSSYT`.

## Main declarations

* `Papers.arxiv_2407_14652.toRatT`, `polyToLaurentZ`, `polyToRatT`, `finToRatFin`, `tildePsi`,
  `tildePsi_mul_WLambda_eq_indexChar`, `tildePsi_smul_oneZero_rat`, `tildePsi_nil`,
  `tildePsi_singleton`, `tildePsi_hwTableau`, `tildePsi_cons_hwTableau`:
  canonical ring embeddings into `RatT`, the rational coefficient $\widetilde{\psi}_T$, its
  defining symmetrizer identity, and highest-weight evaluations.
* `Papers.arxiv_2407_14652.hallLittlewoodP_aha_eq_sum_tildePsi`, `tildePsi_rec_rcols`:
  monomial expansion of $P_\lambda(t)$ in terms of $\widetilde{\psi}_T$ and the projected
  $r$-column recursion.
* `Papers.arxiv_2407_14652.tildePsi_eq_zero_of_not_ssyt`, `tildePsi_twoCol_of_not_ssyt`,
  `tildePsi_twoCol_hwCol`, `tildePsi_twoCol_rec`, `tildePsi_eq_prod_twoCol`,
  `theorem_tildepsimainthm`:
  vanishing on non-semistandard pairs, highest-weight normalization, two-column recursion, and
  adjacent-column product factorization $\widetilde{\psi}_T = \prod_{j} \widetilde{\psi}_{C_{j+1}
  \otimes C_j}$ via the double induction of Section 7.
* `Papers.arxiv_2407_14652.remark_Psi_not_multiplicative`:
  explicit $n = 3$ counterexample showing that $\Psi_T$ does not factor as a product of
  adjacent-column elements.
* `Papers.arxiv_2407_14652.tildePsi_eq_psiFilling`, `tildePsi_mem_range_polyToRatT`:
  equality $\widetilde{\psi}_T = \psi_T$ for all partition-shaped fillings and polynomial
  integrality $\widetilde{\psi}_T \in \mathbb{Z}[t]$.
* `Papers.arxiv_2407_14652.macdonald_formula_aha`, `macdonald_formula_hallLittlewoodP_poly`,
  `macdonald_formula_hallLittlewoodP`, `macdonald_formula_hallLittlewoodP_weight`:
  Macdonald's monomial expansion formula for Hall--Littlewood $P$-polynomials in `LaurentX n` and
  for canonical `TauCeti.hallLittlewoodP R n μ t` over every commutative ring `R`.
* `Papers.arxiv_2407_14652.example_hallLittlewoodP_n3_210_coeff_111`:
  concrete evaluation at $n = 3$, $\lambda = (2, 1, 0)$ verifying that the coefficient of
  $X_0 X_1 X_2$ in `TauCeti.hallLittlewoodP (Polynomial ℤ) 3 μ Polynomial.X` equals
  $(1 - t) + (1 - t^2)$.

## Source correspondence

Compiled source: `Klostermann_arxiv.tex` (`arXiv:2407.14652`):

* `\label{ThMacformula}` (§4.3): `macdonald_formula_aha`, `macdonald_formula_hallLittlewoodP_poly`,
  `macdonald_formula_hallLittlewoodP`, `macdonald_formula_hallLittlewoodP_weight`,
  `example_hallLittlewoodP_n3_210_coeff_111`.
* §7 (defining equation, Hall--Littlewood expansion): `tildePsi`,
  `tildePsi_mul_WLambda_eq_indexChar`, `tildePsi_smul_oneZero_rat`,
  `hallLittlewoodP_aha_eq_sum_tildePsi`, `tildePsi_rec_rcols`.
* `\label{tildepsimainthm}`, `\label{eq:tildepsirec2cols}` (§7):
  `tildePsi_twoCol_of_not_ssyt`, `tildePsi_twoCol_hwCol`, `tildePsi_twoCol_rec`,
  `tildePsi_eq_prod_twoCol`, `theorem_tildepsimainthm`.
* Remark (§7, non-multiplicativity of $\Psi_T$): `remark_Psi_not_multiplicative`.
* `\label{tildepsi=psi}` (§7): `tildePsi_eq_psiFilling`, `tildePsi_mem_range_polyToRatT`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14652

open TauCeti TauCeti.BraidGroup

/-! ### Canonical embeddings and definition of $\widetilde{\psi}_T$ -/

section TildePsiDef

/-- The canonical ring embedding $\mathbb{Z}[t^{\pm 1}] \hookrightarrow \mathbb{Z}(t^{\pm 1})$. -/
noncomputable def toRatT : LaurentZ →+* RatT :=
  algebraMap LaurentZ RatT

theorem toRatT_def : toRatT = algebraMap LaurentZ RatT := (rfl)

/-- `toRatT` is injective. -/
theorem toRatT_injective : Function.Injective toRatT :=
  IsFractionRing.injective LaurentZ RatT

/-- The canonical ring embedding $\mathbb{Z}[t] \hookrightarrow \mathbb{Z}[t^{\pm 1}]$. -/
noncomputable def polyToLaurentZ : Polynomial ℤ →+* LaurentZ :=
  Polynomial.toLaurent

theorem polyToLaurentZ_def : polyToLaurentZ = Polynomial.toLaurent := (rfl)

@[simp]
theorem polyToLaurentZ_X : polyToLaurentZ Polynomial.X = tParam := by
  rw [polyToLaurentZ_def, tParam_def, Polynomial.toLaurent_X]

/-- `polyToLaurentZ` is injective. -/
theorem polyToLaurentZ_injective : Function.Injective polyToLaurentZ :=
  Polynomial.toLaurent_injective

/-- The canonical ring embedding $\mathbb{Z}[t] \hookrightarrow \mathbb{Z}(t^{\pm 1})$. -/
noncomputable def polyToRatT : Polynomial ℤ →+* RatT :=
  toRatT.comp polyToLaurentZ

theorem polyToRatT_def : polyToRatT = toRatT.comp polyToLaurentZ := (rfl)

@[simp]
theorem polyToRatT_X : polyToRatT Polynomial.X = toRatT tParam := by
  rw [polyToRatT_def, RingHom.comp_apply, polyToLaurentZ_X]

/-- `polyToRatT` is injective. -/
theorem polyToRatT_injective : Function.Injective polyToRatT :=
  toRatT_injective.comp polyToLaurentZ_injective

/-- Base change of the finite Hecke algebra `Hfin n` from $\mathbb{Z}[t^{\pm 1}]$ to
$\mathbb{Z}(t^{\pm 1})$. -/
noncomputable def finToRatFin (n : ℕ) : Hfin n →+* HeckeAlgebra.FiniteGL RatT tUnitRat n :=
  let _ : Algebra LaurentZ (HeckeAlgebra.FiniteGL RatT tUnitRat n) :=
    Algebra.compHom _ toRatT
  (HeckeAlgebra.FiniteGL.lift (R := LaurentZ) (t := tUnit)
    (fun i : Fin (n - 1) ↦ HeckeAlgebra.FiniteGL.T tUnitRat i)
    (fun i ↦ by
      rw [HeckeAlgebra.FiniteGL.T_mul_self]
      have hsmul : ∀ (c : LaurentZ) (x : HeckeAlgebra.FiniteGL RatT tUnitRat n),
          c • x = toRatT c • x := fun c x ↦ by
        rw [Algebra.smul_def, Algebra.smul_def]
        rfl
      rw [hsmul, map_sub, map_one, val_tUnit, val_tUnitRat]
      rfl)
    (fun h ↦ HeckeAlgebra.FiniteGL.T_braid (Or.inl h))
    (fun h ↦ HeckeAlgebra.FiniteGL.commute_T (Or.inl h))).toRingHom

/-- `finToRatFin n` sends each finite Hecke generator $T_i$ to $T_i$ over
$\mathbb{Z}(t^{\pm 1})$. -/
@[simp]
theorem finToRatFin_T {n : ℕ} (i : Fin (n - 1)) :
    finToRatFin n (HeckeAlgebra.FiniteGL.T tUnit i) = HeckeAlgebra.FiniteGL.T tUnitRat i := by
  let _ : Algebra LaurentZ (HeckeAlgebra.FiniteGL RatT tUnitRat n) :=
    Algebra.compHom _ toRatT
  exact HeckeAlgebra.FiniteGL.lift_T (R := LaurentZ) (t := tUnit) _ _ _ _ i

/-- `finToRatFin n` is semilinear with respect to `toRatT`. -/
theorem finToRatFin_smul {n : ℕ} (c : LaurentZ) (h : Hfin n) :
    finToRatFin n (c • h) = toRatT c • finToRatFin n h := by
  let _ : Algebra LaurentZ (HeckeAlgebra.FiniteGL RatT tUnitRat n) :=
    Algebra.compHom _ toRatT
  change (HeckeAlgebra.FiniteGL.lift (R := LaurentZ) (t := tUnit) _ _ _ _) (c • h) = _
  rw [map_smul]
  rw [Algebra.smul_def, Algebra.smul_def]
  rfl

/-- `finToRatFin n` sends each Matsumoto basis element $T_w$ to $T_w$ over $\mathbb{Z}(t^{\pm 1})$.
-/
theorem finToRatFin_Tw {n : ℕ} (w : Equiv.Perm (Fin n)) :
    finToRatFin n (HeckeAlgebra.FiniteGL.Tw tUnit w) = HeckeAlgebra.FiniteGL.Tw tUnitRat w := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [HeckeAlgebra.FiniteGL.Tw_wordProd hω, HeckeAlgebra.FiniteGL.Tw_wordProd hω, map_list_prod,
    List.map_map]
  congr 1
  exact List.map_congr_left fun i _ ↦ finToRatFin_T i

/-- `finToRatFin n` maps the finite Hecke symmetrizer $\mathbf{1}_0$ to $\mathbf{1}_0$ over
$\mathbb{Z}(t^{\pm 1})$. -/
theorem finToRatFin_oneZeroFin (n : ℕ) :
    finToRatFin n (oneZeroFin n) = HeckeAlgebra.FiniteGL.oneZero tUnitRat n := by
  classical
  rw [oneZeroFin_def, HeckeAlgebra.FiniteGL.oneZero_eq_parabolicSymm_univ,
    HeckeAlgebra.FiniteGL.oneZero_eq_parabolicSymm_univ,
    HeckeAlgebra.FiniteGL.parabolicSymm_eq_sum, HeckeAlgebra.FiniteGL.parabolicSymm_eq_sum,
    map_sum]
  exact Finset.sum_congr rfl fun w _ ↦ finToRatFin_Tw w.1

/-- `toRatT (WLambda lam)` is nonzero in `RatT`. -/
theorem toRatT_WLambda_ne_zero {n : ℕ} (lam : Fin n → ℤ) : toRatT (WLambda lam) ≠ 0 := by
  intro h
  exact WLambda_ne_zero lam (toRatT_injective (by simpa [map_zero] using h))

/-- The rational scalar $\widetilde{\psi}_T \in \mathbb{Z}(t^{\pm 1})$ associated to a column-strict
filling $T$, defined by $\widetilde{\psi}_T = \mathrm{ind}(\Psi_T) / W_\lambda(t)$ where
$\lambda = \mathrm{fillingShape}(T)$, so that
$\widetilde{\psi}_T \mathbf{1}_0 = \frac{1}{W_\lambda(t)} \Psi_T \mathbf{1}_0$. -/
noncomputable def tildePsi {n : ℕ} (T : List (Finset (Fin n))) : RatT :=
  toRatT (HeckeAlgebra.FiniteGL.indexChar tUnit n (PsiFin T)) /
    toRatT (WLambda (weightToInt (fillingShape T)))

theorem tildePsi_def {n : ℕ} (T : List (Finset (Fin n))) :
    tildePsi T =
      toRatT (HeckeAlgebra.FiniteGL.indexChar tUnit n (PsiFin T)) /
        toRatT (WLambda (weightToInt (fillingShape T))) := (rfl)

/-- Clearing the denominator in `tildePsi`:
$\widetilde{\psi}_T \cdot W_{\mathrm{shape}(T)}(t) = \mathrm{ind}(\Psi_T)$ in `RatT`. -/
theorem tildePsi_mul_WLambda_eq_indexChar {n : ℕ} (T : List (Finset (Fin n))) :
    tildePsi T * toRatT (WLambda (weightToInt (fillingShape T))) =
      toRatT (HeckeAlgebra.FiniteGL.indexChar tUnit n (PsiFin T)) :=
  div_mul_cancel₀ _ (toRatT_WLambda_ne_zero _)

/-- Action of `PsiFin T` on `oneZeroFin n` via the index character. -/
theorem PsiFin_mul_oneZeroFin_eq_indexChar {n : ℕ} (T : List (Finset (Fin n))) :
    PsiFin T * oneZeroFin n =
      HeckeAlgebra.FiniteGL.indexChar tUnit n (PsiFin T) • oneZeroFin n := by
  rw [oneZeroFin_def]
  exact HeckeAlgebra.FiniteGL.mul_oneZero_eq_indexChar_smul (PsiFin T)

/-- Action of `Psi T` on `oneZeroH n` via the index character. -/
theorem Psi_mul_oneZeroH_eq_indexChar {n : ℕ} (T : List (Finset (Fin n))) :
    Psi T * oneZeroH n =
      HeckeAlgebra.FiniteGL.indexChar tUnit n (PsiFin T) • oneZeroH n := by
  rw [Psi_def, ← ofFinite_oneZeroFin, ← map_mul, PsiFin_mul_oneZeroFin_eq_indexChar, map_smul]

/-- Defining symmetrizer relation for $\widetilde{\psi}_T$ over $\mathbb{Z}(t^{\pm 1})$:
$\widetilde{\psi}_T \mathbf{1}_0 = \frac{1}{W_\lambda(t)} \Psi_T \mathbf{1}_0$. -/
theorem tildePsi_smul_oneZero_rat {n : ℕ} (T : List (Finset (Fin n))) :
    tildePsi T • HeckeAlgebra.FiniteGL.oneZero tUnitRat n =
      (toRatT (WLambda (weightToInt (fillingShape T))))⁻¹ •
        (finToRatFin n (PsiFin T) * HeckeAlgebra.FiniteGL.oneZero tUnitRat n) := by
  rw [← finToRatFin_oneZeroFin, ← map_mul, PsiFin_mul_oneZeroFin_eq_indexChar,
    finToRatFin_smul, smul_smul, inv_mul_eq_div, ← tildePsi_def]

private lemma indexChar_t_smul_invT {n : ℕ} (j : Fin (n - 1)) :
    HeckeAlgebra.FiniteGL.indexChar tUnit n
      (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) = 1 := by
  have h1 : HeckeAlgebra.FiniteGL.T tUnit j *
      (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n) = 1 := by
    rw [← HeckeAlgebra.FiniteGL.val_unitT, Units.mul_inv]
  have h2 := congrArg (HeckeAlgebra.FiniteGL.indexChar tUnit n) h1
  rw [map_mul, map_one, HeckeAlgebra.FiniteGL.indexChar_T, val_tUnit] at h2
  rw [map_smul, smul_eq_mul, h2]

private lemma indexChar_t_pow_invTwInv {n : ℕ} (w : Equiv.Perm (Fin n)) :
    HeckeAlgebra.FiniteGL.indexChar tUnit n
      (tParam ^ (permCoxeterSystem n).length w •
        HeckeAlgebra.FiniteGL.invTwInv tUnit w) = 1 := by
  have h1 : HeckeAlgebra.FiniteGL.Tw tUnit w⁻¹ *
      HeckeAlgebra.FiniteGL.invTwInv tUnit w = 1 := by
    rw [HeckeAlgebra.FiniteGL.invTwInv_def, ← HeckeAlgebra.FiniteGL.coe_unitTw, Units.mul_inv]
  have h2 := congrArg (HeckeAlgebra.FiniteGL.indexChar tUnit n) h1
  rw [map_mul, map_one, HeckeAlgebra.FiniteGL.indexChar_Tw, val_tUnit,
    (permCoxeterSystem n).length_inv] at h2
  rw [map_smul, smul_eq_mul, h2]

private lemma indexChar_oneLambdaFin {n : ℕ} (lam : Fin n → ℤ) :
    HeckeAlgebra.FiniteGL.indexChar tUnit n (oneLambdaFin lam) = WLambda lam := by
  classical
  rw [oneLambdaFin_eq_sum, WLambda_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [HeckeAlgebra.FiniteGL.indexChar_Tw, val_tUnit]

private lemma fillingShape_eq_of_map_card_eq {n : ℕ} {T₁ T₂ : List (Finset (Fin n))}
    (h : T₁.map Finset.card = T₂.map Finset.card) :
    fillingShape T₁ = fillingShape T₂ := by
  induction T₁ generalizing T₂ with
  | nil =>
    cases T₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons C₁ S₁ ih =>
    cases T₂ with
    | nil => simp at h
    | cons C₂ S₂ =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [fillingShape_cons, fillingShape_cons, h.1, ih h.2]

private lemma mapLaurentRingHom_smul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (c : R) (x : AddMonoidAlgebra R (Fin n → ℤ)) :
    HeckeAlgebra.mapLaurentRingHom φ n (c • x) = φ c • HeckeAlgebra.mapLaurentRingHom φ n x := by
  induction x using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add μ a g _ _ ih =>
    rw [smul_add, map_add, map_add, smul_add, ih, AddMonoidAlgebra.smul_single,
      HeckeAlgebra.mapLaurentRingHom_single, HeckeAlgebra.mapLaurentRingHom_single,
      AddMonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul, map_mul]

private lemma mapLaurentRingHom_injective {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S}
    (hφ : Function.Injective φ) (n : ℕ) :
    Function.Injective (HeckeAlgebra.mapLaurentRingHom φ n) := by
  have hcoeff : ∀ (x : AddMonoidAlgebra R (Fin n → ℤ)) (μ : Fin n → ℤ),
      (HeckeAlgebra.mapLaurentRingHom φ n x).coeff μ = φ (x.coeff μ) := by
    intro x μ
    induction x using AddMonoidAlgebra.induction with
    | zero => simp
    | single_add ν a g _ _ ih =>
      rw [map_add, HeckeAlgebra.mapLaurentRingHom_single, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, map_add, ih,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        Finsupp.single_apply]
      split_ifs <;> simp
  intro x y hxy
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun μ ↦ hφ ?_)
  rw [← hcoeff x μ, ← hcoeff y μ, hxy]

/-- On the empty filling, $\widetilde{\psi}_{[]} = 1$. -/
@[simp]
theorem tildePsi_nil {n : ℕ} : tildePsi ([] : List (Finset (Fin n))) = 1 := by
  rw [tildePsi_def, fillingShape_nil, weightToInt_zero, PsiFin_nil_eq_oneZeroFin,
    ← oneLambdaFin_zero, indexChar_oneLambdaFin, div_self (toRatT_WLambda_ne_zero 0)]

/-- For every dominant weight $\lambda \in \mathbb{N}^n$, $\widetilde{\psi}_{T^0_\lambda} = 1$. -/
theorem tildePsi_hwTableau {n : ℕ} (lam : Fin n → ℕ) (hlam : Antitone lam) :
    tildePsi (hwTableau lam hlam) = 1 := by
  rw [tildePsi_def, PsiFin_hwTableau lam hlam, fillingShape_hwTableau lam hlam,
    indexChar_oneLambdaFin, div_self (toRatT_WLambda_ne_zero _)]

/-- For any column $F$ of length $\ell \ge \ell(\mu)$ prepended to a highest-weight tableau
$T^0_\mu$ such that $F \otimes T^0_\mu$ is semistandard,
$\widetilde{\psi}_{F \otimes T^0_\mu} = 1$. -/
theorem tildePsi_cons_hwTableau {n ℓ : ℕ} {mu : Fin n → ℕ} (hmu : Antitone mu)
    (hlen : weightLen mu ≤ ℓ) (hℓ : ℓ ≤ n) {F : Finset (Fin n)} (hF : F.card = ℓ)
    (hssyt : IsSemistandard (F :: hwTableau mu hmu)) :
    tildePsi (F :: hwTableau mu hmu) = 1 := by
  rw [tildePsi_def, PsiFin_cons_hwTableau hmu hlen hℓ hF hssyt, map_mul,
    indexChar_t_pow_invTwInv, one_mul, indexChar_oneLambdaFin,
    fillingShape_cons, fillingShape_hwTableau, hF, weightToInt_add, weightToInt_fundWeightNat,
    div_self (toRatT_WLambda_ne_zero _)]

/-- For any single column $C$, $\widetilde{\psi}_{[C]} = 1$. -/
@[simp]
theorem tildePsi_singleton {n : ℕ} (C : Finset (Fin n)) : tildePsi [C] = 1 := by
  have h0 : Antitone (0 : Fin n → ℕ) := fun _ _ _ ↦ le_rfl
  have h := tildePsi_cons_hwTableau (n := n) (ℓ := C.card) h0
    (by simp) (by simpa using Finset.card_le_univ C) rfl
    (by rw [hwTableau_zero]; exact isSemistandard_singleton C)
  simpa only [hwTableau_zero] using h

/-- **Hall--Littlewood expansion in terms of $\widetilde{\psi}_T$**: for every dominant nonnegative
weight $\lambda \in (\mathbb{Z}_{\ge 0}^n)_+$,
$P_\lambda(t) = \sum_{T \in B(\lambda)} \widetilde{\psi}_T X^T$ in
$\mathbb{Z}(t^{\pm 1})[X_1^{\pm 1}, \dots, X_n^{\pm 1}]$. -/
theorem hallLittlewoodP_aha_eq_sum_tildePsi {n : ℕ} (lam : Fin n → ℕ) (hlam : Antitone lam) :
    HeckeAlgebra.mapLaurentRingHom toRatT n (hallLittlewoodP_aha (weightToInt lam)) =
      ∑ T : {T : List (Finset (Fin n)) //
          T.map Finset.card = colLensOfWeight lam hlam ∧ IsSemistandard T},
        tildePsi T.1 • AddMonoidAlgebra.single (fillingContentInt T.1) (1 : RatT) := by
  have hlamZ : Antitone (weightToInt lam) := fun _ _ hij ↦ by
    rw [weightToInt_apply, weightToInt_apply]
    exact Int.ofNat_le.mpr (hlam hij)
  have hmul :
      WLambda (weightToInt lam) • hallLittlewoodP_aha (weightToInt lam) =
        ∑ T : {T : List (Finset (Fin n)) //
            T.map Finset.card = colLensOfWeight lam hlam ∧ IsSemistandard T},
          AddMonoidAlgebra.single (fillingContentInt T.1)
            (HeckeAlgebra.FiniteGL.indexChar tUnit n (PsiFin T.1)) := by
    refine HeckeAlgebra.AffineGL.ofLaurent_mul_oneZero_injective (t := tUnit) ?_
    dsimp only
    rw [map_smul, smul_mul_assoc, ← oneZeroH_def,
      WLambda_smul_hallLittlewoodP_aha_mul_oneZero (weightToInt lam) hlamZ,
      oneZero_mul_Xpow_eq_sum_Psi lam hlam, Finset.sum_mul, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [mul_assoc, Psi_mul_oneZeroH_eq_indexChar, mul_smul_comm,
      ← HeckeAlgebra.AffineGL.ofLaurent_single_one, ← smul_mul_assoc, ← map_smul,
      AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hrat := congrArg (HeckeAlgebra.mapLaurentRingHom toRatT n) hmul
  rw [mapLaurentRingHom_smul, map_sum] at hrat
  have hW : toRatT (WLambda (weightToInt lam)) ≠ 0 := toRatT_WLambda_ne_zero _
  have hrhs :
      (∑ T : {T : List (Finset (Fin n)) //
          T.map Finset.card = colLensOfWeight lam hlam ∧ IsSemistandard T},
        HeckeAlgebra.mapLaurentRingHom toRatT n
          (AddMonoidAlgebra.single (fillingContentInt T.1)
            (HeckeAlgebra.FiniteGL.indexChar tUnit n (PsiFin T.1)))) =
      toRatT (WLambda (weightToInt lam)) •
        ∑ T : {T : List (Finset (Fin n)) //
            T.map Finset.card = colLensOfWeight lam hlam ∧ IsSemistandard T},
          tildePsi T.1 • AddMonoidAlgebra.single (fillingContentInt T.1) (1 : RatT) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hshape : fillingShape T.1 = lam := fillingShape_eq_of_map_card hlam T.2.1
    rw [HeckeAlgebra.mapLaurentRingHom_single, smul_smul, AddMonoidAlgebra.smul_single,
      smul_eq_mul, mul_one, mul_comm, ← tildePsi_mul_WLambda_eq_indexChar T.1, hshape]
  rw [hrhs] at hrat
  exact smul_right_injective _ hW hrat

/-- **Projected $r$-column sign-change recursion** for $\widetilde{\psi}_{T \otimes T^0_\mu}$:
applying the index character and dividing by $W_\lambda(t)$ in `PsiFin_rec_rcols`. -/
theorem tildePsi_rec_rcols {n : ℕ} {T : List (Finset (Fin n))} (hTne : T ≠ [])
    {mu : Fin n → ℕ} (hmu : Antitone mu)
    (hlast : IsSemistandard (T.getLast hTne :: hwTableau mu hmu))
    {j : Fin (n - 1)} (h1 : strand j ∉ T.getLast hTne) (h2 : strandSucc j ∈ T.getLast hTne) :
    tildePsi (T ++ hwTableau mu hmu) =
      (if colSign j (T.head hTne) = -1 then toRatT tParam else 1) *
        tildePsi (omegaAct j T.length T ++ hwTableau mu hmu) +
      ∑ k ∈ signChangeIndices j T,
        ((colSign j (colFromRight T k) : RatT) * (1 - toRatT tParam)) *
          tildePsi (omegaAct j k T ++ hwTableau mu hmu) := by
  have hshape_eq : ∀ k : ℕ,
      fillingShape (omegaAct j k T ++ hwTableau mu hmu) =
        fillingShape (T ++ hwTableau mu hmu) := fun k ↦
    fillingShape_eq_of_map_card_eq (by simp [List.map_append])
  have hind := congrArg (fun x ↦ toRatT (HeckeAlgebra.FiniteGL.indexChar tUnit n x))
    (PsiFin_rec_rcols hTne hmu hlast h1 h2)
  rw [map_add, map_mul, map_sum, map_add, map_mul, map_sum] at hind
  have hlead :
      toRatT (HeckeAlgebra.FiniteGL.indexChar tUnit n
        (if colSign j (T.head hTne) = -1 then HeckeAlgebra.FiniteGL.T tUnit j
          else tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n))) =
      if colSign j (T.head hTne) = -1 then toRatT tParam else 1 := by
    split_ifs
    · rw [HeckeAlgebra.FiniteGL.indexChar_T, val_tUnit]
    · rw [indexChar_t_smul_invT, map_one]
  rw [hlead] at hind
  rw [tildePsi_def, hind, add_div, mul_div_assoc, ← hshape_eq T.length, ← tildePsi_def]
  congr 1
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, map_mul, map_mul, map_sub, map_one, map_intCast, ← div_eq_mul_inv,
    mul_div_assoc, hshape_eq T.length, ← hshape_eq k, ← tildePsi_def]

end TildePsiDef

/-! ### Main theorem for $\widetilde{\psi}_T$: two-column recursions and product formula -/

section TildePsiMainThm

/-- If a partition-shaped filling $T$ is not semistandard, then $\widetilde{\psi}_T = 0$. -/
theorem tildePsi_eq_zero_of_not_ssyt {n : ℕ} {T : List (Finset (Fin n))}
    (hshape : IsPartitionShape T) (hnot : ¬ IsSemistandard T) :
    tildePsi T = 0 := by
  rw [tildePsi_def, PsiFin_eq_zero_of_not_ssyt hshape hnot, map_zero, map_zero, zero_div]

/-- Part (2a) of the main $\widetilde{\psi}_T$ theorem: if $F \otimes E$ is not semistandard
(with $1 \le |E| \le |F|$), then $\widetilde{\psi}_{F \otimes E} = 0$. -/
theorem tildePsi_twoCol_of_not_ssyt {n : ℕ} {F E : Finset (Fin n)}
    (hE : 1 ≤ E.card) (hcard : E.card ≤ F.card) (hnot : ¬ ColPairSSYT F E) :
    tildePsi [F, E] = 0 := by
  have hshape : IsPartitionShape [F, E] := by
    rw [isPartitionShape_cons, isPartitionShape_singleton]
    refine ⟨hE.trans hcard, fun C hC ↦ ?_, hE⟩
    rw [List.mem_singleton.mp hC]
    exact hcard
  exact tildePsi_eq_zero_of_not_ssyt hshape (by simpa [isSemistandard_cons_cons] using hnot)

/-- Part (2b) of the main $\widetilde{\psi}_T$ theorem: if $1 \le a \le b \le n$, $|F| = b$,
and $F \otimes (1, \dots, a)$ is semistandard, then
$\widetilde{\psi}_{F \otimes (1, \dots, a)} = 1$. -/
theorem tildePsi_twoCol_hwCol {n a b : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n)
    {F : Finset (Fin n)} (hF : F.card = b) (hssyt : ColPairSSYT F (hwCol n a)) :
    tildePsi [F, hwCol n a] = 1 := by
  have han : a ≤ n := hab.trans hbn
  rw [tildePsi_def, PsiFin_twoCol_hwCol ha1 hab hbn hF hssyt, map_mul, indexChar_t_pow_invTwInv,
    one_mul, indexChar_oneLambdaFin]
  have hshape : weightToInt (fillingShape [F, hwCol n a]) = fundWeight n b + fundWeight n a := by
    rw [fillingShape_cons, fillingShape_cons, fillingShape_nil, add_zero, hF, card_hwCol han,
      weightToInt_add, weightToInt_fundWeightNat, weightToInt_fundWeightNat]
  rw [hshape, div_self (toRatT_WLambda_ne_zero _)]

/-- Part (2c) of the main $\widetilde{\psi}_T$ theorem: for any columns $F, E$ and simple
reflection $s_j$ with $s_j E \le E$ (without requiring $F \otimes E$ to be semistandard),
$\widetilde{\psi}_{F \otimes E}$ satisfies the two-branch recursion according to whether
$F \le s_j F$ or $s_j F \le F$. -/
theorem tildePsi_twoCol_rec {n : ℕ} {E F : Finset (Fin n)} {j : Fin (n - 1)}
    (hE : Equiv.Perm.ColLE (colAct (transposition j) E) E) :
    (Equiv.Perm.ColLE F (colAct (transposition j) F) →
      tildePsi [F, E] =
        toRatT tParam * tildePsi [colAct (transposition j) F, colAct (transposition j) E] +
          (1 - toRatT tParam) * tildePsi [F, colAct (transposition j) E]) ∧
    (Equiv.Perm.ColLE (colAct (transposition j) F) F →
      tildePsi [F, E] =
        tildePsi [colAct (transposition j) F, colAct (transposition j) E]) := by
  have hs1 : fillingShape [colAct (transposition j) F, colAct (transposition j) E] =
      fillingShape [F, E] :=
    fillingShape_eq_of_map_card_eq (by simp)
  have hs2 : fillingShape [F, colAct (transposition j) E] = fillingShape [F, E] :=
    fillingShape_eq_of_map_card_eq (by simp)
  refine ⟨fun hF ↦ ?_, fun hF ↦ ?_⟩
  · have h := congrArg (fun x ↦ toRatT (HeckeAlgebra.FiniteGL.indexChar tUnit n x))
      (PsiFin_twoCol_rec_of_ge hE hF)
    rw [map_add, map_mul, map_smul, smul_eq_mul, HeckeAlgebra.FiniteGL.indexChar_T, val_tUnit,
      map_add, map_mul, map_mul, map_sub, map_one] at h
    rw [tildePsi_def, h, add_div, mul_div_assoc, mul_div_assoc, ← hs1, ← tildePsi_def,
      hs1, ← hs2, ← tildePsi_def]
  · have h := congrArg (fun x ↦ toRatT (HeckeAlgebra.FiniteGL.indexChar tUnit n x))
      (PsiFin_twoCol_rec_of_le hE hF)
    rw [map_mul, indexChar_t_smul_invT, one_mul] at h
    rw [tildePsi_def, h, ← hs1, ← tildePsi_def]

private lemma getLast_omegaAct {n : ℕ} (j : Fin (n - 1)) {k : ℕ} {T : List (Finset (Fin n))}
    (hTne : T ≠ []) (hk : 1 ≤ k) :
    (omegaAct j k T).getLast (by intro h; have := congrArg List.length h; simp [hTne] at this) =
      colAct (transposition j) (T.getLast hTne) := by
  have hdrop : T.drop (T.length - k) ≠ [] := by
    intro h
    have hlen : (T.drop (T.length - k)).length = 0 := by simp [h]
    rw [List.length_drop] at hlen
    have hpos : 0 < T.length := List.length_pos_iff.mpr hTne
    omega
  have hmap_ne : (T.drop (T.length - k)).map (colAct (transposition j)) ≠ [] := by
    intro h; exact hdrop (List.map_eq_nil_iff.mp h)
  simp only [omegaAct_def, List.getLast_append_of_ne_nil _ hmap_ne, List.getLast_map,
    List.getLast_drop]

private lemma head_omegaAct_of_lt {n : ℕ} (j : Fin (n - 1)) {k : ℕ} {T : List (Finset (Fin n))}
    (hTne : T ≠ []) (hk : k < T.length) :
    (omegaAct j k T).head (by intro h; have := congrArg List.length h; simp [hTne] at this) =
      T.head hTne := by
  cases T with
  | nil => exact absurd rfl hTne
  | cons C S =>
    have hk' : k ≤ S.length := by simp at hk; omega
    simp [omegaAct_cons_of_le j C hk']

private lemma isPartitionShape_of_map_card_eq {n : ℕ} {T₁ T₂ : List (Finset (Fin n))}
    (h : T₁.map Finset.card = T₂.map Finset.card) (h1 : IsPartitionShape T₁) :
    IsPartitionShape T₂ := by
  rw [isPartitionShape_def] at h1 ⊢
  refine ⟨fun C hC ↦ ?_, ?_⟩
  · have hmem : C.card ∈ T₁.map Finset.card := h ▸ List.mem_map.mpr ⟨C, hC, rfl⟩
    obtain ⟨D, hD, hDC⟩ := List.mem_map.mp hmem
    exact hDC ▸ h1.1 D hD
  · exact (List.pairwise_map (R := fun a b ↦ b ≤ a)).mp
      (h ▸ (List.pairwise_map (R := fun a b ↦ b ≤ a)).mpr h1.2)

private lemma weightLen_le_of_isPartitionShape_cons_hwTableau {n : ℕ} (C : Finset (Fin n))
    {mu : Fin n → ℕ} (hmu : Antitone mu)
    (hshape : IsPartitionShape (C :: hwTableau mu hmu)) :
    weightLen mu ≤ C.card := by
  by_cases hmu0 : mu = 0
  · simp [hmu0]
  · have hcols_ne : colLensOfWeight mu hmu ≠ [] := mt (colLensOfWeight_eq_nil_iff hmu).mp hmu0
    have hne : hwTableau mu hmu ≠ [] := by
      intro h
      have := colLens_hwTableau mu hmu
      rw [h, List.map_nil] at this
      exact hcols_ne this.symm
    have hle := ((isPartitionShape_cons C (hwTableau mu hmu)).mp hshape).2.1 _ (List.head_mem hne)
    have h0 : 0 < (colLensOfWeight mu hmu).length := List.length_pos_iff.mpr hcols_ne
    have hhead_card : ((hwTableau mu hmu).head hne).card = weightLen mu := by
      have hlen_eq : (hwTableau mu hmu).length = (colLensOfWeight mu hmu).length := by
        simpa [List.length_map] using congrArg List.length (colLens_hwTableau mu hmu)
      have hget : ((hwTableau mu hmu).map Finset.card)[0]'(by simpa [hlen_eq] using h0) =
          (colLensOfWeight mu hmu)[0]'h0 := by
        simp only [colLens_hwTableau]
      rw [List.getElem_map, ← List.head_eq_getElem hne] at hget
      rw [hget, getElem_colLensOfWeight mu hmu h0, colLen_zero_youngDiagramOfWeight]
    exact hhead_card ▸ hle

private lemma prod_fin_cast {M : Type*} [CommMonoid M] {a b : ℕ} (hab : a = b) (f : Fin a → M) :
    ∏ r : Fin a, f r = ∏ r : Fin b, f (r.cast hab.symm) := by
  subst hab; rfl

private lemma prod_twoCol_cons_cons {n : ℕ} (C D : Finset (Fin n)) (S : List (Finset (Fin n))) :
    (∏ i : Fin ((C :: D :: S).length - 1),
        tildePsi [(C :: D :: S)[i.1]'(by omega), (C :: D :: S)[i.1 + 1]'(by omega)]) =
      tildePsi [C, D] *
        ∏ i : Fin ((D :: S).length - 1),
          tildePsi [(D :: S)[i.1]'(by omega), (D :: S)[i.1 + 1]'(by omega)] := by
  rw [prod_fin_cast (show (C :: D :: S).length - 1 = S.length + 1 by simp), Fin.prod_univ_succ,
    prod_fin_cast (show (D :: S).length - 1 = S.length by simp)]
  congr 1

private lemma prod_twoCol_concat {n : ℕ} (S : List (Finset (Fin n))) (hSne : S ≠ [])
    (C : Finset (Fin n)) :
    (∏ i : Fin ((S ++ [C]).length - 1),
        tildePsi [(S ++ [C])[i.1]'(by omega), (S ++ [C])[i.1 + 1]'(by omega)]) =
      (∏ i : Fin (S.length - 1), tildePsi [S[i.1]'(by omega), S[i.1 + 1]'(by omega)]) *
        tildePsi [S.getLast hSne, C] := by
  have hSpos : 1 ≤ S.length := Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hSne).ne'
  rw [prod_fin_cast (show (S ++ [C]).length - 1 = (S.length - 1) + 1 by simp; omega),
    Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi1 : i.1 < S.length := by omega
    have hi2 : i.1 + 1 < S.length := by omega
    simp [List.getElem_append_left hi1, List.getElem_append_left hi2]
  · have hlast : S.length - 1 < S.length := by omega
    have hidx : (S.length - 1) + 1 = S.length := by omega
    simp only [Fin.val_cast, Fin.val_last, List.getElem_append_left hlast,
      List.getLast_eq_getElem]
    congr 2
    simp [hidx]

private lemma exists_not_colPairSSYT_of_not_isSemistandard {n : ℕ}
    {S : List (Finset (Fin n))} (hnot : ¬ IsSemistandard S) :
    ∃ i : Fin (S.length - 1),
      ¬ ColPairSSYT (S[i.1]'(by omega)) (S[i.1 + 1]'(by omega)) := by
  by_contra hall
  push Not at hall
  apply hnot
  rw [isSemistandard_def, List.isChain_iff_getElem]
  intro i hi
  exact hall ⟨i, by omega⟩

private lemma tildePsi_append_hwTableau_caseII_split {n : ℕ}
    (Cm : Finset (Fin n)) {S' : List (Finset (Fin n))} (hS'ne : S' ≠ [])
    {mu : Fin n → ℕ} (hmu : Antitone mu)
    (hlast_S' : IsSemistandard (S'.getLast hS'ne :: hwTableau mu hmu))
    {j : Fin (n - 1)} (h1_S' : strand j ∉ S'.getLast hS'ne)
    (h2_S' : strandSucc j ∈ S'.getLast hS'ne)
    (hfactor : ∀ (C : Finset (Fin n)) (K : List (Finset (Fin n))) (hKne : K ≠ []),
      (C :: K).map Finset.card = (Cm :: S').map Finset.card →
      K.getLast hKne = colAct (transposition j) (S'.getLast hS'ne) →
      tildePsi ((C :: K) ++ hwTableau mu hmu) =
        tildePsi [C, K.head hKne] * tildePsi (K ++ hwTableau mu hmu)) :
    tildePsi ((Cm :: S') ++ hwTableau mu hmu) =
      tildePsi [Cm, S'.head hS'ne] * tildePsi (S' ++ hwTableau mu hmu) := by
  set Cm1 : Finset (Fin n) := S'.head hS'ne
  have hS'pos : 1 ≤ S'.length := Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hS'ne).ne'
  have hlast_full : IsSemistandard ((Cm :: S').getLast (List.cons_ne_nil Cm S') ::
      hwTableau mu hmu) := by rwa [List.getLast_cons hS'ne]
  have h1_full : strand j ∉ (Cm :: S').getLast (List.cons_ne_nil Cm S') := by
    rwa [List.getLast_cons hS'ne]
  have h2_full : strandSucc j ∈ (Cm :: S').getLast (List.cons_ne_nil Cm S') := by
    rwa [List.getLast_cons hS'ne]
  have hrec_full := tildePsi_rec_rcols (List.cons_ne_nil Cm S') hmu hlast_full h1_full h2_full
  have hrec_S' := tildePsi_rec_rcols hS'ne hmu hlast_S' h1_S' h2_S'
  set Kall : List (Finset (Fin n)) := omegaAct j S'.length S'
  have hKall_ne : Kall ≠ [] := by
    intro h; have hl := congrArg List.length h; simp [Kall, hS'ne] at hl
  have hKall_head : Kall.head hKall_ne = colAct (transposition j) Cm1 := by
    simp only [Kall, omegaAct_length, List.head_map, Cm1]
  have hKall_last : Kall.getLast hKall_ne = colAct (transposition j) (S'.getLast hS'ne) :=
    getLast_omegaAct j hS'ne hS'pos
  have hfull_lead :
      tildePsi (omegaAct j (Cm :: S').length (Cm :: S') ++ hwTableau mu hmu) =
        tildePsi [colAct (transposition j) Cm, colAct (transposition j) Cm1] *
          tildePsi (Kall ++ hwTableau mu hmu) := by
    rw [List.length_cons, omegaAct_cons_succ_length]
    have hf := hfactor (colAct (transposition j) Cm) Kall hKall_ne (by simp [Kall]) hKall_last
    rwa [hKall_head] at hf
  have hfull_mid :
      tildePsi (omegaAct j S'.length (Cm :: S') ++ hwTableau mu hmu) =
        tildePsi [Cm, colAct (transposition j) Cm1] * tildePsi (Kall ++ hwTableau mu hmu) := by
    rw [omegaAct_cons_of_le j Cm le_rfl]
    have hf := hfactor Cm Kall hKall_ne (by simp [Kall]) hKall_last
    rwa [hKall_head] at hf
  have htail_sum :
      (∑ k ∈ signChangeIndices j S',
        ((colSign j (colFromRight (Cm :: S') k) : RatT) * (1 - toRatT tParam)) *
          tildePsi (omegaAct j k (Cm :: S') ++ hwTableau mu hmu)) =
      tildePsi [Cm, Cm1] *
        ∑ k ∈ signChangeIndices j S',
          ((colSign j (colFromRight S' k) : RatT) * (1 - toRatT tParam)) *
            tildePsi (omegaAct j k S' ++ hwTableau mu hmu) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := mem_signChangeIndices_iff.mp hk
    have hK_ne : omegaAct j k S' ≠ [] := by
      intro h; have hl := congrArg List.length h; simp [hS'ne] at hl
    have hK_head : (omegaAct j k S').head hK_ne = Cm1 := head_omegaAct_of_lt j hS'ne hk'.2.1
    have hK_last : (omegaAct j k S').getLast hK_ne = colAct (transposition j) (S'.getLast hS'ne) :=
      getLast_omegaAct j hS'ne hk'.1
    rw [colFromRight_cons_of_le Cm S' hk'.1 (le_of_lt hk'.2.1),
      omegaAct_cons_of_le j Cm (le_of_lt hk'.2.1)]
    have hf := hfactor Cm (omegaAct j k S') hK_ne (by simp) hK_last
    rw [hf, hK_head]
    ring
  have hcol_S' : colFromRight (Cm :: S') S'.length = Cm1 := by
    rw [colFromRight_cons_of_le Cm S' hS'pos le_rfl, colFromRight_length hS'ne]
  rw [hrec_full, hrec_S', List.head_cons, hfull_lead]
  rcases colSign_eq_one_or_neg_one j Cm with hCm1 | hCmm1 <;>
    rcases colSign_eq_one_or_neg_one j Cm1 with hCm1_1 | hCm1_m1
  · -- Case 1: σ_m = 1, σ_{m-1} = 1
    have hchg : colSign j (S'.head hS'ne) = colSign j Cm := hCm1_1.trans hCm1.symm
    rw [signChangeIndices_cons_of_eq j Cm hS'ne hchg, htail_sum,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    have h2col := (tildePsi_twoCol_rec ((colSign_eq_one_iff_le j Cm1).mp hCm1_1)).2
      ((colSign_eq_one_iff_le j Cm).mp hCm1)
    rw [← h2col]
    ring
  · -- Case 2: σ_m = 1, σ_{m-1} = -1
    have hchg : colSign j (S'.head hS'ne) * colSign j Cm = -1 := by
      change colSign j Cm1 * colSign j Cm = -1
      rw [hCm1_m1, hCm1]; ring
    rw [signChangeIndices_cons_of_neg_one j Cm hS'ne hchg,
      Finset.sum_insert (notMem_signChangeIndices_self j S'), hcol_S', hfull_mid,
      htail_sum, hCm1_m1, ite_eq_right (by omega), ite_eq_left rfl]
    have hE' : Equiv.Perm.ColLE (colAct (transposition j) (colAct (transposition j) Cm1))
        (colAct (transposition j) Cm1) := by
      rw [colAct_transposition_involutive]
      exact ((colSign_eq_neg_one_iff_gt j Cm1).mp hCm1_m1).1
    have hF1 : Equiv.Perm.ColLE (colAct (transposition j) Cm)
        (colAct (transposition j) (colAct (transposition j) Cm)) := by
      rw [colAct_transposition_involutive]
      exact (colSign_eq_one_iff_le j Cm).mp hCm1
    have hF2 : Equiv.Perm.ColLE (colAct (transposition j) Cm) Cm :=
      (colSign_eq_one_iff_le j Cm).mp hCm1
    have hrec1 := (tildePsi_twoCol_rec hE').1 hF1
    rw [colAct_transposition_involutive, colAct_transposition_involutive] at hrec1
    have hrec2 := (tildePsi_twoCol_rec hE').2 hF2
    rw [colAct_transposition_involutive] at hrec2
    rw [hrec1, hrec2]
    norm_num
    ring
  · -- Case 3: σ_m = -1, σ_{m-1} = 1
    have hchg : colSign j (S'.head hS'ne) * colSign j Cm = -1 := by
      change colSign j Cm1 * colSign j Cm = -1
      rw [hCm1_1, hCmm1]; ring
    rw [signChangeIndices_cons_of_neg_one j Cm hS'ne hchg,
      Finset.sum_insert (notMem_signChangeIndices_self j S'), hcol_S', hfull_mid,
      htail_sum, hCm1_1, ite_eq_left hCmm1, ite_eq_right (by omega)]
    have hrec1 := (tildePsi_twoCol_rec ((colSign_eq_one_iff_le j Cm1).mp hCm1_1)).1
      ((colSign_eq_neg_one_iff_gt j Cm).mp hCmm1).1
    rw [hrec1]
    norm_num
    ring
  · -- Case 4: σ_m = -1, σ_{m-1} = -1
    have hchg : colSign j (S'.head hS'ne) = colSign j Cm := hCm1_m1.trans hCmm1.symm
    rw [signChangeIndices_cons_of_eq j Cm hS'ne hchg, htail_sum,
      ite_eq_left hCmm1, ite_eq_left hCm1_m1]
    have hE' : Equiv.Perm.ColLE (colAct (transposition j) (colAct (transposition j) Cm1))
        (colAct (transposition j) Cm1) := by
      rw [colAct_transposition_involutive]
      exact ((colSign_eq_neg_one_iff_gt j Cm1).mp hCm1_m1).1
    have hF' : Equiv.Perm.ColLE (colAct (transposition j) (colAct (transposition j) Cm))
        (colAct (transposition j) Cm) := by
      rw [colAct_transposition_involutive]
      exact ((colSign_eq_neg_one_iff_gt j Cm).mp hCmm1).1
    have hrec1 := (tildePsi_twoCol_rec hE').2 hF'
    rw [colAct_transposition_involutive, colAct_transposition_involutive] at hrec1
    rw [hrec1]
    ring

/-- Double induction proving the adjacent-column product formula for
$\widetilde{\psi}_{S \otimes T^0_\mu}$: outer induction on `S.length`, Case I when `S.getLast` is
highest weight, and Case II by strong induction on `colSum (S.getLast)` with four sign cases. -/
private theorem tildePsi_append_hwTableau_eq_prod {n : ℕ} :
    ∀ (r : ℕ) (S : List (Finset (Fin n))), S.length = r →
      ∀ (mu : Fin n → ℕ) (hmu : Antitone mu),
        IsPartitionShape (S ++ hwTableau mu hmu) →
        (∀ hSne : S ≠ [], IsSemistandard (S.getLast hSne :: hwTableau mu hmu)) →
        tildePsi (S ++ hwTableau mu hmu) =
          ∏ i : Fin (S.length - 1), tildePsi [S[i.1]'(by omega), S[i.1 + 1]'(by omega)] := by
  intro r
  induction r with
  | zero =>
    intro S hlen mu hmu _ _
    have hS : S = [] := List.eq_nil_of_length_eq_zero hlen
    subst hS
    simp [tildePsi_hwTableau]
  | succ m ih_len =>
    cases m with
    | zero =>
      intro S hlen mu hmu hshape hlast
      rcases List.length_eq_one_iff.mp hlen with ⟨C, rfl⟩
      have hss : IsSemistandard (C :: hwTableau mu hmu) := by
        simpa using hlast (List.cons_ne_nil C [])
      have hC_le : C.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ C
      have hmu_le : weightLen mu ≤ C.card :=
        weightLen_le_of_isPartitionShape_cons_hwTableau C hmu hshape
      simpa using tildePsi_cons_hwTableau hmu hmu_le hC_le rfl hss
    | succ m' =>
      suffices hstrong : ∀ (d : ℕ) (S : List (Finset (Fin n))) (hSne : S ≠ []),
          S.length = m' + 2 → colSum (S.getLast hSne) = d →
          ∀ (mu : Fin n → ℕ) (hmu : Antitone mu),
            IsPartitionShape (S ++ hwTableau mu hmu) →
            IsSemistandard (S.getLast hSne :: hwTableau mu hmu) →
            tildePsi (S ++ hwTableau mu hmu) =
              ∏ i : Fin (S.length - 1), tildePsi [S[i.1]'(by omega), S[i.1 + 1]'(by omega)] by
        intro S hlen mu hmu hshape hlast
        have hSne : S ≠ [] := by intro h; simp [h] at hlen
        exact hstrong (colSum (S.getLast hSne)) S hSne hlen rfl mu hmu hshape (hlast hSne)
      intro d
      refine Nat.strongRecOn d fun d ih_sum S hSne hlen hd mu hmu hshape hlast ↦ ?_
      by_cases hSss : IsSemistandard S
      · set C1 : Finset (Fin n) := S.getLast hSne
        by_cases hC1hw : C1 = hwCol n C1.card
        · -- Case I: C_1 is highest weight.
          have hSdrop_ne : S.dropLast ≠ [] := by
            intro h; have hdl : S.dropLast.length = 0 := by simp [h]
            rw [List.length_dropLast] at hdl; omega
          have hS_eq : S = S.dropLast ++ [C1] := (List.dropLast_append_getLast hSne).symm
          have hC1_pos : 1 ≤ C1.card :=
            ((isPartitionShape_def _).mp hshape).1 C1
              (List.mem_append_left _ (List.getLast_mem hSne))
          have hC1_le : C1.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ C1
          have hC1_shape : IsPartitionShape (C1 :: hwTableau mu hmu) := by
            have happ : S.dropLast ++ (C1 :: hwTableau mu hmu) = S ++ hwTableau mu hmu := by
              conv_rhs => rw [hS_eq]
              rw [List.append_assoc, List.singleton_append]
            rw [← happ] at hshape
            rw [isPartitionShape_def] at hshape ⊢
            exact ⟨fun C hC ↦ hshape.1 C (List.mem_append_right _ hC),
              (List.pairwise_append.mp hshape.2).2.1⟩
          have hmu_le : weightLen mu ≤ C1.card :=
            weightLen_le_of_isPartitionShape_cons_hwTableau C1 hmu hC1_shape
          set mu' : Fin n → ℕ := fundWeightNat n C1.card + mu
          have hmu' : Antitone mu' := (antitone_fundWeightNat n C1.card).add hmu
          have hhw' : C1 :: hwTableau mu hmu = hwTableau mu' hmu' := by
            rw [hC1hw]
            exact hwTableau_add_fundWeight hC1_pos hC1_le hmu hmu_le hmu'
          have happ' : S ++ hwTableau mu hmu = S.dropLast ++ hwTableau mu' hmu' := by
            conv_lhs => rw [hS_eq]
            rw [List.append_assoc, List.singleton_append, hhw']
          have hC2_C1 : ColPairSSYT (S.dropLast.getLast hSdrop_ne) C1 := by
            have hpair := (isSemistandard_iff_pairwise S).mp hSss
            rw [hS_eq, List.pairwise_append] at hpair
            exact hpair.2.2 _ (List.getLast_mem hSdrop_ne) C1 (List.mem_singleton_self C1)
          have hlast' : IsSemistandard (S.dropLast.getLast hSdrop_ne :: hwTableau mu' hmu') := by
            rw [← hhw', isSemistandard_cons_cons]
            exact ⟨hC2_C1, hlast⟩
          have hih := ih_len S.dropLast (by rw [List.length_dropLast]; omega) mu' hmu'
            (happ' ▸ hshape) (fun _ ↦ hlast')
          have hC2_le : (S.dropLast.getLast hSdrop_ne).card ≤ n := by
            simpa only [Fintype.card_fin] using Finset.card_le_univ (S.dropLast.getLast hSdrop_ne)
          have htwo : tildePsi [S.dropLast.getLast hSdrop_ne, C1] = 1 := by
            rw [hC1hw]
            exact tildePsi_twoCol_hwCol hC1_pos hC2_C1.card_le hC2_le rfl (hC1hw ▸ hC2_C1)
          rw [happ', hih]
          conv_rhs => rw [hS_eq]
          rw [prod_twoCol_concat S.dropLast hSdrop_ne C1, htwo, mul_one]
        · -- Case II: C_1 is not highest weight.
          obtain ⟨j, hj1, hj2⟩ := exists_descent_of_ne_hwCol hC1hw
          rcases List.exists_cons_of_ne_nil hSne with ⟨Cm, S', rfl⟩
          have hS'len : S'.length = m' + 1 := by simp at hlen; omega
          have hS'ne : S' ≠ [] := by intro h; simp [h] at hS'len
          have hlast_S' : S'.getLast hS'ne = C1 := (List.getLast_cons hS'ne).symm
          have h1_S' : strand j ∉ S'.getLast hS'ne := hlast_S'.symm ▸ hj1
          have h2_S' : strandSucc j ∈ S'.getLast hS'ne := hlast_S'.symm ▸ hj2
          have hlast_ss_S' : IsSemistandard (S'.getLast hS'ne :: hwTableau mu hmu) :=
            hlast_S'.symm ▸ hlast
          have hshape_S' : IsPartitionShape (S' ++ hwTableau mu hmu) :=
            ((isPartitionShape_cons Cm (S' ++ hwTableau mu hmu)).mp hshape).2.2
          have hfactor : ∀ (C : Finset (Fin n)) (K : List (Finset (Fin n))) (hKne : K ≠ []),
              (C :: K).map Finset.card = (Cm :: S').map Finset.card →
              K.getLast hKne = colAct (transposition j) (S'.getLast hS'ne) →
              tildePsi ((C :: K) ++ hwTableau mu hmu) =
                tildePsi [C, K.head hKne] * tildePsi (K ++ hwTableau mu hmu) := by
            intro C K hKne hcard hKlast
            have hKlen : K.length = m' + 1 := by
              have hcl := congrArg List.length hcard
              simp only [List.length_map, List.length_cons] at hcl; omega
            have hCKshape : IsPartitionShape ((C :: K) ++ hwTableau mu hmu) :=
              isPartitionShape_of_map_card_eq (by simp only [List.map_append, hcard]) hshape
            have hKshape : IsPartitionShape (K ++ hwTableau mu hmu) :=
              ((isPartitionShape_cons C _).mp hCKshape).2.2
            have hKlast_ss : IsSemistandard (K.getLast hKne :: hwTableau mu hmu) := by
              rw [hKlast, hlast_S']
              exact isSemistandard_colAct_cons_hwTableau hmu hlast hj1
            have hCKlast_ss :
                IsSemistandard ((C :: K).getLast (List.cons_ne_nil C K) :: hwTableau mu hmu) := by
              rwa [List.getLast_cons hKne]
            have hlt : colSum ((C :: K).getLast (List.cons_ne_nil C K)) < d := by
              rw [List.getLast_cons hKne, hKlast, hlast_S', ← hd]
              exact colSum_transposition_lt hj1 hj2
            have h1 := ih_sum _ hlt (C :: K) (List.cons_ne_nil C K) (by simp [hKlen]) rfl mu hmu
              hCKshape hCKlast_ss
            have h2 := ih_len K hKlen mu hmu hKshape (fun _ ↦ hKlast_ss)
            rcases List.exists_cons_of_ne_nil hKne with ⟨D, K', rfl⟩
            rw [h1, prod_twoCol_cons_cons, h2, List.head_cons]
          have hS'_prod :
              tildePsi (S' ++ hwTableau mu hmu) =
                ∏ i : Fin (S'.length - 1),
                  tildePsi [S'[i.1]'(by omega), S'[i.1 + 1]'(by omega)] :=
            ih_len S' hS'len mu hmu hshape_S' (fun _ ↦ hlast_ss_S')
          have hsplit := tildePsi_append_hwTableau_caseII_split Cm hS'ne hmu hlast_ss_S' h1_S'
            h2_S' hfactor
          rcases List.exists_cons_of_ne_nil hS'ne with ⟨D, S'', rfl⟩
          rw [hsplit, prod_twoCol_cons_cons, ← hS'_prod, List.head_cons]
      · -- S is not semistandard: both sides vanish.
        have hnot_app : ¬ IsSemistandard (S ++ hwTableau mu hmu) := fun h ↦
          hSss ((isSemistandard_append_iff S (hwTableau mu hmu)).mp h).1
        rw [tildePsi_eq_zero_of_not_ssyt hshape hnot_app]
        obtain ⟨i₀, hi₀⟩ := exists_not_colPairSSYT_of_not_isSemistandard hSss
        have hSshape : IsPartitionShape S := by
          rw [isPartitionShape_def] at hshape ⊢
          exact ⟨fun C hC ↦ hshape.1 C (List.mem_append_left _ hC),
            (List.pairwise_append.mp hshape.2).1⟩
        have hE1 : 1 ≤ (S[i₀.1 + 1]'(by omega)).card :=
          ((isPartitionShape_def S).mp hSshape).1 _ (List.getElem_mem _)
        have hcard : (S[i₀.1 + 1]'(by omega)).card ≤ (S[i₀.1]'(by omega)).card :=
          List.pairwise_iff_getElem.mp ((isPartitionShape_def S).mp hSshape).2
            i₀.1 (i₀.1 + 1) (by omega) (by omega) (Nat.lt_succ_self _)
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
          (tildePsi_twoCol_of_not_ssyt hE1 hcard hi₀)).symm

/-- **Part (1) of the main $\widetilde{\psi}_T$ theorem**: for every partition-shaped filling
$T = [C_r, \dots, C_1]$,
$\widetilde{\psi}_T = \prod_{j=1}^{r-1} \widetilde{\psi}_{C_{j+1} \otimes C_j}$. -/
theorem tildePsi_eq_prod_twoCol {n : ℕ} {T : List (Finset (Fin n))} (hshape : IsPartitionShape T) :
    tildePsi T =
      ∏ i : Fin (T.length - 1), tildePsi [T[i.1]'(by omega), T[i.1 + 1]'(by omega)] := by
  have h0 : Antitone (0 : Fin n → ℕ) := fun _ _ _ ↦ le_rfl
  have h := tildePsi_append_hwTableau_eq_prod T.length T rfl 0 h0
    (by simpa only [hwTableau_zero, List.append_nil] using hshape)
    (fun hTne ↦ by rw [hwTableau_zero]; exact isSemistandard_singleton _)
  simpa only [hwTableau_zero, List.append_nil] using h

/-- **Main characterization theorem for $\widetilde{\psi}_T$**: combined statement giving
(1) the adjacent-column product factorization of $\widetilde{\psi}_T$ for partition-shaped
fillings, and (2) the vanishing, highest-weight normalization, and two-column recursion for
$\widetilde{\psi}_{F \otimes E}$. -/
theorem theorem_tildepsimainthm {n : ℕ} :
    (∀ (T : List (Finset (Fin n))), IsPartitionShape T →
      tildePsi T =
        ∏ i : Fin (T.length - 1), tildePsi [T[i.1]'(by omega), T[i.1 + 1]'(by omega)]) ∧
    (∀ (a b : ℕ), 1 ≤ a → a ≤ b → b ≤ n →
      ∀ (F E : Finset (Fin n)), F.card = b → E.card = a →
        (¬ ColPairSSYT F E → tildePsi [F, E] = 0) ∧
        (E = hwCol n a → ColPairSSYT F E → tildePsi [F, E] = 1) ∧
        (∀ (j : Fin (n - 1)), Equiv.Perm.ColLE (colAct (transposition j) E) E →
          (Equiv.Perm.ColLE F (colAct (transposition j) F) →
            tildePsi [F, E] =
              toRatT tParam * tildePsi [colAct (transposition j) F, colAct (transposition j) E] +
                (1 - toRatT tParam) * tildePsi [F, colAct (transposition j) E]) ∧
          (Equiv.Perm.ColLE (colAct (transposition j) F) F →
            tildePsi [F, E] =
              tildePsi [colAct (transposition j) F, colAct (transposition j) E]))) := by
  refine ⟨fun T hT ↦ tildePsi_eq_prod_twoCol hT, fun a b ha1 hab hbn F E hF hE ↦
    ⟨fun hnot ↦ tildePsi_twoCol_of_not_ssyt (hE ▸ ha1) (by omega) hnot,
     fun hEhw hss ↦ hEhw ▸ tildePsi_twoCol_hwCol ha1 hab hbn hF (hEhw ▸ hss),
     fun j hj ↦ tildePsi_twoCol_rec hj⟩⟩

end TildePsiMainThm

/-! ### Remark: Non-multiplicativity of $\Psi_T$ -/

section NonMultiplicativityRemark

private lemma transposition_zero_fin3 (x : Fin 3) :
    transposition (0 : Fin 2) x = ![1, 0, 2] x := by
  apply Fin.ext
  rw [val_transposition_apply]
  fin_cases x <;> decide

private lemma oneLambdaFin_eq_one_of_injective {n : ℕ} {lam : Fin n → ℤ}
    (hinj : Function.Injective lam) :
    oneLambdaFin lam = 1 := by
  classical
  have hsub : stabSubgroup lam = ⊥ := by
    ext w
    rw [Subgroup.mem_bot, mem_stabSubgroup_iff]
    constructor
    · intro hw
      refine Equiv.ext fun i ↦ ?_
      have hi := congrFun hw (w i)
      rw [HeckeAlgebra.permActWeight_apply] at hi
      change lam (w.symm (w i)) = lam (w i) at hi
      rw [Equiv.symm_apply_apply] at hi
      exact (hinj hi).symm
    · rintro rfl; simp
  rw [oneLambdaFin_eq_sum]
  have hcard : (Finset.univ : Finset (stabSubgroup lam)) = {1} := by
    ext ⟨w, hw⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Subtype.ext_iff,
      OneMemClass.coe_one]
    exact Subgroup.mem_bot.mp (hsub ▸ hw)
  rw [hcard, Finset.sum_singleton, OneMemClass.coe_one, HeckeAlgebra.FiniteGL.Tw_one]

private lemma oneLambdaFin_220 :
    oneLambdaFin (weightToInt (![2, 2, 0] : Fin 3 → ℕ)) =
      1 + HeckeAlgebra.FiniteGL.T tUnit (0 : Fin 2) := by
  classical
  set lam : Fin 3 → ℤ := weightToInt (![2, 2, 0] : Fin 3 → ℕ)
  set s0 : Equiv.Perm (Fin 3) := transposition (0 : Fin 2)
  have hs0_inv : s0⁻¹ = s0 := by
    rw [inv_eq_iff_mul_eq_one]
    exact transposition_mul_self (n := 3) (0 : Fin 2)
  have hs0_mem : s0 ∈ stabSubgroup lam := by
    rw [mem_stabSubgroup_iff]
    funext i
    rw [HeckeAlgebra.permActWeight_apply, hs0_inv, transposition_zero_fin3]
    fin_cases i <;> simp [lam, weightToInt_apply]
  have hs0_ne : s0 ≠ 1 := by
    intro h
    have h0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) h
    rw [transposition_zero_fin3] at h0
    exact absurd h0 (by decide)
  have huniv :
      (Finset.univ : Finset (stabSubgroup lam)) =
        {(1 : stabSubgroup lam), ⟨s0, hs0_mem⟩} := by
    ext ⟨w, hw⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Subtype.ext_iff, OneMemClass.coe_one]
    rw [mem_stabSubgroup_iff] at hw
    have h2 : w⁻¹ 2 = 2 := by
      have h2' := congrFun hw 2
      rw [HeckeAlgebra.permActWeight_apply] at h2'
      generalize hk : w⁻¹ 2 = k at h2' ⊢
      fin_cases k <;> simp [lam, weightToInt_apply] at h2' ⊢
    have h2w : w 2 = 2 := by
      have := congrArg w h2
      simpa using this.symm
    have h0 : w 0 = 0 ∨ w 0 = 1 := by
      have hne : w 0 ≠ 2 := fun h ↦
        absurd (w.injective (h.trans h2w.symm)) (by decide)
      generalize ha : w 0 = a at hne ⊢
      fin_cases a <;> simp_all
    rcases h0 with h0 | h0
    · left
      refine Equiv.ext fun i ↦ ?_
      fin_cases i
      · exact h0
      · have hne0 : w 1 ≠ 0 := fun h ↦ absurd (w.injective (h.trans h0.symm)) (by decide)
        have hne2 : w 1 ≠ 2 := fun h ↦ absurd (w.injective (h.trans h2w.symm)) (by decide)
        generalize hb : w 1 = b at hne0 hne2 ⊢
        fin_cases b <;> simp_all
      · exact h2w
    · right
      refine Equiv.ext fun i ↦ ?_
      rw [transposition_zero_fin3]
      fin_cases i
      · exact h0
      · have hne1 : w 1 ≠ 1 := fun h ↦ absurd (w.injective (h.trans h0.symm)) (by decide)
        have hne2 : w 1 ≠ 2 := fun h ↦ absurd (w.injective (h.trans h2w.symm)) (by decide)
        generalize hb : w 1 = b at hne1 hne2 ⊢
        fin_cases b <;> simp_all
      · exact h2w
  rw [oneLambdaFin_eq_sum, huniv,
    Finset.sum_pair (by intro h; exact hs0_ne (congrArg Subtype.val h).symm),
    OneMemClass.coe_one, HeckeAlgebra.FiniteGL.Tw_one]
  change 1 + HeckeAlgebra.FiniteGL.Tw tUnit s0 = 1 + HeckeAlgebra.FiniteGL.T tUnit (0 : Fin 2)
  rw [show s0 = (permCoxeterSystem 3).simple (0 : Fin 2) by rw [permCoxeterSystem_simple],
    HeckeAlgebra.FiniteGL.Tw_simple]

/-- **Non-multiplicativity of $\Psi_T$**: the adjacent-column product formula fails at the Hecke
algebra level for $\Psi_T$. At $n = 3$, $\Psi_{T^0_{(3,2,0)}} = 1$,
$\Psi_{T^0_{(2,2,0)}} = 1 + T_0$, and $\Psi_{T^0_{(2,1,0)}} = 1$, so
$\Psi_{T^0_{(3,2,0)}} \neq \Psi_{T^0_{(2,2,0)}} \cdot \Psi_{T^0_{(2,1,0)}}$ in both `Hfin 3` and
`H 3`. -/
theorem remark_Psi_not_multiplicative
    (h320 : Antitone (![3, 2, 0] : Fin 3 → ℕ))
    (h220 : Antitone (![2, 2, 0] : Fin 3 → ℕ))
    (h210 : Antitone (![2, 1, 0] : Fin 3 → ℕ)) :
    PsiFin (hwTableau (![3, 2, 0] : Fin 3 → ℕ) h320) = 1 ∧
    PsiFin (hwTableau (![2, 2, 0] : Fin 3 → ℕ) h220) =
      1 + HeckeAlgebra.FiniteGL.T tUnit (0 : Fin 2) ∧
    PsiFin (hwTableau (![2, 1, 0] : Fin 3 → ℕ) h210) = 1 ∧
    PsiFin (hwTableau (![3, 2, 0] : Fin 3 → ℕ) h320) ≠
      PsiFin (hwTableau (![2, 2, 0] : Fin 3 → ℕ) h220) *
        PsiFin (hwTableau (![2, 1, 0] : Fin 3 → ℕ) h210) ∧
    Psi (hwTableau (![3, 2, 0] : Fin 3 → ℕ) h320) ≠
      Psi (hwTableau (![2, 2, 0] : Fin 3 → ℕ) h220) *
        Psi (hwTableau (![2, 1, 0] : Fin 3 → ℕ) h210) := by
  have hval320 : PsiFin (hwTableau (![3, 2, 0] : Fin 3 → ℕ) h320) = 1 := by
    rw [PsiFin_hwTableau]
    exact oneLambdaFin_eq_one_of_injective fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp [weightToInt_apply] at h ⊢
  have hval220 : PsiFin (hwTableau (![2, 2, 0] : Fin 3 → ℕ) h220) =
      1 + HeckeAlgebra.FiniteGL.T tUnit (0 : Fin 2) := by
    rw [PsiFin_hwTableau]
    exact oneLambdaFin_220
  have hval210 : PsiFin (hwTableau (![2, 1, 0] : Fin 3 → ℕ) h210) = 1 := by
    rw [PsiFin_hwTableau]
    exact oneLambdaFin_eq_one_of_injective fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp [weightToInt_apply] at h ⊢
  have hne_fin :
      PsiFin (hwTableau (![3, 2, 0] : Fin 3 → ℕ) h320) ≠
        PsiFin (hwTableau (![2, 2, 0] : Fin 3 → ℕ) h220) *
          PsiFin (hwTableau (![2, 1, 0] : Fin 3 → ℕ) h210) := by
    rw [hval320, hval220, hval210, mul_one]
    intro heq
    set s0 : Equiv.Perm (Fin 3) := (permCoxeterSystem 3).simple (0 : Fin 2)
    have hs0_ne : s0 ≠ 1 := by
      intro h
      have hs0_eq : s0 = transposition (0 : Fin 2) := permCoxeterSystem_simple (n := 3) (0 : Fin 2)
      rw [hs0_eq] at h
      have h0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) h
      rw [transposition_zero_fin3] at h0
      exact absurd h0 (by decide)
    have hcoeff := congrArg
      (fun x : Hfin 3 ↦ (HeckeAlgebra.FiniteGL.basisTw (n := 3) tUnit).repr x s0) heq
    have h1 : (1 : Hfin 3) = HeckeAlgebra.FiniteGL.basisTw (n := 3) tUnit 1 := by
      rw [HeckeAlgebra.FiniteGL.coe_basisTw, HeckeAlgebra.FiniteGL.Tw_one]
    have hT : HeckeAlgebra.FiniteGL.T tUnit (0 : Fin 2) =
        HeckeAlgebra.FiniteGL.basisTw (n := 3) tUnit s0 := by
      rw [HeckeAlgebra.FiniteGL.coe_basisTw, HeckeAlgebra.FiniteGL.Tw_simple]
    rw [map_add, h1, hT, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.add_apply,
      Finsupp.single_eq_of_ne hs0_ne, Finsupp.single_eq_same, zero_add] at hcoeff
    exact zero_ne_one hcoeff
  have hne_H :
      Psi (hwTableau (![3, 2, 0] : Fin 3 → ℕ) h320) ≠
        Psi (hwTableau (![2, 2, 0] : Fin 3 → ℕ) h220) *
          Psi (hwTableau (![2, 1, 0] : Fin 3 → ℕ) h210) := by
    intro heq
    rw [Psi_def, Psi_def, Psi_def, ← map_mul] at heq
    exact hne_fin (HeckeAlgebra.AffineGL.ofFinite_injective heq)
  exact ⟨hval320, hval220, hval210, hne_fin, hne_H⟩

end NonMultiplicativityRemark

/-! ### Equality $\widetilde{\psi}_T = \psi_T$ and Macdonald's formula -/

section EqualityAndMacdonaldFormula

/-- **Equality $\widetilde{\psi}_T = \psi_T$**: for every partition-shaped filling $T$,
$\widetilde{\psi}_T$ equals the image of Macdonald's polynomial $\psi_T \in \mathbb{Z}[t]$ inside
$\mathbb{Z}(t^{\pm 1})$. -/
theorem tildePsi_eq_psiFilling {n : ℕ} {T : List (Finset (Fin n))} (hshape : IsPartitionShape T) :
    tildePsi T = polyToRatT (psiFilling T) := by
  have htwo : ∀ {a b : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n)
      {F E : Finset (Fin n)} (hF : F.card = b) (hE : E.card = a),
      tildePsi [F, E] = polyToRatT (psiFilling [F, E]) := by
    intro a b ha1 hab hbn F E hF hE
    refine psiFilling_twoCol_unique_hom polyToRatT ha1 hab hbn
      (fun F E ↦ tildePsi [F, E])
      (fun F E hFb hEa hnot ↦ tildePsi_twoCol_of_not_ssyt (hEa ▸ ha1) (by omega) hnot)
      (fun F hFb hss ↦ tildePsi_twoCol_hwCol ha1 hab hbn hFb hss)
      (fun F E j _ _ _ hj1 hj2 ↦ ?_) hF hE
    have hEle : Equiv.Perm.ColLE (colAct (transposition j) E) E :=
      ((colAct_transposition_lt_iff (j := j) (C := E)).mpr ⟨hj1, hj2⟩).1
    rw [polyToRatT_X]
    split_ifs with hFcond
    · have hFge : Equiv.Perm.ColLE F (colAct (transposition j) F) :=
        ((colAct_transposition_gt_iff (j := j) (C := F)).mpr hFcond).1
      exact (tildePsi_twoCol_rec hEle).1 hFge
    · have hFle : Equiv.Perm.ColLE (colAct (transposition j) F) F :=
        (colAct_transposition_le_iff (j := j) (C := F)).mpr hFcond
      exact (tildePsi_twoCol_rec hEle).2 hFle
  rw [tildePsi_eq_prod_twoCol hshape, psiFilling_eq_prod_twoCol hshape, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hE1 : 1 ≤ (T[i.1 + 1]'(by omega)).card :=
    ((isPartitionShape_def T).mp hshape).1 _ (List.getElem_mem _)
  have hcard : (T[i.1 + 1]'(by omega)).card ≤ (T[i.1]'(by omega)).card :=
    List.pairwise_iff_getElem.mp ((isPartitionShape_def T).mp hshape).2
      i.1 (i.1 + 1) (by omega) (by omega) (Nat.lt_succ_self _)
  have hFn : (T[i.1]'(by omega)).card ≤ n := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (T[i.1]'(by omega))
  exact htwo hE1 hcard hFn rfl rfl

/-- Polynomial integrality of $\widetilde{\psi}_T$: for every partition-shaped filling $T$,
$\widetilde{\psi}_T$ lies in the image of $\mathbb{Z}[t]$ inside $\mathbb{Z}(t^{\pm 1})$. -/
theorem tildePsi_mem_range_polyToRatT {n : ℕ} {T : List (Finset (Fin n))}
    (hshape : IsPartitionShape T) :
    ∃ p : Polynomial ℤ, tildePsi T = polyToRatT p :=
  ⟨psiFilling T, tildePsi_eq_psiFilling hshape⟩

/-- **Macdonald's formula in the affine Hecke algebra Laurent ring**: for every dominant
nonnegative weight $\lambda \in (\mathbb{Z}_{\ge 0}^n)_+$,
$P_\lambda(t) = \sum_{T \in B(\lambda)} \psi_T X^T$ in
$\mathbb{Z}[t^{\pm 1}][X_1^{\pm 1}, \dots, X_n^{\pm 1}]$. -/
theorem macdonald_formula_aha {n : ℕ} (lam : Fin n → ℕ) (hlam : Antitone lam) :
    hallLittlewoodP_aha (weightToInt lam) =
      ∑ T : {T : List (Finset (Fin n)) //
          T.map Finset.card = colLensOfWeight lam hlam ∧ IsSemistandard T},
        polyToLaurentZ (psiFilling T.1) •
          AddMonoidAlgebra.single (fillingContentInt T.1) (1 : LaurentZ) := by
  refine mapLaurentRingHom_injective toRatT_injective n ?_
  rw [hallLittlewoodP_aha_eq_sum_tildePsi lam hlam, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hshape : IsPartitionShape T.1 := isPartitionShape_of_map_card_eq_colLens hlam T.2.1
  rw [mapLaurentRingHom_smul, HeckeAlgebra.mapLaurentRingHom_single, map_one,
    ← RingHom.comp_apply, ← polyToRatT_def, tildePsi_eq_psiFilling hshape]

private lemma mvToLaurent_prod_X_pow {R : Type*} [CommRing R] {n : ℕ} (α : Fin n → ℕ) :
    HeckeAlgebra.mvToLaurent R n (∏ i : Fin n, MvPolynomial.X i ^ α i) =
      AddMonoidAlgebra.single (fun i ↦ (α i : ℤ)) (1 : R) := by
  have h1 : ∀ (i : Fin n) (m : ℕ),
      (AddMonoidAlgebra.single (Pi.single i (1 : ℤ) : Fin n → ℤ) (1 : R)) ^ m =
        AddMonoidAlgebra.single (Pi.single i (m : ℤ)) (1 : R) := by
    intro i m
    induction m with
    | zero => simp [AddMonoidAlgebra.one_def]
    | succ m ih =>
      rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, mul_one, ← Pi.single_add,
        Nat.cast_succ]
  have h2 : ∀ s : Finset (Fin n),
      (∏ i ∈ s, AddMonoidAlgebra.single (Pi.single i (α i : ℤ)) (1 : R)) =
        AddMonoidAlgebra.single (∑ i ∈ s, Pi.single i (α i : ℤ)) (1 : R) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [AddMonoidAlgebra.one_def]
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, AddMonoidAlgebra.single_mul_single, mul_one]
  simp_rw [map_prod, map_pow, HeckeAlgebra.mvToLaurent_X, h1, h2]
  congr 1
  funext k
  simp [Finset.sum_apply, Pi.single_apply]

private lemma mvToLaurent_monomial {R : Type*} [CommRing R] {n : ℕ} (d : Fin n →₀ ℕ) (r : R) :
    HeckeAlgebra.mvToLaurent R n (MvPolynomial.monomial d r) =
      AddMonoidAlgebra.single (fun i ↦ (d i : ℤ)) r := by
  rw [MvPolynomial.monomial_eq, map_mul, HeckeAlgebra.mvToLaurent_C,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ d.support) _ (fun _ _ ↦ pow_zero _),
    mvToLaurent_prod_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private lemma mvToLaurent_injective (R : Type*) [CommRing R] (n : ℕ) :
    Function.Injective (HeckeAlgebra.mvToLaurent R n) := by
  have hcoeff : ∀ (p : MvPolynomial (Fin n) R) (d : Fin n →₀ ℕ),
      (HeckeAlgebra.mvToLaurent R n p).coeff (fun i ↦ (d i : ℤ)) = p.coeff d := by
    intro p d
    induction p using MvPolynomial.induction_on' with
    | monomial x r =>
      rw [mvToLaurent_monomial, AddMonoidAlgebra.coeff_single, MvPolynomial.coeff_monomial,
        Finsupp.single_apply]
      have hiff : (fun i : Fin n ↦ (x i : ℤ)) = (fun i : Fin n ↦ (d i : ℤ)) ↔ x = d := by
        constructor
        · intro h
          ext i
          exact Int.ofNat.inj (congrFun h i)
        · rintro rfl; rfl
      by_cases hxd : x = d
      · simp [hxd]
      · simp [mt hiff.mp hxd, hxd]
    | add p q ihp ihq =>
      rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        Finsupp.add_apply, ihp, ihq]
  intro p q hpq
  ext d
  rw [← hcoeff p d, ← hcoeff q d, hpq]

private lemma youngDiagramOfWeight_rowLen_eq {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n)
    (hlam : Antitone (fun i : Fin n ↦ μ.rowLen i.1)) :
    youngDiagramOfWeight (fun i : Fin n ↦ μ.rowLen i.1) hlam = μ := by
  refine YoungDiagram.ext (Finset.ext fun ⟨r, c⟩ ↦ ?_)
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_youngDiagramOfWeight,
    YoungDiagram.mem_iff_lt_rowLen]
  refine ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨?_, hc⟩⟩
  have hr0 : (r, 0) ∈ μ := μ.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le c⟩)
    (YoungDiagram.mem_iff_lt_rowLen.mpr hc)
  exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp hr0) hμ

/-- **Macdonald's formula over $\mathbb{Z}[t]$** on canonical `TauCeti.hallLittlewoodP` and
`TauCeti.BoundedSSYT`: for every Young diagram $\mu$ with at most $n$ rows,
$P_\mu(X; t) = \sum_{T \in \mathrm{BoundedSSYT}(n, \mu)} \psi_T(t) X^T$ in
`MvPolynomial (Fin n) (Polynomial ℤ)`. -/
theorem macdonald_formula_hallLittlewoodP_poly (n : ℕ) {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    TauCeti.hallLittlewoodP (Polynomial ℤ) n μ Polynomial.X =
      ∑ T : TauCeti.BoundedSSYT n μ,
        MvPolynomial.C (psiBoundedSSYT T) * ∏ i : Fin n, MvPolynomial.X i ^ (T.1.content i.1) := by
  let lam : Fin n → ℕ := fun i ↦ μ.rowLen i.1
  have hlam : Antitone lam := fun _ _ hij ↦ μ.rowLen_anti _ _ hij
  have hμeq : youngDiagramOfWeight lam hlam = μ := youngDiagramOfWeight_rowLen_eq hμ hlam
  rw [← hμeq]
  refine MvPolynomial.map_injective polyToLaurentZ polyToLaurentZ_injective ?_
  refine mvToLaurent_injective LaurentZ n ?_
  rw [TauCeti.map_hallLittlewoodP, polyToLaurentZ_X, ← hallLittlewoodP_aha_eq_tauCeti lam hlam,
    macdonald_formula_aha lam hlam]
  simp only [map_sum]
  symm
  refine Fintype.sum_equiv (ssytEquivBoundedSSYT lam hlam).symm _ _ fun B ↦ ?_
  set T := (ssytEquivBoundedSSYT lam hlam).symm B
  have hTB : ssytEquivBoundedSSYT lam hlam T = B := Equiv.apply_symm_apply _ B
  rw [← hTB, map_mul, MvPolynomial.map_C, map_prod, map_mul, HeckeAlgebra.mvToLaurent_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← psiFilling_eq_psiBoundedSSYT hlam]
  have hprod :
      (∏ i : Fin n, MvPolynomial.map polyToLaurentZ
        (MvPolynomial.X i ^ ((ssytEquivBoundedSSYT lam hlam T).1.content i.1))) =
      ∏ i : Fin n, MvPolynomial.X i ^ (fillingContent T.1 i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow, MvPolynomial.map_X, content_ssytEquivBoundedSSYT lam hlam T i]
  rw [hprod, mvToLaurent_prod_X_pow]
  have hcont : (fun i : Fin n ↦ (fillingContent T.1 i : ℤ)) = fillingContentInt T.1 := by
    funext i
    rw [fillingContentInt_apply]
  rw [hcont]

/-- **Macdonald's monomial expansion formula** on canonical `TauCeti.hallLittlewoodP` and
`TauCeti.BoundedSSYT`: for every commutative ring $R$, parameter $t \in R$, number of variables
$n$, and Young diagram $\mu$ with $\mu'_1 \le n$,
$$P_\mu(X_0, \dots, X_{n-1}; t) = \sum_{T \in \mathrm{BoundedSSYT}(n, \mu)} \psi_T(t)\, X^T.$$ -/
theorem macdonald_formula_hallLittlewoodP (R : Type*) [CommRing R] (n : ℕ)
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (t : R) :
    TauCeti.hallLittlewoodP R n μ t =
      ∑ T : TauCeti.BoundedSSYT n μ,
        MvPolynomial.C (Polynomial.eval₂ (Int.castRingHom R) t (psiBoundedSSYT T)) *
          ∏ i : Fin n, MvPolynomial.X i ^ (T.1.content i.1) := by
  let φ : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) t
  have h := congrArg (MvPolynomial.map φ) (macdonald_formula_hallLittlewoodP_poly n hμ)
  rw [TauCeti.map_hallLittlewoodP, map_sum] at h
  have hX : φ Polynomial.X = t := Polynomial.eval₂_X (Int.castRingHom R) t
  rw [hX] at h
  rw [h]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [map_mul, MvPolynomial.map_C, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, MvPolynomial.map_X]

/-- Weight-indexed specialization of Macdonald's formula for dominant weights
$\lambda : \mathrm{Fin}\, n \to \mathbb{N}$. -/
theorem macdonald_formula_hallLittlewoodP_weight (R : Type*) [CommRing R] {n : ℕ}
    (lam : Fin n → ℕ) (hlam : Antitone lam) (t : R) :
    TauCeti.hallLittlewoodP R n (youngDiagramOfWeight lam hlam) t =
      ∑ T : TauCeti.BoundedSSYT n (youngDiagramOfWeight lam hlam),
        MvPolynomial.C (Polynomial.eval₂ (Int.castRingHom R) t (psiBoundedSSYT T)) *
          ∏ i : Fin n, MvPolynomial.X i ^ (T.1.content i.1) :=
  macdonald_formula_hallLittlewoodP R n (colLen_zero_youngDiagramOfWeight_le hlam) t

end EqualityAndMacdonaldFormula

/-! ### Concrete $n = 3$, $\lambda = (2, 1, 0)$ example and intended-domain non-vacuity -/

section ConcreteExampleN3

private lemma colLens_210 (h210 : Antitone (![2, 1, 0] : Fin 3 → ℕ)) :
    colLensOfWeight (![2, 1, 0] : Fin 3 → ℕ) h210 = [2, 1] := by
  have hr0 : (youngDiagramOfWeight (![2, 1, 0] : Fin 3 → ℕ) h210).rowLen 0 = 2 := by
    rw [rowLen_youngDiagramOfWeight h210 0]
    decide
  rw [colLensOfWeight_def, hr0]
  have hc0 : (youngDiagramOfWeight (![2, 1, 0] : Fin 3 → ℕ) h210).colLen 0 = 2 := by
    rw [colLen_youngDiagramOfWeight h210 0]; decide
  have hc1 : (youngDiagramOfWeight (![2, 1, 0] : Fin 3 → ℕ) h210).colLen 1 = 1 := by
    rw [colLen_youngDiagramOfWeight h210 1]; decide
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, hc0, hc1]

private lemma colPairSSYT_fin3_iff {F : Finset (Fin 3)} {k : Fin 3} (hF : F.card = 2) :
    ColPairSSYT F {k} ↔ ∃ x ∈ F, x ≤ k := by
  rw [colPairSSYT_def]
  refine ⟨fun ⟨hle, hrow⟩ ↦ ?_, fun ⟨x, hxF, hxk⟩ ↦ ?_⟩
  · let r : Fin ({k} : Finset (Fin 3)).card := ⟨0, by simp⟩
    exact ⟨Equiv.Perm.sortedGet F ⟨0, lt_of_lt_of_le r.2 hle⟩, Equiv.Perm.sortedGet_mem F _,
      Finset.mem_singleton.mp (Equiv.Perm.sortedGet_mem {k} r) ▸ hrow r⟩
  · have hpos : ({k} : Finset (Fin 3)).card ≤ F.card := by simp [hF]
    refine ⟨hpos, fun r ↦ ?_⟩
    have hr0 : r.1 = 0 := by have := r.2; simp at this; omega
    obtain ⟨q, hq⟩ : ∃ q : Fin F.card, Equiv.Perm.sortedGet F q = x := by
      have hmem : x ∈ (F.sort (· ≤ ·)) := (Finset.mem_sort (· ≤ ·)).mpr hxF
      obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨idx, by rwa [Finset.length_sort] at hidx⟩, ?_⟩
      rw [Equiv.Perm.sortedGet_def]
      exact hval
    have hle : Equiv.Perm.sortedGet F ⟨r.1, lt_of_lt_of_le r.2 hpos⟩ ≤ Equiv.Perm.sortedGet F q :=
      (Equiv.Perm.sortedGet_le_iff F _ _).mpr (Fin.le_def.mpr (by dsimp only; omega))
    rw [Finset.mem_singleton.mp (Equiv.Perm.sortedGet_mem {k} r)]
    exact hle.trans (hq ▸ hxk)

private lemma coeff_prod_X_pow {R : Type*} [CommRing R] {n : ℕ} (c : R) (f : Fin n → ℕ)
    (d : Fin n →₀ ℕ) :
    (MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ f i).coeff d =
      if (∀ i : Fin n, f i = d i) then c else 0 := by
  have hprod :
      MvPolynomial.C c * (∏ i : Fin n, MvPolynomial.X i ^ f i) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm f) c := by
    rw [MvPolynomial.monomial_eq,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    congr 1
  rw [hprod, MvPolynomial.coeff_monomial]
  have hiff : Finsupp.equivFunOnFinite.symm f = d ↔ ∀ i : Fin n, f i = d i := by
    constructor
    · intro h i
      have hi := congrArg (fun g : Fin n →₀ ℕ ↦ g i) h
      simpa using hi
    · intro h
      ext i
      simpa using h i
  by_cases hfd : ∀ i : Fin n, f i = d i
  · simp [hiff.mpr hfd, hfd]
  · simp [mt hiff.mp hfd, hfd]

/-- **Concrete evaluation at $n = 3$, $\lambda = (2, 1, 0)$ and intended-domain non-vacuity**:
the coefficient of $X_0 X_1 X_2$ in
`TauCeti.hallLittlewoodP (Polynomial ℤ) 3 (youngDiagramOfWeight ![2, 1, 0] _) Polynomial.X` equals
$(1 - t) + (1 - t^2)$, witnessing non-vacuity of `macdonald_formula_hallLittlewoodP` on its
intended domain. -/
theorem example_hallLittlewoodP_n3_210_coeff_111
    (h210 : Antitone (![2, 1, 0] : Fin 3 → ℕ)) :
    (TauCeti.hallLittlewoodP (Polynomial ℤ) 3
        (youngDiagramOfWeight (![2, 1, 0] : Fin 3 → ℕ) h210) Polynomial.X).coeff
        (Finsupp.equivFunOnFinite.symm (![1, 1, 1] : Fin 3 → ℕ)) =
      (1 - Polynomial.X) + (1 - Polynomial.X ^ 2) := by
  classical
  set lam : Fin 3 → ℕ := ![2, 1, 0]
  set d : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (![1, 1, 1] : Fin 3 → ℕ)
  rw [macdonald_formula_hallLittlewoodP_poly 3 (colLen_zero_youngDiagramOfWeight_le h210),
    MvPolynomial.coeff_sum]
  rw [← Fintype.sum_equiv (ssytEquivBoundedSSYT lam h210) _ _ fun _ ↦ rfl]
  have hterm : ∀ T : {T : List (Finset (Fin 3)) //
      T.map Finset.card = colLensOfWeight lam h210 ∧ IsSemistandard T},
      (MvPolynomial.C (psiBoundedSSYT (ssytEquivBoundedSSYT lam h210 T)) *
          ∏ i : Fin 3,
            MvPolynomial.X i ^ ((ssytEquivBoundedSSYT lam h210 T).1.content i.1)).coeff d =
      if (∀ i : Fin 3, fillingContent T.1 i = 1) then psiFilling T.1 else 0 := by
    intro T
    rw [coeff_prod_X_pow, ← psiFilling_eq_psiBoundedSSYT h210 T]
    have hiff :
        (∀ i : Fin 3, (ssytEquivBoundedSSYT lam h210 T).1.content i.1 = d i) ↔
          ∀ i : Fin 3, fillingContent T.1 i = 1 := by
      refine forall_congr' fun i ↦ ?_
      rw [content_ssytEquivBoundedSSYT lam h210 T i]
      fin_cases i <;> simp [d]
    simp [hiff]
  simp_rw [hterm, ← Finset.sum_filter]
  set T1 : {T : List (Finset (Fin 3)) //
      T.map Finset.card = colLensOfWeight lam h210 ∧ IsSemistandard T} :=
    ⟨[({0, 2} : Finset (Fin 3)), {1}], by
      refine ⟨by rw [colLens_210 h210]; decide, ?_⟩
      rw [isSemistandard_cons_cons]
      exact ⟨(colPairSSYT_fin3_iff (by decide)).mpr ⟨0, by decide, by decide⟩,
        isSemistandard_singleton _⟩⟩
  set T2 : {T : List (Finset (Fin 3)) //
      T.map Finset.card = colLensOfWeight lam h210 ∧ IsSemistandard T} :=
    ⟨[({0, 1} : Finset (Fin 3)), {2}], by
      refine ⟨by rw [colLens_210 h210]; decide, ?_⟩
      rw [isSemistandard_cons_cons]
      exact ⟨(colPairSSYT_fin3_iff (by decide)).mpr ⟨0, by decide, by decide⟩,
        isSemistandard_singleton _⟩⟩
  have hT12 : T1 ≠ T2 := by
    intro h
    have hval := congrArg Subtype.val h
    simp [T1, T2] at hval
  have hfilt :
      (Finset.univ.filter fun T : {T : List (Finset (Fin 3)) //
          T.map Finset.card = colLensOfWeight lam h210 ∧ IsSemistandard T} ↦
          ∀ i : Fin 3, fillingContent T.1 i = 1) = {T1, T2} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hcont
      obtain ⟨L, hLcard, hLss⟩ := T
      rw [colLens_210 h210] at hLcard
      rcases L with _ | ⟨F, _ | ⟨E, _ | ⟨G, rest⟩⟩⟩
      · simp at hLcard
      · simp at hLcard
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hLcard
        obtain ⟨hF, hE⟩ := hLcard
        obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hE
        have hFE : ColPairSSYT F {e} := ((isSemistandard_cons_cons F {e} []).mp hLss).1
        have hcont' : ∀ i : Fin 3,
            (if i ∈ F then 1 else 0) + (if i ∈ ({e} : Finset (Fin 3)) then 1 else 0) = 1 := by
          intro i
          have := hcont i
          simpa only [fillingContent_cons, fillingContent_nil, Pi.add_apply, Pi.zero_apply,
            add_zero, colVecNat_apply] using this
        have hF_eq : F = Finset.univ.erase e := by
          ext i
          have hi := hcont' i
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          by_cases h1 : i ∈ F <;> by_cases h2 : i = e <;> simp_all
        subst hF_eq
        fin_cases e
        · exfalso
          have := (colPairSSYT_fin3_iff hF).mp hFE
          revert this; decide
        · left
          ext1; change [Finset.univ.erase (1 : Fin 3), {1}] = [{0, 2}, {1}]; decide
        · right
          ext1; change [Finset.univ.erase (2 : Fin 3), {2}] = [{0, 1}, {2}]; decide
      · simp at hLcard
    · rintro (rfl | rfl)
      · intro i
        fin_cases i <;>
          simp [T1, fillingContent_cons, fillingContent_nil, colVecNat_apply]
      · intro i
        fin_cases i <;>
          simp [T2, fillingContent_cons, fillingContent_nil, colVecNat_apply]
  rw [hfilt, Finset.sum_pair hT12, psiFilling_example_12_3, psiFilling_example_13_2]

end ConcreteExampleN3

end Papers.arxiv_2407_14652

end
