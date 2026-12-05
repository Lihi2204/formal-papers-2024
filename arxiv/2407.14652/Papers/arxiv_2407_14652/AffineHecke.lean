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

public import Papers.arxiv_2407_14652.SymmetricGroup
public import PaperLib.RepresentationTheory.HeckeAlgebra.SatakeGL
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Affine Hecke Algebra, Satake Isomorphism, and Hall--Littlewood Polynomials

This module formalizes Section 3 and Section 4.1 of `arXiv:2407.14652`: the base Laurent ring
$\mathbb{Z}[t^{\pm 1}]$ and its fraction field $\mathbb{Z}(t^{\pm 1})$, the finite and affine
Hecke algebras of type $\mathrm{GL}_n$, the finite Hecke symmetrizer $\mathbf{1}_0$ and
parabolic symmetrizers $\mathbf{1}_\lambda$ and $\mathbf{1}^\lambda$, the Poincaré polynomials
$W_0(t)$ and $W_\lambda(t)$, Lusztig's commutation relations between the $T_i$ and $X^\mu$,
the action of $T_{u_I}$ and $\mathbf{1}_0$ on fundamental-weight monomials $X^{\varpi_k}$,
the PBW basis theorem, the integral and localized Satake isomorphisms, and the affine Hecke
algebra definition of Hall--Littlewood $P$-polynomials together with their shift identity and
equality with `TauCeti.hallLittlewoodP`.

## Main declarations

* `Papers.arxiv_2407_14652.LaurentZ`, `tParam`, `tUnit`, `RatT`, `tUnitRat`, `Hfin`, `H`,
  `HRat`, `LaurentX`: paper rings and Hecke algebras.
* `Papers.arxiv_2407_14652.oneZeroFin`, `oneZeroH`, `oneLambdaFin`, `oneLambda`,
  `oneUpLambdaFin`, `oneUpLambda`, `W0`, `WLambda`: symmetrizers and Poincaré polynomials.
* `Papers.arxiv_2407_14652.t_smul_invT_eq`, `T_mul_Tw_cases`, `Tw_mul_eq_of_length_add`,
  `Tw_mul_oneZero`, `oneZero_mul_self`, `oneZero_eq_oneUpLambda_mul_oneLambda`,
  `oneLambda_mul_oneZero`: finite Hecke symmetrizer identities.
* `Papers.arxiv_2407_14652.lusztig_commutation_exact`, `lusztig_commutation`,
  `T_mul_Xpow_mul_T_of_dot_one`, `T_mul_Xpow_of_dot_zero`,
  `counterexample_TwXmucommutesifwfixesmu`, `Tw_mul_Xpow_of_mem_parabolic`,
  `Tw_mul_Xpow_of_antitone`, `Tw_uCol_mul_Xpow_fundWeight`, `oneZero_mul_Xpow_fundWeight`:
  commutation relations between $T$ and $X$, Grassmannian action on $X^{\varpi_k}$, and the
  counterexample and sharp repair for non-dominant stabilizer commutation.
* `Papers.arxiv_2407_14652.affineHecke_basisXpowTw`, `counterexample_satake_over_laurentZ`,
  `centerAlgEquiv`, `centerMulOneZeroEquiv`, `satake_integral_inclusion_and_center`,
  `satakeAlgEquivRatT`, `satake_isomorphism_over_ratT`: PBW basis theorem, counterexample to
  the integral equality $\mathbf{1}_0 H \mathbf{1}_0 = Z(H)\mathbf{1}_0$ over
  $\mathbb{Z}[t^{\pm 1}]$, integral Satake inclusion, and full Satake isomorphism over
  $\mathbb{Z}(t^{\pm 1})$.
* `Papers.arxiv_2407_14652.hallLittlewoodP_aha`,
  `WLambda_smul_hallLittlewoodP_aha_mul_oneZero`, `hallLittlewoodP_aha_mem_symmetric`,
  `hallLittlewoodP_aha_shift`, `hallLittlewoodP_aha_eq_tauCeti`: affine Hecke algebra
  Hall--Littlewood $P$-polynomials and equivalence with `TauCeti.hallLittlewoodP`.

## Source correspondence

Compiled source: `Klostermann_arxiv.tex` (`arXiv:2407.14652`):

* `\label{ahadef}`, `\label{quadTi}`--`\label{XaffHeckerelsF}` (§3.1): `LaurentZ`, `tParam`,
  `tUnit`, `Hfin`, `H`, `LaurentX`.
* `\label{tT_iinv}`, `\label{TuveqTuTv}` (§3.1): `t_smul_invT_eq_fin`,
  `t_smul_invT_eq`, `T_mul_Tw_cases`, `Tw_mul_eq_of_length_add`.
* `\label{10def}`, `\label{eq:1lambda10}` (§3.2):
  `oneZeroH`, `oneLambda`, `oneUpLambda`, `W0`, `WLambda`, `Tw_mul_oneZero`, `oneZero_mul_self`,
  `oneZero_eq_oneUpLambda_mul_oneLambda`, `oneLambda_mul_oneZero`.
* `\label{Lusztig}`,
  `\label{10Xomegak}` (§3.3): `lusztig_commutation`, `T_mul_Xpow_mul_T_of_dot_one`,
  `T_mul_Xpow_of_dot_zero`, `counterexample_TwXmucommutesifwfixesmu`,
  `Tw_mul_Xpow_of_mem_parabolic`, `Tw_mul_Xpow_of_antitone`, `Tw_uCol_mul_Xpow_fundWeight`,
  `oneZero_mul_Xpow_fundWeight`.
* §3.4 (Macdonald (4.2.6) & Satake isomorphism): `affineHecke_basisXpowTw`,
  `counterexample_satake_over_laurentZ`, `satake_integral_inclusion_and_center`,
  `satake_isomorphism_over_ratT`.
* `\label{Wlambdadef}`, `\label{Plambdadef}` (§4.1): `hallLittlewoodP_aha`,
  `WLambda_smul_hallLittlewoodP_aha_mul_oneZero`, `hallLittlewoodP_aha_mem_symmetric`,
  `hallLittlewoodP_aha_shift`, `hallLittlewoodP_aha_eq_tauCeti`.

## Formalization Notes

* `\label{TwXmucommutesifwfixesmu}` (§3.3, `arXiv:2407.14652`): the stated commutation
  $T_w X^\mu = X^\mu T_w$ for arbitrary $\mu \in \mathbb{Z}^n$ and $w \in S_{n, \mu}$ does not
  hold for non-dominant weights (`counterexample_TwXmucommutesifwfixesmu` at $n = 3$,
  $\mu = (1, 0, 1)$, $w = s_1 s_2 s_1$). The sharp statement holds for dominant weights
  $\mu \in (\mathbb{Z}^n)_+$ (`Tw_mul_Xpow_of_antitone`) and more generally for $w$ in the
  standard parabolic subgroup generated by $\{s_i \mid (\mu, \alpha_i) = 0\}$
  (`Tw_mul_Xpow_of_mem_parabolic`).
* Satake isomorphism (§3.4, `arXiv:2407.14652`): over $\mathbb{Z}[t^{\pm 1}]$, the inclusion
  $\mathbf{1}_0 H \mathbf{1}_0 \subseteq Z(H) \mathbf{1}_0$ is strict for $n \ge 2$
  (`counterexample_satake_over_laurentZ` shows $\mathbf{1}_0 \notin \mathbf{1}_0 H \mathbf{1}_0$
  for $n = 2$), while equality and the spherical algebra isomorphism hold after inverting
  $W_0(t)$, in particular over $\mathbb{Z}(t^{\pm 1})$ (`satake_isomorphism_over_ratT`).
-/

public section

namespace Papers.arxiv_2407_14652

open TauCeti TauCeti.BraidGroup

/-! ### Base rings, finite and affine Hecke algebras, and symmetrizers -/

section BaseRingsAndSymmetrizers

/-- The Laurent polynomial ring $\mathbb{Z}[t^{\pm 1}]$. -/
abbrev LaurentZ : Type := LaurentPolynomial ℤ

/-- The indeterminate $t \in \mathbb{Z}[t^{\pm 1}]$. -/
noncomputable def tParam : LaurentZ := LaurentPolynomial.T 1

theorem tParam_def : tParam = LaurentPolynomial.T 1 := (rfl)

/-- The indeterminate $t$ regarded as a unit of $\mathbb{Z}[t^{\pm 1}]$. -/
noncomputable def tUnit : LaurentZˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; simp
  inv_val := by rw [← LaurentPolynomial.T_add]; simp

@[simp]
theorem val_tUnit : (tUnit : LaurentZ) = tParam := (rfl)

@[simp]
theorem val_inv_tUnit : ((tUnit⁻¹ : LaurentZˣ) : LaurentZ) = LaurentPolynomial.T (-1) := (rfl)

/-- The indeterminate $t$ is distinct from $1$ in $\mathbb{Z}[t^{\pm 1}]$. -/
theorem tParam_ne_one : tParam ≠ 1 := by
  intro h
  have hc := congrArg (fun f : LaurentZ ↦ f.coeff 1) h
  have h1 : (LaurentPolynomial.T (1 : ℤ) : LaurentZ).coeff 1 = 1 := by
    rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single]
    simp
  have h0 : (1 : LaurentZ).coeff 1 = 0 := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
    simp
  rw [tParam_def, h1, h0] at hc
  omega

/-- The element $1 - t$ is nonzero in $\mathbb{Z}[t^{\pm 1}]$. -/
theorem one_sub_tParam_ne_zero : (1 : LaurentZ) - tParam ≠ 0 :=
  sub_ne_zero.mpr tParam_ne_one.symm

/-- The fraction field $\mathbb{Z}(t^{\pm 1})$ of $\mathbb{Z}[t^{\pm 1}]$. -/
abbrev RatT : Type := FractionRing LaurentZ

/-- The unit $t$ inside the fraction field $\mathbb{Z}(t^{\pm 1})$. -/
noncomputable def tUnitRat : RatTˣ :=
  Units.map (algebraMap LaurentZ RatT).toMonoidHom tUnit

theorem tUnitRat_def :
    tUnitRat = Units.map (algebraMap LaurentZ RatT).toMonoidHom tUnit := (rfl)

@[simp]
theorem val_tUnitRat : (tUnitRat : RatT) = algebraMap LaurentZ RatT tParam := (rfl)

/-- The finite Hecke algebra of type $\mathrm{GL}_n$ over $\mathbb{Z}[t^{\pm 1}]$. -/
abbrev Hfin (n : ℕ) : Type := HeckeAlgebra.FiniteGL LaurentZ tUnit n

/-- The affine Hecke algebra of type $\mathrm{GL}_n$ over $\mathbb{Z}[t^{\pm 1}]$. -/
abbrev H (n : ℕ) : Type := HeckeAlgebra.AffineGL LaurentZ tUnit n

/-- The affine Hecke algebra of type $\mathrm{GL}_n$ over $\mathbb{Z}(t^{\pm 1})$. -/
abbrev HRat (n : ℕ) : Type := HeckeAlgebra.AffineGL RatT tUnitRat n

/-- The Laurent polynomial ring $\mathbb{Z}[t^{\pm 1}][X_1^{\pm 1}, \dots, X_n^{\pm 1}]$. -/
abbrev LaurentX (n : ℕ) : Type := AddMonoidAlgebra LaurentZ (Fin n → ℤ)

private noncomputable def evalLaurentZ (u : ℤˣ) : LaurentZ →+* ℤ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℤ)
    { toFun := fun k ↦ ((u ^ (Multiplicative.toAdd k) : ℤˣ) : ℤ)
      map_one' := by simp
      map_mul' := fun a b ↦ by simp [zpow_add] }
    (fun _ _ ↦ Commute.all _ _)

private lemma evalLaurentZ_T (u : ℤˣ) (k : ℤ) :
    evalLaurentZ u (LaurentPolynomial.T k) = ((u ^ k : ℤˣ) : ℤ) := by
  have hT : (LaurentPolynomial.T k : LaurentZ) = AddMonoidAlgebra.single k (1 : ℤ) := rfl
  rw [evalLaurentZ, hT, AddMonoidAlgebra.liftNCRingHom_single]
  simp

private lemma evalLaurentZ_tParam (u : ℤˣ) : evalLaurentZ u tParam = (u : ℤ) := by
  rw [tParam_def, evalLaurentZ_T, zpow_one]

/-- The finite Hecke symmetrizer $\mathbf{1}_0 = \sum_{w \in S_n} T_w$ inside `Hfin n`. -/
noncomputable def oneZeroFin (n : ℕ) : Hfin n :=
  HeckeAlgebra.FiniteGL.oneZero tUnit n

theorem oneZeroFin_def (n : ℕ) :
    oneZeroFin n = HeckeAlgebra.FiniteGL.oneZero tUnit n := (rfl)

/-- The finite Hecke symmetrizer $\mathbf{1}_0 = \sum_{w \in S_n} T_w$ inside `H n`. -/
noncomputable def oneZeroH (n : ℕ) : H n :=
  HeckeAlgebra.AffineGL.oneZero tUnit n

theorem oneZeroH_def (n : ℕ) :
    oneZeroH n = HeckeAlgebra.AffineGL.oneZero tUnit n := (rfl)

@[simp]
theorem ofFinite_oneZeroFin (n : ℕ) :
    HeckeAlgebra.AffineGL.ofFinite tUnit (oneZeroFin n) = oneZeroH n :=
  (HeckeAlgebra.AffineGL.oneZero_def tUnit n).symm

/-- Expansion of `oneZeroH n` as $\sum_{w \in S_n} T_w$. -/
theorem oneZeroH_eq_sum (n : ℕ) :
    oneZeroH n = ∑ w : Equiv.Perm (Fin n), HeckeAlgebra.AffineGL.Tw tUnit w :=
  HeckeAlgebra.AffineGL.oneZero_eq_sum

/-- The stabilizer symmetrizer $\mathbf{1}_\lambda = \sum_{w \in S_{n, \lambda}} T_w$ inside
`Hfin n`. -/
noncomputable def oneLambdaFin {n : ℕ} (lam : Fin n → ℤ) : Hfin n :=
  let _ := Fintype.ofFinite (stabSubgroup lam)
  ∑ w : stabSubgroup lam, HeckeAlgebra.FiniteGL.Tw tUnit w.1

/-- Expansion of `oneLambdaFin lam` over any `Fintype` enumeration of `stabSubgroup lam`. -/
theorem oneLambdaFin_eq_sum {n : ℕ} (lam : Fin n → ℤ) [Fintype (stabSubgroup lam)] :
    oneLambdaFin lam = ∑ w : stabSubgroup lam, HeckeAlgebra.FiniteGL.Tw tUnit w.1 := by
  rw [oneLambdaFin, Subsingleton.elim (Fintype.ofFinite (stabSubgroup lam))
    (inferInstance : Fintype (stabSubgroup lam))]

private lemma stabilizerGenSet_eq_setOf_eq {n : ℕ} (lam : Fin n → ℤ) :
    {i : Fin (n - 1) | lam (strand i) = lam (strandSucc i)} =
      HeckeAlgebra.stabilizerGenSet lam := by
  ext i
  rw [Set.mem_ofPred_eq, HeckeAlgebra.mem_stabilizerGenSet_iff]

/-- For a dominant weight $\lambda \in \mathbb{Z}^n$, `oneLambdaFin lam` coincides with the
parabolic symmetrizer of `HeckeAlgebra.stabilizerGenSet lam`. -/
theorem oneLambdaFin_eq_parabolicSymm {n : ℕ} {lam : Fin n → ℤ} (hlam : Antitone lam) :
    oneLambdaFin lam =
      HeckeAlgebra.FiniteGL.parabolicSymm tUnit (HeckeAlgebra.stabilizerGenSet lam) := by
  let _ := Fintype.ofFinite (stabSubgroup lam)
  let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic (HeckeAlgebra.stabilizerGenSet lam))
  rw [oneLambdaFin_eq_sum, HeckeAlgebra.FiniteGL.parabolicSymm_eq_sum]
  have hsub : stabSubgroup lam =
      (permCoxeterSystem n).parabolic (HeckeAlgebra.stabilizerGenSet lam) := by
    rw [stabSubgroup_eq_parabolic hlam, stabilizerGenSet_eq_setOf_eq]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun w ↦ by rw [hsub]) _ _ fun w ↦ rfl

/-- The stabilizer symmetrizer $\mathbf{1}_\lambda = \sum_{w \in S_{n, \lambda}} T_w$ inside
`H n`. -/
noncomputable def oneLambda {n : ℕ} (lam : Fin n → ℤ) : H n :=
  HeckeAlgebra.AffineGL.ofFinite tUnit (oneLambdaFin lam)

theorem oneLambda_def {n : ℕ} (lam : Fin n → ℤ) :
    oneLambda lam = HeckeAlgebra.AffineGL.ofFinite tUnit (oneLambdaFin lam) := (rfl)

@[simp]
theorem ofFinite_oneLambdaFin {n : ℕ} (lam : Fin n → ℤ) :
    HeckeAlgebra.AffineGL.ofFinite tUnit (oneLambdaFin lam) = oneLambda lam := (rfl)

/-- Expansion of `oneLambda lam` over any `Fintype` enumeration of `stabSubgroup lam`. -/
theorem oneLambda_eq_sum {n : ℕ} (lam : Fin n → ℤ) [Fintype (stabSubgroup lam)] :
    oneLambda lam = ∑ w : stabSubgroup lam, HeckeAlgebra.AffineGL.Tw tUnit w.1 := by
  rw [oneLambda_def, oneLambdaFin_eq_sum, map_sum]
  simp only [HeckeAlgebra.AffineGL.ofFinite_Tw]

/-- For a dominant weight $\lambda \in \mathbb{Z}^n$, `oneLambda lam` coincides with the affine
parabolic symmetrizer of `HeckeAlgebra.stabilizerGenSet lam`. -/
theorem oneLambda_eq_parabolicSymm {n : ℕ} {lam : Fin n → ℤ} (hlam : Antitone lam) :
    oneLambda lam =
      HeckeAlgebra.AffineGL.parabolicSymm tUnit (HeckeAlgebra.stabilizerGenSet lam) := by
  rw [oneLambda_def, oneLambdaFin_eq_parabolicSymm hlam, HeckeAlgebra.AffineGL.parabolicSymm_def]

/-- The minimal coset representative sum $\mathbf{1}^\lambda = \sum_{w \in S_n^\lambda} T_w$
inside `Hfin n`. -/
noncomputable def oneUpLambdaFin {n : ℕ} (lam : Fin n → ℤ) : Hfin n :=
  let _ := Fintype.ofFinite (minCosetReps lam)
  ∑ w : minCosetReps lam, HeckeAlgebra.FiniteGL.Tw tUnit w.1

/-- Expansion of `oneUpLambdaFin lam` over any `Fintype` enumeration of `minCosetReps lam`. -/
theorem oneUpLambdaFin_eq_sum {n : ℕ} (lam : Fin n → ℤ) [Fintype (minCosetReps lam)] :
    oneUpLambdaFin lam = ∑ w : minCosetReps lam, HeckeAlgebra.FiniteGL.Tw tUnit w.1 := by
  rw [oneUpLambdaFin, Subsingleton.elim (Fintype.ofFinite (minCosetReps lam))
    (inferInstance : Fintype (minCosetReps lam))]

/-- The minimal coset representative sum $\mathbf{1}^\lambda = \sum_{w \in S_n^\lambda} T_w$
inside `H n`. -/
noncomputable def oneUpLambda {n : ℕ} (lam : Fin n → ℤ) : H n :=
  HeckeAlgebra.AffineGL.ofFinite tUnit (oneUpLambdaFin lam)

theorem oneUpLambda_def {n : ℕ} (lam : Fin n → ℤ) :
    oneUpLambda lam = HeckeAlgebra.AffineGL.ofFinite tUnit (oneUpLambdaFin lam) := (rfl)

@[simp]
theorem ofFinite_oneUpLambdaFin {n : ℕ} (lam : Fin n → ℤ) :
    HeckeAlgebra.AffineGL.ofFinite tUnit (oneUpLambdaFin lam) = oneUpLambda lam := (rfl)

/-- Expansion of `oneUpLambda lam` over any `Fintype` enumeration of `minCosetReps lam`. -/
theorem oneUpLambda_eq_sum {n : ℕ} (lam : Fin n → ℤ) [Fintype (minCosetReps lam)] :
    oneUpLambda lam = ∑ w : minCosetReps lam, HeckeAlgebra.AffineGL.Tw tUnit w.1 := by
  rw [oneUpLambda_def, oneUpLambdaFin_eq_sum, map_sum]
  simp only [HeckeAlgebra.AffineGL.ofFinite_Tw]

/-- For $k \le n$, `oneUpLambda (fundWeight n k)` expands as $\sum_{I \in B(\varpi_k)} T_{u_I}$. -/
theorem oneUpLambda_fundWeight {n k : ℕ} (hk : k ≤ n) :
    oneUpLambda (fundWeight n k) =
      ∑ I : Col n k, HeckeAlgebra.AffineGL.Tw tUnit (uCol I.1) := by
  let _ := Fintype.ofFinite (minCosetReps (fundWeight n k))
  rw [oneUpLambda_eq_sum]
  exact (Fintype.sum_equiv (uColEquiv hk) _ _ fun I ↦ by simp).symm

/-- The Poincaré polynomial $W_0(t) = \sum_{w \in S_n} t^{\ell(w)} \in \mathbb{Z}[t^{\pm 1}]$. -/
noncomputable def W0 (n : ℕ) : LaurentZ :=
  HeckeAlgebra.FiniteGL.poincarePolyUniv tUnit n

theorem W0_def (n : ℕ) : W0 n = HeckeAlgebra.FiniteGL.poincarePolyUniv tUnit n := (rfl)

/-- Expansion of $W_0(t)$ as $\sum_{w \in S_n} t^{\ell(w)}$. -/
theorem W0_eq_sum (n : ℕ) :
    W0 n = ∑ w : Equiv.Perm (Fin n), tParam ^ (permCoxeterSystem n).length w := by
  let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic Set.univ)
  rw [W0_def, HeckeAlgebra.FiniteGL.poincarePolyUniv_eq_poincarePoly_univ,
    HeckeAlgebra.FiniteGL.poincarePoly_eq_sum,
    (permCoxeterSystem n).sum_parabolic_univ
      (fun w ↦ (tUnit : LaurentZ) ^ (permCoxeterSystem n).length w)]
  simp only [val_tUnit]

/-- The Poincaré polynomial $W_0(t)$ is nonzero in $\mathbb{Z}[t^{\pm 1}]$. -/
theorem W0_ne_zero (n : ℕ) : W0 n ≠ 0 := by
  intro h
  have hev := congrArg (evalLaurentZ 1) h
  rw [W0_eq_sum, map_sum, map_zero] at hev
  have hsum :
      (∑ w : Equiv.Perm (Fin n),
        evalLaurentZ 1 (tParam ^ (permCoxeterSystem n).length w)) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℤ) := by
    simp [evalLaurentZ_tParam]
  rw [hsum] at hev
  have hpos : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
  omega

/-- The stabilizer Poincaré polynomial
$W_\lambda(t) = \sum_{w \in S_{n, \lambda}} t^{\ell(w)} \in \mathbb{Z}[t^{\pm 1}]$. -/
noncomputable def WLambda {n : ℕ} (lam : Fin n → ℤ) : LaurentZ :=
  let _ := Fintype.ofFinite (stabSubgroup lam)
  ∑ w : stabSubgroup lam, tParam ^ (permCoxeterSystem n).length w.1

/-- Expansion of `WLambda lam` over any `Fintype` enumeration of `stabSubgroup lam`. -/
theorem WLambda_eq_sum {n : ℕ} (lam : Fin n → ℤ) [Fintype (stabSubgroup lam)] :
    WLambda lam = ∑ w : stabSubgroup lam, tParam ^ (permCoxeterSystem n).length w.1 := by
  rw [WLambda, Subsingleton.elim (Fintype.ofFinite (stabSubgroup lam))
    (inferInstance : Fintype (stabSubgroup lam))]

/-- For a dominant weight $\lambda \in \mathbb{Z}^n$, $W_\lambda(t)$ coincides with the parabolic
Poincaré polynomial of `HeckeAlgebra.stabilizerGenSet lam`. -/
theorem WLambda_eq_poincarePoly {n : ℕ} {lam : Fin n → ℤ} (hlam : Antitone lam) :
    WLambda lam =
      HeckeAlgebra.FiniteGL.poincarePoly tUnit (HeckeAlgebra.stabilizerGenSet lam) := by
  let _ := Fintype.ofFinite (stabSubgroup lam)
  let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic (HeckeAlgebra.stabilizerGenSet lam))
  rw [WLambda_eq_sum, HeckeAlgebra.FiniteGL.poincarePoly_eq_sum]
  have hsub : stabSubgroup lam =
      (permCoxeterSystem n).parabolic (HeckeAlgebra.stabilizerGenSet lam) := by
    rw [stabSubgroup_eq_parabolic hlam, stabilizerGenSet_eq_setOf_eq]
  refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun w ↦ by rw [hsub]) _ _ fun w ↦ by
    simp only [val_tUnit, Equiv.subtypeEquivRight_apply_coe]

/-- The stabilizer Poincaré polynomial $W_\lambda(t)$ is nonzero in $\mathbb{Z}[t^{\pm 1}]$,
since evaluating at $t = 1$ gives $\# S_{n, \lambda} \ge 1$. -/
theorem WLambda_ne_zero {n : ℕ} (lam : Fin n → ℤ) : WLambda lam ≠ 0 := by
  let _ := Fintype.ofFinite (stabSubgroup lam)
  intro h
  have hev := congrArg (evalLaurentZ 1) h
  rw [WLambda_eq_sum, map_sum, map_zero] at hev
  have hsum :
      (∑ w : stabSubgroup lam,
        evalLaurentZ 1 (tParam ^ (permCoxeterSystem n).length w.1)) =
        (Fintype.card (stabSubgroup lam) : ℤ) := by
    simp [evalLaurentZ_tParam]
  rw [hsum] at hev
  have hne : Nonempty (stabSubgroup lam) := ⟨⟨1, (stabSubgroup lam).one_mem⟩⟩
  have hpos : 0 < Fintype.card (stabSubgroup lam) := Fintype.card_pos
  omega

end BaseRingsAndSymmetrizers

/-! ### Finite Hecke symmetrizer identities -/

section SymmetrizerIdentities

variable {n : ℕ}

/-- Equivalent form of the quadratic relation in `Hfin n`: $t T_i^{-1} = T_i + 1 - t$. -/
theorem t_smul_invT_eq_fin (i : Fin (n - 1)) :
    tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit i)⁻¹ : Hfin n) =
      HeckeAlgebra.FiniteGL.T tUnit i + algebraMap LaurentZ (Hfin n) (1 - tParam) :=
  HeckeAlgebra.FiniteGL.t_smul_invT i

/-- Equivalent form of the quadratic relation in `H n`: $t T_i^{-1} = T_i + 1 - t$. -/
theorem t_smul_invT_eq (i : Fin (n - 1)) :
    tParam • (↑(HeckeAlgebra.AffineGL.unitT tUnit i)⁻¹ : H n) =
      HeckeAlgebra.AffineGL.T tUnit i + algebraMap LaurentZ (H n) (1 - tParam) :=
  HeckeAlgebra.AffineGL.t_smul_invT i

/-- Left multiplication of $T_w$ by $T_i$ according to whether $s_i w < w$ or $s_i w > w$. -/
theorem T_mul_Tw_cases (i : Fin (n - 1)) (w : Equiv.Perm (Fin n)) :
    (¬ (permCoxeterSystem n).IsLeftDescent w i →
      HeckeAlgebra.AffineGL.T tUnit i * HeckeAlgebra.AffineGL.Tw tUnit w =
        HeckeAlgebra.AffineGL.Tw tUnit ((permCoxeterSystem n).simple i * w)) ∧
    ((permCoxeterSystem n).IsLeftDescent w i →
      HeckeAlgebra.AffineGL.T tUnit i * HeckeAlgebra.AffineGL.Tw tUnit w =
        (tParam - 1) • HeckeAlgebra.AffineGL.Tw tUnit w +
          tParam • HeckeAlgebra.AffineGL.Tw tUnit ((permCoxeterSystem n).simple i * w)) :=
  ⟨fun h ↦ HeckeAlgebra.AffineGL.T_mul_Tw_of_not_isLeftDescent h,
   fun h ↦ HeckeAlgebra.AffineGL.T_mul_Tw_of_isLeftDescent h⟩

/-- Multiplicativity of $T_w$ along length-additive products: $T_{uv} = T_u T_v$ when
$\ell(uv) = \ell(u) + \ell(v)$. -/
theorem Tw_mul_eq_of_length_add {u v : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).length (u * v) =
      (permCoxeterSystem n).length u + (permCoxeterSystem n).length v) :
    HeckeAlgebra.AffineGL.Tw tUnit (u * v) =
      HeckeAlgebra.AffineGL.Tw tUnit u * HeckeAlgebra.AffineGL.Tw tUnit v :=
  (HeckeAlgebra.AffineGL.Tw_mul_Tw h).symm

/-- Left multiplication of $\mathbf{1}_0$ by $T_i$ scales by $t$. -/
theorem T_mul_oneZero (i : Fin (n - 1)) :
    HeckeAlgebra.AffineGL.T tUnit i * oneZeroH n = tParam • oneZeroH n :=
  HeckeAlgebra.AffineGL.T_mul_oneZero i

/-- Right multiplication of $\mathbf{1}_0$ by $T_i$ scales by $t$. -/
theorem oneZero_mul_T (i : Fin (n - 1)) :
    oneZeroH n * HeckeAlgebra.AffineGL.T tUnit i = tParam • oneZeroH n :=
  HeckeAlgebra.AffineGL.oneZero_mul_T i

/-- Left multiplication of $\mathbf{1}_0$ by $T_w$ scales by $t^{\ell(w)}$. -/
theorem Tw_mul_oneZero (w : Equiv.Perm (Fin n)) :
    HeckeAlgebra.AffineGL.Tw tUnit w * oneZeroH n =
      tParam ^ (permCoxeterSystem n).length w • oneZeroH n :=
  HeckeAlgebra.AffineGL.Tw_mul_oneZero w

/-- Right multiplication of $\mathbf{1}_0$ by $T_w$ scales by $t^{\ell(w)}$. -/
theorem oneZero_mul_Tw (w : Equiv.Perm (Fin n)) :
    oneZeroH n * HeckeAlgebra.AffineGL.Tw tUnit w =
      tParam ^ (permCoxeterSystem n).length w • oneZeroH n :=
  HeckeAlgebra.AffineGL.oneZero_mul_Tw w

/-- Quasi-idempotence of the symmetrizer in `Hfin n`: $\mathbf{1}_0^2 = W_0(t) \mathbf{1}_0$. -/
theorem oneZeroFin_mul_self (n : ℕ) : oneZeroFin n * oneZeroFin n = W0 n • oneZeroFin n :=
  HeckeAlgebra.FiniteGL.oneZero_mul_oneZero

/-- Quasi-idempotence of the symmetrizer in `H n`: $\mathbf{1}_0^2 = W_0(t) \mathbf{1}_0$. -/
theorem oneZero_mul_self (n : ℕ) : oneZeroH n * oneZeroH n = W0 n • oneZeroH n :=
  HeckeAlgebra.AffineGL.oneZero_mul_oneZero

/-- Parabolic factorization of $\mathbf{1}_0$ in `Hfin n`: for dominant $\lambda$,
$\mathbf{1}_0 = \mathbf{1}^\lambda \mathbf{1}_\lambda$. -/
theorem oneZeroFin_eq_oneUpLambdaFin_mul_oneLambdaFin {lam : Fin n → ℤ} (hlam : Antitone lam) :
    oneZeroFin n = oneUpLambdaFin lam * oneLambdaFin lam := by
  let _ := Fintype.ofFinite (minCosetReps lam)
  let _ := Fintype.ofFinite
    {u : Equiv.Perm (Fin n) //
      (permCoxeterSystem n).IsMinimalCosetRep (HeckeAlgebra.stabilizerGenSet lam) u}
  rw [oneZeroFin_def, oneUpLambdaFin_eq_sum, oneLambdaFin_eq_parabolicSymm hlam,
    HeckeAlgebra.FiniteGL.oneZero_eq_sum_mul_parabolicSymm (HeckeAlgebra.stabilizerGenSet lam)]
  congr 1
  have hiff : ∀ u : Equiv.Perm (Fin n),
      u ∈ minCosetReps lam ↔
        (permCoxeterSystem n).IsMinimalCosetRep (HeckeAlgebra.stabilizerGenSet lam) u := by
    intro u
    rw [minCosetReps_eq_isMinimalCosetRep hlam, stabilizerGenSet_eq_setOf_eq, Set.mem_ofPred_eq]
  exact (Fintype.sum_equiv (Equiv.subtypeEquivRight hiff) _ _ fun _ ↦ rfl).symm

/-- Parabolic factorization of $\mathbf{1}_0$ in `H n`: for dominant $\lambda$,
$\mathbf{1}_0 = \mathbf{1}^\lambda \mathbf{1}_\lambda$. -/
theorem oneZero_eq_oneUpLambda_mul_oneLambda {lam : Fin n → ℤ} (hlam : Antitone lam) :
    oneZeroH n = oneUpLambda lam * oneLambda lam := by
  rw [← ofFinite_oneZeroFin, oneZeroFin_eq_oneUpLambdaFin_mul_oneLambdaFin hlam, map_mul,
    ofFinite_oneUpLambdaFin, ofFinite_oneLambdaFin]

/-- Left multiplication of $\mathbf{1}_0$ by $\mathbf{1}_\lambda$ scales by $W_\lambda(t)$ for
every weight $\lambda \in \mathbb{Z}^n$. -/
theorem oneLambda_mul_oneZero (lam : Fin n → ℤ) :
    oneLambda lam * oneZeroH n = WLambda lam • oneZeroH n := by
  let _ := Fintype.ofFinite (stabSubgroup lam)
  rw [oneLambda_eq_sum, WLambda_eq_sum, Finset.sum_mul, Finset.sum_smul]
  exact Finset.sum_congr rfl fun w _ ↦ Tw_mul_oneZero w.1

end SymmetrizerIdentities

/-! ### Commutation relations between $T$ and $X$ -/

section CommutationRelations

variable {n : ℕ}

/-- Exact division-free form of Lusztig's commutation relation:
$T_i X^\mu - X^{s_i \mu} T_i = (t - 1) \Delta_i(X^\mu)$. -/
theorem lusztig_commutation_exact (i : Fin (n - 1)) (μ : Fin n → ℤ) :
    HeckeAlgebra.AffineGL.T tUnit i * HeckeAlgebra.AffineGL.Xpow tUnit μ -
      HeckeAlgebra.AffineGL.Xpow tUnit (HeckeAlgebra.permActWeight (transposition i) μ) *
        HeckeAlgebra.AffineGL.T tUnit i =
      (tParam - 1) •
        HeckeAlgebra.AffineGL.ofLaurent tUnit
          (HeckeAlgebra.lusztigDiff LaurentZ i (AddMonoidAlgebra.single μ (1 : LaurentZ))) :=
  HeckeAlgebra.AffineGL.T_mul_Xpow_sub i μ

/-- Cleared-denominator form of Lusztig's commutation relation:
$(1 - X^{\alpha_i})(T_i X^\mu - X^{s_i \mu} T_i) = (t - 1)(X^\mu - X^{s_i \mu})$. -/
theorem lusztig_commutation (i : Fin (n - 1)) (μ : Fin n → ℤ) :
    (1 - HeckeAlgebra.AffineGL.Xpow tUnit (HeckeAlgebra.simpleRoot i)) *
      (HeckeAlgebra.AffineGL.T tUnit i * HeckeAlgebra.AffineGL.Xpow tUnit μ -
        HeckeAlgebra.AffineGL.Xpow tUnit (HeckeAlgebra.permActWeight (transposition i) μ) *
          HeckeAlgebra.AffineGL.T tUnit i) =
      (tParam - 1) •
        (HeckeAlgebra.AffineGL.Xpow tUnit μ -
          HeckeAlgebra.AffineGL.Xpow tUnit (HeckeAlgebra.permActWeight (transposition i) μ)) := by
  rw [lusztig_commutation_exact, mul_smul_comm]
  have h1 :
      (1 : H n) - HeckeAlgebra.AffineGL.Xpow tUnit (HeckeAlgebra.simpleRoot i) =
        HeckeAlgebra.AffineGL.ofLaurent tUnit
          (1 - AddMonoidAlgebra.single (HeckeAlgebra.simpleRoot i) (1 : LaurentZ)) := by
    rw [map_sub, map_one, HeckeAlgebra.AffineGL.ofLaurent_single_one]
  rw [h1, ← map_mul, HeckeAlgebra.one_sub_simpleRoot_mul_lusztigDiff, map_sub,
    HeckeAlgebra.permActLaurent_single, HeckeAlgebra.AffineGL.ofLaurent_single_one,
    HeckeAlgebra.AffineGL.ofLaurent_single_one]

/-- When $(\mu, \alpha_i) = 1$, $T_i X^\mu T_i = t X^{s_i \mu}$. -/
theorem T_mul_Xpow_mul_T_of_dot_one {i : Fin (n - 1)} {μ : Fin n → ℤ}
    (h : HeckeAlgebra.weightDot μ (HeckeAlgebra.simpleRoot i) = 1) :
    HeckeAlgebra.AffineGL.T tUnit i * HeckeAlgebra.AffineGL.Xpow tUnit μ *
        HeckeAlgebra.AffineGL.T tUnit i =
      tParam • HeckeAlgebra.AffineGL.Xpow tUnit (HeckeAlgebra.permActWeight (transposition i) μ) :=
  HeckeAlgebra.AffineGL.T_mul_Xpow_mul_T_of_weightDot_eq_one h

/-- Unit-inverse form when $(\mu, \alpha_i) = 1$:
$T_i X^\mu = X^{s_i \mu} (t T_i^{-1})$. -/
theorem T_mul_Xpow_of_dot_one {i : Fin (n - 1)} {μ : Fin n → ℤ}
    (h : HeckeAlgebra.weightDot μ (HeckeAlgebra.simpleRoot i) = 1) :
    HeckeAlgebra.AffineGL.T tUnit i * HeckeAlgebra.AffineGL.Xpow tUnit μ =
      HeckeAlgebra.AffineGL.Xpow tUnit (HeckeAlgebra.permActWeight (transposition i) μ) *
        (tParam • (↑(HeckeAlgebra.AffineGL.unitT tUnit i)⁻¹ : H n)) :=
  HeckeAlgebra.AffineGL.T_mul_Xpow_of_weightDot_eq_one h

/-- When $(\mu, \alpha_i) = 0$, $T_i$ commutes with $X^\mu$. -/
theorem T_mul_Xpow_of_dot_zero {i : Fin (n - 1)} {μ : Fin n → ℤ}
    (h : HeckeAlgebra.weightDot μ (HeckeAlgebra.simpleRoot i) = 0) :
    HeckeAlgebra.AffineGL.T tUnit i * HeckeAlgebra.AffineGL.Xpow tUnit μ =
      HeckeAlgebra.AffineGL.Xpow tUnit μ * HeckeAlgebra.AffineGL.T tUnit i :=
  HeckeAlgebra.AffineGL.T_mul_Xpow_of_weightDot_eq_zero h

/-- Counterexample showing that $w \mu = \mu$ does not imply $T_w X^\mu = X^\mu T_w$ for
non-dominant $\mu \in \mathbb{Z}^n$: at $n = 3$, $\mu = (1, 0, 1)$, and $w = s_1 s_2 s_1$,
$w \mu = \mu$ holds while the coefficient of $X^\mu T_{s_1 s_2}$ in $T_w X^\mu - X^\mu T_w$ is
$1 - t \ne 0$. -/
theorem counterexample_TwXmucommutesifwfixesmu :
    let μ : Fin 3 → ℤ := ![1, 0, 1]
    let s₀ : Equiv.Perm (Fin 3) := transposition (0 : Fin 2)
    let s₁ : Equiv.Perm (Fin 3) := transposition (1 : Fin 2)
    let w : Equiv.Perm (Fin 3) := s₀ * s₁ * s₀
    HeckeAlgebra.permActWeight w μ = μ ∧
      HeckeAlgebra.AffineGL.Tw tUnit w * HeckeAlgebra.AffineGL.Xpow tUnit μ ≠
        HeckeAlgebra.AffineGL.Xpow tUnit μ * HeckeAlgebra.AffineGL.Tw tUnit w := by
  dsimp only
  set μ : Fin 3 → ℤ := ![1, 0, 1]
  set ν : Fin 3 → ℤ := ![0, 1, 1]
  set s₀ : Equiv.Perm (Fin 3) := transposition (0 : Fin 2)
  set s₁ : Equiv.Perm (Fin 3) := transposition (1 : Fin 2)
  set w : Equiv.Perm (Fin 3) := s₀ * s₁ * s₀
  have hs0_eq : s₀ = (permCoxeterSystem 3).simple (0 : Fin 2) :=
    (permCoxeterSystem_simple (n := 3) (0 : Fin 2)).symm
  have hs1_eq : s₁ = (permCoxeterSystem 3).simple (1 : Fin 2) :=
    (permCoxeterSystem_simple (n := 3) (1 : Fin 2)).symm
  have hst0 : strand (n := 3) (0 : Fin 2) = (0 : Fin 3) :=
    Fin.ext (val_strand (n := 3) (0 : Fin 2))
  have hsts0 : strandSucc (n := 3) (0 : Fin 2) = (1 : Fin 3) :=
    Fin.ext (val_strandSucc (n := 3) (0 : Fin 2))
  have hst1 : strand (n := 3) (1 : Fin 2) = (1 : Fin 3) :=
    Fin.ext (val_strand (n := 3) (1 : Fin 2))
  have hsts1 : strandSucc (n := 3) (1 : Fin 2) = (2 : Fin 3) :=
    Fin.ext (val_strandSucc (n := 3) (1 : Fin 2))
  have hμ0 : HeckeAlgebra.weightDot μ (HeckeAlgebra.simpleRoot (0 : Fin 2)) = 1 := by
    rw [HeckeAlgebra.weightDot_simpleRoot, hst0, hsts0]; rfl
  have hs0μ : HeckeAlgebra.permActWeight s₀ μ = ν := by
    rw [HeckeAlgebra.permActWeight_transposition_eq, hμ0, one_smul, HeckeAlgebra.simpleRoot_def,
      hst0, hsts0]
    ext k; fin_cases k <;> simp [μ, ν]
  have hν1 : HeckeAlgebra.weightDot ν (HeckeAlgebra.simpleRoot (1 : Fin 2)) = 0 := by
    rw [HeckeAlgebra.weightDot_simpleRoot, hst1, hsts1]; rfl
  have hs1ν : HeckeAlgebra.permActWeight s₁ ν = ν := by
    rw [HeckeAlgebra.permActWeight_transposition_eq, hν1, zero_smul, sub_zero]
  have hν0 : HeckeAlgebra.weightDot ν (HeckeAlgebra.simpleRoot (0 : Fin 2)) = -1 := by
    rw [HeckeAlgebra.weightDot_simpleRoot, hst0, hsts0]; rfl
  have hs0ν : HeckeAlgebra.permActWeight s₀ ν = μ := by
    rw [← hs0μ, ← HeckeAlgebra.permActWeight_mul, transposition_mul_self,
      HeckeAlgebra.permActWeight_one]
  have hw_fix : HeckeAlgebra.permActWeight w μ = μ := by
    rw [show w = s₀ * (s₁ * s₀) from mul_assoc _ _ _, HeckeAlgebra.permActWeight_mul,
      HeckeAlgebra.permActWeight_mul, hs0μ, hs1ν, hs0ν]
  refine ⟨hw_fix, fun hcomm ↦ ?_⟩
  have hs0_inv : s₀⁻¹ = s₀ :=
    inv_eq_of_mul_eq_one_right (transposition_mul_self (n := 3) (0 : Fin 2))
  have hs1_inv : s₁⁻¹ = s₁ :=
    inv_eq_of_mul_eq_one_right (transposition_mul_self (n := 3) (1 : Fin 2))
  have hs0_val : ∀ x : Fin 3, (s₀ x).1 = if x.1 = 0 then 1 else if x.1 = 1 then 0 else x.1 :=
    fun x ↦ val_transposition_apply (n := 3) (0 : Fin 2) x
  have hs1_val : ∀ x : Fin 3, (s₁ x).1 = if x.1 = 1 then 2 else if x.1 = 2 then 1 else x.1 :=
    fun x ↦ val_transposition_apply (n := 3) (1 : Fin 2) x
  have hnd_0_s1 : ¬ (permCoxeterSystem 3).IsLeftDescent s₁ (0 : Fin 2) := by
    rw [isLeftDescent_permCoxeterSystem_iff, hs1_inv, hst0, hsts0, Fin.lt_def, hs1_val, hs1_val]
    decide
  have hnd_1_s0 : ¬ (permCoxeterSystem 3).IsLeftDescent s₀ (1 : Fin 2) := by
    rw [isLeftDescent_permCoxeterSystem_iff, hs0_inv, hst1, hsts1, Fin.lt_def, hs0_val, hs0_val]
    decide
  have hnd_0_s1s0 : ¬ (permCoxeterSystem 3).IsLeftDescent (s₁ * s₀) (0 : Fin 2) := by
    rw [isLeftDescent_permCoxeterSystem_iff, mul_inv_rev, hs0_inv, hs1_inv, hst0, hsts0,
      Fin.lt_def, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hs0_val, hs0_val, hs1_val, hs1_val]
    decide
  have hTw_s0s1 :
      HeckeAlgebra.AffineGL.T tUnit (0 : Fin 2) * HeckeAlgebra.AffineGL.T tUnit (1 : Fin 2) =
        HeckeAlgebra.AffineGL.Tw tUnit (s₀ * s₁) := by
    rw [← HeckeAlgebra.AffineGL.Tw_simple (n := 3) (1 : Fin 2),
      HeckeAlgebra.AffineGL.T_mul_Tw_of_not_isLeftDescent (hs1_eq ▸ hnd_0_s1),
      ← hs0_eq, ← hs1_eq]
  have hTw_s1s0 :
      HeckeAlgebra.AffineGL.T tUnit (1 : Fin 2) * HeckeAlgebra.AffineGL.T tUnit (0 : Fin 2) =
        HeckeAlgebra.AffineGL.Tw tUnit (s₁ * s₀) := by
    rw [← HeckeAlgebra.AffineGL.Tw_simple (n := 3) (0 : Fin 2),
      HeckeAlgebra.AffineGL.T_mul_Tw_of_not_isLeftDescent (hs0_eq ▸ hnd_1_s0),
      ← hs0_eq, ← hs1_eq]
  have hTw_w :
      HeckeAlgebra.AffineGL.Tw tUnit w =
        HeckeAlgebra.AffineGL.T tUnit (0 : Fin 2) *
          HeckeAlgebra.AffineGL.T tUnit (1 : Fin 2) *
          HeckeAlgebra.AffineGL.T tUnit (0 : Fin 2) := by
    rw [mul_assoc, hTw_s1s0, HeckeAlgebra.AffineGL.T_mul_Tw_of_not_isLeftDescent hnd_0_s1s0,
      ← hs0_eq, ← mul_assoc]
  have hstep1 :
      HeckeAlgebra.AffineGL.T tUnit (0 : Fin 2) * HeckeAlgebra.AffineGL.Xpow tUnit μ =
        HeckeAlgebra.AffineGL.Xpow tUnit ν * HeckeAlgebra.AffineGL.T tUnit (0 : Fin 2) -
          (tParam - 1) • HeckeAlgebra.AffineGL.Xpow tUnit ν := by
    have h := lusztig_commutation_exact (0 : Fin 2) μ
    rw [HeckeAlgebra.lusztigDiff_single_of_weightDot_eq_one hμ0, map_neg,
      HeckeAlgebra.AffineGL.ofLaurent_single_one, hs0μ, smul_neg] at h
    rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm, ← sub_eq_add_neg]
  have hstep2 :
      HeckeAlgebra.AffineGL.T tUnit (1 : Fin 2) * HeckeAlgebra.AffineGL.Xpow tUnit ν =
        HeckeAlgebra.AffineGL.Xpow tUnit ν * HeckeAlgebra.AffineGL.T tUnit (1 : Fin 2) :=
    T_mul_Xpow_of_dot_zero hν1
  have hstep3 :
      HeckeAlgebra.AffineGL.T tUnit (0 : Fin 2) * HeckeAlgebra.AffineGL.Xpow tUnit ν =
        HeckeAlgebra.AffineGL.Xpow tUnit μ * HeckeAlgebra.AffineGL.T tUnit (0 : Fin 2) +
          (tParam - 1) • HeckeAlgebra.AffineGL.Xpow tUnit ν := by
    have h := HeckeAlgebra.AffineGL.T_mul_Xpow_of_weightDot_eq_neg_one (t := tUnit) hν0
    rw [show HeckeAlgebra.permActWeight (transposition (0 : Fin 2)) ν = μ from hs0ν,
      val_tUnit] at h
    exact h
  have hexp :
      HeckeAlgebra.AffineGL.Tw tUnit w * HeckeAlgebra.AffineGL.Xpow tUnit μ =
        HeckeAlgebra.AffineGL.Xpow tUnit μ * HeckeAlgebra.AffineGL.Tw tUnit w +
          (tParam - 1) • (HeckeAlgebra.AffineGL.Xpow tUnit ν *
            HeckeAlgebra.AffineGL.Tw tUnit (s₁ * s₀)) -
          (tParam - 1) • (HeckeAlgebra.AffineGL.Xpow tUnit μ *
            HeckeAlgebra.AffineGL.Tw tUnit (s₀ * s₁)) -
          ((tParam - 1) * (tParam - 1)) • (HeckeAlgebra.AffineGL.Xpow tUnit ν *
            HeckeAlgebra.AffineGL.Tw tUnit s₁) := by
    have hT1 : HeckeAlgebra.AffineGL.T tUnit (1 : Fin 2) = HeckeAlgebra.AffineGL.Tw tUnit s₁ := by
      rw [← HeckeAlgebra.AffineGL.Tw_simple (n := 3), ← hs1_eq]
    have hTw_w' :
        HeckeAlgebra.AffineGL.T tUnit (0 : Fin 2) * HeckeAlgebra.AffineGL.Tw tUnit (s₁ * s₀) =
          HeckeAlgebra.AffineGL.Tw tUnit w := by
      rw [hTw_w, ← hTw_s1s0, mul_assoc]
    calc HeckeAlgebra.AffineGL.Tw tUnit w * HeckeAlgebra.AffineGL.Xpow tUnit μ
        = HeckeAlgebra.AffineGL.T tUnit (0 : Fin 2) *
            (HeckeAlgebra.AffineGL.T tUnit (1 : Fin 2) *
              (HeckeAlgebra.AffineGL.T tUnit (0 : Fin 2) *
                HeckeAlgebra.AffineGL.Xpow tUnit μ)) := by rw [hTw_w]; simp only [mul_assoc]
      _ = HeckeAlgebra.AffineGL.T tUnit (0 : Fin 2) *
            ((HeckeAlgebra.AffineGL.T tUnit (1 : Fin 2) * HeckeAlgebra.AffineGL.Xpow tUnit ν) *
              HeckeAlgebra.AffineGL.T tUnit (0 : Fin 2) -
            (tParam - 1) • (HeckeAlgebra.AffineGL.T tUnit (1 : Fin 2) *
              HeckeAlgebra.AffineGL.Xpow tUnit ν)) := by
          rw [hstep1, mul_sub, mul_smul_comm, mul_assoc]
      _ = (HeckeAlgebra.AffineGL.T tUnit (0 : Fin 2) * HeckeAlgebra.AffineGL.Xpow tUnit ν) *
            (HeckeAlgebra.AffineGL.T tUnit (1 : Fin 2) *
              HeckeAlgebra.AffineGL.T tUnit (0 : Fin 2)) -
          (tParam - 1) • ((HeckeAlgebra.AffineGL.T tUnit (0 : Fin 2) *
            HeckeAlgebra.AffineGL.Xpow tUnit ν) *
              HeckeAlgebra.AffineGL.T tUnit (1 : Fin 2)) := by
          rw [hstep2, mul_sub, mul_smul_comm]; simp only [mul_assoc]
      _ = (HeckeAlgebra.AffineGL.Xpow tUnit μ * HeckeAlgebra.AffineGL.T tUnit (0 : Fin 2) +
            (tParam - 1) • HeckeAlgebra.AffineGL.Xpow tUnit ν) *
              HeckeAlgebra.AffineGL.Tw tUnit (s₁ * s₀) -
          (tParam - 1) • ((HeckeAlgebra.AffineGL.Xpow tUnit μ *
              HeckeAlgebra.AffineGL.T tUnit (0 : Fin 2) +
            (tParam - 1) • HeckeAlgebra.AffineGL.Xpow tUnit ν) *
              HeckeAlgebra.AffineGL.T tUnit (1 : Fin 2)) := by
          rw [hstep3, hTw_s1s0]
      _ = HeckeAlgebra.AffineGL.Xpow tUnit μ * HeckeAlgebra.AffineGL.Tw tUnit w +
            (tParam - 1) • (HeckeAlgebra.AffineGL.Xpow tUnit ν *
              HeckeAlgebra.AffineGL.Tw tUnit (s₁ * s₀)) -
          (tParam - 1) • (HeckeAlgebra.AffineGL.Xpow tUnit μ *
            HeckeAlgebra.AffineGL.Tw tUnit (s₀ * s₁)) -
          ((tParam - 1) * (tParam - 1)) • (HeckeAlgebra.AffineGL.Xpow tUnit ν *
            HeckeAlgebra.AffineGL.Tw tUnit s₁) := by
          rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_add, smul_smul,
            mul_assoc (HeckeAlgebra.AffineGL.Xpow tUnit μ), hTw_w',
            mul_assoc (HeckeAlgebra.AffineGL.Xpow tUnit μ), hTw_s0s1, hT1, sub_add_eq_sub_sub]
  have hrepr := congrArg
    (fun x : H 3 ↦ (HeckeAlgebra.AffineGL.basisXpowTw tUnit).repr x (μ, s₀ * s₁))
    (hexp.symm.trans hcomm)
  simp only [map_sub, map_add, map_smul, Finsupp.coe_sub, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    HeckeAlgebra.AffineGL.basisXpowTw_repr_Xpow_mul_Tw, Finsupp.single_apply] at hrepr
  have hne1 : ¬ ((μ, w) = (μ, s₀ * s₁)) := by
    intro h
    have h0 := congrArg (fun p : (Fin 3 → ℤ) × Equiv.Perm (Fin 3) ↦ (p.2 (0 : Fin 3)).1) h
    simp only [w, Equiv.Perm.mul_apply, hs0_val, hs1_val] at h0
    norm_num at h0
  have hne2 : ¬ ((ν, s₁ * s₀) = (μ, s₀ * s₁)) := by
    intro h
    have h0 := congrArg (fun p : (Fin 3 → ℤ) × Equiv.Perm (Fin 3) ↦ p.1 (0 : Fin 3)) h
    change ν (0 : Fin 3) = μ (0 : Fin 3) at h0
    norm_num [μ, ν] at h0
  have hne3 : ¬ ((ν, s₁) = (μ, s₀ * s₁)) := by
    intro h
    have h0 := congrArg (fun p : (Fin 3 → ℤ) × Equiv.Perm (Fin 3) ↦ p.1 (0 : Fin 3)) h
    change ν (0 : Fin 3) = μ (0 : Fin 3) at h0
    norm_num [μ, ν] at h0
  simp only [hne1, hne2, hne3, ↓reduceIte, mul_zero, add_zero, zero_sub, sub_zero, mul_one] at hrepr
  exact one_sub_tParam_ne_zero (by linear_combination hrepr)

/-- Sharp parabolic repair of stabilizer commutation: for any weight $\mu \in \mathbb{Z}^n$ and
any $w$ in the standard parabolic subgroup generated by $\{s_i \mid (\mu, \alpha_i) = 0\}$,
$T_w$ commutes with $X^\mu$. -/
theorem Tw_mul_Xpow_of_mem_parabolic {μ : Fin n → ℤ} {w : Equiv.Perm (Fin n)}
    (hw : w ∈ (permCoxeterSystem n).parabolic
      {i | HeckeAlgebra.weightDot μ (HeckeAlgebra.simpleRoot i) = 0}) :
    HeckeAlgebra.AffineGL.Tw tUnit w * HeckeAlgebra.AffineGL.Xpow tUnit μ =
      HeckeAlgebra.AffineGL.Xpow tUnit μ * HeckeAlgebra.AffineGL.Tw tUnit w :=
  HeckeAlgebra.AffineGL.Tw_mul_Xpow_of_mem_parabolic hw

/-- Sharp dominant-weight repair of stabilizer commutation: for any dominant weight
$\mu \in (\mathbb{Z}^n)_+$ and $w \in S_{n, \mu}$, $T_w$ commutes with $X^\mu$. -/
theorem Tw_mul_Xpow_of_antitone {μ : Fin n → ℤ} (hμ : Antitone μ) {w : Equiv.Perm (Fin n)}
    (hw : w ∈ stabSubgroup μ) :
    HeckeAlgebra.AffineGL.Tw tUnit w * HeckeAlgebra.AffineGL.Xpow tUnit μ =
      HeckeAlgebra.AffineGL.Xpow tUnit μ * HeckeAlgebra.AffineGL.Tw tUnit w :=
  HeckeAlgebra.AffineGL.Tw_mul_Xpow_of_antitone hμ (mem_stabSubgroup_iff.mp hw)

/-- For a dominant weight $\mu \in (\mathbb{Z}^n)_+$, the stabilizer symmetrizer
$\mathbf{1}_\mu$ commutes with $X^\mu$. -/
theorem oneLambda_mul_Xpow_of_antitone {μ : Fin n → ℤ} (hμ : Antitone μ) :
    oneLambda μ * HeckeAlgebra.AffineGL.Xpow tUnit μ =
      HeckeAlgebra.AffineGL.Xpow tUnit μ * oneLambda μ := by
  let _ := Fintype.ofFinite (stabSubgroup μ)
  rw [oneLambda_eq_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ ↦ Tw_mul_Xpow_of_antitone hμ w.2

/-- Inverse-Matsumoto element `invTwInv` at the identity permutation. -/
@[simp]
theorem invTwInv_one : HeckeAlgebra.AffineGL.invTwInv tUnit (1 : Equiv.Perm (Fin n)) = 1 := by
  rw [HeckeAlgebra.AffineGL.invTwInv_def, HeckeAlgebra.FiniteGL.invTwInv_one, map_one]

/-- Inverse-Matsumoto element `invTwInv` at a simple reflection. -/
theorem invTwInv_simple (i : Fin (n - 1)) :
    HeckeAlgebra.AffineGL.invTwInv tUnit ((permCoxeterSystem n).simple i) =
      (↑(HeckeAlgebra.AffineGL.unitT tUnit i)⁻¹ : H n) := by
  rw [HeckeAlgebra.AffineGL.invTwInv_def, HeckeAlgebra.FiniteGL.invTwInv_simple]
  have hmul :
      HeckeAlgebra.AffineGL.T tUnit i *
        HeckeAlgebra.AffineGL.ofFinite tUnit (↑(HeckeAlgebra.FiniteGL.unitT tUnit i)⁻¹ : Hfin n) =
        1 := by
    rw [← HeckeAlgebra.AffineGL.ofFinite_T, ← map_mul, ← HeckeAlgebra.FiniteGL.val_unitT,
      Units.mul_inv, map_one]
  calc HeckeAlgebra.AffineGL.ofFinite tUnit (↑(HeckeAlgebra.FiniteGL.unitT tUnit i)⁻¹ : Hfin n)
      = ((↑(HeckeAlgebra.AffineGL.unitT tUnit i)⁻¹ : H n) *
          HeckeAlgebra.AffineGL.T tUnit i) *
          HeckeAlgebra.AffineGL.ofFinite tUnit
            (↑(HeckeAlgebra.FiniteGL.unitT tUnit i)⁻¹ : Hfin n) := by
        rw [← HeckeAlgebra.AffineGL.val_unitT, Units.inv_mul, one_mul]
    _ = (↑(HeckeAlgebra.AffineGL.unitT tUnit i)⁻¹ : H n) := by
        rw [mul_assoc, hmul, mul_one]

/-- Multiplicativity of `invTwInv` in `H n` along length-additive products. -/
theorem invTwInv_mul {u v : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).length (u * v) =
      (permCoxeterSystem n).length u + (permCoxeterSystem n).length v) :
    HeckeAlgebra.AffineGL.invTwInv tUnit (u * v) =
      HeckeAlgebra.AffineGL.invTwInv tUnit u * HeckeAlgebra.AffineGL.invTwInv tUnit v := by
  rw [HeckeAlgebra.AffineGL.invTwInv_def, HeckeAlgebra.AffineGL.invTwInv_def,
    HeckeAlgebra.AffineGL.invTwInv_def, ← map_mul, HeckeAlgebra.FiniteGL.invTwInv_mul h]

private lemma Tw_wordProd_mul_Xpow_of_dot_one (μ : Fin n → ℤ) (ω : List (Fin (n - 1)))
    (hred : (permCoxeterSystem n).IsReduced ω)
    (hdot : ∀ j : Fin ω.length,
      HeckeAlgebra.weightDot
        (HeckeAlgebra.permActWeight
          ((permCoxeterSystem n).wordProd (ω.drop (j.1 + 1))) μ)
        (HeckeAlgebra.simpleRoot (ω.get j)) = 1) :
    HeckeAlgebra.AffineGL.Tw tUnit ((permCoxeterSystem n).wordProd ω) *
        HeckeAlgebra.AffineGL.Xpow tUnit μ =
      HeckeAlgebra.AffineGL.Xpow tUnit
        (HeckeAlgebra.permActWeight ((permCoxeterSystem n).wordProd ω) μ) *
        (tParam ^ ω.length •
          HeckeAlgebra.AffineGL.invTwInv tUnit ((permCoxeterSystem n).wordProd ω)) := by
  induction ω with
  | nil =>
    simp [HeckeAlgebra.AffineGL.Tw_one, HeckeAlgebra.permActWeight_one]
  | cons a ω' ih =>
    have hlen_le1 : (permCoxeterSystem n).length ((permCoxeterSystem n).wordProd ω') ≤ ω'.length :=
      (permCoxeterSystem n).length_wordProd_le ω'
    have hlen_cons := hred.eq
    rw [(permCoxeterSystem n).wordProd_cons, List.length_cons] at hlen_cons
    have hlen_mul_le :
        (permCoxeterSystem n).length
            ((permCoxeterSystem n).simple a * (permCoxeterSystem n).wordProd ω') ≤
          1 + (permCoxeterSystem n).length ((permCoxeterSystem n).wordProd ω') := by
      have htri := (permCoxeterSystem n).length_mul_le ((permCoxeterSystem n).simple a)
        ((permCoxeterSystem n).wordProd ω')
      rw [(permCoxeterSystem n).length_simple] at htri
      exact htri
    have hlen_ω' :
        (permCoxeterSystem n).length ((permCoxeterSystem n).wordProd ω') = ω'.length := by
      omega
    have hred' : (permCoxeterSystem n).IsReduced ω' := hlen_ω'
    have hlen_add :
        (permCoxeterSystem n).length
            ((permCoxeterSystem n).simple a * (permCoxeterSystem n).wordProd ω') =
          (permCoxeterSystem n).length ((permCoxeterSystem n).simple a) +
            (permCoxeterSystem n).length ((permCoxeterSystem n).wordProd ω') := by
      rw [(permCoxeterSystem n).length_simple]; omega
    have hdot' : ∀ j : Fin ω'.length,
        HeckeAlgebra.weightDot
          (HeckeAlgebra.permActWeight
            ((permCoxeterSystem n).wordProd (ω'.drop (j.1 + 1))) μ)
          (HeckeAlgebra.simpleRoot (ω'.get j)) = 1 := fun j ↦ by
      simpa only [Fin.val_succ, List.drop_succ_cons, List.get_eq_getElem, List.getElem_cons_succ]
        using hdot j.succ
    have hdot0 :
        HeckeAlgebra.weightDot
          (HeckeAlgebra.permActWeight ((permCoxeterSystem n).wordProd ω') μ)
          (HeckeAlgebra.simpleRoot a) = 1 := by
      simpa only [List.drop_succ_cons, List.drop_zero, List.get_eq_getElem, List.getElem_cons_zero]
        using hdot ⟨0, Nat.succ_pos _⟩
    rw [(permCoxeterSystem n).wordProd_cons, ← HeckeAlgebra.AffineGL.Tw_mul_Tw hlen_add,
      HeckeAlgebra.AffineGL.Tw_simple, mul_assoc, ih hred' hdot', ← mul_assoc,
      T_mul_Xpow_of_dot_one hdot0, mul_assoc, smul_mul_smul_comm, ← invTwInv_simple,
      ← invTwInv_mul hlen_add, ← HeckeAlgebra.permActWeight_mul, ← permCoxeterSystem_simple,
      List.length_cons, pow_succ']

/-- For any column $I \subseteq \mathrm{Fin}\, n$,
$T_{u_I} X^{\varpi_{|I|}} = X^{\vec{I}} t^{\ell(u_I)} (T_{u_I^{-1}})^{-1}$. -/
theorem Tw_uCol_mul_Xpow_fundWeight (I : Finset (Fin n)) :
    HeckeAlgebra.AffineGL.Tw tUnit (uCol I) *
        HeckeAlgebra.AffineGL.Xpow tUnit (fundWeight n I.card) =
      HeckeAlgebra.AffineGL.Xpow tUnit (colVec I) *
        (tParam ^ (permCoxeterSystem n).length (uCol I) •
          HeckeAlgebra.AffineGL.invTwInv tUnit (uCol I)) := by
  obtain ⟨ω, hred, hω⟩ := (permCoxeterSystem n).exists_isReduced (uCol I)
  have h := Tw_wordProd_mul_Xpow_of_dot_one (fundWeight n I.card) ω hred
    (weightDot_fundWeight_reduced_eq_one (uCol_mem_minCosetReps I) hred hω.symm)
  rw [← hred.eq, ← hω, permActWeight_uCol_fundWeight] at h
  exact h

/-- Fundamental-weight symmetrizer expansion: for $k \le n$,
$\mathbf{1}_0 X^{\varpi_k} = \sum_{I \in B(\varpi_k)} X^{\vec{I}} t^{\ell(u_I)}
(T_{u_I^{-1}})^{-1} \mathbf{1}_{\varpi_k}$. -/
theorem oneZero_mul_Xpow_fundWeight {k : ℕ} (hk : k ≤ n) :
    oneZeroH n * HeckeAlgebra.AffineGL.Xpow tUnit (fundWeight n k) =
      ∑ I : Col n k,
        HeckeAlgebra.AffineGL.Xpow tUnit (colVec I.1) *
          (tParam ^ (permCoxeterSystem n).length (uCol I.1) •
            HeckeAlgebra.AffineGL.invTwInv tUnit (uCol I.1) *
            oneLambda (fundWeight n k)) := by
  rw [oneZero_eq_oneUpLambda_mul_oneLambda (antitone_fundWeight n k), mul_assoc,
    oneLambda_mul_Xpow_of_antitone (antitone_fundWeight n k), ← mul_assoc,
    oneUpLambda_fundWeight hk, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hI := Tw_uCol_mul_Xpow_fundWeight I.1
  rw [I.2] at hI
  rw [hI, mul_assoc, smul_mul_assoc]

end CommutationRelations

/-! ### PBW basis theorem and Satake isomorphism -/

section PBWAndSatake

/-- The PBW $\mathbb{Z}[t^{\pm 1}]$-basis $\{X^\alpha T_w \mid \alpha \in \mathbb{Z}^n,
w \in S_n\}$ of the affine Hecke algebra `H n`. -/
noncomputable def affineHecke_basisXpowTw (n : ℕ) :
    Module.Basis ((Fin n → ℤ) × Equiv.Perm (Fin n)) LaurentZ (H n) :=
  HeckeAlgebra.AffineGL.basisXpowTw tUnit

theorem affineHecke_basisXpowTw_def (n : ℕ) :
    affineHecke_basisXpowTw n = HeckeAlgebra.AffineGL.basisXpowTw tUnit := (rfl)

@[simp]
theorem affineHecke_basisXpowTw_apply (n : ℕ) (μ : Fin n → ℤ) (w : Equiv.Perm (Fin n)) :
    affineHecke_basisXpowTw n (μ, w) =
      HeckeAlgebra.AffineGL.Xpow tUnit μ * HeckeAlgebra.AffineGL.Tw tUnit w := by
  rw [affineHecke_basisXpowTw_def, HeckeAlgebra.AffineGL.coe_basisXpowTw]

private noncomputable def evalXAlt : LaurentX 2 →+* ℤ :=
  AddMonoidAlgebra.liftNCRingHom (evalLaurentZ (-1))
    { toFun := fun x ↦ ((((-1 : ℤˣ) ^ (Multiplicative.toAdd x (1 : Fin 2))) : ℤˣ) : ℤ)
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [zpow_add] }
    (fun _ _ ↦ Commute.all _ _)

private lemma evalXAlt_single (μ : Fin 2 → ℤ) (c : LaurentZ) :
    evalXAlt (AddMonoidAlgebra.single μ c) =
      evalLaurentZ (-1) c * ((((-1 : ℤˣ) ^ (μ 1)) : ℤˣ) : ℤ) := by
  rw [evalXAlt, AddMonoidAlgebra.liftNCRingHom_single]
  rfl

private lemma evalXAlt_smul (c : LaurentZ) (f : LaurentX 2) :
    evalXAlt (c • f) = evalLaurentZ (-1) c * evalXAlt f := by
  have h : c • f = AddMonoidAlgebra.single (0 : Fin 2 → ℤ) c * f := by
    ext μ
    simp [AddMonoidAlgebra.coeff_single_mul_apply]
  rw [h, map_mul, evalXAlt_single]
  simp

private lemma oneZeroH_two_eq :
    oneZeroH 2 = 1 + HeckeAlgebra.AffineGL.T tUnit (0 : Fin 1) := by
  have ht0 : ∀ x : Fin 2,
      (transposition (n := 2) (0 : Fin 1) x).1 =
        if x.1 = 0 then 1 else if x.1 = 1 then 0 else x.1 :=
    fun x ↦ val_transposition_apply (n := 2) (0 : Fin 1) x
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ transposition (0 : Fin 1) := by
    intro h
    have h0 := congrArg (fun w : Equiv.Perm (Fin 2) ↦ (w (0 : Fin 2)).1) h
    rw [Equiv.Perm.one_apply, ht0] at h0
    simp at h0
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {1, transposition (0 : Fin 1)} := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : w (0 : Fin 2) = 0
    · left
      ext x
      fin_cases x
      · exact congrArg Fin.val h0
      · have h1ne : w (1 : Fin 2) ≠ 0 := by
          intro h1
          have := w.injective (h1.trans h0.symm)
          exact absurd this (by decide)
        have hlt : (w (1 : Fin 2)).1 < 2 := (w (1 : Fin 2)).2
        have hne0 : (w (1 : Fin 2)).1 ≠ 0 := fun h ↦ h1ne (Fin.ext h)
        have hw1 : (w (1 : Fin 2)).1 = 1 := by omega
        exact hw1
    · right
      have hw0 : (w (0 : Fin 2)).1 = 1 := by
        have hlt : (w (0 : Fin 2)).1 < 2 := (w (0 : Fin 2)).2
        have hne0 : (w (0 : Fin 2)).1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
        omega
      have hw1 : (w (1 : Fin 2)).1 = 0 := by
        have h1ne : w (1 : Fin 2) ≠ w (0 : Fin 2) := w.injective.ne (by decide)
        have hlt : (w (1 : Fin 2)).1 < 2 := (w (1 : Fin 2)).2
        have hne1 : (w (1 : Fin 2)).1 ≠ 1 := fun h ↦ h1ne (Fin.ext (h.trans hw0.symm))
        omega
      ext x
      fin_cases x
      · simpa [hw0] using (ht0 (0 : Fin 2)).symm
      · simpa [hw1] using (ht0 (1 : Fin 2)).symm
  rw [oneZeroH_eq_sum, huniv, Finset.sum_pair hne, HeckeAlgebra.AffineGL.Tw_one,
    ← permCoxeterSystem_simple (n := 2) (0 : Fin 1), HeckeAlgebra.AffineGL.Tw_simple]

/-- Counterexample showing that over $\mathbb{Z}[t^{\pm 1}]$ the inclusion
$\mathbf{1}_0 H \mathbf{1}_0 \subseteq Z(H) \mathbf{1}_0$ is strict at $n = 2$:
$\mathbf{1}_0 = 1 \cdot \mathbf{1}_0 \in Z(H) \mathbf{1}_0$, yet there is no $h \in H$ with
$\mathbf{1}_0 h \mathbf{1}_0 = \mathbf{1}_0$. -/
theorem counterexample_satake_over_laurentZ :
    oneZeroH 2 ∈ {x : H 2 | ∃ z ∈ Subring.center (H 2), x = z * oneZeroH 2} ∧
      ¬ ∃ h : H 2, oneZeroH 2 * h * oneZeroH 2 = oneZeroH 2 := by
  refine ⟨⟨1, Subring.one_mem _, (one_mul _).symm⟩, ?_⟩
  rintro ⟨h, hh⟩
  set g : LaurentX 2 := HeckeAlgebra.AffineGL.polyProj tUnit h
  set F : LaurentX 2 := g + HeckeAlgebra.demazureLusztigOp tUnit (0 : Fin 1) g
  have hproj : HeckeAlgebra.AffineGL.polyProj tUnit
      (oneZeroH 2 * HeckeAlgebra.AffineGL.ofLaurent tUnit g) = F := by
    rw [oneZeroH_two_eq, add_mul, one_mul, map_add, HeckeAlgebra.AffineGL.polyProj_ofLaurent,
      HeckeAlgebra.AffineGL.polyProj_T_mul, HeckeAlgebra.AffineGL.polyProj_ofLaurent]
  have hF_eq : HeckeAlgebra.AffineGL.ofLaurent tUnit F * HeckeAlgebra.AffineGL.oneZero tUnit 2 =
      HeckeAlgebra.AffineGL.oneZero tUnit 2 := by
    rw [← oneZeroH_def 2]
    calc HeckeAlgebra.AffineGL.ofLaurent tUnit F * oneZeroH 2
        = HeckeAlgebra.AffineGL.ofLaurent tUnit
            (HeckeAlgebra.AffineGL.polyProj tUnit
              (oneZeroH 2 * HeckeAlgebra.AffineGL.ofLaurent tUnit g)) *
            HeckeAlgebra.AffineGL.oneZero tUnit 2 := by rw [hproj, oneZeroH_def]
      _ = (oneZeroH 2 * HeckeAlgebra.AffineGL.ofLaurent tUnit g) * oneZeroH 2 := by
          rw [← HeckeAlgebra.AffineGL.mul_oneZero_eq_ofLaurent_mul_oneZero, ← oneZeroH_def]
      _ = oneZeroH 2 * (HeckeAlgebra.AffineGL.ofLaurent tUnit g *
            HeckeAlgebra.AffineGL.oneZero tUnit 2) := by rw [mul_assoc, oneZeroH_def]
      _ = oneZeroH 2 * (h * oneZeroH 2) := by
          rw [← HeckeAlgebra.AffineGL.mul_oneZero_eq_ofLaurent_mul_oneZero h, ← oneZeroH_def]
      _ = oneZeroH 2 * h * oneZeroH 2 := (mul_assoc _ _ _).symm
      _ = oneZeroH 2 := hh
  have hF1 : F = 1 := HeckeAlgebra.AffineGL.ofLaurent_mul_oneZero_injective
    (by simpa only [map_one, one_mul] using hF_eq)
  set α : LaurentX 2 :=
    AddMonoidAlgebra.single (HeckeAlgebra.simpleRoot (n := 2) (0 : Fin 1)) (1 : LaurentZ)
  have hmul : (1 - α) * F =
      (tParam • (1 : LaurentX 2) - α) * g +
        (1 - tParam • α) * HeckeAlgebra.permActLaurent LaurentZ (transposition (0 : Fin 1)) g := by
    have hdl := HeckeAlgebra.one_sub_simpleRoot_mul_demazureLusztigOp tUnit (0 : Fin 1) g
    have hF_expand : (1 - α) * F = (1 - α) * g + (1 - α) *
        HeckeAlgebra.demazureLusztigOp tUnit (0 : Fin 1) g := mul_add _ _ _
    rw [hF_expand, hdl, val_tUnit]
    have hcoeff : (1 - α) * g + (tParam - 1) • g = (tParam • (1 : LaurentX 2) - α) * g := by
      rw [sub_mul, one_mul, sub_mul, smul_mul_assoc, one_mul, sub_smul, one_smul]
      abel
    rw [← add_assoc, hcoeff]
  have hα_val : evalXAlt α = -1 := by
    rw [evalXAlt_single, map_one, one_mul]
    have hcoord : HeckeAlgebra.simpleRoot (n := 2) (0 : Fin 1) (1 : Fin 2) = -1 := by
      have hst : strand (n := 2) (0 : Fin 1) = (0 : Fin 2) :=
        Fin.ext (val_strand (n := 2) (0 : Fin 1))
      have hsts : strandSucc (n := 2) (0 : Fin 1) = (1 : Fin 2) :=
        Fin.ext (val_strandSucc (n := 2) (0 : Fin 1))
      rw [HeckeAlgebra.simpleRoot_def, hst, hsts]
      simp
    rw [hcoord]
    rfl
  have ht_val : evalLaurentZ (-1) tParam = -1 := evalLaurentZ_tParam (-1)
  have hev := congrArg evalXAlt hmul
  simp only [map_mul, map_add, map_sub, map_one, evalXAlt_smul, hα_val, ht_val, hF1] at hev
  omega

/-- The Bernstein center algebra isomorphism
$Z(H) \simeq_{\mathbb{Z}[t^{\pm 1}]\text{-alg}} \mathbb{Z}[t^{\pm 1}][X^{\pm 1}]^{S_n}$. -/
noncomputable def centerAlgEquiv (n : ℕ) :
    Subalgebra.center LaurentZ (H n) ≃ₐ[LaurentZ] HeckeAlgebra.symmetricLaurent LaurentZ n :=
  HeckeAlgebra.AffineGL.centerAlgEquiv tUnit n

@[simp]
theorem centerAlgEquiv_symm_apply (n : ℕ) (f : HeckeAlgebra.symmetricLaurent LaurentZ n) :
    ((centerAlgEquiv n).symm f : H n) = HeckeAlgebra.AffineGL.ofLaurent tUnit f.1 :=
  HeckeAlgebra.AffineGL.centerAlgEquiv_symm_apply f

@[simp]
theorem ofLaurent_centerAlgEquiv_apply (n : ℕ) (z : Subalgebra.center LaurentZ (H n)) :
    HeckeAlgebra.AffineGL.ofLaurent tUnit (centerAlgEquiv n z).1 = z.1 :=
  HeckeAlgebra.AffineGL.ofLaurent_centerAlgEquiv_apply z

/-- The $\mathbb{Z}[t^{\pm 1}]$-submodule $Z(H) \mathbf{1}_0$ of `H n`. -/
noncomputable def centerMulOneZeroSubmodule (n : ℕ) : Submodule LaurentZ (H n) where
  carrier := {x : H n | ∃ z ∈ Subalgebra.center LaurentZ (H n), x = z * oneZeroH n}
  add_mem' := by
    rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
    exact ⟨z₁ + z₂, add_mem hz₁ hz₂, (add_mul z₁ z₂ _).symm⟩
  zero_mem' := ⟨0, zero_mem _, (zero_mul _).symm⟩
  smul_mem' := by
    rintro r _ ⟨z, hz, rfl⟩
    exact ⟨r • z, Subalgebra.smul_mem _ hz r, (smul_mul_assoc r z _).symm⟩

@[simp]
theorem mem_centerMulOneZeroSubmodule_iff {n : ℕ} {x : H n} :
    x ∈ centerMulOneZeroSubmodule n ↔
      ∃ z ∈ Subalgebra.center LaurentZ (H n), x = z * oneZeroH n :=
  Iff.rfl

private noncomputable def symmetricToCenterMulOneZero (n : ℕ) :
    HeckeAlgebra.symmetricLaurent LaurentZ n →ₗ[LaurentZ] centerMulOneZeroSubmodule n where
  toFun f := ⟨HeckeAlgebra.AffineGL.ofLaurent tUnit f.1 * oneZeroH n,
    ⟨HeckeAlgebra.AffineGL.ofLaurent tUnit f.1,
      HeckeAlgebra.AffineGL.mem_subalgebraCenter_iff.mpr ⟨f.1, f.2, rfl⟩, rfl⟩⟩
  map_add' f g := Subtype.ext (by simp [map_add, add_mul])
  map_smul' r f := Subtype.ext (by simp [map_smul])

/-- Over $\mathbb{Z}[t^{\pm 1}]$, the submodule $Z(H)\mathbf{1}_0$ is linearly isomorphic to
$\mathbb{Z}[t^{\pm 1}][X^{\pm 1}]^{S_n}$. -/
noncomputable def centerMulOneZeroEquiv (n : ℕ) :
    centerMulOneZeroSubmodule n ≃ₗ[LaurentZ] HeckeAlgebra.symmetricLaurent LaurentZ n :=
  (LinearEquiv.ofBijective (symmetricToCenterMulOneZero n)
    ⟨fun _ _ h ↦ Subtype.ext (HeckeAlgebra.AffineGL.ofLaurent_mul_oneZero_injective
        (congrArg Subtype.val h)),
     fun ⟨_, z, hz, rfl⟩ ↦ by
      obtain ⟨f, hf, rfl⟩ := HeckeAlgebra.AffineGL.mem_subalgebraCenter_iff.mp hz
      exact ⟨⟨f, hf⟩, rfl⟩⟩).symm

@[simp]
theorem centerMulOneZeroEquiv_symm_apply (n : ℕ)
    (f : HeckeAlgebra.symmetricLaurent LaurentZ n) :
    ((centerMulOneZeroEquiv n).symm f : H n) =
      HeckeAlgebra.AffineGL.ofLaurent tUnit f.1 * oneZeroH n := (rfl)

@[simp]
theorem ofLaurent_centerMulOneZeroEquiv_mul_oneZero (n : ℕ)
    (x : centerMulOneZeroSubmodule n) :
    HeckeAlgebra.AffineGL.ofLaurent tUnit (centerMulOneZeroEquiv n x).1 * oneZeroH n = x.1 :=
  congrArg Subtype.val ((centerMulOneZeroEquiv n).symm_apply_apply x)

/-- Integral Satake theorem over $\mathbb{Z}[t^{\pm 1}]$:
$\mathbf{1}_0 H \mathbf{1}_0 \subseteq Z(H)\mathbf{1}_0 =
\mathbb{Z}[t^{\pm 1}][X^{\pm 1}]^{S_n}\mathbf{1}_0$, together with `centerAlgEquiv` and
`centerMulOneZeroEquiv`. -/
theorem satake_integral_inclusion_and_center (n : ℕ) :
    {x : H n | ∃ h : H n, x = oneZeroH n * h * oneZeroH n} ⊆
      {x : H n | ∃ f ∈ HeckeAlgebra.symmetricLaurent LaurentZ n,
        x = HeckeAlgebra.AffineGL.ofLaurent tUnit f * oneZeroH n} ∧
    {x : H n | ∃ z ∈ Subalgebra.center LaurentZ (H n), x = z * oneZeroH n} =
      {x : H n | ∃ f ∈ HeckeAlgebra.symmetricLaurent LaurentZ n,
        x = HeckeAlgebra.AffineGL.ofLaurent tUnit f * oneZeroH n} := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨h, rfl⟩
    obtain ⟨f, ⟨hf, hfeq⟩, -⟩ := HeckeAlgebra.AffineGL.oneZero_mul_mul_oneZero_mem_symmetric h
    exact ⟨f, hf, hfeq⟩
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨f, hf, rfl⟩ := HeckeAlgebra.AffineGL.mem_subalgebraCenter_iff.mp hz
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨HeckeAlgebra.AffineGL.ofLaurent tUnit f,
        HeckeAlgebra.AffineGL.mem_subalgebraCenter_iff.mpr ⟨f, hf, rfl⟩, rfl⟩

/-- The Poincaré polynomial $W_0(t)$ is invertible in $\mathbb{Z}(t^{\pm 1})$. -/
theorem isUnit_poincarePolyUniv_ratT (n : ℕ) :
    IsUnit (HeckeAlgebra.FiniteGL.poincarePolyUniv tUnitRat n) := by
  have hmap : HeckeAlgebra.FiniteGL.poincarePolyUniv tUnitRat n =
      algebraMap LaurentZ RatT (W0 n) := by
    let _ := Fintype.ofFinite ((permCoxeterSystem n).parabolic Set.univ)
    rw [W0_eq_sum, map_sum, HeckeAlgebra.FiniteGL.poincarePolyUniv_eq_poincarePoly_univ,
      HeckeAlgebra.FiniteGL.poincarePoly_eq_sum,
      (permCoxeterSystem n).sum_parabolic_univ
        (fun w ↦ (tUnitRat : RatT) ^ (permCoxeterSystem n).length w)]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [map_pow, val_tUnitRat]
  rw [hmap, isUnit_iff_ne_zero]
  intro hzero
  exact W0_ne_zero n (IsFractionRing.injective LaurentZ RatT (by simpa using hzero))

/-- The unital Satake algebra isomorphism
$e_0 H_{\mathbb{Z}(t^{\pm 1})} e_0 \simeq_{\mathbb{Z}(t^{\pm 1})\text{-alg}}
\mathbb{Z}(t^{\pm 1})[X^{\pm 1}]^{S_n}$ over $\mathbb{Z}(t^{\pm 1})$. -/
noncomputable def satakeAlgEquivRatT (n : ℕ) :
    HeckeAlgebra.AffineGL.SphericalHecke tUnitRat n (isUnit_poincarePolyUniv_ratT n) ≃ₐ[RatT]
      HeckeAlgebra.symmetricLaurent RatT n :=
  HeckeAlgebra.AffineGL.satakeAlgEquiv tUnitRat n (isUnit_poincarePolyUniv_ratT n)

@[simp]
theorem satakeAlgEquivRatT_symm_apply (n : ℕ) (f : HeckeAlgebra.symmetricLaurent RatT n) :
    ((satakeAlgEquivRatT n).symm f).val =
      HeckeAlgebra.AffineGL.ofLaurent tUnitRat f.1 *
        HeckeAlgebra.AffineGL.satakeIdempotent tUnitRat n (isUnit_poincarePolyUniv_ratT n) :=
  HeckeAlgebra.AffineGL.satakeAlgEquiv_symm_apply (isUnit_poincarePolyUniv_ratT n) f

@[simp]
theorem coe_satakeAlgEquivRatT_apply (n : ℕ)
    (x : HeckeAlgebra.AffineGL.SphericalHecke tUnitRat n (isUnit_poincarePolyUniv_ratT n)) :
    (satakeAlgEquivRatT n x : AddMonoidAlgebra RatT (Fin n → ℤ)) =
      HeckeAlgebra.AffineGL.polyProj tUnitRat x.val :=
  HeckeAlgebra.AffineGL.coe_satakeAlgEquiv_apply (isUnit_poincarePolyUniv_ratT n) x

/-- The Bernstein center algebra isomorphism over $\mathbb{Z}(t^{\pm 1})$:
$Z(H_{\mathbb{Z}(t^{\pm 1})}) \simeq_{\mathbb{Z}(t^{\pm 1})\text{-alg}}
\mathbb{Z}(t^{\pm 1})[X^{\pm 1}]^{S_n}$. -/
noncomputable def centerAlgEquivRatT (n : ℕ) :
    Subalgebra.center RatT (HRat n) ≃ₐ[RatT] HeckeAlgebra.symmetricLaurent RatT n :=
  HeckeAlgebra.AffineGL.centerAlgEquiv tUnitRat n

@[simp]
theorem centerAlgEquivRatT_symm_apply (n : ℕ) (f : HeckeAlgebra.symmetricLaurent RatT n) :
    ((centerAlgEquivRatT n).symm f : HRat n) = HeckeAlgebra.AffineGL.ofLaurent tUnitRat f.1 :=
  HeckeAlgebra.AffineGL.centerAlgEquiv_symm_apply f

@[simp]
theorem ofLaurent_centerAlgEquivRatT_apply (n : ℕ) (z : Subalgebra.center RatT (HRat n)) :
    HeckeAlgebra.AffineGL.ofLaurent tUnitRat (centerAlgEquivRatT n z).1 = z.1 :=
  HeckeAlgebra.AffineGL.ofLaurent_centerAlgEquiv_apply z

/-- Full Satake isomorphism over $\mathbb{Z}(t^{\pm 1})$:
$\mathbf{1}_0 H_{\mathbb{Z}(t^{\pm 1})} \mathbf{1}_0 = Z(H_{\mathbb{Z}(t^{\pm 1})}) \mathbf{1}_0 =
\mathbb{Z}(t^{\pm 1})[X^{\pm 1}]^{S_n} \mathbf{1}_0$, together with `satakeAlgEquivRatT` and
`centerAlgEquivRatT`. -/
theorem satake_isomorphism_over_ratT (n : ℕ) :
    let e : HRat n := HeckeAlgebra.AffineGL.oneZero tUnitRat n
    {x : HRat n | ∃ h : HRat n, x = e * h * e} =
      {x : HRat n | ∃ z ∈ Subalgebra.center RatT (HRat n), x = z * e} ∧
    {x : HRat n | ∃ z ∈ Subalgebra.center RatT (HRat n), x = z * e} =
      {x : HRat n | ∃ f ∈ HeckeAlgebra.symmetricLaurent RatT n,
        x = HeckeAlgebra.AffineGL.ofLaurent tUnitRat f * e} := by
  dsimp only
  have h2 :
      {x : HRat n | ∃ z ∈ Subalgebra.center RatT (HRat n),
          x = z * HeckeAlgebra.AffineGL.oneZero tUnitRat n} =
        {x : HRat n | ∃ f ∈ HeckeAlgebra.symmetricLaurent RatT n,
          x = HeckeAlgebra.AffineGL.ofLaurent tUnitRat f *
            HeckeAlgebra.AffineGL.oneZero tUnitRat n} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨f, hf, rfl⟩ := HeckeAlgebra.AffineGL.mem_subalgebraCenter_iff.mp hz
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨HeckeAlgebra.AffineGL.ofLaurent tUnitRat f,
        HeckeAlgebra.AffineGL.mem_subalgebraCenter_iff.mpr ⟨f, hf, rfl⟩, rfl⟩
  refine ⟨?_, h2⟩
  rw [h2]
  ext x
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨f, ⟨hf, hfeq⟩, -⟩ := HeckeAlgebra.AffineGL.oneZero_mul_mul_oneZero_mem_symmetric h
    exact ⟨f, hf, hfeq⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨(↑(isUnit_poincarePolyUniv_ratT n).unit⁻¹ : RatT) •
        HeckeAlgebra.AffineGL.ofLaurent tUnitRat f,
      HeckeAlgebra.AffineGL.exists_oneZero_mul_mul_oneZero_of_isUnit
        (isUnit_poincarePolyUniv_ratT n) hf⟩

end PBWAndSatake

/-! ### Hall--Littlewood $P$-polynomials via the affine Hecke algebra -/

section HallLittlewood

variable {n : ℕ}

/-- The Hall--Littlewood $P$-polynomial $P_\lambda(t) \in \mathbb{Z}[t^{\pm 1}][X^{\pm 1}]$
defined via the affine Hecke algebra symmetrizer relation
$W_\lambda(t) P_\lambda(t) \mathbf{1}_0 = \mathbf{1}_0 X^\lambda \mathbf{1}_0$. -/
noncomputable def hallLittlewoodP_aha (lam : Fin n → ℤ) : LaurentX n :=
  HeckeAlgebra.AffineGL.hallLittlewoodLaurent tUnit lam

theorem hallLittlewoodP_aha_def (lam : Fin n → ℤ) :
    hallLittlewoodP_aha lam = HeckeAlgebra.AffineGL.hallLittlewoodLaurent tUnit lam := (rfl)

/-- Defining symmetrizer equation for Hall--Littlewood $P$-polynomials: for dominant
$\lambda \in (\mathbb{Z}^n)_+$,
$W_\lambda(t) P_\lambda(t) \mathbf{1}_0 = \mathbf{1}_0 X^\lambda \mathbf{1}_0$. -/
theorem WLambda_smul_hallLittlewoodP_aha_mul_oneZero (lam : Fin n → ℤ) (hlam : Antitone lam) :
    WLambda lam •
        (HeckeAlgebra.AffineGL.ofLaurent tUnit (hallLittlewoodP_aha lam) * oneZeroH n) =
      oneZeroH n * HeckeAlgebra.AffineGL.Xpow tUnit lam * oneZeroH n := by
  rw [WLambda_eq_poincarePoly hlam, hallLittlewoodP_aha_def, oneZeroH_def]
  exact HeckeAlgebra.AffineGL.poincarePoly_smul_hallLittlewoodLaurent_mul_oneZero lam hlam

/-- Polynomial-projection form of the defining equation: for dominant $\lambda$,
$W_\lambda(t) P_\lambda(t) = \mathrm{polyProj}(\mathbf{1}_0 X^\lambda)$. -/
theorem WLambda_smul_hallLittlewoodP_aha_eq_polyProj (lam : Fin n → ℤ) (hlam : Antitone lam) :
    WLambda lam • hallLittlewoodP_aha lam =
      HeckeAlgebra.AffineGL.polyProj tUnit (oneZeroH n * HeckeAlgebra.AffineGL.Xpow tUnit lam) := by
  rw [WLambda_eq_poincarePoly hlam, hallLittlewoodP_aha_def, oneZeroH_def]
  exact HeckeAlgebra.AffineGL.poincarePoly_smul_hallLittlewoodLaurent_eq_polyProj lam hlam

/-- Uniqueness characterization of `hallLittlewoodP_aha lam`: any Laurent polynomial $f$ satisfying
$W_\lambda(t) f \mathbf{1}_0 = \mathbf{1}_0 X^\lambda \mathbf{1}_0$ equals
`hallLittlewoodP_aha lam`. -/
theorem eq_hallLittlewoodP_aha_of_WLambda_smul {lam : Fin n → ℤ} (hlam : Antitone lam)
    {f : LaurentX n}
    (hf : WLambda lam • (HeckeAlgebra.AffineGL.ofLaurent tUnit f * oneZeroH n) =
      oneZeroH n * HeckeAlgebra.AffineGL.Xpow tUnit lam * oneZeroH n) :
    f = hallLittlewoodP_aha lam := by
  have heq :
      HeckeAlgebra.AffineGL.ofLaurent tUnit (WLambda lam • f) * oneZeroH n =
        HeckeAlgebra.AffineGL.ofLaurent tUnit (WLambda lam • hallLittlewoodP_aha lam) *
          oneZeroH n := by
    rw [map_smul, map_smul, smul_mul_assoc, smul_mul_assoc, hf,
      WLambda_smul_hallLittlewoodP_aha_mul_oneZero lam hlam]
  have hsmul : WLambda lam • f = WLambda lam • hallLittlewoodP_aha lam :=
    HeckeAlgebra.AffineGL.ofLaurent_mul_oneZero_injective heq
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun μ ↦ ?_)
  have hμ := congrArg (fun p : LaurentX n ↦ p.coeff μ) hsmul
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hμ
  exact mul_left_cancel₀ (WLambda_ne_zero lam) hμ

/-- For every dominant weight $\lambda \in (\mathbb{Z}^n)_+$, $P_\lambda(t)$ is symmetric in
$X_1, \dots, X_n$. -/
theorem hallLittlewoodP_aha_mem_symmetric (lam : Fin n → ℤ) (hlam : Antitone lam) :
    hallLittlewoodP_aha lam ∈ HeckeAlgebra.symmetricLaurent LaurentZ n :=
  HeckeAlgebra.AffineGL.hallLittlewoodLaurent_mem_symmetric hlam

/-- Shift identity for Hall--Littlewood $P$-polynomials:
$P_{(\lambda_1 + k, \dots, \lambda_n + k)}(t) = (X_1 \cdots X_n)^k P_\lambda(t)$. -/
theorem hallLittlewoodP_aha_shift (lam : Fin n → ℤ) (k : ℤ) :
    hallLittlewoodP_aha (fun i ↦ lam i + k) =
      AddMonoidAlgebra.single (fun _ : Fin n ↦ k) (1 : LaurentZ) * hallLittlewoodP_aha lam :=
  HeckeAlgebra.AffineGL.hallLittlewoodLaurent_add_const lam k

/-- Agreement of the affine Hecke algebra Hall--Littlewood polynomial `hallLittlewoodP_aha` with
the canonical `TauCeti.hallLittlewoodP` polynomial on dominant nonnegative weights. -/
theorem hallLittlewoodP_aha_eq_tauCeti (lam : Fin n → ℕ) (hlam : Antitone lam) :
    hallLittlewoodP_aha (weightToInt lam) =
      HeckeAlgebra.mvToLaurent LaurentZ n
        (TauCeti.hallLittlewoodP LaurentZ n (youngDiagramOfWeight lam hlam) tParam) := by
  have hμ : (youngDiagramOfWeight lam hlam).colLen 0 ≤ n := colLen_zero_youngDiagramOfWeight_le hlam
  have h := HeckeAlgebra.AffineGL.hallLittlewoodLaurent_rowLen_eq_mvPoly_hallLittlewoodP
    (t := tUnit) hμ
  have hwt : (fun i : Fin n ↦ ((youngDiagramOfWeight lam hlam).rowLen i : ℤ)) =
      weightToInt lam := by
    funext i
    rw [weightToInt_apply, rowLen_youngDiagramOfWeight hlam i.1, dite_eq_left i.2]
  rw [hwt] at h
  exact h

end HallLittlewood

end Papers.arxiv_2407_14652

end
