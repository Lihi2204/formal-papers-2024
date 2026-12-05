module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshi Gupta, "On the restriction of
   some irreducible mod $p$ representations", arXiv:2405.20007,
   https://arxiv.org/abs/2405.20007. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20007.SemisimpleCancellation
public import Papers.arxiv_2405_20007.SymmetricIrreducibility
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.RepresentationTheory.Intertwining

/-!
# Quadratic Extension Restriction and Clebsch–Gordan Semisimplification

This module formalizes Section 3 up through Theorem `\label{T1}` of Shubhanshi Gupta,
*"On the restriction of some irreducible mod $p$ representations"* (`arXiv:2405.20007`):

* `nonempty_semisimplification_equiv_of_equiv`: congruence of `semisimplification` under
  representation equivalence.
* `char_tprod_symDetRep_diagGL`, `char_res_quad_diagGL` (`\label{L1}`): equality of the
  characters of $V_{r_1} \otimes V_{r_2}$ and
  $\bigoplus_{i=0}^{\min(r_1, r_2)} V_{r_1 + r_2 - 2i}(i)$ on diagonal matrices in $G_p$.
* `char_tprod_symDetRep_of_entry_zero`, `char_res_quad_upperTriangular`,
  `char_res_quad_upperTriangular_one` (`\label{C1}`): extension to upper-triangular matrices.
* `char_res_quad_of_irreducible_charpoly` (`\label{C2}`): extension to elements with irreducible
  characteristic polynomial over $\mathbb{F}_p$.
* `char_res_quad_eq`, `semisimplification_tprod_symDetRep_equiv`,
  `semisimplification_resPiSymDetRepFinTwo_equiv` (`\label{T1}`): full character equality across
  all conjugacy classes of $G_p$ and the Clebsch–Gordan semisimplification isomorphism for
  $r_1 + r_2 < p$.
-/

public section

namespace Papers.arxiv_2405_20007

open Matrix
open scoped MonoidAlgebra TensorProduct DirectSum

section SemisimplificationCongruence

/-- Equivalence of finite-dimensional representations induces an equivalence between their
semisimplifications. -/
theorem nonempty_semisimplification_equiv_of_equiv
    {k G V₁ V₂ : Type*} [Field k] [Monoid G]
    [AddCommGroup V₁] [Module k V₁] [FiniteDimensional k V₁]
    [AddCommGroup V₂] [Module k V₂] [FiniteDimensional k V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (e : ρ₁.Equiv ρ₂) :
    Nonempty ((semisimplification ρ₁).Equiv (semisimplification ρ₂)) := by
  have _ := isSemisimpleRepresentation_semisimplification ρ₁
  have _ := isSemisimpleRepresentation_semisimplification ρ₂
  have _ := isNoetherian_asModule (semisimplification ρ₁)
  have _ := isArtinian_asModule (semisimplification ρ₁)
  have _ := isNoetherian_asModule (semisimplification ρ₂)
  have _ := isArtinian_asModule (semisimplification ρ₂)
  have _ := isNoetherian_asModule ρ₁
  have _ := isArtinian_asModule ρ₁
  have _ := isNoetherian_asModule ρ₂
  have _ := isArtinian_asModule ρ₂
  refine nonempty_equiv_of_isSemisimple_of_jordanHolderMultiplicity_eq
    (semisimplification ρ₁) (semisimplification ρ₂) fun S _ _ _ ↦ ?_
  rw [jordanHolderMultiplicity_semisimplification ρ₁ S,
    jordanHolderMultiplicity_semisimplification ρ₂ S]
  exact TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv
    (TauCeti.Representation.asModuleLinearEquivOfEquiv e) S

end SemisimplificationCongruence

section LemmaL1

private theorem sum_clebsch_gordan_dims_le {r₁ r₂ : ℕ} (hr : r₂ ≤ r₁) :
    ∑ i : Fin (r₂ + 1), (r₁ + r₂ - 2 * i.1 + 1) = (r₁ + 1) * (r₂ + 1) := by
  induction r₂ generalizing r₁ with
  | zero => simp
  | succ r₂ ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, mul_zero, Nat.sub_zero, Fin.val_succ]
    have hrest : ∑ i : Fin (r₂ + 1), (r₁ + (r₂ + 1) - 2 * (i.1 + 1) + 1) =
        ∑ i : Fin (r₂ + 1), ((r₁ - 1) + r₂ - 2 * i.1 + 1) :=
      Finset.sum_congr rfl fun i _ ↦ by omega
    rw [hrest, ih (by omega)]
    have hr1 : 1 ≤ r₁ := by omega
    zify [hr1]; ring

private theorem sum_clebsch_gordan_dims (r₁ r₂ : ℕ) :
    ∑ i : Fin (min r₁ r₂ + 1), (r₁ + r₂ - 2 * i.1 + 1) = (r₁ + 1) * (r₂ + 1) := by
  rcases le_total r₂ r₁ with h | h
  · rw [min_eq_right h]; exact sum_clebsch_gordan_dims_le h
  · rw [min_eq_left h]
    calc
      ∑ i : Fin (r₁ + 1), (r₁ + r₂ - 2 * i.1 + 1)
          = ∑ i : Fin (r₁ + 1), (r₂ + r₁ - 2 * i.1 + 1) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm r₁ r₂]
      _ = (r₂ + 1) * (r₁ + 1) := sum_clebsch_gordan_dims_le h
      _ = (r₁ + 1) * (r₂ + 1) := Nat.mul_comm _ _

private theorem sub_mul_sum_pow {R : Type*} [CommRing R] (x y : R) (m : ℕ) :
    (x - y) * ∑ j : Fin (m + 1), x ^ (m - j.1) * y ^ j.1 = x ^ (m + 1) - y ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hlead : ∑ i : Fin (m + 1), x ^ (m + 1 - i.castSucc.1) * y ^ i.castSucc.1 =
        x * ∑ i : Fin (m + 1), x ^ (m - i.1) * y ^ i.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : m + 1 - i.1 = (m - i.1) + 1 := by omega
      simp only [Fin.val_castSucc, hi, pow_succ]; ring
    have hlast :
        x ^ (m + 1 - (Fin.last (m + 1)).1) * y ^ (Fin.last (m + 1)).1 = y ^ (m + 1) := by simp
    rw [hlead, hlast, mul_add, ← mul_assoc, mul_comm (x - y) x, mul_assoc, ih]; ring

private theorem character_comp_apply {k G H V : Type*} [Field k] [Monoid G] [Monoid H]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (f : H →* G) (h : H) :
    Representation.character (ρ.comp f) h = ρ.character (f h) :=
  rfl

private theorem char_tprod_symDetRep_diagGL_le (k : Type) [Field k] {r₁ r₂ : ℕ}
    (hr : r₂ ≤ r₁) (a d : kˣ) :
    (((symDetRep k r₁ 0).tprod (symDetRep k r₂ 0)).character (TauCeti.diagGL ![a, d])) =
      (Representation.directSum fun i : Fin (min r₁ r₂ + 1) ↦
        symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).character (TauCeti.diagGL ![a, d]) := by
  rw [Representation.char_tensor, Pi.mul_apply, Representation.char_directSum,
    char_symDetRep_diagGL, char_symDetRep_diagGL, zpow_zero, Units.val_one, one_mul, one_mul,
    Finset.sum_congr rfl]
  · simp_rw [char_symDetRep_diagGL, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mul,
      mul_pow]
    have hmin : min r₁ r₂ = r₂ := min_eq_right hr
    let x : k := a
    let y : k := d
    have hsum_cast : (∑ i : Fin (min r₁ r₂ + 1),
        x ^ i.1 * y ^ i.1 *
          ∑ j : Fin (r₁ + r₂ - 2 * i.1 + 1), x ^ (r₁ + r₂ - 2 * i.1 - j.1) * y ^ j.1) =
        ∑ i : Fin (r₂ + 1),
          x ^ i.1 * y ^ i.1 *
            ∑ j : Fin (r₁ + r₂ - 2 * i.1 + 1), x ^ (r₁ + r₂ - 2 * i.1 - j.1) * y ^ j.1 :=
      Finset.sum_equiv (Fin.castOrderIso (by rw [hmin])).toEquiv (fun _ ↦ by simp) fun _ _ ↦ rfl
    rw [hsum_cast]
    by_cases had : a = d
    · have hxy : y = x := by simp [x, y, had]
      have hterm : ∀ m : ℕ, ∑ j : Fin (m + 1), x ^ (m - j.1) * y ^ j.1 =
          ((m + 1 : ℕ) : k) * x ^ m := by
        intro m
        calc
          ∑ j : Fin (m + 1), x ^ (m - j.1) * y ^ j.1
              = ∑ j : Fin (m + 1), x ^ m :=
                Finset.sum_congr rfl fun j _ ↦ by
                  rw [hxy, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ j.2)]
          _ = ((m + 1 : ℕ) : k) * x ^ m := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      change (∑ i : Fin (r₁ + 1), x ^ (r₁ - i.1) * y ^ i.1) *
          (∑ j : Fin (r₂ + 1), x ^ (r₂ - j.1) * y ^ j.1) = _
      rw [hterm r₁, hterm r₂]
      calc
        ((r₁ + 1 : ℕ) : k) * x ^ r₁ * (((r₂ + 1 : ℕ) : k) * x ^ r₂)
            = (((r₁ + 1) * (r₂ + 1) : ℕ) : k) * x ^ (r₁ + r₂) := by
              rw [Nat.cast_mul, pow_add]; ring
        _ = (∑ i : Fin (r₂ + 1), ((r₁ + r₂ - 2 * i.1 + 1 : ℕ) : k)) * x ^ (r₁ + r₂) := by
            rw [← Nat.cast_sum, sum_clebsch_gordan_dims_le hr]
        _ = ∑ i : Fin (r₂ + 1),
              x ^ i.1 * y ^ i.1 *
                ∑ j : Fin (r₁ + r₂ - 2 * i.1 + 1), x ^ (r₁ + r₂ - 2 * i.1 - j.1) * y ^ j.1 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hterm (r₁ + r₂ - 2 * i.1), hxy]
            have hpow : x ^ i.1 * x ^ i.1 * (((r₁ + r₂ - 2 * i.1 + 1 : ℕ) : k) *
                x ^ (r₁ + r₂ - 2 * i.1)) =
                ((r₁ + r₂ - 2 * i.1 + 1 : ℕ) : k) *
                  (x ^ (i.1 + i.1 + (r₁ + r₂ - 2 * i.1))) := by
              rw [pow_add, pow_add]; ring
            have hexp : i.1 + i.1 + (r₁ + r₂ - 2 * i.1) = r₁ + r₂ := by omega
            rw [hpow, hexp]
    · have hne : x - y ≠ 0 := sub_ne_zero.mpr fun h ↦ had (Units.ext h)
      apply mul_left_cancel₀ hne
      change (x - y) * ((∑ i : Fin (r₁ + 1), x ^ (r₁ - i.1) * y ^ i.1) *
          (∑ j : Fin (r₂ + 1), x ^ (r₂ - j.1) * y ^ j.1)) = _
      rw [← mul_assoc, sub_mul_sum_pow, sub_mul, Finset.mul_sum, Finset.mul_sum]
      have hrev : ∑ j : Fin (r₂ + 1), y ^ (r₁ + 1) * (x ^ (r₂ - j.1) * y ^ j.1) =
          ∑ j : Fin (r₂ + 1), x ^ j.1 * y ^ (r₁ + r₂ + 1 - j.1) := by
        refine Finset.sum_equiv Fin.revPerm (fun _ ↦ by simp) fun j _ ↦ ?_
        simp only [Fin.revPerm_apply, Fin.val_rev]
        have h1 : r₂ - j.1 = r₂ + 1 - (j.1 + 1) := by omega
        have h2 : r₁ + 1 + j.1 = r₁ + r₂ + 1 - (r₂ + 1 - (j.1 + 1)) := by omega
        rw [h1, ← mul_assoc, mul_comm (y ^ (r₁ + 1)), mul_assoc, ← pow_add, h2]
      have hfst : ∑ j : Fin (r₂ + 1), x ^ (r₁ + 1) * (x ^ (r₂ - j.1) * y ^ j.1) =
          ∑ j : Fin (r₂ + 1), x ^ (r₁ + r₂ + 1 - j.1) * y ^ j.1 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : r₁ + 1 + (r₂ - j.1) = r₁ + r₂ + 1 - j.1 := by omega
        rw [← mul_assoc, ← pow_add, h1]
      rw [hfst, hrev, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, mul_comm (x - y), mul_assoc, sub_mul_sum_pow]
      have hle2 : 2 * i.1 ≤ r₁ + r₂ := by omega
      have hxp : x ^ i.1 * x ^ (r₁ + r₂ - 2 * i.1 + 1) = x ^ (r₁ + r₂ + 1 - i.1) := by
        rw [← pow_add]; congr 1; omega
      have hyp : y ^ i.1 * y ^ (r₁ + r₂ - 2 * i.1 + 1) = y ^ (r₁ + r₂ + 1 - i.1) := by
        rw [← pow_add]; congr 1; omega
      calc
        x ^ (r₁ + r₂ + 1 - i.1) * y ^ i.1 - x ^ i.1 * y ^ (r₁ + r₂ + 1 - i.1)
            = x ^ i.1 * x ^ (r₁ + r₂ - 2 * i.1 + 1) * y ^ i.1 -
                x ^ i.1 * (y ^ i.1 * y ^ (r₁ + r₂ - 2 * i.1 + 1)) := by rw [hxp, hyp]
        _ = x ^ i.1 * y ^ i.1 *
              (x ^ (r₁ + r₂ - 2 * i.1 + 1) - y ^ (r₁ + r₂ - 2 * i.1 + 1)) := by ring
  · intro i _; rfl

/-- **Lemma `\label{L1}` (Gupta, Section 3).**
On any diagonal element `TauCeti.diagGL ![a, d]` of $\mathrm{GL}_2(k)$, the character of
$V_{r_1} \otimes V_{r_2}$ equals the character of
$\bigoplus_{i=0}^{\min(r_1, r_2)} V_{r_1 + r_2 - 2i}(i)$. -/
theorem char_tprod_symDetRep_diagGL (k : Type) [Field k] (r₁ r₂ : ℕ) (a d : kˣ) :
    (((symDetRep k r₁ 0).tprod (symDetRep k r₂ 0)).character (TauCeti.diagGL ![a, d])) =
      (Representation.directSum fun i : Fin (min r₁ r₂ + 1) ↦
        symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).character (TauCeti.diagGL ![a, d]) := by
  rcases le_total r₂ r₁ with hr | hr
  · exact char_tprod_symDetRep_diagGL_le k hr a d
  · have hswap := char_tprod_symDetRep_diagGL_le k hr a d
    rw [Representation.char_tensor, Pi.mul_apply, mul_comm, ← Pi.mul_apply,
      ← Representation.char_tensor] at hswap
    rw [hswap, Representation.char_directSum, Representation.char_directSum]
    simp_rw [char_symDetRep_diagGL]
    refine Finset.sum_equiv (Fin.castOrderIso (by rw [min_comm])).toEquiv (fun _ ↦ by simp) ?_
    intro i _
    congr 1
    refine Finset.sum_equiv
      (Fin.castOrderIso (by dsimp; rw [Nat.add_comm r₁ r₂]; rfl)).toEquiv
      (fun _ ↦ by simp) fun j _ ↦ ?_
    congr 2; change r₂ + r₁ - 2 * i.1 - j.1 = r₁ + r₂ - 2 * i.1 - j.1; omega

/-- **Lemma `\label{L1}` (Gupta, Section 3), $G_p$-restricted form.** -/
theorem char_res_quad_diagGL (p : ℕ) (k : Type) [Field k] [Algebra (ZMod p) k]
    (r₁ r₂ : ℕ) (a d : (ZMod p)ˣ) :
    Representation.character
        (Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
          ((symDetRep k r₂ 0).comp (resGLHom p k)))
        (TauCeti.diagGL ![a, d]) =
      (Representation.directSum fun i : Fin (min r₁ r₂ + 1) ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k)).character
          (TauCeti.diagGL ![a, d]) := by
  let φ : (ZMod p)ˣ →* kˣ := Units.map (algebraMap (ZMod p) k : ZMod p →* k)
  have hdiag : resGLHom p k (TauCeti.diagGL ![a, d]) = TauCeti.diagGL ![φ a, φ d] := by
    rw [resGLHom_apply, TauCeti.map_diagGL]
    congr 1; ext i; fin_cases i <;> rfl
  rw [Representation.char_tensor, Pi.mul_apply, character_comp_apply, character_comp_apply,
    hdiag, ← Pi.mul_apply, ← Representation.char_tensor, char_tprod_symDetRep_diagGL,
    Representation.char_directSum, Representation.char_directSum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [character_comp_apply, hdiag]

end LemmaL1

section CorollaryC1

/-- Character of `symDetRep k r m` at an upper-triangular element $g \in \mathrm{GL}_2(k)$
equals its character at the diagonal matrix of its diagonal entries. -/
theorem char_symDetRep_of_entry_zero (k : Type) [Field k] (r : ℕ) (m : ℤ)
    (g : GL (Fin 2) k) (hg : (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0)
    {u₀ u₁ : kˣ} (hu₀ : (u₀ : k) = (g : Matrix (Fin 2) (Fin 2) k) 0 0)
    (hu₁ : (u₁ : k) = (g : Matrix (Fin 2) (Fin 2) k) 1 1) :
    (symDetRep k r m).character g =
      (symDetRep k r m).character (TauCeti.diagGL ![u₀, u₁]) := by
  have hdet : Matrix.GeneralLinearGroup.det g = u₀ * u₁ := by
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hg, mul_zero, sub_zero,
      Units.val_mul, hu₀, hu₁]
  conv_lhs =>
    rw [Representation.char_iso (symDetEquivPoly k r m),
      char_polySymDetRep_upperTriangular k r m g hg]
  rw [char_symDetRep_diagGL, detPowChar_apply, hdet, hu₀, hu₁]

private theorem exists_diag_units_of_entry_zero {k : Type*} [Field k] (g : GL (Fin 2) k)
    (hg : (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0) :
    ∃ u₀ u₁ : kˣ, (u₀ : k) = (g : Matrix (Fin 2) (Fin 2) k) 0 0 ∧
      (u₁ : k) = (g : Matrix (Fin 2) (Fin 2) k) 1 1 := by
  have hdet_ne : (g : Matrix (Fin 2) (Fin 2) k).det ≠ 0 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact (Matrix.GeneralLinearGroup.det g).ne_zero
  rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at hdet_ne
  exact ⟨Units.mk0 _ (left_ne_zero_of_mul hdet_ne), Units.mk0 _ (right_ne_zero_of_mul hdet_ne),
    rfl, rfl⟩

/-- **Corollary `\label{C1}` (Gupta, Section 3), over an arbitrary field `k`.**
On any upper-triangular $g \in \mathrm{GL}_2(k)$, the characters of $V_{r_1} \otimes V_{r_2}$
and $\bigoplus_{i=0}^{\min(r_1, r_2)} V_{r_1 + r_2 - 2i}(i)$ coincide. -/
theorem char_tprod_symDetRep_of_entry_zero (k : Type) [Field k] (r₁ r₂ : ℕ)
    (g : GL (Fin 2) k) (hg : (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0) :
    (((symDetRep k r₁ 0).tprod (symDetRep k r₂ 0)).character g) =
      (Representation.directSum fun i : Fin (min r₁ r₂ + 1) ↦
        symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).character g := by
  obtain ⟨u₀, u₁, hu₀, hu₁⟩ := exists_diag_units_of_entry_zero g hg
  rw [Representation.char_tensor, Pi.mul_apply,
    char_symDetRep_of_entry_zero k r₁ 0 g hg hu₀ hu₁,
    char_symDetRep_of_entry_zero k r₂ 0 g hg hu₀ hu₁,
    ← Pi.mul_apply, ← Representation.char_tensor, char_tprod_symDetRep_diagGL,
    Representation.char_directSum, Representation.char_directSum]
  exact Finset.sum_congr rfl fun i _ ↦ (char_symDetRep_of_entry_zero k _ _ g hg hu₀ hu₁).symm

/-- **Corollary `\label{C1}` (Gupta, Section 3), $G_p$-restricted form.** -/
theorem char_res_quad_upperTriangular (p : ℕ) (k : Type) [Field k] [Algebra (ZMod p) k]
    (r₁ r₂ : ℕ) (g : GL (Fin 2) (ZMod p))
    (hg : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0) :
    Representation.character
        (Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
          ((symDetRep k r₂ 0).comp (resGLHom p k)))
        g =
      (Representation.directSum fun i : Fin (min r₁ r₂ + 1) ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k)).character g := by
  have hg' : (resGLHom p k g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by
    rw [resGLHom_apply, Matrix.GeneralLinearGroup.map_apply, hg, map_zero]
  rw [Representation.char_tensor, Pi.mul_apply, character_comp_apply, character_comp_apply,
    ← Pi.mul_apply, ← Representation.char_tensor,
    char_tprod_symDetRep_of_entry_zero k r₁ r₂ (resGLHom p k g) hg',
    Representation.char_directSum, Representation.char_directSum]
  exact Finset.sum_congr rfl fun i _ ↦ character_comp_apply _ _ _

/-- **Corollary `\label{C1}` (Gupta, Section 3), specialization to
$\begin{pmatrix} a & 1 \\ 0 & d \end{pmatrix} \in G_p$.** -/
theorem char_res_quad_upperTriangular_one (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra (ZMod p) k] (r₁ r₂ : ℕ) (a d : (ZMod p)ˣ) :
    Representation.character
        (Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
          ((symDetRep k r₂ 0).comp (resGLHom p k)))
        (Matrix.GeneralLinearGroup.mkOfDetNeZero
          (Matrix.of fun i j : Fin 2 ↦
            if i = 0 then (if j = 0 then (a : ZMod p) else 1)
            else (if j = 1 then (d : ZMod p) else 0))
          (by simp [Matrix.det_fin_two])) =
      (Representation.directSum fun i : Fin (min r₁ r₂ + 1) ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k)).character
        (Matrix.GeneralLinearGroup.mkOfDetNeZero
          (Matrix.of fun i j : Fin 2 ↦
            if i = 0 then (if j = 0 then (a : ZMod p) else 1)
            else (if j = 1 then (d : ZMod p) else 0))
          (by simp [Matrix.det_fin_two])) :=
  char_res_quad_upperTriangular p k r₁ r₂ _ (by simp)

end CorollaryC1

section CorollaryC2

/-- **Corollary `\label{C2}` (Gupta, Section 3).**
If $g \in G_p$ has an irreducible characteristic polynomial over $\mathbb{F}_p$, then
the characters of $V_{r_1} \otimes V_{r_2}$ and
$\bigoplus_{i=0}^{\min(r_1, r_2)} V_{r_1 + r_2 - 2i}(i)$ agree on $g$. -/
theorem char_res_quad_of_irreducible_charpoly (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [IsAlgClosed k] [Algebra (ZMod p) k] (r₁ r₂ : ℕ) (g : GL (Fin 2) (ZMod p))
    (hirr : Irreducible (g : Matrix (Fin 2) (Fin 2) (ZMod p)).charpoly) :
    Representation.character
        (Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
          ((symDetRep k r₂ 0).comp (resGLHom p k)))
        g =
      (Representation.directSum fun i : Fin (min r₁ r₂ + 1) ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k)).character g := by
  let g' : GL (Fin 2) k := resGLHom p k g
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := g
  let M' : Matrix (Fin 2) (Fin 2) k := g'
  have hmap : M' = M.map (algebraMap (ZMod p) k) := by
    ext i j; simp [M', M, g', resGLHom_apply]
  have hchar : M'.charpoly = M.charpoly.map (algebraMap (ZMod p) k) := by
    rw [hmap, Matrix.charpoly_map]
  have hsep : M.charpoly.Separable := PerfectField.separable_of_irreducible hirr
  have hsep' : M'.charpoly.Separable := hchar ▸ hsep.map
  have hnodup : M'.charpoly.roots.Nodup := Polynomial.nodup_roots hsep'
  have hsplits : M'.charpoly.Splits := IsAlgClosed.splits M'.charpoly
  have hmonic : M'.charpoly.Monic := Matrix.charpoly_monic M'
  have hdeg : M'.charpoly.natDegree = 2 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hcard : M'.charpoly.roots.card = 2 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  obtain ⟨α, β, hroots⟩ := Multiset.card_eq_two.mp hcard
  have hne : α ≠ β := by
    rw [hroots, Multiset.insert_eq_cons, Multiset.nodup_cons] at hnodup
    exact fun hab ↦ hnodup.1 (hab ▸ Multiset.mem_singleton_self β)
  have htrace : M'.trace = α + β := by
    rw [Matrix.trace_eq_neg_charpoly_nextCoeff,
      hsplits.nextCoeff_eq_neg_sum_roots_of_monic hmonic, hroots]
    simp
  have hdet : M'.det = α * β := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin,
      hsplits.coeff_zero_eq_prod_roots_of_monic hmonic, hdeg, hroots]
    simp
  have hdet0 : M'.det ≠ 0 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact (Matrix.GeneralLinearGroup.det g').ne_zero
  have hα0 : α ≠ 0 := fun h ↦ hdet0 (by rw [hdet, h, zero_mul])
  have hβ0 : β ≠ 0 := fun h ↦ hdet0 (by rw [hdet, h, mul_zero])
  let uα : kˣ := Units.mk0 α hα0
  let uβ : kˣ := Units.mk0 β hβ0
  have hu : uα ≠ uβ := fun h ↦ hne (congrArg Units.val h)
  obtain ⟨c, hc⟩ := isConj_iff.mp (TauCeti.isConj_diagGL_of_trace_of_det hu htrace hdet)
  rw [Representation.char_tensor, Pi.mul_apply, character_comp_apply, character_comp_apply,
    ← Pi.mul_apply, ← Representation.char_tensor,
    ← Representation.char_conj _ g' c, hc, char_tprod_symDetRep_diagGL,
    Representation.char_directSum, Representation.char_directSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [character_comp_apply, ← Representation.char_conj _ g' c, hc]

end CorollaryC2

section TheoremT1

private theorem char_res_quad_congr {p : ℕ} (k : Type) [Field k] [Algebra (ZMod p) k]
    {r₁ r₂ : ℕ} {g h : GL (Fin 2) (ZMod p)} (hconj : IsConj g h)
    (heq : Representation.character
        (Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
          ((symDetRep k r₂ 0).comp (resGLHom p k)))
        h =
      (Representation.directSum fun i : Fin (min r₁ r₂ + 1) ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k)).character h) :
    Representation.character
        (Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
          ((symDetRep k r₂ 0).comp (resGLHom p k)))
        g =
      (Representation.directSum fun i : Fin (min r₁ r₂ + 1) ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k)).character g := by
  obtain ⟨c, hc⟩ := isConj_iff.mp ((resGLHom p k).map_isConj hconj)
  rw [Representation.char_tensor, Pi.mul_apply, character_comp_apply, character_comp_apply,
    ← Representation.char_conj (symDetRep k r₁ 0) (resGLHom p k g) c,
    ← Representation.char_conj (symDetRep k r₂ 0) (resGLHom p k g) c, hc,
    ← character_comp_apply, ← character_comp_apply, ← Pi.mul_apply,
    ← Representation.char_tensor, heq,
    Representation.char_directSum, Representation.char_directSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [character_comp_apply, character_comp_apply,
    ← Representation.char_conj (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)) (resGLHom p k g) c, hc]

/-- **Character equality in Theorem `\label{T1}` (Gupta, Section 3).**
For every element $g \in G_p = \mathrm{GL}_2(\mathbb{F}_p)$, the characters of
$V_{r_1} \otimes V_{r_2}$ and $\bigoplus_{i=0}^{\min(r_1, r_2)} V_{r_1 + r_2 - 2i}(i)$
agree on $g$. -/
theorem char_res_quad_eq (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k]
    [Algebra (ZMod p) k] (r₁ r₂ : ℕ) :
    Representation.character
        (Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
          ((symDetRep k r₂ 0).comp (resGLHom p k))) =
      (Representation.directSum fun i : Fin (min r₁ r₂ + 1) ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k)).character := by
  ext g
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := g
  by_cases hg : M ∈ Set.range (Matrix.scalar (Fin 2))
  · have hmem : g ∈ MonoidHom.range (Matrix.GeneralLinearGroup.scalar (Fin 2) (R := ZMod p)) := by
      rw [← Matrix.GeneralLinearGroup.center_eq_range_scalar]
      exact Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr hg
    obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp hmem
    have hdiag : TauCeti.diagGL ![a, a] = g := by
      have hfun : (![a, a] : Fin 2 → (ZMod p)ˣ) = fun _ ↦ a := by ext i; fin_cases i <;> rfl
      rw [hfun, TauCeti.diagGL_const, ha]
    rw [← hdiag]
    exact char_res_quad_diagGL p k r₁ r₂ a a
  · by_cases hroot : ∃ α : ZMod p, M.charpoly.IsRoot α
    · obtain ⟨α, hα⟩ := hroot
      rw [Polynomial.IsRoot, Matrix.charpoly_fin_two] at hα
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hα
      have hmul : α * (M.trace - α) = M.det := by linear_combination -hα
      have hdet0 : M.det ≠ 0 := by
        rw [← Matrix.GeneralLinearGroup.val_det_apply]
        exact (Matrix.GeneralLinearGroup.det g).ne_zero
      have hα0 : α ≠ 0 := fun h ↦ hdet0 (by rw [← hmul, h, zero_mul])
      have hβ0 : M.trace - α ≠ 0 := fun h ↦ hdet0 (by rw [← hmul, h, mul_zero])
      let uα : (ZMod p)ˣ := Units.mk0 α hα0
      let uβ : (ZMod p)ˣ := Units.mk0 (M.trace - α) hβ0
      by_cases hu : uα = uβ
      · have heq : α = M.trace - α := congrArg Units.val hu
        have htrace : M.trace = 2 * (uα : ZMod p) := by
          change M.trace = 2 * α; linear_combination -heq
        have hdet : M.det = (uα : ZMod p) * (uα : ZMod p) := by
          change M.det = α * α; linear_combination -hmul - α * heq
        have hconj : IsConj g (TauCeti.jordanGL uα (1 : ZMod p)) :=
          TauCeti.isConj_jordanGL_one_of_trace_of_det hg htrace hdet
        have hjord_entry : (TauCeti.jordanGL uα (1 : ZMod p) :
            Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 := by
          rw [TauCeti.coe_jordanGL]; simp
        exact char_res_quad_congr k hconj
          (char_res_quad_upperTriangular p k r₁ r₂ _ hjord_entry)
      · have htrace : M.trace = (uα : ZMod p) + (uβ : ZMod p) := by
          change M.trace = α + (M.trace - α); ring
        have hdet : M.det = (uα : ZMod p) * (uβ : ZMod p) := hmul.symm
        exact char_res_quad_congr k (TauCeti.isConj_diagGL_of_trace_of_det hu htrace hdet)
          (char_res_quad_diagGL p k r₁ r₂ uα uβ)
    · push Not at hroot
      have hdeg : M.charpoly.natDegree ∈ Finset.Icc 1 3 := by
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; decide
      exact char_res_quad_of_irreducible_charpoly p k r₁ r₂ g
        (Polynomial.irreducible_of_degree_le_three_of_not_isRoot hdeg hroot)

private theorem semisimplification_res_equiv_of_char_finrank (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k]
    {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k (GL (Fin 2) (ZMod p)) V)
    {r₁ r₂ : ℕ} (hr : r₁ + r₂ < p)
    (hchar : ρ.character =
      (Representation.directSum fun i : Fin (min r₁ r₂ + 1) ↦
        (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k)).character)
    (hdim : Module.finrank k V = (r₁ + 1) * (r₂ + 1)) :
    Nonempty
      ((semisimplification ρ).Equiv
        (Representation.directSum fun i : Fin (min r₁ r₂ + 1) ↦
          (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k))) := by
  let W : ∀ i : Fin (min r₁ r₂ + 1), Representation k (GL (Fin 2) (ZMod p))
      (Sym[k]^(r₁ + r₂ - 2 * i.1) (Fin 2 → k)) :=
    fun i ↦ (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k)
  have hW_irred : ∀ i, (W i).IsIrreducible := fun i ↦
    isIrreducible_symDetRep_resGL p k (by omega) (i.1 : ℤ)
  have hW_pair : Pairwise fun i j ↦ IsEmpty ((W i).Equiv (W j)) := by
    intro i j hij
    refine ⟨fun e ↦ hij ?_⟩
    have hfin := e.toLinearEquiv.finrank_eq
    rw [finrank_symPowerFinTwo, finrank_symPowerFinTwo] at hfin
    exact Fin.ext (by omega)
  have hdim' : Module.finrank k V =
      ∑ i : Fin (min r₁ r₂ + 1), Module.finrank k (Sym[k]^(r₁ + r₂ - 2 * i.1) (Fin 2 → k)) := by
    simp_rw [finrank_symPowerFinTwo]
    exact hdim.trans (sum_clebsch_gordan_dims r₁ r₂).symm
  exact (semisimplification_equiv_directSum_iff_finrank_eq ρ W hW_irred hW_pair hchar).mpr hdim'

/-- **Theorem `\label{T1}` (Gupta, Section 3), tensor-product form.**
For $r_1 + r_2 < p$ (with $p$ prime and $\mathrm{char}(k) = p$),
$(V_{r_1} \otimes V_{r_2})^{\mathrm{ss}} \cong
\bigoplus_{i=0}^{\min(r_1, r_2)} V_{r_1 + r_2 - 2i}(i)$ as $G_p$-representations. -/
theorem semisimplification_tprod_symDetRep_equiv (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] {r₁ r₂ : ℕ} (hr : r₁ + r₂ < p) :
    let V := Sym[k]^r₁ (Fin 2 → k) ⊗[k] Sym[k]^r₂ (Fin 2 → k)
    let ρ : Representation k (GL (Fin 2) (ZMod p)) V :=
      Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
        ((symDetRep k r₂ 0).comp (resGLHom p k))
    let _ : ∀ i, AddCommMonoid (SemisimplificationFactor (V := V) ρ i) := fun _ ↦ inferInstance
    let _ : ∀ i, Module k (SemisimplificationFactor (V := V) ρ i) := fun _ ↦ inferInstance
    Nonempty
      ((semisimplification (V := V) ρ).Equiv
        (Representation.directSum fun i : Fin (min r₁ r₂ + 1) ↦
          (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k))) := by
  intro V ρ _ _
  refine semisimplification_res_equiv_of_char_finrank p k ρ hr (char_res_quad_eq p k r₁ r₂) ?_
  rw [Module.finrank_tensorProduct, finrank_symPowerFinTwo, finrank_symPowerFinTwo]

/-- **Theorem `\label{T1}` (Gupta, Section 3), restricted $G_q$-representation form.**
For a quadratic extension $\mathbb{F}_q / \mathbb{F}_p$ and $r_1 + r_2 < p$,
$\left(V_{(r_1, r_2)}|_{G_p}\right)^{\mathrm{ss}} \cong
\bigoplus_{i=0}^{\min(r_1, r_2)} V_{r_1 + r_2 - 2i}(i)$ as $G_p$-representations. -/
theorem semisimplification_resPiSymDetRepFinTwo_equiv (Fq k : Type) (p : ℕ) [Fact p.Prime]
    [Field Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    [Field k] [IsAlgClosed k] [CharP k p] [Algebra (ZMod p) k] [Algebra Fq k]
    [IsScalarTower (ZMod p) Fq k] {r₁ r₂ : ℕ} (hr : r₁ + r₂ < p) :
    let V := ⨂[k] i : Fin 2, Sym[k]^(![r₁, r₂] i) (Fin 2 → k)
    let ρ : Representation k (GL (Fin 2) (ZMod p)) V :=
      (piSymDetRep Fq k p ![r₁, r₂] 0).comp (resGLHom p Fq)
    let _ : ∀ i, AddCommMonoid (SemisimplificationFactor (V := V) ρ i) := fun _ ↦ inferInstance
    let _ : ∀ i, Module k (SemisimplificationFactor (V := V) ρ i) := fun _ ↦ inferInstance
    Nonempty
      ((semisimplification (V := V) ρ).Equiv
        (Representation.directSum fun i : Fin (min r₁ r₂ + 1) ↦
          (symDetRep k (r₁ + r₂ - 2 * i.1) (i.1 : ℤ)).comp (resGLHom p k))) := by
  intro V ρ _ _
  have _ : FiniteDimensional k V :=
    Module.Finite.equiv (PiTensorProduct.finTwoEquiv k _).symm
  let e₀ := resPiSymDetRepFinTwoEquiv Fq k p r₁ r₂ 0
  have hzero :
      Representation.charTwist ((detPowChar k 0).comp (resGLHom p k))
        (Representation.tprod ((TauCeti.symPowerRep k 2 r₁).comp (resGLHom p k))
          ((TauCeti.symPowerRep k 2 r₂).comp (resGLHom p k))) =
      Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
        ((symDetRep k r₂ 0).comp (resGLHom p k)) := by
    rw [detPowChar_zero, MonoidHom.one_comp, Representation.charTwist_one,
      symDetRep_zero, symDetRep_zero]
  let V' := Sym[k]^r₁ (Fin 2 → k) ⊗[k] Sym[k]^r₂ (Fin 2 → k)
  have e : Representation.Equiv ((piSymDetRep Fq k p ![r₁, r₂] 0).comp (resGLHom p Fq))
      (Representation.tprod ((symDetRep k r₁ 0).comp (resGLHom p k))
        ((symDetRep k r₂ 0).comp (resGLHom p k))) :=
    hzero ▸ e₀
  refine semisimplification_res_equiv_of_char_finrank p k ρ hr
    ((Representation.char_iso (V := V) (W := V') e).trans (char_res_quad_eq p k r₁ r₂)) ?_
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_tensorProduct,
    finrank_symPowerFinTwo, finrank_symPowerFinTwo]

end TheoremT1

end Papers.arxiv_2405_20007

end
