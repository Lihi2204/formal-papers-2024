module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, Armando Reyes, "Smooth
   geometry of skew PBW extensions over commutative polynomial rings I", arXiv:2409.18947,
   https://arxiv.org/abs/2409.18947v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.OreExtension.SkewPBWDimension
public import PaperLib.RingTheory.Noncommutative.NodalPlane
public import PaperLib.RingTheory.Noncommutative.TwistedExteriorSmoothness
public import PaperLib.RingTheory.WeylAlgebra.UniversalPBW
public import Papers.arxiv_2409_18947.Defs
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis
public import TauCeti.Algebra.OreExtension.Triangular
public import TauCeti.QuantumGroups.QuantumPlane.Basic

/-!
# Differential Smoothness Examples (Section 2.2)

Formalizes Section 2.2 Example 2.11 (`L486-530`) and Remark 2.12 (`L532-534`) of Andrés Rubiano
and Armando Reyes, *Smooth geometry of skew PBW extensions over commutative polynomial rings I*
(`arXiv:2409.18947v1`): smoothness of `MvPolynomial (Fin n) k` over characteristic-zero fields,
Brzeziński (2015) Lemma 3.1 (`brzezinski_automorphisms_iff`) and Prop. 3.3
(`isDifferentiallySmooth_brzezinski_oreExtension`) with concrete algebra isomorphisms for
`MvPolynomial (Fin 2) k`, `WeylAlgebra k (Fin 1)`, `UniversalEnvelopingAlgebra k (N2Lie k)`, and
`TauCeti.QuantumPlane (q : k)`, together with
`not_isDifferentiallySmooth_complex_nodalPlaneQuotient`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_18947

open DifferentialCalculus Polynomial SkewPBW TauCeti

section Example211

/-- Example 2.11(i): over any characteristic-zero field `k`, `MvPolynomial (Fin n) k` is
differentially smooth. -/
theorem isDifferentiallySmooth_mvPolynomial (k : Type*) [Field k] [CharZero k] (n : ℕ) :
    IsDifferentiallySmooth k (MvPolynomial (Fin n) k) :=
  DifferentialCalculus.isDifferentiallySmooth_mvPolynomial k n

/-- Brzeziński (2015, Lemma 3.1) cases `(a)–(c)` characterizing when `ν_t` and `ν_x` extend to
algebra automorphisms of `k[t][x; σ_{q,r}, δ_p]`. -/
def IsBrzezinskiSmoothCase {k : Type*} [Field k] (q : kˣ) (r : k) (p : Polynomial k) : Prop :=
  (q = 1 ∧ r = 0) ∨ (q = 1 ∧ r ≠ 0 ∧ ∃ c : k, p = Polynomial.C c) ∨
  (q ≠ 1 ∧ ∃ c : k, p = Polynomial.C c * (Polynomial.X + Polynomial.C (r / ((q : k) - 1))))

theorem isBrzezinskiSmoothCase_def {k : Type*} [Field k] (q : kˣ) (r : k) (p : Polynomial k) :
    IsBrzezinskiSmoothCase q r p = ((q = 1 ∧ r = 0) ∨
      (q = 1 ∧ r ≠ 0 ∧ ∃ c : k, p = Polynomial.C c) ∨ (q ≠ 1 ∧
      ∃ c : k, p = Polynomial.C c * (Polynomial.X + Polynomial.C (r / ((q : k) - 1))))) := by rfl

theorem isBrzezinskiSmoothCase_iff {k : Type*} [Field k] (q : kˣ) (r : k) (p : Polynomial k) :
    IsBrzezinskiSmoothCase q r p ↔ (q = 1 ∧ r = 0) ∨
      (q = 1 ∧ r ≠ 0 ∧ ∃ c : k, p = Polynomial.C c) ∨ (q ≠ 1 ∧
      ∃ c : k, p = Polynomial.C c * (Polynomial.X + Polynomial.C (r / ((q : k) - 1)))) := Iff.rfl

section
variable {k : Type*} [Field k]

private lemma polyAffineEquiv_apply (q : kˣ) (r : k) (f : Polynomial k) :
    polyAffineEquiv q r f = polyAffineEndo (q : k) r f := by
  change (polyAffineEquiv q r).toAlgHom f = _; rw [polyAffineEquiv_toAlgHom]

private lemma brzezinski_poly_rel {q : kˣ} {r : k} {p : Polynomial k}
    (hcase : IsBrzezinskiSmoothCase q r p) :
    Polynomial.C ((q : k) - 1) * p =
        (Polynomial.C ((q : k) - 1) * Polynomial.X + Polynomial.C r) * Polynomial.derivative p ∧
      polyAffineEndo (q : k) r p = (q : k) • p ∧
      polyAffineEndo (q : k) r (Polynomial.derivative p) = Polynomial.derivative p := by
  have hC : ∀ a b c : k, polyAffineEndo a b (Polynomial.C c) = Polynomial.C c := fun a b c ↦ by
    rw [polyAffineEndo_def, Polynomial.aeval_C, Polynomial.algebraMap_eq (R := k)]
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, _, c, rfl⟩ | ⟨hq, c, rfl⟩
  · simp [polyAffineEndo_one_zero]
  · simp [hC]
  · have hq0 : (q : k) - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hq (Units.ext h))
    refine ⟨?_, ?_, by simp [hC]⟩
    · rw [show Polynomial.derivative
          (Polynomial.C c * (Polynomial.X + Polynomial.C (r / ((q : k) - 1)))) = Polynomial.C c
        from by simp]
      calc Polynomial.C ((q : k) - 1) *
            (Polynomial.C c * (Polynomial.X + Polynomial.C (r / ((q : k) - 1))))
          = Polynomial.C c * (Polynomial.C ((q : k) - 1) * Polynomial.X +
              Polynomial.C (((q : k) - 1) * (r / ((q : k) - 1)))) := by simp only [map_mul]; ring
        _ = (Polynomial.C ((q : k) - 1) * Polynomial.X + Polynomial.C r) * Polynomial.C c := by
            rw [mul_div_cancel₀ r hq0, mul_comm]
    · simp only [map_mul, map_add, hC, polyAffineEndo_X, Algebra.smul_def, Polynomial.algebraMap_eq]
      have hr : r + r / ((q : k) - 1) = (q : k) * (r / ((q : k) - 1)) := by
        field_simp [hq0]; ring
      rw [add_assoc, ← map_add, hr, map_mul]; ring

private lemma brzezinski_nu_t_rel_aux {q : kˣ} {r : k} {p : Polynomial k} (u : k)
    (b : Polynomial k) (hcb : ∀ f : Polynomial k,
      u • polyDividedDiff (q : k) r p f + b * f =
        polyAffineEndo (q : k) r f * b + polyDividedDiff (q : k) r p f) :
    ∀ f : Polynomial k,
      (u • (TauCeti.OreExtension.X :
          TauCeti.OreExtension (polyAffineEndo (q : k) r) (polyDividedDiff (q : k) r p)) +
        TauCeti.OreExtension.C b) * TauCeti.OreExtension.C f =
        TauCeti.OreExtension.C (polyAffineEndo (q : k) r f) *
          (u • TauCeti.OreExtension.X + TauCeti.OreExtension.C b) +
          TauCeti.OreExtension.C (polyDividedDiff (q : k) r p f) := fun f ↦ by
  have hC_smul : ∀ (c : k) (g : Polynomial k),
      c • (TauCeti.OreExtension.C (σ := polyAffineEndo (q : k) r)
        (δ := polyDividedDiff (q : k) r p) g) = TauCeti.OreExtension.C (c • g) := fun c g ↦ by
    rw [← TauCeti.OreExtension.CAlgHom_eq_C, map_smul, TauCeti.OreExtension.CAlgHom_eq_C]
  rw [add_mul, smul_mul_assoc, TauCeti.OreExtension.X_mul_C, smul_add, hC_smul,
    ← TauCeti.OreExtension.C_mul, mul_add, mul_smul_comm, ← TauCeti.OreExtension.C_mul,
    add_assoc, ← map_add, hcb f, map_add, ← add_assoc]

private lemma brzezinski_nu_t_comm_rel {q : kˣ} {r : k} {p : Polynomial k}
    (hp_rel : Polynomial.C ((q : k) - 1) * p =
      (Polynomial.C ((q : k) - 1) * Polynomial.X + Polynomial.C r) * Polynomial.derivative p) :
    (∀ f : Polynomial k,
      ((q : k) • (TauCeti.OreExtension.X :
          TauCeti.OreExtension (polyAffineEndo (q : k) r) (polyDividedDiff (q : k) r p)) +
        TauCeti.OreExtension.C (Polynomial.derivative p)) * TauCeti.OreExtension.C f =
        TauCeti.OreExtension.C (polyAffineEndo (q : k) r f) *
          ((q : k) • TauCeti.OreExtension.X + TauCeti.OreExtension.C (Polynomial.derivative p)) +
          TauCeti.OreExtension.C (polyDividedDiff (q : k) r p f)) ∧
    (∀ f : Polynomial k,
      (((q⁻¹ : kˣ) : k) •
        ((TauCeti.OreExtension.X :
            TauCeti.OreExtension (polyAffineEndo (q : k) r) (polyDividedDiff (q : k) r p)) -
          TauCeti.OreExtension.C (Polynomial.derivative p))) * TauCeti.OreExtension.C f =
        TauCeti.OreExtension.C (polyAffineEndo (q : k) r f) *
          (((q⁻¹ : kˣ) : k) •
            (TauCeti.OreExtension.X - TauCeti.OreExtension.C (Polynomial.derivative p))) +
          TauCeti.OreExtension.C (polyDividedDiff (q : k) r p f)) := by
  have hdiff : ∀ f : Polynomial k,
      (q : k) • polyDividedDiff (q : k) r p f - polyDividedDiff (q : k) r p f =
        (polyAffineEndo (q : k) r f - f) * Polynomial.derivative p := fun f ↦ by
    have h0 : Polynomial.C ((q : k) - 1) * polyDividedDiff (q : k) r p f =
        (q : k) • polyDividedDiff (q : k) r p f - polyDividedDiff (q : k) r p f := by
      rw [map_sub, map_one, sub_mul, one_mul, ← Polynomial.smul_eq_C_mul]
    have hlin : Polynomial.C ((q : k) - 1) * Polynomial.X + Polynomial.C r =
        Polynomial.C (q : k) * Polynomial.X + Polynomial.C r - Polynomial.X := by
      simp only [map_sub, map_one]; ring
    rw [← h0, polyDividedDiff_apply, mul_left_comm, hp_rel, ← mul_assoc, hlin,
      mul_comm (polyDividedDiffCoeff (q : k) r f), polyDividedDiffCoeff_mul_sub]
  refine ⟨brzezinski_nu_t_rel_aux (q : k) (Polynomial.derivative p) fun f ↦ ?_, fun f ↦ ?_⟩
  · have h1 := hdiff f; simp only [sub_mul] at h1; linear_combination h1
  · have hstep := brzezinski_nu_t_rel_aux ((q⁻¹ : kˣ) : k)
      (-(((q⁻¹ : kˣ) : k) • Polynomial.derivative p)) (fun g ↦ by
        have hsc := congrArg (((q⁻¹ : kˣ) : k) • ·) (hdiff g)
        rw [smul_sub, smul_smul, show ((q⁻¹ : kˣ) : k) * (q : k) = 1 by simp, one_smul] at hsc
        simp only [sub_mul, smul_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
          mul_comm g] at hsc ⊢
        linear_combination -hsc) f
    have hC_smul : ∀ (c : k) (g : Polynomial k),
        c • (TauCeti.OreExtension.C (σ := polyAffineEndo (q : k) r)
          (δ := polyDividedDiff (q : k) r p) g) = TauCeti.OreExtension.C (c • g) := fun c g ↦ by
      rw [← TauCeti.OreExtension.CAlgHom_eq_C, map_smul, TauCeti.OreExtension.CAlgHom_eq_C]
    rwa [show ((q⁻¹ : kˣ) : k) • (TauCeti.OreExtension.X :
          TauCeti.OreExtension (polyAffineEndo (q : k) r) (polyDividedDiff (q : k) r p)) +
        TauCeti.OreExtension.C (-(((q⁻¹ : kˣ) : k) • Polynomial.derivative p)) =
        ((q⁻¹ : kˣ) : k) •
          (TauCeti.OreExtension.X - TauCeti.OreExtension.C (Polynomial.derivative p)) by
      rw [smul_sub, hC_smul, map_neg, sub_eq_add_neg]] at hstep

private lemma brzezinski_lin_ne_zero {q : kˣ} {r : k} (hqr : ¬ (q = 1 ∧ r = 0)) :
    Polynomial.C (q : k) * Polynomial.X + Polynomial.C r - Polynomial.X ≠ 0 := by
  intro h0; by_cases hq1 : q = 1
  · have hc0 := congrArg (fun g : Polynomial k ↦ g.coeff 0) h0
    simp only [hq1, Units.val_one, map_one, one_mul, coeff_sub, coeff_add, coeff_X_zero, zero_add,
      coeff_C_zero, sub_zero] at hc0
    exact hqr ⟨hq1, hc0⟩
  · have hc1 := congrArg (fun g : Polynomial k ↦ g.coeff 1) h0
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, add_zero]
      at hc1
    exact hq1 (Units.ext (sub_eq_zero.mp hc1))

private lemma brzezinski_delta_sigma {q : kˣ} {r : k} {p : Polynomial k}
    (hp_σ : polyAffineEndo (q : k) r p = (q : k) • p) (f : Polynomial k) :
    polyDividedDiff (q : k) r p (polyAffineEndo (q : k) r f) =
      polyAffineEndo (q : k) r (polyDividedDiff (q : k) r p f) := by
  by_cases hqr : q = 1 ∧ r = 0
  · rcases hqr with ⟨rfl, rfl⟩; simp [polyAffineEndo_one_zero]
  · let lin : Polynomial k := Polynomial.C (q : k) * Polynomial.X + Polynomial.C r - Polynomial.X
    have hC : ∀ c : k, polyAffineEndo (q : k) r (Polynomial.C c) = Polynomial.C c := fun c ↦ by
      rw [polyAffineEndo_def, Polynomial.aeval_C, Polynomial.algebraMap_eq (R := k)]
    have hσ_lin : polyAffineEndo (q : k) r lin = (q : k) • lin := by
      simp only [lin, map_sub, map_add, map_mul, polyAffineEndo_X, hC, Polynomial.smul_eq_C_mul]
      ring
    have hmul_eq : lin * polyDividedDiffCoeff (q : k) r (polyAffineEndo (q : k) r f) =
        lin * ((q : k) • polyAffineEndo (q : k) r (polyDividedDiffCoeff (q : k) r f)) :=
      calc lin * polyDividedDiffCoeff (q : k) r (polyAffineEndo (q : k) r f)
          = polyAffineEndo (q : k) r (polyAffineEndo (q : k) r f - f) := by
              rw [polyDividedDiffCoeff_mul_sub, map_sub]
        _ = polyAffineEndo (q : k) r (lin * polyDividedDiffCoeff (q : k) r f) := by
              rw [← polyDividedDiffCoeff_mul_sub]
        _ = lin * ((q : k) • polyAffineEndo (q : k) r (polyDividedDiffCoeff (q : k) r f)) := by
              rw [map_mul, hσ_lin, smul_mul_assoc, mul_smul_comm]
    rw [polyDividedDiff_apply, polyDividedDiff_apply, map_mul,
      mul_left_cancel₀ (brzezinski_lin_ne_zero hqr) hmul_eq, smul_mul_assoc, ← mul_smul_comm, hp_σ]

/-- Brzeziński automorphism `ν_t` (`t ↦ t`, `x ↦ q x + p'`). -/
noncomputable def brzezinskiNuT (q : kˣ) (r : k) (p : Polynomial k)
    (hcase : IsBrzezinskiSmoothCase q r p) :
    TauCeti.OreExtension (polyAffineEndo (q : k) r) (polyDividedDiff (q : k) r p) ≃ₐ[k]
      TauCeti.OreExtension (polyAffineEndo (q : k) r) (polyDividedDiff (q : k) r p) :=
  let hrel := brzezinski_nu_t_comm_rel (brzezinski_poly_rel hcase).1
  AlgEquiv.ofAlgHom
    (TauCeti.OreExtension.liftAlgHom TauCeti.OreExtension.CAlgHom
      ((q : k) • TauCeti.OreExtension.X + TauCeti.OreExtension.C (Polynomial.derivative p))
      (fun f ↦ by simpa using hrel.1 f))
    (TauCeti.OreExtension.liftAlgHom TauCeti.OreExtension.CAlgHom
      (((q⁻¹ : kˣ) : k) •
        (TauCeti.OreExtension.X - TauCeti.OreExtension.C (Polynomial.derivative p)))
      (fun f ↦ by simpa using hrel.2 f))
    (TauCeti.OreExtension.algHom_ext (fun _ ↦ by simp) (by simp [smul_sub, smul_add, smul_smul]))
    (TauCeti.OreExtension.algHom_ext (fun _ ↦ by simp) (by simp [smul_sub, smul_smul]))

@[simp] theorem brzezinskiNuT_C (q : kˣ) (r : k) (p : Polynomial k)
    (hcase : IsBrzezinskiSmoothCase q r p) (f : Polynomial k) :
    brzezinskiNuT q r p hcase (TauCeti.OreExtension.C f) = TauCeti.OreExtension.C f := by
  simp [brzezinskiNuT]
@[simp] theorem brzezinskiNuT_X (q : kˣ) (r : k) (p : Polynomial k)
    (hcase : IsBrzezinskiSmoothCase q r p) :
    brzezinskiNuT q r p hcase TauCeti.OreExtension.X =
      (q : k) • TauCeti.OreExtension.X + TauCeti.OreExtension.C (Polynomial.derivative p) := by
  simp [brzezinskiNuT]

/-- Brzeziński automorphism `ν_x` (`t ↦ q⁻¹(t - r)`, `x ↦ x`). -/
noncomputable def brzezinskiNuX (q : kˣ) (r : k) (p : Polynomial k)
    (hcase : IsBrzezinskiSmoothCase q r p) :
    TauCeti.OreExtension (polyAffineEndo (q : k) r) (polyDividedDiff (q : k) r p) ≃ₐ[k]
      TauCeti.OreExtension (polyAffineEndo (q : k) r) (polyDividedDiff (q : k) r p) :=
  TauCeti.OreExtension.mapAlgEquiv (polyAffineEquiv q r).symm
    (fun f ↦ by
      rw [← polyAffineEquiv_apply, (polyAffineEquiv q r).symm_apply_apply,
        ← polyAffineEquiv_apply, (polyAffineEquiv q r).apply_symm_apply])
    (fun f ↦ by
      apply (polyAffineEquiv q r).injective
      rw [AlgEquiv.apply_symm_apply, polyAffineEquiv_apply,
        ← brzezinski_delta_sigma (brzezinski_poly_rel hcase).2.1, ← polyAffineEquiv_apply,
        AlgEquiv.apply_symm_apply])

@[simp] theorem brzezinskiNuX_C (q : kˣ) (r : k) (p : Polynomial k)
    (hcase : IsBrzezinskiSmoothCase q r p) (f : Polynomial k) :
    brzezinskiNuX q r p hcase (TauCeti.OreExtension.C f) =
      TauCeti.OreExtension.C ((polyAffineEquiv q r).symm f) := by
  simp [brzezinskiNuX]
@[simp] theorem brzezinskiNuX_X (q : kˣ) (r : k) (p : Polynomial k)
    (hcase : IsBrzezinskiSmoothCase q r p) :
    brzezinskiNuX q r p hcase TauCeti.OreExtension.X = TauCeti.OreExtension.X := by
  simp [brzezinskiNuX]

/-- Brzeziński (2015, Lemma 3.1): `ν_t` and `ν_x` extend simultaneously to algebra automorphisms
of `k[t][x; σ_{q,r}, δ_p]` if and only if `(q, r, p)` satisfies one of the three cases `(a)–(c)`.
-/
theorem brzezinski_automorphisms_iff [CharZero k] (q : kˣ) (r : k) (p : Polynomial k) :
    (∃ νt νx : TauCeti.OreExtension (polyAffineEndo (q : k) r) (polyDividedDiff (q : k) r p) ≃ₐ[k]
        TauCeti.OreExtension (polyAffineEndo (q : k) r) (polyDividedDiff (q : k) r p),
      (∀ f : Polynomial k, νt (TauCeti.OreExtension.C f) = TauCeti.OreExtension.C f) ∧
      νt TauCeti.OreExtension.X =
        (q : k) • TauCeti.OreExtension.X + TauCeti.OreExtension.C (Polynomial.derivative p) ∧
      (∀ f : Polynomial k,
        νx (TauCeti.OreExtension.C f) = TauCeti.OreExtension.C ((polyAffineEquiv q r).symm f)) ∧
      νx TauCeti.OreExtension.X = TauCeti.OreExtension.X) ↔
    IsBrzezinskiSmoothCase q r p := by
  refine ⟨?_, fun hcase ↦ ⟨brzezinskiNuT q r p hcase, brzezinskiNuX q r p hcase,
    brzezinskiNuT_C q r p hcase, brzezinskiNuT_X q r p hcase,
    brzezinskiNuX_C q r p hcase, brzezinskiNuX_X q r p hcase⟩⟩
  rintro ⟨νt, _, hνt_C, hνt_X, _, _⟩
  have hrel := congrArg νt (TauCeti.OreExtension.X_mul_C
    (σ := polyAffineEndo (q : k) r) (δ := polyDividedDiff (q : k) r p) Polynomial.X)
  rw [map_add νt] at hrel
  simp only [map_mul, hνt_X, hνt_C, polyAffineEndo_X, polyDividedDiff_X] at hrel
  have hc := congrArg (fun a : TauCeti.OreExtension (polyAffineEndo (q : k) r)
    (polyDividedDiff (q : k) r p) ↦ TauCeti.OreExtension.coeff a 0) hrel
  have hCX0 : ∀ g : Polynomial k,
      TauCeti.OreExtension.coeff
        (TauCeti.OreExtension.C (σ := polyAffineEndo (q : k) r)
          (δ := polyDividedDiff (q : k) r p) g * TauCeti.OreExtension.X) 0 = 0 := fun g ↦ by
    rw [← pow_one (TauCeti.OreExtension.X :
        TauCeti.OreExtension (polyAffineEndo (q : k) r) (polyDividedDiff (q : k) r p)),
      TauCeti.OreExtension.C_mul_X_pow_eq_monomial, TauCeti.OreExtension.coeff_monomial]
    simp
  have hlhs : TauCeti.OreExtension.coeff
      (((q : k) • (TauCeti.OreExtension.X :
          TauCeti.OreExtension (polyAffineEndo (q : k) r) (polyDividedDiff (q : k) r p)) +
        TauCeti.OreExtension.C (Polynomial.derivative p)) *
        TauCeti.OreExtension.C Polynomial.X) 0 =
      (q : k) • p + Polynomial.derivative p * Polynomial.X := by
    rw [add_mul, smul_mul_assoc, TauCeti.OreExtension.X_mul_C, polyAffineEndo_X, polyDividedDiff_X,
      ← TauCeti.OreExtension.C_mul]
    simp only [smul_add, TauCeti.OreExtension.coeff_add, TauCeti.OreExtension.coeff_smul, hCX0,
      TauCeti.OreExtension.coeff_C, smul_zero, zero_add, ite_true]
  have hrhs : TauCeti.OreExtension.coeff
      (TauCeti.OreExtension.C (Polynomial.C (q : k) * Polynomial.X + Polynomial.C r) *
        ((q : k) • (TauCeti.OreExtension.X :
          TauCeti.OreExtension (polyAffineEndo (q : k) r) (polyDividedDiff (q : k) r p)) +
        TauCeti.OreExtension.C (Polynomial.derivative p)) +
        TauCeti.OreExtension.C p) 0 =
      (Polynomial.C (q : k) * Polynomial.X + Polynomial.C r) * Polynomial.derivative p + p := by
    rw [mul_add, mul_smul_comm, ← TauCeti.OreExtension.C_mul]
    simp only [TauCeti.OreExtension.coeff_add, TauCeti.OreExtension.coeff_smul, hCX0,
      TauCeti.OreExtension.coeff_C, smul_zero, zero_add, ite_true]
  rw [hlhs, hrhs] at hc
  have hpoly : Polynomial.C ((q : k) - 1) * p =
      (Polynomial.C ((q : k) - 1) * Polynomial.X + Polynomial.C r) * Polynomial.derivative p := by
    rw [Polynomial.smul_eq_C_mul] at hc
    have hp : Polynomial.C ((q : k) - 1) * p = Polynomial.C (q : k) * p - p := by
      rw [map_sub, map_one, sub_mul, one_mul]
    have hX : Polynomial.C ((q : k) - 1) * Polynomial.X =
        Polynomial.C (q : k) * Polynomial.X - Polynomial.X := by
      rw [map_sub, map_one, sub_mul, one_mul]
    rw [hp, hX]
    linear_combination hc
  by_cases hq : q = 1
  · subst hq; by_cases hr : r = 0
    · exact Or.inl ⟨rfl, hr⟩
    · refine Or.inr (Or.inl ⟨rfl, hr, ?_⟩)
      simp only [Units.val_one, sub_self, map_zero, zero_mul, zero_add] at hpoly
      have hd0 : Polynomial.derivative p = 0 := by
        by_contra hnz
        have hcr := congrArg (fun f : Polynomial k ↦ f.coeff 0)
          ((mul_eq_zero.mp hpoly.symm).resolve_right hnz)
        exact hr (by simpa using hcr)
      exact ⟨p.coeff 0, Polynomial.eq_C_of_derivative_eq_zero hd0⟩
  · refine Or.inr (Or.inr ⟨hq, ?_⟩)
    have hq0 : (q : k) - 1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hq (Units.ext h))
    have hp_eq : p = (Polynomial.X + Polynomial.C (r / ((q : k) - 1))) *
        Polynomial.derivative p := by
      apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hq0)
      rw [hpoly, ← mul_assoc, mul_add, ← map_mul, mul_div_cancel₀ r hq0]
    by_cases hp0 : p = 0
    · exact ⟨0, by simp [hp0]⟩
    · have hlc := congrArg Polynomial.leadingCoeff hp_eq
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_add_C, one_mul,
        Polynomial.leadingCoeff_derivative] at hlc
      have hnat : (p.natDegree : k) = 1 :=
        mul_left_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp0)
          (hlc.symm.trans (mul_one _).symm)
      have hdeg1 : p.natDegree = 1 := Nat.cast_injective (hnat.trans Nat.cast_one.symm)
      have hder_deg : (Polynomial.derivative p).natDegree = 0 := by
        have := Polynomial.natDegree_derivative_le p
        omega
      refine ⟨(Polynomial.derivative p).coeff 0, ?_⟩
      rw [Polynomial.eq_C_of_natDegree_eq_zero hder_deg] at hp_eq
      simpa only [mul_comm] using hp_eq

/-- In all three Brzeziński smooth cases `(a)–(c)`, the automorphisms `ν_t` and `ν_x` commute. -/
theorem brzezinski_nu_comm (q : kˣ) (r : k) (p : Polynomial k)
    (hcase : IsBrzezinskiSmoothCase q r p)
    (a : TauCeti.OreExtension (polyAffineEndo (q : k) r) (polyDividedDiff (q : k) r p)) :
    brzezinskiNuX q r p hcase (brzezinskiNuT q r p hcase a) =
      brzezinskiNuT q r p hcase (brzezinskiNuX q r p hcase a) := by
  have hdp : (polyAffineEquiv q r).symm (Polynomial.derivative p) = Polynomial.derivative p :=
    (polyAffineEquiv q r).symm_apply_eq.mpr <| by
      rw [polyAffineEquiv_apply]; exact (brzezinski_poly_rel hcase).2.2.symm
  exact AlgHom.congr_fun
    (TauCeti.OreExtension.algHom_ext (fun f ↦ by simp) (by simp [hdp]) :
      (brzezinskiNuX q r p hcase).toAlgHom.comp (brzezinskiNuT q r p hcase).toAlgHom =
        (brzezinskiNuT q r p hcase).toAlgHom.comp (brzezinskiNuX q r p hcase).toAlgHom) a
private lemma polyDividedDiff_derivative {q : kˣ} {r : k} {p : Polynomial k}
    (hp_rel : Polynomial.C ((q : k) - 1) * p =
      (Polynomial.C ((q : k) - 1) * Polynomial.X + Polynomial.C r) * Polynomial.derivative p)
    (f : Polynomial k) :
    Polynomial.derivative (polyDividedDiff (q : k) r p f) =
      (q : k) • polyDividedDiff (q : k) r p (Polynomial.derivative f) +
        Polynomial.derivative p * Polynomial.derivative f := by
  by_cases hqr : q = 1 ∧ r = 0
  · rcases hqr with ⟨rfl, rfl⟩; simp [Polynomial.derivative_mul]; ring
  · let lin : Polynomial k := Polynomial.C (q : k) * Polynomial.X + Polynomial.C r - Polynomial.X
    have hmul_f : lin * polyDividedDiff (q : k) r p f = (polyAffineEndo (q : k) r f - f) * p := by
      rw [polyDividedDiff_apply, ← mul_assoc, polyDividedDiffCoeff_mul_sub]
    have hmul_df : lin * polyDividedDiff (q : k) r p (Polynomial.derivative f) =
        (polyAffineEndo (q : k) r (Polynomial.derivative f) - Polynomial.derivative f) * p := by
      rw [polyDividedDiff_apply, ← mul_assoc, polyDividedDiffCoeff_mul_sub]
    have hlin_p : lin * Polynomial.derivative p = Polynomial.C ((q : k) - 1) * p := by
      rw [hp_rel]; simp only [lin, map_sub, map_one]; ring
    have hC_diff : Polynomial.C ((q : k) - 1) * polyDividedDiff (q : k) r p f =
        (polyAffineEndo (q : k) r f - f) * Polynomial.derivative p := by
      apply mul_left_cancel₀ (brzezinski_lin_ne_zero hqr)
      calc lin * (Polynomial.C ((q : k) - 1) * polyDividedDiff (q : k) r p f)
          = Polynomial.C ((q : k) - 1) * ((polyAffineEndo (q : k) r f - f) * p) := by
              rw [mul_left_comm, hmul_f]
        _ = (polyAffineEndo (q : k) r f - f) * (Polynomial.C ((q : k) - 1) * p) := by ring
        _ = lin * ((polyAffineEndo (q : k) r f - f) * Polynomial.derivative p) := by
              rw [← hlin_p]; ring
    have hσ_d : ∀ g : Polynomial k, Polynomial.derivative (polyAffineEndo (q : k) r g) =
        (q : k) • polyAffineEndo (q : k) r (Polynomial.derivative g) := fun g ↦ by
      rw [polyAffineEndo_apply, Polynomial.derivative_comp, polyAffineEndo_apply]
      simp [Polynomial.smul_eq_C_mul]
    have hd := congrArg Polynomial.derivative hmul_f
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul, show Polynomial.derivative lin =
      Polynomial.C ((q : k) - 1) by simp [lin], hC_diff, Polynomial.derivative_sub, hσ_d] at hd
    apply mul_left_cancel₀ (brzezinski_lin_ne_zero hqr)
    have hcancel : lin * Polynomial.derivative (polyDividedDiff (q : k) r p f) =
        ((q : k) • polyAffineEndo (q : k) r (Polynomial.derivative f) -
          Polynomial.derivative f) * p := by linear_combination hd
    rw [hcancel, mul_add, mul_smul_comm, hmul_df, ← mul_assoc lin, hlin_p, map_sub, map_one]
    simp_rw [Polynomial.smul_eq_C_mul]
    ring

private noncomputable def mkUpperTriOreDeriv {σ : Polynomial k →ₐ[k] Polynomial k}
    {δ : TauCeti.SigmaDerivation σ}
    (ν : TauCeti.OreExtension σ δ →ₐ[k] TauCeti.OreExtension σ δ)
    (d₀ : Polynomial k →ₐ[k] TauCeti.OreExtension σ δ)
    (d₁ : Polynomial k →ₗ[k] TauCeti.OreExtension σ δ)
    (x₀₀ x₀₁ : TauCeti.OreExtension σ δ) (h1 : d₁ 1 = 0)
    (hm : ∀ f g, d₁ (f * g) = d₀ f * d₁ g + d₁ f * TauCeti.OreExtension.C g)
    (hνC : ∀ f, d₀ f = ν (TauCeti.OreExtension.C f)) (hνX : x₀₀ = ν TauCeti.OreExtension.X)
    (h00 : ∀ f, x₀₀ * d₀ f = d₀ (σ f) * x₀₀ + d₀ (δ f))
    (h01 : ∀ f, x₀₀ * d₁ f + x₀₁ * TauCeti.OreExtension.C f =
      d₀ (σ f) * x₀₁ + d₁ (σ f) * TauCeti.OreExtension.X + d₁ (δ f)) :
    { d : TauCeti.SigmaDerivation ν //
      (∀ f, d (TauCeti.OreExtension.C f) = d₁ f) ∧ d TauCeti.OreExtension.X = x₀₁ } :=
  let A := TauCeti.OreExtension σ δ
  let base : Polynomial k →ₐ[k] Matrix (Fin 2) (Fin 2) A :=
    { toFun := fun f ↦ !![d₀ f, d₁ f; 0, TauCeti.OreExtension.C f]
      map_one' := by refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [h1]
      map_mul' := fun f g ↦ by
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hm, TauCeti.OreExtension.C_mul]
      map_zero' := by refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp
      map_add' := fun f g ↦ by
        refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp
      commutes' := fun c ↦ by
        have hdc : d₁ (Polynomial.C c) = 0 := by
          rw [← Polynomial.algebraMap_eq (R := k), Algebra.algebraMap_eq_smul_one, map_smul, h1,
            smul_zero]
        have hd0 : d₀ (Polynomial.C c) = algebraMap k A c := by
          rw [← Polynomial.algebraMap_eq (R := k), d₀.commutes]
        have hcC : TauCeti.OreExtension.C (σ := σ) (δ := δ) (Polynomial.C c) =
            algebraMap k A c := by
          rw [← Polynomial.algebraMap_eq (R := k), ← TauCeti.OreExtension.CAlgHom_eq_C,
            AlgHom.commutes]
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply, hd0, hdc, hcC] }
  let matX : Matrix (Fin 2) (Fin 2) A := !![x₀₀, x₀₁; 0, TauCeti.OreExtension.X]
  let Φ : A →ₐ[k] Matrix (Fin 2) (Fin 2) A :=
    TauCeti.OreExtension.liftAlgHom base matX fun f ↦ by
      refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j
      · simpa [base, matX, Matrix.mul_apply, Fin.sum_univ_two] using h00 f
      · simpa [base, matX, Matrix.mul_apply, Fin.sum_univ_two] using h01 f
      · simp [base, matX, Matrix.mul_apply, Fin.sum_univ_two]
      · simpa [base, matX, Matrix.mul_apply, Fin.sum_univ_two] using
          TauCeti.OreExtension.X_mul_C (σ := σ) (δ := δ) f
  have hdiag : ∀ a : A, Φ a 1 0 = 0 ∧ Φ a 0 0 = ν a ∧ Φ a 1 1 = a := fun a ↦ by
    induction a using TauCeti.OreExtension.induction_on_mul with
    | C f => dsimp only [Φ]; rw [TauCeti.OreExtension.liftAlgHom_C]; simp [base, hνC f]
    | X => dsimp only [Φ]; rw [TauCeti.OreExtension.liftAlgHom_X]; simp [matX, hνX]
    | add _ _ hp hq => simp [hp.1, hq.1, hp.2.1, hq.2.1, hp.2.2, hq.2.2]
    | mul _ _ hp hq =>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hp.1, hq.1, hp.2.1, hq.2.1, hp.2.2, hq.2.2]
  ⟨TauCeti.SigmaDerivation.ofMatrix Φ (fun a ↦ (hdiag a).2.1) (fun a ↦ (hdiag a).2.2),
    fun f ↦ by
      rw [TauCeti.SigmaDerivation.ofMatrix_apply]
      dsimp only [Φ]; rw [TauCeti.OreExtension.liftAlgHom_C]; rfl,
    by
      rw [TauCeti.SigmaDerivation.ofMatrix_apply]
      dsimp only [Φ]; rw [TauCeti.OreExtension.liftAlgHom_X]; rfl⟩

/-- Brzeziński (2015, Proposition 3.3): whenever `(q, r, p)` satisfies one of the three cases
`(a)–(c)`, the Ore extension `k[t][x; σ_{q,r}, δ_p]` over a characteristic-zero field `k` is
differentially smooth. -/
theorem isDifferentiallySmooth_brzezinski_oreExtension [CharZero k] (q : kˣ) (r : k)
    (p : Polynomial k) (hcase : IsBrzezinskiSmoothCase q r p) :
    IsDifferentiallySmooth k
      (TauCeti.OreExtension (polyAffineEndo (q : k) r) (polyDividedDiff (q : k) r p)) := by
  let A := TauCeti.OreExtension (polyAffineEndo (q : k) r) (polyDividedDiff (q : k) r p)
  let dT₁ : Polynomial k →ₗ[k] A :=
    { toFun := fun f ↦ TauCeti.OreExtension.C (Polynomial.derivative f)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  let dtP := mkUpperTriOreDeriv (brzezinskiNuT q r p hcase).toAlgHom
    TauCeti.OreExtension.CAlgHom dT₁ (brzezinskiNuT q r p hcase TauCeti.OreExtension.X) 0
    (by simp [dT₁])
    (fun f g ↦ by simp [dT₁, Polynomial.derivative_mul, ← TauCeti.OreExtension.C_mul, add_comm])
    (fun f ↦ by simp [TauCeti.OreExtension.CAlgHom_eq_C]) rfl
    (fun f ↦ by
      have hc := congrArg (brzezinskiNuT q r p hcase) (TauCeti.OreExtension.X_mul_C
        (σ := polyAffineEndo (q : k) r) (δ := polyDividedDiff (q : k) r p) f)
      simpa [TauCeti.OreExtension.CAlgHom_eq_C] using hc)
    (fun f ↦ by
      have hσ_d : Polynomial.derivative (polyAffineEndo (q : k) r f) =
          (q : k) • polyAffineEndo (q : k) r (Polynomial.derivative f) := by
        rw [polyAffineEndo_apply, Polynomial.derivative_comp, polyAffineEndo_apply]
        simp [Polynomial.smul_eq_C_mul]
      have hδ_d := polyDividedDiff_derivative (brzezinski_poly_rel hcase).1 f
      simp only [dT₁, LinearMap.coe_mk, AddHom.coe_mk, brzezinskiNuT_X, add_mul, smul_mul_assoc,
        TauCeti.OreExtension.X_mul_C, mul_zero, add_zero, zero_mul, zero_add,
        TauCeti.OreExtension.CAlgHom_eq_C, ← TauCeti.OreExtension.C_mul, hσ_d, hδ_d, map_add,
        map_smul, smul_add]; abel)
  let dxP := mkUpperTriOreDeriv (brzezinskiNuX q r p hcase).toAlgHom
    ((brzezinskiNuX q r p hcase).toAlgHom.comp TauCeti.OreExtension.CAlgHom) 0
    TauCeti.OreExtension.X 1 rfl (fun _ _ ↦ by simp)
    (fun _ ↦ by simp [TauCeti.OreExtension.CAlgHom_eq_C]) (brzezinskiNuX_X _ _ _ _).symm
    (fun f ↦ by
      have hc := congrArg (brzezinskiNuX q r p hcase) (TauCeti.OreExtension.X_mul_C
        (σ := polyAffineEndo (q : k) r) (δ := polyDividedDiff (q : k) r p) f)
      simpa [TauCeti.OreExtension.CAlgHom_eq_C] using hc)
    (fun f ↦ by
      rw [LinearMap.zero_apply, mul_zero, zero_add, one_mul, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, TauCeti.OreExtension.CAlgHom_eq_C, brzezinskiNuX_C,
        ← polyAffineEquiv_apply, (polyAffineEquiv q r).symm_apply_apply, mul_one,
        LinearMap.zero_apply, LinearMap.zero_apply, zero_mul, add_zero, add_zero])
  let dt := dtP.1; let dx := dxP.1
  have hdt_C : ∀ f, dt (TauCeti.OreExtension.C f) =
      TauCeti.OreExtension.C (Polynomial.derivative f) := dtP.2.1
  have hdt_X : dt TauCeti.OreExtension.X = 0 := dtP.2.2
  have hdx_C : ∀ f, dx (TauCeti.OreExtension.C f) = 0 := dxP.2.1
  have hdx_X : dx TauCeti.OreExtension.X = 1 := dxP.2.2
  have hdx_νt : ∀ a : A, dx (brzezinskiNuT q r p hcase a) =
      (q : k) • brzezinskiNuT q r p hcase (dx a) := fun a ↦ by
    induction a using TauCeti.OreExtension.induction_on_mul with
    | C f => simp [hdx_C]
    | X => simp [hdx_X, hdx_C]
    | add _ _ ha hb => simp [map_add, ha, hb]
    | mul a b ha hb =>
      rw [map_mul (brzezinskiNuT q r p hcase), dx.leibniz, dx.leibniz,
        map_add (brzezinskiNuT q r p hcase), map_mul, map_mul, AlgEquiv.coe_toAlgHom,
        ha, hb, brzezinski_nu_comm]
      simp only [smul_add, smul_mul_assoc, mul_smul_comm]
  have hdt_νx : ∀ a : A, dt (brzezinskiNuX q r p hcase a) =
      ((q⁻¹ : kˣ) : k) • brzezinskiNuX q r p hcase (dt a) := fun a ↦ by
    induction a using TauCeti.OreExtension.induction_on_mul with
    | C f =>
      simp only [brzezinskiNuX_C, hdt_C]
      have hsym_eq : (polyAffineEquiv q r).symm.toAlgHom =
          polyAffineEndo ((q⁻¹ : kˣ) : k) (-((q⁻¹ : kˣ) : k) * r) :=
        Polynomial.algHom_ext (by simp [sub_eq_add_neg, mul_add, neg_mul])
      have hsym : ∀ g : Polynomial k, (polyAffineEquiv q r).symm g = g.comp (Polynomial.C
          ((q⁻¹ : kˣ) : k) * Polynomial.X + Polynomial.C (-((q⁻¹ : kˣ) : k) * r)) := fun g ↦ by
        change (polyAffineEquiv q r).symm.toAlgHom g = _; rw [hsym_eq, polyAffineEndo_apply]
      have hder : Polynomial.derivative (Polynomial.C ((q⁻¹ : kˣ) : k) * Polynomial.X +
          Polynomial.C (-((q⁻¹ : kˣ) : k) * r)) = Polynomial.C ((q⁻¹ : kˣ) : k) := by
        simp [Polynomial.derivative_add, Polynomial.derivative_mul]
      rw [hsym f, Polynomial.derivative_comp, hsym (Polynomial.derivative f), hder,
        ← Polynomial.smul_eq_C_mul, ← TauCeti.OreExtension.CAlgHom_eq_C, map_smul,
        TauCeti.OreExtension.CAlgHom_eq_C]
    | X => simp [hdt_X]
    | add _ _ ha hb => simp [map_add, ha, hb]
    | mul a b ha hb =>
      rw [map_mul (brzezinskiNuX q r p hcase), dt.leibniz, dt.leibniz,
        map_add (brzezinskiNuX q r p hcase), map_mul, map_mul, AlgEquiv.coe_toAlgHom,
        ha, hb, ← brzezinski_nu_comm]
      simp only [smul_add, smul_mul_assoc, mul_smul_comm]
  have hdx_dt : ∀ a : A, dx (dt a) = (q : k) • dt (dx a) := fun a ↦ by
    induction a using TauCeti.OreExtension.induction_on_mul with
    | C f => simp [hdt_C, hdx_C]
    | X => simp [hdt_X, hdx_X]
    | add _ _ ha hb => simp [map_add, ha, hb]
    | mul a b ha hb =>
      rw [dt.leibniz, map_add dx, dx.leibniz, dx.leibniz, dx.leibniz, map_add dt, dt.leibniz,
        dt.leibniz]
      simp only [AlgEquiv.coe_toAlgHom]
      rw [ha, hb, hdx_νt a, hdt_νx a, brzezinski_nu_comm]
      simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, Units.mul_inv, one_smul]; abel
  let data : TwistedMultiDerivation k A 2 :=
    { ν := ![brzezinskiNuT q r p hcase, brzezinskiNuX q r p hcase]
      partialDeriv := ![dt.toLinearMap, dx.toLinearMap]
      lam := fun _ _ ↦ q
      ν_comm := fun i j a ↦ by
        fin_cases i <;> fin_cases j <;> first
          | rfl | exact (brzezinski_nu_comm q r p hcase a).symm
          | exact brzezinski_nu_comm q r p hcase a
      partialDeriv_leibniz := fun i a b ↦ by
        fin_cases i <;> [exact (dt.leibniz a b).trans (add_comm _ _);
          exact (dx.leibniz a b).trans (add_comm _ _)]
      partialDeriv_ν := fun {i j} hij a ↦ by
        fin_cases i <;> fin_cases j <;> dsimp
        · exact absurd rfl hij
        · rw [skewQ_lt _ (by decide : (0 : Fin 2) < 1)]; exact hdx_νt a
        · rw [skewQ_gt _ (by decide : (0 : Fin 2) < 1)]; exact hdt_νx a
        · exact absurd rfl hij
      partialDeriv_comm := fun {i j} hij a ↦ by
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hdx_dt a }
  have hspbw := SkewPBW.oreExtension_isSkewPBWExtension (polyAffineEndo (q : k) r)
    (polyAffineEndo_injective q.isUnit r) (polyDividedDiff (q : k) r p)
  have hgk : Algebra.gkDim k A = ((2 : ℕ) : EReal) := by
    refine hspbw.gkDim_eq_of_polynomial (fun i ↦ ?_) (fun i j ↦ ?_)
    · obtain rfl := Fin.eq_zero i
      have hrel : (TauCeti.OreExtension.X : A) * TauCeti.OreExtension.CAlgHom Polynomial.X =
          TauCeti.OreExtension.CAlgHom (polyAffineEndo (q : k) r Polynomial.X) *
            TauCeti.OreExtension.X +
            TauCeti.OreExtension.CAlgHom (polyDividedDiff (q : k) r p Polynomial.X) := by
        simp [TauCeti.OreExtension.X_mul_C]
      rw [hspbw.sigmaAlgHom_apply, ← (hspbw.mul_coeff_unique 0 hrel).1, polyAffineEndo_X]
      exact (Polynomial.natDegree_add_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
    · obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
      rw [hspbw.mulVarCoeff_diag]; exact ⟨1, map_one _⟩
  refine TwistedExteriorForm.isDifferentiallySmooth data hspbw.finiteType_of_polynomial hgk
    (fun s ↦ ?_) (fun a ha ↦ ?_)
  · fin_cases s
    · exact ⟨TauCeti.OreExtension.C Polynomial.X,
        fun j ↦ by fin_cases j <;> simp [data, hdt_C, hdx_C]⟩
    · exact ⟨TauCeti.OreExtension.X, fun j ↦ by fin_cases j <;> simp [data, hdt_X, hdx_X]⟩
  · have hdx_pow : ∀ m : ℕ, dx (TauCeti.OreExtension.X ^ m) =
        (m : k) • TauCeti.OreExtension.X ^ (m - 1) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, dx.leibniz, hdx_X, map_pow, AlgEquiv.coe_toAlgHom,
          brzezinskiNuX_X, ih, mul_one]
        cases m with
        | zero => simp
        | succ m =>
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel, smul_mul_assoc, ← pow_succ]
          simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
    have hdx_coeff : ∀ (b : A) (m : ℕ), (dx b).coeff m =
        ((m + 1 : ℕ) : k) • (polyAffineEquiv q r).symm (b.coeff (m + 1)) := fun b ↦ by
      induction b using TauCeti.OreExtension.induction_on with
      | zero => intro m; simp
      | add n f b _ _ ih =>
        intro m
        rw [map_add, TauCeti.OreExtension.coeff_add, ih m, TauCeti.OreExtension.coeff_add,
          ← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, dx.leibniz, hdx_C, zero_mul, add_zero,
          AlgEquiv.coe_toAlgHom, brzezinskiNuX_C, hdx_pow, mul_smul_comm]
        simp_rw [TauCeti.OreExtension.C_mul_X_pow_eq_monomial]
        rw [TauCeti.OreExtension.coeff_smul]
        cases n with
        | zero => simp [TauCeti.OreExtension.coeff_C]
        | succ n =>
          rw [Nat.add_sub_cancel, TauCeti.OreExtension.coeff_monomial,
            TauCeti.OreExtension.coeff_monomial]
          by_cases hn : n = m
          · subst hn; simp
          · simp [hn]
    have ha_C : a = TauCeti.OreExtension.C (a.coeff 0) := by
      refine TauCeti.OreExtension.ext fun m ↦ ?_; cases m with
      | zero => simp
      | succ m =>
        have h0 := hdx_coeff a m
        rw [show dx a = 0 from ha 1, TauCeti.OreExtension.coeff_zero] at h0
        have hsym := (smul_eq_zero.mp h0.symm).resolve_left
          (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
        simp [(polyAffineEquiv q r).symm.injective (hsym.trans (map_zero _).symm)]
    have hdt0 : dt a = 0 := ha 0; rw [ha_C, hdt_C] at hdt0
    have hdeg0 := Polynomial.derivative_eq_zero.mp
      (TauCeti.OreExtension.CRingHom_injective
        (by simpa [TauCeti.OreExtension.CRingHom_eq_C] using hdt0 :
          TauCeti.OreExtension.CRingHom (Polynomial.derivative (a.coeff 0)) =
            TauCeti.OreExtension.CRingHom 0))
    have ha_const : a = algebraMap k A ((a.coeff 0).coeff 0) := by
      conv_lhs =>
        rw [ha_C, Polynomial.eq_C_of_natDegree_eq_zero hdeg0, ← Polynomial.algebraMap_eq (R := k),
          ← TauCeti.OreExtension.algebraMap_apply]
    exact ⟨(a.coeff 0).coeff 0, ha_const.symm⟩

end

private lemma ore_comp_C_eq {k S : Type*} [CommRing k] [Semiring S] [Algebra k S]
    {σ : Polynomial k →ₐ[k] Polynomial k} {δ : TauCeti.SigmaDerivation σ}
    (φ : TauCeti.OreExtension σ δ →ₐ[k] S) (ψ : S →ₐ[k] TauCeti.OreExtension σ δ)
    (hX : ψ (φ (TauCeti.OreExtension.C Polynomial.X)) = TauCeti.OreExtension.C Polynomial.X)
    (f : Polynomial k) : ψ (φ (TauCeti.OreExtension.C f)) = TauCeti.OreExtension.C f := by
  rw [← TauCeti.OreExtension.CAlgHom_eq_C]
  exact AlgHom.congr_fun (Polynomial.algHom_ext
    (by simpa [TauCeti.OreExtension.CAlgHom_eq_C] using hX) :
    ψ.comp (φ.comp TauCeti.OreExtension.CAlgHom) = TauCeti.OreExtension.CAlgHom) f

private lemma ore_deriv_lift_rel {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
    (u v : R) (p : Polynomial k)
    (hpow : ∀ m : ℕ, v * u ^ m = u ^ m * v + m • (u ^ (m - 1) * Polynomial.aeval u p))
    (f : Polynomial k) :
    v * Polynomial.aeval u f =
      Polynomial.aeval u (polyAffineEndo (1 : k) 0 f) * v +
        Polynomial.aeval u (polyDividedDiff (1 : k) 0 p f) := by
  simp only [polyAffineEndo_one_zero, AlgHom.id_apply, polyDividedDiff_one_zero]
  induction f using Polynomial.induction_on' with
  | add _ _ hp hq => simp only [map_add, mul_add, add_mul, hp, hq]; abel
  | monomial m c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, hpow m, smul_add,
      Polynomial.derivative_C_mul_X_pow, map_mul]
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        ← Algebra.smul_def, smul_mul_assoc, ← Nat.cast_smul_eq_nsmul k, smul_smul,
        mul_comm c ((m + 1 : ℕ) : k)]

/-- Explicit isomorphism `k[x₁, x₂] ≃ₐ[k] k[t][x; id, 0]`. -/
noncomputable def mvPolynomialFin2_algEquiv_ore (k : Type*) [Field k] :
    MvPolynomial (Fin 2) k ≃ₐ[k]
      TauCeti.OreExtension (polyAffineEndo (1 : k) 0) (polyDividedDiff (1 : k) 0 0) :=
  let A := TauCeti.OreExtension (polyAffineEndo (1 : k) 0) (polyDividedDiff (1 : k) 0 0)
  let C0 : Polynomial k →ₐ[k] A := TauCeti.OreExtension.CAlgHom
  let liftPoly : Polynomial (Polynomial k) →ₐ[k] A :=
    { toRingHom := Polynomial.eval₂RingHom' C0.toRingHom TauCeti.OreExtension.X fun f ↦ by
        change C0 f * TauCeti.OreExtension.X = TauCeti.OreExtension.X * C0 f
        rw [TauCeti.OreExtension.CAlgHom_eq_C, TauCeti.OreExtension.X_mul_C]
        simp only [polyAffineEndo_one_zero, AlgHom.id_apply, polyDividedDiff_apply, mul_zero,
          map_zero, add_zero]
      commutes' := fun c ↦ by
        change Polynomial.eval₂ C0.toRingHom TauCeti.OreExtension.X
          (algebraMap k (Polynomial (Polynomial k)) c) = algebraMap k A c
        rw [IsScalarTower.algebraMap_apply k (Polynomial k) (Polynomial (Polynomial k)),
          Polynomial.algebraMap_eq (R := Polynomial k), Polynomial.eval₂_C]
        change (C0 ((algebraMap k (Polynomial k)) c) : A) = algebraMap k A c
        rw [C0.commutes] }
  let φ : MvPolynomial (Fin 2) k →ₐ[k] A :=
    liftPoly.comp (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X])
  let ψ : A →ₐ[k] MvPolynomial (Fin 2) k :=
    TauCeti.OreExtension.liftAlgHom (Polynomial.aeval (MvPolynomial.X 0)) (MvPolynomial.X 1)
      fun f ↦ by simp [mul_comm]
  have hC0 : φ (MvPolynomial.X 0) = TauCeti.OreExtension.C Polynomial.X := by
    change liftPoly (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]
      (MvPolynomial.X 0)) = _
    rw [MvPolynomial.aeval_X, Matrix.cons_val_zero]
    change Polynomial.eval₂ C0.toRingHom TauCeti.OreExtension.X (Polynomial.C Polynomial.X) = _
    rw [Polynomial.eval₂_C]
    exact TauCeti.OreExtension.CAlgHom_eq_C Polynomial.X
  have hX1 : φ (MvPolynomial.X 1) = TauCeti.OreExtension.X := by simp [φ, liftPoly]
  AlgEquiv.ofAlgHom φ ψ
    (TauCeti.OreExtension.algHom_ext
      (ore_comp_C_eq ψ φ (by simp [ψ, hC0])) (by simp [ψ, hX1]))
    (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [ψ, hC0, hX1])

@[simp] theorem mvPolynomialFin2_algEquiv_ore_X_zero {k : Type*} [Field k] :
    mvPolynomialFin2_algEquiv_ore k (MvPolynomial.X 0) = TauCeti.OreExtension.C Polynomial.X := by
  simp [mvPolynomialFin2_algEquiv_ore, TauCeti.OreExtension.CAlgHom_eq_C]
@[simp] theorem mvPolynomialFin2_algEquiv_ore_X_one {k : Type*} [Field k] :
    mvPolynomialFin2_algEquiv_ore k (MvPolynomial.X 1) = TauCeti.OreExtension.X := by
  simp [mvPolynomialFin2_algEquiv_ore]

/-- Example 2.11(ii): differential smoothness of `k[t][x; id, 0] ≃ₐ k[x₁, x₂]`. -/
theorem isDifferentiallySmooth_mvPolynomial_two_ore (k : Type*) [Field k] [CharZero k] :
    IsDifferentiallySmooth k
      (TauCeti.OreExtension (polyAffineEndo (1 : k) 0) (polyDividedDiff (1 : k) 0 0)) :=
  isDifferentiallySmooth_brzezinski_oreExtension (1 : kˣ) 0 0 (Or.inl ⟨rfl, rfl⟩)

/-- Explicit isomorphism between `WeylAlgebra k (Fin 1)` and `k[t][x; id, d/dt]`. -/
noncomputable def weylAlgebraFin1_algEquiv_ore (k : Type*) [Field k] :
    WeylAlgebra k (Fin 1) ≃ₐ[k]
      TauCeti.OreExtension (polyAffineEndo (1 : k) 0) (polyDividedDiff (1 : k) 0 1) :=
  let A := TauCeti.OreExtension (polyAffineEndo (1 : k) 0) (polyDividedDiff (1 : k) 0 1)
  let pair : (Fin 1 → A) × (Fin 1 → A) :=
    (fun _ ↦ TauCeti.OreExtension.C Polynomial.X, fun _ ↦ TauCeti.OreExtension.X)
  have hpair : IsWeylPair pair.1 pair.2 :=
    ⟨fun i j ↦ by obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j; rfl,
     fun i j ↦ by obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j; rfl,
     fun i j h ↦ by obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j; exact absurd rfl h,
     fun i ↦ by
       obtain rfl := Fin.eq_zero i; dsimp only [pair]
       rw [TauCeti.OreExtension.X_mul_C, polyAffineEndo_X, polyDividedDiff_X, map_one, one_mul,
         map_zero, add_zero, TauCeti.OreExtension.C_one]⟩
  let φ : WeylAlgebra k (Fin 1) →ₐ[k] A := WeylAlgebra.lift k ⟨pair, hpair⟩
  let ψ : A →ₐ[k] WeylAlgebra k (Fin 1) :=
    TauCeti.OreExtension.liftAlgHom (Polynomial.aeval (WeylAlgebra.X k 0)) (WeylAlgebra.D k 0)
      (ore_deriv_lift_rel _ _ 1 fun m ↦ by simp [WeylAlgebra.D_mul_X_pow_self])
  AlgEquiv.ofAlgHom φ ψ
    (TauCeti.OreExtension.algHom_ext
      (ore_comp_C_eq ψ φ (by simp [φ, ψ, pair])) (by simp [φ, ψ, pair]))
    (WeylAlgebra.algHom_ext (fun i ↦ by obtain rfl := Fin.eq_zero i; simp [φ, ψ, pair])
      (fun i ↦ by obtain rfl := Fin.eq_zero i; simp [φ, ψ, pair]))

@[simp] theorem weylAlgebraFin1_algEquiv_ore_X {k : Type*} [Field k] :
    weylAlgebraFin1_algEquiv_ore k (WeylAlgebra.X k 0) = TauCeti.OreExtension.C Polynomial.X := by
  simp [weylAlgebraFin1_algEquiv_ore]
@[simp] theorem weylAlgebraFin1_algEquiv_ore_D {k : Type*} [Field k] :
    weylAlgebraFin1_algEquiv_ore k (WeylAlgebra.D k 0) = TauCeti.OreExtension.X := by
  simp [weylAlgebraFin1_algEquiv_ore]

/-- Example 2.11(ii): `WeylAlgebra k (Fin 1)` over a characteristic-zero field `k` is
differentially smooth. -/
theorem isDifferentiallySmooth_weylAlgebra_fin1 (k : Type*) [Field k] [CharZero k] :
    IsDifferentiallySmooth k (WeylAlgebra k (Fin 1)) :=
  isDifferentiallySmooth_of_algEquiv (weylAlgebraFin1_algEquiv_ore k).symm
    (isDifferentiallySmooth_brzezinski_oreExtension (1 : kˣ) 0 1 (Or.inl ⟨rfl, rfl⟩))

/-- The 2-dimensional non-abelian Lie algebra `n₂ = ⟨x₁, x₂ | [x₂, x₁] = x₁⟩` over `k`. -/
@[ext] structure N2Lie (k : Type*) where
  /-- Coefficient of `x₁`. -/
  x1 : k
  /-- Coefficient of `x₂`. -/
  x2 : k

section
variable {k : Type*} [CommRing k]

instance instAddCommGroupN2Lie : AddCommGroup (N2Lie k) where
  zero := ⟨0, 0⟩; add a b := ⟨a.1 + b.1, a.2 + b.2⟩; neg a := ⟨-a.1, -a.2⟩
  sub a b := ⟨a.1 - b.1, a.2 - b.2⟩; nsmul n a := ⟨n • a.1, n • a.2⟩
  zsmul n a := ⟨n • a.1, n • a.2⟩
  add_assoc _ _ _ := N2Lie.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := N2Lie.ext (zero_add _) (zero_add _)
  add_zero _ := N2Lie.ext (add_zero _) (add_zero _)
  add_comm _ _ := N2Lie.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := N2Lie.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := N2Lie.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := N2Lie.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := N2Lie.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := N2Lie.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := N2Lie.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := N2Lie.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)

instance instModuleN2Lie : Module k (N2Lie k) where
  smul c a := ⟨c * a.1, c * a.2⟩
  one_smul _ := N2Lie.ext (one_mul _) (one_mul _)
  mul_smul _ _ _ := N2Lie.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := N2Lie.ext (mul_zero _) (mul_zero _)
  smul_add _ _ _ := N2Lie.ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := N2Lie.ext (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := N2Lie.ext (zero_mul _) (zero_mul _)

@[simp] private lemma n2_zero_x1 : (0 : N2Lie k).x1 = 0 := by rfl
@[simp] private lemma n2_zero_x2 : (0 : N2Lie k).x2 = 0 := by rfl
@[simp] private lemma n2_add_x1 (a b : N2Lie k) : (a + b).x1 = a.x1 + b.x1 := by rfl
@[simp] private lemma n2_add_x2 (a b : N2Lie k) : (a + b).x2 = a.x2 + b.x2 := by rfl
@[simp] private lemma n2_smul_x1 (c : k) (a : N2Lie k) : (c • a).x1 = c * a.x1 := by rfl
@[simp] private lemma n2_smul_x2 (c : k) (a : N2Lie k) : (c • a).x2 = c * a.x2 := by rfl

instance instLieRingN2Lie : LieRing (N2Lie k) where
  bracket a b := ⟨a.x2 * b.x1 - a.x1 * b.x2, 0⟩
  add_lie _ _ _ := N2Lie.ext (by change (_ + _) * _ - (_ + _) * _ = _; simp; ring) (by simp)
  lie_add _ _ _ := N2Lie.ext (by change _ * (_ + _) - _ * (_ + _) = _; simp; ring) (by simp)
  lie_self _ := N2Lie.ext (by change _ * _ - _ * _ = _; simp; ring) (by simp)
  leibniz_lie _ _ _ := N2Lie.ext (by
    change _ * (_ * _ - _ * _) - _ * 0 = 0 * _ - (_ * _ - _ * _) * _ +
      (_ * (_ * _ - _ * _) - _ * 0); simp; ring) (by simp)

instance instLieAlgebraN2Lie : LieAlgebra k (N2Lie k) where
  lie_smul _ _ _ := N2Lie.ext (by
    change _ * (_ * _) - _ * (_ * _) = _ * (_ * _ - _ * _); ring) (by simp [Bracket.bracket])

end

/-- The basis element `x₁` of `N2Lie k`. -/
def n2X1 (k : Type*) [CommRing k] : N2Lie k := ⟨1, 0⟩
/-- The basis element `x₂` of `N2Lie k`. -/
def n2X2 (k : Type*) [CommRing k] : N2Lie k := ⟨0, 1⟩
theorem n2X1_def (k : Type*) [CommRing k] : n2X1 k = ⟨1, 0⟩ := by rfl
theorem n2X2_def (k : Type*) [CommRing k] : n2X2 k = ⟨0, 1⟩ := by rfl

@[simp] theorem n2X2_lie_n2X1 (k : Type*) [CommRing k] : ⁅n2X2 k, n2X1 k⁆ = n2X1 k := by
  ext <;> simp [Bracket.bracket, n2X1_def, n2X2_def]

/-- Ordered `k`-basis `![x₁, x₂]` of `N2Lie k`. -/
noncomputable def n2LieBasis (k : Type*) [CommRing k] : Module.Basis (Fin 2) k (N2Lie k) :=
  Module.Basis.ofEquivFun
    { toFun := fun a i ↦ if i = 0 then a.x1 else a.x2
      invFun := fun f ↦ ⟨f 0, f 1⟩
      left_inv := fun _ ↦ N2Lie.ext rfl rfl
      right_inv := fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp
      map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp }

@[simp] theorem n2LieBasis_zero (k : Type*) [CommRing k] : n2LieBasis k 0 = n2X1 k := by
  ext <;> simp [n2LieBasis, n2X1_def]
@[simp] theorem n2LieBasis_one (k : Type*) [CommRing k] : n2LieBasis k 1 = n2X2 k := by
  ext <;> simp [n2LieBasis, n2X2_def]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Explicit isomorphism `UniversalEnvelopingAlgebra k (N2Lie k) ≃ₐ[k] k[t][x; id, t d/dt]`. -/
noncomputable def universalEnveloping_n2Lie_algEquiv_ore (k : Type*) [Field k] :
    UniversalEnvelopingAlgebra k (N2Lie k) ≃ₐ[k]
      TauCeti.OreExtension (polyAffineEndo (1 : k) 0)
        (polyDividedDiff (1 : k) 0 Polynomial.X) :=
  let A := TauCeti.OreExtension (polyAffineEndo (1 : k) 0)
    (polyDividedDiff (1 : k) 0 Polynomial.X)
  let φ : N2Lie k →ₗ⁅k⁆ A :=
    { toFun := fun a ↦ a.x1 • TauCeti.OreExtension.C Polynomial.X + a.x2 • TauCeti.OreExtension.X
      map_add' := fun _ _ ↦ by simp only [n2_add_x1, n2_add_x2, add_smul]; abel
      map_smul' := fun _ _ ↦ by simp only [n2_smul_x1, n2_smul_x2, smul_add, smul_smul]; rfl
      map_lie' := fun {a b} ↦ by
        have hcomm : (TauCeti.OreExtension.X : A) * TauCeti.OreExtension.C Polynomial.X -
            TauCeti.OreExtension.C Polynomial.X * TauCeti.OreExtension.X =
            TauCeti.OreExtension.C Polynomial.X := by
          rw [TauCeti.OreExtension.X_mul_C, polyAffineEndo_X, polyDividedDiff_X, map_one, one_mul,
            map_zero, add_zero]; abel
        rw [LieRing.of_associative_ring_bracket]
        change (a.x2 * b.x1 - a.x1 * b.x2) • TauCeti.OreExtension.C Polynomial.X +
            (0 : k) • TauCeti.OreExtension.X =
          (a.x1 • TauCeti.OreExtension.C Polynomial.X + a.x2 • TauCeti.OreExtension.X) *
            (b.x1 • TauCeti.OreExtension.C Polynomial.X + b.x2 • TauCeti.OreExtension.X) -
            (b.x1 • TauCeti.OreExtension.C Polynomial.X + b.x2 • TauCeti.OreExtension.X) *
            (a.x1 • TauCeti.OreExtension.C Polynomial.X + a.x2 • TauCeti.OreExtension.X)
        have hcalc : ∀ u v : A, (a.x1 • u + a.x2 • v) * (b.x1 • u + b.x2 • v) -
            (b.x1 • u + b.x2 • v) * (a.x1 • u + a.x2 • v) =
            (a.x2 * b.x1 - a.x1 * b.x2) • (v * u - u * v) := fun _ _ ↦ by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
            sub_smul, smul_sub, mul_comm b.x1, mul_comm b.x2]; abel
        rw [hcalc, hcomm, zero_smul, add_zero] }
  let u1 := UniversalEnvelopingAlgebra.ι k (n2X1 k)
  let u2 := UniversalEnvelopingAlgebra.ι k (n2X2 k)
  have hu_rel : u2 * u1 = u1 * u2 + u1 := by
    have hlie := TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie
      (RingHom.id (UniversalEnvelopingAlgebra k (N2Lie k))) (n2X2 k) (n2X1 k)
    simp only [RingHom.id_apply, n2X2_lie_n2X1] at hlie; exact sub_eq_iff_eq_add'.mp hlie
  have hu_pow : ∀ m : ℕ, u2 * u1 ^ m = u1 ^ m * u2 + (m : k) • u1 ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, hu_rel, mul_add, ← mul_assoc,
        ← pow_succ, smul_mul_assoc, ← pow_succ, Nat.cast_add, Nat.cast_one, add_smul, one_smul,
        add_assoc]; abel
  let ψ : A →ₐ[k] UniversalEnvelopingAlgebra k (N2Lie k) :=
    TauCeti.OreExtension.liftAlgHom (Polynomial.aeval u1) u2
      (ore_deriv_lift_rel u1 u2 Polynomial.X fun m ↦ by
        cases m with
        | zero => simp
        | succ m =>
          rw [Nat.add_sub_cancel, Polynomial.aeval_X, ← pow_succ, ← Nat.cast_smul_eq_nsmul k]
          exact hu_pow (m + 1))
  have h1 : UniversalEnvelopingAlgebra.lift k φ u1 = TauCeti.OreExtension.C Polynomial.X := by
    dsimp only [u1]; rw [UniversalEnvelopingAlgebra.lift_ι_apply]; simp [φ, n2X1_def]
  have h2 : UniversalEnvelopingAlgebra.lift k φ u2 = TauCeti.OreExtension.X := by
    dsimp only [u2]; rw [UniversalEnvelopingAlgebra.lift_ι_apply]; simp [φ, n2X2_def]
  have hψ1 : ψ (TauCeti.OreExtension.C Polynomial.X) = u1 := by
    dsimp only [ψ]; rw [TauCeti.OreExtension.liftAlgHom_C]; simp
  have hψ2 : ψ TauCeti.OreExtension.X = u2 := by
    dsimp only [ψ]; rw [TauCeti.OreExtension.liftAlgHom_X]
  AlgEquiv.ofAlgHom (UniversalEnvelopingAlgebra.lift k φ) ψ
    (TauCeti.OreExtension.algHom_ext
      (ore_comp_C_eq ψ (UniversalEnvelopingAlgebra.lift k φ) (by simp [ψ, h1]))
      (by simp [ψ, h2]))
    (UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun a ↦ by
      have ha : a = a.x1 • n2X1 k + a.x2 • n2X2 k :=
        N2Lie.ext (by simp [n2X1_def, n2X2_def]) (by simp [n2X1_def, n2X2_def])
      change ψ (UniversalEnvelopingAlgebra.lift k φ (UniversalEnvelopingAlgebra.ι k a)) =
        UniversalEnvelopingAlgebra.ι k a
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      conv_rhs => rw [ha, map_add, map_smul, map_smul]
      change ψ (a.x1 • TauCeti.OreExtension.C Polynomial.X + a.x2 • TauCeti.OreExtension.X) = _
      simp only [map_add, map_smul, hψ1, hψ2]; rfl))

theorem universalEnveloping_n2Lie_algEquiv_ore_x1 {k : Type*} [Field k] :
    universalEnveloping_n2Lie_algEquiv_ore k (UniversalEnvelopingAlgebra.ι k (n2X1 k)) =
      TauCeti.OreExtension.C Polynomial.X := by
  simp [universalEnveloping_n2Lie_algEquiv_ore, n2X1_def]

theorem universalEnveloping_n2Lie_algEquiv_ore_x2 {k : Type*} [Field k] :
    universalEnveloping_n2Lie_algEquiv_ore k (UniversalEnvelopingAlgebra.ι k (n2X2 k)) =
      TauCeti.OreExtension.X := by
  simp [universalEnveloping_n2Lie_algEquiv_ore, n2X2_def]

/-- Example 2.11(ii): `U(n₂)` over a characteristic-zero field `k` is differentially smooth. -/
theorem isDifferentiallySmooth_universalEnveloping_n2Lie (k : Type*) [Field k] [CharZero k] :
    IsDifferentiallySmooth k (UniversalEnvelopingAlgebra k (N2Lie k)) :=
  isDifferentiallySmooth_of_algEquiv (universalEnveloping_n2Lie_algEquiv_ore k).symm
    (isDifferentiallySmooth_brzezinski_oreExtension (1 : kˣ) 0 Polynomial.X (Or.inl ⟨rfl, rfl⟩))

/-- Explicit isomorphism identifying `TauCeti.QuantumPlane (q : k)` with
`k[t][x; t ↦ q t, 0]`. -/
noncomputable def quantumPlane_algEquiv_ore {k : Type*} [Field k] (q : kˣ) :
    TauCeti.QuantumPlane (q : k) ≃ₐ[k]
      TauCeti.OreExtension (polyAffineEndo (q : k) 0) (polyDividedDiff (q : k) 0 0) :=
  let φ : TauCeti.QuantumPlane (q : k) →ₐ[k]
      TauCeti.OreExtension (polyAffineEndo (q : k) 0) (polyDividedDiff (q : k) 0 0) :=
    TauCeti.QuantumPlane.lift TauCeti.OreExtension.X (TauCeti.OreExtension.C Polynomial.X) <| by
      rw [TauCeti.OreExtension.X_mul_C, polyAffineEndo_X, polyDividedDiff_X, map_zero, add_zero,
        map_zero, add_zero, ← TauCeti.OreExtension.CAlgHom_eq_C, map_mul,
        ← Polynomial.algebraMap_eq (R := k), AlgHom.commutes, TauCeti.OreExtension.CAlgHom_eq_C,
        Algebra.smul_def, mul_assoc]
  let ψ : TauCeti.OreExtension (polyAffineEndo (q : k) 0) (polyDividedDiff (q : k) 0 0) →ₐ[k]
      TauCeti.QuantumPlane (q : k) :=
    TauCeti.OreExtension.liftAlgHom (Polynomial.aeval (TauCeti.QuantumPlane.y (q : k)))
      (TauCeti.QuantumPlane.x (q : k)) fun f ↦ by
      rw [polyDividedDiff_apply, mul_zero, map_zero, add_zero]
      have hx : SemiconjBy (TauCeti.QuantumPlane.x (q : k)) (TauCeti.QuantumPlane.y (q : k))
          (algebraMap k _ (q : k) * TauCeti.QuantumPlane.y (q : k)) := by
        rw [SemiconjBy, mul_assoc, ← Algebra.smul_def]; exact TauCeti.QuantumPlane.x_mul_y (q : k)
      induction f using Polynomial.induction_on' with
      | add _ _ hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
      | monomial m c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul (polyAffineEndo (q : k) 0),
          ← Polynomial.algebraMap_eq (R := k), AlgHom.commutes, Polynomial.algebraMap_eq (R := k),
          map_pow, polyAffineEndo_X, map_zero, add_zero, map_mul, Polynomial.aeval_C, map_mul,
          Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_pow, map_mul, Polynomial.aeval_C,
          Polynomial.aeval_X, Algebra.left_comm, (hx.pow_right m).eq, mul_assoc]
  AlgEquiv.ofAlgHom φ ψ
    (TauCeti.OreExtension.algHom_ext
      (ore_comp_C_eq ψ φ (by simp [φ, ψ])) (by simp [φ, ψ]))
    (TauCeti.QuantumPlane.algHom_ext (by simp [φ, ψ]) (by simp [φ, ψ]))

@[simp] theorem quantumPlane_algEquiv_ore_x {k : Type*} [Field k] (q : kˣ) :
    quantumPlane_algEquiv_ore q (TauCeti.QuantumPlane.x (q : k)) = TauCeti.OreExtension.X := by
  simp [quantumPlane_algEquiv_ore]
@[simp] theorem quantumPlane_algEquiv_ore_y {k : Type*} [Field k] (q : kˣ) :
    quantumPlane_algEquiv_ore q (TauCeti.QuantumPlane.y (q : k)) =
      TauCeti.OreExtension.C Polynomial.X := by
  simp [quantumPlane_algEquiv_ore]

/-- Example 2.11(ii): the quantum plane `TauCeti.QuantumPlane (q : k)` over a characteristic-zero
field `k` is differentially smooth for every `q : kˣ`. -/
theorem isDifferentiallySmooth_quantumPlane {k : Type*} [Field k] [CharZero k] (q : kˣ) :
    IsDifferentiallySmooth k (TauCeti.QuantumPlane (q : k)) := by
  have hcase : IsBrzezinskiSmoothCase q 0 0 := by
    by_cases hq : q = 1
    · exact Or.inl ⟨hq, rfl⟩
    · exact Or.inr (Or.inr ⟨hq, 0, by simp⟩)
  exact isDifferentiallySmooth_of_algEquiv (quantumPlane_algEquiv_ore q).symm
    (isDifferentiallySmooth_brzezinski_oreExtension q 0 0 hcase)

/-- Remark 2.12: `ℂ[x, y] / ⟨x y⟩` is not differentially smooth over `ℂ`. -/
theorem not_isDifferentiallySmooth_complex_nodalPlaneQuotient :
    ¬ IsDifferentiallySmooth ℂ (nodalPlaneQuotient ℂ) :=
  DifferentialCalculus.not_isDifferentiallySmooth_complex_nodalPlaneQuotient

end Example211

end Papers.arxiv_2409_18947
