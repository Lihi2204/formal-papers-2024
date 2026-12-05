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

public import Papers.arxiv_2409_18947.AutoLift

/-!
# Single-Variable Skew PBW Automorphisms and Commutation Engine (Section 3.1)

Formalizes the general single-variable skew PBW automorphism extension and commutation engine
from Section 3.1 of Andrés Rubiano and Armando Reyes, *Smooth geometry of skew PBW extensions
over commutative polynomial rings I* (`arXiv:2409.18947v1`):

- Proposition 3.1: `singleVar_x_mul_X_pow`.
- Associativity identity for `(a₂)`: `singleVar_assoc_deriv_eq_of_one_zero`.
- Characteristic-zero polynomial ODE solution (Brzeziński 2015 Lemma 3.1):
  `singleVar_poly_ode_charZero`.
- General-`n` automorphism extension and commutation engine: `SingleVarNuTConds`,
  `SingleVarNuXConds`, `singleVar_nuT_extends_iff`, `singleVar_nuX_extends_iff`,
  `singleVar_nu_comm_tx`, `singleVar_nu_comm_xx`, `singleVar_auto_of_conds`, and
  `singleVar_isDifferentiallySmooth_of_conds`.
-/

public section

namespace Papers.arxiv_2409_18947

open DifferentialCalculus Polynomial SkewPBW

section Helpers

private lemma finsupp_finset_sum_apply_sv {α β κ : Type*} [AddCommMonoid β] (s : Finset κ)
    (f : κ → α →₀ β) (a : α) : (∑ c ∈ s, f c) a = ∑ c ∈ s, f c a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, Finsupp.add_apply, ih]

private lemma poly_mul_var_eq {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) (f0 : Polynomial k) (f1 : Fin n → Polynomial k) :
    ι f0 + ∑ r : Fin n, ι (f1 r) * x r = 0 ↔ f0 = 0 ∧ ∀ r : Fin n, f1 r = 0 := by
  constructor
  · intro heq
    have hcoord := congrArg h.coords heq
    have hι0 : h.coords (ι f0) = Finsupp.single 0 f0 := h.coords_ι f0
    have hι1 : ∀ r : Fin n,
        h.coords (ι (f1 r) * x r) = Finsupp.single (Finsupp.single r 1) (f1 r) := fun r ↦ by
      rw [← monomial_single_one x r]; exact h.coords_ι_mul_monomial (f1 r) _
    rw [h.coords_add, h.coords_finset_sum, h.coords_zero, hι0] at hcoord
    simp_rw [hι1] at hcoord
    have hne : ∀ r : Fin n, (Finsupp.single r 1 : Fin n →₀ ℕ) ≠ 0 := fun r h0 ↦ by
      have hr := congrArg (fun f : Fin n →₀ ℕ ↦ f r) h0; simp at hr
    have hf0 : f0 = 0 := by
      have h0 := congrArg (fun g : (Fin n →₀ ℕ) →₀ Polynomial k ↦ g 0) hcoord
      rw [Finsupp.add_apply, finsupp_finset_sum_apply_sv, Finsupp.zero_apply] at h0
      simpa [hne] using h0
    refine ⟨hf0, fun r ↦ ?_⟩
    have hr := congrArg (fun g : (Fin n →₀ ℕ) →₀ Polynomial k ↦ g (Finsupp.single r 1)) hcoord
    have hs : ∀ m : Fin n,
        (Finsupp.single m 1 : Fin n →₀ ℕ) = Finsupp.single r 1 ↔ m = r := fun m ↦
      ⟨fun hm ↦ by by_contra hmr; have := congrArg (fun f ↦ f m) hm; simp [hmr] at this,
        fun hm ↦ hm ▸ rfl⟩
    rw [Finsupp.add_apply, finsupp_finset_sum_apply_sv, Finsupp.zero_apply] at hr
    simpa [(hne r).symm, Finsupp.single_apply, hs] using hr
  · rintro ⟨rfl, hf1⟩
    simp [hf1]

private lemma poly_deriv_affineEquiv_symm_sv {k : Type*} [CommRing k] (a : kˣ) (b : k)
    (r : Polynomial k) :
    Polynomial.derivative ((polyAffineEquiv a b).symm r) =
      ((a⁻¹ : kˣ) : k) • (polyAffineEquiv a b).symm (Polynomial.derivative r) := by
  have hsym_eq : (polyAffineEquiv a b).symm.toAlgHom =
      polyAffineEndo ((a⁻¹ : kˣ) : k) (-((a⁻¹ : kˣ) : k) * b) :=
    Polynomial.algHom_ext (by simp [sub_eq_add_neg, mul_add, neg_mul])
  have hsym : ∀ g : Polynomial k, (polyAffineEquiv a b).symm g =
      g.comp (Polynomial.C ((a⁻¹ : kˣ) : k) * Polynomial.X +
        Polynomial.C (-((a⁻¹ : kˣ) : k) * b)) := fun g ↦ by
    change (polyAffineEquiv a b).symm.toAlgHom g = _; rw [hsym_eq, polyAffineEndo_apply]
  have hder : Polynomial.derivative (Polynomial.C ((a⁻¹ : kˣ) : k) * Polynomial.X +
      Polynomial.C (-((a⁻¹ : kˣ) : k) * b)) = Polynomial.C ((a⁻¹ : kˣ) : k) := by
    simp [Polynomial.derivative_add, Polynomial.derivative_mul]
  rw [hsym r, Polynomial.derivative_comp, hsym (Polynomial.derivative r), hder,
    ← Polynomial.smul_eq_C_mul]

private lemma aeval_comp_ι {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (ι : Polynomial k →ₐ[k] A) (e : Polynomial k →ₐ[k] Polynomial k) (f : Polynomial k) :
    Polynomial.aeval (ι (e Polynomial.X)) f = ι (e f) := by
  have h : (Polynomial.aeval (ι (e Polynomial.X))).toRingHom = (ι.comp e).toRingHom :=
    congrArg AlgHom.toRingHom (Polynomial.algHom_ext (by simp))
  exact RingHom.congr_fun h f

private lemma poly_ode_charZero {k : Type*} [Field k] [CharZero k] (a : kˣ) (b : k)
    (p : Polynomial k) :
    (C ((a : k) - 1) * X + C b) * derivative p = C ((a : k) - 1) * p ↔
      ((a : k) = 1 ∧ b = 0) ∨
      ((a : k) = 1 ∧ b ≠ 0 ∧ ∃ c : k, p = C c) ∨
      ((a : k) ≠ 1 ∧ ∃ c : k, p = C c * (X + C (b / ((a : k) - 1)))) := by
  constructor
  · intro heq
    by_cases ha : (a : k) = 1
    · by_cases hb : b = 0
      · exact Or.inl ⟨ha, hb⟩
      · refine Or.inr (Or.inl ⟨ha, hb, p.coeff 0, ?_⟩)
        rw [ha, sub_self, map_zero, zero_mul, zero_add, zero_mul] at heq
        have hd0 : derivative p = 0 :=
          (mul_eq_zero.mp heq).resolve_left (mt C_eq_zero.mp hb)
        exact Polynomial.eq_C_of_derivative_eq_zero hd0
    · refine Or.inr (Or.inr ⟨ha, ?_⟩)
      have ha0 : (a : k) - 1 ≠ 0 := sub_ne_zero.mpr ha
      let α : k := b / ((a : k) - 1)
      have hfac : C ((a : k) - 1) * X + C b = C ((a : k) - 1) * (X + C α) := by
        rw [mul_add, ← map_mul, mul_div_cancel₀ b ha0]
      rw [hfac, mul_assoc] at heq
      have heq1 : (X + C α) * derivative p = p :=
        mul_left_cancel₀ (mt C_eq_zero.mp ha0) heq
      let g : Polynomial k := p.comp (X - C α)
      have hp : p = g.comp (X + C α) := by
        simp [g, Polynomial.comp_assoc, Polynomial.X_comp, Polynomial.C_comp]
      have hdg : X * derivative g = g := by
        have hcomp := congrArg (fun q : Polynomial k ↦ q.comp (X - C α)) heq1
        have hdp : (derivative p).comp (X - C α) = derivative g := by
          have hd := Polynomial.derivative_comp p (X - C α)
          simpa [g, Polynomial.derivative_sub, Polynomial.derivative_X,
            Polynomial.derivative_C] using hd.symm
        simpa [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp,
          Polynomial.C_comp, hdp] using hcomp
      have hg_eq : g = C (g.coeff 1) * X := by
        ext d
        rcases eq_or_ne d 1 with rfl | hd1
        · simp
        · have hc := congrArg (fun q : Polynomial k ↦ q.coeff d) hdg
          cases d with
          | zero => simpa using hc.symm
          | succ m =>
            rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative] at hc
            have hm0 : m ≠ 0 := fun h0 ↦ hd1 (congrArg Nat.succ h0)
            have hm_cast : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr hm0
            have hsub : (m : k) * g.coeff (m + 1) = 0 := by
              have hc' : g.coeff (m + 1) * ((m : k) + 1) = g.coeff (m + 1) := by
                simpa [Nat.cast_add, Nat.cast_one] using hc
              linear_combination hc'
            have h0 : g.coeff (m + 1) = 0 := (mul_eq_zero.mp hsub).resolve_left hm_cast
            rw [h0]
            cases m with
            | zero => exact absurd rfl hm0
            | succ n => simp
      refine ⟨g.coeff 1, ?_⟩
      conv_lhs => rw [hp, hg_eq, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
  · rintro (⟨ha, hb⟩ | ⟨ha, _, c, rfl⟩ | ⟨ha, c, rfl⟩)
    · rw [ha, hb, sub_self, map_zero, zero_mul, add_zero, zero_mul, zero_mul]
    · rw [ha, sub_self, map_zero, zero_mul, zero_add, zero_mul, Polynomial.derivative_C,
        mul_zero]
    · have ha0 : (a : k) - 1 ≠ 0 := sub_ne_zero.mpr ha
      have hd : derivative (C c * (X + C (b / ((a : k) - 1)))) = C c := by simp
      rw [hd]
      calc (C ((a : k) - 1) * X + C b) * C c
          = C ((a : k) - 1) * (C c * X) + C (((a : k) - 1) * (b / ((a : k) - 1)) * c) := by
            rw [mul_div_cancel₀ b ha0]; simp only [map_mul]; ring
        _ = C ((a : k) - 1) * (C c * (X + C (b / ((a : k) - 1)))) := by
            simp only [map_mul, mul_add]; ring

end Helpers

section Prop31

/-- Proposition 3.1: power commutation relation `x_i * ι(t^m)` in a
single-variable skew PBW extension over `k[t]`. -/
theorem singleVar_x_mul_X_pow {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → kˣ} {b : Fin n → k}
    {p : Fin n → Polynomial k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (i : Fin n) (m : ℕ) :
    x i * ι (Polynomial.X ^ m) =
      ι ((Polynomial.C (a i : k) * Polynomial.X + Polynomial.C (b i)) ^ m) * x i +
        ι (p i * polySkewStep (a i : k) (b i) m) := by
  have hmul := h.mul_ι_eq i (Polynomial.X ^ m)
  rw [← h.sigmaAlgHom_apply, ← h.sigmaDerivation_apply] at hmul
  change x i * ι (Polynomial.X ^ m) =
    ι (h.sigmaAlgHom i (Polynomial.X ^ m)) * x i +
      ι (h.sigmaDerivation i (Polynomial.X ^ m)) at hmul
  rw [hs.sigmaDerivation_apply_eq i, hs.sigmaAlgHom_eq i,
    map_pow (polyAffineEndo (a i : k) (b i)), polyAffineEndo_X,
    polyDividedDiff_apply, polyDividedDiffCoeff_X_pow, mul_comm (polySkewStep _ _ m) (p i)]
    at hmul
  exact hmul

/-- Associativity consistency identity for `a_i = a_j = 1`, `b_i = b_j = 0`, `c_{i,j} = 1`, and
`q_{i,j}^{(r)} = 0`: `p_i' * p_j = p_j' * p_i` and `p_i'' * p_j = p_j'' * p_i`. -/
theorem singleVar_assoc_deriv_eq_of_one_zero {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → kˣ} {b : Fin n → k}
    {p : Fin n → Polynomial k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    {i j : Fin n} (hij : i < j) (hai : (a i : k) = 1) (hbi : b i = 0)
    (haj : (a j : k) = 1) (hbj : b j = 0) (hcij : (c i j : k) = 1)
    (hqk : ∀ r : Fin n, qk i j r = 0) :
    derivative (p i) * p j = derivative (p j) * p i ∧
      derivative (derivative (p i)) * p j = derivative (derivative (p j)) * p i := by
  have hmul_poly : ∀ (r : Fin n), (a r : k) = 1 → b r = 0 → ∀ f : Polynomial k,
      x r * ι f = ι f * x r + ι (derivative f * p r) := fun r har hbr f ↦ by
    have hm := h.mul_ι_eq r f
    rw [← h.sigmaAlgHom_apply, ← h.sigmaDerivation_apply] at hm
    change x r * ι f =
      ι (h.sigmaAlgHom r f) * x r + ι (h.sigmaDerivation r f) at hm
    rw [hs.sigmaDerivation_apply_eq r, hs.sigmaAlgHom_eq r, har, hbr,
      polyDividedDiff_one_zero, polyAffineEndo_one_zero, AlgHom.id_apply] at hm
    exact hm
  have hxji : x j * x i = x i * x j + algebraMap k A (q0 i j) := by
    rw [hs.mul_var_lt hij, hcij, one_smul]
    simp [hqk]
  have hL : (x j * x i) * ι X =
      ι X * (x i * x j) + ι (p i) * x j + ι (p j) * x i +
        ι (derivative (p j) * p i) + algebraMap k A (q0 i j) * ι X := by
    rw [hxji, add_mul, mul_assoc (x i) (x j) (ι X), hmul_poly j haj hbj X,
      Polynomial.derivative_X, one_mul, mul_add (x i), ← mul_assoc (x i) (ι X) (x j),
      hmul_poly i hai hbi X, Polynomial.derivative_X, one_mul, hmul_poly i hai hbi (p j),
      add_mul, mul_assoc (ι X) (x i) (x j)]
    abel
  have hR : x j * (x i * ι X) =
      ι X * (x i * x j) + ι (p i) * x j + ι (p j) * x i +
        ι (derivative (p i) * p j) + algebraMap k A (q0 i j) * ι X := by
    rw [hmul_poly i hai hbi X, Polynomial.derivative_X, one_mul, mul_add,
      ← mul_assoc (x j) (ι X) (x i), hmul_poly j haj hbj X, Polynomial.derivative_X, one_mul,
      hmul_poly j haj hbj (p i), add_mul, mul_assoc (ι X) (x j) (x i), hxji, mul_add (ι X),
      Algebra.commutes (q0 i j) (ι X)]
    abel
  have heq : ι (derivative (p j) * p i) = ι (derivative (p i) * p j) := by
    have hassoc : (x j * x i) * ι X = x j * (x i * ι X) := mul_assoc _ _ _
    rw [hL, hR] at hassoc
    exact add_left_cancel (add_right_cancel hassoc)
  have hderiv : derivative (p i) * p j = derivative (p j) * p i := (h.injective heq).symm
  refine ⟨hderiv, ?_⟩
  have hdiff := congrArg Polynomial.derivative hderiv
  rw [Polynomial.derivative_mul, Polynomial.derivative_mul] at hdiff
  linear_combination hdiff

/-- Characterization of the single-variable linear ODE `(a - 1) p = ((a - 1) t + b) p'` over a
characteristic-zero field (`\ref{firstsecondrel}`, Brzeziński 2015 Lemma 3.1). -/
theorem singleVar_poly_ode_charZero {k : Type*} [Field k] [CharZero k] (a : kˣ) (b : k)
    (p : Polynomial k) :
    (C ((a : k) - 1) * X + C b) * derivative p = C ((a : k) - 1) * p ↔
      ((a : k) = 1 ∧ b = 0) ∨
      ((a : k) = 1 ∧ b ≠ 0 ∧ ∃ c : k, p = C c) ∨
      ((a : k) ≠ 1 ∧ ∃ c : k, p = C c * (X + C (b / ((a : k) - 1)))) :=
  poly_ode_charZero a b p

end Prop31

section GeneralSingleVar

/-- Necessary and sufficient conditions for `ν_t` (`ι f ↦ ι f`, `x_i ↦ a_i x_i + ι(p_i')`) to
extend to an algebra automorphism of a single-variable skew PBW extension. -/
def SingleVarNuTConds {k : Type*} [CommRing k] {n : ℕ} (a : Fin n → kˣ) (b : Fin n → k)
    (p : Fin n → Polynomial k) (c : Fin n → Fin n → kˣ) (q0 : Fin n → Fin n → k)
    (qk : Fin n → Fin n → Fin n → k) : Prop :=
  (∀ i : Fin n,
    (C ((a i : k) - 1) * X + C (b i)) * derivative (p i) = C ((a i : k) - 1) * p i) ∧
  ∀ i j : Fin n, i < j →
    (∀ r : Fin n, r ≠ i → r ≠ j → ((a i : k) * (a j : k) - (a r : k)) * qk i j r = 0) ∧
    C ((a i : k) * ((a j : k) - 1) * qk i j i) +
      C (a i : k) * (derivative (p j) -
        C (c i j : k) * polyAffineEndo (a i : k) (b i) (derivative (p j))) = 0 ∧
    C ((a j : k) * ((a i : k) - 1) * qk i j j) +
      C (a j : k) * (polyAffineEndo (a j : k) (b j) (derivative (p i)) -
        C (c i j : k) * derivative (p i)) = 0 ∧
    C (((a i : k) * (a j : k) - 1) * q0 i j) +
      C (a j : k) * polyDividedDiff (a j : k) (b j) (p j) (derivative (p i)) -
      C ((c i j : k) * (a i : k)) * polyDividedDiff (a i : k) (b i) (p i) (derivative (p j)) +
      (1 - C (c i j : k)) * derivative (p i) * derivative (p j) -
      ∑ r : Fin n, C (qk i j r) * derivative (p r) = 0

theorem singleVarNuTConds_def {k : Type*} [CommRing k] {n : ℕ} (a : Fin n → kˣ) (b : Fin n → k)
    (p : Fin n → Polynomial k) (c : Fin n → Fin n → kˣ) (q0 : Fin n → Fin n → k)
    (qk : Fin n → Fin n → Fin n → k) :
    SingleVarNuTConds a b p c q0 qk =
      ((∀ i : Fin n,
        (C ((a i : k) - 1) * X + C (b i)) * derivative (p i) = C ((a i : k) - 1) * p i) ∧
       ∀ i j : Fin n, i < j →
        (∀ r : Fin n, r ≠ i → r ≠ j → ((a i : k) * (a j : k) - (a r : k)) * qk i j r = 0) ∧
        C ((a i : k) * ((a j : k) - 1) * qk i j i) +
          C (a i : k) * (derivative (p j) -
            C (c i j : k) * polyAffineEndo (a i : k) (b i) (derivative (p j))) = 0 ∧
        C ((a j : k) * ((a i : k) - 1) * qk i j j) +
          C (a j : k) * (polyAffineEndo (a j : k) (b j) (derivative (p i)) -
            C (c i j : k) * derivative (p i)) = 0 ∧
        C (((a i : k) * (a j : k) - 1) * q0 i j) +
          C (a j : k) * polyDividedDiff (a j : k) (b j) (p j) (derivative (p i)) -
          C ((c i j : k) * (a i : k)) * polyDividedDiff (a i : k) (b i) (p i) (derivative (p j)) +
          (1 - C (c i j : k)) * derivative (p i) * derivative (p j) -
          ∑ r : Fin n, C (qk i j r) * derivative (p r) = 0) := by
  rfl

theorem singleVarNuTConds_iff {k : Type*} [CommRing k] {n : ℕ} (a : Fin n → kˣ) (b : Fin n → k)
    (p : Fin n → Polynomial k) (c : Fin n → Fin n → kˣ) (q0 : Fin n → Fin n → k)
    (qk : Fin n → Fin n → Fin n → k) :
    SingleVarNuTConds a b p c q0 qk ↔
      (∀ i : Fin n,
        (C ((a i : k) - 1) * X + C (b i)) * derivative (p i) = C ((a i : k) - 1) * p i) ∧
      ∀ i j : Fin n, i < j →
        (∀ r : Fin n, r ≠ i → r ≠ j → ((a i : k) * (a j : k) - (a r : k)) * qk i j r = 0) ∧
        C ((a i : k) * ((a j : k) - 1) * qk i j i) +
          C (a i : k) * (derivative (p j) -
            C (c i j : k) * polyAffineEndo (a i : k) (b i) (derivative (p j))) = 0 ∧
        C ((a j : k) * ((a i : k) - 1) * qk i j j) +
          C (a j : k) * (polyAffineEndo (a j : k) (b j) (derivative (p i)) -
            C (c i j : k) * derivative (p i)) = 0 ∧
        C (((a i : k) * (a j : k) - 1) * q0 i j) +
          C (a j : k) * polyDividedDiff (a j : k) (b j) (p j) (derivative (p i)) -
          C ((c i j : k) * (a i : k)) * polyDividedDiff (a i : k) (b i) (p i) (derivative (p j)) +
          (1 - C (c i j : k)) * derivative (p i) * derivative (p j) -
          ∑ r : Fin n, C (qk i j r) * derivative (p r) = 0 := by
  exact Iff.rfl

/-- Necessary and sufficient conditions for the variable automorphisms `ν_{x_s}` to simultaneously
extend to algebra automorphisms of a single-variable skew PBW extension. -/
def SingleVarNuXConds {k : Type*} [Field k] {n : ℕ} (a : Fin n → kˣ) (b : Fin n → k)
    (p : Fin n → Polynomial k) (c : Fin n → Fin n → kˣ) (q0 : Fin n → Fin n → k)
    (qk : Fin n → Fin n → Fin n → k) : Prop :=
  (∀ s : Fin n, (polyAffineEquiv (a s) (b s)).symm (p s) = ((a s)⁻¹ : kˣ) • p s) ∧
  (∀ s r : Fin n, s ≠ r → b s * ((a r : k) - 1) = b r * ((a s : k) - 1)) ∧
  (∀ s r : Fin n, s ≠ r →
    (spbwVarU c s r : k) • (((a s)⁻¹ : kˣ) • p r) - (polyAffineEquiv (a s) (b s)).symm (p r) =
      C (spbwVarW c qk s r * ((a s)⁻¹ : kˣ)) * (C ((a r : k) - 1) * X + C (b r))) ∧
  SkewPBWVarAutoConds c q0 qk

theorem singleVarNuXConds_def {k : Type*} [Field k] {n : ℕ} (a : Fin n → kˣ) (b : Fin n → k)
    (p : Fin n → Polynomial k) (c : Fin n → Fin n → kˣ) (q0 : Fin n → Fin n → k)
    (qk : Fin n → Fin n → Fin n → k) :
    SingleVarNuXConds a b p c q0 qk =
      ((∀ s : Fin n, (polyAffineEquiv (a s) (b s)).symm (p s) = ((a s)⁻¹ : kˣ) • p s) ∧
       (∀ s r : Fin n, s ≠ r → b s * ((a r : k) - 1) = b r * ((a s : k) - 1)) ∧
       (∀ s r : Fin n, s ≠ r →
         (spbwVarU c s r : k) • (((a s)⁻¹ : kˣ) • p r) - (polyAffineEquiv (a s) (b s)).symm (p r) =
           C (spbwVarW c qk s r * ((a s)⁻¹ : kˣ)) * (C ((a r : k) - 1) * X + C (b r))) ∧
       SkewPBWVarAutoConds c q0 qk) := by
  rfl

theorem singleVarNuXConds_iff {k : Type*} [Field k] {n : ℕ} (a : Fin n → kˣ) (b : Fin n → k)
    (p : Fin n → Polynomial k) (c : Fin n → Fin n → kˣ) (q0 : Fin n → Fin n → k)
    (qk : Fin n → Fin n → Fin n → k) :
    SingleVarNuXConds a b p c q0 qk ↔
      (∀ s : Fin n, (polyAffineEquiv (a s) (b s)).symm (p s) = ((a s)⁻¹ : kˣ) • p s) ∧
      (∀ s r : Fin n, s ≠ r → b s * ((a r : k) - 1) = b r * ((a s : k) - 1)) ∧
      (∀ s r : Fin n, s ≠ r →
        (spbwVarU c s r : k) • (((a s)⁻¹ : kˣ) • p r) - (polyAffineEquiv (a s) (b s)).symm (p r) =
          C (spbwVarW c qk s r * ((a s)⁻¹ : kˣ)) * (C ((a r : k) - 1) * X + C (b r))) ∧
      SkewPBWVarAutoConds c q0 qk := by
  exact Iff.rfl

private lemma singleVar_nuT_x_mul_X {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → kˣ} {b : Fin n → k}
    {p : Fin n → Polynomial k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk) (i : Fin n) :
    ((a i : k) • x i + ι (derivative (p i))) * ι X -
      ((a i : k) • (ι X * ((a i : k) • x i + ι (derivative (p i)))) +
        b i • ((a i : k) • x i + ι (derivative (p i))) + ι (p i)) =
      ι (C ((a i : k) - 1) * p i - (C ((a i : k) - 1) * X + C (b i)) * derivative (p i)) := by
  have hCi : ∀ r : k, algebraMap k A r = ι (C r) := fun r ↦ by
    rw [← Polynomial.algebraMap_eq, ι.commutes]
  have hx : x i * ι X = ι (C (a i : k) * X + C (b i)) * x i + ι (p i) := by
    rw [hs.x_mul_X i, Algebra.smul_def, Algebra.smul_def, hCi, hCi, map_add, map_mul,
      ← mul_assoc, add_mul]
  have hsm : ∀ (r : k) (z : A), r • z = ι (C r) * z := fun r z ↦ by
    rw [Algebra.smul_def, hCi]
  have hLHS : ((a i : k) • x i + ι (derivative (p i))) * ι X =
      ι (C (a i : k) * (C (a i : k) * X + C (b i))) * x i +
        ι (C (a i : k) * p i + derivative (p i) * X) := by
    rw [add_mul, hsm, mul_assoc, hx, mul_add, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      add_assoc, ← map_add]
  have hRHS : (a i : k) • (ι X * ((a i : k) • x i + ι (derivative (p i)))) +
      b i • ((a i : k) • x i + ι (derivative (p i))) + ι (p i) =
      ι ((C (a i : k) * X + C (b i)) * C (a i : k)) * x i +
        ι ((C (a i : k) * X + C (b i)) * derivative (p i) + p i) := by
    simp_rw [hsm, mul_add]
    have hX1 : ι (C (a i : k)) * (ι X * (ι (C (a i : k)) * x i)) =
        ι ((C (a i : k) * X) * C (a i : k)) * x i := by
      simp only [map_mul, mul_assoc]
    have hX2 : ι (C (a i : k)) * (ι X * ι (derivative (p i))) =
        ι (C (a i : k) * X * derivative (p i)) := by
      simp only [map_mul, mul_assoc]
    have hb1 : ι (C (b i)) * (ι (C (a i : k)) * x i) =
        ι (C (b i) * C (a i : k)) * x i := by
      rw [← mul_assoc, ← map_mul]
    have hb2 : ι (C (b i)) * ι (derivative (p i)) = ι (C (b i) * derivative (p i)) := by
      rw [← map_mul]
    rw [hX1, hX2, hb1, hb2]
    simp only [map_add, add_mul]
    abel
  rw [hLHS, hRHS]
  have hx0 : C (a i : k) * (C (a i : k) * X + C (b i)) =
      (C (a i : k) * X + C (b i)) * C (a i : k) := by ring
  rw [hx0, add_sub_add_left_eq_sub, ← map_sub]
  congr 1
  simp only [map_sub, map_one]
  ring

private lemma singleVar_nuT_hxx_diff {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → kˣ} {b : Fin n → k}
    {p : Fin n → Polynomial k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    {i j : Fin n} (hij : i < j) :
    let yx : Fin n → A := fun r ↦ (a r : k) • x r + ι (derivative (p r))
    let f0 : Polynomial k :=
      C (((a i : k) * (a j : k) - 1) * q0 i j) +
        C (a j : k) * polyDividedDiff (a j : k) (b j) (p j) (derivative (p i)) -
        C ((c i j : k) * (a i : k)) * polyDividedDiff (a i : k) (b i) (p i) (derivative (p j)) +
        (1 - C (c i j : k)) * derivative (p i) * derivative (p j) -
        ∑ r : Fin n, C (qk i j r) * derivative (p r)
    let f1 : Fin n → Polynomial k := fun r ↦
      C (((a i : k) * (a j : k) - (a r : k)) * qk i j r) +
        (if r = i then C (a i : k) * (derivative (p j) -
          C (c i j : k) * polyAffineEndo (a i : k) (b i) (derivative (p j))) else 0) +
        (if r = j then C (a j : k) * (polyAffineEndo (a j : k) (b j) (derivative (p i)) -
          C (c i j : k) * derivative (p i)) else 0)
    yx j * yx i - ((c i j : k) • (yx i * yx j) + algebraMap k A (q0 i j) +
        ∑ r : Fin n, qk i j r • yx r) = ι f0 + ∑ r : Fin n, ι (f1 r) * x r := by
  intro yx f0 f1
  have hCi : ∀ t : k, algebraMap k A t = ι (C t) := fun t ↦ by
    rw [← Polynomial.algebraMap_eq, ι.commutes]
  have hsm : ∀ (t : k) (z : A), t • z = ι (C t) * z := fun t z ↦ by
    rw [Algebra.smul_def, hCi]
  have hsm_ι : ∀ (t : k) (g : Polynomial k), t • ι g = ι (C t * g) := fun t g ↦ by
    rw [← map_smul, Polynomial.smul_eq_C_mul]
  have hmul_ι : ∀ (r : Fin n) (g : Polynomial k),
      x r * ι g = ι (polyAffineEndo (a r : k) (b r) g) * x r +
        ι (polyDividedDiff (a r : k) (b r) (p r) g) := fun r g ↦ by
    have hm := h.mul_ι_eq r g
    rw [← h.sigmaAlgHom_apply, ← h.sigmaDerivation_apply] at hm
    change x r * ι g = ι (h.sigmaAlgHom r g) * x r + ι (h.sigmaDerivation r g) at hm
    rw [hs.sigmaDerivation_apply_eq r, hs.sigmaAlgHom_eq r] at hm
    exact hm
  have hLHS : yx j * yx i =
      ((a j : k) * (a i : k) * (c i j : k)) • (x i * x j) +
        ι (C ((a j : k) * (a i : k) * q0 i j)) +
        ∑ r : Fin n, ι (C ((a j : k) * (a i : k) * qk i j r)) * x r +
        ι (C (a j : k) * polyAffineEndo (a j : k) (b j) (derivative (p i))) * x j +
        ι (C (a i : k) * derivative (p j)) * x i +
        ι (C (a j : k) * polyDividedDiff (a j : k) (b j) (p j) (derivative (p i)) +
          derivative (p j) * derivative (p i)) := by
    have hxji : ((a j : k) • x j) * ((a i : k) • x i) =
        ((a j : k) * (a i : k) * (c i j : k)) • (x i * x j) +
          ι (C ((a j : k) * (a i : k) * q0 i j)) +
          ∑ r : Fin n, ι (C ((a j : k) * (a i : k) * qk i j r)) * x r := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hs.mul_var_lt hij, smul_add, smul_add,
        smul_smul, Algebra.smul_def _ (algebraMap k A _), ← map_mul, hCi, Finset.smul_sum]
      simp_rw [smul_smul, hsm]
    have hxj : ((a j : k) • x j) * ι (derivative (p i)) =
        ι (C (a j : k) * polyAffineEndo (a j : k) (b j) (derivative (p i))) * x j +
          ι (C (a j : k) * polyDividedDiff (a j : k) (b j) (p j) (derivative (p i))) := by
      rw [smul_mul_assoc, hmul_ι j (derivative (p i)), smul_add, hsm, ← mul_assoc, ← map_mul,
        hsm_ι]
    have hxi : ι (derivative (p j)) * ((a i : k) • x i) =
        ι (C (a i : k) * derivative (p j)) * x i := by
      rw [mul_smul_comm, ← smul_mul_assoc, hsm_ι]
    dsimp only [yx]
    rw [add_mul, mul_add, mul_add, hxji, hxj, hxi, ← map_mul ι (derivative (p j)), map_add]
    abel
  have hRHS : (c i j : k) • (yx i * yx j) + algebraMap k A (q0 i j) +
      ∑ r : Fin n, qk i j r • yx r =
      ((a j : k) * (a i : k) * (c i j : k)) • (x i * x j) +
        ι (C ((c i j : k) * (a i : k)) *
          polyAffineEndo (a i : k) (b i) (derivative (p j))) * x i +
        ι (C ((c i j : k) * (a j : k)) * derivative (p i)) * x j +
        ∑ r : Fin n, ι (C (qk i j r * (a r : k))) * x r +
        ι (C ((c i j : k) * (a i : k)) *
            polyDividedDiff (a i : k) (b i) (p i) (derivative (p j)) +
          C (c i j : k) * derivative (p i) * derivative (p j) +
          C (q0 i j) + ∑ r : Fin n, C (qk i j r) * derivative (p r)) := by
    have h1 : (c i j : k) • (((a i : k) • x i) * ((a j : k) • x j)) =
        ((a j : k) * (a i : k) * (c i j : k)) • (x i * x j) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
      congr 1; ring
    have h2 : (c i j : k) • (((a i : k) • x i) * ι (derivative (p j))) =
        ι (C ((c i j : k) * (a i : k)) *
            polyAffineEndo (a i : k) (b i) (derivative (p j))) * x i +
          ι (C ((c i j : k) * (a i : k)) *
            polyDividedDiff (a i : k) (b i) (p i) (derivative (p j))) := by
      rw [smul_mul_assoc, hmul_ι i (derivative (p j)), smul_add, smul_add, smul_smul, smul_smul,
        hsm, ← mul_assoc, ← map_mul, hsm_ι]
    have h3 : (c i j : k) • (ι (derivative (p i)) * ((a j : k) • x j)) =
        ι (C ((c i j : k) * (a j : k)) * derivative (p i)) * x j := by
      rw [mul_smul_comm, smul_smul, ← smul_mul_assoc, hsm_ι]
    have h4 : (c i j : k) • (ι (derivative (p i)) * ι (derivative (p j))) =
        ι (C (c i j : k) * derivative (p i) * derivative (p j)) := by
      rw [← map_mul, hsm_ι, mul_assoc]
    have hsum_qk : (∑ r : Fin n, qk i j r • yx r) =
        ∑ r : Fin n, ι (C (qk i j r * (a r : k))) * x r +
          ι (∑ r : Fin n, C (qk i j r) * derivative (p r)) := by
      have hterm : ∀ r : Fin n, qk i j r • yx r =
          ι (C (qk i j r * (a r : k))) * x r + ι (C (qk i j r) * derivative (p r)) := fun r ↦ by
        dsimp only [yx]
        rw [smul_add, smul_smul, hsm, hsm_ι]
      simp_rw [hterm, Finset.sum_add_distrib, map_sum]
    dsimp only [yx]
    rw [add_mul, mul_add, mul_add, smul_add, smul_add, smul_add, h1, h2, h3, h4, hsum_qk, hCi]
    simp only [map_add]
    abel
  have hf1_sum : (∑ r : Fin n, ι (f1 r) * x r) =
      (∑ r : Fin n, ι (C (((a i : k) * (a j : k) - (a r : k)) * qk i j r)) * x r) +
      ι (C (a i : k) * (derivative (p j) -
        C (c i j : k) * polyAffineEndo (a i : k) (b i) (derivative (p j)))) * x i +
      ι (C (a j : k) * (polyAffineEndo (a j : k) (b j) (derivative (p i)) -
        C (c i j : k) * derivative (p i))) * x j := by
    have hsplit : (∑ r : Fin n, ι (f1 r) * x r) =
        ∑ r : Fin n, (ι (C (((a i : k) * (a j : k) - (a r : k)) * qk i j r)) * x r +
          (if r = i then ι (C (a i : k) * (derivative (p j) -
            C (c i j : k) * polyAffineEndo (a i : k) (b i) (derivative (p j)))) * x r else 0) +
          (if r = j then ι (C (a j : k) * (polyAffineEndo (a j : k) (b j) (derivative (p i)) -
            C (c i j : k) * derivative (p i))) * x r else 0)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [f1]
      split_ifs with hri hrj <;> simp [map_add, add_mul]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq', add_assoc]
  rw [hLHS, hRHS, hf1_sum]
  have hf0_eq : ι f0 =
      ι (C (a j : k) * polyDividedDiff (a j : k) (b j) (p j) (derivative (p i)) +
          derivative (p j) * derivative (p i)) +
        ι (C ((a j : k) * (a i : k) * q0 i j)) -
      (ι (C ((c i j : k) * (a i : k)) *
            polyDividedDiff (a i : k) (b i) (p i) (derivative (p j)) +
          C (c i j : k) * derivative (p i) * derivative (p j) +
          C (q0 i j) + ∑ r : Fin n, C (qk i j r) * derivative (p r))) := by
    rw [← map_add, ← map_sub]
    congr 1
    dsimp only [f0]
    simp only [map_mul, map_sub, map_one]
    ring
  have hsum_eq : (∑ r : Fin n, ι (C (((a i : k) * (a j : k) - (a r : k)) * qk i j r)) * x r) =
      (∑ r : Fin n, ι (C ((a j : k) * (a i : k) * qk i j r)) * x r) -
        ∑ r : Fin n, ι (C (qk i j r * (a r : k))) * x r := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← sub_mul, ← map_sub]
    congr 2
    simp only [map_mul, map_sub]
    ring
  have hxi_eq : ι (C (a i : k) * (derivative (p j) -
        C (c i j : k) * polyAffineEndo (a i : k) (b i) (derivative (p j)))) * x i =
      ι (C (a i : k) * derivative (p j)) * x i -
        ι (C ((c i j : k) * (a i : k)) *
          polyAffineEndo (a i : k) (b i) (derivative (p j))) * x i := by
    rw [← sub_mul, ← map_sub]
    congr 1
    rw [mul_sub, map_mul (C : k →+* _), ← mul_assoc, mul_comm (C (a i : k)) (C (c i j : k))]
  have hxj_eq : ι (C (a j : k) * (polyAffineEndo (a j : k) (b j) (derivative (p i)) -
        C (c i j : k) * derivative (p i))) * x j =
      ι (C (a j : k) * polyAffineEndo (a j : k) (b j) (derivative (p i))) * x j -
        ι (C ((c i j : k) * (a j : k)) * derivative (p i)) * x j := by
    rw [← sub_mul, ← map_sub]
    congr 1
    rw [mul_sub, map_mul (C : k →+* _), ← mul_assoc, mul_comm (C (a j : k)) (C (c i j : k))]
  rw [hf0_eq, hsum_eq, hxi_eq, hxj_eq]
  abel

/-- Equivalence between extending `ν_t` (`ι f ↦ ι f`, `x_i ↦ a_i x_i + ι(p_i')`) to an algebra
automorphism and `SingleVarNuTConds`. -/
theorem singleVar_nuT_extends_iff {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → kˣ} {b : Fin n → k}
    {p : Fin n → Polynomial k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk) :
    (∃ νt : A ≃ₐ[k] A, (∀ f : Polynomial k, νt (ι f) = ι f) ∧
        ∀ i : Fin n, νt (x i) = (a i : k) • x i + ι (derivative (p i))) ↔
      SingleVarNuTConds a b p c q0 qk := by
  rw [singleVarNuTConds_iff]
  constructor
  · rintro ⟨νt, hC, hx⟩
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hrel := congrArg νt (hs.x_mul_X i)
      simp only [map_add, map_mul, map_smul, hC, hx] at hrel
      have hd : ι (C ((a i : k) - 1) * p i -
          (C ((a i : k) - 1) * X + C (b i)) * derivative (p i)) = 0 := by
        rw [← singleVar_nuT_x_mul_X hs i]
        exact sub_eq_zero.mpr hrel
      exact (sub_eq_zero.mp (h.injective (by simpa using hd))).symm
    · have hrel := congrArg νt (hs.mul_var_lt hij)
      simp only [map_add, map_mul, map_smul, AlgEquiv.commutes, map_sum, hx] at hrel
      have hd := sub_eq_zero.mpr hrel
      rw [singleVar_nuT_hxx_diff hs hij, poly_mul_var_eq h] at hd
      rcases hd with ⟨hf0, hf1⟩
      refine ⟨fun r hri hrj ↦ ?_, ?_, ?_, hf0⟩
      · have hr := hf1 r
        simpa only [hri, hrj, ↓reduceIte, add_zero, C_eq_zero] using hr
      · have hi := hf1 i
        simp only [↓reduceIte, hij.ne, add_zero] at hi
        rwa [show (a i : k) * ((a j : k) - 1) = (a i : k) * (a j : k) - (a i : k) by ring]
      · have hj := hf1 j
        simp only [hij.ne', ↓reduceIte, add_zero] at hj
        rwa [show (a j : k) * ((a i : k) - 1) = (a i : k) * (a j : k) - (a j : k) by ring]
  · rintro ⟨hxt, hxx⟩
    let yx : Fin n → A := fun i ↦ (a i : k) • x i + ι (derivative (p i))
    have hxt' : ∀ i : Fin n,
        yx i * ι X = (a i : k) • (ι X * yx i) + b i • yx i + Polynomial.aeval (ι X) (p i) := by
      intro i
      have hsub : yx i * ι X -
          ((a i : k) • (ι X * yx i) + b i • yx i + Polynomial.aeval (ι X) (p i)) = 0 := by
        have hp : Polynomial.aeval (ι X) (p i) = ι (p i) := by
          simpa using aeval_comp_ι ι (AlgHom.id k (Polynomial k)) (p i)
        rw [hp, singleVar_nuT_x_mul_X hs i, hxt i, sub_self, map_zero]
      exact sub_eq_zero.mp hsub
    have hxx' : ∀ i j : Fin n, i < j →
        yx j * yx i = (c i j : k) • (yx i * yx j) + algebraMap k A (q0 i j) +
          ∑ r : Fin n, qk i j r • yx r := by
      intro i j hij
      rcases hxx i j hij with ⟨hr, hi, hj, h0⟩
      have hsub : yx j * yx i -
          ((c i j : k) • (yx i * yx j) + algebraMap k A (q0 i j) +
            ∑ r : Fin n, qk i j r • yx r) = 0 := by
        rw [singleVar_nuT_hxx_diff hs hij, h0, map_zero, zero_add]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hri : r = i
        · subst hri
          simp only [↓reduceIte, hij.ne, add_zero]
          rw [show (a r : k) * (a j : k) - (a r : k) = (a r : k) * ((a j : k) - 1) by ring, hi,
            map_zero, zero_mul]
        · by_cases hrj : r = j
          · subst hrj
            simp only [hri, ↓reduceIte, add_zero]
            rw [show (a i : k) * (a r : k) - (a r : k) = (a r : k) * ((a i : k) - 1) by ring, hj,
              map_zero, zero_mul]
          · simp [hri, hrj, hr r hri hrj]
      exact sub_eq_zero.mp hsub
    let φ : A →ₐ[k] A := singleVarLiftAlgHom hs (ι X) yx hxt' hxx'
    have hφ_ι : ∀ f : Polynomial k, φ (ι f) =
        ι ((AlgEquiv.refl : Polynomial k ≃ₐ[k] Polynomial k) f) := fun f ↦ by
      have hcomp : φ.comp ι = ι := Polynomial.algHom_ext (by simp [φ])
      exact AlgHom.congr_fun hcomp f
    let νt : A ≃ₐ[k] A := spbw_affineTriangular_algEquiv h φ
      (AlgEquiv.refl : Polynomial k ≃ₐ[k] Polynomial k) a (fun i ↦ derivative (p i)) hφ_ι
      (fun i ↦ by simp [φ, yx])
    refine ⟨νt, fun f ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [νt]
      rw [spbw_affineTriangular_algEquiv_apply, hφ_ι]
      rfl
    · dsimp only [νt]
      rw [spbw_affineTriangular_algEquiv_apply]
      simp [φ, yx]

private lemma singleVar_nuX_x_mul_X {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → kˣ} {b : Fin n → k}
    {p : Fin n → Polynomial k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk) (s r : Fin n) :
    let eR := (polyAffineEquiv (a s) (b s)).symm
    let u := (spbwVarU c s r : k)
    let w := spbwVarW c qk s r
    let y := u • x r + algebraMap k A w
    y * ι (eR X) - ((a r : k) • (ι (eR X) * y) + b r • y + ι (eR (p r))) =
      ι (C (u * ((a s)⁻¹ : kˣ) * (b s * ((a r : k) - 1) - b r * ((a s : k) - 1)))) * x r +
        ι (C (u * (((a s)⁻¹ : kˣ) : k)) * p r - eR (p r) -
          C (w * (((a s)⁻¹ : kˣ) : k)) *
            (C ((a r : k) - 1) * X + C (-(b s * ((a r : k) - 1)) + (a s : k) * b r))) := by
  intro eR u w y
  have hCi : ∀ t : k, algebraMap k A t = ι (C t) := fun t ↦ by
    rw [← Polynomial.algebraMap_eq, ι.commutes]
  have hsm : ∀ (t : k) (z : A), t • z = ι (C t) * z := fun t z ↦ by
    rw [Algebra.smul_def, hCi]
  have hsm_ι : ∀ (t : k) (g : Polynomial k), t • ι g = ι (C t * g) := fun t g ↦ by
    rw [← map_smul, Polynomial.smul_eq_C_mul]
  have hx : x r * ι X = ι (C (a r : k) * X + C (b r)) * x r + ι (p r) := by
    rw [hs.x_mul_X r, Algebra.smul_def, Algebra.smul_def, hCi, hCi, map_add, map_mul,
      ← mul_assoc, add_mul]
  have heX : eR X = C (((a s)⁻¹ : kˣ) : k) * (X - C (b s)) := polyAffineEquiv_symm_X (a s) (b s)
  have h_comm : ∀ t : k, x r * ι (C t) = ι (C t) * x r := fun t ↦ by
    rw [← hCi t, Algebra.commutes]
  have hxe : x r * ι (eR X) =
      ι (C (((a s)⁻¹ : kˣ) : k) * ((C (a r : k) * X + C (b r)) - C (b s))) * x r +
        ι (C (((a s)⁻¹ : kˣ) : k) * p r) := by
    calc x r * ι (eR X)
        = x r * (ι (C (((a s)⁻¹ : kˣ) : k)) * (ι X - ι (C (b s)))) := by
          rw [heX, map_mul, map_sub]
      _ = ι (C (((a s)⁻¹ : kˣ) : k)) * (x r * ι X - x r * ι (C (b s))) := by
          rw [← mul_assoc, h_comm, mul_assoc, mul_sub]
      _ = ι (C (((a s)⁻¹ : kˣ) : k)) *
            (ι (C (a r : k) * X + C (b r)) * x r + ι (p r) - ι (C (b s)) * x r) := by
          rw [hx, h_comm]
      _ = ι (C (((a s)⁻¹ : kˣ) : k) * ((C (a r : k) * X + C (b r)) - C (b s))) * x r +
            ι (C (((a s)⁻¹ : kˣ) : k) * p r) := by
          simp only [mul_sub, mul_add, ← mul_assoc, ← map_mul]
          rw [add_sub_right_comm, ← sub_mul, ← map_sub]
  have hLHS : y * ι (eR X) =
      ι (C (u * (((a s)⁻¹ : kˣ) : k)) * ((C (a r : k) * X + C (b r)) - C (b s))) * x r +
        ι (C (u * (((a s)⁻¹ : kˣ) : k)) * p r + C w * eR X) := by
    dsimp only [y]
    rw [add_mul, smul_mul_assoc, hxe, smul_add, hsm, ← mul_assoc, ← map_mul, hsm_ι,
      hCi w, ← map_mul, ← mul_assoc (C u), ← Polynomial.C_mul, ← mul_assoc (C u),
      ← Polynomial.C_mul, add_assoc, ← map_add]
  have hRHS : (a r : k) • (ι (eR X) * y) + b r • y + ι (eR (p r)) =
      ι (C ((a r : k) * u) * eR X + C (b r * u)) * x r +
        ι (C ((a r : k) * w) * eR X + C (b r * w) + eR (p r)) := by
    dsimp only [y]
    have hm1 : (a r : k) • (ι (eR X) * (u • x r)) =
        ι (C ((a r : k) * u) * eR X) * x r := by
      rw [mul_smul_comm, smul_smul, hsm, ← mul_assoc, ← map_mul]
    have hm2 : (a r : k) • (ι (eR X) * algebraMap k A w) = ι (C ((a r : k) * w) * eR X) := by
      rw [hCi w, ← map_mul, hsm_ι, mul_comm (eR X) (C w), ← mul_assoc, ← map_mul]
    have hm3 : b r • (u • x r) = ι (C (b r * u)) * x r := by
      rw [smul_smul, hsm]
    have hm4 : b r • algebraMap k A w = ι (C (b r * w)) := by
      rw [hCi w, hsm_ι, ← map_mul]
    rw [mul_add, smul_add, smul_add, hm1, hm2, hm3, hm4, add_assoc, add_assoc, add_assoc]
    have hcomm : ι (C ((a r : k) * w) * eR X) + (ι (C (b r * u)) * x r +
        (ι (C (b r * w)) + ι (eR (p r)))) =
        ι (C (b r * u)) * x r + (ι (C ((a r : k) * w) * eR X) +
          (ι (C (b r * w)) + ι (eR (p r)))) := by abel
    rw [hcomm, ← add_assoc (ι (C ((a r : k) * u) * eR X) * x r), ← add_mul, ← map_add,
      ← map_add, ← map_add, ← add_assoc]
  have hsinv : (((a s)⁻¹ : kˣ) : k) * (a s : k) = 1 := by simp
  have hCa : C (((a s)⁻¹ : kˣ) : k) * C (a s : k) = 1 := by
    rw [← map_mul, hsinv, map_one]
  have hc1 : C (u * (((a s)⁻¹ : kˣ) : k)) * ((C (a r : k) * X + C (b r)) - C (b s)) -
      (C ((a r : k) * u) * eR X + C (b r * u)) =
      C (u * (((a s)⁻¹ : kˣ) : k) * (b s * ((a r : k) - 1) - b r * ((a s : k) - 1))) := by
    rw [heX]
    simp only [map_mul, map_sub, map_one]
    linear_combination (C u * C (b r)) * hCa
  have hc0 : (C (u * (((a s)⁻¹ : kˣ) : k)) * p r + C w * eR X) -
      (C ((a r : k) * w) * eR X + C (b r * w) + eR (p r)) =
      C (u * (((a s)⁻¹ : kˣ) : k)) * p r - eR (p r) -
        C (w * (((a s)⁻¹ : kˣ) : k)) *
          (C ((a r : k) - 1) * X + C (-(b s * ((a r : k) - 1)) + (a s : k) * b r)) := by
    rw [heX]
    simp only [map_mul, map_sub, map_add, map_neg, map_one]
    linear_combination (C w * C (b r)) * hCa
  have hsub_eq : (ι (C (u * (((a s)⁻¹ : kˣ) : k)) * ((C (a r : k) * X + C (b r)) - C (b s))) *
        x r + ι (C (u * (((a s)⁻¹ : kˣ) : k)) * p r + C w * eR X)) -
      (ι (C ((a r : k) * u) * eR X + C (b r * u)) * x r +
        ι (C ((a r : k) * w) * eR X + C (b r * w) + eR (p r))) =
      ι ((C (u * (((a s)⁻¹ : kˣ) : k)) * p r + C w * eR X) -
        (C ((a r : k) * w) * eR X + C (b r * w) + eR (p r))) +
      ι ((C (u * (((a s)⁻¹ : kˣ) : k)) * ((C (a r : k) * X + C (b r)) - C (b s))) -
        (C ((a r : k) * u) * eR X + C (b r * u))) * x r := by
    simp only [map_sub, sub_mul]; abel
  rw [hLHS, hRHS, hsub_eq, hc0, hc1, add_comm]

/-- Equivalence between simultaneously extending `ν_{x_s}` (`s : Fin n`) to algebra automorphisms
and `SingleVarNuXConds`. -/
theorem singleVar_nuX_extends_iff {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → kˣ} {b : Fin n → k}
    {p : Fin n → Polynomial k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk) :
    (∀ s : Fin n, ∃ νx : A ≃ₐ[k] A,
        (∀ f : Polynomial k, νx (ι f) = ι ((polyAffineEquiv (a s) (b s)).symm f)) ∧
        νx (x s) = x s ∧
        (∀ j : Fin n, s < j → νx (x j) = (c s j : k) • x j + algebraMap k A (qk s j s)) ∧
        (∀ i : Fin n, i < s →
          νx (x i) = ((c i s)⁻¹ : kˣ) • x i +
            algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s))) ↔
      SingleVarNuXConds a b p c q0 qk := by
  rw [singleVarNuXConds_iff]
  let yx : Fin n → Fin n → A := fun s r ↦
    (spbwVarU c s r : k) • x r + algebraMap k A (spbwVarW c qk s r)
  have hyx_self : ∀ s : Fin n, yx s s = x s := fun s ↦ by simp [yx]
  have hyx_lt : ∀ {s j : Fin n}, s < j →
      yx s j = (c s j : k) • x j + algebraMap k A (qk s j s) := fun hsj ↦ by
    simp [yx, spbwVarU_of_lt hsj, spbwVarW_of_lt hsj]
  have hyx_gt : ∀ {s i : Fin n}, i < s →
      yx s i = ((c i s)⁻¹ : kˣ) • x i + algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s) :=
    fun his ↦ by simp [yx, spbwVarU_of_gt his, spbwVarW_of_gt his, Units.smul_def]
  constructor
  · intro hν
    choose νx hνC hνs hνlt hνgt using hν
    have hνyx : ∀ s r : Fin n, νx s (x r) = yx s r := fun s r ↦ by
      rcases lt_trichotomy r s with hrs | rfl | hsr
      · rw [hνgt s r hrs, hyx_gt hrs]
      · rw [hνs r, hyx_self r]
      · rw [hνlt s r hsr, hyx_lt hsr]
    have hself : ∀ s : Fin n,
        (polyAffineEquiv (a s) (b s)).symm (p s) = ((a s)⁻¹ : kˣ) • p s := fun s ↦ by
      have hrel := congrArg (νx s) (hs.x_mul_X s)
      simp only [map_add, map_mul, map_smul, hνC, hνyx] at hrel
      have hdiff := sub_eq_zero.mpr hrel
      rw [singleVar_nuX_x_mul_X hs s s] at hdiff
      simp only [spbwVarU_self, Units.val_one, spbwVarW_self, sub_self, mul_zero, map_zero,
        zero_mul, zero_add, sub_zero, one_mul, ← Polynomial.smul_eq_C_mul] at hdiff
      change ι ((((a s)⁻¹ : kˣ) : k) • p s - (polyAffineEquiv (a s) (b s)).symm (p s)) = 0 at hdiff
      rw [← Units.smul_def] at hdiff
      exact (sub_eq_zero.mp (h.injective (by simpa using hdiff))).symm
    have hbr : ∀ s r : Fin n, s ≠ r → b s * ((a r : k) - 1) = b r * ((a s : k) - 1) :=
      fun s r hsr ↦ by
        have hrel := congrArg (νx s) (hs.x_mul_X r)
        simp only [map_add, map_mul, map_smul, hνC, hνyx] at hrel
        have hdiff := sub_eq_zero.mpr hrel
        rw [singleVar_nuX_x_mul_X hs s r] at hdiff
        let f0 := C ((spbwVarU c s r : k) * (((a s)⁻¹ : kˣ) : k)) * p r -
          (polyAffineEquiv (a s) (b s)).symm (p r) -
          C (spbwVarW c qk s r * (((a s)⁻¹ : kˣ) : k)) *
            (C ((a r : k) - 1) * X + C (-(b s * ((a r : k) - 1)) + (a s : k) * b r))
        let f1 : Fin n → Polynomial k := fun l ↦
          if l = r then C ((spbwVarU c s r : k) * (((a s)⁻¹ : kˣ) : k) *
            (b s * ((a r : k) - 1) - b r * ((a s : k) - 1))) else 0
        have hsum : ι f0 + ∑ l : Fin n, ι (f1 l) * x l = 0 := by
          rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ r) (fun l _ hlr ↦ by simp [f1, hlr])]
          simpa [f0, f1, add_comm] using hdiff
        have hc := ((poly_mul_var_eq h f0 f1).mp hsum).2 r
        simp only [f1, ↓reduceIte, C_eq_zero] at hc
        have hnz : (spbwVarU c s r : k) * (((a s)⁻¹ : kˣ) : k) ≠ 0 :=
          mul_ne_zero (spbwVarU c s r).ne_zero (a s)⁻¹.ne_zero
        exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hnz)
    refine ⟨hself, hbr, fun s r hsr ↦ ?_, (skewPBWVarAutoConds_iff c q0 qk).mpr fun s i j hij ↦ ?_⟩
    · have hrel := congrArg (νx s) (hs.x_mul_X r)
      simp only [map_add, map_mul, map_smul, hνC, hνyx] at hrel
      have hdiff := sub_eq_zero.mpr hrel
      rw [singleVar_nuX_x_mul_X hs s r, hbr s r hsr, sub_self, mul_zero, C_0, map_zero, zero_mul,
        zero_add] at hdiff
      have hf0 := h.injective (hdiff.trans ι.map_zero.symm)
      have hconst : -(b r * ((a s : k) - 1)) + (a s : k) * b r = b r := by ring
      rw [hconst] at hf0
      have hLHS : C ((spbwVarU c s r : k) * (((a s)⁻¹ : kˣ) : k)) * p r =
          (spbwVarU c s r : k) • (((a s)⁻¹ : kˣ) • p r) := by
        rw [Units.smul_def, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, ← mul_assoc,
          ← map_mul]
      rw [← hLHS]
      exact sub_eq_zero.mp hf0
    · have hrel := congrArg (νx s) (hs.mul_var_lt hij)
      simp only [map_add, map_mul, map_smul, AlgEquiv.commutes, map_sum, hνyx] at hrel
      exact (skewPBWVarAuto_hxx_iff h c q0 qk (fun i j hij ↦ hs.mul_var_lt hij) s i j hij).mp hrel
  · rintro ⟨hself, hbr, hp, hvar⟩ s
    let eR := (polyAffineEquiv (a s) (b s)).symm
    have hxt : ∀ r : Fin n, yx s r * ι (eR X) =
        (a r : k) • (ι (eR X) * yx s r) + b r • yx s r +
          Polynomial.aeval (ι (eR X)) (p r) := fun r ↦ by
      have haeval : Polynomial.aeval (ι (eR X)) (p r) = ι (eR (p r)) :=
        aeval_comp_ι ι eR.toAlgHom (p r)
      have hdiff : yx s r * ι (eR X) -
          ((a r : k) • (ι (eR X) * yx s r) + b r • yx s r + ι (eR (p r))) = 0 := by
        rw [singleVar_nuX_x_mul_X hs s r]
        by_cases hrs : s = r
        · subst hrs
          simp only [spbwVarU_self, Units.val_one, spbwVarW_self, sub_self, mul_zero,
            map_zero, zero_mul, zero_add, one_mul]
          rw [← Polynomial.smul_eq_C_mul, sub_zero, ← Units.smul_def]
          change ι (((a s)⁻¹ : kˣ) • p s - eR (p s)) = 0
          rw [hself s, sub_self, map_zero]
        · have hbr' := hbr s r hrs
          have hconst : -(b r * ((a s : k) - 1)) + (a s : k) * b r = b r := by ring
          rw [hbr', sub_self, mul_zero, C_0, map_zero, zero_mul, zero_add, hconst]
          have hp' := hp s r hrs
          rw [Units.smul_def, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
            ← mul_assoc, ← map_mul] at hp'
          rw [hp', sub_self, map_zero]
      exact sub_eq_zero.mp (by rwa [haeval])
    have hxx : ∀ i j : Fin n, i < j →
        yx s j * yx s i = (c i j : k) • (yx s i * yx s j) + algebraMap k A (q0 i j) +
          ∑ r : Fin n, qk i j r • yx s r := fun i j hij ↦
      (skewPBWVarAuto_hxx_iff h c q0 qk (fun i j hij ↦ hs.mul_var_lt hij) s i j hij).mpr
        ((skewPBWVarAutoConds_iff c q0 qk).mp hvar s i j hij)
    let φ : A →ₐ[k] A := singleVarLiftAlgHom hs (ι (eR X)) (yx s) hxt hxx
    have hφ_ι : ∀ f : Polynomial k, φ (ι f) = ι (eR f) := fun f ↦ by
      have hcomp : φ.comp ι = ι.comp eR.toAlgHom := Polynomial.algHom_ext (by simp [φ])
      exact AlgHom.congr_fun hcomp f
    let νx : A ≃ₐ[k] A := spbw_affineTriangular_algEquiv h φ eR (spbwVarU c s)
      (fun r ↦ C (spbwVarW c qk s r)) hφ_ι (fun r ↦ by
        simp only [φ, singleVarLiftAlgHom_apply_var, yx, ← Polynomial.algebraMap_eq, ι.commutes])
    refine ⟨νx, fun f ↦ ?_, ?_, fun j hsj ↦ ?_, fun i his ↦ ?_⟩
    · dsimp only [νx]; rw [spbw_affineTriangular_algEquiv_apply, hφ_ι]
    · dsimp only [νx]; rw [spbw_affineTriangular_algEquiv_apply]; simp [φ, hyx_self]
    · dsimp only [νx]; rw [spbw_affineTriangular_algEquiv_apply]; simp [φ, hyx_lt hsj]
    · dsimp only [νx]; rw [spbw_affineTriangular_algEquiv_apply]; simp [φ, hyx_gt his]

/-- Automatic commutation `ν_t ∘ ν_{x_s} = ν_{x_s} ∘ ν_t` from `SingleVarNuXConds`. -/
theorem singleVar_nu_comm_tx {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → kˣ} {b : Fin n → k}
    {p : Fin n → Polynomial k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k}
    (hX : SingleVarNuXConds a b p c q0 qk)
    (νt : A ≃ₐ[k] A) (hνt_C : ∀ f : Polynomial k, νt (ι f) = ι f)
    (hνt_x : ∀ i : Fin n, νt (x i) = (a i : k) • x i + ι (derivative (p i)))
    (νx : Fin n → (A ≃ₐ[k] A))
    (hνx_C : ∀ (s : Fin n) (f : Polynomial k),
      νx s (ι f) = ι ((polyAffineEquiv (a s) (b s)).symm f))
    (hνx_self : ∀ s : Fin n, νx s (x s) = x s)
    (hνx_lt : ∀ s j : Fin n, s < j → νx s (x j) = (c s j : k) • x j + algebraMap k A (qk s j s))
    (hνx_gt : ∀ s i : Fin n, i < s →
      νx s (x i) = ((c i s)⁻¹ : kˣ) • x i +
        algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s)) :
    ∀ (s : Fin n) (y : A), νt (νx s y) = νx s (νt y) := fun s ↦ by
  rw [singleVarNuXConds_iff] at hX
  have halg : νt.toAlgHom.comp (νx s).toAlgHom = (νx s).toAlgHom.comp νt.toAlgHom := by
    refine spbw_poly_algHom_ext h ?_ fun r ↦ ?_
    · change νt (νx s (ι X)) = νx s (νt (ι X))
      rw [hνx_C, hνt_C, hνt_C, hνx_C]
    · change νt (νx s (x r)) = νx s (νt (x r))
      have hνx_r : νx s (x r) =
          (spbwVarU c s r : k) • x r + algebraMap k A (spbwVarW c qk s r) := by
        rcases lt_trichotomy r s with hrs | rfl | hsr
        · rw [hνx_gt s r hrs, spbwVarU_of_gt hrs, spbwVarW_of_gt hrs, Units.smul_def]
        · rw [hνx_self r, spbwVarU_self, Units.val_one, one_smul, spbwVarW_self, map_zero,
            add_zero]
        · rw [hνx_lt s r hsr, spbwVarU_of_lt hsr, spbwVarW_of_lt hsr]
      rw [hνx_r, hνt_x r, map_add, map_smul, AlgEquiv.commutes, hνt_x r,
        map_add, map_smul, hνx_C, hνx_r]
      have hder_eq : (spbwVarU c s r : k) • derivative (p r) -
          (polyAffineEquiv (a s) (b s)).symm (derivative (p r)) =
          C (spbwVarW c qk s r * ((a r : k) - 1)) := by
        by_cases hsr : s = r
        · subst hsr
          have hd := congrArg Polynomial.derivative (hX.1 s)
          rw [poly_deriv_affineEquiv_symm_sv, Polynomial.derivative_smul, Units.smul_def] at hd
          have hsub : (((a s)⁻¹ : kˣ) : k) • (derivative (p s) -
              (polyAffineEquiv (a s) (b s)).symm (derivative (p s))) = 0 := by
            rw [smul_sub, ← hd, sub_self]
          have h0 := congrArg (fun q : Polynomial k ↦ (a s : k) • q) hsub
          simp only [smul_smul, smul_zero,
            show (a s : k) * (((a s)⁻¹ : kˣ) : k) = 1 by simp, one_smul] at h0
          rw [spbwVarU_self, Units.val_one, one_smul, ← sub_eq_zero.mp h0, sub_self,
            spbwVarW_self, zero_mul, map_zero]
        · have hd := congrArg Polynomial.derivative (hX.2.2.1 s r hsr)
          rw [Polynomial.derivative_sub, Polynomial.derivative_smul, Polynomial.derivative_smul,
            poly_deriv_affineEquiv_symm_sv, Polynomial.derivative_mul, Polynomial.derivative_C,
            zero_mul, zero_add, Polynomial.derivative_add, Polynomial.derivative_mul,
            Polynomial.derivative_C, zero_mul, zero_add, Polynomial.derivative_X, mul_one,
            Polynomial.derivative_C, add_zero, ← Polynomial.C_mul, Units.smul_def] at hd
          have hrew : (spbwVarU c s r : k) • ((((a s)⁻¹ : kˣ) : k) • derivative (p r)) -
              (((a s)⁻¹ : kˣ) : k) • (polyAffineEquiv (a s) (b s)).symm (derivative (p r)) =
              (((a s)⁻¹ : kˣ) : k) • ((spbwVarU c s r : k) • derivative (p r) -
                (polyAffineEquiv (a s) (b s)).symm (derivative (p r))) := by
            rw [smul_sub, smul_comm]
          have hrhs : C (spbwVarW c qk s r * (((a s)⁻¹ : kˣ) : k) * ((a r : k) - 1)) =
              (((a s)⁻¹ : kˣ) : k) • C (spbwVarW c qk s r * ((a r : k) - 1)) := by
            rw [smul_eq_C_mul, ← Polynomial.C_mul]
            congr 1; ring
          rw [hrew, hrhs] at hd
          have hinv := congrArg (fun q : Polynomial k ↦ (a s : k) • q) hd
          simpa [smul_smul] using hinv
      have hCi : ∀ t : k, algebraMap k A t = ι (C t) := fun t ↦ by
        rw [← Polynomial.algebraMap_eq, ι.commutes]
      have hsm : ∀ (t : k) (z : A), t • z = ι (C t) * z := fun t z ↦ by
        rw [Algebra.smul_def, hCi]
      have hdiff : ((a r : k) • ((spbwVarU c s r : k) • x r + algebraMap k A (spbwVarW c qk s r)) +
          ι ((polyAffineEquiv (a s) (b s)).symm (derivative (p r)))) -
          ((spbwVarU c s r : k) • ((a r : k) • x r + ι (derivative (p r))) +
            algebraMap k A (spbwVarW c qk s r)) = 0 := by
        rw [smul_add, smul_add]
        simp_rw [hsm, hCi]
        have hmx1 : ι (C (a r : k)) * (ι (C (spbwVarU c s r : k)) * x r) =
            ι (C ((a r : k) * (spbwVarU c s r : k))) * x r := by
          rw [← mul_assoc, ← map_mul, ← map_mul]
        have hmx2 : ι (C (spbwVarU c s r : k)) * (ι (C (a r : k)) * x r) =
            ι (C ((a r : k) * (spbwVarU c s r : k))) * x r := by
          rw [← mul_assoc, ← map_mul, ← map_mul, mul_comm (spbwVarU c s r : k)]
        have hmp1 : ι (C (a r : k)) * ι (C (spbwVarW c qk s r)) =
            ι (C ((a r : k) * spbwVarW c qk s r)) := by rw [← map_mul, ← map_mul]
        have hmp2 : ι (C (spbwVarU c s r : k)) * ι (derivative (p r)) =
            ι ((spbwVarU c s r : k) • derivative (p r)) := by
          rw [← map_mul, ← Polynomial.smul_eq_C_mul]
        rw [hmx1, hmx2, hmp1, hmp2]
        have hsub :
            (ι (C ((a r : k) * (spbwVarU c s r : k))) * x r +
              ι (C ((a r : k) * spbwVarW c qk s r)) +
              ι ((polyAffineEquiv (a s) (b s)).symm (derivative (p r)))) -
            (ι (C ((a r : k) * (spbwVarU c s r : k))) * x r +
              ι ((spbwVarU c s r : k) • derivative (p r)) +
              ι (C (spbwVarW c qk s r))) =
            ι (C (spbwVarW c qk s r * ((a r : k) - 1))) -
              ι ((spbwVarU c s r : k) • derivative (p r) -
                (polyAffineEquiv (a s) (b s)).symm (derivative (p r))) := by
          have hc : C (spbwVarW c qk s r * ((a r : k) - 1)) -
              ((spbwVarU c s r : k) • derivative (p r) -
                (polyAffineEquiv (a s) (b s)).symm (derivative (p r))) =
              (C ((a r : k) * spbwVarW c qk s r) +
                (polyAffineEquiv (a s) (b s)).symm (derivative (p r))) -
              ((spbwVarU c s r : k) • derivative (p r) + C (spbwVarW c qk s r)) := by
            rw [map_mul, map_sub, map_one, map_mul]
            ring
          rw [← map_sub, hc, map_sub, map_add, map_add]
          abel
        rw [hsub, hder_eq, sub_self]
      exact (sub_eq_zero.mp hdiff).symm
  exact fun y ↦ AlgHom.congr_fun halg y

/-- Automatic commutation `ν_{x_r} ∘ ν_{x_s} = ν_{x_s} ∘ ν_{x_r}` from `SingleVarNuXConds`. -/
theorem singleVar_nu_comm_xx {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → kˣ} {b : Fin n → k}
    {p : Fin n → Polynomial k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hX : SingleVarNuXConds a b p c q0 qk)
    (νx : Fin n → (A ≃ₐ[k] A))
    (hνx_C : ∀ (s : Fin n) (f : Polynomial k),
      νx s (ι f) = ι ((polyAffineEquiv (a s) (b s)).symm f))
    (hνx_self : ∀ s : Fin n, νx s (x s) = x s)
    (hνx_lt : ∀ s j : Fin n, s < j → νx s (x j) = (c s j : k) • x j + algebraMap k A (qk s j s))
    (hνx_gt : ∀ s i : Fin n, i < s →
      νx s (x i) = ((c i s)⁻¹ : kˣ) • x i +
        algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s)) :
    ∀ (r s : Fin n) (y : A), νx r (νx s y) = νx s (νx r y) := fun r s ↦ by
  rw [singleVarNuXConds_iff] at hX
  have halg : (νx r).toAlgHom.comp (νx s).toAlgHom = (νx s).toAlgHom.comp (νx r).toAlgHom := by
    refine spbw_poly_algHom_ext h ?_ fun i ↦ ?_
    · change νx r (νx s (ι X)) = νx s (νx r (ι X))
      rw [hνx_C s X, hνx_C r, hνx_C r X, hνx_C s]
      by_cases hrs : r = s
      · subst hrs; rfl
      · have hbr := hX.2.1 r s hrs
        congr 1
        have har : (((a r)⁻¹ : kˣ) : k) * (a r : k) = 1 := by simp
        have has : (((a s)⁻¹ : kˣ) : k) * (a s : k) = 1 := by simp
        have heq_symm : ∀ (u : kˣ) (v w : k),
            (polyAffineEquiv u v).symm (C w) = C w := fun u v w ↦ by
          rw [← Polynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_eq]
        simp only [polyAffineEquiv_symm_X, map_mul, map_sub, heq_symm]
        have hCa_r : C (((a r)⁻¹ : kˣ) : k) * C (a r : k) = 1 := by
          rw [← map_mul, har, map_one]
        have hCa_s : C (((a s)⁻¹ : kˣ) : k) * C (a s : k) = 1 := by
          rw [← map_mul, has, map_one]
        have hCbr : C (b r * ((a s : k) - 1)) = C (b s * ((a r : k) - 1)) := congrArg C hbr
        simp only [map_mul, map_sub, map_one] at hCbr
        linear_combination
          (C (((a r)⁻¹ : kˣ) : k) * C (((a s)⁻¹ : kˣ) : k)) * hCbr -
            (C (((a r)⁻¹ : kˣ) : k) * C (b r)) * hCa_s +
            (C (((a s)⁻¹ : kˣ) : k) * C (b s)) * hCa_r
    · change νx r (νx s (x i)) = νx s (νx r (x i))
      have hνx : ∀ t : Fin n,
          νx t (x i) = (spbwVarU c t i : k) • x i + algebraMap k A (spbwVarW c qk t i) := fun t ↦ by
        rcases lt_trichotomy i t with hit | rfl | hti
        · rw [hνx_gt t i hit, spbwVarU_of_gt hit, spbwVarW_of_gt hit, Units.smul_def]
        · rw [hνx_self i, spbwVarU_self, Units.val_one, one_smul, spbwVarW_self, map_zero,
            add_zero]
        · rw [hνx_lt t i hti, spbwVarU_of_lt hti, spbwVarW_of_lt hti]
      have hcomm := skewPBWVarAuto_comm_var hX.2.2.2 r s i
      have hLHS : νx r (νx s (x i)) =
          ((spbwVarU c s i : k) * (spbwVarU c r i : k)) • x i +
            algebraMap k A ((spbwVarU c s i : k) * spbwVarW c qk r i + spbwVarW c qk s i) := by
        rw [hνx s, map_add, map_smul, AlgEquiv.commutes, hνx r, smul_add, smul_smul,
          Algebra.smul_def _ (algebraMap k A _), ← map_mul, add_assoc, ← map_add]
      have hRHS : νx s (νx r (x i)) =
          ((spbwVarU c s i : k) * (spbwVarU c r i : k)) • x i +
            algebraMap k A ((spbwVarU c r i : k) * spbwVarW c qk s i + spbwVarW c qk r i) := by
        rw [hνx r, map_add, map_smul, AlgEquiv.commutes, hνx s, smul_add, smul_smul,
          mul_comm (spbwVarU c r i : k) (spbwVarU c s i : k),
          Algebra.smul_def _ (algebraMap k A _), ← map_mul, add_assoc, ← map_add]
      rw [hLHS, hRHS, hcomm]
  exact fun y ↦ AlgHom.congr_fun halg y

/-- Combined automorphism existence and commutation from `SingleVarNuTConds` and
`SingleVarNuXConds`. -/
theorem singleVar_auto_of_conds {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → kˣ} {b : Fin n → k}
    {p : Fin n → Polynomial k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (hT : SingleVarNuTConds a b p c q0 qk) (hX : SingleVarNuXConds a b p c q0 qk) :
    ∃ (νt : A ≃ₐ[k] A) (νx : Fin n → (A ≃ₐ[k] A)),
      (∀ f : Polynomial k, νt (ι f) = ι f) ∧
      (∀ i : Fin n, νt (x i) = (a i : k) • x i + ι (derivative (p i))) ∧
      (∀ (s : Fin n) (f : Polynomial k),
        νx s (ι f) = ι ((polyAffineEquiv (a s) (b s)).symm f)) ∧
      (∀ s : Fin n, νx s (x s) = x s) ∧
      (∀ s j : Fin n, s < j → νx s (x j) = (c s j : k) • x j + algebraMap k A (qk s j s)) ∧
      (∀ s i : Fin n, i < s →
        νx s (x i) = ((c i s)⁻¹ : kˣ) • x i +
          algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s)) ∧
      (∀ (s : Fin n) (y : A), νt (νx s y) = νx s (νt y)) ∧
      (∀ (r s : Fin n) (y : A), νx r (νx s y) = νx s (νx r y)) := by
  obtain ⟨νt, hνtC, hνtx⟩ := (singleVar_nuT_extends_iff hs).mpr hT
  have hνx_all := (singleVar_nuX_extends_iff hs).mpr hX
  choose νx hνxC hνxs hνxlt hνxgt using hνx_all
  exact ⟨νt, νx, hνtC, hνtx, hνxC, hνxs, hνxlt, hνxgt,
    singleVar_nu_comm_tx (h := h) hX νt hνtC hνtx νx hνxC hνxs hνxlt hνxgt,
    singleVar_nu_comm_xx (h := h) hX νx hνxC hνxs hνxlt hνxgt⟩

/-- Differential smoothness from `SingleVarNuTConds`, `SingleVarNuXConds`, and off-pair vanishing
`q_{i,j}^{(s)} = 0` (`s ≠ i, j`). -/
theorem singleVar_isDifferentiallySmooth_of_conds {k A : Type*} [Field k] [CharZero k]
    [Ring A] [Algebra k A] {ι : Polynomial k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → kˣ} {b : Fin n → k}
    {p : Fin n → Polynomial k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (hT : SingleVarNuTConds a b p c q0 qk) (hX : SingleVarNuXConds a b p c q0 qk)
    (hqk_zero : ∀ i j s : Fin n, i < j → s ≠ i → s ≠ j → qk i j s = 0) :
    IsDifferentiallySmooth k A := by
  obtain ⟨νt, νx, hνtC, hνtx, hνxC, hνxs, hνxlt, hνxgt, hcomm_tx, hcomm_xx⟩ :=
    singleVar_auto_of_conds hs hT hX
  exact hs.isDifferentiallySmooth νt hνtC hνtx νx hνxC hνxs hνxlt hνxgt hcomm_tx hcomm_xx
    hqk_zero

end GeneralSingleVar

end Papers.arxiv_2409_18947
